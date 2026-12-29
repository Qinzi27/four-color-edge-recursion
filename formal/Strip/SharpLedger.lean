import Strip.ModSeventeen
import Strip.HeightLedger
import Strip.PeriodForty

/-!
# Tighter bounds at width eighteen and a separate test for the starting height

The original 38 checks remain unchanged. Insertion at a fixed weight is
enough for the new reduction. The last test still uses height 127 so the
new list is a literal subset of the old one. The recurrence already holds
from 121, independently of any upper tests.
-/
namespace Strip.SharpLedger
open Grid CornerGrid RowLedger BandBudget ColourRun AnchorCheck Concrete
open WeightSlice (Hit)
open WeightChecks (test test_iff)
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
variable {w : Board} {m e : Nat}

theorem shorten (old : (rect 18 3).minimal w)
    (big : 121 < w.length) (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length + 2 = w.length ∧
      countWord v + 24 = countWord w := by
  obtain ⟨T,_,_,y,D,_,_,_,B,W⟩ := ModSeventeen.seventeen old over big
  obtain ⟨Y,ok,same⟩ := Anchor18.localRule (PanelRead.valid (n:=14) D W)
  obtain ⟨v,a,b,c⟩ := PanelEdit.replace (n:=14) (m:=12) B D W (by decide) (by decide) ok same
  exact ⟨v,a,by omega,by omega⟩

/-- No numerical upper-bound certificate is needed for this step. -/
theorem recurrence (m : Nat) (ge : 121 ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 := by
  have a := Plateau.step m (by omega) odd
  have b := (bracket m (by omega) odd).1
  obtain ⟨w,len,h,val⟩ := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).1
  by_cases bad : 12*w.length < countWord w+10
  · obtain ⟨v,real,size,num⟩ := shorten h (by omega) bad
    have le := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _
      ⟨v,by omega,real,rfl⟩
    omega
  · omega

theorem find (h : (rect 18 3).minimal w) (large : 23 ≤ w.length)
    (weight : countWord w + 10 = 12*w.length + e)
    (enough : 229 < 3*w.length + 30*e) : CleanBand.Found w 8 := by
  have many : 72 < countWord w := by omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  obtain ⟨a,b,p,q,l,r,fit,_,_,_,_,west,east,cost⟩ := EndTenBudget.trim L (by omega) many
  have id := RowLedger.identity L
  have clean : ∃ y, a ≤ y ∧ y+8+b ≤ w.length ∧ ∀ i, i < 8 → row w T (y+i) = 0 := by
    apply Classical.byContradiction
    intro no
    have bound := WordBound.lengthBound WordBound.okSharp (p:=21) (by decide) (by decide)
      (FeeGrid.safe L (by omega)) (by omega) (by omega) (by omega) no
    omega
  obtain ⟨y,lo,hi,zero⟩ := clean
  have run : StandardRun.Run w T y 8 := by
    refine ⟨by omega,?_⟩
    intro r ge lt
    have ok := zero (r-y) (by omega)
    rwa [Nat.add_sub_of_le ge] at ok
  obtain ⟨D,W⟩ := extract18 h L many run (by decide)
  exact ⟨T,P,F,y,D,L,by omega,by omega,band18 h L many run (by decide),W⟩

theorem step (h : Hit m e) (large : 23 ≤ m) (enough : 229 < 3*m + 30*e) :
    Hit (m+2) e := by
  obtain ⟨w,len,real,num⟩ := h
  obtain ⟨u,s,p,q,A,eq,around⟩ := TurnEdit.locate (find (e:=e) real (by omega) (by omega) (by omega))
  subst w
  obtain ⟨size,wt⟩ := TurnEdit.sizes A u s
  exact ⟨u ++ p :: q :: p :: s,by omega,TurnEdit.insert A real around (by omega),by omega⟩

theorem reach (h : Hit m e) (ge : 23 ≤ m) (small : m ≤ 127) (odd : m%2=1)
    (enough : 229 < 3*m + 30*e) : Hit 127 e := by
  induction d : 127-m using Nat.strongRecOn generalizing m with
  | ind d ih =>
    by_cases eq : m = 127
    · exact eq ▸ h
    exact ih (127-(m+2)) (by omega) (step h ge enough) (by omega) (by omega) (by omega) (by omega) rfl

/-- Drop a case exactly when a board of that weight could be advanced to 127. -/
def direct : List (Nat × Nat) :=
  WeightChecks.jobs.filter fun x => decide (x.1 = 127 ∨ 3*x.1+30*x.2 ≤ 229)

def late : List (Nat × Nat) := direct.filter fun x => decide (25 ≤ x.1)

/-- Height 23 only needs the exclusion of its larger remaining count. -/
def onset : List (Nat × Nat) := (23,2) :: late

theorem inventory :
    direct.length = 41 ∧ (direct.map Prod.fst).eraseDups = heights 22 ∧
    late.length = 39 ∧ onset.length = 40 ∧ direct = (23,1) :: onset ∧
    direct.Nodup ∧ onset.Nodup := by
  decide +kernel

theorem member (m e : Nat) : (m,e) ∈ direct ↔
    m ∈ heights 37 ∧ 1 ≤ e ∧ e ≤ 2 ∧ (m = 127 ∨ 3*m+30*e ≤ 229) := by
  simp only [direct,List.mem_filter,WeightChecks.member,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨mem,lo,hi,_⟩,last⟩
    exact ⟨mem,lo,hi,last⟩
  · rintro ⟨mem,lo,hi,last⟩
    exact ⟨⟨mem,lo,hi,by omega⟩,last⟩

/-- Start at either 23 or 25 and check the corresponding sublist. -/
theorem formula (start : Nat) (st : start = 23 ∨ start = 25) :
    (∀ m e, (m,e) ∈ direct → start ≤ m → test (m,e) = true) ↔
    ∀ m, start ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 := by
  constructor
  · intro all
    have through (m : Nat) (ge : start ≤ m) (small : m ≤ 127) (odd : m%2=1) :
        optimum 18 3 m = 12*m-10 := by
      apply (exact_iff m (by omega) odd).mp
      apply (WeightSlice.checkAt (by omega)).mpr
      intro e pos hit
      have cap := WeightSlice.two hit (by omega)
      by_cases low : 3*m+30*e ≤ 229
      · have mem : m ∈ heights 37 := (height 37 m).mpr (.inl ⟨by omega,by omega,odd⟩)
        have d := (member m e).mpr ⟨mem,pos,cap,.inr low⟩
        exact (test_iff m e (by omega)).mp (all _ _ d ge) hit
      have mem : 127 ∈ heights 37 := (height 37 127).mpr (.inr rfl)
      have d := (member 127 e).mpr ⟨mem,pos,cap,.inl rfl⟩
      exact (test_iff 127 e (by decide)).mp (all _ _ d (by omega))
        (reach hit (by omega) small odd (by omega))
    intro m ge odd
    by_cases small : m ≤ 127
    · exact through m ge small odd
    have eq := Anchor18.anchor m (by omega) odd
    have h := through 127 (by omega) (by decide) (by decide)
    omega
  · intro real m e mem high
    obtain ⟨hm,pos,_⟩ := (member m e).mp mem
    have ok := (height 37 m).mp hm
    have eq := real m high (by omega)
    have chk := (exact_iff m (by omega) (by omega)).mpr eq
    exact (test_iff m e (by omega)).mpr ((WeightSlice.checkAt (by omega)).mp chk e pos)

theorem complete : direct.all test = true ↔ tests 37 = true := by
  rw [Anchor18.grid38,← formula 23 (.inl rfl),List.all_eq_true]
  constructor
  · exact fun h m e mem _ => h (m,e) mem
  · rintro h ⟨m,e⟩ mem
    have a := (height 37 m).mp ((member m e).mp mem).1
    exact h m e mem (by omega)

theorem tail : late.all test = true ↔
    ∀ m, 25 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 := by
  rw [← formula 25 (.inr rfl),List.all_eq_true]
  constructor
  · exact fun h m e mem ge => h _ (List.mem_filter.mpr ⟨mem,decide_eq_true ge⟩)
  · rintro h ⟨m,e⟩ mem
    obtain ⟨d,ge⟩ := List.mem_filter.mp mem
    exact h m e d (of_decide_eq_true ge)

theorem periods (two : AnchorMove.Second) (checks : onset.all test = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t := by
  rw [onset,List.all_cons,Bool.and_eq_true] at checks
  exact PeriodForty.periods two (tail.mp checks.2) checks.1 B t lo odd pos even

end Strip.SharpLedger
