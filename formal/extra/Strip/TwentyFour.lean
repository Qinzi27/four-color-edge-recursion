import Strip.ShortConclusion
import Strip.EndTenBudget

/-!
# Sharper endpoint penalties and a 24-height certificate

The endpoint bounds control both the last possible early violation
and the threshold for contraction. The tests are reference predicates
on the original grids. Their numerical values remain to be certified.
-/
namespace Strip.TwentyFour
open Grid Widths Upper Concrete CornerGrid RowLedger ColourRun StandardRun AnchorCheck
  ShortRows ShortTransfer

set_option maxHeartbeats 2400000
variable {w : Board} {T P F : Sites} {m : Nat}

theorem narrow (h : (rect 18 3).minimal w) (big : 23 ≤ w.length)
    (over : 12*w.length < countWord w+10) (next : check (w.length+2) = true) :
    2*w.length + 21*(countWord w+10-12*w.length) ≤ 158 := by
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have absent := LastFailure.noRun h big over next L
  obtain ⟨a,b,p,q,lo,hi,fit,A,B,_,_,eq⟩ := EndTenBudget.trim L (by omega) (by omega)
  have bound := WordBound.lengthBound WordBound.ok8 (p := 14) (by decide) (by decide)
    (FeeGrid.safe L (by omega)) lo hi fit (by
      rintro ⟨y,lo,hi,ok⟩
      refine absent ⟨y,by omega,by omega,by omega,?_⟩
      intro r low high
      have z := ok (r-y) (by omega)
      rwa [Nat.add_sub_of_le low] at z)
  have id := RowLedger.identity L
  omega

theorem interval (h : (rect 18 3).minimal w) (big : 125 < w.length)
    (over : 12*w.length < countWord w+10) : CleanBand.Found w 17 := by
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  obtain ⟨a,b,p,q,lo,hi,fit,_,_,A,B,eq⟩ := EndTenBudget.trim L (by omega) (by omega)
  have hit : ∃ y, a ≤ y ∧ y+17+b ≤ w.length ∧ ∀ i, i < 17 → row w T (y+i) = 0 := by
    apply Classical.byContradiction
    intro no
    have bound := WordBound.lengthBound WordBound.ok17 (p := 48) (by decide) (by decide)
      (FeeGrid.safe L (by omega)) lo hi fit no
    have id := RowLedger.identity L
    omega
  obtain ⟨y,s,t,ok⟩ := hit
  have run : Run w T y 17 := by
    refine ⟨by omega,?_⟩
    intro r low high
    have z := ok (r-y) (by omega)
    rwa [Nat.add_sub_of_le low] at z
  obtain ⟨D,W⟩ := extract18 h L (by omega) run (by omega)
  exact ⟨T,P,F,y,D,L,by omega,by omega,band18 h L (by omega) run (by omega),W⟩

theorem shrink (h : (rect 18 3).minimal w) (tall : 125 < w.length)
    (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length+2 = w.length ∧
      countWord v + 24 = countWord w := by
  obtain ⟨T,P,F,y,D,L,_,_,B,W⟩ := interval h tall over
  obtain ⟨k,K⟩ := shorten W
  obtain ⟨u,t,eq,len,_⟩ := ShortWalk.shape B W
  have old : (rect 18 3).minimal (u ++ before D y ++ t) := eq ▸ h
  have sz := ShortWalk.sizes W K u t
  have new : (rect 18 3).minimal (u ++ after D y k ++ t) := by
    refine ShortOutside.minimal old (ShortWalk.transfer W K) (ShortWalk.budget B W K eq) ?_
    intro no p c pin lo hi
    have width : (after D y k).length = 13 := size _ _ _
    exact ShortRelease.internal B W K eq len no p c pin (by omega) (by omega)
  exact ⟨_,new,sz.1.trans (congrArg List.length eq.symm),
    sz.2.trans (congrArg countWord eq.symm)⟩

theorem stable (m : Nat) (ge : 125 ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 := by
  apply Nat.le_antisymm _ (Plateau.step m (by omega) odd)
  have lo := (bracket m (by omega) odd).1
  by_cases base : optimum 18 3 (m+2) + 10 ≤ 12*(m+2)
  · omega
  obtain ⟨v,len,h,val⟩ := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).1
  obtain ⟨u,g,e,a⟩ := shrink h (by omega) (by omega)
  have b := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _
    ⟨u,by omega,g,rfl⟩
  omega

def list24 := ((List.range 23).map (fun i => 23+2*i)) ++ [125]

def width (m : Nat) := if m = 125 then 6 else (158-2*m)/21

def test (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-10+width m)

def all := list24.all test

theorem inventory : list24.length = 24 ∧ list24.Nodup ∧
    (list24.map width).sum = 70 ∧
    list24.all (fun m => decide (1 ≤ width m ∧ width m ≤ 6)) = true := by
  decide +kernel

theorem height (m : Nat) :
    m ∈ list24 ↔ (23 ≤ m ∧ m ≤ 67 ∧ m%2=1) ∨ m=125 := by
  simp only [list24,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,rfl⟩|rfl) <;> omega
  · rintro (⟨lo,hi,odd⟩|e)
    · exact .inl ⟨(m-23)/2,by omega,by omega⟩
    · exact .inr e

theorem step (ge : 23 ≤ m) (early : m < 125) (odd : m%2=1)
    (now : all = true) (next : check (m+2) = true) : check m = true := by
  rw [check_iff _ ge]
  apply Nat.le_of_not_gt
  intro above
  obtain ⟨v,len,h,count⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  have n := narrow h (by omega) (by omega) (by rwa [len])
  have cur := List.all_eq_true.mp now m ((height m).mpr (by omega))
  rw [test,BoardCheck.empty_iff] at cur
  refine cur (countWord v) (by omega) ?_ ⟨v,len,h,rfl⟩
  unfold width
  split <;> omega

theorem through (now : all = true) (ge : 23 ≤ m) (small : m ≤ 125)
    (odd : m%2=1) : check m = true := by
  suffices aux : ∀ d n, 125-n=d → 23 ≤ n → n ≤ 125 → n%2=1 → check n = true by
    exact aux _ _ rfl ge small odd
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n dist lo hi par
    by_cases eq : n = 125
    · subst n
      exact List.all_eq_true.mp now 125 ((height _).mpr (.inr rfl))
    · exact step lo (by omega) par now
        (ih (d-2) (by omega) (n+2) (by omega) (by omega) (by omega) (by omega))

theorem compact : all = true ↔
    ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 := by
  constructor
  · intro h
    apply ShortConclusion.compact.mp
    apply (tests_iff _).mpr
    intro m mem
    have a := (AnchorCheck.height _ _).mp mem
    by_cases early : m ≤ 125
    · exact (exact_iff _ (by omega) (by omega)).mp
        (through h (by omega) early (by omega))
    · have p := stable 125 (by decide) (by decide)
      have q := (exact_iff 125 (by decide) (by decide)).mp
        (through h (by decide) (by decide) (by decide))
      have : m = 125+2 := by omega
      rw [this,p,q]
  · intro h
    apply List.all_eq_true.mpr
    intro n mem
    have z := (height _).mp mem
    have cap := h n (by omega) (by omega)
    rw [test,BoardCheck.empty_iff]
    intro p low _ real
    have b := (optimum_spec 18 3 n (by decide) (by decide) (by omega)).2 _ real
    omega

theorem iff38 : all = true ↔ tests 37 = true :=
  (compact).trans ShortConclusion.original.symm

theorem reduction : AnchorMove.Second ∧ all = true ↔ FiniteTail.Formulas := by
  rw [← ShortConclusion.reduction,ShortConclusion.compact,compact]

theorem periods (two : AnchorMove.Second) (three : all = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  ShortConclusion.periods two (fewer ((iff38).mp three)) B t lo odd pos even

end Strip.TwentyFour
