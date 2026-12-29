import Strip.CrossCap
import Strip.Plateau

/-!
# Propagating a violation at a specified weight

The larger the excess e over the lower family, the smaller the available
row budget. Keeping e in the eight-row estimate saves individual weight
tests, including at heights below the uniform insertion threshold.
-/
namespace Strip.WeightSlice
open Grid CornerGrid RowLedger EndBudget BandBudget ColourRun AnchorCheck
set_option maxHeartbeats 2400000

variable {m e : Nat} {w : Board}

theorem find (h : (rect 18 3).minimal w) (large : 23 ≤ w.length)
    (weight : countWord w + 10 = 12*w.length + e)
    (enough : 172 < 2*w.length + 21*e) : CleanBand.Found w 8 := by
  have many : 72 < countWord w := by omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  obtain ⟨a,i,p⟩ := choose L (by omega) many false
  obtain ⟨b,j,q⟩ := choose L (by omega) many true
  change 6 + a/8 ≤ tally (row w T) 0 a at p
  change 6 + b/8 ≤ tally (row w T) (w.length-b) b at q
  have totalEq : total w T = tally (row w T) 0 w.length := by simp [tally,total]
  rw [show tally (row w T) 0 w.length =
        tally (row w T) 0 (a+(w.length-a-b)+b) from congrArg _ (by omega),
      add,add,show 0+(a+(w.length-a-b)) = w.length-b by omega,Nat.zero_add] at totalEq
  have id := RowLedger.identity L
  have clean : ∃ y, a ≤ y ∧ y+8+b ≤ w.length ∧ ∀ i, i < 8 → row w T (y+i) = 0 := by
    apply Classical.byContradiction
    intro no
    have bound := WordBound.lengthBound WordBound.ok8 (p:=14) (by decide) (by decide)
      (FeeGrid.safe L (by omega)) (by omega) (by omega) (by omega) no
    change 2*(w.length-a-b) ≤ 7*tally (row w T) a (w.length-a-b) + 14 at bound
    omega
  obtain ⟨y,lo,hi,zero⟩ := clean
  have run : StandardRun.Run w T y 8 := by
    refine ⟨by omega,?_⟩
    intro r ge lt
    have ok := zero (r-y) (by omega)
    rwa [Nat.add_sub_of_le ge] at ok
  obtain ⟨D,W⟩ := extract18 h L many run (by decide)
  exact ⟨T,P,F,y,D,L,by omega,by omega,band18 h L many run (by decide),W⟩

/-- The counterexample is a real minimal conflict, with an exact pin count. -/
def Hit (m e : Nat) : Prop :=
  ∃ w : Board, w.length = m ∧ (rect 18 3).minimal w ∧ countWord w + 10 = 12*m + e

theorem step (h : Hit m e) (large : 23 ≤ m) (enough : 172 < 2*m + 21*e) :
    Hit (m+2) e := by
  obtain ⟨w,len,real,num⟩ := h
  obtain ⟨u,s,p,q,A,eq,around⟩ := TurnEdit.locate (find (e:=e) real (by omega) (by omega) (by omega))
  subst w
  obtain ⟨size,wt⟩ := TurnEdit.sizes A u s
  exact ⟨u ++ p :: q :: p :: s,by omega,TurnEdit.insert A real around (by omega),by omega⟩

theorem reach (h : Hit m e) (ge : 23 ≤ m) (small : m ≤ 127) (odd : m%2=1)
    (enough : 172 < 2*m + 21*e) : Hit 127 e := by
  induction d : 127-m using Nat.strongRecOn generalizing m with
  | ind d ih =>
    by_cases eq : m = 127
    · exact eq ▸ h
    exact ih (127-(m+2)) (by omega) (step h ge enough) (by omega) (by omega) (by omega) (by omega) rfl

theorem two (h : Hit m e) (ge : 23 ≤ m) : e ≤ 2 := by
  obtain ⟨w,len,ok,num⟩ := h
  have upper := CrossCap.upper m (by omega)
  have le := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _
    ⟨w,len,ok,rfl⟩
  omega

theorem checkAt (ge : 23 ≤ m) :
    check m = true ↔ ∀ e, 1 ≤ e → ¬ Hit m e := by
  rw [check_iff _ ge]
  obtain ⟨⟨w,len,h,num⟩,best⟩ := optimum_spec 18 3 m (by decide) (by decide) (by omega)
  constructor
  · rintro cap e pos ⟨v,l,ok,k⟩
    have a := best _ ⟨v,l,ok,rfl⟩
    omega
  · intro no
    apply Nat.le_of_not_gt
    intro high
    exact no (countWord w+10-12*m) (by omega) ⟨w,len,h,by omega⟩

end Strip.WeightSlice
