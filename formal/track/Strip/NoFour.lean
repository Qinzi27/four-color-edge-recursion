import Strip.RimFive
import Strip.AngleLower
import Strip.CleanBand
import Strip.BoardCheck

/-!
# Excluding the top count using vertical runs and two corner payments

The implication from a charge of at most fourteen to six occupied
vertical edges is independent of colours and of the parity of the height.
-/
namespace Strip.NoFour
open Grid CornerGrid RowLedger ColourRun StandardRun

set_option maxHeartbeats 2200000
variable {w : Board} {T P F : Sites} {m j : Nat}

theorem tracks (L : Incidence.Layout w T P F) (big : 20 ≤ w.length)
    (small : total w T ≤ 14) :
    ∃ r, ∀ i : Fin 6, (r,(triple 6 i).c) ∈ T ∧ (r+1,(triple 6 i).c) ∈ T := by
  have id := RowLedger.identity L
  have large : 72 < countWord w := by omega
  obtain ⟨a,b,p,q,lo,hi,fit,A,B,_,_,eq⟩ := EndTenBudget.trim L big large
  have hit : ∃ y, a ≤ y ∧ y+8+b ≤ w.length ∧ ∀ i, i < 8 → row w T (y+i) = 0 := by
    apply Classical.byContradiction
    intro no
    have bound := WordBound.lengthBound WordBound.ok8 (p := 14) (by decide) (by decide)
      (FeeGrid.safe L large) lo hi fit no
    omega
  obtain ⟨y,s,t,ok⟩ := hit
  have run : Run w T y 8 := by
    refine ⟨by omega,?_⟩
    intro r low high
    have z := ok (r-y) (by omega)
    rwa [Nat.add_sub_of_le low] at z
  have on (r : Nat) (i : Fin 6) (l : y < r) (u : r+1 < y+8) :
      (r,(triple 6 i).c) ∈ T := by
    let G := triple 6 i
    have e := run18 L large run (by decide) r l u (G.c.val+1) (by omega) (by omega)
    rw [if_pos (by have := G.centre; omega)] at e
    exact (present L.core.nd r G.c).mp e
  exact ⟨y+1,fun i => ⟨on _ i (by omega) (by omega),on _ i (by omega) (by omega)⟩⟩

def Ten := ∀ {w : Board} {T P F : Sites}, Incidence.Layout w T P F →
     ∀ r, (∀ i : Fin 6, (r,(triple 6 i).c) ∈ T ∧ (r+1,(triple 6 i).c) ∈ T) →
     10 ≤ (P.map (fun z => (Angles.bends T z).length)).sum

def Five := ∀ {w : Board} {T P F : Sites}, Incidence.Layout w T P F →
     20 ≤ w.length → 72 < countWord w → total w T ≤ 14 →
     5 ≤ (T.filter (Corners.rim w)).length + 2*(F.length-T.length)

theorem ten : Ten := fun L r z => AngleLower.lower L ⟨r,z⟩

theorem five : Five := RimFive.five

theorem cost (L : Incidence.Layout w T P F) (big : 20 ≤ w.length) :
    17 ≤ total w T := by
  have id := RowLedger.identity L
  by_cases high : 15 ≤ total w T
  · omega
  obtain ⟨r,z⟩ := tracks L big (by omega)
  have a := ten L r z
  have b := five L big (by omega) (by omega)
  have e := sum_eq L
  rw [Angles.cost L.core (fun q h => (L.marks q).mp h) F] at e
  omega

theorem upper (pos : 0 < j) (big : 20 ≤ m) :
    optimum 18 j m + 5 ≤ 12*m := by
  obtain ⟨w,len,h,count⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  by_cases low : countWord w ≤ 2
  · omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have a := cost L (by omega)
  have b := RowLedger.identity L
  omega

theorem fewer (pos : 0 < j) (big : 20 ≤ m) (lo : Nat) :
    BoardCheck.empty 18 j m lo (12*m-5) = true ↔
      BoardCheck.empty 18 j m lo (12*m-4) = true := by
  rw [BoardCheck.empty_iff, BoardCheck.empty_iff]
  constructor
  · intro h p l _ real
    have b := (optimum_spec 18 j m (by decide) pos (by omega)).2 _ real
    have a := upper pos big
    exact h p l (by omega) real
  · intro h p l hi
    exact h p l (by omega)

/-- At height 121 the count 1448 is impossible in any positive palette budget. -/
theorem last (pos : 0 < j) : BoardCheck.empty 18 j 121 1448 1448 = true := by
  rw [BoardCheck.empty_iff]
  intro p l _ real
  have a := upper pos (m := 121) (by decide)
  have b := (optimum_spec 18 j 121 (by decide) pos (by decide)).2 _ real
  omega

end Strip.NoFour
