import Strip.Block29
import Strip.ShortCap
import Strip.SeventyThree

/-!
# Omitting the five highest counts 326 through 330 at height 29

A candidate from 328 to 330 has deficit at most 8. Replacing one end
by the seven-row piece adds a deficit of 51. This puts the new count
between 311 and 313.

If either 326 or 327 were optimal, its deficit would be 14 or 11. The
localized piece has length at most 18 or 15, respectively. Splicing
two copies would realize 412 pins at height 37 or 346 at height 31.
Both values already occur in the other tests.
-/
namespace Strip.SixtyEight
open Grid TwoSmall Upper

def run (m : Nat) := if m = 29 then
    BoardCheck.empty 18 2 29 311 325
  else SeventyThree.run m

def tests := Ten.remaining.all run

def size (m : Nat) := if m = 29 then (325-311+1)
  else SeventyThree.ceiling m - target m

theorem inventory :
    Ten.remaining.map size = [5,15,4,12,2,10,8,6,4,2] ∧
    (Ten.remaining.map size).sum = 68 := by decide +kernel

private theorem end29 (ok : tests = true) :
    ∀ p, 311 ≤ p → p ≤ 325 → ¬ attained 18 2 29 p := by
  have x := List.all_eq_true.mp ok 29 (by decide +kernel)
  rw [run,if_pos rfl,BoardCheck.empty_iff] at x
  exact x

/-- Use the seven-row witness to shift high counts into the low range.
Both ends fit with room to spare since the extracted end has length at
most twelve and is a multiple of three. -/
theorem capHigh (low : Block29.Low) : optimum 18 2 29 ≤ 327 := by
  have cap := Eighteen.ceiling 29 (by decide) (by decide)
  obtain ⟨w,len,real,weight⟩ := (optimum_spec 18 2 29 (by decide) (by decide) (by decide)).1
  apply Nat.le_of_not_gt
  intro high
  let d := 992-3*countWord w
  have score : d+3*countWord w=992 := by unfold d; omega
  have small : d ≤ 8 := by omega
  have many : 2 < countWord w := by omega
  obtain ⟨T,K⟩ := Strip.Core.extract real many
  obtain ⟨h,p,a,fit,remd,bill⟩ := Block29.localize low real len many K score (by omega)
  have upper := CapGap.floor a
  have hit := CapGap.splice a ShortCap.piece ((21-h)/3)
  rw [show h+1+7+3*((21-h)/3)=29 by omega] at hit
  exact low _ (by omega) (by omega) hit

/-- The height-29 estimate only needs fifteen tests at this height
and one exact count each at heights 31 and 37. -/
theorem bound29From
    (lo : ∀ p, 311 ≤ p → p ≤ 325 → ¬ attained 18 2 29 p)
    (no31 : ¬ attained 18 2 31 346) (no37 : ¬ attained 18 2 37 412) :
    optimum 18 2 29 ≤ 310 := by
  have low : Block29.Low := fun p l u => lo p l (by omega)
  have good := (optimum_spec 18 2 29 (by decide) (by decide) (by decide)).1
  apply Nat.le_of_not_gt
  intro high
  have a : 326 ≤ optimum 18 2 29 := by
    apply Nat.le_of_not_gt
    exact fun small => lo _ high (by omega) good
  have b := capHigh low
  rcases (show optimum 18 2 29 = 326 ∨ optimum 18 2 29 = 327 by omega) with e|e
  · obtain ⟨q,hit,eq⟩ := Block29.reflect (d:=14) low (by omega) (by decide)
      37 (by decide) (by decide)
    rw [show q=412 by omega] at hit
    exact no37 hit
  · obtain ⟨q,hit,eq⟩ := Block29.reflect (d:=11) low (by omega) (by decide)
      31 (by decide) (by decide)
    rw [show q=346 by omega] at hit
    exact no31 hit

theorem bound29 (ok : tests = true) : optimum 18 2 29 ≤ 310 := by
  apply bound29From (end29 ok)
  · have x := List.all_eq_true.mp ok 31 (by decide +kernel)
    rw [run,if_neg (by decide),SeventyThree.run,BoardCheck.empty_iff] at x
    exact x _ (by decide +kernel) (by decide +kernel)
  · have x := List.all_eq_true.mp ok 37 (by decide +kernel)
    rw [run,if_neg (by decide),SeventyThree.run,BoardCheck.empty_iff] at x
    exact x _ (by decide +kernel) (by decide +kernel)

theorem reduce : tests = true ↔ SeventyThree.tests = true := by
  constructor
  · intro ok
    apply List.all_eq_true.mpr
    intro m mem
    by_cases y : m = 29
    · subst m
      rw [SeventyThree.run, BoardCheck.empty_iff]
      intro p l _ hit
      have best := (optimum_spec 18 2 29 (by decide) (by decide) (by decide)).2 _ hit
      have limit := bound29 ok
      change 311 ≤ p at l
      omega
    · simpa only [run,if_neg y] using List.all_eq_true.mp ok m mem
  · intro ok
    apply List.all_eq_true.mpr
    intro m mem
    have x := List.all_eq_true.mp ok m mem
    rw [run]
    split
    · subst m
      rw [SeventyThree.run, BoardCheck.empty_iff] at x
      rw [BoardCheck.empty_iff]
      change ∀ p, 311 ≤ p → p ≤ 330 → ¬ attained 18 2 29 p at x
      exact fun p l u => x p l (by omega)
    · exact x

theorem exact : tests = true ↔ AnchorMove.Second := reduce.trans SeventyThree.exact

end Strip.SixtyEight
