import Strip.BoardCheck
import Strip.CleanBand
import Strip.FiniteTail

/-!
# Width eighteen: the exact finite instances and the remaining edits

The Boolean checks range over actual boards. In particular no claim
about their values is inferred from the number of scan states.
-/
namespace Strip.AnchorCheck
open Grid Widths Upper Concrete CornerGrid

set_option maxHeartbeats 2000000

/-- The six candidates for a violation. Inclusive on both sides. -/
def check (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-4)

def heights (r : Nat) := ((List.range r).map (fun i => 23+2*i)) ++ [127]

def tests (r : Nat) := (heights r).all check

theorem inventory :
    (heights 37).length = 38 ∧ (heights 27).length = 28 ∧
    (heights 37).Nodup ∧ (heights 27).Nodup ∧
    (heights 37).all (fun m => decide (23 ≤ m ∧ m%2=1)) = true ∧
    (heights 27).all (fun m => decide (m ∈ heights 37)) = true := by
  decide +kernel

theorem height (r m : Nat) :
    m ∈ heights r ↔ (23 ≤ m ∧ m < 23+2*r ∧ m%2=1) ∨ m=127 := by
  simp only [heights,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,rfl⟩|rfl) <;> omega
  · rintro (⟨lo,hi,odd⟩|e)
    · exact .inl ⟨(m-23)/2,by omega,by omega⟩
    · exact .inr e

theorem bracket (m : Nat) (ge : 23 ≤ m) (odd : m%2=1) :
    12*m-10 ≤ optimum 18 3 m ∧ optimum 18 3 m ≤ 12*m-4 := by
  have lo := (Lower.all18 m (by omega) odd).2
  have hi := CornerSum.upper 3 m (by decide) (by omega)
  unfold three18 bonus18 at lo
  repeat' first | omega | split at lo

/-- This is an equivalence, including the case of equality at the cap. -/
theorem check_iff (m : Nat) (ge : 23 ≤ m) :
    check m = true ↔ optimum 18 3 m + 10 ≤ 12*m := by
  rw [check,BoardCheck.empty_iff]
  obtain ⟨hit,best⟩ := optimum_spec 18 3 m (by decide) (by decide) (by omega)
  have hi := CornerSum.upper 3 m (by decide) (by omega)
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro gt
    exact h _ (by omega) (by omega) hit
  · intro bound p low _ real
    have r := best p real
    omega

theorem exact_iff (m : Nat) (ge : 23 ≤ m) (odd : m%2=1) :
    check m = true ↔ optimum 18 3 m = 12*m-10 := by
  have lo := (bracket m ge odd).1
  rw [check_iff m ge]
  omega

theorem tests_iff (r : Nat) : tests r = true ↔
    ∀ m ∈ heights r, optimum 18 3 m = 12*m-10 := by
  rw [tests,List.all_eq_true]
  constructor
  · intro h m hm
    have a := (height r m).mp hm
    exact (exact_iff m (by omega) (by omega)).mp (h m hm)
  · intro h m hm
    have a := (height r m).mp hm
    exact (exact_iff m (by omega) (by omega)).mpr (h m hm)

theorem all38 (m : Nat) (hm : m ∈ heights 37) :
    12*m-10 ≤ optimum 18 3 m ∧ optimum 18 3 m ≤ 12*m-4 := by
  have a := (height 37 m).mp hm
  exact bracket m (by omega) (by omega)

theorem fewer (h : tests 37 = true) : tests 27 = true := by
  refine (tests_iff _).mpr (fun m hm => (tests_iff _).mp h m ?_)
  exact (height 37 m).mpr (by have a := (height 27 m).mp hm; omega)

end Strip.AnchorCheck
