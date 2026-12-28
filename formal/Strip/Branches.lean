import Strip.Acyclic
import Strip.Connected

/-!
# Separating the branches at a critical cell

First turn a walk into a path by erasing loops as each new endpoint is
processed. A path between two distinct neighbours avoiding the deleted
cell would then close to a simple cycle through that cell.
-/

namespace Strip.Branches

open Grid Prune Core Connected

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}

/-- An injective walk with k edges, indexed from zero through k. -/
def Simple (T : List (Cell n)) (a b : Cell n) : Prop :=
  ∃ (f : Nat → Cell n) (k : Nat), f 0 = a ∧ f k = b ∧
    (∀ i, i ≤ k → f i ∈ T) ∧
    (∀ i j, i ≤ k → j ≤ k → f i = f j → i = j) ∧
    (∀ i, i < k → Touch (f i) (f (i+1)))

/-- If y is already present, truncate there. Otherwise append y. -/
private theorem extend {a x y : Cell n} (path : Simple T a x)
    (hy : y ∈ T) (adj : Touch x y) : Simple T a y := by
  obtain ⟨f, k, start, finish, nodes, inj, edges⟩ := path
  by_cases seen : ∃ i, i ≤ k ∧ f i = y
  · obtain ⟨i, hi, eq⟩ := seen
    exact ⟨f, i, start, eq, fun j hj => nodes j (by omega),
      fun j l hj hl => inj j l (by omega) (by omega), fun j hj => edges j (by omega)⟩
  let g : Nat → Cell n := fun i => if i ≤ k then f i else y
  have keep (i : Nat) (hi : i ≤ k) : g i = f i := if_pos hi
  have last : g (k+1) = y := if_neg (by omega)
  have fresh (i : Nat) (hi : i ≤ k) : g i ≠ g (k+1) := by
    rw [keep i hi, last]
    exact fun eq => seen ⟨i, hi, eq⟩
  refine ⟨g, k+1, (keep 0 (Nat.zero_le k)).trans start, last, ?_, ?_, ?_⟩
  · intro i hi
    by_cases old : i ≤ k
    · rw [keep i old]
      exact nodes i old
    · rw [show i = k+1 by omega, last]
      exact hy
  · intro i j hi hj eq
    by_cases il : i ≤ k
    · by_cases jl : j ≤ k
      · rw [keep i il, keep j jl] at eq
        exact inj i j il jl eq
      · rw [show j = k+1 by omega] at eq
        exact False.elim (fresh i il eq)
    · by_cases jl : j ≤ k
      · rw [show i = k+1 by omega] at eq
        exact False.elim (fresh j jl eq.symm)
      · omega
  · intro i hi
    by_cases old : i < k
    · rw [keep i (by omega), keep (i+1) (by omega)]
      exact edges i old
    · rw [show i = k by omega, keep k (Nat.le_refl k), finish, last]
      exact adj

theorem simple {a b : Cell n} (walk : Reach T a b) : Simple T a b := by
  induction walk with
  | stay ha =>
    refine ⟨fun _ => a, 0, rfl, rfl, fun _ _ => ha, ?_, ?_⟩
    · intro i j hi hj _
      omega
    · intro i hi
      omega
  | step _ hy adj ih => exact extend ih hy adj

/-- In the grid induced by T with x removed, two distinct neighbours
of x belong to different components. -/
theorem separate (K : Critical w T) {x u v : Cell n} (hx : x ∈ T)
    (xu : Touch x u) (xv : Touch x v) (ne : u ≠ v) :
    ¬ Reach (T.erase x) u v := by
  intro walk
  obtain ⟨f, k, start, finish, nodes, inj, edges⟩ := simple walk
  have pos : 0 < k := by
    by_cases eq : k = 0
    · apply False.elim
      apply ne
      rw [← start, ← finish, eq]
    · omega
  have spec := (erase_info K.nd hx).2.2
  exact Acyclic.noCycle K (x := x) (f := f) (k := k) pos hx
    (fun i hi => ((spec (f i)).mp (nodes i hi)).1)
    (fun i hi => ((spec (f i)).mp (nodes i hi)).2)
    inj (by rw [start]; exact xu) (by rw [finish]; exact xv) edges

/-- The component containing u is closed under every edge still present
after deleting x, and u is its only cell touching x. -/
theorem branch (K : Critical w T) {x u : Cell n} (hx : x ∈ T)
    (hu : u ∈ T) (xu : Touch x u) :
    ∃ Q : Cell n → Prop, Q u ∧ (∀ p, Q p → p ∈ T.erase x) ∧
      (∀ p q, Q p → q ∈ T.erase x → Touch p q → Q q) ∧
      (∀ v, Touch x v → Q v → v = u) := by
  have mem := ((erase_info K.nd hx).2.2 u).mpr ⟨hu, Ne.symm (Core.apart xu)⟩
  refine ⟨Reach (T.erase x) u, .stay mem, ?_, ?_, ?_⟩
  · intro p walk
    cases walk with
    | stay root => exact root
    | step _ endMem _ => exact endMem
  · intro p q walk hq adj
    exact .step walk hq adj
  · intro v xv walk
    by_cases eq : v = u
    · exact eq
    · exact False.elim (separate K hx xu xv (Ne.symm eq) walk)

end Strip.Branches
