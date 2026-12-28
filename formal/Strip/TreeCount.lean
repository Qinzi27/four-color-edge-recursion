import Strip.Branches

/-!
# Counting the incidences of a critical tree

Fix a root r. Direct x towards y when x touches y and r can reach y
with x deleted. Exactly one direction works on each edge. Every non-root
vertex has exactly one outgoing edge, while the root has none.
-/

namespace Strip.TreeCount

open Grid Prune Core Connected

variable {n : Nat} {w : List (Pins n)} {T S : List (Cell n)}
    {r x y z : Cell n}

def adjacent (x y : Cell n) : Bool :=
  letI : Decidable (Touch x y) := by unfold Touch Forward; infer_instance
  decide (Touch x y)

theorem adjacent_iff (x y : Cell n) : adjacent x y = true ↔ Touch x y := by
  letI : Decidable (Touch x y) := by unfold Touch Forward; infer_instance
  change decide (Touch x y) = true ↔ Touch x y
  simp

def degree (T : List (Cell n)) (x : Cell n) : Nat :=
  (T.filter (adjacent x)).length

/-- The sum counts both incidences of each grid edge inside T. -/
def edges (T : List (Cell n)) : Nat := (T.map (degree T)).sum

private theorem endpoint (p : Reach S r x) : x ∈ S := by
  cases p with
  | stay h => exact h
  | step _ h _ => exact h

private theorem prepend (p : Reach S x y) (q : Reach S r x) : Reach S r y := by
  induction p with
  | stay _ => exact q
  | step _ h adj ih => exact .step ih h adj

private theorem reverseWalk (p : Reach S x y) : Reach S y x := by
  induction p with
  | stay h => exact .stay h
  | step prev h adj ih =>
    exact prepend ih (.step (.stay h) (endpoint prev) (Core.flip adj))

private theorem keep (K : Critical w T) (hx : x ∈ T) (hy : y ∈ T)
    (ne : y ≠ x) : y ∈ T.erase x :=
  ((erase_info K.nd hx).2.2 y).mpr ⟨hy, ne⟩

private theorem away (K : Critical w T) (hx : x ∈ T)
    (hy : y ∈ T.erase x) : y ≠ x :=
  (((erase_info K.nd hx).2.2 y).mp hy).2

/-- Stop just before visiting x for the first time on a walk inside S. -/
private theorem enter (K : Critical w T) (hx : x ∈ T) (ne : r ≠ x)
    (sub : ∀ v, v ∈ S → v ∈ T) (p : Reach S r x) :
    ∃ y ∈ S, Touch x y ∧ Reach (T.erase x) r y := by
  have follow (v : Cell n) (path : Reach S r v) :
      (∃ y ∈ S, Touch x y ∧ Reach (T.erase x) r y) ∨ Reach (T.erase x) r v := by
    induction path with
    | stay hr => exact .inr (.stay (keep K hx (sub r hr) ne))
    | @step u v prev hv adj ih =>
      rcases ih with donePath | trail
      · exact .inl donePath
      by_cases hit : v = x
      · subst v
        exact .inl ⟨u, endpoint prev, Core.flip adj, trail⟩
      · exact .inr (.step trail (keep K hx (sub v hv) hit) adj)
  exact (follow x p).resolve_right (fun trail => away K hx (endpoint trail) rfl)

/-- Only one neighbour of x lies in the branch containing r. -/
private theorem unique (K : Critical w T) (hx : x ∈ T)
    (xy : Touch x y) (xz : Touch x z)
    (p : Reach (T.erase x) r y) (q : Reach (T.erase x) r z) : y = z := by
  apply Classical.byContradiction
  intro ne
  exact Branches.separate K hx xy xz ne (prepend q (reverseWalk p))

/-- For adjacent x and y the root reaches exactly one endpoint while
avoiding the other. -/
theorem orientation (K : Critical w T) (hr : r ∈ T) (hx : x ∈ T)
    (hy : y ∈ T) (adj : Touch x y) :
    Reach (T.erase x) r y ↔ ¬ Reach (T.erase y) r x := by
  constructor
  · intro p q
    have sub (v : Cell n) (hv : v ∈ T.erase y) : v ∈ T :=
      (((erase_info K.nd hy).2.2 v).mp hv).1
    have ne := away K hx (endpoint (reverseWalk p))
    obtain ⟨z, hz, xz, trail⟩ := enter K hx ne sub q
    exact away K hy hz (unique K hx xz adj trail p)
  · intro noY
    apply Classical.byContradiction
    intro noX
    have pair (v : Cell n) (left : v ≠ x → Reach (T.erase x) r v)
        (right : v ≠ y → Reach (T.erase y) r v) :
        Reach (T.erase x) r v ∧ Reach (T.erase y) r v := by
      by_cases ex : v = x
      · subst v
        exact False.elim (noY (right (Core.apart adj)))
      by_cases ey : v = y
      · subst v
        exact False.elim (noX (left (Ne.symm (Core.apart adj))))
      exact ⟨left ex, right ey⟩
    have both (v : Cell n) (p : Reach T r v) :
        Reach (T.erase x) r v ∧ Reach (T.erase y) r v := by
      induction p with
      | stay h =>
        exact pair r (fun e => .stay (keep K hx h e)) (fun e => .stay (keep K hy h e))
      | step _ h t ih =>
        exact pair _ (fun e => .step ih.1 (keep K hx h e) t)
          (fun e => .step ih.2 (keep K hy h e) t)
    exact noX (both y (reachable K hr hy)).1

/-! Elementary finite sums, with no ordering assumptions on the cells. -/

private def total (s : List (Cell n)) (f : Cell n → Nat) : Nat := (s.map f).sum

private theorem head (a : Cell n) (s : List (Cell n)) (f : Cell n → Nat) :
    total (a :: s) f = f a + total s f := by
  simp only [total, List.map_cons, List.sum_cons]

private theorem add (s : List (Cell n)) (f g : Cell n → Nat) :
    total s (fun v => f v + g v) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [head, head, head, ih]
    omega

private theorem agree (s : List (Cell n)) (f g : Cell n → Nat)
    (h : ∀ v, v ∈ s → f v = g v) : total s f = total s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [head, head, h a (List.mem_cons.mpr (.inl rfl)),
      ih (fun v hv => h v (List.mem_cons.mpr (.inr hv)))]

private theorem zero (s : List (Cell n)) : total s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [head, ih]

private theorem ones (s : List (Cell n)) : total s (fun _ => 1) = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [head, ih, List.length_cons]
    omega

private theorem single (nd : S.Nodup) (hr : r ∈ S) :
    total S (fun v => if v = r then 1 else 0) = 1 := by
  induction S with
  | nil => simp at hr
  | cons a s ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [head]
    by_cases e : a = r
    · subst a
      have z := agree s (fun v => if v = r then 1 else 0) (fun _ => 0)
        (fun v hv => if_neg (show v ≠ r from fun eq => fresh (eq ▸ hv)))
      rw [if_pos rfl, z, zero]
    · rw [if_neg e, ih tail ((List.mem_cons.mp hr).resolve_left (Ne.symm e))]

private theorem swap (s t : List (Cell n)) (f : Cell n → Cell n → Nat) :
    total s (fun v => total t (f v)) =
      total t (fun u => total s (fun v => f v u)) := by
  induction s with
  | nil =>
    change 0 = total t (fun _ => 0)
    exact (zero t).symm
  | cons a s ih =>
    rw [head, ih, ← add]
    apply agree
    intro v _
    rw [head]

private theorem filtered (s : List (Cell n)) (test : Cell n → Bool) :
    (s.filter test).length = total s (fun v => if test v then 1 else 0) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [head]
    cases h : test a <;> simp [List.filter, h, ih, Nat.add_comm]

/-- Count the incidences between two lists from either side. -/
theorem exchange (T P : List (Cell n)) :
    (T.map (degree P)).sum = (P.map (degree T)).sum := by
  let e : Cell n → Cell n → Nat := fun x y => if adjacent x y then 1 else 0
  have count (s t : List (Cell n)) :
      (s.map (degree t)).sum = total s (fun x => total t (e x)) :=
    agree s (degree t) (fun x => total t (e x)) (fun x _ => filtered t (adjacent x))
  rw [count T P, count P T, swap T P e]
  apply agree
  intro y _
  apply agree
  intro x _
  by_cases adj : Touch x y
  · exact (show e x y = 1 from if_pos ((adjacent_iff x y).mpr adj)).trans
      (show e y x = 1 from if_pos ((adjacent_iff y x).mpr (Core.flip adj))).symm
  · have a : ¬ adjacent x y = true := fun h => adj ((adjacent_iff x y).mp h)
    have b : ¬ adjacent y x = true := fun h => adj (Core.flip ((adjacent_iff y x).mp h))
    exact (show e x y = 0 from if_neg a).trans (show e y x = 0 from if_neg b).symm

/-- Orient the tree and count once by tails and once by heads. -/
theorem twice (K : Critical w T) (ne : T ≠ []) : edges T + 2 = 2 * T.length := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r ∈ T := by
    cases T with
    | nil => exact False.elim (ne rfl)
    | cons a t => exact ⟨a, List.mem_cons.mpr (.inl rfl)⟩
  let link : Cell n → Cell n → Prop :=
    fun x y => Touch x y ∧ Reach (T.erase x) r y
  let f : Cell n → Cell n → Nat := fun x y => if link x y then 1 else 0
  have out (x : Cell n) (hx : x ∈ T) :
      total T (f x) + (if x = r then 1 else 0) = 1 := by
    by_cases eq : x = r
    · subst x
      have z := agree T (f r) (fun _ => 0) (fun y _ => by
        have miss : ¬ link r y := fun l => away K hr (endpoint (reverseWalk l.2)) rfl
        exact if_neg miss)
      rw [z, zero, if_pos rfl]
    · obtain ⟨y, hy, adj, path⟩ :=
        enter (S := T) K hx (Ne.symm eq) (fun _ h => h) (reachable K hr hx)
      have row := agree T (f x) (fun v => if v = y then 1 else 0) (fun v _ => by
        change f x v = if v = y then 1 else 0
        by_cases same : v = y
        · subst v
          rw [if_pos rfl]
          exact if_pos (show link x y from ⟨adj, path⟩)
        · have miss : ¬ link x v := fun l => same (unique K hx l.1 adj l.2 path)
          rw [if_neg same]
          exact if_neg miss)
      rw [row, single K.nd hy, if_neg eq]
  have splitEdge (x y : Cell n) (hx : x ∈ T) (hy : y ∈ T) :
      (if adjacent x y then 1 else 0) = f x y + f y x := by
    by_cases adj : Touch x y
    · rw [if_pos ((adjacent_iff x y).mpr adj)]
      have iffDir := orientation K hr hx hy adj
      by_cases yes : Reach (T.erase x) r y
      · have no : ¬ link y x := fun l => iffDir.mp yes l.2
        rw [show f x y = 1 from if_pos (show link x y from ⟨adj, yes⟩),
          show f y x = 0 from if_neg no]
      · have back : Reach (T.erase y) r x :=
          Classical.byContradiction (fun no => yes (iffDir.mpr no))
        have no : ¬ link x y := fun l => yes l.2
        rw [show f x y = 0 from if_neg no,
          show f y x = 1 from if_pos (show link y x from ⟨Core.flip adj, back⟩)]
    · have notAdj : ¬ adjacent x y = true := fun h => adj ((adjacent_iff x y).mp h)
      have no : ¬ link x y := fun l => adj l.1
      have rev : ¬ link y x := fun l => adj (Core.flip l.1)
      rw [if_neg notAdj, show f x y = 0 from if_neg no, show f y x = 0 from if_neg rev]
  have rows := agree T (degree T)
    (fun x => total T (f x) + total T (fun y => f y x)) (fun x hx => by
      change degree T x = total T (f x) + total T (fun y => f y x)
      rw [degree, filtered, ← add]
      exact agree T _ _ (fun y hy => splitEdge x y hx hy))
  have mass := agree T (fun x => total T (f x) + (if x = r then 1 else 0)) (fun _ => 1) out
  rw [add, single K.nd hr, ones] at mass
  change total T (degree T) + 2 = 2 * T.length
  rw [rows, add, ← swap T T f]
  omega

end Strip.TreeCount
