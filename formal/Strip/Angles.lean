import Strip.Incidence

/-!
# Charging actual right angles to repeated pin contacts

Fix a pin z. Its two contacts in a unit square are determined by the
opposite corner x. Root the critical tree at any contact of z. At least
one of those contacts has x as its parent. Thus every angle is covered
by the parent map on the non-root contacts. If a cut of the contact set
has no crossing angle, apply the argument on both sides, with a separate
root on each side.
-/

namespace Strip.Angles

open Grid Prune Cells Strip.Core Connected TreeCount

variable {n : Nat} {w : List (Pins n)} {T S : List (Cell n)}
    {z x y r u v : Cell n}

/-- The two contacts in the row and column of z, respectively. -/
def rowArm (z x : Cell n) : Cell n := (z.1, x.2)
def colArm (z x : Cell n) : Cell n := (x.1, z.2)

def Square (T : List (Cell n)) (z x : Cell n) : Prop :=
  (x.1 + 1 = z.1 ∨ z.1 + 1 = x.1) ∧
  (x.2.val + 1 = z.2.val ∨ z.2.val + 1 = x.2.val) ∧
  rowArm z x ∈ T ∧ colArm z x ∈ T

private def test (T : List (Cell n)) (z x : Cell n) : Bool :=
  letI : Decidable (Square T z x) := by unfold Square; infer_instance
  decide (Square T z x)

/-- One entry per unit square with z as its pin and all three other
corners in the tree. The vertex of the right angle is the listed cell. -/
def bends (T : List (Cell n)) (z : Cell n) : List (Cell n) :=
  T.filter (test T z)

theorem mem_bends : x ∈ bends T z ↔ x ∈ T ∧ Square T z x := by
  letI : Decidable (Square T z x) := by unfold Square; infer_instance
  rw [bends, List.mem_filter]
  change (x ∈ T ∧ decide (Square T z x) = true) ↔ _
  simp

theorem arms (h : x ∈ bends T z) :
    rowArm z x ∈ T.filter (adjacent z) ∧ colArm z x ∈ T.filter (adjacent z) ∧
    Touch x (rowArm z x) ∧ Touch x (colArm z x) ∧ rowArm z x ≠ colArm z x := by
  obtain ⟨_, i, j, a, b⟩ := mem_bends.mp h
  refine ⟨List.mem_filter.mpr ⟨a, (adjacent_iff _ _).mpr ?_⟩,
    List.mem_filter.mpr ⟨b, (adjacent_iff _ _).mpr ?_⟩, ?_, ?_, ?_⟩
  · exact j.elim (fun e => Or.inr (Or.inr ⟨rfl, e⟩)) (fun e => Or.inl (Or.inr ⟨rfl, e⟩))
  · exact i.elim (fun e => Or.inr (Or.inl ⟨e, rfl⟩)) (fun e => Or.inl (Or.inl ⟨e, rfl⟩))
  · exact i.elim (fun e => Or.inl (Or.inl ⟨e, rfl⟩)) (fun e => Or.inr (Or.inl ⟨e, rfl⟩))
  · exact j.elim (fun e => Or.inl (Or.inr ⟨rfl, e⟩)) (fun e => Or.inr (Or.inr ⟨rfl, e⟩))
  · intro eq
    have same := congrArg Prod.fst eq
    change z.1 = x.1 at same
    omega

/-- Every right angle in T has an actual pin in the opposite corner.
The row arm is already on the board, so the opposite cell exists.
If it were free, closure would produce a four-cycle. -/
theorem opposite (K : Critical w T) (h : x ∈ bends T z) : Marked w z := by
  obtain ⟨hx, i, _, a, b⟩ := mem_bends.mp h
  obtain ⟨ca, cb, pa, pb, ne⟩ := arms h
  have za := (adjacent_iff _ _).mp (List.mem_filter.mp ca).2
  have zb := (adjacent_iff _ _).mp (List.mem_filter.mp cb).2
  have here : Here w z := (K.sub _ a).1
  have away : z ≠ x := by
    intro eq
    have same := congrArg Prod.fst eq
    change z.1 = x.1 at same
    omega
  apply Classical.byContradiction
  intro free
  have hz := Tight.closed K a (Core.flip za) ⟨here, free⟩
  have keep := (erase_info K.nd hx).2.2
  apply Branches.separate K hx pa pb ne
  have start : rowArm z x ∈ T.erase x := (keep _).mpr ⟨a, Ne.symm (Core.apart pa)⟩
  have mid : z ∈ T.erase x := (keep _).mpr ⟨hz, away⟩
  have last : colArm z x ∈ T.erase x := (keep _).mpr ⟨b, Ne.symm (Core.apart pb)⟩
  exact .step (.step (.stay start) mid (Core.flip za)) last zb

/-- A vertical and a horizontal neighbour of x give a counted angle
whose opposite corner is (v.row, u.column). -/
theorem fromArms (hx : x ∈ T) (hu : u ∈ T) (hv : v ∈ T)
    (horizontal : u.1 = x.1) (vertical : v.2 = x.2)
    (du : x.2.val + 1 = u.2.val ∨ u.2.val + 1 = x.2.val)
    (dv : x.1 + 1 = v.1 ∨ v.1 + 1 = x.1) :
    x ∈ bends T (v.1, u.2) := by
  refine mem_bends.mpr ⟨hx, dv, du, ?_, ?_⟩
  · change (v.1, x.2) ∈ T
    rw [← vertical]
    exact hv
  · change (x.1, u.2) ∈ T
    rw [← horizontal]
    exact hu

private theorem endpoint (p : Reach S r x) : x ∈ S := by
  cases p with
  | stay h => exact h
  | step _ h _ => exact h

private theorem joinWalk (p : Reach S x y) (q : Reach S r x) : Reach S r y := by
  induction p with
  | stay _ => exact q
  | step _ h adj ih => exact .step ih h adj

private theorem backwards (p : Reach S r x) : Reach S x r := by
  induction p with
  | stay h => exact .stay h
  | step prev h adj ih =>
    exact joinWalk ih (.step (.stay h) (endpoint prev) (Core.flip adj))

/-- The parent of u in the tree rooted at r, expressed without distances. -/
private def Up (T : List (Cell n)) (r u x : Cell n) : Prop :=
  Touch u x ∧ Reach (T.erase u) r x

private theorem unique (K : Critical w T) (hu : u ∈ T)
    (p : Up T r u x) (q : Up T r u y) : x = y := by
  apply Classical.byContradiction
  intro ne
  exact Branches.separate K hu p.1 q.1 ne (joinWalk q.2 (backwards p.2))

private theorem child (K : Critical w T) (hr : r ∈ T)
    (hx : x ∈ T) (hu : u ∈ T) (hv : v ∈ T)
    (xu : Touch x u) (xv : Touch x v) (ne : u ≠ v) :
    Up T r u x ∨ Up T r v x := by
  by_cases a : Reach (T.erase u) r x
  · exact .inl ⟨Core.flip xu, a⟩
  · have p : Up T r x u := ⟨xu, (orientation K hr hx hu xu).mpr a⟩
    refine .inr ⟨Core.flip xv, (orientation K hr hv hx (Core.flip xv)).mpr ?_⟩
    intro b
    exact ne (unique K hx p ⟨xv, b⟩)

/-- Any collection of bends supported on a nonempty subset A of the
contacts costs at most |A| - 1. A need not induce a connected graph. -/
private theorem count (K : Critical w T) {A B : List (Cell n)}
    (na : A.Nodup) (nb : B.Nodup) (root : r ∈ A) (hr : r ∈ T)
    (valid : ∀ p, p ∈ B → p ∈ bends T z)
    (support : ∀ p, p ∈ B → rowArm z p ∈ A ∧ colArm z p ∈ A) :
    B.length + 1 ≤ A.length := by
  classical
  let parent : Cell n → Cell n := fun a =>
    if h : ∃ b, Up T r a b then Classical.choose h else r
  have value (a b : Cell n) (ha : a ∈ T) (edge : Up T r a b) : parent a = b := by
    have ok : ∃ v, Up T r a v := ⟨b, edge⟩
    unfold parent
    rw [dif_pos ok]
    exact unique K ha (Classical.choose_spec ok) edge
  obtain ⟨_, smaller, spec⟩ := erase_info na root
  have image (a b : Cell n) (mem : a ∈ A) (ha : a ∈ T) (edge : Up T r a b) :
      b ∈ (A.erase r).map parent := by
    have ne : a ≠ r := by
      have away := ((erase_info K.nd ha).2.2 r).mp (endpoint (backwards edge.2))
      exact Ne.symm away.2
    exact List.mem_map.mpr ⟨a, (spec a).mpr ⟨mem, ne⟩, value a b ha edge⟩
  have sub (p : Cell n) (hp : p ∈ B) : p ∈ (A.erase r).map parent := by
    have turn := valid p hp
    obtain ⟨tree, _, _, a, b⟩ := mem_bends.mp turn
    obtain ⟨_, _, pa, pb, ne⟩ := arms turn
    obtain ⟨ma, mb⟩ := support p hp
    exact (child K hr tree a b pa pb ne).elim (image _ _ ma a) (image _ _ mb b)
  have le := Degree.card_le nb sub
  rw [List.length_map] at le
  omega

/-- Each angle consumes a separate contact beyond the first. -/
theorem pin (K : Critical w T) (hz : Marked w z) :
    (bends T z).length + 1 ≤ degree T z := by
  obtain ⟨a, ha, za⟩ := K.dominates z hz
  have mem : a ∈ T.filter (adjacent z) :=
    List.mem_filter.mpr ⟨ha, (adjacent_iff z a).mpr za⟩
  exact count (z := z) (A := T.filter (adjacent z)) (B := bends T z) K
    (filtered _ _ K.nd) (filtered _ _ K.nd) mem ha
    (fun _ h => h) (fun _ h => ⟨(arms h).1, (arms h).2.1⟩)

private theorem pieces (f : Cell n → Bool) (L : List (Cell n)) :
    (L.filter f).length + (L.filter (fun p => !f p)).length = L.length := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    cases e : f p <;> simp [e] <;> omega

/-- A nontrivial partition of the contacts not crossed by any angle
saves a further contact. The two witnesses may be any tree neighbours
on opposite sides of the partition. -/
theorem separated (K : Critical w T) (f : Cell n → Bool)
    (hu : u ∈ T) (hv : v ∈ T) (zu : Touch z u) (zv : Touch z v)
    (yes : f u = true) (no : f v = false)
    (same : ∀ p, p ∈ bends T z → f (rowArm z p) = f (colArm z p)) :
    (bends T z).length + 2 ≤ degree T z := by
  let A := T.filter (adjacent z)
  let B := bends T z
  let g := fun p => f (rowArm z p)
  have na : A.Nodup := filtered _ _ K.nd
  have nb : B.Nodup := filtered _ _ K.nd
  have half (a : Cell n) (ha : a ∈ T) (adj : Touch z a) (t : Bool → Bool)
      (side : t (f a) = true) :
      (B.filter (fun p => t (g p))).length + 1 ≤ (A.filter (fun p => t (f p))).length := by
    have mem : a ∈ A := List.mem_filter.mpr ⟨ha, (adjacent_iff z a).mpr adj⟩
    have root : a ∈ A.filter (fun p => t (f p)) := List.mem_filter.mpr ⟨mem, side⟩
    refine count (z := z) (B := B.filter (fun p => t (g p))) K
      (filtered _ _ na) (filtered _ _ nb) root ha
      (fun _ h => (List.mem_filter.mp h).1) ?_
    intro p hp
    obtain ⟨hb, keep⟩ := List.mem_filter.mp hp
    change t (f (rowArm z p)) = true at keep
    obtain ⟨ar, ac, _⟩ := arms hb
    refine ⟨List.mem_filter.mpr ⟨ar, keep⟩, List.mem_filter.mpr ⟨ac, ?_⟩⟩
    rw [same p hb] at keep
    exact keep
  have left : (B.filter g).length + 1 ≤ (A.filter f).length :=
    half u hu zu (fun b => b) yes
  have right : (B.filter (fun p => !g p)).length + 1 ≤ (A.filter (fun p => !f p)).length :=
    half v hv zv (fun b => !b) (by simp [no])
  have ca := pieces f A
  have cb := pieces g B
  change B.length + 2 ≤ A.length
  omega

/-- Unused repeated contacts after charging all right angles. -/
def extra (T : List (Cell n)) (z : Cell n) : Nat :=
  degree T z - 1 - (bends T z).length

theorem spare (K : Critical w T) (f : Cell n → Bool)
    (hu : u ∈ T) (hv : v ∈ T) (zu : Touch z u) (zv : Touch z v)
    (yes : f u = true) (no : f v = false)
    (same : ∀ p, p ∈ bends T z → f (rowArm z p) = f (colArm z p)) :
    1 ≤ extra T z := by
  have h := separated K f hu hv zu zv yes no same
  unfold extra
  omega

/-- In particular, one isolated contact and any other contact
already force a spare charge. -/
theorem isolated (K : Critical w T)
    (hu : u ∈ T) (hv : v ∈ T) (zu : Touch z u) (zv : Touch z v) (ne : v ≠ u)
    (alone : ∀ p, p ∈ bends T z → rowArm z p ≠ u ∧ colArm z p ≠ u) :
    1 ≤ extra T z := by
  apply spare K (fun a => decide (a = u)) hu hv zu zv (by simp) (by simp [ne])
  intro p hp
  obtain ⟨a, b⟩ := alone p hp
  simp [a, b]

/-- The contact term splits exactly into angle and unused charges. -/
theorem sum (K : Critical w T) {P : List (Cell n)}
    (pins : ∀ q, q ∈ P → Marked w q) :
    Incidence.duplicate T P =
      (P.map (fun z => (bends T z).length)).sum + (P.map (extra T)).sum := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    have rest := ih (fun p h => pins p (List.mem_cons.mpr (Or.inr h)))
    have le := pin K (pins q (List.mem_cons.mpr (Or.inl rfl)))
    have eq : degree T q - 1 = (bends T q).length + extra T q := by
      unfold extra
      omega
    unfold Incidence.duplicate at rest ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

theorem cost (K : Critical w T) {P : List (Cell n)}
    (pins : ∀ q, q ∈ P → Marked w q) (F : List (Cell n)) :
    Incidence.cost w T P F = (T.filter (Corners.rim w)).length +
      (P.map (fun z => (bends T z).length)).sum + (P.map (extra T)).sum +
      2*(F.length - T.length) := by
  rw [Incidence.cost, sum K pins]
  omega

end Strip.Angles
