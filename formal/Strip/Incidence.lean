import Strip.TreeCount
import Strip.Corners

/-!
# Counting the contacts of an actual critical region

All lists are extracted from the rectangular word. Each colour is
seen on exactly one side of a missing vertex. The count therefore
includes a single frame contact at a boundary vertex, and no such
contact at an interior vertex.
-/

namespace Strip.Incidence

open Grid Prune Cells Cost Strip.Core TreeCount Corners

variable {n j : Nat} {w : List (Pins n)} {T P F : List (Cell n)} {x : Cell n}

private theorem disjoint {α : Type} {l r : List α} (nl : l.Nodup) (nr : r.Nodup)
    (apart : ∀ q, q ∈ l → q ∉ r) : (l ++ r).Nodup := by
  induction l with
  | nil => exact nr
  | cons a l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nl
    refine List.nodup_cons.mpr ⟨?_, ih tail (fun q h => apart q (List.mem_cons.mpr (.inr h)))⟩
    intro h
    exact (List.mem_append.mp h).elim fresh (apart a (List.mem_cons.mpr (.inl rfl)))

private theorem image {α β : Type} (g : α → β) {l : List α} (nd : l.Nodup)
    (inj : ∀ p q, p ∈ l → q ∈ l → g p = g q → p = q) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem (p : α) (h : p ∈ l) : p ∈ a :: l := List.mem_cons.mpr (.inr h)
    refine List.nodup_cons.mpr ⟨?_, ih tail (fun p q hp hq => inj p q (mem p hp) (mem q hq))⟩
    intro h
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
    have pa := inj p a (mem p hp) (List.mem_cons.mpr (.inl rfl)) eq
    exact fresh (pa ▸ hp)

private theorem fourColours {l : List (Fin 4)} (nd : l.Nodup)
    (all : ∀ c, c ∈ l) : l.length = 4 := by
  let v : List (Fin 4) := [0, 1, 2, 3]
  have nv : v.Nodup := by unfold v; decide
  have hit (c : Fin 4) : c ∈ v := by
    have covers : ∀ d : Fin 4, d ∈ ([0, 1, 2, 3] : List (Fin 4)) := by decide
    exact covers c
  have up := Degree.card_le nd (fun c _ => hit c)
  have low := Degree.card_le nv (fun c _ => all c)
  exact Nat.le_antisymm up low

theorem localCount (K : Critical w T) (np : P.Nodup)
    (marks : ∀ q, q ∈ P ↔ Marked w q) (hx : x ∈ T) :
    degree T x + degree P x + (if rim w x then 1 else 0) = 4 := by
  let N := (T ++ P).filter (adjacent x)
  have nd : (T ++ P).Nodup := disjoint K.nd np (fun q h m => (K.sub q h).2 ((marks q).mp m))
  have nn : N.Nodup := Cells.filtered _ _ nd
  have spec (q : Cell n) : q ∈ N ↔ Touch x q ∧ Inside w (T.erase x) q := by
    unfold N
    rw [List.mem_filter, List.mem_append, adjacent_iff, other K hx, marks q]
    constructor
    · rintro ⟨mem, adj⟩
      exact ⟨adj, Or.elim mem Or.inr Or.inl, Ne.symm (Core.apart adj)⟩
    · rintro ⟨adj, h | h, _⟩
      · exact ⟨Or.inr h, adj⟩
      · exact ⟨Or.inl h, adj⟩
  have size : N.length = degree T x + degree P x := by
    unfold N degree
    rw [List.filter_append, List.length_append]
  obtain ⟨g, hg⟩ := K.drop x hx
  have distinct : (N.map g).Nodup := by
    apply image g nn
    intro p q hp hq eq
    obtain ⟨ap, ip⟩ := (spec p).mp hp
    obtain ⟨aq, iq⟩ := (spec q).mp hq
    exact Tight.distinct K hx hg ip iq ap aq eq
  have seen (c : Fin 4) : (Border w x ∧ c = 1) ∨ c ∈ N.map g := by
    rcases Core.covered K hx hg c with box | ⟨q, adj, iq, col⟩
    · exact Or.inl box
    · exact Or.inr (List.mem_map.mpr ⟨q, (spec q).mpr ⟨adj, iq⟩, col⟩)
  rw [← size]
  by_cases side : rim w x = true
  · have frame := (rim_iff w x).mp side
    have fresh : (1 : Fin 4) ∉ N.map g := by
      intro h
      obtain ⟨q, mem, eq⟩ := List.mem_map.mp h
      obtain ⟨adj, iq⟩ := (spec q).mp mem
      exact Tight.avoidsFrame K hx hg frame adj iq eq
    have total := fourColours (List.nodup_cons.mpr ⟨fresh, distinct⟩)
      (fun c => List.mem_cons.mpr ((seen c).imp_left And.right))
    rw [List.length_cons, List.length_map] at total
    rw [if_pos side]
    exact total
  · have total := fourColours distinct (fun c =>
      (seen c).resolve_left (fun h => side ((rim_iff w x).mpr h.1)))
    rw [List.length_map] at total
    rw [if_neg side]
    exact total

/-- Directed incidences from A to B. -/
def hits (A B : List (Cell n)) : Nat := (A.map (degree B)).sum

theorem directions (K : Critical w T) (np : P.Nodup)
    (marks : ∀ q, q ∈ P ↔ Marked w q) :
    hits T T + hits T P + (T.filter (rim w)).length = 4*T.length := by
  have sum (A : List (Cell n)) (sub : ∀ x, x ∈ A → x ∈ T) :
      hits A T + hits A P + (A.filter (rim w)).length = 4*A.length := by
    induction A with
    | nil => rfl
    | cons q A ih =>
      have rest := ih (fun x mem => sub x (List.mem_cons.mpr (.inr mem)))
      have one := localCount K np marks (sub q (List.mem_cons.mpr (.inl rfl)))
      unfold hits at rest ⊢
      cases test : rim w q <;> simp [test] at one ⊢ <;> omega
  exact sum T (fun _ h => h)


/-- Extra incidences beyond the first contact at each pin. -/
def duplicate (T P : List (Cell n)) : Nat :=
  (P.map (fun p => degree T p - 1)).sum

theorem contacts (K : Critical w T) (pins : ∀ q, q ∈ P → Marked w q) :
    hits T P = P.length + duplicate T P := by
  have swap : hits T P = hits P T := exchange T P
  rw [swap]
  clear swap
  induction P with
  | nil => rfl
  | cons p P ih =>
    have rest := ih (fun q h => pins q (List.mem_cons.mpr (.inr h)))
    obtain ⟨q, mem, adj⟩ := K.dominates p (pins p (List.mem_cons.mpr (.inl rfl)))
    have pos : 0 < degree T p := by
      have h : q ∈ T.filter (adjacent p) :=
        List.mem_filter.mpr ⟨mem, (adjacent_iff p q).mpr adj⟩
      obtain ⟨i, hi, _⟩ := List.mem_iff_getElem.mp h
      unfold degree
      omega
    unfold hits duplicate at rest ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

def cost (w : List (Pins n)) (T P F : List (Cell n)) : Nat :=
  (T.filter (rim w)).length + duplicate T P + 2*(F.length - T.length)

structure Layout (w : List (Pins n)) (T P F : List (Cell n)) : Prop where
  core : Critical w T
  ne : T ≠ []
  np : P.Nodup
  nf : F.Nodup
  marks : ∀ q, q ∈ P ↔ Marked w q
  free : ∀ q, q ∈ F ↔ Free w q
  count : P.length = countWord w
  area : P.length + F.length = w.length*n

theorem layout (h : (rect n j).minimal w) (many : 2 < countWord w) :
    ∃ T P F, Layout w T P F := by
  obtain ⟨T, K⟩ := Core.extract h many
  obtain ⟨P, F, np, nf, marks, free, count, area⟩ := Cells.enumerate w
  have ne : T ≠ [] := by
    intro e
    obtain ⟨g, painted⟩ := start h np marks (by omega)
    exact K.bad g (e.symm ▸ painted)
  exact ⟨T, P, F, K, ne, np, nf, marks, free, count, area⟩

theorem identity (L : Layout w T P F) :
    3 * countWord w + cost w T P F = 2 * (w.length*n) + 2 := by
  have tree : hits T T + 2 = 2 * T.length := TreeCount.twice L.core L.ne
  have localSum := directions L.core L.np L.marks
  have pins := contacts (P := P) L.core (fun q h => (L.marks q).mp h)
  have sub : T.length ≤ F.length := Degree.card_le L.core.nd
    (fun q h => (L.free q).mpr (L.core.sub q h))
  have area := L.area
  have count := L.count
  unfold cost
  omega

/-- Every free boundary cell is either a boundary tree cell or paid
for by a free cell outside the tree. -/
theorem boundary (L : Layout w T P F) :
    (F.filter (rim w)).length + duplicate T P + (F.length - T.length) ≤ cost w T P F := by
  let inside := fun x => !(rim w x)
  have cmp : (T.filter inside).length ≤ (F.filter inside).length := by
    apply Degree.card_le (Cells.filtered inside T L.core.nd)
    intro p mem
    obtain ⟨hp, test⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨(L.free p).mpr (L.core.sub p hp), test⟩
  have t := Cells.partition_length (rim w) T
  have f := Cells.partition_length (rim w) F
  unfold inside at cmp
  unfold cost
  omega

theorem sharpen (h : (rect n j).minimal w) (hn : 4 ≤ n) (hm : 4 ≤ w.length) :
    3 * countWord w + 2 ≤ 2 * (w.length*n) := by
  by_cases many : 2 < countWord w
  · obtain ⟨T, P, F, L⟩ := layout h many
    have four := Corners.four L.core hn hm L.free
    have side := boundary L
    have eq := identity L
    omega
  · have area : 4*4 ≤ w.length*n := Nat.mul_le_mul hm hn
    omega

theorem upper (n j m : Nat) (hn : 4 ≤ n) (hj : 0 < j) (hm : 4 ≤ m) :
    3 * optimum n j m + 2 ≤ 2 * (m*n) := by
  obtain ⟨w, len, h, count⟩ := (optimum_spec n j m (by omega) hj (by omega)).1
  have ub := sharpen h hn (by omega)
  rw [len, count] at ub
  exact ub

end Strip.Incidence
