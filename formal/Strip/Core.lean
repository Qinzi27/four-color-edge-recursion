import Strip.Cost

/-!
# Extract a critical free region from the original grid

Minimise the set of free cells on which an extension is requested,
keeping all pins and the frame. The resulting region sees every pin.
A colouring with just one hole must block every colour at the hole.
-/

namespace Strip.Core

open Grid Prune Cells Cost

variable {n j : Nat} {w : List (Pins n)} {T : List (Cell n)}
  {x y : Cell n} {g : Cell n → Fin 4}

structure Critical (w : List (Pins n)) (T : List (Cell n)) : Prop where
  nd : T.Nodup
  sub : ∀ q, q ∈ T → Free w q
  bad : ∀ g, ¬ Paint w T g
  drop : ∀ q, q ∈ T → ∃ g, Paint w (T.erase q) g
  dominates : ∀ p, Marked w p → ∃ q, q ∈ T ∧ Touch p q

theorem flip (h : Touch x y) : Touch y x := Or.elim h Or.inr Or.inl

theorem apart (h : Touch x y) : x ≠ y := by
  intro e
  subst y
  rcases h with (⟨a, _⟩ | ⟨_, a⟩) | (⟨a, _⟩ | ⟨_, a⟩) <;> omega

/-- List operations used to remove a hole, independent of the board. -/
theorem erase_info {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (nd : l.Nodup) (mem : a ∈ l) :
    (l.erase a).Nodup ∧ (l.erase a).length < l.length ∧
    ∀ b, b ∈ l.erase a ↔ b ∈ l ∧ b ≠ a := by
  induction l with
  | nil => simp at mem
  | cons c l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : c = a
    · subst c
      simp only [List.erase_cons_head, List.length_cons]
      refine ⟨tail, by omega, ?_⟩
      intro b
      constructor
      · intro h
        exact ⟨List.mem_cons.mpr (.inr h), fun e => fresh (e ▸ h)⟩
      · rintro ⟨h, ne⟩
        exact (List.mem_cons.mp h).resolve_left ne
    · obtain ⟨nd', len, spec⟩ := ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      have step : (c :: l).erase a = c :: l.erase a := by
        have neq : (c == a) = false := by
          cases t : c == a with
          | false => rfl
          | true => exact False.elim (eq (eq_of_beq t))
        simp only [List.erase, neq]
      rw [step]
      refine ⟨List.nodup_cons.mpr ⟨fun h => fresh ((spec c).mp h).1, nd'⟩, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro b
        simp only [List.mem_cons, spec]
        constructor
        · rintro (h | ⟨h, ne⟩)
          · subst b
            exact ⟨.inl rfl, eq⟩
          · exact ⟨.inr h, ne⟩
        · rintro ⟨h | h, ne⟩
          · exact .inl h
          · exact .inr ⟨h, ne⟩

theorem other (K : Critical w T) (hx : x ∈ T) (q : Cell n) :
    Inside w (T.erase x) q ↔ Inside w T q ∧ q ≠ x := by
  have spec := (erase_info K.nd hx).2.2 q
  unfold Inside
  rw [spec]
  constructor
  · rintro (mark | ⟨mem, ne⟩)
    · exact ⟨.inl mark, fun e => (K.sub x hx).2 (e ▸ mark)⟩
    · exact ⟨.inr mem, ne⟩
  · rintro ⟨h | h, ne⟩
    · exact .inl h
    · exact .inr ⟨h, ne⟩

private theorem shrink (F : List (Cell n)) (nd : F.Nodup)
    (sub : ∀ q, q ∈ F → Free w q) (bad : ∀ g, ¬ Paint w F g) :
    ∃ T : List (Cell n), T.Nodup ∧ (∀ q, q ∈ T → Free w q) ∧
      (∀ g, ¬ Paint w T g) ∧ ∀ q, q ∈ T → ∃ g, Paint w (T.erase q) g := by
  have loop (k : Nat) : ∀ L : List (Cell n), L.length = k → L.Nodup →
      (∀ q, q ∈ L → Free w q) → (∀ g, ¬ Paint w L g) →
      ∃ S : List (Cell n), S.Nodup ∧ (∀ q, q ∈ S → Free w q) ∧
        (∀ g, ¬ Paint w S g) ∧ ∀ q, q ∈ S → ∃ g, Paint w (S.erase q) g := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro L len distinct free unpaintable
      by_cases ex : ∃ q ∈ L, ∀ g, ¬ Paint w (L.erase q) g
      · obtain ⟨q, mem, smaller⟩ := ex
        obtain ⟨ds, lt, spec⟩ := erase_info distinct mem
        exact ih (L.erase q).length (by omega) (L.erase q) rfl ds
          (fun r hr => free r ((spec r).mp hr).1) smaller
      · refine ⟨L, distinct, free, unpaintable, ?_⟩
        intro q mem
        exact Classical.byContradiction fun no =>
          ex ⟨q, mem, fun f hf => no ⟨f, hf⟩⟩
  exact loop F.length F rfl nd sub bad

/-- A remote pin would be inessential to this restricted obstruction. -/
private theorem dominates (h : (rect n j).minimal w) (initial : Paint w [] g)
    (sub : ∀ q, q ∈ T → Free w q) (bad : ∀ f, ¬ Paint w T f)
    (p : Cell n) (mark : Marked w p) : ∃ q, q ∈ T ∧ Touch p q := by
  apply Classical.byContradiction
  intro no
  obtain ⟨c, pin⟩ := mark
  obtain ⟨f, release, _⟩ := changed h pin
  let u : Cell n → Fin 4 := fun q => if q ∈ T then f q else g q
  have pinned (q : Cell n) (a : Fin 4) (qa : Placed w q a) : u q = a := by
    have out : q ∉ T := fun mem => (sub q mem).2 ⟨a, qa⟩
    exact (show u q = g q from if_neg out).trans (initial.pin q a qa)
  have known (q : Cell n) (iq : Inside w T q) (out : q ∉ T) : Marked w q :=
    (show Marked w q ∨ q ∈ T from iq).resolve_right out
  have same (q : Cell n) (mq : Marked w q) : u q = g q := by
    obtain ⟨a, qa⟩ := mq
    exact (pinned q a qa).trans (initial.pin q a qa).symm
  have localEdge (q r : Cell n) (mem : q ∈ T) (ir : Inside w T r)
      (adj : Touch q r) : u q ≠ u r := by
    have rp : r ≠ p := fun e => no ⟨q, mem, e ▸ flip adj⟩
    rw [show u q = f q from if_pos mem]
    by_cases rin : r ∈ T
    · rw [show u r = f r from if_pos rin]
      exact release.edge q r (sub q mem).1 (sub r rin).1 adj
    · obtain ⟨a, ra⟩ := known r ir rin
      rw [pinned r a ra, ← release.pin r a ra rp]
      exact release.edge q r (sub q mem).1 (here ra) adj
  apply bad u
  refine ⟨pinned, ?_, ?_⟩
  · intro q r iq ir adj
    by_cases qin : q ∈ T
    · exact localEdge q r qin ir adj
    by_cases rin : r ∈ T
    · exact Ne.symm (localEdge r q rin iq (flip adj))
    have mq := known q iq qin
    have mr := known r ir rin
    rw [same q mq, same r mr]
    exact initial.edge q r (Or.inl mq) (Or.inl mr) adj
  · intro q iq edge
    by_cases mem : q ∈ T
    · rw [show u q = f q from if_pos mem]
      exact release.border q (sub q mem).1 edge
    · have mq := known q iq mem
      rw [same q mq]
      exact initial.border q (Or.inl mq) edge

theorem extract (h : (rect n j).minimal w) (many : 2 < countWord w) :
    ∃ T, Critical w T := by
  obtain ⟨P, F, nd, nf, marks, free, count, _⟩ := Cells.enumerate w
  obtain ⟨p, c, loc, _⟩ := outside nd marks [] (by change 0 < P.length; omega)
  obtain ⟨f, initial⟩ := start h nd marks (by omega)
  have bad (g : Cell n → Fin 4) (ok : Paint w F g) : False := by
    have all (q : Cell n) (hq : Here w q) : Inside w F q := by
      by_cases qm : Marked w q
      · exact Or.inl qm
      · exact Or.inr ((free q).mpr ⟨hq, qm⟩)
    exact h.2.1 (Colouring.complete j g (Colouring.nonempty loc) ok.pin
      (fun q r hq hr => ok.edge q r (all q hq) (all r hr))
      (fun q hq => ok.border q (all q hq)))
  obtain ⟨T, ds, sub, blocked, drop⟩ := shrink F nf (fun q mem => (free q).mp mem) bad
  exact ⟨T, ds, sub, blocked, drop, dominates h initial sub blocked⟩

theorem covered (K : Critical w T) (hx : x ∈ T) (hg : Paint w (T.erase x) g)
    (c : Fin 4) :
    (Border w x ∧ c = 1) ∨ ∃ y, Touch x y ∧ Inside w (T.erase x) y ∧ g y = c := by
  apply Classical.byContradiction
  intro miss
  let u : Cell n → Fin 4 := fun q => if q = x then c else g q
  have edge (q : Cell n) (iq : Inside w T q) (adj : Touch x q) : u x ≠ u q := by
    have ne := apart (flip adj)
    rw [show u x = c from if_pos rfl, show u q = g q from if_neg ne]
    exact fun e => miss (Or.inr ⟨q, adj, (other K hx q).mpr ⟨iq, ne⟩, e.symm⟩)
  apply K.bad u
  constructor
  · intro q a qa
    have ne : q ≠ x := fun e => (K.sub x hx).2 ⟨a, e ▸ qa⟩
    exact (show u q = g q from if_neg ne).trans (hg.pin q a qa)
  · intro q r iq ir adj
    by_cases qe : q = x
    · subst q
      exact edge r ir adj
    by_cases re : r = x
    · subst r
      exact Ne.symm (edge q iq (flip adj))
    rw [show u q = g q from if_neg qe, show u r = g r from if_neg re]
    exact hg.edge q r ((other K hx q).mpr ⟨iq, qe⟩) ((other K hx r).mpr ⟨ir, re⟩) adj
  · intro q iq side
    by_cases qe : q = x
    · subst q
      rw [show u x = c from if_pos rfl]
      exact fun e => miss (.inl ⟨side, e⟩)
    rw [show u q = g q from if_neg qe]
    exact hg.border q ((other K hx q).mpr ⟨iq, qe⟩) side

end Strip.Core
