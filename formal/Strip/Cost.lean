import Strip.Cells
import Strip.Colouring
import Strip.Grow

/-!
# A boundary bound on every minimal framed obstruction

An oversized obstruction admits a colouring on its marked part. For
each free cell, grow a closed patch. A pin outside the patch boundary
can be released without changing any of its boundary conditions.
Overwriting a whole patch preserves the constraints already established.
-/

namespace Strip.Cost

open Grid Prune Cells

variable {n j : Nat} {w : List (Pins n)} {P F : List (Cell n)}

private def Inside (w : List (Pins n)) (S : List (Cell n)) (q : Cell n) : Prop :=
  Marked w q ∨ q ∈ S

private structure Paint (w : List (Pins n)) (S : List (Cell n))
    (g : Cell n → Fin 4) : Prop where
  pin : ∀ q c, Placed w q c → g q = c
  edge : ∀ q r, Inside w S q → Inside w S r → Touch q r → g q ≠ g r
  border : ∀ q, Inside w S q → Border w q → g q ≠ 1

private theorem here {q : Cell n} {c : Fin 4} (h : Placed w q c) : Here w q := by
  obtain ⟨a, row, _⟩ := h
  exact ⟨a, row⟩

private theorem outside (nd : P.Nodup) (marks : ∀ q, q ∈ P ↔ Marked w q)
    (B : List (Cell n)) (small : B.length < P.length) :
    ∃ p c, Placed w p c ∧ p ∉ B := by
  by_cases ex : ∃ p c, Placed w p c ∧ p ∉ B
  · exact ex
  · have cover (p : Cell n) (mem : p ∈ P) : p ∈ B := by
      obtain ⟨c, loc⟩ := (marks p).mp mem
      by_cases present : p ∈ B
      · exact present
      · exact False.elim (ex ⟨p, c, loc, present⟩)
    exact False.elim (Nat.not_lt_of_ge (Degree.card_le nd cover) small)

/-- For every edge between two marked cells there is a third pin to release.
For a boundary constraint a second pin suffices. -/
private theorem start (h : (rect n j).minimal w) (nd : P.Nodup)
    (marks : ∀ q, q ∈ P ↔ Marked w q) (many : 2 < P.length) :
    ∃ g, Paint w [] g := by
  let g : Cell n → Fin 4 := fun q => (w[q.1]?.bind fun a => a q.2).getD 0
  have pin (q : Cell n) (c : Fin 4) (loc : Placed w q c) : g q = c := by
    obtain ⟨a, row, col⟩ := loc
    simp [g, row, col]
  have known (q : Cell n) (inside : Inside w [] q) : Marked w q :=
    (show Marked w q ∨ q ∈ ([] : List (Cell n)) from inside).resolve_right (by simp)
  refine ⟨g, pin, ?_, ?_⟩
  · intro q r iq ir adj
    obtain ⟨a, qa⟩ := known q iq
    obtain ⟨b, rb⟩ := known r ir
    obtain ⟨p, c, loc, far⟩ := outside nd marks [q, r] many
    obtain ⟨f, good, _⟩ := changed h loc
    have qp : q ≠ p := fun e => far (by rw [← e]; simp)
    have rp : r ≠ p := fun e => far (by rw [← e]; simp)
    have ne := good.edge q r (here qa) (here rb) adj
    rw [good.pin q a qa qp, good.pin r b rb rp] at ne
    rw [pin q a qa, pin r b rb]
    exact ne
  · intro q iq side
    obtain ⟨a, qa⟩ := known q iq
    obtain ⟨p, c, loc, far⟩ := outside nd marks [q] (by change 1 < P.length; omega)
    obtain ⟨f, good, _⟩ := changed h loc
    have qp : q ≠ p := fun e => far (by rw [← e]; simp)
    have ne := good.border q (here qa) side
    rw [good.pin q a qa qp] at ne
    rw [pin q a qa]
    exact ne

private theorem paint (h : (rect n j).minimal w) (nd : P.Nodup)
    (marks : ∀ q, q ∈ P ↔ Marked w q) (free : ∀ q, q ∈ F ↔ Free w q)
    (many : 2 * F.length + 2 < P.length)
    (S : List (Cell n)) (sub : ∀ q, q ∈ S → q ∈ F) : ∃ g, Paint w S g := by
  induction S with
  | nil => exact start h nd marks (by omega)
  | cons x S ih =>
    obtain ⟨g, old⟩ := ih (fun q mem => sub q (List.mem_cons.mpr (.inr mem)))
    obtain ⟨T, B, root, incl, size, cover, closed⟩ :=
      Grow.component (sub x (List.mem_cons.mpr (.inl rfl)))
    obtain ⟨p, c, loc, far⟩ := outside nd marks B (by omega)
    obtain ⟨f, fresh, _⟩ := changed h loc
    let u : Cell n → Fin 4 := fun q => if q ∈ T then f q else g q
    have valid (q : Cell n) (iq : Inside w (x :: S) q) : Here w q := by
      rcases iq with ⟨a, qa⟩ | mem
      · exact here qa
      · exact ((free q).mp (sub q mem)).1
    have keep (q : Cell n) (iq : Inside w (x :: S) q) (out : q ∉ T) :
        Inside w S q := by
      rcases iq with mark | mem
      · exact Or.inl mark
      · exact Or.inr ((List.mem_cons.mp mem).resolve_left (fun e => out (e.symm ▸ root)))
    have agree (q r : Cell n) (inside : q ∈ T) (ir : Inside w (x :: S) r)
        (adj : Touch q r) : u r = f r := by
      by_cases rin : r ∈ T
      · exact if_pos rin
      · have rm : Marked w r :=
          (show Marked w r ∨ r ∈ x :: S from ir).resolve_right (fun mem => rin (closed q inside r adj (sub r mem)))
        obtain ⟨b, rb⟩ := rm
        have rp : r ≠ p := fun eq => far (eq ▸ cover q inside r adj rin)
        exact (show u r = g r from if_neg rin).trans ((old.pin r b rb).trans (fresh.pin r b rb rp).symm)
    refine ⟨u, ?_, ?_, ?_⟩
    · intro q a qa
      have out : q ∉ T := fun mem => ((free q).mp (incl q mem)).2 ⟨a, qa⟩
      exact (show u q = g q from if_neg out).trans (old.pin q a qa)
    · intro q r iq ir adj
      by_cases qin : q ∈ T
      · rw [agree q r qin ir adj, show u q = f q from if_pos qin]
        exact fresh.edge q r (valid q iq) (valid r ir) adj
      by_cases rin : r ∈ T
      · have flip : Touch r q := Or.elim adj Or.inr Or.inl
        rw [agree r q rin iq flip, show u r = f r from if_pos rin]
        exact fresh.edge q r (valid q iq) (valid r ir) adj
      rw [show u q = g q from if_neg qin, show u r = g r from if_neg rin]
      exact old.edge q r (keep q iq qin) (keep r ir rin) adj
    · intro q iq side
      by_cases qin : q ∈ T
      · rw [show u q = f q from if_pos qin]
        exact fresh.border q (valid q iq) side
      · rw [show u q = g q from if_neg qin]
        exact old.border q (keep q iq qin) side

/-- No parity, width or palette restriction is used here. -/
theorem bound (h : (rect n j).minimal w) :
    3 * countWord w ≤ 2 * (w.length * n) + 2 := by
  obtain ⟨P, F, nd, _, marks, free, count, area⟩ := Cells.enumerate w
  by_cases many : 2 * F.length + 2 < P.length
  · obtain ⟨p, c, loc, _⟩ := outside nd marks [] (by change 0 < P.length; omega)
    obtain ⟨g, painted⟩ := paint h nd marks free many F (fun _ mem => mem)
    have all (q : Cell n) (hq : Here w q) : Inside w F q := by
      by_cases qm : Marked w q
      · exact Or.inl qm
      · exact Or.inr ((free q).mpr ⟨hq, qm⟩)
    exact False.elim (h.2.1 (Colouring.complete j g (Colouring.nonempty loc) painted.pin
      (fun q r hq hr => painted.edge q r (all q hq) (all r hr))
      (fun q hq => painted.border q (all q hq))))
  · omega

theorem upper (n j m : Nat) (hn : 0 < n) (hj : 0 < j) (hm : 0 < m) :
    3 * optimum n j m ≤ 2 * (m * n) + 2 := by
  obtain ⟨w, len, h, count⟩ := (optimum_spec n j m hn hj hm).1
  have ub := bound h
  rw [len, count] at ub
  exact ub

end Strip.Cost
