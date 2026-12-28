import Strip.Core

/-!
# Every critical free cell has four distinct directional obstructions

After omitting one critical cell, a colour that is absent in all four
directions would let us put that cell back. Conversely, since each
direction can forbid at most one colour, covering the four colours
exhausts all directions. This accounts for missing sides at corners,
without treating the frame as multiple independently coloured vertices.
-/

namespace Strip.Tight

open Grid Prune Cells Cost Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {q r s : Cell n} {g : Cell n → Fin 4} {d : Fin 4}

/-- Order of directions: up, down, left, right. -/
def Step (q r : Cell n) (d : Fin 4) : Prop :=
  (d = 0 ∧ r.1 + 1 = q.1 ∧ r.2.val = q.2.val) ∨
  (d = 1 ∧ q.1 + 1 = r.1 ∧ q.2.val = r.2.val) ∨
  (d = 2 ∧ r.1 = q.1 ∧ r.2.val + 1 = q.2.val) ∨
  (d = 3 ∧ q.1 = r.1 ∧ q.2.val + 1 = r.2.val)

def Rim (w : List (Pins n)) (q : Cell n) (d : Fin 4) : Prop :=
  (d = 0 ∧ q.1 = 0) ∨ (d = 1 ∧ q.1 + 1 = w.length) ∨
  (d = 2 ∧ q.2.val = 0) ∨ (d = 3 ∧ q.2.val + 1 = n)

/-- Only the frame or a vertex of the actual partial colouring can
block a direction. An unconstrained value outside the board cannot. -/
def Slot (w : List (Pins n)) (T : List (Cell n)) (q : Cell n)
    (g : Cell n → Fin 4) (d c : Fin 4) : Prop :=
  (Rim w q d ∧ c = 1) ∨ ∃ r, Step q r d ∧ Inside w (T.erase q) r ∧ g r = c

theorem direction (adj : Touch q r) : ∃ d, Step q r d := by
  rcases adj with (⟨row, col⟩ | ⟨row, col⟩) | (⟨row, col⟩ | ⟨row, col⟩)
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, row, congrArg Fin.val col⟩)⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, row, col⟩))⟩
  · exact ⟨0, Or.inl ⟨rfl, row, congrArg Fin.val col⟩⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, row, col⟩))⟩

private theorem onRim (side : Border w q) : ∃ d, Rim w q d := by
  rcases side with top | bot | left | right
  · exact ⟨0, Or.inl ⟨rfl, top⟩⟩
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, bot⟩)⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, left⟩))⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, right⟩))⟩

set_option maxHeartbeats 4000000 in
private theorem stepUnique (a : Step q r d) (b : Step q s d) : r = s := by
  unfold Step at a b
  apply Prod.ext
  · omega
  · apply Fin.ext
    omega

private theorem rowBound {i : Nat} {a : Pins n} (h : w[i]? = some a) :
    i < w.length := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    cases i with
    | zero => simp
    | succ i => exact Nat.succ_lt_succ (ih (i := i) (by simpa using h))

set_option maxHeartbeats 4000000 in
private theorem noStep (side : Rim w q d) (step : Step q r d) (hr : Here w r) :
    False := by
  obtain ⟨a, row⟩ := hr
  have lt := rowBound row
  have col := r.2.isLt
  unfold Rim at side
  unfold Step at step
  omega

private theorem real (K : Critical w T) (hr : Inside w (T.erase q) r) : Here w r := by
  rcases hr with ⟨_, pin⟩ | mem
  · exact Cost.here pin
  · exact (K.sub r (List.mem_of_mem_erase mem)).1

theorem slotUnique (K : Critical w T) {a b : Fin 4}
    (ha : Slot w T q g d a) (hb : Slot w T q g d b) : a = b := by
  rcases ha with ⟨rim, eq⟩ | ⟨r, step, ir, eq⟩
  · rcases hb with ⟨_, same⟩ | ⟨s, move, ins, _⟩
    · exact eq.trans same.symm
    · exact False.elim (noStep rim move (real K ins))
  · rcases hb with ⟨rim, _⟩ | ⟨s, move, _, same⟩
    · exact False.elim (noStep rim step (real K ir))
    · exact eq.symm.trans ((congrArg g (stepUnique step move)).trans same)

set_option maxHeartbeats 4000000 in
private theorem finiteFour (a b c d e : Fin 4)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    a = e ∨ b = e ∨ c = e ∨ d = e := by
  omega

/-- Choose a direction for each colour and prove that every direction is used.
The statement only needs a functional relation, with no totality assumed. -/
private theorem four (R : Fin 4 → Fin 4 → Prop)
    (uniq : ∀ d a b, R d a → R d b → a = b)
    (surj : ∀ c, ∃ d, R d c) :
    (∀ d, ∃ c, R d c) ∧ (∀ d e c, R d c → R e c → d = e) := by
  let f : Fin 4 → Fin 4 := fun c => Classical.choose (surj c)
  have spec (c : Fin 4) : R (f c) c := Classical.choose_spec (surj c)
  have ne {a b : Fin 4} (ab : a ≠ b) : f a ≠ f b := by
    intro eq
    have same := spec a
    rw [eq] at same
    exact ab (uniq _ _ _ same (spec b))
  have reach (d : Fin 4) : ∃ c, f c = d := by
    rcases finiteFour (f 0) (f 1) (f 2) (f 3) d
      (ne (show (0 : Fin 4) ≠ 1 by decide)) (ne (show (0 : Fin 4) ≠ 2 by decide))
      (ne (show (0 : Fin 4) ≠ 3 by decide)) (ne (show (1 : Fin 4) ≠ 2 by decide))
      (ne (show (1 : Fin 4) ≠ 3 by decide)) (ne (show (2 : Fin 4) ≠ 3 by decide)) with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  constructor
  · intro d
    obtain ⟨c, rfl⟩ := reach d
    exact ⟨c, spec c⟩
  · intro d e c hd he
    obtain ⟨a, rfl⟩ := reach d
    obtain ⟨b, rfl⟩ := reach e
    exact congrArg f ((uniq _ _ _ (spec a) hd).trans (uniq _ _ _ (spec b) he).symm)

/-- Every single-cell deletion witness sees a permutation of the four colours. -/
theorem saturated (K : Critical w T) (hq : q ∈ T) (hg : Paint w (T.erase q) g) :
    (∀ d, ∃ c, Slot w T q g d c) ∧
    (∀ d e c, Slot w T q g d c → Slot w T q g e c → d = e) := by
  apply four (Slot w T q g) (fun _ _ _ => slotUnique K)
  intro c
  rcases Core.covered K hq hg c with ⟨side, eq⟩ | ⟨r, adj, ins, eq⟩
  · obtain ⟨d, rim⟩ := onRim side
    exact ⟨d, Or.inl ⟨rim, eq⟩⟩
  · obtain ⟨d, step⟩ := direction adj
    exact ⟨d, Or.inr ⟨r, step, ins, eq⟩⟩

/-- No omitted free cell can touch the critical region. -/
theorem closed (K : Critical w T) (hq : q ∈ T) (adj : Touch q r)
    (fr : Free w r) : r ∈ T := by
  obtain ⟨g, hg⟩ := K.drop q hq
  obtain ⟨d, step⟩ := direction adj
  obtain ⟨_, slot⟩ := (saturated K hq hg).1 d
  rcases slot with ⟨rim, _⟩ | ⟨s, move, ins, _⟩
  · exact False.elim (noStep rim step fr.1)
  · have eq := stepUnique step move
    subst s
    rcases ins with pin | mem
    · exact False.elim (fr.2 pin)
    · exact List.mem_of_mem_erase mem

theorem noCorner (K : Critical w T) (hq : q ∈ T) :
    ¬ ((q.1 = 0 ∨ q.1 + 1 = w.length) ∧ (q.2.val = 0 ∨ q.2.val + 1 = n)) := by
  rintro ⟨row, col⟩
  obtain ⟨g, hg⟩ := K.drop q hq
  have v : ∃ i : Fin 4, Rim w q i ∧ i.val < 2 := by
    rcases row with a | b
    · exact ⟨0, Or.inl ⟨rfl, a⟩, by decide⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, b⟩), by decide⟩
  have h : ∃ i : Fin 4, Rim w q i ∧ 2 ≤ i.val := by
    rcases col with a | b
    · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, a⟩)), by decide⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, b⟩)), by decide⟩
  obtain ⟨i, ri, li⟩ := v
  obtain ⟨k, rk, lk⟩ := h
  have eq := (saturated K hq hg).2 i k 1 (Or.inl ⟨ri, rfl⟩) (Or.inl ⟨rk, rfl⟩)
  omega

theorem distinct (K : Critical w T) (hq : q ∈ T) (hg : Paint w (T.erase q) g)
    (hr : Inside w (T.erase q) r) (hs : Inside w (T.erase q) s)
    (qr : Touch q r) (qs : Touch q s) (same : g r = g s) : r = s := by
  obtain ⟨d, sd⟩ := direction qr
  obtain ⟨e, se⟩ := direction qs
  have eq := (saturated K hq hg).2 d e (g s) (Or.inr ⟨r, sd, hr, same⟩)
    (Or.inr ⟨s, se, hs, rfl⟩)
  subst e
  exact stepUnique sd se

/-- No two distinct neighbours of a critical cell bear the same pin. -/
theorem pins (K : Critical w T) (hq : q ∈ T) {c : Fin 4}
    (hr : Placed w r c) (hs : Placed w s c) (qr : Touch q r) (qs : Touch q s) :
    r = s := by
  obtain ⟨g, hg⟩ := K.drop q hq
  exact distinct K hq hg (Or.inl ⟨c, hr⟩) (Or.inl ⟨c, hs⟩) qr qs
    ((hg.pin _ _ hr).trans (hg.pin _ _ hs).symm)

/-- A frame side has already used colour 1 in the deletion witness. -/
theorem avoidsFrame (K : Critical w T) (hq : q ∈ T) (hg : Paint w (T.erase q) g)
    (side : Border w q) (qr : Touch q r) (hr : Inside w (T.erase q) r) :
    g r ≠ 1 := by
  intro eq
  obtain ⟨d, rd⟩ := onRim side
  obtain ⟨e, se⟩ := direction qr
  have same := (saturated K hq hg).2 d e 1 (Or.inl ⟨rd, rfl⟩)
    (Or.inr ⟨r, se, hr, eq⟩)
  subst e
  exact noStep rd se (real K hr)

/-- A colour absent from all pins has to come from a critical neighbour,
unless the frame can supply it. Uniqueness follows from distinct. -/
theorem missing (K : Critical w T) (hq : q ∈ T) (hg : Paint w (T.erase q) g)
    (c : Fin 4) (unused : ∀ r, ¬ Placed w r c) (off : Border w q → c ≠ 1) :
    ∃ r, r ∈ T ∧ Touch q r ∧ g r = c := by
  rcases Core.covered K hq hg c with ⟨side, eq⟩ | ⟨r, adj, ins, eq⟩
  · exact False.elim (off side eq)
  · rcases ins with ⟨a, pin⟩ | mem
    · have ac := (hg.pin r a pin).symm.trans eq
      exact False.elim (unused r (ac ▸ pin))
    · exact ⟨r, List.mem_of_mem_erase mem, adj, eq⟩

/-- With two colours absent from all pins, no interior critical vertex
can be a leaf. -/
theorem interior (K : Critical w T) (hq : q ∈ T) (inner : ¬ Border w q)
    {a b : Fin 4} (ab : a ≠ b)
    (ua : ∀ r, ¬ Placed w r a) (ub : ∀ r, ¬ Placed w r b) :
    ∃ r s, r ∈ T ∧ s ∈ T ∧ Touch q r ∧ Touch q s ∧ r ≠ s := by
  obtain ⟨g, hg⟩ := K.drop q hq
  obtain ⟨r, hr, qr, ra⟩ := missing K hq hg a ua (fun side => False.elim (inner side))
  obtain ⟨s, hs, qs, sb⟩ := missing K hq hg b ub (fun side => False.elim (inner side))
  exact ⟨r, s, hr, hs, qr, qs, fun eq =>
    ab (ra.symm.trans ((congrArg g eq).trans sb))⟩

end Strip.Tight
