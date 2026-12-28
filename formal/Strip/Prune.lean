import Strip.Grid

/-!
# Local pruning rules for real framed rectangles

A release is made at the selected coordinate of the original word. A
completion after that release changes its colour and respects every
other pin, the grid edges and the four sides of the frame. This justifies
two local exclusions. It does not certify any frontier transition table.
-/

namespace Strip.Prune

open Strip.Grid

abbrev Cell (n : Nat) := Nat × Fin n

variable {n j : Nat} {w : List (Pins n)} {p : Cell n} {c : Fin 4}

def Here (w : List (Pins n)) (p : Cell n) : Prop :=
  ∃ a, w[p.1]? = some a

def Placed (w : List (Pins n)) (p : Cell n) (c : Fin 4) : Prop :=
  ∃ a, w[p.1]? = some a ∧ a p.2 = some c

def Forward (p q : Cell n) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2.val + 1 = q.2.val)

def Touch (p q : Cell n) : Prop := Forward p q ∨ Forward q p

def Border (w : List (Pins n)) (p : Cell n) : Prop :=
  p.1 = 0 ∨ p.1 + 1 = w.length ∨ p.2.val = 0 ∨ p.2.val + 1 = n

structure Good (w : List (Pins n)) (p : Cell n) (g : Cell n → Fin 4) : Prop where
  pin : ∀ q k, Placed w q k → q ≠ p → g q = k
  edge : ∀ q r, Here w q → Here w r → Touch q r → g q ≠ g r
  border : ∀ q, Here w q → Border w q → g q ≠ 1

def Trace (j : Nat) (w : List (Pins n)) (f : Nat → Full n) : Prop :=
  ∀ r a, w[r]? = some a → (rect n j).edge (f r) a (f (r+1))

theorem trace_iff (j : Nat) (w : List (Pins n)) (x z : Full n) :
    (rect n j).walk x w z ↔ ∃ f : Nat → Full n, f 0 = x ∧ Trace j w f ∧ f w.length = z := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨fun _ => x, rfl, by intro r a e; simp at e, h⟩
    · rintro ⟨f, hx, _, hz⟩
      exact hx.symm.trans hz
  | cons b w ih =>
    constructor
    · intro h
      obtain ⟨y, edge, rest⟩ := h
      obtain ⟨g, hg, t, last⟩ := (ih y).mp rest
      let f : Nat → Full n := fun k => match k with
        | 0 => x
        | m+1 => g m
      refine ⟨f, rfl, ?_, last⟩
      intro r a mem
      cases r with
      | zero =>
        have eq : b = a := by simpa using mem
        subst a
        change (rect n j).edge x b (g 0)
        rw [hg]
        exact edge
      | succ k => exact t k a (by simpa using mem)
    · rintro ⟨f, rfl, t, last⟩
      refine ⟨f 1, t 0 b (by simp), (ih (f 1)).mpr ⟨fun k => f (k+1), rfl, ?_, last⟩⟩
      intro r a mem
      exact t (r+1) a (by simpa using mem)

private theorem eraseAt {r : Nat} {i : Fin n} {a : Pins n}
    (row : w[r]? = some a) (pin : a i = some c) (j : Nat) :
    ∃ v, (rect n j).one w v ∧ v.length = w.length ∧
      ∀ t b, w[t]? = some b → ∃ d, v[t]? = some d ∧
        ∀ k, d k = if t = r ∧ k = i then none else b k := by
  induction w generalizing r with
  | nil => simp at row
  | cons b w ih =>
    cases r with
    | zero =>
      have eq : b = a := by simpa using row
      subst b
      let d : Pins n := fun k => if k = i then none else a k
      refine ⟨d :: w, ⟨[], w, a, d, ⟨i, c, pin, fun _ => rfl⟩, rfl, rfl⟩, rfl, ?_⟩
      intro t z e
      cases t with
      | zero =>
        have ez : a = z := by simpa using e
        subst z
        exact ⟨d, by simp, by intro k; simp [d]⟩
      | succ t => exact ⟨z, by simpa using e, by intro k; simp⟩
    | succ r =>
      obtain ⟨v, ⟨u, t, old, fresh, how, eq, out⟩, len, info⟩ :=
        ih (r := r) (by simpa using row)
      refine ⟨b :: v, ⟨b :: u, t, old, fresh, how, ?_, ?_⟩, by simp [len], ?_⟩
      · exact congrArg (fun xs => b :: xs) eq
      · exact congrArg (fun xs => b :: xs) out
      intro m z e
      cases m with
      | zero =>
        have ez : b = z := by simpa using e
        subst z
        exact ⟨b, by simp, by intro k; simp⟩
      | succ m =>
        obtain ⟨d, hd, hw⟩ := info m z (by simpa using e)
        exact ⟨d, by simpa using hd, by intro k; simpa using hw k⟩

/-- Every pin of a minimal rectangle admits a genuine changed completion. -/
theorem changed (h : (rect n j).minimal w) (pin : Placed w p c) :
    ∃ g, Good w p g ∧ g p ≠ c := by
  obtain ⟨a, ra, pa⟩ := pin
  obtain ⟨v, del, len, info⟩ := eraseAt ra pa j
  obtain ⟨z, ⟨x, init, path⟩, stop⟩ := h.2.2 v del
  obtain ⟨f, first, t, last⟩ := (trace_iff j v x z).mp path
  rw [len] at last
  let g : Cell n → Fin 4 := fun q => f (q.1+1) q.2
  have hold (q : Cell n) (k : Fin 4) (hq : Placed w q k) (ne : q ≠ p) : g q = k := by
    obtain ⟨b, rb, pb⟩ := hq
    obtain ⟨d, rd, hd⟩ := info q.1 b rb
    have neq : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun e => ne (Prod.ext e.1 e.2)
    exact (t _ _ rd).2.2.2 q.2 k (by rw [hd, if_neg neq, pb])
  have fw (q r : Cell n) (hr : Here w r) (step : Forward q r) : g q ≠ g r := by
    obtain ⟨b, rb⟩ := hr
    obtain ⟨d, rd, _⟩ := info r.1 b rb
    have ed := t _ _ rd
    unfold g
    rcases step with ⟨row, col⟩ | ⟨row, col⟩
    · rw [row, col]
      exact ed.1 r.2
    · rw [row]
      exact ed.2.1 q.2 r.2 col
  refine ⟨g, ⟨hold, ?_, ?_⟩, ?_⟩
  · intro q r hq hr step
    exact step.elim (fw q r hr) (fun e => Ne.symm (fw r q hq e))
  · intro q hq side
    obtain ⟨b, rb⟩ := hq
    obtain ⟨d, rd, _⟩ := info q.1 b rb
    have ed := t _ _ rd
    rcases side with top | bottom | lr
    · have up := ed.1 q.2
      have prev : f q.1 q.2 = 1 := by rw [top, first]; exact init q.2
      rw [prev] at up
      exact Ne.symm up
    · unfold g
      rw [bottom, last]
      exact stop q.2
    · exact ed.2.2.1 q.2 lr
  · intro old
    apply h.2.1
    refine ⟨z, ⟨x, init, (trace_iff j w x z).mpr ⟨f, first, ?_, last⟩⟩, stop⟩
    intro r b rb
    obtain ⟨d, rd, _⟩ := info r b rb
    have ed := t _ _ rd
    refine ⟨ed.1, ed.2.1, ed.2.2.1, ?_⟩
    intro i k pk
    change g (r, i) = k
    by_cases eq : ((r, i) : Cell n) = p
    · rw [eq]
      have re : r = p.1 := congrArg Prod.fst eq
      have ie : i = p.2 := congrArg Prod.snd eq
      rw [re, ra] at rb
      have eb : a = b := Option.some.inj rb
      subst b
      rw [ie, pa] at pk
      exact old.trans (Option.some.inj pk)
    · exact hold (r, i) k ⟨b, rb, pk⟩ eq

private theorem here_of_pin (hp : Placed w p c) : Here w p := by
  obtain ⟨a, row, _⟩ := hp
  exact ⟨a, row⟩

private theorem apart {q : Cell n} (adj : Touch p q) : q ≠ p := by
  intro eq
  subst q
  have no : ¬ Forward p p := by
    intro h
    rcases h with ⟨row, _⟩ | ⟨_, col⟩ <;> omega
  exact adj.elim no no

set_option maxHeartbeats 4000000 in
private theorem locked : ∀ c a b d x : Fin 4,
    c ≠ a → c ≠ b → c ≠ d → a ≠ b → a ≠ d → b ≠ d →
    x ≠ a → x ≠ b → x ≠ d → x = c := by
  intro c a b d x ca cb cd ab ad bd xa xb xd; omega

variable {q r u : Cell n} {a b d : Fin 4}

private theorem equal_neighbors (h : (rect n j).minimal w)
    (hp : Placed w p c) (hq : Placed w q a) (hr : Placed w r b)
    (pq : Touch p q) (pr : Touch p r)
    (ca : c ≠ a) (cb : c ≠ b) (cd : c ≠ d) (ad : a ≠ d) (bd : b ≠ d)
    (avoid : ∀ g, Good w p g → g p ≠ d) : a = b := by
  obtain ⟨g, legal, ne⟩ := changed h hp
  have xa := legal.edge p q (here_of_pin hp) (here_of_pin hq) pq
  have xb := legal.edge p r (here_of_pin hp) (here_of_pin hr) pr
  rw [legal.pin q a hq (apart pq)] at xa
  rw [legal.pin r b hr (apart pr)] at xb
  by_cases ab : a = b
  · exact ab
  · exact False.elim (ne (locked c a b d (g p) ca cb cd ab ad bd xa xb (avoid g legal)))

/-- The frame supplies a third forbidden colour. The three original pins
must avoid the frame colour; this condition is explicit even for a
neighbour which is not on the frame. -/
theorem frame (h : (rect n j).minimal w)
    (hp : Placed w p c) (hq : Placed w q a) (hr : Placed w r b)
    (pq : Touch p q) (pr : Touch p r) (side : Border w p)
    (ca : c ≠ a) (cb : c ≠ b) (cd : c ≠ 1) (ad : a ≠ 1) (bd : b ≠ 1) :
    a = b :=
  equal_neighbors h hp hq hr pq pr ca cb cd ad bd
    (fun _ legal => legal.border p (here_of_pin hp) side)

/-- A cell u adjacent to the released pin sees every colour except d on
other retained pins. It must take d. The two other neighbours q,r of
the released pin must therefore agree if their original colours and
the original colour of p avoid d and the two pinned edges are proper.
No direction or unproved global restriction on the palette is assumed. -/
theorem hole (h : (rect n j).minimal w)
    (hp : Placed w p c) (hq : Placed w q a) (hr : Placed w r b)
    (pq : Touch p q) (pr : Touch p r) (hu : Here w u) (pu : Touch p u)
    (cover : ∀ k : Fin 4, k ≠ d → ∃ s, s ≠ p ∧ Placed w s k ∧ Touch u s)
    (ca : c ≠ a) (cb : c ≠ b) (cd : c ≠ d) (ad : a ≠ d) (bd : b ≠ d) :
    a = b := by
  apply equal_neighbors h hp hq hr pq pr ca cb cd ad bd
  intro g legal
  have forced : g u = d := by
    by_cases e : g u = d
    · exact e
    · obtain ⟨s, sp, hs, us⟩ := cover (g u) e
      exact False.elim (legal.edge u s hu (here_of_pin hs) us
        (legal.pin s (g u) hs sp).symm)
  have ne := legal.edge p u (here_of_pin hp) hu pu
  rw [forced] at ne
  exact ne

end Strip.Prune
