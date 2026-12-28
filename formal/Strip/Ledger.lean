import Strip.Focus

/-!
# Row accounting for the two-colour bound at width eighteen

A cut stores the incidences in each direction separately. Two adjacent
rows must use exactly the same cut. No total cost inequality is a field
of the certificate. Summing the local equalities cancels the cut terms.

The remaining geometric task is Coverage. One has to construct these
records for each actual minimal board, including the tree, endpoint
allocation, isolated-row alternatives, and consistent loans. This file
proves the accounting implication only.
-/

namespace Strip.Ledger

open Grid

/-- Up and down are directions from the tree cell to the pin, from the
vertex of a right angle to its opposite pin, or from lender to borrower.
Vertical tree edges cross the cut without a direction. -/
structure Cut where
  vertical : Nat
  pinUp : Nat
  pinDown : Nat
  bendUp : Nat
  bendDown : Nat
  giveUp : Nat
  giveDown : Nat

def blank : Cut := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- A count of horizontal runs excludes singletons. The field extra
counts redundant pin contacts left over after all angle charges. -/
structure Row where
  pins : Pins 18
  top : Cut
  bot : Cut
  tree : Nat
  loose : Nat
  frame : Nat
  horizontal : Nat
  side : Nat
  runs : Nat
  extra : Nat
  endFrame : Nat
  endTurn : Nat
  tip : Nat

def Row.cost (x : Row) : Nat :=
  x.frame + 2*x.loose + x.extra + x.top.bendUp + x.bot.bendDown

def Row.paid (x : Row) : Nat := x.top.giveUp + x.bot.giveDown
def Row.received (x : Row) : Nat := x.top.giveDown + x.bot.giveUp
def Row.net (x : Row) : Int := (x.cost : Int) + x.received - x.paid

/-- Count every horizontal edge in its row and each vertical edge in
its upper row. This is the row contribution to vertices minus edges. -/
def Row.euler (x : Row) : Int := (x.tree : Int) - x.horizontal - x.bot.vertical

/-- Partition the cells, count all four directions at every tree vertex,
then count the contacts at their pin ends. Each pin uses one contact.
Every angle and each extra component consume a further contact. -/
structure Fits (x : Row) : Prop where
  cells : x.tree + x.loose + pinCount x.pins = 18
  directions : 4*x.tree = 2*x.horizontal + x.top.vertical + x.bot.vertical +
    x.frame + x.side + x.top.pinUp + x.bot.pinDown
  contacts : x.side + x.top.pinDown + x.bot.pinUp =
    pinCount x.pins + x.extra + x.top.bendDown + x.bot.bendUp
  segments : x.runs ≤ x.horizontal
  singles : x.runs = 0 → x.horizontal = 0

/-- Endpoints use distinct frame or bend charges. A tip is a spare
bend on a side edge, separate from the bends used for endpoints. The
other rows can lend two per neighbour when entirely loose, one per
neighbour with two loose cells, or a single unit with one loose cell
and a spare frame contact. In that last case a duplicate contact
can pay a second loan when both neighbours ask on the same side. -/
def Lends (x : Row) : Prop :=
  (0 < x.runs ∧ 2*x.runs = x.endFrame + x.endTurn ∧ x.endFrame ≤ x.frame ∧
    x.endTurn + x.tip ≤ x.top.bendUp + x.bot.bendDown ∧ x.paid ≤ x.tip + 2*x.loose) ∨
  (x.loose = 18 ∧ x.top.giveUp ≤ 2 ∧ x.bot.giveDown ≤ 2) ∨
  (2 ≤ x.loose ∧ x.top.giveUp ≤ 1 ∧ x.bot.giveDown ≤ 1) ∨
  (x.loose = 1 ∧ (x.paid = 0 ∨ (0 < x.frame ∧ x.paid ≤ 1) ∨
    (0 < x.frame ∧ 0 < x.extra ∧ x.paid ≤ 2))) ∨
  (x.runs = 0 ∧ x.loose = 0 ∧ x.paid = 0)

/-- In the one-sided case, there is a spare contact, an incoming loan,
or interior centres whose three-cell neighbourhoods cover sixteen
positions. Every excess position contributes to extra. -/
def Middle (x : Row) : Prop :=
  0 < x.runs ∨ 0 < x.loose ∨ 2 ≤ x.frame ∨
  (x.tree = 0 ∧ 2 ≤ x.received) ∨
  (x.frame = 1 ∧ (0 < x.extra ∨ 0 < x.received ∨
    ∃ q : Nat, 16 ≤ 3*q ∧ 3*q ≤ 16 + x.extra))

/-- In a dry pair without runs, the two corners must contact distinct
boundary tree vertices in the first two rows, or in the last two. -/
def Ends (x y : Row) : Prop :=
  0 < x.runs ∨ 0 < x.loose ∨ 0 < y.runs ∨ 0 < y.loose ∨
  2 ≤ x.frame + y.frame

private theorem reserve (x : Row) (s : Lends x) :
    2 ≤ x.net ∨ (x.runs = 0 ∧ x.loose = 0 ∧
      (x.frame : Int) + x.extra + x.received ≤ x.net) := by
  unfold Row.net Row.cost
  unfold Lends at s
  unfold Row.paid at s ⊢
  rcases s with h | h | h | h | h
  · left; omega
  · left; omega
  · left; omega
  · left; omega
  · right; omega

theorem middle_balance (x : Row) (s : Lends x) (h : Middle x) : 2 ≤ x.net := by
  rcases reserve x s with ok | ⟨dry, noneFree, leftOver⟩
  · exact ok
  rcases h with seg | loose | both | allPins | ⟨one, extra | received | ⟨q, cover, excess⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have many : 6 ≤ q := by omega
    omega

theorem end_balance (x y : Row) (sx : Lends x) (sy : Lends y)
    (h : Ends x y) : 2 ≤ x.net + y.net := by
  unfold Ends at h
  rcases reserve x sx with hx | hx <;> rcases reserve y sy with hy | hy <;> omega

/-- The first potential moves tree-edge, contact and bend counts to a
consistent side of each cut. The second tracks only the two loans. -/
def Cut.adjust (u : Cut) : Int :=
  (u.vertical : Int) + u.bendDown - u.bendUp + u.pinUp - u.pinDown

def Cut.flow (u : Cut) : Int := (u.giveDown : Int) - u.giveUp

private theorem row_identity (x : Row) (h : Fits x) :
    (x.cost : Int) + 3 * (pinCount x.pins : Int) =
      36 + 2*x.euler + x.bot.adjust - x.top.adjust := by
  obtain ⟨area, directions, contacts, _, _⟩ := h
  unfold Row.cost Row.euler Cut.adjust
  omega

private theorem row_flow (x : Row) :
    x.net = (x.cost : Int) + x.top.flow - x.bot.flow := by
  unfold Row.net Row.received Row.paid Cut.flow
  omega

/-- Indices after the bottom cut are the Euler sum, cost and number
of pairs charged at the boundary rate. Allowing those pairs anywhere
only strengthens the accounting lemma. -/
inductive Account : Cut → List (Pins 18) → Cut → Int → Nat → Nat → Prop where
  | nil (t : Cut) : Account t [] t 0 0 0
  | single {d : Cut} {w : List (Pins 18)} {e : Int} {c k : Nat}
      (x : Row) (fx : Fits x) (sx : Lends x) (h : Middle x)
      (rest : Account x.bot w d e c k) :
      Account x.top (x.pins :: w) d (x.euler + e) (x.cost + c) k
  | pair {d : Cut} {w : List (Pins 18)} {e : Int} {c k : Nat}
      (x y : Row) (link : x.bot = y.top) (fx : Fits x) (fy : Fits y)
      (sx : Lends x) (sy : Lends y) (h : Ends x y)
      (rest : Account y.bot w d e c k) :
      Account x.top (x.pins :: y.pins :: w) d
        (x.euler + y.euler + e) (x.cost + y.cost + c) (k + 1)

private theorem count_cons (a : Pins 18) (w : List (Pins 18)) :
    countWord (a :: w) = pinCount a + countWord w := by
  simp [countWord]

private theorem combine {t d : Cut} {w : List (Pins 18)} {e : Int} {c k : Nat}
    (h : Account t w d e c k) :
    (c : Int) + 3 * (countWord w : Int) =
        36 * (w.length : Int) + 2*e + d.adjust - t.adjust ∧
      2 * (w.length : Int) ≤ (c : Int) + t.flow - d.flow + 2 * (k : Int) := by
  induction h with
  | nil t =>
    change (0 : Int) + 3 * 0 = 36 * 0 + 2*0 + t.adjust - t.adjust ∧
      2 * (0 : Int) ≤ 0 + t.flow - t.flow + 2 * 0
    omega
  | single x fx sx h _ ih =>
    have eq := row_identity x fx
    have bd := middle_balance x sx h
    rw [row_flow x] at bd
    rw [count_cons, List.length_cons]
    omega
  | pair x y link fx fy sx sy h _ ih =>
    have eq := row_identity x fx
    have eq' := row_identity y fy
    have bd := end_balance x y sx sy h
    rw [row_flow x, row_flow y, link] at bd
    rw [link] at eq
    rw [count_cons, count_cons, List.length_cons, List.length_cons]
    omega

/-- A nonempty tree contributes Euler sum one. Two pairs (the first
and last two rows) each save two units relative to the middle rate. -/
theorem total {w : List (Pins 18)} {c : Nat} (h : Account blank w blank 1 c 2) :
    2 * w.length ≤ c + 4 ∧ 3 * countWord w + c = 36 * w.length + 2 := by
  have both := combine h
  omega

def Certificate (w : List (Pins 18)) : Prop := ∃ c, Account blank w blank 1 c 2

theorem board {w : List (Pins 18)} (h : Certificate w) :
    3 * countWord w ≤ 34 * w.length + 6 := by
  obtain ⟨c, proof⟩ := h
  have both := total proof
  omega

/-- This is the unproved bridge to the geometry of real obstructions.
The budget counts only prescribed colours. The board may use fewer
than two such colours. -/
def Coverage : Prop :=
  ∀ w : List (Pins 18), 7 ≤ w.length → w.length % 2 = 1 →
    (rect 18 2).minimal w → 2 < countWord w → Certificate w

theorem upper18 (h : Coverage) (m : Nat) (hm : 7 ≤ m) (odd : m % 2 = 1) :
    3 * optimum 18 2 m ≤ 34 * m + 6 := by
  obtain ⟨w, len, minimal, pins⟩ :=
    (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
  by_cases many : 2 < countWord w
  · have good := board (h w (by omega) (by omega) minimal many)
    omega
  · omega

theorem ceiling18 (h : Coverage) : Focus.Ceiling 18 34 3 := by
  refine ⟨6, ?_⟩
  intro m hm odd
  have bd := upper18 h m hm odd
  unfold Affine.residual heightMax
  omega

end Strip.Ledger
