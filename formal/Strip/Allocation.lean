import Strip.Band
import Strip.Angles

/-!
# Assigning actual contact costs to rows

An angle at the two side columns belongs to its vertical neighbour.
All other angles belong to their vertices. On a wholly loose row the
first two cells pay the two adjacent rows. The first and last row
pairs are each treated as a single group.
-/

namespace Strip.Allocation

open Grid Prune Cells Cost Band

abbrev Board (n : Nat) := List (Pins n)
abbrev Point (n : Nat) := Cell n

variable {n : Nat}

inductive Token (n : Nat) where
  | rim (x : Point n)
  | bend (z x : Point n)
  | extra (z : Point n)
  | loose (x : Point n) (b : Bool)
deriving DecidableEq

def Loose (w : Board n) (T : List (Point n)) (x : Point n) : Prop :=
  Free w x ∧ x ∉ T

def EmptyRow (w : Board n) (T : List (Point n)) (r : Nat) : Prop :=
  ∀ i, Loose w T (r,i)

def Valid (w : Board n) (T : List (Point n)) : Token n → Prop
  | .rim x => x ∈ T ∧ Border w x
  | .bend z x => Marked w z ∧ x ∈ Angles.bends T z
  | .extra z => Marked w z ∧ 1 ≤ Angles.extra T z
  | .loose x _ => Loose w T x

noncomputable def owner (w : Board n) (T : List (Point n)) : Token n → Nat := by
  classical
  exact fun a => match a with
  | .rim x => x.1
  | .bend z x => if Centre x.2 then x.1 else z.1
  | .extra z => z.1
  | .loose x _ =>
    if EmptyRow w T x.1 then
      if x.2.val = 0 then x.1-1 else if x.2.val = 1 then x.1+1 else x.1
    else x.1

def zone (w : Board n) (r : Nat) : Nat :=
  if r ≤ 1 then 1 else if w.length ≤ r+2 then w.length-2 else r

def Pays (w : Board n) (T : List (Point n)) (r : Nat) : Prop :=
  ∃ a b : Token n, a ≠ b ∧ Valid w T a ∧ Valid w T b ∧
    zone w (owner w T a) = zone w r ∧ zone w (owner w T b) = zone w r

theorem own {w : Board n} {T : List (Point n)} {r : Nat} {a b : Token n}
    (ne : a ≠ b) (va : Valid w T a) (vb : Valid w T b)
    (ea : owner w T a = r) (eb : owner w T b = r) : Pays w T r :=
  ⟨a, b, ne, va, vb, congrArg (zone w) ea, congrArg (zone w) eb⟩

end Strip.Allocation
