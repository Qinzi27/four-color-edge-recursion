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

abbrev Board := List (Pins 18)
abbrev Point := Cell 18

inductive Token where
  | rim (x : Point)
  | bend (z x : Point)
  | extra (z : Point)
  | loose (x : Point) (b : Bool)
deriving DecidableEq

def Loose (w : Board) (T : List Point) (x : Point) : Prop :=
  Free w x ∧ x ∉ T

def EmptyRow (w : Board) (T : List Point) (r : Nat) : Prop :=
  ∀ i, Loose w T (r,i)

def Valid (w : Board) (T : List Point) : Token → Prop
  | .rim x => x ∈ T ∧ Border w x
  | .bend z x => Marked w z ∧ x ∈ Angles.bends T z
  | .extra z => Marked w z ∧ 1 ≤ Angles.extra T z
  | .loose x _ => Loose w T x

noncomputable def owner (w : Board) (T : List Point) : Token → Nat := by
  classical
  exact fun a => match a with
  | .rim x => x.1
  | .bend z x => if Centre x.2 then x.1 else z.1
  | .extra z => z.1
  | .loose x _ =>
    if EmptyRow w T x.1 then
      if x.2.val = 0 then x.1-1 else if x.2.val = 1 then x.1+1 else x.1
    else x.1

def zone (w : Board) (r : Nat) : Nat :=
  if r ≤ 1 then 1 else if w.length ≤ r+2 then w.length-2 else r

def Pays (w : Board) (T : List Point) (r : Nat) : Prop :=
  ∃ a b : Token, a ≠ b ∧ Valid w T a ∧ Valid w T b ∧
    zone w (owner w T a) = zone w r ∧ zone w (owner w T b) = zone w r

theorem own {w : Board} {T : List Point} {r : Nat} {a b : Token}
    (ne : a ≠ b) (va : Valid w T a) (vb : Valid w T b)
    (ea : owner w T a = r) (eb : owner w T b = r) : Pays w T r :=
  ⟨a, b, ne, va, vb, congrArg (zone w) ea, congrArg (zone w) eb⟩

end Strip.Allocation
