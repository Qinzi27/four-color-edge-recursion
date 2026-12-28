import Strip.Label

/-!
# Two matchings forced by the missing colours

The absent non-frame colour pairs every critical cell. The frame colour
pairs the interior cells. Every matched edge crosses the checkerboard
partition. Subtraction then balances the boundary as well, without
asserting a matching along the boundary itself.
-/

namespace Strip.Matching

open Grid Prune Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}

/-- An involution pairing actual neighbours on the specified list. -/
def Perfect (T : List (Cell n)) : Prop :=
  ∃ f : Cell n → Cell n, ∀ x, x ∈ T → f x ∈ T ∧ Touch x (f x) ∧ f (f x) = x

def black (x : Cell n) : Bool := decide ((x.1 + x.2.val) % 2 = 0)
def white (x : Cell n) : Bool := !black x

def Balanced (T : List (Cell n)) : Prop :=
  (T.filter black).length = (T.filter white).length ∧ T.length % 2 = 0

def onSide (w : List (Pins n)) (x : Cell n) : Bool :=
  x.1 == 0 || x.1 + 1 == w.length || x.2.val == 0 || x.2.val + 1 == n

def interior (w : List (Pins n)) (T : List (Cell n)) : List (Cell n) :=
  T.filter (fun x => !onSide w x)

def boundary (w : List (Pins n)) (T : List (Cell n)) : List (Cell n) :=
  T.filter (onSide w)

private theorem interior_iff {x : Cell n} :
    x ∈ interior w T ↔ x ∈ T ∧ ¬ Border w x := by
  have side : onSide w x = true ↔ Border w x := by
    simp [onSide, Border, or_assoc]
  rw [← side]
  simp [interior]

private theorem distinctFilter (test : Cell n → Bool) (nd : T.Nodup) :
    (T.filter test).Nodup := by
  induction T with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have missing : x ∉ xs.filter test := fun h => fresh (List.mem_filter.mp h).1
    cases e : test x with
    | false =>
      rw [List.filter_cons, if_neg (by simp [e])]
      exact ih tail
    | true =>
      rw [List.filter_cons, if_pos e]
      exact List.nodup_cons.mpr ⟨missing, ih tail⟩

private theorem splitLength (test : Cell n → Bool) (L : List (Cell n)) :
    (L.filter test).length + (L.filter (fun x => !test x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases e : test x <;> simp [e] <;> omega

private theorem splitShade (w : List (Pins n)) (L : List (Cell n)) (test : Cell n → Bool) :
    ((boundary w L).filter test).length + ((interior w L).filter test).length =
      (L.filter test).length := by
  unfold boundary interior
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases a : onSide w x <;> cases b : test x <;> simp [a, b] at ih ⊢ <;> omega

private theorem opposite {x y : Cell n} (adj : Touch x y) :
    (x.1 + x.2.val) % 2 ≠ (y.1 + y.2.val) % 2 := by
  rcases adj with (⟨row, col⟩ | ⟨row, col⟩) | (⟨row, col⟩ | ⟨row, col⟩)
  · rw [col]
    omega
  · omega
  · rw [col]
    omega
  · omega

/-- Map the opposite part back onto the part being counted.
Only the source of the cardinality comparison has to be duplicate-free. -/
private theorem compareParts (nd : T.Nodup) (pair : Perfect T) (p q : Cell n → Bool)
    (step : ∀ x y, Touch x y → p x = true → q y = true) :
    (T.filter p).length ≤ (T.filter q).length := by
  obtain ⟨f, matched⟩ := pair
  have sub (x : Cell n) (hx : x ∈ T.filter p) : x ∈ (T.filter q).map f := by
    obtain ⟨mem, px⟩ := List.mem_filter.mp hx
    obtain ⟨fy, edge, back⟩ := matched x mem
    exact List.mem_map.mpr ⟨f x, List.mem_filter.mpr ⟨fy, step x _ edge px⟩, back⟩
  have le := Degree.card_le (distinctFilter p nd) sub
  rw [List.length_map] at le
  exact le

theorem balance (nd : T.Nodup) (pair : Perfect T) : Balanced T := by
  have bw : (T.filter black).length ≤ (T.filter white).length := by
    apply compareParts nd pair
    intro x y adj b
    have diff := opposite adj
    simp [black] at b
    simp [white, black]
    omega
  have wb : (T.filter white).length ≤ (T.filter black).length := by
    apply compareParts nd pair
    intro x y adj a
    have diff := opposite adj
    simp [white, black] at a
    simp [black]
    omega
  have total : (T.filter black).length + (T.filter white).length = T.length :=
    splitLength black T
  exact ⟨Nat.le_antisymm bw wb, by omega⟩

/-- A missing non-frame colour pairs the entire critical region. -/
theorem full (K : Critical w T) {c : Fin 4} (off : c ≠ 1)
    (unused : ∀ q, ¬ Placed w q c) : Perfect T := by
  obtain ⟨f, partners⟩ := Label.partners K c unused
  refine ⟨f, ?_⟩
  intro x hx
  obtain ⟨mem, adj, _, back⟩ := partners x hx (fun _ => off)
  exact ⟨mem, adj, back⟩

/-- At a boundary cell the frame already supplies colour 1. -/
theorem inner (K : Critical w T) (unused : ∀ q, ¬ Placed w q 1) :
    Perfect (interior w T) := by
  obtain ⟨f, partners⟩ := Label.partners K 1 unused
  refine ⟨f, ?_⟩
  intro x hx
  obtain ⟨mem, away⟩ := interior_iff.mp hx
  obtain ⟨fy, adj, rest, back⟩ := partners x mem (fun side => False.elim (away side))
  exact ⟨interior_iff.mpr ⟨fy, fun side => rest side rfl⟩, adj, back⟩

theorem two (h : (rect n 2).minimal w) (many : 2 < countWord w) (K : Critical w T) :
    Perfect T ∧ Perfect (interior w T) := by
  obtain ⟨a, b, _, af, bf, pins⟩ := TwoPalette.reduce h many
  have spare : ∃ c : Fin 4, c ≠ 1 ∧ c ≠ a ∧ c ≠ b := by
    by_cases zero : (0 : Fin 4) ≠ a ∧ (0 : Fin 4) ≠ b
    · exact ⟨0, by decide, zero⟩
    by_cases second : (2 : Fin 4) ≠ a ∧ (2 : Fin 4) ≠ b
    · exact ⟨2, by decide, second⟩
    · exact ⟨3, by decide, by omega, by omega⟩
  obtain ⟨c, cf, ca, cb⟩ := spare
  constructor
  · apply full K cf
    intro q pin
    exact (pins q c pin).elim ca cb
  · apply inner K
    intro q pin
    exact (pins q 1 pin).elim (Ne.symm af) (Ne.symm bf)

/-- The boundary and interior are separately balanced in both shades. -/
theorem census (h : (rect n 2).minimal w) (many : 2 < countWord w) (K : Critical w T) :
    Balanced T ∧ Balanced (interior w T) ∧ Balanced (boundary w T) := by
  obtain ⟨allPairs, innerPairs⟩ := two h many K
  have whole := balance K.nd allPairs
  have mid := balance (distinctFilter (fun x => !onSide w x) K.nd) innerPairs
  have bw := whole.1
  have iw : ((interior w T).filter black).length =
      ((interior w T).filter white).length := mid.1
  have bb := splitShade w T black
  have ww := splitShade w T white
  have total : ((boundary w T).filter black).length +
      ((boundary w T).filter white).length = (boundary w T).length :=
    splitLength black (boundary w T)
  exact ⟨whole, mid, by omega, by omega⟩

end Strip.Matching
