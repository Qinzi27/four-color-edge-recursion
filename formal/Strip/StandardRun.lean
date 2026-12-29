import Strip.RowWindow

/-!
# Five clean rows at widths 15 and 18

The inner three rows are standard at width 15. At width 18 they
are standard or both outside rows lack a second site next to a wall.
An extra clean neighbour on either side excludes this second case.
-/
namespace Strip.StandardRun

open UnitRow

set_option maxHeartbeats 1200000

def Standard (n : Nat) (B : Row) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → B i = if i%3 = 2 then 1 else 0

structure Inner (n : Nat) (A B C : Row) : Prop where
  edge : Edge n B
  need : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ degree A B C i
  cap : ∀ i, 1 ≤ i → i ≤ n → B i = 0 → degree A B C i ≤ 1
  separate : ∀ i, 1 ≤ i → i < n → B i + B (i+1) ≤ 1

structure Outer (n : Nat) (D A : Row) : Prop where
  edge : Edge n D
  cap : ∀ i, 1 ≤ i → i ≤ n → D i = 0 → A i + D (i-1) + D (i+1) ≤ 1

structure Five (n : Nat) (D A B C E : Row) : Prop where
  first : Outer n D A
  a : Inner n D A B
  b : Inner n A B C
  c : Inner n B C E
  last : Outer n E C

variable {n : Nat} {D A B C E F : Row}

private theorem reverse (h : Inner n A B C) : Inner n C B A := by
  have eq (i : Nat) : degree C B A i = degree A B C i := by unfold degree; omega
  refine ⟨h.edge,?_,?_,h.separate⟩
  · intro i a b; rw [eq]; exact h.need i a b
  · intro i a b e; rw [eq]; exact h.cap i a b e

private theorem swap (h : Five n D A B C E) : Five n E C B A D :=
  ⟨h.last,reverse h.c,reverse h.b,reverse h.a,h.first⟩

/-- No three consecutive columns of an inner row contain two tree sites. -/
theorem triple (h : Inner n A B C) (i : Nat) (a : 1 ≤ i) (b : i+2 ≤ n) :
    B i + B (i+1) + B (i+2) ≤ 1 := by
  have left := h.separate i a (by omega)
  have right := h.separate (i+1) (by omega) (by omega)
  rw [show i+1+1 = i+2 by omega] at right
  by_cases empty : B (i+1) = 0
  · have max := h.cap (i+1) (by omega) (by omega) empty
    unfold degree at max
    rw [Nat.add_sub_cancel, show i+1+1 = i+2 by omega] at max
    omega
  · omega

private theorem wall (h : Inner n A B C) (a : Edge n A) (c : Edge n C) (hn : 5 ≤ n) :
    B 2 = 1 ∧ B (n-1) = 1 ∧ B 4 = 0 ∧ B (n-3) = 0 := by
  have lo := h.need 1 (by omega) (by omega)
  have hi := h.need n (by omega) (by omega)
  unfold degree at lo hi
  rw [a.left,c.left,show 1-1 = 0 by decide,h.edge.zero,show 1+1 = 2 by decide] at lo
  rw [a.right,c.right,h.edge.past] at hi
  have left := triple h 2 (by omega) (by omega)
  have right := triple h (n-3) (by omega) (by omega)
  rw [show 2+2 = 4 by decide] at left
  rw [show n-3+2 = n-1 by omega] at right
  omega

private theorem forceBoundary (h : Five n D A B C E) (hn : 8 ≤ n) :
    B 2 = 1 ∧ B 5 = 1 ∧ B (n-4) = 1 ∧ B (n-1) = 1 := by
  obtain ⟨_,_,a4,ar⟩ := wall h.a h.first.edge h.b.edge (by omega)
  obtain ⟨_,_,c4,cr⟩ := wall h.c h.b.edge h.last.edge (by omega)
  obtain ⟨b2,br,_,_⟩ := wall h.b h.a.edge h.c.edge (by omega)
  have lo := h.b.need 4 (by omega) (by omega)
  have hi := h.b.need (n-3) (by omega) (by omega)
  have p := h.b.separate 2 (by omega) (by omega)
  have q := h.b.separate (n-2) (by omega) (by omega)
  have := h.b.edge.bit 5 (by omega) (by omega)
  have := h.b.edge.bit (n-4) (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at lo p
  unfold degree at hi
  rw [show n-3-1=n-4 by omega,show n-3+1=n-2 by omega] at hi
  rw [show n-2+1=n-1 by omega] at q
  omega

private theorem fromCentres (h : Inner n A B C) (div : n%3 = 0)
    (sites : ∀ i, 1 ≤ i → i ≤ n → i%3=2 → B i = 1) : Standard n B := by
  intro i lo hi
  split
  · exact sites i lo hi (by omega)
  · by_cases left : i%3=1
    · have := sites (i+1) (by omega) (by omega) (by omega)
      have := h.separate i lo (by omega)
      omega
    · have := sites (i-1) (by omega) (by omega) (by omega)
      have t := h.separate (i-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel lo] at t
      omega

private theorem offCentre (h : Inner n A B C) (a : Edge n A)
    (std : Standard n B) (div : n%3 = 0) (i : Nat) (hi : i ≤ n+1) (off : i%3 ≠ 2) :
    A i = 0 := by
  by_cases first : i = 0
  · exact first ▸ a.zero
  by_cases last : i = n+1
  · exact last ▸ a.past
  have empty := std i (by omega) (by omega)
  rw [if_neg off] at empty
  have cap := h.cap i (by omega) (by omega) empty
  unfold degree at cap
  by_cases left : i%3=1
  · have x := std (i+1) (by omega) (by omega)
    rw [if_pos (by omega)] at x
    omega
  · have x := std (i-1) (by omega) (by omega)
    rw [if_pos (by omega)] at x
    omega

/-- A standard middle row forces the adjacent inner row to be standard.
A missing centre would make the two adjacent sites depend on D. -/
theorem propagate (out : Outer n D A) (h : Inner n D A B) (k : Inner n A B C)
    (std : Standard n B) (div : n%3 = 0) : Standard n A := by
  apply fromCentres h div
  intro i lo hi mod
  have off := offCentre k h.edge std div
  have am := off (i-2) (by omega) (by omega)
  have al := off (i-1) (by omega) (by omega)
  have ar := off (i+1) (by omega) (by omega)
  have ap := off (i+2) (by omega) (by omega)
  have bl := std (i-1) (by omega) (by omega)
  have br := std (i+1) (by omega) (by omega)
  have bi := std i lo hi
  rw [if_neg (by omega)] at bl br
  rw [if_pos mod] at bi
  have bit := h.edge.bit i lo hi
  by_cases empty : A i = 0
  · have l := h.need (i-1) (by omega) (by omega)
    have r := h.need (i+1) (by omega) (by omega)
    have c := h.cap i lo hi empty
    unfold degree at c l r
    rw [Nat.sub_add_cancel lo,show i-1-1 = i-2 by omega] at l
    rw [Nat.add_sub_cancel,show i+1+1 = i+2 by omega] at r
    have bad := out.cap i lo hi (by omega)
    omega
  · omega

private theorem spread (h : Five n D A B C E) (std : Standard n B) (div : n%3=0) :
    Standard n A ∧ Standard n B ∧ Standard n C :=
  ⟨propagate h.first h.a h.b std div, std, propagate h.last (reverse h.c) (reverse h.b) std div⟩

theorem five15 (h : Five 15 D A B C E) :
    Standard 15 A ∧ Standard 15 B ∧ Standard 15 C := by
  obtain ⟨b2,b5,b11',b14'⟩ := forceBoundary h (by decide)
  have b11 : B 11 = 1 := b11'
  have b14 : B 14 = 1 := b14'
  have t5 := triple h.b 5 (by decide) (by decide)
  have t9 := triple h.b 9 (by decide) (by decide)
  have n7 := h.b.need 7 (by decide) (by decide)
  have n8 := h.b.need 8 (by decide) (by decide)
  have n9 := h.b.need 9 (by decide) (by decide)
  have a7 := triple h.a 7 (by decide) (by decide)
  have c7 := triple h.c 7 (by decide) (by decide)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at t5 t9 n7 n8 n9 a7 c7
  have b8 : B 8 = 1 := by
    have := h.b.edge.bit 8 (by decide) (by decide)
    omega
  apply spread h _ (by decide)
  apply fromCentres h.b (by decide)
  intro i pos small mod
  have cases : i = 2 ∨ i = 5 ∨ i = 8 ∨ i = 11 ∨ i = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The central six positions, indexed 7 through 12. When 8 and 11
are not both occupied, the two flanks must take opposite supports. -/
private theorem central (h : Five 18 D A B C E) :
    (B 8 = 1 ∧ B 11 = 1) ∨ (A 7 = 1 ∧ C 12 = 1) ∨ (A 12 = 1 ∧ C 7 = 1) := by
  have b5 := (forceBoundary h (by decide)).2.1
  have b14 : B 14 = 1 := (forceBoundary h (by decide)).2.2.1
  have t5 := triple h.b 5 (by decide) (by decide)
  have t8 := triple h.b 8 (by decide) (by decide)
  have t9 := triple h.b 9 (by decide) (by decide)
  have t12 := triple h.b 12 (by decide) (by decide)
  have n7 := h.b.need 7 (by decide) (by decide)
  have n8 := h.b.need 8 (by decide) (by decide)
  have n9 := h.b.need 9 (by decide) (by decide)
  have n10 := h.b.need 10 (by decide) (by decide)
  have n11 := h.b.need 11 (by decide) (by decide)
  have n12 := h.b.need 12 (by decide) (by decide)
  have a7 := triple h.a 7 (by decide) (by decide)
  have a8 := triple h.a 8 (by decide) (by decide)
  have a9 := triple h.a 9 (by decide) (by decide)
  have a10 := triple h.a 10 (by decide) (by decide)
  have c7 := triple h.c 7 (by decide) (by decide)
  have c8 := triple h.c 8 (by decide) (by decide)
  have c9 := triple h.c 9 (by decide) (by decide)
  have c10 := triple h.c 10 (by decide) (by decide)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at t5 t8 t9 t12 n7 n8 n9 n10 n11 n12 a7 a8 a9 a10 c7 c8 c9 c10
  omega

private theorem leftExit (h : Five 18 D A B C E) (support : A 7 = 1) : D 2 = 0 := by
  have a2 := (wall h.a h.first.edge h.b.edge (by decide)).1
  have b4 := (wall h.b h.a.edge h.c.edge (by decide)).2.2.1
  have t2 := triple h.a 2 (by decide) (by decide)
  have t5 := triple h.a 5 (by decide) (by decide)
  have n4 := h.a.need 4 (by decide) (by decide)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at t2 t5 n4
  have m3 := h.a.cap 3 (by decide) (by decide) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at m3
  have far := h.first.cap 3 (by decide) (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at far
  omega

private theorem rightExit (h : Five 18 D A B C E) (support : A 12 = 1) : D 17 = 0 := by
  have a17 : A 17 = 1 := (wall h.a h.first.edge h.b.edge (by decide)).2.1
  have b15 : B 15 = 0 := (wall h.b h.a.edge h.c.edge (by decide)).2.2.2
  have t15 := triple h.a 15 (by decide) (by decide)
  have t12 := triple h.a 12 (by decide) (by decide)
  have n15 := h.a.need 15 (by decide) (by decide)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at t15 t12 n15
  have m16 := h.a.cap 16 (by decide) (by decide) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at m16
  have far := h.first.cap 16 (by decide) (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at far
  omega

/-- The nonstandard alternatives force missing second positions at
opposite ends of the two outer rows. -/
theorem five18 (h : Five 18 D A B C E) :
    (Standard 18 A ∧ Standard 18 B ∧ Standard 18 C) ∨
    (D 2 = 0 ∧ E 17 = 0) ∨ (D 17 = 0 ∧ E 2 = 0) := by
  rcases central h with ⟨b8,b11⟩ | ⟨a7,c12⟩ | ⟨a12,c7⟩
  · obtain ⟨b2,b5,b14',b17'⟩ := forceBoundary h (by decide)
    have b14 : B 14 = 1 := b14'
    have b17 : B 17 = 1 := b17'
    left
    apply spread h _ (by decide)
    apply fromCentres h.b (by decide)
    intro i pos small mod
    have cases : i = 2 ∨ i = 5 ∨ i = 8 ∨ i = 11 ∨ i = 14 ∨ i = 17 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact .inr (.inl ⟨leftExit h a7,rightExit (swap h) c12⟩)
  · exact .inr (.inr ⟨rightExit h a12,leftExit (swap h) c7⟩)

/-- Every inner row of a six-row clean interval is standard. -/
theorem six18 (h : Five 18 D A B C E) (k : Five 18 A B C E F) :
    Standard 18 A ∧ Standard 18 B ∧ Standard 18 C ∧ Standard 18 E := by
  obtain ⟨e2,e17',_,_⟩ := wall k.c k.b.edge k.last.edge (by decide)
  have e17 : E 17 = 1 := e17'
  rcases five18 h with ⟨a,b,c⟩ | ⟨_,im⟩ | ⟨_,im⟩
  · exact ⟨a,b,c,propagate k.last (reverse k.c) (reverse k.b) c (by decide)⟩
  · omega
  · omega

/-! Real-grid consequences. y is an absolute, zero-based row. -/
open Grid Prune Cells Incidence RowLedger RowWindow

variable {w : List (Pins n)} {T P S : List (Cell n)} {y m : Nat}

def Run (w : List (Pins n)) (T : List (Cell n)) (y m : Nat) : Prop :=
  y + m ≤ w.length ∧ ∀ r, y ≤ r → r < y+m → row w T r = 0

private theorem inner {a b c : Nat} (L : Layout w T P S) (size : 4*n < countWord w)
    (many : 4 < countWord w) (step : Triple a b c)
    (e : row w T a = 0) (f : row w T b = 0) (g : row w T c = 0) :
    Inner n (X T a) (X T b) (X T c) :=
  ⟨edge L.core.nd f,need L many step f,maxFull L.core.nd step f,spaced L size step e g⟩

theorem subFive (L : Layout w T P S) (size : 4*n < countWord w)
    (many : 4 < countWord w) (run : Run w T y m) (s : Nat) (lo : y ≤ s) (hi : s+5 ≤ y+m) :
    Five n (X T s) (X T (s+1)) (X T (s+2)) (X T (s+3)) (X T (s+4)) := by
  have a := run.2 s lo (by omega)
  have b := run.2 (s+1) (by omega) (by omega)
  have c := run.2 (s+2) (by omega) (by omega)
  have d := run.2 (s+3) (by omega) (by omega)
  have e := run.2 (s+4) (by omega) (by omega)
  exact ⟨⟨edge L.core.nd a,maxOuter L.core.nd (.inr rfl) a⟩,
    inner L size many (.inl ⟨rfl,rfl⟩) a b c,
    inner L size many (.inl ⟨rfl,rfl⟩) b c d,
    inner L size many (.inl ⟨rfl,rfl⟩) c d e,
    ⟨edge L.core.nd e,maxOuter L.core.nd (.inl rfl) e⟩⟩

/-- All internal rows of a clean band of length at least six at width 18. -/
theorem run18 {w : List (Pins 18)} {T P S : List (Cell 18)}
    (L : Layout w T P S) (size : 72 < countWord w)
    (run : Run w T y m) (long : 6 ≤ m) (r : Nat) (lo : y < r) (hi : r+1 < y+m) :
    Standard 18 (X T r) := by
  let s := min (r-1) (y+m-6)
  have near : y ≤ s ∧ s+6 ≤ y+m ∧ s < r ∧ r ≤ s+4 := by dsimp [s]; omega
  have u := subFive L size (by omega) run s near.1 (by omega)
  have v := subFive L size (by omega) run (s+1) (by omega) (by omega)
  obtain ⟨a,b,c,d⟩ := six18 u v
  rcases (show r=s+1 ∨ r=s+2 ∨ r=s+3 ∨ r=s+4 by omega) with ra | rb | rc | rd
  · rw [ra]; exact a
  · rw [rb]; exact b
  · rw [rc]; exact c
  · rw [rd]; exact d

/-- All internal rows of a clean band of length at least five at width 15. -/
theorem run15 {w : List (Pins 15)} {T P S : List (Cell 15)}
    (L : Layout w T P S) (size : 60 < countWord w)
    (run : Run w T y m) (long : 5 ≤ m) (r : Nat) (lo : y < r) (hi : r+1 < y+m) :
    Standard 15 (X T r) := by
  let s := min (r-1) (y+m-5)
  have near : y ≤ s ∧ s+5 ≤ y+m ∧ s < r ∧ r ≤ s+3 := by dsimp [s]; omega
  have u := subFive L size (by omega) run s near.1 near.2.1
  obtain ⟨a,b,c⟩ := five15 u
  rcases (show r=s+1 ∨ r=s+2 ∨ r=s+3 by omega) with ra | rb | rc
  · rw [ra]; exact a
  · rw [rb]; exact b
  · rw [rc]; exact c

/-- At the two shoulders of an exceptional five-row band the side
tree must continue vertically for two rows. -/
private theorem consecutive {w : List (Pins 18)} {T P S : List (Cell 18)}
    {u v d a : Nat} (L : Layout w T P S) (many : 4 < countWord w)
    (lower : Triple u v d) (upper : Triple v d a) (cleanD : row w T d = 0) (cleanA : row w T a = 0)
    (both : X T a 2 = 1 ∧ X T a 17 = 1)
    (miss : X T d 2 = 0 ∨ X T d 17 = 0) :
    0 < row w T v ∧ 0 < row w T u := by
  have nd := L.core.nd
  have de := edge nd cleanD

  have support (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 18) (onSite : X T v i = 1) :
      1 ≤ degree (X T u) (X T v) (X T d) i := by
    obtain ⟨j,rfl⟩ := atCol lo hi
    rw [full T lower]
    exact treeNeed L many ((present nd v j).mp onSite)
  have chargeSide (r : Nat) (seen : 1 ≤ X T r 1 ∨ 1 ≤ X T r 18) : 0 < row w T r := by
    by_cases eq : row w T r = 0
    · have e := edge nd eq
      have l := e.left
      have r' := e.right
      omega
    · omega
  rcases miss with left | right
  · have h1 := need L many upper cleanD 1 (by decide) (by decide)
    have h2 := maxFull nd upper cleanD 2 (by decide) (by decide) left
    have h0 := de.zero
    have d1 := de.left
    have a1 := (edge nd cleanA).left
    have v0 := (bits nd v).zero
    have v1 := bit nd v 1
    simp only [degree,Nat.reduceSub,Nat.reduceAdd] at h1 h2
    have h3 := support 1 (by decide) (by decide) (by omega)
    simp only [degree,Nat.reduceSub,Nat.reduceAdd] at h3
    exact ⟨chargeSide v (.inl (by omega)), chargeSide u (.inl (by omega))⟩
  · have h1 := need L many upper cleanD 18 (by decide) (by decide)
    have h2 := maxFull nd upper cleanD 17 (by decide) (by decide) right
    have h0 : X T d 19 = 0 := de.past
    have d1 := de.right
    have a1 := (edge nd cleanA).right
    have v0 : X T v 19 = 0 := (bits nd v).past
    have v1 := bit nd v 18
    simp only [degree,Nat.reduceSub,Nat.reduceAdd] at h1 h2
    have h3 := support 18 (by decide) (by decide) (by omega)
    simp only [degree,Nat.reduceSub,Nat.reduceAdd] at h3
    exact ⟨chargeSide v (.inr (by omega)), chargeSide u (.inr (by omega))⟩

/-- Exactly five clean rows give three standard interior rows, or
two consecutive positive charges immediately outside each end.
The margins are automatic when the end regions have already been trimmed. -/
theorem fiveOrFees18 {w : List (Pins 18)} {T P S : List (Cell 18)}
    (L : Layout w T P S) (size : 72 < countWord w)
    (run : Run w T y 5) (room : 2 ≤ y) (_endRoom : y+7 ≤ w.length) :
    (Standard 18 (X T (y+1)) ∧ Standard 18 (X T (y+2)) ∧ Standard 18 (X T (y+3))) ∨
    ((0 < row w T (y-1) ∧ 0 < row w T (y-2)) ∧
     (0 < row w T (y+5) ∧ 0 < row w T (y+6))) := by
  have many : 4 < countWord w := by omega
  have h := subFive L size many run y (by omega) (by omega)
  have sol : (X T y 2 = 0 ∨ X T y 17 = 0) →
      (X T (y+4) 2 = 0 ∨ X T (y+4) 17 = 0) →
      (0 < row w T (y-1) ∧ 0 < row w T (y-2)) ∧
      (0 < row w T (y+5) ∧ 0 < row w T (y+6)) := by
    intro missing1 missing2
    obtain ⟨a2,a17,_,_⟩ := wall h.a h.first.edge h.b.edge (by decide)
    obtain ⟨c2,c17,_,_⟩ := wall h.c h.b.edge h.last.edge (by decide)
    constructor
    · exact consecutive (d:=y) (a:=y+1) L many (by unfold Triple; omega)
        (by unfold Triple; omega) (run.2 _ (by omega) (by omega)) (run.2 _ (by omega) (by omega))
        ⟨a2,a17⟩ missing1
    · exact consecutive (d:=y+4) (a:=y+3) L many (by unfold Triple; omega)
        (by unfold Triple; omega) (run.2 _ (by omega) (by omega)) (run.2 _ (by omega) (by omega))
        ⟨c2,c17⟩ missing2
  rcases five18 h with good | ⟨left,right⟩ | ⟨right,left⟩
  · exact .inl good
  · exact .inr (sol (.inl left) (.inr right))
  · exact .inr (sol (.inr right) (.inl left))

end Strip.StandardRun
