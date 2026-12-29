import Std

/-!
# A row of cost one cannot have three clean neighbours on each side

Columns are numbered from one and padded with zero on the left and right.
For each non-tree site in a clean row its full degree into the tree is one.
The outer rows only require an upper bound on contacts inside the window.
The proof is local and uses neither labels nor a search over configurations.
-/
namespace Strip.UnitRow

set_option maxHeartbeats 2000000

abbrev Row := Nat → Nat

def degree (A B C : Row) (i : Nat) : Nat := A i + C i + B (i-1) + B (i+1)

def fee (n : Nat) (U X D : Row) (i : Nat) : Nat :=
  if X i = 1 then (if i = 1 ∨ i = n then 1 else 0)
  else if degree U X D i = 0 then 2 else degree U X D i - 1

def charge (n : Nat) (U X D : Row) : Nat :=
  ((List.range n).map (fun j => fee n U X D (j+1))).sum

structure Bits (n : Nat) (B : Row) : Prop where
  zero : B 0 = 0
  past : B (n+1) = 0
  bit : ∀ i, 1 ≤ i → i ≤ n → B i ≤ 1

structure Edge (n : Nat) (B : Row) : Prop extends Bits n B where
  left : B 1 = 0
  right : B n = 0

/-- U is immediately next to X, L is two rows away, Z is outermost. -/
structure Side (n : Nat) (X U L Z : Row) : Prop where
  near : Edge n U
  mid : Edge n L
  far : Edge n Z
  nearNeed : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ degree X U L i
  midNeed : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ degree U L Z i
  nearMax : ∀ i, 1 ≤ i → i ≤ n → U i = 0 → degree X U L i ≤ 1
  midMax : ∀ i, 1 ≤ i → i ≤ n → L i = 0 → degree U L Z i ≤ 1
  farMax : ∀ i, 1 ≤ i → i ≤ n → Z i = 0 → L i + Z (i-1) + Z (i+1) ≤ 1
  separate : ∀ i, 1 ≤ i → i < n → L i + L (i+1) ≤ 1


structure Window (n : Nat) (X U L Z D R W : Row) : Prop where
  middle : Bits n X
  above : Side n X U L Z
  below : Side n X D R W
  separate : ∀ i, 1 ≤ i → i < n → X i + X (i+1) ≤ 1
  tree : ∀ i, 1 ≤ i → i ≤ n → X i = 1 → 1 ≤ degree U X D i

variable {n f : Nat} {X U L Z D R W : Row}

private theorem summand (a : Nat) {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | m
    · omega
    · have := ih m
      omega

private theorem oneAt (l : List Nat) (p : Nat → Nat) (nd : l.Nodup)
    (e : (l.map p).sum = 1) :
    ∃ i ∈ l, p i = 1 ∧ ∀ j ∈ l, j ≠ i → p j = 0 := by
  induction l with
  | nil => simp at e
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons] at e
    obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
    by_cases pa : p a = 0
    · obtain ⟨i,hi,v,others⟩ := ih nt (by omega)
      refine ⟨i,by simp [hi],v,?_⟩
      intro j hj ne
      rcases List.mem_cons.mp hj with rfl | m
      · exact pa
      · exact others j m ne
    · refine ⟨a, by simp, by omega, ?_⟩
      intro j hj ne
      have jm := (List.mem_cons.mp hj).resolve_left ne
      have small := summand (p j) (List.mem_map_of_mem (f:=p) jm)
      omega

/-- Unique exceptional column f of the central row. -/
private structure Paid (n f : Nat) (X U L Z D R W : Row) : Prop extends Window n X U L Z D R W where
  first : 1 ≤ f
  last : f ≤ n
  extra : X f = 0 ∧ degree U X D f = 2
  need : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ degree U X D i
  cap : ∀ i, 1 ≤ i → i ≤ n → X i = 0 → degree U X D i ≤ 2
  clean : ∀ i, 1 ≤ i → i ≤ n → X i = 0 → i ≠ f → degree U X D i ≤ 1

private theorem witness (h : Window n X U L Z D R W) (hn : 2 ≤ n)
    (one : charge n U X D = 1) : ∃ f, Paid n f X U L Z D R W := by
  have ends (i : Nat) (a : 1 ≤ i) (b : i ≤ n) (x : X i = 1) : i ≠ 1 ∧ i ≠ n := by
    have tr := h.tree i a b x
    unfold degree at tr
    constructor
    · rintro rfl
      have := h.separate 1 (by omega) (by omega)
      have := h.above.near.left
      have := h.below.near.left
      have := h.middle.zero
      rw [show 1-1 = 0 by decide] at tr
      omega
    · rintro rfl
      have := h.separate (i-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
      have := h.above.near.right
      have := h.below.near.right
      have := h.middle.past
      omega
  obtain ⟨j,jmem,hit,zero⟩ := oneAt (List.range n) _ List.nodup_range one
  have jlt := List.mem_range.mp jmem
  change fee n U X D (j+1) = 1 at hit
  have selected : X (j+1) = 0 ∧ degree U X D (j+1) = 2 := by
    have := h.middle.bit (j+1) (by omega) (by omega)
    by_cases eq : X (j+1) = 1
    · obtain ⟨left,right⟩ := ends (j+1) (by omega) (by omega) eq
      rw [fee,if_pos eq,if_neg (show ¬(j+1 = 1 ∨ j+1 = n) by omega)] at hit
      omega
    · unfold fee at hit
      split at hit <;> first | omega | split at hit <;> omega
  have other (i : Nat) (a : 1 ≤ i) (b : i ≤ n) (off : X i = 0) (ne : i ≠ j+1) :
      degree U X D i = 1 := by
    have z : fee n U X D (i-1+1) = 0 := zero (i-1) (List.mem_range.mpr (by omega)) (by omega)
    rw [Nat.sub_add_cancel a] at z
    simp only [fee,off,Nat.zero_ne_one,if_false] at z
    split at z <;> omega
  refine ⟨j+1,h,by omega,by omega,selected,?_,?_,?_⟩
  · intro i a b
    have := h.middle.bit i a b
    by_cases x : X i = 1
    · exact h.tree i a b x
    by_cases ij : i = j+1
    · rw [ij]; omega
    have := other i a b (by omega) ij
    omega
  · intro i a b x
    by_cases ij : i = j+1
    · rw [ij]; omega
    have := other i a b x ij
    omega
  · intro i a b x ne
    exact Nat.le_of_eq (other i a b x ne)

/-! Reversal of columns and of rows. -/
private def flip (n : Nat) (A : Row) : Row := fun i => A (n+1-i)

private theorem reverseDegree {A B C : Row} {i : Nat} (a : 1 ≤ i) (b : i ≤ n) :
    degree (flip n A) (flip n B) (flip n C) i = degree A B C (n+1-i) := by
  unfold degree flip
  rw [show n+1-(i-1) = n+1-i+1 by omega, show n+1-(i+1) = n+1-i-1 by omega]
  omega

private theorem flipBits (h : Bits n X) : Bits n (flip n X) := by
  constructor
  · exact h.past
  · simp only [flip,Nat.sub_self,h.zero]
  · intro i a b; exact h.bit _ (by omega) (by omega)

private theorem flipEdge (h : Edge n U) : Edge n (flip n U) := by
  refine ⟨flipBits h.toBits,?_,?_⟩
  · exact h.right
  · simp only [flip,show n+1-n = 1 by omega,h.left]

private theorem flipSep (sep : ∀ i, 1 ≤ i → i < n → X i + X (i+1) ≤ 1)
    (i : Nat) (a : 1 ≤ i) (b : i < n) : flip n X i + flip n X (i+1) ≤ 1 := by
  have := sep (n+1-(i+1)) (by omega) (by omega)
  rw [show n+1-(i+1)+1 = n+1-i by omega] at this
  unfold flip
  omega

private theorem flipSide (h : Side n X U L Z) :
    Side n (flip n X) (flip n U) (flip n L) (flip n Z) := by
  refine ⟨flipEdge h.near,flipEdge h.mid,flipEdge h.far,?_,?_,?_,?_,?_,flipSep h.separate⟩
  · intro i a b; rw [reverseDegree a b]; exact h.nearNeed _ (by omega) (by omega)
  · intro i a b; rw [reverseDegree a b]; exact h.midNeed _ (by omega) (by omega)
  · intro i a b e; rw [reverseDegree a b]; exact h.nearMax _ (by omega) (by omega) e
  · intro i a b e; rw [reverseDegree a b]; exact h.midMax _ (by omega) (by omega) e
  · intro i a b e
    have := h.farMax (n+1-i) (by omega) (by omega) e
    unfold flip
    rw [show n+1-(i-1) = n+1-i+1 by omega, show n+1-(i+1) = n+1-i-1 by omega]
    omega

private theorem mirror (h : Paid n f X U L Z D R W) :
    Paid n (n+1-f) (flip n X) (flip n U) (flip n L) (flip n Z) (flip n D) (flip n R) (flip n W) := by
  have a := h.first
  have b := h.last
  refine ⟨⟨flipBits h.middle,flipSide h.above,flipSide h.below,flipSep h.separate,?_⟩,
    by omega,by omega,?_,?_,?_,?_⟩
  · intro i c d e; rw [reverseDegree c d]; exact h.tree _ (by omega) (by omega) e
  · rw [reverseDegree (by omega) (by omega)]
    unfold flip
    rw [show n+1-(n+1-f) = f by omega]
    exact h.extra
  · intro i c d; rw [reverseDegree c d]; exact h.need _ (by omega) (by omega)
  · intro i c d e; rw [reverseDegree c d]; exact h.cap _ (by omega) (by omega) e
  · intro i c d e ne; rw [reverseDegree c d]; exact h.clean _ (by omega) (by omega) e (by omega)

private theorem swap (h : Paid n f X U L Z D R W) : Paid n f X D R W U L Z := by
  have e (i : Nat) : degree D X U i = degree U X D i := by unfold degree; omega
  refine ⟨⟨h.middle,h.below,h.above,h.separate,?_⟩,h.first,h.last,?_,?_,?_,?_⟩
  · intro i a b x; rw [e]; exact h.tree i a b x
  · rw [e]; exact h.extra
  · intro i a b; rw [e]; exact h.need i a b
  · intro i a b x; rw [e]; exact h.cap i a b x
  · intro i a b x ne; rw [e]; exact h.clean i a b x ne

/-! Starting at the left wall, force the first two standard locations.
The middle of each side has no adjacent tree sites. -/
private theorem sideStart (s : Side n X U L Z) (hn : 8 ≤ n) (x1 : X 1 = 0) :
    U 2 = 1 ∧ U 3 = 0 ∧ U 4 = 0 ∧ L 4 = 0 := by
  have a := s.near.left
  have b := s.mid.left
  have c := s.far.left
  have a0 := s.near.zero
  have b0 := s.mid.zero
  have a1 := s.nearNeed 1 (by omega) (by omega)
  have b1 := s.midNeed 1 (by omega) (by omega)
  have a2 := s.near.bit 2 (by omega) (by omega)
  have b2 := s.separate 2 (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at a1 b1 b2
  have b3 := s.midMax 3 (by omega) (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at b3
  have a3 := s.nearMax 3 (by omega) (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at a3
  omega

private theorem forced (h : Paid n f X U L Z D R W) (hn : 8 ≤ n) :
    X 2 = 1 ∧ X 5 = 1 ∧ U 5 = 1 ∧ X 7 = 0 := by
  have a := h.above.near.left
  have b := h.below.near.left
  have x0 := h.middle.zero
  have x1 := h.need 1 (by omega) (by omega)
  have x1' := h.separate 1 (by omega) (by omega)
  have x2 := h.separate 2 (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at x1 x1' x2
  obtain ⟨_,u3,u4,l4⟩ := sideStart h.above hn (by omega)
  obtain ⟨_,_,d4,_⟩ := sideStart h.below hn (by omega)
  have x4 := h.need 4 (by omega) (by omega)
  have x4' := h.separate 4 (by omega) (by omega)
  have u4' := h.above.nearNeed 4 (by omega) (by omega)
  have u5 := h.above.near.bit 5 (by omega) (by omega)
  have d4' := h.below.nearNeed 4 (by omega) (by omega)
  have x5 := h.separate 5 (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at x4 x4' u4' x5 d4'
  have x6 := h.cap 6 (by omega) (by omega) (by omega)
  have x7 := h.need 7 (by omega) (by omega)
  have x7' := h.separate 7 (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at x6 x7 x7'
  by_cases yes : X 7 = 0
  · omega
  have u6 := h.above.nearMax 6 (by omega) (by omega) (by omega)
  have d6 := h.below.nearMax 6 (by omega) (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at u6 d6
  omega

private theorem verticalSeven (h : Paid n f X U L Z D R W) (hn : 8 ≤ n)
    (missing : X 8 = 0) : U 7 = 1 ∨ D 7 = 1 := by
  obtain ⟨_,x5,_,_⟩ := forced h hn
  have sep := h.separate 5 (by omega) (by omega)
  simp only [Nat.reduceAdd] at sep
  have need := h.need 7 (by omega) (by omega)
  have := h.above.near.bit 7 (by omega) (by omega)
  have := h.below.near.bit 7 (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at need
  omega

private theorem topSix (h : Paid n f X U L Z D R W) (hn : 8 ≤ n) (u7 : U 7 = 1) :
    U 6 = 1 ∧ D 6 = 0 ∧ f = 6 := by
  obtain ⟨_,x5,u5,_⟩ := forced h hn
  have sep := h.separate 5 (by omega) (by omega)
  simp only [Nat.reduceAdd] at sep
  have x6 := h.cap 6 (by omega) (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at x6
  have u : U 6 = 1 := by
    by_cases off : U 6 = 0
    · have m := h.above.nearMax 6 (by omega) (by omega) off
      simp only [degree,Nat.reduceSub,Nat.reduceAdd] at m
      omega
    · omega
  by_cases paid : f = 6
  · omega
  have regular := h.clean 6 (by omega) (by omega) (by omega) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at regular
  omega

private theorem miss (h : Paid n f X U L Z D R W) (hn : 8 ≤ n)
    (missing : X 8 = 0) : f = 6 := by
  rcases verticalSeven h hn missing with a | b
  · exact (topSix h hn a).2.2
  · exact (topSix (swap h) hn b).2.2

private theorem centre15 (h : Paid 15 f X U L Z D R W) : X 8 = 1 := by
  have := h.middle.bit 8 (by decide) (by decide)
  by_cases missing : X 8 = 0
  · have := miss h (by decide) missing
    have := miss (mirror h) (by decide) (show flip 15 X 8 = 0 from missing)
    omega
  · omega

/-- In width eighteen a missing centre forces two tree sites at
distance two in the outer row. This uses only the weak outer cap. -/
private theorem centreConflict (h : Paid 18 f X U L Z D R W) (missing : X 8 = 0)
    (u7 : U 7 = 1) : False := by
  obtain ⟨_,d6,paid⟩ := topSix h (by decide) u7
  have x11 : X 11 = 1 := by
    have := h.middle.bit 11 (by decide) (by decide)
    by_cases gone : X 11 = 0
    · have := miss (mirror h) (by decide) (show flip 18 X 8 = 0 from gone)
      omega
    · omega
  have x14 : X 14 = 1 := (forced (mirror h) (by decide)).2.1
  have x7 := (forced h (by decide)).2.2.2
  have x10 := h.separate 10 (by decide) (by decide)
  have x12 := h.separate 11 (by decide) (by decide)
  have x13 := h.separate 13 (by decide) (by decide)
  simp only [Nat.reduceAdd] at x10 x12 x13
  have c7 := h.clean 7 (by decide) (by decide) x7 (by omega)
  have c10 := h.clean 10 (by decide) (by decide) (by omega) (by omega)
  have c12 := h.clean 12 (by decide) (by decide) (by omega) (by omega)
  have c13 := h.clean 13 (by decide) (by decide) (by omega) (by omega)
  have c8 := h.clean 8 (by decide) (by decide) missing (by omega)
  have c9 := h.need 9 (by decide) (by decide)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at c7 c10 c12 c13 c8 c9
  have both : 1 ≤ D 9 ∧ R 9 = 0 := by
    by_cases yes : D 8 = 0
    · have d7 := h.below.nearNeed 7 (by decide) (by decide)
      have d8 := h.below.nearNeed 8 (by decide) (by decide)
      have r7 := h.below.separate 7 (by decide) (by decide)
      simp only [degree,Nat.reduceSub,Nat.reduceAdd] at d7 d8 r7
      have r8 := h.below.midMax 8 (by decide) (by decide) (by omega)
      simp only [degree,Nat.reduceSub,Nat.reduceAdd] at r8
      omega
    · have u8 := h.above.nearMax 8 (by decide) (by decide) (by omega)
      have r8 := h.below.separate 8 (by decide) (by decide)
      simp only [degree,Nat.reduceSub,Nat.reduceAdd] at u8 r8
      by_cases off : R 9 = 0
      · omega
      have cap := h.below.midMax 8 (by decide) (by decide) (by omega)
      simp only [degree,Nat.reduceSub,Nat.reduceAdd] at cap
      omega
  have d10 := h.below.nearMax 10 (by decide) (by decide) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at d10
  have d11 := h.below.nearMax 11 (by decide) (by decide) (by omega)
  have d12 := h.below.nearNeed 12 (by decide) (by decide)
  have r10 := h.below.midNeed 10 (by decide) (by decide)
  have r12 := h.below.midNeed 12 (by decide) (by decide)
  have sep := h.below.separate 12 (by decide) (by decide)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at d11 d12 r10 r12 sep
  have r11 := h.below.midMax 11 (by decide) (by decide) (by omega)
  simp only [degree,Nat.reduceSub,Nat.reduceAdd] at r11
  have fail := h.below.farMax 11 (by decide) (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at fail
  omega

private theorem centre18 (h : Paid 18 f X U L Z D R W) : X 8 = 1 := by
  have := h.middle.bit 8 (by decide) (by decide)
  by_cases missing : X 8 = 0
  · rcases verticalSeven h (by decide) missing with a | b
    · exact (centreConflict h missing a).elim
    · exact (centreConflict (swap h) missing b).elim
  · omega

/-! The central row is now standard. One extra vertical contact
would force two incompatible contacts in an outer row. -/
private def Standard (n : Nat) (X : Row) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → i%3 = 2 → X i = 1

private theorem standardOff (h : Paid n f X U L Z D R W) (std : Standard n X)
    (div : n%3 = 0) {i : Nat} (a : 1 ≤ i) (b : i ≤ n) (off : i%3 ≠ 2) :
    X i = 0 ∧ X (i-1) + X (i+1) = 1 := by
  by_cases left : i%3 = 0
  · have x := std (i-1) (by omega) (by omega) (by omega)
    have sep := h.separate (i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel a] at sep
    by_cases last : i = n
    · have := h.middle.past
      subst i
      omega
    have right := std (i+2) (by omega) (by omega) (by omega)
    have sep' := h.separate (i+1) (by omega) (by omega)
    rw [show i+1+1 = i+2 by omega] at sep'
    omega
  · have x := std (i+1) (by omega) (by omega) (by omega)
    have sep := h.separate i a (by omega)
    by_cases first : i = 1
    · have := h.middle.zero
      rw [show i-1 = 0 by omega]
      omega
    have left' := std (i-2) (by omega) (by omega) (by omega)
    have sep' := h.separate (i-2) (by omega) (by omega)
    rw [show i-2+1 = i-1 by omega] at sep'
    omega

private theorem noFurther (h : Paid n f X U L Z D R W) (std : Standard n X)
    (div : n%3 = 0) (i : Nat) (b : i ≤ n+1) (off : i%3 ≠ 2) (other : i ≠ f) :
    U i = 0 := by
  by_cases first : i = 0
  · exact first ▸ h.above.near.zero
  by_cases last : i = n+1
  · exact last ▸ h.above.near.past
  obtain ⟨empty,hor⟩ := standardOff h std div (i:=i) (by omega) (by omega) off
  have cap := h.clean i (by omega) (by omega) empty other
  unfold degree at cap
  omega

private theorem singleContact (h : Paid n f X U L Z D R W) (std : Standard n X)
    (div : n%3 = 0) (x : Nat) (pos : 2 ≤ x) (small : x+4 ≤ n)
    (centre : x%3 = 2) (atF : f = x+1) (hit : U (x+1) = 1) : False := by
  have off := noFurther h std div
  have u0 := off (x-2) (by omega) (by omega) (by omega)
  have u1 := off (x-1) (by omega) (by omega) (by omega)
  have u2 := off (x+2) (by omega) (by omega) (by omega)
  have u4 := off (x+4) (by omega) (by omega) (by omega)
  have u5 := off (x+5) (by omega) (by omega) (by omega)
  have x1 : X (x+1) = 0 := atF ▸ h.extra.1
  have xm := (standardOff h std div (i:=x-1) (by omega) (by omega) (by omega)).1
  have x3 := std (x+3) (by omega) (by omega) (by omega)
  have x4 := (standardOff h std div (i:=x+4) (by omega) (by omega) (by omega)).1
  have m2 := h.above.nearMax (x+2) (by omega) (by omega) u2
  simp only [degree,Nat.add_assoc,Nat.reduceAdd] at m2
  rw [show x+2-1 = x+1 by omega] at m2
  have m3 := h.above.nearMax (x+3) (by omega) (by omega) (by omega)
  have m4 := h.above.nearNeed (x+4) (by omega) (by omega)
  simp only [degree,Nat.add_assoc,Nat.reduceAdd] at m3 m4
  rw [show x+3-1 = x+2 by omega] at m3
  rw [show x+4-1 = x+3 by omega] at m4
  have l4 : L (x+4) = 1 := by
    have := h.above.mid.bit (x+4) (by omega) (by omega)
    omega
  have z4 : 1 ≤ Z (x+4) := by
    have less : x+4 < n := by
      have zero := h.above.mid.right
      apply Classical.byContradiction
      intro eq
      rw [show x+4 = n by omega] at l4
      omega
    have need := h.above.midNeed (x+4) (by omega) (by omega)
    have sep := h.above.separate (x+4) (by omega) less
    simp only [degree,Nat.add_assoc,Nat.reduceAdd] at need sep
    rw [show x+4-1 = x+3 by omega] at need
    omega
  have ux : U x = 1 := by
    have bit := h.above.near.bit x (by omega) (by omega)
    by_cases vacant : U x = 0
    · have a := h.above.nearNeed (x-1) (by omega) (by omega)
      have b := h.above.nearNeed (x+1) (by omega) (by omega)
      have c := h.above.separate (x-1) (by omega) (by omega)
      unfold degree at a b
      rw [Nat.sub_add_cancel (by omega : 1 ≤ x),show x-1-1 = x-2 by omega] at a
      rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at c
      rw [Nat.add_sub_cancel,show x+1+1 = x+2 by omega] at b
      have d := h.above.midMax x (by omega) (by omega) (by omega)
      unfold degree at d
      omega
    · omega
  have l1 : L (x+1) = 0 := by
    by_cases empty : L (x+1) = 0
    · exact empty
    have sep := h.above.separate x (by omega) (by omega)
    have m := h.above.midMax x (by omega) (by omega) (by omega)
    unfold degree at m
    omega
  have need := h.above.midNeed (x+2) (by omega) (by omega)
  have cap := h.above.midMax (x+3) (by omega) (by omega) (by omega)
  simp only [degree,Nat.add_assoc,Nat.reduceAdd] at need cap
  rw [show x+2-1 = x+1 by omega] at need
  rw [show x+3-1 = x+2 by omega] at cap
  have bad := h.above.farMax (x+3) (by omega) (by omega) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at bad
  rw [show x+3-1 = x+2 by omega] at bad
  omega

private theorem rightPaid (h : Paid n f X U L Z D R W) (std : Standard n X)
    (div : n%3 = 0) (right : f%3 = 0) : False := by
  have a := h.first
  have b := h.last
  have total := h.extra.2
  have horizontal := (standardOff h std div a b (by omega)).2
  unfold degree at total
  have notLast : f ≠ n := by
    intro eq
    subst f
    have := h.above.near.right
    have := h.below.near.right
    omega
  have far : f-1+4 ≤ n := by omega
  rcases (show U f = 1 ∨ D f = 1 by omega) with top | bot
  · exact singleContact h std div (f-1) (by omega) far (by omega) (by omega)
      (by rw [Nat.sub_add_cancel a]; exact top)
  · exact singleContact (swap h) std div (f-1) (by omega) far (by omega) (by omega)
      (by rw [Nat.sub_add_cancel a]; exact bot)

private theorem contradictionAt (h : Paid n f X U L Z D R W) (std : Standard n X)
    (div : n%3 = 0) : False := by
  have a := h.first
  have b := h.last
  by_cases right : f%3 = 0
  · exact rightPaid h std div right
  have off : f%3 ≠ 2 := by
    intro centre
    have := std f a b centre
    have := h.extra.1
    omega
  apply rightPaid (mirror h) _ div (by omega)
  intro i pos small mod
  exact std (n+1-i) (by omega) (by omega) (by omega)

/-- A seven-row window at width eighteen excludes central cost one. -/
theorem not_one18 (h : Window 18 X U L Z D R W) : charge 18 U X D ≠ 1 := by
  intro one
  obtain ⟨j,p⟩ := witness h (by decide) one
  have a := mirror p
  have x2 := (forced p (by decide)).1
  have x5 := (forced p (by decide)).2.1
  have x8 := centre18 p
  have x11 : X 11 = 1 := centre18 a
  have x14 : X 14 = 1 := (forced a (by decide)).2.1
  have x17 : X 17 = 1 := (forced a (by decide)).1
  apply contradictionAt p _ (by decide)
  intro i pos small mod
  have cases : i = 2 ∨ i = 5 ∨ i = 8 ∨ i = 11 ∨ i = 14 ∨ i = 17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The same argument with just one middle centre. -/
theorem not_one15 (h : Window 15 X U L Z D R W) : charge 15 U X D ≠ 1 := by
  intro one
  obtain ⟨j,p⟩ := witness h (by decide) one
  have a := mirror p
  have x2 := (forced p (by decide)).1
  have x5 := (forced p (by decide)).2.1
  have x8 := centre15 p
  have x11 : X 11 = 1 := (forced a (by decide)).2.1
  have x14 : X 14 = 1 := (forced a (by decide)).1
  apply contradictionAt p _ (by decide)
  intro i pos small mod
  have cases : i = 2 ∨ i = 5 ∨ i = 8 ∨ i = 11 ∨ i = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> assumption

end Strip.UnitRow
