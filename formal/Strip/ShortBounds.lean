import Strip.ShortClip
import Strip.ShortCurves
import Strip.ShortTrail
import Strip.ShortSplit

/-!
# From small path certificates to a uniform two-step contraction

The two bounding panels serve all source endpoints in a case, with at
most one split on a specified endpoint value. Four short trails per
interior column rule out any endpoint outside the certified box.
Every contraction uses the same meeting time, six. It can force variation
in every interior column since stationary columns were split off first.
-/
namespace Strip.ShortBounds
open RampPath ShortCurves
set_option maxHeartbeats 3000000

structure Leaf where
  low : Nat
  high : Nat
  times : Nat
  trails : Nat
  deriving Inhabited

structure Entry where
  t : Nat
  i : Nat
  z : Int
  yes : Leaf
  no : Leaf
  deriving Inhabited

/-- Four 48-bit paths per interior column. Initial-row paths precede
the final-row paths. Within either row test lower then upper. -/
def path (q : Nat) (l : Leaf) (endRow : Bool) (j side : Nat) : Nat :=
  let k := (if endRow then q-1 else 0) + j
  (l.trails >>> (48 * (2*k + side))) % 281474976710656

def ends (p : Phase) (q : Nat) (B : Int) (e : Entry) (small : Bool)
    (l : Leaf) (endRow : Bool) : Bool :=
  let t := if endRow then 14 else 0
  let s := if endRow then 12 else 0
  (List.range (q-1)).all fun j =>
    ShortTrail.check p q B e.t e.i e.z small t (j+1) (unpack q l.low s (j+1)-1)
      false (path q l endRow j 0) &&
    ShortTrail.check p q B e.t e.i e.z small t (j+1) (unpack q l.high s (j+1)+1)
      true (path q l endRow j 1)

def branch (p : Phase) (q : Nat) (B : Int) (e : Entry) (small : Bool) (l : Leaf) : Bool :=
  ShortCurves.check p q B l.low l.high l.times &&
    ends p q B e small l false && ends p q B e small l true

/-- If the test is 0 ≤ 0 in the fixed left column, a single leaf suffices. -/
def checked (p : Phase) (q : Nat) (B : Int) (e : Entry) : Bool :=
  branch p q B e true e.yes &&
    ((e.t == 0 && e.i == 0 && e.z == 0) || branch p q B e false e.no)

variable {p : Phase} {q : Nat} {B : Int} {X : Panel} {e : Entry} {l : Leaf} {small : Bool}

theorem endpoints (h : Band p q 0 B 0 14 X)
    (lo : Band p q 0 B 0 12 (unpack q l.low))
    (hi : Band p q 0 B 0 12 (unpack q l.high))
    (c : if small then X e.t e.i ≤ e.z else e.z < X e.t e.i)
    (b : Bool) (ok : ends p q B e small l b = true) :
    ∀ i, i ≤ q → unpack q l.low (if b then 12 else 0) i ≤ X (if b then 14 else 0) i ∧
      X (if b then 14 else 0) i ≤ unpack q l.high (if b then 12 else 0) i := by
  intro i ix
  have t : (if b then 14 else 0 : Nat) ≤ 14 := by split <;> decide
  have s : (if b then 12 else 0 : Nat) ≤ 12 := by split <;> decide
  by_cases left : i = 0
  · rw [left,lo.left _ (Nat.zero_le _) s,hi.left _ (Nat.zero_le _) s,h.left _ (Nat.zero_le _) t]
    omega
  by_cases right : i = q
  · rw [right,lo.right _ (Nat.zero_le _) s,hi.right _ (Nat.zero_le _) s,h.right _ (Nat.zero_le _) t]
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero left
  have a := List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
  obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp a
  have f := ShortTrail.sound h c t ix a
  have g := ShortTrail.sound h c t ix d
  simp only [Nat.succ_eq_add_one,Bool.false_eq_true,↓reduceIte] at f g ⊢
  omega

def Result (p : Phase) (q : Nat) (B : Int) (X : Panel) : Prop :=
  ∃ Y, Band p q 0 B 0 12 Y ∧
    (∀ i, i ≤ q → X 0 i = Y 0 i ∧ X 14 i = Y 12 i) ∧
    ∀ i, 0 < i → i < q → Changes Y 12 i

theorem useLeaf (h : Band p q 0 B 0 14 X)
    (c : if small then X e.t e.i ≤ e.z else e.z < X e.t e.i)
    (ok : branch p q B e small l = true) : Result p q B X := by
  simp only [branch,Bool.and_eq_true] at ok
  obtain ⟨lo,hi,order,mid,sep⟩ := ShortCurves.sound ok.1.1
  exact ShortClip.clip h lo hi order (endpoints h lo hi c false ok.1.2)
    (endpoints h lo hi c true ok.2) mid sep

theorem applyEntry (h : Band p q 0 B 0 14 X)
    (ok : checked p q B e = true) : Result p q B X := by
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  by_cases c : X e.t e.i ≤ e.z
  · exact useLeaf (e := e) (small := true) h c ok.1
  rcases ok.2 with ⟨⟨t,i⟩,z⟩ | other
  · rw [t,i,z,h.left 0 (by decide) (by decide)] at c
    omega
  · exact useLeaf (e := e) (small := false) h (Int.lt_of_not_ge c) other

/-- Side phases have no effect because both sides are stationary. -/
theorem rephase {p' : Phase} {n : Nat} (h : Band p q 0 B 0 n X)
    (same : ∀ i, 0 < i → i < q → p i = p' i) : Band p' q 0 B 0 n X := by
  refine ⟨⟨h.hor,?_⟩,h.left,h.right⟩
  intro t i lt rt ix
  have v := h.ver t i lt rt ix
  refine ⟨v.1,v.2.1,?_⟩
  intro frozen
  by_cases a : i = 0
  · rw [a,h.left _ (by omega) rt,h.left _ lt (by omega)]
  by_cases b : i = q
  · rw [b,h.right _ (by omega) rt,h.right _ lt (by omega)]
  apply v.2.2
  rwa [same i (by omega) (by omega)]

/-- The phase mask stores only the q-1 interior columns. -/
def bits (k : Nat) : Phase := fun i => decide ((k >>> (i-1)) % 2 = 1)

def code (a b c d : Bool) (q : Nat) : Nat :=
  (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat) % (2^(q-1))

private theorem decode : ∀ a b c d : Bool, ∀ q : Fin 6,
    let k := code a b c d q.val
    k < 2^(q.val-1) ∧ (1 < q.val → bits k 1 = a) ∧ (2 < q.val → bits k 2 = b) ∧
      (3 < q.val → bits k 3 = c) ∧ (4 < q.val → bits k 4 = d) := by
  decide +kernel

theorem mask (p : Phase) (bound : q ≤ 5) :
    ∃ k, k < 2^(q-1) ∧ ∀ i, 0 < i → i < q → bits k i = p i := by
  obtain ⟨lt,a,b,c,d⟩ := decode (p 1) (p 2) (p 3) (p 4) ⟨q,by omega⟩
  refine ⟨_,lt,?_⟩
  intro i pos hi
  have cases : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact a hi
  · exact b hi
  · exact c hi
  · exact d hi

/-- The table order is width q, phase mask k, then B = 1-q,...,q-1.
The loops below enumerate the required keys independently of the tables. -/
abbrev Book := List (List (List Entry))

def row (q k : Nat) (entries : List Entry) : Bool :=
  (List.range (2*q-1)).all fun j =>
    checked (bits k) q ((j:Int)+1-q) (entries.getD j default)

def all (book : Book) : Bool :=
  (List.range 4).all fun i =>
    let q := i+2
    (List.range (2^(q-1))).all fun k => row q k ((book.getD i []).getD k [])

theorem core (book : Book) (ok : all book = true) : ShortSplit.Core := by
  intro p q B X lo hi minB maxB band
  obtain ⟨k,bound,same⟩ := mask p hi
  have verified := List.all_eq_true.mp ok (q-2) (List.mem_range.mpr (by omega))
  rw [show q-2+2=q by omega] at verified
  have sector := List.all_eq_true.mp verified k (List.mem_range.mpr bound)
  have entry := List.all_eq_true.mp sector (B+q-1).toNat (List.mem_range.mpr (by omega))
  rw [show (((B+q-1).toNat:Int)+1-q) = B by omega] at entry
  obtain ⟨Y,good,ends,varies⟩ := applyEntry (rephase band (fun i x y => (same i x y).symm)) entry
  exact ⟨_,rephase good same,ends,varies⟩

end Strip.ShortBounds
