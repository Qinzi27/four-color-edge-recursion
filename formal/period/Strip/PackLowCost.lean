import Strip.PackWindowDefs
import Strip.PackFees

/-!
# A propositional test for three small costs

Use five predicates for the thresholds one through five. The
addition rule keeps just these five predicates, as larger costs
are indistinguishable for the exclusion. All tests of variable bits
are individual truth tests. No arithmetic on a variable integer
is needed in the finite propositional problem.
-/

namespace Strip.PackLowCost

open PackWindow Allocation

set_option maxHeartbeats 4000000

private structure Count where
  one : Prop
  two : Prop
  three : Prop
  four : Prop
  five : Prop

private def Bounds (a : Count) (m : Nat) : Prop :=
  (a.one → 1 ≤ m) ∧ (a.two → 2 ≤ m) ∧ (a.three → 3 ≤ m) ∧
  (a.four → 4 ≤ m) ∧ (a.five → 5 ≤ m)

private def add (a b : Count) : Count :=
  ⟨a.one ∨ b.one,
   a.two ∨ (a.one ∧ b.one) ∨ b.two,
   a.three ∨ (a.two ∧ b.one) ∨ (a.one ∧ b.two) ∨ b.three,
   a.four ∨ (a.three ∧ b.one) ∨ (a.two ∧ b.two) ∨ (a.one ∧ b.three) ∨ b.four,
   a.five ∨ (a.four ∧ b.one) ∨ (a.three ∧ b.two) ∨ (a.two ∧ b.three) ∨
     (a.one ∧ b.four) ∨ b.five⟩

private theorem plus {a b : Count} {m n : Nat} (ha : Bounds a m) (hb : Bounds b n) :
    Bounds (add a b) (m+n) := by
  obtain ⟨a1,a2,a3,a4,a5⟩ := ha
  obtain ⟨b1,b2,b3,b4,b5⟩ := hb
  constructor
  · rintro (h|h)
    · have := a1 h; omega
    · have := b1 h; omega
  constructor
  · rintro (h|⟨x,y⟩|h)
    · have := a2 h; omega
    · have left := a1 x; have right := b1 y; omega
    · have := b2 h; omega
  constructor
  · rintro (h|⟨x,y⟩|⟨x,y⟩|h)
    · have := a3 h; omega
    · have left := a2 x; have right := b1 y; omega
    · have left := a1 x; have right := b2 y; omega
    · have := b3 h; omega
  constructor
  · rintro (h|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|h)
    · have := a4 h; omega
    · have left := a3 x; have right := b1 y; omega
    · have left := a2 x; have right := b2 y; omega
    · have left := a1 x; have right := b3 y; omega
    · have := b4 h; omega
  · rintro (h|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|h)
    · have := a5 h; omega
    · have left := a4 x; have right := b1 y; omega
    · have left := a3 x; have right := b2 y; omega
    · have left := a2 x; have right := b3 y; omega
    · have left := a1 x; have right := b4 y; omega
    · have := b5 h; omega

private def zero : Count := ⟨False,False,False,False,False⟩
private def unit : Count := ⟨True,False,False,False,False⟩
private def twins : Count := ⟨True,True,False,False,False⟩
private def tick (p : Prop) : Count := ⟨p,False,False,False,False⟩

private theorem nonePaid : Bounds zero 0 :=
  ⟨False.elim,False.elim,False.elim,False.elim,False.elim⟩

private theorem onePaid : Bounds unit 1 :=
  ⟨fun _ => Nat.le_refl _,False.elim,False.elim,False.elim,False.elim⟩

private theorem twoPaid : Bounds twins 2 :=
  ⟨fun _ => by decide,fun _ => Nat.le_refl _,False.elim,False.elim,False.elim⟩

private theorem tickPaid {p : Prop} {m : Nat} (h : p → 1 ≤ m) :
    Bounds (tick p) m := ⟨h, False.elim, False.elim, False.elim, False.elim⟩

private def choose (test : Prop) (a b : Count) : Count :=
  ⟨(test ∧ a.one) ∨ (¬test ∧ b.one),
   (test ∧ a.two) ∨ (¬test ∧ b.two),
   (test ∧ a.three) ∨ (¬test ∧ b.three),
   (test ∧ a.four) ∨ (¬test ∧ b.four),
   (test ∧ a.five) ∨ (¬test ∧ b.five)⟩

private theorem chosen {test : Prop} {a b : Count} {m : Nat} (h : test)
    (bound : Bounds a m) : Bounds (choose test a b) m := by
  simpa [Bounds, choose, h] using bound

private theorem other {test : Prop} {a b : Count} {m : Nat} (h : ¬test)
    (bound : Bounds b m) : Bounds (choose test a b) m := by
  simpa [Bounds, choose, h] using bound

private def tree (l r b w : Bool) : Count :=
  ⟨(l = true ∨ r = true) ∧ (b = true ∨ w = true),
   (l = true ∧ r = true ∧ (b = true ∨ w = true)) ∨
   ((l = true ∨ r = true) ∧ b = true ∧ w = true),
   l = true ∧ r = true ∧ b = true ∧ w = true,
   l = true ∧ r = true ∧ b = true ∧ w = true,False⟩

private theorem treePaid (l r b w : Bool) :
    Bounds (tree l r b w) ((l.toNat + r.toNat)*(b.toNat + w.toNat)) := by
  simp only [Bounds,tree]
  cases l <;> cases r <;> cases b <;> cases w <;> decide

private def single (a b c d : Prop) : Prop := (a ∨ b) ∨ (c ∨ d)

private def double (a b c d : Prop) : Prop :=
  (a ∧ b) ∨ (c ∧ d) ∨ ((a ∨ b) ∧ (c ∨ d))

private def triple (a b c d : Prop) : Prop :=
  ((a ∧ b) ∧ (c ∨ d)) ∨ ((a ∨ b) ∧ (c ∧ d))

private def four (a b c d : Prop) : Prop := a ∧ b ∧ c ∧ d

private theorem thresholds (a b c d : Bool) :
    let n := a.toNat+b.toNat+(c.toNat+d.toNat)
    (single (a = true) (b = true) (c = true) (d = true) ↔ 1 ≤ n) ∧
    (double (a = true) (b = true) (c = true) (d = true) ↔ 2 ≤ n) ∧
    (triple (a = true) (b = true) (c = true) (d = true) ↔ 3 ≤ n) ∧
    (four (a = true) (b = true) (c = true) (d = true) ↔ 4 ≤ n) := by
  simp only [single,double,triple,four]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private def bend (l b bl : Bool) : Prop := l = true ∧ b = true ∧ bl = true

private def spare (l r b w bl br wl wr : Bool) : Prop :=
  let a := bend l b bl
  let c := bend l w wl
  let d := bend r b br
  let e := bend r w wr
  (double (l = true) (r = true) (b = true) (w = true) ∧ ¬ single a c d e) ∨
  (triple (l = true) (r = true) (b = true) (w = true) ∧ ¬ double a c d e) ∨
  (four (l = true) (r = true) (b = true) (w = true) ∧ ¬ triple a c d e)

private theorem extra (l r b w bl br wl wr : Bool) :
    let left := (l && (b && bl)).toNat + (l && (w && wl)).toNat
    let right := (r && (b && br)).toNat + (r && (w && wr)).toNat
    let d := l.toNat + r.toNat + b.toNat + w.toNat
    Bounds (tick (spare l r b w bl br wl wr)) (if 1+(left+right)<d then 1 else 0) := by
  have degree := thresholds l r b w
  have bends := thresholds (l && (b && bl)) (l && (w && wl))
    (r && (b && br)) (r && (w && wr))
  simp only [Bool.and_eq_true] at bends
  apply tickPaid
  intro h
  simp only [spare,bend,degree.2.1,degree.2.2.1,degree.2.2.2,bends.1,
    bends.2.1,bends.2.2.1] at h
  split <;> omega

private def side (l b w bl wl : Bool) : Count :=
  add (tick (bend l b bl)) (tick (bend l w wl))

private theorem sidePaid (l b w bl wl : Bool) :
    Bounds (side l b w bl wl) ((l && (b && bl)).toNat+(l && (w && wl)).toNat) := by
  apply plus
  · apply tickPaid
    rintro ⟨rfl,rfl,rfl⟩
    decide
  · apply tickPaid
    rintro ⟨rfl,rfl,rfl⟩
    decide

private def price (x u l r b w bl br wl wr : Bool) (i : Fin 18) : Count :=
  choose (x = true)
    (if i.val = 0 ∨ i.val = 17 then unit else tree l r b w)
    (choose (u = true) twins
      (add (add (tick (spare l r b w bl br wl wr))
        (if i.val = 1 then side l b w bl wl else zero))
        (if i.val = 16 then side r b w br wr else zero)))

private theorem priced (x u l r b w bl br wl wr : Bool) (i : Fin 18) :
    Bounds (price x u l r b w bl br wl wr i) (PackFees.fee x u l r b w bl br wl wr i) := by
  unfold price PackFees.fee
  by_cases h : x = true
  · rw [if_pos h]
    apply chosen h
    split
    · exact onePaid
    · exact treePaid _ _ _ _
  · rw [if_neg h]
    apply other h
    by_cases hu : u = true
    · rw [if_pos hu]
      exact chosen hu twoPaid
    · rw [if_neg hu]
      apply other hu
      apply plus
      · apply plus
        · exact extra _ _ _ _ _ _ _ _
        · split
          · exact sidePaid _ _ _ _ _
          · exact nonePaid
      · split
        · exact sidePaid _ _ _ _ _
        · exact nonePaid

private def bit (a : Row) (j : Nat) : Bool :=
  if h : j < 18 then (a ⟨j,h⟩).x else false

private def outside (a : Row) (i : Fin 18) : Bool :=
  if i.val = 0 then false else bit a (i.val-1)

private def localCount (b y w : Row) (i : Fin 18) : Count :=
  price (y i).x (y i).u (outside y i) (bit y (i.val+1))
    (b i).x (w i).x (outside b i) (bit b (i.val+1))
    (outside w i) (bit w (i.val+1)) i

private def collect (f : Fin 18 → Count) : List (Fin 18) → Count
  | [] => zero
  | i::is => add (f i) (collect f is)

/-- The third threshold never fires. The finite list is written
explicitly to expose constant indices to propositional reduction. -/
def cheap (b y w : Row) : Prop :=
  ¬ (collect (localCount b y w) [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]).three

def small (b y w : Row) : Prop :=
  ¬ (collect (localCount b y w) [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]).four

def mild (b y w : Row) : Prop :=
  ¬ (collect (localCount b y w) [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]).five

private theorem total {f : Fin 18 → Count} {m : Fin 18 → Nat}
    (priceOK : ∀ i, Bounds (f i) (m i)) (indices : List (Fin 18)) :
    Bounds (collect f indices) ((indices.map m).sum) := by
  induction indices with
  | nil => exact nonePaid
  | cons i is ih =>
    rw [collect, List.map_cons, List.sum_cons]
    exact plus (priceOK i) ih

variable {w : Board 18} {T P F : List (Point 18)}

private noncomputable def trees (D : Chart.Data w T) (r : Nat) : Nat → Bool :=
  bit (PackTile.code D r)

private noncomputable def holes (D : Chart.Data w T) (r j : Nat) : Bool :=
  if h : j < 18 then (PackTile.code D r ⟨j,h⟩).u else false

private theorem onTree (D : Chart.Data w T) (r : Nat) (i : Fin 18) :
    trees D r i.val = (PackTile.code D r i).x := by
  simp [trees,bit]

private theorem onHole (D : Chart.Data w T) (r : Nat) (i : Fin 18) :
    holes D r i.val = (PackTile.code D r i).u := by
  simp [holes]

private theorem treeBits (D : Chart.Data w T) (r j : Nat) :
    trees D r j = true ↔ ∃ i : Fin 18, i.val = j ∧ (r,i) ∈ T := by
  constructor
  · intro h
    unfold trees bit at h
    split at h
    · rename_i lt
      exact ⟨⟨j,lt⟩,rfl,(PackTile.x_all D r _).mp h⟩
    · contradiction
  · rintro ⟨i,rfl,h⟩
    rw [onTree]
    exact (PackTile.x_all D r i).mpr h

private theorem holeBits (D : Chart.Data w T) (r : Nat) (i : Fin 18) :
    holes D r i.val = true ↔ Loose w T (r,i) := by
  rw [onHole, PackTile.u_all]

private theorem cellBound (D : Chart.Data w T) (y : Nat) (i : Fin 18) :
    Bounds (localCount (PackTile.code D (y-1)) (PackTile.code D y) (PackTile.code D (y+1)) i)
      (PackFees.costAt (trees D) (holes D) y i) := by
  unfold PackFees.costAt
  rw [onTree D y i, onHole D y i, onTree D (y-1) i, onTree D (y+1) i]
  unfold localCount
  exact priced _ _ _ _ _ _ _ _ _ _ _

/-- A row with at most two actual charges satisfies the purely
propositional exclusion of the third charge. -/
theorem low2 (L : Incidence.Layout w T P F) (D : Chart.Data w T)
    {y : Nat} (lo : 2 ≤ y) (hi : y+2 < w.length)
    (le : Transfers.rows w T P F y ≤ 2) :
    cheap (PackTile.code D (y-1)) (PackTile.code D y) (PackTile.code D (y+1)) := by
  have upper := Nat.le_trans (PackFees.bound L (treeBits D) (holeBits D) lo hi) le
  have lower := (total (cellBound D y) (List.finRange 18)).2.2.1
  intro expensive
  have contradiction := lower expensive
  omega

theorem low3 (L : Incidence.Layout w T P F) (D : Chart.Data w T)
    {y : Nat} (lo : 2 ≤ y) (hi : y+2 < w.length)
    (le : Transfers.rows w T P F y ≤ 3) :
    small (PackTile.code D (y-1)) (PackTile.code D y) (PackTile.code D (y+1)) := by
  have upper := Nat.le_trans (PackFees.bound L (treeBits D) (holeBits D) lo hi) le
  have lower := (total (cellBound D y) (List.finRange 18)).2.2.2.1
  intro expensive
  have contradiction := lower expensive
  omega

theorem low4 (L : Incidence.Layout w T P F) (D : Chart.Data w T)
    {y : Nat} (lo : 2 ≤ y) (hi : y+2 < w.length)
    (le : Transfers.rows w T P F y ≤ 4) :
    mild (PackTile.code D (y-1)) (PackTile.code D y) (PackTile.code D (y+1)) := by
  have upper := Nat.le_trans (PackFees.bound L (treeBits D) (holeBits D) lo hi) le
  have lower := (total (cellBound D y) (List.finRange 18)).2.2.2.2
  intro expensive
  have contradiction := lower expensive
  omega


/-- Reflect a row across the horizontal axis, preserving the left and
right colours and reversing the vertical ones. -/
def mirror (a : Row) : Row := fun i => { a i with n := (a i).s, s := (a i).n }

private theorem mirrorTree (l r b w : Bool) : tree l r b w = tree l r w b := by
  simp only [tree,and_assoc,and_comm,or_comm]

private theorem mirrorSide (l b w bl wl : Bool) :
    side l b w bl wl = side l w b wl bl := by
  simp only [side,add,tick,false_or,or_false,false_and,and_false,and_comm,or_comm]

private theorem mirrorSpare (l r b w bl br wl wr : Bool) :
    spare l r b w bl br wl wr = spare l r w b wl wr bl br := by
  simp only [spare,single,double,triple,four,and_assoc,and_comm,
    or_assoc,or_comm]

private theorem mirrorPrice (x u l r b w bl br wl wr : Bool) (i : Fin 18) :
    price x u l r b w bl br wl wr i = price x u l r w b wl wr bl br i := by
  unfold price
  rw [mirrorSpare l r b w,mirrorTree l r b w,mirrorSide l b w,mirrorSide r b w]

private theorem mirrorCount (a b c : Row) :
    localCount (mirror c) (mirror b) (mirror a) = localCount a b c := by
  funext i
  apply mirrorPrice

theorem mirrorCheap (a b c : Row) (h : cheap a b c) :
    cheap (mirror c) (mirror b) (mirror a) := by
  unfold cheap
  rw [mirrorCount]
  exact h

theorem mirrorSmall (a b c : Row) (h : small a b c) :
    small (mirror c) (mirror b) (mirror a) := by
  unfold small
  rw [mirrorCount]
  exact h

theorem mirrorMild (a b c : Row) (h : mild a b c) :
    mild (mirror c) (mirror b) (mirror a) := by
  unfold mild
  rw [mirrorCount]
  exact h

end Strip.PackLowCost
