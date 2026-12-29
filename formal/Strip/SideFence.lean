import Strip.TwoPalette

/-!
# Two successive forced cells on the frame

A side scan can reject a board as soon as both ends of a boundary edge
see two differently prescribed colours. To justify this before the rest
of the board is known, release a pin away from the four witnesses.
The resulting completion would have to give both endpoints the same
fourth colour. This does not require the endpoints to be unmarked.
-/

namespace Strip.SideFence

open Grid Prune

variable {n : Nat} {w : List (Pins n)}

/-- The cell sees two neighbours prescribed different colours. -/
def Mixed (w : List (Pins n)) (u : Cell n) : Prop :=
  ∃ p q a b, Touch u p ∧ Touch u q ∧ Placed w p a ∧ Placed w q b ∧ a ≠ b

private theorem retained {s u p q : Cell n} {a b : Fin 4} {g : Cell n → Fin 4}
    (ok : Good w s g) (hu : Here w u) (up : Touch u p) (uq : Touch u q)
    (hp : Placed w p a) (hq : Placed w q b) (ps : p ≠ s) (qs : q ≠ s) :
    g u ≠ a ∧ g u ≠ b := by
  have x := ok.edge u p hu (Cost.here hp) up
  have y := ok.edge u q hu (Cost.here hq) uq
  rw [ok.pin p a hp ps] at x
  rw [ok.pin q b hq qs] at y
  exact ⟨x,y⟩

private theorem both {a b c d x : Fin 4} (ca : c = a ∨ c = b)
    (da : d = a ∨ d = b) (cd : c ≠ d) (avoid : x ≠ c ∧ x ≠ d) :
    x ≠ a ∧ x ≠ b := by
  rcases ca with rfl | rfl <;> rcases da with rfl | rfl
  · exact False.elim (cd rfl)
  · exact avoid
  · exact avoid.symm
  · exact False.elim (cd rfl)

private theorem fourth (a b x y : Fin 4) (ab : a ≠ b) (af : a ≠ 1) (bf : b ≠ 1)
    (xa : x ≠ a ∧ x ≠ b) (xf : x ≠ 1) (ya : y ≠ a ∧ y ≠ b) (yf : y ≠ 1) :
    x = y := by omega

/-- This applies to any adjacent boundary cells, including corners.
The witnesses need not be distinct between the two ends. -/
theorem exclude (h : (rect n 2).minimal w) (many : 4 < countWord w)
    {u v : Cell n} (hu : Here w u) (hv : Here w v) (su : Border w u)
    (sv : Border w v) (adj : Touch u v) (du : Mixed w u) (dv : Mixed w v) :
    False := by
  obtain ⟨a,b,ab,af,bf,palette⟩ := TwoPalette.reduce h (by omega)
  obtain ⟨p,q,c,d,up,uq,hp,hq,cd⟩ := du
  obtain ⟨r,t,e,f,vr,vt,hr,ht,ef⟩ := dv
  obtain ⟨P,_,nd,_,marks,_,count,_⟩ := Cells.enumerate w
  have len : [p,q,r,t].length < P.length := by simpa [count] using many
  obtain ⟨s,_,hs,away⟩ := Cost.outside nd marks [p,q,r,t] len
  obtain ⟨g,ok,_⟩ := changed h hs
  have ps : p ≠ s := fun e => away (by rw [← e]; simp)
  have qs : q ≠ s := fun e => away (by rw [← e]; simp)
  have rs : r ≠ s := fun e => away (by rw [← e]; simp)
  have ts : t ≠ s := fun e => away (by rw [← e]; simp)
  have x := both (palette p c hp) (palette q d hq) cd (retained ok hu up uq hp hq ps qs)
  have y := both (palette r e hr) (palette t f ht) ef (retained ok hv vr vt hr ht rs ts)
  exact ok.edge u v hu hv adj (fourth a b _ _ ab af bf x (ok.border u hu su)
    y (ok.border v hv sv))

/- The three-valued flag remembers a mixed cell one or two rows back.
The two side columns can be read in either order. No restriction on
possible tree symbols is needed for this test. -/

def pin (x : Fin 10) : Bool := decide (2 ≤ x.val ∧ x.val < 6)

def diff (x y : Fin 10) : Bool := pin x && pin y && decide (x.val % 2 ≠ y.val % 2)

/-- Up and innerUp lie in the preceding row. A zero side symbol is an
unused cell. Codes 2 through 5 are pins, with the low bit their colour.
The missing output denotes rejection. -/
def flag (f : Fin 3) (up innerUp side inner : Fin 10) : Option (Fin 3) :=
  if f = 2 ∧ diff innerUp side then none
  else if side ≠ 0 ∨ ¬ pin inner then some 0
  else if f = 1 then some 2
  else if diff up inner then some 1
  else some 0

/-- A nonzero memory records the mixed side cell responsible for it.
Row t is the next row, in zero-based numbering. -/
def Valid (w : List (Pins n)) (i : Fin n) (t : Nat) (f : Fin 3) : Prop :=
  f ≠ 0 → ∃ r, t = r + f.val ∧ Here w (r,i) ∧ Mixed w (r,i)

theorem clear (w : List (Pins n)) (i : Fin n) (t : Nat) : Valid w i t 0 :=
  fun ne => False.elim (ne rfl)

/-- The only representation property needed for the test. The row
index is one-based, so index zero cannot carry a pin. Colours a,b
may be renamed between steps as long as the two input rows agree. -/
def Reads (w : List (Pins n)) (a b : Fin 4) (t : Nat) (i : Fin n) (x : Fin 10) : Prop :=
  pin x → ∃ r, t = r+1 ∧ Placed w (r,i) (if x.val % 2 = 0 then a else b)

private theorem pair {a b : Fin 4} {t : Nat} {i k : Fin n} {x y : Fin 10}
    (ab : a ≠ b) (top : Reads w a b t i x) (bot : Reads w a b (t+1) k y)
    (d : diff x y) :
    ∃ r c e, t = r+1 ∧ Placed w (r,i) c ∧ Placed w (t,k) e ∧ c ≠ e := by
  simp only [diff, Bool.and_eq_true, decide_eq_true_eq] at d
  obtain ⟨r,eq,hp⟩ := top d.1.1
  obtain ⟨s,es,hq⟩ := bot d.1.2
  have same : s = t := by omega
  subst s
  refine ⟨r,_,_,eq,hp,hq,?_⟩
  split <;> split <;> omega

/-- A side test cannot reject an actual board with more than four pins.
The proof includes the initial and final rows. The adjacent inner column
can be to the right or to the left. -/
theorem step (h : (rect n 2).minimal w) (many : 4 < countWord w)
    {i k : Fin n} (edge : i.val = 0 ∨ i.val + 1 = n)
    (near : i.val + 1 = k.val ∨ k.val + 1 = i.val)
    {t : Nat} {f : Fin 3} (valid : Valid w i t f)
    {a b : Fin 4} (ab : a ≠ b) {up innerUp side inner : Fin 10}
    (u : Reads w a b t i up) (v : Reads w a b t k innerUp)
    (x : Reads w a b (t+1) i side) (y : Reads w a b (t+1) k inner) :
    ∃ g, flag f up innerUp side inner = some g ∧ Valid w i (t+1) g := by
  have horizontal (r : Nat) : Touch (r,i) (r,k) := by
    rcases near with left | right
    · exact .inl (.inr ⟨rfl,left⟩)
    · exact .inr (.inr ⟨rfl,right⟩)
  have vertical (r : Nat) : Touch (r,i) (r+1,i) := .inl (.inl ⟨rfl,rfl⟩)
  have boundary (r : Nat) : Border w (r,i) := .inr (.inr edge)
  unfold flag
  split
  · rename_i fail
    obtain ⟨r,c,e,eq,hp,hq,ce⟩ := pair ab v x fail.2
    rw [fail.1] at valid
    obtain ⟨s,es,hs,mixed⟩ := valid (by decide)
    change t = s + 2 at es
    have old : r = s+1 := by omega
    have hr : Here w (r,i) := Cost.here (q := (r,k)) hp
    have below : Touch (r,i) (t,i) := by rw [eq]; exact vertical r
    have second : Mixed w (r,i) := ⟨_,_,_,_,horizontal r,below,hp,hq,ce⟩
    exact False.elim (exclude h many hs hr (boundary s) (boundary r)
      (by rw [old]; exact vertical s) mixed second)
  split
  · exact ⟨0,rfl,clear w i _⟩
  split
  · rename_i one
    rw [one] at valid
    obtain ⟨r,eq,hr,mixed⟩ := valid (by decide)
    change t = r + 1 at eq
    exact ⟨2,rfl,fun _ => ⟨r,by change t+1 = r+2; omega,hr,mixed⟩⟩
  split
  · rename_i d
    obtain ⟨r,c,e,eq,hp,hq,ce⟩ := pair ab u y d
    have above : Touch (t,i) (r,i) := by rw [eq]; exact .inr (.inl ⟨rfl,rfl⟩)
    have ht : Here w (t,i) := Cost.here (q := (t,k)) hq
    exact ⟨1,rfl,fun _ => ⟨t,rfl,ht,_,_,_,_,above,horizontal t,hp,hq,ce⟩⟩
  · exact ⟨0,rfl,clear w i _⟩

end Strip.SideFence
