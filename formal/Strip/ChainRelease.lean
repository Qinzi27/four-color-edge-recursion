import Std

/-!
# Replacing a vertical list-colouring path

The internal vertices have indices 0 through n. Their consecutive edge
labels are e 0 through e (n+1), including the two edges to retained
vertices of colours x and y. At vertex i the allowed labels are e i and
e (i+1). The parameter n may be zero. All paths considered are nonempty.

The proof constructs an actual colour sequence. The only possible switch
needed is from using the left label to using the right label, across one
edge where the consecutive lists are different.
-/

namespace Strip.ChainRelease

variable {C : Type} {n m : Nat} {e d f : Nat → C} {x y : C}

/-- Every vertex has two distinct choices. -/
def Proper (n : Nat) (e : Nat → C) : Prop :=
  ∀ i, i ≤ n → e i ≠ e (i+1)

/-- A change of list at i is detected by the two nonshared labels. -/
def Changes (n : Nat) (e : Nat → C) : Prop :=
  ∃ i, i < n ∧ e i ≠ e (i+2)

/-- Proper colouring on the internal vertices and both edges to the exterior. -/
def Fits (n : Nat) (f : Nat → C) (x y : C) : Prop :=
  x ≠ f 0 ∧ f n ≠ y ∧ ∀ i, i < n → f i ≠ f (i+1)

/-- The actual internal colour sequence is f. Values beyond n are ignored. -/
def Fills (n : Nat) (e f : Nat → C) (x y : C) : Prop :=
  Fits n f x y ∧ ∀ i, i ≤ n → f i = e i ∨ f i = e (i+1)

/-- If the upper neighbour uses the first edge label, every vertex must
choose its right label. -/
theorem forcedRight (ok : Fills n e f x y) (top : x = e 0) :
    ∀ i, i ≤ n → f i = e (i+1) := by
  intro i le
  induction i with
  | zero => exact (ok.2 0 le).resolve_left (fun h => ok.1.1 (top.trans h.symm))
  | succ i ih =>
    exact (ok.2 (i+1) le).resolve_left
      (fun h => ok.1.2.2 i le ((ih (by omega)).trans h.symm))

/-- If the upper neighbour uses the second label and no list changes,
every vertex must choose its left label. -/
theorem forcedLeft (ok : Fills n e f x y) (top : x = e 1) (flat : ¬ Changes n e) :
    ∀ i, i ≤ n → f i = e i := by
  intro i le
  induction i with
  | zero => exact (ok.2 0 le).resolve_right (fun h => ok.1.1 (top.trans h.symm))
  | succ i ih =>
    have eq : e i = e (i+2) := Classical.byContradiction (fun h => flat ⟨i,le,h⟩)
    exact (ok.2 (i+1) le).resolve_right
      (fun h => ok.1.2.2 i le ((ih (by omega)).trans (eq.trans h.symm)))

/-- Follow the left labels through vertex i, then the right labels.
At the switch the two colours are precisely e i and e (i+2). -/
theorem switchAt (p : Proper n e) (top : x ≠ e 0) (bottom : e (n+1) ≠ y)
    (i : Nat) (lt : i < n) (different : e i ≠ e (i+2)) :
    Fills n e (fun j => if j ≤ i then e j else e (j+1)) x y := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simpa using top
  · simpa [Nat.not_le.mpr lt] using bottom
  · intro j hj
    by_cases earlier : j < i
    · simpa [show j ≤ i by omega, show j+1 ≤ i by omega] using p j (by omega)
    by_cases same : j = i
    · subst j
      simpa [show ¬i+1 ≤ i by omega] using different
    simpa [show ¬j ≤ i by omega,show ¬j+1 ≤ i by omega] using p (j+1) hj
  · intro j _
    by_cases h : j ≤ i <;> simp [h]

/-- Complete classification of exterior obstructions, including a
single internal vertex. No assumption on the size of the palette. -/
theorem exact_iff (p : Proper n e) :
    (∃ f, Fills n e f x y) ↔
      ¬ (x = e 0 ∧ y = e (n+1)) ∧ ¬ (x = e 1 ∧ y = e n ∧ ¬ Changes n e) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun bad => h.1.2.1 ((forcedRight h bad.1 n (Nat.le_refl n)).trans bad.2.symm),
      fun bad => h.1.2.1 ((forcedLeft h bad.1 bad.2.2 n (Nat.le_refl n)).trans bad.2.1.symm)⟩
  · rintro ⟨first,second⟩
    have left (a : x ≠ e 0) (b : e n ≠ y) : ∃ f, Fills n e f x y :=
      ⟨e,⟨a,b,fun j hj => p j (by omega)⟩,fun _ _ => .inl rfl⟩
    have right (a : x ≠ e 1) (b : e (n+1) ≠ y) : ∃ f, Fills n e f x y :=
      ⟨fun j => e (j+1),⟨a,b,fun j hj => p (j+1) hj⟩,fun _ _ => .inr rfl⟩
    by_cases upper : x = e 0
    · exact right (fun h => p 0 (by omega) (upper.symm.trans h))
        (fun h => first ⟨upper,h.symm⟩)
    by_cases lower : y = e n
    · have b : e (n+1) ≠ y := fun h => p n (Nat.le_refl n) (lower.symm.trans h.symm)
      by_cases top : x = e 1
      · have change : Changes n e := Classical.byContradiction
          (fun h => second ⟨top,lower,h⟩)
        obtain ⟨i,lt,ne⟩ := change
        exact ⟨_,switchAt p upper b i lt ne⟩
      exact right top b
    exact left upper (Ne.symm lower)

/-- A change in the old path must survive somewhere. An unchanged
old path is free to acquire a change. No equality of lengths is needed. -/
theorem transfer (p : Proper n e) (q : Proper m d)
    (top : e 0 = d 0) (first : e 1 = d 1) (last : e n = d m)
    (bottom : e (n+1) = d (m+1)) (keep : Changes n e → Changes m d)
    (old : Fills n e f x y) : ∃ g, Fills m d g x y := by
  obtain ⟨a,b⟩ := (exact_iff p).mp ⟨f,old⟩
  apply (exact_iff q).mpr
  exact ⟨fun h => a ⟨h.1.trans top.symm,h.2.trans bottom.symm⟩,
    fun h => b ⟨h.1.trans first.symm,h.2.1.trans last.symm,fun u => h.2.2 (keep u)⟩⟩

/-! ## Concrete horizontal neighbours

The two horizontal colours and the two vertical edge labels at each
centre must be all different. This condition suffices to identify the
list with precisely the colours allowed by the horizontal neighbours.
-/

abbrev Colour := Fin 4
abbrev Pair := Colour × Colour
abbrev Pins := Nat → Pair

def Avoids (p : Pair) (z : Colour) : Prop := z ≠ p.1 ∧ z ≠ p.2

def Four (a b : Colour) (p : Pair) : Prop :=
  a ≠ b ∧ p.1 ≠ p.2 ∧ Avoids p a ∧ Avoids p b

def Labelled (n : Nat) (e : Nat → Colour) (p : Pins) : Prop :=
  ∀ i, i ≤ n → Four (e i) (e (i+1)) (p i)

/-- The actual colouring constraint, with no reference to edge labels. -/
def Completes (n : Nat) (p : Pins) (f : Nat → Colour) (x y : Colour) : Prop :=
  Fits n f x y ∧ ∀ i, i ≤ n → Avoids (p i) (f i)

def Same (p r : Pair) : Prop := p = r ∨ p = r.swap

def Varied (n : Nat) (p : Pins) : Prop :=
  ∃ i, i < n ∧ ¬ Same (p i) (p (i+1))

variable {p r : Pins} {u v : Nat → Colour} {a b : Colour}

private theorem palette : ∀ a b c d z : Colour,
    a ≠ b → c ≠ d → a ≠ c ∧ a ≠ d → b ≠ c ∧ b ≠ d →
    ((z ≠ c ∧ z ≠ d) ↔ z = a ∨ z = b) := by
  decide +kernel

theorem complement (h : Four a b s) (z : Colour) :
    Avoids s z ↔ z = a ∨ z = b :=
  palette a b s.1 s.2 z h.1 h.2.1 h.2.2.1 h.2.2.2

theorem completes_iff (h : Labelled n u p) (f : Nat → Colour) :
    Completes n p f a b ↔ Fills n u f a b := by
  constructor
  · exact fun ok => ⟨ok.1,fun i hi => (complement (h i hi) _).mp (ok.2 i hi)⟩
  · exact fun ok => ⟨ok.1,fun i hi => (complement (h i hi) _).mpr (ok.2 i hi)⟩

private theorem same_iff (s t : Pair) :
    Same s t ↔ ∀ z : Colour, Avoids s z ↔ Avoids t z := by
  rcases s with ⟨s₁,s₂⟩
  rcases t with ⟨t₁,t₂⟩
  simp only [Same, Avoids, Prod.mk.injEq, Prod.swap_prod_mk]
  revert s₁ s₂ t₁ t₂
  decide +kernel

/-- Fixing one label determines the other from the unordered pins. -/
theorem other_eq {s t : Pair} {c : Colour} (h : Same s t)
    (left : Four a b s) (right : Four a c t) : b = c := by
  have ok := (same_iff s t).mp h b |>.mp left.2.2.2
  exact ((complement right _).mp ok).resolve_left (Ne.symm left.1)

private theorem reverseFour (h : Four a b s) : Four b a s :=
  ⟨Ne.symm h.1,h.2.1,h.2.2.2,h.2.2.1⟩

theorem same_adjacent (h : Labelled n u p) (i : Nat) (lt : i < n) :
    Same (p i) (p (i+1)) ↔ u i = u (i+2) := by
  have left := reverseFour (h i (by omega))
  have right := h (i+1) lt
  constructor
  · exact fun same => other_eq same left right
  · intro eq
    apply (same_iff _ _).mpr
    intro z
    rw [complement left z, complement right z, eq]

theorem varied_iff (h : Labelled n u p) : Varied n p ↔ Changes n u := by
  constructor
  · rintro ⟨i,lt,diff⟩
    exact ⟨i,lt,fun eq => diff ((same_adjacent h i lt).mpr eq)⟩
  · rintro ⟨i,lt,diff⟩
    exact ⟨i,lt,fun eq => diff ((same_adjacent h i lt).mp eq)⟩

/-- For a released pin outside the strip, preserve the exterior centre
colours. Equality of the first and last unordered pairs suffices when
the two exterior labels are preserved. -/
theorem transferPins {f : Nat → Colour} (left : Labelled n u p) (right : Labelled m v r)
    (top : u 0 = v 0) (bottom : u (n+1) = v (m+1))
    (first : Same (p 0) (r 0)) (last : Same (p n) (r m))
    (keep : Varied n p → Varied m r)
    (old : Completes n p f a b) : ∃ g, Completes m r g a b := by
  have fst := left 0 (by omega)
  have lst := reverseFour (left n (Nat.le_refl n))
  rw [top] at fst
  rw [bottom] at lst
  have first' := other_eq first fst (right 0 (by omega))
  have last' := other_eq last lst (reverseFour (right m (Nat.le_refl m)))
  have survive : Changes n u → Changes m v :=
    fun c => (varied_iff right).mp (keep ((varied_iff left).mpr c))
  obtain ⟨g,hg⟩ := transfer (fun i hi => (left i hi).1) (fun i hi => (right i hi).1)
    top first' last' bottom survive ((completes_iff left f).mp old)
  exact ⟨g,(completes_iff right g).mpr hg⟩

/-! ## From alternating phases to edge labels

An active transition has label alpha, the colour missing from all pins.
In an inactive transition the unordered pin pair must stay fixed. This
determines the other label shared by its incident vertices. The phase
is extended at both ends to define the two exterior labels.
-/

def active (phase : Bool) (t : Nat) : Bool :=
  if t % 2 = 0 then phase else !phase

def missing (alpha : Colour) (s : Pair) : Colour :=
  ⟨(6 - (alpha.val + (s.1.val + s.2.val))) % 4, Nat.mod_lt _ (by decide)⟩

def label (alpha : Colour) (phase : Bool) (p : Pins) (i : Nat) : Colour :=
  if active phase i then missing alpha (p (i-1)) else alpha

structure Alternating (n : Nat) (alpha : Colour) (phase : Bool) (p : Pins) : Prop where
  distinct : ∀ i, i ≤ n → (p i).1 ≠ (p i).2
  avoids : ∀ i, i ≤ n → Avoids (p i) alpha
  fixed : ∀ i, i < n → active phase i = false → Same (p i) (p (i+1))

variable {alpha : Colour} {phase : Bool}

private theorem missing_ok : ∀ a c d : Colour,
    c ≠ d → a ≠ c ∧ a ≠ d →
    let z := missing a (c,d)
    a ≠ z ∧ z ≠ c ∧ z ≠ d := by
  decide +kernel

private theorem missing_same (a : Colour) {s t : Pair} (eq : Same s t) :
    missing a s = missing a t := by
  rcases eq with eq | eq
  · rw [eq]
  · rw [eq]
    simp [missing,Nat.add_comm t.2.val t.1.val]

private theorem next_active (phase : Bool) (i : Nat) :
    active phase (i+1) = !(active phase i) := by
  unfold active
  split <;> split <;> first | omega | simp

theorem labels (h : Alternating n alpha phase p) :
    Labelled n (label alpha phase p) p := by
  intro i le
  obtain ⟨ne,ok⟩ := missing_ok alpha (p i).1 (p i).2 (h.distinct _ le) (h.avoids _ le)
  have cell : Four alpha (missing alpha (p i)) (p i) :=
    ⟨ne,h.distinct _ le,h.avoids _ le,ok⟩
  unfold label
  rw [next_active, Nat.add_sub_cancel]
  cases step : active phase i with
  | false => exact cell
  | true =>
    have same : Same (p (i-1)) (p i) := by
      cases i with
      | zero => exact .inl rfl
      | succ j =>
        rw [next_active] at step
        exact h.fixed j le (by simpa using step)
    rw [missing_same alpha same]
    exact reverseFour cell

/-- Direct transfer from the pin pairs. Equal parity is sufficient for
the two terminal labels to have the same phase. -/
theorem transferAlternating {f : Nat → Colour}
    (left : Alternating n alpha phase p) (right : Alternating m alpha phase r)
    (parity : n%2 = m%2) (first : Same (p 0) (r 0)) (last : Same (p n) (r m))
    (keep : Varied n p → Varied m r)
    (old : Completes n p f a b) : ∃ g, Completes m r g a b := by
  apply transferPins (labels left) (labels right) _ _ first last keep old
  · simp only [label,Nat.zero_sub,missing_same alpha first]
  · have eq : active phase (n+1) = active phase (m+1) := by
      rw [next_active, next_active]; simp only [active,parity]
    simp only [label,eq,Nat.add_sub_cancel,missing_same alpha last]

/-! ## From the integer lift to horizontal colours

Rotate the three-letter alphabet so that residue 0 denotes the letter
missing at lift value 0. For the normalized cycle 01,21,20,10,12,02 the
rotated alphabet is 2,0,1. At lift value z the missing letter then has
index z modulo 3. Reversing pairs on odd rows does not change the list.
-/

structure Palette (alpha : Colour) where
  code : Fin 3 → Colour
  injective : ∀ {i j}, code i = code j → i = j
  avoids : ∀ i, alpha ≠ code i

def residue (z : Int) : Fin 3 := ⟨(z%3).toNat,by omega⟩

def unordered (c : Palette alpha) (z : Int) : Pair :=
  (c.code (residue (z+1)), c.code (residue (z+2)))

def decode (c : Palette alpha) (X : Nat → Int) (i : Nat) : Pair :=
  let s := unordered c (X i)
  if (X i + i)%2 = 0 then s else s.swap

def Vertical (n : Nat) (phase : Bool) (X : Nat → Int) : Prop :=
  ∀ t, t < n → X t - 1 ≤ X (t+1) ∧ X (t+1) ≤ X t + 1 ∧
    (active phase t = false → X (t+1) = X t)

def Moves (n : Nat) (X : Nat → Int) : Prop :=
  ∃ t, t < n ∧ X t ≠ X (t+1)

variable {X Y : Nat → Int}

private theorem same_trans {s t w : Pair} (h : Same s t) (k : Same t w) : Same s w :=
  (same_iff _ _).mpr fun z => ((same_iff _ _).mp h z).trans ((same_iff _ _).mp k z)

private theorem same_symm {s t : Pair} (h : Same s t) : Same t s :=
  (same_iff _ _).mpr fun z => ((same_iff _ _).mp h z).symm

private theorem decode_same (c : Palette alpha) (X : Nat → Int) (i : Nat) :
    Same (decode c X i) (unordered c (X i)) := by
  simp only [decode]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem same_value (c : Palette alpha) {i j : Nat} (eq : X i = Y j) :
    Same (decode c X i) (decode c Y j) := by
  have h := decode_same c X i
  rw [eq] at h
  exact same_trans h (same_symm (decode_same c Y j))

theorem decode_step (c : Palette alpha) (ok : Vertical n phase X)
    (i : Nat) (lt : i < n) :
    Same (decode c X i) (decode c X (i+1)) ↔ X i = X (i+1) := by
  refine ⟨fun h => ?_,same_value c⟩
  have pairs := same_trans (same_symm (decode_same c X i))
    (same_trans h (decode_same c X (i+1)))
  obtain ⟨lo,hi,_⟩ := ok i lt
  rcases pairs with forward | reversed
  · have eq := congrArg Fin.val (c.injective (congrArg Prod.fst forward))
    simp only [residue] at eq
    omega
  · have e₁ := congrArg Fin.val (c.injective (congrArg Prod.fst reversed))
    have e₂ := congrArg Fin.val (c.injective (congrArg Prod.snd reversed))
    simp only [residue] at e₁ e₂
    omega

theorem decoded (c : Palette alpha) (ok : Vertical n phase X) :
    Alternating n alpha phase (decode c X) := by
  constructor
  · intro i _
    have ne : c.code (residue (X i + 1)) ≠ c.code (residue (X i + 2)) := by
      intro eq
      have impossible := congrArg Fin.val (c.injective eq)
      simp only [residue] at impossible
      omega
    simp only [decode, unordered]
    split
    · exact ne
    · exact Ne.symm ne
  · intro i _
    simp only [decode, unordered]
    split <;> exact ⟨c.avoids _,c.avoids _⟩
  · intro i hi frozen
    exact same_value c ((ok i hi).2.2 frozen).symm

theorem moves_iff (c : Palette alpha) (ok : Vertical n phase X) :
    Moves n X ↔ Varied n (decode c X) := by
  constructor
  · rintro ⟨i,lt,diff⟩
    exact ⟨i,lt,fun eq => diff ((decode_step c ok i lt).mp eq)⟩
  · rintro ⟨i,lt,diff⟩
    exact ⟨i,lt,fun eq => diff ((decode_step c ok i lt).mpr eq)⟩

/-- An edited lifted column which preserves the endpoints, the parity,
and any occurrence of a change admits all the old exterior colour pairs. -/
theorem transferLift (c : Palette alpha) {f : Nat → Colour}
    (left : Vertical n phase X) (right : Vertical m phase Y)
    (parity : n%2 = m%2) (first : X 0 = Y 0) (last : X n = Y m)
    (keep : Moves n X → Moves m Y)
    (old : Completes n (decode c X) f a b) : ∃ g, Completes m (decode c Y) g a b :=
  transferAlternating (decoded c left) (decoded c right) parity
    (same_value c first) (same_value c last)
    (fun h => (moves_iff c right).mp (keep ((moves_iff c left).mpr h))) old

end Strip.ChainRelease
