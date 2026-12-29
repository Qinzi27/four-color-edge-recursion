import Std

/-!
# End colours for an arbitrary finite path of two-element lists

Vertices have indices 0 through n. The two choices at vertex i are
u i and d i. The right choice of one vertex is the left choice of
the next. Removing the first vertex gives two exact subproblems. A
second forbidden pair of end colours survives if and only if every
list is the same. The proof includes the one-vertex case.
-/

namespace Strip.ShortChain

set_option maxHeartbeats 1800000

variable {α : Type} {n m : Nat} {u d : Nat → α} {x y : α}

def Admissible (n : Nat) (u d : Nat → α) : Prop :=
  (∀ i, i ≤ n → u i ≠ d i) ∧ (∀ i, i < n → d i = u (i+1))

def Flat (n : Nat) (u d : Nat → α) : Prop :=
  ∀ i, i < n → u i = d (i+1)

def Path (n : Nat) (u d : Nat → α) (x y : α) : Prop :=
  ∃ f : Nat → α, x ≠ f 0 ∧ f n ≠ y ∧ (∀ i, i < n → f i ≠ f (i+1)) ∧
    ∀ i, i ≤ n → f i = u i ∨ f i = d i

def shift (u : Nat → α) := fun i => u (i+1)

private theorem peel : Path (n+1) u d x y ↔
    (x ≠ u 0 ∧ Path n (shift u) (shift d) (u 0) y) ∨
    (x ≠ d 0 ∧ Path n (shift u) (shift d) (d 0) y) := by
  constructor
  · rintro ⟨f,top,bot,step,lists⟩
    have tail : Path n (shift u) (shift d) (f 0) y :=
      ⟨shift f,step 0 (by omega),bot,fun i lt => step (i+1) (by omega),
        fun i le => lists (i+1) (by omega)⟩
    rcases lists 0 (by omega) with a|b
    · exact .inl ⟨a ▸ top,a ▸ tail⟩
    · exact .inr ⟨b ▸ top,b ▸ tail⟩
  · have cons (v : α) (mem : v = u 0 ∨ v = d 0) (ne : x ≠ v)
        (tail : Path n (shift u) (shift d) v y) : Path (n+1) u d x y := by
      obtain ⟨f,top,bot,step,lists⟩ := tail
      let g : Nat → α := fun i => match i with | 0 => v | k+1 => f k
      refine ⟨g,ne,bot,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact top
        | succ k => exact step k (by omega)
      · intro i hi
        cases i with
        | zero => exact mem
        | succ k => exact lists k (by omega)
    rintro (⟨h,t⟩ | ⟨h,t⟩)
    · exact cons _ (.inl rfl) h t
    · exact cons _ (.inr rfl) h t

private theorem flat_succ :
    Flat (n+1) u d ↔ u 0 = d 1 ∧ Flat n (shift u) (shift d) := by
  constructor
  · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
  · rintro ⟨a,b⟩ i hi
    cases i with
    | zero => exact a
    | succ k => exact b k (by omega)

/-- Exact two-terminal obstruction, over any colour type. -/
theorem forbidden (h : Admissible n u d) :
    ¬ Path n u d x y ↔
      (x = u 0 ∧ y = d n) ∨ (x = d 0 ∧ y = u n ∧ Flat n u d) := by
  induction n generalizing u d x with
  | zero =>
    have ne := h.1 0 (by omega)
    have single : Path 0 u d x y ↔
        (x ≠ u 0 ∧ u 0 ≠ y) ∨ (x ≠ d 0 ∧ d 0 ≠ y) := by
      constructor
      · rintro ⟨f,a,b,_,mem⟩
        rcases mem 0 (by omega) with e|e
        · exact .inl ⟨e ▸ a,e ▸ b⟩
        · exact .inr ⟨e ▸ a,e ▸ b⟩
      · rintro (⟨a,b⟩ | ⟨a,b⟩)
        · exact ⟨u,a,b,by omega,fun _ _ => .inl rfl⟩
        · exact ⟨d,a,b,by omega,fun _ _ => .inr rfl⟩
    have flat : Flat 0 u d := fun _ lt => by omega
    rw [single]
    grind
  | succ n ih =>
    have ok : Admissible n (shift u) (shift d) :=
      ⟨fun i hi => h.1 (i+1) (by omega),fun i hi => h.2 (i+1) (by omega)⟩
    have share : d 0 = shift u 0 := h.2 0 (by omega)
    have first := h.1 0 (by omega)
    have next := ok.1 0 (by omega)
    have last := h.1 (n+1) (by omega)
    have one := ih (x := u 0) ok
    have two := ih (x := d 0) ok
    rw [peel,flat_succ]
    simp only [shift] at one two share next ⊢
    grind

/-! ## Horizontal pin colours and changing pairs -/

abbrev Colour := Fin 4
abbrev Column := Nat → Colour

def Inactive (phase : Bool) (i : Nat) : Prop :=
  if i%2 = 0 then phase = true else phase = false

instance (phase : Bool) (i : Nat) : Decidable (Inactive phase i) := by
  unfold Inactive
  infer_instance

def Swap (l r : Column) (i : Nat) : Prop :=
  l i = r (i+1) ∧ r i = l (i+1)

def Steady (n : Nat) (l r : Column) : Prop := ∀ i, i < n → Swap l r i

def Changed (n : Nat) (l r : Column) : Prop := ∃ i, i < n ∧ ¬ Swap l r i

structure Valid (n : Nat) (a : Colour) (phase : Bool) (l r : Column) : Prop where
  letters : ∀ i, i ≤ n → l i ≠ a ∧ r i ≠ a ∧ l i ≠ r i
  along : ∀ i, i < n → l i ≠ l (i+1) ∧ r i ≠ r (i+1)
  fixed : ∀ i, i < n → Inactive phase i → Swap l r i

def FreePair (a b : Colour) (s t : Colour) : Prop :=
  a ≠ b ∧ s ≠ t ∧ a ≠ s ∧ a ≠ t ∧ b ≠ s ∧ b ≠ t

def fourth (a s t : Colour) : Colour :=
  ⟨(6 - (a.val + s.val + t.val)) % 4,by omega⟩

private theorem fourth_ok : ∀ a s t : Colour, s ≠ a → t ≠ a → s ≠ t →
    FreePair a (fourth a s t) s t := by unfold FreePair; decide

private theorem symmetric (a s t : Colour) : fourth a s t = fourth a t s := by
  apply Fin.ext
  simp only [fourth]
  rw [Nat.add_right_comm]

private theorem alternate (phase : Bool) (i : Nat) :
    Inactive phase (i+1) ↔ ¬ Inactive phase i := by
  cases phase <;> unfold Inactive <;> split <;> split <;> simp_all <;> omega

def enter (a : Colour) (phase : Bool) (l r : Column) (i : Nat) : Colour :=
  if Inactive phase i then a else fourth a (l i) (r i)

def exit (a : Colour) (phase : Bool) (l r : Column) (i : Nat) : Colour :=
  if Inactive phase i then fourth a (l i) (r i) else a

def Fits (n : Nat) (l r f : Column) (x y : Colour) : Prop :=
  x ≠ f 0 ∧ f n ≠ y ∧ (∀ i, i < n → f i ≠ f (i+1)) ∧
    ∀ i, i ≤ n → f i ≠ l i ∧ f i ≠ r i

def Can (n : Nat) (l r : Column) (x y : Colour) : Prop :=
  ∃ f, Fits n l r f x y

variable {a s t v z : Colour} {phase : Bool} {l r L R : Column}

private theorem free_iff (ok : FreePair a v s t) :
    (z ≠ s ∧ z ≠ t) ↔ z = a ∨ z = v := by
  simp only [FreePair,Colour] at *
  omega

theorem pair (h : Valid n a phase l r) (i : Nat) (le : i ≤ n) :
    FreePair (enter a phase l r i) (exit a phase l r i) (l i) (r i) := by
  obtain ⟨la,ra,lr⟩ := h.letters i le
  obtain ⟨ab,st,as',at',bs,bt⟩ := fourth_ok a (l i) (r i) la ra lr
  unfold enter exit
  split
  · exact ⟨ab,st,as',at',bs,bt⟩
  · exact ⟨ab.symm,st,bs,bt,as',at'⟩

theorem admissible (h : Valid n a phase l r) :
    Admissible n (enter a phase l r) (exit a phase l r) := by
  refine ⟨fun i le => (pair h i le).1,?_⟩
  intro i lt
  by_cases test : Inactive phase i
  · obtain ⟨left,right⟩ := h.fixed i lt test
    have next : ¬Inactive phase (i+1) := fun h => (alternate phase i).mp h test
    rw [exit,enter,if_pos test,if_neg next,left,right,symmetric]
  · rw [exit,enter,if_neg test,if_pos ((alternate phase i).mpr test)]

theorem can_iff (h : Valid n a phase l r) :
    Can n l r s t ↔ Path n (enter a phase l r) (exit a phase l r) s t := by
  constructor
  · rintro ⟨f,top,bot,step,ok⟩
    exact ⟨f,top,bot,step,fun i hi => (free_iff (pair h i hi)).mp (ok i hi)⟩
  · rintro ⟨f,top,bot,step,ok⟩
    exact ⟨f,top,bot,step,fun i hi => (free_iff (pair h i hi)).mpr (ok i hi)⟩

/-- Equality of the two unordered lists is equivalent to exchanging
the two horizontal letters since both vertical pin edges are proper. -/
theorem exchanged (h : Valid n a phase l r) (i : Nat) (lt : i < n) :
    Swap l r i ↔ enter a phase l r i = exit a phase l r (i+1) := by
  constructor
  · rintro ⟨left,right⟩
    by_cases test : Inactive phase i
    · have next : ¬Inactive phase (i+1) := fun h => (alternate phase i).mp h test
      rw [enter,exit,if_pos test,if_neg next]
    · rw [enter,exit,if_neg test,if_pos ((alternate phase i).mpr test),left,right,symmetric]
  · intro links
    have one := pair h i (by omega)
    have two := pair h (i+1) (by omega)
    rw [links,(admissible h).2 i lt] at one
    have proper := h.along i lt
    simp only [FreePair,Swap,Colour] at *
    omega

theorem steady_iff (h : Valid n a phase l r) :
    Steady n l r ↔ Flat n (enter a phase l r) (exit a phase l r) :=
  ⟨fun one i hi => (exchanged h i hi).mp (one i hi),
   fun two i hi => (exchanged h i hi).mpr (two i hi)⟩

theorem change_iff : Changed n l r ↔ ¬ Steady n l r := by
  unfold Changed Steady
  grind

/-- Both terminal colours are actual arbitrary colours, even if one
comes from a released terminal pin. -/
theorem reject (h : Valid n a phase l r) :
    ¬ Can n l r s t ↔
      (s = enter a phase l r 0 ∧ t = exit a phase l r n) ∨
      (s = exit a phase l r 0 ∧ t = enter a phase l r n ∧ Steady n l r) := by
  rw [can_iff h,forbidden (admissible h),steady_iff h]

theorem transfer (old : Valid n a phase l r) (new : Valid m a phase L R)
    (parity : n%2 = m%2) (first : l 0 = L 0 ∧ r 0 = R 0)
    (last : l n = L m ∧ r n = R m)
    (same : Steady n l r ↔ Steady m L R) :
    Can n l r s t ↔ Can m L R s t := by
  have is : Inactive phase n ↔ Inactive phase m := by simp [Inactive,parity]
  have endIn : enter a phase l r n = enter a phase L R m := by
    simp only [enter,is,last.1,last.2]
  have endOut : exit a phase l r n = exit a phase L R m := by
    simp only [exit,is,last.1,last.2]
  have startIn : enter a phase l r 0 = enter a phase L R 0 := by
    simp only [enter,first.1,first.2]
  have startOut : exit a phase l r 0 = exit a phase L R 0 := by
    simp only [exit,first.1,first.2]
  have eq : (¬ Can n l r s t) ↔ ¬ Can m L R s t := by
    rw [reject old,reject new,endIn,endOut,startIn,startOut,same]
  grind

theorem transferJ (old : Valid n a phase l r) (new : Valid m a phase L R)
    (parity : n%2 = m%2) (first : l 0 = L 0 ∧ r 0 = R 0)
    (last : l n = L m ∧ r n = R m)
    (same : Changed n l r ↔ Changed m L R) :
    Can n l r s t ↔ Can m L R s t := by
  rw [change_iff,change_iff] at same
  exact transfer old new parity first last (by grind)

end Strip.ShortChain
