import Strip.RampPath

/-!
# Exact lifts for rectangular arrays of ordered ternary pairs

A symbol is one of six ordered pairs of distinct letters, indexed in
the order of HeightRamp.tooth after reversing every odd row. All tests
on a word are made on its actual, unreversed colours. A square argument
proves that the choice made at the top and down each column is coherent.
-/

namespace RampPath.Words

open HeightRamp

set_option maxHeartbeats 2000000

abbrev Word := Nat → Nat → Fin 6

def pair (w : Word) (t i : Nat) := actual t (w t i).val

def swaps (x y : Nat × Nat) : Prop := x.swap = y

structure Valid (p : Phase) (q T : Nat) (w : Word) : Prop where
  across : ∀ t i, t ≤ T → i < q → (pair w t i).2 ≠ (pair w t (i+1)).1
  along : ∀ t i, t < T → i ≤ q →
    (pair w t i).1 ≠ (pair w (t+1) i).1 ∧ (pair w t i).2 ≠ (pair w (t+1) i).2
  freeze : ∀ t i, t < T → i ≤ q → active (p i) t = false →
    swaps (pair w t i) (pair w (t+1) i)
  sides : ∀ t i, t < T → (i = 0 ∨ i = q) → swaps (pair w t i) (pair w (t+1) i)

def Varies (w : Word) (T i : Nat) : Prop :=
  ∃ t, t < T ∧ ¬ swaps (pair w t i) (pair w (t+1) i)

def code (x : Int) : Fin 6 := ⟨(x%6).toNat, by omega⟩

def project (X : Panel) : Word := fun t i => code (X t i)

def advance (x : Int) (j : Fin 6) (k : Int) : Int := x + ((j.val:Int)-x+k)%6 - k

theorem code_val (x : Int) : ((code x).val:Int) = x%6 := by
  unfold code; simp only; omega

theorem advance_code (x : Int) (j : Fin 6) (k : Int) :
    code (advance x j k) = j := by
  apply Fin.ext
  have val := code_val (advance x j k)
  have hj := j.isLt
  unfold advance at *
  omega

theorem act (t j : Nat) : actual (t%2) j = actual t j := by
  simp [actual]

theorem next_act (t j : Nat) : actual (t%2+1) j = actual (t+1) j := by
  unfold actual
  rw [show (t%2+1)%2=(t+1)%2 by omega]

theorem across_iff (t : Nat) (x : Int) (j : Fin 6) :
    (actual t (code x).val).2 ≠ (actual t j.val).1 ↔ H t x (advance x j 2) := by
  have e := horizontal ⟨t%2,by omega⟩ (code x) j
  simp only [act, code_val] at e
  unfold advance H
  omega

private theorem vertical_arithmetic : ∀ i j : Fin 6,
    ((j.val+6-i.val)%6 ∈ ([0,1,5] : List Nat)) ↔
    ((j.val:Int) - (i.val:Int) + 1)%6 ≤ 2 := by
  decide +kernel

theorem along_iff (t : Nat) (x : Int) (j : Fin 6) (p : Bool) :
    let a := actual t (code x).val
    let b := actual (t+1) j.val
    ((a.1 ≠ b.1 ∧ a.2 ≠ b.2) ∧ (p = false → swaps a b)) ↔ V p x (advance x j 1) := by
  have e := vertical ⟨t%2,by omega⟩ (code x) j
  simp only [act, next_act] at e
  have z := code_val x
  have hj := j.isLt
  have hi := (code x).isLt
  simp only [swaps,Prod.swap] at e ⊢
  rw [e.1,e.2,vertical_arithmetic,Fin.ext_iff]
  clear e
  have congr : ((j.val:Int) - (code x).val + 1)%6 = ((j.val:Int)-x+1)%6 := by omega
  rw [congr]
  unfold advance V
  have fixed : (code x).val = j.val ↔ x + ((j.val:Int)-x+1)%6 - 1 = x := by
    constructor
    · intro same
      rw [← same, z]
      omega
    · intro eq
      change advance x j 1 = x at eq
      have h := advance_code x j 1
      rw [eq] at h
      exact congrArg Fin.val h
  rw [fixed]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by omega,by omega,b⟩
  · rintro ⟨a,b,c⟩
    exact ⟨by omega,c⟩

theorem across_proj (t : Nat) (x y : Int) (e : H t x y) :
    (actual t (code x).val).2 ≠ (actual t (code y).val).1 := by
  apply (across_iff _ _ _).mpr
  have hy := code_val y
  unfold advance H at *
  omega

theorem along_proj (t : Nat) (x y : Int) (p : Bool) (e : V p x y) :
    let a := actual t (code x).val
    let b := actual (t+1) (code y).val
    (a.1 ≠ b.1 ∧ a.2 ≠ b.2) ∧ (swaps a b ↔ x = y) := by
  have hy := code_val y
  have eq : advance x (code y) 1 = y := by
    unfold V at e
    unfold advance
    omega
  have z := along_iff t x (code y) false
  rw [eq] at z
  have m := along_iff t x (code y) p
  rw [eq] at m
  have h := m.mpr e
  refine ⟨h.1,fun a => ((z.mp ⟨h.1,fun _ => a⟩).2.2 rfl).symm,?_⟩
  intro same
  exact (z.mpr ⟨e.1,e.2.1,fun _ => same.symm⟩).2 rfl

def top (w : Word) : Nat → Int
  | 0 => (w 0 0).val
  | i+1 => advance (top w i) (w 0 (i+1)) 2

def lift (w : Word) : Panel
  | 0 => top w
  | t+1 => fun i => advance (lift w t i) (w (t+1) i) 1

theorem top_code (w : Word) (i : Nat) : code (top w i) = w 0 i := by
  cases i with
  | zero =>
    apply Fin.ext
    have h := (w 0 0).isLt
    simp only [top,code]
    omega
  | succ i => exact advance_code _ _ _

theorem lift_code (w : Word) (t i : Nat) : code (lift w t i) = w t i := by
  cases t with
  | zero => exact top_code w i
  | succ t => exact advance_code _ _ _

theorem right_inverse (w : Word) : project (lift w) = w :=
  funext fun t => funext fun i => lift_code w t i


variable {p : Phase} {q T U : Nat} {A B : Int} {X : Panel} {w : Word}

theorem Valid.ver (h : Valid p q T w) (t i : Nat) (lt : t < T) (ix : i ≤ q) :
    V (active (p i) t) (lift w t i) (lift w (t+1) i) := by
  apply (along_iff _ _ (w (t+1) i) _).mp
  simp only [lift_code]
  exact ⟨h.along _ _ lt ix,h.freeze _ _ lt ix⟩

theorem Valid.hor (h : Valid p q T w) (t i : Nat) (le : t ≤ T) (ix : i < q) :
    H t (lift w t i) (lift w t (i+1)) := by
  have atRow (s : Nat) (hs : s ≤ T) :
      H s (lift w s i) (advance (lift w s i) (w s (i+1)) 2) := by
    apply (across_iff _ _ _).mp
    rw [lift_code]
    exact h.across s i hs ix
  induction t with
  | zero => exact atRow 0 le
  | succ t ih =>
    have l := h.ver t i le (by omega)
    have r := h.ver t (i+1) le ix
    have e := atRow (t+1) le
    have eq := (advance_code (lift w (t+1) i) (w (t+1) (i+1)) 2).trans
      (lift_code w (t+1) (i+1)).symm
    have key : ∀ a b, code a = code b → a%6 = b%6 := by
      intro a b same
      rw [← code_val, ← code_val, same]
    have sq := square _ _ _ _ _ _ (ih (by omega)) ⟨l.1,l.2.1⟩ ⟨r.1,r.2.1⟩ e (key _ _ eq)
    rw [sq] at e
    exact e

theorem Valid.side (h : Valid p q T w) (t i : Nat) (le : t ≤ T) (ix : i = 0 ∨ i = q) :
    lift w t i = lift w 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have sw := (along_proj t _ _ _ (h.ver t i le (by omega))).2
    simp only [lift_code] at sw
    exact (sw.mp (h.sides t i le ix)).symm.trans (ih (by omega))

theorem Valid.band (h : Valid p q T w) :
    Band p q (lift w 0 0) (lift w 0 q) 0 T (lift w) :=
  ⟨⟨fun t i _ => h.hor t i,fun t i _ => h.ver t i⟩,
    fun t _ le => h.side t 0 le (.inl rfl),fun t _ le => h.side t q le (.inr rfl)⟩

theorem project_valid (h : Band p q A B 0 T X) : Valid p q T (project X) := by
  refine ⟨fun t i le ix => across_proj _ _ _ (h.hor t i (by omega) le ix),
    fun t i lt ix => (along_proj _ _ _ _ (h.ver t i (by omega) lt ix)).1,?_,?_⟩
  · intro t i lt ix frozen
    have step := h.ver t i (by omega) lt ix
    exact (along_proj _ _ _ _ step).2.mpr (step.2.2 frozen).symm
  · intro t i lt ix
    apply (along_proj _ _ _ _ (h.ver t i (by omega) lt (by omega))).2.mpr
    rcases ix with rfl | rfl
    · exact (h.left t (by omega) (by omega)).trans (h.left (t+1) (by omega) lt).symm
    · exact (h.right t (by omega) (by omega)).trans (h.right (t+1) (by omega) lt).symm

theorem project_varies (h : Band p q A B 0 T X) (i : Nat) (ix : i ≤ q) :
    Varies (project X) T i ↔ Changes X T i := by
  constructor
  · rintro ⟨t,lt,ns⟩
    exact ⟨t,lt,fun same => ns ((along_proj _ _ _ _ (h.ver t i (by omega) lt ix)).2.mpr same)⟩
  · rintro ⟨t,lt,ne⟩
    exact ⟨t,lt,fun sw => ne ((along_proj _ _ _ _ (h.ver t i (by omega) lt ix)).2.mp sw)⟩

theorem pair_of_parity {t s : Nat} {i : Nat} {v : Word}
    (eq : w t i = v s i) (par : t%2 = s%2) : pair w t i = pair v s i := by
  unfold pair actual
  rw [eq,par]

/-- Replace a path of actual ternary pairs without assuming a lift
or prescribing which row can be simultaneously swapped. -/
theorem replace (h : Valid p q T w) (pos : 0 < q) (source : 3*q ≤ T)
    (target : 8*q ≤ U) (par : U%2 = T%2) :
    ∃ v, Valid p q U v ∧
      (∀ t i, t ≤ q → i ≤ q → pair v t i = pair w t i ∧
        pair v (U-t) i = pair w (T-t) i) ∧
      (∀ i, i ≤ q → Varies w T i → Varies v U i) := by
  obtain ⟨Y,ok,ends,keep⟩ := reroute h.band pos source target par
  refine ⟨project Y,project_valid ok,?_,?_⟩
  · intro t i le ix
    obtain ⟨a,b⟩ := ends t i le ix
    constructor
    · apply pair_of_parity _ rfl
      unfold project
      rw [a,lift_code]
    · apply pair_of_parity _ (by omega)
      unfold project
      rw [b,lift_code]
  · intro i ix ch
    have e := project_varies h.band i ix
    rw [right_inverse] at e
    exact (project_varies ok i ix).mpr (keep i ix (e.mp ch))

end RampPath.Words
