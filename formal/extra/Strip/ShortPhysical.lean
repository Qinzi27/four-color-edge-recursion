import Strip.ShortWord
import Strip.ColourRun

namespace Strip.ShortPhysical
open Grid Prune ColourRun Truncate ShortWord

set_option maxHeartbeats 1500000

variable {w : List (Pins 18)} {T : List (Cell 18)} {D : Colours w T} {y : Nat}

def code (a b x k : Fin 4) : Fin 4 :=
  if k = a then 0 else if k = b then 1 else if k = x then 3 else 2

theorem inject {a b x k v : Fin 4} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    code a b x k = code a b x v ↔ k = v := by
  constructor
  · intro h
    unfold code at h
    repeat' first | omega | split at h
  · rintro rfl
    rfl

def pos (i : Nat) : Fin 6 := ⟨min 5 i,by omega⟩
def first (D : Colours w T) (y : Nat) :=
  left D (triple 6 0) (y+1)
def snd (D : Colours w T) (y : Nat) :=
  right D (triple 6 0) (y+1)
def L (D : Colours w T) (y : Nat) : Letters :=
  fun t i => code (first D y) (snd D y) D.alpha (left D (triple 6 (pos i)) (y+1+t))
def R (D : Colours w T) (y : Nat) : Letters :=
  fun t i => code (first D y) (snd D y) D.alpha (right D (triple 6 (pos i)) (y+1+t))
def phase (D : Colours w T) (y i : Nat) :=
  decide (down D (triple 6 (pos i)) (y+1) ≠ D.alpha)

private theorem groupsOf {P : Nat → Prop} (h : ∀ i, i < 6 → P i) : groups P :=
  ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)⟩

private theorem nearOf {P : Nat → Nat → Prop}
    (h : ∀ i j, i+1 = j → j < 6 → P i j) : pairs P :=
  ⟨h 0 1 rfl (by decide),h 1 2 rfl (by decide),h 2 3 rfl (by decide),
   h 3 4 rfl (by decide),h 4 5 rfl (by decide)⟩

theorem input17 (W : Word (k:=6) D y 17) :
    input (L D y) (R D y) (phase D y) := by
  have inside (t : Nat) (h : t < 15) : Inner y 17 (y+1+t) := by unfold Inner; omega
  have avoidBoth (t : Nat) (ht : t < 15) (i : Fin 6) :
      left D (triple 6 i) (y+1+t) ≠ D.alpha ∧ right D (triple 6 i) (y+1+t) ≠ D.alpha := by
    obtain ⟨l,r⟩ := W.actual (y+1+t) (by omega) (by omega) i
    exact ⟨avoid D ⟨_,l⟩,avoid D ⟨_,r⟩⟩
  have ab : first D y ≠ snd D y := (W.distinct _ (inside 0 (by decide)) 0).1
  have ax : first D y ≠ D.alpha := (avoidBoth 0 (by decide) 0).1
  have bx : snd D y ≠ D.alpha := (avoidBoth 0 (by decide) 0).2
  have ne {x z : Fin 4} (h : x ≠ z) :
      code (first D y) (snd D y) D.alpha x ≠ code (first D y) (snd D y) D.alpha z :=
    fun e => h ((inject ab ax bx).mp e)
  have non {x : Fin 4} (h : x ≠ D.alpha) :
      code (first D y) (snd D y) D.alpha x ≠ 3 := by
    have d := ne h
    rw [show code (first D y) (snd D y) D.alpha D.alpha = 3 by simp [code,ax.symm,bx.symm]] at d
    exact d

  have force (i t : Nat) (ht : t < 14) :
      (if t % 2 = 0 then phase D y i = true else phase D y i = false) →
      down D (triple 6 (pos i)) (y+1+t) ≠ D.alpha := by
    let closed (t : Nat) := down D (triple 6 (pos i)) (y+1+t) ≠ D.alpha
    have prod (t : Nat) (ht : t < 14) : closed t ↔ ¬ closed (t+1) := by
      unfold closed
      rw [W.join _ (inside t (by omega)) (inside (t+1) (by omega)) (pos i)]
      exact not_congr (W.alternate _ (inside (t+1) (by omega)) (pos i))
    have alt (t : Nat) (h : t < 14) : closed t ↔
        (if t % 2 = 0 then phase D y i = true else phase D y i = false) := by
      induction t with
      | zero => simp [closed,phase]
      | succ t ih =>
        have e := prod t (by omega)
        have d := ih (by omega)
        rw [d] at e
        split at e <;> split <;> first | omega | cases z : phase D y i <;> simp [z] at e ⊢ <;> exact e
    exact (alt t ht).mpr
  refine ⟨?_,?_,allOf ?_,allOf ?_⟩
  · change code (first D y) (snd D y) D.alpha (first D y) = 0
    simp [code]
  · change code (first D y) (snd D y) D.alpha (snd D y) = 1
    simp [code,ab.symm]
  · intro t ht
    refine ⟨groupsOf ?_,nearOf ?_⟩
    · intro i _
      rw [get_eq _ t i (by omega),get_eq _ t i (by omega)]
      obtain ⟨a,b⟩ := avoidBoth t ht (pos i)
      exact ⟨non a,non b,ne (W.distinct _ (inside t ht) (pos i)).1⟩
    · intro i j adj bound
      rw [get_eq _ t i (by omega),get_eq _ t j (by omega)]
      exact ne (W.across _ (inside t ht) (pos i) (pos j) (by simp only [pos]; omega))
  · intro t ht
    have sw (i : Nat) (h : Swaps D (triple 6 (pos i)) (y+1+t)) :
        Truncate.flip (L D y) (R D y) i t (t+1) := by
      unfold Truncate.flip
      rw [get_eq _ t i (by omega),get_eq _ t i (by omega),get_eq _ (t+1) i (by omega),
        get_eq _ (t+1) i (by omega)]
      exact ⟨congrArg _ h.1,congrArg _ h.2⟩
    refine ⟨groupsOf ?_,sw 0 (W.sides _ (inside t (by omega)) (inside (t+1) (by omega))
      _ (by decide)),sw 5 (W.sides _ (inside t (by omega)) (inside (t+1) (by omega))
      _ (by decide))⟩
    intro i _
    obtain ⟨a,b⟩ := W.along (y+1+t) (by omega) (by omega) (pos i)
    unfold step
    rw [get_eq _ t i (by omega),get_eq _ t i (by omega),get_eq _ (t+1) i (by omega),
      get_eq _ (t+1) i (by omega)]
    exact ⟨ne a,ne b,fun e => sw i (W.freeze _ (inside t (by omega)) (inside (t+1) (by omega))
      (pos i) (force i t ht e))⟩

theorem choices (W : Word (k:=6) D y 17) :
    ∃ a b c d, Together (L D y) (R D y) (phase D y) a b c d :=
  ShortWord.choose (input17 W)

end Strip.ShortPhysical
