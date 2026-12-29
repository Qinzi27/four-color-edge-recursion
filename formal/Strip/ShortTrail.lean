import Strip.RampPath

/-!
# Checking a bound on an endpoint of a fourteen-step band

Each proof path starts with the negation of the desired bound and
propagates it one edge at a time. The path must reach a contradiction
with a wall or the chosen branch of a split. Directions are base-four
digits, least significant first. The remaining value 1 marks the end.
A truncated path is rejected. The checker needs no assumption that a
search algorithm found every path.
-/
namespace Strip.ShortTrail
open RampPath HeightRamp
set_option maxHeartbeats 1800000

private def hold (up : Bool) (z x : Int) : Prop :=
  if up then z ≤ x else x ≤ z

private def across (up : Bool) (t : Nat) (z : Int) : Int :=
  z + (if up then -1 else 2) - (z+t)%2

private def along (up a : Bool) (z : Int) : Int :=
  if a then z + (if up then -1 else 1) else z

private theorem horizontalStep {t : Nat} {x y z : Int} {up : Bool}
    (edge : H t x y) (h : hold up z x) : hold up (across up t z) y := by
  unfold H at edge
  cases up <;> simp [hold,across] at h ⊢ <;> omega

private theorem temporalStep {a : Bool} {x y z : Int} {up : Bool}
    (edge : V a x y) (h : hold up z x) : hold up (along up a z) y := by
  cases a <;> cases up <;> simp [hold,along,V] at edge h ⊢ <;> omega

private def stop (q : Nat) (B : Int) (ct ci : Nat) (cz : Int) (small : Bool)
    (t i : Nat) (z : Int) (up : Bool) : Bool :=
  (i == 0 && (if up then decide (0 < z) else decide (z < 0))) ||
  (i == q && (if up then decide (B < z) else decide (z < B))) ||
  (t == ct && i == ci && up == small && (if up then decide (cz < z) else decide (z ≤ cz)))

private def run (p : Phase) (q : Nat) (B : Int) (ct ci : Nat) (cz : Int)
    (small up : Bool) : Nat → Nat → Nat → Int → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, t, i, z, path =>
    if path = 1 then stop q B ct ci cz small t i z up
    else if path%4 = 0 then
      i > 0 && run p q B ct ci cz small up fuel t (i-1) (across up (t+1) z) (path/4)
    else if path%4 = 1 then
      i < q && run p q B ct ci cz small up fuel t (i+1) (across up t z) (path/4)
    else if path%4 = 2 then
      t > 0 && run p q B ct ci cz small up fuel (t-1) i
        (along up (active (p i) (t-1)) z) (path/4)
    else
      t < 14 && run p q B ct ci cz small up fuel (t+1) i
        (along up (active (p i) t) z) (path/4)

def check (p : Phase) (q : Nat) (B : Int) (ct ci : Nat) (cz : Int) (small : Bool)
    (t i : Nat) (z : Int) (up : Bool) (path : Nat) : Bool :=
  run p q B ct ci cz small up 24 t i z path

variable {p : Phase} {q : Nat} {B : Int} {ct ci : Nat} {cz : Int} {small : Bool}
    {t i : Nat} {z : Int} {up : Bool} {path : Nat} {X : Panel}

private theorem terminal (h : Band p q 0 B 0 14 X)
    (branch : if small then X ct ci ≤ cz else cz < X ct ci)
    (ht : t ≤ 14) (ok : stop q B ct ci cz small t i z up = true) :
    ¬ hold up z (X t i) := by
  have a := h.left t (by omega) ht
  have b := h.right t (by omega) ht
  cases up <;> cases small <;> simp [stop,hold] at branch ok ⊢ <;>
    rcases ok with (r | r) | r <;> simp_all <;> omega

private theorem impossible {fuel : Nat} (h : Band p q 0 B 0 14 X)
    (branch : if small then X ct ci ≤ cz else cz < X ct ci) (ht : t ≤ 14) (hi : i ≤ q)
    (ok : run p q B ct ci cz small up fuel t i z path = true) :
    ¬ hold up z (X t i) := by
  induction fuel generalizing t i z path with
  | zero => simp [run] at ok
  | succ fuel ih =>
    intro bound
    rw [run] at ok
    split at ok
    · exact terminal h branch ht ok bound
    split at ok
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨pos,next⟩ := ok
      have e := h.hor t (i-1) (by omega) ht (by omega)
      rw [show i-1+1=i by omega] at e
      have rev := (invert _ _ _).mp e
      rw [←Int.natCast_succ] at rev
      exact ih ht (by omega) next (horizontalStep rev bound)
    split at ok
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨lt,next⟩ := ok
      exact ih ht lt next (horizontalStep (h.hor t i (by omega) ht lt) bound)
    split at ok
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨pos,next⟩ := ok
      have e := h.ver (t-1) i (by omega) (by omega) hi
      rw [show t-1+1=t by omega] at e
      have rev : V (active (p i) (t-1)) (X t i) (X (t-1) i) := by
        unfold V at *
        exact ⟨by omega,by omega,fun a => (e.2.2 a).symm⟩
      exact ih (by omega) hi next (temporalStep rev bound)
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨lt,next⟩ := ok
      exact ih lt hi next (temporalStep (h.ver t i (by omega) lt hi) bound)

theorem sound (h : Band p q 0 B 0 14 X)
    (branch : if small then X ct ci ≤ cz else cz < X ct ci) (ht : t ≤ 14) (hi : i ≤ q)
    (ok : check p q B ct ci cz small t i z up path = true) :
    ¬ (if up then z ≤ X t i else X t i ≤ z) :=
  impossible (fuel := 24) (path := path) h branch ht hi ok

end Strip.ShortTrail
