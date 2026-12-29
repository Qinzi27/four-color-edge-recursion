import Strip.RampPath

/-!
# Checking the two bounding paths of a shortened interval

Each entry uses five bits with a common offset of twelve. Horizontal
parity is invariant under this translation. The two row indices proving
strict separation in a column occupy consecutive four-bit fields.
Only the decoded inequalities enter the mathematical proof.
-/
namespace Strip.ShortCurves
open RampPath HeightRamp
set_option maxHeartbeats 1800000

private def entry (q c t i : Nat) := (c >>> (5 * (t * (q+1)+i))) % 32

def unpack (q c : Nat) : Panel := fun t i => (entry q c t i : Int) - 12

private def path (p : Phase) (q : Nat) (B : Int) (c : Nat) : Bool :=
  let x := entry q c
  (List.range 13).all (fun t =>
    (x t 0 == 12) && ((x t q : Int) == B+12) &&
    (List.range q).all (fun i =>
      let a := x t i
      let b := x t (i+1)
      let r := (a+t)%2
      decide (a ≤ b+1+r) && decide (b+r ≤ a+2))) &&
  (List.range 12).all (fun t =>
    (List.range (q+1)).all (fun i =>
      let a := x t i
      let b := x (t+1) i
      decide (a ≤ b+1) && decide (b ≤ a+1) &&
        (active (p i) t || a == b)))

def check (p : Phase) (q : Nat) (B : Int) (l u a : Nat) : Bool :=
  path p q B l && path p q B u &&
  (List.range (q+1)).all (fun i =>
    (List.range 13).all (fun t => decide (entry q l t i ≤ entry q u t i)) &&
    (entry q l 6 i == entry q u 6 i) &&
    ((i == 0) || (i == q) ||
     (let t := (a >>> (8*(i-1)))%16
      let s := (a >>> (8*(i-1)+4))%16
      decide (t ≤ 12) && decide (s ≤ 12) && decide (entry q u t i < entry q l s i))))

private theorem valid {p : Phase} {q : Nat} {B : Int} {c : Nat}
    (ok : path p q B c = true) : Band p q 0 B 0 12 (unpack q c) := by
  simp only [path,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at ok
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t i _ ht hi
    have a := (ok.1 t (by omega)).2 i hi
    unfold H unpack
    omega
  · intro t i _ ht hi
    have a := ok.2 t ht i (by omega)
    unfold V unpack
    refine ⟨by omega,by omega,?_⟩
    intro frozen
    rw [frozen] at a
    simp at a
    omega
  · intro t _ ht
    have a := (ok.1 t (by omega)).1.1
    unfold unpack
    omega
  · intro t _ ht
    have a := (ok.1 t (by omega)).1.2
    unfold unpack
    omega

theorem sound {p : Phase} {q : Nat} {B : Int} {l u a : Nat}
    (ok : check p q B l u a = true) :
    Band p q 0 B 0 12 (unpack q l) ∧ Band p q 0 B 0 12 (unpack q u) ∧
    (∀ t i, t ≤ 12 → i ≤ q → unpack q l t i ≤ unpack q u t i) ∧
    (∀ i, i ≤ q → unpack q l 6 i = unpack q u 6 i) ∧
    (∀ i, 0 < i → i < q → ∃ t s, t ≤ 12 ∧ s ≤ 12 ∧ unpack q u t i < unpack q l s i) := by
  simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at ok
  refine ⟨valid ok.1.1,valid ok.1.2,?_,?_,?_⟩
  · intro t i ht hi
    have h := (ok.2 i (by omega)).1.1 t (by omega)
    unfold unpack
    omega
  · intro i hi
    rw [unpack,unpack,(ok.2 i (by omega)).1.2]
  · intro i ip hi
    have h := (ok.2 i (by omega)).2.resolve_left (by omega)
    exact ⟨_,_,h.1.1,h.1.2,by unfold unpack; omega⟩

end Strip.ShortCurves
