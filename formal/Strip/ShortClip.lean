import Strip.RampPath

/-!
# A two-step deletion using moving bounds

Clip a prefix and an even shift of the suffix between the same two
legal bands. Their contacts at step six identify both clipped rows.
A pair of disjoint time slices in a column then certifies a change.
-/
namespace Strip.ShortClip
open RampPath

private def clamp (L U F : Panel) : Panel :=
  fun t i => min (max (F t i) (L t i)) (U t i)

private theorem bounded {p : Phase} {q : Nat} {B : Int} {F L U : Panel}
    (lo : Band p q 0 B 0 12 L) (hi : Band p q 0 B 0 12 U)
    (h : Legal p q 0 12 F) : Band p q 0 B 0 12 (clamp L U F) := by
  refine ⟨(h.join lo.toLegal).meet hi.toLegal,?_,?_⟩
  · intro t a b
    rw [clamp,lo.left _ a b,hi.left _ a b]
    omega
  · intro t a b
    rw [clamp,lo.right _ a b,hi.right _ a b]
    omega

theorem clip {p : Phase} {q : Nat} {B : Int} {X L U : Panel}
    (h : Band p q 0 B 0 14 X) (lo : Band p q 0 B 0 12 L) (hi : Band p q 0 B 0 12 U)
    (order : ∀ t i, t ≤ 12 → i ≤ q → L t i ≤ U t i)
    (start : ∀ i, i ≤ q → L 0 i ≤ X 0 i ∧ X 0 i ≤ U 0 i)
    (finish : ∀ i, i ≤ q → L 12 i ≤ X 14 i ∧ X 14 i ≤ U 12 i)
    (mid : ∀ i, i ≤ q → L 6 i = U 6 i)
    (sep : ∀ i, 0 < i → i < q → ∃ t s, t ≤ 12 ∧ s ≤ 12 ∧ U t i < L s i) :
    ∃ Y, Band p q 0 B 0 12 Y ∧
      (∀ i, i ≤ q → X 0 i = Y 0 i ∧ X 14 i = Y 12 i) ∧
      ∀ i, 0 < i → i < q → Changes Y 12 i := by
  have first := bounded lo hi (h.toLegal.restrict (by decide) (by decide))
  have last := bounded lo hi (h.suffix (l:=0) (U:=12) (by decide) (by decide)).toLegal
  let Y := stitch 6 (clamp L U X) (clamp L U (shift 14 12 X))
  have ok : Band p q 0 B 0 12 Y := by
    have a : Band p q 0 B 0 6 (clamp L U X) :=
      ⟨first.toLegal.restrict (by decide) (by decide),
       fun t x y => first.left _ x (by omega),fun t x y => first.right _ x (by omega)⟩
    have b : Band p q 0 B 6 12 (clamp L U (shift 14 12 X)) :=
      ⟨last.toLegal.restrict (by decide) (by decide),
       fun t x y => last.left _ (by omega) y,fun t x y => last.right _ (by omega) y⟩
    apply a.paste b
    intro i ix
    have eq := mid i ix
    unfold clamp
    omega
  refine ⟨Y,ok,?_,?_⟩
  · intro i ix
    have a := start i ix
    have b := finish i ix
    simp only [Y,stitch,clamp,shift,if_pos (by decide : 0 ≤ 6),if_neg (by decide : ¬12 ≤ 6),
      show 12+14-12=14 by decide]
    omega
  · intro i ip iq
    obtain ⟨t,s,ht,hs,e⟩ := sep i ip iq
    have bounds (r : Nat) (le : r ≤ 12) : L r i ≤ Y r i ∧ Y r i ≤ U r i := by
      have a := order r i le (by omega)
      unfold Y stitch clamp
      split <;> omega
    apply Classical.byContradiction
    intro same
    have x := constant_of_no_change same t ht
    have y := constant_of_no_change same s hs
    have t' := (bounds t ht).2
    have s' := (bounds s hs).1
    omega

end Strip.ShortClip
