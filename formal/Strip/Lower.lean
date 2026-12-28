import Strip.Stairs
import Strip.Combs
import Strip.Verified
import Strip.Sharp
import Strip.Focus

/-!
# Unconditional lower bounds on all odd heights at widths 15 and 18

The two exact profiles only need the separate upper-bound evidence.
-/
namespace Strip.Lower

open Grid Widths

theorem repeats : Verified.Repeats :=
  ⟨Stairs.stairs15.template, Combs.comb18r0.template, Combs.comb18r1.template,
   Combs.comb18r2.template, Stairs.three15.template, Stairs.three18.template⟩

theorem inputs : Inputs := Verified.inputs repeats

theorem all15 (m : Nat) (ge : 3 ≤ m) (odd : m%2 = 1) :
    two15 m ≤ optimum 15 2 m ∧ three15 m ≤ optimum 15 3 m :=
  lower15 inputs m ge odd

theorem all18 (m : Nat) (ge : 3 ≤ m) (odd : m%2 = 1) :
    two18 m ≤ optimum 18 2 m ∧ three18 m ≤ optimum 18 3 m :=
  lower18 inputs m ge odd

/-- Actual three-colour maxima, with no scan hypotheses. -/
theorem rate15 (j : Nat) (ge : 3 ≤ j) : Sharp.Rate 15 j 10 8 := Sharp.of15 inputs j ge

theorem rate18 (j : Nat) (ge : 3 ≤ j) : Sharp.Rate 18 j 12 10 := Sharp.of18 inputs j ge

theorem criterion15 :
    Tail (Affine.residual (gap 15) 1 1) ↔ Focus.Ceiling 15 9 1 := Focus.reduce15 inputs

theorem criterion18 :
    Tail (Affine.residual (gap 18) 2 3) ↔ Focus.Ceiling 18 34 3 := Focus.reduce18 inputs

theorem profile15 (h : Bridge.Evidence15) :
    (∀ m : Nat, 3 ≤ m → m%2 = 1 → gap 15 m = Concrete.gap15 m) ∧
      Concrete.Profile (gap 15) 1 1 65 2 2 :=
  Verified.profile15 repeats h

theorem profile18 (h : Bridge.Evidence18) :
    (∀ m : Nat, 3 ≤ m → m%2 = 1 → gap 18 m = Concrete.gap18 m) ∧
      Concrete.Profile (gap 18) 2 3 25 6 4 :=
  Verified.profile18 repeats h

end Strip.Lower
