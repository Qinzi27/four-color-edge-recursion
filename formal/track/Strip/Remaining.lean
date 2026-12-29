import Strip.NoFour
import Strip.FinalAnchor
import Strip.TwoSmall

/-!
# From the original 38 tests to 69 pairs and the conditional period assertion

All intervals are inclusive. The statements here evaluate the top count
at every height. They do not decide the smaller intervals.
-/
namespace Strip.Remaining
open Grid Concrete AnchorCheck
set_option maxHeartbeats 2200000

def width (m : Nat) := min 5 (FinalAnchor.width m)
def test (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-10+width m)
def all := FinalAnchor.list24.all test

theorem inventory : (FinalAnchor.list24.map width).sum = 69 ∧
    FinalAnchor.list24.all (fun m => decide (1 ≤ width m ∧ width m ≤ 5)) = true ∧
    (heights 37).length * 5 = 190 := by
  decide +kernel

theorem row (m : Nat) (ge : 23 ≤ m) :
    BoardCheck.empty 18 3 m (12*m-9) (12*m-5) = true ↔ check m = true :=
  NoFour.fewer (by decide) (by omega) _

theorem each (m : Nat) (mem : m ∈ FinalAnchor.list24) :
    test m = true ↔ FinalAnchor.test m = true := by
  have z := (FinalAnchor.height m).mp mem
  by_cases last : m = 121
  · subst m
    exact row 121 (by decide)
  have small : FinalAnchor.width m ≤ 5 := by
    unfold FinalAnchor.width
    rw [if_neg last]
    omega
  rw [test,width,Nat.min_eq_right small,FinalAnchor.test]

theorem iff24 : all = true ↔ FinalAnchor.all = true := by
  unfold all FinalAnchor.all
  rw [List.all_eq_true,List.all_eq_true]
  exact ⟨fun h m mem => (each m mem).mp (h m mem),
    fun h m mem => (each m mem).mpr (h m mem)⟩

theorem iff38 : all = true ↔ tests 37 = true :=
  iff24.trans FinalAnchor.iff38

theorem compact : all = true ↔
    ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 :=
  iff24.trans FinalAnchor.compact

theorem reduction : AnchorMove.Second ∧ all = true ↔ FiniteTail.Formulas := by
  rw [iff24,FinalAnchor.reduction]

theorem small (cap : TwoSmall.Reclose) (pay : TwoSmall.Pack) :
    TwoSmall.all = true ∧ all = true ↔ FiniteTail.Formulas := by
  rw [TwoSmall.iff15 cap pay,reduction]

theorem periods (cap : TwoSmall.Reclose) (pay : TwoSmall.Pack)
    (two : TwoSmall.all = true) (three : all = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  FinalAnchor.periods (TwoSmall.second cap pay two) (iff24.mp three) B t lo odd pos even

end Strip.Remaining
