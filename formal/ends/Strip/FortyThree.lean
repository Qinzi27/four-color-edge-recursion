import Strip.NoSeven
import Strip.FinalAnchor
import Strip.PackOptimal

/-!
# The 38 original tests, each with four counts excluded, and a shorter list
-/
namespace Strip.FortyThree
open Grid Concrete AnchorCheck
set_option maxHeartbeats 2500000

def twoCounts (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-8)
def width (m : Nat) := min 2 (FinalAnchor.width m)
def test (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-10+width m)
def all := FinalAnchor.list24.all test

theorem inventory : (FinalAnchor.list24.map width).sum = 43 ∧
    FinalAnchor.list24.all (fun m => decide (1 ≤ width m ∧ width m ≤ 2)) = true ∧
    (heights 37).length * 2 = 76 := by
  decide +kernel

theorem top38 : (heights 37).all (fun m =>
    BoardCheck.empty 18 3 m (12*m-7) (12*m-4)) = true := by
  apply List.all_eq_true.mpr
  intro m mem
  have h := (height _ _).mp mem
  exact NoSeven.top (by decide) (by omega)

theorem row (m : Nat) (ge : 23 ≤ m) : twoCounts m = true ↔ check m = true := by
  have h := NoSeven.truncate (j:=3) (m:=m) (by decide) (by omega) (12*m-9) (12*m-4)
  rwa [Nat.min_eq_left (by omega)] at h

theorem original : (heights 37).all twoCounts = true ↔ tests 37 = true := by
  rw [tests,List.all_eq_true,List.all_eq_true]
  constructor <;> intro h m mem <;> have z := (height _ _).mp mem
  · exact (row m (by omega)).mp (h m mem)
  · exact (row m (by omega)).mpr (h m mem)

theorem each (m : Nat) (mem : m ∈ FinalAnchor.list24) :
    test m = true ↔ FinalAnchor.test m = true := by
  have z := (FinalAnchor.height m).mp mem
  have eq : 12*m-10+width m = min (12*m-8) (12*m-10+FinalAnchor.width m) := by
    unfold width
    omega
  rw [test,eq,FinalAnchor.test]
  exact NoSeven.truncate (by decide) (by omega) _ _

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
    PackOptimal.tests = true ∧ all = true ↔ FiniteTail.Formulas := by
  rw [PackOptimal.iff15 cap pay,reduction]

theorem periods (cap : TwoSmall.Reclose) (pay : TwoSmall.Pack)
    (two : PackOptimal.tests = true) (three : all = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  FinalAnchor.periods (PackOptimal.second cap pay two) (iff24.mp three) B t lo odd pos even

end Strip.FortyThree
