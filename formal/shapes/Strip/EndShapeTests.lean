import Strip.FortyThree
import Strip.EndPatterns
import Strip.LocalNine
import Strip.CapRectangle

/-!
# Width 18: separate the remaining 43 pairs by charge

At charge 26 an end must exhibit an exception. No certificate for
absence of such exceptions is used to establish the equivalences.
-/
namespace Strip.EndShapeTests
open Grid Concrete CornerGrid RowLedger Incidence CapEndCost EndPatterns
set_option maxHeartbeats 3500000
variable {m : Nat} {w : Board} {T P F : Sites}

/-- A medium or high cost exception, with explicit half budgets.
In the 6+10 case it is enough to reject the six-unit half alone. -/
def mask (w : Board) (T : Sites) (v u : Bool) : Prop :=
  let a := LocalNine.half (mark w.length T v u)
  let b := LocalNine.half (mark w.length T v (!u))
  6 ≤ a ∧ a ≤ b ∧ a+b = cost w T v ∧ (
    (((a ≤ 6 ∧ b ≤ 8) ∨ (a ≤ 7 ∧ b ≤ 7)) ∧ ¬ few w T v) ∨
    (((a ≤ 6 ∧ b ≤ 10) ∨ (a ≤ 7 ∧ b ≤ 9) ∨ (a ≤ 8 ∧ b ≤ 8)) ∧
      HeavyCut.Shape w T v))

theorem project (L : Layout w T P F) (real : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (low : total w T = 26) (v : Bool)
    (bad : exception w T v) : ∃ u, mask w T v u := by
  have id := RowLedger.identity L
  obtain ⟨u,eq,lb,le,a,b,c⟩ := LocalNine.split L real big (by omega) v
  refine ⟨u,lb,le,eq,?_⟩
  rcases bad with ⟨sm,no⟩ | ⟨sm,no⟩ | ⟨_,sm,shape⟩
  · exact False.elim (no (quiet13 L real big (by omega) v sm))
  · exact .inl ⟨b sm,no⟩
  · exact .inr ⟨c sm,shape⟩

/-- Witness with an actual end that violates a cheap-end property or
carries all the required cuts. A purely local rejection is sufficient. -/
def witness (m : Nat) : Prop :=
  ∃ (w : Board) (T P F : Sites) (v : Bool), w.length = m ∧
    (rect 18 3).minimal w ∧ Layout w T P F ∧ total w T = 26 ∧
    12 ≤ cost w T v ∧ cost w T v ≤ 16 ∧
    ¬ CapRectangle.Full w.length T v ∧ Nonempty (LocalNine.Palette w T) ∧
    ∃ u, mask w T v u

theorem pattern (big : 23 ≤ m) : attained 18 3 m (12*m-8) ↔ witness m := by
  constructor
  · rintro ⟨w,len,real,val⟩
    have many : 4 < countWord w := by omega
    obtain ⟨T,P,F,L⟩ := Incidence.layout real (by omega)
    have id := RowLedger.identity L
    have eq : total w T = 26 := by omega
    obtain ⟨v,bad⟩ := alternatives L real (by omega) (by omega)
    have a := floorCap L real (by omega) many false
    have b := floorCap L real (by omega) many true
    have bound := totalCap L (by omega)
    exact ⟨w,T,P,F,v,len,real,L,eq,floorCap L real (by omega) many v,
      by cases v <;> omega,CapRectangle.exclude L.core (by omega) v,
      LocalNine.palette L real (by omega),project L real (by omega) eq v bad⟩
  · rintro ⟨w,T,P,F,_,len,real,L,eq,_⟩
    have id := RowLedger.identity L
    exact ⟨w,len,real,by omega⟩

def single (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-9)
def rows := FinalAnchor.list24.filter (fun m => decide (FortyThree.width m = 2))
def singles := FinalAnchor.list24.all single
def clean : Prop := ∀ m ∈ rows, ¬ witness m

theorem inventory :
    rows = ((List.range 18).map (fun i => 23+2*i)) ++ [121] ∧
      rows.length = 19 ∧ FinalAnchor.list24.length = 24 ∧ rows.Nodup := by
  decide +kernel

theorem equivalent (mem : m ∈ FinalAnchor.list24) :
    FortyThree.test m = true ↔
      single m = true ∧ (FortyThree.width m = 2 → ¬ witness m) := by
  have ge := (FinalAnchor.height m).mp mem
  have bound := of_decide_eq_true
    (List.all_eq_true.mp FortyThree.inventory.2.1 m mem)
  have e := pattern (m:=m) (by omega)
  rw [FortyThree.test,single,BoardCheck.empty_iff,BoardCheck.empty_iff]
  constructor
  · intro no
    refine ⟨fun p l u => no p l (by omega),fun h w => ?_⟩
    exact no (12*m-8) (by omega) (by omega) (e.mpr w)
  · rintro ⟨small,top⟩ p l u real
    by_cases low : p ≤ 12*m-9
    · exact small p l low real
    have same : p = 12*m-8 := by omega
    subst p
    exact top (by omega) (e.mp real)
theorem split : FortyThree.all = true ↔ singles = true ∧ clean := by
  rw [FortyThree.all,List.all_eq_true,singles,List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun m mem => ((equivalent mem).mp (h m mem)).1,?_⟩
    intro m hm
    obtain ⟨mem,b⟩ := List.mem_filter.mp hm
    exact ((equivalent mem).mp (h m mem)).2 (of_decide_eq_true b)
  · rintro ⟨first,second⟩ m mem
    exact (equivalent mem).mpr ⟨first m mem,fun h =>
      second m (List.mem_filter.mpr ⟨mem,decide_eq_true h⟩)⟩

theorem compact :
    singles = true ∧ clean ↔
      ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 :=
  split.symm.trans FortyThree.compact

theorem original :
    singles = true ∧ clean ↔ AnchorCheck.tests 37 = true :=
  split.symm.trans FortyThree.iff38

theorem periods (cap : TwoSmall.Reclose) (pay : TwoSmall.Pack)
    (two : PackOptimal.tests = true) (one : singles = true) (shape : clean)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  FortyThree.periods cap pay two (split.mpr ⟨one,shape⟩) B t lo odd pos even

end Strip.EndShapeTests
