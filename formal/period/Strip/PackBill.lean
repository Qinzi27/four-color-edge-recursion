import Strip.PackWindow
import Strip.PackFinite
import Strip.PackLedger
import Strip.PackSum

/-!
# Reading the three charged rows from a real two-colour board

The two uncharged buffer rows need to be internal. The three charged
rows also satisfy the odd-height rigidity test. Only the centre has
to contain a tree cell. Distinct counted windows may share a buffer.
-/

namespace Strip.PackBill
open Grid Allocation Band PackTile PackWindow PackLowCost PackLedger PackSum

variable {w : Board 18} {T P F : List (Point 18)} {y : Nat}

def Test : Prop :=
  ∀ a b x d e : Row, admissible a b x d e → cheap b x d →
    (small a b x → mild x d e → False) ∧ (mild a b x → small x d e → False)

private theorem window (D : Chart.Data w T) (odd : w.length % 2 = 1)
    (lo : 3 ≤ y) (hi : y+3 < w.length)
    (a : ¬ TwoSmall.Standard T (y-1)) (b : ¬ TwoSmall.Standard T y)
    (c : ¬ TwoSmall.Standard T (y+1)) (hit : ∃ i, (y,i) ∈ T) :
    admissible (code D (y-2)) (code D (y-1)) (code D y) (code D (y+1)) (code D (y+2)) := by
  have n := stack_of D (y-2) (by omega)
  have m := stack_of D (y-1) (by omega)
  have up := local_of D odd ⟨by omega,by omega⟩ a
  have down := local_of D odd ⟨by omega,by omega⟩ c
  rw [show y-2+1=y-1 by omega] at n
  rw [show y-1+1=y by omega] at m up
  rw [show y+1-1=y by omega] at down
  obtain ⟨i,hit⟩ := hit
  exact ⟨line_of D _ (by omega),line_of D _ (by omega),line_of D _ (by omega),
    line_of D _ (by omega),line_of D _ (by omega),n,m,stack_of D y (by omega),
    stack_of D (y+1) (by omega),top_of D _ ⟨by omega,by omega⟩,bot_of D _ ⟨by omega,hi⟩,
    up,local_of D odd ⟨by omega,by omega⟩ b,down,any_of i ((x_all D _ i).mpr hit)⟩

private theorem donate (test : Test) (L : Incidence.Layout w T P F)
    (D : Chart.Data w T) (odd : w.length % 2 = 1)
    (lo : 3 ≤ y) (hi : y+3 < w.length)
    (a : ¬ TwoSmall.Standard T (y-1)) (b : ¬ TwoSmall.Standard T y)
    (c : ¬ TwoSmall.Standard T (y+1)) (low : charge w T P F y ≤ 2) :
    5 ≤ charge w T P F (y-1) ∨ 5 ≤ charge w T P F (y+1) ∨
      (4 ≤ charge w T P F (y-1) ∧ 4 ≤ charge w T P F (y+1)) := by
  by_cases top : 5 ≤ charge w T P F (y-1)
  · exact .inl top
  by_cases bot : 5 ≤ charge w T P F (y+1)
  · exact .inr (.inl bot)
  have active := tree L (y:=y) (by omega) (by omega) (by omega) (by omega)
  have localOk := window D odd lo hi a b c active
  have base := low2 L D (y:=y) (by omega) (by omega)
    (raw L (by omega) (by omega) (by decide) low)
  obtain ⟨north,south⟩ := test _ _ _ _ _ localOk base
  have smallUp := low4 L D (y:=y-1) (by omega) (by omega)
    (raw L (by omega) (by omega) (by decide) (by omega))
  have smallDown := low4 L D (y:=y+1) (by omega) (by omega)
    (raw L (by omega) (by omega) (by decide) (by omega))
  rw [show y-1+1=y by omega] at smallUp
  rw [show y+1-1=y by omega] at smallDown
  refine .inr (.inr ⟨?_,?_⟩)
  · apply Nat.le_of_not_gt
    intro small
    have bound := low3 L D (y:=y-1) (by omega) (by omega)
      (raw L (by omega) (by omega) (by decide) (by omega))
    rw [show y-1+1=y by omega] at bound
    exact north bound smallDown
  · apply Nat.le_of_not_gt
    intro small
    have bound := low3 L D (y:=y+1) (by omega) (by omega)
      (raw L (by omega) (by omega) (by decide) (by omega))
    rw [show y+1-1=y by omega] at bound
    exact south smallUp bound

open Classical in
private theorem allowance (test : Test) (L : Incidence.Layout w T P F)
    (D : Chart.Data w T) (odd : w.length % 2 = 1)
    (lo : 2 ≤ y) (hi : y+4 < w.length) :
    good (fun i => charge w T P F i - 2)
      (fun i => if TwoSmall.Standard T i then 1 else 0) y := by
  simp only [PackSum.good,offer]
  by_cases low : charge w T P F (y+1) ≤ 2
  · by_cases a : TwoSmall.Standard T y
    · rw [if_pos a]; omega
    by_cases b : TwoSmall.Standard T (y+1)
    · rw [if_pos b]; omega
    by_cases c : TwoSmall.Standard T (y+2)
    · rw [if_pos c]; omega
    have pay := donate test L D odd (y:=y+1) (by omega) hi
      (by simpa using a) b c low
    rw [show y+1-1=y by omega,show y+1+1=y+2 by omega] at pay
    omega
  · omega

open Classical in
theorem segment (test : Test) (L : Incidence.Layout w T P F)
    (D : Chart.Data w T) (odd : w.length % 2 = 1) (high : 5 ≤ w.length)
    {a n : Nat} (lo : 2 ≤ a) (hi : a+n+2 ≤ w.length) :
    n + 3*countWord w ≤ 34*w.length + 8 +
      3*((List.range' a n).filter (fun i => decide (TwoSmall.Standard T i))).length := by
  have localPay := PackSum.bound (a:=a) (n:=n)
    (d:=fun i => charge w T P F i - 2)
    (s:=fun i => if TwoSmall.Standard T i then 1 else 0)
    (fun i l h => allowance test L D odd (by omega) (by omega))
  rw [PackSum.filter (TwoSmall.Standard T)] at localPay
  have sub := part (fun i => charge w T P F i - 2)
    (a:=1) (n:=w.length-2) (b:=a) (k:=n) (by omega) (by omega)
  have bill := less (charge w T P F) (a:=1) (n:=w.length-2)
    (fun i l h => two L D odd high l (by omega))
  have limit : total (charge w T P F) 1 (w.length-2) ≤ Incidence.cost w T P F := size L
  have id := Incidence.identity L
  omega

end Strip.PackBill
