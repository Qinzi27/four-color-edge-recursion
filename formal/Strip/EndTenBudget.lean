import Strip.EndTenGrid
import Strip.WordBound

/-!
# A shorter interval of remaining heights

Removing a rows costs p. The first ten rows allow the simultaneous
credits 7p - 2a ≥ 40 and 19p - 3a ≥ 111. The same argument applies
at the other end. Both sides use disjoint rows for height at least 20.
-/
namespace Strip.EndTenBudget
open Grid CornerCost CornerGrid RowLedger CornerSum BandBudget EndBudget

set_option maxHeartbeats 1500000
variable {w : Board} {T P F : Sites}

private theorem top (w : Board) (T : Sites) :
    tally (row w T) 0 8 = ends w T false := by
  have eq : List.range 8 = axis.map (yAt w.length false) := by
    change List.range 8 = axis.map (fun i => i-1)
    decide
  unfold tally ends
  rw [eq,List.map_map]
  simp only [Nat.zero_add,Function.comp_def]

private theorem bottom (w : Board) (T : Sites) (big : 16 ≤ w.length) :
    tally (row w T) (w.length-8) 8 = ends w T true := by
  have f := splitRows w T big
  have t : tally (row w T) 0 w.length = total w T := by simp [tally,total]
  rw [← t,show tally (row w T) 0 w.length =
        tally (row w T) 0 (8+(w.length-16)+8) from
      congrArg _ (by omega),add,add,top] at f
  rw [show 0+(8+(w.length-16)) = w.length-8 by omega] at f
  change ends w T false + middle w T + tally (row w T) (w.length-8) 8 = _ at f
  exact Nat.add_left_cancel f


def pay (w : Board) (T : Sites) (v : Bool) (a : Nat) :=
  tally (row w T) (if v then w.length-a else 0) a

private theorem paidEight (w : Board) (T : Sites) (big : 20 ≤ w.length) (v : Bool) :
    pay w T v 8 = ends w T v := by
  cases v
  · exact top _ _
  · exact bottom _ _ (by omega)

private theorem paidTen (w : Board) (T : Sites) (big : 20 ≤ w.length) (v : Bool) :
    pay w T v 10 = pay w T v 8 +
      row w T (yAt w.length v 9) + row w T (yAt w.length v 10) := by
  cases v
  · change tally (row w T) 0 (8+2) = tally (row w T) 0 8 + row w T 8 + row w T 9
    rw [add]
    simp [tally,Nat.add_assoc,show List.range 2 = [0,1] by decide]
  · change tally (row w T) (w.length-10) (2+8) =
      tally (row w T) (w.length-8) 8 + row w T (w.length-9) + row w T (w.length-10)
    rw [add,head,head,show w.length-10+2 = w.length-8 by omega,
      show w.length-10+1 = w.length-9 by omega]
    have e (i : Nat) : tally (row w T) i 0 = 0 := rfl
    rw [e]
    omega

theorem choose (L : Incidence.Layout w T P F) (big : 20 ≤ w.length)
    (many : 72 < countWord w) (v : Bool) :
    ∃ a : Nat, 1 ≤ a ∧ a ≤ 10 ∧ 40 + 2*a ≤ 7*pay w T v a ∧
      111 + 3*a ≤ 19*pay w T v a := by
  have h := endBound L (by omega) (by omega) v
  have e := paidEight w T big v
  by_cases enough : 8 ≤ pay w T v 8
  · exact ⟨8,by decide,by decide,by omega,by omega⟩
  by_cases later : 9 ≤ pay w T v 10
  · exact ⟨10,by decide,by decide,by omega,by omega⟩
  have early : 6 ≤ row w T (yAt w.length v 1) := by
    by_cases low : ends w T v = 6
    · exact CornerEnd.boundary L (by omega) many low
    have f := paidTen w T big v
    exact EndTenGrid.first L (by omega) many v (by omega) (by omega)
  have earlyPay : 6 ≤ pay w T v 1 := by
    rw [pay,head]
    cases v <;> simpa [tally,yAt] using early
  exact ⟨1,by decide,by decide,by omega,by omega⟩

theorem trim (L : Incidence.Layout w T P F) (big : 20 ≤ w.length)
    (many : 72 < countWord w) :
    ∃ a b p q : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ w.length ∧
      40+2*a ≤ 7*p ∧ 40+2*b ≤ 7*q ∧ 111+3*a ≤ 19*p ∧ 111+3*b ≤ 19*q ∧
      56+3*a ≤ 10*p ∧ 56+3*b ≤ 10*q ∧
      (WordBound.fees (row w T) a (w.length-a-b)).sum + p + q = total w T := by
  obtain ⟨a,l,u,i,j⟩ := choose L big many false
  obtain ⟨b,r,v,k,d⟩ := choose L big many true
  refine ⟨a,b,_,_,l,r,by omega,i,k,j,d,by omega,by omega,?_⟩
  have totalEq : total w T = tally (row w T) 0 w.length := by simp [tally,total]
  rw [show tally (row w T) 0 w.length =
        tally (row w T) 0 (a+(w.length-a-b)+b) from congrArg _ (by omega),
      add,add,show 0+(a+(w.length-a-b)) = w.length-b by omega,Nat.zero_add] at totalEq
  change tally (row w T) a (w.length-a-b) + tally (row w T) 0 a +
      tally (row w T) (w.length-b) b = total w T
  omega

end Strip.EndTenBudget
