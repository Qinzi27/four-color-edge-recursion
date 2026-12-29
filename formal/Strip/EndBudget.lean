import Strip.CornerEnd
import Strip.BandBudget

/-!
# Taking only as many boundary rows as the estimate requires

Choose one row at an end where the eight-row bill is six, eight
otherwise. The possible missing contact at either cut was accounted
for in CornerEnd. No information about tree components is needed.
-/
namespace Strip.EndBudget
open Grid Prune CornerCost RowLedger CornerGrid CornerSum BandBudget

set_option maxHeartbeats 1500000
variable {w : Board} {T P F : Sites}

theorem add (f : Nat → Nat) (y a b : Nat) :
    tally f y (a+b) = tally f y a + tally f (y+a) b := by
  induction a generalizing y with
  | zero => simp [tally]
  | succ a ih =>
    rw [Nat.succ_add,head,head f y a,ih,Nat.add_assoc,Nat.add_comm 1 a,Nat.add_assoc]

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

theorem choose (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 72 < countWord w) (v : Bool) :
    ∃ a : Nat, (a = 1 ∨ a = 8) ∧ 6 + a/8 ≤ tally (row w T)
      (if v then w.length-a else 0) a := by
  have h := endBound L big (by omega) v
  by_cases eq : ends w T v = 6
  · have b := CornerEnd.boundary L big many eq
    refine ⟨1,.inl rfl,?_⟩
    rw [head]
    cases v <;> simpa [tally,yAt] using b
  · refine ⟨8,.inr rfl,?_⟩
    cases v
    · rw [if_neg (by decide),top]
      omega
    · rw [if_pos rfl,bottom _ _ big]
      omega

theorem trim (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (above : 12*w.length < countWord w + 10) :
    ∃ a b : Nat, (a = 1 ∨ a = 8) ∧ (b = 1 ∨ b = 8) ∧ a+b ≤ w.length ∧
      tally (row w T) a (w.length-a-b) + a/8 + b/8 ≤ 17 := by
  obtain ⟨a,i,p⟩ := choose L big (by omega) false
  obtain ⟨b,j,q⟩ := choose L big (by omega) true
  change 6 + a/8 ≤ tally (row w T) 0 a at p
  change 6 + b/8 ≤ tally (row w T) (w.length-b) b at q
  refine ⟨a,b,i,j,by omega,?_⟩
  have totalEq : total w T = tally (row w T) 0 w.length := by simp [tally,total]
  rw [show tally (row w T) 0 w.length =
        tally (row w T) 0 (a+(w.length-a-b)+b) from congrArg _ (by omega),
      add,add,show 0+(a+(w.length-a-b)) = w.length-b by omega,Nat.zero_add] at totalEq
  have id := RowLedger.identity L
  omega

end Strip.EndBudget
