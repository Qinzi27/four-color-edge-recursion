import Strip.SevenCornerGrid

/-! # The full charge on each of the two eleven-row ends -/
namespace Strip.CapEndCost
open Grid Prune Cells CornerGrid Incidence SevenCornerGrid
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

variable {w : Board} {T P F : Sites} {j m : Nat}

def cost (w : Board) (T : Sites) (v : Bool) :=
  ((side w.length v).map (TurnFee.sharp w T)).sum

private theorem add (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem totalCap (L : Layout w T P F) (big : 23 ≤ w.length) :
    cost w T false + cost w T true ≤ RowLedger.total w T + 2 := by
  have b := TurnFee.sharpBound L (corners w.length) (disjoint big) (here big)
  rw [corners,List.map_append,add] at b
  exact b

theorem floorCap (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v : Bool) : 12 ≤ cost w T v := by
  have nd : (side w.length v).Nodup := by
    have d := List.nodup_append.mp (show (side w.length false ++ side w.length true).Nodup
      from disjoint big)
    cases v
    · exact d.1
    · exact d.2.1
  have bound := TurnFee.select (TurnFee.fee w T) (TurnFee.sharp w T)
    (t:=side w.length v) nd (fun _ h => h) (fun x _ => TurnFee.le_sharp L.core.nd w x)
  apply Nat.le_trans _ bound
  rw [side,List.map_append,add,patch,patch,List.map_map,List.map_map]
  exact Nat.add_le_add (smallBox L h big many v false) (smallBox L h big many v true)

theorem rowOfSide {z : Cell 18} {v : Bool} (hz : z ∈ side m v) :
    ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ z.1 = yAt m v i := by
  have step (u : Bool) (h : z ∈ patch m v u) :
      ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ z.1 = yAt m v i := by
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact ⟨i,by omega,by omega,rfl⟩
  exact (List.mem_append.mp hz).elim (step false) (step true)

end Strip.CapEndCost
