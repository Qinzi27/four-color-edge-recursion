import Strip.CornerGrid

/-!
# Removing the first and last eight rows

The two column lists on one side have disjoint images. The middle
two columns are not used. Summing both end inequalities gives a bound
on the original board and the budget left for the middle rows.
-/
namespace Strip.CornerSum
open Grid Prune CornerCost CornerGrid RowLedger

variable {w : Board} {T P F : Sites}

def ends (w : Board) (T : Sites) (v : Bool) :=
  (axis.map (fun i => row w T (yAt w.length v i))).sum

def middle (w : Board) (T : Sites) :=
  ((List.range (w.length-16)).map fun i => row w T (8+i)).sum

private theorem addSum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem revSum {α : Type} (f : α → Nat) (xs : List α) :
    (xs.reverse.map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,List.map_append,addSum,ih,List.map_cons,
      List.sum_cons,List.map_nil,List.sum_nil]
    omega

def core (w : Board) (T : Sites) (y : Nat) := fee w T (y,8) + fee w T (y,9)

theorem cols (w : Board) (T : Sites) (y : Nat) :
    (axis.map (fun j => fee w T (y,xAt false j))).sum +
    (axis.map (fun j => fee w T (y,xAt true j))).sum + core w T y = row w T y := by
  have partition : List.finRange 18 =
      (axis.map (xAt false)) ++ [8,9] ++ (axis.map (xAt true)).reverse := by decide
  unfold row
  rw [partition,List.map_append,List.map_append,addSum,addSum,revSum,
    List.map_map,List.map_map]
  simp only [Function.comp_def,core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem pair (w : Board) (T : Sites) (v : Bool) (xs : List Nat) :
    ((xs.flatMap fun i => axis.map fun j => (i,j)).map (charge w T v false)).sum +
    ((xs.flatMap fun i => axis.map fun j => (i,j)).map (charge w T v true)).sum +
    (xs.map (fun i => core w T (yAt w.length v i))).sum =
      (xs.map (fun i => row w T (yAt w.length v i))).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := cols w T (yAt w.length v i)
    simp only [List.flatMap_cons,List.map_append,addSum,List.map_map,
      Function.comp_def,List.map_cons,List.sum_cons,charge,cell] at ih ⊢
    omega

theorem endBound (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (v : Bool) : 6 ≤ ends w T v := by
  have s := pair w T v axis
  change (cells.map (charge w T v false)).sum + (cells.map (charge w T v true)).sum +
    _ = ends w T v at s
  have a := lower L big many v false
  have b := lower L big many v true
  omega

theorem splitRows (w : Board) (T : Sites) (big : 16 ≤ w.length) :
    total w T = ends w T false + middle w T + ends w T true := by
  have reverse : ((List.range 8).map (fun i => w.length-8+i)) =
      (axis.map (yAt w.length true)).reverse := by
    have eq : List.range 8 = [0,1,2,3,4,5,6,7] := by decide
    rw [eq]
    simp only [axis,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,yAt,if_true,List.cons.injEq]
    repeat' first | constructor | omega | rfl
  have p : List.range w.length =
      (axis.map (yAt w.length false)) ++ ((List.range (w.length-16)).map (fun i => 8+i))
        ++ (axis.map (yAt w.length true)).reverse := by
    calc
      _ = List.range ((w.length-8)+8) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by
        rw [List.range_add, reverse]
        have part : List.range (w.length-8) = List.range 8 ++
            ((List.range (w.length-16)).map (fun i => 8+i)) := by
          conv => lhs; rw [show w.length-8 = 8+(w.length-16) by omega,List.range_add]
        rw [part]
        rfl
  unfold total
  rw [p,List.map_append,List.map_append,addSum,addSum,revSum,
    List.map_map,List.map_map,List.map_map]
  rfl

/-- The exact integer count on a real board, without a palette hypothesis. -/
theorem reserve (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) : 12 + middle w T ≤ total w T := by
  have a := endBound L big many true
  have b := endBound L big many false
  rw [splitRows _ _ big]
  omega

theorem cap (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (above : 12*w.length < countWord w + 10) : middle w T ≤ 17 := by
  have a := reserve L big (by omega)
  have b := RowLedger.identity L
  omega

/-- In particular the three-colour optimum at each of the 38 target
heights is now at most six units above the conjectured value. -/
theorem upper (j m : Nat) (pos : 0 < j) (big : 16 ≤ m) :
    optimum 18 j m + 4 ≤ 12*m := by
  obtain ⟨w,len,real,count⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  by_cases many : 4 < countWord w
  · obtain ⟨T,P,F,L⟩ := Incidence.layout real (by omega)
    have a := reserve L (by omega) many
    have b := RowLedger.identity L
    omega
  · omega

end Strip.CornerSum
