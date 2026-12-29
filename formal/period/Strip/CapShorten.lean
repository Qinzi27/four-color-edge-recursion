import Strip.CapExtendGrid
import Strip.Eighteen

/-!
# Shortening by six rows between two standard cuts

Write the intervening word as m with length 3t−1. Replace the outer
pieces by a one-row cap and a cap of length 3t+1. Together with two
separators this makes an odd board of height 6t+3. Its pin count is
the count on m plus 34t+36. The width-eighteen ceiling therefore
bounds the count on m by 34t. Finally splice the original exterior
pieces with t−2 comb periods, losing at most 68 pins.
-/
namespace Strip.CapRows
open Grid Prune CornerGrid TwoSmall
set_option maxHeartbeats 2500000

private theorem regroup (u v m : Word) :
    join u (join v m) = join (join u m.reverse) v := by
  simp [join]

private theorem combined (u v : Word) : countWord (join u v) = countWord u + countWord v := by
  rw [show join u v = (u ++ [space]) ++ v.reverse by simp [join],
    Wide.count_append,Wide.count_append,countReverse,
    show countWord [space] = 0 by decide +kernel,Nat.add_zero]

private theorem keep (u : Word) {m : Word} (h : Inside m) : Inside (join u m.reverse) := by
  obtain ⟨s,p,rfl,r⟩ := h
  exact ⟨u ++ space :: s,p,by simp [join],r⟩

private theorem middleCost {u v m : Word} {t : Nat} (h : Locked u (join v m))
    (right : Inside v) (endM : Inside m) (size : m.length + 1 = 3*t)
    (tk : 2 ≤ t) : countWord m ≤ 34*t := by
  obtain ⟨pair0,a,b,l,r,af,bf,ab⟩ := h
  obtain ⟨s,c,g,ls,rc,len,cost⟩ := comb 0 b a bf af ab.symm
  have small := exchange pair0.flip g r l ls rc
  have first : M.minimal (join (join c m.reverse) v) := by
    rw [← regroup]
    exact (pair small).flip.minimal rc.palette.flip r.palette
  have many : 2 < countWord (join (join c m.reverse) v) := by
    rw [combined,combined]; omega
  have cap := (blank first (keep c endM) right many).1 t
  have rows : strip (join c m.reverse).length t = 6*t+3 := by
    simp only [strip,join,List.length_append,List.length_cons,List.length_reverse]
    omega
  rw [rows] at cap
  have lower := (optimum_spec 18 2 (6*t+3) (by decide) (by decide) (by omega)).2 _ cap
  have upper := Eighteen.ceiling (6*t+3) (by omega) (by omega)
  rw [TwoSmall.add,combined,countReverse] at lower
  omega

private theorem suffix {w : Word} {T : Sites} {y z : Nat}
    (K : Strip.Core.Critical w T) (Z : Standard T z) (gap : y+1 < z) (hi : z < w.length) :
    (w.drop (y+1)).reverse =
      join (w.drop (z+1)).reverse ((w.take z).drop (y+1)) := by
  have clear : w[z] = space := by
    funext i
    cases e : w[z] i with
    | none => rfl
    | some c => exact False.elim ((K.sub _ (Z.1 i)).2 ⟨c,_,List.getElem?_eq_getElem hi,e⟩)
  have eq : w.drop (y+1) = (w.take z).drop (y+1) ++ space :: w.drop (z+1) := by
    have part := congrArg (List.drop (y+1)) (List.take_append_drop z w)
    rw [List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]; omega),
      List.drop_eq_getElem_cons hi,clear] at part
    exact part.symm
  rw [eq,List.reverse_append,List.reverse_cons]
  simp [join]

/-- Two standard rows at distance 3t permit deleting six rows. We
retain the exterior counts even if the two pieces need independent
renaming to align their colours. -/
theorem shorten {w : Word} {T : Sites} {y z t : Nat} (h : M.minimal w)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    (Y : Standard T y) (Z : Standard T z) (gap : z = y + 3*t)
    (lo : 1 ≤ y) (hi : z+1 < w.length) (tk : 2 ≤ t) :
    ∃ w', M.minimal w' ∧ w'.length + 6 = w.length ∧ countWord w ≤ countWord w' + 68 := by
  let m := (w.take z).drop (y+1)
  let v := (w.drop (z+1)).reverse
  have shape : (w.drop (y+1)).reverse = join v m := suffix K Z (by omega) (by omega)
  have upper := lockedAt h many K lo (by omega) Y
  rw [shape] at upper
  have last : Inside v := by
    refine ⟨(w.drop (z+2)).reverse,w[z+1],?_,side K Z hi (.inr rfl)⟩
    unfold v
    rw [List.drop_eq_getElem_cons hi,List.reverse_cons]
  have endM : Inside m := by
    have prev : z-1 < w.length := by omega
    refine ⟨(w.take (z-1)).drop (y+1),w[z-1],?_,side K Z prev (.inl (by omega))⟩
    have eq := List.take_succ_eq_append_getElem prev
    rw [show z-1+1=z by omega] at eq
    unfold m
    rw [eq,List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]; omega)]
  have lenM : m.length+1 = 3*t := by
    rw [show m = (w.take z).drop (y+1) from rfl,List.length_drop,
      List.length_take_of_le (by omega)]
    omega
  have price := middleCost upper last endM lenM tk
  obtain ⟨g,a,b,l,r,af,bf,ab⟩ := upper
  obtain ⟨g',a',b',l',r',af',bf',ab'⟩ := lockedAt h many K (by omega) hi Z
  obtain ⟨w',ok,len,cost⟩ := extendEnds g l r af bf ab g' l' r' af' bf' ab' (t-2)
  refine ⟨w',ok,?_,?_⟩
  · rw [List.length_take_of_le (by omega),List.length_reverse,List.length_drop] at len
    omega
  · rw [divide K Y (by omega),← countReverse (w.drop (y+1)),shape,combined]
    unfold v
    omega

end Strip.CapRows
