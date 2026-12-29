import Strip.PinCuts

/-!
# An interval without cuts inside a locked end

Close the end with one of the two shortest combs, choosing the parity
so the whole board has odd height. Its extra 3t+2 rows carry 34t+18
pins, hence the short segment estimate leaves a constant of
34(3t+2)+8−3(34t+18) = 22. The three rows of each tested cut all
belong to the unchanged piece.
-/
namespace Strip.ThinEnd
open Grid CapRows CornerGrid TwoSmall PinCuts

private theorem readCut {u : Word} {y : Nat} (hi : y+1 < u.length) :
    Cut u y ↔ 1 ≤ y ∧ u[y]'(by omega) = space ∧
      Coat (u[y-1]'(by omega)) ∧ Coat u[y+1] :=
  ⟨fun ⟨_,p⟩ => p,fun p => ⟨hi,p⟩⟩

theorem prefixCut {u s : Word} {i : Nat} (e : i+1 < u.length) :
    Cut (u ++ s) i ↔ Cut u i := by
  rw [readCut (by rw [List.length_append]; omega),readCut e,
      List.getElem_append_left (by omega : i < u.length),
      List.getElem_append_left (by omega : i-1 < u.length),
      List.getElem_append_left e]

theorem reverseCut {u : Word} {y : Nat} (lo : 1 ≤ y) (hi : y+1 < u.length) :
    Cut u.reverse y ↔ Cut u (u.length-y-1) := by
  have get (p q : Nat) (hp : p < u.reverse.length) (hq : q < u.length)
      (eq : p+q+1 = u.length) : u.reverse[p] = u[q] := by
    rw [List.getElem_reverse hp]
    have same : u.length-1-p = q := by omega
    subst q
    rfl
  let z := u.length-y-1
  have len : u.reverse.length = u.length := List.length_reverse
  have hz : z+1 < u.length := by unfold z; omega
  have positive : 1 ≤ z := by unfold z; omega
  change Cut u.reverse y ↔ Cut u z
  rw [readCut (by omega),readCut hz,
      get y z (by omega) (by omega) (by unfold z; omega),
      get (y-1) (z+1) (by omega) hz (by unfold z; omega),
      get (y+1) (z-1) (by omega) (by omega) (by unfold z; omega)]
  simp only [lo,positive,true_and,and_comm]

theorem thin {u v : Word} (lock : Locked u v) (a n : Nat)
    (lo : 2 ≤ a) (hi : a+n+1 ≤ u.length) (big : 5 ≤ u.length)
    (none : ∀ y, a ≤ y → y < a+n → ¬ Cut u y) :
    n + 3*countWord u ≤ 34*u.length + 22 := by
  obtain ⟨pair,c,d,l,r,cf,df,cd⟩ := lock
  let t := if u.length%2 = 1 then 0 else 1
  obtain ⟨s,z,combPair,i,j,len,cost⟩ := comb t c d cf df cd
  have real := exchange pair combPair l r i j
  have size : (join u z).length = u.length + 3*t + 2 := by
    simp only [join,List.length_append,List.length_cons,List.length_reverse,len]
    omega
  have pins : countWord (join u z) = countWord u + (34*t+18) := by
    rw [show join u z = (u ++ [space]) ++ z.reverse by simp [join],
        Wide.count_append,Wide.count_append,countReverse,cost,
        show countWord [space] = 0 by decide +kernel,Nat.add_zero]
  have odd : (join u z).length%2 = 1 := by
    rw [size]
    unfold t
    split <;> omega
  have many : 2 < countWord (join u z) := by omega
  obtain ⟨T,_,_,L⟩ := Incidence.layout real many
  have avoid (y : Nat) (le : a ≤ y) (lt : y < a+n) (std : Standard T y) : False := by
    have cut := (iffCut L.core (by omega) (by omega)).mp std
    exact none y le lt ((prefixCut (u := u) (by omega)).mp cut)
  have bound := PackRows.shortSegment (join u z) T real (by omega) odd many L.core
    lo (by omega : a+n+2 ≤ (join u z).length) avoid
  omega

end Strip.ThinEnd
