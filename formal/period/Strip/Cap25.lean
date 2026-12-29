import Strip.CapDouble
import Strip.PackRows

/-!
# Bounding the high counts at height 25 from height 29

For an end with h rows and p pins put d = 34h + 20 - 3p.
At a standard row the two such quantities add to 34m + 6 - 3P,
where P counts all pins on the board. A one-row cap costs zero in
this convention, a two-row cap with 18 pins costs 34, and every
three-row comb insertion preserves the deficit. Height 29 imposes
a total deficit of at least 62. Thus any end of length 2 modulo 3
at height 25 already contributes at least 28. In the absence of a
standard cut the interval estimate gives a deficit of at least 19.
-/
namespace Strip.Cap25
open Grid CapRows TwoSmall CornerGrid
set_option maxHeartbeats 2000000

open ThreeRows Blocks.comb18r1 in
private theorem two :
    ∃ u v, Locked u v ∧ v.length = 2 ∧ countWord v = 18 := by
  let u : Word := a ++ d
  let v : Word := [pins 0,pins 7148570837096025]
  have eq : join u v = a ++ Return.copies d (0+1) ++ z := by
    simp [join,u,v,z,Return.copies]
    rw [show space = (pins 0 : Pins 18) by funext i; decide +revert +kernel]
  have full : M.minimal (join u v) := by
    rw [eq]; exact Wide.all_minimal Combs.comb18r1.certificate 0
  have sideU : Inside u := by
    refine ⟨[pins 3145371168322251,pins 0,pins 393171396040281],pins 893571354637003,rfl,?_⟩
    decide +kernel
  have sideV : Inside v := ⟨[pins 0],pins 7148570837096025,rfl,by decide +kernel⟩
  have many : 2 < countWord (join u v) := by rw [eq]; decide +kernel
  refine ⟨u,v,locked full sideU sideV many,rfl,?_⟩
  unfold v; decide +kernel

private theorem price {u v : Word} (lock : Locked u v)
    (test29 : optimum 18 2 29 ≤ target 29) (fit : u.length ≤ 23) :
    (u.length % 3 = 1 → 3 * countWord u ≤ 34*u.length + 20) ∧
    (u.length % 3 = 0 → 3 * countWord u + 42 ≤ 34*u.length) ∧
    (u.length % 3 = 2 → 3 * countWord u + 8 ≤ 34*u.length) := by
  obtain ⟨pair0,a,b,l,r,af,bf,ne⟩ := lock
  have attach (t : Nat) :
      attained 18 2 (u.length+1+(3*t+1)) (countWord u + (34*t+18)) := by
    obtain ⟨s,c,g,ls,rc,len,cost⟩ := comb t a b af bf ne
    refine ⟨join u c,?_,exchange pair0 g l r ls rc,?_⟩
    · simp [join,len]; omega
    · rw [show join u c = (u ++ [space]) ++ c.reverse by simp [join],
        Wide.count_append,Wide.count_append,countReverse,cost,
        show countWord [space] = 0 by decide +kernel,Nat.add_zero]
  have ub := (optimum_spec 18 2 29 (by decide) (by decide) (by decide)).2
  change optimum 18 2 29 ≤ 310 at test29
  refine ⟨?_,?_,?_⟩
  · intro h
    have hit := attach ((25-u.length)/3)
    rw [show u.length+1+(3*((25-u.length)/3)+1)=27 by omega] at hit
    have q := (optimum_spec 18 2 27 (by decide) (by decide) (by decide)).2 _ hit
    have z := Eighteen.ceiling 27 (by decide) (by decide)
    omega
  · intro h
    have hit := attach ((27-u.length)/3)
    rw [show u.length+1+(3*((27-u.length)/3)+1)=29 by omega] at hit
    have q := ub _ hit
    omega
  · intro h
    obtain ⟨s,t,⟨g,c,e,ls,rt,cf,ef,diff⟩,len,cost⟩ := two
    obtain ⟨w,real,size,pins⟩ :=
      extendEnds pair0 l r af bf ne g ls rt cf ef diff ((26-u.length)/3)
    have q := ub (countWord w) ⟨w,by omega,real,rfl⟩
    omega

theorem bound (test29 : optimum 18 2 29 ≤ target 29)
    (w : Board) (T : Sites) (h : (rect 18 2).minimal w)
    (len : w.length = 25) (many : 2 < countWord w) (K : Strip.Core.Critical w T) :
    countWord w ≤ 279 := by
  by_cases cut : ∃ y, 2 ≤ y ∧ y+3 ≤ w.length ∧ Standard T y
  · obtain ⟨y,lo,hi,Y⟩ := cut
    obtain ⟨p,a,b,l,r,af,bf,ne⟩ := lockedAt h many K (by omega) (by omega) Y
    have A := price ⟨p,a,b,l,r,af,bf,ne⟩ test29 (by rw [List.length_take_of_le (by omega)]; omega)
    have B := price ⟨p.flip,b,a,r,l,bf,af,ne.symm⟩ test29 (by simp only [List.length_reverse,List.length_drop]; omega)
    rw [List.length_take_of_le (by omega)] at A
    rw [List.length_reverse,List.length_drop,countReverse] at B
    rw [divide K Y (by omega)]
    omega
  have bill := PackRows.shortSegment w T h (by omega) (by omega) many K
    (a:=2) (n:=21) (by decide) (by omega) (fun y lo hi hy => cut ⟨y,lo,by omega,hy⟩)
  omega

end Strip.Cap25
