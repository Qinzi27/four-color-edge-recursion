import Strip.CapGap
import Strip.PinCuts

/-!
# Half the required budget at each regular separator

Write m+5 = 2c. A short piece can be used twice at height m.
The comparison with the actual optimum matters even if the proposed
closed formula for that optimum is false.
-/
namespace Strip.HalfEnd
open Grid CornerGrid CapRows CapGap TwoSmall PinCuts
set_option maxHeartbeats 3000000

structure Frame (m c : Nat) : Prop where
  high : 37 ≤ m
  odd : m%2 = 1
  size : m+5 = 2*c
  residue : c%3 ≠ 1
  tight : 34*m+6 ≤ 3*optimum 18 2 m + (m-3)

def Paid (m h p : Nat) : Prop :=
  6*p + 34*m + 6 ≤ 68*h + 42 + 3*optimum 18 2 m

variable {m c h p : Nat} {w : Word} {T : Sites}

theorem doubleUp (F : Frame m c) (A : Piece h p) (short : h < c)
    (residue : h%3=c%3) : Paid m h p := by
  have size := F.size
  have high := F.high
  have hit := splice A A ((m-(h+1+h))/3)
  rw [show h+1+h+3*((m-(h+1+h))/3)=m by omega] at hit
  have opt := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).2 _ hit
  unfold Paid
  omega

structure Better (w : Word) (m : Nat) (T : Sites) : Prop where
  length : w.length=m+6
  real : M.minimal w
  many : 2 < countWord w
  core : Strip.Core.Critical w T
  large : optimum 18 2 m + 68 < countWord w

theorem exclude (F : Frame m c) (B : Better w m T) {y : Nat}
    (Y : Standard T y) (lo : 2 ≤ y) (hi : y+3 ≤ w.length) :
    y=4 ∨ y=w.length-5 ∨ y%3=c%3 := by
  obtain ⟨left,right⟩ := ends B.real B.many B.core (by omega) (by omega) Y
  have a := CapGap.floor left
  have b := CapGap.floor right
  have split := divide B.core Y (by omega)
  have len := B.length
  have large := B.large
  have high := F.high
  have size := F.size
  have res := F.residue
  have cut (k q : Nat) (P : Piece k q) (fit : k+2 ≤ m) (r : (k+2)%3=m%3) :
      q+18+34*((m-k-2)/3) ≤ optimum 18 2 m := by
    have hit := splice P single ((m-k-2)/3)
    rw [show k+1+1+3*((m-k-2)/3)=m by omega] at hit
    exact (optimum_spec 18 2 m (by decide) (by decide) (by omega)).2 _ hit
  have l := cut _ _ left
  have r := cut _ _ right
  by_cases first : 7 ≤ y ∧ y%3=1
  · have := r (by omega) (by omega)
    omega
  by_cases last : 7 ≤ w.length-y-1 ∧ (w.length-y-1)%3=1
  · have := l (by omega) (by omega)
    omega
  omega

theorem smaller (B : Better w m T) {y z : Nat} (Y : Standard T y) (Z : Standard T z)
    (lo : 2 ≤ y) (lt : y < z) (hi : z+3 ≤ w.length) :
    ∃ p, Piece (z-y+1) p ∧ countWord (w.take z) + 18 = countWord (w.take y) + p := by
  have gap : y+1 < z := by
    have a := (iffCut B.core (by omega) (by omega)).mp Y
    have b := (iffCut B.core (by omega) (by omega)).mp Z
    by_cases eq : z = y+1
    · subst z; exact (separate a b).elim
    omega
  exact factor B.real B.many B.core Y Z (by omega) gap (by omega)

end Strip.HalfEnd
