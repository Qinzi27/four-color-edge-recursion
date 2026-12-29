import Strip.HalfEnd
import Strip.ThinEnd

/-!
# Eliminating an underpaid end by descent

Stop at the first ordinary cut of the given residue. Any earlier
ordinary cut would have no greater deficit. In a long end the interval
left over after omitting the two possible exceptions already pays
enough. At equality h = c, a cut at four turns the interval into a
piece of length c−3 which can be duplicated.
-/
namespace Strip.HalfEnd
open Grid CornerGrid CapRows CapGap TwoSmall PinCuts ThinEnd
set_option maxHeartbeats 3200000

variable {m c h : Nat} {w : Word} {T : Sites}

private theorem far (F : Frame m c) (B : Better w m T)
    (Y : Standard T h) (hi : h+3 ≤ w.length) (large : c ≤ h)
    (remd : h%3=c%3) (first : ∀ y, 2 ≤ y → y < h → Standard T y → y%3 ≠ c%3)
    (edge : h=c → ¬ Standard T 4) : Paid m h (countWord (w.take h)) := by
  have size := F.size
  have high := F.high
  have len := B.length
  let a := if h=c then 2 else 5
  let n := c-3
  have lo : 2 ≤ a := by unfold a; split <;> omega
  have fit : a+n+1 ≤ h := by unfold a n; split <;> omega
  have left := lockedAt B.real B.many B.core (by omega) (by omega) Y
  have lng : (w.take h).length = h := List.length_take_of_le (by omega)
  have avoid (y : Nat) (l : a ≤ y) (r : y < a+n) (z : Cut (w.take h) y) : False := by
    have full : Cut w y := by
      have aux := (prefixCut (s:=w.drop h) (by omega : y+1 < (w.take h).length)).mpr z
      rwa [List.take_append_drop] at aux
    have Z := (iffCut B.core (by omega) (by omega)).mpr full
    have no := first y (by omega) (by omega) Z
    rcases exclude F B Z (by omega) (by omega) with e|e|e
    · subst y
      exact edge (by unfold a at l; split at l <;> omega) Z
    · unfold a n at r; split at r <;> omega
    · exact no e
  have bill := thin left a n lo (by omega) (by omega) avoid
  have tight := F.tight
  unfold n at bill
  unfold Paid
  omega

theorem prefixPaid (F : Frame m c) (B : Better w m T) (Y : Standard T h)
    (lo : 2 ≤ h) (hi : h+3 ≤ w.length) (remd : h%3=c%3) :
    Paid m h (countWord (w.take h)) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases short : h < c
    · exact doubleUp F (ends B.real B.many B.core (by omega) (by omega) Y).1 short remd
    by_cases earlier : ∃ y, 2 ≤ y ∧ y < h ∧ Standard T y ∧ y%3=c%3
    · obtain ⟨y,l,r,Z,res⟩ := earlier
      obtain ⟨p,A,s⟩ := smaller B Z Y l r hi
      have cap := CapGap.floor A
      have prev := ih y r Z l (by omega) res
      unfold Paid at *
      omega
    by_cases four : h=c ∧ Standard T 4
    · have := F.high
      have := F.size
      obtain ⟨p,A,s⟩ := smaller B four.2 Y (by decide) (by omega) hi
      have cap := CapGap.floor (ends B.real B.many B.core (by omega) (by omega) four.2).1
      have mid := doubleUp F A (by omega) (by omega)
      unfold Paid at *
      omega
    exact far F B Y hi (by omega) remd
      (fun y l r Z e => earlier ⟨y,l,r,Z,e⟩) (fun e Z => four ⟨e,Z⟩)

end Strip.HalfEnd
