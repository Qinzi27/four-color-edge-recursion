import Strip.CapDouble
import Strip.PackRows

/-!
# Ten remaining tests for the two-colour formula

A three-row end allows a smaller odd closure. Four rows are the only
exception from that length on. If both exceptional ends occur, trim
them together. Otherwise an interval of length m−8 avoids standard rows.
-/
namespace Strip.Ten
open Grid CornerGrid Widths TwoSmall Upper
set_option maxHeartbeats 3000000

def remaining := [25,29,31,35,37,41,47,53,59,65]
def debit (m : Nat) := if m < 31 then 0 else m-10
def ceiling (m : Nat) := (34*m+6-debit m)/3
def run (m : Nat) := BoardCheck.empty 18 2 m (target m+1) (ceiling m)
def tests := remaining.all run

theorem inventory : remaining.Nodup ∧ remaining.length = 10 ∧
    remaining.all (fun m => decide (m ∈ TwoSmall.heights)) = true ∧
    (remaining.map fun m => ceiling m - target m) = [11,20,4,12,2,10,8,6,4,2] ∧
    (remaining.map fun m => ceiling m - target m).sum = 79 := by
  decide +kernel

theorem key (m p : Nat) (ge : 25 ≤ m) (odd : m%2=1)
    (high : target m < p) (paid : 3*p + debit m ≤ 34*m+6) : m ∈ remaining := by
  simp only [remaining,List.mem_cons,List.not_mem_nil,or_false]
  unfold target at high
  unfold debit at paid
  repeat' first | omega | split at high | split at paid

private theorem close {h k : Nat} (ok : 3 ≤ k) (ne : k ≠ 4)
    (large : 31 ≤ h+1+k) (odd : (h+1+k)%2 = 1) :
    ∃ t, 25 ≤ strip h t ∧ strip h t < h+1+k ∧ strip h t%2=1 := by
  let a := if h%2=1 then 0 else 1
  refine ⟨a+2*((25-(h+3*a+2)+5)/6),?_⟩
  unfold strip a
  split <;> omega

private theorem charge {m : Nat} {w : Board} {T : Sites}
    (len : w.length = m) (real : (rect 18 2).minimal w)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    (large : 31 ≤ m) (odd : m%2=1) (above : target m < countWord w)
    (ih : ∀ i, i < m → 25 ≤ i → i%2 = 1 → optimum 18 2 i ≤ target i) :
    3*countWord w + debit m ≤ 34*m+6 := by
  have deny (y : Nat) (lo : 3 ≤ y) (hi : y+4 ≤ w.length)
      (front : y ≠ 4) (back : y ≠ w.length-5) (Y : Standard T y) : False := by
    obtain ⟨left,right⟩ := CapRows.standard real many K (by omega) (by omega) Y
    have need : ∀ h k p, 3 ≤ k → k ≠ 4 → h+1+k=m → CanClose h p → p+18 ≤ limit h := by
      intro h k p ok ne e make
      obtain ⟨t,l,u,o⟩ := close (h:=h) ok ne (by omega) (by omega)
      have small := ih _ (by exact Nat.lt_of_lt_of_eq u e) l o
      have ok := (optimum_spec 18 2 (strip h t) (by decide) (by decide)
        (by omega)).2 _ (make t)
      exact (cancel t).mp (Nat.le_trans ok small)
    have a := need _ (w.length-y-1) _ (by omega) (by omega) (by omega) left
    have b := need _ y _ lo front (by omega) right
    have total := combine a b
    rw [show y+1+(w.length-y-1) = m by omega,←divide K Y (by omega)] at total
    omega
  rw [debit,if_neg (by omega)]
  by_cases first : Standard T 4
  · by_cases last : Standard T (w.length-5)
    · obtain ⟨p,hit,le⟩ := CapDouble.trim real many K (by omega) first last
      rw [len] at hit
      have hi := (optimum_spec 18 2 (m-6) (by decide) (by decide) (by omega)).2 _ hit
      have low := ih (m-6) (by omega) (by omega) (by omega)
      have e : target (m-6) + 68 = target m := by
        unfold target
        repeat' first | omega | split
      omega
    have cost := PackRows.shortSegment w T real (by omega) (by omega) many K
      (a:=5) (n:=m-8) (by omega) (by omega) (by
        intro y l u Y
        by_cases e : y = w.length-5
        · exact last (e ▸ Y)
        exact deny y (by omega) (by omega) (by omega) e Y)
    omega
  have cost := PackRows.shortSegment w T real (by omega) (by omega) many K
    (a:=3) (n:=m-8) (by omega) (by omega) (by
      intro y l u Y
      by_cases e : y = 4
      · exact first (e ▸ Y)
      exact deny y (by omega) (by omega) e (by omega) Y)
  omega

theorem bound (verified : tests = true) :
    ∀ m, 25 ≤ m → m%2=1 → optimum 18 2 m ≤ target m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ge odd
    apply Nat.le_of_not_gt
    intro above
    obtain ⟨w,len,real,count⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
    have many : 2 < countWord w := by unfold target at above; omega
    obtain ⟨T,K⟩ := Strip.Core.extract real many
    have charged : 3*countWord w + debit m ≤ 34*m+6 := by
      by_cases large : 31 ≤ m
      · exact charge len real many K large odd (by omega) ih
      · have ub := Eighteen.ceiling m (by omega) odd
        rw [debit,if_pos (by omega)]
        omega
    have mem := Ten.key m (countWord w) ge odd (by omega) charged
    have atHeight := List.all_eq_true.mp verified m mem
    rw [run,BoardCheck.empty_iff] at atHeight
    exact atHeight (countWord w) (by omega) (by unfold ceiling; omega) ⟨w,len,real,rfl⟩

theorem second (verified : tests = true) :
    AnchorMove.Second := by
  intro m ge _ odd _
  apply (AnchorMove.two_iff m ge odd).mpr
  have hi := bound verified m ge odd
  unfold target at hi
  unfold score Bridge.bound18
  repeat' first | omega | split at hi | split

theorem necessary (ok : AnchorMove.Second) : tests = true := by
  apply List.all_eq_true.mpr
  intro m mem
  have prior := List.all_eq_true.mp (TwoSmall.necessary ok) m
    (of_decide_eq_true (List.all_eq_true.mp inventory.2.2.1 m mem))
  have bound : ceiling m ≤ TwoSmall.top m := by
    simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [test,BoardCheck.empty_iff] at prior
  rw [run,BoardCheck.empty_iff]
  exact fun p l u => prior p l (by omega)

theorem exact : tests = true ↔ AnchorMove.Second :=
  ⟨second,necessary⟩

end Strip.Ten
