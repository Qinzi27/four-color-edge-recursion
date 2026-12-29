import Strip.TwoSmall

/-!
# Optimal use of the five-, seven- and nine-row inequalities

A remainder of three or four leaves room for replacing one nine by
a seven and a five. This improves the bill by one. The local conditions
are unchanged. The sharpened tests below still require evaluation.
-/
namespace Strip.PackOptimal
open Grid CornerGrid Widths TwoSmall Upper

set_option maxHeartbeats 2800000

def best (n : Nat) :=
  7*(n/9)+(if n%9 ≥ 7 then 5 else if n%9 ≥ 5 then 3 else if n%9 ≥ 3 then 1 else 0)

theorem optimal (n a b c : Nat) (fit : 5*a+7*b+9*c ≤ n) :
    3*a+5*b+7*c ≤ best n := by
  by_cases small : a+b+c ≤ n/9
  · unfold best
    omega
  by_cases many : n/9+2 ≤ a+b+c
  · unfold best
    repeat' first | omega | split
  have eq : a+b+c = n/9+1 := by omega
  have both : 3*a+5*b+7*c = 7*(a+b+c)-4*a-2*b := by omega
  unfold best
  repeat' first | omega | split

theorem realize (n : Nat) (ge : 9 ≤ n) :
    ∃ a b c : Nat, 5*a+7*b+9*c ≤ n ∧ 3*a+5*b+7*c = best n := by
  unfold best
  split
  · exact ⟨0,1,n/9,by omega,by omega⟩
  split
  · exact ⟨1,0,n/9,by omega,by omega⟩
  split
  · exact ⟨1,1,n/9-1,by omega,by omega⟩
  · exact ⟨0,0,n/9,by omega,by omega⟩

def debit (n : Nat) := if n < 31 then 0 else best (n-10)
def ceiling (n : Nat) := (34*n+6-debit n)/3
def run (n : Nat) := BoardCheck.empty 18 2 n (target n+1) (ceiling n)
def tests := heights.all run

theorem inventory :
    (heights.map fun n => ceiling n - target n).sum = 117 ∧
    heights.filter (fun n => decide (ceiling n < top n)) = [49,59] := by
  decide +kernel

theorem improved (n : Nat) : extra n ≤ debit n := by
  unfold extra debit best
  repeat' first | omega | split

theorem bound (cap : Reclose) (pay : Pack) (verified : tests = true) :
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
      · by_cases mid : middle T w.length
        · obtain ⟨y,lo,hi,Y⟩ := mid
          obtain ⟨left,right⟩ := cap w T real (by omega) (by omega) many K y lo hi Y
          have need : ∀ h k p, 5 ≤ h → 5 ≤ k → h+1+k=m → CanClose h p →
              p+18 ≤ limit h := by
            intro h k p H J e make
            obtain ⟨t,l,u,o⟩ := shorter H J (by omega)
            have small := ih _ (by exact Nat.lt_of_lt_of_eq u e) l o
            have ok := (optimum_spec 18 2 (strip h t) (by decide) (by decide)
              (by omega)).2 _ (make t)
            exact (cancel t).mp (Nat.le_trans ok small)
          have a := need _ (w.length-y-1) _ lo (by omega) (by omega) left
          have b := need _ y _ (by omega) lo (by omega) right
          have total := combine a b
          rw [show y+1+(w.length-y-1) = m by omega,←divide K Y (by omega)] at total
          omega
        · have weights := pay w T real (by omega) (by omega) many K mid
          rw [len] at weights
          obtain ⟨a,b,c,h,e⟩ := realize (m-10) (by omega)
          have d := weights a b c (by omega)
          rw [debit,if_neg (by omega)]
          omega
      · have ub := Eighteen.ceiling m (by omega) odd
        rw [debit,if_pos (by omega)]
        omega
    have old := improved m
    have mem := key ge odd (p := countWord w) (by omega) (by omega)
    have atHeight := List.all_eq_true.mp verified m mem
    rw [run,BoardCheck.empty_iff] at atHeight
    exact atHeight (countWord w) (by omega) (by unfold ceiling; omega) ⟨w,len,real,rfl⟩

theorem second (cap : Reclose) (pay : Pack) (verified : tests = true) :
    AnchorMove.Second := by
  intro m ge _ odd _
  apply (AnchorMove.two_iff m ge odd).mpr
  have hi := bound cap pay verified m ge odd
  unfold target at hi
  unfold score Bridge.bound18
  repeat' first | omega | split at hi | split

theorem necessary (ok : AnchorMove.Second) : tests = true := by
  have orig := TwoSmall.necessary ok
  apply List.all_eq_true.mpr
  intro n mem
  have h := List.all_eq_true.mp orig n mem
  rw [test,BoardCheck.empty_iff] at h
  rw [run,BoardCheck.empty_iff]
  have e := improved n
  unfold ceiling top at *
  exact fun p l u => h p l (by omega)

theorem iff15 (cap : Reclose) (pay : Pack) : tests = true ↔ AnchorMove.Second :=
  ⟨second cap pay,necessary⟩

end Strip.PackOptimal
