import Strip.AnchorMove
import Strip.Pump

/-!
# A conditional two-colour reduction with fifteen tests

Reclose accepts either physical cap at a standard row. Pack is a cost
inequality on a board without a standard middle row. Neither assumption
is proved in this file. All count intervals are inclusive.
-/
namespace Strip.TwoSmall
open Grid Prune CornerGrid Upper Widths
set_option maxHeartbeats 2500000
variable {m h k p q : Nat}

def target (m : Nat) := 34*(m/3)+2+(if m%3=2 then 2 else 0)
def strip (h t : Nat) := h+3*t+2
def add (p t : Nat) := p+34*t+18

/-- Keep one end. Add t pairs of bridge rows, t additional full rows
and a final pinned row. -/
def CanClose (h p : Nat) := ∀ t, attained 18 2 (strip h t) (add p t)

def Standard (T : Sites) (y : Nat) : Prop :=
  (∀ i : Fin 18, (y,i) ∈ T) ∧
  ∀ i : Fin 18, 0 < i.val → i.val < 17 → (y-1,i) ∉ T ∧ (y+1,i) ∉ T

def middle (T : Sites) (m : Nat) :=
  ∃ y, 5 ≤ y ∧ y+6 ≤ m ∧ Standard T y

def Reclose : Prop :=
  ∀ (w : Board) (T : Sites), (rect 18 2).minimal w → 31 ≤ w.length → w.length%2=1 →
    2 < countWord w → Strip.Core.Critical w T →
    ∀ y, 5 ≤ y → y+6 ≤ w.length → Standard T y →
      CanClose y (countWord (w.take y)) ∧
      CanClose (w.length-y-1) (countWord (w.drop (y+1)))

/-- Disjointly counted windows. No numerical maximum is an input. -/
def Pack : Prop :=
  ∀ (w : Board) (T : Sites), (rect 18 2).minimal w → 31 ≤ w.length → w.length%2=1 →
    2 < countWord w → Strip.Core.Critical w T → ¬ middle T w.length →
    ∀ a b c : Nat, 10+5*a+7*b+9*c ≤ w.length →
      3*countWord w + 3*a+5*b+7*c ≤ 34*w.length+6

theorem divide {w : Board} {T : Sites} {y : Nat}
    (K : Strip.Core.Critical w T) (Y : Standard T y) (lt : y < w.length) :
    countWord w = countWord (w.take y) + countWord (w.drop (y+1)) := by
  have clear (i : Fin 18) : w[y] i = none := by
    cases e : w[y] i with
    | none => rfl
    | some c =>
      exact False.elim ((K.sub _ (Y.1 i)).2 ⟨c,_,List.getElem?_eq_getElem lt,e⟩)
  have zero : pinCount w[y] = 0 := by simp [pinCount,clear]
  have eq : w = w.take y ++ w[y] :: w.drop (y+1) := by
    rw [←List.drop_eq_getElem_cons lt,List.take_append_drop]
  calc
    countWord w = countWord (w.take y ++ w[y] :: w.drop (y+1)) := congrArg countWord eq
    _ = _ := by
      have cat (l r : Board) : countWord (l++r) = countWord l + countWord r :=
        Pump.weight_append _ _ _
      rw [cat]
      simp only [countWord,List.map_cons,List.sum_cons,zero,Nat.zero_add]

theorem shorter (_H : 5 ≤ h) (K : 5 ≤ k) (large : 31 ≤ h+1+k) :
    ∃ t, 25 ≤ strip h t ∧ strip h t < h+1+k ∧ strip h t%2=1 := by
  let a := if h%2=1 then 0 else 1
  refine ⟨a+2*((25-(h+3*a+2)+5)/6),?_⟩
  unfold strip a
  split <;> omega

def limit (h : Nat) := 34*((h+2)/3)+2+(if (h+2)%3=2 then 2 else 0)

theorem cancel (t : Nat) : add p t ≤ target (strip h t) ↔ p+18 ≤ limit h := by
  unfold add target strip limit
  repeat' first | omega | split

theorem combine (a : p+18 ≤ limit h) (b : q+18 ≤ limit k) :
    p+q ≤ target (h+1+k) := by
  unfold limit at a b
  unfold target
  repeat' first | omega | split at a | split at b | split

def extra (m : Nat) :=
  if m < 31 then 0 else
  7*((m-10)/9)+(if (m-10)%9 ≥ 7 then 5 else if (m-10)%9 ≥ 5 then 3 else 0)

def heights := [25,31,37,43,49,29,35,41,47,53,59,65,71,77,83]
def top (m : Nat) := (34*m+6-extra m)/3
def test (m : Nat) := BoardCheck.empty 18 2 m (target m + 1) (top m)
def all := heights.all test

theorem inventory : heights.Nodup ∧ heights.length=15 ∧
    (heights.map fun n => top n - target n).sum = 119 ∧
    heights.all (fun n => decide (25 ≤ n ∧ n%2=1 ∧ n < 84)) = true := by
  decide +kernel

theorem key (ge : 25 ≤ m) (odd : m%2=1) (high : target m < p)
    (paid : 3*p+extra m ≤ 34*m+6) : m ∈ heights := by
  simp only [heights,List.mem_cons,List.not_mem_nil,or_false]
  unfold target at high
  unfold extra at paid
  repeat' first | omega | split at high | split at paid
theorem bound (cap : Reclose) (pay : Pack) (verified : all = true) :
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
    have charged : 3*countWord w + extra m ≤ 34*m+6 := by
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
          unfold extra
          rw [if_neg (by omega)]
          split
          · have := weights 0 1 ((m-10)/9) (by omega)
            omega
          · split
            · have := weights 1 0 ((m-10)/9) (by omega)
              omega
            · have := weights 0 0 ((m-10)/9) (by omega)
              omega
      · have ub := Eighteen.ceiling m (by omega) odd
        rw [extra,if_pos (by omega)]
        omega
    have mem := key ge odd (p := countWord w) (by omega) charged
    have atHeight := List.all_eq_true.mp verified m mem
    rw [test,BoardCheck.empty_iff] at atHeight
    exact atHeight (countWord w) (by omega) (by unfold top; omega) ⟨w,len,real,rfl⟩

theorem second (cap : Reclose) (pay : Pack) (verified : all = true) :
    AnchorMove.Second := by
  intro m ge _ odd _
  apply (AnchorMove.two_iff m ge odd).mpr
  have hi := bound cap pay verified m ge odd
  unfold target at hi
  unfold score Bridge.bound18
  repeat' first | omega | split at hi | split

theorem necessary (ok : AnchorMove.Second) : all = true := by
  apply List.all_eq_true.mpr
  intro n mem
  have le := of_decide_eq_true (List.all_eq_true.mp inventory.2.2.2 n mem)
  have nd : n%3 ≠ 0 := by
    have clear : heights.all (fun t => decide (t%3 ≠ 0)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp clear n mem)
  have ceiling : 84 < Peak.limit 2 := by
    unfold Peak.limit Peak.limitAt
    rw [if_pos (by decide)]
    omega
  have good := (AnchorMove.two_iff n le.1 le.2.1).mp
    (ok n le.1 (by omega) le.2.1 nd)
  rw [test,BoardCheck.empty_iff]
  intro p low _ real
  have best := (optimum_spec 18 2 n (by decide) (by decide) (by omega)).2 _ real
  unfold target at low
  unfold score Bridge.bound18 at good
  repeat' first | omega | split at good | split at low

theorem iff15 (cap : Reclose) (pay : Pack) : all = true ↔ AnchorMove.Second :=
  ⟨second cap pay,necessary⟩

end Strip.TwoSmall
