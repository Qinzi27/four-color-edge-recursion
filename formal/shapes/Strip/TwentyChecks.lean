import Strip.LongStrip
import Strip.EndShapeTests

/-!
# Twenty counts for the whole three-colour formula

Treat the upper count separately. A violation of that bound cannot
disappear at the next odd height unless it is at most 31 rows high.
For the lower count the corresponding threshold is 47. Both use the
same late test at height 81. No board search result is assumed.
-/
namespace Strip.TwentyChecks
open Grid Prune Cells CornerGrid StandardRun Incidence RowLedger
  CapEndCost EndPatterns AnchorCheck ColourRun Concrete LastStrip
set_option maxHeartbeats 2800000
variable {m : Nat}

def high := ((List.range 5).map (fun i => 23+2*i)) ++ [81]
def low := ((List.range 12).map (fun i => 25+2*i)) ++ [81]
def single (d m : Nat) := BoardCheck.empty 18 3 m (12*m-d) (12*m-d)
def six := high.all (single 8)
def thirteen := low.all (single 9)
def nineteen := six && thirteen
def twenty := nineteen && single 9 23

theorem inventory : high.length = 6 ∧ low.length = 13 ∧
    high.Nodup ∧ (23 :: low).Nodup ∧ (23 :: low).length = 14 ∧
    (23 :: low).all (fun m => decide (m ∈ heights 37)) = true ∧
    high.all (fun m => decide (m ∈ 23 :: low)) = true ∧
    (high.length+low.length = 19) ∧ (high.length+low.length+1 = 20) := by
  decide +kernel

theorem high_iff : m ∈ high ↔ (23 ≤ m ∧ m ≤ 31 ∧ m%2=1) ∨ m=81 := by
  simp only [high,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,rfl⟩|rfl) <;> omega
  · rintro (⟨lo,hi,odd⟩|e)
    · exact .inl ⟨(m-23)/2,by omega,by omega⟩
    · exact .inr e

theorem low_iff : m ∈ low ↔ (25 ≤ m ∧ m ≤ 47 ∧ m%2=1) ∨ m=81 := by
  simp only [low,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,rfl⟩|rfl) <;> omega
  · rintro (⟨lo,hi,odd⟩|e)
    · exact .inl ⟨(m-25)/2,by omega,by omega⟩
    · exact .inr e

theorem one (d : Nat) : single d m = true ↔ ¬ attained 18 3 m (12*m-d) := by
  rw [single,BoardCheck.empty_iff]
  exact ⟨fun h => h _ (by omega) (by omega),fun h p l u =>
    (show 12*m-d = p by omega) ▸ h⟩

theorem highStep (ge : 23 ≤ m) (odd : m%2=1)
    (ok : six = true) (next : optimum 18 3 (m+2)+9 ≤ 12*(m+2)) :
    optimum 18 3 m + 9 ≤ 12*m := by
  apply Nat.le_of_not_gt
  intro above
  have bound := NoSeven.upper (j:=3) (by decide) ge
  obtain ⟨w,len,h,count⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have miss : Absent w T := by
    rintro ⟨y,lo,hi,run⟩
    obtain ⟨D,W⟩ := extract18 h L (by omega) run (by omega)
    have B := band18 h L (by omega) run (by omega)
    obtain ⟨u,t,p,q,A,eq,surr⟩ := TurnEdit.locate (w:=w) ⟨T,P,F,y,D,L,lo,hi,B,W⟩
    subst w
    have ins := TurnEdit.insert A h surr (by omega)
    obtain ⟨size,num⟩ := TurnEdit.sizes A u t
    have best := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).2 _
      ⟨_,by omega,ins,rfl⟩
    omega
  have id := RowLedger.identity L
  have endAt := endOnly L h (by omega) miss (by omega)
  have hit := List.all_eq_true.mp ok m (high_iff.mpr (by omega))
  exact (one 8).mp hit ⟨w,len,h,by omega⟩

private theorem propagate (base : Nat)
    (d : Nat) (at81 : optimum 18 3 81 + d ≤ 12*81)
    (step : ∀ n, base ≤ n → n%2=1 → optimum 18 3 (n+2)+d ≤ 12*(n+2) →
      optimum 18 3 n + d ≤ 12*n)
    (ge : base ≤ m) (odd : m%2=1) : optimum 18 3 m + d ≤ 12*m := by
  by_cases early : m ≤ 81
  · suffices go : ∀ k n, 81-n=k → base ≤ n → n ≤ 81 → n%2=1 →
        optimum 18 3 n + d ≤ 12*n by
      exact go _ _ rfl ge early odd
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n gap l u o
      by_cases same : n=81
      · exact same.symm ▸ at81
      exact step n l o (ih (k-2) (by omega) (n+2) (by omega) (by omega) (by omega) (by omega))
  · suffices go : ∀ n, 81 ≤ n → n%2=1 → optimum 18 3 n + d ≤ 12*n by
      exact go m (by omega) odd
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l o
      by_cases same : n=81
      · exact same.symm ▸ at81
      have old := ih (n-2) (by omega) (by omega) (by omega)
      have jump := LongStrip.stable (n-2) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at jump
      omega

private theorem down (ge : 23 ≤ m) (d : Nat)
    (bound : optimum 18 3 m + d ≤ 12*m) (ok : single d m = true) :
    optimum 18 3 m + d + 1 ≤ 12*m := by
  apply Nat.le_of_not_gt
  intro no
  have eq : optimum 18 3 m = 12*m-d := by omega
  apply (one _).mp ok
  rw [← eq]
  exact (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1

private theorem exclude (ge : 23 ≤ m) (d : Nat)
    (bound : optimum 18 3 m + d < 12*m) : single d m = true := by
  apply (one _).mpr
  intro hit
  have best := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _ hit
  omega

theorem six_iff : six = true ↔ ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m + 9 ≤ 12*m := by
  constructor
  · intro ok n ge odd
    apply propagate 23 9 _ (fun _ l o => highStep l o ok) ge odd
    exact down (by decide) 8 (NoSeven.upper (by decide) (by decide))
      (List.all_eq_true.mp ok 81 (high_iff.mpr (.inr rfl)))
  · intro bound
    apply List.all_eq_true.mpr
    intro n mem
    have e := high_iff.mp mem
    have a := bound n (by omega) (by omega)
    exact exclude (by omega) _ (by omega)

theorem shapes : six = true ↔ ∀ n ∈ high, ¬EndShapeTests.witness n := by
  rw [six,List.all_eq_true]
  exact forall_congr' fun n => forall_congr' fun mem =>
    (one 8).trans (not_congr (EndShapeTests.pattern (by have e := high_iff.mp mem; omega)))

theorem tail : nineteen = true ↔
    optimum 18 3 23 ≤ 267 ∧ ∀ m, 25 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 := by
  rw [nineteen,Bool.and_eq_true,six_iff,thirteen,List.all_eq_true]
  constructor
  · rintro ⟨hi,lo⟩
    refine ⟨by have z := hi 23 (by decide) (by decide); omega,?_⟩
    intro n ge odd
    have base := (bracket n (by omega) odd).1
    have anchor := down (m:=81) (by decide) 9 (hi 81 (by decide) (by decide))
      (lo _ (low_iff.mpr (.inr rfl)))
    suffices result : optimum 18 3 n + 10 ≤ 12*n by omega
    apply propagate 25 10 anchor _ ge odd
    intro r l o next
    by_cases early : r ≤ 47
    · exact down (by omega) 9 (hi r (by omega) o) (lo _ (low_iff.mpr (by omega)))
    have gain := LongStrip.step r (by omega) o
    omega
  · rintro ⟨first,all⟩
    constructor
    · intro n ge odd
      by_cases small : n = 23
      · subst n
        omega
      have e := all n (by omega) odd
      omega
    · intro n mem
      have e := low_iff.mp mem
      have f := all n (by omega) (by omega)
      exact exclude (by omega) _ (by omega)

theorem compact : twenty = true ↔
    ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 := by
  rw [twenty,Bool.and_eq_true,tail]
  constructor
  · rintro ⟨⟨first,all⟩,last⟩ n ge odd
    by_cases eq : n=23
    · subst n
      have a := down (m:=23) (by decide) 9 (by omega) last
      exact (exact_iff _ ge odd).mp ((check_iff _ ge).mpr a)
    exact all n (by omega) odd
  · intro h
    have a := h 23 (by decide) (by decide)
    exact ⟨⟨by omega,fun n l o => h n (by omega) o⟩,exclude (by decide) _ (by omega)⟩

theorem original : twenty = true ↔ tests 37 = true :=
  compact.trans (FortyThree.compact.symm.trans FortyThree.iff38)

theorem reduction : AnchorMove.Second ∧ twenty = true ↔ FiniteTail.Formulas := by
  rw [← FortyThree.reduction,FortyThree.compact,compact]

end Strip.TwentyChecks
