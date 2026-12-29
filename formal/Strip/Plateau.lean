import Strip.AnchorMove
import Strip.TurnEdit
import Strip.DenseCut

/-!
# A single late test for width eighteen with three pin colours

The insertion proof makes the excess nondecreasing along the odd heights
from 77 on. At the first maximum, equal dense cuts of the same parity
would give a shorter maximum. Protecting the first 76 rows makes both
output boards eligible. This route requires no deletion lemma at height
129 and gives a different, much larger, final test.
-/

namespace Strip.Plateau
open Grid Widths Upper Concrete AnchorCheck
set_option maxHeartbeats 2400000

noncomputable def excess (m : Nat) := optimum 18 3 m + 10 - 12*m

theorem range (m : Nat) (ge : 23 ≤ m) (odd : m%2=1) :
    optimum 18 3 m + 10 = 12*m + excess m ∧ excess m ≤ 6 := by
  have a := bracket m ge odd
  unfold excess
  omega

theorem step (m : Nat) (ge : 77 ≤ m) (odd : m%2=1) :
    optimum 18 3 m + 24 ≤ optimum 18 3 (m+2) := by
  have low := (bracket (m+2) (by omega) (by omega)).1
  by_cases ok : optimum 18 3 m + 10 ≤ 12*m
  · omega
  obtain ⟨w,len,h,val⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  obtain ⟨v,new,size,count⟩ := TurnEdit.grow h (by omega) (by omega)
  have best := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).2 _
    ⟨v,by omega,new,rfl⟩
  omega

theorem monotone {m n : Nat} (ge : 77 ≤ m) (odd : m%2=1) (le : m ≤ n)
    (on' : n%2=1) : excess m ≤ excess n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases eq : m=n
    · exact eq ▸ Nat.le_refl _
    have prev := ih (n-2) (by omega) (by omega) (by omega)
    have h := step (n-2) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    unfold excess at *
    omega

/-- The last odd height below 7*(2*codes+76)+11. -/
def anchor := 14*Peak.codes+541

theorem properties : 127 < anchor ∧ anchor%2 = 1 := by
  unfold anchor
  omega
theorem maximum : ∃ m, 77 ≤ m ∧ m ≤ anchor ∧ m%2=1 ∧
    ∀ n, 77 ≤ n → n%2=1 → excess n ≤ excess m := by
  let P := fun d : Nat => ∃ n, 77 ≤ n ∧ n%2=1 ∧ excess n = d
  have init : ∃ d, P d := ⟨_,77,by decide,by decide,rfl⟩
  have cap : ∀ d, P d → d ≤ 6 := by
    rintro d ⟨n,g,o,rfl⟩
    exact (range _ (by omega) o).2
  obtain ⟨d,⟨m,ge,odd,eq⟩,best⟩ := top_exists P 6 init cap
  have maxE (n : Nat) (g : 77 ≤ n) (o : n%2=1) : excess n ≤ d :=
    best _ ⟨n,g,o,rfl⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m ≤ anchor
    · exact ⟨m,ge,small,odd,by rw [eq]; exact maxE⟩
    obtain ⟨w,len,h,val⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
    obtain ⟨xs,size,all⟩ := Peak.codeCount 3
    have main := (range m (by omega) odd).1
    have many : 11*w.length + 7*(2*xs.length+76) < countWord w := by
      unfold anchor at small
      omega
    obtain ⟨u,v,hu,hv,start,lt,ou,ov,add,bal⟩ :=
      DenseCut.splitAfter 76 2 (by decide) h xs all many
    have gu : 77 ≤ u.length := start
    have gv : 77 ≤ v.length := by omega
    have a := (optimum_spec 18 3 u.length (by decide) (by decide) (by omega)).2 _ ⟨u,rfl,hu,rfl⟩
    have b := (optimum_spec 18 3 v.length (by decide) (by decide) (by omega)).2 _ ⟨v,rfl,hv,rfl⟩
    have eu := (range u.length (by omega) (by omega)).1
    have ev := (range v.length (by omega) (by omega)).1
    have cu := maxE u.length gu (by omega)
    have cv := maxE v.length gv (by omega)
    exact ih u.length (by omega) gu (by omega) (by omega)

theorem constant {m : Nat} (ge : anchor ≤ m) (odd : m%2=1) : excess m = excess anchor := by
  obtain ⟨a,b⟩ := properties
  obtain ⟨k,g,l,o,best⟩ := maximum
  exact Nat.le_antisymm (Nat.le_trans (best m (by omega) odd) (monotone g o l b))
    (monotone (by omega) b ge odd)

theorem tail {m : Nat} (ge : anchor ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 := by
  have hi := properties.1
  have a := (range m (by omega) odd).1
  have b := (range (m+2) (by omega) (by omega)).1
  rw [constant ge odd] at a
  rw [constant (by omega) (by omega)] at b
  omega

theorem zero (m : Nat) (ge : 23 ≤ m) : check m = true ↔ excess m = 0 := by
  rw [check_iff m ge]
  unfold excess
  omega

theorem down {n m : Nat} (ge : 77 ≤ m) (odd : m%2=1) (le : m ≤ n)
    (on' : n%2=1) (hit : check n = true) : check m = true := by
  have a := monotone ge odd le on'
  rw [zero n (by omega)] at hit
  rw [zero m (by omega)]
  omega

/-- The reduction from 38 to 28 local checks needs no deletion lemma. -/
theorem through127 : tests 27 = true ↔
    ∀ m, 23 ≤ m → m ≤ 127 → m%2=1 → check m = true := by
  rw [tests,List.all_eq_true]
  constructor
  · intro h m ge le odd
    by_cases early : m < 77
    · exact h m ((height 27 m).mpr (by omega))
    · exact down (by omega) odd le (by decide) (h 127 ((height 27 127).mpr (.inr rfl)))
  · intro h m hm
    have a := (height 27 m).mp hm
    exact h m (by omega) (by omega) (by omega)

theorem local_iff : tests 37 = true ↔ tests 27 = true := by
  refine ⟨fewer,fun h => ?_⟩
  rw [tests,List.all_eq_true]
  intro m hm
  have a := (height 37 m).mp hm
  exact through127.mp h m (by omega) (by omega) (by omega)

/-- Distinct list of 28 checks. The late test is now at anchor, not 127. -/
def lateTest := (((List.range 27).map (fun i => 23+2*i)) ++ [anchor]).all check

theorem global_iff : lateTest = true ↔
    ∀ m, 23 ≤ m → m%2 = 1 → optimum 18 3 m = 12*m-10 := by
  have h := properties
  rw [lateTest,List.all_eq_true]
  simp only [List.mem_append,List.mem_singleton,List.mem_map,List.mem_range]
  constructor
  · intro all m ge odd
    apply (exact_iff m ge odd).mp
    by_cases early : m < 77
    · exact all m (.inl ⟨(m-23)/2,by omega,by omega⟩)
    have last := all anchor (.inr rfl)
    by_cases le : m ≤ anchor
    · exact down (by omega) odd le h.2 last
    rw [zero m ge,constant (by omega) odd]
    exact (zero anchor (by omega)).mp last
  · intro all m mem
    rcases mem with ⟨i,lo,e⟩|e <;>
      exact (exact_iff m (by omega) (by omega)).mpr (all m (by omega) (by omega))

/-- Retain the original list and one explicit final Boolean check. -/
theorem original : lateTest = true ↔ tests 37 = true ∧ check anchor = true := by
  have h := properties
  constructor
  · intro l
    have a := global_iff.mp l
    exact ⟨(tests_iff _).mpr (fun m hm => by
      have b := (height 37 m).mp hm
      exact a m (by omega) (by omega)),
      (exact_iff _ (by omega) h.2).mpr (a anchor (by omega) h.2)⟩
  · rintro ⟨l,a⟩
    rw [lateTest,List.all_eq_true]
    intro m hm
    simp only [List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at hm
    rcases hm with ⟨i,u,e⟩|e
    · exact through127.mp (fewer l) m (by omega) (by omega) (by omega)
    · exact congrArg check e |>.trans a

/-- Two independent Boolean tests, both still to be evaluated. -/
theorem reduction : AnchorMove.Second ∧ lateTest = true ↔ FiniteTail.Formulas := by
  constructor
  · rintro ⟨s,h⟩
    apply FiniteTail.finite_iff.mp
    refine ⟨fun m ge hi odd sub => (AnchorMove.two_iff m ge odd).mp (s m ge hi odd sub),?_⟩
    intro m ge _ odd
    have a := global_iff.mp h m ge odd
    unfold score
    omega
  · intro f
    have t := FiniteTail.finite_iff.mpr f
    exact ⟨fun m ge hi odd sub => (AnchorMove.two_iff m ge odd).mpr (t.1 m ge hi odd sub),
      global_iff.mpr f.2⟩

theorem periods (s : AnchorMove.Second) (h : lateTest = true) (B t : Nat)
    (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  FiniteTail.periods (FiniteTail.finite_iff.mpr (reduction.mp ⟨s,h⟩)) B t lo odd pos even

/-- The remaining deletion only has to reach *some* smaller odd height
in the single bounded interval. It need not remove exactly two rows. -/
def Smaller : Prop :=
  ∀ w : CornerGrid.Board, (rect 18 3).minimal w → 127 < w.length →
    w.length ≤ anchor → w.length%2=1 → 12*w.length < countWord w+10 →
    AnchorMove.Ready w 17 →
    ∃ n, 23 ≤ n ∧ n < w.length ∧ n%2=1 ∧ ∃ p, attained 18 3 n p ∧ 12*n < p+10

theorem contract (cut : Smaller) (h : tests 27 = true) : lateTest = true := by
  have full : ∀ m, 23 ≤ m → m ≤ anchor → m%2=1 → check m = true := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ge hi odd
      by_cases short : m ≤ 127
      · exact through127.mp h m ge short odd
      rw [check_iff m ge]
      apply Nat.le_of_not_gt
      intro over
      obtain ⟨w,len,real,val⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
      have inside := AnchorMove.ready (CleanBand.seventeen real (by omega) (by omega)) (by decide)
      obtain ⟨n,lo,lt,o,p,hit,heavy⟩ := cut w real (by omega) (by omega) (by omega) (by omega) inside
      have bound := (check_iff n lo).mp (ih n (by omega) lo (by omega) o)
      have le := (optimum_spec 18 3 n (by decide) (by decide) (by omega)).2 p hit
      omega
  have b := properties
  exact original.mpr ⟨local_iff.mpr h,full anchor (by omega) (by omega) b.2⟩

end Strip.Plateau
