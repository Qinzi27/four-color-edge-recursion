import Strip.TwentyFour
import Strip.ModSeventeen

/-!
# Moving the last test from 125 to 121 using costs modulo three

The endpoint bounds control both the last possible early violation
and the threshold for contraction. The tests are reference predicates
on the original grids. Their numerical values remain to be certified.
-/
namespace Strip.FinalAnchor
open Grid Widths Upper Concrete CornerGrid RowLedger ColourRun StandardRun AnchorCheck
  ShortRows ShortTransfer

set_option maxHeartbeats 2400000
variable {w : Board} {T P F : Sites} {m : Nat}

theorem shrink (h : (rect 18 3).minimal w) (tall : 121 < w.length)
    (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length+2 = w.length ∧
      countWord v + 24 = countWord w := by
  obtain ⟨T,P,F,y,D,L,_,_,B,W⟩ := ModSeventeen.seventeen h over tall
  obtain ⟨k,K⟩ := shorten W
  obtain ⟨u,t,eq,len,_⟩ := ShortWalk.shape B W
  have old : (rect 18 3).minimal (u ++ before D y ++ t) := eq ▸ h
  have sz := ShortWalk.sizes W K u t
  have new : (rect 18 3).minimal (u ++ after D y k ++ t) := by
    refine ShortOutside.minimal old (ShortWalk.transfer W K) (ShortWalk.budget B W K eq) ?_
    intro no p c pin lo hi
    have width : (after D y k).length = 13 := size _ _ _
    exact ShortRelease.internal B W K eq len no p c pin (by omega) (by omega)
  exact ⟨_,new,sz.1.trans (congrArg List.length eq.symm),
    sz.2.trans (congrArg countWord eq.symm)⟩

theorem stable (m : Nat) (ge : 121 ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 := by
  apply Nat.le_antisymm _ (Plateau.step m (by omega) odd)
  have lo := (bracket m (by omega) odd).1
  by_cases base : optimum 18 3 (m+2) + 10 ≤ 12*(m+2)
  · omega
  obtain ⟨v,len,h,val⟩ := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).1
  obtain ⟨u,g,e,a⟩ := shrink h (by omega) (by omega)
  have b := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _
    ⟨u,by omega,g,rfl⟩
  omega

def list24 := ((List.range 23).map (fun i => 23+2*i)) ++ [121]

def width (m : Nat) := if m = 121 then 6 else (158-2*m)/21

def test (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-10+width m)

def all := list24.all test

theorem inventory : list24.length = 24 ∧ list24.Nodup ∧
    (list24.map width).sum = 70 ∧
    list24.all (fun m => decide (1 ≤ width m ∧ width m ≤ 6)) = true := by
  decide +kernel

theorem height (m : Nat) :
    m ∈ list24 ↔ (23 ≤ m ∧ m ≤ 67 ∧ m%2=1) ∨ m=121 := by
  simp only [list24,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,rfl⟩|rfl) <;> omega
  · rintro (⟨lo,hi,odd⟩|e)
    · exact .inl ⟨(m-23)/2,by omega,by omega⟩
    · exact .inr e

theorem step (ge : 23 ≤ m) (early : m < 121) (odd : m%2=1)
    (now : all = true) (next : check (m+2) = true) : check m = true := by
  rw [check_iff _ ge]
  apply Nat.le_of_not_gt
  intro above
  obtain ⟨v,len,h,count⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  have n := TwentyFour.narrow h (by omega) (by omega) (by rwa [len])
  have cur := List.all_eq_true.mp now m ((height m).mpr (by omega))
  rw [test,BoardCheck.empty_iff] at cur
  refine cur (countWord v) (by omega) ?_ ⟨v,len,h,rfl⟩
  unfold width
  split <;> omega

theorem through (now : all = true) (ge : 23 ≤ m) (small : m ≤ 121)
    (odd : m%2=1) : check m = true := by
  suffices aux : ∀ d n, 121-n=d → 23 ≤ n → n ≤ 121 → n%2=1 → check n = true by
    exact aux _ _ rfl ge small odd
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n dist lo hi par
    by_cases eq : n = 121
    · subst n
      exact List.all_eq_true.mp now 121 ((height _).mpr (.inr rfl))
    · exact step lo (by omega) par now
        (ih (d-2) (by omega) (n+2) (by omega) (by omega) (by omega) (by omega))

theorem compact : all = true ↔
    ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 := by
  constructor
  · intro h
    suffices full : ∀ d m, m = 121+d → m%2=1 → optimum 18 3 m = 12*m-10 by
      intro m ge odd
      by_cases small : m ≤ 121
      · exact (exact_iff _ ge odd).mp (through h ge small odd)
      · exact full (m-121) _ (by omega) odd
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro m e odd
      by_cases small : m ≤ 121
      · exact (exact_iff _ (by omega) odd).mp (through h (by omega) small odd)
      · have last := ih (d-2) (by omega) (m-2) (by omega) (by omega)
        have a := stable (m-2) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega),last] at a
        omega
  · intro h
    apply List.all_eq_true.mpr
    intro n mem
    have z := (height _).mp mem
    have cap := h n (by omega) (by omega)
    rw [test,BoardCheck.empty_iff]
    intro p low _ real
    have b := (optimum_spec 18 3 n (by decide) (by decide) (by omega)).2 _ real
    omega

theorem iff38 : all = true ↔ tests 37 = true :=
  (compact).trans ShortConclusion.original.symm

theorem reduction : AnchorMove.Second ∧ all = true ↔ FiniteTail.Formulas := by
  rw [← ShortConclusion.reduction,ShortConclusion.compact,compact]

theorem periods (two : AnchorMove.Second) (three : all = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  ShortConclusion.periods two (fewer ((iff38).mp three)) B t lo odd pos even

end Strip.FinalAnchor
