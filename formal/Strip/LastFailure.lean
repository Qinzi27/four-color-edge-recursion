import Strip.Plateau

/-!
# Narrower tests at the last possible early failure

Test height 127 first. If an earlier odd height violates the formula
but the next one does not, its board cannot contain an internal run of
eight free-of-charge rows. Use the actual excess in the potential bound.
-/
namespace Strip.LastFailure

open Grid Widths Upper Concrete CornerGrid BandBudget RowLedger ColourRun StandardRun
  AnchorCheck

set_option maxHeartbeats 2400000
variable {w : Board} {T P F : Sites} {m : Nat}

theorem noRun (h : (rect 18 3).minimal w) (big : 23 ≤ w.length)
    (over : 12*w.length < countWord w+10) (next : check (w.length+2) = true)
    (lay : Incidence.Layout w T P F) :
    ¬ ∃ y, 0 < y ∧ y+8 < w.length ∧ Run w T y 8 := by
  rintro ⟨y,lo,hi,run⟩
  obtain ⟨D,W⟩ := extract18 h lay (by omega) run (by omega)
  have B := band18 h lay (by omega) run (by omega)
  obtain ⟨u,t,p,q,A,eq,surr⟩ := TurnEdit.locate (w := w) ⟨T,P,F,y,D,lay,lo,hi,B,W⟩
  subst w
  have ins := TurnEdit.insert A h surr (by omega)
  obtain ⟨len,cnt⟩ := TurnEdit.sizes A u t
  have up := (check_iff _ (by omega)).mp next
  have bound := (optimum_spec 18 3 ((u++p::t).length+2) (by decide)
    (by decide) (by omega)).2 _ ⟨_,len,ins,rfl⟩
  omega

theorem narrow (h : (rect 18 3).minimal w) (big : 23 ≤ w.length)
    (over : 12*w.length < countWord w+10) (next : check (w.length+2) = true) :
    2*w.length + 21*(countWord w+10-12*w.length) ≤ 172 := by
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have absent := noRun h big over next L
  obtain ⟨a,i,p⟩ := EndBudget.choose L (by omega) (by omega) false
  obtain ⟨b,j,q⟩ := EndBudget.choose L (by omega) (by omega) true
  change 6 + a/8 ≤ tally (row w T) 0 a at p
  change 6 + b/8 ≤ tally (row w T) (w.length-b) b at q
  have fit : a+b ≤ w.length := by omega
  have bound := WordBound.lengthBound WordBound.ok8 (p := 14) (by decide) (by decide)
    (FeeGrid.safe L (by omega)) (by omega) (by omega) fit (by
      rintro ⟨y,lo,hi,ok⟩
      refine absent ⟨y,by omega,by omega,by omega,?_⟩
      intro r low high
      have z := ok (r-y) (by omega)
      rwa [Nat.add_sub_of_le low] at z)
  change 2*(w.length-a-b) ≤ 7*tally (row w T) a (w.length-a-b) + 14 at bound
  have eq : total w T = tally (row w T) 0 w.length := by simp [tally,total]
  rw [show tally (row w T) 0 w.length =
        tally (row w T) 0 (a+(w.length-a-b)+b) from congrArg _ (by omega),
      EndBudget.add,EndBudget.add,show 0+(a+(w.length-a-b)) = w.length-b by omega,
      Nat.zero_add] at eq
  have id := RowLedger.identity L
  omega

def width (m : Nat) := if m = 127 then 6 else (172-2*m)/21

def test (m : Nat) := BoardCheck.empty 18 3 m (12*m-9) (12*m-10+width m)

def all := (heights 27).all test

theorem inventory :
    ((heights 27).map width).sum = 89 ∧
    (heights 27).all (fun m => decide (1 ≤ width m ∧ width m ≤ 6)) = true := by
  decide +kernel

theorem short (ge : 23 ≤ m) (early : m ≤ 75)
    (now : test m = true) (next : check (m+2) = true) : check m = true := by
  rw [check_iff _ ge]
  rw [test,BoardCheck.empty_iff] at now
  apply Nat.le_of_not_gt
  intro above
  have best := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  obtain ⟨v,len,h,count⟩ := best
  have n := narrow h (by omega) (by omega) (by rwa [len])
  refine now (countWord v) (by omega) ?_ ⟨v,len,h,rfl⟩
  unfold width
  split <;> omega

theorem iff28 : all = true ↔ tests 27 = true := by
  unfold all tests
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro h
    have last : check 127 = true := by
      have endTest := h 127 ((height _ _).mpr (.inr rfl))
      exact endTest
    suffices aux : ∀ d n, 127-n=d → 23 ≤ n → n ≤ 127 → n%2=1 → check n = true by
      intro m mem
      have z := (height _ _).mp mem
      exact aux _ _ rfl (by omega) (by omega) (by omega)
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro n dist ge le odd
      by_cases large : 77 ≤ n
      · exact Plateau.down large odd le (by decide) last
      · exact short ge (by omega) (h n ((height _ _).mpr (by omega)))
          (ih (d-2) (by omega) (n+2) (by omega) (by omega) (by omega) (by omega))
  · intro h n mem
    have z := (height _ _).mp mem
    have cap := (check_iff n (by omega)).mp (h n mem)
    rw [test,BoardCheck.empty_iff]
    intro p low _ real
    have b := (optimum_spec 18 3 n (by decide) (by decide) (by omega)).2 _ real
    omega

theorem iff38 : all = true ↔ tests 37 = true := iff28.trans Plateau.local_iff.symm

end Strip.LastFailure
