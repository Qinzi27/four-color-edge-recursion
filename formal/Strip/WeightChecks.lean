import Strip.WeightSlice
import Strip.Anchor18

/-!
# Exact-weight certificates for the width-18 upper bound

Each check is a statement about actual boards at one pin count. We
distinguish proving completeness of a list from evaluating its entries.
-/
namespace Strip.WeightChecks
open Grid AnchorCheck WeightSlice Concrete
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

def jobs : List (Nat × Nat) :=
  (heights 37).flatMap fun m =>
    (((List.range 2).map (·+1)).filter fun e =>
      decide (m=127 ∨ 2*m+21*e ≤ 172)).map fun e => (m,e)

theorem inventory : jobs.length = 51 ∧ jobs.Nodup ∧
    (jobs.map Prod.fst).eraseDups = heights 27 := by
  decide +kernel

theorem member (m e : Nat) : (m,e) ∈ jobs ↔
    m ∈ heights 37 ∧ 1 ≤ e ∧ e ≤ 2 ∧ (m=127 ∨ 2*m+21*e ≤ 172) := by
  simp only [jobs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨m',a,e',⟨⟨k,b,rfl⟩,c⟩,rfl,rfl⟩
    exact ⟨a,by omega,by omega,c⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨m,a,e,⟨⟨e-1,by omega,by omega⟩,d⟩,rfl,rfl⟩

def test (c : Nat × Nat) :=
  let p := 12*c.1 + c.2 - 10
  BoardCheck.empty 18 3 c.1 p p

theorem test_iff (m e : Nat) (ge : 23 ≤ m) : test (m,e) = true ↔ ¬ Hit m e := by
  change BoardCheck.empty 18 3 m (12*m+e-10) (12*m+e-10) = true ↔ _
  rw [BoardCheck.empty_iff]
  constructor
  · rintro no ⟨w,len,h,k⟩
    exact no (countWord w) (by omega) (by omega) ⟨w,len,h,rfl⟩
  · rintro no p a b ⟨w,len,h,k⟩
    exact no ⟨w,len,h,by omega⟩

/-- A kernel-checked upper certificate for the four top weights at all 38 heights. -/
theorem top (m : Nat) (hm : m ∈ heights 37) (e : Nat) (hi : 3 ≤ e) :
    test (m,e) = true := by
  have a := (height 37 m).mp hm
  exact (test_iff m e (by omega)).mpr fun hit => by
    have upper := WeightSlice.two hit (by omega)
    omega

theorem exact38 : jobs.all test = true ↔ tests 37 = true := by
  rw [List.all_eq_true,tests,List.all_eq_true]
  constructor
  · intro all m hm
    have a := (height 37 m).mp hm
    apply (checkAt (by omega)).mpr
    intro e pos hit
    have cap := WeightSlice.two hit (by omega)
    by_cases b : 2*m+21*e ≤ 172
    · exact (test_iff m e (by omega)).mp
        (all _ ((member m e).mpr ⟨hm,pos,cap,.inr b⟩)) hit
    · have mem : 127 ∈ heights 37 := (height 37 127).mpr (.inr rfl)
      have last := reach hit (by omega) (by omega) (by omega) (by omega)
      exact (test_iff 127 e (by decide)).mp
        (all _ ((member 127 e).mpr ⟨mem,pos,cap,.inl rfl⟩)) last
  · rintro all ⟨m,e⟩ hm
    obtain ⟨mem,pos,_⟩ := (member m e).mp hm
    have a := (height 37 m).mp mem
    exact (test_iff m e (by omega)).mpr ((checkAt (by omega)).mp (all _ mem) e pos)

theorem formula : jobs.all test = true ↔
    ∀ m, 23 ≤ m → m%2 = 1 → optimum 18 3 m = 12*m-10 :=
  exact38.trans Anchor18.grid38

theorem periods (s : AnchorMove.Second) (h : jobs.all test = true) (B t : Nat)
    (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  Anchor18.periods s (exact38.mp h) B t lo odd pos even

end Strip.WeightChecks
