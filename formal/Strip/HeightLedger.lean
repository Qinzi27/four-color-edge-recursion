import Strip.WeightChecks

/-!
# Per-height input to the width-18 upper bound

The first field is the actual height. The second is the largest
positive excess still requiring a direct check at this height.
Zero requests no local computation. All transferred cases use the
same height-127 certificate. No terminal count from a scan is an input.
-/
namespace Strip.HeightLedger
open Grid AnchorCheck WeightSlice WeightChecks Concrete
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def rows : List (Nat × Nat) :=
  [(23,2),(25,2),(27,2),(29,2),(31,2),(33,2),(35,2),(37,2),(39,2),(41,2),(43,2),
   (45,2),(47,2),(49,2),(51,2),(53,2),
   (55,2),(57,2),(59,2),(61,2),(63,2),(65,2),
   (67,1),(69,1),(71,1),(73,1),(75,1),
   (77,0),(79,0),(81,0),(83,0),(85,0),(87,0),(89,0),(91,0),(93,0),(95,0),
   (127,2)]

def expand (r : Nat × Nat) := (List.range r.2).map fun i => (r.1,i+1)

theorem inventory : rows.map Prod.fst = heights 37 ∧ rows.flatMap expand = jobs ∧
    rows.length = 38 ∧ (rows.filter (fun r => r.2 == 0)).length = 10 ∧
    (rows.map Prod.snd).sum = 51 := by
  decide +kernel

/-- The four highest counts are closed in every interval. -/
def upper (m : Nat) := BoardCheck.empty 18 3 m (12*m-7) (12*m-4)

theorem certified : (heights 37).all upper = true := by
  rw [List.all_eq_true]
  intro m mem
  have valid := (height 37 m).mp mem
  rw [upper,BoardCheck.empty_iff]
  intro p lo hi hit
  have a := CrossCap.upper m (by omega)
  have b := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _ hit
  omega

/-- These shorter checks remain open except when the count is zero. -/
def direct (r : Nat × Nat) :=
  if r.2 = 0 then true else BoardCheck.empty 18 3 r.1 (12*r.1-9) (12*r.1+r.2-10)

theorem local_iff (m n : Nat) (ge : 23 ≤ m) :
    direct (m,n) = true ↔ (expand (m,n)).all test = true := by
  rw [List.all_eq_true]
  simp only [expand,List.mem_map,List.mem_range,direct]
  split
  next z =>
    constructor
    · rintro _ _ ⟨i,a,_⟩
      omega
    · intro _
      rfl
  next nz =>
    rw [BoardCheck.empty_iff]
    constructor
    · rintro no _ ⟨i,a,rfl⟩
      apply (test_iff m (i+1) ge).mpr
      rintro ⟨w,len,h,k⟩
      exact no (countWord w) (by omega) (by omega) ⟨w,len,h,rfl⟩
    · rintro no p lo hi ⟨w,len,h,k⟩
      let i := p+9-12*m
      have a : i < n := by unfold i; omega
      have b := no (m,i+1) ⟨i,a,rfl⟩
      exact (test_iff m (i+1) ge).mp b ⟨w,len,h,by unfold i; omega⟩

theorem complete : rows.all direct = true ↔ tests 37 = true := by
  rw [← exact38,← inventory.2.1,List.all_eq_true,List.all_eq_true]
  have valid (m n : Nat) (hm : (m,n) ∈ rows) : 23 ≤ m := by
    have mem : m ∈ heights 37 := inventory.1 ▸ List.mem_map.mpr ⟨(m,n),hm,rfl⟩
    have a := (height 37 m).mp mem
    omega
  constructor
  · intro h x hx
    obtain ⟨⟨m,n⟩,hm,he⟩ := List.mem_flatMap.mp hx
    exact List.all_eq_true.mp ((local_iff m n (valid m n hm)).mp (h _ hm)) x he
  · rintro h ⟨m,n⟩ hm
    apply (local_iff m n (valid m n hm)).mpr
    exact List.all_eq_true.mpr fun x hx => h x (List.mem_flatMap.mpr ⟨_,hm,hx⟩)

theorem allHeights : rows.all direct = true ↔
    ∀ m, 23 ≤ m → m%2 = 1 → optimum 18 3 m = 12*m-10 :=
  complete.trans Anchor18.grid38

theorem periods (s : AnchorMove.Second) (h : ∀ r ∈ rows, direct r = true) (B t : Nat)
    (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  Anchor18.periods s (complete.mp (List.all_eq_true.mpr h)) B t lo odd pos even

end Strip.HeightLedger
