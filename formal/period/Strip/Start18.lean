import Strip.Period18

/-! A finite test for the onset, avoiding any requirement on the levels
of the two maxima. All numbers are heights, not indices of odd samples. -/
namespace Strip.Start18
open Grid Concrete RepeatCuts

def Short : Prop := ∀ m, 25 ≤ m → m ≤ 49 → m%2=1 →
  gap 18 (m+6) = gap 18 m + 4

def Span : Prop := gap 18 81 = gap 18 51 + 20

def Five : Prop := ∀ m ∈ [53,59,65], gap 18 (m+6) = gap 18 m + 4

def Double : Prop := gap 18 83 = gap 18 71 + 8

def Checks : Prop := Short ∧ Span ∧ Five ∧ Double ∧ Endpoint.Last

theorem inventory :
    ((List.range 13).map (fun i => 25+2*i)) =
      [25,27,29,31,33,35,37,39,41,43,45,47,49] ∧
    13 + 1 + [53,59,65].length + 1 + 1 = 19 := by decide +kernel

private theorem lower (m : Nat) (ge : 25 ≤ m) (odd : m%2=1) (mod : m%3=1) :
    34*m ≤ 3*optimum 18 2 m + 28 := by
  have l := (Lower.all18 m (by omega) odd).1
  unfold Widths.two18 at l
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)] at l
  omega

/-- The better lower witness when m is 1 modulo 3 saves 28 rows in
the density argument compared with the uniform witness. -/
theorem laneOne (m : Nat) (ge : 51 ≤ m) (odd : m%2=1) (mod : m%3=1) :
    optimum 18 2 (m+6) = optimum 18 2 m + 68 := by
  have lo := lower m (by omega) odd mod
  apply Nat.le_antisymm
  · obtain ⟨w,len,h,p⟩ := (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).1
    by_cases low : countWord w ≤ optimum 18 2 m + 68
    · omega
    have many : 2 < countWord w := by omega
    obtain ⟨T,K⟩ := Strip.Core.extract h many
    obtain ⟨S,nd,inside,bill⟩ := PackRows.densityWide w T h (by omega) (by omega) many K
    obtain ⟨y,hy,z,hz,t,tk,g⟩ := repeatSix S nd (by omega)
    obtain ⟨l,_,Y⟩ := inside y hy
    obtain ⟨_,hi,Z⟩ := inside z hz
    obtain ⟨v,real,size,q⟩ := CapRows.shorten h many K Y Z g (by omega) (by omega) tk
    have best := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).2 _
      ⟨v,by omega,real,rfl⟩
    omega
  · obtain ⟨w,len,h,p⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
    have many : 2 < countWord w := by omega
    obtain ⟨T,K⟩ := Strip.Core.extract h many
    obtain ⟨S,_,inside,bill⟩ := PackRows.densityWide w T h (by omega) (by omega) many K
    obtain ⟨y,mem⟩ := List.length_pos_iff_exists_mem.mp (show 0 < S.length by omega)
    have a := SixPeriod.extend w T h many K ⟨y,inside y mem⟩
    rw [len,p] at a
    exact (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).2 _ a

noncomputable def excess (m : Nat) := heightMax 18 3 m - 12*(m : Int)

private theorem mono {m n : Nat} (ge : 49 ≤ m) (odd : m%2=1) (o : n%2=1)
    (le : m ≤ n) : excess m ≤ excess n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n=m
    · rw [e]; exact Int.le_refl _
    have prev := ih (n-2) (by omega) (by omega) (by omega)
    have step := LongStrip.step (n-2) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at step
    unfold excess heightMax at prev ⊢
    omega

/-- Both endpoints are multiples of three, so their two-colour
optima are known independently of the onset test. -/
theorem flat (h : Span) (m : Nat) (ge : 51 ≤ m) (odd : m%2=1) :
    excess m = excess 51 := by
  have top : excess 81 = excess 51 := by
    have a := Eighteen.exactMultiples 51 (by decide) (by decide) (by decide)
    have b := Eighteen.exactMultiples 81 (by decide) (by decide) (by decide)
    unfold Span gap heightMax at h
    unfold excess heightMax
    omega
  by_cases early : m ≤ 81
  · have u := mono (m:=m) (by omega) odd (by decide : 81%2=1) early
    have l := mono (by decide : 49 ≤ 51) (by decide) odd ge
    omega
  have s := Nineteen.add (m:=81) (t:=m-81) (by decide) (by decide) (by omega)
  rw [show 81+(m-81)=m by omega] at s
  unfold excess heightMax at top ⊢
  omega

private theorem stable (h : Span) (m : Nat) (ge : 51 ≤ m) (odd : m%2=1) :
    gap 18 (m+6) = gap 18 m + 4 ↔ optimum 18 2 (m+6) = optimum 18 2 m + 68 := by
  have a := flat h m ge odd
  have b := flat h (m+6) (by omega) (by omega)
  unfold excess heightMax at a b
  unfold gap heightMax
  omega

theorem middle (h : Span) (d : Double) :
    gap 18 77 = gap 18 71 + 4 ∧ gap 18 83 = gap 18 77 + 4 := by
  have l := grow PackRows.densityWide SixPeriod.extend 71 (by decide) (by decide)
  have u := grow PackRows.densityWide SixPeriod.extend 77 (by decide) (by decide)
  have a := flat h 71 (by decide) (by decide)
  have b := flat h 83 (by decide) (by decide)
  refine ⟨(stable h 71 (by decide) (by decide)).mpr ?_,
    (stable h 77 (by decide) (by decide)).mpr ?_⟩ <;>
    unfold excess heightMax at a b <;> unfold Double gap heightMax at d <;>
    simp only [Nat.reduceAdd] at l u ⊢ <;> omega

theorem iff19 : Profile (gap 18) 2 3 25 6 4 ↔ Checks := by
  constructor
  · intro p
    have h {m : Nat} (l : 25 ≤ m := by decide) (o : m%2=1 := by decide) := p.step m l o
    refine ⟨fun m l _ o => p.step m l o,?_,?_,?_,(Endpoint.criterion.mp p).2⟩
    · unfold Span
      have hh51 := p.step 51 (by decide) (by decide)
      have hh57 := p.step 57 (by decide) (by decide)
      have hh63 := p.step 63 (by decide) (by decide)
      have hh69 := p.step 69 (by decide) (by decide)
      have hh75 := p.step 75 (by decide) (by decide)
      simp only [Nat.reduceAdd] at *
      omega
    · intro m mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      exact h (by omega) (by omega)
    · unfold Double
      have hh71 := p.step 71 (by decide) (by decide)
      have hh77 := p.step 77 (by decide) (by decide)
      simp only [Nat.reduceAdd] at *
      omega
  · rintro ⟨s,h,f,d,b⟩
    apply Period18.exactStart.mpr
    refine ⟨?_,b⟩
    intro m l u o
    by_cases early : m ≤ 49
    · exact s m l early o
    by_cases div : m%3=0
    · apply (stable h m (by omega) o).mpr
      rw [Eighteen.exactMultiples m (by omega) o div,
          Eighteen.exactMultiples (m+6) (by omega) (by omega) (by omega)]
      omega
    by_cases first : m%3=1
    · exact (stable h m (by omega) o).mpr (laneOne m (by omega) o first)
    by_cases small : m ≤ 65
    · exact f m (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
    rcases (show m=71 ∨ m=77 by omega) with rfl|rfl
    · exact (middle h d).1
    · exact (middle h d).2

end Strip.Start18
