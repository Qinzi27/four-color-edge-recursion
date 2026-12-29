import Strip.Period18

/-!
# Earlier exact increments

At a standard row, an end of length 1 modulo 3 and length at least 7
can be replaced outright. The replacement saves six rows at a cost
of at most 68. The two four-row exceptions cannot both occur on
a counterexample, by double trimming.
-/
namespace Strip.Early18
open Grid CornerGrid TwoSmall
set_option maxHeartbeats 4000000

private theorem exchange {m h k p q : Nat} (odd : m%2=1) (big : 41 ≤ m)
    (e : h+1+k=m+6) (left : CanClose h p) (right : CanClose k q)
    (lo : 7 ≤ h) (residue : h%3=1) :
    p+q ≤ optimum 18 2 m + 68 := by
  let t := (h-7)/3
  have eq : strip k t = m := by unfold strip t; omega
  have r := right t
  rw [eq] at r
  have rr := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).2 _ r
  let b := 1-h%2
  have high : 7 ≤ strip h b := by unfold strip; omega
  have ad : strip h b % 2 = 1 := by unfold strip b; omega
  have ll := (optimum_spec 18 2 (strip h b) (by decide) (by decide) (by omega)).2 _ (left b)
  have upper := Eighteen.ceiling _ high ad
  unfold add at rr ll
  unfold strip at upper ll
  unfold t at rr
  omega

private theorem positions (S : List Nat) (nd : S.Nodup) (long : 4 ≤ S.length)
    (r c : Nat) (low : r < 3) (all : ∀ y ∈ S, y = c ∨ y%3 = r) :
    ∃ y ∈ S, ∃ z ∈ S, ∃ t, 2 ≤ t ∧ z=y+3*t := by
  apply Classical.byContradiction
  intro no
  have inj (y : Nat) (hy : y ∈ S) (z : Nat) (hz : z ∈ S) (e : y%6=z%6) : y=z := by
    by_cases lt : y < z
    · exact (no ⟨y,hy,z,hz,(z-y)/3,by omega,by omega⟩).elim
    by_cases gt : z < y
    · exact (no ⟨z,hz,y,hy,(y-z)/3,by omega,by omega⟩).elim
    omega
  have map : (S.map (· % 6)).Nodup := by
    clear no long all
    induction S with
    | nil => simp
    | cons a l ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih rest (fun y hy z hz => inj y (by simp [hy]) z (by simp [hz]))⟩
      intro hit
      obtain ⟨z,mem,e⟩ := List.mem_map.mp hit
      exact fresh ((inj z (by simp [mem]) a (by simp) e) ▸ mem)
  have small := Degree.card_le (t:=[c%6,r,r+3]) map (by
    intro x hx
    obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hx
    have := all n mem
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega)
  simp only [List.length_map,List.length_cons,List.length_nil] at small
  omega

private theorem down (m : Nat) (ge : 41 ≤ m) (odd : m%2=1)
    (tight : 34*m+6 ≤ 3*optimum 18 2 m + (m-7)) :
    optimum 18 2 (m+6) ≤ optimum 18 2 m + 68 := by
  by_cases d : m%3=0
  · rw [Eighteen.exactMultiples m (by omega) odd d,
        Eighteen.exactMultiples (m+6) (by omega) (by omega) (by omega)]
    omega
  obtain ⟨w,len,h,p⟩ := (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).1
  apply Nat.le_of_not_gt
  intro above
  have many : 2 < countWord w := by omega
  obtain ⟨T,K⟩ := Strip.Core.extract h many
  obtain ⟨S,nd,inside,bill⟩ := PackRows.densityWide w T h (by omega) (by omega) many K
  have best := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).2
  have apart : ¬ (4 ∈ S ∧ w.length-5 ∈ S) := by
    rintro ⟨a,b⟩
    obtain ⟨q,hit,le⟩ := CapDouble.trim h many K (by omega) (inside _ a).2.2 (inside _ b).2.2
    rw [show w.length-6=m by omega] at hit
    have := best q hit
    omega
  let r := if m%3=1 then 0 else 2
  let c := if 4 ∈ S then 4 else w.length-5
  have all (y : Nat) (hy : y ∈ S) : y=c ∨ y%3=r := by
    obtain ⟨l,u,Y⟩ := inside y hy
    obtain ⟨left,right⟩ := CapRows.standard h many K (by omega) (by omega) Y
    have sum := divide K Y (by omega)
    have a := exchange odd ge (by omega : y+1+(w.length-y-1)=m+6) left right
    have b := exchange odd ge (by omega : w.length-y-1+1+y=m+6) right left
    have no1 : ¬(7 ≤ y ∧ y%3=1) := by rintro ⟨e,t⟩; have := a e t; omega
    have no2 : ¬(7 ≤ w.length-y-1 ∧ (w.length-y-1)%3=1) := by
      rintro ⟨e,t⟩; have := b e t; omega
    by_cases one : y=4
    · subst y; exact .inl (by simp [c,hy])
    by_cases two : y=w.length-5
    · subst y
      have no : 4 ∉ S := fun a => apart ⟨a,hy⟩
      exact .inl (by simp [c,no])
    right
    unfold r
    split <;> omega
  obtain ⟨y,hy,z,hz,t,tk,s⟩ := positions S nd (by omega) r c (by unfold r;split <;> decide) all
  obtain ⟨l,_,Y⟩ := inside y hy
  obtain ⟨_,hi,Z⟩ := inside z hz
  obtain ⟨v,real,size,q⟩ := CapRows.shorten h many K Y Z s (by omega) (by omega) tk
  have := best _ ⟨v,by omega,real,rfl⟩
  omega

theorem gain (m : Nat) (ge : 41 ≤ m) (odd : m%2=1)
    (tight : 34*m+6 ≤ 3*optimum 18 2 m + (m-7)) :
    optimum 18 2 (m+6) = optimum 18 2 m + 68 := by
  refine Nat.le_antisymm (down m ge odd tight) ?_
  obtain ⟨w,len,h,p⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
  have many : 2 < countWord w := by omega
  obtain ⟨T,K⟩ := Strip.Core.extract h many
  obtain ⟨S,_,ok,bill⟩ := PackRows.densityWide w T h (by omega) (by omega) many K
  obtain ⟨y,mem⟩ := List.length_pos_iff_exists_mem.mp (show 0 < S.length by omega)
  have hit := SixPeriod.extend w T h many K ⟨y,ok y mem⟩
  rw [len,p] at hit
  exact (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).2 _ hit

theorem two (m : Nat) (ge : 69 ≤ m) (odd : m%2=1) :
    optimum 18 2 (m+6) = optimum 18 2 m + 68 :=
  gain m (by omega) odd (by have := RepeatCuts.witness m (by omega) odd; omega)

theorem first (m : Nat) (ge : 41 ≤ m) (odd : m%2=1) (mod : m%3=1) :
    optimum 18 2 (m+6) = optimum 18 2 m + 68 := by
  apply gain m ge odd
  have l := (Lower.all18 m (by omega) odd).1
  unfold Widths.two18 at l
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)] at l
  omega

end Strip.Early18
