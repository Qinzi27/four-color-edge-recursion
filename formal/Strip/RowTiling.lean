import Strip.TightCap

/-!
# One row tiled by closed horizontal neighbourhoods

Padding the two sides with zeros gives the equations
x(i) + x(i+1) + x(i+2) = 1. Subtraction at adjacent sites
forces period three. Both boundary conditions fix the phase.
-/
namespace Strip.RowTiling
open Grid Prune CornerGrid TightCap
set_option maxHeartbeats 2000000

private def occ (T : Sites) (t k : Nat) : Nat :=
  (T.filter fun y => decide (y.1=t ∧ y.2.val+1=k)).length

private theorem sum (T : Sites) (t : Nat) (j : Fin 18) :
    hor T (t,j) = occ T t j.val + occ T t (j.val+2) := by
  induction T with
  | nil => rfl
  | cons y T ih =>
    have a : lr (t,j) y = (decide (y.1=t ∧ y.2.val+1=j.val) ||
        decide (y.1=t ∧ y.2.val+1=j.val+2)) := by
      rw [Bool.eq_iff_iff]
      simp only [lr,Bool.or_eq_true,decide_eq_true_eq]
      omega
    unfold hor occ at *
    by_cases l : y.1=t ∧ y.2.val+1=j.val
    · have r : ¬(y.1=t ∧ y.2.val+1=j.val+2) := by omega
      simp only [List.filter,a,decide_eq_true l,decide_eq_false r,Bool.true_or,List.length_cons]
      omega
    · by_cases r : y.1=t ∧ y.2.val+1=j.val+2
      · simp only [List.filter,a,decide_eq_false l,decide_eq_true r,Bool.false_or,List.length_cons]
        omega
      · simp only [List.filter,a,decide_eq_false l,decide_eq_false r,Bool.false_or]
        exact ih

private theorem inn {T : Sites} (nd : T.Nodup) (t : Nat) (i : Fin 18) :
    occ T t (i.val+1) = if (t,i) ∈ T then 1 else 0 := by
  unfold occ
  have eq : (fun y : Cell 18 => decide (y.1=t ∧ y.2.val+1=i.val+1)) =
      (fun y => decide (y=(t,i))) := by
    funext y
    simp [Prod.ext_iff,Fin.ext_iff]
  rw [eq]
  split
  next yes =>
    have lo := List.length_pos_iff_exists_mem.mpr
      (show ∃ z, z ∈ T.filter (fun y => decide (y=(t,i))) from
        ⟨(t,i),List.mem_filter.mpr ⟨yes,by simp⟩⟩)
    have hi := Degree.card_le (t:=[(t,i)]) (Cells.filtered (fun y => decide (y=(t,i))) T nd)
      (by intro z hz; exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hz).2))
    change _ ≤ 1 at hi
    omega
  next no =>
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hz,eq⟩ := List.mem_filter.mp hz
    exact no ((of_decide_eq_true eq) ▸ hz)

private theorem solve (x : Nat → Nat) (l : x 0 = 0) (r : x 19 = 0)
    (h : ∀ j, j < 18 → x j + x (j+1) + x (j+2) = 1)
    (i : Fin 18) (a : i.val%3=1) : x (i.val+1) = 1 := by
  have p (k : Nat) (lo : k ≤ 16) : x k = x (k+3) := by
    have s := h k (by omega)
    have t := h (k+1) (by omega)
    change x (k+1) + x (k+2) + x (k+3) = 1 at t
    omega
  have cycle (k : Nat) (lo : k ≤ 19) : x k = x (k%3) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases sm : k < 3
      · rw [Nat.mod_eq_of_lt sm]
      have e := p (k-3) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [← e,ih (k-3) (by omega) (by omega),show (k-3)%3=k%3 by omega]
  have first := cycle 19 (by decide)
  change x 19 = x 1 at first
  have b : x 0 + x 1 + x 2 = 1 := h 0 (by decide)
  rw [cycle _ (by omega),show (i.val+1)%3=2 by omega]
  omega

theorem tiles {T : Sites} {t : Nat} (nd : T.Nodup)
    (horAt : ∀ i : Fin 18, TightCap.hor T (t,i) = if (t,i) ∈ T then 0 else 1)
    (i : Fin 18) (h : i.val%3=1) : (t,i) ∈ T := by
  have pad (k : Nat) (out : k = 0 ∨ 18 < k) : occ T t k = 0 := by
    unfold occ
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have a := of_decide_eq_true (List.mem_filter.mp hz).2
    omega
  have step (j : Nat) (b : j < 18) : occ T t j + occ T t (j+1) + occ T t (j+2) = 1 := by
    let k : Fin 18 := ⟨j,b⟩
    have a := (sum T t k).symm.trans (horAt k)
    have c := inn nd t k
    change occ T t j + occ T t (j+2) = _ at a
    change occ T t (j+1) = _ at c
    split at a <;> split at c <;> first | contradiction | omega
  have ht := solve (occ T t) (pad _ (by decide)) (pad _ (by decide)) step i h
  rw [inn nd] at ht
  split at ht <;> simp_all

end Strip.RowTiling
