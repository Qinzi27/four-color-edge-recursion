import Strip.MaskWindow
import Strip.EndPatterns
import Strip.CapRectangle

/-!
# Projecting an actual critical tree onto an end mask

Both reflections are allowed. The padding is explicit since the underlying
Fin 18 coordinate saturates outside the range of ordinary columns.
-/
namespace Strip.MaskWindow
open Grid Prune Cells Cost Strip.Core CornerCost CornerGrid Incidence
  PaletteWindow AngleLower ColourRun

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {w : Board} {T P F : Sites}

theorem read (m : Nat) (T : Sites) (v u : Bool) (i j : Nat)
    (lo : 1 ≤ i) (left : 1 ≤ j) (right : j ≤ 18) :
    bits m T v u i j = true ↔ (yAt m v i, xAt u j) ∈ T := by
  simp [bits,mark,cell,right,show 0 < i from lo,show 0 < j from left]

theorem reflect (m : Nat) (T : Sites) (v u h : Bool) (i j : Nat) (le : j ≤ 18) :
    view (bits m T v u) h i j = mark m T v (if h then !u else u) i j := by
  cases h
  · simp [view,bits,le]
  by_cases zero : j = 0
  · simp [view,bits,zero,mark]
  have eq : xAt u (19-j) = xAt (!u) j := by
    cases u <;> simp [xAt,Fin.ext_iff] <;> omega
  simp [view,bits,show 19-j ≤ 18 by omega,mark,cell,show 0 < j by omega,
    show 0 < 19-j by omega,eq]

theorem bill (m : Nat) (T : Sites) (v u h : Bool) :
    half (bits m T v u) h = LocalNine.half (mark m T v (if h then !u else u)) := by
  unfold half LocalNine.half
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  obtain ⟨r,_,q⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  dsimp only [LocalNine.window]
  simp (disch := omega) only [reflect]

/-- Return a physical column to the one-based window. -/
private def column (u : Bool) (c : Fin 18) := if u then 18-c.val else c.val+1

private theorem named (m : Nat) (T : Sites) (v u : Bool) (r : Nat) (lo : 1 ≤ r)
    (c : Fin 18) :
    bits m T v u r (column u c) = true ↔ (yAt m v r,c) ∈ T := by
  have eq : xAt u (column u c) = c := by
    apply Fin.ext
    cases u <;> simp [column,xAt] <;> omega
  rw [read _ _ _ _ _ _ lo (by cases u <;> simp [column] <;> omega)
    (by cases u <;> simp [column] <;> omega),eq]

theorem corners (K : Critical w T) (big : 23 ≤ w.length) (v u : Bool)
    (j : Nat) (edge : j=1 ∨ j=18) :
    bits w.length T v u 1 j = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have h := (read _ _ _ _ 1 j (by decide) (by omega) (by omega)).mp hit
  apply Tight.noCorner K h
  cases v <;> cases u <;> simp [yAt,xAt] <;> omega

theorem rectangle (K : Critical w T) (big : 23 ≤ w.length) (v u : Bool) :
    ¬ Full (bits w.length T v u) := by
  rintro ⟨row,col⟩
  apply CapRectangle.exclude K (by omega) v
  constructor
  · intro c l h
    rw [← named w.length T v u 2 (by decide),← named w.length T v u 5 (by decide)]
    apply row <;> cases u <;> simp [column] <;> omega
  · intro i l h
    rw [← named w.length T v u i (by omega),← named w.length T v u i (by omega)]
    cases u
    · exact col i l h
    · exact And.symm (col i l h)

theorem valid (L : Layout w T P F) (real : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v u : Bool) {a b : Nat}
    (ha : LocalNine.half (mark w.length T v u) ≤ a)
    (hb : LocalNine.half (mark w.length T v (!u)) ≤ b) :
    Valid (bits w.length T v u) a b where
  top j := by simp [bits,mark]
  left i := by simp [bits,mark]
  right i := by simp [bits]
  corners := ⟨corners L.core big v u 1 (.inl rfl),corners L.core big v u 18 (.inr rfl)⟩
  rectangle := rectangle L.core big v u
  first := by rw [bill]; exact ⟨LocalNine.minimum L real big many v u,ha⟩
  last := by rw [bill]; exact ⟨LocalNine.minimum L real big many v (!u),hb⟩

private theorem centre (u : Bool) (c : Fin 18) (e : c.val % 3 = 1) :
    Centre (column u c) := by
  cases u <;> simp [Centre,column] <;> omega

theorem caseB (v u : Bool) (h : HeavyCut.Shape w T v) : B (bits w.length T v u) where
  entry := by
    rintro j ⟨l,r,c⟩
    rw [read _ _ _ _ _ _ (by decide) l r]
    exact h.entry _ (by cases u <;> simp [xAt] <;> omega)
  guardRow := by
    intro j l r
    rw [read _ _ _ _ _ _ (by decide) l r,h.guardRow]
    cases u <;> simp [xAt] <;> omega
  cut := by
    intro j l r
    cases u
    · obtain ⟨i,a,b,e,f⟩ := h.cut (xAt false j) (xAt false (j+1))
        (by simp [xAt]; omega) (by simp [xAt]; omega) (by simp [xAt]; omega)
      exact ⟨i,a,b,(read _ _ _ _ i j a (by omega) (by omega)).mpr e,
        (read _ _ _ _ i (j+1) a (by omega) (by omega)).mpr f⟩
    · obtain ⟨i,a,b,e,f⟩ := h.cut (xAt true (j+1)) (xAt true j)
        (by simp [xAt]; omega) (by simp [xAt]; omega) (by simp [xAt]; omega)
      exact ⟨i,a,b,(read _ _ _ _ i j a (by omega) (by omega)).mpr f,
        (read _ _ _ _ i (j+1) a (by omega) (by omega)).mpr e⟩

/-- A positive physical horizontal degree witnesses a neighbouring bit,
regardless of which side was put first. -/
private theorem active (v u : Bool) (i : Fin 6) (z : Cell 18)
    (side : z ∈ SevenCornerGrid.side w.length v) (hit : z ∈ T)
    (eq : z.2 = (triple 6 i).c) (hor : 0 < degH T z) :
    Active (bits w.length T v u) (column u (triple 6 i).c) := by
  obtain ⟨r,l,h,e⟩ := CapEndCost.rowOfSide side
  obtain ⟨y,c⟩ := z
  change y = _ at e
  change c = _ at eq
  subst y
  rw [← eq]
  refine ⟨centre _ c (by rw [eq]; exact (triple 6 i).centre),
    r,l,h,(named _ _ _ _ _ l c).mpr hit,?_⟩
  have existsAt : ∃ d : Fin 18, (yAt w.length v r,d) ∈ T ∧
      (d.val+1=c.val ∨ c.val+1=d.val) := by
    simp only [degH] at hor
    by_cases yes : 0 < RowLedger.X T (yAt w.length v r) c.val
    · obtain ⟨d,f,g⟩ := (RowLedger.seen _ _ _).mp yes
      exact ⟨d,g,.inl f⟩
    · obtain ⟨d,f,g⟩ := (RowLedger.seen T (yAt w.length v r) (c.val+2)).mp (by omega)
      exact ⟨d,g,.inr (by omega)⟩
  obtain ⟨d,t,adj⟩ := existsAt
  have nb := (named _ _ _ u _ l d).mpr t
  have step : column u d = column u c - 1 ∨ column u d = column u c + 1 := by
    cases u <;> simp [column] <;> omega
  rcases step with left|right
  · exact .inl (left ▸ nb)
  · exact .inr (right ▸ nb)

/-- Sort three distinct columns. -/
private theorem order {X : Bits} {i j k : Nat}
    (a : Active X i) (b : Active X j) (c : Active X k)
    (ab : i ≠ j) (ac : i ≠ k) (bc : j ≠ k) : A X := by
  apply Or.inr
  by_cases p : i < j
  · by_cases q : j < k
    · exact ⟨i,j,k,p,q,a,b,c⟩
    by_cases r : i < k
    · exact ⟨i,k,j,r,by omega,a,c,b⟩
    exact ⟨k,i,j,by omega,p,c,a,b⟩
  by_cases q : i < k
  · exact ⟨j,i,k,by omega,q,b,a,c⟩
  by_cases r : j < k
  · exact ⟨j,k,i,r,by omega,b,c,a⟩
  exact ⟨k,j,i,by omega,by omega,c,b,a⟩

/-- Failure of the two-column cover is exactly what forces three
different active columns once every centre in row six is present. -/
theorem caseA (v u : Bool) (h : ¬ EndPatterns.few w T v) : A (bits w.length T v u) := by
  apply Classical.byContradiction
  intro no
  apply h
  constructor
  · intro c e
    apply (named _ _ _ u _ (by decide) c).mp
    apply Classical.byContradiction
    exact fun off => no (.inl ⟨_,centre u c e,Bool.eq_false_iff.mpr off⟩)
  let col := fun i : Fin 6 => column u (triple 6 i).c
  let act := fun i : Fin 6 => Active (bits w.length T v u) (col i)
  have apart (i j : Fin 6) (ne : i ≠ j) : col i ≠ col j := by
    cases u <;> simp [col,column,triple] <;> omega
  by_cases first : ∃ i, act i
  · obtain ⟨i,a⟩ := first
    by_cases second : ∃ j, act j ∧ i ≠ j
    · obtain ⟨j,b,ij⟩ := second
      refine ⟨[i,j],by simp,?_⟩
      intro k z side hit eq hor
      have c : act k := active v u k z side hit eq hor
      by_cases ik : i = k
      · simp [ik]
      by_cases jk : j = k
      · simp [jk]
      exact False.elim (no (order a b c (apart _ _ ij) (apart _ _ ik) (apart _ _ jk)))
    refine ⟨[i],by simp,?_⟩
    intro j z side hit eq hor
    by_cases ij : i = j
    · simp [ij]
    exact False.elim (second ⟨j,active v u j z side hit eq hor,ij⟩)
  refine ⟨[],by decide,?_⟩
  intro i z side hit eq hor
  exact False.elim (first ⟨i,active v u i z side hit eq hor⟩)

end Strip.MaskWindow
