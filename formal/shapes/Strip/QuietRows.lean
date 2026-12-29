import Strip.EndPatterns

/-!
# A quiet end is straight through row eleven

At a fixed centre, cut off its first i cells counting from the rim.
The cut separates two occupied centres.  Its source lies in the quiet
end, so it cannot exit horizontally.  A vertical exit gives both the
last centre of the cut and the next inward centre.  All other columns
are adjacent to a centre and hence cannot occur in a quiet row.
-/
namespace Strip.QuietRows

open Grid Prune Cells CornerGrid Incidence SevenCornerGrid AngleLower RowLedger

variable {w : Board} {T P F : Sites} {v : Bool} {m : Nat}

private theorem onSide (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11) (c : Fin 18) :
    (yAt m v i,c) ∈ side m v := by
  have grid (h : Bool) (j : Nat) (l : 1 ≤ j) (u : j ≤ 9) (e : xAt h j = c) :
      (yAt m v i,c) ∈ patch m v h := by
    apply List.mem_map.mpr
    refine ⟨(i,j),List.mem_flatMap.mpr ⟨i,?_,List.mem_map.mpr ⟨j,?_,rfl⟩⟩,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simp [cell,e]
  apply List.mem_append.mpr
  by_cases left : c.val < 9
  · exact .inl (grid false (c.val+1) (by omega) (by omega) (Fin.ext (by simp [xAt];omega)))
  · exact .inr (grid true (18-c.val) (by omega) (by omega) (Fin.ext (by simp [xAt];omega)))

private theorem noEdge (calm : EndPatterns.quiet w T v)
    {r : Nat} {a b : Fin 18} (mem : (r,a) ∈ side w.length v)
    (ha : (r,a) ∈ T) (hb : (r,b) ∈ T)
    (step : a.val+1 = b.val ∨ b.val+1 = a.val) : False := by
  have zero := calm.2 _ mem ha
  simp only [degH] at zero
  rcases step with e|e
  · have right := (seen T r (a.val+2)).mpr ⟨b,by omega,hb⟩
    omega
  · have left := (seen T r a.val).mpr ⟨b,e,hb⟩
    omega

private def near (m : Nat) (v : Bool) (i r : Nat) : Prop :=
  if v then m-i ≤ r else r < i

theorem crossing (L : Layout w T P F) (big : 23 ≤ w.length)
    (calm : EndPatterns.quiet w T v) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11)
    (c : Fin 18) (centre : c.val % 3 = 1) :
    (yAt w.length v i,c) ∈ T ∧ (yAt w.length v (i+1),c) ∈ T := by
  obtain ⟨d,hd,ne⟩ : ∃ d : Fin 18, d.val % 3 = 1 ∧ d ≠ c := by
    by_cases one : c = 1
    · exact ⟨16,by decide,by rw [one]; decide⟩
    · exact ⟨1,by decide,Ne.symm one⟩
  let Q := fun p : Cell 18 => p.2 = c ∧ near w.length v i p.1
  have inside : Q (yAt w.length v 1,c) := by
    refine ⟨rfl,?_⟩
    cases v <;> simp [yAt,near] <;> omega
  have outside : ¬ Q (yAt w.length v 1,d) := fun q => ne q.1
  obtain ⟨⟨x,a⟩,⟨y,b⟩,hx,hy,⟨ac,xf⟩,yn,adj⟩ :=
    Connected.crossing L.core Q (calm.1 c centre) (calm.1 d hd) inside outside
  change a = c at ac
  subst a
  change near w.length v i x at xf
  have mem : (x,c) ∈ side w.length v := by
    obtain ⟨_,e⟩ := (L.core.sub _ hx).1
    have lt : x < w.length := (List.getElem?_eq_some_iff.mp e).choose
    cases v
    · simp [near] at xf
      exact onSide (x+1) (by omega) (by omega) c
    · simp [near] at xf
      have eq : yAt w.length true (w.length-x) = x := by simp [yAt]; omega
      exact eq ▸ onSide (v:=true) (m:=w.length) (w.length-x) (by omega) (by omega) c
  have vert : (x+1 = y ∨ y+1 = x) ∧ b = c := by
    simp only [Touch,Forward] at adj
    rcases adj with (⟨step,eq⟩|⟨rfl,j⟩)|(⟨step,eq⟩|⟨rfl,j⟩)
    · exact ⟨.inl step,eq.symm⟩
    · exact False.elim (noEdge calm mem hx hy (.inl j))
    · exact ⟨.inr step,eq⟩
    · exact False.elim (noEdge calm mem hx hy (.inr j))
  obtain ⟨adjY,rfl⟩ := vert
  have yf : ¬ near w.length v i y := fun h => yn ⟨rfl,h⟩
  have cut : x = yAt w.length v i ∧ y = yAt w.length v (i+1) := by
    cases v <;> simp [near,yAt] at xf yf ⊢ <;> omega
  rw [← cut.1,← cut.2]
  exact ⟨hx,hy⟩

theorem straight (L : Layout w T P F) (big : 23 ≤ w.length)
    (calm : EndPatterns.quiet w T v) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11)
    (c : Fin 18) : (yAt w.length v i,c) ∈ T ↔ c.val % 3 = 1 := by
  have all := crossing L big calm i lo hi
  refine ⟨?_,fun hc => (all c hc).1⟩
  intro mem
  by_cases centre : c.val % 3 = 1
  · exact centre
  obtain ⟨d,hd,step⟩ : ∃ d : Fin 18, d.val % 3 = 1 ∧
      (c.val+1 = d.val ∨ d.val+1 = c.val) := by
    by_cases low : c.val % 3 = 0
    · exact ⟨⟨c.val+1,by omega⟩,by dsimp only; omega,.inl rfl⟩
    · exact ⟨⟨c.val-1,by omega⟩,by dsimp only; omega,.inr (by dsimp only; omega)⟩
  exact False.elim (noEdge calm (onSide i lo hi c) mem (all d hd).1 step)

end Strip.QuietRows
