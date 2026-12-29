import Strip.Peak

/-!
# Prefix cuts that survive a splice to their right

The two ordinary sets do not describe releases on the marked row.
Use the same per-pin witnesses as in Exchange, and keep every earlier
mark. This allows iteration without appealing to a scan.
-/
namespace Strip.Anchors
open Grid Exchange Upper

abbrev Board := Word 18
abbrev Badge := Code 18
variable {j i k a : Nat} {w : Board} {c e : Badge}

def At (j : Nat) (w : Board) (i : Nat) (c : Badge) :=
  Mark j (w.take i) (w.drop i) c

def splice (w : Board) (i k : Nat) := w.take i ++ w.drop k

theorem take (h : a ≤ i) (hi : i ≤ w.length) (k : Nat) :
    (splice w i k).take a = w.take a := by
  unfold splice
  rw [List.take_append_of_le_length (by rw [List.length_take_of_le hi]; omega),
      List.take_take, Nat.min_eq_left h]

private theorem earlier (x : At j w i c) (y : At j w k c)
    (ai : a < i) (hi : i ≤ w.length) :
    exits j ((splice w i k).drop a) = exits j (w.drop a) := by
  obtain ⟨u,eq,_⟩ := x.seam
  have lt : a ≤ u.length := by
    have e := congrArg List.length eq
    rw [List.length_take_of_le hi,List.length_append,List.length_singleton] at e
    omega
  have back : (fun z => fit c.1.1 z ∧ exits j (w.drop i) z) =
      (fun z => fit c.1.1 z ∧ exits j (w.drop k) z) := x.back.symm.trans y.back
  have swap (z : Full 18) :
      (fit c.1.1 z ∧ exits j (w.drop i) z) ↔ (fit c.1.1 z ∧ exits j (w.drop k) z) :=
    Iff.of_eq (congrFun back z)
  have suffix : w.drop a = (u.drop a ++ [c.1.1]) ++ w.drop i := by
    have z := congrArg (List.drop a) (List.take_append_drop i w)
    simp only [eq,List.append_assoc,List.drop_append_of_le_length lt] at z ⊢
    exact z.symm
  have part (r : Board) (z : Full 18) :
      exits j ((u.drop a ++ [c.1.1]) ++ r) z ↔
        ∃ t, (rect 18 j).walk z (u.drop a ++ [c.1.1]) t ∧ (fit c.1.1 t ∧ exits j r t) := by
    constructor
    · rintro ⟨b,path,endAt⟩
      obtain ⟨t,f,g⟩ := ((rect 18 j).walk_append _ _ _ _).mp path
      obtain ⟨s,_,d,edge,finish⟩ := ((rect 18 j).walk_append _ _ _ _).mp f
      exact ⟨t,f,by
        change d = t at finish
        subst t
        exact ⟨⟨fun d hd => edge.2.2.1 d (.inl hd),edge.2.1⟩,edge.2.2.2⟩,b,g,endAt⟩
    · rintro ⟨t,f,_,b,g,endAt⟩
      exact ⟨b,((rect 18 j).walk_append _ _ _ _).mpr ⟨t,f,g⟩,endAt⟩
  funext z
  apply propext
  rw [suffix,splice,eq,List.append_assoc,List.drop_append_of_le_length lt,
      ← List.append_assoc,part,part]
  simp only [swap]

/-- If two cuts have the same badge, attach the second suffix to
the first prefix. Every mark up to and including the first survives. -/
theorem preserve (x : At j w i c) (y : At j w k c)
    (hi : i ≤ w.length) (ai : a ≤ i) (tie : a = i → e = c) (z : At j w a e) :
    At j (splice w i k) a e := by
  have board := hybrid x y (by simp)
  have real : (rect 18 j).minimal
      ((splice w i k).take a ++ (splice w i k).drop a) := by
    rw [List.take_append_drop]
    exact board
  unfold At
  by_cases same : a = i
  · subst a
    have ce := tie rfl
    · subst e
      rw [take (Nat.le_refl _) hi]
      have drop : (splice w i k).drop i = w.drop k := by
        rw [splice,List.drop_append_of_le_length (by simp [hi]),List.drop_eq_nil_of_le
          (by simp [hi]),List.nil_append]
      rw [drop]
      obtain ⟨u,eq,f⟩ := x.seam
      obtain ⟨_,_,g⟩ := y.seam
      exact ⟨board,x.front,y.back,u,eq,fun b h => ⟨(f b h).1,(g b h).2⟩⟩
  have eq := earlier x y (show a < i by omega) hi
  refine ⟨real, by rw [take ai hi]; exact z.front, by rw [eq]; exact z.back, ?_⟩
  obtain ⟨u,hu,f⟩ := z.seam
  rw [take ai hi,eq]
  exact ⟨u,hu,f⟩

/-- Use a shifted integral excess only for the whole board. -/
def mass (j : Nat) (w : Board) : Int :=
  if j = 2 then score 34 3 w.length (countWord w) else score 12 1 w.length (countWord w)

def Good (j : Nat) (w : Board) : Prop :=
  (rect 18 j).minimal w ∧ w.length%2 = 1 ∧ -56 ≤ mass j w

theorem plus (j : Nat) (l r : Board) : mass j (l ++ r) = mass j l + mass j r := by
  have add : countWord (l ++ r) = countWord l + countWord r := Pump.weight_append _ _ _
  unfold mass score
  rw [List.length_append,add,Int.natCast_add,Int.natCast_add]
  split <;> omega

theorem changeMass (j : Nat) (w : Board) (i k : Nat) :
    mass j (splice w i k) = mass j w + mass j (w.take i) - mass j (w.take k) := by
  have e := plus j (w.take k) (w.drop k)
  rw [List.take_append_drop] at e
  rw [splice,plus]
  omega

theorem changeLen (hi : i ≤ w.length) (hk : k ≤ w.length) :
    (splice w i k).length + k = w.length + i := by
  rw [splice,List.length_append,List.length_take_of_le hi,List.length_drop]
  omega

theorem best (palette : j = 2 ∨ j = 3) (h : (rect 18 j).minimal w)
    (lo : 25 ≤ w.length) :
    mass j w + 56 ≤ Peak.value j w.length := by
  have b := (optimum_spec 18 j w.length (by decide) (by omega) (by omega)).2
    _ ⟨w,rfl,h,rfl⟩
  unfold mass Peak.value score
  split <;> omega

theorem choose (palette : j = 2 ∨ j = 3) {m : Nat} (lo : 25 ≤ m) (odd : m%2=1) :
    ∃ w, Good j w ∧ w.length = m ∧ mass j w + 56 = Peak.value j m := by
  obtain ⟨w,len,h,eq⟩ := (optimum_spec 18 j m (by decide) (by omega) (by omega)).1
  have ok : Peak.ok j m := ⟨by unfold Peak.first; split <;> omega,odd⟩
  have he : mass j w + 56 = Peak.value j m := by unfold mass Peak.value; rw [len,eq]
  have low := (Peak.bounded palette ok).1
  exact ⟨w,⟨h,by omega,by omega⟩,len,he⟩

/-- A tag stores just the parity and the prefix score modulo 63
in addition to the ordinary marked cut. -/
abbrev Tag := Badge × Nat × Nat

def tag (j : Nat) (w : Board) (i : Nat) (c : Badge) : Tag :=
  (c, i%2, (mass j (w.take i) % 63).toNat)

theorem rangeCut (palette : j = 2 ∨ j = 3) (h : Good j w)
    (x : At j w i c) (y : At j w k c)
    (lo : 25 ≤ i) (hi : i ≤ w.length) (hk : k ≤ w.length) (par : i%2=k%2) :
    mass j (w.take i) - mass j (w.take k) ≤ 62 := by
  have len := changeLen hi hk
  have odd := h.2.1
  have ok : Peak.ok j (splice w i k).length :=
    ⟨by unfold Peak.first; split <;> omega,by omega⟩
  have upper := (Peak.bounded palette ok).2
  have b := best palette (hybrid x y (by simp)) (by change 25 ≤ (splice w i k).length; omega)
  change mass j (splice w i k) + 56 ≤ Peak.value j (splice w i k).length at b
  rw [changeMass] at b
  have lower := h.2.2
  omega

theorem equal (palette : j = 2 ∨ j = 3) (h : Good j w)
    (x : At j w i c) (y : At j w k e)
    (li : 25 ≤ i) (lk : 25 ≤ k) (hi : i ≤ w.length) (hk : k ≤ w.length)
    (eq : tag j w i c = tag j w k e) :
    c = e ∧ i%2 = k%2 ∧ mass j (w.take i) = mass j (w.take k) := by
  obtain ⟨rfl,same⟩ := Prod.mk.inj eq
  obtain ⟨par,modEq⟩ := Prod.mk.inj same
  have left := rangeCut palette h x y li hi hk par
  have right := rangeCut palette h y x lk hk hi par.symm
  exact ⟨rfl,par,by omega⟩

/-- These entries cover every dense cut. There is no claim that every
entry corresponds to an actual critical board. -/
def size := 126 * Peak.codes

theorem tags (j : Nat) :
    ∃ xs : List Tag, xs.length ≤ size ∧
      ∀ w : Board, (rect 18 j).minimal w → ∀ i : Nat,
        (∃ u p, w.take i = u ++ [p] ∧ 12 ≤ pinCount p) →
        ∃ c, At j w i c ∧ tag j w i c ∈ xs := by
  obtain ⟨bs,len,cover⟩ := Peak.codeCount j
  obtain ⟨as,al,ah⟩ := CodeBook.product (List.range 2) (List.range 63)
  obtain ⟨xs,xl,xh⟩ := CodeBook.product bs as
  refine ⟨xs,?_,?_⟩
  · rw [xl,al,List.length_range,List.length_range,Nat.mul_comm,size]
    exact Nat.mul_le_mul_left 126 len
  rintro w h i ⟨u,p,eq,dense⟩
  have wEq : (u ++ [p]) ++ w.drop i = w := by rw [← eq,List.take_append_drop]
  obtain ⟨c,pc,mk,blank⟩ := mark (show (rect 18 j).minimal ((u ++ [p]) ++ w.drop i)
    from wEq.symm ▸ h)
  refine ⟨c,by unfold At; rw [eq]; exact mk,
    xh _ (cover _ ⟨_,_,mk,by rw [pc]; exact dense,blank⟩) _ (ah _ ?_ _ ?_)⟩
  · rw [List.mem_range]; omega
  · rw [List.mem_range]; omega

end Strip.Anchors
