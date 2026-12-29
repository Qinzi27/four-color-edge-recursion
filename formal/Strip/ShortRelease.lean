import Strip.ChainPanel
import Strip.BandInsert

/-!
# Internal releases after replacing a clean panel

The shorter list of rows need not be a literal sublist of the old one.
For each side pin its two vertical neighbours must agree in colour,
even at a seam. The retained rows inherit this condition from the old
band. In the replacement it follows from the side swaps.

For each centre column we start with an actual exterior colouring that
omits this column in the panel. The release lemma fills that path from
its ends and changes the requested pin. No terminal colour is frozen by
the argument, and the centres of the retained rows are never edited.
-/
namespace Strip.ShortRelease

open Grid Prune Cells TurnRow ColourRun BandRelease ChainPanel
open BandInsert (Near Side classify)
set_option maxHeartbeats 2000000

variable {w u s : Board} {T : List (Cell 18)} {y N n m : Nat}
  {X Y : Panel} {α : Fin 4} {p : Phase}

/-- The old interval contains rows y+1 through y+N-2. -/
theorem original (B : Band w T y N) (D : Colours w T)
    (eq : w = u ++ rows X n ++ s) (start : u.length = y+1) (size : N = n+3) :
    ∀ k : Fin 6, ∃ g, Outside (u ++ rows X n ++ s) (C k) u.length (u.length+n) g := by
  intro k
  rw [← eq,show u.length+n = y+N-2 by omega,start]
  exact oldOutside B D (triple 6 k)

/-- In the neighbouring row both flanks are pins. Only a flank touching
a side frame must use the colour opposite to itself in the given pair. -/
private def Flanks (v : Board) (r : Nat) (k : Pos) (pair : Fin 4 × Fin 4) :=
  ∃ a b, Placed v (r,L k) a ∧ Placed v (r,R k) b ∧
    (k.val = 0 → a = pair.2) ∧ (k.val+1 = 6 → b = pair.1)

private theorem terminal {v : Board} {t r i z : Nat}
    (B : Band w T y N) (D : Colours w T)
    (inner : Inner y N t) (near : r+1=t ∨ t+1=r)
    (pin : w[t]? = some (row Y i))
    (same : v[z]? = w[r]?) (k : Pos) : Flanks v z k (Y i k) := by
  have lo := inner.1
  have hi := inner.2
  have lift {j : Fin 18} {d : Fin 4} (h : Placed w (r,j) d) : Placed v (z,j) d := by
    obtain ⟨q,loc',col⟩ := h
    exact ⟨q,same.trans loc',col⟩
  obtain ⟨l,h⟩ := ColourRun.flanks B (triple 6 k) (t:=r) (by omega) (by omega)
  refine ⟨_,_,lift (placed D l),lift (placed D h),?_,?_⟩
  · intro side
    have a := leftFrame B D (triple 6 k) inner (by simp only [triple]; omega)
    have b : right D (triple 6 k) t = (Y i k).2 :=
      D.proper.pin _ _ ⟨_,pin,rowR _ _ _⟩
    change left D (triple 6 k) r = _
    rw [← b]
    rcases near with e|e
    · rw [show r=t-1 by omega]; exact a.1
    · rw [← e]; exact a.2
  · intro side
    have a := rightFrame B D (triple 6 k) inner (by simp only [triple]; omega)
    have b : left D (triple 6 k) t = (Y i k).1 :=
      D.proper.pin _ _ ⟨_,pin,rowL _ _ _⟩
    change right D (triple 6 k) r = _
    rw [← b]
    rcases near with e|e
    · rw [show r=t-1 by omega]; exact a.1
    · rw [← e]; exact a.2

private theorem boundaries (B : Band w T y N) (D : Colours w T)
    (eq : w = u ++ rows X n ++ s) (start : u.length = y+1) (size : N = n+3)
    (same : Equivalent X Y n m) :
    (∀ k, Flanks (u ++ rows Y m ++ s) y k (Y 0 k)) ∧
    (∀ k, Flanks (u ++ rows Y m ++ s) (u.length+m+1) k (Y m k)) := by
  constructor
  · have pin : w[u.length]? = some (row Y 0) := by
      have e : X 0 = Y 0 := funext same.first
      have a := loc (n:=n) (t:=0) u s X (by omega)
      rw [Nat.add_zero] at a
      rw [eq,a]
      simp only [row,e]
    refine terminal (r:=y) B D (by unfold Inner; omega) (by omega) pin ?_
    rw [eq,List.append_assoc,List.append_assoc,
      List.getElem?_append_left (by omega : y < u.length),
      List.getElem?_append_left (by omega : y < u.length)]
  · have pin : w[u.length+n]? = some (row Y m) := by
      have e : X n = Y m := funext same.last
      rw [eq,loc u s X (Nat.le_refl n)]
      simp only [row,e]
    refine terminal (r:=u.length+n+1) B D (by unfold Inner; omega) (by omega) pin ?_
    rw [eq,List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,ChainPanel.length]
    rw [show u.length+m+1-(u.length+(m+1)) = 0 by omega,
        show u.length+n+1-(u.length+(n+1)) = 0 by omega]

private theorem vertical (start : u.length = y+1) (valid : Valid α p Y m)
    (up : ∀ k, Flanks (u ++ rows Y m ++ s) y k (Y 0 k))
    (low : ∀ k, Flanks (u ++ rows Y m ++ s) (u.length+m+1) k (Y m k))
    {i r : Nat} (hi : i ≤ m) (near : r+1 = u.length+i ∨ u.length+i+1 = r)
    (k : Pos) : Flanks (u ++ rows Y m ++ s) r k (Y i k) := by
  by_cases a : r < u.length
  · rw [show r=y by omega,show i=0 by omega]
    exact up k
  by_cases b : u.length+m < r
  · rw [show r=u.length+m+1 by omega,show i=m by omega]
    exact low k
  let j := r-u.length
  have read : (u ++ rows Y m ++ s)[r]? = some (row Y j) := by
    have h := loc (n:=m) (t:=j) u s Y (by unfold j; omega)
    rwa [show u.length+j = r by unfold j; omega] at h
  have e (side : k.val = 0 ∨ k.val+1 = 6) : Y j k = (Y i k).swap := by
    rcases near with a'|a'
    · have h := valid.sides j (by unfold j; omega) k side
      rwa [show j+1=i by unfold j; omega] at h
    · have h := valid.sides i (by omega) k side
      rw [show i+1=j by unfold j; omega] at h
      rw [h,Prod.swap_swap]
  refine ⟨_,_,⟨_,read,rowL _ _ _⟩,⟨_,read,rowR _ _ _⟩,?_,?_⟩
  · intro h; rw [e (.inl h)]; rfl
  · intro h; rw [e (.inr h)]; rfl

private theorem clear (a : 0 < u.length) (b : 0 < s.length) (Y : Panel) (m : Nat) (k : Pos) :
    Clear (u ++ rows Y m ++ s) (C k) u.length (u.length+m) := by
  intro t lo hi
  have read := loc (n:=m) (t:=t-u.length) u s Y (by omega)
  rw [Nat.add_sub_of_le lo] at read
  refine ⟨⟨⟨_,read⟩,?_⟩,?_⟩
  · rintro ⟨d,r,e,col⟩
    have eq := Option.some.inj (e.symm.trans read)
    subst r
    simp at col
  · simp only [Border,List.length_append,ChainPanel.length,C,triple]
    omega

/-- Every non-central neighbour of a flank inside the panel is another
pin. The two vertical neighbours come from the argument above. -/
private theorem arm {t : Nat} {k : Pos} {j : Fin 18} {d e : Fin 4}
    (a : 0 < u.length) (b : 0 < s.length)
    (no : ¬ (rect 18 3).can (u ++ rows Y m ++ s))
    (absent : ∀ x, ¬ Placed (u ++ rows Y m ++ s) x α)
    (outside : ∃ g, Outside (u ++ rows Y m ++ s) (C k) u.length (u.length+m) g)
    (pin : Placed (u ++ rows Y m ++ s) (t,j) d) (lo : u.length ≤ t) (hi : t ≤ u.length+m)
    (flank : j = L k ∨ j = R k)
    (adjacent : ∀ r, r+1=t ∨ t+1=r → ∃ c, Placed (u ++ rows Y m ++ s) (r,j) c ∧
      (Side j → c=e)) :
    ∃ f, Good (u ++ rows Y m ++ s) (t,j) f := by
  have hor {i : Fin 18} (near : Near j i) (other : i ≠ C k) :
      ¬Side j ∧ Marked (u ++ rows Y m ++ s) (t,i) := by
    have read := loc (n:=m) (t:=t-u.length) u s Y (by omega)
    rw [Nat.add_sub_of_le lo] at read
    have off : ¬ Side j ∧ i.val%3 ≠ 1 := by
      simp only [Side,Near,ne_eq,Fin.ext_iff,L,C,R,triple] at *
      omega
    refine ⟨off.1,?_⟩
    obtain ⟨l,rfl|rfl|rfl⟩ := cols i
    · exact ⟨_,_,read,rowL _ _ _⟩
    · have bad := off.2
      simp only [C,triple] at bad
      omega
    · exact ⟨_,_,read,rowR _ _ _⟩
  have adj : Touch (t,C k) (t,j) := by
    rcases flank with rfl|rfl
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inl (.inr ⟨rfl,rfl⟩)
  obtain ⟨g,ok⟩ := outside
  suffices room : ∃ z, Spare (u ++ rows Y m ++ s) (t,C k) (t,j) d z by
    obtain ⟨_,sp⟩ := room
    obtain ⟨f,good,_⟩ := release no ok (clear a b Y m k) lo hi adj pin sp
    exact ⟨f,good⟩
  apply spare absent pin
  · rintro ⟨r,i⟩ _ step ne
    rcases classify step with ⟨rfl,near⟩|⟨rfl,near⟩
    · exact (hor near (fun eq => ne (by rw [eq]))).2
    · obtain ⟨c,mark,_⟩ := adjacent _ (by omega)
      exact ⟨c,mark⟩
  · intro rim
    have side : Side j := by
      simp only [Border,List.length_append,ChainPanel.length] at rim
      unfold Side
      omega
    refine ⟨e,?_⟩
    rintro ⟨r,i⟩ _ step ne
    rcases classify step with ⟨rfl,near⟩|⟨rfl,near⟩
    · exact False.elim ((hor near (fun eq => ne (by rw [eq]))).1 side)
    · obtain ⟨c,mark,same⟩ := adjacent _ (by omega)
      exact same side ▸ mark

/-- All pins in the new panel have release witnesses, including those
in its first and last rows. The proof also covers a one-row panel. -/
theorem internal (B : Band w T y N) (D : Colours w T)
    (eq : w = u ++ rows X n ++ s) (start : u.length = y+1) (size : N = n+3)
    (valid : Valid α p Y m) (same : Equivalent X Y n m)
    (absent : ∀ x, ¬ Placed (u ++ rows Y m ++ s) x α)
    (no : ¬ (rect 18 3).can (u ++ rows Y m ++ s))
    (outside : ∀ k : Fin 6, ∃ g, Outside (u ++ rows Y m ++ s) (C k) u.length (u.length+m) g) :
    ∀ x d, Placed (u ++ rows Y m ++ s) x d → u.length ≤ x.1 → x.1 ≤ u.length+m →
      ∃ f, Good (u ++ rows Y m ++ s) x f := by
  have fit := B.run.1
  rw [eq,List.length_append,List.length_append,ChainPanel.length] at fit
  have a : 0 < u.length := by omega
  have b : 0 < s.length := by omega
  obtain ⟨upper,lower⟩ := boundaries B D eq start size same
  rintro ⟨t,j⟩ d pin lo hi
  simp only at lo hi
  let i := t-u.length
  have neighbours (r : Nat) (near : r+1=t ∨ t+1=r) (k : Pos) :
      Flanks (u ++ rows Y m ++ s) r k (Y i k) :=
    vertical start valid upper lower (by unfold i; omega) (by unfold i; omega) k
  obtain ⟨k,rfl|rfl|rfl⟩ := cols j
  · refine arm (e:=(Y i k).2) a b no absent (outside k) pin lo hi (.inl rfl) ?_
    intro r near
    obtain ⟨_,_,l,_,frame,_⟩ := neighbours r near k
    exact ⟨_,l,fun side => frame (by simp only [Side,L,triple] at side; omega)⟩
  · exact False.elim ((clear a b Y m k t lo hi).1.2 ⟨d,pin⟩)
  · refine arm (e:=(Y i k).1) a b no absent (outside k) pin lo hi (.inr rfl) ?_
    intro r near
    obtain ⟨_,_,_,h,_,frame⟩ := neighbours r near k
    exact ⟨_,h,fun side => frame (by simp only [Side,R,triple] at side; omega)⟩

end Strip.ShortRelease
