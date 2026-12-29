import Strip.ShortRows
import Strip.BandRelease

/-!
# Internal releases after contracting fifteen rows to thirteen

Omit the new centre path of the chosen group. All other groups are
coloured by transferring the configurations of the corresponding
old paths, independently and with fixed actual terminals.
-/
namespace Strip.ShortRelease

open Grid Prune Cells Core ColourRun Truncate ShortWord ShortChain ShortTransfer
  TurnRow ShortRows BandRelease

set_option maxHeartbeats 2200000

variable {w u t v : List Row} {T : List (Cell 18)} {D : Colours w T}
  {y s r : Nat} {k : Nat → Nat} {i j : Pos} {a : Fin 18}

def oldRow (y r : Nat) : Nat := if r ≤ y then r else r+2
def middle (y r : Nat) : Prop := y < r ∧ r ≤ y+13
instance (y r : Nat) : Decidable (middle y r) := by unfold middle; infer_instance
def src (y : Nat) (k : Nat → Nat) (r : Nat) (i : Pos) : Nat :=
  if middle y r then y+1+pick (k i.val) (r-(y+1)) else oldRow y r

def ltr (D : Colours w T) (y : Nat) (k : Nat → Nat) (i : Pos) : Column :=
  west D y i.val ∘ pick (k i.val)
def rtr (D : Colours w T) (y : Nat) (k : Nat → Nat) (i : Pos) : Column :=
  east D y i.val ∘ pick (k i.val)

structure Data (D : Colours w T) (y : Nat) (k : Nat → Nat) (v : List Row) : Prop where
  band : Band w T y 17
  word : Word (k:=6) D y 17
  short : Shortens D y k
  len : v.length + 2 = w.length
  outer : ∀ r, ¬middle y r → v[r]? = w[oldRow y r]?
  inner : ∀ s, s ≤ 12 → v[y+1+s]? = some (line (ltr D y k) (rtr D y k) s)

theorem data (B : Band w T y 17) (W : Word (k:=6) D y 17)
    (K : Shortens D y k) (eq : w = u ++ before D y ++ t) (len : u.length = y+1) :
    Data D y k (u ++ after D y k ++ t) := by
  have a : (before D y).length = 15 := size _ _ _
  have b : (after D y k).length = 13 := size _ _ _
  refine ⟨B,W,K,?_,?_,?_⟩
  · have l := congrArg List.length eq
    simp only [List.length_append,a,b] at l ⊢
    omega
  · intro r outside
    have h := congrArg (fun z : List Row => z[oldRow y r]?) eq
    simp only at h
    rw [h,List.append_assoc,List.append_assoc]
    unfold oldRow
    split
    · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    · unfold middle at outside
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      rw [show r-u.length-(after D y k).length =
        r+2-u.length-(before D y).length by omega]
  · intro s low
    rw [List.append_assoc,List.getElem?_append_right (by omega),
      show y+1+s-u.length=s by omega,List.getElem?_append_left (by omega)]
    exact atRow (n:=12) _ _ low

private theorem posEq (i : Pos) : ShortPhysical.pos i.val = i :=
  Fin.ext (by simp only [ShortPhysical.pos]; omega)

private theorem middleAt (h : s ≤ 12) : middle y (y+1+s) := by unfold middle; omega

private theorem splitMid (h : middle y r) : ∃ s, s ≤ 12 ∧ r = y+1+s := by
  unfold middle at h
  exact ⟨r-(y+1),by omega,by omega⟩

private theorem inSrc (h : s ≤ 12) :
    src y k (y+1+s) i = y+1+pick (k i.val) s := by
  rw [src,if_pos (middleAt h),Nat.add_sub_cancel_left]

private theorem fromL (h : s ≤ 12) :
    ltr D y k i s = D.letter (src y k (y+1+s) i,L i) := by
  simp only [ltr,Function.comp_apply,west,posEq,left,L,inSrc h]

private theorem fromR (h : s ≤ 12) :
    rtr D y k i s = D.letter (src y k (y+1+s) i,R i) := by
  simp only [rtr,Function.comp_apply,east,posEq,right,R,inSrc h]

def flank (i : Pos) (a : Fin 18) := a = L i ∨ a = R i

variable (H : Data D y k v)

include H in
private theorem height : y+15 ≤ v.length := by
  have big := H.band.run.1
  have eq := H.len
  omega

private theorem domain (lo : y ≤ r) (hi : r ≤ y+14) :
    y ≤ src y k r i ∧ src y k r i ≤ y+16 := by
  by_cases m : middle y r
  · obtain ⟨s,hs,rfl⟩ := splitMid m
    have a := (pick_bounds (k i.val) s hs).1
    rw [inSrc hs]
    omega
  · rw [src,if_neg m]
    unfold oldRow
    split <;> omega

include H in
private theorem sourcePin (lo : y ≤ r) (hi : r ≤ y+14) (f : flank i a) :
    Placed w (src y k r i,a) (D.letter (src y k r i,a)) := by
  obtain ⟨m,n⟩ := domain (k:=k) (i:=i) lo hi
  obtain ⟨l,b⟩ := H.word.actual _ m (by omega) i
  rcases f with rfl|rfl
  · exact l
  · exact b

include H in
theorem pin (lo : y ≤ r) (hi : r ≤ y+14) (f : flank i a) :
    Placed v (r,a) (D.letter (src y k r i,a)) := by
  by_cases m : middle y r
  · obtain ⟨s,hs,rfl⟩ := splitMid m
    refine ⟨_,H.inner s hs,?_⟩
    rcases f with rfl|rfl
    · exact (lineL _ _ _ _).trans (congrArg some (fromL hs))
    · exact (lineR _ _ _ _).trans (congrArg some (fromR hs))
  · obtain ⟨b,hp,col⟩ := sourcePin H lo hi f
    simp only [src,if_neg m] at hp
    exact ⟨b,(H.outer _ m).trans hp,col⟩

include H in
theorem clear (i : Pos) : Clear v (C i) (y+1) (y+13) := by
  intro r lo hi
  obtain ⟨s,hs,rfl⟩ := splitMid (y:=y) (r:=r) ⟨lo,hi⟩
  refine ⟨⟨⟨_,H.inner s hs⟩,?_⟩,?_⟩
  · rintro ⟨d,l,loc,mark⟩
    have e := Option.some.inj (loc.symm.trans (H.inner s hs))
    subst l
    simp only [lineC] at mark
    contradiction
  · have big := height H
    simp only [Border,C,triple]
    omega

include H in
theorem unused (p : Cell 18) : ¬ Placed v p D.alpha := by
  obtain ⟨r,a⟩ := p
  intro mark
  by_cases m : middle y r
  · obtain ⟨i,e⟩ := cols a
    have side : flank i a := by
      rcases e with l|c|b
      · exact .inl l
      · subst a
        exact False.elim ((clear H i r m.1 m.2).1.2 ⟨_,mark⟩)
      · exact .inr b
    have lo := Nat.le_of_lt m.1
    have hi : r ≤ y+14 := Nat.le.step m.2
    have diff := avoid D ⟨_,sourcePin H lo hi side⟩
    exact diff (Colouring.unique (pin H lo hi side) mark)
  · obtain ⟨b,loc,col⟩ := mark
    exact D.unused (oldRow y r,a) ⟨b,(H.outer r m).symm.trans loc,col⟩

private theorem horizontal {b : Fin 18} (f : flank i a)
    (step : a.val+1 = b.val ∨ b.val+1 = a.val) (ne : b ≠ C i) :
    (∃ j : Pos, flank j b) ∧ ¬ (a.val = 0 ∨ a.val+1 = 18) := by
  obtain ⟨j,e⟩ := cols b
  have h : flank j b := by
    rcases e with l|c|r
    · exact .inl l
    · subst b
      simp only [flank,L,R,C,triple,ne_eq,Fin.ext_iff] at f step ne
      omega
    · exact .inr r
  refine ⟨⟨j,h⟩,?_⟩
  simp only [flank,L,R,C,triple,ne_eq,Fin.ext_iff] at f step ne ⊢
  omega

include H in
theorem room {d : Colour} (m : middle y r) (f : flank i a) (h : Placed v (r,a) d) :
    ∃ z, Spare v (r,C i) (r,a) d z := by
  have high := height H
  unfold middle at m
  apply spare (unused H) h
  · rintro ⟨s,b⟩ _ adj ne
    simp only [Touch,Forward,ne_eq,Prod.mk.injEq] at adj ne
    by_cases same : s = r
    · subst s
      obtain ⟨⟨j,bf⟩,_⟩ := horizontal (b:=b) f (by omega) (by omega)
      exact ⟨_,pin H (r:=r) (by omega) (by omega) bf⟩
    · have eq : b = a := by omega
      subst b
      exact ⟨_,pin H (r:=s) (by omega) (by omega) f⟩
  · intro edge
    simp only [Border] at edge
    have side : a.val = 0 ∨ a.val+1 = 18 := by omega
    refine ⟨D.letter (src y k (r+1) i,a),?_⟩
    rintro ⟨s,b⟩ _ adj ne
    simp only [Touch,Forward,ne_eq,Prod.mk.injEq] at adj ne
    by_cases same : s = r
    · subst s
      exact False.elim ((horizontal (b:=b) f (by omega) (by omega)).2 side)
    have eq : b = a := by omega
    subst b
    by_cases top : s = r-1
    · subst s
      have e : D.letter (src y k (r-1) i,a) = D.letter (src y k (r+1) i,a) :=
        ShortRows.rim H.band H.word H.short i a side f r m.1 m.2
      rw [← e]
      exact pin H (by omega) (by omega) f
    · rw [show s=r+1 by omega]
      exact pin H (by omega) (by omega) f

variable {g : Cell 18 → Colour} {h : Pos → Column}

include H in
private theorem oldFits (ok : Outside w (C j) (y+1) (y+15) g) (ne : i ≠ j) :
    Can 14 (west D y i.val) (east D y i.val) (g (y,C i)) (g (y+16,C i)) := by
  have neC : C i ≠ C j := by
    simp only [ne_eq,Fin.ext_iff,C,triple] at ne ⊢
    omega
  have ht := H.band.run.1
  have here (u : Nat) (hi : u ≤ y+16) (a : Fin 18) : Here w (u,a) :=
    ⟨_,List.getElem?_eq_getElem (by simp only; omega)⟩
  have valid (u : Nat) (a : Fin 18) (diff : a ≠ C j) :
      ¬Line (C j) (y+1) (y+15) (u,a) := fun e => diff e.2.2
  have next (u : Nat) (hi : u < y+16) : g (u,C i) ≠ g (u+1,C i) :=
    ok.edge _ _ (here _ (by omega) _) (here _ (by omega) _)
      (valid _ _ neC) (valid _ _ neC) (.inl (.inl ⟨rfl,rfl⟩))
  refine ⟨fun s => g (y+1+s,C i),next _ (by omega),next _ (by omega),
    fun s lt => next _ (by omega),?_⟩
  intro u le
  obtain ⟨l,r⟩ := H.word.actual (y+1+u) (by omega) (by omega) i
  have dl : L i ≠ C j := by simp only [ne_eq,Fin.ext_iff,L,C,triple]; omega
  have dr : R i ≠ C j := by simp only [ne_eq,Fin.ext_iff,R,C,triple]; omega
  have x := ok.edge _ _ (here (y+1+u) (by omega) _) (Cost.here l)
    (valid _ _ neC) (valid _ _ dl) (.inr (.inr ⟨rfl,rfl⟩))
  have z := ok.edge _ _ (here (y+1+u) (by omega) _) (Cost.here r)
    (valid _ _ neC) (valid _ _ dr) (.inl (.inr ⟨rfl,rfl⟩))
  rw [ok.pin _ _ l] at x
  rw [ok.pin _ _ r] at z
  simp only [west,east,posEq]
  exact ⟨x,z⟩

def Paths (D : Colours w T) (y : Nat) (k : Nat → Nat)
    (j : Pos) (g : Cell 18 → Colour) (h : Pos → Column) : Prop :=
  ∀ i, i ≠ j → Fits 12 (ltr D y k i) (rtr D y k i) (h i) (g (y,C i)) (g (y+16,C i))

include H in
private theorem obtainPaths (ok : Outside w (C j) (y+1) (y+15) g) :
    ∃ h, Paths D y k j g h := by
  classical
  have one (i : Pos) (ne : i ≠ j) :=
    (H.short.2.2.2.1 _ i.isLt _ _).mp (oldFits H ok ne)
  let f : Pos → Column := fun i => if ne : i ≠ j then Classical.choose (one i ne)
    else fun _ => 0
  refine ⟨f,?_⟩
  intro i ne
  unfold f
  rw [dif_pos ne]
  exact Classical.choose_spec (one i ne)

def combined (D : Colours w T) (y : Nat) (k : Nat → Nat) (g : Cell 18 → Colour)
    (h : Pos → Column) (x : Cell 18) : Colour :=
  if middle y x.1 then
    put (fun i => ltr D y k i (x.1-(y+1))) (fun i => h i (x.1-(y+1)))
      (fun i => rtr D y k i (x.1-(y+1))) x.2
  else g (oldRow y x.1,x.2)

private theorem toL (le : s ≤ 12) :
    combined D y k g h (y+1+s,L i) = ltr D y k i s := by
  simp only [combined,if_pos (middleAt le),Nat.add_sub_cancel_left,putL]

private theorem toR (le : s ≤ 12) :
    combined D y k g h (y+1+s,R i) = rtr D y k i s := by
  simp only [combined,if_pos (middleAt le),Nat.add_sub_cancel_left,putR]

private theorem toC (le : s ≤ 12) :
    combined D y k g h (y+1+s,C i) = h i s := by
  simp only [combined,if_pos (middleAt le),Nat.add_sub_cancel_left,putC]

private theorem outside (m : ¬ middle y r) :
    combined D y k g h (r,a) = g (oldRow y r,a) := by simp [combined,m]

private theorem notLine (m : ¬ middle y r) :
    ¬Line (C j) (y+1) (y+15) (oldRow y r,a) := by
  unfold middle at m
  simp only [Line,oldRow]
  split <;> omega

include H in
private theorem real (m : ¬ middle y r) (x : Here v (r,a)) :
    Here w (oldRow y r,a) := by
  obtain ⟨b,loc⟩ := x
  exact ⟨b,(H.outer r m).symm.trans loc⟩

include H in
private theorem agreement (ok : Outside w (C j) (y+1) (y+15) g)
    {d : Colour} (mark : Placed v (r,a) d) :
    combined D y k g h (r,a) = d := by
  by_cases m : middle y r
  · obtain ⟨s,le,rfl⟩ := splitMid m
    obtain ⟨b,loc,col⟩ := mark
    have eq := Option.some.inj (loc.symm.trans (H.inner s le))
    subst b
    obtain ⟨i,l|c|f⟩ := cols a
    · subst a
      rw [toL le]
      exact Option.some.inj ((lineL _ _ _ _).symm.trans col)
    · subst a
      simp only [lineC] at col
      contradiction
    · subst a
      rw [toR le]
      exact Option.some.inj ((lineR _ _ _ _).symm.trans col)
  · rw [outside m]
    obtain ⟨b,loc,col⟩ := mark
    exact ok.pin _ d ⟨b,(H.outer r m).symm.trans loc,col⟩

include H in
private theorem border (ok : Outside w (C j) (y+1) (y+15) g)
    (x : Here v (r,a)) (side : Border v (r,a)) :
    combined D y k g h (r,a) ≠ 1 := by
  have high := height H
  simp only [Border] at side
  by_cases m : middle y r
  · obtain ⟨s,le,rfl⟩ := splitMid m
    have z := (properties H.word H.short).frame s le
    rcases (show a = L 0 ∨ a = R 5 by
      simp only [Fin.ext_iff,L,R,triple]; omega) with e|e
    · subst a
      rw [toL le]
      exact z.1
    · subst a
      rw [toR le]
      exact z.2
  · rw [outside m]
    apply ok.border _ (real H m x)
    have l := H.len
    unfold middle at m
    simp only [Border,oldRow]
    split <;> omega

private theorem live (m : middle y r)
    (valid : ¬Line (C j) (y+1) (y+13) (r,C i)) : i ≠ j := by
  rintro rfl
  exact valid ⟨m.1,m.2,rfl⟩

include H in
private theorem horiz (ok : Outside w (C j) (y+1) (y+15) g)
    (paths : Paths D y k j g h) {b : Fin 18}
    (x : Here v (r,a)) (z : Here v (r,b))
    (xa : ¬Line (C j) (y+1) (y+13) (r,a))
    (zb : ¬Line (C j) (y+1) (y+13) (r,b)) (next : a.val+1=b.val) :
    combined D y k g h (r,a) ≠ combined D y k g h (r,b) := by
  by_cases m : middle y r
  · obtain ⟨s,le,rfl⟩ := splitMid m
    obtain ⟨i,e|e|e⟩ := cols a
    · subst a
      have eq : b = C i := Fin.ext next.symm
      subst b
      rw [toL le,toC le]
      exact Ne.symm (((paths i (live m zb)).2.2.2 s le).1)
    · subst a
      have eq : b = R i := Fin.ext next.symm
      subst b
      rw [toC le,toR le]
      exact ((paths i (live m xa)).2.2.2 s le).2
    · subst a
      have hi : i.val+1 < 6 := by simp only [R,triple] at next; omega
      let u : Pos := ⟨i.val+1,hi⟩
      have eq : b = L u := by
        apply Fin.ext
        simp only [R,L,triple,u] at next ⊢
        omega
      subst b
      rw [toR le,toL le]
      exact (properties H.word H.short).across i u rfl s le
  · rw [outside m,outside m]
    exact ok.edge _ _ (real H m x) (real H m z) (notLine m) (notLine m)
      (.inl (.inr ⟨rfl,next⟩))

include H in
private theorem atTop (ok : Outside w (C j) (y+1) (y+15) g)
    (paths : Paths D y k j g h)
    (skip : ¬Line (C j) (y+1) (y+13) (y+1,a)) :
    combined D y k g h (y,a) ≠ combined D y k g h (y+1,a) := by
  have old : combined D y k g h (y,a) = g (y,a) := by
    simp [combined,middle,oldRow]
  rw [old]
  obtain ⟨i,e|e|e⟩ := cols a
  · subst a
    have l := (H.word.actual y (by omega) (by omega) i).1
    rw [ok.pin (y,L i) _ l,toL (s:=0) (by decide)]
    simp only [ltr,Function.comp_apply,west,posEq,start,Nat.add_zero]
    exact (H.word.along y (by omega) (by omega) i).1
  · subst a
    rw [toC (s:=0) (by decide)]
    exact (paths i (live (middleAt (s:=0) (by decide)) skip)).1
  · subst a
    have z := (H.word.actual y (by omega) (by omega) i).2
    rw [ok.pin (y,R i) _ z,toR (s:=0) (by decide)]
    simp only [rtr,Function.comp_apply,east,posEq,start,Nat.add_zero]
    exact (H.word.along y (by omega) (by omega) i).2

include H in
private theorem atBottom (ok : Outside w (C j) (y+1) (y+15) g)
    (paths : Paths D y k j g h)
    (skip : ¬Line (C j) (y+1) (y+13) (y+13,a)) :
    combined D y k g h (y+13,a) ≠ combined D y k g h (y+14,a) := by
  have old : combined D y k g h (y+14,a) = g (y+16,a) := by
    rw [outside (by unfold middle; omega),oldRow,if_neg (by omega)]
  rw [old]
  obtain ⟨i,e|e|e⟩ := cols a
  · subst a
    have l := (H.word.actual (y+16) (by omega) (by omega) i).1
    rw [ok.pin (y+16,L i) _ l,toL (s:=12) (by decide)]
    simp only [ltr,Function.comp_apply,west,posEq,finish _ (H.short.1 _ i.isLt)]
    exact (H.word.along (y+15) (by omega) (by omega) i).1
  · subst a
    rw [toC (s:=12) (by decide)]
    exact (paths i (live (middleAt (s:=12) (by decide)) skip)).2.1
  · subst a
    have z := (H.word.actual (y+16) (by omega) (by omega) i).2
    rw [ok.pin (y+16,R i) _ z,toR (s:=12) (by decide)]
    simp only [rtr,Function.comp_apply,east,posEq,finish _ (H.short.1 _ i.isLt)]
    exact (H.word.along (y+15) (by omega) (by omega) i).2

include H in
private theorem vert (ok : Outside w (C j) (y+1) (y+15) g)
    (paths : Paths D y k j g h) (x : Here v (r,a)) (z : Here v (r+1,a))
    (xa : ¬Line (C j) (y+1) (y+13) (r,a))
    (zb : ¬Line (C j) (y+1) (y+13) (r+1,a)) :
    combined D y k g h (r,a) ≠ combined D y k g h (r+1,a) := by
  by_cases top : r=y
  · subst r; exact atTop H ok paths zb
  by_cases bot : r=y+13
  · subst r; exact atBottom H ok paths xa
  by_cases inside : middle y r
  · obtain ⟨s,le,rfl⟩ := splitMid inside
    have lt : s < 12 := by omega
    have along := (properties H.word H.short).along
    rw [Nat.add_assoc (y+1) s 1]
    obtain ⟨i,e|e|e⟩ := cols a
    · subst a
      rw [toL le,toL (s:=s+1) (by omega)]
      exact (along i s lt).1
    · subst a
      rw [toC le,toC (s:=s+1) (by omega)]
      exact (paths i (live inside xa)).2.2.1 s lt
    · subst a
      rw [toR le,toR (s:=s+1) (by omega)]
      exact (along i s lt).2
  · have outside' : ¬middle y (r+1) := by unfold middle at *; omega
    have move : oldRow y r+1 = oldRow y (r+1) := by
      unfold oldRow
      split <;> split <;> omega
    rw [outside inside,outside outside']
    exact ok.edge _ _ (real H inside x) (real H outside' z)
      (notLine inside) (notLine outside') (.inl (.inl ⟨move,rfl⟩))

include H in
theorem transported (ok : Outside w (C j) (y+1) (y+15) g)
    (paths : Paths D y k j g h) :
    Outside v (C j) (y+1) (y+13) (combined D y k g h) := by
  have step (p q : Cell 18) (x : Here v p) (z : Here v q)
      (xa : ¬Line (C j) (y+1) (y+13) p) (zb : ¬Line (C j) (y+1) (y+13) q)
      (adj : Forward p q) : combined D y k g h p ≠ combined D y k g h q := by
    obtain ⟨r,a⟩ := p
    obtain ⟨s,b⟩ := q
    simp only [Forward] at adj
    rcases adj with ⟨rfl,rfl⟩|⟨rfl,near⟩
    · exact vert H ok paths x z xa zb
    · exact horiz H ok paths x z xa zb near
  refine ⟨fun _ _ mark => agreement H ok mark,fun _ here side => border H ok here side,?_⟩
  rintro p q x z xa zb (adj|adj)
  · exact step p q x z xa zb adj
  · exact Ne.symm (step q p z x zb xa adj)

include H in
/-- The old and new terminal rows may contain prescribed centres.
All exterior values, including both terminal rows, come from a
genuine old colouring with the selected centre path omitted. -/
theorem exterior (i : Pos) : ∃ g, Outside v (C i) (y+1) (y+13) g := by
  obtain ⟨g,ok⟩ := oldOutside H.band D (triple 6 i)
  have outside : Outside w (C i) (y+1) (y+15) g := by
    rw [show y+15=y+17-2 by omega]
    exact ok
  obtain ⟨h,paths⟩ := obtainPaths H outside
  exact ⟨_,transported H outside paths⟩

include H in
theorem letterRelease (no : ¬ (rect 18 3).can v)
    {d : Colour} (m : middle y r) (mark : Placed v (r,a) d) :
    ∃ f, Good v (r,a) f := by
  obtain ⟨i,e⟩ := cols a
  have side : flank i a := by
    rcases e with l|c|z
    · exact .inl l
    · subst a
      exact False.elim ((clear H i r m.1 m.2).1.2 ⟨_,mark⟩)
    · exact .inr z
  have adj : Touch (r,C i) (r,a) := by
    rcases side with rfl|rfl
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inl (.inr ⟨rfl,rfl⟩)
  obtain ⟨g,ok⟩ := exterior H i
  obtain ⟨z,spare⟩ := room H m side mark
  obtain ⟨f,good,_⟩ := release no ok (clear H i) m.1 m.2 adj mark spare
  exact ⟨f,good⟩

/-- Every one of the 13 × 12 internal pin releases on the edited board
has a complete cell colouring. No extremal claim on w is required. -/
theorem internal (B : Band w T y 17) (W : Word (k:=6) D y 17)
    (K : Shortens D y k) (eq : w = u ++ before D y ++ t) (len : u.length = y+1)
    (no : ¬ (rect 18 3).can (u ++ after D y k ++ t)) :
    ∀ p a, Placed (u ++ after D y k ++ t) p a → y < p.1 → p.1 ≤ y+13 →
      ∃ g, Good (u ++ after D y k ++ t) p g := by
  rintro ⟨r,i⟩ d mark lo hi
  exact letterRelease (data B W K eq len) no ⟨lo,hi⟩ mark

end Strip.ShortRelease
