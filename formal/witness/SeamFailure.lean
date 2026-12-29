import Strip.Exchange
import Strip.Fixed

/-!
# A six-row splice fails without a witness for the released seam pin

Width three, frame colour 1, permitted pin colours 0, 2 and 3. A dot
marks a free cell. The nine rows, in order, are

  3.2   ..3   0..   2.0   0.2   ..0   3.2   .0.   ...

Cuts after rows one and seven see the same prescription, prefix language
and restricted suffix language. Duplicating rows two through seven yields
a blocked board that stays blocked when the right pin of row seven is
released. Thus equality of the two ordinary languages in Exchange.Mark
after restricting the suffix to fit the seam does not suffice on its own.
The unrestricted suffix language in LocalPath is a different condition.
-/
namespace Strip.SeamFailure

open Grid Exchange ThreeRows

set_option maxHeartbeats 2000000

/-- 3.2, the common cut row. Digits in ThreeRows.pins are one plus
the colour, with zero for a free cell, least significant first. -/
def p : Pins 3 := pins 196
def a : Pins 3 := pins 256  -- ..3
def b : Pins 3 := pins 1    -- 0..
def c : Pins 3 := pins 67   -- 2.0
def d : Pins 3 := pins 193  -- 0.2
def e : Pins 3 := pins 64   -- ..0
def f : Pins 3 := pins 8    -- .0.
def g : Pins 3 := pins 0    -- ...

def block : Word 3 := [a,b,c,d,e,p]
def ending : Word 3 := [f,g]
def original : Word 3 := [p] ++ block ++ ending
def doubled : Word 3 := [p] ++ block ++ (block ++ ending)

/-- A concrete cut retains the two ordinary languages and omits the
witness rows used for releases in the cut. -/
def reduced (l r : Word 3) : Sets 3 :=
  ((rect 3 3).ends l, fun z => fit p z ∧ exits 3 r z)

-- Base-four codes, again read from the least significant digit.
private def front : Full 3 := full 35  -- 302
private def back : Full 3 := full 39   -- 312

private theorem alternatives {z : Full 3} (ok : fit p z) : z = front ∨ z = back := by
  have l : z 0 = 3 := ok.2 0 3 rfl
  have r : z 2 = 2 := ok.2 2 2 rfl
  have cl : z 0 ≠ z 1 := ok.1.2 0 1 rfl
  have cr : z 1 ≠ z 2 := ok.1.2 1 2 rfl
  have cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have middle : z 1 = 0 ∨ z 1 = 1 := by omega
  rcases middle with m | m
  · left
    funext i
    rcases cases3 i with rfl | rfl | rfl
    · exact l
    · exact m
    · exact r
  · right
    funext i
    rcases cases3 i with rfl | rfl | rfl
    · exact l
    · exact m
    · exact r

private theorem start {z : Full 3} (h : (rect 3 3).ends [p] z) : z = front := by
  rcases alternatives (fits (l := []) (p := p) h) with yes | no
  · exact yes
  · obtain ⟨x,init,y,edge,eq⟩ := h
    have same : y = z := eq
    rw [no] at same
    exact False.elim (edge.1 1 ((init 1).trans (congrFun same 1).symm))

/-- Starting in 302, the seven middle entries through the second
cut are forced to be 0, 1, 3, 1, 3, 1, 0. The three side entries
used in the argument are forced by their vertical neighbours and frame. -/
private theorem propagate {z : Full 3} (h : (rect 3 3).walk front block z) :
    z = front := by
  obtain ⟨u,A,v,B,w,C,x,D,y,E,t,P,last⟩ := h
  have aR : u 2 = 3 := A.2.2.2 2 3 rfl
  have bL : v 0 = 0 := B.2.2.2 0 0 rfl
  have cL : w 0 = 2 := C.2.2.2 0 2 rfl
  have cR : w 2 = 0 := C.2.2.2 2 0 rfl
  have dL : x 0 = 0 := D.2.2.2 0 0 rfl
  have dR : x 2 = 2 := D.2.2.2 2 2 rfl
  have eR : y 2 = 0 := E.2.2.2 2 0 rfl
  have pL : t 0 = 3 := P.2.2.2 0 3 rfl
  have pR : t 2 = 2 := P.2.2.2 2 2 rfl
  have aL : u 0 = 2 := only2 _ (exclude (B.1 0) bL)
    (A.2.2.1 0 (.inl rfl)) (Ne.symm (A.1 0))
  have aM : u 1 = 1 := only1 _ (Ne.symm (A.1 1))
    (exclude (Ne.symm (A.2.1 0 1 rfl)) aL) (exclude (A.2.1 1 2 rfl) aR)
  have bR : v 2 = 2 := only2 _ (exclude (C.1 2) cR)
    (B.2.2.1 2 (.inr rfl)) (exclude (Ne.symm (B.1 2)) aR)
  have bM : v 1 = 3 := only3 _ (exclude (Ne.symm (B.2.1 0 1 rfl)) bL)
    (exclude (Ne.symm (B.1 1)) aM) (exclude (B.2.1 1 2 rfl) bR)
  have cM : w 1 = 1 := only1 _ (exclude (C.2.1 1 2 rfl) cR)
    (exclude (Ne.symm (C.2.1 0 1 rfl)) cL) (exclude (Ne.symm (C.1 1)) bM)
  have dM : x 1 = 3 := only3 _ (exclude (Ne.symm (D.2.1 0 1 rfl)) dL)
    (exclude (Ne.symm (D.1 1)) cM) (exclude (D.2.1 1 2 rfl) dR)
  have eL : y 0 = 2 := only2 _ (exclude (Ne.symm (E.1 0)) dL)
    (E.2.2.1 0 (.inl rfl)) (exclude (P.1 0) pL)
  have eM : y 1 = 1 := only1 _ (exclude (E.2.1 1 2 rfl) eR)
    (exclude (Ne.symm (E.2.1 0 1 rfl)) eL) (exclude (Ne.symm (E.1 1)) dM)
  have pM : t 1 = 0 := only0 _ (exclude (Ne.symm (P.1 1)) eM)
    (exclude (P.2.1 1 2 rfl) pR) (exclude (Ne.symm (P.2.1 0 1 rfl)) pL)
  have eq : t = z := last
  rw [← eq]
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact pL
  · exact pM
  · exact pR

private theorem later {z : Full 3} (h : (rect 3 3).ends ([p] ++ block) z) :
    z = front := by
  obtain ⟨x,init,path⟩ := h
  obtain ⟨y,left,right⟩ := ((rect 3 3).walk_append [p] block x z).mp path
  rw [start ⟨x,init,left⟩] at right
  exact propagate right

private theorem blockedExit : ¬ exits 3 ending front := by
  rintro ⟨_,⟨u,F,_⟩,_⟩
  exact F.1 1 (F.2.2.2 1 0 rfl).symm

private theorem blocked : ¬ (rect 3 3).can original := by
  intro ok
  obtain ⟨z,left,right⟩ := (join 3 ([p] ++ block) ending).mp ok
  rw [later left] at right
  exact blockedExit right

/-- A row of the witness table has three slots, in column order.
The witness at a pin gives nine base-four rows for its release.
An empty slot represents an unpinned column and is never used. -/
private def lookup (data : List (List Nat)) (i : Fin 3) : List Nat :=
  data.getD i.val []

private theorem drops : Fixed.Safe 3 [] original := by
  change Fixed.Safe 3 [] [p,a,b,c,d,e,p,f,g]
  apply Fixed.step (lookup [[46, 59, 36, 14, 36, 14, 39, 50, 11], [], [11, 50, 36, 14, 36, 14, 39, 50, 11]])
  · decide +kernel
  apply Fixed.step (lookup [[], [], [35, 6, 56, 14, 36, 14, 39, 50, 11]])
  · decide +kernel
  apply Fixed.step (lookup [[35, 54, 35, 14, 36, 14, 39, 50, 11], [], []])
  · decide +kernel
  apply Fixed.step (lookup [[35, 54, 44, 11, 36, 14, 39, 50, 11], [], [35, 54, 8, 50, 36, 14, 39, 50, 11]])
  · decide +kernel
  apply Fixed.step (lookup [[35, 54, 44, 6, 35, 14, 39, 50, 11], [], [35, 54, 44, 6, 56, 14, 39, 50, 11]])
  · decide +kernel
  apply Fixed.step (lookup [[], [], [35, 54, 44, 6, 44, 50, 39, 50, 11]])
  · decide +kernel
  apply Fixed.step (lookup [[35, 54, 44, 6, 44, 6, 44, 50, 11], [], [35, 54, 44, 6, 44, 6, 59, 34, 59]])
  · decide +kernel
  apply Fixed.step (lookup [[], [35, 54, 44, 6, 44, 6, 35, 54, 11], []])
  · decide +kernel
  apply Fixed.step (lookup [[], [], []])
  · decide +kernel
  exact Fixed.done

/-- All twelve one-pin releases extend, with at most three pin colours. -/
theorem minimal : (rect 3 3).minimal original := by
  refine ⟨⟨[0,2,3],by decide,?_⟩,blocked,drops⟩
  rintro k ⟨row,mem,i,pin⟩
  apply in_palette _ pin
  change row ∈ [p,a,b,c,d,e,p,f,g] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem frontFirst : (rect 3 3).ends [p] front :=
  ⟨fun _ => 1,fun _ => rfl,front,edge (by decide +kernel),rfl⟩

private theorem frontLater : (rect 3 3).ends ([p] ++ block) front := by
  -- The complete rows 302, 213, 032, 210, 032, 210 and 302.
  refine ⟨fun _ => 1,fun _ => rfl,front,edge ?_,full 54,edge ?_,full 44,edge ?_,
    full 6,edge ?_,full 44,edge ?_,full 6,edge ?_,front,edge ?_,rfl⟩ <;> decide +kernel

private theorem backFits : fit p back := by
  unfold fit
  decide +kernel

private theorem backLater : exits 3 ending back :=
  Fixed.run (s := [50,8]) (by decide +kernel)

private theorem backFirst : exits 3 (block ++ ending) back :=
  Fixed.run (s := [50,36,14,36,14,39,50,8]) (by decide +kernel)

/-- Both prefix languages consist solely of 302. The two suffix
languages, when restricted to the pin letter, consist solely of 312. -/
theorem same : reduced [p] (block ++ ending) = reduced ([p] ++ block) ending := by
  apply Prod.ext
  · funext z
    apply propext
    change (rect 3 3).ends [p] z ↔ (rect 3 3).ends ([p] ++ block) z
    exact ⟨fun left => (start left).symm ▸ frontLater,
      fun right => (later right).symm ▸ frontFirst⟩
  · funext z
    apply propext
    change fit p z ∧ exits 3 (block ++ ending) z ↔ fit p z ∧ exits 3 ending z
    constructor
    · rintro ⟨ok,tail⟩
      rcases alternatives ok with rfl | rfl
      · exact False.elim (blocked ((join 3 [p] (block ++ ending)).mpr ⟨_,frontFirst,tail⟩))
      · exact ⟨backFits,backLater⟩
    · rintro ⟨ok,tail⟩
      rcases alternatives ok with rfl | rfl
      · exact False.elim (blockedExit tail)
      · exact ⟨backFits,backFirst⟩

private theorem doubledBlocked : ¬ (rect 3 3).can doubled := by
  intro ok
  obtain ⟨z,left,right⟩ := (join 3 ([p] ++ block) (block ++ ending)).mp ok
  rw [later left] at right
  exact blocked ((join 3 [p] (block ++ ending)).mpr ⟨_,frontFirst,right⟩)

/-- Clear the right pin of row seven in the fifteen-row board. -/
def cleared : Word 3 := [p,a,b,c,d,e,clearAt p 2] ++ (block ++ ending)

private theorem changeOne : (rect 3 3).one doubled cleared :=
  ⟨[p,a,b,c,d,e],block ++ ending,p,clearAt p 2,⟨2,2,rfl,fun _ => rfl⟩,rfl,rfl⟩

/-- The former pin sees 0 immediately above, 3 immediately below and 1
on the right frame. It therefore still takes 2. Any completion after
the release would also complete the doubled board. -/
private theorem clearedBlocked : ¬ (rect 3 3).can cleared := by
  let l : Word 3 := [p,a,b,c,d]
  let r : Word 3 := [b,c,d,e,p,f,g]
  intro ok
  obtain ⟨x,left,z,⟨u,E,v,P,w,A,path⟩,stop⟩ :=
    (join 3 l (e :: clearAt p 2 :: a :: r)).mp ok
  have above : u 2 = 0 := E.2.2.2 2 0 rfl
  have below : w 2 = 3 := A.2.2.2 2 3 rfl
  have forced : v 2 = 2 := only2 _ (exclude (Ne.symm (P.1 2)) above)
    (P.2.2.1 2 (.inr rfl)) (exclude (A.1 2) below)
  have restore : (rect 3 3).edge u p v := by
    refine ⟨P.1,P.2.1,P.2.2.1,?_⟩
    intro i k pin
    by_cases right : i = 2
    · subst i
      have eq : (2 : Fin 4) = k := Option.some.inj (show some 2 = some k from pin)
      exact forced.trans eq
    · apply P.2.2.2 i k
      rw [clearAt,if_neg right,pin]
  exact doubledBlocked ((join 3 l (e :: p :: a :: r)).mpr
    ⟨x,left,z,⟨u,E,v,restore,w,A,path⟩,stop⟩)

theorem failure : ¬ (rect 3 3).minimal doubled :=
  fun h => clearedBlocked (h.2.2 cleared changeOne)

/-- The negative example uses two cuts of one word, six rows apart.
Both have the same pin letter and the same pair of ordinary restricted
languages. The duplicated word is still within the budget. Its loss of
minimality is witnessed by the indicated single release. -/
theorem counterexample :
    original.length = 9 ∧ countWord original = 12 ∧
    block.length = 6 ∧ block = [a,b,c,d,e] ++ [p] ∧
    original = [p] ++ (block ++ ending) ∧ original = ([p] ++ block) ++ ending ∧
    (rect 3 3).minimal original ∧
    reduced [p] (block ++ ending) = reduced ([p] ++ block) ending ∧
    doubled = ([p] ++ block) ++ (block ++ ending) ∧ doubled.length = 15 ∧
    (rect 3 3).budget ((rect 3 3).seen doubled) ∧
    ¬ (rect 3 3).can doubled ∧ (rect 3 3).one doubled cleared ∧
    ¬ (rect 3 3).can cleared ∧ ¬ (rect 3 3).minimal doubled := by
  refine ⟨rfl,by decide +kernel,rfl,rfl,rfl,rfl,minimal,same,rfl,rfl,?_,
    doubledBlocked,changeOne,clearedBlocked,failure⟩
  obtain ⟨palette,len,cover⟩ := minimal.1
  refine ⟨palette,len,?_⟩
  rintro k ⟨row,mem,hk⟩
  apply cover
  refine ⟨row,?_,hk⟩
  simp only [doubled, original, List.mem_append] at mem ⊢
  rcases mem with first | mid | last
  · exact Or.inl first
  · exact Or.inl (.inr mid)
  · exact Or.inr last

end Strip.SeamFailure
