import Strip.ShortChain
import Strip.ShortPhysical

/-!
# Endpoint preservation on the fifteen-to-thirteen row edit

All tests on the old and shortened words use normalized colours. The
actual path statements are in the original board's colours, so they
apply to arbitrary external release witnesses without recoding the
endpoints. The two side groups use their adjacent group's selection.
-/

namespace Strip.ShortTransfer

open Grid Prune ColourRun Truncate ShortWord ShortPhysical ShortChain

set_option maxHeartbeats 2000000

variable {l r : Letters} {p : Nat → Bool} {i j a b c d : Nat}

private theorem ofGroups {P : Nat → Prop} (h : groups P) (hi : i < 6) : P i := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  obtain ⟨v,w,x,y,z,t⟩ := h
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem oldStep (old : input l r p) (hi : i < 6) (t : Nat) (lt : t < 14) :
    step l r p i t t (t+1) := by
  have h := fromAll old.2.2.2 lt
  exact ofGroups (P := fun i => step l r p i t t (t+1)) h.1 hi

private theorem oldPair (old : input l r p) (hi : i < 6) (t : Nat) (le : t ≤ 14) :
    get l t i ≠ 3 ∧ get r t i ≠ 3 ∧ get l t i ≠ get r t i := by
  have h := fromAll (i:=t) old.2.2.1 (by omega)
  exact ofGroups (P := fun i => get l t i ≠ 3 ∧ get r t i ≠ 3 ∧ get l t i ≠ get r t i)
    h.1 hi

private theorem sideOk (old : input l r p) (side : i = 0 ∨ i = 5) (c : Nat) :
    ok l r p i c := by
  have fixedSide : fixed l r i 14 := by
    intro t lt
    obtain ⟨_,a,b⟩ := fromAll old.2.2.2 lt
    rcases side with rfl|rfl <;> assumption
  refine ⟨allOf ?_,fun _ => allOf fixedSide⟩
  intro t lt
  have sw := stable fixedSide c t lt
  have diff := (oldPair old (i:=i) (by omega) _ (pick_bounds c t (by omega)).1).2.2
  exact ⟨fun e => diff (e.trans sw.2.symm),fun e => diff (sw.1.trans e.symm),fun _ => sw⟩

def chooseAt (a b c d i : Nat) :=
  if i ≤ 1 then a else if i = 2 then b else if i = 3 then c else d

theorem selected (old : input l r p) (h : Together l r p a b c d) (hi : i < 6) :
    chooseAt a b c d i < 13 ∧ ok l r p i (chooseAt a b c d i) := by
  obtain ⟨ha,hb,hc,hd,oa,ob,oc,od,_⟩ := h
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨ha,sideOk old (.inl rfl) a⟩
  · exact ⟨ha,oa⟩
  · exact ⟨hb,ob⟩
  · exact ⟨hc,oc⟩
  · exact ⟨hd,od⟩
  · exact ⟨hd,sideOk old (.inr rfl) d⟩

theorem horizontal (old : input l r p) (h : Together l r p a b c d)
    (adj : i+1=j) (hi : j < 6) :
    fits l r i j (chooseAt a b c d i) (chooseAt a b c d j) := by
  obtain ⟨_,_,_,_,_,_,_,_,ab,bc,cd⟩ := h
  subst j
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · apply allOf
    intro t lt
    have k := (pick_bounds a t (by omega)).1
    exact (fromAll (i:=pick a t) old.2.2.1 (by omega)).2.1
  · exact ab
  · exact bc
  · exact cd
  · apply allOf
    intro t lt
    have k := (pick_bounds d t (by omega)).1
    exact (fromAll (i:=pick d t) old.2.2.1 (by omega)).2.2.2.2.2

variable {w : List (Pins 18)} {T : List (Cell 18)}
    {D : Colours w T} {y : Nat}

def west (D : Colours w T) (y i : Nat) : Column :=
  fun t => left D (triple 6 (pos i)) (y+1+t)

def east (D : Colours w T) (y i : Nat) : Column :=
  fun t => right D (triple 6 (pos i)) (y+1+t)

def encode (D : Colours w T) (y : Nat) (v : Colour) :=
  code (first D y) (snd D y) D.alpha v

private theorem inj (W : Word (k:=6) D y 17) {s t : Colour} :
    encode D y s = encode D y t ↔ s = t := by
  have inside : Inner y 17 (y+1) := by unfold Inner; omega
  obtain ⟨l,r⟩ := W.actual (y+1) (by omega) (by omega) 0
  exact inject (W.distinct _ inside 0).1 (avoid D ⟨_,l⟩) (avoid D ⟨_,r⟩)

private theorem decodeSwap (W : Word (k:=6) D y 17) {i s t : Nat}
    (ls : s ≤ 14) (lt : t ≤ 14) :
    Truncate.flip (L D y) (R D y) i s t ↔
      west D y i s = east D y i t ∧ east D y i s = west D y i t := by
  unfold Truncate.flip
  rw [get_eq _ _ _ ls,get_eq _ _ _ lt,get_eq _ _ _ ls,get_eq _ _ _ lt]
  exact and_congr (inj W) (inj W)

private theorem read (W : Word (k:=6) D y 17) {n : Nat} (f : Nat → Nat)
    (bound : ∀ t, t ≤ n → f t ≤ 14)
    (moves : ∀ t, t < n → step (L D y) (R D y) (phase D y) i t (f t) (f (t+1))) :
    Valid n D.alpha (phase D y i) (west D y i ∘ f) (east D y i ∘ f) := by
  constructor
  · intro t le
    have ht := bound t le
    have inner : Inner y 17 (y+1+f t) := by unfold Inner; omega
    obtain ⟨l,r⟩ := W.actual (y+1+f t) (by omega) (by omega) (pos i)
    exact ⟨avoid D ⟨_,l⟩,avoid D ⟨_,r⟩,(W.distinct _ inner (pos i)).1⟩
  · intro t lt
    obtain ⟨a,b,_⟩ := moves t lt
    have h₀ := bound t (by omega)
    have h₁ := bound (t+1) (by omega)
    rw [get_eq _ _ _ h₀,get_eq _ _ _ h₁] at a b
    exact ⟨fun e => a ((inj W).mpr e),fun e => b ((inj W).mpr e)⟩
  · intro t lt fixed
    exact (decodeSwap W (bound t (by omega)) (bound (t+1) (by omega))).mp
      ((moves t lt).2.2 fixed)

theorem original (W : Word (k:=6) D y 17) (hi : i < 6) :
    Valid 14 D.alpha (phase D y i) (west D y i) (east D y i) :=
  read W id (fun _ h => h) (oldStep (input17 W) hi)

theorem trimmed (W : Word (k:=6) D y 17)
    (good : ok (L D y) (R D y) (phase D y) i c) :
    Valid 12 D.alpha (phase D y i) (west D y i ∘ pick c) (east D y i ∘ pick c) :=
  read W (pick c) (fun t h => (pick_bounds c t h).1) (fun t lt => by have h := fromAll (i:=t) good.1 lt; exact h)

theorem same (W : Word (k:=6) D y 17)
    (good : ok (L D y) (R D y) (phase D y) i c) :
    Steady 14 (west D y i) (east D y i) ↔
      Steady 12 (west D y i ∘ pick c) (east D y i ∘ pick c) := by
  have old : fixed (L D y) (R D y) i 14 ↔ Steady 14 (west D y i) (east D y i) :=
    ⟨fun f t lt => (decodeSwap W (i:=i) (s:=t) (t:=t+1) (by omega) (by omega)).mp (f t lt),
     fun f t lt => (decodeSwap W (i:=i) (s:=t) (t:=t+1) (by omega) (by omega)).mpr (f t lt)⟩
  rw [← old,sameChanges good]
  have sw (t : Nat) (lt : t < 12) :=
    decodeSwap W (i:=i) (pick_bounds c t (by omega)).1 (pick_bounds c (t+1) (by omega)).1
  exact ⟨fun h t lt => (sw t lt).mp (h t lt),fun h t lt => (sw t lt).mpr (h t lt)⟩

/-- Transfer a whole column in either direction. The endpoint colours
need not coincide with the original labels. -/
theorem endpoints (W : Word (k:=6) D y 17) (hi : i < 6) (hc : c < 13)
    (good : ok (L D y) (R D y) (phase D y) i c) (x z : Colour) :
    Can 14 (west D y i) (east D y i) x z ↔
      Can 12 (west D y i ∘ pick c) (east D y i ∘ pick c) x z :=
  transfer (original W hi) (trimmed W good) (by decide)
    (by simp [start]) (by simp [finish c hc]) (same W good)

/-- Actual horizontal adjacency between two consecutive shortened groups. -/
theorem adjacent (W : Word (k:=6) D y 17)
    (h : Together (L D y) (R D y) (phase D y) a b c d)
    (adj : i+1=j) (hi : j < 6) (t : Nat) (le : t ≤ 12) :
    east D y i (pick (chooseAt a b c d i) t) ≠
      west D y j (pick (chooseAt a b c d j) t) := by
  have all := horizontal (input17 W) h adj hi
  unfold fits at all
  have f := fromAll (i:=t) all (by omega)
  rw [get_eq _ _ _ (pick_bounds _ t le).1,get_eq _ _ _ (pick_bounds _ t le).1] at f
  exact fun eq => f ((inj W).mpr eq)

def Accepts (n : Nat) (l r : Fin 6 → Column) (x z : Fin 6 → Colour) : Prop :=
  ∃ g : Fin 6 → Column, ∀ i, Fits n (l i) (r i) (g i) (x i) (z i)

private theorem each {n : Nat} {l r : Fin 6 → Column} {x z : Fin 6 → Colour} :
    Accepts n l r x z ↔ ∀ i, Can n (l i) (r i) (x i) (z i) := by
  constructor
  · rintro ⟨g,h⟩ i
    exact ⟨g i,h i⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

/-- The same six choices work for every pair of exterior rows.
Consequently an exterior release can use its actual terminal colours. -/
theorem simultaneous (W : Word (k:=6) D y 17)
    (h : Together (L D y) (R D y) (phase D y) a b c d)
    (x z : Fin 6 → Colour) :
    Accepts 14 (fun i => west D y i.val) (fun i => east D y i.val) x z ↔
    Accepts 12 (fun i => west D y i.val ∘ pick (chooseAt a b c d i.val))
      (fun i => east D y i.val ∘ pick (chooseAt a b c d i.val)) x z := by
  rw [each,each]
  apply forall_congr'
  intro i
  obtain ⟨bound,ok⟩ := selected (input17 W) h i.isLt
  exact endpoints W i.isLt bound ok (x i) (z i)

def Shortens (D : Colours w T) (y : Nat) (k : Nat → Nat) : Prop :=
  (∀ i, i < 6 → k i < 13) ∧
  (∀ i, i < 6 → Valid 12 D.alpha (phase D y i)
    (west D y i ∘ pick (k i)) (east D y i ∘ pick (k i))) ∧
  (∀ i j, i+1 = j → j < 6 → ∀ t, t ≤ 12 →
    east D y i (pick (k i) t) ≠ west D y j (pick (k j) t)) ∧
  (∀ i, i < 6 → ∀ x z, Can 14 (west D y i) (east D y i) x z ↔
    Can 12 (west D y i ∘ pick (k i)) (east D y i ∘ pick (k i)) x z) ∧
  ∀ x z, Accepts 14 (fun i => west D y i.val) (fun i => east D y i.val) x z ↔
    Accepts 12 (fun i => west D y i.val ∘ pick (k i.val))
      (fun i => east D y i.val ∘ pick (k i.val)) x z

/-- The finite cut certificate supplies a single shortened word with
the horizontal, vertical and path transfer properties. -/
theorem shorten (W : Word (k:=6) D y 17) : ∃ k, Shortens D y k := by
  obtain ⟨a,b,c,d,h⟩ := choices W
  have pickOk {i : Nat} (hi : i < 6) := selected (input17 W) h hi
  refine ⟨chooseAt a b c d,fun _ hi => (pickOk hi).1,fun _ hi => trimmed W (pickOk hi).2,
    fun _ _ adj hi => adjacent W h adj hi,?_,simultaneous W h⟩
  exact fun _ hi => endpoints W hi (pickOk hi).1 (pickOk hi).2

end Strip.ShortTransfer
