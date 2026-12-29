import Strip.PathCap

/-!
# Completeness of the local potential certificate

At a cut that can reach a selected stop, fix any one accepting suffix.
Every prefix reaching the cut at the same phase can precede that suffix.
The assumed board bound therefore gives a common upper bound for all
such prefix scores. A nonempty bounded-above subset of the integers
attains its maximum. Using that maximum as the entry proves completeness
even when a cut has infinitely many incoming prefix lengths.
-/

namespace Strip.PathComplete

open Grid Upper TailCut LocalPath PathCap

variable {j i : Nat} {a b : Int} {test : Nat → Prop} {B : Nat → Int}
  {s t : Cut} {q : Palette} {v : Int}

private abbrev Word := List (Pins 18)

/-- The converse premise uses only the definition of the actual board. -/
def Caps (j : Nat) (a b : Int) (test : Nat → Prop) (B : Nat → Int) : Prop :=
  ∀ w : List (Pins 18), (rect 18 j).minimal w → test (phase w.length) →
    score a b w.length (countWord w) ≤ B (phase w.length)

private theorem append {s t u : Cut} {w r : Word}
    (left : Path j s w t) (right : Path j t r u) : Path j s (w ++ r) u := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

/-- Folding the starting height to a phase commutes with adding any
suffix length. This permits arbitrary prefix lengths at a single cut. -/
private theorem offset (m k : Nat) : phase (phase m + k) = phase (m+k) := by
  induction k with
  | zero => unfold phase; repeat' first | omega | split
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, (layers _).2.2.2, ih, (layers (m+k)).2.2.2]

private theorem small (i : Nat) (lt : i < 34) : phase i = i := by
  unfold phase
  split <;> omega

private theorem joinScore (a b : Int) (w r : Word) :
    score a b (w ++ r).length (countWord (w ++ r)) =
      score a b w.length (countWord w) + score a b r.length (countWord r) := by
  have count : countWord (w ++ r) = countWord w + countWord r := by
    induction w with
    | nil => simp [countWord]
    | cons p w ih =>
      unfold countWord at ih ⊢
      simp only [List.cons_append, List.map_cons, List.sum_cons, ih, Nat.add_assoc]
  simp only [score, count, List.length_append,
    Int.natCast_add, Int.mul_add]
  omega

/-- At an overlap no step is allowed, but the table still requires all
selected stops to be live. A selected initial stop is always disjoint,
since the frame row cannot also pass the bottom check at width 18. -/
private def Live (j : Nat) (test : Nat → Prop) (i : Nat) (s : Cut) (q : Palette) : Prop :=
  (s.1 = (rect 18 j).init → Apart s) ∧
    (Apart s → ∃ (r : Word) (t : Cut), t.2 = (rect 18 j).stop ∧
      Path j s r t ∧ (∀ p ∈ r, Allowed j q p) ∧ test (phase (i+r.length)))

private theorem terminal (lt : i < 34) (check : test i) (stop : s.2 = (rect 18 j).stop) :
    Live j test i s q := by
  constructor
  · intro start z left right
    rw [start] at left
    rw [stop] at right
    exact right 0 (left 0)
  · intro apart
    exact ⟨[],s,stop,.nil s apart,by simp,by simpa [small i lt]⟩

private theorem backward {p : Pins 18} (lt : i < 34) (ok : Allowed j q p)
    (step : Step j s p t) (live : Live j test (after i) t q) :
    Live j test i s q := by
  refine ⟨fun _ => step.before, ?_⟩
  intro _
  obtain ⟨r,u,last,path,inside,accept⟩ := live.2 step.after
  refine ⟨p :: r,u,last,.cons step path,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ok
    · exact inside x h
  · have next : phase (i+1) = after i := by rw [(layers i).2.2.2,small i lt]
    rw [show i + (p :: r).length = i+1+r.length by simp; omega,
        ← offset (i+1) r.length, next]
    exact accept

/-- Prefix scores retain the original length in the witness, even on a
recurrent layer. Only the residue information is used by the suffix. -/
private def Reach (j : Nat) (a b : Int) (i : Nat) (s : Cut) (q : Palette) (v : Int) : Prop :=
  ∃ (w : Word) (x : Cut), x.1 = (rect 18 j).init ∧ Path j x w s ∧
    (∀ p ∈ w, Allowed j q p) ∧ phase w.length = i ∧ score a b w.length (countWord w) = v

private theorem extend {p : Pins 18} (h : Reach j a b i s q v)
    (step : Step j s p t) (ok : Allowed j q p) :
    Reach j a b (after i) t q (v + score a b 1 (pinCount p)) := by
  obtain ⟨w,x,start,path,inside,rfl,rfl⟩ := h
  refine ⟨w ++ [p],x,start,append path (.cons step (.nil _ step.after)),?_,?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact inside y h
    · have eq : y = p := by simpa using h
      exact eq.symm ▸ ok
  · rw [List.length_append, List.length_singleton, (layers _).2.2.2]
  · rw [joinScore]
    simp [countWord]

private theorem budget {w : Word} (uq : (rect 18 j).budget q)
    (inside : ∀ p ∈ w, Allowed j q p) : (rect 18 j).budget ((rect 18 j).seen w) := by
  obtain ⟨palette,le,use⟩ := uq
  exact ⟨palette,le,fun c ⟨p,hp,hc⟩ => use c (inside p hp c hc)⟩

private theorem endpoint {w : Word} (path : Path j t w s) : Apart s := by
  induction path with
  | nil _ h => exact h
  | cons _ _ ih => exact ih

/-- A single suffix bounds all prefix scores on this phase. -/
private theorem bounded (caps : Caps j a b test B) (uq : (rect 18 j).budget q)
    (live : Live j test i s q) (hit : Reach j a b i s q v) :
    ∃ K : Int, ∀ y, Reach j a b i s q y → y ≤ K := by
  obtain ⟨_,_,_,first,_⟩ := hit
  obtain ⟨r,t,stop,right,rin,accept⟩ := live.2 (endpoint first)
  refine ⟨B (phase (i+r.length)) - score a b r.length (countWord r), ?_⟩
  rintro y ⟨w,x,start,left,win,eq,rfl⟩
  have ok : ∀ p ∈ w ++ r, Allowed j q p :=
    fun p hp => (List.mem_append.mp hp).elim (win p) (rin p)
  have real := (LocalPath.exact_iff j (w ++ r)).mpr
    ⟨budget uq ok,x,t,start,stop,append left right⟩
  have same : phase (w ++ r).length = phase (i+r.length) := by
    rw [List.length_append, ← offset w.length r.length, eq]
  have bound := caps _ real (same.symm ▸ accept)
  rw [same, joinScore] at bound
  omega

/-- Maximize the nonnegative excess over a chosen element x. If no
positive excess occurs, x itself is a maximum. -/
private theorem greatest {P : Int → Prop} {x K : Int} (base : P x)
    (bounded : ∀ y, P y → y ≤ K) : ∃ y, P y ∧ ∀ z, P z → z ≤ y := by
  let Q := fun k => ∃ y, P y ∧ (y-x).toNat = k
  have cap : ∀ k, Q k → k ≤ (K-x).toNat := by
    rintro k ⟨y,hy,rfl⟩
    have le := bounded _ hy
    omega
  obtain ⟨m,⟨y,hy,eq⟩,top⟩ := top_exists Q _ ⟨_,x,base,rfl⟩ cap
  by_cases low : y < x
  · refine ⟨x,base,?_⟩
    intro z hz
    have h := top _ ⟨z,hz,rfl⟩
    omega
  · refine ⟨y,hy,?_⟩
    intro z hz
    have h := top _ ⟨z,hz,rfl⟩
    omega

/-- Every finite entry must be attained. On live cuts in an allowed
palette it must also dominate all other attained scores. -/
private theorem price (caps : Caps j a b test B) (i : Nat) (s : Cut) (q : Palette) :
    ∃ cost : Option Int, (∀ v, cost = some v → Reach j a b i s q v) ∧
      ((rect 18 j).budget q → Live j test i s q →
        ∀ v, Reach j a b i s q v → ∃ u, cost = some u ∧ v ≤ u) := by
  by_cases needed : (rect 18 j).budget q ∧ Live j test i s q ∧ ∃ v, Reach j a b i s q v
  · obtain ⟨uq,live,v,hv⟩ := needed
    obtain ⟨_,le⟩ := bounded caps uq live hv
    obtain ⟨u,hu,top⟩ := greatest hv le
    refine ⟨some u,?_,fun _ _ y hy => ⟨u,rfl,top _ hy⟩⟩
    intro y eq
    exact Option.some.inj eq ▸ hu
  · refine ⟨none,by simp,?_⟩
    intro uq live v hv
    exact False.elim (needed ⟨uq,live,v,hv⟩)

/-- The certificate can always be chosen on the exact row relation
if the corresponding bounds hold for all real minimal boards. -/
theorem complete (caps : Caps j a b test B) : Nonempty (Table j a b test B) := by
  let value := fun i s q => Classical.choose (price caps i s q)
  have exactValue (i s q) := Classical.choose_spec (price caps i s q)
  refine ⟨⟨Live j test,value,?_,?_,?_,?_,?_⟩⟩
  · intro s q uq start live
    apply (exactValue 0 s q).2 uq live 0
    exact ⟨[],s,start,.nil _ (live.1 start),by simp,by decide,by simp [score,countWord]⟩
  · intro i s t q p lt _ ok step live
    exact backward lt ok step live
  · intro i s t q p v _ uq ok step live hit
    exact (exactValue _ t q).2 uq live _ (extend ((exactValue i s q).1 v hit) step ok)
  · intro i s q lt check _ stop
    exact terminal lt check stop
  · intro i s q v _ check uq stop hit
    obtain ⟨w,x,start,path,inside,rfl,rfl⟩ := (exactValue i s q).1 v hit
    exact caps w ((LocalPath.exact_iff j w).mpr
      ⟨budget uq inside,x,s,start,stop,path⟩) check

/-- Local inequalities are both necessary and sufficient. This does
not compute the entries of either concrete width-eighteen table. -/
theorem criterion : Nonempty (Table j a b test B) ↔ Caps j a b test B :=
  ⟨fun ⟨T⟩ _ real check => PathCap.bound T real check, complete⟩

private theorem actual {m k : Nat} (small : k ≤ 28)
    (selected : k ≤ phase m ∧ phase m%2 = 1) : k ≤ m ∧ m%2 = 1 := by
  have same := (layers m).2.1
  unfold phase at *
  split at selected <;> omega

theorem two_iff : Nonempty Two ↔
    ∀ w : List (Pins 18), (rect 18 2).minimal w → 25 ≤ w.length → w.length%2 = 1 →
      score 34 3 w.length (countWord w) ≤ Bridge.bound18 w.length := by
  constructor
  · exact fun ⟨T⟩ _ real => PathCap.two T real
  · intro cap
    apply complete
    intro w real check
    obtain ⟨late,odd⟩ := actual (k := 25) (m := w.length) (by decide) check
    have le := cap w real late odd
    unfold Bridge.bound18 at le ⊢
    rw [(layers w.length).2.1]
    exact le

theorem three_iff : Nonempty Three ↔
    ∀ w : List (Pins 18), (rect 18 3).minimal w → 23 ≤ w.length → w.length%2 = 1 →
      score 12 1 w.length (countWord w) ≤ -10 := by
  constructor
  · exact fun ⟨T⟩ _ real => PathCap.three T real
  · intro cap
    apply complete
    intro w real check
    obtain ⟨late,odd⟩ := actual (k := 23) (m := w.length) (by decide) check
    exact cap w real late odd

end Strip.PathComplete
