import Strip.Exchange

/-!
# Exact recognition by two ordinary row languages per cut

At a cut, the first set consists of the rows reached from above. The
second consists of the rows from which a completion below is possible.
A blocked word has disjoint sets. Testing one release in the current
row needs a single crossing from the first set before it to the second
set after it. In particular no family of previously released states is
stored. The palette budget concerns the original word alone.
-/

namespace Strip.LocalPath

open Grid Exchange

variable {n j : Nat} {s t : Sets n} {w l r : Word n}

/-- A row lying on both sides would give a completion. -/
def Apart (s : Sets n) : Prop := ∀ z, s.1 z → s.2 z → False

/-- Read an ordinary row in reverse, from a prescribed exit set. -/
def previous (j : Nat) (p : Pins n) (b : Full n → Prop) (x : Full n) : Prop :=
  ∃ y, (rect n j).edge x p y ∧ b y

/-- A single row transition, with a local check for each of its releases.
The witness may depend on the released column. -/
structure Step (j : Nat) (s : Sets n) (p : Pins n) (t : Sets n) : Prop where
  before : Apart s
  after : Apart t
  forward : t.1 = (rect n j).advance s.1 p
  backward : s.2 = previous j p t.2
  release : ∀ b, (rect n j).release p b →
    ∃ x y, s.1 x ∧ (rect n j).edge x b y ∧ t.2 y

/-- The empty path also checks disjointness, so the criterion covers
an empty input and includes the terminal cut without special cases. -/
inductive Path (j : Nat) : Sets n → Word n → Sets n → Prop where
  | nil (s) (h : Apart s) : Path j s [] s
  | cons {s t u p w} (step : Step j s p t) (tail : Path j t w u) :
      Path j s (p :: w) u

private theorem backCons (j : Nat) (p : Pins n) (r : Word n) :
    exits j (p :: r) = previous j p (exits j r) := by
  funext x
  apply propext
  constructor
  · rintro ⟨z,⟨y,e,path⟩,stop⟩
    exact ⟨y,e,z,path,stop⟩
  · rintro ⟨y,e,z,path,stop⟩
    exact ⟨z,⟨y,e,path⟩,stop⟩

private theorem backNil (n j : Nat) : exits j ([] : Word n) = (rect n j).stop := by
  funext x
  simp [exits, Machine.walk]

private theorem frontNil (n j : Nat) :
    (rect n j).ends [] = (rect n j).init := by
  funext x
  simp [Machine.ends, Machine.walk]

/-- Joining a prefix, a single crossing and a suffix. The crossing may
be either the original letter or a released letter. -/
theorem cross (j : Nat) (l : Word n) (p : Pins n) (r : Word n) :
    (rect n j).can (l ++ (p :: r)) ↔
      ∃ x y, (rect n j).ends l x ∧ (rect n j).edge x p y ∧ exits j r y := by
  rw [join, backCons]
  constructor
  · rintro ⟨x,h,y,e,t⟩
    exact ⟨x,y,h,e,t⟩
  · rintro ⟨x,y,h,e,t⟩
    exact ⟨x,h,y,e,t⟩

/-- The true languages give a path when the full word is blocked and
every release in the unread part can be completed. -/
theorem build (blocked : ¬ (rect n j).can (l ++ w))
    (each : ∀ v, (rect n j).one w v → (rect n j).can (l ++ v)) :
    Path j ((rect n j).ends l, exits j w) w
      ((rect n j).ends (l ++ w), (rect n j).stop) := by
  have disj : Apart ((rect n j).ends l, exits j w) :=
    fun z a b => blocked ((join _ _ _).mpr ⟨z,a,b⟩)
  induction w generalizing l with
  | nil =>
    rw [backNil] at disj ⊢
    rw [List.append_nil]
    exact Path.nil _ disj
  | cons p w ih =>
    have bad : ¬ (rect n j).can ((l ++ [p]) ++ w) := by simpa using blocked
    have ap : Apart ((rect n j).ends (l ++ [p]), exits j w) :=
      fun z a b => bad ((join _ _ _).mpr ⟨z,a,b⟩)
    have tail : ∀ v, (rect n j).one w v → (rect n j).can ((l ++ [p]) ++ v) := by
      rintro v ⟨u,r,a,b,rel,hw,hv⟩
      have ok := each (p :: v) ⟨p :: u,r,a,b,rel,by simp [hw],by simp [hv]⟩
      simpa using ok
    have rest := ih bad tail ap
    rw [List.append_assoc, List.singleton_append] at rest
    refine .cons ⟨disj,ap,(rect n j).ends_snoc l p,backCons j p w,?_⟩ rest
    intro b rel
    exact (cross j l b w).mp (each (b :: w) ⟨[],w,p,b,rel,rfl,rfl⟩)

/-- Propagate the first set along any subpath, keeping its left context. -/
theorem Path.front (path : Path j s w t) (start : s.1 = (rect n j).ends l) :
    t.1 = (rect n j).ends (l ++ w) := by
  induction path generalizing l with
  | nil => simpa using start
  | @cons s u t p w step _ ih =>
    have atU : u.1 = (rect n j).ends (l ++ [p]) := by
      rw [step.forward, start, Machine.ends_snoc]
    simpa using ih atU

/-- The second set propagates from the right endpoint to the left. -/
theorem Path.back (path : Path j s w t) (stop : t.2 = (rect n j).stop) :
    s.2 = exits j w := by
  induction path with
  | nil => rw [backNil, stop]
  | cons step _ ih => rw [step.backward, ih stop, backCons]

/-- Expose the step at any specified position, independently of which
column is about to be released there. -/
theorem Path.split {p : Pins n} (path : Path j s (l ++ (p :: r)) t) :
    ∃ a b, Path j s l a ∧ Step j a p b ∧ Path j b r t := by
  induction l generalizing s with
  | nil =>
    cases path with
    | cons step tail => exact ⟨_,_,.nil _ step.before,step,tail⟩
  | cons q l ih =>
    cases path with
    | cons step tail =>
      obtain ⟨a,b,left,middle,right⟩ := ih tail
      exact ⟨a,b,.cons step left,middle,right⟩

/-- No guessed set can add a spurious release witness. Its left and
right sides are forced to be the true prefix and suffix languages. -/
theorem sound (path : Path j s w t) (start : s.1 = (rect n j).init)
    (stop : t.2 = (rect n j).stop) :
    ¬ (rect n j).can w ∧ ∀ v, (rect n j).one w v → (rect n j).can v := by
  have first : s.1 = (rect n j).ends [] := start.trans (frontNil _ _).symm
  constructor
  · have apart : Apart s := by
      cases path with
      | nil _ h => exact h
      | cons step _ => exact step.before
    intro ok
    obtain ⟨z,a,b⟩ := (join j [] w).mp ok
    exact apart z (first.symm ▸ a) ((path.back stop).symm ▸ b)
  · rintro v ⟨l,r,p,b,rel,hw,hv⟩
    subst w v
    obtain ⟨a,d,left,step,right⟩ := path.split
    have A : a.1 = (rect n j).ends l := left.front first
    obtain ⟨x,y,hx,edge,hy⟩ := step.release b rel
    rw [A] at hx
    rw [right.back stop] at hy
    exact (cross j l b r).mpr ⟨x,y,hx,edge,hy⟩

/-- Exact row-by-row recognition for every width, height and pin budget. -/
theorem exact_iff (j : Nat) (w : Word n) :
    (rect n j).minimal w ↔ (rect n j).budget ((rect n j).seen w) ∧
      ∃ s t : Sets n, s.1 = (rect n j).init ∧ t.2 = (rect n j).stop ∧ Path j s w t := by
  constructor
  · rintro ⟨budget,blocked,each⟩
    exact ⟨budget,_,_,frontNil _ _,rfl,build (l := []) (w := w) blocked each⟩
  · rintro ⟨budget,s,t,start,stop,path⟩
    exact ⟨budget,sound path start stop⟩

end Strip.LocalPath
