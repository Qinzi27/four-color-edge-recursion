import Std

/-!
# Exact row recognition of inclusion-minimal framed grid conflicts

A state records the achievable last rows, the family of all achievable
last-row sets after *one* release, and the colours used in the original
prescription. No obstruction-tree hypothesis is needed. A possible empty
set in the family of released runs must never be discarded.
-/

namespace Strip.Grid

/-- Finiteness as existence of a complete enumeration, possibly with duplicates. -/
def Covers (α : Type) : Prop := ∃ xs : List α, ∀ x, x ∈ xs

namespace Covers

variable {α β : Type}

/-- Combine two complete lists. -/
theorem prod (ha : Covers α) (hb : Covers β) : Covers (α × β) := by
  obtain ⟨xs, hx⟩ := ha
  obtain ⟨ys, hy⟩ := hb
  refine ⟨xs.flatMap (fun x => ys.map (fun y => (x, y))), ?_⟩
  rintro ⟨x, y⟩
  exact List.mem_flatMap.mpr ⟨x, hx x, List.mem_map.mpr ⟨y, hy y, rfl⟩⟩

/-- Add an unassigned symbol to a finite alphabet. -/
theorem option (ha : Covers α) : Covers (Option α) := by
  obtain ⟨xs, hx⟩ := ha
  refine ⟨none :: xs.map some, ?_⟩
  intro x
  cases x with
  | none => exact List.mem_cons.mpr (.inl rfl)
  | some a => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨a, hx a, rfl⟩))

/-- Enumerate all column indices. -/
theorem fin (n : Nat) : Covers (Fin n) := by
  induction n with
  | zero => exact ⟨[], fun x => Fin.elim0 x⟩
  | succ n ih =>
    obtain ⟨xs, hx⟩ := ih
    refine ⟨0 :: xs.map Fin.succ, ?_⟩
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact List.mem_cons.mpr (.inl rfl)
    | succ k =>
      let i : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i, hx i, rfl⟩))

open Classical in
/-- Extend each partial table by all possible values at the next argument. -/
private noncomputable def tables (ys : List β) (defaultValue : β) :
    List α → List (α → β)
  | [] => [fun _ => defaultValue]
  | x :: xs =>
    ys.flatMap fun y =>
      (tables ys defaultValue xs).map fun g z => if z = x then y else g z

/-- Function spaces with finite domain and nonempty finite codomain. -/
theorem arrow (ha : Covers α) (hb : Covers β) (b : β) : Covers (α → β) := by
  classical
  obtain ⟨xs, hx⟩ := ha
  obtain ⟨ys, hy⟩ := hb
  refine ⟨tables ys b xs, ?_⟩
  intro f
  have aux (zs : List α) :
      ∃ g ∈ tables ys b zs, ∀ x ∈ zs, g x = f x := by
    induction zs with
    | nil => exact ⟨fun _ => b, by simp [tables], by simp⟩
    | cons z zs ih =>
      obtain ⟨g, hg, hf⟩ := ih
      refine ⟨fun x => if x = z then f z else g x, ?_, ?_⟩
      · rw [tables]
        exact List.mem_flatMap.mpr ⟨f z, hy (f z), List.mem_map.mpr ⟨g, hg, rfl⟩⟩
      · intro x h
        by_cases e : x = z
        · simp [e]
        · simp only [if_neg e]
          exact hf x ((List.mem_cons.mp h).resolve_left e)
  obtain ⟨g, hg, he⟩ := aux xs
  have hgf : g = f := funext fun x => he x (hx x)
  exact hgf ▸ hg

/-- Predicate extensionality identifies each proposition with True or False. -/
theorem pred (ha : Covers α) : Covers (α → Prop) := by
  classical
  have hp : Covers Prop := by
    refine ⟨[True, False], ?_⟩
    intro p
    by_cases e : p
    · have ht : p = True := propext ⟨fun _ => True.intro, fun _ => e⟩
      exact List.mem_cons.mpr (.inl ht)
    · have hf : p = False := propext ⟨e, False.elim⟩
      exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl hf)))
  exact ha.arrow hp False

end Covers

/-- A semantics for complete row choices. Only the prescription letters
are subject to the budget. Colourings always use the full row alphabet. -/
structure Machine (Row Letter Color : Type) where
  init : Row → Prop
  edge : Row → Letter → Row → Prop
  stop : Row → Prop
  release : Letter → Letter → Prop
  colors : Letter → Color → Prop
  budget : (Color → Prop) → Prop

/-- Each predicate represents a set by membership, and a family of
predicates represents all single deletions, including unextendible ones. -/
structure State (Row Color : Type) where
  ordinary : Row → Prop
  dropped : (Row → Prop) → Prop
  used : Color → Prop

variable {Row Letter Color : Type}

theorem state_covers (hr : Covers Row) (hc : Covers Color) :
    Covers (State Row Color) := by
  obtain ⟨xs, hx⟩ := hr.pred.prod (hr.pred.pred.prod hc.pred)
  refine ⟨xs.map (fun x => State.mk x.1 x.2.1 x.2.2), ?_⟩
  rintro ⟨s, r, u⟩
  exact List.mem_map.mpr ⟨(s, r, u), hx _, rfl⟩

namespace Machine

variable (M : Machine Row Letter Color)

/-- A genuine sequence of full rows with prescribed first and last endpoints. -/
def walk : Row → List Letter → Row → Prop
  | x, [], z => x = z
  | x, a :: w, z => ∃ y, M.edge x a y ∧ walk y w z

/-- Endpoints possible before testing the bottom frame. -/
def ends (w : List Letter) (z : Row) : Prop :=
  ∃ x, M.init x ∧ M.walk x w z

def finished (r : Row → Prop) : Prop := ∃ z, r z ∧ M.stop z

def can (w : List Letter) : Prop := M.finished (M.ends w)

/-- Change exactly one letter by releasing a single pin within that row. -/
def one (w v : List Letter) : Prop :=
  ∃ (u t : List Letter) (a b : Letter),
    M.release a b ∧ w = u ++ (a :: t) ∧ v = u ++ (b :: t)

def seen (w : List Letter) (c : Color) : Prop :=
  ∃ a ∈ w, M.colors a c

/-- Word-level statement with no automaton states. -/
def minimal (w : List Letter) : Prop :=
  M.budget (M.seen w) ∧ ¬ M.can w ∧ ∀ v, M.one w v → M.can v

/-- One-step extension of a set of complete rows. -/
def advance (r : Row → Prop) (a : Letter) (z : Row) : Prop :=
  ∃ x, r x ∧ M.edge x a z

def start : State Row Color :=
  ⟨M.init, fun _ => False, fun _ => False⟩

/-- A released run either extends an already released prefix or releases
one pin in the new letter, leaving the prefix unchanged. -/
def step (s : State Row Color) (a : Letter) : State Row Color :=
  ⟨M.advance s.ordinary a,
   fun t => (∃ r, s.dropped r ∧ M.advance r a = t) ∨
            (∃ b, M.release a b ∧ M.advance s.ordinary b = t),
   fun c => s.used c ∨ M.colors a c⟩

def accept (s : State Row Color) : Prop :=
  M.budget s.used ∧ ¬ M.finished s.ordinary ∧ ∀ r, s.dropped r → M.finished r

theorem walk_append (u v : List Letter) (x z : Row) :
    M.walk x (u ++ v) z ↔ ∃ y, M.walk x u y ∧ M.walk y v z := by
  induction u generalizing x with
  | nil => simp [walk]
  | cons a u ih =>
    change (∃ r, M.edge x a r ∧ M.walk r (u ++ v) z) ↔
      ∃ y, (∃ r, M.edge x a r ∧ M.walk r u y) ∧ M.walk y v z
    constructor
    · rintro ⟨r, e, path⟩
      obtain ⟨y, first, rest⟩ := (ih r).mp path
      exact ⟨y, ⟨r, e, first⟩, rest⟩
    · rintro ⟨y, ⟨r, e, first⟩, rest⟩
      exact ⟨r, e, (ih r).mpr ⟨y, first, rest⟩⟩

theorem ends_snoc (w : List Letter) (a : Letter) :
    M.ends (w ++ [a]) = M.advance (M.ends w) a := by
  funext z
  apply propext
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, first, rest⟩ := (M.walk_append w [a] x z).mp h
    have edge : M.edge y a z := by simpa [walk] using rest
    exact ⟨y, ⟨x, hx, first⟩, edge⟩
  · rintro ⟨y, ⟨x, hx, first⟩, e⟩
    exact ⟨x, hx, (M.walk_append w [a] x z).mpr ⟨y, first, z, e, rfl⟩⟩

private theorem snoc_inj {u v : List Letter} {a b : Letter}
    (h : u ++ [a] = v ++ [b]) : u = v ∧ a = b := by
  have hr := congrArg List.reverse h
  have hs : a = b ∧ u.reverse = v.reverse := by simpa using hr
  exact ⟨by simpa using congrArg List.reverse hs.2, hs.1⟩

private theorem last_split (w : List Letter) :
    w = [] ∨ ∃ (u : List Letter) (a : Letter), w = u ++ [a] := by
  cases h : w.reverse with
  | nil => exact .inl (by simpa using congrArg List.reverse h)
  | cons a u =>
    exact .inr ⟨u.reverse, a, by simpa using congrArg List.reverse h⟩

/-- Split the released row position into old rows versus the final row. -/
theorem one_snoc (w : List Letter) (a : Letter) (v : List Letter) :
    M.one (w ++ [a]) v ↔
      (∃ u, M.one w u ∧ v = u ++ [a]) ∨
      (∃ b, M.release a b ∧ v = w ++ [b]) := by
  constructor
  · rintro ⟨p, q, x, y, hrel, hw, hv⟩
    rcases last_split q with hq | ⟨t, b, hq⟩
    · subst q
      obtain ⟨hp, hx⟩ := snoc_inj hw
      subst p
      subst x
      exact .inr ⟨y, hrel, hv⟩
    · subst q
      have h : w ++ [a] = (p ++ (x :: t)) ++ [b] := by
        simpa [List.append_assoc] using hw
      obtain ⟨hp, he⟩ := snoc_inj h
      subst b
      exact .inl ⟨p ++ (y :: t), ⟨p, t, x, y, hrel, hp, rfl⟩,
                  by simpa [List.append_assoc] using hv⟩
  · rintro (⟨u, ⟨p,t,x,y,hrel,hw,hu⟩,hv⟩ | ⟨b,hrel,hv⟩)
    · exact ⟨p, t ++ [a], x, y, hrel, by simp [hw], by simp [hv,hu]⟩
    · exact ⟨w, [], a, b, hrel, rfl, hv⟩

/-- Reference semantics for the three fields after a whole prefix. -/
def summary (w : List Letter) : State Row Color :=
  ⟨M.ends w, fun s => ∃ v, M.one w v ∧ M.ends v = s, M.seen w⟩

theorem summary_nil : M.summary [] = M.start := by
  have he : M.ends [] = M.init := by
    funext x
    simp [ends, walk]
  have hrel : (fun s => ∃ v, M.one [] v ∧ M.ends v = s) = (fun _ => False) := by
    funext s
    apply propext
    constructor
    · rintro ⟨v, ⟨p, t, a, b, _, h, _⟩, _⟩
      have hh := congrArg List.length h
      simp only [List.length_nil, List.length_append, List.length_cons] at hh <;> omega
    · exact False.elim
  have hc : M.seen [] = (fun _ => False) := by
    funext c
    simp [seen]
  unfold summary start
  rw [he, hrel, hc]

theorem summary_snoc (w : List Letter) (a : Letter) :
    M.summary (w ++ [a]) = M.step (M.summary w) a := by
  have hd : (fun t => ∃ v, M.one (w ++ [a]) v ∧ M.ends v = t) =
      (fun t => (∃ r, (∃ u, M.one w u ∧ M.ends u = r) ∧ M.advance r a = t) ∨
        (∃ b, M.release a b ∧ M.advance (M.ends w) b = t)) := by
    funext t
    apply propext
    constructor
    · rintro ⟨v, hv, e⟩
      rcases (M.one_snoc w a v).mp hv with ⟨u, hu, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [M.ends_snoc] at e
        exact .inl ⟨M.ends u, ⟨u, hu, rfl⟩, e⟩
      · rw [M.ends_snoc] at e
        exact .inr ⟨b, hb, e⟩
    · rintro (⟨r, ⟨u, hu, rfl⟩, e⟩ | ⟨b, hb, e⟩)
      · exact ⟨u ++ [a], (M.one_snoc w a _).mpr (.inl ⟨u, hu, rfl⟩),
               by rw [M.ends_snoc, e]⟩
      · exact ⟨w ++ [b], (M.one_snoc w a _).mpr (.inr ⟨b, hb, rfl⟩),
               by rw [M.ends_snoc, e]⟩
  have hu : M.seen (w ++ [a]) = (fun c => M.seen w c ∨ M.colors a c) := by
    funext c
    apply propext
    constructor
    · rintro ⟨b, hb, hc⟩
      rcases List.mem_append.mp hb with hw | ha
      · exact .inl ⟨b, hw, hc⟩
      · have hba : b = a := by simpa using ha
        subst b
        exact .inr hc
    · rintro (⟨b, hb, hc⟩ | hc)
      · exact ⟨b, List.mem_append.mpr (.inl hb), hc⟩
      · exact ⟨a, List.mem_append.mpr (.inr (by simp)), hc⟩
  unfold summary step
  rw [M.ends_snoc, hd, hu]

/-- Every field agrees with the semantics, including failed releases. -/
theorem fold_eq_summary (w : List Letter) :
    w.foldl M.step M.start = M.summary w := by
  suffices h : ∀ v : List Letter, v.reverse.foldl M.step M.start = M.summary v.reverse by
    simpa using h w.reverse
  intro v
  induction v with
  | nil => exact M.summary_nil.symm
  | cons a v ih =>
    simp only [List.reverse_cons, List.foldl_append, ih, M.summary_snoc,
      List.foldl_cons, List.foldl_nil]

/-- Exact equivalence of the finite recognizer with the original quantifiers. -/
theorem accept_fold_iff (w : List Letter) :
    M.accept (w.foldl M.step M.start) ↔ M.minimal w := by
  rw [M.fold_eq_summary]
  constructor
  · rintro ⟨budget, blocked, released⟩
    exact ⟨budget, blocked, fun v hv => released (M.ends v) ⟨v, hv, rfl⟩⟩
  · rintro ⟨budget, blocked, released⟩
    refine ⟨budget, blocked, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact released v hv

end Machine

/-- Four colours are coded by 0,1,2,3. Thus the common frame numbered 2
in the manuscript has code 1. -/
abbrev Full (n : Nat) := Fin n → Fin 4
abbrev Pins (n : Nat) := Fin n → Option (Fin 4)

theorem full_covers (n : Nat) : Covers (Full n) :=
  (Covers.fin n).arrow (Covers.fin 4) 0

theorem pins_covers (n : Nat) : Covers (Pins n) :=
  (Covers.fin n).arrow (Covers.fin 4).option none

/-- Every prescribed cell contributes one. No frame is in the letter. -/
def pinCount {n : Nat} (p : Pins n) : Nat :=
  ((List.finRange n).filter (fun i => (p i).isSome)).length

theorem pinCount_le {n : Nat} (p : Pins n) : pinCount p ≤ n := by
  unfold pinCount
  simpa using List.length_filter_le (fun i => (p i).isSome) (List.finRange n)

/-- A complete row is constrained by the pin word and all horizontal,
vertical, and side-frame adjacencies. The virtual previous row is the top
frame at the first transition. The stop condition imposes the bottom frame. -/
def rect (n j : Nat) : Machine (Full n) (Pins n) (Fin 4) where
  init x := ∀ i, x i = 1
  edge x a y :=
    (∀ i, x i ≠ y i) ∧
    (∀ i k : Fin n, i.val + 1 = k.val → y i ≠ y k) ∧
    (∀ i : Fin n, (i.val = 0 ∨ i.val + 1 = n) → y i ≠ 1) ∧
    (∀ i c, a i = some c → y i = c)
  stop y := ∀ i, y i ≠ 1
  release a b :=
    ∃ (i : Fin n) (c : Fin 4), a i = some c ∧
      ∀ k, b k = if k = i then none else a k
  colors a c := ∃ i, a i = some c
  budget s := ∃ palette : List (Fin 4), palette.length ≤ j ∧ ∀ c, s c → c ∈ palette

/-- The actual grid instance, with both its finiteness and language equality. -/
theorem rect_exact (n j : Nat) :
    Covers (Pins n) ∧ Covers (State (Full n) (Fin 4)) ∧
    ∀ w : List (Pins n), (rect n j).accept (w.foldl (rect n j).step (rect n j).start) ↔
                          (rect n j).minimal w :=
  ⟨pins_covers n, state_covers (full_covers n) (Covers.fin 4), (rect n j).accept_fold_iff⟩


/-! ## Nonempty feasible set for taking maxima

One pin equal to the frame on the top row is a minimal conflict. The
single release leaves a blank board, coloured here by the two non-frame
codes 0 and 2. This lower witness does not require the slope theorem. -/

private def blank (n : Nat) : Pins n := fun _ => none

private def tip (n : Nat) : Pins n :=
  fun i => if i.val = 0 then some 1 else none

private def chess (n p : Nat) : Full n :=
  fun i => if (p + i.val) % 2 = 0 then 0 else 2

private theorem chess_frame (n p : Nat) (i : Fin n) : chess n p i ≠ 1 := by
  unfold chess
  split <;> decide

private theorem chess_horz (n p : Nat) (i k : Fin n) (h : i.val + 1 = k.val) :
    chess n p i ≠ chess n p k := by
  unfold chess
  split <;> split <;> first | decide | omega

private theorem chess_vert (n p : Nat) (i : Fin n) :
    chess n p i ≠ chess n (p+1) i := by
  unfold chess
  split <;> split <;> first | decide | omega

private theorem chess_edge (n j p : Nat) (x : Full n) (h : ∀ i, x i ≠ chess n p i) :
    (rect n j).edge x (blank n) (chess n p) := by
  refine ⟨h, chess_horz n p, fun i _ => chess_frame n p i, ?_⟩
  intro i c hi
  cases hi

private theorem chess_walk (n j h p : Nat) (x : Full n) (e : ∀ i, x i ≠ chess n p i) :
    ∃ z, (rect n j).walk x (List.replicate (h+1) (blank n)) z ∧
         (rect n j).stop z := by
  induction h generalizing p x with
  | zero =>
    rw [List.replicate_succ]
    exact ⟨chess n p, ⟨chess n p, chess_edge n j p x e, rfl⟩, chess_frame n p⟩
  | succ h ih =>
    obtain ⟨z, path, final⟩ := ih (p+1) (chess n p) (chess_vert n p)
    rw [List.replicate_succ]
    exact ⟨z, ⟨chess n p, chess_edge n j p x e, path⟩, final⟩

private theorem blank_can (n j h : Nat) :
    (rect n j).can (blank n :: List.replicate h (blank n)) := by
  let x : Full n := fun _ => 1
  obtain ⟨z, path, final⟩ := chess_walk n j h 0 x
    (fun i => Ne.symm (chess_frame n 0 i))
  rw [List.replicate_succ] at path
  exact ⟨z, ⟨x, fun _ => rfl, path⟩, final⟩

private theorem blank_mem {n h : Nat} {a : Pins n}
    (ha : a ∈ List.replicate h (blank n)) : a = blank n := by
  induction h with
  | zero => simp at ha
  | succ h ih =>
    rw [List.replicate_succ] at ha
    exact (List.mem_cons.mp ha).elim id ih

private theorem tip_release {n : Nat} {b : Pins n} {i : Fin n} {c : Fin 4}
    (hc : tip n i = some c)
    (hb : ∀ k, b k = if k = i then none else tip n k) :
    b = blank n := by
  have hi : i.val = 0 := by
    by_cases e : i.val = 0
    · exact e
    · simp [tip, e] at hc
  funext k
  rw [hb]
  by_cases eq : k = i
  · simp [eq, blank]
  · have hk : k.val ≠ 0 := fun h => eq (Fin.ext (h.trans hi.symm))
    simp [eq, hk, tip, blank]

private theorem tip_minimal (n j h : Nat) (hn : 0 < n) (hj : 0 < j) :
    (rect n j).minimal (tip n :: List.replicate h (blank n)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨[1], hj, ?_⟩
    rintro c ⟨a, ha, i, hi⟩
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      by_cases e : i.val = 0
      · have he : (1 : Fin 4) = c := by simpa [tip, e] using hi
        simp [he]
      · simp [tip, e] at hi
    · rw [blank_mem ha] at hi
      cases hi
  · rintro ⟨z, ⟨x, hx, path⟩, _⟩
    obtain ⟨y, he, _⟩ := path
    let i : Fin n := ⟨0, hn⟩
    have pin : tip n i = some 1 := by simp [tip, i]
    exact he.1 i ((hx i).trans (he.2.2.2 i 1 pin).symm)
  · rintro v ⟨p, t, a, b, ⟨i, c, hc, hb⟩, hw, hv⟩
    cases p with
    | nil =>
      have hs : tip n = a ∧ List.replicate h (blank n) = t := List.cons.inj hw
      obtain ⟨ha, ht⟩ := hs
      subst a
      subst t
      have e := tip_release hc hb
      subst b
      rw [hv]
      exact blank_can n j h
    | cons d p =>
      have ht : List.replicate h (blank n) = p ++ (a :: t) := (List.cons.inj hw).2
      have ha : a ∈ List.replicate h (blank n) := by
        rw [ht]
        exact List.mem_append.mpr (.inr (by simp))
      rw [blank_mem ha] at hc
      cases hc

/-- At positive width, budget and height the extremum has a nonempty domain. -/
theorem rect_nonempty (n j m : Nat) (hn : 0 < n) (hj : 0 < j) (hm : 0 < m) :
    ∃ w : List (Pins n), w.length = m ∧ (rect n j).minimal w := by
  cases m with
  | zero => omega
  | succ h =>
    exact ⟨tip n :: List.replicate h (blank n), by simp, tip_minimal n j h hn hj⟩



/-- The objective counts occupied cells across complete rows and
ignores both the common frame and all guessed completion colours. -/
def countWord {n : Nat} (w : List (Pins n)) : Nat := (w.map pinCount).sum

theorem countWord_le {n : Nat} (w : List (Pins n)) :
    countWord w ≤ n * w.length := by
  induction w with
  | nil => simp [countWord]
  | cons a w ih =>
    have hp := pinCount_le a
    have eq : countWord (a :: w) = pinCount a + countWord w := by simp [countWord]
    rw [eq, List.length_cons, Nat.mul_succ]
    omega

/-- The nonempty set of natural numbers below a bound has a maximum.
The argument only tests membership of the highest candidate. -/
theorem top_exists (P : Nat → Prop) (bound : Nat)
    (ne : ∃ k, P k) (hb : ∀ k, P k → k ≤ bound) :
    ∃ k, P k ∧ ∀ l, P l → l ≤ k := by
  classical
  induction bound with
  | zero =>
    obtain ⟨k, hk⟩ := ne
    exact ⟨k, hk, fun l hl => Nat.le_trans (hb l hl) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases e : P (b+1)
    · exact ⟨b+1, e, hb⟩
    · apply ih
      intro k hk
      have h := hb k hk
      have hne : k ≠ b+1 := by
        intro h'
        exact e (h' ▸ hk)
      omega

/-- A numerical objective value realised on the given framed board. -/
def attained (n j m p : Nat) : Prop :=
  ∃ w : List (Pins n), w.length = m ∧ (rect n j).minimal w ∧ countWord w = p

theorem maximum_exists (n j m : Nat) (hn : 0 < n) (hj : 0 < j) (hm : 0 < m) :
    ∃ p, attained n j m p ∧ ∀ q, attained n j m q → q ≤ p := by
  obtain ⟨w, hw, he⟩ := rect_nonempty n j m hn hj hm
  apply top_exists (attained n j m) (n*m)
  · exact ⟨countWord w, w, hw, he, rfl⟩
  · rintro k ⟨v, hv, _, rfl⟩
    exact hv ▸ countWord_le v

/-- For zero dimensions or empty palette, set the unused default to 0. -/
noncomputable def optimum (n j m : Nat) : Nat :=
  if h : 0 < n ∧ 0 < j ∧ 0 < m then
    Classical.choose (maximum_exists n j m h.1 h.2.1 h.2.2)
  else 0

theorem optimum_spec (n j m : Nat) (hn : 0 < n) (hj : 0 < j) (hm : 0 < m) :
    attained n j m (optimum n j m) ∧ ∀ q, attained n j m q → q ≤ optimum n j m := by
  rw [optimum, dif_pos (show 0 < n ∧ 0 < j ∧ 0 < m from ⟨hn,hj,hm⟩)]
  exact Classical.choose_spec (maximum_exists n j m hn hj hm)

/-- A single certificate for passing to a weighted automaton: the
maximum is realised, and every accepted word has at most its weight. -/
theorem optimum_accept (n j m : Nat) (hn : 0 < n) (hj : 0 < j) (hm : 0 < m) :
    (∃ w : List (Pins n), w.length = m ∧
       (rect n j).accept (w.foldl (rect n j).step (rect n j).start) ∧
       countWord w = optimum n j m) ∧
    ∀ v : List (Pins n), v.length = m →
       (rect n j).accept (v.foldl (rect n j).step (rect n j).start) →
       countWord v ≤ optimum n j m := by
  obtain ⟨⟨w, hw, valid, val⟩, upper⟩ := optimum_spec n j m hn hj hm
  refine ⟨⟨w, hw, ((rect n j).accept_fold_iff w).mpr valid, val⟩, ?_⟩
  intro v hv accept
  exact upper (countWord v) ⟨v, hv, ((rect n j).accept_fold_iff v).mp accept, rfl⟩

/-- The pin budget does not change any completion constraints. -/
private theorem rect_walk_eq (n j k : Nat) (w : List (Pins n)) (x y : Full n) :
    (rect n j).walk x w y ↔ (rect n k).walk x w y := by
  induction w generalizing x with
  | nil => simp [Machine.walk]
  | cons a w ih =>
    constructor
    · rintro ⟨z, h, path⟩
      exact ⟨z, h, (ih z).mp path⟩
    · rintro ⟨z, h, path⟩
      exact ⟨z, h, (ih z).mpr path⟩

theorem rect_can_eq (n j k : Nat) (w : List (Pins n)) :
    (rect n j).can w ↔ (rect n k).can w := by
  constructor
  · rintro ⟨y, ⟨x, first, path⟩, last⟩
    exact ⟨y, ⟨x, first, (rect_walk_eq n j k w x y).mp path⟩, last⟩
  · rintro ⟨y, ⟨x, first, path⟩, last⟩
    exact ⟨y, ⟨x, first, (rect_walk_eq n j k w x y).mpr path⟩, last⟩

/-- Every valid obstruction for a smaller budget also works for a larger one. -/
theorem rect_minimal_mono (n j k : Nat) (le : j ≤ k) (w : List (Pins n))
    (h : (rect n j).minimal w) : (rect n k).minimal w := by
  obtain ⟨⟨p, hp, cover⟩, blocked, releases⟩ := h
  refine ⟨⟨p, Nat.le_trans hp le, cover⟩, ?_, ?_⟩
  · exact fun hc => blocked ((rect_can_eq n j k w).mpr hc)
  · exact fun v hv => (rect_can_eq n j k v).mp (releases v hv)

/-- In particular this implies nonnegativity of the three-minus-two gap. -/
theorem optimum_mono (n j k m : Nat) (hn : 0 < n) (hj : 0 < j) (hm : 0 < m)
    (le : j ≤ k) : optimum n j m ≤ optimum n k m := by
  obtain ⟨w, hw, h, p⟩ := (optimum_spec n j m hn hj hm).1
  exact (optimum_spec n k m hn (Nat.lt_of_lt_of_le hj le) hm).2 _
    ⟨w, hw, rect_minimal_mono n j k le w h, p⟩

end Strip.Grid
