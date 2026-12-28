import Strip.Fixed
import Strip.Seam

/-!
# Finite release tables with zero, one or two repeatable seams

A full picture is divided at actual cut rows. Every segment is checked
as a walk with fixed endpoints. Reusing the same rows with an incoming
edge from the last row gives a genuine loop. A bridge, when required,
precedes the right loop and is checked only once.
-/
namespace Strip.Splice

open Grid ThreeRows Seam

variable {n j : Nat}

abbrev Word (n : Nat) := List (Pins n)
abbrev Rows := List Nat

def path (x : Full n) : Word n → Rows → Full n → Bool
  | [], [], y => decide (∀ i, x i = y i)
  | a :: w, v :: s, y => decide (Fixed.Local x a (full v)) && path (full v) w s y
  | _, _, _ => false

theorem sound {x y : Full n} {w : Word n} {s : Rows}
    (h : path x w s y = true) : (rect n j).walk x w y := by
  induction w generalizing x s with
  | nil =>
    cases s with
    | nil =>
      rw [path] at h
      have eq : ∀ i, x i = y i := of_decide_eq_true h
      exact funext eq
    | cons => simp [path] at h
  | cons a w ih =>
    cases s with
    | nil => simp [path] at h
    | cons b s =>
      rw [path, Bool.and_eq_true] at h
      exact ⟨full b, Fixed.actual (of_decide_eq_true h.1), ih h.2⟩

def lastRow (s : Rows) : Full n := full (s.getLast?.getD 0)

structure Record where
  initial : Rows
  marked : Rows
  bridge : Rows
  repeated : Rows
  bottom : Rows

/-- For a left loop, initial covers A D and marked covers E.
Without it, initial covers A E, where E may be empty. -/
def origin (j : Nat) (a d e : Word n) (left : Bool) : Full n → Prop :=
  if left then LeftLoop (rect n j) a d e else (rect n j).ends (a ++ e)

def entry (left : Bool) (r : Record) : Full n :=
  if left then lastRow r.marked else lastRow r.initial

def startOK (a d e : Word n) (left : Bool) (r : Record) : Bool :=
  if left then
    path (fun _ => 1) (a ++ d) r.initial (lastRow r.initial) &&
      (path (lastRow r.initial) d (r.initial.drop a.length) (lastRow r.initial) &&
       path (lastRow r.initial) e r.marked (lastRow r.marked))
  else path (fun _ => 1) (a ++ e) r.initial (lastRow r.initial)

variable {a d e z : Word n} {left delay : Bool} {r : Record}

theorem start_sound (h : startOK a d e left r = true) :
    origin j a d e left (entry left r) := by
  cases left with
  | false =>
    change path (fun _ => 1) (a ++ e) r.initial (lastRow r.initial) = true at h
    exact ⟨fun _ => 1, fun _ => rfl, sound h⟩
  | true =>
    change (path (fun _ => 1) (a ++ d) r.initial (lastRow r.initial) &&
      (path (lastRow r.initial) d (r.initial.drop a.length) (lastRow r.initial) &&
       path (lastRow r.initial) e r.marked (lastRow r.marked))) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨lastRow r.initial, ⟨fun _ => 1, fun _ => rfl, sound h.1⟩,
      sound h.2.1, sound h.2.2⟩

/-- A delayed right loop must first traverse a complete unmodified D. -/
def source (j : Nat) (a d e : Word n) (left delay : Bool) : Full n → Prop :=
  if delay then Next (rect n j) (origin j a d e left) d else origin j a d e left

def pivot (left delay : Bool) (r : Record) : Full n :=
  if delay then lastRow r.bridge else entry left r

def preOK (a d e : Word n) (left delay : Bool) (r : Record) : Bool :=
  startOK a d e left r &&
    (if delay then path (entry left r) d r.bridge (lastRow r.bridge) else true)

theorem pre_sound (h : preOK a d e left delay r = true) :
    source j a d e left delay (pivot left delay r) := by
  rw [preOK, Bool.and_eq_true] at h
  cases delay with
  | false => exact start_sound h.1
  | true =>
    have b : path (entry left r) d r.bridge (lastRow r.bridge) = true := h.2
    exact ⟨entry left r, start_sound h.1, sound b⟩

def linkOK (a d e z : Word n) (left delay : Bool) (r : Record) : Bool :=
  preOK a d e left delay r && Fixed.test (pivot left delay r) z r.bottom

def readyOK (a d e z : Word n) (left delay : Bool) (r : Record) : Bool :=
  preOK a d e left delay r &&
  (path (pivot left delay r) d r.repeated (lastRow r.repeated) &&
  (path (lastRow r.repeated) d r.repeated (lastRow r.repeated) &&
   Fixed.test (lastRow r.repeated) z r.bottom))

theorem link_sound (h : linkOK a d e z left delay r = true) :
    Link (rect n j) (source j a d e left delay) z := by
  rw [linkOK, Bool.and_eq_true] at h
  obtain ⟨y, walk, stop⟩ := Fixed.run (j := j) h.2
  exact ⟨pivot left delay r, y, pre_sound h.1, walk, stop⟩

theorem ready_sound (h : readyOK a d e z left delay r = true) :
    Ready (rect n j) (source j a d e left delay) d z := by
  simp only [readyOK, Bool.and_eq_true] at h
  obtain ⟨y, walk, stop⟩ := Fixed.run (j := j) h.2.2.2
  exact ⟨lastRow r.repeated, y, ⟨pivot left delay r, pre_sound h.1, sound h.2.1⟩,
    sound h.2.2.1, walk, stop⟩

/-- A singleton record loops immediately. A pair gives the one-copy
completion, followed by a two-copy completion with the second looping. -/
def posOK (a d e z : Word n) (left : Bool) : List Record → Bool
  | [one] => readyOK a d e z left false one
  | [one, two] => linkOK a d e z left true one && readyOK a d e z left true two
  | _ => false

theorem pos_sound {rs : List Record} (h : posOK a d e z left rs = true) :
    Positive (rect n j) (origin j a d e left) d z := by
  match rs with
  | [one] =>
    rw [posOK] at h
    exact Or.inl (ready_sound h)
  | [one, two] =>
    rw [posOK, Bool.and_eq_true] at h
    exact Or.inr ⟨link_sound h.1, ready_sound h.2⟩
  | [] => simp [posOK] at h
  | _ :: _ :: _ :: _ => simp [posOK] at h

def anyOK (a d e z : Word n) (left : Bool) : List Record → Bool
  | [] => false
  | zero :: rs => linkOK a d e z left false zero && posOK a d e z left rs

theorem any_sound {rs : List Record} (h : anyOK a d e z left rs = true) :
    AnyCount (rect n j) (origin j a d e left) d z := by
  cases rs with
  | nil => simp [anyOK] at h
  | cons zero tail =>
    rw [anyOK, Bool.and_eq_true] at h
    exact ⟨link_sound h.1, pos_sound h.2⟩

def outerOK (a d z : Word n) := posOK a d [] z false

theorem outer_sound {rs : List Record} (h : outerOK a d z rs = true) :
    Outer (rect n j) a d z := by
  have proof := pos_sound (j := j) (a := a) (d := d) (e := []) (z := z) (left := false) h
  change Positive (rect n j) ((rect n j).ends (a ++ [])) d z at proof
  rw [List.append_nil] at proof
  exact proof

abbrev Duo := List Record × List Record

def middleOK (a d e z : Word n) (v : Duo) :=
  anyOK a d e z false v.1 && anyOK a d e z true v.2

theorem middle_sound {v : Duo} (h : middleOK a d e z v = true) :
    Middle (rect n j) a d e z := by
  rw [middleOK, Bool.and_eq_true] at h
  exact ⟨any_sound h.1, any_sound h.2⟩

/-- All possible releases inside a given segment, with an arbitrary
predicate on the resulting word. P can incorporate either other segment. -/
def Every (j : Nat) (P : Word n → Prop) (u w : Word n) : Prop :=
  ∀ v, (rect n j).one w v → P (u ++ v)

theorem done {u : Word n} {P : Word n → Prop} : Every j P u [] := by
  rintro _ ⟨t, s, a, b, _, loc, _⟩
  simp at loc

theorem step {α : Type} {P : Word n → Prop} {u w : Word n} {row : Pins n}
    (check : Word n → α → Bool) (data : Fin n → α)
    (correct : ∀ {v b}, check v b = true → P v)
    (here : ∀ i, row i = none ∨ check (u ++ (erase row i :: w)) (data i) = true)
    (later : Every j P (u ++ [row]) w) : Every j P u (row :: w) := by
  rintro v ⟨t, s, old, new, how, loc, out⟩
  cases t with
  | nil =>
    simp at loc
    obtain ⟨rfl, rfl⟩ := loc
    obtain ⟨i, c, pin, changed⟩ := how
    have eq : new = erase row i := funext changed
    have present : row i ≠ none := by rw [pin]; simp
    rw [out, eq]
    exact correct ((here i).resolve_left present)
  | cons h t =>
    simp only [List.cons_append, List.cons.injEq] at loc
    obtain ⟨rfl, rfl⟩ := loc
    have rest := later (t ++ new :: s) ⟨t, s, old, new, how, rfl, rfl⟩
    rw [out]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using rest

end Strip.Splice
