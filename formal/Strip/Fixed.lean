import Strip.ThreeRows

/-!
# Checking arbitrary finite lists of release witnesses

Each packed natural encodes one full row. A test checks adjacent
columns once, and a separate lemma recovers the two-index edge condition.
The release induction keeps the unmodified prefix in the statement.
-/
namespace Strip.Fixed

open Grid ThreeRows

variable {n j : Nat}

abbrev Local (x : Full n) (a : Pins n) (y : Full n) : Prop :=
  (∀ i, x i ≠ y i) ∧
  (∀ i : Fin n, ∀ h : i.val+1 < n, y i ≠ y ⟨i.val+1,h⟩) ∧
  (∀ i : Fin n, (i.val=0 ∨ i.val+1=n) → y i ≠ 1) ∧
  (∀ i, a i = none ∨ a i = some (y i))

theorem actual {x y : Full n} {a : Pins n} (ok : Local x a y) :
    (rect n j).edge x a y := by
  refine edge ⟨ok.1, ?_, ok.2.2⟩
  intro i k next
  have h : i.val+1 < n := by omega
  have eq : k = ⟨i.val+1,h⟩ := Fin.ext next.symm
  rw [eq]
  exact ok.2.1 i h

def test (x : Full n) : List (Pins n) → List Nat → Bool
  | [], [] => decide (∀ i, x i ≠ 1)
  | a :: w, b :: s => decide (Local x a (full b)) && test (full b) w s
  | _, _ => false

theorem run {w : List (Pins n)} {s : List Nat} {x : Full n}
    (ok : test x w s = true) :
    ∃ y, (rect n j).walk x w y ∧ (rect n j).stop y := by
  induction w generalizing x s with
  | nil =>
    cases s with
    | nil =>
      rw [test] at ok
      have bottom : ∀ i, x i ≠ 1 := of_decide_eq_true ok
      exact ⟨x, rfl, bottom⟩
    | cons => simp [test] at ok
  | cons a w ih =>
    cases s with
    | nil => simp [test] at ok
    | cons b s =>
      rw [test, Bool.and_eq_true] at ok
      obtain ⟨y, path, last⟩ := ih ok.2
      exact ⟨y, ⟨full b, actual (of_decide_eq_true ok.1), path⟩, last⟩

theorem complete {w : List (Pins n)} {s : List Nat}
    (ok : test (fun _ => 1) w s = true) : (rect n j).can w := by
  obtain ⟨y, path, last⟩ := run (j := j) ok
  exact ⟨y, ⟨fun _ => 1, fun _ => rfl, path⟩, last⟩

def Safe (j : Nat) (u w : List (Pins n)) : Prop :=
  ∀ v, (rect n j).one w v → (rect n j).can (u ++ v)

theorem done {u : List (Pins n)} : Safe j u [] := by
  rintro _ ⟨t, s, a, b, _, loc, _⟩
  simp at loc

theorem step {u w : List (Pins n)} {a : Pins n} (data : Fin n → List Nat)
    (here : ∀ i, a i = none ∨
      test (fun _ => 1) (u ++ (erase a i :: w)) (data i) = true)
    (later : Safe j (u ++ [a]) w) : Safe j u (a :: w) := by
  rintro v ⟨t, s, old, new, how, loc, out⟩
  cases t with
  | nil =>
    simp at loc
    obtain ⟨rfl, rfl⟩ := loc
    obtain ⟨i, c, pin, changed⟩ := how
    have eq : new = erase a i := funext changed
    have present : a i ≠ none := by rw [pin]; simp
    rw [out, eq]
    exact complete ((here i).resolve_left present)
  | cons d t =>
    simp only [List.cons_append, List.cons.injEq] at loc
    obtain ⟨rfl, rfl⟩ := loc
    have rest := later (t ++ new :: s) ⟨t, s, old, new, how, rfl, rfl⟩
    rw [out]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using rest

theorem witness {w : List (Pins n)} {p m : Nat} (palette : List (Fin 4))
    (len : w.length = m) (count : countWord w = p) (size : palette.length ≤ j)
    (allowed : ∀ a ∈ w, Palette a palette)
    (deny : ¬ (rect n j).can w) (drops : Safe j [] w) :
    attained n j m p := by
  refine ⟨w, len, ⟨⟨palette, size, ?_⟩, deny, drops⟩, count⟩
  rintro c ⟨a, mem, i, pin⟩
  exact in_palette (allowed a mem) pin

end Strip.Fixed
