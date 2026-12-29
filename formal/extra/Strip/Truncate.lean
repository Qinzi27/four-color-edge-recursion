import Strip.PropTrace

namespace Strip.Truncate
set_option maxHeartbeats 0
set_option maxRecDepth 90000

abbrev Letters := Nat → Nat → Fin 4

def pick (c t : Nat) : Nat :=
  if c = 12 then (if t = 2 ∨ t = 3 then t+6 else if 7 < t then t+2 else t)
  else if c < t then t+2 else t

def get (l : Letters) (t i : Nat) :=
  match t with
  | 0 => l 0 i
  | 1 => l 1 i
  | 2 => l 2 i
  | 3 => l 3 i
  | 4 => l 4 i
  | 5 => l 5 i
  | 6 => l 6 i
  | 7 => l 7 i
  | 8 => l 8 i
  | 9 => l 9 i
  | 10 => l 10 i
  | 11 => l 11 i
  | 12 => l 12 i
  | 13 => l 13 i
  | _ => l 14 i

def all (p : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => all p n ∧ p n

def groups (p : Nat → Prop) := p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5
def pairs (p : Nat → Nat → Prop) := p 0 1 ∧ p 1 2 ∧ p 2 3 ∧ p 3 4 ∧ p 4 5

def flip (l r : Letters) (i t u : Nat) :=
  get l t i = get r u i ∧ get r t i = get l u i

def step (l r : Letters) (p : Nat → Bool) (i j t u : Nat) :=
  get l t i ≠ get l u i ∧ get r t i ≠ get r u i ∧
  ((if j % 2 = 0 then p i = true else p i = false) → flip l r i t u)

def input (l r : Letters) (p : Nat → Bool) :=
  get l 0 0 = 0 ∧ get r 0 0 = 1 ∧
  all (fun t =>
    groups (fun i => get l t i ≠ 3 ∧ get r t i ≠ 3 ∧ get l t i ≠ get r t i) ∧
    pairs (fun i j => get r t i ≠ get l t j)) 15 ∧
  all (fun t =>
    groups (fun i => step l r p i t t (t+1)) ∧
    flip l r 0 t (t+1) ∧ flip l r 5 t (t+1)) 14

def ok (l r : Letters) (p : Nat → Bool) (i c : Nat) :=
  all (fun t => step l r p i t (pick c t) (pick c (t+1))) 12 ∧
  (all (fun t => flip l r i (pick c t) (pick c (t+1))) 12 →
   all (fun t => flip l r i t (t+1)) 14)

def fits (l r : Letters) (i j a b : Nat) :=
  all (fun t => get r (pick a t) i ≠ get l (pick b t) j) 13

abbrev Reach := Nat → Nat → Bool

def push (l r : Letters) (p : Nat → Bool) (d : Reach) (i j : Nat) :=
  all (fun c => d i c = true →
    all (fun b => ok l r p j b → fits l r i j c b → d j b = true) 13) 13

theorem cross (l r : Letters) (p : Nat → Bool) (d : Reach) :
    input l r p →
    all (fun c => ok l r p 1 c → d 1 c = true) 13 →
    push l r p d 1 2 → push l r p d 2 3 → push l r p d 3 4 →
    all (fun c => d 4 c = false) 13 → False := by
  window_proof

end Strip.Truncate
