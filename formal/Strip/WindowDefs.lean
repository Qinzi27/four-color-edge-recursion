import Strip.Tile

/-! Local constraints read by the finite width-fifteen proof. -/
namespace Strip.Window
open Tile
abbrev Row := Fin 15 → CellCode

def allC (p : Fin 15 → Prop) : Prop :=
  p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14
def anyC (p : Fin 15 → Prop) : Prop :=
  p 0 ∨ p 1 ∨ p 2 ∨ p 3 ∨ p 4 ∨ p 5 ∨ p 6 ∨ p 7 ∨ p 8 ∨ p 9 ∨ p 10 ∨ p 11 ∨ p 12 ∨ p 13 ∨ p 14
def pairs (p : Fin 15 → Fin 15 → Prop) : Prop :=
  p 0 1 ∧ p 1 2 ∧ p 2 3 ∧ p 3 4 ∧ p 4 5 ∧ p 5 6 ∧ p 6 7 ∧ p 7 8 ∧ p 8 9 ∧ p 9 10 ∧ p 10 11 ∧ p 11 12 ∧ p 12 13 ∧ p 13 14

def X (b : Row) (i : Fin 15) : Prop := (b i).x = true
def U (b : Row) (i : Fin 15) : Prop := (b i).u = true
def P (b : Row) (i : Fin 15) : Prop := ¬ X b i ∧ ¬ U b i
def line (b : Row) : Prop :=
  allC (fun i => Good (b i)) ∧
  pairs (fun i j => Link (b i) (b j) (b i).e (b j).w) ∧
  (X b 0 → (b 0).w = 0) ∧ (X b 14 → (b 14).e = 0)
def stack (b y : Row) : Prop :=
  allC (fun i => Link (b i) (y i) (b i).s (y i).n) ∧
  pairs (fun i j => X b i → X b j → X y i → X y j → False)
def top (b : Row) : Prop := pairs (fun i j => Parallel (b i) (b j) (b i).n (b j).n)
def bot (b : Row) : Prop := pairs (fun i j => Parallel (b i) (b j) (b i).s (b j).s)
def rimN (b : Row) : Prop := allC (fun i => X b i → (b i).n = 0)
def rimS (b : Row) : Prop := allC (fun i => X b i → (b i).s = 0)
def cross (b y : Row) : Prop := anyC (fun i => X b i ∧ X y i)
def defect (y : Row) : Prop :=
  X y 0 ∨ X y 14 ∨ anyC (U y) ∨ ¬ pairs (fun i j => X y i → X y j → False)
def backed (b y w : Row) : Prop :=
  (P y 0 → X b 0 ∨ X w 0 ∨ X y 1) ∧
  (P y 1 → X b 1 ∨ X w 1 ∨ X y 0 ∨ X y 2) ∧
  (P y 2 → X b 2 ∨ X w 2 ∨ X y 1 ∨ X y 3) ∧
  (P y 3 → X b 3 ∨ X w 3 ∨ X y 2 ∨ X y 4) ∧
  (P y 4 → X b 4 ∨ X w 4 ∨ X y 3 ∨ X y 5) ∧
  (P y 5 → X b 5 ∨ X w 5 ∨ X y 4 ∨ X y 6) ∧
  (P y 6 → X b 6 ∨ X w 6 ∨ X y 5 ∨ X y 7) ∧
  (P y 7 → X b 7 ∨ X w 7 ∨ X y 6 ∨ X y 8) ∧
  (P y 8 → X b 8 ∨ X w 8 ∨ X y 7 ∨ X y 9) ∧
  (P y 9 → X b 9 ∨ X w 9 ∨ X y 8 ∨ X y 10) ∧
  (P y 10 → X b 10 ∨ X w 10 ∨ X y 9 ∨ X y 11) ∧
  (P y 11 → X b 11 ∨ X w 11 ∨ X y 10 ∨ X y 12) ∧
  (P y 12 → X b 12 ∨ X w 12 ∨ X y 11 ∨ X y 13) ∧
  (P y 13 → X b 13 ∨ X w 13 ∨ X y 12 ∨ X y 14) ∧
  (P y 14 → X b 14 ∨ X w 14 ∨ X y 13)
def middle (b y w : Row) : Prop :=
  line b ∧ line y ∧ line w ∧ stack b y ∧ stack y w ∧ top b ∧ bot w ∧
  cross b y ∧ cross w y ∧ defect y ∧ backed b y w
def side (y b : Row) : Prop :=
  anyC (U b) ∧ ((X b 0 ∧ X y 0 ∧ X y 1) ∨ (X b 14 ∧ X y 14 ∧ X y 13))
def five (b : Row) (h : Fin 15 → Prop) : Prop :=
  (h 1 ∧ h 2 ∧ h 3 ∧ (X b 0 ∨ X b 4)) ∨
  (h 2 ∧ h 3 ∧ h 4 ∧ (X b 1 ∨ X b 5)) ∨
  (h 3 ∧ h 4 ∧ h 5 ∧ (X b 2 ∨ X b 6)) ∨
  (h 4 ∧ h 5 ∧ h 6 ∧ (X b 3 ∨ X b 7)) ∨
  (h 5 ∧ h 6 ∧ h 7 ∧ (X b 4 ∨ X b 8)) ∨
  (h 6 ∧ h 7 ∧ h 8 ∧ (X b 5 ∨ X b 9)) ∨
  (h 7 ∧ h 8 ∧ h 9 ∧ (X b 6 ∨ X b 10)) ∨
  (h 8 ∧ h 9 ∧ h 10 ∧ (X b 7 ∨ X b 11)) ∨
  (h 9 ∧ h 10 ∧ h 11 ∧ (X b 8 ∨ X b 12)) ∨
  (h 10 ∧ h 11 ∧ h 12 ∧ (X b 9 ∨ X b 13)) ∨
  (h 11 ∧ h 12 ∧ h 13 ∧ (X b 10 ∨ X b 14))
def runN (b y : Row) := five b (fun i => X b i ∧ (X y i ∨ ¬ Pin (b i).n))
def runS (w y : Row) := five w (fun i => X w i ∧ (X y i ∨ ¬ Pin (w i).s))

end Strip.Window
