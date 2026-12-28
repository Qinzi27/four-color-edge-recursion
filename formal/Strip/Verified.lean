import Strip.Examples
import Strip.Short
import Strip.Medium
import Strip.Tall
import Strip.Large
import Strip.Bridge

/-!
# Supplying all four fixed-board fields of Widths.Inputs

Each attainable weight is proved from the actual board. Only the
six repeatable families remain as parameters on the lower side.
Upper scan evidence is independent of these lower constructions.
-/
namespace Strip.Verified

open Grid Widths

theorem fixed15b2 : Widths.Fixed 15 2 two15 [3, 5, 7, 9, 13, 19, 21, 35, 41, 63] := by
  intro m mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Examples.w15b2.realized
  · exact Short.w15b2h5.realized
  · exact Short.w15b2h7.realized
  · exact Short.w15b2h9.realized
  · exact Medium.w15b2h13.realized
  · exact Medium.w15b2h19.realized
  · exact Medium.w15b2h21.realized
  · exact Tall.w15b2h35.realized
  · exact Tall.w15b2h41.realized
  · exact Large.w15b2h63.realized

theorem fixed15b3 : Widths.Fixed 15 3 three15 [3, 5, 7, 9] := by
  intro m mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact Examples.w15b3.realized
  · exact Short.w15b3h5.realized
  · exact Short.w15b3h7.realized
  · exact Short.w15b3h9.realized

theorem fixed18b2 : Widths.Fixed 18 2 two18 [3, 5, 7, 11, 17, 23] := by
  intro m mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Examples.w18b2.realized
  · exact Short.w18b2h5.realized
  · exact Short.w18b2h7.realized
  · exact Medium.w18b2h11.realized
  · exact Medium.w18b2h17.realized
  · exact Medium.w18b2h23.realized

theorem fixed18b3 : Widths.Fixed 18 3 three18 [3, 5, 7, 9, 15] := by
  intro m mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact Examples.both18
  · exact Short.w18b3h5.realized
  · exact Short.w18b3h7.realized
  · exact Short.w18b3h9.realized
  · exact Medium.w18b3h15.realized


structure Repeats : Prop where
  stair : Template 15 2 9 2 74 18
  comb0 : Template 18 2 3 3 36 34
  comb1 : Template 18 2 4 3 36 34
  comb2 : Template 18 2 5 3 38 34
  loop15 : Template 15 3 9 2 82 20
  loop18 : Template 18 3 9 2 98 24

theorem inputs (h : Repeats) : Inputs :=
  ⟨h.stair, h.comb0, h.comb1, h.comb2, h.loop15, h.loop18,
   fixed15b2, fixed15b3, fixed18b2, fixed18b3⟩

theorem profile15 (w : Repeats) (h : Bridge.Evidence15) :
    (∀ m : Nat, 3 ≤ m → m%2 = 1 → gap 15 m = Concrete.gap15 m) ∧
      Concrete.Profile (gap 15) 1 1 65 2 2 :=
  Bridge.from_scans15 (inputs w) h

theorem profile18 (w : Repeats) (h : Bridge.Evidence18) :
    (∀ m : Nat, 3 ≤ m → m%2 = 1 → gap 18 m = Concrete.gap18 m) ∧
      Concrete.Profile (gap 18) 2 3 25 6 4 :=
  Bridge.from_scans18 (inputs w) h

end Strip.Verified
