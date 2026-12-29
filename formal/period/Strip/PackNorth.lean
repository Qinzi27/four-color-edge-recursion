import Strip.PackFinite
namespace Strip.PackWindow
open PackLowCost PackTile
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checked
    (a0 a1 : Fin 15 → CellCode)
    (b0 b1 : Fin 15 → CellCode)
    (y0 y1 : Fin 15 → CellCode)
    (w0 w1 : Fin 15 → CellCode)
    (z0 z1 : Fin 15 → CellCode) :
    let a := full a0 a1
    let b := full b0 b1
    let y := full y0 y1
    let w := full w0 w1
    let z := full z0 z1
    admissible a b y w z → cheap b y w → small a b y → mild y w z → False := by
  window_proof

theorem north (a b y w z : Row) :
    admissible a b y w z → cheap b y w → small a b y → mild y w z → False := by
  simpa only [unpack] using checked
    (first a) (last a)
    (first b) (last b)
    (first y) (last y)
    (first w) (last w)
    (first z) (last z)

end Strip.PackWindow
