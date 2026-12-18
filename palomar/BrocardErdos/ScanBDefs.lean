module

public import BrocardErdos.ScanDefs

@[expose] public section

/-! Data and test for the Theorem B scan (no Mathlib); soundness is in `ScanB.lean`. -/

namespace ScanB

def primes : List Nat := [1000003,1000033,1000037,1000039,1000081,1000099,1000117,1000121,1000133,1000151,1000159,1000171,1000183,1000187,1000193,1000199,1000211,1000213,1000231,1000249,1000253,1000273,1000289,1000291,1000303,1000313,1000333,1000357,1000367,1000381,1000393,1000397]
def nonres : List Nat := [2,5,2,3,7,2,2,3,2,11,3,2,3,2,3,7,2,2,3,7,2,5,3,2,3,3,2,2,5,2,5,2]

def M : Nat := primes.foldl (· * ·) 1

/-- The test at `n` with `F = n! mod M`; the hint packs the prime index (5 bits) and `w` (20 bits). -/
def okB (_n F h : Nat) : Bool :=
  let i := h % 32
  let w := h / 32
  i < primes.length &&
    (let p := primes.getD i 0
     let g := nonres.getD i 0
     w % p != 0 && w * w % p == g * ((4 * (F % p) + 1) % p) % p)

end ScanB
