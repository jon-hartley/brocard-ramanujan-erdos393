module

public import BrocardErdos.ScanBDefs

@[expose] public section

/-! Data and test for the Theorem A scan (no Mathlib); soundness is in `ScanA.lean`.
It reuses the primes and non-residues of the Theorem B scan. -/

namespace ScanA

def M : Nat := ScanB.M

/-- The test at `n` with `F = n! mod M`; the hint packs the prime index (5 bits) and `w` (20 bits),
with `w^2 ≡ g (n! + 1) (mod p)`. -/
def okA (_n F h : Nat) : Bool :=
  let i := h % 32
  let w := h / 32
  i < ScanB.primes.length &&
    (let p := ScanB.primes.getD i 0
     let g := ScanB.nonres.getD i 0
     w % p != 0 && w * w % p == g * ((F % p + 1) % p) % p)

end ScanA
