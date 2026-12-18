module

public import BrocardErdos.ScanDefs

@[expose] public section

/-!
# Data and test for the Theorem C scan (no Mathlib); soundness is in `ScanC.lean`

A hint packs a prime index `i` (5 bits) and `u0, u1, u2, v0, v1` (16 bits each). With `c = n! mod p`
and `T = z^p mod (z^3 - z - c)`, the test checks `u (T - z) + v (z^3 - z - c) = 1` in `F_p[z]`.
-/

namespace ScanC

def primes : List Nat := [50021,50023,50033,50047,50051,50053,50069,50077,50087,50093,50101,50111,50119,50123,50129,50131,50147,50153,50159,50177,50207,50221,50227,50231,50261,50263,50273,50287,50291,50311,50321,50329]

def M : Nat := primes.foldl (· * ·) 1

/-- Multiplication in `F_p[z]/(z^3 - z - c)`, elements as `(a0, a1, a2)`. -/
def mulT (p c : Nat) (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  ((a.1*b.1 + c*(a.2.1*b.2.2 + a.2.2*b.2.1)) % p,
   (a.1*b.2.1 + a.2.1*b.1 + (a.2.1*b.2.2 + a.2.2*b.2.1) + c*(a.2.2*b.2.2)) % p,
   (a.1*b.2.2 + a.2.1*b.2.1 + a.2.2*b.1 + a.2.2*b.2.2) % p)

/-- `powT p c k e b = b^e` when `e < 2^k`. -/
def powT (p c : Nat) : Nat → Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, _ => (1, 0, 0)
  | k + 1, e, b =>
    if e == 0 then (1, 0, 0) else
      let r := powT p c k (e / 2) (mulT p c b b)
      if e % 2 == 1 then mulT p c r b else r

/-- The five coefficient equations of `u (T - z) + v (z^3 - z - c) = 1`. -/
def check (p c u0 u1 u2 v0 v1 : Nat) : Bool :=
  let t := powT p c 17 p (0, 1, 0)
  let q0 := t.1
  let q1 := t.2.1 + p - 1
  let q2 := t.2.2
  let f0 := p - c
  let f1 := p - 1
  ((u0*q0 + v0*f0) % p == 1) &&
  ((u0*q1 + u1*q0 + v0*f1 + v1*f0) % p == 0) &&
  ((u0*q2 + u1*q1 + u2*q0 + v1*f1) % p == 0) &&
  ((u1*q2 + u2*q1 + v0) % p == 0) &&
  ((u2*q2 + v1) % p == 0)

def okC (_n F h : Nat) : Bool :=
  let i := h % 32
  i < primes.length &&
    (let p := primes.getD i 0
     check p (F % p) ((h >>> 5) % 65536) ((h >>> 21) % 65536) ((h >>> 37) % 65536)
       ((h >>> 53) % 65536) ((h >>> 69) % 65536))

end ScanC
