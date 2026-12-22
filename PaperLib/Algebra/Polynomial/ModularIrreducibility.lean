module

public import PaperLib.NumberTheory.AlgebraicIntegers.RealSturm
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.Polynomial.FactorDegrees

import PaperLib.Algebra.Polynomial.JoukowskyLift
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.CharP.Frobenius.Fixed

/-!
# Computable Modular Polynomial Irreducibility Certification

Computable `List ℕ` modular polynomial arithmetic over $\mathbb{F}_p$, Rabin's irreducibility
test via a precomputed Frobenius basis and high-to-low remainder loop, and two-prime
factor-degree subset-sum exclusion linked to `Polynomial.factorDegrees` and irreducibility over
$\mathbb{F}_p[X]$, $\mathbb{Z}[X]$, and $\mathbb{Q}[X]$.

## Main declarations

- Computable engine (`@[expose]`): `natPowMod`, `modInvNat`, `revTrim`, `polyModTrim`,
  `listAddRaw`, `polyModAdd`, `polyModSub`, `mulRaw`, `polyModMul`, `stripZeros`,
  `revSubScaled1`, `polyModRem`, `polyModGcd`, `polyModPowMod`, `polyModDeriv`, `intListMod`,
  `intListTrim`, `isMonicIntList`.
- Certificates: `primeDivs`, `frobBasis`, `addScaledRaw`, `frobStep`, `rabinIrredBool`,
  `factorDegsCertBool`, `subsetSumsMask`, `subsetSumsLe`, `twoPrimeDisjointDegsBool`.
- Algebraic bridge & soundness: `natListToZModPoly`, `@[simp]` congruence lemmas,
  `isMonicIntList_iff`, `monic_and_natDegree_of_isMonicIntList`,
  `irreducible_mod_of_rabinIrredBool`, `irreducible_of_rabinIrredBool`,
  `factorDegrees_of_factorDegsCertBool`, `irreducible_of_factorDegsCertBool`,
  `mem_subsetSumsLe_iff`, and `irreducible_of_twoPrimeDisjointDegsBool`.

## References

* Jean-Marc Sac-Épée, *Small degree Salem numbers with trace -3*, arXiv:2404.03288 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section ComputableEngine

/-- Structurally recursive modular exponentiation `base ^ e % m` on natural numbers. -/
def natPowMod (base e m : ℕ) : ℕ := go e e (base % m) (1 % m) m
where
  /-- Fuel-bounded binary exponentiation loop for `Polynomial.natPowMod`. -/
  go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
    | _, 0, _, acc, _ => acc
    | _, 1, b, acc, m => (acc * b) % m
    | 0, _, _, acc, _ => acc
    | fuel + 1, e, b, acc, m =>
      go fuel (e / 2) ((b * b) % m) (if e % 2 == 1 then (acc * b) % m else acc) m

/-- Modular inverse of `a % p` modulo prime `p` via $a^{p-2} \bmod p$ (`1` when `a % p = 1`). -/
def modInvNat (p a : ℕ) : ℕ := if a % p == 1 then 1 else natPowMod a (p - 2) p

/-- Strip leading multiples of `p` from a high-to-low coefficient list and reduce the remaining
entries modulo `p`. -/
def revTrim (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => let r := a % p; if r == 0 then revTrim p l else r :: l.map (· % p)

/-- Reduce coefficients modulo `p` and strip trailing zeros. -/
def polyModTrim (p : ℕ) (a : List ℕ) : List ℕ := (revTrim p a.reverse).reverse

/-- Pointwise addition of natural-number coefficient lists without modular reduction. -/
def listAddRaw : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAddRaw xs ys

/-- Computable polynomial addition modulo `p`. -/
def polyModAdd (p : ℕ) (a b : List ℕ) : List ℕ := polyModTrim p (listAddRaw a b)

/-- Computable polynomial subtraction modulo `p`. -/
def polyModSub (p : ℕ) (a b : List ℕ) : List ℕ := polyModTrim p (go p a b)
where
  /-- Pointwise modular subtraction of natural-number coefficient lists. -/
  go (p : ℕ) : List ℕ → List ℕ → List ℕ
    | [], ys => ys.map fun y ↦ p - y % p
    | xs, [] => xs
    | x :: xs, y :: ys => (x + (p - y % p)) :: go p xs ys

/-- Convolution product of natural-number coefficient lists without per-step `% p`. -/
def mulRaw : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, bs =>
    if x == 0 then 0 :: mulRaw xs bs else listAddRaw (bs.map (x * ·)) (0 :: mulRaw xs bs)

/-- Computable polynomial multiplication modulo `p`. -/
def polyModMul (p : ℕ) (a b : List ℕ) : List ℕ := polyModTrim p (mulRaw a b)

/-- Strip leading zeros from a high-to-low coefficient list. -/
def stripZeros : List ℕ → List ℕ
  | [] => []
  | 0 :: l => stripZeros l
  | a :: l => a :: l

/-- Subtract a scaled tail `c * bt` from `rt` in high-to-low order using additive inverse
`cInv`. -/
def revSubScaled1 (p cInv : ℕ) : List ℕ → List ℕ → List ℕ
  | xs, [] => xs
  | [], _ => []
  | x :: xs, y :: ys => ((x + cInv * y) % p) :: revSubScaled1 p cInv xs ys

/-- Computable Euclidean polynomial remainder modulo `p` via high-to-low reduction. -/
def polyModRem (p : ℕ) (a b : List ℕ) : List ℕ :=
  let ra := revTrim p a.reverse
  match revTrim p b.reverse with
  | [] => ra.reverse
  | b0 :: bt => go p (b0 :: bt).length bt (modInvNat p b0) (ra.length + 1) ra
where
  /-- Fuel-bounded high-to-low remainder loop with strict coefficient forcing. -/
  go (p lenB : ℕ) (bt : List ℕ) (inv : ℕ) : ℕ → List ℕ → List ℕ
    | 0, _ => []
    | fuel + 1, r =>
      match stripZeros r with
      | [] => []
      | a0 :: rt =>
        if (a0 :: rt).length < lenB then (a0 :: rt).reverse
        else
          let next := revSubScaled1 p (p - (a0 * inv) % p) rt bt
          if next.all (· < p) then go p lenB bt inv fuel next else []

/-- Computable monic Euclidean GCD of two polynomials modulo `p`. -/
def polyModGcd (p : ℕ) (a b : List ℕ) : List ℕ :=
  let a' := polyModTrim p a; let b' := polyModTrim p b
  let g := go p (b'.length + 1) a' b'
  match g with
  | [] => []
  | _ :: _ =>
    let inv := modInvNat p (g.getLastD 0)
    if inv == 1 then g else polyModTrim p (g.map fun x ↦ (x * inv) % p)
where
  /-- Fuel-bounded Euclidean GCD loop for `Polynomial.polyModGcd`. -/
  go (p : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
    | 0, a, _ => polyModTrim p a
    | _ + 1, a, [] => polyModTrim p a
    | fuel + 1, a, b0 :: bs => go p fuel (b0 :: bs) (polyModRem p a (b0 :: bs))

/-- Computable modular exponentiation `base ^ e % m` modulo `p`. -/
def polyModPowMod (p : ℕ) (base : List ℕ) (e : ℕ) (m : List ℕ) : List ℕ :=
  let b0 := polyModRem p base m; let acc0 := polyModRem p [1] m
  if b0.all (· < p) && acc0.all (· < p) then go p b0 e e acc0 m else []
where
  /-- Structurally recursive binary exponentiation loop for `Polynomial.polyModPowMod`. -/
  go (p : ℕ) (b : List ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
    | _, 0, acc, _ => acc
    | _, 1, acc, m => polyModRem p (mulRaw acc b) m
    | 0, _, acc, _ => acc
    | fuel + 1, e, acc, m =>
      let acc' := if e % 2 == 1 then polyModRem p (mulRaw acc b) m else acc
      let b' := polyModRem p (mulRaw b b) m
      if acc'.all (· < p) && b'.all (· < p) then go p b' fuel (e / 2) acc' m else []

/-- Computable formal derivative modulo `p`. -/
def polyModDeriv (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: l => polyModTrim p ((l.zipIdx 1).map fun x ↦ x.2 * x.1)

/-- Reduce an integer list modulo `p` to canonical representatives in `{0, ..., p-1}`. -/
def intListMod (p : ℕ) (l : List ℤ) : List ℕ := l.map fun z ↦ (z % (p : ℤ)).toNat

/-- Strip trailing zeros from an integer coefficient list. -/
def intListTrim : List ℤ → List ℤ
  | [] => []
  | a :: l => match intListTrim l with | [] => if a == 0 then [] else [a] | t => a :: t

/-- Boolean check that `intListToPoly l` is monic. -/
def isMonicIntList (l : List ℤ) : Bool := (intListTrim l).getLast? == some 1

end ComputableEngine

section CertificationChecks

/-- Distinct prime divisors of `n` computed by structurally recursive trial division. -/
def primeDivs (n : ℕ) : List ℕ := go n 2 n
where
  /-- Divide out all factors of `k ≥ 2` from `m`. -/
  strip (k : ℕ) : ℕ → ℕ → ℕ
    | 0, m => m
    | fuel + 1, m => if m % k == 0 then strip k fuel (m / k) else m
  /-- Fuel-bounded trial division loop for `Polynomial.primeDivs`. -/
  go : ℕ → ℕ → ℕ → List ℕ
    | 0, _, m => if 1 < m then [m] else []
    | fuel + 1, k, m =>
      if m ≤ 1 then [] else if m < k * k then [m]
      else if m % k == 0 then k :: go fuel (k + 1) (strip k m m) else go fuel (k + 1) m

/-- Precompute the Frobenius basis `[1, X^p mod f, ..., X^((d-1)p) mod f]` modulo `p`. -/
def frobBasis (p d : ℕ) (f : List ℕ) : List (List ℕ) :=
  go p (polyModPowMod p [0, 1] p f) f d (polyModRem p [1] f)
where
  /-- Iteratively multiply by `X^p` and reduce modulo `f` with strict coefficient forcing. -/
  go (p : ℕ) (xp f : List ℕ) : ℕ → List ℕ → List (List ℕ)
    | 0, _ => []
    | 1, cur => if cur.all (· < p) then [cur] else []
    | k + 2, cur =>
      if cur.all (· < p) then cur :: go p xp f (k + 1) (polyModRem p (mulRaw cur xp) f) else []

/-- Accumulate `acc + c * e` pointwise without modular reduction. -/
def addScaledRaw (c : ℕ) : List ℕ → List ℕ → List ℕ
  | [], e => e.map (c * ·)
  | a :: acc, [] => a :: acc
  | a :: acc, b :: e => (a + c * b) :: addScaledRaw c acc e

/-- Apply the Frobenius map `g ↦ g^p mod f` using a precomputed `frobBasis`. -/
def frobStep (p : ℕ) (basis : List (List ℕ)) (cur : List ℕ) : List ℕ :=
  polyModTrim p (go cur basis [])
where
  /-- Linear combination loop summing `c_j * basis[j]` without per-step `% p`. -/
  go : List ℕ → List (List ℕ) → List ℕ → List ℕ
    | [], _, acc => acc
    | _, [], acc => acc
    | c :: cs, e :: es, acc => go cs es (if c == 0 then acc else addScaledRaw c acc e)

/-- Computable Rabin irreducibility test over $\mathbb{F}_p$ using a precomputed Frobenius
basis. -/
def rabinIrredBool (p : ℕ) (f : List ℕ) : Bool :=
  if p < 2 then false
  else let f' := polyModTrim p f; let d := f'.length - 1
    if d == 0 then false else let xMod := polyModRem p [0, 1] f'
      go p f' ((primeDivs d).map (d / ·)) xMod (frobBasis p d f') 0 d xMod
where
  /-- Single-pass Frobenius chain checking `gcd (X^(p^i) - X) f = 1` at maximal divisors. -/
  go (p : ℕ) (f targets xMod : List ℕ) (basis : List (List ℕ)) : ℕ → ℕ → List ℕ → Bool
    | _, 0, cur => cur == xMod
    | i, rem + 1, cur =>
      let ok := if targets.contains i then (polyModGcd p (polyModSub p cur [0, 1]) f).length == 1
        else true
      if ok then let nxt := frobStep p basis cur
        if nxt.all (· < p) then go p f targets xMod basis (i + 1) rem nxt else false else false

/-- Computable certificate verifying a factorization of `f` into irreducibles over
$\mathbb{F}_p$. -/
def factorDegsCertBool (p : ℕ) (f : List ℕ) (factors : List (List ℕ)) : Bool :=
  if p < 2 then false else let f' := polyModTrim p f
    !f'.isEmpty && factors.all (rabinIrredBool p) && (f' == factors.foldl (polyModMul p) [1])

/-- Boolean bitmask of length `bound + 1` recording all subset sums `≤ bound` of `degs`. -/
def subsetSumsMask : List ℕ → ℕ → List Bool
  | [], bound => true :: List.replicate bound false
  | d :: ds, bound =>
    let m := subsetSumsMask ds bound; List.zipWith (· || ·) m (List.replicate d false ++ m)

/-- Sorted list of all subset sums `≤ bound` of `degs`. -/
def subsetSumsLe (degs : List ℕ) (bound : ℕ) : List ℕ :=
  let m := subsetSumsMask degs bound
  (List.range (bound + 1)).filter fun k ↦ m.getD k false

/-- Computable two-prime factor-degree disjointness certificate for monic integer polynomials. -/
def twoPrimeDisjointDegsBool (p₁ p₂ : ℕ) (f : List ℤ) (L₁ L₂ : List (List ℕ)) : Bool :=
  let f' := intListTrim f; let deg := f'.length - 1
  if f'.getLast? != some 1 || deg < 2 then false else let bound := deg / 2
    let m₁ := subsetSumsMask (L₁.map fun g ↦ (polyModTrim p₁ g).length - 1) bound
    let m₂ := subsetSumsMask (L₂.map fun g ↦ (polyModTrim p₂ g).length - 1) bound
    factorDegsCertBool p₁ (intListMod p₁ f') L₁ &&
      factorDegsCertBool p₂ (intListMod p₂ f') L₂ &&
      (List.zipWith (· && ·) m₁.tail m₂.tail).all (! ·)

end CertificationChecks

end Polynomial

end

public section

namespace Polynomial

section DefinitionEquations

/-- Defining equation for `Polynomial.polyModTrim`. -/
theorem polyModTrim_def (p : ℕ) (a : List ℕ) :
    polyModTrim p a = (revTrim p a.reverse).reverse := rfl

/-- Defining equation for `Polynomial.polyModAdd`. -/
theorem polyModAdd_def (p : ℕ) (a b : List ℕ) :
    polyModAdd p a b = polyModTrim p (listAddRaw a b) := rfl

/-- Defining equation for `Polynomial.polyModSub`. -/
theorem polyModSub_def (p : ℕ) (a b : List ℕ) :
    polyModSub p a b = polyModTrim p (polyModSub.go p a b) := rfl

/-- Defining equation for `Polynomial.polyModMul`. -/
theorem polyModMul_def (p : ℕ) (a b : List ℕ) :
    polyModMul p a b = polyModTrim p (mulRaw a b) := rfl

/-- Defining equation for `Polynomial.polyModRem`. -/
theorem polyModRem_def (p : ℕ) (a b : List ℕ) : polyModRem p a b = match revTrim p b.reverse with
  | [] => (revTrim p a.reverse).reverse
  | b0 :: bt => polyModRem.go p (b0 :: bt).length bt (modInvNat p b0)
      ((revTrim p a.reverse).length + 1) (revTrim p a.reverse) := rfl

/-- Defining equation for `Polynomial.polyModGcd`. -/
theorem polyModGcd_def (p : ℕ) (a b : List ℕ) : polyModGcd p a b =
  let g := polyModGcd.go p ((polyModTrim p b).length + 1) (polyModTrim p a) (polyModTrim p b)
  match g with | [] => [] | _ :: _ => let inv := modInvNat p (g.getLastD 0)
    if inv == 1 then g else polyModTrim p (g.map fun x ↦ (x * inv) % p) := rfl

/-- Defining equation for `Polynomial.polyModPowMod`. -/
theorem polyModPowMod_def (p : ℕ) (base : List ℕ) (e : ℕ) (m : List ℕ) :
    polyModPowMod p base e m = let b0 := polyModRem p base m; let acc0 := polyModRem p [1] m
      if b0.all (· < p) && acc0.all (· < p) then polyModPowMod.go p b0 e e acc0 m else [] :=
  rfl

/-- Defining equation for `Polynomial.polyModDeriv`. -/
theorem polyModDeriv_def (p : ℕ) (l : List ℕ) : polyModDeriv p l = match l with
  | [] => []
  | _ :: t => polyModTrim p ((t.zipIdx 1).map fun x ↦ x.2 * x.1) := by cases l <;> rfl

/-- Defining equation for `Polynomial.rabinIrredBool`. -/
theorem rabinIrredBool_def (p : ℕ) (f : List ℕ) : rabinIrredBool p f = if p < 2 then false else
  let f' := polyModTrim p f; let d := f'.length - 1
  if d == 0 then false else rabinIrredBool.go p f' ((primeDivs d).map (d / ·))
    (polyModRem p [0, 1] f') (frobBasis p d f') 0 d (polyModRem p [0, 1] f') := rfl

/-- Defining equation for `Polynomial.factorDegsCertBool`. -/
theorem factorDegsCertBool_def (p : ℕ) (f : List ℕ) (factors : List (List ℕ)) :
    factorDegsCertBool p f factors = if p < 2 then false else let f' := polyModTrim p f
      !f'.isEmpty && factors.all (rabinIrredBool p) && (f' == factors.foldl (polyModMul p) [1]) :=
  rfl

/-- Defining equation for `Polynomial.subsetSumsMask`. -/
theorem subsetSumsMask_def (degs : List ℕ) (bound : ℕ) :
    subsetSumsMask degs bound = match degs with
      | [] => true :: List.replicate bound false
      | d :: ds => let m := subsetSumsMask ds bound
        List.zipWith (· || ·) m (List.replicate d false ++ m) := by cases degs <;> rfl

/-- Defining equation for `Polynomial.subsetSumsLe`. -/
theorem subsetSumsLe_def (degs : List ℕ) (bound : ℕ) : subsetSumsLe degs bound =
  (List.range (bound + 1)).filter fun k ↦ (subsetSumsMask degs bound).getD k false := rfl

/-- Defining equation for `Polynomial.twoPrimeDisjointDegsBool`. -/
theorem twoPrimeDisjointDegsBool_def (p₁ p₂ : ℕ) (f : List ℤ) (L₁ L₂ : List (List ℕ)) :
    twoPrimeDisjointDegsBool p₁ p₂ f L₁ L₂ = let f' := intListTrim f; let deg := f'.length - 1
      if f'.getLast? != some 1 || deg < 2 then false else let bound := deg / 2
        let m₁ := subsetSumsMask (L₁.map fun g ↦ (polyModTrim p₁ g).length - 1) bound
        let m₂ := subsetSumsMask (L₂.map fun g ↦ (polyModTrim p₂ g).length - 1) bound
        factorDegsCertBool p₁ (intListMod p₁ f') L₁ &&
          factorDegsCertBool p₂ (intListMod p₂ f') L₂ &&
          (List.zipWith (· && ·) m₁.tail m₂.tail).all (! ·) := rfl

end DefinitionEquations

section PolyBridge

/-- Realize `[a₀, a₁, …] : List ℕ` as $\sum_i a_i X^i \in (\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def natListToZModPoly (p : ℕ) (l : List ℕ) : (ZMod p)[X] :=
  l.foldr (fun (a : ℕ) q ↦ C (a : ZMod p) + X * q) 0

/-- Base case of `Polynomial.natListToZModPoly` on `[]`. -/
@[simp] theorem natListToZModPoly_nil (p : ℕ) : natListToZModPoly p [] = 0 := by
  unfold natListToZModPoly; rfl

/-- Cons unfolding of `Polynomial.natListToZModPoly`. -/
@[simp] theorem natListToZModPoly_cons (p a : ℕ) (l : List ℕ) :
    natListToZModPoly p (a :: l) = C (a : ZMod p) + X * natListToZModPoly p l := by
  unfold natListToZModPoly; rfl

/-- Coefficient formula for `Polynomial.natListToZModPoly`. -/
@[simp] theorem coeff_natListToZModPoly (p : ℕ) : ∀ (l : List ℕ) (n : ℕ),
    (natListToZModPoly p l).coeff n = ((l[n]?.getD 0 : ℕ) : ZMod p)
  | [], _ | _ :: _, 0 => by simp
  | _ :: l, n + 1 => by simp [coeff_natListToZModPoly p l n]

private lemma natListToZModPoly_map_mod (p : ℕ) :
    ∀ l : List ℕ, natListToZModPoly p (l.map (· % p)) = natListToZModPoly p l
  | [] => by simp
  | _ :: l => by simp [natListToZModPoly_map_mod p l, ZMod.natCast_mod]

private lemma natListToZModPoly_map_mul (p c : ℕ) :
    ∀ l : List ℕ, natListToZModPoly p (l.map (c * ·)) = C (c : ZMod p) * natListToZModPoly p l
  | [] => by simp
  | _ :: l => by simp [natListToZModPoly_map_mul p c l]; ring

private lemma natListToZModPoly_append_singleton (p : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    natListToZModPoly p (l ++ [a]) = natListToZModPoly p l + C (a : ZMod p) * X ^ l.length
  | [], _ => by simp
  | _ :: xs, a => by simp [natListToZModPoly_append_singleton p xs a, pow_succ']; ring

private lemma natListToZModPoly_reverse_cons (p a : ℕ) (t : List ℕ) :
    natListToZModPoly p (a :: t).reverse =
      C (a : ZMod p) * X ^ t.length + natListToZModPoly p t.reverse := by
  rw [List.reverse_cons, natListToZModPoly_append_singleton, List.length_reverse, add_comm]

private lemma natListToZModPoly_reverse_revTrim (p : ℕ) :
    ∀ rl : List ℕ, natListToZModPoly p (revTrim p rl).reverse = natListToZModPoly p rl.reverse
  | [] => rfl
  | a :: t => by
    simp only [revTrim]; split_ifs with h
    · rw [natListToZModPoly_reverse_cons,
        show (a : ZMod p) = 0 by rw [← ZMod.natCast_mod, beq_iff_eq.mp h, Nat.cast_zero],
        map_zero, zero_mul, zero_add, natListToZModPoly_reverse_revTrim]
    · rw [natListToZModPoly_reverse_cons, natListToZModPoly_reverse_cons, ZMod.natCast_mod,
        ← List.map_reverse, natListToZModPoly_map_mod, List.length_map]

/-- Trimming trailing multiples of `p` preserves `Polynomial.natListToZModPoly`. -/
@[simp] theorem natListToZModPoly_polyModTrim (p : ℕ) (l : List ℕ) :
    natListToZModPoly p (polyModTrim p l) = natListToZModPoly p l := by
  rw [polyModTrim_def, natListToZModPoly_reverse_revTrim, List.reverse_reverse]

/-- Empty list behavior of `Polynomial.polyModTrim`. -/
@[simp] theorem polyModTrim_nil (p : ℕ) : polyModTrim p [] = [] := rfl

private lemma revTrim_all_lt {p : ℕ} (hp : 0 < p) :
    ∀ rl : List ℕ, (revTrim p rl).all (· < p) = true
  | [] => rfl
  | _ :: t => by
    simp only [revTrim]; split_ifs; exacts [revTrim_all_lt hp t, by simp [Nat.mod_lt _ hp]]

private lemma length_revTrim_le (p : ℕ) : ∀ rl : List ℕ, (revTrim p rl).length ≤ rl.length
  | [] => by simp [revTrim]
  | _ :: t => by
    simp only [revTrim]; split_ifs
    exacts [(length_revTrim_le p t).trans (Nat.le_succ _), by simp]

private lemma length_polyModTrim_le (p : ℕ) (l : List ℕ) :
    (polyModTrim p l).length ≤ l.length := by
  rw [polyModTrim_def, List.length_reverse]; exact (length_revTrim_le p l.reverse).trans (by simp)

private lemma revTrim_head_ne_zero {p a : ℕ} {t : List ℕ} :
    ∀ rl : List ℕ, revTrim p rl = a :: t → a ≠ 0
  | [], h => by simp [revTrim] at h
  | _ :: xs, h => by
    simp only [revTrim] at h; split_ifs at h with hx
    exacts [revTrim_head_ne_zero xs h,
      fun h0 ↦ by obtain ⟨rfl, rfl⟩ := List.cons.inj h; simp [h0] at hx]

private lemma revTrim_revTrim (p : ℕ) : ∀ rl : List ℕ, revTrim p (revTrim p rl) = revTrim p rl
  | [] => rfl
  | a :: t => by
    simp only [revTrim]; split_ifs with ha
    exacts [revTrim_revTrim p t,
      by simp [revTrim, show a % p ≠ 0 by simpa using ha, List.map_map, Function.comp_def]]

/-- `Polynomial.polyModTrim` is idempotent. -/
theorem polyModTrim_polyModTrim (p : ℕ) (l : List ℕ) :
    polyModTrim p (polyModTrim p l) = polyModTrim p l := by
  rw [polyModTrim_def, polyModTrim_def, List.reverse_reverse, revTrim_revTrim]

private lemma getLastD_eq_getElem?_getD_zero {α : Type*} [Zero α] :
    ∀ l : List α, l.getLastD 0 = l[l.length - 1]?.getD 0
  | [] | [_] => rfl
  | _ :: b :: t => by simpa [List.getLastD] using getLastD_eq_getElem?_getD_zero (b :: t)

private lemma revTrim_eq_self {p : ℕ} :
    ∀ rl : List ℕ, rl.all (· < p) = true → (∀ a t, rl = a :: t → a ≠ 0) → revTrim p rl = rl
  | [], _, _ => rfl
  | a :: t, hall, hhead => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [revTrim, Nat.mod_eq_of_lt hall.1, beq_false_of_ne (hhead a t rfl),
      Bool.false_eq_true, ↓reduceIte]
    exact congrArg (a :: ·) ((List.map_congr_left fun x hx ↦ Nat.mod_eq_of_lt
      (decide_eq_true_eq.mp (List.all_eq_true.mp hall.2 x hx))).trans (List.map_id t))

private lemma natCast_ne_zero_of_pos_lt {p a : ℕ} (ha0 : a ≠ 0) (hap : a < p) :
    (a : ZMod p) ≠ 0 :=
  have : NeZero p := ⟨by omega⟩
  fun h ↦ ha0 (by simpa [ZMod.val_natCast_of_lt hap] using congrArg ZMod.val h)

private lemma cast_getLastD_polyModTrim_ne_zero {p : ℕ} (hp : 0 < p) {l : List ℕ}
    (hl : polyModTrim p l ≠ []) : ((polyModTrim p l).getLastD 0 : ZMod p) ≠ 0 := by
  rw [polyModTrim_def] at hl ⊢; cases h : revTrim p l.reverse with
  | nil => exact (hl (by simp [h])).elim
  | cons a t =>
    rw [List.reverse_cons, List.getLastD_concat]
    exact natCast_ne_zero_of_pos_lt (revTrim_head_ne_zero _ h) (decide_eq_true_eq.mp
      (List.all_eq_true.mp (revTrim_all_lt hp l.reverse) a (h ▸ List.mem_cons_self)))

/-- A trimmed list is empty if and only if its polynomial modulo `p` vanishes (for `0 < p`). -/
theorem polyModTrim_eq_nil_iff {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    polyModTrim p l = [] ↔ natListToZModPoly p l = 0 := by
  refine ⟨fun h ↦ by rw [← natListToZModPoly_polyModTrim, h, natListToZModPoly_nil], fun h ↦ by
    by_contra hne
    have hc := coeff_natListToZModPoly p (polyModTrim p l) ((polyModTrim p l).length - 1)
    rw [natListToZModPoly_polyModTrim, h, coeff_zero, ← getLastD_eq_getElem?_getD_zero] at hc
    exact cast_getLastD_polyModTrim_ne_zero hp hne hc.symm⟩

/-- Degree formula for `Polynomial.natListToZModPoly` in terms of `Polynomial.polyModTrim`. -/
theorem natDegree_natListToZModPoly_of_polyModTrim {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    (natListToZModPoly p l).natDegree = (polyModTrim p l).length - 1 := by
  by_cases hl : polyModTrim p l = []
  · rw [hl, (polyModTrim_eq_nil_iff hp l).mp hl]; simp
  · rw [← natListToZModPoly_polyModTrim p l]
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      by rw [coeff_natListToZModPoly, List.getElem?_eq_none (by omega)]; simp) (by
      rw [coeff_natListToZModPoly, ← getLastD_eq_getElem?_getD_zero]
      exact cast_getLastD_polyModTrim_ne_zero hp hl)

/-- Leading coefficient of `Polynomial.natListToZModPoly` via `Polynomial.polyModTrim`. -/
theorem leadingCoeff_natListToZModPoly {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    (natListToZModPoly p l).leadingCoeff = ((polyModTrim p l).getLastD 0 : ZMod p) := by
  by_cases hl : polyModTrim p l = []
  · rw [hl, (polyModTrim_eq_nil_iff hp l).mp hl]; simp
  · rw [leadingCoeff, natDegree_natListToZModPoly_of_polyModTrim hp l,
      ← natListToZModPoly_polyModTrim p l, coeff_natListToZModPoly,
      getLastD_eq_getElem?_getD_zero]

private lemma natListToZModPoly_listAddRaw (p : ℕ) :
    ∀ a b : List ℕ, natListToZModPoly p (listAddRaw a b) =
      natListToZModPoly p a + natListToZModPoly p b
  | [], _ => by simp [listAddRaw]
  | xs, [] => by cases xs <;> simp [listAddRaw]
  | _ :: xs, _ :: ys => by simp [listAddRaw, natListToZModPoly_listAddRaw p xs ys]; ring

/-- Agreement of `Polynomial.polyModAdd` with addition in `(ZMod p)[X]`. -/
@[simp] theorem natListToZModPoly_polyModAdd (p : ℕ) (a b : List ℕ) :
    natListToZModPoly p (polyModAdd p a b) = natListToZModPoly p a + natListToZModPoly p b := by
  rw [polyModAdd_def, natListToZModPoly_polyModTrim, natListToZModPoly_listAddRaw]

private lemma natCast_sub_mod {p y : ℕ} (hp : 0 < p) :
    ((p - y % p : ℕ) : ZMod p) = -(y : ZMod p) := by
  rw [Nat.cast_sub (Nat.mod_lt y hp).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

private lemma natListToZModPoly_map_sub {p : ℕ} (hp : 0 < p) :
    ∀ ys : List ℕ, natListToZModPoly p (ys.map fun y ↦ p - y % p) = -natListToZModPoly p ys
  | [] => by simp
  | _ :: ys => by simp [natCast_sub_mod hp, natListToZModPoly_map_sub hp ys]; ring

private lemma natListToZModPoly_polyModSub_go {p : ℕ} (hp : 0 < p) :
    ∀ a b : List ℕ, natListToZModPoly p (polyModSub.go p a b) =
      natListToZModPoly p a - natListToZModPoly p b
  | [], ys => by simp [polyModSub.go, natListToZModPoly_map_sub hp ys]
  | xs, [] => by cases xs <;> simp [polyModSub.go]
  | _ :: xs, _ :: ys => by
    simp [polyModSub.go, natCast_sub_mod hp, natListToZModPoly_polyModSub_go hp xs ys]; ring

/-- Agreement of `Polynomial.polyModSub` with subtraction in `(ZMod p)[X]` for `0 < p`. -/
@[simp] theorem natListToZModPoly_polyModSub {p : ℕ} (hp : 0 < p) (a b : List ℕ) :
    natListToZModPoly p (polyModSub p a b) = natListToZModPoly p a - natListToZModPoly p b := by
  rw [polyModSub_def, natListToZModPoly_polyModTrim, natListToZModPoly_polyModSub_go hp]

private lemma natListToZModPoly_mulRaw (p : ℕ) :
    ∀ a b : List ℕ, natListToZModPoly p (mulRaw a b) =
      natListToZModPoly p a * natListToZModPoly p b
  | [], _ => by simp [mulRaw]
  | _ :: xs, bs => by
    simp only [mulRaw]; split_ifs with hx
    · simp [beq_iff_eq.mp hx, natListToZModPoly_mulRaw p xs bs]; ring
    · simp [natListToZModPoly_listAddRaw, natListToZModPoly_map_mul,
        natListToZModPoly_mulRaw p xs bs]; ring

/-- Agreement of `Polynomial.polyModMul` with multiplication in `(ZMod p)[X]`. -/
@[simp] theorem natListToZModPoly_polyModMul (p : ℕ) (a b : List ℕ) :
    natListToZModPoly p (polyModMul p a b) = natListToZModPoly p a * natListToZModPoly p b := by
  rw [polyModMul_def, natListToZModPoly_polyModTrim, natListToZModPoly_mulRaw]

private lemma natCast_natPowMod_go :
    ∀ (fuel e b acc p : ℕ), e ≤ fuel →
      (natPowMod.go fuel e b acc p : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e
  | _, 0, _, _, _, _ => by simp [natPowMod.go]
  | _, 1, _, _, _, _ => by simp [natPowMod.go, ZMod.natCast_mod]
  | 0, _ + 2, _, _, _, h => by omega
  | fuel + 1, e + 2, b, acc, p, _ => by
    simp only [natPowMod.go]
    rw [natCast_natPowMod_go fuel ((e + 2) / 2) ((b * b) % p) _ p (by omega),
      ZMod.natCast_mod, Nat.cast_mul]
    have heq : e + 2 = 2 * ((e + 2) / 2) + (e + 2) % 2 := (Nat.div_add_mod (e + 2) 2).symm
    split_ifs with hm
    · rw [ZMod.natCast_mod, Nat.cast_mul]
      (conv_rhs => rw [heq, beq_iff_eq.mp hm, pow_add, pow_mul, pow_one]); ring
    · (conv_rhs => rw [heq, show (e + 2) % 2 = 0 by simp at hm; omega, add_zero, pow_mul]); ring

private lemma natCast_modInvNat {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    (modInvNat p a : ZMod p) = (a : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩; simp only [modInvNat]; split_ifs with h
  · simp [show (a : ZMod p) = 1 by rw [← ZMod.natCast_mod, beq_iff_eq.mp h, Nat.cast_one]]
  · rw [natPowMod, natCast_natPowMod_go _ _ _ _ _ le_rfl, ZMod.natCast_mod, ZMod.natCast_mod,
      Nat.cast_one, one_mul]
    exact eq_inv_of_mul_eq_one_left (by
      have := hp.two_le; rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ha)

private lemma stripZeros_spec {p : ℕ} : ∀ rl : List ℕ,
    (rl.all (· < p) = true → (stripZeros rl).all (· < p) = true) ∧
      (stripZeros rl).length ≤ rl.length ∧ (∀ a t, stripZeros rl = a :: t → a ≠ 0) ∧
      natListToZModPoly p (stripZeros rl).reverse = natListToZModPoly p rl.reverse
  | [] => ⟨id, le_rfl, fun _ _ h ↦ by simp [stripZeros] at h, rfl⟩
  | 0 :: t => let h := stripZeros_spec (p := p) t
    ⟨fun ht ↦ h.1 (by rw [List.all_cons, Bool.and_eq_true] at ht; exact ht.2),
      h.2.1.trans (Nat.le_succ _), h.2.2.1,
      by rw [stripZeros, h.2.2.2, natListToZModPoly_reverse_cons]; simp⟩
  | (k + 1) :: _ =>
    ⟨id, le_rfl, fun _ _ h ↦ by obtain ⟨rfl, _⟩ := List.cons.inj h; exact Nat.succ_ne_zero k, rfl⟩

private lemma revSubScaled1_length (p cInv : ℕ) :
    ∀ (rt bt : List ℕ), bt.length ≤ rt.length → (revSubScaled1 p cInv rt bt).length = rt.length
  | _, [], _ => by simp [revSubScaled1]
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by
    simp [revSubScaled1, revSubScaled1_length p cInv xs ys (by simpa using h)]

private lemma revSubScaled1_all_lt {p : ℕ} (hp : 0 < p) (cInv : ℕ) :
    ∀ (rt bt : List ℕ), rt.all (· < p) = true → (revSubScaled1 p cInv rt bt).all (· < p) = true
  | _, [], h => by simpa [revSubScaled1] using h
  | [], _ :: _, _ => rfl
  | _ :: xs, _ :: ys, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [revSubScaled1, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ hp, revSubScaled1_all_lt hp cInv xs ys h.2⟩

private lemma natListToZModPoly_reverse_revSubScaled1 (p cInv : ℕ) :
    ∀ (rt bt : List ℕ), bt.length ≤ rt.length →
      natListToZModPoly p (revSubScaled1 p cInv rt bt).reverse =
        natListToZModPoly p rt.reverse +
          C (cInv : ZMod p) * X ^ (rt.length - bt.length) * natListToZModPoly p bt.reverse
  | _, [], _ => by simp [revSubScaled1]
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by
    have hlen : ys.length ≤ xs.length := by simpa using h
    simp only [revSubScaled1, natListToZModPoly_reverse_cons,
      revSubScaled1_length p cInv xs ys hlen, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      map_add, map_mul, natListToZModPoly_reverse_revSubScaled1 p cInv xs ys hlen,
      List.length_cons, Nat.succ_sub_succ]
    rw [show (X : (ZMod p)[X]) ^ xs.length = X ^ (xs.length - ys.length) * X ^ ys.length by
      rw [← pow_add, Nat.sub_add_cancel hlen]]; ring

private lemma polyModRem_go_props {p : ℕ} (hp : 0 < p) (b0 : ℕ) (bt : List ℕ) (inv : ℕ) :
    ∀ (fuel : ℕ) (r : List ℕ), r.all (· < p) = true →
      let res := polyModRem.go p (b0 :: bt).length bt inv fuel r
      res.all (· < p) = true ∧ polyModTrim p res = res ∧ res.length < (b0 :: bt).length
  | 0, _, _ => by simp [polyModRem.go]
  | fuel + 1, r, hr => by
    simp only [polyModRem.go]; cases hs : stripZeros r with
    | nil => simp
    | cons a0 rt =>
      have hsall : (a0 :: rt).all (· < p) = true := hs ▸ (stripZeros_spec (p := p) r).1 hr
      have ha0 : a0 ≠ 0 := (stripZeros_spec (p := p) r).2.2.1 a0 rt hs
      dsimp only; split_ifs with hlt hnext
      · refine ⟨by rw [List.all_reverse]; exact hsall, ?_, by simpa using hlt⟩
        rw [polyModTrim_def, List.reverse_reverse,
          revTrim_eq_self (a0 :: rt) hsall fun _ _ hc ↦ (List.cons.inj hc).1 ▸ ha0]
      · exact polyModRem_go_props hp b0 bt inv fuel _ hnext
      · rw [List.all_cons, Bool.and_eq_true] at hsall
        exact absurd (revSubScaled1_all_lt hp _ rt bt hsall.2) hnext

private lemma polyModRem_props {p : ℕ} (hp : 0 < p) (a b : List ℕ) :
    (polyModRem p a b).all (· < p) = true ∧
      polyModTrim p (polyModRem p a b) = polyModRem p a b ∧
      (polyModTrim p b ≠ [] → (polyModRem p a b).length < (polyModTrim p b).length) := by
  simp only [polyModRem]; cases hrb : revTrim p b.reverse with
  | nil =>
    exact ⟨by simpa [List.all_reverse] using revTrim_all_lt hp a.reverse,
      by dsimp only; rw [polyModTrim_def, List.reverse_reverse, revTrim_revTrim],
      fun h ↦ by simp [polyModTrim_def, hrb] at h⟩
  | cons b0 bt =>
    have h := polyModRem_go_props hp b0 bt (modInvNat p b0) ((revTrim p a.reverse).length + 1)
      _ (revTrim_all_lt hp a.reverse)
    exact ⟨h.1, h.2.1, fun _ ↦ by
      rw [polyModTrim_def, hrb, List.length_reverse]; simpa using h.2.2⟩

private lemma polyModRem_all_lt {p : ℕ} (hp : 0 < p) (a b : List ℕ) :
    (polyModRem p a b).all (· < p) = true := (polyModRem_props hp a b).1

private lemma length_polyModRem_lt {p : ℕ} (hp : 0 < p) (a : List ℕ) {b : List ℕ}
    (hb : polyModTrim p b ≠ []) : (polyModRem p a b).length < (polyModTrim p b).length :=
  (polyModRem_props hp a b).2.2 hb

private lemma polyModRem_go_spec {p : ℕ} (hp : p.Prime) (b0 : ℕ) (bt : List ℕ) (inv : ℕ)
    (hinv : (b0 : ZMod p) * (inv : ZMod p) = 1) :
    ∀ (fuel : ℕ) (r : List ℕ), r.all (· < p) = true → r.length < fuel →
      ∃ q : (ZMod p)[X], natListToZModPoly p r.reverse =
        q * natListToZModPoly p (b0 :: bt).reverse +
          natListToZModPoly p (polyModRem.go p (b0 :: bt).length bt inv fuel r)
  | 0, _, _, _ => by omega
  | fuel + 1, r, hr, hlen => by
    simp only [polyModRem.go]; cases hs : stripZeros r with
    | nil => exact ⟨0, by rw [zero_mul, zero_add, ← (stripZeros_spec r).2.2.2, hs]; rfl⟩
    | cons a0 rt =>
      have hlen' := lt_of_le_of_lt (hs ▸ (stripZeros_spec (p := p) r).2.1) hlen
      have hsall : (a0 :: rt).all (· < p) = true := hs ▸ (stripZeros_spec (p := p) r).1 hr
      dsimp only; split_ifs with hlt hnext
      · exact ⟨0, by rw [zero_mul, zero_add, ← hs, (stripZeros_spec r).2.2.2]⟩
      · have hle : bt.length ≤ rt.length := by simp at hlt; omega
        obtain ⟨q, hq⟩ := polyModRem_go_spec hp b0 bt inv hinv fuel _ hnext
          (by rw [revSubScaled1_length _ _ rt bt hle]; simp at hlen'; omega)
        refine ⟨C ((a0 : ZMod p) * (inv : ZMod p)) * X ^ (rt.length - bt.length) + q, ?_⟩
        have hX : (X : (ZMod p)[X]) ^ (rt.length - bt.length) * X ^ bt.length = X ^ rt.length :=
          by rw [← pow_add, Nat.sub_add_cancel hle]
        have hb0 : C (b0 : ZMod p) * C (inv : ZMod p) = 1 := by rw [← map_mul, hinv, map_one]
        have hrev := natListToZModPoly_reverse_revSubScaled1 p (p - (a0 * inv) % p) rt bt hle
        rw [natCast_sub_mod hp.pos, Nat.cast_mul, map_neg, map_mul, hq] at hrev
        rw [← (stripZeros_spec r).2.2.2, hs]
        simp only [natListToZModPoly_reverse_cons, map_mul C] at hrev ⊢
        linear_combination -hrev - C (a0 : ZMod p) * X ^ rt.length * hb0 -
          C (a0 : ZMod p) * C (inv : ZMod p) * C (b0 : ZMod p) * hX
      · rw [List.all_cons, Bool.and_eq_true] at hsall
        exact absurd (revSubScaled1_all_lt hp.pos _ rt bt hsall.2) hnext

private lemma poly_mod_mod {R : Type*} [Field R] (x m : R[X]) : (x % m) % m = x % m := by
  by_cases hm : m = 0
  exacts [by simp [hm], (Polynomial.mod_eq_self_iff hm).mpr (degree_mod_lt x hm)]

/-- Agreement of `Polynomial.polyModRem` with `%` in `(ZMod p)[X]` for prime `p`. -/
@[simp] theorem natListToZModPoly_polyModRem {p : ℕ} [Fact p.Prime] (a b : List ℕ) :
    natListToZModPoly p (polyModRem p a b) = natListToZModPoly p a % natListToZModPoly p b := by
  have hp : p.Prime := Fact.out; simp only [polyModRem]
  cases hb : revTrim p b.reverse with
  | nil =>
    rw [show natListToZModPoly p b = 0 by
      rw [← List.reverse_reverse b, ← natListToZModPoly_reverse_revTrim, hb]; rfl,
      EuclideanDomain.mod_zero, natListToZModPoly_reverse_revTrim, List.reverse_reverse]
  | cons b0 bt =>
    set ra := revTrim p a.reverse
    have hb0_ne : (b0 : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (revTrim_head_ne_zero _ hb)
      (decide_eq_true_eq.mp (List.all_eq_true.mp (revTrim_all_lt hp.pos b.reverse) b0
        (hb ▸ List.mem_cons_self)))
    obtain ⟨q, hq⟩ := polyModRem_go_spec hp b0 bt (modInvNat p b0)
      (by rw [natCast_modInvNat hp hb0_ne, mul_inv_cancel₀ hb0_ne]) (ra.length + 1) ra
      (revTrim_all_lt hp.pos a.reverse) (Nat.lt_succ_self _)
    rw [natListToZModPoly_reverse_revTrim, List.reverse_reverse,
      show natListToZModPoly p (b0 :: bt).reverse = natListToZModPoly p b by
        rw [← hb, natListToZModPoly_reverse_revTrim, List.reverse_reverse]] at hq
    have hB0 : natListToZModPoly p b ≠ 0 :=
      mt (polyModTrim_eq_nil_iff hp.pos b).mpr (by rw [polyModTrim_def, hb]; simp)
    set rem := polyModRem.go p (b0 :: bt).length bt (modInvNat p b0) (ra.length + 1) ra
    have hdeg : (natListToZModPoly p rem).degree < (natListToZModPoly p b).degree := by
      by_cases hr0 : natListToZModPoly p rem = 0
      · rw [hr0, degree_zero]; exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hB0)
      · have hrem_pos : 0 < rem.length :=
          List.length_pos_iff.mpr fun h ↦ hr0 (by rw [h, natListToZModPoly_nil])
        have hrem_lt : rem.length < (b0 :: bt).length := (polyModRem_go_props hp.pos b0 bt
          (modInvNat p b0) (ra.length + 1) ra (revTrim_all_lt hp.pos a.reverse)).2.2
        have := length_polyModTrim_le p rem
        rw [degree_eq_natDegree hr0, degree_eq_natDegree hB0,
          natDegree_natListToZModPoly_of_polyModTrim hp.pos rem,
          natDegree_natListToZModPoly_of_polyModTrim hp.pos b, polyModTrim_def p b, hb,
          List.length_reverse]
        exact_mod_cast (by omega : (polyModTrim p rem).length - 1 < (b0 :: bt).length - 1)
    dsimp only; rw [hq, Polynomial.add_mod, Polynomial.mul_mod, EuclideanDomain.mod_self,
      mul_zero, EuclideanDomain.zero_mod, zero_add, (Polynomial.mod_eq_self_iff hB0).mpr hdeg]

private lemma polyModTrim_polyModGcd_go {p : ℕ} (hp : 0 < p) :
    ∀ (fuel : ℕ) (a b : List ℕ),
      polyModTrim p (polyModGcd.go p fuel a b) = polyModGcd.go p fuel a b
  | 0, a, _ | _ + 1, a, [] => polyModTrim_polyModTrim p a
  | fuel + 1, a, b0 :: bs =>
    polyModTrim_polyModGcd_go hp fuel (b0 :: bs) (polyModRem p a (b0 :: bs))

private lemma associated_polyModGcd_go {p : ℕ} [Fact p.Prime] :
    ∀ (fuel : ℕ) (a b : List ℕ), polyModTrim p b = b → b.length < fuel →
      Associated (natListToZModPoly p (polyModGcd.go p fuel a b))
        (gcd (natListToZModPoly p a) (natListToZModPoly p b))
  | 0, _, _, _, _ => by omega
  | _ + 1, a, [], _, _ => by simp [polyModGcd.go, associated_normalize]
  | fuel + 1, a, b0 :: bs, hb_trim, _ => by
    have hp : p.Prime := Fact.out; simp only [polyModGcd.go]
    have hr := polyModRem_props hp.pos a (b0 :: bs)
    have hr_lt : (polyModRem p a (b0 :: bs)).length < (b0 :: bs).length := lt_of_lt_of_eq
      (hr.2.2 (by rw [hb_trim]; exact List.cons_ne_nil _ _)) (congrArg List.length hb_trim)
    have ih := associated_polyModGcd_go fuel (b0 :: bs) _ hr.2.1 (by omega)
    rw [natListToZModPoly_polyModRem] at ih
    exact ih.trans (associated_of_dvd_dvd
      (dvd_gcd ((EuclideanDomain.dvd_mod_iff (gcd_dvd_left _ _)).mp (gcd_dvd_right _ _))
        (gcd_dvd_left _ _))
      (dvd_gcd (gcd_dvd_right _ _)
        ((EuclideanDomain.dvd_mod_iff (gcd_dvd_right _ _)).mpr (gcd_dvd_left _ _))))

/-- Agreement of `Polynomial.polyModGcd` with normalized `gcd` in `(ZMod p)[X]` for prime `p`. -/
@[simp] theorem natListToZModPoly_polyModGcd {p : ℕ} [Fact p.Prime] (a b : List ℕ) :
    natListToZModPoly p (polyModGcd p a b) =
      gcd (natListToZModPoly p a) (natListToZModPoly p b) := by
  have hp : p.Prime := Fact.out; simp only [polyModGcd]
  set raw := polyModGcd.go p ((polyModTrim p b).length + 1) (polyModTrim p a) (polyModTrim p b)
  have hass : Associated (natListToZModPoly p raw)
      (gcd (natListToZModPoly p a) (natListToZModPoly p b)) := by
    have h := associated_polyModGcd_go ((polyModTrim p b).length + 1)
      (polyModTrim p a) (polyModTrim p b) (polyModTrim_polyModTrim p b) (Nat.lt_succ_self _)
    rwa [natListToZModPoly_polyModTrim, natListToZModPoly_polyModTrim] at h
  rw [← normalize_gcd, ← normalize_eq_normalize_iff.mpr ⟨hass.dvd, hass.symm.dvd⟩]
  have hraw_trim : polyModTrim p raw = raw := polyModTrim_polyModGcd_go hp.pos _ _ _
  cases hraw : raw with
  | nil => simp
  | cons _ _ =>
    have hne : polyModTrim p raw ≠ [] := by rw [hraw_trim, hraw]; simp
    have hlc_ne : (raw.getLastD 0 : ZMod p) ≠ 0 :=
      hraw_trim ▸ cast_getLastD_polyModTrim_ne_zero hp.pos hne
    have hlc : (natListToZModPoly p raw).leadingCoeff = (raw.getLastD 0 : ZMod p) := by
      rw [leadingCoeff_natListToZModPoly hp.pos raw, hraw_trim]
    dsimp only; rw [← hraw]; split_ifs with h1
    · exact (show (natListToZModPoly p raw).Monic by rw [Monic, hlc, ← inv_eq_one,
        ← natCast_modInvNat hp hlc_ne, beq_iff_eq.mp h1, Nat.cast_one]).normalize_eq_self.symm
    · rw [natListToZModPoly_polyModTrim,
        show raw.map (fun x ↦ x * modInvNat p (raw.getLastD 0) % p) =
          (raw.map (modInvNat p (raw.getLastD 0) * ·)).map (· % p) by
          simp [List.map_map, Function.comp_def, mul_comm],
        natListToZModPoly_map_mod, natListToZModPoly_map_mul, natCast_modInvNat hp hlc_ne,
        ← hlc, normalize_apply,
        coe_normUnit_of_ne_zero (mt (polyModTrim_eq_nil_iff hp.pos raw).mpr hne), mul_comm]

private lemma polyModTrim_polyModGcd {p : ℕ} (hp : 0 < p) (a b : List ℕ) :
    polyModTrim p (polyModGcd p a b) = polyModGcd p a b := by
  simp only [polyModGcd]
  cases hraw : polyModGcd.go p ((polyModTrim p b).length + 1) (polyModTrim p a) (polyModTrim p b)
  · rfl
  · dsimp only; split_ifs
    exacts [hraw ▸ polyModTrim_polyModGcd_go hp _ _ _, polyModTrim_polyModTrim p _]

private lemma isUnit_of_natDegree_eq_zero_of_isUnit_lc {R : Type*} [CommRing R] {x : R[X]}
    (hdeg : x.natDegree = 0) (hlc : IsUnit x.leadingCoeff) : IsUnit x := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, show x.coeff 0 = x.leadingCoeff by
    rw [Polynomial.leadingCoeff, hdeg]]; exact Polynomial.isUnit_C.mpr hlc

private lemma isCoprime_iff_polyModGcd_length_eq_one {p : ℕ} [Fact p.Prime] (a b : List ℕ) :
    (polyModGcd p a b).length = 1 ↔
      IsCoprime (natListToZModPoly p a) (natListToZModPoly p b) := by
  have hp : p.Prime := Fact.out; set G := polyModGcd p a b
  have hG := natListToZModPoly_polyModGcd (p := p) a b
  have hG_trim : polyModTrim p G = G := polyModTrim_polyModGcd hp.pos a b
  constructor
  · intro hlen
    have hG0 : natListToZModPoly p G ≠ 0 := fun h0 ↦ by
      have := hG_trim ▸ (polyModTrim_eq_nil_iff hp.pos G).mpr h0; simp [this] at hlen
    obtain ⟨w, hw⟩ := (isUnit_of_dvd_unit (hG ▸ dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _)) (isUnit_of_natDegree_eq_zero_of_isUnit_lc
      (by rw [natDegree_natListToZModPoly_of_polyModTrim hp.pos G, hG_trim, hlen])
      (leadingCoeff_ne_zero.mpr hG0).isUnit)).exists_right_inv
    exact ⟨w * EuclideanDomain.gcdA (natListToZModPoly p a) (natListToZModPoly p b),
      w * EuclideanDomain.gcdB (natListToZModPoly p a) (natListToZModPoly p b), by
      rw [mul_assoc, mul_assoc, ← mul_add, mul_comm _ (natListToZModPoly p a),
        mul_comm _ (natListToZModPoly p b), ← EuclideanDomain.gcd_eq_gcd_ab, mul_comm, hw]⟩
  · rintro ⟨x, y, hxy⟩
    have hG_dvd : natListToZModPoly p G ∣ 1 := hxy ▸ hG ▸ dvd_add
      (dvd_mul_of_dvd_right (gcd_dvd_left _ _) x) (dvd_mul_of_dvd_right (gcd_dvd_right _ _) y)
    have hG_pos : 0 < G.length := List.length_pos_iff.mpr fun h ↦ by simp [h] at hG_dvd
    have hnd := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hG_dvd)
    rw [natDegree_natListToZModPoly_of_polyModTrim hp.pos G, hG_trim] at hnd; omega

private lemma poly_pow_mod {R : Type*} [Field R] (b m : R[X]) :
    ∀ k : ℕ, (b % m) ^ k % m = b ^ k % m
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, Polynomial.mul_mod, poly_mod_mod, poly_pow_mod b m k,
      ← Polynomial.mul_mod]

private lemma polyModPowMod_go_eq {p : ℕ} [Fact p.Prime] (m : List ℕ) :
    ∀ (fuel e : ℕ) (b acc : List ℕ), e ≤ fuel →
      b.all (· < p) = true → acc.all (· < p) = true →
      natListToZModPoly p acc % natListToZModPoly p m = natListToZModPoly p acc →
      natListToZModPoly p (polyModPowMod.go p b fuel e acc m) =
        (natListToZModPoly p acc * (natListToZModPoly p b) ^ e) % natListToZModPoly p m
  | _, 0, _, _, _, _, _, hacc_mod => by simpa [polyModPowMod.go] using hacc_mod.symm
  | _, 1, _, _, _, _, _, _ => by simp [polyModPowMod.go, natListToZModPoly_mulRaw]
  | 0, _ + 2, _, _, _, _, _, _ => by omega
  | fuel + 1, e + 2, b, acc, _, _, hacc, hacc_mod => by
    have hp : p.Prime := Fact.out; simp only [polyModPowMod.go]
    set acc' := if (e + 2) % 2 == 1 then polyModRem p (mulRaw acc b) m else acc
    set b' := polyModRem p (mulRaw b b) m
    have hacc'_lt : acc'.all (· < p) = true := by
      dsimp only [acc']; split_ifs; exacts [polyModRem_all_lt hp.pos _ m, hacc]
    have hb'_lt : b'.all (· < p) = true := polyModRem_all_lt hp.pos _ m
    simp only [hacc'_lt, hb'_lt, Bool.and_self, ↓reduceIte]
    rw [polyModPowMod_go_eq m fuel ((e + 2) / 2) b' acc' (by omega) hb'_lt hacc'_lt (by
          dsimp only [acc']; split_ifs
          exacts [by simp only [natListToZModPoly_polyModRem]; exact poly_mod_mod _ _, hacc_mod]),
      show natListToZModPoly p b' = (natListToZModPoly p b * natListToZModPoly p b) %
        natListToZModPoly p m by simp [b', natListToZModPoly_mulRaw],
      Polynomial.mul_mod, poly_pow_mod, ← Polynomial.mul_mod]
    have heq : e + 2 = 2 * ((e + 2) / 2) + (e + 2) % 2 := (Nat.div_add_mod (e + 2) 2).symm
    dsimp only [acc']; split_ifs with hm
    · rw [natListToZModPoly_polyModRem, natListToZModPoly_mulRaw, Polynomial.mul_mod,
        poly_mod_mod, ← Polynomial.mul_mod]
      (conv_rhs => rw [heq, beq_iff_eq.mp hm, pow_add, pow_mul, pow_one]); congr 1; ring
    · (conv_rhs => rw [heq, show (e + 2) % 2 = 0 by simp at hm; omega, add_zero, pow_mul])
      congr 1; ring

/-- Agreement of `Polynomial.polyModPowMod` with modular exponentiation in `(ZMod p)[X]`. -/
@[simp] theorem natListToZModPoly_polyModPowMod {p : ℕ} [Fact p.Prime]
    (base : List ℕ) (e : ℕ) (m : List ℕ) :
    natListToZModPoly p (polyModPowMod p base e m) =
      (natListToZModPoly p base) ^ e % natListToZModPoly p m := by
  have hp : p.Prime := Fact.out; simp only [polyModPowMod]
  have hb0 := polyModRem_all_lt hp.pos base m; have hacc0 := polyModRem_all_lt hp.pos [1] m
  simp only [hb0, hacc0, Bool.and_self, ↓reduceIte]
  rw [polyModPowMod_go_eq m e e _ _ le_rfl hb0 hacc0
    (by rw [natListToZModPoly_polyModRem]; exact poly_mod_mod _ _)]
  simp only [natListToZModPoly_polyModRem, natListToZModPoly_cons, natListToZModPoly_nil,
    Nat.cast_one, mul_zero, add_zero, map_one]
  rw [Polynomial.mul_mod, poly_mod_mod, poly_pow_mod, ← Polynomial.mul_mod, one_mul]

/-- Agreement of `Polynomial.polyModDeriv` with `Polynomial.derivative` in `(ZMod p)[X]`. -/
@[simp] theorem natListToZModPoly_polyModDeriv (p : ℕ) (l : List ℕ) :
    natListToZModPoly p (polyModDeriv p l) = (natListToZModPoly p l).derivative := by
  ext n; cases l with | nil => simp [polyModDeriv] | cons _ t =>
    rw [polyModDeriv, natListToZModPoly_polyModTrim]
    simp only [coeff_natListToZModPoly, coeff_derivative, natListToZModPoly_cons, coeff_add,
      coeff_C_succ, zero_add, coeff_X_mul, List.getElem?_map, List.getElem?_zipIdx]
    by_cases hn : n < t.length
    exacts [by rw [List.getElem?_eq_getElem hn]; simp; ring,
      by rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)]; simp]

end PolyBridge

section IntListBridge

/-- Agreement of `Polynomial.natListToZModPoly p (Polynomial.intListMod p l)` with reduction
modulo `p` of `Polynomial.intListToPoly l` for `0 < p`. -/
@[simp] theorem natListToZModPoly_intListMod {p : ℕ} (hp : 0 < p) :
    ∀ l : List ℤ, natListToZModPoly p (intListMod p l) =
      (intListToPoly l).map (Int.castRingHom (ZMod p))
  | [] => by simp [intListMod, intListToPoly_nil]
  | a :: t => by
    have hcast : (((a % (p : ℤ)).toNat : ℕ) : ZMod p) = (a : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg a (by omega)),
        ZMod.intCast_mod]
    rw [intListMod, List.map_cons, natListToZModPoly_cons, intListToPoly_cons, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_X, Int.coe_castRingHom, hcast, ← intListMod,
      natListToZModPoly_intListMod hp t]

/-- Empty list behavior of `Polynomial.intListTrim`. -/
@[simp] theorem intListTrim_nil : intListTrim [] = [] := rfl

/-- Trimming trailing zeros from an integer coefficient list preserves
`Polynomial.intListToPoly`. -/
@[simp] theorem intListToPoly_intListTrim :
    ∀ l : List ℤ, intListToPoly (intListTrim l) = intListToPoly l
  | [] => rfl
  | a :: t => by
    have ih := intListToPoly_intListTrim t; simp only [intListTrim]
    cases h : intListTrim t with
    | nil =>
      have ht : intListToPoly t = 0 := by rw [← ih, h, intListToPoly_nil]
      split_ifs with ha
      exacts [by simp [intListToPoly_cons, ht, beq_iff_eq.mp ha],
        by simp [intListToPoly_cons, ht]]
    | cons _ _ => rw [intListToPoly_cons, ← h, ih, intListToPoly_cons]

private lemma getLastD_intListTrim_ne_zero :
    ∀ {l : List ℤ}, intListTrim l ≠ [] → (intListTrim l).getLastD 0 ≠ 0
  | [], hl => (hl rfl).elim
  | _ :: t, hl => by
    simp only [intListTrim] at hl ⊢; cases h : intListTrim t with
    | nil => rw [h] at hl; split_ifs at hl ⊢ with ha; exacts [(hl rfl).elim, by simpa using ha]
    | cons _ _ => simpa [h] using getLastD_intListTrim_ne_zero (l := t) (by simp [h])

/-- An integer list trims to `[]` if and only if `Polynomial.intListToPoly` vanishes. -/
theorem intListTrim_eq_nil_iff (l : List ℤ) : intListTrim l = [] ↔ intListToPoly l = 0 := by
  refine ⟨fun h ↦ by rw [← intListToPoly_intListTrim, h, intListToPoly_nil], fun h ↦ by
    by_contra hne
    have hc := coeff_intListToPoly (intListTrim l) ((intListTrim l).length - 1)
    rw [intListToPoly_intListTrim, h, coeff_zero, ← getLastD_eq_getElem?_getD_zero] at hc
    exact getLastD_intListTrim_ne_zero hne hc.symm⟩

/-- Degree formula for `Polynomial.intListToPoly` in terms of `Polynomial.intListTrim`. -/
theorem natDegree_intListToPoly_of_intListTrim (l : List ℤ) :
    (intListToPoly l).natDegree = (intListTrim l).length - 1 := by
  by_cases hl : intListTrim l = []
  · rw [hl, (intListTrim_eq_nil_iff l).mp hl]; simp
  · rw [← intListToPoly_intListTrim l]
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      by rw [coeff_intListToPoly, List.getElem?_eq_none (by omega)]; rfl) (by
      rw [coeff_intListToPoly, ← getLastD_eq_getElem?_getD_zero]
      exact getLastD_intListTrim_ne_zero hl)

/-- Leading coefficient formula for `Polynomial.intListToPoly`. -/
theorem leadingCoeff_intListToPoly (l : List ℤ) :
    (intListToPoly l).leadingCoeff = (intListTrim l).getLastD 0 := by
  by_cases hl : intListTrim l = []
  · rw [hl, (intListTrim_eq_nil_iff l).mp hl]; simp
  · rw [leadingCoeff, natDegree_intListToPoly_of_intListTrim l, ← intListToPoly_intListTrim l,
      coeff_intListToPoly, getLastD_eq_getElem?_getD_zero]

/-- `Polynomial.isMonicIntList l = true` characterizes monicity of
`Polynomial.intListToPoly l`. -/
theorem isMonicIntList_iff (l : List ℤ) : isMonicIntList l = true ↔ (intListToPoly l).Monic := by
  rw [isMonicIntList, beq_iff_eq, Monic, leadingCoeff_intListToPoly]
  cases ht : intListTrim l with
  | nil => simp [List.getLastD]
  | cons a t =>
    simp [List.getLast?_eq_some_getLast (List.cons_ne_nil a t), List.getLast_eq_getElem]

/-- A monic integer list whose trimmed length is at least `2` gives a monic polynomial of
degree at least `1`. -/
theorem monic_and_natDegree_of_isMonicIntList {f : List ℤ}
    (hmon : isMonicIntList f = true) (hlen : 2 ≤ (intListTrim f).length) :
    (intListToPoly f).Monic ∧ 1 ≤ (intListToPoly f).natDegree :=
  ⟨(isMonicIntList_iff f).mp hmon, by rw [natDegree_intListToPoly_of_intListTrim]; omega⟩

end IntListBridge

section RabinSoundness

private lemma strip_spec (k : ℕ) (hk : 2 ≤ k) : ∀ (fuel m : ℕ), 0 < m → m ≤ fuel →
    0 < primeDivs.strip k fuel m ∧ primeDivs.strip k fuel m ≤ m ∧
      ¬ k ∣ primeDivs.strip k fuel m ∧ ∃ e : ℕ, m = k ^ e * primeDivs.strip k fuel m
  | 0, _, _, _ => by omega
  | fuel + 1, m, hm, _ => by
    simp only [primeDivs.strip]; split_ifs with hdiv
    · have hkd : k ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      obtain ⟨hp, hle', hnd, e, he⟩ := strip_spec k hk fuel (m / k)
        (Nat.div_pos (Nat.le_of_dvd hm hkd) (by omega)) (by have := Nat.div_lt_self hm hk; omega)
      exact ⟨hp, hle'.trans (Nat.div_lt_self hm hk).le, hnd, e + 1,
        by rw [pow_succ', mul_assoc, ← he, Nat.mul_div_cancel' hkd]⟩
    · exact ⟨hm, le_rfl, fun h ↦ by simp [Nat.mod_eq_zero_of_dvd h] at hdiv, 0, by simp⟩

private lemma mem_primeDivs_go_of_prime_dvd (n : ℕ) :
    ∀ (fuel k m : ℕ), 2 ≤ k → 0 < m → m ≤ n → m + 2 ≤ fuel + k →
      (∀ r : ℕ, r.Prime → r ∣ m → k ≤ r) → ∀ q : ℕ, q.Prime → q ∣ m → q ∈ primeDivs.go fuel k m
  | 0, _, m, _, hm, _, _, hmin, q, hq, hqm => by
    have := Nat.le_of_dvd hm hqm; have := hmin q hq hqm; omega
  | fuel + 1, k, m, hk, hm, hmn, _, hmin, q, hq, hqm => by
    simp only [primeDivs.go]; split_ifs with hm1 hlt hdiv
    · have := Nat.le_of_dvd hm hqm; have := hq.two_le; omega
    · have hm_p : m.Prime := Nat.prime_def_minFac.mpr ⟨by omega, by_contra fun hne ↦ by
        have := Nat.minFac_sq_le_self hm fun hp' ↦ hne hp'.minFac_eq
        have := hmin m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m); nlinarith⟩
      simp [(Nat.dvd_prime hm_p).mp hqm |>.resolve_left hq.ne_one]
    · have hkd := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      by_cases hqk : q = k
      · simp [hqk]
      · obtain ⟨hm', hle', hnd, e, he⟩ := strip_spec k hk m m hm le_rfl
        refine List.mem_cons_of_mem k (mem_primeDivs_go_of_prime_dvd n fuel (k + 1) _ (by omega)
          hm' (hle'.trans hmn) (by omega) (fun r hr hrm' ↦ by
            have := hmin r hr (he ▸ dvd_mul_of_dvd_right hrm' _)
            have : r ≠ k := fun h ↦ hnd (h ▸ hrm'); omega) q hq
          ((Nat.Coprime.pow_right e (hq.coprime_iff_not_dvd.mpr fun hqdk ↦ hqk (le_antisymm
            (Nat.le_of_dvd (by omega) hqdk) (hmin q hq (hqdk.trans hkd))))).dvd_of_dvd_mul_left
            (he ▸ hqm)))
    · have hnd : ¬ k ∣ m := fun h ↦ by simp [Nat.mod_eq_zero_of_dvd h] at hdiv
      exact mem_primeDivs_go_of_prime_dvd n fuel (k + 1) m (by omega) hm hmn (by omega)
        (fun r hr hrm ↦ by have := hmin r hr hrm; have : r ≠ k := fun h ↦ hnd (h ▸ hrm); omega)
        q hq hqm

private lemma addScaledRaw_length (c : ℕ) :
    ∀ acc e : List ℕ, (addScaledRaw c acc e).length ≤ max acc.length e.length
  | [], _ | _ :: _, [] => by simp [addScaledRaw]
  | _ :: acc, _ :: e => by
    simp only [addScaledRaw, List.length_cons]; have := addScaledRaw_length c acc e; omega

private lemma natListToZModPoly_addScaledRaw (p c : ℕ) :
    ∀ acc e : List ℕ, natListToZModPoly p (addScaledRaw c acc e) =
      natListToZModPoly p acc + C (c : ZMod p) * natListToZModPoly p e
  | [], e => by rw [addScaledRaw, natListToZModPoly_map_mul, natListToZModPoly_nil, zero_add]
  | _ :: _, [] => by simp [addScaledRaw]
  | _ :: acc, _ :: e => by simp [addScaledRaw, natListToZModPoly_addScaledRaw p c acc e]; ring

private lemma frobBasis_go_spec {p : ℕ} [Fact p.Prime] (d : ℕ) (f xp : List ℕ)
    (hxp : natListToZModPoly p xp = X ^ p % natListToZModPoly p f)
    (hf_len : (polyModTrim p f).length = d + 1) :
    ∀ (k : ℕ) (cur : List ℕ) (G : (ZMod p)[X]),
      cur.all (· < p) = true → cur.length ≤ d →
      natListToZModPoly p cur % natListToZModPoly p f = G % natListToZModPoly p f →
      let L := frobBasis.go p xp f k cur
      L.length = k ∧ (∀ e ∈ L, e.length ≤ d) ∧ ∀ (j : ℕ) (hj : j < L.length),
        natListToZModPoly p L[j] % natListToZModPoly p f =
          (G * (X ^ p) ^ j) % natListToZModPoly p f
  | 0, _, _, _, _, _ => by simp [frobBasis.go]
  | 1, cur, _, hcur, hlen, hmod => by
    simp only [frobBasis.go, hcur, ↓reduceIte]
    exact ⟨rfl, fun _ he ↦ List.mem_singleton.mp he ▸ hlen, fun j hj ↦ by
      obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
      simpa using hmod⟩
  | k + 2, cur, G, hcur, hlen, hmod => by
    have hp : p.Prime := Fact.out; set nxt := polyModRem p (mulRaw cur xp) f
    have hf_ne : polyModTrim p f ≠ [] := fun h ↦ by simp [h] at hf_len
    have ih := frobBasis_go_spec d f xp hxp hf_len (k + 1) nxt (G * X ^ p)
      (polyModRem_all_lt hp.pos _ f)
      (by have := length_polyModRem_lt hp.pos (mulRaw cur xp) hf_ne; dsimp only [nxt]; omega)
      (by simp only [nxt, natListToZModPoly_polyModRem, natListToZModPoly_mulRaw]
          rw [poly_mod_mod, hxp, Polynomial.mul_mod, poly_mod_mod, hmod, ← Polynomial.mul_mod])
    dsimp only [nxt] at ih; simp only [frobBasis.go, hcur, ↓reduceIte, List.length_cons]
    refine ⟨by omega, fun e he ↦ (List.mem_cons.mp he).elim (· ▸ hlen) (ih.2.1 e), fun j hj ↦ ?_⟩
    cases j
    exacts [by simpa using hmod, by simpa [pow_succ', ← mul_assoc] using ih.2.2 _ (by omega)]

private lemma frobStep_go_length (d : ℕ) : ∀ (cs : List ℕ) (es : List (List ℕ)) (acc : List ℕ),
    (∀ e ∈ es, e.length ≤ d) → acc.length ≤ d → (frobStep.go cs es acc).length ≤ d
  | [], _, _, _, hacc | _ :: _, [], _, _, hacc => hacc
  | c :: cs, e :: es, acc, hes, hacc => frobStep_go_length d cs es _
    (fun x hx ↦ hes x (by simp [hx])) (by
      split_ifs
      exacts [hacc, (addScaledRaw_length c acc e).trans (max_le hacc (hes e (by simp)))])

private lemma frobStep_go_spec {p : ℕ} [Fact p.Prime] (F : (ZMod p)[X]) :
    ∀ (cs : List ℕ) (es : List (List ℕ)) (acc : List ℕ) (G : (ZMod p)[X]),
      cs.length ≤ es.length →
      (∀ (j : ℕ) (hj : j < es.length), natListToZModPoly p es[j] % F = (G * (X ^ p) ^ j) % F) →
      natListToZModPoly p (frobStep.go cs es acc) % F =
        (natListToZModPoly p acc + G * (natListToZModPoly p cs) ^ p) % F
  | [], _, acc, _, _, _ => by have hp : p.Prime := Fact.out; simp [frobStep.go, hp.ne_zero]
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | c :: cs, e :: es, acc, G, hlen, hes => by
    have hp : p.Prime := Fact.out; have : CharP (ZMod p) p := ZMod.charP p
    have hacc' : natListToZModPoly p (if c == 0 then acc else addScaledRaw c acc e) =
        natListToZModPoly p acc + C (c : ZMod p) * natListToZModPoly p e := by
      split_ifs with hc
      exacts [by simp [beq_iff_eq.mp hc], natListToZModPoly_addScaledRaw p c acc e]
    rw [frobStep.go, frobStep_go_spec F cs es _ (G * X ^ p) (by simpa using hlen)
        (fun j hj ↦ by simpa [pow_succ', ← mul_assoc] using hes (j + 1) (Nat.succ_lt_succ hj)),
      hacc', natListToZModPoly_cons, add_pow_char, ← C_pow, ZMod.pow_card, mul_pow, mul_add,
      add_assoc, Polynomial.add_mod (natListToZModPoly p acc),
      Polynomial.add_mod (C (c : ZMod p) * natListToZModPoly p e),
      show (C (c : ZMod p) * natListToZModPoly p e) % F = (C (c : ZMod p) * G) % F by
        rw [Polynomial.mul_mod, show natListToZModPoly p e % F = G % F by
          simpa using hes 0 (Nat.zero_lt_succ _), ← Polynomial.mul_mod],
      ← Polynomial.add_mod, ← Polynomial.add_mod]
    congr 1; ring

private lemma rabinIrredBool_go_spec {p d : ℕ} [Fact p.Prime] {f : List ℕ}
    {targets xMod : List ℕ} {basis : List (List ℕ)}
    (hbasis_len : basis.length = d) (hbasis_mem : ∀ e ∈ basis, e.length ≤ d)
    (hbasis_mod : ∀ (j : ℕ) (hj : j < basis.length),
      natListToZModPoly p basis[j] % natListToZModPoly p f = (X ^ p) ^ j % natListToZModPoly p f)
    (hxMod : natListToZModPoly p xMod % natListToZModPoly p f = X % natListToZModPoly p f) :
    ∀ (rem i : ℕ) (cur : List ℕ), cur.length ≤ d →
      natListToZModPoly p cur % natListToZModPoly p f = X ^ (p ^ i) % natListToZModPoly p f →
      rabinIrredBool.go p f targets xMod basis i rem cur = true →
      natListToZModPoly p f ∣ X ^ (p ^ (i + rem)) - X ∧
        ∀ t ∈ targets, i ≤ t → t < i + rem → IsCoprime (X ^ (p ^ t) - X) (natListToZModPoly p f)
  | 0, i, cur, _, hcur_mod, hgo => by
    simp only [rabinIrredBool.go, beq_iff_eq] at hgo; subst hgo
    refine ⟨EuclideanDomain.mod_eq_zero.mp ?_, fun _ _ _ _ ↦ by omega⟩
    rw [Polynomial.sub_mod, show (X : (ZMod p)[X]) ^ p ^ (i + 0) % natListToZModPoly p f =
      X % natListToZModPoly p f by simpa using hcur_mod.symm.trans hxMod, sub_self]
  | rem + 1, i, cur, _, hcur_mod, hgo => by
    have hp : p.Prime := Fact.out; simp only [rabinIrredBool.go] at hgo
    set F := natListToZModPoly p f; set nxt := frobStep p basis cur
    have hnxt_all : nxt.all (· < p) = true := by
      dsimp only [nxt]; rw [frobStep, polyModTrim_def, List.all_reverse]
      exact revTrim_all_lt hp.pos _
    by_cases hok : (if targets.contains i then
        (polyModGcd p (polyModSub p cur [0, 1]) f).length == 1 else true) = true
    · simp only [hok, hnxt_all, ↓reduceIte] at hgo
      have hnxt_mod : natListToZModPoly p nxt % F = X ^ (p ^ (i + 1)) % F := by
        rw [show nxt = frobStep p basis cur from rfl, frobStep, natListToZModPoly_polyModTrim,
          frobStep_go_spec F cur basis [] 1 (by omega) (by simpa using hbasis_mod)]
        simp only [natListToZModPoly_nil, zero_add, one_mul]
        rw [← poly_pow_mod, hcur_mod, poly_pow_mod, ← pow_mul, ← pow_succ]
      have hih := rabinIrredBool_go_spec hbasis_len hbasis_mem hbasis_mod hxMod rem (i + 1) nxt
        ((length_polyModTrim_le p _).trans
          (frobStep_go_length d cur basis [] hbasis_mem (by simp))) hnxt_mod hgo
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 rem] using hih.1, fun t ht hti htlt ↦ ?_⟩
      by_cases hteq : t = i
      · subst hteq
        simp only [List.contains_iff_mem.mpr ht, ↓reduceIte, beq_iff_eq] at hok
        obtain ⟨u, v, huv⟩ :=
          (isCoprime_iff_polyModGcd_length_eq_one (polyModSub p cur [0, 1]) f).mp hok
        rw [natListToZModPoly_polyModSub hp.pos,
          show natListToZModPoly p [0, 1] = X by simp] at huv
        obtain ⟨w, hw⟩ : F ∣ X ^ (p ^ t) - natListToZModPoly p cur :=
          EuclideanDomain.mod_eq_zero.mp (by rw [Polynomial.sub_mod, hcur_mod, sub_self])
        exact ⟨u, v - u * w, by linear_combination huv + u * hw⟩
      · exact hih.2 t ht (by omega) (by omega)
    · simp only [hok, ↓reduceIte, Bool.false_eq_true] at hgo

private lemma irreducible_of_rabinCriteria {p : ℕ} (hp : p.Prime) {F : (ZMod p)[X]}
    (hdeg : 1 ≤ F.natDegree) (hdvd : F ∣ X ^ (p ^ F.natDegree) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ F.natDegree →
      IsCoprime (X ^ (p ^ (F.natDegree / q)) - X) F) : Irreducible F := by
  have : Fact p.Prime := ⟨hp⟩; set d := F.natDegree
  have hF0 : F ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  by_contra hnot; rw [irreducible_iff] at hnot; push Not at hnot
  obtain ⟨a, b, hFab, ha_nu, hb_nu⟩ := hnot (Polynomial.not_isUnit_of_natDegree_pos F hdeg)
  have ha0 := left_ne_zero_of_mul (hFab ▸ hF0); have hb0 := right_ne_zero_of_mul (hFab ▸ hF0)
  obtain ⟨g, hg_irr, hga⟩ := WfDvdMonoid.exists_irreducible_factor ha_nu ha0
  have hgF : g ∣ F := hga.trans ⟨b, hFab⟩; set k := g.natDegree
  have hk_pos : 0 < k := hg_irr.natDegree_pos
  have hk_lt : k < d := by
    have := Polynomial.natDegree_le_of_dvd hga ha0
    have := Polynomial.natDegree_mul ha0 hb0; rw [← hFab] at this
    by_contra hle; exact hb_nu (isUnit_of_natDegree_eq_zero_of_isUnit_lc
      (by omega) (leadingCoeff_ne_zero.mpr hb0).isUnit)
  have : Fact (Irreducible g) := ⟨hg_irr⟩; let E := AdjoinRoot g
  have : CharP E p := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) E)) p
  have : Module.Finite (ZMod p) E := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have : Finite E := Module.finite_of_finite (R := ZMod p) (M := E)
  let : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = p ^ k := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := E),
      Nat.card_eq_fintype_card, ZMod.card, (AdjoinRoot.powerBasis hg_irr.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  set α : E := AdjoinRoot.root g
  have hαk : α ^ p ^ k = α := by simpa [hcard] using FiniteField.pow_card α
  have hαd : α ^ p ^ d = α := sub_eq_zero.mp <| by
    simpa [AdjoinRoot.mk_X] using AdjoinRoot.mk_eq_zero.mpr (hgF.trans hdvd)
  set r := k.gcd d; set S := TauCeti.frobeniusFixedSubfield E p r
  have hαr : α ∈ S := by
    dsimp only [S]; rw [← TauCeti.frobeniusFixedSubfield_inf]
    exact ⟨TauCeti.mem_frobeniusFixedSubfield.mpr hαk,
      TauCeti.mem_frobeniusFixedSubfield.mpr hαd⟩
  have hc_mem : ∀ c : ZMod p, algebraMap (ZMod p) E c ∈ S := fun c ↦
    TauCeti.frobeniusFixedSubfield_le_of_dvd (one_dvd r)
      (TauCeti.mem_frobeniusFixedSubfield.mpr (by rw [pow_one, ← map_pow, ZMod.pow_card]))
  have hsub_all : ∀ y : E, y ∈ S := fun y ↦ by
    induction y using AdjoinRoot.induction_on with | ih u =>
    induction u using Polynomial.induction_on with
    | C c => rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]; exact hc_mem c
    | add _ _ hu hv => rw [map_add]; exact S.add_mem hu hv
    | monomial _ c _ =>
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq]
      exact S.mul_mem (hc_mem c) (S.pow_mem hαr _)
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left d hk_pos
  set Q : E[X] := X ^ p ^ r - X
  have hQ_ne : Q ≠ 0 := fun h ↦ by
    have hcoeff := congrArg (·.coeff (p ^ r)) h
    simp [Q, coeff_X, hp.ne_one, hr_pos.ne'] at hcoeff
  have hcard_le : Fintype.card E ≤ p ^ r := (Finset.card_univ (α := E) ▸
    Finset.card_le_card (s := (Finset.univ : Finset E)) (t := Q.roots.toFinset) fun y _ ↦ by
      simp [Q, hQ_ne, TauCeti.mem_frobeniusFixedSubfield.mp (hsub_all y)]).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans
      ((Polynomial.natDegree_sub_le (X ^ p ^ r : E[X]) X).trans
        (by simp only [natDegree_pow, natDegree_X, mul_one, sup_le_iff, Std.le_refl, true_and]
            exact Nat.pow_pos hp.pos))))
  have hkr : k = r := le_antisymm ((Nat.pow_le_pow_iff_right hp.one_lt).mp (hcard ▸ hcard_le))
    (Nat.le_of_dvd hk_pos (Nat.gcd_dvd_left k d))
  obtain ⟨m, hm⟩ : k ∣ d := hkr ▸ Nat.gcd_dvd_right k d
  set q := m.minFac; have hq_p : q.Prime := Nat.minFac_prime (by nlinarith)
  obtain ⟨u, v, huv⟩ := hcop q hq_p ((Nat.minFac_dvd m).trans ⟨k, by rw [hm, mul_comm]⟩)
  exact hg_irr.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right (by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
    exact TauCeti.mem_frobeniusFixedSubfield.mp (TauCeti.frobeniusFixedSubfield_le_of_dvd
      ⟨m / q, by rw [hm, Nat.mul_div_assoc k (Nat.minFac_dvd m)]⟩
      (TauCeti.mem_frobeniusFixedSubfield.mpr hαk))) u) (dvd_mul_of_dvd_right hgF v)))

/-- Soundness of `Polynomial.rabinIrredBool`: if `rabinIrredBool p f = true` for prime `p`, then
`Polynomial.natListToZModPoly p f` is irreducible in `(ZMod p)[X]`. -/
theorem irreducible_mod_of_rabinIrredBool {p : ℕ} (hp : p.Prime) {f : List ℕ}
    (h : rabinIrredBool p f = true) : Irreducible (natListToZModPoly p f) := by
  have : Fact p.Prime := ⟨hp⟩; rw [rabinIrredBool_def] at h
  simp only [Nat.not_lt.mpr hp.two_le, ↓reduceIte] at h
  set f' := polyModTrim p f; set d := f'.length - 1
  split_ifs at h with hd0; simp only [beq_iff_eq] at hd0
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hf_len : (polyModTrim p f').length = d + 1 := by
    dsimp only [f', d] at hd_pos ⊢; rw [polyModTrim_polyModTrim]; omega
  have hf'_ne : polyModTrim p f' ≠ [] := fun hf0 ↦ by rw [hf0] at hf_len; simp at hf_len
  have hbasis := frobBasis_go_spec d f' (polyModPowMod p [0, 1] p f') (by simp) hf_len d
    (polyModRem p [1] f') 1 (polyModRem_all_lt hp.pos [1] f')
    (by have := length_polyModRem_lt hp.pos [1] hf'_ne; omega) (by simp [poly_mod_mod])
  set xMod := polyModRem p [0, 1] f'
  have hxMod : natListToZModPoly p xMod % natListToZModPoly p f' =
      X % natListToZModPoly p f' := by simp [xMod, poly_mod_mod]
  have hrab := rabinIrredBool_go_spec hbasis.1 hbasis.2.1
    (fun j hj ↦ by simpa using hbasis.2.2 j hj) hxMod d 0 xMod
    (by have := length_polyModRem_lt hp.pos [0, 1] hf'_ne; dsimp only [xMod]; omega)
    (by simpa using hxMod) h
  rw [natListToZModPoly_polyModTrim] at hrab
  have hf_deg : (natListToZModPoly p f).natDegree = d :=
    natDegree_natListToZModPoly_of_polyModTrim hp.pos f
  refine irreducible_of_rabinCriteria hp (by omega) (by simpa [hf_deg] using hrab.1)
    fun q hq hqd ↦ by
      rw [hf_deg] at hqd ⊢
      exact hrab.2 (d / q) (List.mem_map.mpr ⟨q, mem_primeDivs_go_of_prime_dvd d d 2 d le_rfl
        hd_pos le_rfl (by omega) (fun _ hr _ ↦ hr.two_le) q hq hqd, rfl⟩)
        (Nat.zero_le _) (by simpa using Nat.div_lt_self hd_pos hq.one_lt)

private lemma natDegree_map_eq_of_lc_ne {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (P : R[X]) (hlc : φ P.leadingCoeff ≠ 0) : (P.map φ).natDegree = P.natDegree :=
  le_antisymm natDegree_map_le (le_natDegree_of_ne_zero (by simpa [coeff_map] using hlc))

private lemma map_zmod_lc_ne_zero {q : ℕ} [Fact q.Prime] {x : ℤ[X]}
    (hx : IsUnit x.leadingCoeff) : (Int.castRingHom (ZMod q)) x.leadingCoeff ≠ 0 :=
  fun hc ↦ not_isUnit_zero (hc ▸ hx.map (Int.castRingHom (ZMod q)))

private lemma map_zmod_ne_zero_of_isUnit_lc {q : ℕ} [Fact q.Prime] {x : ℤ[X]}
    (hx : IsUnit x.leadingCoeff) : x.map (Int.castRingHom (ZMod q)) ≠ 0 := fun hc ↦
  map_zmod_lc_ne_zero hx (by rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero
    (Int.castRingHom (ZMod q)) (map_zmod_lc_ne_zero hx), hc, Polynomial.leadingCoeff_zero])

private lemma monic_irreducible_of_irreducible_map_zmod {p : ℕ} (hp : p.Prime) {P : ℤ[X]}
    (hmon : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hmod : Irreducible (P.map (Int.castRingHom (ZMod p)))) :
    Irreducible P ∧ Irreducible (P.map (Int.castRingHom ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : Irreducible P := irreducible_iff.mpr
    ⟨Polynomial.not_isUnit_of_natDegree_pos P hdeg, fun a b hab ↦ by
      have halc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
      have lift_u : ∀ {x y : ℤ[X]}, x.leadingCoeff * y.leadingCoeff = 1 →
          IsUnit (x.map (Int.castRingHom (ZMod p))) → IsUnit x := fun {x y} hxy hxu ↦
        have hlc : IsUnit x.leadingCoeff := ⟨⟨_, _, hxy, by rw [mul_comm, hxy]⟩, rfl⟩
        isUnit_of_natDegree_eq_zero_of_isUnit_lc
          ((natDegree_map_eq_of_lc_ne _ _ (map_zmod_lc_ne_zero hlc)).symm.trans
            (Polynomial.natDegree_eq_zero_of_isUnit hxu)) hlc
      rcases hmod.isUnit_or_isUnit (by rw [hab, Polynomial.map_mul]) with ha | hb
      exacts [Or.inl (lift_u halc ha),
        Or.inr (lift_u (mul_comm a.leadingCoeff b.leadingCoeff ▸ halc) hb)]⟩
  exact ⟨hP, (hmon.irreducible_int_iff_map_rat).mp hP⟩

/-- If a monic integer polynomial of degree at least `1` reduces irreducibly modulo a prime `p`,
then it is irreducible in both `ℤ[X]` and `ℚ[X]`. -/
theorem irreducible_of_rabinIrredBool {p : ℕ} (hp : p.Prime) {f : List ℤ}
    (hmon : isMonicIntList f = true) (hlen : 2 ≤ (intListTrim f).length)
    (hrab : rabinIrredBool p (intListMod p f) = true) :
    Irreducible (intListToPoly f) ∧ Irreducible ((intListToPoly f).map (Int.castRingHom ℚ)) := by
  obtain ⟨hf_mon, hf_deg⟩ := monic_and_natDegree_of_isMonicIntList hmon hlen
  refine monic_irreducible_of_irreducible_map_zmod hp hf_mon hf_deg ?_
  rw [← natListToZModPoly_intListMod hp.pos f]; exact irreducible_mod_of_rabinIrredBool hp hrab

end RabinSoundness

section TwoPrimeSoundness

private lemma natListToZModPoly_foldl_polyModMul (p : ℕ) :
    ∀ (L : List (List ℕ)) (acc : List ℕ), natListToZModPoly p (L.foldl (polyModMul p) acc) =
      natListToZModPoly p acc * (L.map (natListToZModPoly p)).prod
  | [], _ => by simp
  | _ :: gs, _ => by
    rw [List.foldl_cons, natListToZModPoly_foldl_polyModMul p gs _, natListToZModPoly_polyModMul,
      List.map_cons, List.prod_cons]; ring

/-- Soundness of `Polynomial.factorDegsCertBool`: computes `Polynomial.factorDegrees` of
`Polynomial.intListToPoly f` modulo `p` from a certified factorization into irreducibles. -/
theorem factorDegrees_of_factorDegsCertBool {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    {f : List ℤ} {L : List (List ℕ)} (h : factorDegsCertBool p (intListMod p f) L = true) :
    (intListToPoly f).factorDegrees p =
      Multiset.ofList (L.map fun g ↦ (polyModTrim p g).length - 1) := by
  rw [factorDegsCertBool_def] at h
  simp only [Nat.not_lt.mpr hp.two_le, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq] at h
  have hmap_eq : (intListToPoly f).map (Int.castRingHom (ZMod p)) =
      (Multiset.ofList (L.map (natListToZModPoly p))).prod := by
    rw [← natListToZModPoly_intListMod hp.pos f,
      ← natListToZModPoly_polyModTrim p (intListMod p f), h.2, natListToZModPoly_foldl_polyModMul]
    simp
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod (fun q hq ↦ by
    rcases by simpa using hq with ⟨g, hg, rfl⟩
    exact irreducible_mod_of_rabinIrredBool hp (h.1.2 g hg)) hmap_eq]
  simp only [Multiset.map_coe, List.map_map]
  exact congrArg Multiset.ofList
    (List.map_congr_left fun g _ ↦ natDegree_natListToZModPoly_of_polyModTrim hp.pos g)

/-- If `Polynomial.factorDegsCertBool` succeeds with a single irreducible factor `[g]` on a
monic integer polynomial of trimmed length at least `2`, then the polynomial is irreducible over
`ℤ` and `ℚ`. -/
theorem irreducible_of_factorDegsCertBool {p : ℕ} (hp : p.Prime) {f : List ℤ}
    (hmon : isMonicIntList f = true) (hlen : 2 ≤ (intListTrim f).length)
    {g : List ℕ} (h : factorDegsCertBool p (intListMod p f) [g] = true) :
    Irreducible (intListToPoly f) ∧ Irreducible ((intListToPoly f).map (Int.castRingHom ℚ)) := by
  rw [factorDegsCertBool_def] at h
  simp only [Nat.not_lt.mpr hp.two_le, ↓reduceIte, Bool.and_eq_true, List.all_cons, List.all_nil,
    Bool.and_true, beq_iff_eq] at h
  obtain ⟨hf_mon, hf_deg⟩ := monic_and_natDegree_of_isMonicIntList hmon hlen
  refine monic_irreducible_of_irreducible_map_zmod hp hf_mon hf_deg ?_
  rw [← natListToZModPoly_intListMod hp.pos f, ← natListToZModPoly_polyModTrim p (intListMod p f),
    h.2]; simpa using irreducible_mod_of_rabinIrredBool hp h.1.2

private lemma subsetSumsMask_length :
    ∀ (ds : List ℕ) (bound : ℕ), (subsetSumsMask ds bound).length = bound + 1
  | [], _ => by simp [subsetSumsMask]
  | _ :: ds, bound => by have := subsetSumsMask_length ds bound; simp [subsetSumsMask]; omega

private lemma subsetSumsMask_getD_eq_true_iff (bound : ℕ) :
    ∀ (ds : List ℕ) (k : ℕ),
      (subsetSumsMask ds bound).getD k false = true ↔
        k ≤ bound ∧ ∃ s : Multiset ℕ, s ≤ Multiset.ofList ds ∧ s.sum = k
  | [], 0 => by simp [subsetSumsMask]
  | [], _ + 1 => by
    simp only [subsetSumsMask, Multiset.coe_nil, Multiset.le_zero, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_replicate]
    exact ⟨fun h ↦ by split_ifs at h <;> simp at h, fun ⟨_, s, hs, h⟩ ↦ by subst hs; simp at h⟩
  | d :: ds, k => by
    simp only [subsetSumsMask]; set m := subsetSumsMask ds bound
    have hm_len : m.length = bound + 1 := subsetSumsMask_length ds bound
    have hget (hk : k ≤ bound) :
        (List.zipWith (· || ·) m (List.replicate d false ++ m)).getD k false =
          (m.getD k false || if d ≤ k then m.getD (k - d) false else false) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem (by omega : k < m.length)]
      by_cases hd : d ≤ k
      · rw [List.getElem?_append_right (by simp [hd]), List.length_replicate,
          List.getElem?_eq_getElem (by omega : k - d < m.length), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k < m.length), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k - d < m.length)]; simp [hd]
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < m.length)]
        simp [hd, Nat.lt_of_not_ge hd]
    constructor
    · intro h; by_cases hk : k ≤ bound
      · rw [hget hk, Bool.or_eq_true] at h; rcases h with h1 | h2
        · obtain ⟨_, s, hs, rfl⟩ := (subsetSumsMask_getD_eq_true_iff bound ds k).mp h1
          exact ⟨hk, s, hs.trans (Multiset.le_cons_self _ _), rfl⟩
        · split_ifs at h2 with hd
          obtain ⟨_, s, hs, hsum⟩ := (subsetSumsMask_getD_eq_true_iff bound ds (k - d)).mp h2
          exact ⟨hk, d ::ₘ s, Multiset.cons_le_cons d hs, by simp [hsum]; omega⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
          List.getElem?_eq_none (by omega : m.length ≤ k)] at h; simp at h
    · rintro ⟨hk, s, hs, rfl⟩; rw [hget hk, Bool.or_eq_true]
      by_cases hmem : d ∈ s
      · right; have hsum_eq := congrArg Multiset.sum (Multiset.cons_erase hmem)
        simp only [Multiset.sum_cons] at hsum_eq
        simp only [show d ≤ s.sum by omega, ↓reduceIte]
        exact (subsetSumsMask_getD_eq_true_iff bound ds (s.sum - d)).mpr ⟨by omega, s.erase d,
          (Multiset.cons_le_cons_iff d).mp
            (by rwa [Multiset.cons_erase hmem, Multiset.cons_coe]), by omega⟩
      · left; refine (subsetSumsMask_getD_eq_true_iff bound ds s.sum).mpr ⟨hk, s, ?_, rfl⟩
        rw [Multiset.le_iff_count] at hs ⊢; intro a; rcases eq_or_ne a d with rfl | ha
        · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
        · have hsa := hs a; rwa [← Multiset.cons_coe, Multiset.count_cons_of_ne ha] at hsa

/-- Exact characterization of membership in `Polynomial.subsetSumsLe`. -/
theorem mem_subsetSumsLe_iff (degs : List ℕ) (bound k : ℕ) :
    k ∈ subsetSumsLe degs bound ↔
      k ≤ bound ∧ ∃ s : Multiset ℕ, s ≤ Multiset.ofList degs ∧ s.sum = k := by
  simp only [subsetSumsLe, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    subsetSumsMask_getD_eq_true_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hk, h⟩ ↦ ⟨hk, hk, h⟩⟩

/-- Soundness of `Polynomial.twoPrimeDisjointDegsBool`: if two prime factorizations of `f` mod
`p₁` and mod `p₂` have no common positive factor-degree subset sum up to `deg f / 2`, then
`Polynomial.intListToPoly f` is irreducible in `ℤ[X]` and `ℚ[X]`. -/
theorem irreducible_of_twoPrimeDisjointDegsBool {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    {f : List ℤ} {L₁ L₂ : List (List ℕ)}
    (h : twoPrimeDisjointDegsBool p₁ p₂ f L₁ L₂ = true) :
    Irreducible (intListToPoly f) ∧ Irreducible ((intListToPoly f).map (Int.castRingHom ℚ)) := by
  have : Fact p₁.Prime := ⟨hp₁⟩; have : Fact p₂.Prime := ⟨hp₂⟩
  rw [twoPrimeDisjointDegsBool_def] at h; dsimp only at h; split_ifs at h with hbad
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not, not_lt,
    Bool.and_eq_true, List.all_eq_true] at hbad h
  rcases hbad with ⟨hlast, hdeg2⟩; rcases h with ⟨⟨hcert₁, hcert₂⟩, hdisj⟩
  have hf_mon : (intListToPoly f).Monic :=
    (isMonicIntList_iff f).mp (by rw [isMonicIntList, beq_iff_eq]; exact hlast)
  have hf_deg := natDegree_intListToPoly_of_intListTrim f
  set bound := ((intListTrim f).length - 1) / 2
  set d₁ := L₁.map fun g ↦ (polyModTrim p₁ g).length - 1
  set d₂ := L₂.map fun g ↦ (polyModTrim p₂ g).length - 1
  have hfd₁ : (intListToPoly f).factorDegrees p₁ = Multiset.ofList d₁ :=
    intListToPoly_intListTrim f ▸ factorDegrees_of_factorDegsCertBool hp₁ hcert₁
  have hfd₂ : (intListToPoly f).factorDegrees p₂ = Multiset.ofList d₂ :=
    intListToPoly_intListTrim f ▸ factorDegrees_of_factorDegsCertBool hp₂ hcert₂
  have hint_irr : Irreducible (intListToPoly f) := by
    by_contra hnot; rw [irreducible_iff] at hnot; push Not at hnot
    obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hnot (Polynomial.not_isUnit_of_natDegree_pos _ (by omega))
    wlog ha_le : a.natDegree ≤ bound generalizing a b
    · exact this b a (hab.trans (mul_comm _ _)) hb_nu ha_nu (by
        have := Polynomial.natDegree_mul (left_ne_zero_of_mul (hab ▸ hf_mon.ne_zero))
          (right_ne_zero_of_mul (hab ▸ hf_mon.ne_zero))
        rw [← hab, hf_deg] at this; omega)
    have halc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hf_mon.leadingCoeff]
    have ha_lc : IsUnit a.leadingCoeff := ⟨⟨_, _, halc, by rw [mul_comm, halc]⟩, rfl⟩
    have hb_lc : IsUnit b.leadingCoeff :=
      ⟨⟨_, _, mul_comm a.leadingCoeff b.leadingCoeff ▸ halc, halc⟩, rfl⟩
    have ha_pos : 1 ≤ a.natDegree := Nat.pos_of_ne_zero fun h0 ↦
      ha_nu (isUnit_of_natDegree_eq_zero_of_isUnit_lc h0 ha_lc)
    have mem_mask : ∀ (q : ℕ) [Fact q.Prime] (dq : List ℕ),
        (intListToPoly f).factorDegrees q = Multiset.ofList dq →
        (subsetSumsMask dq bound)[a.natDegree]'(by rw [subsetSumsMask_length]; omega) = true :=
      fun q _ dq hfdq ↦ by
        have hm := (subsetSumsMask_getD_eq_true_iff bound dq a.natDegree).mpr
          ⟨ha_le, a.factorDegrees q,
            by rw [← hfdq, hab, factorDegrees_mul a b q (map_zmod_ne_zero_of_isUnit_lc ha_lc)
                 (map_zmod_ne_zero_of_isUnit_lc hb_lc)]; exact le_self_add,
            by rw [sum_factorDegrees_eq_natDegree_map,
              natDegree_map_eq_of_lc_ne _ a (map_zmod_lc_ne_zero ha_lc)]⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by rw [subsetSumsMask_length]; omega :
            a.natDegree < (subsetSumsMask dq bound).length)] using hm
    have hmem := hdisj _ (List.getElem_mem (by
      rw [List.length_zipWith, List.length_tail, List.length_tail, subsetSumsMask_length,
        subsetSumsMask_length]; omega : a.natDegree - 1 < (List.zipWith (· && ·)
        (subsetSumsMask d₁ bound).tail (subsetSumsMask d₂ bound).tail).length))
    rw [List.getElem_zipWith, List.getElem_tail, List.getElem_tail] at hmem
    simp [Nat.sub_add_cancel ha_pos, mem_mask p₁ d₁ hfd₁, mem_mask p₂ d₂ hfd₂] at hmem
  exact ⟨hint_irr, (hf_mon.irreducible_int_iff_map_rat).mp hint_irr⟩

end TwoPrimeSoundness

section QuickProbe

private example : (rabinIrredBool 13
      [1, 11, 1, 10, 8, 12, 5, 1, 1, 6, 1, 11, 6, 10, 7, 0, 12, 11, 1, 2, 1] &&
    rabinIrredBool 31
      [1, 27, 27, 6, 18, 15, 29, 10, 1, 13, 14, 10, 20, 22, 11, 13, 18, 23, 7, 25, 1] &&
    twoPrimeDisjointDegsBool 2 3
      [1, 3, -2, 0, 3, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1]
      [[1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
      [[1, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]) = true := by decide

end QuickProbe

end Polynomial
end
