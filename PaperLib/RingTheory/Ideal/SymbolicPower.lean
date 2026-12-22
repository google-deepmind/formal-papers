module

public import PaperLib.RingTheory.Filtration.Basic
public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.RingTheory.Derivation.Ideal

/-!
# Symbolic Powers of Ideals, Zariski–Nagata Differential Containment, and the Quadratic Cone

For a prime ideal `P` of a commutative semiring `R`, the `n`-th symbolic power `P.symbolicPow n`
(`P^{(n)}`) is defined as the scalar saturation `(P ^ n).saturationBy P.primeCompl` with respect to
the multiplicative complement `P.primeCompl = R \ P`, consisting of all `r : R` such that
`s * r ∈ P ^ n` for some `s ∉ P`. In any localization `S` of `R` at `P`
(`[IsLocalization.AtPrime S P]`), `P.symbolicPow n` coincides with the contraction
`((P.map (algebraMap R S)) ^ n).comap (algebraMap R S)` of the `n`-th power of the extended maximal
ideal, while extending `P.symbolicPow n` to `S` recovers `(P.map (algebraMap R S)) ^ n`.

For `n ≠ 0`, `P.symbolicPow n` is a `P`-primary ideal and is the unique smallest `P`-primary ideal
containing `P ^ n` (`Ideal.symbolicPow_le_iff_of_isPrimary`); consequently `P ^ n` is primary if
and only if `P.symbolicPow n = P ^ n` (`Ideal.isPrimary_pow_iff_symbolicPow_eq_pow`), which holds
in particular whenever `P` is maximal (`Ideal.symbolicPow_eq_pow_of_isMaximal`). Extending symbolic
powers to an arbitrary ideal `I : Ideal R` via minimal primes defines
`I.minimalSymbolicPow n = ⨅ p : I.minimalPrimes, p.1.symbolicPow n`, recovering `P.symbolicPow n`
when `I = P` is prime and `I.radical` at `n = 1`. Both `P.symbolicPow` and `I.minimalSymbolicPow`
form multiplicative ideal filtrations (`Ideal.IsMulFiltration`).

On the differential side, over any commutative `A`-algebra `R`, every derivation
`D : Derivation A R R` maps `P.symbolicPow (n + 1)` into `P.symbolicPow n`
(`Derivation.apply_mem_symbolicPow`) and `I.minimalSymbolicPow (n + 1)` into
`I.minimalSymbolicPow n` (`Derivation.apply_mem_minimalSymbolicPow`), establishing the general
differential-containment half of the Zariski–Nagata theorem together with its higher-order iterate
corollaries.

Finally, on the affine quadratic cone `QuadCone = ℤ[X₀, X₁, X₂] ⧸ (X₀ X₁ - X₂²)`, the ruling ideal
`quadConePrime = (x₀, x₂)` is prime and satisfies `x₀ ∈ quadConePrime.symbolicPow 2` (witnessed by
`x₁ ∉ quadConePrime` and `x₁ x₀ = x₂² ∈ quadConePrime ^ 2`), whereas an explicit homomorphism into
the dual numbers `TrivSqZeroExt ℤ ℤ` separates `x₀` from `quadConePrime ^ 2`, establishing strict
containment `quadConePrime ^ 2 < quadConePrime.symbolicPow 2` and non-primarity of
`quadConePrime ^ 2`.

## Main declarations

* `Ideal.IsPrime.isSaturatedBy_primeCompl`, `Ideal.symbolicPow`, `Ideal.symbolicPow_def`,
  `Ideal.mem_symbolicPow_iff`, `Ideal.isSaturatedBy_primeCompl_symbolicPow`,
  `Ideal.saturationBy_primeCompl_symbolicPow`, `Ideal.mul_mem_symbolicPow_iff_right`,
  `Ideal.mul_mem_symbolicPow_iff_left`, `Ideal.symbolicPow_colon_singleton_of_notMem`,
  `Ideal.symbolicPow_colon_span_singleton_of_notMem`,
  `Ideal.elemSaturation_symbolicPow_of_notMem`: prime symbolic powers and saturation/colon
  invariance outside `P`.
* `Ideal.symbolicPow_zero`, `Ideal.symbolicPow_one`, `Ideal.pow_le_symbolicPow`,
  `Ideal.symbolicPow_le_self`, `Ideal.symbolicPow_ne_top`, `Ideal.symbolicPow_eq_top_iff`,
  `Ideal.radical_symbolicPow`, `Ideal.isPrimary_symbolicPow`, `Ideal.symbolicPow_le_of_isPrimary`,
  `Ideal.symbolicPow_le_iff_of_isPrimary`, `Ideal.symbolicPow_eq_pow_of_isPrimary`,
  `Ideal.isPrimary_pow_iff_symbolicPow_eq_pow`, `Ideal.symbolicPow_eq_pow_of_isMaximal`:
  boundary behavior, `P`-primarity, minimal primary universal property, and maximal-ideal collapse.
* `Ideal.symbolicPow_succ_le`, `Ideal.antitone_symbolicPow`, `Ideal.symbolicPow_mul_le`,
  `Ideal.instIsMulFiltrationSymbolicPow`, `Ideal.isProperFiltration_symbolicPow`: multiplicative
  filtration structure on `P.symbolicPow`.
* `Ideal.instIsPrimeCoeMinimalPrimes`, `Ideal.minimalSymbolicPow`, `Ideal.minimalSymbolicPow_def`,
  `Ideal.mem_minimalSymbolicPow_iff`, `Ideal.mem_minimalSymbolicPow_iff_forall`,
  `Ideal.minimalSymbolicPow_top`, `Ideal.minimalSymbolicPow_zero`,
  `Ideal.minimalSymbolicPow_of_isPrime`, `Ideal.minimalSymbolicPow_radical`,
  `Ideal.minimalSymbolicPow_one_eq_radical`, `Ideal.pow_le_minimalSymbolicPow`,
  `Ideal.minimalSymbolicPow_le_radical`, `Ideal.radical_minimalSymbolicPow`,
  `Ideal.minimalSymbolicPow_ne_top_iff`, `Ideal.minimalSymbolicPow_succ_le`,
  `Ideal.antitone_minimalSymbolicPow`, `Ideal.minimalSymbolicPow_mul_le`,
  `Ideal.instIsMulFiltrationMinimalSymbolicPow`: minimal-prime symbolic powers and their
  multiplicative filtration structure.
* `Ideal.comap_algebraMap_map_pow_eq_symbolicPow`, `Ideal.map_algebraMap_symbolicPow`,
  `Ideal.comap_algebraMap_maximalIdeal_pow_eq_symbolicPow`,
  `Ideal.map_algebraMap_symbolicPow_eq_maximalIdeal_pow`: localization contraction and extension at
  `P`.
* `Derivation.apply_mem_pow_of_mem_pow_succ`, `Derivation.apply_mem_symbolicPow`,
  `Derivation.iterate_apply_mem_symbolicPow`,
  `Derivation.iterate_apply_mem_of_mem_symbolicPow_succ`,
  `Derivation.apply_mem_minimalSymbolicPow`, `Derivation.iterate_apply_mem_minimalSymbolicPow`,
  `Derivation.iterate_apply_mem_radical_of_mem_minimalSymbolicPow_succ`: Zariski–Nagata
  differential containment for prime and minimal-prime symbolic powers.
* `Ideal.quadConeRel`, `Ideal.QuadCone`, `Ideal.quadConePrime`,
  `Ideal.instIsPrimeQuadConePrime`, `Ideal.instNontrivialQuadCone`,
  `Ideal.mk_X_one_notMem_quadConePrime`, `Ideal.mk_X_zero_mem_quadConePrime_symbolicPow_two`,
  `Ideal.mk_X_zero_notMem_quadConePrime_sq`, `Ideal.quadConePrime_sq_lt_symbolicPow_two`,
  `Ideal.not_isPrimary_quadConePrime_sq`: strict containment `P ^ 2 < P.symbolicPow 2` on the
  quadratic cone over `ℤ`.
-/

@[expose] public section

namespace Ideal

/-! ### Prime symbolic powers and saturation/colon calculus -/

section SymbolicPowCore

variable {R : Type*} [CommSemiring R]

/-- Every prime ideal `P` is saturated with respect to its multiplicative complement
`P.primeCompl`. -/
theorem IsPrime.isSaturatedBy_primeCompl {P : Ideal R} (hP : P.IsPrime) :
    P.IsSaturatedBy P.primeCompl := by
  rw [Submodule.isSaturatedBy_def]
  intro s hs r hsr
  rw [smul_eq_mul] at hsr
  exact (hP.mem_or_mem hsr).resolve_left hs

/-- The `n`-th symbolic power `P^{(n)}` of a prime ideal `P` over a commutative semiring `R`,
defined as the scalar saturation `(P ^ n).saturationBy P.primeCompl`. -/
def symbolicPow (P : Ideal R) [P.IsPrime] (n : ℕ) : Ideal R :=
  (P ^ n).saturationBy P.primeCompl

/-- Definitional expansion of `Ideal.symbolicPow` as `(P ^ n).saturationBy P.primeCompl`. -/
theorem symbolicPow_def (P : Ideal R) [P.IsPrime] (n : ℕ) :
    P.symbolicPow n = (P ^ n).saturationBy P.primeCompl :=
  rfl

/-- Elementwise membership criterion for `P.symbolicPow n`: `r ∈ P.symbolicPow n` if and only if
`s * r ∈ P ^ n` for some `s ∉ P`. -/
@[simp, grind =]
theorem mem_symbolicPow_iff {P : Ideal R} [P.IsPrime] {n : ℕ} {r : R} :
    r ∈ P.symbolicPow n ↔ ∃ s ∉ P, s * r ∈ P ^ n :=
  Submodule.mem_saturationBy_iff

/-- Every symbolic power `P.symbolicPow n` is saturated with respect to `P.primeCompl`. -/
@[simp]
theorem isSaturatedBy_primeCompl_symbolicPow (P : Ideal R) [P.IsPrime] (n : ℕ) :
    (P.symbolicPow n).IsSaturatedBy P.primeCompl :=
  (P ^ n).isSaturatedBy_saturationBy P.primeCompl

/-- Saturating `P.symbolicPow n` again by `P.primeCompl` leaves `P.symbolicPow n` unchanged. -/
@[simp, grind =]
theorem saturationBy_primeCompl_symbolicPow (P : Ideal R) [P.IsPrime] (n : ℕ) :
    (P.symbolicPow n).saturationBy P.primeCompl = P.symbolicPow n :=
  (P ^ n).saturationBy_saturationBy P.primeCompl

/-- Left multiplication by an element `s ∉ P` preserves and reflects membership in
`P.symbolicPow n`. -/
theorem mul_mem_symbolicPow_iff_right {P : Ideal R} [P.IsPrime] {n : ℕ} {s r : R} (hs : s ∉ P) :
    s * r ∈ P.symbolicPow n ↔ r ∈ P.symbolicPow n :=
  ⟨fun h ↦ ((P.symbolicPow n).isSaturatedBy_def P.primeCompl).mp
      (isSaturatedBy_primeCompl_symbolicPow P n) hs h,
    (P.symbolicPow n).mul_mem_left s⟩

/-- Right multiplication by an element `s ∉ P` preserves and reflects membership in
`P.symbolicPow n`. -/
theorem mul_mem_symbolicPow_iff_left {P : Ideal R} [P.IsPrime] {n : ℕ} {s r : R} (hs : s ∉ P) :
    r * s ∈ P.symbolicPow n ↔ r ∈ P.symbolicPow n := by
  rw [mul_comm, mul_mem_symbolicPow_iff_right hs]

/-- Dividing `P.symbolicPow n` by `{s}` for `s ∉ P` leaves `P.symbolicPow n` unchanged. -/
theorem symbolicPow_colon_singleton_of_notMem {P : Ideal R} [P.IsPrime] (n : ℕ) {s : R}
    (hs : s ∉ P) :
    (P.symbolicPow n).colon {s} = P.symbolicPow n := by
  refine le_antisymm (fun r hr ↦ ?_) le_colon
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_mem_symbolicPow_iff_left hs] at hr
  exact hr

/-- Dividing `P.symbolicPow n` by the principal ideal `span {s}` for `s ∉ P` leaves
`P.symbolicPow n` unchanged. -/
theorem symbolicPow_colon_span_singleton_of_notMem {P : Ideal R} [P.IsPrime] (n : ℕ) {s : R}
    (hs : s ∉ P) :
    (P.symbolicPow n).colon (span {s} : Set R) = P.symbolicPow n := by
  rw [colon_span, symbolicPow_colon_singleton_of_notMem n hs]

/-- Principal saturation `(P.symbolicPow n).elemSaturation s` with respect to any `s ∉ P` leaves
`P.symbolicPow n` unchanged. -/
theorem elemSaturation_symbolicPow_of_notMem {P : Ideal R} [P.IsPrime] (n : ℕ) {s : R}
    (hs : s ∉ P) :
    (P.symbolicPow n).elemSaturation s = P.symbolicPow n := by
  rw [elemSaturation_def]
  exact idealSaturation_eq_self_of_colon_eq_self (symbolicPow_colon_span_singleton_of_notMem n hs)

/-! ### Boundary values, primarity, and minimal `P`-primary characterization -/

/-- The `0`-th symbolic power of any prime ideal `P` is the unit ideal `⊤`. -/
@[simp, grind =]
theorem symbolicPow_zero (P : Ideal R) [P.IsPrime] :
    P.symbolicPow 0 = ⊤ := by
  rw [symbolicPow_def, pow_zero, one_eq_top, Submodule.saturationBy_top]

/-- The `1`-st symbolic power of any prime ideal `P` equals `P` itself. -/
@[simp, grind =]
theorem symbolicPow_one (P : Ideal R) [hP : P.IsPrime] :
    P.symbolicPow 1 = P := by
  rw [symbolicPow_def, pow_one]
  exact Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hP.isSaturatedBy_primeCompl

/-- Every ordinary power `P ^ n` of a prime ideal `P` is contained in its symbolic power
`P.symbolicPow n`. -/
theorem pow_le_symbolicPow (P : Ideal R) [P.IsPrime] (n : ℕ) :
    P ^ n ≤ P.symbolicPow n :=
  (P ^ n).le_saturationBy P.primeCompl

/-- For every nonzero exponent `n ≠ 0`, `P.symbolicPow n` is contained in `P`. -/
theorem symbolicPow_le_self {P : Ideal R} [hP : P.IsPrime] {n : ℕ} (hn : n ≠ 0) :
    P.symbolicPow n ≤ P := by
  rw [symbolicPow_def, Submodule.saturationBy_le_iff hP.isSaturatedBy_primeCompl]
  exact pow_le_self hn

/-- For every nonzero exponent `n ≠ 0`, `P.symbolicPow n` is a proper ideal. -/
theorem symbolicPow_ne_top {P : Ideal R} [hP : P.IsPrime] {n : ℕ} (hn : n ≠ 0) :
    P.symbolicPow n ≠ ⊤ :=
  fun htop ↦ hP.ne_top (top_unique (htop ▸ symbolicPow_le_self hn))

/-- A symbolic power `P.symbolicPow n` of a prime ideal `P` equals `⊤` if and only if `n = 0`. -/
theorem symbolicPow_eq_top_iff {P : Ideal R} [P.IsPrime] {n : ℕ} :
    P.symbolicPow n = ⊤ ↔ n = 0 :=
  ⟨fun h ↦ by_contra fun hn ↦ symbolicPow_ne_top hn h, fun h ↦ h ▸ symbolicPow_zero P⟩

/-- For every nonzero exponent `n ≠ 0`, the radical of `P.symbolicPow n` equals `P`. -/
theorem radical_symbolicPow {P : Ideal R} [hP : P.IsPrime] {n : ℕ} (hn : n ≠ 0) :
    (P.symbolicPow n).radical = P := by
  refine le_antisymm (hP.radical_le_iff.mpr (symbolicPow_le_self hn)) ?_
  calc
    P = P.radical := hP.radical.symm
    _ = (P ^ n).radical := (radical_pow P hn).symm
    _ ≤ (P.symbolicPow n).radical := radical_mono (pow_le_symbolicPow P n)

/-- For every nonzero exponent `n ≠ 0`, the symbolic power `P.symbolicPow n` is a primary ideal. -/
theorem isPrimary_symbolicPow {P : Ideal R} [hP : P.IsPrime] {n : ℕ} (hn : n ≠ 0) :
    (P.symbolicPow n).IsPrimary := by
  rw [isPrimary_iff, radical_symbolicPow hn]
  refine ⟨symbolicPow_ne_top hn, fun {x y} hxy ↦ ?_⟩
  by_cases hy : y ∈ P
  · exact Or.inr hy
  · refine Or.inl ?_
    obtain ⟨s, hs, hsxy⟩ := mem_symbolicPow_iff.mp hxy
    refine mem_symbolicPow_iff.mpr ⟨s * y, hP.mul_notMem hs hy, ?_⟩
    have heq : (s * y) * x = s * (x * y) := by ring
    exact heq ▸ hsxy

/-- **Minimality of symbolic powers among `P`-primary ideals.** Any primary ideal `Q` with radical
`P` that contains `P ^ n` also contains `P.symbolicPow n`. -/
theorem symbolicPow_le_of_isPrimary {P Q : Ideal R} [P.IsPrime] {n : ℕ} (hQ : Q.IsPrimary)
    (hrad : Q.radical = P) (hle : P ^ n ≤ Q) :
    P.symbolicPow n ≤ Q := by
  intro r hr
  obtain ⟨s, hs, hsr⟩ := mem_symbolicPow_iff.mp hr
  have hrsQ : r * s ∈ Q := mul_comm s r ▸ hle hsr
  exact ((isPrimary_iff.mp hQ).2 hrsQ).resolve_right (hrad.symm ▸ hs)

/-- For a primary ideal `Q` with radical `P`, `P.symbolicPow n ≤ Q` holds if and only if
`P ^ n ≤ Q`, characterizing `P.symbolicPow n` for `n ≠ 0` as the smallest `P`-primary ideal
containing `P ^ n`. -/
theorem symbolicPow_le_iff_of_isPrimary {P Q : Ideal R} [P.IsPrime] {n : ℕ} (hQ : Q.IsPrimary)
    (hrad : Q.radical = P) :
    P.symbolicPow n ≤ Q ↔ P ^ n ≤ Q :=
  ⟨(pow_le_symbolicPow P n).trans, symbolicPow_le_of_isPrimary hQ hrad⟩

/-- If the ordinary power `P ^ n` of a prime ideal `P` is primary, then `P.symbolicPow n = P ^ n`.
(For `n = 0`, `P ^ 0 = ⊤` is never primary, so the hypothesis is vacuous.) -/
theorem symbolicPow_eq_pow_of_isPrimary {P : Ideal R} [hP : P.IsPrime] {n : ℕ}
    (hprim : (P ^ n).IsPrimary) :
    P.symbolicPow n = P ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exfalso
    exact (isPrimary_iff.mp hprim).1 (by rw [pow_zero, one_eq_top])
  · refine le_antisymm ?_ (pow_le_symbolicPow P n)
    exact symbolicPow_le_of_isPrimary hprim ((radical_pow P hn).trans hP.radical) le_rfl

/-- For `n ≠ 0`, the ordinary power `P ^ n` of a prime ideal `P` is primary if and only if
`P.symbolicPow n = P ^ n`. -/
theorem isPrimary_pow_iff_symbolicPow_eq_pow {P : Ideal R} [P.IsPrime] {n : ℕ} (hn : n ≠ 0) :
    (P ^ n).IsPrimary ↔ P.symbolicPow n = P ^ n :=
  ⟨symbolicPow_eq_pow_of_isPrimary, fun h ↦ h ▸ isPrimary_symbolicPow hn⟩

/-- Every symbolic power of a maximal ideal `P` coincides with its ordinary power `P ^ n`. -/
theorem symbolicPow_eq_pow_of_isMaximal (P : Ideal R) [hmax : P.IsMaximal] (n : ℕ) :
    P.symbolicPow n = P ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [symbolicPow_zero, pow_zero, one_eq_top]
  · refine symbolicPow_eq_pow_of_isPrimary (isPrimary_of_isMaximal_radical ?_)
    rw [radical_pow P hn, hmax.isPrime.radical]
    exact hmax

/-! ### Multiplicative filtration structure and minimal-prime symbolic powers -/

/-- Symbolic powers decrease by single steps: `P.symbolicPow (n + 1) ≤ P.symbolicPow n`. -/
theorem symbolicPow_succ_le (P : Ideal R) [P.IsPrime] (n : ℕ) :
    P.symbolicPow (n + 1) ≤ P.symbolicPow n :=
  Submodule.saturationBy_mono (pow_le_pow_right (Nat.le_succ n))

/-- The symbolic power sequence `n ↦ P.symbolicPow n` is antitone. -/
theorem antitone_symbolicPow (P : Ideal R) [P.IsPrime] :
    Antitone P.symbolicPow :=
  antitone_nat_of_succ_le (symbolicPow_succ_le P)

/-- Submultiplicativity of symbolic powers:
`P.symbolicPow m * P.symbolicPow n ≤ P.symbolicPow (m + n)`. -/
theorem symbolicPow_mul_le (P : Ideal R) [hP : P.IsPrime] (m n : ℕ) :
    P.symbolicPow m * P.symbolicPow n ≤ P.symbolicPow (m + n) := by
  refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
  obtain ⟨s, hs, hsx⟩ := mem_symbolicPow_iff.mp hx
  obtain ⟨t, ht, hty⟩ := mem_symbolicPow_iff.mp hy
  refine mem_symbolicPow_iff.mpr ⟨s * t, hP.mul_notMem hs ht, ?_⟩
  have heq : (s * t) * (x * y) = (s * x) * (t * y) := by ring
  rw [heq, pow_add]
  exact mul_mem_mul hsx hty

/-- For any prime ideal `P`, the symbolic power family `P.symbolicPow` forms a multiplicative ideal
filtration (`Ideal.IsMulFiltration`). -/
instance instIsMulFiltrationSymbolicPow (P : Ideal R) [P.IsPrime] :
    IsMulFiltration P.symbolicPow where
  zero_eq_top := symbolicPow_zero P
  antitone := antitone_symbolicPow P
  mul_le := symbolicPow_mul_le P

/-- For any prime ideal `P`, the symbolic power filtration `P.symbolicPow` is proper
(`P.symbolicPow 1 ≠ ⊤`). -/
theorem isProperFiltration_symbolicPow (P : Ideal R) [hP : P.IsPrime] :
    IsProperFiltration P.symbolicPow := by
  rw [isProperFiltration_iff, symbolicPow_one]
  exact hP.ne_top

/-- Every minimal prime `p : I.minimalPrimes` over an ideal `I` is a prime ideal. -/
instance instIsPrimeCoeMinimalPrimes {I : Ideal R} (p : I.minimalPrimes) : p.val.IsPrime :=
  p.property.isPrime

/-- Minimal-prime `n`-th symbolic power `I.minimalSymbolicPow n = ⨅ p : I.minimalPrimes, p^{(n)}`
of an arbitrary ideal `I` over a commutative semiring `R`. -/
def minimalSymbolicPow (I : Ideal R) (n : ℕ) : Ideal R :=
  ⨅ p : I.minimalPrimes, p.val.symbolicPow n

/-- Definitional expansion of `Ideal.minimalSymbolicPow` as the intersection of `p.1.symbolicPow n`
over `p : I.minimalPrimes`. -/
theorem minimalSymbolicPow_def (I : Ideal R) (n : ℕ) :
    I.minimalSymbolicPow n = ⨅ p : I.minimalPrimes, p.val.symbolicPow n :=
  rfl

/-- Membership in `I.minimalSymbolicPow n`: `r` lies in `I.minimalSymbolicPow n` if and only if
`r ∈ p.1.symbolicPow n` for every minimal prime `p : I.minimalPrimes`. -/
@[simp, grind =]
theorem mem_minimalSymbolicPow_iff {I : Ideal R} {n : ℕ} {r : R} :
    r ∈ I.minimalSymbolicPow n ↔ ∀ p : I.minimalPrimes, r ∈ p.val.symbolicPow n :=
  Submodule.mem_iInf _

/-- Unbundled prime quantification for `I.minimalSymbolicPow n`: `r ∈ I.minimalSymbolicPow n` if
and only if `r ∈ P.symbolicPow n` for every prime ideal `P ∈ I.minimalPrimes`. -/
theorem mem_minimalSymbolicPow_iff_forall {I : Ideal R} {n : ℕ} {r : R} :
    r ∈ I.minimalSymbolicPow n ↔
      ∀ (P : Ideal R) [P.IsPrime], P ∈ I.minimalPrimes → r ∈ P.symbolicPow n := by
  rw [mem_minimalSymbolicPow_iff]
  exact ⟨fun h P _ hP ↦ h ⟨P, hP⟩, fun h p ↦ h p.val p.property⟩

/-- Every minimal-prime symbolic power of the unit ideal `⊤` equals `⊤` (vacuous intersection over
`(⊤ : Ideal R).minimalPrimes = ∅`). -/
@[simp, grind =]
theorem minimalSymbolicPow_top (n : ℕ) :
    (⊤ : Ideal R).minimalSymbolicPow n = ⊤ := by
  ext r
  simp only [mem_minimalSymbolicPow_iff, Submodule.mem_top, iff_true]
  intro p
  exfalso
  exact Set.notMem_empty p.val (minimalPrimes_top (R := R) ▸ p.property)

/-- The `0`-th minimal-prime symbolic power of any ideal `I` equals `⊤`. -/
@[simp, grind =]
theorem minimalSymbolicPow_zero (I : Ideal R) :
    I.minimalSymbolicPow 0 = ⊤ := by
  rw [minimalSymbolicPow_def]
  simp only [symbolicPow_zero, iInf_top]

/-- When `P` is a prime ideal, `P.minimalSymbolicPow n` coincides with `P.symbolicPow n`. -/
@[simp, grind =]
theorem minimalSymbolicPow_of_isPrime (P : Ideal R) [hP : P.IsPrime] (n : ℕ) :
    P.minimalSymbolicPow n = P.symbolicPow n := by
  have hmem : P ∈ P.minimalPrimes := by
    rw [minimalPrimes_eq_subsingleton_self (I := P)]
    exact Set.mem_singleton P
  refine le_antisymm (iInf_le (fun p : P.minimalPrimes ↦ p.val.symbolicPow n) ⟨P, hmem⟩) ?_
  rintro x hx
  refine mem_minimalSymbolicPow_iff.mpr fun ⟨q, hq⟩ ↦ ?_
  have hqP : q = P :=
    Set.mem_singleton_iff.mp (minimalPrimes_eq_subsingleton_self (I := P) ▸ hq)
  subst hqP
  exact hx

/-- Minimal-prime symbolic powers depend only on the radical `I.radical` of `I`. -/
@[simp, grind =]
theorem minimalSymbolicPow_radical (I : Ideal R) (n : ℕ) :
    I.radical.minimalSymbolicPow n = I.minimalSymbolicPow n := by
  ext r
  simp only [mem_minimalSymbolicPow_iff_forall, radical_minimalPrimes]

/-- The `1`-st minimal-prime symbolic power of any ideal `I` equals its radical `I.radical`. -/
theorem minimalSymbolicPow_one_eq_radical (I : Ideal R) :
    I.minimalSymbolicPow 1 = I.radical := by
  rw [minimalSymbolicPow_def, ← sInf_minimalPrimes, sInf_eq_iInf']
  exact iInf_congr fun p ↦ symbolicPow_one p.val

/-- Every ordinary power `I ^ n` of an ideal `I` is contained in `I.minimalSymbolicPow n`. -/
theorem pow_le_minimalSymbolicPow (I : Ideal R) (n : ℕ) :
    I ^ n ≤ I.minimalSymbolicPow n :=
  le_iInf fun p ↦ (pow_right_mono p.property.le n).trans (pow_le_symbolicPow p.val n)

/-- For `n ≠ 0`, `I.minimalSymbolicPow n` is contained in `I.radical`. -/
theorem minimalSymbolicPow_le_radical {I : Ideal R} {n : ℕ} (hn : n ≠ 0) :
    I.minimalSymbolicPow n ≤ I.radical := by
  rw [← sInf_minimalPrimes, sInf_eq_iInf']
  exact iInf_mono fun p ↦ symbolicPow_le_self hn

/-- For `n ≠ 0`, the radical of `I.minimalSymbolicPow n` equals `I.radical`. -/
theorem radical_minimalSymbolicPow {I : Ideal R} {n : ℕ} (hn : n ≠ 0) :
    (I.minimalSymbolicPow n).radical = I.radical := by
  refine le_antisymm ?_ ?_
  · exact (radical_mono (minimalSymbolicPow_le_radical hn)).trans (radical_idem I).le
  · rw [← radical_pow I hn]
    exact radical_mono (pow_le_minimalSymbolicPow I n)

/-- For `n ≠ 0`, `I.minimalSymbolicPow n ≠ ⊤` if and only if `I ≠ ⊤`. -/
theorem minimalSymbolicPow_ne_top_iff {I : Ideal R} {n : ℕ} (hn : n ≠ 0) :
    I.minimalSymbolicPow n ≠ ⊤ ↔ I ≠ ⊤ := by
  refine ⟨by rintro h rfl; exact h (minimalSymbolicPow_top n), fun hI htop ↦ ?_⟩
  obtain ⟨p⟩ := nonempty_minimalPrimes hI
  have hp_top : p.val.symbolicPow n = ⊤ :=
    top_unique (htop ▸ iInf_le (fun q : I.minimalPrimes ↦ q.val.symbolicPow n) p)
  exact symbolicPow_ne_top hn hp_top

/-- Minimal-prime symbolic powers decrease by single steps:
`I.minimalSymbolicPow (n + 1) ≤ I.minimalSymbolicPow n`. -/
theorem minimalSymbolicPow_succ_le (I : Ideal R) (n : ℕ) :
    I.minimalSymbolicPow (n + 1) ≤ I.minimalSymbolicPow n :=
  iInf_mono fun p ↦ symbolicPow_succ_le p.val n

/-- The minimal-prime symbolic power sequence `n ↦ I.minimalSymbolicPow n` is antitone. -/
theorem antitone_minimalSymbolicPow (I : Ideal R) :
    Antitone I.minimalSymbolicPow :=
  antitone_nat_of_succ_le (minimalSymbolicPow_succ_le I)

/-- Submultiplicativity of minimal-prime symbolic powers:
`I.minimalSymbolicPow m * I.minimalSymbolicPow n ≤ I.minimalSymbolicPow (m + n)`. -/
theorem minimalSymbolicPow_mul_le (I : Ideal R) (m n : ℕ) :
    I.minimalSymbolicPow m * I.minimalSymbolicPow n ≤ I.minimalSymbolicPow (m + n) :=
  le_iInf fun p ↦ (mul_mono (iInf_le _ p) (iInf_le _ p)).trans (symbolicPow_mul_le p.val m n)

/-- For any ideal `I`, the minimal-prime symbolic power family `I.minimalSymbolicPow` forms a
multiplicative ideal filtration (`Ideal.IsMulFiltration`). -/
instance instIsMulFiltrationMinimalSymbolicPow (I : Ideal R) :
    IsMulFiltration I.minimalSymbolicPow where
  zero_eq_top := minimalSymbolicPow_zero I
  antitone := antitone_minimalSymbolicPow I
  mul_le := minimalSymbolicPow_mul_le I

/-! ### Localization characterization at `P` -/

/-- **Localization-contraction characterization of symbolic powers.** In any localization `S` of `R`
at a prime ideal `P` (`[IsLocalization.AtPrime S P]`), contracting `(P.map (algebraMap R S)) ^ n`
along `algebraMap R S` recovers `P.symbolicPow n`. -/
theorem comap_algebraMap_map_pow_eq_symbolicPow (P : Ideal R) [P.IsPrime] (S : Type*)
    [CommSemiring S] [Algebra R S] [IsLocalization.AtPrime S P] (n : ℕ) :
    ((P.map (algebraMap R S)) ^ n).comap (algebraMap R S) = P.symbolicPow n := by
  ext r
  rw [mem_comap, ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S,
    mem_symbolicPow_iff]
  rfl

/-- Extending `P.symbolicPow n` along `algebraMap R S` into any localization `S` at `P` recovers
`(P.map (algebraMap R S)) ^ n`. -/
theorem map_algebraMap_symbolicPow (P : Ideal R) [P.IsPrime] (S : Type*) [CommSemiring S]
    [Algebra R S] [IsLocalization.AtPrime S P] (n : ℕ) :
    (P.symbolicPow n).map (algebraMap R S) = (P.map (algebraMap R S)) ^ n := by
  rw [← comap_algebraMap_map_pow_eq_symbolicPow P S n]
  exact IsLocalization.map_under P.primeCompl S ((P.map (algebraMap R S)) ^ n)

/-- In any local-ring localization `S` of `R` at `P` (such as `Localization.AtPrime P`),
`P.symbolicPow n` is the preimage under `algebraMap R S` of `IsLocalRing.maximalIdeal S ^ n`. -/
theorem comap_algebraMap_maximalIdeal_pow_eq_symbolicPow (P : Ideal R) [P.IsPrime] (S : Type*)
    [CommSemiring S] [Algebra R S] [IsLocalization.AtPrime S P] [IsLocalRing S] (n : ℕ) :
    (IsLocalRing.maximalIdeal S ^ n).comap (algebraMap R S) = P.symbolicPow n := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P S,
    comap_algebraMap_map_pow_eq_symbolicPow P S n]

/-- In any local-ring localization `S` of `R` at `P`, extending `P.symbolicPow n` along
`algebraMap R S` yields `IsLocalRing.maximalIdeal S ^ n`. -/
theorem map_algebraMap_symbolicPow_eq_maximalIdeal_pow (P : Ideal R) [P.IsPrime] (S : Type*)
    [CommSemiring S] [Algebra R S] [IsLocalization.AtPrime S P] [IsLocalRing S] (n : ℕ) :
    (P.symbolicPow n).map (algebraMap R S) = IsLocalRing.maximalIdeal S ^ n := by
  rw [map_algebraMap_symbolicPow P S n, IsLocalization.AtPrime.map_eq_maximalIdeal P S]

end SymbolicPowCore

end Ideal

/-! ### Zariski–Nagata differential containment -/

namespace Derivation

section CommSemiring

variable {A R : Type*} [CommSemiring A] [CommSemiring R] [Algebra A R]

/-- Every `A`-derivation `D : Derivation A R R` maps `I ^ (n + 1)` into `I ^ n`. -/
theorem apply_mem_pow_of_mem_pow_succ (D : Derivation A R R) {I : Ideal R} {n : ℕ} {f : R}
    (hf : f ∈ I ^ (n + 1)) :
    D f ∈ I ^ n := by
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using D.apply_mem_pow_smul_top_of_mem_pow_succ hf

end CommSemiring

section CommRing

variable {A R : Type*} [CommSemiring A] [CommRing R] [Algebra A R]

/-- **Zariski–Nagata differential containment for prime symbolic powers.** Over a commutative
`A`-algebra `R`, every derivation `D : Derivation A R R` maps `P.symbolicPow (n + 1)` into
`P.symbolicPow n`. -/
theorem apply_mem_symbolicPow (D : Derivation A R R) {P : Ideal R} [P.IsPrime] {n : ℕ} {f : R}
    (hf : f ∈ P.symbolicPow (n + 1)) :
    D f ∈ P.symbolicPow n := by
  obtain ⟨s, hs, hsf⟩ := Ideal.mem_symbolicPow_iff.mp hf
  have hDsf : D (s * f) ∈ P.symbolicPow n :=
    Ideal.pow_le_symbolicPow P n (D.apply_mem_pow_of_mem_pow_succ hsf)
  have hfDs : f * D s ∈ P.symbolicPow n :=
    (P.symbolicPow n).mul_mem_right (D s) (Ideal.symbolicPow_succ_le P n hf)
  have hsDf : s * D f ∈ P.symbolicPow n := by
    have hleib : s * D f = D (s * f) - f * D s := by
      have h := D.leibniz s f
      simp only [smul_eq_mul] at h
      rw [h, add_sub_cancel_right]
    exact hleib ▸ (P.symbolicPow n).sub_mem hDsf hfDs
  exact (Ideal.mul_mem_symbolicPow_iff_right hs).mp hsDf

/-- Applying `k` iterates of a derivation `D : Derivation A R R` carries `P.symbolicPow (n + k)`
into `P.symbolicPow n`. -/
theorem iterate_apply_mem_symbolicPow (D : Derivation A R R) {P : Ideal R} [P.IsPrime] {n k : ℕ}
    {f : R} (hf : f ∈ P.symbolicPow (n + k)) :
    D^[k] f ∈ P.symbolicPow n := by
  induction k generalizing n with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine D.apply_mem_symbolicPow (ih ?_)
    rwa [Nat.add_right_comm]

/-- If `f ∈ P.symbolicPow (k + 1)`, then the `k`-th iterate `D^[k] f` of any derivation
`D : Derivation A R R` still belongs to `P`. -/
theorem iterate_apply_mem_of_mem_symbolicPow_succ (D : Derivation A R R) {P : Ideal R}
    [P.IsPrime] {k : ℕ} {f : R} (hf : f ∈ P.symbolicPow (k + 1)) :
    D^[k] f ∈ P := by
  rw [← Ideal.symbolicPow_one P]
  exact D.iterate_apply_mem_symbolicPow (by rwa [Nat.add_comm 1 k])

/-- **Zariski–Nagata differential containment for minimal-prime symbolic powers.** Every derivation
`D : Derivation A R R` maps `I.minimalSymbolicPow (n + 1)` into `I.minimalSymbolicPow n`. -/
theorem apply_mem_minimalSymbolicPow (D : Derivation A R R) {I : Ideal R} {n : ℕ} {f : R}
    (hf : f ∈ I.minimalSymbolicPow (n + 1)) :
    D f ∈ I.minimalSymbolicPow n :=
  Ideal.mem_minimalSymbolicPow_iff.mpr fun p ↦
    D.apply_mem_symbolicPow (Ideal.mem_minimalSymbolicPow_iff.mp hf p)

/-- Applying `k` iterates of a derivation `D : Derivation A R R` carries
`I.minimalSymbolicPow (n + k)` into `I.minimalSymbolicPow n`. -/
theorem iterate_apply_mem_minimalSymbolicPow (D : Derivation A R R) {I : Ideal R} {n k : ℕ}
    {f : R} (hf : f ∈ I.minimalSymbolicPow (n + k)) :
    D^[k] f ∈ I.minimalSymbolicPow n :=
  Ideal.mem_minimalSymbolicPow_iff.mpr fun p ↦
    D.iterate_apply_mem_symbolicPow (Ideal.mem_minimalSymbolicPow_iff.mp hf p)

/-- If `f ∈ I.minimalSymbolicPow (k + 1)`, then `D^[k] f ∈ I.radical` for every derivation
`D : Derivation A R R`. -/
theorem iterate_apply_mem_radical_of_mem_minimalSymbolicPow_succ (D : Derivation A R R)
    {I : Ideal R} {k : ℕ} {f : R} (hf : f ∈ I.minimalSymbolicPow (k + 1)) :
    D^[k] f ∈ I.radical := by
  rw [← Ideal.minimalSymbolicPow_one_eq_radical I]
  exact D.iterate_apply_mem_minimalSymbolicPow (by rwa [Nat.add_comm 1 k])

end CommRing

end Derivation

/-! ### Concrete strict containment `P ^ 2 < P.symbolicPow 2` on the quadratic cone -/

namespace Ideal

section QuadraticCone

/-- Defining principal relation ideal `(X₀ X₁ - X₂²)` of the affine quadratic cone in
`ℤ[X₀, X₁, X₂]`. -/
noncomputable def quadConeRel : Ideal (MvPolynomial (Fin 3) ℤ) :=
  span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2}

/-- Definitional expansion of `Ideal.quadConeRel`. -/
theorem quadConeRel_def :
    quadConeRel = span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2} :=
  rfl

/-- Coordinate ring `ℤ[X₀, X₁, X₂] ⧸ (X₀ X₁ - X₂²)` of the affine quadratic cone over `ℤ`. -/
abbrev QuadCone : Type := MvPolynomial (Fin 3) ℤ ⧸ quadConeRel

/-- Ruling ideal `(x₀, x₂)` generated by the classes of `X₀` and `X₂` in `QuadCone`. -/
noncomputable def quadConePrime : Ideal QuadCone :=
  span {Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0),
    Ideal.Quotient.mk quadConeRel (MvPolynomial.X 2)}

/-- Definitional expansion of `Ideal.quadConePrime`. -/
theorem quadConePrime_def :
    quadConePrime =
      span {Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0),
        Ideal.Quotient.mk quadConeRel (MvPolynomial.X 2)} :=
  rfl

private noncomputable def quadConeToPoly : QuadCone →+* Polynomial ℤ :=
  Ideal.Quotient.lift quadConeRel
    (MvPolynomial.aeval (fun i : Fin 3 ↦ if i = 1 then Polynomial.X else 0)).toRingHom
    (by
      intro f hf
      rw [quadConeRel_def, mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      simp)

private lemma ker_quadConeToPoly : RingHom.ker quadConeToPoly = quadConePrime := by
  refine le_antisymm ?_ ?_
  · intro q hq
    let σ : Polynomial ℤ →+* QuadCone ⧸ quadConePrime :=
      (Ideal.Quotient.mk quadConePrime).comp
        (Polynomial.eval₂RingHom (Int.castRingHom QuadCone)
          (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 1)))
    have hmv : (σ.comp quadConeToPoly).comp (Ideal.Quotient.mk quadConeRel) =
        (Ideal.Quotient.mk quadConePrime).comp (Ideal.Quotient.mk quadConeRel) := by
      refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i ↦ ?_
      fin_cases i
      · change σ (quadConeToPoly (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0))) =
          Ideal.Quotient.mk quadConePrime (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0))
        have h0 : quadConeToPoly (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0)) = 0 := by
          simp [quadConeToPoly]
        rw [h0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, quadConePrime_def]
        exact subset_span (Set.mem_insert _ _)
      · simp [σ, quadConeToPoly]
      · change σ (quadConeToPoly (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 2))) =
          Ideal.Quotient.mk quadConePrime (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 2))
        have h2 : quadConeToPoly (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 2)) = 0 := by
          simp [quadConeToPoly]
        rw [h2, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, quadConePrime_def]
        exact subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hcomp : σ (quadConeToPoly (Ideal.Quotient.mk quadConeRel p)) =
        Ideal.Quotient.mk quadConePrime (Ideal.Quotient.mk quadConeRel p) :=
      RingHom.congr_fun hmv p
    rw [RingHom.mem_ker.mp hq, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hcomp
    exact hcomp
  · rw [quadConePrime_def, span_le]
    rintro _ (rfl | rfl) <;> simp [SetLike.mem_coe, RingHom.mem_ker, quadConeToPoly]

/-- The ruling ideal `quadConePrime = (x₀, x₂)` on `QuadCone` is prime, as the kernel of the
coordinate projection `QuadCone →+* ℤ[X]` sending `x₀, x₂ ↦ 0` and `x₁ ↦ X`. -/
scoped instance instIsPrimeQuadConePrime : quadConePrime.IsPrime := by
  rw [← ker_quadConeToPoly]
  exact RingHom.ker_isPrime quadConeToPoly

/-- The quadratic cone coordinate ring `QuadCone` is nontrivial. -/
scoped instance instNontrivialQuadCone : Nontrivial QuadCone :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    instIsPrimeQuadConePrime.ne_top <| top_unique fun q _ ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm ▸
        quadConePrime.zero_mem

/-- The coordinate class `x₁` does not belong to the ruling prime `quadConePrime = (x₀, x₂)`. -/
theorem mk_X_one_notMem_quadConePrime :
    Ideal.Quotient.mk quadConeRel (MvPolynomial.X 1) ∉ quadConePrime := by
  rw [← ker_quadConeToPoly, RingHom.mem_ker]
  have hx : quadConeToPoly (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 1)) = Polynomial.X := by
    simp [quadConeToPoly]
  rw [hx]
  exact Polynomial.X_ne_zero

/-- The generator `x₀` belongs to the second symbolic power `quadConePrime.symbolicPow 2` because
`x₁ ∉ quadConePrime` and `x₁ * x₀ = x₂ ^ 2 ∈ quadConePrime ^ 2`. -/
theorem mk_X_zero_mem_quadConePrime_symbolicPow_two :
    Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0) ∈ quadConePrime.symbolicPow 2 := by
  refine mem_symbolicPow_iff.mpr
    ⟨Ideal.Quotient.mk quadConeRel (MvPolynomial.X 1), mk_X_one_notMem_quadConePrime, ?_⟩
  have hrel : Ideal.Quotient.mk quadConeRel (MvPolynomial.X 1) *
      Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0) =
      (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 2)) ^ 2 := by
    rw [← map_mul, ← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 ∈ quadConeRel :=
      subset_span (Set.mem_singleton _)
    have heq :
        (MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) =
          MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 := by ring
    exact heq ▸ hmem
  rw [hrel]
  refine pow_mem_pow ?_ 2
  rw [quadConePrime_def]
  exact subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private noncomputable def quadConeToDual : QuadCone →+* TrivSqZeroExt ℤ ℤ :=
  Ideal.Quotient.lift quadConeRel
    (MvPolynomial.aeval
      (fun i : Fin 3 ↦ if i = 0 then TrivSqZeroExt.inr (1 : ℤ) else 0)).toRingHom
    (by
      intro f hf
      rw [quadConeRel_def, mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      simp)

/-- The generator `x₀` does not belong to the ordinary square `quadConePrime ^ 2`, detected by
evaluating `(x₀, x₁, x₂) ↦ (ε, 0, 0)` in the dual numbers `TrivSqZeroExt ℤ ℤ`. -/
theorem mk_X_zero_notMem_quadConePrime_sq :
    Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0) ∉ quadConePrime ^ 2 := by
  intro hmem
  have hle : quadConePrime.map quadConeToDual ≤ TrivSqZeroExt.kerIdeal ℤ ℤ := by
    rw [quadConePrime_def, map_span, span_le]
    rintro _ ⟨_, (rfl | rfl), rfl⟩
    · rw [SetLike.mem_coe, TrivSqZeroExt.mem_kerIdeal_iff_inr]
      simp [quadConeToDual]
    · simp [SetLike.mem_coe, quadConeToDual]
  have hsq : (quadConePrime ^ 2).map quadConeToDual ≤ ⊥ := by
    rw [Ideal.map_pow, ← TrivSqZeroExt.kerIdeal_sq ℤ ℤ]
    exact pow_right_mono hle 2
  have hzero : quadConeToDual (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0)) = 0 :=
    mem_bot.mp (hsq (mem_map_of_mem quadConeToDual hmem))
  have hsnd : (quadConeToDual (Ideal.Quotient.mk quadConeRel (MvPolynomial.X 0))).snd = 0 := by
    rw [hzero, TrivSqZeroExt.snd_zero]
  simp [quadConeToDual] at hsnd

/-- **Strict containment `P ^ 2 < P.symbolicPow 2` on the affine quadratic cone.** On
`QuadCone = ℤ[X₀, X₁, X₂] ⧸ (X₀ X₁ - X₂²)`, the ruling prime `quadConePrime = (x₀, x₂)` satisfies
`quadConePrime ^ 2 < quadConePrime.symbolicPow 2`. -/
theorem quadConePrime_sq_lt_symbolicPow_two :
    quadConePrime ^ 2 < quadConePrime.symbolicPow 2 :=
  lt_of_le_not_ge (pow_le_symbolicPow quadConePrime 2) fun hle ↦
    mk_X_zero_notMem_quadConePrime_sq (hle mk_X_zero_mem_quadConePrime_symbolicPow_two)

/-- On `QuadCone`, the ordinary square `quadConePrime ^ 2` of the ruling prime `quadConePrime` is
not primary, contrasting with `(quadConePrime.symbolicPow 2).IsPrimary`. -/
theorem not_isPrimary_quadConePrime_sq :
    ¬ (quadConePrime ^ 2).IsPrimary :=
  fun hprim ↦ quadConePrime_sq_lt_symbolicPow_two.ne'
    (symbolicPow_eq_pow_of_isPrimary hprim)

end QuadraticCone

end Ideal

end
