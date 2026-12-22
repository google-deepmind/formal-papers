module

public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.Divisors
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField

/-!
# Replicable Functions, Norton's Grunsky Coefficients, and Norton's Conjecture

This module develops the formal algebraic theory of replicable Laurent series over commutative
$\mathbb{Q}$-algebras and states Norton's conjecture connecting integral replicable $q$-series to
genus-zero principal moduli of modular subgroups commensurable with $\mathrm{PSL}_2(\mathbb{Z})$.

Given a coefficient sequence $c : \mathbb{N} \to R$ over a commutative $\mathbb{Q}$-algebra $R$,
the associated simple-pole Laurent series $\mathfrak{f}_c(q) = q^{-1} + \sum_{k=0}^\infty c_k q^k$
and its universal Faber polynomials $\Phi_{c,n}$ determine the normalized symmetric Grunsky
coefficients $h_{m,n}(c) := n^{-1} b_{c,n,m}$ ($m, n \ge 1$). A normalized series ($c_0 = 0$) is
*replicable* in the sense of Conway and Norton if $h_{m,n}(c)$ depends only on $\gcd(m, n)$ and
$\mathrm{lcm}(m, n)$, equivalently $h_{m,n}(c) = h_{\mathrm{lcm}(m,n), \gcd(m,n)}(c)$, and
equivalently $h_{m,n}(c) = \sum_{d \mid \gcd(m,n)} d^{-1} h_{mn/d^2}^{(d)}$ where the $k$-th
replicate coefficients $h_i^{(k)}$ are recovered by Möbius inversion.

## Main declarations

- `ModularForm.nortonGrunsky`, `ModularForm.nortonGrunsky_symm`,
  `ModularForm.nortonGrunsky_one_right`, `ModularForm.nortonGrunsky_one_left`,
  `ModularForm.nortonGrunsky_rec`: symmetric Grunsky coefficients $h_{m,n}$ and Norton's
  recursive formula.
- `ModularForm.IsReplicable`, `ModularForm.isReplicable_iff_lcm_gcd`,
  `ModularForm.replicateCoeff`, `ModularForm.replicateCoeff_prime`,
  `ModularForm.nortonGrunsky_eq_sum_replicateCoeff`,
  `ModularForm.isReplicable_of_exists_replicate_sum`, `ModularForm.IsCompletelyReplicable`:
  replicable and completely replicable series and Möbius inversion for replicate coefficients.
- `ModularForm.IsModularFiction`, `ModularForm.IsIntegralUnitModularFiction`,
  `ModularForm.nortonGrunsky_of_isModularFiction`, `ModularForm.isReplicable_of_isModularFiction`,
  `ModularForm.replicateCoeff_of_isModularFiction`,
  `ModularForm.isCompletelyReplicable_of_isModularFiction`,
  `ModularForm.isModularFiction_finite_replicates_iff`: modular fictions $q^{-1} + a q$ and
  characterization of those with finitely many replicates ($a \in \{0, -1, 1\}$).
- `ModularForm.jNormalized`, `ModularForm.jNormalizedCoeff`,
  `ModularForm.IsGenusZeroPrincipalModulus`,
  `ModularForm.isGenusZeroPrincipalModulus_jNormalized`,
  `ModularForm.not_isGenusZeroPrincipalModulus_of_isModularFiction`: normalized modular
  $j$-invariant $j - 744$ and genus-zero principal moduli for
  $\Gamma_0(N) \le \Gamma \le N(\Gamma_0(N))$.
- `ModularForm.NortonReplicabilityConjecture`, `ModularForm.NortonFiniteOrderConjecture`,
  `ModularForm.not_isReplicable_single_four`: Norton's conjecture on integral replicable functions
  and a non-replicable sharpness witness.

## References

* John McKay, Yang-Hui He, *Kashiwa Lectures on "New Approaches to the Monster"*,
  arXiv:2106.01162 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix.ProjectiveSpecialLinearGroup OnePoint Polynomial Subgroup Topology
  UpperHalfPlane
open scoped ArithmeticFunction.Moebius ContDiff LaurentSeries Manifold MatrixGroups PowerSeries

namespace ModularForm

/-! ### Symmetric Grunsky Coefficients and Norton's Recursion -/

section Grunsky

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The symmetric Norton–Grunsky coefficient $h_{m,n}(c) := n^{-1} b_{c,n,m}$ of the formal
Laurent series $\mathfrak{f}_c(q) = q^{-1} + \sum_{k=0}^\infty c_k q^k$, so that
$\Phi_{c,n}(\mathfrak{f}_c(q)) = q^{-n} + n \sum_{m=1}^\infty h_{m,n}(c)\,q^m$. -/
noncomputable def nortonGrunsky (c : ℕ → R) (m n : ℕ) : R :=
  algebraMap ℚ R (n : ℚ)⁻¹ * Polynomial.grunskyCoeff c n m

/-- Explicit defining formula for `ModularForm.nortonGrunsky`. -/
theorem nortonGrunsky_def (c : ℕ → R) (m n : ℕ) :
    nortonGrunsky c m n = algebraMap ℚ R (n : ℚ)⁻¹ * Polynomial.grunskyCoeff c n m := by
  rw [nortonGrunsky]

/-- Clearing the factor `n` recovers the raw Grunsky coefficient `Polynomial.grunskyCoeff`. -/
@[simp, grind =]
theorem natCast_mul_nortonGrunsky (c : ℕ → R) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (n : R) * nortonGrunsky c m n = Polynomial.grunskyCoeff c n m := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [nortonGrunsky_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ hnQ, map_one, one_mul]

/-- Symmetry of the normalized Grunsky coefficients: $h_{m,n}(c) = h_{n,m}(c)$ for $m, n \ge 1$. -/
theorem nortonGrunsky_symm (c : ℕ → R) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nortonGrunsky c m n = nortonGrunsky c n m := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomm := Polynomial.mul_grunskyCoeff_comm c hn hm
  have hmul := congrArg (algebraMap ℚ R ((m : ℚ)⁻¹ * (n : ℚ)⁻¹) * ·) hcomm
  simp only [← mul_assoc] at hmul
  have hL : algebraMap ℚ R ((m : ℚ)⁻¹ * (n : ℚ)⁻¹) * (m : R) = algebraMap ℚ R (n : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1; field_simp [hmQ, hnQ]
  have hR : algebraMap ℚ R ((m : ℚ)⁻¹ * (n : ℚ)⁻¹) * (n : R) = algebraMap ℚ R (m : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1; field_simp [hmQ, hnQ]
  rw [hL, hR] at hmul
  exact hmul

/-- At $n = 1$, $h_{m,1}(c) = c_m$ for every $m \ge 1$. -/
@[simp, grind =]
theorem nortonGrunsky_one_right (c : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    nortonGrunsky c m 1 = c m := by
  rw [nortonGrunsky_def, Nat.cast_one, inv_one, map_one, one_mul, Polynomial.grunskyCoeff_def,
    Polynomial.faberPoly_one, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    HahnSeries.coeff_sub, LaurentSeries.coeff_simplePoleLaurent_natCast, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by omega : (m : ℤ) ≠ 0), sub_zero]

/-- At $m = 1$, $h_{1,n}(c) = c_n$ for every $n \ge 1$. -/
@[simp, grind =]
theorem nortonGrunsky_one_left (c : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    nortonGrunsky c 1 n = c n := by
  rw [nortonGrunsky_symm c le_rfl hn, nortonGrunsky_one_right c hn]

/-- Functoriality of `Polynomial.grunskyCoeff` under ring homomorphisms. -/
private theorem map_grunskyCoeff {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : ℕ → A) (m n : ℕ) :
    φ (Polynomial.grunskyCoeff c m n) = Polynomial.grunskyCoeff (φ ∘ c) m n := by
  rw [Polynomial.grunskyCoeff_def, Polynomial.grunskyCoeff_def]
  have hmap : HahnSeries.mapRingHom φ (LaurentSeries.simplePoleLaurent c) =
      LaurentSeries.simplePoleLaurent (φ ∘ c) := by
    ext k
    simp only [HahnSeries.coeff_mapRingHom]
    rcases lt_trichotomy k (-1) with hlt | rfl | hgt
    · simp [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt]
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
      simp
  have hC : (HahnSeries.mapRingHom φ).comp (HahnSeries.C : A →+* A⸨X⸩) =
      (HahnSeries.C : B →+* B⸨X⸩).comp φ := by
    ext a (k : ℤ)
    simp only [RingHom.comp_apply, HahnSeries.coeff_mapRingHom, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    split_ifs
    · rfl
    · exact map_zero φ
  have hev : HahnSeries.mapRingHom φ
        ((Polynomial.faberPoly c m).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)) =
      (Polynomial.faberPoly (φ ∘ c) m).eval₂ HahnSeries.C
        (LaurentSeries.simplePoleLaurent (φ ∘ c)) := by
    rw [Polynomial.hom_eval₂, hmap, hC, ← Polynomial.eval₂_map, Polynomial.map_faberPoly]
  simpa [HahnSeries.coeff_mapRingHom] using congrArg (fun s : B⸨X⸩ ↦ s.coeff (n : ℤ)) hev

/-- Functoriality of `ModularForm.nortonGrunsky` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_nortonGrunsky {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (c : ℕ → R) (m n : ℕ) :
    φ (nortonGrunsky c m n) = nortonGrunsky (φ ∘ c) m n := by
  rw [nortonGrunsky_def, nortonGrunsky_def, map_mul, AlgHom.commutes]
  exact congrArg (algebraMap ℚ S (n : ℚ)⁻¹ * ·) (map_grunskyCoeff φ.toRingHom c n m)

section GrunskyRecursion

private noncomputable def grunskyPsi {A : Type*} [CommRing A] (c : ℕ → A) :
    PowerSeries A⸨X⸩ :=
  PowerSeries.mk fun s ↦ match s with
    | 0 => 1
    | a + 1 => -(PowerSeries.mk (fun r ↦ match r with | 0 => 0 | b + 1 => c (a + b + 1)) : A⸨X⸩)

private noncomputable def grunskyDerivRhs {A : Type*} [CommRing A] (c : ℕ → A) :
    PowerSeries A⸨X⸩ :=
  PowerSeries.mk fun s ↦ match s with
    | 0 => 0
    | a + 1 => (PowerSeries.mk (fun r ↦ match r with
        | 0 => 0
        | b + 1 => ((a + 1 : ℕ) : A) * c (a + b + 1)) : A⸨X⸩)

private lemma coeff_grunskyPsi_succ {A : Type*} [CommRing A] (c : ℕ → A) (a : ℕ) (n : ℤ) :
    (PowerSeries.coeff (a + 1) (grunskyPsi c)).coeff n =
      if 1 ≤ n then -c (a + n.toNat) else 0 := by
  rw [grunskyPsi, PowerSeries.coeff_mk, HahnSeries.coeff_neg, PowerSeries.coeff_coe]
  rcases lt_or_ge n 1 with hlt | hge
  · rw [ite_eq_right (by omega : ¬ (1 ≤ n))]
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hneg | rfl
    · rw [ite_eq_left hneg, neg_zero]
    · simp
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = ((b + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [ite_eq_right (by omega : ¬ (((b + 1 : ℕ) : ℤ) < 0)), ite_eq_left hge,
      Int.natAbs_natCast, Int.toNat_natCast, PowerSeries.coeff_mk]
    dsimp only; rw [show a + b + 1 = a + (b + 1) by omega]

private lemma coeff_grunskyDerivRhs_succ {A : Type*} [CommRing A] (c : ℕ → A) (a : ℕ) (n : ℤ) :
    (PowerSeries.coeff (a + 1) (grunskyDerivRhs c)).coeff n =
      if 1 ≤ n then ((a + 1 : ℕ) : A) * c (a + n.toNat) else 0 := by
  rw [grunskyDerivRhs, PowerSeries.coeff_mk, PowerSeries.coeff_coe]
  rcases lt_or_ge n 1 with hlt | hge
  · rw [ite_eq_right (by omega : ¬ (1 ≤ n))]
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hneg | rfl
    · rw [ite_eq_left hneg]
    · simp
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = ((b + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [ite_eq_right (by omega : ¬ (((b + 1 : ℕ) : ℤ) < 0)), ite_eq_left hge,
      Int.natAbs_natCast, Int.toNat_natCast, PowerSeries.coeff_mk]
    dsimp only; rw [show a + b + 1 = a + (b + 1) by omega]

private noncomputable def shiftTwoHahn {A : Type*} [CommRing A] (f : ℕ → A⸨X⸩) :
    PowerSeries A⸨X⸩ :=
  PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | k + 2 => f k

private lemma coeff_add_two_shiftTwoHahn {A : Type*} [CommRing A] (f : ℕ → A⸨X⸩) (k : ℕ) :
    PowerSeries.coeff (k + 2) (shiftTwoHahn f) = f k := by
  rw [shiftTwoHahn, PowerSeries.coeff_mk]

private lemma one_sub_qInv_X_mul_grunskyPsi {A : Type*} [CommRing A] (c : ℕ → A) :
    (1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : A)) * PowerSeries.X) * grunskyPsi c =
      1 + PowerSeries.C (HahnSeries.C (c 0) - LaurentSeries.simplePoleLaurent c) * PowerSeries.X +
        shiftTwoHahn (fun k ↦ HahnSeries.C (c (k + 1))) := by
  refine PowerSeries.ext fun m ↦ ?_; ext n
  rcases m with _ | _ | k
  · simp [grunskyPsi, shiftTwoHahn]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
      coeff_grunskyPsi_succ, show PowerSeries.coeff 0 (grunskyPsi c) = 1 by simp [grunskyPsi],
      show PowerSeries.coeff 1 (1 + PowerSeries.C (HahnSeries.C (c 0) -
          LaurentSeries.simplePoleLaurent c) * PowerSeries.X +
        shiftTwoHahn (fun k ↦ HahnSeries.C (c (k + 1)))) =
        HahnSeries.C (c 0) - LaurentSeries.simplePoleLaurent c by simp [shiftTwoHahn],
      HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.C_apply, HahnSeries.coeff_single]
    rcases lt_trichotomy n (-1) with hlt | rfl | hgt
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one c hlt]
    · simp
    · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ n by omega) with rfl | hpos
      · simp
      · obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = ((b + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          LaurentSeries.coeff_simplePoleLaurent_natCast]
        simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
      coeff_grunskyPsi_succ, coeff_grunskyPsi_succ]
    have hrhs : (PowerSeries.coeff (k + 2)
        ((1 : PowerSeries A⸨X⸩) +
          PowerSeries.C (HahnSeries.C (c 0) - LaurentSeries.simplePoleLaurent c) * PowerSeries.X +
          shiftTwoHahn (fun j ↦ HahnSeries.C (c (j + 1))))).coeff n =
        if n = 0 then c (k + 1) else 0 := by
      simp only [map_add, PowerSeries.coeff_one, show k + 2 ≠ 0 by omega, ↓reduceIte,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, show k + 2 ≠ 1 by omega, mul_zero,
        zero_add, coeff_add_two_shiftTwoHahn, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs <;> rfl
    rw [show k + 1 + 1 = k + 2 from rfl, hrhs]
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hlt.ne]; ring
    · simp
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right hgt.ne']
      have hto : (n - -1).toNat = n.toNat + 1 := by omega
      rw [hto, show k + 1 + n.toNat = k + (n.toNat + 1) by omega, sub_self]

private lemma one_sub_qInv_X_mul_grunskyDerivRhs {A : Type*} [CommRing A] (c : ℕ → A) :
    (1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : A)) * PowerSeries.X) * grunskyDerivRhs c =
      (1 - shiftTwoHahn (fun k ↦ HahnSeries.C (((k + 1 : ℕ) : A) * c (k + 1)))) - grunskyPsi c := by
  refine PowerSeries.ext fun m ↦ ?_; ext n
  rcases m with _ | _ | k
  · simp [grunskyDerivRhs, grunskyPsi, shiftTwoHahn]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
      coeff_grunskyDerivRhs_succ, show PowerSeries.coeff 0 (grunskyDerivRhs c) = 0 by
        simp [grunskyDerivRhs], HahnSeries.coeff_zero, sub_zero, map_sub, map_sub,
      HahnSeries.coeff_sub, HahnSeries.coeff_sub, PowerSeries.coeff_one,
      ite_eq_right (by omega : (1 : ℕ) ≠ 0), shiftTwoHahn, PowerSeries.coeff_mk,
      HahnSeries.coeff_zero, sub_zero, coeff_grunskyPsi_succ]
    split_ifs <;> simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
      coeff_grunskyDerivRhs_succ, coeff_grunskyDerivRhs_succ, show k + 1 + 1 = k + 2 from rfl,
      map_sub, map_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sub]
    simp only [PowerSeries.coeff_one, show k + 2 ≠ 0 by omega, ↓reduceIte,
      coeff_add_two_shiftTwoHahn, HahnSeries.coeff_zero, zero_sub, coeff_grunskyPsi_succ,
      HahnSeries.C_apply, HahnSeries.coeff_single]
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hlt.ne,
        ite_eq_right (by omega)]; ring
    · simp
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right hgt.ne',
        ite_eq_left (by omega)]
      have hto : (n - -1).toNat = n.toNat + 1 := by omega
      rw [hto, show k + (n.toNat + 1) = k + 1 + n.toNat by omega]
      push_cast; ring

/-- Raw Grunsky recursion over any commutative ring $A$:
$b_{c, s, r} = s c_{r+s-1} + \sum_{m=1}^{r-1} \sum_{n=1}^{s-1} c_{m+n-1} b_{c, s-n, r-m}$. -/
theorem grunskyCoeff_rec {A : Type*} [CommRing A] (c : ℕ → A)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Polynomial.grunskyCoeff c s r = (s : A) * c (r + s - 1) +
      ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
        c (m + n - 1) * Polynomial.grunskyCoeff c (s - n) (r - m) := by
  let U : PowerSeries A⸨X⸩ :=
    1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : A)) * PowerSeries.X
  let G : PowerSeries A⸨X⸩ := PowerSeries.mk fun k ↦
    (Polynomial.faberPoly c k).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)
  let P : PowerSeries A⸨X⸩ := PowerSeries.mk fun k ↦ HahnSeries.single (-(k : ℤ)) (1 : A)
  let B : PowerSeries A⸨X⸩ := G - P
  have hPU : P * U = 1 := PowerSeries.ext fun k ↦ by
    rcases k with _ | k
    · simp [P, U]
    · rw [show U = 1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : A)) * PowerSeries.X
          from rfl, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k), mul_comm P, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, HahnSeries.single_mul_single, one_mul,
        show (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, sub_self]
  have hGUψ : G * (U * grunskyPsi c) =
      1 - shiftTwoHahn (fun k ↦ HahnSeries.C (((k + 1 : ℕ) : A) * c (k + 1))) := by
    rw [one_sub_qInv_X_mul_grunskyPsi]
    let φ : A[X] →+* A⸨X⸩ :=
      Polynomial.eval₂RingHom HahnSeries.C (LaurentSeries.simplePoleLaurent c)
    have hgen := congrArg (PowerSeries.map φ) (Polynomial.faberPoly_generating_series c)
    rw [RingHom.map_mul] at hgen
    have hG : PowerSeries.map φ (PowerSeries.mk (Polynomial.faberPoly c)) = G := by
      ext k; simp [G, φ]
    rw [hG] at hgen
    refine Eq.trans (congrArg (G * ·) ?_) (hgen.trans ?_)
    · refine PowerSeries.ext fun k ↦ ?_
      rw [PowerSeries.coeff_map]
      rcases k with _ | _ | j
      · simp [shiftTwoHahn, φ]
      · simp [shiftTwoHahn, φ]
      · change PowerSeries.coeff (j + 2) _ = φ (PowerSeries.coeff (j + 2) _)
        simp only [map_add, PowerSeries.coeff_one, show j + 2 ≠ 0 by omega, ↓reduceIte,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, show j + 2 ≠ 1 by omega, mul_zero,
          zero_add, coeff_add_two_shiftTwoHahn, PowerSeries.coeff_mk]
        simp [φ]
    · refine PowerSeries.ext fun k ↦ ?_
      rw [PowerSeries.coeff_map]
      rcases k with _ | _ | j
      · simp [shiftTwoHahn, φ]
      · simp [shiftTwoHahn, φ]
      · change φ (PowerSeries.coeff (j + 2) _) = PowerSeries.coeff (j + 2) _
        simp only [map_sub, PowerSeries.coeff_one, show j + 2 ≠ 0 by omega, ↓reduceIte,
          PowerSeries.coeff_mk, coeff_add_two_shiftTwoHahn, zero_sub, map_neg,
          φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hU_unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U])
  have hBψ : B * grunskyPsi c = grunskyDerivRhs c := by
    refine hU_unit.mul_left_cancel ?_
    rw [one_sub_qInv_X_mul_grunskyDerivRhs, ← hGUψ]
    calc U * (B * grunskyPsi c) = G * (U * grunskyPsi c) - (P * U) * grunskyPsi c := by
          simp only [B]; ring
      _ = G * (U * grunskyPsi c) - grunskyPsi c := by rw [hPU, one_mul]
  have hBcoeff (k : ℕ) (n : ℤ) : (PowerSeries.coeff k B).coeff n =
      if 1 ≤ n then Polynomial.grunskyCoeff c k n.toNat else 0 := by
    simp only [B, P, G, map_sub, PowerSeries.coeff_mk, HahnSeries.coeff_sub,
      HahnSeries.coeff_single]
    rcases lt_or_ge n 1 with hlt | hge
    · rw [Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c k (by omega)]
      simp only [show ¬(1 ≤ n) by omega, ↓reduceIte]
      split_ifs <;> simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ((j + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      have hne : ((j + 1 : ℕ) : ℤ) ≠ -(k : ℤ) := by omega
      rw [ite_eq_right hne, sub_zero, ite_eq_left (by omega), Int.toNat_natCast,
        Polynomial.grunskyCoeff_def]
  have hB0 : PowerSeries.coeff 0 B = 0 := by
    ext n; rw [hBcoeff 0 n, HahnSeries.coeff_zero]; split_ifs with h
    · rw [Polynomial.grunskyCoeff_def, Polynomial.faberPoly_zero, Polynomial.eval₂_one,
        HahnSeries.coeff_one, ite_eq_right (by omega)]
    · rfl
  have hex := congrArg (fun S : PowerSeries A⸨X⸩ ↦ (PowerSeries.coeff s S).coeff (r : ℤ)) hBψ
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hrhs_val : (PowerSeries.coeff (s' + 1) (grunskyDerivRhs c)).coeff ((r' + 1 : ℕ) : ℤ) =
      ((s' + 1 : ℕ) : A) * c (r' + 1 + (s' + 1) - 1) := by
    rw [coeff_grunskyDerivRhs_succ, ite_eq_left (by omega), Int.toNat_natCast]
    congr 2; omega
  rw [hrhs_val, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, show PowerSeries.coeff 0 (grunskyPsi c) = 1 by
      simp [grunskyPsi], mul_one, HahnSeries.coeff_add, hBcoeff (s' + 1) ((r' + 1 : ℕ) : ℤ),
    ite_eq_left (by omega), Int.toNat_natCast] at hex
  have hsum_eq : (∑ k ∈ Finset.range (s' + 1),
      PowerSeries.coeff k B * PowerSeries.coeff (s' + 1 - k) (grunskyPsi c)).coeff
      ((r' + 1 : ℕ) : ℤ) =
      -∑ m ∈ Finset.Icc 1 r', ∑ n ∈ Finset.Icc 1 s',
        c (m + n - 1) * Polynomial.grunskyCoeff c (s' + 1 - n) (r' + 1 - m) := by
    rw [HahnSeries.coeff_sum, Finset.sum_range_succ', hB0, zero_mul, HahnSeries.coeff_zero,
      add_zero]
    have hreidx : ∑ k ∈ Finset.range s',
        (PowerSeries.coeff (k + 1) B *
          PowerSeries.coeff (s' + 1 - (k + 1)) (grunskyPsi c)).coeff ((r' + 1 : ℕ) : ℤ) =
        ∑ n ∈ Finset.Icc 1 s',
          (PowerSeries.coeff (s' + 1 - n) B *
            PowerSeries.coeff n (grunskyPsi c)).coeff ((r' + 1 : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun k _ ↦ s' - k)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hk; omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
        (fun n hn ↦ ⟨s' - n, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega),
          by rw [Finset.mem_Icc] at hn; omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_range] at hk
          congr 4 <;> omega)
    rw [hreidx]
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 s') :
        (PowerSeries.coeff (s' + 1 - n) B *
          PowerSeries.coeff n (grunskyPsi c)).coeff ((r' + 1 : ℕ) : ℤ) =
        -∑ m ∈ Finset.Icc 1 r',
          c (m + n - 1) * Polynomial.grunskyCoeff c (s' + 1 - n) (r' + 1 - m) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by rw [Finset.mem_Icc] at hn; omega⟩
      let gB : PowerSeries A := PowerSeries.mk fun j ↦
        if j = 0 then 0 else Polynomial.grunskyCoeff c (s' + 1 - (n' + 1)) j
      let gΨ : PowerSeries A := PowerSeries.mk fun j ↦
        if j = 0 then 0 else -c (n' + j)
      have hB_eq : PowerSeries.coeff (s' + 1 - (n' + 1)) B = (gB : A⸨X⸩) := by
        ext z; rw [hBcoeff, PowerSeries.coeff_coe]
        rcases lt_or_ge z 1 with hlt | hge
        · rw [ite_eq_right (by omega)]
          split_ifs with hz
          · rfl
          · obtain rfl : z = 0 := by omega
            simp [gB]
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((j + 1 : ℕ) : ℤ) := ⟨(z - 1).toNat, by omega⟩
          rw [ite_eq_left (by omega), ite_eq_right (by omega), Int.toNat_natCast,
            Int.natAbs_natCast]
          simp [gB]
      have hΨ_eq : PowerSeries.coeff (n' + 1) (grunskyPsi c) = (gΨ : A⸨X⸩) := by
        ext z; rw [coeff_grunskyPsi_succ, PowerSeries.coeff_coe]
        rcases lt_or_ge z 1 with hlt | hge
        · rw [ite_eq_right (by omega)]
          split_ifs with hz
          · rfl
          · obtain rfl : z = 0 := by omega
            simp [gΨ]
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((j + 1 : ℕ) : ℤ) := ⟨(z - 1).toNat, by omega⟩
          rw [ite_eq_left (by omega), ite_eq_right (by omega), Int.toNat_natCast,
            Int.natAbs_natCast]
          simp [gΨ]
      rw [hB_eq, hΨ_eq, ← map_mul (HahnSeries.ofPowerSeries ℤ A),
        LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
        show PowerSeries.coeff 0 gΨ = 0 by simp [gΨ], mul_zero, add_zero, Finset.sum_range_succ',
        show PowerSeries.coeff 0 gB = 0 by simp [gB], zero_mul, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ r' - j)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega, by omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
        (fun m hm ↦ ⟨r' - m, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      have h1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have h2 : r' + 1 - (j + 1) ≠ 0 := by omega
      simp only [gB, gΨ, PowerSeries.coeff_mk, h1, h2, ↓reduceIte, mul_neg]
      rw [mul_comm]; congr 2
      · congr 1; omega
      · congr 1; omega
    calc ∑ n ∈ Finset.Icc 1 s',
            (PowerSeries.coeff (s' + 1 - n) B *
              PowerSeries.coeff n (grunskyPsi c)).coeff ((r' + 1 : ℕ) : ℤ)
        = ∑ n ∈ Finset.Icc 1 s', -∑ m ∈ Finset.Icc 1 r',
            c (m + n - 1) * Polynomial.grunskyCoeff c (s' + 1 - n) (r' + 1 - m) :=
          Finset.sum_congr rfl hterm
      _ = -∑ n ∈ Finset.Icc 1 s', ∑ m ∈ Finset.Icc 1 r',
            c (m + n - 1) * Polynomial.grunskyCoeff c (s' + 1 - n) (r' + 1 - m) := by
          rw [Finset.sum_neg_distrib]
      _ = -∑ m ∈ Finset.Icc 1 r', ∑ n ∈ Finset.Icc 1 s',
            c (m + n - 1) * Polynomial.grunskyCoeff c (s' + 1 - n) (r' + 1 - m) := by
          rw [Finset.sum_comm]
  rw [hsum_eq] at hex
  have hgoal : Polynomial.grunskyCoeff c (s' + 1) (r' + 1) =
      ((s' + 1 : ℕ) : A) * c (r' + 1 + (s' + 1) - 1) +
        ∑ m ∈ Finset.Icc 1 r', ∑ n ∈ Finset.Icc 1 s',
          c (m + n - 1) * Polynomial.grunskyCoeff c (s' + 1 - n) (r' + 1 - m) := by
    have := eq_add_of_sub_eq (show Polynomial.grunskyCoeff c (s' + 1) (r' + 1) -
        ∑ m ∈ Finset.Icc 1 r', ∑ n ∈ Finset.Icc 1 s',
          c (m + n - 1) * Polynomial.grunskyCoeff c (s' + 1 - n) (r' + 1 - m) =
        ((s' + 1 : ℕ) : A) * c (r' + 1 + (s' + 1) - 1) by
      rw [sub_eq_add_neg, add_comm]; exact hex)
    exact this
  simpa only [Nat.add_sub_cancel] using hgoal

/-- Norton's symmetric recursive formula for Grunsky coefficients: for all $r, s \ge 1$,
$$h_{r,s}(c) = c_{r+s-1} + \frac{1}{r+s} \sum_{m=1}^{r-1} \sum_{n=1}^{s-1}
  c_{m+n-1}\,(r + s - m - n)\,h_{r-m, s-n}(c).$$ -/
theorem nortonGrunsky_rec (c : ℕ → R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    nortonGrunsky c r s = c (r + s - 1) +
      algebraMap ℚ R ((r + s : ℕ) : ℚ)⁻¹ *
        ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
          c (m + n - 1) * ((r + s - m - n : ℕ) : R) * nortonGrunsky c (r - m) (s - n) := by
  have hrs_ne : ((r + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := grunskyCoeff_rec c hr hs
  have h2 := grunskyCoeff_rec c hs hr
  rw [← natCast_mul_nortonGrunsky c r (by omega : s ≠ 0)] at h1
  rw [← natCast_mul_nortonGrunsky c s (by omega : r ≠ 0),
    nortonGrunsky_symm c hs hr, add_comm s r] at h2
  have h1' : (s : R) * nortonGrunsky c r s = (s : R) * c (r + s - 1) +
      ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
        c (m + n - 1) * ((s - n : ℕ) : R) * nortonGrunsky c (r - m) (s - n) := by
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hm hn
    rw [← natCast_mul_nortonGrunsky c (r - m) (by omega : s - n ≠ 0), mul_assoc]
  have h2' : (r : R) * nortonGrunsky c r s = (r : R) * c (r + s - 1) +
      ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
        c (m + n - 1) * ((r - m : ℕ) : R) * nortonGrunsky c (r - m) (s - n) := by
    rw [h2, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hm hn
    rw [← natCast_mul_nortonGrunsky c (s - n) (by omega : r - m ≠ 0),
      nortonGrunsky_symm c (by omega : 1 ≤ s - n) (by omega : 1 ≤ r - m), add_comm n m, mul_assoc]
  have hadd : ((r + s : ℕ) : R) * nortonGrunsky c r s = ((r + s : ℕ) : R) * c (r + s - 1) +
      ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
        c (m + n - 1) * ((r + s - m - n : ℕ) : R) * nortonGrunsky c (r - m) (s - n) := by
    calc ((r + s : ℕ) : R) * nortonGrunsky c r s
        = (r : R) * nortonGrunsky c r s + (s : R) * nortonGrunsky c r s := by push_cast; ring
      _ = ((r : R) * c (r + s - 1) + (s : R) * c (r + s - 1)) +
          ((∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
              c (m + n - 1) * ((r - m : ℕ) : R) * nortonGrunsky c (r - m) (s - n)) +
           (∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
              c (m + n - 1) * ((s - n : ℕ) : R) * nortonGrunsky c (r - m) (s - n))) := by
          rw [h1', h2']; ring
      _ = _ := by
          congr 1
          · push_cast; ring
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [Finset.mem_Icc] at hm hn
            have hnat : (r - m) + (s - n) = r + s - m - n := by omega
            have hcast : ((r - m : ℕ) : R) + ((s - n : ℕ) : R) = ((r + s - m - n : ℕ) : R) := by
              rw [← Nat.cast_add, hnat]
            rw [← hcast]; ring
  have hmul := congrArg (algebraMap ℚ R ((r + s : ℕ) : ℚ)⁻¹ * ·) hadd
  have hinv : algebraMap ℚ R ((r + s : ℕ) : ℚ)⁻¹ * ((r + s : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hrs_ne, map_one]
  rw [← mul_assoc, hinv, one_mul, mul_add, ← mul_assoc, hinv, one_mul] at hmul
  exact hmul

end GrunskyRecursion

end Grunsky

/-! ### Replicable Functions and Möbius Inversion for Replicate Coefficients -/

section Replicable

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A normalized coefficient sequence $c : \mathbb{N} \to R$ ($c_0 = 0$) is *replicable*
(in the sense of Conway and Norton) if its symmetric Grunsky coefficients satisfy
$h_{m,n}(c) = h_{r,s}(c)$ whenever $\gcd(m, n) = \gcd(r, s)$ and
$\mathrm{lcm}(m, n) = \mathrm{lcm}(r, s)$. -/
def IsReplicable (c : ℕ → R) : Prop :=
  c 0 = 0 ∧ ∀ ⦃m n r s : ℕ⦄, 1 ≤ m → 1 ≤ n → 1 ≤ r → 1 ≤ s →
    Nat.gcd m n = Nat.gcd r s → Nat.lcm m n = Nat.lcm r s →
      nortonGrunsky c m n = nortonGrunsky c r s

/-- Explicit defining characterization of `ModularForm.IsReplicable`. -/
theorem isReplicable_def (c : ℕ → R) :
    IsReplicable c ↔ c 0 = 0 ∧ ∀ ⦃m n r s : ℕ⦄, 1 ≤ m → 1 ≤ n → 1 ≤ r → 1 ≤ s →
      Nat.gcd m n = Nat.gcd r s → Nat.lcm m n = Nat.lcm r s →
        nortonGrunsky c m n = nortonGrunsky c r s := Iff.rfl

/-- Norton's $(\mathrm{lcm}, \gcd)$ characterization of replicability: $c$ is replicable if and
only if $c_0 = 0$ and $h_{m,n}(c) = h_{\mathrm{lcm}(m,n), \gcd(m,n)}(c)$ for all $m, n \ge 1$. -/
theorem isReplicable_iff_lcm_gcd (c : ℕ → R) :
    IsReplicable c ↔ c 0 = 0 ∧ ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
      nortonGrunsky c m n = nortonGrunsky c (Nat.lcm m n) (Nat.gcd m n) := by
  constructor
  · rintro ⟨hc0, hrep⟩
    refine ⟨hc0, fun m n hm hn ↦ ?_⟩
    have hg : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hl : 1 ≤ Nat.lcm m n := Nat.lcm_pos hm hn
    have hdvd : Nat.gcd m n ∣ Nat.lcm m n := (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)
    exact hrep hm hn hl hg (by rw [Nat.gcd_eq_right hdvd]) (by rw [Nat.lcm_eq_left hdvd])
  · rintro ⟨hc0, hlcm⟩
    refine ⟨hc0, fun m n r s hm hn hr hs hgcd hlcm_eq ↦ ?_⟩
    rw [hlcm hm hn, hlcm hr hs, hgcd, hlcm_eq]

/-- The $k$-th replicate coefficient sequence $h_i^{(k)}$ of $c : \mathbb{N} \to R$, defined via
Möbius inversion by $h_0^{(k)} = 0$ and
$h_i^{(k)} = k \sum_{d \mid k} \mu(d)\, h_{k/d,\, d k i}(c)$ for $i \ge 1$. -/
noncomputable def replicateCoeff (c : ℕ → R) (k : ℕ) : ℕ → R := fun i ↦
  if i = 0 then 0
  else (k : R) * ∑ d ∈ k.divisors,
    ((μ d : ℤ) : R) * nortonGrunsky c (k / d) (d * k * i)

/-- Explicit defining formula for `ModularForm.replicateCoeff`. -/
theorem replicateCoeff_def (c : ℕ → R) (k i : ℕ) :
    replicateCoeff c k i =
      if i = 0 then 0
      else (k : R) * ∑ d ∈ k.divisors,
        ((μ d : ℤ) : R) * nortonGrunsky c (k / d) (d * k * i) := by
  rw [replicateCoeff]

/-- The constant coefficient of every replicate vanishes. -/
@[simp, grind =]
theorem replicateCoeff_zero (c : ℕ → R) (k : ℕ) : replicateCoeff c k 0 = 0 := by
  simp [replicateCoeff_def]

/-- For $i \ge 1$, the explicit Möbius-inversion sum for `ModularForm.replicateCoeff`. -/
theorem replicateCoeff_of_pos (c : ℕ → R) (k : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    replicateCoeff c k i = (k : R) * ∑ d ∈ k.divisors,
      ((μ d : ℤ) : R) * nortonGrunsky c (k / d) (d * k * i) := by
  simp [replicateCoeff_def, show i ≠ 0 by omega]

/-- The first replicate of a normalized series ($c_0 = 0$) is the series itself. -/
@[simp, grind =]
theorem replicateCoeff_one (c : ℕ → R) (hc0 : c 0 = 0) : replicateCoeff c 1 = c := by
  funext i
  rcases i with _ | i
  · simp [hc0]
  · simp [replicateCoeff_of_pos c 1 (Nat.succ_pos i)]

/-- For a prime $p$ and $i \ge 1$, $h_i^{(p)} = p\,h_{p, pi}(c) - p\,c_{p^2 i}$. -/
theorem replicateCoeff_prime (c : ℕ → R) {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    replicateCoeff c p i =
      (p : R) * nortonGrunsky c p (p * i) - (p : R) * c (p ^ 2 * i) := by
  have hp2i : 1 ≤ p * p * i := Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) hi
  rw [replicateCoeff_of_pos c p hi, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.div_one,
    ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, neg_mul,
    Nat.div_self hp.pos, nortonGrunsky_one_left c hp2i, sq]
  ring

/-- Möbius inversion for replicable series: if `IsReplicable c`, then for all $m, n \ge 1$,
$$h_{m,n}(c) = \sum_{d \mid \gcd(m, n)} \frac{1}{d}\, h_{mn/d^2}^{(d)}.$$ -/
theorem nortonGrunsky_eq_sum_replicateCoeff {c : ℕ → R} (hrep : IsReplicable c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nortonGrunsky c m n = ∑ d ∈ (Nat.gcd m n).divisors,
      algebraMap ℚ R (d : ℚ)⁻¹ * replicateCoeff c d (m * n / d ^ 2) := by
  set g := Nat.gcd m n
  set L := Nat.lcm m n
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left n hm
  have hL_pos : 1 ≤ L := Nat.lcm_pos hm hn
  have h_gl : g * L = m * n := Nat.gcd_mul_lcm m n
  have h_gdvdL : g ∣ L := (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)
  obtain ⟨t, ht⟩ := h_gdvdL
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp at ht; omega
    · exact hpos
  have hmn : m * n = g * g * t := by rw [← h_gl, ht]; ring
  rw [(isReplicable_iff_lcm_gcd c).mp hrep |>.2 hm hn, nortonGrunsky_symm c hL_pos hg_pos, ht]
  have hstep : ∀ d ∈ g.divisors,
      algebraMap ℚ R (d : ℚ)⁻¹ * replicateCoeff c d (m * n / d ^ 2) =
        ∑ e ∈ d.divisors, ((μ e : ℤ) : R) * nortonGrunsky c (d / e) (e * (g * g * t / d)) := by
    intro d hd
    have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd2_dvd : d ^ 2 ∣ m * n := by
      rw [hmn]; exact dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul hd_dvd hd_dvd) t
    have hq_pos : 1 ≤ m * n / d ^ 2 := by
      have : d ^ 2 ≤ m * n := Nat.le_of_dvd (Nat.mul_pos hm hn) hd2_dvd
      exact Nat.div_pos this (by positivity)
    rw [replicateCoeff_of_pos c d hq_pos, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ hdQ, map_one, one_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 2
    obtain ⟨q, hq⟩ := hd_dvd
    have hq_eq1 : m * n / d ^ 2 = q * q * t := by
      rw [hmn, hq, show d * q * (d * q) * t = d ^ 2 * (q * q * t) by ring,
        Nat.mul_div_right _ (by positivity)]
    have hq_eq2 : g * g * t / d = d * q * q * t := by
      rw [hq, show d * q * (d * q) * t = d * (d * q * q * t) by ring,
        Nat.mul_div_right _ hd_pos]
    rw [hq_eq1, hq_eq2]; ring
  rw [Finset.sum_congr rfl hstep]
  let F : ℕ → R := fun r ↦ nortonGrunsky c r (g * g * t / r)
  have hF_eq : ∀ d ∈ g.divisors,
      ∑ e ∈ d.divisors, ((μ e : ℤ) : R) * nortonGrunsky c (d / e) (e * (g * g * t / d)) =
        ∑ e ∈ d.divisors, ((μ e : ℤ) : R) * F (d / e) := by
    intro d hd
    refine Finset.sum_congr rfl fun e he ↦ ?_
    congr 2
    have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
    have he_dvd : e ∣ d := Nat.dvd_of_mem_divisors he
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors he
    obtain ⟨k, hk⟩ := he_dvd
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hk; omega
      · exact hpos
    obtain ⟨q, hq⟩ := hd_dvd
    have h1 : d / e = k := by rw [hk, Nat.mul_div_right _ he_pos]
    have h2 : g * g * t / d = d * q * q * t := by
      rw [hq, show d * q * (d * q) * t = d * (d * q * q * t) by ring,
        Nat.mul_div_right _ hd_pos]
    have h3 : g * g * t / k = e * (d * q * q * t) := by
      rw [hq, hk, show e * k * q * (e * k * q) * t = k * (e * (e * k * q * q * t)) by ring,
        Nat.mul_div_right _ hk_pos]
    rw [h1, h2, h3]
  rw [Finset.sum_congr rfl hF_eq]
  have hmob :=
    (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
      (f := fun d ↦ ∑ e ∈ d.divisors, ((μ e : ℤ) : R) * F (d / e)) (g := F)).mpr
      (fun n _ ↦ by
        rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ μ x • F y)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [zsmul_eq_mul])
  have hFg : F g = nortonGrunsky c g (g * t) := by
    dsimp only [F]; congr 1
    rw [show g * g * t = g * (g * t) by ring, Nat.mul_div_right _ hg_pos]
  exact (hFg ▸ (hmob g hg_pos)).symm

/-- Converse of Möbius inversion: if $c_0 = 0$ and there exists a family $h : \mathbb{N} \to
\mathbb{N} \to R$ such that $h_{m,n}(c) = \sum_{d \mid \gcd(m,n)} d^{-1} h_d(mn/d^2)$ for all
$m, n \ge 1$, then $c$ is replicable and $h_k(i) = h_i^{(k)}$ for all $k, i \ge 1$. -/
theorem isReplicable_of_exists_replicate_sum {c : ℕ → R} (hc0 : c 0 = 0)
    (h : ℕ → ℕ → R)
    (hsum : ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
      nortonGrunsky c m n = ∑ d ∈ (Nat.gcd m n).divisors,
        algebraMap ℚ R (d : ℚ)⁻¹ * h d (m * n / d ^ 2)) :
    IsReplicable c ∧ ∀ ⦃k i : ℕ⦄, 1 ≤ k → 1 ≤ i → h k i = replicateCoeff c k i := by
  have hrep : IsReplicable c := by
    refine ⟨hc0, fun m n r s hm hn hr hs hgcd hlcm ↦ ?_⟩
    rw [hsum hm hn, hsum hr hs, hgcd]
    have hmul : m * n = r * s := by
      rw [← Nat.gcd_mul_lcm m n, ← Nat.gcd_mul_lcm r s, hgcd, hlcm]
    rw [hmul]
  refine ⟨hrep, fun k i hk hi ↦ ?_⟩
  let M := k * k * i
  let f₁ : ℕ → R := fun d ↦
    if d ∣ k then algebraMap ℚ R (d : ℚ)⁻¹ * h d (M / d ^ 2) else 0
  let f₂ : ℕ → R := fun d ↦
    if d ∣ k then algebraMap ℚ R (d : ℚ)⁻¹ * replicateCoeff c d (M / d ^ 2) else 0
  have hdiv_eq (r : ℕ) (hr : r ∣ k) : ∑ d ∈ r.divisors, f₁ d = ∑ d ∈ r.divisors, f₂ d := by
    have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr hk
    obtain ⟨q, hq⟩ := hr
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq; omega
      · exact hpos
    have hgcd_r : Nat.gcd r (r * q * q * i) = r :=
      Nat.gcd_eq_left ⟨q * q * i, by ring⟩
    have hprod_eq : r * (r * q * q * i) = M := by
      dsimp only [M]; rw [hq]; ring
    have hrq_pos : 1 ≤ r * q * q * i :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr_pos hq_pos) hq_pos) hi
    have hs1 := hsum hr_pos hrq_pos
    have hs2 := nortonGrunsky_eq_sum_replicateCoeff hrep hr_pos hrq_pos
    rw [hgcd_r, hprod_eq] at hs1 hs2
    have hsum1 : ∑ d ∈ r.divisors, f₁ d =
        ∑ d ∈ r.divisors, algebraMap ℚ R (d : ℚ)⁻¹ * h d (M / d ^ 2) :=
      Finset.sum_congr rfl fun d hd ↦
        ite_eq_left ((Nat.dvd_of_mem_divisors hd).trans ⟨q, hq⟩)
    have hsum2 : ∑ d ∈ r.divisors, f₂ d =
        ∑ d ∈ r.divisors, algebraMap ℚ R (d : ℚ)⁻¹ * replicateCoeff c d (M / d ^ 2) :=
      Finset.sum_congr rfl fun d hd ↦
        ite_eq_left ((Nat.dvd_of_mem_divisors hd).trans ⟨q, hq⟩)
    rw [hsum1, hsum2, ← hs1, ← hs2]
  have hf_eq : f₁ k = f₂ k := by
    let g₁ : ℕ → R := fun n ↦ ∑ d ∈ n.divisors, f₁ d
    let g₂ : ℕ → R := fun n ↦ ∑ d ∈ n.divisors, f₂ d
    have hmob1 : ∑ x ∈ k.divisorsAntidiagonal, μ x.1 • g₁ x.2 = f₁ k :=
      (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := f₁) (g := g₁)).mp
        (fun _ _ ↦ rfl) k hk
    have hmob2 : ∑ x ∈ k.divisorsAntidiagonal, μ x.1 • g₂ x.2 = f₂ k :=
      (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := f₂) (g := g₂)).mp
        (fun _ _ ↦ rfl) k hk
    rw [← hmob1, ← hmob2]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨a, b⟩ := x
    have hmul : a * b = k := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hb_dvd : b ∣ k := ⟨a, by linarith⟩
    exact congrArg (μ a • ·) (hdiv_eq b hb_dvd)
  simp only [f₁, f₂, dvd_refl, ↓reduceIte, M,
    show k * k * i / k ^ 2 = i by rw [sq, Nat.mul_div_right _ (by positivity)]] at hf_eq
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := congrArg ((k : R) * ·) hf_eq
  simp only [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ hkQ, map_one, one_mul] at hmul
  exact hmul

/-- A normalized coefficient sequence $c : \mathbb{N} \to R$ is *completely replicable* if every
replicate $c^{(k)}$ ($k \ge 1$) is itself replicable. -/
def IsCompletelyReplicable (c : ℕ → R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → IsReplicable (replicateCoeff c k)

/-- Explicit defining characterization of `ModularForm.IsCompletelyReplicable`. -/
theorem isCompletelyReplicable_def (c : ℕ → R) :
    IsCompletelyReplicable c ↔ ∀ ⦃k : ℕ⦄, 1 ≤ k → IsReplicable (replicateCoeff c k) := Iff.rfl

/-- Every completely replicable normalized series ($c_0 = 0$) is replicable. -/
theorem IsCompletelyReplicable.isReplicable {c : ℕ → R} (hc0 : c 0 = 0)
    (h : IsCompletelyReplicable c) : IsReplicable c := by
  simpa [replicateCoeff_one c hc0] using h le_rfl

end Replicable

/-! ### Modular Fictions and Non-Replicable Sharpness Witness -/

section ModularFiction

/-- A coefficient sequence $c : \mathbb{N} \to R$ is a *modular fiction* if $c_k = 0$ for all
$k \ne 1$, corresponding to the degenerate series $\mathfrak{f}_c(q) = q^{-1} + c_1 q$. -/
def IsModularFiction {R : Type*} [Zero R] (c : ℕ → R) : Prop :=
  ∀ k : ℕ, k ≠ 1 → c k = 0

/-- Explicit defining characterization of `ModularForm.IsModularFiction`. -/
theorem isModularFiction_def {R : Type*} [Zero R] (c : ℕ → R) :
    IsModularFiction c ↔ ∀ k : ℕ, k ≠ 1 → c k = 0 := Iff.rfl

/-- An integral modular fiction with $c_1 \in \{0, -1, 1\}$ (corresponding to $\exp$, $\sin$, and
$\cos$ via $q = e^{2\pi i \tau}$). -/
def IsIntegralUnitModularFiction (c : ℕ → ℤ) : Prop :=
  IsModularFiction c ∧ c 1 ∈ ({0, -1, 1} : Finset ℤ)

/-- Explicit defining characterization of `ModularForm.IsIntegralUnitModularFiction`. -/
theorem isIntegralUnitModularFiction_def (c : ℕ → ℤ) :
    IsIntegralUnitModularFiction c ↔ IsModularFiction c ∧ c 1 ∈ ({0, -1, 1} : Finset ℤ) := Iff.rfl

/-- For a modular fiction $\mathfrak{f}_c(q) = q^{-1} + a q$, the $n$-th Faber polynomial
satisfies $\Phi_{c,n}(\mathfrak{f}_c(q)) = q^{-n} + a^n q^n$ for all $n \ge 1$. -/
theorem faberPoly_eval_modularFiction {R : Type*} [CommRing R] {c : ℕ → R}
    (hc : IsModularFiction c) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.faberPoly c n).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c) =
      HahnSeries.single (-(n : ℤ)) 1 + HahnSeries.single (n : ℤ) (c 1 ^ n) := by
  have hf : LaurentSeries.simplePoleLaurent c =
      HahnSeries.single (-1 : ℤ) 1 + HahnSeries.single (1 : ℤ) (c 1) := by
    ext k
    rcases lt_trichotomy k (-1) with hlt | rfl | hgt
    · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one c hlt, HahnSeries.coeff_add,
        HahnSeries.coeff_single_of_ne hlt.ne, HahnSeries.coeff_single_of_ne (by omega), add_zero]
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
      rw [LaurentSeries.coeff_simplePoleLaurent_natCast, HahnSeries.coeff_add,
        HahnSeries.coeff_single_of_ne (by omega), zero_add, HahnSeries.coeff_single]
      by_cases hj : j = 1
      · subst hj; simp
      · rw [ite_eq_right (by omega), hc j hj]
  have hc0 : c 0 = 0 := hc 0 (by decide)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [Polynomial.faberPoly_one, hc0, map_zero, sub_zero, Polynomial.eval₂_X, hf,
        Nat.cast_one, pow_one]
    | 2 =>
      rw [Polynomial.faberPoly_succ_succ, Finset.Icc_eq_empty (by decide), Finset.sum_empty,
        sub_zero, Polynomial.faberPoly_one, hc0, map_zero, sub_zero, Polynomial.eval₂_sub,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, hf]
      have hsq : (HahnSeries.single (-1 : ℤ) (1 : R) + HahnSeries.single (1 : ℤ) (c 1)) *
          (HahnSeries.single (-1 : ℤ) 1 + HahnSeries.single (1 : ℤ) (c 1)) =
          HahnSeries.single (-2 : ℤ) 1 + HahnSeries.single (2 : ℤ) (c 1 ^ 2) +
            HahnSeries.C (((2 : ℕ) : R) * c 1) := by
        rw [add_mul, mul_add, mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single]
        simp only [one_mul, mul_one, ← sq, HahnSeries.C_apply, Nat.cast_ofNat]
        ext z
        simp only [HahnSeries.coeff_add, HahnSeries.coeff_single]
        split_ifs <;> first | omega | ring
      rw [hsq, add_sub_cancel_right]; rfl
    | m + 3 =>
      rw [Polynomial.faberPoly_succ_succ, hc0, map_zero, sub_zero,
        hc (m + 2) (by omega), mul_zero, map_zero, sub_zero]
      have hsum : ∑ k ∈ Finset.Icc 1 (m + 1),
          Polynomial.C (c k) * Polynomial.faberPoly c (m + 2 - k) =
          Polynomial.C (c 1) * Polynomial.faberPoly c (m + 1) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k _ hk1; rw [hc k hk1, map_zero, zero_mul]
        · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
      rw [hsum, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega), hf]
      rw [add_mul, mul_add, mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        HahnSeries.C_mul_eq_smul, smul_add]
      ext z
      simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_smul,
        HahnSeries.coeff_single, smul_eq_mul, one_mul, mul_one, pow_succ',
        show (-1 : ℤ) + -((m + 2 : ℕ) : ℤ) = -((m + 3 : ℕ) : ℤ) by push_cast; ring,
        show (1 : ℤ) + -((m + 2 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show (-1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show (1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) by push_cast; ring]
      split_ifs <;> first | omega | ring

/-- Exact Grunsky coefficients of a modular fiction: $h_{m,n}(c) = n^{-1} c_1^n \delta_{m,n}$. -/
theorem nortonGrunsky_of_isModularFiction {R : Type*} [CommRing R] [Algebra ℚ R] {c : ℕ → R}
    (hc : IsModularFiction c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nortonGrunsky c m n = if m = n then algebraMap ℚ R (n : ℚ)⁻¹ * c 1 ^ n else 0 := by
  rw [nortonGrunsky_def, Polynomial.grunskyCoeff_def, faberPoly_eval_modularFiction hc hn,
    HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega), zero_add,
    HahnSeries.coeff_single]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right (by omega), mul_zero, ite_eq_right hmn]

/-- Every modular fiction $q^{-1} + a q$ over a commutative $\mathbb{Q}$-algebra is replicable. -/
theorem isReplicable_of_isModularFiction {R : Type*} [CommRing R] [Algebra ℚ R] {c : ℕ → R}
    (hc : IsModularFiction c) : IsReplicable c := by
  refine ⟨hc 0 (by decide), fun m n r s hm hn hr hs hgcd hlcm ↦ ?_⟩
  rw [nortonGrunsky_of_isModularFiction hc hm hn, nortonGrunsky_of_isModularFiction hc hr hs]
  have heq : (m = n) ↔ (r = s) := by
    have h1 : m = n ↔ Nat.gcd m n = Nat.lcm m n := by
      constructor
      · rintro rfl; simp
      · intro h
        have hle : m ≤ Nat.lcm m n := Nat.le_of_dvd (Nat.lcm_pos hm hn) (Nat.dvd_lcm_left m n)
        have hge : Nat.gcd m n ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)
        have hle2 : n ≤ Nat.lcm m n := Nat.le_of_dvd (Nat.lcm_pos hm hn) (Nat.dvd_lcm_right m n)
        have hge2 : Nat.gcd m n ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)
        omega
    have h2 : r = s ↔ Nat.gcd r s = Nat.lcm r s := by
      constructor
      · rintro rfl; simp
      · intro h
        have hle : r ≤ Nat.lcm r s := Nat.le_of_dvd (Nat.lcm_pos hr hs) (Nat.dvd_lcm_left r s)
        have hge : Nat.gcd r s ≤ r := Nat.le_of_dvd hr (Nat.gcd_dvd_left r s)
        have hle2 : s ≤ Nat.lcm r s := Nat.le_of_dvd (Nat.lcm_pos hr hs) (Nat.dvd_lcm_right r s)
        have hge2 : Nat.gcd r s ≤ s := Nat.le_of_dvd hs (Nat.gcd_dvd_right r s)
        omega
    rw [h1, h2, hgcd, hlcm]
  by_cases hmn : m = n
  · have hrs : r = s := heq.mp hmn
    subst hmn; subst hrs
    have hnr : m = r := by simpa using hgcd
    subst hnr; rfl
  · rw [ite_eq_right hmn, ite_eq_right (mt heq.mpr hmn)]

/-- The $k$-th replicate of the modular fiction $q^{-1} + a q$ is $q^{-1} + a^k q$. -/
theorem replicateCoeff_of_isModularFiction {R : Type*} [CommRing R] [Algebra ℚ R] {c : ℕ → R}
    (hc : IsModularFiction c) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    replicateCoeff c k i = if i = 1 then c 1 ^ k else 0 := by
  rcases i with _ | i
  · simp
  · rw [replicateCoeff_of_pos c k (Nat.succ_pos i)]
    have hterm : ∀ d ∈ k.divisors,
        ((μ d : ℤ) : R) * nortonGrunsky c (k / d) (d * k * (i + 1)) =
          if d = 1 ∧ i = 0 then algebraMap ℚ R (k : ℚ)⁻¹ * c 1 ^ k else 0 := by
      intro d hd
      have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hkd_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
      have hdki_pos : 1 ≤ d * k * (i + 1) :=
        Nat.mul_pos (Nat.mul_pos hd_pos hk) (Nat.succ_pos i)
      rw [nortonGrunsky_of_isModularFiction hc hkd_pos hdki_pos]
      have hiff : k / d = d * k * (i + 1) ↔ d = 1 ∧ i = 0 := by
        constructor
        · intro heq
          have h1 : k / d ≤ k := Nat.div_le_self k d
          have h2 : k ≤ d * k * (i + 1) := by
            calc k = 1 * k * 1 := by ring
              _ ≤ d * k * (i + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right k hd_pos)
                  (Nat.succ_le_succ (Nat.zero_le i))
          have h3 : d * k * (i + 1) = k := by omega
          have h4 : d * (i + 1) = 1 :=
            Nat.eq_of_mul_eq_mul_right hk (by linarith)
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨rfl, rfl⟩; simp
      by_cases hdi : d = 1 ∧ i = 0
      · rcases hdi with ⟨rfl, rfl⟩
        simp
      · rw [ite_eq_right (mt hiff.mp hdi), mul_zero, ite_eq_right hdi]
    rw [Finset.sum_congr rfl hterm]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single 1]
      · have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [and_self, ↓reduceIte, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
          mul_inv_cancel₀ hkQ, map_one, one_mul]
      · intro d _ hd1; simp [hd1]
      · intro h1; exact absurd (Nat.one_mem_divisors.mpr (by omega)) h1
    · rw [Finset.sum_eq_zero fun d _ ↦ by simp [hi0], mul_zero, ite_eq_right (by omega)]

/-- Every modular fiction $q^{-1} + a q$ is completely replicable. -/
theorem isCompletelyReplicable_of_isModularFiction {R : Type*} [CommRing R] [Algebra ℚ R]
    {c : ℕ → R} (hc : IsModularFiction c) : IsCompletelyReplicable c := by
  intro k hk
  refine isReplicable_of_isModularFiction fun i hi ↦ ?_
  rw [replicateCoeff_of_isModularFiction hc hk i, ite_eq_right hi]

/-- An integral modular fiction $q^{-1} + a q$ ($a \in \mathbb{Z}$) has finitely many distinct
replicates $f^{(k)}$ ($k \ge 1$) if and only if $a \in \{0, -1, 1\}$. -/
theorem isModularFiction_finite_replicates_iff {c : ℕ → ℤ} (hc : IsModularFiction c) :
    (Set.range fun k : ℕ+ ↦ replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) k.val).Finite ↔
      c 1 ∈ ({0, -1, 1} : Finset ℤ) := by
  have hcQ : IsModularFiction ((Int.cast : ℤ → ℚ) ∘ c) := fun k hk ↦ by simp [hc k hk]
  constructor
  · intro hfin
    by_contra hnot
    have habs : 2 ≤ (c 1).natAbs := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    have hinj : Function.Injective fun k : ℕ+ ↦
        replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) k.val := by
      intro k₁ k₂ heq
      have h1 : replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) k₁.val 1 =
          replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) k₂.val 1 := congrFun heq 1
      rw [replicateCoeff_of_isModularFiction hcQ k₁.pos 1,
        replicateCoeff_of_isModularFiction hcQ k₂.pos 1] at h1
      simp only [↓reduceIte, Function.comp_apply, ← Int.cast_pow, Int.cast_inj] at h1
      have hna : (c 1).natAbs ^ k₁.val = (c 1).natAbs ^ k₂.val := by
        rw [← Int.natAbs_pow, ← Int.natAbs_pow, h1]
      exact Subtype.ext (Nat.pow_right_injective habs hna)
    exact (Set.infinite_range_of_injective hinj) hfin
  · intro hmem
    have hsub : (Set.range fun k : ℕ+ ↦ replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) k.val) ⊆
        {fun i ↦ if i = 1 then (0 : ℚ) else 0,
         fun i ↦ if i = 1 then (1 : ℚ) else 0,
         fun i ↦ if i = 1 then (-1 : ℚ) else 0} := by
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | hm1 | h1
      · left; funext i
        rw [replicateCoeff_of_isModularFiction hcQ k.pos i]; simp [h0, zero_pow k.pos.ne']
      · rcases Nat.even_or_odd k.val with hev | hodd
        · right; left; funext i
          rw [replicateCoeff_of_isModularFiction hcQ k.pos i]
          simp [hm1, hev.neg_one_pow]
        · right; right; funext i
          rw [replicateCoeff_of_isModularFiction hcQ k.pos i]
          simp [hm1, hodd.neg_one_pow]
      · right; left; funext i
        rw [replicateCoeff_of_isModularFiction hcQ k.pos i]; simp [h1]
    exact ((Set.finite_singleton _).insert _ |>.insert _).subset hsub

/-- Sharpness witness: $q^{-1} + q^4$ is not replicable ($h_{2,3} = 1 \ne 0 = h_{6,1}$). -/
theorem not_isReplicable_single_four :
    ¬ IsReplicable (fun k : ℕ ↦ if k = 4 then (1 : ℚ) else 0) := by
  intro hrep
  have h23 := (isReplicable_iff_lcm_gcd _).mp hrep |>.2
    (show 1 ≤ 2 by decide) (show 1 ≤ 3 by decide)
  have hrec := nortonGrunsky_rec (fun k : ℕ ↦ if k = 4 then (1 : ℚ) else 0)
    (show 1 ≤ 2 by decide) (show 1 ≤ 3 by decide)
  simp only [show Nat.lcm 2 3 = 6 by decide, show Nat.gcd 2 3 = 1 by decide,
    nortonGrunsky_one_right _ (show 1 ≤ 6 by decide),
    show Finset.Icc 1 (2 - 1) = {1} by decide,
    show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h23 hrec
  norm_num [nortonGrunsky_one_left] at hrec
  rw [hrec] at h23
  norm_num at h23

end ModularFiction

/-! ### Normalized Modular $j$-Invariant, Genus-Zero Principal Moduli, and Norton's Conjecture -/

section NortonConjecture

/-- The normalized modular $j$-invariant $j_0(\tau) = j(\tau) - 744$ with vanishing constant term
at $i\infty$. -/
noncomputable def jNormalized (τ : ℍ) : ℂ := TauCeti.ModularForm.j τ - 744

/-- Explicit defining formula for `ModularForm.jNormalized`. -/
theorem jNormalized_def (τ : ℍ) : jNormalized τ = TauCeti.ModularForm.j τ - 744 := by
  rw [jNormalized]

/-- The normalized integer $q$-expansion coefficients of $j_0 = j - 744$: $c_0 = 0$ and
$c_k = c_j(k)$ for $k \ge 1$. -/
noncomputable def jNormalizedCoeff (k : ℕ) : ℤ :=
  if k = 0 then 0 else jLaurentIntCoeff k

/-- Explicit defining formula for `ModularForm.jNormalizedCoeff`. -/
theorem jNormalizedCoeff_def (k : ℕ) :
    jNormalizedCoeff k = if k = 0 then 0 else jLaurentIntCoeff k := by
  rw [jNormalizedCoeff]

@[simp, grind =]
theorem jNormalizedCoeff_zero : jNormalizedCoeff 0 = 0 := by simp [jNormalizedCoeff_def]

@[simp, grind =]
theorem jNormalizedCoeff_succ (k : ℕ) : jNormalizedCoeff (k + 1) = jLaurentIntCoeff (k + 1) := by
  simp [jNormalizedCoeff_def]

/-- A normalized integral sequence $c : \mathbb{N} \to \mathbb{Z}$ arises as the $q$-expansion of
a genus-zero principal modulus (Hauptmodul) if there exist a level $N \ge 1$ and a discrete
subgroup $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$ with
$\Gamma_0(N) \le \Gamma \le N_{\mathrm{PSL}_2(\mathbb{R})}(\Gamma_0(N))$ commensurable with
$\mathrm{PSL}_2(\mathbb{Z})$, a width-one cusp datum $D$ at $\infty$ in identity scaling, and a
meromorphic function $F$ on the compactified Riemann surface $X(\Gamma)$ whose sphere map is a
biholomorphism $X(\Gamma) \simeq \mathbb{P}^1(\mathbb{C})$ sending the cusp of $D$ to $\infty$
and whose Laurent $q$-expansion at $D$ equals $q^{-1} + \sum_{k=1}^\infty c_k q^k$. -/
def IsGenusZeroPrincipalModulus (c : ℕ → ℤ) : Prop :=
  c 0 = 0 ∧
  ∃ (N : ℕ) (Γ : Subgroup PSL(2, ℝ)) (_ : DiscreteTopology Γ),
    1 ≤ N ∧
    (CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R ≤ Γ ∧
    Γ ≤ Subgroup.normalizer ((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R : Set PSL(2, ℝ)) ∧
    Γ.Commensurable psl2zToPSL2R.range ∧
    ∃ (D : Γ.CuspDatum)
      (F : TauCeti.RiemannSurface.MeromorphicFunction Γ.CompactifiedQuotient)
      (e : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      D.scaling = 1 ∧ D.width = 1 ∧ (⇑F = ⇑e) ∧
      e (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit) = (∞ : OnePoint ℂ) ∧
      Subgroup.CompactifiedQuotient.laurentQExpansion D F =
        LaurentSeries.simplePoleLaurent (fun k ↦ (c k : ℂ))

/-- Explicit defining characterization of `ModularForm.IsGenusZeroPrincipalModulus`. -/
theorem isGenusZeroPrincipalModulus_def (c : ℕ → ℤ) :
    IsGenusZeroPrincipalModulus c ↔
      c 0 = 0 ∧
      ∃ (N : ℕ) (Γ : Subgroup PSL(2, ℝ)) (_ : DiscreteTopology Γ),
        1 ≤ N ∧
        (CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R ≤ Γ ∧
        Γ ≤ Subgroup.normalizer ((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R : Set PSL(2, ℝ)) ∧
        Γ.Commensurable psl2zToPSL2R.range ∧
        ∃ (D : Γ.CuspDatum)
          (F : TauCeti.RiemannSurface.MeromorphicFunction Γ.CompactifiedQuotient)
          (e : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
          D.scaling = 1 ∧ D.width = 1 ∧ (⇑F = ⇑e) ∧
          e (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit) = (∞ : OnePoint ℂ) ∧
          Subgroup.CompactifiedQuotient.laurentQExpansion D F =
            LaurentSeries.simplePoleLaurent (fun k ↦ (c k : ℂ)) := Iff.rfl

/-- Intended-domain non-vacuity witness: the normalized modular $j$-invariant $j - 744$ is a
genus-zero principal modulus at level $N = 1$ for $\Gamma = \mathrm{PSL}_2(\mathbb{Z})$. -/
theorem isGenusZeroPrincipalModulus_jNormalized :
    IsGenusZeroPrincipalModulus jNormalizedCoeff := by
  have hG1 : (CongruenceSubgroup.Gamma0 1).map sl2zToPSL2R = psl2zToPSL2R.range := by
    have htop : CongruenceSubgroup.Gamma0 1 = ⊤ :=
      Subgroup.ext fun γ ↦ by
        rw [CongruenceSubgroup.Gamma0_mem]
        exact ⟨fun _ ↦ Subgroup.mem_top γ, fun _ ↦ Subsingleton.elim _ 0⟩
    rw [htop, Subgroup.map_top, TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
  let gShift : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : ℂ) else (-744 : ℂ))
      else (if j = 0 then 0 else 1))
    (by rw [Matrix.det_fin_two]; norm_num)
  let eShift : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    let φ := Diffeomorph.constSmul 𝓘(ℂ) ω gShift
    { toEquiv := φ.toEquiv
      contMDiff_toFun := φ.contMDiff_toFun.of_le le_top
      contMDiff_invFun := φ.contMDiff_invFun.of_le le_top }
  have heShift_apply (y : OnePoint ℂ) : eShift y = gShift • y :=
    Diffeomorph.constSmul_apply gShift y
  let e : psl2zToPSL2R.range.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    TauCeti.ModularGroup.jBiholomorph.trans eShift
  let F : TauCeti.RiemannSurface.MeromorphicFunction psl2zToPSL2R.range.CompactifiedQuotient :=
    TauCeti.ModularGroup.jMeromorphicFunction - algebraMap ℂ _ (744 : ℂ)
  refine ⟨jNormalizedCoeff_zero, 1, psl2zToPSL2R.range, inferInstance, le_rfl,
    hG1.le, hG1 ▸ Subgroup.le_normalizer, Subgroup.Commensurable.refl _,
    TauCeti.ModularGroup.cuspDatumInfty, F, e,
    TauCeti.ModularGroup.cuspDatumInfty_scaling,
    TauCeti.ModularGroup.cuspDatumInfty_width, ?_, ?_, ?_⟩
  · funext x
    have hshift_coe (z : ℂ) : gShift • (z : OnePoint ℂ) = ((z - 744 : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.smul_some_eq_ite]; simp [gShift, sub_eq_add_neg]
    have hshift_inf : gShift • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
      rw [OnePoint.smul_infty_eq_ite]; simp [gShift]
    have h744ne (y : psl2zToPSL2R.range.CompactifiedQuotient) :
        (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction
          psl2zToPSL2R.range.CompactifiedQuotient) (744 : ℂ)) y ≠ (∞ : OnePoint ℂ) := by
      rw [TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap]
      exact OnePoint.coe_ne_infty _
    rcases x with p | C
    · have hjne : TauCeti.ModularGroup.jMeromorphicFunction
          (Subgroup.CompactifiedQuotient.ofQuotient p) ≠ (∞ : OnePoint ℂ) := by
        rw [TauCeti.ModularGroup.coe_jMeromorphicFunction,
          TauCeti.ModularGroup.jSphere_ofQuotient]
        exact OnePoint.coe_ne_infty _
      have hF : F (Subgroup.CompactifiedQuotient.ofQuotient p) =
          ((TauCeti.ModularGroup.jQuotient p - 744 : ℂ) : OnePoint ℂ) := by
        dsimp only [F]
        rw [TauCeti.RiemannSurface.MeromorphicFunction.sub_apply hjne (h744ne _),
          TauCeti.RiemannSurface.MeromorphicFunction.finitePart_algebraMap,
          TauCeti.RiemannSurface.MeromorphicFunction.finitePart_def,
          TauCeti.ModularGroup.coe_jMeromorphicFunction,
          TauCeti.ModularGroup.jSphere_ofQuotient, OnePoint.affineChart_coe]
      rw [hF, Diffeomorph.coe_trans, Function.comp_apply, heShift_apply,
        TauCeti.ModularGroup.jBiholomorph_ofQuotient, hshift_coe]
    · have hF : F (Subgroup.CompactifiedQuotient.ofCusp C) = (∞ : OnePoint ℂ) := by
        dsimp only [F]
        by_contra hne
        have hjC : TauCeti.ModularGroup.jMeromorphicFunction
            (Subgroup.CompactifiedQuotient.ofCusp C) = (∞ : OnePoint ℂ) := by
          rw [TauCeti.ModularGroup.coe_jMeromorphicFunction, TauCeti.ModularGroup.jSphere_ofCusp]
        have hplus : TauCeti.ModularGroup.jMeromorphicFunction =
            (TauCeti.ModularGroup.jMeromorphicFunction - algebraMap ℂ _ (744 : ℂ)) +
              algebraMap ℂ _ (744 : ℂ) := by ring
        have hadd := TauCeti.RiemannSurface.MeromorphicFunction.add_apply hne (h744ne _)
        rw [← hplus, hjC] at hadd
        exact OnePoint.infty_ne_coe _ hadd
      rw [hF, Diffeomorph.coe_trans, Function.comp_apply, heShift_apply,
        TauCeti.ModularGroup.jBiholomorph_ofCusp, hshift_inf]
  · rw [Diffeomorph.coe_trans, Function.comp_apply, heShift_apply,
      TauCeti.ModularGroup.jBiholomorph_ofCusp, OnePoint.smul_infty_eq_ite]
    simp [gShift]
  · rw [show F = TauCeti.ModularGroup.jMeromorphicFunction - algebraMap ℂ _ (744 : ℂ) from rfl,
      map_sub, TauCeti.ModularGroup.laurentQExpansion_jMeromorphicFunction,
      AlgHom.commutes, laurentQExpansion_j_eq_simplePoleLaurent]
    ext n
    rw [HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    rcases lt_trichotomy n (-1) with hlt | rfl | hgt
    · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt,
        LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt,
        ite_eq_right (by omega : n ≠ 0), sub_zero]
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
      rcases k with _ | k
      · simp
      · rw [LaurentSeries.coeff_simplePoleLaurent_natCast,
          LaurentSeries.coeff_simplePoleLaurent_natCast,
          ite_eq_right (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0),
          jNormalizedCoeff_succ, Function.comp_apply, eq_intCast, sub_zero]

/-- No modular fiction $q^{-1} + a q$ ($a \in \mathbb{Z}$) is a genus-zero principal modulus for
any modular subgroup $\Gamma$ with $\Gamma_0(N) \le \Gamma$. -/
theorem not_isGenusZeroPrincipalModulus_of_isModularFiction {c : ℕ → ℤ}
    (hc : IsModularFiction c) : ¬ IsGenusZeroPrincipalModulus c := by
  rintro ⟨hc0, N, Γ, hdisc, hN, hG0, _, _, D, F, e, hsc, hw, hFe, heCusp, hExp⟩
  let g : ℍ → ℂ := fun z ↦ F.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z))
  let h : ℍ → ℂ := fun z ↦
    Complex.exp (-2 * Real.pi * Complex.I * (z : ℂ)) +
      (c 1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))
  have hsum := Subgroup.CompactifiedQuotient.hasSum_laurentQExpansion D F
  rw [hsc, hw, hExp] at hsum
  have hev : ∀ᶠ z : ℍ in atImInfty, g z = h z := by
    filter_upwards [hsum] with z hz
    have hfin : HasSum (fun n : ℤ ↦
        (LaurentSeries.simplePoleLaurent (fun k ↦ (c k : ℂ))).coeff n *
          Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ n) (h z) := by
      have hsupp : Function.support (fun n : ℤ ↦
          (LaurentSeries.simplePoleLaurent (fun k ↦ (c k : ℂ))).coeff n *
            Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ n) ⊆ ({-1, 1} : Finset ℤ) := by
        intro n hn
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton] at hn ⊢
        by_contra hne
        push Not at hne
        apply hn
        rcases lt_or_ge n (-1) with hlt | hge
        · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt, zero_mul]
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
          rw [LaurentSeries.coeff_simplePoleLaurent_natCast]
          rcases k with _ | k
          · simp [hc0]
          · rw [hc (k + 1) (by omega), Int.cast_zero, zero_mul]
      have hsum_eq : ∑ n ∈ ({-1, 1} : Finset ℤ),
          (LaurentSeries.simplePoleLaurent (fun k ↦ (c k : ℂ))).coeff n *
            Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ n = h z := by
        rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
        have hq1 : Function.Periodic.qParam (1 : ℝ) (z : ℂ) =
            Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) := by
          rw [Function.Periodic.qParam, Complex.ofReal_one, div_one]
        have hqneg : (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) ^ (-1 : ℤ) =
            Complex.exp (-2 * Real.pi * Complex.I * (z : ℂ)) := by
          rw [zpow_neg_one, hq1, ← Complex.exp_neg]; congr 1; ring
        have hqpos : (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) ^ (1 : ℤ) =
            Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) := by
          rw [zpow_one, hq1]
        have heq1 : ((1 : ℕ) : ℤ) = (1 : ℤ) := rfl
        rw [LaurentSeries.coeff_simplePoleLaurent_neg_one, one_mul, hqneg,
          ← heq1, LaurentSeries.coeff_simplePoleLaurent_natCast, heq1, hqpos]
      rw [← hsum_eq]
      exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by_contra fun h0 ↦ hn (hsupp h0)
    have hg_eq : F.finitePart (Subgroup.CompactifiedQuotient.ofQuotient
        (Quotient.mk _ ((1 : PSL(2, ℝ))⁻¹ • z))) = g z := by simp [g]
    rw [hg_eq] at hz
    exact hz.unique hfin
  have hg_ne_inf (z : ℍ) :
      F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ (∞ : OnePoint ℂ) := by
    rw [hFe, ← heCusp]
    exact e.injective.ne (by simp)
  have hg_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    intro z
    have hmd_F : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℍ ↦
        F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ u))) z :=
      (F.mdifferentiable _).comp z
        ((Subgroup.CompactifiedQuotient.mdifferentiable_ofQuotient _).comp z
          (Subgroup.mdifferentiable_quotientMk Γ z))
    have hfp : ∀ u : ℍ, (g u : OnePoint ℂ) =
        F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ u)) :=
      fun u ↦ TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hg_ne_inf u)
    exact OnePoint.mdifferentiableAt_coe_comp_iff.mp (by simpa [Function.comp_def, hfp] using hmd_F)
  have hg_hol : DifferentiableOn ℂ (g ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hg_mdiff
  have hh_hol : DifferentiableOn ℂ (h ∘ ofComplex) {w : ℂ | 0 < w.im} := by
    intro w hw
    have hev_h : h ∘ ofComplex =ᶠ[𝓝 w] fun u : ℂ ↦
        Complex.exp (-2 * Real.pi * Complex.I * u) +
          (c 1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * u) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with u hu
      simp [h, ofComplex_apply_of_im_pos hu]
    have hdiff : DifferentiableAt ℂ (fun u : ℂ ↦
        Complex.exp (-2 * Real.pi * Complex.I * u) +
          (c 1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * u)) w := by fun_prop
    exact (hdiff.congr_of_eventuallyEq hev_h).differentiableWithinAt
  have hopenU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconnU : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hev
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hev.mono fun _ ↦ id)
  let w₀ : ℂ := ((max M 1 + 1 : ℝ) : ℂ) * Complex.I
  have hw₀_im : 0 < w₀.im := by
    simp [w₀]; linarith [le_max_right M 1]
  have heq_nhds : (g ∘ ofComplex) =ᶠ[𝓝 w₀] (h ∘ ofComplex) := by
    have hopenM : IsOpen {w : ℂ | max M 1 < w.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopenM.mem_nhds (by simp [w₀] : max M 1 < w₀.im)] with w hw
    have hw0 : 0 < w.im := lt_trans (by linarith [le_max_right M 1]) hw
    have hgeM : M ≤ (⟨w, hw0⟩ : ℍ).im := by
      change M ≤ w.im; linarith [le_max_left M 1]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw0]
    exact hM w.im hgeM ⟨w, hw0⟩ rfl
  have hgh_all : ∀ z : ℍ, g z = h z := by
    have heqOn := (hg_hol.analyticOnNhd hopenU).eqOn_of_preconnected_of_eventuallyEq
      (hh_hol.analyticOnNhd hopenU) hconnU hw₀_im heq_nhds
    intro z
    have hz := heqOn z.im_pos
    simpa [ofComplex_apply_of_im_pos z.im_pos] using hz
  let γ : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (1 : ℤ) else 0)
    else (if j = 0 then (N : ℤ) else 1), by rw [Matrix.det_fin_two]; simp⟩
  have hγ_mem : γ ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]; simp [γ]
  have hγ_Γ : sl2zToPSL2R γ ∈ Γ := hG0 ⟨γ, hγ_mem, rfl⟩
  have hinv (z : ℍ) : h (γ • z) = h z := by
    rw [← hgh_all, ← hgh_all]
    have horb : (sl2zToPSL2R γ) • z = γ • z := UpperHalfPlane.sl2zToPSL2R_smul γ z
    dsimp only [g]
    congr 2
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      ⟨⟨sl2zToPSL2R γ, hγ_Γ⟩, horb⟩)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < 2 * Real.pi / ((N : ℝ) ^ 2) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((Real.log (Real.exp (2 * Real.pi) + 2 * |(c 1 : ℝ)| + 1)) / (2 * Real.pi / (N : ℝ) ^ 2))
  let yk : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hyk_pos : 0 < yk := by positivity
  let zk : ℍ := ⟨((-(1 : ℝ) / (N : ℝ) : ℝ) : ℂ) + (yk : ℂ) * Complex.I, by
    simpa using hyk_pos⟩
  have hzk_im : zk.im = yk := by simp [zk]
  have re_neg_two_pi_I (z : ℍ) : (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)).re =
      2 * Real.pi * z.im := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) =
        (((2 * Real.pi : ℝ) : ℂ) * (-(Complex.I * (z : ℂ)))) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.neg_re, Complex.I_mul_re]
    simp [coe_im]
  have re_two_pi_I (z : ℍ) : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)).re =
      -2 * Real.pi * z.im := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) =
        (((2 * Real.pi : ℝ) : ℂ) * (Complex.I * (z : ℂ))) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.I_mul_re]
    simp only [coe_im]; ring
  have hzk_norm : ‖h zk‖ ≤ Real.exp (2 * Real.pi) + |(c 1 : ℝ)| := by
    have him_le : zk.im ≤ 1 := by
      rw [hzk_im]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) (by positivity)
    have him_pos : 0 < zk.im := zk.im_pos
    have hn1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (zk : ℂ))‖ =
        Real.exp (2 * Real.pi * zk.im) := by
      rw [Complex.norm_exp, re_neg_two_pi_I]
    have hn2 : ‖Complex.exp (2 * Real.pi * Complex.I * (zk : ℂ))‖ =
        Real.exp (-2 * Real.pi * zk.im) := by
      rw [Complex.norm_exp, re_two_pi_I]
    have hexp1 : Real.exp (2 * Real.pi * zk.im) ≤ Real.exp (2 * Real.pi) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp2 : Real.exp (-2 * Real.pi * zk.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    calc ‖h zk‖ ≤ ‖Complex.exp (-2 * Real.pi * Complex.I * (zk : ℂ))‖ +
          ‖(c 1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (zk : ℂ))‖ := norm_add_le _ _
      _ = Real.exp (2 * Real.pi * zk.im) + |(c 1 : ℝ)| * Real.exp (-2 * Real.pi * zk.im) := by
          rw [norm_mul, Complex.norm_intCast, hn1, hn2]
      _ ≤ Real.exp (2 * Real.pi) + |(c 1 : ℝ)| * 1 :=
          add_le_add hexp1 (mul_le_mul_of_nonneg_left hexp2 (abs_nonneg _))
      _ = Real.exp (2 * Real.pi) + |(c 1 : ℝ)| := by ring
  have hγzk_im : (γ • zk).im = ((k + 1 : ℕ) : ℝ) / ((N : ℝ) ^ 2) := by
    rw [ModularGroup.im_smul_eq_div_normSq]
    have hden : UpperHalfPlane.denom γ zk =
        (((N : ℝ) * yk : ℝ) : ℂ) * Complex.I := by
      rw [ModularGroup.denom_apply]
      have h10 : (γ 1 0 : ℂ) = (N : ℂ) := by simp [γ]
      have h11 : (γ 1 1 : ℂ) = 1 := by simp [γ]
      rw [h10, h11]
      simp only [zk]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hNne]; ring
    rw [hden, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one, hzk_im]
    dsimp only [yk]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hNR.ne', hk1]
  have hγzk_norm : Real.exp (2 * Real.pi * (γ • zk).im) - |(c 1 : ℝ)| ≤ ‖h (γ • zk)‖ := by
    have hn1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((γ • zk : ℍ) : ℂ))‖ =
        Real.exp (2 * Real.pi * (γ • zk).im) := by
      rw [Complex.norm_exp, re_neg_two_pi_I]
    have hn2 : ‖Complex.exp (2 * Real.pi * Complex.I * ((γ • zk : ℍ) : ℂ))‖ =
        Real.exp (-2 * Real.pi * (γ • zk).im) := by
      rw [Complex.norm_exp, re_two_pi_I]
    have hrev := norm_sub_norm_le
      (Complex.exp (-2 * Real.pi * Complex.I * ((γ • zk : ℍ) : ℂ)))
      (-((c 1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((γ • zk : ℍ) : ℂ))))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_intCast, hn1, hn2] at hrev
    have hle1 : Real.exp (-2 * Real.pi * (γ • zk).im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, (γ • zk).im_pos])
    have habs_nn : 0 ≤ |(c 1 : ℝ)| := abs_nonneg _
    have hmul_le : |(c 1 : ℝ)| * Real.exp (-2 * Real.pi * (γ • zk).im) ≤ |(c 1 : ℝ)| := by
      nlinarith
    linarith
  have hexp_gt : Real.exp (2 * Real.pi) + 2 * |(c 1 : ℝ)| + 1 <
      Real.exp (2 * Real.pi * (γ • zk).im) := by
    rw [hγzk_im]
    have harg : Real.log (Real.exp (2 * Real.pi) + 2 * |(c 1 : ℝ)| + 1) <
        2 * Real.pi * (((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) := by
      have hk' := (div_lt_iff₀ hstep_pos).mp hk
      have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : (k : ℝ) * (2 * Real.pi / (N : ℝ) ^ 2) <
          ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_right hlt hstep_pos
      linarith [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ) ^ 2) =
        2 * Real.pi * (((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) by ring]
    have hpos_arg : 0 < Real.exp (2 * Real.pi) + 2 * |(c 1 : ℝ)| + 1 := by
      have := Real.exp_pos (2 * Real.pi); have := abs_nonneg (c 1 : ℝ); linarith
    simpa [Real.exp_log hpos_arg] using Real.exp_lt_exp.mpr harg
  rw [hinv zk] at hγzk_norm
  linarith

/-- **Norton's Conjecture (unrestricted integral replicability)** (Norton 1984; Conway–Norton
1979): a normalized integral $q$-series $f(q) = q^{-1} + \sum_{k=1}^\infty c_k q^k$ ($c_0 = 0$)
is replicable if and only if it is either a modular fiction $q^{-1} + a q$ ($a \in \mathbb{Z}$)
or the $q$-expansion of a genus-zero principal modulus for a discrete subgroup
$\Gamma_0(N) \le \Gamma \le N_{\mathrm{PSL}_2(\mathbb{R})}(\Gamma_0(N))$ commensurable with
$\mathrm{PSL}_2(\mathbb{Z})$. -/
def NortonReplicabilityConjecture : Prop :=
  ∀ c : ℕ → ℤ, c 0 = 0 →
    (IsReplicable ((Int.cast : ℤ → ℚ) ∘ c) ↔
      IsModularFiction c ∨ IsGenusZeroPrincipalModulus c)

/-- Explicit defining characterization of `ModularForm.NortonReplicabilityConjecture`. -/
theorem nortonReplicabilityConjecture_def :
    NortonReplicabilityConjecture ↔
      ∀ c : ℕ → ℤ, c 0 = 0 →
        (IsReplicable ((Int.cast : ℤ → ℚ) ∘ c) ↔
          IsModularFiction c ∨ IsGenusZeroPrincipalModulus c) := Iff.rfl

/-- **Norton's Conjecture (finite-order integral replicability)**: a normalized integral
$q$-series $f(q) = q^{-1} + \sum_{k=1}^\infty c_k q^k$ ($c_0 = 0$) is replicable with finitely
many distinct replicates if and only if it is either one of the three unit modular fictions
$q^{-1} + a q$ ($a \in \{0, -1, 1\}$) or a genus-zero principal modulus. -/
def NortonFiniteOrderConjecture : Prop :=
  ∀ c : ℕ → ℤ, c 0 = 0 →
    ((IsReplicable ((Int.cast : ℤ → ℚ) ∘ c) ∧
        (Set.range fun k : ℕ+ ↦ replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) k.val).Finite) ↔
      IsIntegralUnitModularFiction c ∨ IsGenusZeroPrincipalModulus c)

/-- Explicit defining characterization of `ModularForm.NortonFiniteOrderConjecture`. -/
theorem nortonFiniteOrderConjecture_def :
    NortonFiniteOrderConjecture ↔
      ∀ c : ℕ → ℤ, c 0 = 0 →
        ((IsReplicable ((Int.cast : ℤ → ℚ) ∘ c) ∧
            (Set.range fun k : ℕ+ ↦ replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) k.val).Finite) ↔
          IsIntegralUnitModularFiction c ∨ IsGenusZeroPrincipalModulus c) := Iff.rfl

end NortonConjecture

end ModularForm
