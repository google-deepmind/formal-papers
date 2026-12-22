module

public import PaperLib.AlgebraicGeometry.Enumerative.QuantumKTheory.RatFuncPolarization
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.Algebra.Polynomial.PartialFractions
import TauCeti.RingTheory.Derivation.Basic

/-!
# Polar Constant Terms, Iterated-Derivative Numerators, and Ratio Partial Fractions on `RatFunc`

This module develops the formal derivation on `RatFunc K`, localization into `LaurentSeries K`
around a nonzero pole $a \in K^\times$ in the parameter $T = 1 - a^{-1} X$, the $K$-linear polar
constant term operator `RatFunc.polarConstTerm`, partial-fraction characterization of nonzero poles
modulo Laurent polynomials, inversion antisymmetry under $X \mapsto X^{-1}$, characteristic-zero
iterated-derivative formulas, multivariate variable-splitting for `FractionRing (MvPolynomial σ K)`,
and the universal three-factor algebraic partial-fraction identity.

## Main declarations

- `RatFunc.derivation`, `RatFunc.derivation_algebraMap`, `RatFunc.derivation_div`,
  `RatFunc.derivation_inv`, `RatFunc.derivation_pow`: canonical $K$-derivation on `RatFunc K`
  extending `Polynomial.derivative'`.
- `RatFunc.poleLaurentHom`, `RatFunc.polarConstTerm`, `RatFunc.polarConstTerm_one_sub_zpow`,
  `RatFunc.polarConstTerm_eq_sum_neg_coeff`, `RatFunc.polarConstTerm_div_one_sub_pow_of_deg_lt`,
  `RatFunc.polarConstTerm_div_one_sub`: localization at $a \ne 0$ and polar constant term API.
- `RatFunc.existsUnique_pfd_nonzero_poles`, `RatFunc.polarConstTerm_eq_eval_zero_of_pfd`:
  partial-fraction existence, uniqueness, and constant-term extraction at nonzero poles.
- `RatFunc.invXAlgEquiv`, `RatFunc.polarConstTerm_invX`, `RatFunc.polarConstTerm_invX_one`:
  characteristic-free inversion antisymmetry under $X \mapsto X^{-1}$.
- `RatFunc.rescale_algebraMap`, `RatFunc.evalAt`, `RatFunc.polarConstTerm_div_one_sub_pow_eq_deriv`,
  `RatFunc.pfd_num_eq_sum_iteratedDeriv`: regular-point evaluation and characteristic-zero
  iterated-derivative formulas for higher-order polar constant terms and PFD numerators.
- `RatFunc.mvRatFuncEquivRatFunc`, `RatFunc.pfdThreeLeft`, `RatFunc.pfdThreeRight`,
  `RatFunc.inv_mul_three_one_sub_div_eq_add`, `RatFunc.exists_adjoin_three_factor_pfd`:
  multivariate rational function variable-splitting isomorphism and three-factor ratio PFD.
- `RatFunc.polarConstTerm_one_inv_one_sub_X_rat`, `RatFunc.polarConstTerm_one_one_rat`,
  `RatFunc.polarConstTerm_two_inv_one_sub_half_X_rat`, `RatFunc.polarConstTerm_invX_witness_rat`,
  `RatFunc.not_exists_adjoin_three_factor_pfd_zero_zero_one_rat`: concrete witnesses over `ℚ`.

## References

* Guoce Xin, Chen Zhang, Yue Zhou, Yueming Zhong, *The constant term algebra of type $A$: the
  Structure*, arXiv:2209.15495 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LaurentPolynomial LaurentSeries PowerSeries Polynomial nonZeroDivisors

namespace RatFunc

open PaperLib.RatFunc

/-! ### Section 1: Formal derivation on `RatFunc K` -/

section Derivation

variable (K : Type*) [Field K]

/-- The canonical formal $K$-derivation $d/dX$ on `RatFunc K`, extending `Polynomial.derivative'`
from $K[X]$ to its fraction field via `Derivation.extendOfIsLocalization`. -/
noncomputable def derivation : Derivation K (RatFunc K) (RatFunc K) :=
  ((Algebra.linearMap K[X] (RatFunc K)).compDer
    (Polynomial.derivative' : Derivation K K[X] K[X])).extendOfIsLocalization K[X]⁰

/-- Definitional unfolding of `RatFunc.derivation`. -/
theorem derivation_def : derivation K = ((Algebra.linearMap K[X] (RatFunc K)).compDer
    (Polynomial.derivative' : Derivation K K[X] K[X])).extendOfIsLocalization K[X]⁰ := rfl

variable {K}

@[simp, grind =] theorem derivation_algebraMap (p : K[X]) :
    derivation K (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative p) := by
  rw [derivation_def, Derivation.extendOfIsLocalization_algebraMap]; rfl

@[simp, grind =] theorem derivation_C (c : K) : derivation K (C c) = 0 := by
  rw [← algebraMap_eq_C, Derivation.map_algebraMap]

@[simp, grind =] theorem derivation_X : derivation K (X : RatFunc K) = 1 := by
  rw [← algebraMap_X, derivation_algebraMap, Polynomial.derivative_X, map_one]

/-- Quotient rule for `RatFunc.derivation`. -/
@[grind =] theorem derivation_div (f g : RatFunc K) :
    derivation K (f / g) = (derivation K f * g - f * derivation K g) / g ^ 2 := by
  have h := (derivation K).leibniz_div f g
  simp only [smul_eq_mul] at h
  rw [h, div_eq_mul_inv, inv_pow]; ring

/-- Reciprocal rule for `RatFunc.derivation`. -/
@[simp, grind =] theorem derivation_inv (f : RatFunc K) :
    derivation K f⁻¹ = -(derivation K f / f ^ 2) := by
  have h := (derivation K).leibniz_inv f
  simp only [smul_eq_mul] at h
  rw [h, div_eq_mul_inv, inv_pow]; ring

/-- Power rule for `RatFunc.derivation`. -/
@[grind =] theorem derivation_pow (f : RatFunc K) (n : ℕ) :
    derivation K (f ^ n) = (n : RatFunc K) * f ^ (n - 1) * derivation K f := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_assoc]

end Derivation

/-! ### Section 2: Localization at a nonzero pole and the polar constant term operator -/

section PoleLocalization

open HahnSeries (single ofPowerSeries ofPowerSeries_apply ofPowerSeries_injective C_mul_eq_smul)
open Polynomial (eval₂RingHom)

variable {K : Type*} [Field K]

/-- Polynomial endomorphism $p(X) \mapsto p(a (1 - X))$ for $a \in K$. -/
noncomputable def polePolyHom (a : K) : K[X] →+* K[X] :=
  eval₂RingHom Polynomial.C (Polynomial.C a * (1 - Polynomial.X))

private lemma comp_pole_inv {a : K} (ha : a ≠ 0) (A : K[X]) :
    (A.comp (Polynomial.C a * (1 - Polynomial.X))).comp
      (1 - Polynomial.C a⁻¹ * Polynomial.X) = A := by
  rw [Polynomial.comp_assoc]
  have hid : (Polynomial.C a * (1 - Polynomial.X)).comp
      (1 - Polynomial.C a⁻¹ * Polynomial.X) = Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp]
    rw [show Polynomial.C a * (1 - (1 - Polynomial.C a⁻¹ * Polynomial.X)) =
      Polynomial.C (a * a⁻¹) * Polynomial.X by rw [map_mul]; ring,
      mul_inv_cancel₀ ha, map_one, one_mul]
  rw [hid, Polynomial.comp_X]

private lemma natDegree_comp_pole_lt (a : K) {A : K[X]} (hA : A ≠ 0) {q : ℕ}
    (hdeg : A.degree < (q : WithBot ℕ)) :
    (A.comp (Polynomial.C a * (1 - Polynomial.X))).natDegree < q := by
  have hA_nat : A.natDegree < q :=
    WithBot.coe_lt_coe.mp (by rwa [Polynomial.degree_eq_natDegree hA] at hdeg)
  have hlin : (Polynomial.C a * (1 - Polynomial.X)).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans <| by
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans (by nlinarith)) hA_nat

private lemma polePolyHom_injective {a : K} (ha : a ≠ 0) :
    Function.Injective (polePolyHom a) :=
  Function.LeftInverse.injective
    (g := fun p ↦ p.comp (1 - Polynomial.C a⁻¹ * Polynomial.X)) fun p ↦ comp_pole_inv ha p

/-- For nonzero $a$ and $p \ne 0$, $p(a(1 - X))$ is nonzero in `LaurentSeries K`. -/
theorem coe_polePolyHom_ne_zero {a : K} (ha : a ≠ 0) {p : K[X]} (hp : p ≠ 0) :
    (((polePolyHom a p : K[X]) : PowerSeries K) : LaurentSeries K) ≠ 0 :=
  (map_ne_zero_iff (ofPowerSeries ℤ K) ofPowerSeries_injective).mpr <| by
    simpa [Polynomial.coe_eq_zero_iff] using fun h0 ↦
      hp (polePolyHom_injective ha (h0.trans (map_zero _).symm))

/-- Localization ring homomorphism `RatFunc K →+* LaurentSeries K` expanding around a nonzero
pole $X = a$ ($a \ne 0$) in powers of $T = 1 - a^{-1} X = \mathrm{single}\,1\,1$. -/
noncomputable def poleLaurentHom (a : K) (ha : a ≠ 0) : RatFunc K →+* LaurentSeries K :=
  IsLocalization.lift (M := K[X]⁰)
    (g := ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).comp (polePolyHom a))
    fun ⟨_, hp⟩ ↦ isUnit_iff_ne_zero.mpr (coe_polePolyHom_ne_zero ha (nonZeroDivisors.ne_zero hp))

/-- Definitional unfolding of `RatFunc.poleLaurentHom`. -/
theorem poleLaurentHom_def (a : K) (ha : a ≠ 0) :
    poleLaurentHom a ha = IsLocalization.lift (M := K[X]⁰)
      (g := ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).comp (polePolyHom a))
      fun ⟨_, hp⟩ ↦
        isUnit_iff_ne_zero.mpr (coe_polePolyHom_ne_zero ha (nonZeroDivisors.ne_zero hp)) := rfl

@[simp, grind =] theorem poleLaurentHom_algebraMap (a : K) (ha : a ≠ 0) (p : K[X]) :
    poleLaurentHom a ha (algebraMap K[X] (RatFunc K) p) =
      (((p.comp (Polynomial.C a * (1 - Polynomial.X)) : K[X]) : K⟦X⟧) : K⸨X⸩) := by
  rw [poleLaurentHom_def, IsLocalization.lift_eq]; rfl

/-- Evaluation of `poleLaurentHom a ha` on a quotient $p / g$ of polynomials. -/
theorem poleLaurentHom_div (a : K) (ha : a ≠ 0) (p g : K[X]) :
    poleLaurentHom a ha (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) g) =
      ((((p.comp (Polynomial.C a * (1 - Polynomial.X)) : K[X]) : K⟦X⟧) : K⸨X⸩)) /
        ((((g.comp (Polynomial.C a * (1 - Polynomial.X)) : K[X]) : K⟦X⟧) : K⸨X⸩)) := by
  rw [map_div₀, poleLaurentHom_algebraMap, poleLaurentHom_algebraMap]

@[simp, grind =] theorem poleLaurentHom_C (a : K) (ha : a ≠ 0) (r : K) :
    poleLaurentHom a ha (C r) = HahnSeries.C r := by
  rw [← algebraMap_C, poleLaurentHom_algebraMap]; simp

@[simp, grind =] theorem poleLaurentHom_smul (a : K) (ha : a ≠ 0) (r : K) (f : RatFunc K) :
    poleLaurentHom a ha (r • f) = r • poleLaurentHom a ha f := by
  rw [smul_eq_C_mul, map_mul, poleLaurentHom_C, C_mul_eq_smul]

@[simp, grind =] theorem poleLaurentHom_X (a : K) (ha : a ≠ 0) :
    poleLaurentHom a ha X = a • (1 - single (1 : ℤ) (1 : K)) := by
  rw [← algebraMap_X, poleLaurentHom_algebraMap, Polynomial.X_comp]; simp

/-- `poleLaurentHom a ha` maps $1 - a^{-1} X$ to the uniformizer $T = \mathrm{single}\; 1\; 1$. -/
@[grind =] theorem poleLaurentHom_one_sub_inv_mul_X (a : K) (ha : a ≠ 0) :
    poleLaurentHom a ha (1 - C a⁻¹ * X) = single (1 : ℤ) (1 : K) := by
  rw [map_sub, map_one, map_mul, poleLaurentHom_C, poleLaurentHom_X, C_mul_eq_smul, smul_smul,
    inv_mul_cancel₀ ha, one_smul, sub_sub_cancel]

private lemma constantCoeff_comp_pole (a : K) (p : K[X]) :
    PowerSeries.constantCoeff ((p.comp (Polynomial.C a * (1 - Polynomial.X)) : K[X]) : K⟦X⟧) =
      p.eval a := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp

/-- Any rational function $p / g$ with $g(a) \ne 0$ maps under `poleLaurentHom a ha` into
`PowerSeries K ⊆ LaurentSeries K` with constant coefficient $p(a) / g(a)$. -/
theorem poleLaurentHom_div_mem_powerSeries {a : K} (ha : a ≠ 0) (p : K[X]) {g : K[X]}
    (hg : g.eval a ≠ 0) :
    ∃ s : PowerSeries K,
      (s : LaurentSeries K) =
        poleLaurentHom a ha (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) g) ∧
      PowerSeries.constantCoeff s = p.eval a / g.eval a := by
  have hg_unit : IsUnit ((g.comp (Polynomial.C a * (1 - Polynomial.X)) : K[X]) : K⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (by rw [constantCoeff_comp_pole]; exact hg))
  obtain ⟨u, hu⟩ := hg_unit
  refine ⟨((p.comp (Polynomial.C a * (1 - Polynomial.X)) : K[X]) : K⟦X⟧) * ↑u⁻¹, ?_, ?_⟩
  · have hu_ne : ((u : K⟦X⟧) : K⸨X⸩) ≠ 0 :=
      (map_ne_zero_iff (ofPowerSeries ℤ K) ofPowerSeries_injective).mpr u.ne_zero
    rw [poleLaurentHom_div, PowerSeries.coe_mul, ← hu, eq_div_iff hu_ne, mul_assoc,
      ← PowerSeries.coe_mul, Units.inv_mul, PowerSeries.coe_one, mul_one]
  · rw [map_mul, constantCoeff_comp_pole, div_eq_mul_inv]
    exact congrArg _ <| eq_inv_of_mul_eq_one_right <| by
      rw [← constantCoeff_comp_pole a g, ← hu, ← map_mul, Units.mul_inv, map_one]

/-- Every Laurent polynomial $L \in K[X, X^{-1}] \subseteq K(X)$ maps under `poleLaurentHom a ha`
into `PowerSeries K`. -/
theorem poleLaurentHom_mem_powerSeries_of_mem_laurentPoly {a : K} (ha : a ≠ 0) {L : RatFunc K}
    (hL : L ∈ laurentPolySubmodule K) :
    ∃ s : PowerSeries K, (s : LaurentSeries K) = poleLaurentHom a ha L := by
  obtain ⟨n, p, rfl⟩ := mem_laurentPolySubmodule_iff_exists_div_X_pow.mp hL
  obtain ⟨s, hs, -⟩ := poleLaurentHom_div_mem_powerSeries ha p
    (g := (Polynomial.X : K[X]) ^ n) (by simp [pow_ne_zero n ha])
  exact ⟨s, hs⟩

/-- The $K$-linear **polar constant term** operator at $a \in K^\times$, mapping $f \in K(X)$ to
$[T^{-1}](\iota_a(f) \cdot (1 - T)^{-1})$ in `LaurentSeries K`. -/
noncomputable def polarConstTerm (a : K) (ha : a ≠ 0) : RatFunc K →ₗ[K] K where
  toFun f := (poleLaurentHom a ha f * (1 - single (1 : ℤ) (1 : K))⁻¹).coeff (-1)
  map_add' f g := by simp [add_mul]
  map_smul' r f := by simp [poleLaurentHom_smul, smul_mul_assoc]

/-- Definitional formula for `RatFunc.polarConstTerm`. -/
theorem polarConstTerm_def (a : K) (ha : a ≠ 0) (f : RatFunc K) :
    polarConstTerm a ha f =
      (poleLaurentHom a ha f * (1 - single (1 : ℤ) (1 : K))⁻¹).coeff (-1) := rfl

variable (K) in
private noncomputable def geomPowerSeries : PowerSeries K := PowerSeries.mk fun _ ↦ (1 : K)

private lemma inv_one_sub_single_eq_coe_geomPowerSeries :
    (1 - single (1 : ℤ) (1 : K))⁻¹ = ((geomPowerSeries K : K⟦X⟧) : K⸨X⸩) := by
  have hmul : (1 - PowerSeries.X : PowerSeries K) * geomPowerSeries K = 1 := by
    ext n; rcases n with _ | n <;> simp [geomPowerSeries, sub_mul, PowerSeries.coeff_succ_X_mul]
  rw [show (1 - single (1 : ℤ) (1 : K)) = ((1 - PowerSeries.X : K⟦X⟧) : K⸨X⸩) by simp]
  exact inv_eq_of_mul_eq_one_right (by rw [← PowerSeries.coe_mul, hmul, PowerSeries.coe_one])

private lemma coeff_inv_one_sub_single (m : ℤ) :
    ((1 - single (1 : ℤ) (1 : K))⁻¹).coeff m = if 0 ≤ m then 1 else 0 := by
  rw [inv_one_sub_single_eq_coe_geomPowerSeries]
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm; simp [geomPowerSeries]
  · simp only [hm, ↓reduceIte, ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ ↦ hm (hn ▸ Nat.cast_nonneg n)

private lemma coeff_neg_one_mul_inv_one_sub_of_coe (s : PowerSeries K) :
    ((s : LaurentSeries K) * (1 - single (1 : ℤ) (1 : K))⁻¹).coeff (-1) = 0 := by
  rw [inv_one_sub_single_eq_coe_geomPowerSeries, ← PowerSeries.coe_mul, ofPowerSeries_apply,
    HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩; simp only [Nat.castOrderEmbedding_apply] at hn; omega

/-- If $\iota_a(f)$ lies in `PowerSeries K`, then `polarConstTerm a ha f = 0`. -/
theorem polarConstTerm_eq_zero_of_mem_powerSeries {a : K} (ha : a ≠ 0) {f : RatFunc K}
    (hf : ∃ s : PowerSeries K, (s : LaurentSeries K) = poleLaurentHom a ha f) :
    polarConstTerm a ha f = 0 := by
  obtain ⟨s, hs⟩ := hf; rw [polarConstTerm_def, ← hs, coeff_neg_one_mul_inv_one_sub_of_coe]

/-- Every Laurent polynomial $f \in K[X, X^{-1}]$ has zero polar constant term at $a \ne 0$. -/
theorem polarConstTerm_eq_zero_of_mem_laurentPoly {a : K} (ha : a ≠ 0) {f : RatFunc K}
    (hf : f ∈ laurentPolySubmodule K) : polarConstTerm a ha f = 0 :=
  polarConstTerm_eq_zero_of_mem_powerSeries ha
    (poleLaurentHom_mem_powerSeries_of_mem_laurentPoly ha hf)

/-- Any fraction $p / g$ regular at $a$ ($g(a) \ne 0$) has zero polar constant term at $a$. -/
theorem polarConstTerm_div_eq_zero_of_eval_ne_zero {a : K} (ha : a ≠ 0) (p : K[X]) {g : K[X]}
    (hg : g.eval a ≠ 0) :
    polarConstTerm a ha (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) g) = 0 :=
  let ⟨s, hs, _⟩ := poleLaurentHom_div_mem_powerSeries ha p hg
  polarConstTerm_eq_zero_of_mem_powerSeries ha ⟨s, hs⟩

/-- On integer powers of $1 - a^{-1} X$, `polarConstTerm a ha` evaluates to $1$ for $k < 0$ and
$0$ for $k \ge 0$. -/
@[grind =] theorem polarConstTerm_one_sub_zpow (a : K) (ha : a ≠ 0) (k : ℤ) :
    polarConstTerm a ha ((1 - C a⁻¹ * X) ^ k) = if k < 0 then 1 else 0 := by
  rw [polarConstTerm_def, map_zpow₀, poleLaurentHom_one_sub_inv_mul_X, ← single_zpow,
    HahnSeries.coeff_single_mul, one_mul, coeff_inv_one_sub_single]
  split_ifs <;> first | rfl | omega

/-- Finite-sum formula for `polarConstTerm`: if $\iota_a(f)$ has pole order at most $q$, then
`polarConstTerm a ha f` equals the sum of its Laurent coefficients in $[-q, 0)$. -/
theorem polarConstTerm_eq_sum_neg_coeff {a : K} (ha : a ≠ 0) {f : RatFunc K} {q : ℕ}
    (hq : ∀ k : ℤ, k < -(q : ℤ) → (poleLaurentHom a ha f).coeff k = 0) :
    polarConstTerm a ha f = ∑ k ∈ Finset.Ico (-(q : ℤ)) 0, (poleLaurentHom a ha f).coeff k := by
  let F : LaurentSeries K := poleLaurentHom a ha f
  let P : LaurentSeries K := ∑ k ∈ Finset.Ico (-(q : ℤ)) 0, single k (F.coeff k)
  let R : LaurentSeries K := F - P
  have hR_neg : ∀ k : ℤ, k < 0 → R.coeff k = 0 := fun k hk ↦ by
    simp only [R, P, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    by_cases hkq : -(q : ℤ) ≤ k
    · have hmem : k ∈ Finset.Ico (-(q : ℤ)) 0 := Finset.mem_Ico.mpr ⟨hkq, hk⟩
      rw [Finset.sum_eq_single k (fun j _ hj ↦ HahnSeries.coeff_single_of_ne hj.symm)
        (fun h ↦ absurd hmem h), HahnSeries.coeff_single_same, sub_self]
    · rw [hq k (by omega), Finset.sum_eq_zero fun j hj ↦
        HahnSeries.coeff_single_of_ne (by have := (Finset.mem_Ico.mp hj).1; omega), sub_zero]
  let sR : PowerSeries K := PowerSeries.mk fun n ↦ R.coeff n
  have hsR : (sR : LaurentSeries K) = R := by
    ext m
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm; simp [sR]
    · rw [hR_neg m (by omega), ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, rfl⟩; exact hm (Nat.cast_nonneg n)
  have hF : poleLaurentHom a ha f = P + (sR : LaurentSeries K) := by
    rw [hsR]; exact (add_sub_cancel P F).symm
  conv_lhs => rw [polarConstTerm_def, hF]
  rw [add_mul, HahnSeries.coeff_add, coeff_neg_one_mul_inv_one_sub_of_coe, add_zero]
  simp only [P, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : 0 ≤ -1 - k := by have := (Finset.mem_Ico.mp hk).2; omega
  rw [HahnSeries.coeff_single_mul, coeff_inv_one_sub_single, ite_eq_left hk0, mul_one]

/-- For $A \in K[X]$ with $\deg(A) < q$, $\mathrm{polarConstTerm}_a(A(X) / (1 - a^{-1} X)^q) =
A(0)$. -/
theorem polarConstTerm_div_one_sub_pow_of_deg_lt {a : K} (ha : a ≠ 0) {A : K[X]} {q : ℕ}
    (hdeg : A.degree < (q : WithBot ℕ)) :
    polarConstTerm a ha (algebraMap K[X] (RatFunc K) A / (1 - C a⁻¹ * X) ^ q) = A.eval 0 := by
  by_cases hA : A = 0
  · subst hA; simp
  let B : K[X] := A.comp (Polynomial.C a * (1 - Polynomial.X))
  have hB_sum : B = ∑ j ∈ Finset.range q, Polynomial.C (B.coeff j) * Polynomial.X ^ j := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' B q (natDegree_comp_pole_lt a hA hdeg)
  have hdiv : algebraMap K[X] (RatFunc K) A / (1 - C a⁻¹ * X) ^ q =
      ∑ j ∈ Finset.range q, B.coeff j • (1 - C a⁻¹ * X) ^ ((j : ℤ) - (q : ℤ)) := by
    have hY_ne : (1 - C a⁻¹ * X : RatFunc K) ≠ 0 := fun h0 ↦ by
      have hp : (1 - Polynomial.C a⁻¹ * Polynomial.X : K[X]) = 0 :=
        (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp
          (by simpa [algebraMap_C, algebraMap_X] using h0)
      simpa using congrArg (fun p : K[X] ↦ p.coeff 0) hp
    conv_lhs => rw [← comp_pole_inv ha A, show A.comp _ = B from rfl, hB_sum]
    rw [Polynomial.sum_comp, map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      map_mul, map_pow, map_sub, map_one, algebraMap_C, algebraMap_X]
    rw [smul_eq_C_mul, mul_assoc, ← div_eq_mul_inv, zpow_sub₀ hY_ne, zpow_natCast, zpow_natCast]
  rw [hdiv, map_sum]
  have hsum : (∑ j ∈ Finset.range q,
      polarConstTerm a ha (B.coeff j • (1 - C a⁻¹ * X) ^ ((j : ℤ) - (q : ℤ)))) =
        ∑ j ∈ Finset.range q, B.coeff j :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjq : (j : ℤ) - (q : ℤ) < 0 := by have := Finset.mem_range.mp hj; omega
      rw [LinearMap.map_smul, polarConstTerm_one_sub_zpow, ite_eq_left hjq, smul_eq_mul, mul_one]
  rw [hsum]
  have hB1 : B.eval 1 = ∑ j ∈ Finset.range q, B.coeff j := by
    conv_lhs => rw [hB_sum]
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.coe_evalRingHom]
  rw [← hB1]; dsimp [B]; rw [Polynomial.eval_comp]; simp

/-- Simple-pole formula: if $g = p / h$ with $h(a) \ne 0$, then
$\mathrm{polarConstTerm}_a(g / (1 - a^{-1} X)) = p(a) / h(a)$. -/
theorem polarConstTerm_div_one_sub {a : K} (ha : a ≠ 0) (p : K[X]) {h : K[X]}
    (hh : h.eval a ≠ 0) :
    polarConstTerm a ha
        ((algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) h) / (1 - C a⁻¹ * X)) =
      p.eval a / h.eval a := by
  let g : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) h
  let c : K := p.eval a / h.eval a
  obtain ⟨s, hs, hc⟩ := poleLaurentHom_div_mem_powerSeries ha p hh
  obtain ⟨s₁, hs₁⟩ : PowerSeries.X ∣ (s - PowerSeries.C c) := by
    rw [PowerSeries.X_dvd_iff, map_sub, hc, PowerSeries.constantCoeff_C, sub_self]
  have hrem : polarConstTerm a ha ((g - C c) / (1 - C a⁻¹ * X)) = 0 := by
    refine polarConstTerm_eq_zero_of_mem_powerSeries ha ⟨s₁, ?_⟩
    have hX_ne : (single (1 : ℤ) (1 : K) : LaurentSeries K) ≠ 0 := by simp
    rw [map_div₀, map_sub, ← hs, poleLaurentHom_C, poleLaurentHom_one_sub_inv_mul_X,
      eq_div_iff hX_ne, show (s : K⸨X⸩) - HahnSeries.C c = ((s - PowerSeries.C c : K⟦X⟧) : K⸨X⸩)
        by simp, hs₁, PowerSeries.coe_mul, PowerSeries.coe_X, mul_comm]
  have hlin : g / (1 - C a⁻¹ * X) =
      (g - C c) / (1 - C a⁻¹ * X) + c • (1 - C a⁻¹ * X) ^ (-1 : ℤ) := by
    rw [smul_eq_C_mul, zpow_neg_one, ← div_eq_mul_inv, sub_div, sub_add_cancel]
  rw [show (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) h) = g from rfl,
    hlin, map_add, hrem, zero_add, LinearMap.map_smul, polarConstTerm_one_sub_zpow,
    ite_eq_left (by omega : (-1 : ℤ) < 0), smul_eq_mul, mul_one]

end PoleLocalization

/-! ### Section 3: Partial fraction characterization of nonzero poles -/

section PartialFractions

variable {K : Type*} [Field K]

private lemma degree_one_sub_C_mul_X {c : K} (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X).degree = 1 := by
  have hfac : (1 - Polynomial.C c * Polynomial.X : K[X]) =
      Polynomial.C (-c) * (Polynomial.X - Polynomial.C c⁻¹) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hc]
    simp only [map_neg, map_one]; ring
  rw [hfac, Polynomial.degree_C_mul (neg_ne_zero.mpr hc), Polynomial.degree_X_sub_C]

private lemma isCoprime_X_sub_C_of_ne {c₁ c₂ : K} (h : c₁ ≠ c₂) :
    IsCoprime (Polynomial.X - Polynomial.C c₁) (Polynomial.X - Polynomial.C c₂) :=
  ⟨Polynomial.C (c₂ - c₁)⁻¹, -Polynomial.C (c₂ - c₁)⁻¹, by
    have hsub : (Polynomial.X - Polynomial.C c₁) - (Polynomial.X - Polynomial.C c₂) =
        Polynomial.C (c₂ - c₁) := by rw [map_sub]; ring
    calc Polynomial.C (c₂ - c₁)⁻¹ * (Polynomial.X - Polynomial.C c₁) +
          -Polynomial.C (c₂ - c₁)⁻¹ * (Polynomial.X - Polynomial.C c₂)
        = Polynomial.C (c₂ - c₁)⁻¹ *
            ((Polynomial.X - Polynomial.C c₁) - (Polynomial.X - Polynomial.C c₂)) := by ring
      _ = 1 := by rw [hsub, ← Polynomial.C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one]⟩

private lemma pfd_term_mem_reducedSubmodule {a : K} (ha : a ≠ 0) {q : ℕ} {A : K[X]}
    (hdeg : A.degree < (q : WithBot ℕ)) :
    algebraMap K[X] (RatFunc K) A / (1 - C a⁻¹ * X) ^ q ∈ reducedSubmodule K := by
  rw [mem_reducedSubmodule_iff_exists_degree_lt]
  refine ⟨A, (1 - Polynomial.C a⁻¹ * Polynomial.X) ^ q, ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]; simp
  · rwa [Polynomial.degree_pow, degree_one_sub_C_mul_X (inv_ne_zero ha), nsmul_one]
  · simp [algebraMap_C, algebraMap_X]

/-- **Partial fraction existence and uniqueness for nonzero poles modulo Laurent polynomials**:
given pairwise distinct nonzero poles $a_r \in K^\times$ ($r \in s$), multiplicities
$q_r \in \mathbb{N}$, and $L_0 \in K[X, X^{-1}]$, there exist unique $L_1 \in K[X, X^{-1}]$ and
$A : \iota \to K[X]$ (supported on $s$ with $\deg(A_r) < q_r$) decomposing
$L_0 / \prod_{r \in s} (1 - a_r^{-1} X)^{q_r}$. -/
theorem existsUnique_pfd_nonzero_poles {ι : Type*} (s : Finset ι) {a : ι → K}
    (ha : ∀ r ∈ s, a r ≠ 0) (hdist : Set.Pairwise (s : Set ι) fun r₁ r₂ ↦ a r₁ ≠ a r₂)
    (q : ι → ℕ) {L₀ : RatFunc K} (hL₀ : L₀ ∈ laurentPolySubmodule K) :
    ∃! p : RatFunc K × (ι → K[X]),
      p.1 ∈ laurentPolySubmodule K ∧
      (∀ r ∉ s, p.2 r = 0) ∧
      (∀ r ∈ s, (p.2 r).degree < (q r : WithBot ℕ)) ∧
      L₀ / ∏ r ∈ s, (1 - C (a r)⁻¹ * X) ^ q r =
        p.1 + ∑ r ∈ s, algebraMap K[X] (RatFunc K) (p.2 r) / (1 - C (a r)⁻¹ * X) ^ q r := by
  classical
  let M : ι → K[X] := fun r ↦ (Polynomial.X - Polynomial.C (a r)) ^ q r
  have hM_monic : ∀ r ∈ s, (M r).Monic := fun r _ ↦ (Polynomial.monic_X_sub_C (a r)).pow (q r)
  have hM_cop : Set.Pairwise (s : Set ι) fun r₁ r₂ ↦ IsCoprime (M r₁) (M r₂) :=
    fun r₁ hr₁ r₂ hr₂ hne ↦ (isCoprime_X_sub_C_of_ne (hdist hr₁ hr₂ hne)).pow
  have hM_deg : ∀ r ∈ s, (M r).degree = (q r : WithBot ℕ) := fun r _ ↦ by
    dsimp [M]; rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]
  have hfactor : ∀ r ∈ s, (1 - C (a r)⁻¹ * X : RatFunc K) ^ q r =
      C ((-(a r)⁻¹) ^ q r) * algebraMap K[X] (RatFunc K) (M r) := fun r hr ↦ by
    have h1 : (1 - C (a r)⁻¹ * X : RatFunc K) =
        C (-(a r)⁻¹) * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (a r)) := by
      rw [map_sub, algebraMap_X, algebraMap_C, map_neg, neg_mul, mul_sub, ← map_mul,
        inv_mul_cancel₀ (ha r hr), map_one]; ring
    rw [h1, mul_pow, ← map_pow, ← map_pow]
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨n, P₀, rfl⟩ := mem_laurentPolySubmodule_iff_exists_div_X_pow.mp hL₀
    let cTot : K := ∏ r ∈ s, (-(a r)⁻¹) ^ q r
    have hcTot_ne : cTot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr ↦
      pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (ha r hr)))
    have hprod_eq : (∏ r ∈ s, (1 - C (a r)⁻¹ * X : RatFunc K) ^ q r) =
        C cTot * algebraMap K[X] (RatFunc K) (∏ r ∈ s, M r) := by
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, ← map_prod, ← map_prod]
    have hcop_X : IsCoprime ((Polynomial.X : K[X]) ^ n) (∏ r ∈ s, M r) :=
      IsCoprime.prod_right fun r hr ↦ by
        rw [show (Polynomial.X : K[X]) = Polynomial.X - Polynomial.C 0 by simp]
        exact (isCoprime_X_sub_C_of_ne (ha r hr).symm).pow
    obtain ⟨Q₁, R₀, R₁, _, _, hsplit₁⟩ :=
      Polynomial.div_eq_quo_add_rem_div_add_rem_div (K := RatFunc K) (Polynomial.C cTot⁻¹ * P₀)
        (Polynomial.monic_X_pow n) (Polynomial.monic_prod_of_monic s M hM_monic) hcop_X
    obtain ⟨Q₂, B, hB_deg, hsplit₂⟩ :=
      Polynomial.div_prod_eq_quo_add_sum_rem_div (RatFunc K) R₁ hM_monic hM_cop
    let A : ι → K[X] := fun r ↦ if r ∈ s then Polynomial.C ((-(a r)⁻¹) ^ q r) * B r else 0
    let L₁ : RatFunc K := algebraMap K[X] (RatFunc K) (Q₁ + Q₂) +
      algebraMap K[X] (RatFunc K) R₀ / algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)
    refine ⟨(L₁, A), Submodule.add_mem _ (algebraMap_mem_laurentPolySubmodule _)
      (mem_laurentPolySubmodule_iff_exists_div_X_pow.mpr ⟨n, R₀, rfl⟩),
      fun r hr ↦ by simp [A, hr], fun r hr ↦ ?_, ?_⟩
    · have hc_ne : ((-(a r)⁻¹) ^ q r : K) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (ha r hr)))
      simp only [A, ite_eq_left hr, Polynomial.degree_C_mul hc_ne]
      simpa [hM_deg r hr] using hB_deg r hr
    · have lhs_eq :
          (algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) /
              ∏ r ∈ s, (1 - C (a r)⁻¹ * X) ^ q r =
            algebraMap K[X] (RatFunc K) (Polynomial.C cTot⁻¹ * P₀) /
              (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) *
                algebraMap K[X] (RatFunc K) (∏ r ∈ s, M r)) := by
        rw [hprod_eq, div_div, map_mul, algebraMap_C]
        have hC_ne : (C cTot : RatFunc K) ≠ 0 := (map_ne_zero_iff C C_injective).mpr hcTot_ne
        have hXn_ne := algebraMap_ne_zero (K := K) (pow_ne_zero n Polynomial.X_ne_zero)
        have hMp_ne := algebraMap_ne_zero (Polynomial.monic_prod_of_monic s M hM_monic).ne_zero
        rw [div_eq_div_iff (mul_ne_zero hXn_ne (mul_ne_zero hC_ne hMp_ne))
          (mul_ne_zero hXn_ne hMp_ne)]
        have hCc : (C cTot⁻¹ * C cTot : RatFunc K) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hcTot_ne, map_one]
        calc algebraMap K[X] (RatFunc K) P₀ *
              (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) *
                algebraMap K[X] (RatFunc K) (∏ r ∈ s, M r))
            = (C cTot⁻¹ * C cTot) * algebraMap K[X] (RatFunc K) P₀ *
                (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) *
                  algebraMap K[X] (RatFunc K) (∏ r ∈ s, M r)) := by rw [hCc, one_mul]
          _ = C cTot⁻¹ * algebraMap K[X] (RatFunc K) P₀ *
                (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) *
                  (C cTot * algebraMap K[X] (RatFunc K) (∏ r ∈ s, M r))) := by ring
      simp only [Algebra.cast] at hsplit₁ hsplit₂
      rw [lhs_eq, hsplit₁, map_prod, hsplit₂]; dsimp only [L₁]; rw [map_add]
      have hsum_eq :
          (∑ r ∈ s, algebraMap K[X] (RatFunc K) (B r) / algebraMap K[X] (RatFunc K) (M r)) =
            ∑ r ∈ s, algebraMap K[X] (RatFunc K) (A r) / (1 - C (a r)⁻¹ * X) ^ q r :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hc_ne : (C ((-(a r)⁻¹) ^ q r) : RatFunc K) ≠ 0 := (map_ne_zero_iff C C_injective).mpr
            (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (ha r hr))))
          simp only [A, ite_eq_left hr, hfactor r hr, map_mul, algebraMap_C]
          rw [mul_div_mul_left _ _ hc_ne]
      rw [hsum_eq]; ring
  · rintro ⟨L₁, A₁⟩ ⟨L₂, A₂⟩ ⟨hL₁, hA₁_out, hA₁_deg, heq₁⟩ ⟨hL₂, hA₂_out, hA₂_deg, heq₂⟩
    have hdiff : L₁ - L₂ = ∑ r ∈ s,
        (algebraMap K[X] (RatFunc K) (A₂ r) / (1 - C (a r)⁻¹ * X) ^ q r -
          algebraMap K[X] (RatFunc K) (A₁ r) / (1 - C (a r)⁻¹ * X) ^ q r) := by
      have h12 := heq₁.symm.trans heq₂; rw [Finset.sum_sub_distrib]; linear_combination h12
    have hL_eq : L₁ = L₂ := sub_eq_zero.mp <|
      Submodule.disjoint_def.mp (isCompl_laurentPoly_reduced K).disjoint _
        (Submodule.sub_mem _ hL₁ hL₂) <| hdiff ▸ Submodule.sum_mem _ fun r hr ↦ Submodule.sub_mem _
          (pfd_term_mem_reducedSubmodule (ha r hr) (hA₂_deg r hr))
          (pfd_term_mem_reducedSubmodule (ha r hr) (hA₁_deg r hr))
    subst hL_eq
    have hsum_eq := add_left_cancel (heq₁.symm.trans heq₂)
    let B₁ : ι → K[X] := fun r ↦ Polynomial.C ((-(a r)) ^ q r) * A₁ r
    let B₂ : ι → K[X] := fun r ↦ Polynomial.C ((-(a r)) ^ q r) * A₂ r
    have hB_term : ∀ (A : ι → K[X]) (r : ι), r ∈ s →
        algebraMap K[X] (RatFunc K) (A r) / (1 - C (a r)⁻¹ * X) ^ q r =
          algebraMap K[X] (RatFunc K) (Polynomial.C ((-(a r)) ^ q r) * A r) /
            algebraMap K[X] (RatFunc K) (M r) := fun A r hr ↦ by
      have hc1 : ((-(a r)) ^ q r : K) * ((-(a r)⁻¹) ^ q r) = 1 := by
        rw [← mul_pow, neg_mul_neg, mul_inv_cancel₀ (ha r hr), one_pow]
      have hc_ne : (C ((-(a r)) ^ q r) : RatFunc K) ≠ 0 :=
        (map_ne_zero_iff C C_injective).mpr (pow_ne_zero _ (neg_ne_zero.mpr (ha r hr)))
      rw [hfactor r hr, map_mul, algebraMap_C]
      nth_rw 1 [← mul_div_mul_left (algebraMap K[X] (RatFunc K) (A r)) _ hc_ne]
      rw [← mul_assoc, ← map_mul, hc1, map_one, one_mul]
    have hsum_M :
        (algebraMap K[X] (RatFunc K) 0 +
            ∑ r ∈ s, algebraMap K[X] (RatFunc K) (B₁ r) / algebraMap K[X] (RatFunc K) (M r)) =
          algebraMap K[X] (RatFunc K) 0 +
            ∑ r ∈ s, algebraMap K[X] (RatFunc K) (B₂ r) / algebraMap K[X] (RatFunc K) (M r) := by
      simp only [map_zero, zero_add]
      rwa [Finset.sum_congr rfl (hB_term A₁), Finset.sum_congr rfl (hB_term A₂)] at hsum_eq
    have hB_deg : ∀ (A : ι → K[X]), (∀ r ∈ s, (A r).degree < (q r : WithBot ℕ)) →
        ∀ r ∈ s, (Polynomial.C ((-(a r)) ^ q r) * A r).degree < (M r).degree :=
      fun A hAd r hr ↦ by
        rw [Polynomial.degree_C_mul (pow_ne_zero _ (neg_ne_zero.mpr (ha r hr))), hM_deg r hr]
        exact hAd r hr
    obtain ⟨-, hB_eq⟩ := Polynomial.quo_add_sum_rem_div_unique (RatFunc K) hM_monic hM_cop
      (hB_deg A₁ hA₁_deg) (hB_deg A₂ hA₂_deg) hsum_M
    refine Prod.ext rfl (funext fun r ↦ ?_)
    by_cases hr : r ∈ s
    · have hc1 : ((-(a r)⁻¹) ^ q r : K) * ((-(a r)) ^ q r) = 1 := by
        rw [← mul_pow, neg_mul_neg, inv_mul_cancel₀ (ha r hr), one_pow]
      calc A₁ r = Polynomial.C (((-(a r)⁻¹) ^ q r) * ((-(a r)) ^ q r)) * A₁ r := by
            rw [hc1, map_one, one_mul]
        _ = Polynomial.C ((-(a r)⁻¹) ^ q r) * B₁ r := by rw [map_mul, mul_assoc]
        _ = Polynomial.C ((-(a r)⁻¹) ^ q r) * B₂ r := by dsimp only [B₁, B₂]; rw [hB_eq r hr]
        _ = A₂ r := by dsimp [B₂]; rw [← mul_assoc, ← map_mul, hc1, map_one, one_mul]
    · rw [hA₁_out r hr, hA₂_out r hr]

/-- **Polar constant term extraction from partial fractions**: if
$f = L_1 + \sum_{r \in s} A_r(X) / (1 - a_r^{-1} X)^{q_r}$ with $L_1 \in K[X, X^{-1}]$,
pairwise distinct nonzero poles $a_r$, and $\deg(A_r) < q_r$, then for every $r_0 \in s$,
$\mathrm{polarConstTerm}_{a_{r_0}}(f) = A_{r_0}(0)$. -/
theorem polarConstTerm_eq_eval_zero_of_pfd {ι : Type*} {s : Finset ι} {a : ι → K}
    (ha : ∀ r ∈ s, a r ≠ 0) (hdist : Set.Pairwise (s : Set ι) fun r₁ r₂ ↦ a r₁ ≠ a r₂)
    {q : ι → ℕ} {L₁ : RatFunc K} (hL₁ : L₁ ∈ laurentPolySubmodule K)
    {A : ι → K[X]} (hdeg : ∀ r ∈ s, (A r).degree < (q r : WithBot ℕ)) {f : RatFunc K}
    (hf : f = L₁ + ∑ r ∈ s, algebraMap K[X] (RatFunc K) (A r) / (1 - C (a r)⁻¹ * X) ^ q r)
    {r₀ : ι} (hr₀ : r₀ ∈ s) :
    polarConstTerm (a r₀) (ha r₀ hr₀) f = (A r₀).eval 0 := by
  classical
  rw [hf, map_add, polarConstTerm_eq_zero_of_mem_laurentPoly (ha r₀ hr₀) hL₁, zero_add, map_sum,
    Finset.sum_eq_single r₀]
  · exact polarConstTerm_div_one_sub_pow_of_deg_lt (ha r₀ hr₀) (hdeg r₀ hr₀)
  · intro r hr hne
    have heval : ((1 - Polynomial.C (a r)⁻¹ * Polynomial.X) ^ q r).eval (a r₀) ≠ 0 := by
      rw [Polynomial.eval_pow]; refine pow_ne_zero _ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, sub_ne_zero]
      exact fun h1 ↦ hdist hr₀ hr (Ne.symm hne) <| by
        calc a r₀ = a r * ((a r)⁻¹ * a r₀) := by
              rw [← mul_assoc, mul_inv_cancel₀ (ha r hr), one_mul]
          _ = a r := by rw [← h1, mul_one]
    rw [show (1 - C (a r)⁻¹ * X : RatFunc K) ^ q r =
      algebraMap K[X] (RatFunc K) ((1 - Polynomial.C (a r)⁻¹ * Polynomial.X) ^ q r) by
        simp [algebraMap_C, algebraMap_X]]
    exact polarConstTerm_div_eq_zero_of_eval_ne_zero (ha r₀ hr₀) (A r) heval
  · exact fun hnot ↦ absurd hr₀ hnot

end PartialFractions

/-! ### Section 4: Inversion antisymmetry under $X \mapsto X^{-1}$ -/

section InversionAntisymmetry

open HahnSeries (single)

private lemma derivative_single_one {K : Type*} [Field K] :
    _root_.LaurentSeries.derivative K (single (1 : ℤ) (1 : K)) = 1 := by
  ext n; rw [_root_.LaurentSeries.coeff_derivative]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [HahnSeries.coeff_single_of_ne (show n + 1 ≠ 1 by omega), hn]

variable (K : Type*) [Field K]

/-- The $K$-algebra involution $K(X) \simeq_K K(X)$ sending $X \mapsto X^{-1}$, realized as
`TauCeti.RatFunc.branchPointAut K (Equiv.swap 0 2)`. -/
noncomputable def invXAlgEquiv : RatFunc K ≃ₐ[K] RatFunc K :=
  TauCeti.RatFunc.branchPointAut K (Equiv.swap 0 2)

/-- Definitional unfolding of `RatFunc.invXAlgEquiv`. -/
theorem invXAlgEquiv_def :
    invXAlgEquiv K = TauCeti.RatFunc.branchPointAut K (Equiv.swap 0 2) := rfl

variable {K}

@[simp, grind =] theorem invXAlgEquiv_X : invXAlgEquiv K (X : RatFunc K) = X⁻¹ :=
  TauCeti.RatFunc.branchPointAut_swap_zero_two_X (K := K)

@[simp, grind =] theorem invXAlgEquiv_C (c : K) : invXAlgEquiv K (C c) = C c :=
  (invXAlgEquiv K).commutes c

@[simp, grind =] theorem invXAlgEquiv_invXAlgEquiv (f : RatFunc K) :
    invXAlgEquiv K (invXAlgEquiv K f) = f :=
  TauCeti.RatFunc.branchPointAut_swap_zero_two_apply_apply (K := K)

@[simp, grind =] theorem invXAlgEquiv_symm : (invXAlgEquiv K).symm = invXAlgEquiv K :=
  TauCeti.RatFunc.branchPointAut_swap_zero_two_symm (K := K)

/-- **Inversion antisymmetry of `polarConstTerm`**: over any field $K$, for $a \in K^\times$ and
$f \in K(X)$, $\mathrm{polarConstTerm}_{a^{-1}}(f(X^{-1})) = -\mathrm{polarConstTerm}_a(f(X))$. -/
theorem polarConstTerm_invX {a : K} (ha : a ≠ 0) (f : RatFunc K) :
    polarConstTerm a⁻¹ (inv_ne_zero ha) (invXAlgEquiv K f) = -polarConstTerm a ha f := by
  set T : LaurentSeries K := single (1 : ℤ) (1 : K)
  let φCoord : TauCeti.FormalCoordinate K :=
    { toPowerSeries := 1 - geomPowerSeries K
      constantCoeff_toPowerSeries := by simp [geomPowerSeries]
      isUnit_coeff_one := by rw [map_sub, PowerSeries.coeff_one]; simp [geomPowerSeries] }
  have hφ_const := φCoord.constantCoeff_toPowerSeries
  have hφ_ne := φCoord.toPowerSeries_ne_zero
  have h1T_ne : (1 - T : LaurentSeries K) ≠ 0 := fun h0 ↦ by
    simpa [T] using congrArg (fun x : LaurentSeries K ↦ x.coeff 0) h0
  have hone_sub_φ : (1 : LaurentSeries K) - (φCoord.toPowerSeries : LaurentSeries K) =
      (1 - T)⁻¹ := by
    change (1 : LaurentSeries K) - (((1 - geomPowerSeries K : K⟦X⟧) : K⸨X⸩)) = (1 - T)⁻¹
    rw [PowerSeries.coe_sub, PowerSeries.coe_one, sub_sub_cancel,
      ← inv_one_sub_single_eq_coe_geomPowerSeries]
  let σ : LaurentSeries K →ₐ[K] LaurentSeries K :=
    TauCeti.LaurentSeries.substAlgHom hφ_const hφ_ne
  have hcomp :
      (poleLaurentHom a⁻¹ (inv_ne_zero ha)).comp (invXAlgEquiv K).toRingHom =
        σ.toRingHom.comp (poleLaurentHom a ha) := by
    refine IsLocalization.ringHom_ext K[X]⁰ (Polynomial.ringHom_ext (fun c ↦ ?_) ?_)
    · change poleLaurentHom a⁻¹ (inv_ne_zero ha) (invXAlgEquiv K (C c)) =
        σ (poleLaurentHom a ha (C c))
      rw [invXAlgEquiv_C, poleLaurentHom_C, poleLaurentHom_C,
        ← _root_.LaurentSeries.algebraMap_apply, AlgHom.commutes]
    · change poleLaurentHom a⁻¹ (inv_ne_zero ha) (invXAlgEquiv K X) =
        σ (poleLaurentHom a ha X)
      rw [invXAlgEquiv_X, map_inv₀, poleLaurentHom_X, poleLaurentHom_X, ← HahnSeries.C_mul_eq_smul,
        ← HahnSeries.C_mul_eq_smul, map_mul σ, ← _root_.LaurentSeries.algebraMap_apply,
        ← _root_.LaurentSeries.algebraMap_apply, AlgHom.commutes, map_sub σ, map_one σ,
        TauCeti.LaurentSeries.substAlgHom_single_one, hone_sub_φ,
        _root_.LaurentSeries.algebraMap_apply, mul_inv_rev, ← map_inv₀, inv_inv, mul_comm,
        _root_.LaurentSeries.algebraMap_apply]
  have hσF : poleLaurentHom a⁻¹ (inv_ne_zero ha) (invXAlgEquiv K f) = σ (poleLaurentHom a ha f) :=
    DFunLike.congr_fun hcomp f
  have hσ_inv : σ ((1 - T)⁻¹) = 1 - T := by
    rw [map_inv₀, map_sub, map_one, TauCeti.LaurentSeries.substAlgHom_single_one, hone_sub_φ,
      inv_inv]
  have hderiv_φ :
      _root_.LaurentSeries.derivative K (φCoord.toPowerSeries : LaurentSeries K) =
        -((1 - T)⁻¹ ^ 2) := by
    have hφ_eq : (φCoord.toPowerSeries : LaurentSeries K) = 1 - (1 - T)⁻¹ := by
      rw [← hone_sub_φ, sub_sub_cancel]
    have hd_one : _root_.LaurentSeries.derivative K (1 : LaurentSeries K) = 0 := by
      rw [← TauCeti.laurentSeriesDerivation_apply,
        (TauCeti.laurentSeriesDerivation K).map_one_eq_zero]
    rw [hφ_eq, map_sub, hd_one, zero_sub, _root_.LaurentSeries.derivative_inv, map_sub, hd_one,
      derivative_single_one, zero_sub, mul_neg, mul_one, neg_neg]
  have hres := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hφ_const hφ_ne
    φCoord.order_toPowerSeries (poleLaurentHom a ha f * (1 - T)⁻¹)
  rw [polarConstTerm_def, polarConstTerm_def]
  change (poleLaurentHom a⁻¹ (inv_ne_zero ha) (invXAlgEquiv K f) * (1 - T)⁻¹).coeff (-1) =
    -(poleLaurentHom a ha f * (1 - T)⁻¹).coeff (-1)
  rw [hσF, ← hres]
  change (σ (poleLaurentHom a ha f) * (1 - T)⁻¹).coeff (-1) =
    -(σ (poleLaurentHom a ha f * (1 - T)⁻¹) *
      _root_.LaurentSeries.derivative K (φCoord.toPowerSeries : LaurentSeries K)).coeff (-1)
  rw [map_mul, hσ_inv, hderiv_φ, ← HahnSeries.coeff_neg]
  congr 1
  calc σ (poleLaurentHom a ha f) * (1 - T)⁻¹
      = σ (poleLaurentHom a ha f) * ((1 - T) * (1 - T)⁻¹) * (1 - T)⁻¹ := by
        rw [mul_inv_cancel₀ h1T_ne, mul_one]
    _ = -(σ (poleLaurentHom a ha f) * (1 - T) * -((1 - T)⁻¹ ^ 2)) := by ring

/-- Specialization of `polarConstTerm_invX` at $a = 1$. -/
@[simp, grind =] theorem polarConstTerm_invX_one (f : RatFunc K) :
    polarConstTerm (1 : K) one_ne_zero (invXAlgEquiv K f) =
      -polarConstTerm (1 : K) one_ne_zero f := by
  simpa using polarConstTerm_invX (a := (1 : K)) one_ne_zero f

end InversionAntisymmetry

/-! ### Section 5: Scaling, regular-point evaluation, and characteristic-zero derivative formulas -/

section ScaleAndEval

variable {K : Type*} [Field K]

/-- Action of `TauCeti.RatFunc.rescale q` on polynomial images in `RatFunc K`. -/
@[simp, grind =] theorem rescale_algebraMap (q : Kˣ) (p : K[X]) :
    TauCeti.RatFunc.rescale q (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (Polynomial.C (q : K) * Polynomial.X)) := by
  have h : (TauCeti.RatFunc.rescale q).toRingHom.comp (algebraMap K[X] (RatFunc K)) =
      (algebraMap K[X] (RatFunc K)).comp
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (q : K) * Polynomial.X)) :=
    Polynomial.ringHom_ext (fun c ↦ by simp [algebraMap_C, TauCeti.RatFunc.rescale_C])
      (by simp [algebraMap_X, algebraMap_C, TauCeti.RatFunc.rescale_X])
  exact DFunLike.congr_fun h p

/-- Reduced-fraction evaluation of $f \in K(X)$ at $c \in K$, defined by
`f.num.eval c / f.denom.eval c`. -/
noncomputable def evalAt (c : K) (f : RatFunc K) : K := f.num.eval c / f.denom.eval c

/-- Definitional formula for `RatFunc.evalAt`. -/
theorem evalAt_def (c : K) (f : RatFunc K) : evalAt c f = f.num.eval c / f.denom.eval c := rfl

private lemma evalAt_eq_eval (c : K) (f : RatFunc K) :
    evalAt c f = RatFunc.eval (RingHom.id K) c f := rfl

@[simp, grind =] theorem evalAt_C (c r : K) : evalAt c (C r) = r := by
  rw [evalAt_eq_eval, eval_C, RingHom.id_apply]

@[simp, grind =] theorem evalAt_X (c : K) : evalAt c (X : RatFunc K) = c := by
  rw [evalAt_eq_eval, eval_X]

@[simp, grind =] theorem evalAt_zero (c : K) : evalAt c (0 : RatFunc K) = 0 := by
  rw [evalAt_eq_eval, eval_zero]

@[simp, grind =] theorem evalAt_one (c : K) : evalAt c (1 : RatFunc K) = 1 := by
  rw [evalAt_eq_eval, eval_one]

@[simp, grind =] theorem evalAt_algebraMap (c : K) (p : K[X]) :
    evalAt c (algebraMap K[X] (RatFunc K) p) = p.eval c := by
  rw [evalAt_eq_eval, eval_algebraMap]; rfl

private lemma eval_denom_div_ne_zero {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.eval c ≠ 0 := by
  obtain ⟨r, hr⟩ := denom_div_dvd p q
  exact fun h0 ↦ hq (by rw [hr, Polynomial.eval_mul, h0, zero_mul])

/-- Evaluating $p / q$ at $c$ agrees with $p(c) / q(c)$ whenever $q(c) \ne 0$. -/
theorem evalAt_div_of_eval_ne_zero {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) :
    evalAt c (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval c / q.eval c := by
  have hq_ne : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  have hcross := (num_mul_eq_mul_denom_iff hq_ne).mpr
    (rfl : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q = _)
  rw [evalAt_def, div_eq_div_iff (eval_denom_div_ne_zero p hq) hq]
  simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval c) hcross

/-- Additivity of `evalAt c` on rational functions regular at $c$. -/
theorem evalAt_add {c : K} {f g : RatFunc K} (hf : f.denom.eval c ≠ 0) (hg : g.denom.eval c ≠ 0) :
    evalAt c (f + g) = evalAt c f + evalAt c g := eval_add (RingHom.id K) c hf hg

/-- Multiplicativity of `evalAt c` on rational functions regular at $c$. -/
theorem evalAt_mul {c : K} {f g : RatFunc K} (hf : f.denom.eval c ≠ 0) (hg : g.denom.eval c ≠ 0) :
    evalAt c (f * g) = evalAt c f * evalAt c g := eval_mul (RingHom.id K) c hf hg

/-- Scalar-multiplication compatibility of `evalAt c`. -/
@[simp, grind =] theorem evalAt_smul (c r : K) (f : RatFunc K) :
    evalAt c (r • f) = r * evalAt c f := by
  by_cases hf : f.denom.eval c = 0
  · by_cases hr : r = 0
    · subst hr; simp
    · rw [smul_eq_C_mul]
      have hd : (C r * f).denom.eval c = 0 := by
        have h1 : f = C r⁻¹ * (C r * f) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
        by_contra hne
        have hmul := denom_mul_dvd (C r⁻¹) (C r * f)
        rw [← h1, denom_C, one_mul] at hmul
        obtain ⟨u, hu⟩ := hmul
        exact hne (by rw [hu, Polynomial.eval_mul, hf, zero_mul])
      rw [evalAt_def, hd, div_zero, evalAt_def, hf, div_zero, mul_zero]
  · rw [smul_eq_C_mul, evalAt_mul (by simp) hf, evalAt_C]

private lemma poleLaurentHom_one_rescale (a : K) (ha : a ≠ 0) (f : RatFunc K) :
    poleLaurentHom (1 : K) one_ne_zero (TauCeti.RatFunc.rescale (Units.mk0 a ha) f) =
      poleLaurentHom a ha f := by
  have h : (poleLaurentHom (1 : K) one_ne_zero).comp
      (TauCeti.RatFunc.rescale (Units.mk0 a ha)).toRingHom = poleLaurentHom a ha :=
    IsLocalization.ringHom_ext K[X]⁰ <| Polynomial.ringHom_ext
      (fun c ↦ by
        change poleLaurentHom (1 : K) one_ne_zero
            (TauCeti.RatFunc.rescale (Units.mk0 a ha) (algebraMap K[X] _ _)) =
          poleLaurentHom a ha (algebraMap K[X] _ _)
        rw [algebraMap_C, TauCeti.RatFunc.rescale_C, poleLaurentHom_C, poleLaurentHom_C])
      (by
        change poleLaurentHom (1 : K) one_ne_zero
            (TauCeti.RatFunc.rescale (Units.mk0 a ha) (algebraMap K[X] _ _)) =
          poleLaurentHom a ha (algebraMap K[X] _ _)
        rw [algebraMap_X, TauCeti.RatFunc.rescale_X, Units.val_mk0, map_mul, poleLaurentHom_C,
          poleLaurentHom_X, poleLaurentHom_X, one_smul, HahnSeries.C_mul_eq_smul])
  exact DFunLike.congr_fun h f

private lemma poleLaurentHom_one_deriv (f : RatFunc K) :
    poleLaurentHom (1 : K) one_ne_zero (derivation K f) =
      -_root_.LaurentSeries.derivative K (poleLaurentHom (1 : K) one_ne_zero f) := by
  let ψ : RatFunc K →+* LaurentSeries K := poleLaurentHom (1 : K) one_ne_zero
  let _ : Algebra K[X] (LaurentSeries K) := (ψ.comp (algebraMap K[X] (RatFunc K))).toAlgebra
  let _ : Algebra (RatFunc K) (LaurentSeries K) := ψ.toAlgebra
  let δ₁ : RatFunc K → LaurentSeries K := fun x ↦ ψ (derivation K x)
  let δ₂ : RatFunc K → LaurentSeries K := fun x ↦ -_root_.LaurentSeries.derivative K (ψ x)
  have h1 : ∀ x y : RatFunc K, δ₁ (x * y) = x • δ₁ y + y • δ₁ x := fun x y ↦ by
    change ψ (derivation K (x * y)) = ψ x * ψ (derivation K y) + ψ y * ψ (derivation K x)
    rw [Derivation.leibniz, map_add]; simp [smul_eq_mul]
  have h2 : ∀ x y : RatFunc K, δ₂ (x * y) = x • δ₂ y + y • δ₂ x := fun x y ↦ by
    change -_root_.LaurentSeries.derivative K (ψ (x * y)) =
      ψ x * -_root_.LaurentSeries.derivative K (ψ y) +
        ψ y * -_root_.LaurentSeries.derivative K (ψ x)
    rw [map_mul, _root_.LaurentSeries.derivative_mul]; ring
  have hpoly : ∀ p : K[X], δ₁ (algebraMap K[X] (RatFunc K) p) =
      δ₂ (algebraMap K[X] (RatFunc K) p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      dsimp only [δ₁, δ₂] at hp hq ⊢
      rw [map_add, map_add, map_add, map_add, map_add, neg_add, hp, hq]
    | monomial n c =>
      dsimp only [δ₁, δ₂, ψ]
      rw [algebraMap_monomial, Derivation.leibniz, derivation_C, smul_zero, add_zero,
        Derivation.leibniz_pow, derivation_X, map_mul, map_pow, poleLaurentHom_C, poleLaurentHom_X,
        one_smul, ← TauCeti.laurentSeriesDerivation_apply, Derivation.leibniz,
        ← _root_.LaurentSeries.algebraMap_apply,
        (TauCeti.laurentSeriesDerivation K).map_algebraMap, smul_zero, add_zero,
        Derivation.leibniz_pow, map_sub, (TauCeti.laurentSeriesDerivation K).map_one_eq_zero,
        zero_sub, TauCeti.laurentSeriesDerivation_apply, derivative_single_one]
      simp only [_root_.LaurentSeries.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, map_mul,
        map_natCast, map_pow, map_one, poleLaurentHom_C, poleLaurentHom_X, one_smul]
      ring
  exact congrFun (IsLocalization.eq_of_leibniz (A := K[X]) (T := RatFunc K)
    (N := LaurentSeries K) K[X]⁰ (δ₁ := δ₁) (δ₂ := δ₂) h1 h2 hpoly) f

private lemma poleLaurentHom_one_iteratedDeriv (k : ℕ) (f : RatFunc K) :
    poleLaurentHom (1 : K) one_ne_zero (((derivation K)^[k]) f) =
      (-1 : K) ^ k • ((_root_.LaurentSeries.derivative K)^[k])
        (poleLaurentHom (1 : K) one_ne_zero f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', poleLaurentHom_one_deriv, ih,
      map_smul, pow_succ, mul_smul, neg_one_smul, smul_neg]

private lemma eval_denom_iteratedDeriv_ne_zero {c : K} {f : RatFunc K}
    (hf : f.denom.eval c ≠ 0) (k : ℕ) : (((derivation K)^[k]) f).denom.eval c ≠ 0 := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    have hdiv : derivation K f =
        algebraMap K[X] (RatFunc K)
            (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) /
          algebraMap K[X] (RatFunc K) (f.denom ^ 2) := by
      conv_lhs => rw [← num_div_denom f]
      rw [derivation_div, derivation_algebraMap, derivation_algebraMap, ← map_mul, ← map_mul,
        ← map_sub, ← map_pow]
    rw [hdiv]
    exact eval_denom_div_ne_zero _ (by rw [Polynomial.eval_pow]; exact pow_ne_zero 2 hf)

private lemma coeff_zero_poleLaurentHom_one_of_eval_denom_ne_zero {f : RatFunc K}
    (hf : f.denom.eval 1 ≠ 0) :
    (poleLaurentHom (1 : K) one_ne_zero f).coeff 0 = evalAt 1 f := by
  obtain ⟨s, hs, hc⟩ := poleLaurentHom_div_mem_powerSeries (a := (1 : K)) one_ne_zero f.num hf
  rw [num_div_denom] at hs
  rw [← hs, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff, hc, evalAt_def]

private lemma factorial_mul_coeff_iteratedDerivative (L : LaurentSeries K) (k n : ℕ) :
    (n.factorial : K) * (((_root_.LaurentSeries.derivative K)^[k]) L).coeff (n : ℤ) =
      ((n + k).factorial : K) * L.coeff ((n + k : ℕ) : ℤ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', _root_.LaurentSeries.coeff_derivative, zsmul_eq_mul,
      ← mul_assoc]
    have hcast : (((n : ℤ) + 1 : ℤ) : K) = ((n + 1 : ℕ) : K) := by push_cast; ring
    have hfac : (n.factorial : K) * ((n + 1 : ℕ) : K) = ((n + 1).factorial : K) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hcast, hfac, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, ih (n + 1),
      show n + 1 + k = n + (k + 1) by omega]

section CharZero

variable [CharZero K]

private lemma coeff_poleLaurentHom_one_eq_iteratedDeriv {f : RatFunc K}
    (hf : f.denom.eval 1 ≠ 0) (k : ℕ) :
    (poleLaurentHom (1 : K) one_ne_zero f).coeff (k : ℤ) =
      ((-1 : K) ^ k / (k.factorial : K)) * evalAt 1 (((derivation K)^[k]) f) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let cF : K := (poleLaurentHom (1 : K) one_ne_zero f).coeff (k : ℤ)
  have hev : evalAt 1 (((derivation K)^[k]) f) = (-1 : K) ^ k * ((k.factorial : K) * cF) := by
    rw [← coeff_zero_poleLaurentHom_one_of_eval_denom_ne_zero
        (eval_denom_iteratedDeriv_ne_zero hf k),
      poleLaurentHom_one_iteratedDeriv, HahnSeries.coeff_smul, smul_eq_mul]
    congr 1
    simpa [cF] using
      factorial_mul_coeff_iteratedDerivative (poleLaurentHom (1 : K) one_ne_zero f) k 0
  rw [hev]
  have hsign : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc cF = ((-1 : K) ^ k * (-1 : K) ^ k) * ((k.factorial : K)⁻¹ * (k.factorial : K)) * cF := by
        rw [hsign, inv_mul_cancel₀ hk_ne, one_mul, one_mul]
    _ = ((-1 : K) ^ k / (k.factorial : K)) * ((-1 : K) ^ k * ((k.factorial : K) * cF)) := by
        rw [div_eq_mul_inv]; ring

/-- **Higher-order differential formula for `polarConstTerm` (`CharZero K`)**: for
$g = p / h \in K(X)$ with $h(a) \ne 0$ ($a \ne 0$) and $q \ge 1$,
$\mathrm{polarConstTerm}_a(g / (1 - a^{-1} X)^q) =
\frac{(-1)^{q - 1}}{(q - 1)!}\,\mathrm{ev}_1(D^{q - 1}(\tau_a(g) / X))$. -/
theorem polarConstTerm_div_one_sub_pow_eq_deriv {a : K} (ha : a ≠ 0) {g : RatFunc K}
    {p h : K[X]} (hg : g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) h)
    (hh : h.eval a ≠ 0) {q : ℕ} (hq : 1 ≤ q) :
    polarConstTerm a ha (g / (1 - C a⁻¹ * X) ^ q) =
      ((-1 : K) ^ (q - 1) / (Nat.factorial (q - 1) : K)) *
        evalAt 1 (((derivation K)^[q - 1]) (TauCeti.RatFunc.rescale (Units.mk0 a ha) g / X)) := by
  let F : RatFunc K := TauCeti.RatFunc.rescale (Units.mk0 a ha) g / X
  have hF_reg : F.denom.eval 1 ≠ 0 := by
    rw [show F = algebraMap K[X] (RatFunc K) (p.comp (Polynomial.C a * Polynomial.X)) /
      algebraMap K[X] (RatFunc K) (h.comp (Polynomial.C a * Polynomial.X) * Polynomial.X) by
        simp [F, hg, map_div₀, div_div, algebraMap_X]]
    exact eval_denom_div_ne_zero _ (by rw [Polynomial.eval_mul, Polynomial.eval_comp]; simpa)
  have hL : poleLaurentHom (1 : K) one_ne_zero F =
      poleLaurentHom a ha g * (1 - HahnSeries.single (1 : ℤ) (1 : K))⁻¹ := by
    rw [show F = TauCeti.RatFunc.rescale (Units.mk0 a ha) g / X from rfl, map_div₀,
      poleLaurentHom_one_rescale, poleLaurentHom_X, one_smul, div_eq_mul_inv]
  rw [polarConstTerm_def, map_div₀, map_pow, poleLaurentHom_one_sub_inv_mul_X,
    div_eq_mul_inv (poleLaurentHom a ha g), ← zpow_natCast, ← zpow_neg, ← single_zpow,
    mul_comm (poleLaurentHom a ha g), mul_assoc, ← hL, HahnSeries.coeff_single_mul,
    one_mul, show (-1 : ℤ) - -(q : ℤ) = ((q - 1 : ℕ) : ℤ) by omega]
  exact coeff_poleLaurentHom_one_eq_iteratedDeriv hF_reg (q - 1)

/-- **Iterated-derivative Taylor formula for the PFD numerator (`CharZero K`)**: if $g = p / h$
with $h(a) \ne 0$ ($a \ne 0$), $\deg(A) < q$, and $(g - A) / (1 - a^{-1} X)^q$ is regular at
$X = a$ under `poleLaurentHom a ha`, then
$A(X) = \sum_{k = 0}^{q - 1} \frac{(-1)^k}{k!} \mathrm{ev}_1(D^k(\tau_a(g)))\,(1 - a^{-1} X)^k$. -/
theorem pfd_num_eq_sum_iteratedDeriv {a : K} (ha : a ≠ 0) {g : RatFunc K} {p h : K[X]}
    (hg : g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) h) (hh : h.eval a ≠ 0)
    {q : ℕ} {A : K[X]} (hdeg : A.degree < (q : WithBot ℕ))
    (hreg : ∃ s : PowerSeries K,
      (s : LaurentSeries K) =
        poleLaurentHom a ha
          (g / (1 - C a⁻¹ * X) ^ q - algebraMap K[X] (RatFunc K) A / (1 - C a⁻¹ * X) ^ q)) :
    A = ∑ k ∈ Finset.range q,
      Polynomial.C
        (((-1 : K) ^ k / (Nat.factorial k : K)) *
          evalAt 1 (((derivation K)^[k]) (TauCeti.RatFunc.rescale (Units.mk0 a ha) g))) *
        (1 - Polynomial.C a⁻¹ * Polynomial.X) ^ k := by
  obtain ⟨s, hs⟩ := hreg
  have hG_reg : (TauCeti.RatFunc.rescale (Units.mk0 a ha) g).denom.eval 1 ≠ 0 := by
    rw [hg, map_div₀, rescale_algebraMap, rescale_algebraMap]
    exact eval_denom_div_ne_zero _ (by rw [Polynomial.eval_comp]; simpa using hh)
  let B : K[X] := A.comp (Polynomial.C a * (1 - Polynomial.X))
  have hB_sum : B = ∑ k ∈ Finset.range q, Polynomial.C (B.coeff k) * Polynomial.X ^ k := by
    by_cases hA0 : A = 0
    · subst hA0; simp [B]
    · simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
        Polynomial.as_sum_range' B q (natDegree_comp_pole_lt a hA0 hdeg)
  have hTq_ne : (HahnSeries.single (q : ℤ) (1 : K) : LaurentSeries K) ≠ 0 := by simp
  have hdiff_eq : poleLaurentHom a ha g - (((B : K⟦X⟧) : K⸨X⸩)) =
      HahnSeries.single (q : ℤ) (1 : K) * (s : LaurentSeries K) := by
    have hs' : (s : LaurentSeries K) =
        (poleLaurentHom a ha g - (((B : K⟦X⟧) : K⸨X⸩))) / HahnSeries.single (q : ℤ) (1 : K) := by
      rw [hs, ← sub_div, map_div₀, map_sub, poleLaurentHom_algebraMap, map_pow,
        poleLaurentHom_one_sub_inv_mul_X, ← zpow_natCast, ← single_zpow]
    exact ((eq_div_iff hTq_ne).mp hs').symm.trans (mul_comm _ _)
  have hcoeff_B : ∀ k ∈ Finset.range q, B.coeff k =
      ((-1 : K) ^ k / (Nat.factorial k : K)) *
        evalAt 1 (((derivation K)^[k]) (TauCeti.RatFunc.rescale (Units.mk0 a ha) g)) := by
    intro k hk
    have hkq : (k : ℤ) - (q : ℤ) < 0 := by have := Finset.mem_range.mp hk; omega
    have h0 : (HahnSeries.single (q : ℤ) (1 : K) * (s : LaurentSeries K)).coeff (k : ℤ) = 0 := by
      rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, hn⟩; have := Nat.cast_nonneg (α := ℤ) n
      simp only [Nat.castOrderEmbedding_apply] at hn; omega
    have hsub := congrArg (fun L : LaurentSeries K ↦ L.coeff (k : ℤ)) hdiff_eq
    rw [HahnSeries.coeff_sub, h0, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe,
      sub_eq_zero] at hsub
    rw [← hsub, ← poleLaurentHom_one_rescale a ha g,
      coeff_poleLaurentHom_one_eq_iteratedDeriv hG_reg k]
  conv_lhs => rw [← comp_pole_inv ha A, show A.comp _ = B from rfl, hB_sum]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    hcoeff_B k hk]

end CharZero

end ScaleAndEval

/-! ### Section 6: Multivariate variable-splitting isomorphism -/

section MvSplitting

section Helpers

private lemma liftAlgHom_algebraMap {R A F L : Type*} [CommRing R] [CommRing A]
    [Field F] [Field L] [Algebra R A] [Algebra R F] [Algebra A F] [IsScalarTower R A F]
    [IsFractionRing A F] [Algebra R L] {g : A →ₐ[R] L} (hg : Function.Injective g) (x : A) :
    (IsFractionRing.liftAlgHom hg : F →ₐ[R] L) (algebraMap A F x) = g x :=
  IsLocalization.lift_eq _ x

variable (K : Type*) [Field K] {σ : Type*} (i : σ)

private noncomputable def mvSplitBwdCoeffPoly :
    MvPolynomial {k : σ // k ≠ i} K →ₐ[K] FractionRing (MvPolynomial σ K) :=
  (IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp
    (MvPolynomial.rename (Subtype.val : {k : σ // k ≠ i} → σ))

private lemma mvSplitBwdCoeffPoly_injective : Function.Injective (mvSplitBwdCoeffPoly K i) :=
  fun _ _ h ↦ MvPolynomial.rename_injective _ Subtype.val_injective
    (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) h)

private noncomputable def mvSplitBwdCoeff :
    FractionRing (MvPolynomial {k : σ // k ≠ i} K) →ₐ[K] FractionRing (MvPolynomial σ K) :=
  IsFractionRing.liftAlgHom (mvSplitBwdCoeffPoly_injective K i)

private noncomputable def mvSplitBwdPoly :
    (FractionRing (MvPolynomial {k : σ // k ≠ i} K))[X] →ₐ[K] FractionRing (MvPolynomial σ K) :=
  Polynomial.aevalTower (mvSplitBwdCoeff K i)
    (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i))

variable [DecidableEq σ]

private def splitOptionEquiv : σ ≃ Option {k : σ // k ≠ i} where
  toFun s := if h : s = i then none else some ⟨s, h⟩
  invFun | none => i | some k => k.val
  left_inv s := by by_cases h : s = i <;> simp [h]
  right_inv | none => by simp | some ⟨k, hk⟩ => by simp [hk]

private noncomputable def mvSplitFwdPoly :
    MvPolynomial σ K →ₐ[K] RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) :=
  MvPolynomial.aeval fun s ↦
    if h : s = i then RatFunc.X
    else RatFunc.C (algebraMap (MvPolynomial {k : σ // k ≠ i} K)
      (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) (MvPolynomial.X ⟨s, h⟩))

private lemma mvSplitFwdPoly_injective : Function.Injective (mvSplitFwdPoly K i) := by
  let R' := MvPolynomial {k : σ // k ≠ i} K
  let F' := FractionRing R'
  let e : MvPolynomial σ K ≃ₐ[K] R'[X] :=
    (MvPolynomial.renameEquiv K (splitOptionEquiv i)).trans
      (MvPolynomial.optionEquivLeft K {k : σ // k ≠ i})
  let ι : R'[X] →ₐ[K] RatFunc F' :=
    (IsScalarTower.toAlgHom K F'[X] (RatFunc F')).comp
      (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K R' F'))
  have h_eq : mvSplitFwdPoly K i = ι.comp e.toAlgHom := by
    refine MvPolynomial.algHom_ext fun s ↦ ?_
    change mvSplitFwdPoly K i (MvPolynomial.X s) =
      ι (MvPolynomial.optionEquivLeft K {k : σ // k ≠ i}
        (MvPolynomial.rename (splitOptionEquiv i) (MvPolynomial.X s)))
    rw [MvPolynomial.rename_X]
    by_cases hs : s = i
    · subst hs
      rw [show splitOptionEquiv s s = none by simp [splitOptionEquiv],
        MvPolynomial.optionEquivLeft_X_none]
      simp [mvSplitFwdPoly, ι]
    · rw [show splitOptionEquiv i s = some ⟨s, hs⟩ by simp [splitOptionEquiv, hs],
        MvPolynomial.optionEquivLeft_X_some]
      simp [-ne_eq, mvSplitFwdPoly, hs, ι, R', F', algebraMap_C]
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective F'[X] (RatFunc F')).comp
      (Polynomial.map_injective _ (IsFractionRing.injective R' F'))
  rw [h_eq]; exact hι_inj.comp e.injective

private lemma mvSplitFwd_comp_bwdPoly :
    (IsFractionRing.liftAlgHom (mvSplitFwdPoly_injective K i)).comp (mvSplitBwdPoly K i) =
      IsScalarTower.toAlgHom K (FractionRing (MvPolynomial {k : σ // k ≠ i} K))[X]
        (RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) := by
  let fwd : FractionRing (MvPolynomial σ K) →ₐ[K]
      RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) :=
    IsFractionRing.liftAlgHom (mvSplitFwdPoly_injective K i)
  have hcoeff : fwd.comp (mvSplitBwdCoeff K i) =
      IsScalarTower.toAlgHom K (FractionRing (MvPolynomial {k : σ // k ≠ i} K))
        (RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) := by
    refine IsLocalization.algHom_ext (MvPolynomial {k : σ // k ≠ i} K)⁰
      (MvPolynomial.algHom_ext fun k ↦ ?_)
    change fwd (mvSplitBwdCoeff K i (algebraMap (MvPolynomial {s : σ // s ≠ i} K)
        (FractionRing (MvPolynomial {s : σ // s ≠ i} K)) (MvPolynomial.X k))) =
      algebraMap (FractionRing (MvPolynomial {s : σ // s ≠ i} K))
        (RatFunc (FractionRing (MvPolynomial {s : σ // s ≠ i} K)))
        (algebraMap (MvPolynomial {s : σ // s ≠ i} K)
          (FractionRing (MvPolynomial {s : σ // s ≠ i} K)) (MvPolynomial.X k))
    rw [mvSplitBwdCoeff, liftAlgHom_algebraMap]
    simp [-ne_eq, mvSplitBwdCoeffPoly, fwd, liftAlgHom_algebraMap, mvSplitFwdPoly, k.property,
      algebraMap_eq_C]
  refine AlgHom.toRingHom_injective (Polynomial.ringHom_ext (fun c ↦ ?_) ?_)
  · change fwd (mvSplitBwdPoly K i (Polynomial.C c)) =
      algebraMap (FractionRing (MvPolynomial {k : σ // k ≠ i} K))[X]
        (RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) (Polynomial.C c)
    rw [mvSplitBwdPoly, Polynomial.aevalTower_C, ← AlgHom.comp_apply, hcoeff,
      IsScalarTower.coe_toAlgHom', algebraMap_eq_C, algebraMap_C]
  · change fwd (mvSplitBwdPoly K i Polynomial.X) =
      algebraMap (FractionRing (MvPolynomial {k : σ // k ≠ i} K))[X]
        (RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) Polynomial.X
    simp [-ne_eq, mvSplitBwdPoly, fwd, mvSplitFwdPoly]

private noncomputable def mvRatFuncEquivAux :
    FractionRing (MvPolynomial σ K) ≃ₐ[K]
      RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) :=
  let fwd : FractionRing (MvPolynomial σ K) →ₐ[K]
      RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) :=
    IsFractionRing.liftAlgHom (mvSplitFwdPoly_injective K i)
  have hbwd_inj : Function.Injective (mvSplitBwdPoly K i) :=
    Function.Injective.of_comp (f := ⇑fwd) <| by
      change Function.Injective ⇑(fwd.comp (mvSplitBwdPoly K i))
      rw [mvSplitFwd_comp_bwdPoly]
      exact IsFractionRing.injective (FractionRing (MvPolynomial {k : σ // k ≠ i} K))[X]
        (RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)))
  let bwd : RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) →ₐ[K]
      FractionRing (MvPolynomial σ K) :=
    IsFractionRing.liftAlgHom hbwd_inj
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.toRingHom_injective <| IsFractionRing.ringHom_ext fun p ↦ by
      change fwd (bwd (algebraMap (FractionRing (MvPolynomial {k : σ // k ≠ i} K))[X]
          (RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) p)) =
        algebraMap (FractionRing (MvPolynomial {k : σ // k ≠ i} K))[X]
          (RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) p
      rw [show bwd _ = mvSplitBwdPoly K i p from liftAlgHom_algebraMap hbwd_inj p]
      exact DFunLike.congr_fun (mvSplitFwd_comp_bwdPoly K i) p)
    (IsLocalization.algHom_ext (MvPolynomial σ K)⁰ <| MvPolynomial.algHom_ext fun s ↦ by
      change bwd (fwd (algebraMap (MvPolynomial σ K)
          (FractionRing (MvPolynomial σ K)) (MvPolynomial.X s))) =
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X s)
      rw [show fwd _ = mvSplitFwdPoly K i (MvPolynomial.X s) from
        liftAlgHom_algebraMap (mvSplitFwdPoly_injective K i) _]
      by_cases hs : s = i
      · subst hs
        simp only [mvSplitFwdPoly, MvPolynomial.aeval_X, ↓reduceDIte, ← algebraMap_X]
        rw [show bwd _ = mvSplitBwdPoly K s Polynomial.X from liftAlgHom_algebraMap hbwd_inj _]
        simp [mvSplitBwdPoly]
      · simp only [mvSplitFwdPoly, MvPolynomial.aeval_X, hs, ↓reduceDIte, ← algebraMap_C]
        rw [show bwd _ = mvSplitBwdPoly K i (Polynomial.C _) from liftAlgHom_algebraMap hbwd_inj _]
        rw [mvSplitBwdPoly, Polynomial.aevalTower_C, mvSplitBwdCoeff, liftAlgHom_algebraMap]
        simp [mvSplitBwdCoeffPoly])

private lemma mvRatFuncEquivAux_algebraMap_X_self :
    mvRatFuncEquivAux K i
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i)) =
      RatFunc.X := by
  simp [-ne_eq, mvRatFuncEquivAux, mvSplitFwdPoly]

private lemma mvRatFuncEquivAux_algebraMap_X_ne {k : σ} (hk : k ≠ i) :
    mvRatFuncEquivAux K i
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X k)) =
      RatFunc.C
        (algebraMap (MvPolynomial {s : σ // s ≠ i} K)
          (FractionRing (MvPolynomial {s : σ // s ≠ i} K)) (MvPolynomial.X ⟨k, hk⟩)) := by
  simp [-ne_eq, mvRatFuncEquivAux, mvSplitFwdPoly, hk]

end Helpers

variable (K : Type*) [Field K] {σ : Type*} (i : σ)

/-- **Multivariate rational function variable-splitting isomorphism**: for any field $K$, index
type $\sigma$, and variable $i \in \sigma$, $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ is
canonically $K$-algebra isomorphic to `RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))`,
sending $X_i \mapsto X$ and $X_k \mapsto C(X_k)$ for $k \ne i$. -/
@[no_expose] noncomputable def mvRatFuncEquivRatFunc :
    FractionRing (MvPolynomial σ K) ≃ₐ[K]
      RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) :=
  let _ := Classical.decEq σ
  mvRatFuncEquivAux K i

@[simp, grind =] theorem mvRatFuncEquivRatFunc_algebraMap_X_self :
    mvRatFuncEquivRatFunc K i
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i)) =
      RatFunc.X :=
  let _ := Classical.decEq σ
  mvRatFuncEquivAux_algebraMap_X_self K i

@[simp, grind =] theorem mvRatFuncEquivRatFunc_algebraMap_X_ne {k : σ} (hk : k ≠ i) :
    mvRatFuncEquivRatFunc K i
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X k)) =
      RatFunc.C
        (algebraMap (MvPolynomial {s : σ // s ≠ i} K)
          (FractionRing (MvPolynomial {s : σ // s ≠ i} K)) (MvPolynomial.X ⟨k, hk⟩)) :=
  let _ := Classical.decEq σ
  mvRatFuncEquivAux_algebraMap_X_ne K i hk

@[simp, grind =] theorem mvRatFuncEquivRatFunc_algebraMap_C (c : K) :
    mvRatFuncEquivRatFunc K i
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.C c)) =
      algebraMap K (RatFunc (FractionRing (MvPolynomial {s : σ // s ≠ i} K))) c := by
  rw [← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)),
    AlgEquiv.commutes]

@[simp, grind =] theorem mvRatFuncEquivRatFunc_symm_X :
    (mvRatFuncEquivRatFunc K i).symm RatFunc.X =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i) :=
  (mvRatFuncEquivRatFunc K i).symm_apply_eq.mpr
    (mvRatFuncEquivRatFunc_algebraMap_X_self K i).symm

@[simp, grind =] theorem mvRatFuncEquivRatFunc_symm_C_algebraMap_X (k : {s : σ // s ≠ i}) :
    (mvRatFuncEquivRatFunc K i).symm
        (RatFunc.C
          (algebraMap (MvPolynomial {s : σ // s ≠ i} K)
            (FractionRing (MvPolynomial {s : σ // s ≠ i} K)) (MvPolynomial.X k))) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X k.val) :=
  (mvRatFuncEquivRatFunc K i).symm_apply_eq.mpr
    (mvRatFuncEquivRatFunc_algebraMap_X_ne K i k.property).symm

@[simp, grind =] theorem mvRatFuncEquivRatFunc_symm_C_algebraMap_C (c : K) :
    (mvRatFuncEquivRatFunc K i).symm
        (RatFunc.C
          (algebraMap (MvPolynomial {s : σ // s ≠ i} K)
            (FractionRing (MvPolynomial {s : σ // s ≠ i} K)) (MvPolynomial.C c))) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.C c) := by
  rw [← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ≠ i} K)
      (FractionRing (MvPolynomial {s : σ // s ≠ i} K)),
    ← algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply K (FractionRing (MvPolynomial {s : σ // s ≠ i} K))
      (RatFunc (FractionRing (MvPolynomial {s : σ // s ≠ i} K))),
    AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)),
    MvPolynomial.algebraMap_eq]

end MvSplitting

/-! ### Section 7: Universal three-factor algebraic partial-fraction identity -/

section ThreeFactorPFD

variable {K : Type*} [Field K]

/-- Explicit left numerator in the universal three-factor partial-fraction decomposition of
$((1 - x/y)^a (1 - x/z)^b (1 - y/z)^c)^{-1}$. -/
def pfdThreeLeft (x y z : K) (a b : ℕ) : K :=
  ∑ j ∈ Finset.range a,
    ((a + b - 1).choose (b + j) : K) * (1 - x / z) ^ j * (-(y / z) * (1 - x / y)) ^ (a - 1 - j)

/-- Definitional formula for `RatFunc.pfdThreeLeft`. -/
theorem pfdThreeLeft_def (x y z : K) (a b : ℕ) :
    pfdThreeLeft x y z a b = ∑ j ∈ Finset.range a,
      ((a + b - 1).choose (b + j) : K) * (1 - x / z) ^ j *
        (-(y / z) * (1 - x / y)) ^ (a - 1 - j) := rfl

/-- Explicit right numerator in the universal three-factor partial-fraction decomposition of
$((1 - x/y)^a (1 - x/z)^b (1 - y/z)^c)^{-1}$. -/
def pfdThreeRight (x y z : K) (a b : ℕ) : K :=
  ∑ k ∈ Finset.range b,
    ((a + b - 1).choose k : K) * (1 - x / z) ^ k * (-(y / z)) ^ (a + b - 1 - k) *
      (1 - x / y) ^ (b - 1 - k)

/-- Definitional formula for `RatFunc.pfdThreeRight`. -/
theorem pfdThreeRight_def (x y z : K) (a b : ℕ) :
    pfdThreeRight x y z a b = ∑ k ∈ Finset.range b,
      ((a + b - 1).choose k : K) * (1 - x / z) ^ k * (-(y / z)) ^ (a + b - 1 - k) *
        (1 - x / y) ^ (b - 1 - k) := rfl

@[simp, grind =] theorem pfdThreeLeft_one_one (x y z : K) : pfdThreeLeft x y z 1 1 = 1 := by
  simp [pfdThreeLeft]

@[simp, grind =] theorem pfdThreeRight_one_one (x y z : K) :
    pfdThreeRight x y z 1 1 = -(y / z) := by
  simp [pfdThreeRight]

/-- When $y \ne 0$, `pfdThreeLeft x y z a b` lies in $\mathbb{Z}[x / y, y / z] \subseteq K$. -/
theorem pfdThreeLeft_mem_adjoin {x y z : K} (hy : y ≠ 0) (a b : ℕ) :
    pfdThreeLeft x y z a b ∈ Algebra.adjoin ℤ ({x / y, y / z} : Set K) := by
  let S := Algebra.adjoin ℤ ({x / y, y / z} : Set K)
  have hxy : x / y ∈ S := Algebra.subset_adjoin (by simp)
  have hyz : y / z ∈ S := Algebra.subset_adjoin (by simp)
  have hxz : x / z ∈ S := (div_mul_div_cancel₀ hy) ▸ S.mul_mem hxy hyz
  exact S.sum_mem fun j _ ↦ S.mul_mem (S.mul_mem (S.natCast_mem _)
    (S.pow_mem (S.sub_mem S.one_mem hxz) _))
    (S.pow_mem (S.mul_mem (S.neg_mem hyz) (S.sub_mem S.one_mem hxy)) _)

/-- When $y \ne 0$, `pfdThreeRight x y z a b` lies in $\mathbb{Z}[x / y, y / z] \subseteq K$. -/
theorem pfdThreeRight_mem_adjoin {x y z : K} (hy : y ≠ 0) (a b : ℕ) :
    pfdThreeRight x y z a b ∈ Algebra.adjoin ℤ ({x / y, y / z} : Set K) := by
  let S := Algebra.adjoin ℤ ({x / y, y / z} : Set K)
  have hxy : x / y ∈ S := Algebra.subset_adjoin (by simp)
  have hyz : y / z ∈ S := Algebra.subset_adjoin (by simp)
  have hxz : x / z ∈ S := (div_mul_div_cancel₀ hy) ▸ S.mul_mem hxy hyz
  exact S.sum_mem fun k _ ↦ S.mul_mem (S.mul_mem (S.mul_mem (S.natCast_mem _)
    (S.pow_mem (S.sub_mem S.one_mem hxz) _)) (S.pow_mem (S.neg_mem hyz) _))
    (S.pow_mem (S.sub_mem S.one_mem hxy) _)

private lemma binomial_split_three_factor {x y z : K} (hy : y ≠ 0) {a b : ℕ} (hab : 0 < a + b) :
    (1 - y / z) ^ (a + b - 1) =
      pfdThreeLeft x y z a b * (1 - x / z) ^ b + pfdThreeRight x y z a b * (1 - x / y) ^ a := by
  set U : K := 1 - x / y
  set V : K := 1 - x / z
  set t : K := y / z
  have hrel : V + -t * U = 1 - y / z := by
    dsimp only [U, V, t]
    have hmul : (y / z) * (x / y) = x / z := by rw [mul_comm, div_mul_div_cancel₀ hy]
    calc (1 - x / z) + -(y / z) * (1 - x / y)
        = 1 - x / z - y / z + (y / z) * (x / y) := by ring
      _ = 1 - y / z := by rw [hmul]; ring
  set N : ℕ := a + b - 1
  have hN : N + 1 = b + a := by omega
  rw [← hrel, add_pow, hN, Finset.sum_range_add, add_comm]
  congr 1
  · simp only [pfdThreeLeft, Finset.sum_mul, U, V, t, N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [show a + b - 1 - (b + j) = a - 1 - j by omega, pow_add V b j]; ring
  · simp only [pfdThreeRight, Finset.sum_mul, U, V, t, N]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    have hexp : a + b - 1 - k = (b - 1 - k) + a := by omega
    rw [mul_pow (-t) U, hexp, pow_add U (b - 1 - k) a, ← hexp]; ring

/-- **Universal three-factor algebraic partial-fraction identity**: over any field $K$, for
$y, z \ne 0$, pairwise distinct $x, y, z$, and $a, b, c \in \mathbb{N}$ with $a + b > 0$,
$((1 - x/y)^a (1 - x/z)^b (1 - y/z)^c)^{-1}$ splits with explicit numerators `pfdThreeLeft` and
`pfdThreeRight`. -/
theorem inv_mul_three_one_sub_div_eq_add {x y z : K} (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {a b c : ℕ} (hab : 0 < a + b) :
    ((1 - x / y) ^ a * (1 - x / z) ^ b * (1 - y / z) ^ c)⁻¹ =
      pfdThreeLeft x y z a b / ((1 - x / y) ^ a * (1 - y / z) ^ (a + b + c - 1)) +
        pfdThreeRight x y z a b / ((1 - x / z) ^ b * (1 - y / z) ^ (a + b + c - 1)) := by
  set U : K := 1 - x / y
  set V : K := 1 - x / z
  set W : K := 1 - y / z
  have hUa := pow_ne_zero a (sub_ne_zero.mpr fun h ↦ hxy ((div_eq_one_iff_eq hy).mp h.symm))
  have hVb := pow_ne_zero b (sub_ne_zero.mpr fun h ↦ hxz ((div_eq_one_iff_eq hz).mp h.symm))
  have hW : W ≠ 0 := sub_ne_zero.mpr fun h ↦ hyz ((div_eq_one_iff_eq hz).mp h.symm)
  have hWc := pow_ne_zero c hW
  have hWtot := pow_ne_zero (a + b + c - 1) hW
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hUa hVb) hWtot) ?_
  have lhs_simp : (U ^ a * V ^ b * W ^ c)⁻¹ * (U ^ a * V ^ b * W ^ (a + b + c - 1)) =
      W ^ (a + b - 1) := by
    rw [show a + b + c - 1 = (a + b - 1) + c by omega, pow_add W (a + b - 1) c,
      show U ^ a * V ^ b * (W ^ (a + b - 1) * W ^ c) =
        (U ^ a * V ^ b * W ^ c) * W ^ (a + b - 1) by ring,
      ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hUa hVb) hWc), one_mul]
  have rhs_simp :
      (pfdThreeLeft x y z a b / (U ^ a * W ^ (a + b + c - 1)) +
          pfdThreeRight x y z a b / (V ^ b * W ^ (a + b + c - 1))) *
        (U ^ a * V ^ b * W ^ (a + b + c - 1)) =
      pfdThreeLeft x y z a b * V ^ b + pfdThreeRight x y z a b * U ^ a := by
    rw [add_mul]; congr 1
    · rw [show U ^ a * V ^ b * W ^ (a + b + c - 1) = (U ^ a * W ^ (a + b + c - 1)) * V ^ b by ring,
        ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hUa hWtot)]
    · rw [show U ^ a * V ^ b * W ^ (a + b + c - 1) = (V ^ b * W ^ (a + b + c - 1)) * U ^ a by ring,
        ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hVb hWtot)]
  rw [lhs_simp, rhs_simp, binomial_split_three_factor hy hab]

/-- Existential form of the three-factor partial-fraction identity with numerators in the
$\mathbb{Z}$-subalgebra generated by $\{x / y, y / z\}$. -/
theorem exists_adjoin_three_factor_pfd {x y z : K} (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {a b c : ℕ} (hab : 0 < a + b) :
    ∃ L₁ ∈ Algebra.adjoin ℤ ({x / y, y / z} : Set K),
      ∃ L₂ ∈ Algebra.adjoin ℤ ({x / y, y / z} : Set K),
        ((1 - x / y) ^ a * (1 - x / z) ^ b * (1 - y / z) ^ c)⁻¹ =
          L₁ / ((1 - x / y) ^ a * (1 - y / z) ^ (a + b + c - 1)) +
            L₂ / ((1 - x / z) ^ b * (1 - y / z) ^ (a + b + c - 1)) :=
  ⟨pfdThreeLeft x y z a b, pfdThreeLeft_mem_adjoin hy a b,
    pfdThreeRight x y z a b, pfdThreeRight_mem_adjoin hy a b,
    inv_mul_three_one_sub_div_eq_add hy hz hxy hxz hyz hab⟩

end ThreeFactorPFD

/-! ### Section 8: Concrete positive and negative witnesses over `ℚ` -/

section Witnesses

/-- Positive witness over $\mathbb{Q}$: $\mathrm{polarConstTerm}_1((1 - X)^{-1}) = 1$. -/
theorem polarConstTerm_one_inv_one_sub_X_rat :
    polarConstTerm (1 : ℚ) one_ne_zero ((1 - X : RatFunc ℚ)⁻¹) = 1 := by
  simpa using polarConstTerm_one_sub_zpow (1 : ℚ) one_ne_zero (-1)

/-- Regularity witness over $\mathbb{Q}$: $\mathrm{polarConstTerm}_1(1) = 0$. -/
theorem polarConstTerm_one_one_rat :
    polarConstTerm (1 : ℚ) one_ne_zero (1 : RatFunc ℚ) = 0 := by
  simpa using polarConstTerm_one_sub_zpow (1 : ℚ) one_ne_zero 0

/-- Shifted-pole witness over $\mathbb{Q}$: $\mathrm{polarConstTerm}_2((1 - X/2)^{-1}) = 1$,
whereas $\mathrm{polarConstTerm}_2((1 - X)^{-1}) = 0$. -/
theorem polarConstTerm_two_inv_one_sub_half_X_rat :
    polarConstTerm (2 : ℚ) two_ne_zero ((1 - C (2 : ℚ)⁻¹ * X : RatFunc ℚ)⁻¹) = 1 ∧
      polarConstTerm (2 : ℚ) two_ne_zero ((1 - X : RatFunc ℚ)⁻¹) = 0 := by
  refine ⟨by simpa using polarConstTerm_one_sub_zpow (2 : ℚ) two_ne_zero (-1), ?_⟩
  rw [show (1 - X : RatFunc ℚ)⁻¹ =
    algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X) by
      simp [algebraMap_X]]
  exact polarConstTerm_div_eq_zero_of_eval_ne_zero two_ne_zero 1 (by norm_num)

/-- Inversion antisymmetry witness over $\mathbb{Q}$:
$\mathrm{polarConstTerm}_1(\mathrm{invXAlgEquiv}((1 - X)^{-1})) = -1$. -/
theorem polarConstTerm_invX_witness_rat :
    polarConstTerm (1 : ℚ) one_ne_zero (invXAlgEquiv ℚ ((1 - X : RatFunc ℚ)⁻¹)) = -1 := by
  rw [polarConstTerm_invX_one, polarConstTerm_one_inv_one_sub_X_rat]

/-- Hypothesis-sharpness witness for `exists_adjoin_three_factor_pfd`: when $a = 0$, $b = 0$,
$c = 1$ (violating $0 < a + b$), the three-factor identity fails — both for concrete nonzero
distinct rationals $(1, 2, 5) \in \mathbb{Q}^3$ over $\mathbb{Z}[x/y, x/z, y/z]$ and for
$(2 X, X, 1) \in (\mathrm{RatFunc}\,\mathbb{Q})^3$ over `laurentPolySubmodule ℚ`. -/
theorem not_exists_adjoin_three_factor_pfd_zero_zero_one_rat :
    (¬ ∃ L₁ ∈ Algebra.adjoin ℤ ({(1 : ℚ) / 2, (1 : ℚ) / 5, (2 : ℚ) / 5} : Set ℚ),
        ∃ L₂ ∈ Algebra.adjoin ℤ ({(1 : ℚ) / 2, (1 : ℚ) / 5, (2 : ℚ) / 5} : Set ℚ),
          ((1 - (1 : ℚ) / 2) ^ 0 * (1 - (1 : ℚ) / 5) ^ 0 * (1 - (2 : ℚ) / 5) ^ 1)⁻¹ =
            L₁ / ((1 - (1 : ℚ) / 2) ^ 0 * (1 - (2 : ℚ) / 5) ^ (0 + 0 + 1 - 1)) +
              L₂ / ((1 - (1 : ℚ) / 5) ^ 0 * (1 - (2 : ℚ) / 5) ^ (0 + 0 + 1 - 1))) ∧
      (¬ ∃ L₁ ∈ laurentPolySubmodule ℚ, ∃ L₂ ∈ laurentPolySubmodule ℚ,
          ((1 - (C 2 * X : RatFunc ℚ) / X) ^ 0 * (1 - (C 2 * X : RatFunc ℚ) / 1) ^ 0 *
              (1 - (X : RatFunc ℚ) / 1) ^ 1)⁻¹ =
            L₁ / ((1 - (C 2 * X : RatFunc ℚ) / X) ^ 0 *
                (1 - (X : RatFunc ℚ) / 1) ^ (0 + 0 + 1 - 1)) +
              L₂ / ((1 - (C 2 * X : RatFunc ℚ) / 1) ^ 0 *
                (1 - (X : RatFunc ℚ) / 1) ^ (0 + 0 + 1 - 1))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L₁, hL₁, L₂, hL₂, heq⟩
    let R₃ : Subring ℚ :=
      { carrier := {q : ℚ | ¬ 3 ∣ q.den}
        one_mem' := by decide
        mul_mem' {u v} hu hv h3 :=
          (Nat.Prime.dvd_mul (by decide)).mp (h3.trans (Rat.mul_den_dvd u v)) |>.elim hu hv
        zero_mem' := by decide
        add_mem' {u v} hu hv h3 :=
          (Nat.Prime.dvd_mul (by decide)).mp (h3.trans (Rat.add_den_dvd u v)) |>.elim hu hv
        neg_mem' {u} hu := by simpa [Rat.neg_den] using hu }
    have hle : Algebra.adjoin ℤ ({(1 : ℚ) / 2, (1 : ℚ) / 5, (2 : ℚ) / 5} : Set ℚ) ≤
        subalgebraOfSubring R₃ := by
      rw [Algebra.adjoin_le_iff]
      rintro r (rfl | rfl | rfl) <;> change ¬ 3 ∣ (_ : ℚ).den <;> norm_num
    have hsum_mem : L₁ + L₂ ∈ R₃ := R₃.add_mem (hle hL₁) (hle hL₂)
    norm_num at heq
    change ¬ 3 ∣ (L₁ + L₂).den at hsum_mem
    rw [← heq] at hsum_mem
    norm_num at hsum_mem
  · rintro ⟨L₁, hL₁, L₂, hL₂, heq⟩
    have hmem : (1 : RatFunc ℚ) / (1 - X) ∈ laurentPolySubmodule ℚ := by
      rw [show (1 : RatFunc ℚ) / (1 - X) = L₁ + L₂ by simpa [one_div] using heq]
      exact Submodule.add_mem _ hL₁ hL₂
    exact inv_one_sub_X_notMem_laurentPolySubmodule ℚ hmem

end Witnesses

end RatFunc
