module

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Covariance Identities and Measure-Sensitive Grüss Bounds

This module develops $L^1$-product centred covariance identities, Korkine's symmetrization identity
and its $L^p$–$L^q$ Hölder specialization, product-space Hölder covariance bounds, the Bhatia–Davis
and Popoviciu variance chain, the measure-sensitive Grüss constant `ProbabilityTheory.grussKappa`
governing sharp variance, mean absolute deviation, and covariance bounds for almost-everywhere
bounded random variables on a fixed probability space, the universal Grüss and pre-Grüss
inequalities, and concrete Bernoulli probability-space separation and attainment witnesses.

## Main declarations

- `ProbabilityTheory.integrable_sub_integral_mul_sub_integral_of_integrable_mul`,
  `ProbabilityTheory.covariance_eq_sub_of_integrable_mul`,
  `ProbabilityTheory.covariance_eq_integral_sub_const_mul_sub_integral`: centred covariance
  integrability and shift identities under `f, g, f * g ∈ L¹(P)`.
- `ProbabilityTheory.integrable_prod_sub_mul_sub_of_integrable_mul`,
  `ProbabilityTheory.covariance_eq_half_integral_prod_of_integrable_mul`,
  `ProbabilityTheory.covariance_eq_half_iterated_integral_of_integrable_mul`,
  `ProbabilityTheory.covariance_eq_half_integral_prod_of_memLp_conjExponent`,
  `ProbabilityTheory.covariance_eq_half_iterated_integral_of_memLp_conjExponent`: Korkine's
  symmetrization identities on `P.prod P` and as iterated integrals.
- `ProbabilityTheory.integral_abs_mul_prod_le_of_memLp_conjExponent`,
  `ProbabilityTheory.abs_covariance_le_half_prod_rpow_of_memLp_conjExponent`,
  `ProbabilityTheory.abs_covariance_le_half_iterated_rpow_of_memLp_conjExponent`: product-space
  Hölder estimates and conjugate-exponent covariance bounds.
- `ProbabilityTheory.variance_le_sub_mul_sub_and_quarter_sq`: Bhatia–Davis and Popoviciu chain.
- `ProbabilityTheory.grussKappa`, `ProbabilityTheory.grussKappa_def`,
  `ProbabilityTheory.grussKappa_eq_iSup_subtype`,
  `ProbabilityTheory.le_grussKappa_of_measurableSet`, `ProbabilityTheory.grussKappa_nonneg`,
  `ProbabilityTheory.grussKappa_le_quarter`, `ProbabilityTheory.grussKappa_le_iff`,
  `ProbabilityTheory.grussKappa_zero`, `ProbabilityTheory.grussKappa_dirac`: measure-sensitive
  Grüss constant `κ(P)`.
- `ProbabilityTheory.covariance_indicator_one`, `ProbabilityTheory.variance_indicator_one`,
  `ProbabilityTheory.integral_abs_indicator_one_sub_integral`: exact indicator moments.
- `ProbabilityTheory.variance_le_grussKappa_mul_sq`,
  `ProbabilityTheory.integral_abs_sub_integral_le_two_mul_grussKappa_mul`,
  `ProbabilityTheory.abs_covariance_le_grussKappa_mul`,
  `ProbabilityTheory.grussKappa_mul_le_quarter_mul`,
  `ProbabilityTheory.abs_covariance_le_quarter_mul`,
  `ProbabilityTheory.abs_covariance_le_quarter_mul_of_memLp_two`: measure-sensitive and universal
  Grüss bounds.
- `ProbabilityTheory.grussKappa_le_of_forall_variance_le`,
  `ProbabilityTheory.isLeast_variance_grussKappa`,
  `ProbabilityTheory.two_mul_grussKappa_le_of_forall_mad_le`,
  `ProbabilityTheory.isLeast_mad_two_mul_grussKappa`,
  `ProbabilityTheory.grussKappa_le_of_forall_abs_covariance_le`,
  `ProbabilityTheory.isLeast_covariance_grussKappa`: fixed-space optimality (`IsLeast`).
- `ProbabilityTheory.abs_covariance_le_half_mul_integral_abs_sub`,
  `ProbabilityTheory.abs_covariance_le_half_mul_sqrt_variance`: general pre-Grüss inequalities.
- `ProbabilityTheory.grussKappa_bernoulliMeasure_le`,
  `ProbabilityTheory.grussKappa_bernoulliMeasure_of_ne`,
  `ProbabilityTheory.grussKappa_bernoulliMeasure_bool`,
  `ProbabilityTheory.grussKappa_bernoulliMeasure_bool_quarter`,
  `ProbabilityTheory.grussKappa_bernoulliMeasure_bool_half`,
  `ProbabilityTheory.exists_bernoulli_grussKappa_lt_quarter_witness`,
  `ProbabilityTheory.exists_bernoulli_grussKappa_eq_quarter_witness`: Bernoulli evaluations and
  separation / attainment witnesses.

## References

* K. Castillo, Â. Macedo, *On a measure-theoretic reading of $β$-Grüss-type inequalities*,
  arXiv:2607.06439 (2026) (source licensed under CC0 1.0).
-/

open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Centred covariance identities -/

section CentredCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On a probability space, if `f`, `g`, and `f * g` are integrable, then the centred product
`ω ↦ (f ω - P[f]) * (g ω - P[g])` is integrable. -/
public theorem integrable_sub_integral_mul_sub_integral_of_integrable_mul
    [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    Integrable (fun ω ↦ (f ω - P[f]) * (g ω - P[g])) P := by
  have hexp : (fun ω ↦ (f ω - P[f]) * (g ω - P[g])) =
      fun ω ↦ ((f * g) ω - f ω * P[g]) - P[f] * g ω + P[f] * P[g] := by
    ext ω; simp only [Pi.mul_apply]; ring
  rw [hexp]
  exact ((hfg.sub (hf.mul_const P[g])).sub (hg.const_mul P[f])).add (integrable_const _)

/-- Uncentred covariance expansion `cov[f, g; P] = P[f * g] - P[f] * P[g]` on a probability space
whenever `f`, `g`, and `f * g` are integrable. -/
public theorem covariance_eq_sub_of_integrable_mul [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    cov[f, g; P] = P[f * g] - P[f] * P[g] := by
  rw [covariance]
  have h1 : Integrable (fun ω ↦ (f * g) ω - f ω * P[g]) P := hfg.sub (hf.mul_const P[g])
  have h2 : Integrable (fun ω ↦ (f * g) ω - f ω * P[g] - P[f] * g ω) P :=
    h1.sub (hg.const_mul P[f])
  have hexp : (fun ω ↦ (f ω - P[f]) * (g ω - P[g])) =
      fun ω ↦ ((f * g) ω - f ω * P[g] - P[f] * g ω) + P[f] * P[g] := by
    ext ω; simp only [Pi.mul_apply]; ring
  rw [hexp, integral_add h2 (integrable_const _), integral_sub h1 (hg.const_mul P[f]),
    integral_sub hfg (hf.mul_const P[g]), integral_mul_const, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  ring

/-- Centred shift identity for covariance on a probability space: for integrable `f`, `g`, and
`f * g`, `cov[f, g; P] = ∫ ω, (f ω - c) * (g ω - P[g]) ∂P` for every `c : ℝ`. -/
public theorem covariance_eq_integral_sub_const_mul_sub_integral
    [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) (c : ℝ) :
    cov[f, g; P] = ∫ ω, (f ω - c) * (g ω - P[g]) ∂P := by
  have hc1 := integrable_sub_integral_mul_sub_integral_of_integrable_mul hf hg hfg
  have hc2 : Integrable (fun ω ↦ (P[f] - c) * (g ω - P[g])) P :=
    (hg.sub (integrable_const P[g])).const_mul (P[f] - c)
  have hdecomp : (fun ω ↦ (f ω - c) * (g ω - P[g])) =
      fun ω ↦ (f ω - P[f]) * (g ω - P[g]) + (P[f] - c) * (g ω - P[g]) := by
    ext ω; ring
  rw [hdecomp, integral_add hc1 hc2, integral_const_mul, integral_sub hg (integrable_const P[g]),
    integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero]
  rfl

end CentredCovariance

/-! ### Korkine's symmetrization identity and product-space Hölder bounds -/

section KorkineAndHolder

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On a probability space, if `f`, `g`, and `f * g` are `P`-integrable, then the symmetric
difference product `(x, y) ↦ (f x - f y) * (g x - g y)` is `(P.prod P)`-integrable. -/
public theorem integrable_prod_sub_mul_sub_of_integrable_mul
    [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    Integrable (fun p : Ω × Ω ↦ (f p.1 - f p.2) * (g p.1 - g p.2)) (P.prod P) := by
  have h21 : Integrable (fun p : Ω × Ω ↦ f p.2 * g p.1) (P.prod P) :=
    (hg.mul_prod hf).congr (.of_forall fun _ ↦ mul_comm _ _)
  have hexp : (fun p : Ω × Ω ↦ (f p.1 - f p.2) * (g p.1 - g p.2)) =
      fun p ↦ (((f * g) p.1 - f p.1 * g p.2) - f p.2 * g p.1) + (f * g) p.2 := by
    ext p; simp only [Pi.mul_apply]; ring
  rw [hexp]
  exact (((hfg.comp_fst P).sub (hf.mul_prod hg)).sub h21).add (hfg.comp_snd P)

/-- Korkine's symmetrization identity in product-measure form under `f, g, f * g ∈ L¹(P)`:
`cov[f, g; P] = (1 / 2) * ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(P.prod P)`. -/
public theorem covariance_eq_half_integral_prod_of_integrable_mul
    [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    cov[f, g; P] =
      (1 / 2 : ℝ) * ∫ p : Ω × Ω, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(P.prod P) := by
  have h11 : Integrable (fun p : Ω × Ω ↦ (f * g) p.1) (P.prod P) := hfg.comp_fst P
  have h22 : Integrable (fun p : Ω × Ω ↦ (f * g) p.2) (P.prod P) := hfg.comp_snd P
  have h12 : Integrable (fun p : Ω × Ω ↦ f p.1 * g p.2) (P.prod P) := hf.mul_prod hg
  have h21 : Integrable (fun p : Ω × Ω ↦ f p.2 * g p.1) (P.prod P) :=
    (hg.mul_prod hf).congr (.of_forall fun _ ↦ mul_comm _ _)
  have h12' : Integrable (fun p : Ω × Ω ↦ (f * g) p.1 - f p.1 * g p.2) (P.prod P) := h11.sub h12
  have h123 : Integrable (fun p : Ω × Ω ↦ ((f * g) p.1 - f p.1 * g p.2) - f p.2 * g p.1)
      (P.prod P) := h12'.sub h21
  have hexp : (fun p : Ω × Ω ↦ (f p.1 - f p.2) * (g p.1 - g p.2)) =
      fun p ↦ (((f * g) p.1 - f p.1 * g p.2) - f p.2 * g p.1) + (f * g) p.2 := by
    ext p; simp only [Pi.mul_apply]; ring
  rw [hexp, integral_add h123 h22, integral_sub h12' h21, integral_sub h11 h12,
    show ∫ p : Ω × Ω, (f * g) p.1 ∂(P.prod P) = P[f * g] by
      simpa using integral_fun_fst (μ := P) (ν := P) (f * g),
    show ∫ p : Ω × Ω, (f * g) p.2 ∂(P.prod P) = P[f * g] by
      simpa using integral_fun_snd (μ := P) (ν := P) (f * g),
    integral_prod_mul f g,
    show (fun p : Ω × Ω ↦ f p.2 * g p.1) = fun p ↦ g p.1 * f p.2 by ext p; ring,
    integral_prod_mul g f, covariance_eq_sub_of_integrable_mul hf hg hfg]
  ring

/-- Korkine's symmetrization identity in iterated-integral form under `f, g, f * g ∈ L¹(P)`:
`cov[f, g; P] = (1 / 2) * ∫ x, (∫ y, (f x - f y) * (g x - g y) ∂P) ∂P`. -/
public theorem covariance_eq_half_iterated_integral_of_integrable_mul
    [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    cov[f, g; P] =
      (1 / 2 : ℝ) * ∫ x, (∫ y, (f x - f y) * (g x - g y) ∂P) ∂P := by
  rw [covariance_eq_half_integral_prod_of_integrable_mul hf hg hfg,
    integral_prod _ (integrable_prod_sub_mul_sub_of_integrable_mul hf hg hfg)]

private lemma integrable_mul_of_memLp_conjExponent
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal q) P) :
    Integrable (f * g) P := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ⟨by simpa using hpq.inv_add_inv_ennreal⟩
  exact hf.integrable_mul hg

/-- Korkine's symmetrization identity on `P.prod P` for `f ∈ L^p(P)` and `g ∈ L^q(P)` with
conjugate exponents `p, q > 1`. -/
public theorem covariance_eq_half_integral_prod_of_memLp_conjExponent
    [IsProbabilityMeasure P] {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal q) P) :
    cov[f, g; P] =
      (1 / 2 : ℝ) * ∫ z : Ω × Ω, (f z.1 - f z.2) * (g z.1 - g z.2) ∂(P.prod P) :=
  covariance_eq_half_integral_prod_of_integrable_mul
    (hf.integrable (ENNReal.one_le_ofReal.mpr (Real.holderConjugate_iff.mp hpq).1.le))
    (hg.integrable (ENNReal.one_le_ofReal.mpr (Real.holderConjugate_iff.mp hpq.symm).1.le))
    (integrable_mul_of_memLp_conjExponent hpq hf hg)

/-- Korkine's symmetrization identity in iterated-integral form for `f ∈ L^p(P)` and `g ∈ L^q(P)`
with conjugate exponents `p, q > 1`. -/
public theorem covariance_eq_half_iterated_integral_of_memLp_conjExponent
    [IsProbabilityMeasure P] {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal q) P) :
    cov[f, g; P] =
      (1 / 2 : ℝ) * ∫ x, (∫ y, (f x - f y) * (g x - g y) ∂P) ∂P :=
  covariance_eq_half_iterated_integral_of_integrable_mul
    (hf.integrable (ENNReal.one_le_ofReal.mpr (Real.holderConjugate_iff.mp hpq).1.le))
    (hg.integrable (ENNReal.one_le_ofReal.mpr (Real.holderConjugate_iff.mp hpq.symm).1.le))
    (integrable_mul_of_memLp_conjExponent hpq hf hg)

/-- Product-space Hölder inequality on `Ω × Ω` for `F ∈ L^p(P.prod P)` and `G ∈ L^q(P.prod P)` with
conjugate exponents `p, q > 1`. -/
public theorem integral_abs_mul_prod_le_of_memLp_conjExponent
    {p q : ℝ} (hpq : p.HolderConjugate q) {F G : Ω × Ω → ℝ}
    (hF : MemLp F (ENNReal.ofReal p) (P.prod P))
    (hG : MemLp G (ENNReal.ofReal q) (P.prod P)) :
    ∫ z, |F z * G z| ∂(P.prod P) ≤
      (∫ z, |F z| ^ p ∂(P.prod P)) ^ (1 / p) * (∫ z, |G z| ^ q ∂(P.prod P)) ^ (1 / q) := by
  simpa only [abs_mul, Real.norm_eq_abs] using integral_mul_norm_le_Lp_mul_Lq hpq hF hG

/-- Product-measure $L^p$–$L^q$ covariance bound via Korkine's identity and Hölder's inequality for
conjugate exponents `p, q > 1` on a probability space. -/
public theorem abs_covariance_le_half_prod_rpow_of_memLp_conjExponent
    [IsProbabilityMeasure P] {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal q) P) :
    |cov[f, g; P]| ≤
      (1 / 2 : ℝ) *
        (∫ z : Ω × Ω, |f z.1 - f z.2| ^ p ∂(P.prod P)) ^ (1 / p) *
        (∫ z : Ω × Ω, |g z.1 - g z.2| ^ q ∂(P.prod P)) ^ (1 / q) := by
  rw [covariance_eq_half_integral_prod_of_memLp_conjExponent hpq hf hg, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  gcongr
  exact (abs_integral_le_integral_abs).trans
    (integral_abs_mul_prod_le_of_memLp_conjExponent hpq
      ((hf.comp_fst P).sub (hf.comp_snd P)) ((hg.comp_fst P).sub (hg.comp_snd P)))

/-- Iterated-integral $L^p$–$L^q$ covariance bound via Korkine's identity and Hölder's inequality
for conjugate exponents `p, q > 1` on a probability space. -/
public theorem abs_covariance_le_half_iterated_rpow_of_memLp_conjExponent
    [IsProbabilityMeasure P] {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal q) P) :
    |cov[f, g; P]| ≤
      (1 / 2 : ℝ) *
        (∫ x, (∫ y, |f x - f y| ^ p ∂P) ∂P) ^ (1 / p) *
        (∫ x, (∫ y, |g x - g y| ^ q ∂P) ∂P) ^ (1 / q) := by
  have hFp : Integrable (fun z : Ω × Ω ↦ |f z.1 - f z.2| ^ p) (P.prod P) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hpq.nonneg] using
      ((hf.comp_fst P).sub (hf.comp_snd P)).integrable_norm_rpow'
  have hGq : Integrable (fun z : Ω × Ω ↦ |g z.1 - g z.2| ^ q) (P.prod P) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hpq.symm.nonneg] using
      ((hg.comp_fst P).sub (hg.comp_snd P)).integrable_norm_rpow'
  rw [← integral_prod _ hFp, ← integral_prod _ hGq]
  exact abs_covariance_le_half_prod_rpow_of_memLp_conjExponent hpq hf hg

end KorkineAndHolder

/-! ### Bhatia–Davis and Popoviciu variance bound chain -/

section BhatiaDavisPopoviciu

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Combined Bhatia–Davis and Popoviciu variance chain on a probability space: if `f` is
`P`-almost everywhere measurable and takes values in `[m, M]` `P`-almost everywhere, then
`Var[f; P] ≤ (M - P[f]) * (P[f] - m) ≤ (M - m) ^ 2 / 4`. -/
public theorem variance_le_sub_mul_sub_and_quarter_sq
    [IsProbabilityMeasure P] {m M : ℝ} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) :
    Var[f; P] ≤ (M - P[f]) * (P[f] - m) ∧
      (M - P[f]) * (P[f] - m) ≤ (M - m) ^ 2 / 4 :=
  ⟨variance_le_sub_mul_sub hbdd hf, by nlinarith [sq_nonneg ((M - P[f]) - (P[f] - m))]⟩

end BhatiaDavisPopoviciu

/-! ### The measure-sensitive Grüss constant and indicator moments -/

section GrussKappa

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measure-sensitive Grüss constant of a measure `P`, defined as the supremum of
`P.real A * (1 - P.real A)` over all measurable sets `A`. -/
@[expose] public noncomputable def grussKappa (P : Measure Ω) : ℝ :=
  sSup ((fun A : Set Ω ↦ P.real A * (1 - P.real A)) '' {A | MeasurableSet A})

/-- Definitional unfolding of `ProbabilityTheory.grussKappa`. -/
public theorem grussKappa_def (P : Measure Ω) :
    grussKappa P = sSup ((fun A : Set Ω ↦ P.real A * (1 - P.real A)) '' {A | MeasurableSet A}) :=
  rfl

private lemma nonempty_grussKappa_image (P : Measure Ω) :
    ((fun A : Set Ω ↦ P.real A * (1 - P.real A)) '' {A | MeasurableSet A}).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

private lemma bddAbove_grussKappa_image (P : Measure Ω) :
    BddAbove ((fun A : Set Ω ↦ P.real A * (1 - P.real A)) '' {A | MeasurableSet A}) := by
  refine ⟨1 / 4, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  nlinarith [sq_nonneg (P.real A - 1 / 2)]

/-- Subtype `iSup` representation of `grussKappa P` over `{A : Set Ω // MeasurableSet A}`
(which is unconditionally inhabited by `∅`). -/
public theorem grussKappa_eq_iSup_subtype (P : Measure Ω) :
    grussKappa P = ⨆ A : {A : Set Ω // MeasurableSet A}, P.real A.val * (1 - P.real A.val) := by
  rw [grussKappa_def, sSup_image']
  rfl

/-- Every measurable event `A` satisfies `P.real A * (1 - P.real A) ≤ grussKappa P`. -/
public theorem le_grussKappa_of_measurableSet
    {P : Measure Ω} {A : Set Ω} (hA : MeasurableSet A) :
    P.real A * (1 - P.real A) ≤ grussKappa P :=
  le_csSup (bddAbove_grussKappa_image P) ⟨A, hA, rfl⟩

/-- The measure-sensitive Grüss constant is nonnegative for every measure `P`. -/
@[simp]
public theorem grussKappa_nonneg (P : Measure Ω) : 0 ≤ grussKappa P := by
  simpa using le_grussKappa_of_measurableSet (P := P) MeasurableSet.empty

/-- The measure-sensitive Grüss constant is at most `1 / 4` for every measure `P`. -/
public theorem grussKappa_le_quarter (P : Measure Ω) : grussKappa P ≤ 1 / 4 := by
  refine csSup_le (nonempty_grussKappa_image P) ?_
  rintro _ ⟨A, _, rfl⟩
  nlinarith [sq_nonneg (P.real A - 1 / 2)]

/-- Least-upper-bound characterization: `grussKappa P ≤ C` if and only if
`P.real A * (1 - P.real A) ≤ C` for every measurable set `A`. -/
public theorem grussKappa_le_iff {P : Measure Ω} {C : ℝ} :
    grussKappa P ≤ C ↔ ∀ A : Set Ω, MeasurableSet A → P.real A * (1 - P.real A) ≤ C :=
  ⟨fun h _ hA ↦ (le_grussKappa_of_measurableSet hA).trans h,
    fun h ↦ csSup_le (nonempty_grussKappa_image P) fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ h A hA⟩

/-- The measure-sensitive Grüss constant of the zero measure vanishes. -/
@[simp, grind =]
public theorem grussKappa_zero : grussKappa (0 : Measure Ω) = 0 :=
  le_antisymm (grussKappa_le_iff.mpr fun _ _ ↦ by simp) (grussKappa_nonneg _)

/-- The measure-sensitive Grüss constant of a Dirac point mass vanishes. -/
@[simp, grind =]
public theorem grussKappa_dirac (x : Ω) : grussKappa (Measure.dirac x) = 0 := by
  refine le_antisymm (grussKappa_le_iff.mpr fun A hA ↦ ?_) (grussKappa_nonneg _)
  by_cases hx : x ∈ A <;> simp [Measure.real, Measure.dirac_apply' x hA, hx]

/-- Exact covariance of two measurable event indicators on a probability space:
`cov[A.indicator 1, B.indicator 1; P] = P.real (A ∩ B) - P.real A * P.real B`. -/
public theorem covariance_indicator_one
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[A.indicator (1 : Ω → ℝ), B.indicator (1 : Ω → ℝ); P] =
      P.real (A ∩ B) - P.real A * P.real B := by
  have hAi : Integrable (A.indicator (1 : Ω → ℝ)) P := integrable_indicator_iff hA |>.mpr
    (integrableOn_const (by simp))
  have hBi : Integrable (B.indicator (1 : Ω → ℝ)) P := integrable_indicator_iff hB |>.mpr
    (integrableOn_const (by simp))
  have hmul : A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ) =
      (A ∩ B).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  have hABi : Integrable (A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ)) P := by
    rw [hmul]
    exact integrable_indicator_iff (hA.inter hB) |>.mpr (integrableOn_const (by simp))
  rw [covariance_eq_sub_of_integrable_mul hAi hBi hABi, hmul,
    integral_indicator_one (hA.inter hB), integral_indicator_one hA, integral_indicator_one hB]

/-- Exact variance of a measurable event indicator on a probability space:
`Var[A.indicator 1; P] = P.real A * (1 - P.real A)`. -/
public theorem variance_indicator_one
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    Var[A.indicator (1 : Ω → ℝ); P] = P.real A * (1 - P.real A) := by
  rw [← covariance_self (measurable_one.indicator hA).aemeasurable,
    covariance_indicator_one hA hA, Set.inter_self]
  ring

/-- Exact mean absolute deviation of a measurable event indicator on a probability space:
`∫ ω, |A.indicator 1 ω - P[A.indicator 1]| ∂P = 2 * (P.real A * (1 - P.real A))`. -/
public theorem integral_abs_indicator_one_sub_integral
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω, |A.indicator (1 : Ω → ℝ) ω - P[A.indicator (1 : Ω → ℝ)]| ∂P =
      2 * (P.real A * (1 - P.real A)) := by
  have hAi : Integrable (A.indicator (1 : Ω → ℝ)) P := integrable_indicator_iff hA |>.mpr
    (integrableOn_const (by simp))
  have hp0 : 0 ≤ P.real A := measureReal_nonneg
  have hp1 : P.real A ≤ 1 := measureReal_le_one
  have hpt : (fun ω ↦ |A.indicator (1 : Ω → ℝ) ω - P[A.indicator (1 : Ω → ℝ)]|) =
      fun ω ↦ (1 - 2 * P.real A) * A.indicator (1 : Ω → ℝ) ω + P.real A := by
    ext ω
    rw [integral_indicator_one hA]
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      rw [abs_of_nonneg (by linarith)]
      ring
    · simp only [Set.indicator_of_notMem hω, zero_sub, abs_neg, mul_zero, zero_add]
      exact abs_of_nonneg hp0
  rw [hpt, integral_add (hAi.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator_one hA, integral_const, probReal_univ, one_smul]
  ring

end GrussKappa

/-! ### Measure-sensitive variance, mean absolute deviation, and Grüss bounds -/

section MeasureSensitiveGruss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma isProbabilityMeasure_volume_restrict_unit :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private lemma integral_indicator_lt_unit {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t, (if t < a then (1 : ℝ) else 0) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = a := by
  have h_eq : (fun t : ℝ ↦ if t < a then (1 : ℝ) else 0) = (Set.Iio a).indicator (1 : ℝ → ℝ) := by
    ext t; simp [Set.indicator]
  rw [h_eq, integral_indicator_one measurableSet_Iio]
  have hinter : Set.Iio a ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 a := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨ht, h0, _⟩ ↦ ⟨h0, ht⟩, fun ⟨h0, ht⟩ ↦ ⟨ht, h0, ht.le.trans ha.2⟩⟩
  rw [Measure.real, Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal ha.1]

private noncomputable def centredLayerKernel (P : Measure Ω) (h : Ω → ℝ) (p : Ω × ℝ) : ℝ :=
  ({q : Ω × ℝ | q.2 < h q.1} : Set (Ω × ℝ)).indicator 1 p - P.real {ω | p.2 < h ω}

private lemma centredLayerKernel_spec
    [IsProbabilityMeasure P] {h : Ω → ℝ}
    (hh : Measurable h) (h_mem : ∀ ω, h ω ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (centredLayerKernel P h) ∧
      (∀ p, |centredLayerKernel P h p| ≤ 1) ∧
      (∀ ω, ∫ t, centredLayerKernel P h (ω, t) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
        h ω - P[h]) ∧
      (∀ t ω, centredLayerKernel P h (ω, t) =
        {x | t < h x}.indicator (1 : Ω → ℝ) ω -
          P[{x | t < h x}.indicator (1 : Ω → ℝ)]) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_unit
  let A : ℝ → Set Ω := fun t ↦ {ω | t < h ω}
  have hAm (t : ℝ) : MeasurableSet (A t) := measurableSet_lt measurable_const hh
  let E : Set (Ω × ℝ) := {q | q.2 < h q.1}
  have hEm : MeasurableSet E := measurableSet_lt measurable_snd (hh.comp measurable_fst)
  let φ : Ω × ℝ → ℝ := E.indicator 1
  have hφm : Measurable φ := measurable_one.indicator hEm
  have hφi : Integrable φ (P.prod μ₀) :=
    (integrable_const (1 : ℝ)).mono' hφm.aestronglyMeasurable
      (.of_forall fun p ↦ by by_cases hp : p ∈ E <;> simp [φ, hp])
  have h_layer (ω : Ω) : ∫ t, φ (ω, t) ∂μ₀ = h ω := by
    have hpt : (fun t ↦ φ (ω, t)) = fun t ↦ if t < h ω then (1 : ℝ) else 0 := by
      ext t; simp [φ, E, Set.indicator]
    rw [hpt]
    exact integral_indicator_lt_unit (h_mem ω)
  have h_slice (t : ℝ) : ∫ ω, φ (ω, t) ∂P = P.real (A t) := by
    have hpt : (fun ω ↦ φ (ω, t)) = (A t).indicator (1 : Ω → ℝ) := by
      ext ω; simp [φ, E, A, Set.indicator]
    rw [hpt, integral_indicator_one (hAm t)]
  have hgA_meas : Measurable (fun t ↦ P.real (A t)) :=
    Antitone.measurable (α := ℝ) fun s t hst ↦
      measureReal_mono (fun _ hω ↦ lt_of_le_of_lt hst hω)
  have hgAi : Integrable (fun t ↦ P.real (A t)) μ₀ :=
    (integrable_const (1 : ℝ)).mono' hgA_meas.aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_mean : P[h] = ∫ t, P.real (A t) ∂μ₀ := by
    calc P[h] = ∫ ω, (∫ t, φ (ω, t) ∂μ₀) ∂P := by simp_rw [h_layer]
      _ = ∫ p, φ p ∂(P.prod μ₀) := (integral_prod φ hφi).symm
      _ = ∫ t, (∫ ω, φ (ω, t) ∂P) ∂μ₀ := integral_prod_symm φ hφi
      _ = ∫ t, P.real (A t) ∂μ₀ := by simp_rw [h_slice]
  have hψm : Measurable (centredLayerKernel P h) := hφm.sub (hgA_meas.comp measurable_snd)
  have hψ_bdd (p : Ω × ℝ) : |centredLayerKernel P h p| ≤ 1 := by
    have hp0 : 0 ≤ P.real {ω | p.2 < h ω} := measureReal_nonneg
    have hp1 : P.real {ω | p.2 < h ω} ≤ 1 := measureReal_le_one
    by_cases hp : p.2 < h p.1
    · simp only [centredLayerKernel, Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte,
        Pi.one_apply]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [centredLayerKernel, Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte,
        zero_sub, abs_neg]
      exact (abs_of_nonneg hp0).trans_le hp1
  have hψ_int (ω : Ω) : ∫ t, centredLayerKernel P h (ω, t) ∂μ₀ = h ω - P[h] := by
    have hφω : Integrable (fun t ↦ φ (ω, t)) μ₀ :=
      (integrable_const (1 : ℝ)).mono'
        (hφm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun t ↦ by by_cases hp : (ω, t) ∈ E <;> simp [φ, hp])
    rw [show (fun t ↦ centredLayerKernel P h (ω, t)) = fun t ↦ φ (ω, t) - P.real (A t) from rfl,
      integral_sub hφω hgAi, h_layer ω, h_mean]
  have hψ_eq (t : ℝ) (ω : Ω) :
      centredLayerKernel P h (ω, t) =
        (A t).indicator (1 : Ω → ℝ) ω - P[(A t).indicator (1 : Ω → ℝ)] := by
    rw [integral_indicator_one (hAm t)]
    by_cases hω : t < h ω <;> simp [centredLayerKernel, A, hω]
  exact ⟨hψm, hψ_bdd, hψ_int, hψ_eq⟩

private lemma integral_abs_sub_integral_le_two_mul_grussKappa_of_unit
    [IsProbabilityMeasure P] {h : Ω → ℝ}
    (hh : Measurable h) (h_mem : ∀ ω, h ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, |h ω - P[h]| ∂P ≤ 2 * grussKappa P := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_unit
  obtain ⟨hψm, hψ_bdd, hψ_int, hψ_eq⟩ := centredLayerKernel_spec (P := P) hh h_mem
  have hψi : Integrable (centredLayerKernel P h) (P.prod μ₀) :=
    (integrable_const (1 : ℝ)).mono' hψm.aestronglyMeasurable
      (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hψ_bdd p))
  have hhi : Integrable (fun ω ↦ |h ω - P[h]|) P := by
    have hi : Integrable h P := (integrable_const (1 : ℝ)).mono' hh.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h_mem x).1]; exact (h_mem x).2)
    exact (hi.sub (integrable_const P[h])).norm
  calc ∫ ω, |h ω - P[h]| ∂P
      ≤ ∫ ω, (∫ t, |centredLayerKernel P h (ω, t)| ∂μ₀) ∂P := by
        refine integral_mono hhi hψi.norm.integral_prod_left fun ω ↦ ?_
        rw [← hψ_int ω]
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm fun t ↦ centredLayerKernel P h (ω, t)
    _ = ∫ p, |centredLayerKernel P h p| ∂(P.prod μ₀) := (integral_prod _ hψi.norm).symm
    _ = ∫ t, (∫ ω, |centredLayerKernel P h (ω, t)| ∂P) ∂μ₀ := integral_prod_symm _ hψi.norm
    _ ≤ ∫ _, 2 * grussKappa P ∂μ₀ := by
        refine integral_mono hψi.norm.swap.integral_prod_left (integrable_const _) fun t ↦ ?_
        dsimp only [Function.swap]
        simp_rw [hψ_eq t]
        have hAm : MeasurableSet {x | t < h x} := measurableSet_lt measurable_const hh
        rw [integral_abs_indicator_one_sub_integral hAm]
        gcongr
        exact le_grussKappa_of_measurableSet hAm
    _ = 2 * grussKappa P := by simp

private lemma covariance_nested_superlevel_le_grussKappa_of_le
    [IsProbabilityMeasure P] {h : Ω → ℝ} (hh : Measurable h) {s t : ℝ} (hst : s ≤ t) :
    cov[{ω | s < h ω}.indicator (1 : Ω → ℝ), {ω | t < h ω}.indicator (1 : Ω → ℝ); P] ≤
      grussKappa P := by
  have hs : MeasurableSet {ω | s < h ω} := measurableSet_lt measurable_const hh
  have ht : MeasurableSet {ω | t < h ω} := measurableSet_lt measurable_const hh
  have hsub : {ω | t < h ω} ⊆ {ω | s < h ω} := fun _ hω ↦ lt_of_le_of_lt hst hω
  have hmono : P.real {ω | t < h ω} ≤ P.real {ω | s < h ω} := measureReal_mono hsub
  rw [covariance_indicator_one hs ht, Set.inter_eq_right.mpr hsub]
  calc P.real {ω | t < h ω} - P.real {ω | s < h ω} * P.real {ω | t < h ω}
      = P.real {ω | t < h ω} * (1 - P.real {ω | s < h ω}) := by ring
    _ ≤ P.real {ω | t < h ω} * (1 - P.real {ω | t < h ω}) :=
        mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg
    _ ≤ grussKappa P := le_grussKappa_of_measurableSet ht

private lemma covariance_nested_superlevel_le_grussKappa
    [IsProbabilityMeasure P] {h : Ω → ℝ} (hh : Measurable h) (s t : ℝ) :
    cov[{ω | s < h ω}.indicator (1 : Ω → ℝ), {ω | t < h ω}.indicator (1 : Ω → ℝ); P] ≤
      grussKappa P := by
  rcases le_total s t with hst | hts
  · exact covariance_nested_superlevel_le_grussKappa_of_le hh hst
  · rw [covariance_comm]
    exact covariance_nested_superlevel_le_grussKappa_of_le hh hts

private lemma variance_le_grussKappa_of_unit
    [IsProbabilityMeasure P] {h : Ω → ℝ}
    (hh : Measurable h) (h_mem : ∀ ω, h ω ∈ Set.Icc (0 : ℝ) 1) :
    Var[h; P] ≤ grussKappa P := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_unit
  obtain ⟨hψm, hψ_bdd, hψ_int, hψ_eq⟩ := centredLayerKernel_spec (P := P) hh h_mem
  let Φ : Ω × (ℝ × ℝ) → ℝ := fun q ↦
    centredLayerKernel P h (q.1, q.2.1) * centredLayerKernel P h (q.1, q.2.2)
  have hΦm : Measurable Φ :=
    (hψm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hψm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hΦi : Integrable Φ (P.prod (μ₀.prod μ₀)) :=
    (integrable_const (1 : ℝ)).mono' hΦm.aestronglyMeasurable (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul (hψ_bdd _) (hψ_bdd _) (abs_nonneg _) zero_le_one)
  have h_sq (ω : Ω) : (h ω - P[h]) ^ 2 = ∫ st, Φ (ω, st) ∂(μ₀.prod μ₀) := by
    rw [sq, ← hψ_int ω, ← integral_prod_mul]
  calc Var[h; P]
      = ∫ ω, (h ω - P[h]) ^ 2 ∂P := variance_eq_integral hh.aemeasurable
    _ = ∫ ω, (∫ st, Φ (ω, st) ∂(μ₀.prod μ₀)) ∂P := by simp_rw [h_sq]
    _ = ∫ q, Φ q ∂(P.prod (μ₀.prod μ₀)) := (integral_prod Φ hΦi).symm
    _ = ∫ st, (∫ ω, Φ (ω, st) ∂P) ∂(μ₀.prod μ₀) := integral_prod_symm Φ hΦi
    _ ≤ ∫ _, grussKappa P ∂(μ₀.prod μ₀) := by
        refine integral_mono hΦi.swap.integral_prod_left (integrable_const _) fun st ↦ ?_
        have hcov_eq : ∫ ω, Φ (ω, st) ∂P =
            cov[{ω | st.1 < h ω}.indicator (1 : Ω → ℝ),
              {ω | st.2 < h ω}.indicator (1 : Ω → ℝ); P] := by
          rw [covariance]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only [Φ]
          rw [hψ_eq st.1 ω, hψ_eq st.2 ω]
        rw [hcov_eq]
        exact covariance_nested_superlevel_le_grussKappa hh st.1 st.2
    _ = grussKappa P := by simp

private lemma exists_measurable_unit_rescale
    {m M : ℝ} {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) (hlt : m < M) :
    ∃ h : Ω → ℝ, Measurable h ∧
      (∀ ω, h ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (f =ᵐ[P] fun ω ↦ (M - m) * h ω + m) := by
  let f₀ : Ω → ℝ := fun ω ↦ max m (min M (hf.mk f ω))
  have hf₀m : Measurable f₀ := measurable_const.max (measurable_const.min hf.measurable_mk)
  have hf₀_ae : f =ᵐ[P] f₀ := by
    filter_upwards [hf.ae_eq_mk, hbdd] with ω hmk hI
    simp only [f₀, ← hmk, min_eq_right hI.2, max_eq_right hI.1]
  let h : Ω → ℝ := fun ω ↦ (f₀ ω - m) / (M - m)
  have hhm : Measurable h := (hf₀m.sub measurable_const).div_const (M - m)
  have hpos : 0 < M - m := sub_pos.mpr hlt
  have hh_mem (ω : Ω) : h ω ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right (max_le hlt.le (min_le_left _ _)) m)⟩
  have hf₀_eq : f₀ = fun ω ↦ (M - m) * h ω + m := by
    ext ω; dsimp [h]; field_simp [hpos.ne']; ring
  exact ⟨h, hhm, hh_mem, hf₀_eq ▸ hf₀_ae⟩

/-- Sharp measure-sensitive variance bound on a probability space: if `f` is `P`-almost everywhere
measurable and takes values in `[m, M]` `P`-almost everywhere, then
`Var[f; P] ≤ grussKappa P * (M - m) ^ 2`. -/
public theorem variance_le_grussKappa_mul_sq
    [IsProbabilityMeasure P] {m M : ℝ} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) :
    Var[f; P] ≤ grussKappa P * (M - m) ^ 2 := by
  obtain ⟨_, hωm, hωM⟩ := hbdd.exists
  rcases (hωm.trans hωM).eq_or_lt with rfl | hlt
  · have hae : f =ᵐ[P] fun _ ↦ m := hbdd.mono fun _ hω ↦ le_antisymm hω.2 hω.1
    rw [variance_congr hae, sub_self, sq, mul_zero]
    simp [variance_eq_integral aemeasurable_const]
  · obtain ⟨h, hhm, hh_mem, hf_ae⟩ := exists_measurable_unit_rescale hf hbdd hlt
    rw [variance_congr hf_ae,
      variance_add_const (hhm.const_mul _).aestronglyMeasurable m,
      variance_const_mul, mul_comm]
    gcongr
    exact variance_le_grussKappa_of_unit hhm hh_mem

/-- Sharp measure-sensitive mean absolute deviation bound on a probability space: if `f` is
`P`-almost everywhere measurable and takes values in `[m, M]` `P`-almost everywhere, then
`∫ ω, |f ω - P[f]| ∂P ≤ 2 * grussKappa P * (M - m)`. -/
public theorem integral_abs_sub_integral_le_two_mul_grussKappa_mul
    [IsProbabilityMeasure P] {m M : ℝ} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) :
    ∫ ω, |f ω - P[f]| ∂P ≤ 2 * grussKappa P * (M - m) := by
  obtain ⟨_, hωm, hωM⟩ := hbdd.exists
  rcases (hωm.trans hωM).eq_or_lt with rfl | hlt
  · have hae : f =ᵐ[P] fun _ ↦ m := hbdd.mono fun _ hω ↦ le_antisymm hω.2 hω.1
    have hmean : P[f] = m := by rw [integral_congr_ae hae]; simp
    have hzero : (fun ω ↦ |f ω - P[f]|) =ᵐ[P] 0 := by
      filter_upwards [hae] with ω hω; simp [hω, hmean]
    rw [integral_congr_ae hzero]
    simp
  · obtain ⟨h, hhm, hh_mem, hf_ae⟩ := exists_measurable_unit_rescale hf hbdd hlt
    have hhi : Integrable h P :=
      (integrable_const (1 : ℝ)).mono' hhm.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_mem ω).1]; exact (hh_mem ω).2)
    have hpos : 0 < M - m := sub_pos.mpr hlt
    have hmean : P[f] = (M - m) * P[h] + m := by
      rw [integral_congr_ae hf_ae, integral_add (hhi.const_mul _) (integrable_const m),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    have hae_abs : (fun ω ↦ |f ω - P[f]|) =ᵐ[P] fun ω ↦ (M - m) * |h ω - P[h]| := by
      filter_upwards [hf_ae] with ω hω
      rw [hω, hmean, show (M - m) * h ω + m - ((M - m) * P[h] + m) =
        (M - m) * (h ω - P[h]) by ring, abs_mul, abs_of_pos hpos]
    rw [integral_congr_ae hae_abs, integral_const_mul, mul_comm]
    gcongr
    exact integral_abs_sub_integral_le_two_mul_grussKappa_of_unit hhm hh_mem

/-- Sharp measure-sensitive Grüss covariance bound on a probability space: for `P`-almost
everywhere measurable `f` and `g` valued in `[m, M]` and `[n, N]` `P`-almost everywhere,
`|cov[f, g; P]| ≤ grussKappa P * (M - m) * (N - n)`. -/
public theorem abs_covariance_le_grussKappa_mul
    [IsProbabilityMeasure P] {m M n N : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M)
    (hg : AEMeasurable g P) (hgbdd : ∀ᵐ ω ∂P, g ω ∈ Set.Icc n N) :
    |cov[f, g; P]| ≤ grussKappa P * (M - m) * (N - n) := by
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  obtain ⟨_, hgn, hgN⟩ := hgbdd.exists
  have hMm : 0 ≤ M - m := sub_nonneg.mpr (hfm.trans hfM)
  have hNn : 0 ≤ N - n := sub_nonneg.mpr (hgn.trans hgN)
  have hf2 : MemLp f 2 P := memLp_of_bounded hfbdd hf.aestronglyMeasurable 2
  have hg2 : MemLp g 2 P := memLp_of_bounded hgbdd hg.aestronglyMeasurable 2
  calc |cov[f, g; P]|
      ≤ √Var[f; P] * √Var[g; P] := abs_covariance_le_sqrt_variance_mul hf2 hg2
    _ ≤ √(grussKappa P * (M - m) ^ 2) * √(grussKappa P * (N - n) ^ 2) := by
        gcongr
        · exact variance_le_grussKappa_mul_sq hf hfbdd
        · exact variance_le_grussKappa_mul_sq hg hgbdd
    _ = (√(grussKappa P) * (M - m)) * (√(grussKappa P) * (N - n)) := by
        rw [Real.sqrt_mul (grussKappa_nonneg P), Real.sqrt_mul (grussKappa_nonneg P),
          Real.sqrt_sq hMm, Real.sqrt_sq hNn]
    _ = (√(grussKappa P) * √(grussKappa P)) * (M - m) * (N - n) := by ring
    _ = grussKappa P * (M - m) * (N - n) := by rw [Real.mul_self_sqrt (grussKappa_nonneg P)]

/-- Monotonicity comparison `grussKappa P * a * b ≤ (1 / 4) * a * b` for nonnegative `a` and `b`. -/
public theorem grussKappa_mul_le_quarter_mul
    (P : Measure Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    grussKappa P * a * b ≤ (1 / 4 : ℝ) * a * b := by
  gcongr
  exact grussKappa_le_quarter P

/-- Universal Grüss covariance inequality on a probability space: for `P`-almost everywhere
measurable `f` and `g` valued in `[m, M]` and `[n, N]` `P`-almost everywhere,
`|cov[f, g; P]| ≤ (1 / 4) * (M - m) * (N - n)`. -/
public theorem abs_covariance_le_quarter_mul
    [IsProbabilityMeasure P] {m M n N : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M)
    (hg : AEMeasurable g P) (hgbdd : ∀ᵐ ω ∂P, g ω ∈ Set.Icc n N) :
    |cov[f, g; P]| ≤ (1 / 4 : ℝ) * (M - m) * (N - n) := by
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  obtain ⟨_, hgn, hgN⟩ := hgbdd.exists
  exact (abs_covariance_le_grussKappa_mul hf hfbdd hg hgbdd).trans
    (grussKappa_mul_le_quarter_mul P (sub_nonneg.mpr (hfm.trans hfM))
      (sub_nonneg.mpr (hgn.trans hgN)))

/-- Universal Grüss covariance inequality formulated directly for `f, g ∈ L²(P)` bounded almost
everywhere in `[m, M]` and `[n, N]`. -/
public theorem abs_covariance_le_quarter_mul_of_memLp_two
    [IsProbabilityMeasure P] {m M n N : ℝ} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) (hgbdd : ∀ᵐ ω ∂P, g ω ∈ Set.Icc n N) :
    |cov[f, g; P]| ≤ (1 / 4 : ℝ) * (M - m) * (N - n) :=
  abs_covariance_le_quarter_mul hf.aestronglyMeasurable.aemeasurable hfbdd
    hg.aestronglyMeasurable.aemeasurable hgbdd

/-! ### Fixed-space optimality of `grussKappa` and `2 * grussKappa` -/

/-- Any constant `C` satisfying `Var[f; P] ≤ C * (M - m) ^ 2` for all almost-everywhere bounded
measurable `f` on a probability space satisfies `grussKappa P ≤ C`. -/
public theorem grussKappa_le_of_forall_variance_le [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ (m M : ℝ) (f : Ω → ℝ),
      AEMeasurable f P → (∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) → Var[f; P] ≤ C * (M - m) ^ 2) :
    grussKappa P ≤ C := by
  refine grussKappa_le_iff.mpr fun A hA ↦ ?_
  have h := hC 0 1 (A.indicator (1 : Ω → ℝ)) (measurable_one.indicator hA).aemeasurable
    (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
  rw [variance_indicator_one hA] at h; linarith

/-- Fixed-space optimality of `grussKappa P` for variance bounds of bounded random variables. -/
public theorem isLeast_variance_grussKappa [IsProbabilityMeasure P] :
    IsLeast {C : ℝ | ∀ (m M : ℝ) (f : Ω → ℝ),
      AEMeasurable f P → (∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) → Var[f; P] ≤ C * (M - m) ^ 2}
      (grussKappa P) :=
  ⟨fun _ _ _ hf hbdd ↦ variance_le_grussKappa_mul_sq hf hbdd,
    fun _ hC ↦ grussKappa_le_of_forall_variance_le hC⟩

/-- Any constant `C` satisfying `∫ ω, |f ω - P[f]| ∂P ≤ C * (M - m)` for all almost-everywhere
bounded measurable `f` on a probability space satisfies `2 * grussKappa P ≤ C`. -/
public theorem two_mul_grussKappa_le_of_forall_mad_le [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ (m M : ℝ) (f : Ω → ℝ), AEMeasurable f P → (∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) →
      (∫ ω, |f ω - P[f]| ∂P) ≤ C * (M - m)) :
    2 * grussKappa P ≤ C := by
  suffices grussKappa P ≤ C / 2 by linarith
  refine grussKappa_le_iff.mpr fun A hA ↦ ?_
  have h := hC 0 1 (A.indicator (1 : Ω → ℝ)) (measurable_one.indicator hA).aemeasurable
    (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
  rw [integral_abs_indicator_one_sub_integral hA] at h; linarith

/-- Fixed-space optimality of `2 * grussKappa P` for mean absolute deviation bounds of bounded
random variables. -/
public theorem isLeast_mad_two_mul_grussKappa [IsProbabilityMeasure P] :
    IsLeast {C : ℝ | ∀ (m M : ℝ) (f : Ω → ℝ), AEMeasurable f P →
      (∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) → (∫ ω, |f ω - P[f]| ∂P) ≤ C * (M - m)} (2 * grussKappa P) :=
  ⟨fun _ _ _ hf hbdd ↦ integral_abs_sub_integral_le_two_mul_grussKappa_mul hf hbdd,
    fun _ hC ↦ two_mul_grussKappa_le_of_forall_mad_le hC⟩

/-- Any constant `C` satisfying `|cov[f, g; P]| ≤ C * (M - m) * (N - n)` for all almost-everywhere
bounded measurable `f` and `g` on a probability space satisfies `grussKappa P ≤ C`. -/
public theorem grussKappa_le_of_forall_abs_covariance_le [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ (m M n N : ℝ) (f g : Ω → ℝ), AEMeasurable f P → (∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) →
      AEMeasurable g P → (∀ᵐ ω ∂P, g ω ∈ Set.Icc n N) → |cov[f, g; P]| ≤ C * (M - m) * (N - n)) :
    grussKappa P ≤ C := by
  refine grussKappa_le_iff.mpr fun A hA ↦ ?_
  have hIm : AEMeasurable (A.indicator (1 : Ω → ℝ)) P := (measurable_one.indicator hA).aemeasurable
  have hIb : ∀ᵐ ω ∂P, A.indicator (1 : Ω → ℝ) ω ∈ Set.Icc (0 : ℝ) 1 :=
    .of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]
  have h := hC 0 1 0 1 _ _ hIm hIb hIm hIb
  rw [covariance_self hIm, abs_of_nonneg (variance_nonneg _ P), variance_indicator_one hA] at h
  linarith

/-- Fixed-space optimality of `grussKappa P` for Grüss covariance bounds of bounded random
variables. -/
public theorem isLeast_covariance_grussKappa [IsProbabilityMeasure P] :
    IsLeast {C : ℝ | ∀ (m M n N : ℝ) (f g : Ω → ℝ), AEMeasurable f P →
      (∀ᵐ ω ∂P, f ω ∈ Set.Icc m M) → AEMeasurable g P → (∀ᵐ ω ∂P, g ω ∈ Set.Icc n N) →
      |cov[f, g; P]| ≤ C * (M - m) * (N - n)} (grussKappa P) :=
  ⟨fun _ _ _ _ _ _ hf hfb hg hgb ↦ abs_covariance_le_grussKappa_mul hf hfb hg hgb,
    fun _ hC ↦ grussKappa_le_of_forall_abs_covariance_le hC⟩

end MeasureSensitiveGruss

/-! ### General pre-Grüss inequalities -/

section PreGruss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- General $L^\infty$–$L^1$ pre-Grüss inequality on a probability space: if `f` is `P`-almost
everywhere measurable with `f ∈ [m, M]` `P`-almost everywhere and `g` is `P`-integrable, then
`|cov[f, g; P]| ≤ ((M - m) / 2) * ∫ ω, |g ω - P[g]| ∂P`. -/
theorem abs_covariance_le_half_mul_integral_abs_sub
    [IsProbabilityMeasure P] {m M : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M)
    (hg : Integrable g P) :
    |cov[f, g; P]| ≤ (M - m) / 2 * ∫ ω, |g ω - P[g]| ∂P := by
  have hf_top : MemLp f ∞ P := by
    refine memLp_top_of_bound hf.aestronglyMeasurable (max |m| |M|) ?_
    filter_upwards [hfbdd] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs hω.1 hω.2
  have hf1 : Integrable f P := (hf_top.mono_exponent le_top).integrable le_rfl
  have hfg : Integrable (f * g) P := hg.mul_of_top_right hf_top
  rw [covariance_eq_integral_sub_const_mul_sub_integral hf1 hg hfg ((M + m) / 2)]
  have hgc : Integrable (fun ω ↦ |g ω - P[g]|) P := (hg.sub (integrable_const P[g])).norm
  have hprod_abs : Integrable (fun ω ↦ |(f ω - (M + m) / 2) * (g ω - P[g])|) P := by
    have hf_sub_top : MemLp (fun ω ↦ f ω - (M + m) / 2) ∞ P := hf_top.sub (memLp_const _)
    exact ((hg.sub (integrable_const P[g])).mul_of_top_right hf_sub_top).norm
  calc |∫ ω, (f ω - (M + m) / 2) * (g ω - P[g]) ∂P|
      ≤ ∫ ω, |(f ω - (M + m) / 2) * (g ω - P[g])| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (M - m) / 2 * |g ω - P[g]| ∂P := by
        refine integral_mono_ae hprod_abs (hgc.const_mul _) ?_
        filter_upwards [hfbdd] with ω hω
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    _ = (M - m) / 2 * ∫ ω, |g ω - P[g]| ∂P := integral_const_mul _ _

/-- General $L^\infty$–$L^2$ pre-Grüss inequality on a probability space: if `f` is `P`-almost
everywhere measurable with `f ∈ [m, M]` `P`-almost everywhere and `g ∈ L²(P)`, then
`|cov[f, g; P]| ≤ ((M - m) / 2) * √Var[g; P]`. -/
theorem abs_covariance_le_half_mul_sqrt_variance
    [IsProbabilityMeasure P] {m M : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m M)
    (hg : MemLp g 2 P) :
    |cov[f, g; P]| ≤ (M - m) / 2 * √Var[g; P] := by
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  have hMm : 0 ≤ (M - m) / 2 := div_nonneg (sub_nonneg.mpr (hfm.trans hfM)) (by positivity)
  refine (abs_covariance_le_half_mul_integral_abs_sub hf hfbdd (hg.integrable one_le_two)).trans ?_
  gcongr
  let u : Ω → ℝ := fun ω ↦ |g ω - P[g]|
  have hu : MemLp u 2 P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hg.sub (memLp_const P[g])).norm
  have hvar_nn : 0 ≤ Var[u; P] := variance_nonneg u P
  rw [variance_eq_sub hu] at hvar_nn
  have hu_sq : P[u ^ 2] = Var[g; P] := by
    rw [variance_eq_integral hg.aemeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp [u, sq_abs]
  rw [hu_sq] at hvar_nn
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hvar_nn)

end PreGruss

/-! ### Bernoulli evaluation and concrete separation / attainment witnesses -/

section BernoulliWitnesses

/-- Upper bound `grussKappa (bernoulliMeasure x y p) ≤ p * (1 - p)` on any measurable space. -/
theorem grussKappa_bernoulliMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    (x y : Ω) (p : unitInterval) :
    grussKappa (bernoulliMeasure x y p) ≤ (p : ℝ) * (1 - p) := by
  have hprod_nn : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
  refine grussKappa_le_iff.mpr fun A hA ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · rw [bernoulliMeasure_real_apply_of_mem_of_mem p hA hx hy]; linarith
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem p hA hx hy]
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem p hA hx hy]; linarith
  · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p hA hx hy]; linarith

/-- Exact closed-form evaluation `grussKappa (bernoulliMeasure x y p) = p * (1 - p)` whenever
singletons are measurable and `x ≠ y`. -/
theorem grussKappa_bernoulliMeasure_of_ne {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {x y : Ω} (hxy : x ≠ y) (p : unitInterval) :
    grussKappa (bernoulliMeasure x y p) = (p : ℝ) * (1 - p) := by
  refine le_antisymm (grussKappa_bernoulliMeasure_le x y p) ?_
  have hm : MeasurableSet ({x} : Set Ω) := measurableSet_singleton x
  have hval : (bernoulliMeasure x y p).real ({x} : Set Ω) = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p hm (Set.mem_singleton x) (by simp [hxy.symm])
  simpa [hval] using le_grussKappa_of_measurableSet (P := bernoulliMeasure x y p) hm

/-- Exact closed-form evaluation `grussKappa (bernoulliMeasure true false p) = p * (1 - p)` on
`Bool`. -/
@[simp, grind =]
theorem grussKappa_bernoulliMeasure_bool (p : unitInterval) :
    grussKappa (bernoulliMeasure true false p) = (p : ℝ) * (1 - p) :=
  grussKappa_bernoulliMeasure_of_ne (by decide : true ≠ false) p

/-- At `p = 1 / 4`, the Bernoulli measure on `Bool` has `grussKappa = 3 / 16` (strictly below the
universal constant `1 / 4`). -/
theorem grussKappa_bernoulliMeasure_bool_quarter :
    grussKappa (bernoulliMeasure true false ⟨1 / 4, by norm_num⟩) = 3 / 16 := by
  rw [grussKappa_bernoulliMeasure_bool]; norm_num

/-- At `p = 1 / 2`, the fair Bernoulli measure on `Bool` attains the universal ceiling
`grussKappa = 1 / 4`. -/
theorem grussKappa_bernoulliMeasure_bool_half :
    grussKappa (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) = 1 / 4 := by
  rw [grussKappa_bernoulliMeasure_bool]; norm_num

private lemma bernoulliMeasure_true_indicator_moments (p : unitInterval) :
    let P : Measure Bool := bernoulliMeasure true false p
    let f : Bool → ℝ := ({true} : Set Bool).indicator 1
    Measurable f ∧
      (∀ b, f b ∈ Set.Icc (0 : ℝ) 1) ∧
      Var[f; P] = (p : ℝ) * (1 - p) ∧
      (∫ b, |f b - P[f]| ∂P) = 2 * ((p : ℝ) * (1 - p)) ∧
      cov[f, f; P] = (p : ℝ) * (1 - p) := by
  have hA : MeasurableSet ({true} : Set Bool) := trivial
  have hPA : (bernoulliMeasure true false p).real ({true} : Set Bool) = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p hA (Set.mem_singleton true) (by decide)
  refine ⟨measurable_one.indicator hA,
    fun b ↦ by by_cases hb : b = true <;> simp [hb],
    by rw [variance_indicator_one hA, hPA],
    by rw [integral_abs_indicator_one_sub_integral hA, hPA],
    by rw [covariance_self (measurable_one.indicator hA).aemeasurable,
      variance_indicator_one hA, hPA]⟩

/-- Concrete Bernoulli witness on `Bool` separating `grussKappa P = 3 / 16 < 1 / 4` (at `p = 1 / 4`)
while attaining the sharp variance (`3 / 16`), mean absolute deviation (`3 / 8`), and covariance
(`3 / 16`) bounds via `({true} : Set Bool).indicator 1`. -/
theorem exists_bernoulli_grussKappa_lt_quarter_witness :
    ∃ (P : Measure Bool) (f : Bool → ℝ),
      IsProbabilityMeasure P ∧ Measurable f ∧ (∀ b, f b ∈ Set.Icc (0 : ℝ) 1) ∧
        grussKappa P = 3 / 16 ∧ grussKappa P < 1 / 4 ∧
        Var[f; P] = 3 / 16 ∧ (∫ b, |f b - P[f]| ∂P) = 3 / 8 ∧ cov[f, f; P] = 3 / 16 := by
  let p : unitInterval := ⟨1 / 4, by norm_num⟩
  obtain ⟨hf, hIcc, hvar, hmad, hcov⟩ := bernoulliMeasure_true_indicator_moments p
  exact ⟨bernoulliMeasure true false p, ({true} : Set Bool).indicator 1, inferInstance, hf, hIcc,
    grussKappa_bernoulliMeasure_bool_quarter,
    by rw [grussKappa_bernoulliMeasure_bool_quarter]; norm_num,
    by rw [hvar]; norm_num [p], by rw [hmad]; norm_num [p], by rw [hcov]; norm_num [p]⟩

/-- Concrete fair Bernoulli witness on `Bool` attaining the universal ceiling `grussKappa P = 1 / 4`
(at `p = 1 / 2`) together with indicator attainment of variance (`1 / 4`), mean absolute deviation
(`1 / 2`), and covariance (`1 / 4`). -/
theorem exists_bernoulli_grussKappa_eq_quarter_witness :
    ∃ (P : Measure Bool) (f : Bool → ℝ),
      IsProbabilityMeasure P ∧ Measurable f ∧ (∀ b, f b ∈ Set.Icc (0 : ℝ) 1) ∧
        grussKappa P = 1 / 4 ∧
        Var[f; P] = 1 / 4 ∧ (∫ b, |f b - P[f]| ∂P) = 1 / 2 ∧ cov[f, f; P] = 1 / 4 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  obtain ⟨hf, hIcc, hvar, hmad, hcov⟩ := bernoulliMeasure_true_indicator_moments p
  exact ⟨bernoulliMeasure true false p, ({true} : Set Bool).indicator 1, inferInstance, hf, hIcc,
    grussKappa_bernoulliMeasure_bool_half,
    by rw [hvar]; norm_num [p], by rw [hmad]; norm_num [p], by rw [hcov]; norm_num [p]⟩

end BernoulliWitnesses

end ProbabilityTheory
