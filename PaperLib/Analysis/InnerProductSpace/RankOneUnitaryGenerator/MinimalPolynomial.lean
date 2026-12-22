module

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.Defs
public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.SpectralProjectors
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Coprime.Basic

/-!
# Exact Minimal Polynomials of Rank-One Difference Unitary Generators

Classifies the minimal polynomial `minpoly ℂ (unitaryGenerator a b)` over `ℂ` in both the
non-collinear regime `H(a, b) ≠ 0` (`quadFactorPoly a b` when `span ℂ {a, b} = ⊤`, and
`annihilatingPoly a b` otherwise) and the non-degenerate collinear regime
`H(a, b) = 0, unitaryGenerator a b ≠ 0` (`edgeLinearPoly a b` when `span ℂ {a} = ⊤`, and
`edgeAnnihilatingPoly a b` otherwise).

## Main declarations

- `InnerProductSpace.minpoly_unitaryGenerator_of_span_eq_top`: quadratic minimal polynomial
  `X² + 2i ω X + H²` when `H(a, b) ≠ 0` and `span ℂ {a, b} = ⊤`.
- `InnerProductSpace.minpoly_unitaryGenerator_of_span_ne_top`: cubic minimal polynomial
  `X(X² + 2i ω X + H²)` when `H(a, b) ≠ 0` and `span ℂ {a, b} ≠ ⊤`.
- `InnerProductSpace.minpoly_unitaryGenerator_of_edge_span_eq_top`: linear minimal polynomial
  `X + 2i ω` when `H(a, b) = 0, unitaryGenerator a b ≠ 0` and `span ℂ {a} = ⊤`.
- `InnerProductSpace.minpoly_unitaryGenerator_of_edge_span_ne_top`: quadratic minimal polynomial
  `X(X + 2i ω)` when `H(a, b) = 0, unitaryGenerator a b ≠ 0` and `span ℂ {a} ≠ ⊤`.

## References

* Peter T. J. Bradshaw, Marcus Gouveia, Jonte R. Hance, *How to unitarily map between any two
  pure states with a single closed-form exponential*, arXiv:2604.16285 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace InnerProductSpace

open Polynomial

section MinimalPolynomialClassification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_self_eq_norm_sq_complex_mp (x : H) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp

private lemma bigInnerSq_eq_inner_mp (a b : H) :
    (bigInnerSq a b : ℂ) = ⟪a, a⟫_ℂ * ⟪b, b⟫_ℂ - ⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ := by
  have ha : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by simp
  have hb : ⟪b, b⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [bigInnerSq_def, ha, hb, ← inner_conj_symm b a, Complex.mul_conj', norm_inner_symm]
  push_cast; ring

private lemma bigInnerSq_smul_right_mp (a : H) (z : ℂ) : bigInnerSq a (z • a) = 0 := by
  have h : (bigInnerSq a (z • a) : ℂ) = 0 := by
    rw [bigInnerSq_eq_inner_mp]
    simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_complex_mp]
    ring
  exact_mod_cast h

private lemma bigInner_ne_zero_left_ne_zero_mp {a b : H} (hH : bigInner a b ≠ 0) : a ≠ 0 := by
  rintro rfl; apply hH; simp [bigInner_def, bigInnerSq_def]

private lemma left_ne_zero_of_unitaryGenerator_ne_zero_mp {a b : H}
    (ht : unitaryGenerator a b ≠ 0) : a ≠ 0 := by
  rintro rfl; exact ht (unitaryGenerator_zero_left b)

private lemma eq_smul_of_bigInnerSq_eq_zero_mp {a b : H} (ha : a ≠ 0)
    (hH : bigInnerSq a b = 0) :
    b = (⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
  have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  let α : ℂ := ⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)
  have hstar : star α = ⟪b, a⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply]; simp only [α, map_div₀, Complex.conj_ofReal, inner_conj_symm]
  have hinner : ⟪b - α • a, b - α • a⟫_ℂ = 0 := by
    have hH' : (bigInnerSq a b : ℂ) = 0 := by exact_mod_cast hH
    rw [bigInnerSq_eq_inner_mp, inner_self_eq_norm_sq_complex_mp,
      inner_self_eq_norm_sq_complex_mp] at hH'
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, hstar, inner_self_eq_norm_sq_complex_mp]
    dsimp [α]; field_simp [ha_sq]; linear_combination hH'
  have hnorm : ‖b - α • a‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]; simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma quadFactorPoly_aeval_apply_mem_span_mp {a b c : H}
    (hc : c ∈ Submodule.span ℂ ({a, b} : Set H)) :
    (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) c = 0 := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    have haeval_q : (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) x =
        unitaryGenerator a b (unitaryGenerator a b x) +
          (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b x +
          (bigInnerSq a b : ℂ) • x := by
      rw [quadFactorPoly_def, map_add, map_add, map_mul, aeval_C, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_apply, add_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
        one_apply_eq_self, smul_apply, one_apply_eq_self, sq, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    rw [haeval_q]
    have hω : 2 * Complex.I * (symplecticForm a b : ℂ) = ⟪b, a⟫_ℂ - ⟪a, b⟫_ℂ := by
      have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
      have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
      apply Complex.ext
      · simp [symplecticForm_def, hre]
      · simp [symplecticForm_def, him]; ring
    rw [hω, bigInnerSq_eq_inner_mp]
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx'
    · simp only [unitaryGenerator_apply, map_sub, map_smul, smul_sub, smul_smul, sub_smul]; module
    · rcases Set.mem_singleton_iff.mp hx' with rfl
      simp only [unitaryGenerator_apply, map_sub, map_smul, smul_sub, smul_smul, sub_smul]; module
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

private lemma quadFactorPoly_monic_mp (a b : H) : (quadFactorPoly a b).Monic := by
  rw [quadFactorPoly_eq_factor]; exact (monic_X_sub_C _).mul (monic_X_sub_C _)

private lemma annihilatingPoly_monic_mp (a b : H) : (annihilatingPoly a b).Monic := by
  rw [annihilatingPoly_def]; exact monic_X.mul (quadFactorPoly_monic_mp a b)

private lemma edgeLinearPoly_eq_X_sub_C_mp (a b : H) :
    edgeLinearPoly a b = X - C (-2 * Complex.I * (symplecticForm a b : ℂ)) := by
  rw [edgeLinearPoly_def,
    show (-2 * Complex.I * (symplecticForm a b : ℂ)) =
      -(2 * Complex.I * (symplecticForm a b : ℂ)) by ring, map_neg, sub_neg_eq_add]

private lemma edgeLinearPoly_monic_mp (a b : H) : (edgeLinearPoly a b).Monic := by
  rw [edgeLinearPoly_eq_X_sub_C_mp]; exact monic_X_sub_C _

private lemma edgeAnnihilatingPoly_monic_mp (a b : H) : (edgeAnnihilatingPoly a b).Monic := by
  rw [edgeAnnihilatingPoly_def]; exact monic_X.mul (edgeLinearPoly_monic_mp a b)

private lemma aeval_apply_of_eigen {T : H →L[ℂ] H} {w : H} {μ : ℂ}
    (hw : T w = μ • w) (p : ℂ[X]) : Polynomial.aeval T p w = p.eval μ • w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_apply, hp, hq, eval_add, add_smul]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (T ^ k) w = μ ^ k • w := by
      intro k; induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hk, map_smul,
          hw, smul_smul, pow_succ]
    rw [aeval_monomial, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hpow, eval_monomial, smul_smul]

private lemma smul_add_smul_ne_zero_of_bigInner_ne_zero {a b : H} (hH : bigInner a b ≠ 0)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) : c₁ • b + c₂ • a ≠ 0 := by
  intro hsum
  have hb : b = (-(c₂ / c₁)) • a := by
    have h1 : c₁ • b = -(c₂ • a) := eq_neg_of_add_eq_zero_left hsum
    calc b = c₁⁻¹ • (c₁ • b) := by rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul]
      _ = (-(c₂ / c₁)) • a := by rw [h1, smul_neg, smul_smul, ← neg_smul]; ring_nf
  apply hH; rw [bigInner_def, hb, bigInnerSq_smul_right_mp, Real.sqrt_zero]

private lemma unitaryGenerator_apply_sub_smul_ne_zero {a b : H} (hH : bigInner a b ≠ 0)
    (z : ℂ) : unitaryGenerator a b a - z • a ≠ 0 := by
  have ha := bigInner_ne_zero_left_ne_zero_mp hH
  have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hrew : unitaryGenerator a b a - z • a =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • b + (-(⟪b, a⟫_ℂ + z)) • a := by
    rw [unitaryGenerator_apply, inner_self_eq_norm_sq_complex_mp]; module
  rw [hrew]
  exact smul_add_smul_ne_zero_of_bigInner_ne_zero hH ha_sq

private lemma eigenspace_step_left_mp {a b : H} {μ ν : ℂ}
    (hadd : μ + ν = -2 * Complex.I * (symplecticForm a b : ℂ))
    (hmul : μ * ν = (bigInnerSq a b : ℂ)) :
    unitaryGenerator a b (unitaryGenerator a b a - μ • a) =
      ν • (unitaryGenerator a b a - μ • a) := by
  have h0 := quadFactorPoly_aeval_apply_mem_span_mp
    (Submodule.subset_span (by simp : a ∈ ({a, b} : Set H)))
  have haeval_q : (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) a =
      unitaryGenerator a b (unitaryGenerator a b a) +
        (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b a +
        (bigInnerSq a b : ℂ) • a := by
    rw [quadFactorPoly_def, map_add, map_add, map_mul, aeval_C, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_apply, add_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      one_apply_eq_self, smul_apply, one_apply_eq_self, sq, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  rw [haeval_q] at h0
  have hω : (2 * Complex.I * (symplecticForm a b : ℂ)) = -(μ + ν) := by rw [hadd]; ring
  rw [hω, ← hmul] at h0
  rw [map_sub, map_smul]
  calc
    unitaryGenerator a b (unitaryGenerator a b a) - μ • unitaryGenerator a b a
        = unitaryGenerator a b (unitaryGenerator a b a) +
            (-(μ + ν)) • unitaryGenerator a b a + (μ * ν) • a +
            ν • (unitaryGenerator a b a - μ • a) := by module
    _ = ν • (unitaryGenerator a b a - μ • a) := by rw [h0, zero_add]

private lemma projOne_apply_left_ne_zero {a b : H} (hH : bigInner a b ≠ 0) :
    projOne a b a ≠ 0 := by
  have heig : unitaryGenerator a b (unitaryGenerator a b a - eigTwo a b • a) =
      eigOne a b • (unitaryGenerator a b a - eigTwo a b • a) :=
    eigenspace_step_left_mp (by rw [add_comm, eigOne_add_eigTwo])
      (by rw [mul_comm, eigOne_mul_eigTwo])
  have hcoef : (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ * eigOne a b ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero (eigOne_ne_zero hH)
      (sub_ne_zero.mpr (eigOne_ne_eigTwo hH)))) (eigOne_ne_zero hH)
  rw [projOne_def, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, heig, smul_smul]
  exact smul_ne_zero hcoef (unitaryGenerator_apply_sub_smul_ne_zero hH _)

private lemma projTwo_apply_left_ne_zero {a b : H} (hH : bigInner a b ≠ 0) :
    projTwo a b a ≠ 0 := by
  have heig : unitaryGenerator a b (unitaryGenerator a b a - eigOne a b • a) =
      eigTwo a b • (unitaryGenerator a b a - eigOne a b • a) :=
    eigenspace_step_left_mp (eigOne_add_eigTwo a b) (eigOne_mul_eigTwo a b)
  have hcoef : (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ * eigTwo a b ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero (eigTwo_ne_zero hH)
      (sub_ne_zero.mpr (eigOne_ne_eigTwo hH).symm))) (eigTwo_ne_zero hH)
  rw [projTwo_def, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, heig, smul_smul]
  exact smul_ne_zero hcoef (unitaryGenerator_apply_sub_smul_ne_zero hH _)

private lemma quadFactorPoly_dvd_of_aeval_eq_zero {a b : H} (hH : bigInner a b ≠ 0)
    {q : ℂ[X]} (hq : Polynomial.aeval (unitaryGenerator a b) q = 0) :
    quadFactorPoly a b ∣ q := by
  have hw1 : unitaryGenerator a b (projOne a b a) = eigOne a b • projOne a b a := by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun S : H →L[ℂ] H ↦ S a) (unitaryGenerator_comp_projOne (a := a) (b := b))
  have hw2 : unitaryGenerator a b (projTwo a b a) = eigTwo a b • projTwo a b a := by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun S : H →L[ℂ] H ↦ S a) (unitaryGenerator_comp_projTwo (a := a) (b := b))
  have hr1 : q.IsRoot (eigOne a b) := by
    have h0 : q.eval (eigOne a b) • projOne a b a = 0 := by
      rw [← aeval_apply_of_eigen hw1 q, hq, zero_apply]
    exact (smul_eq_zero.mp h0).resolve_right (projOne_apply_left_ne_zero hH)
  have hr2 : q.IsRoot (eigTwo a b) := by
    have h0 : q.eval (eigTwo a b) • projTwo a b a = 0 := by
      rw [← aeval_apply_of_eigen hw2 q, hq, zero_apply]
    exact (smul_eq_zero.mp h0).resolve_right (projTwo_apply_left_ne_zero hH)
  have hcop : IsCoprime (X - C (eigOne a b)) (X - C (eigTwo a b)) :=
    isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.mpr (eigOne_ne_eigTwo hH)))
  rw [quadFactorPoly_eq_factor]
  exact hcop.mul_dvd (dvd_iff_isRoot.mpr hr1) (dvd_iff_isRoot.mpr hr2)

/-- In the non-collinear regime `H(a, b) ≠ 0`, when `span ℂ {a, b} = ⊤`, the minimal polynomial
of `unitaryGenerator a b` over `ℂ` is `quadFactorPoly a b`. -/
theorem minpoly_unitaryGenerator_of_span_eq_top {a b : H} (hH : bigInner a b ≠ 0)
    (hspan : Submodule.span ℂ ({a, b} : Set H) = ⊤) :
    minpoly ℂ (unitaryGenerator a b) = quadFactorPoly a b := by
  have haeval : Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b) = 0 := by
    ext c; exact quadFactorPoly_aeval_apply_mem_span_mp (by rw [hspan]; trivial)
  refine (minpoly.unique ℂ (unitaryGenerator a b) (quadFactorPoly_monic_mp a b) haeval ?_).symm
  intro q hqm hqa
  exact Polynomial.degree_le_of_dvd (quadFactorPoly_dvd_of_aeval_eq_zero hH hqa) hqm.ne_zero

/-- In the non-collinear regime `H(a, b) ≠ 0`, when `span ℂ {a, b} ≠ ⊤`, the minimal
polynomial of `unitaryGenerator a b` over `ℂ` is `annihilatingPoly a b`. -/
theorem minpoly_unitaryGenerator_of_span_ne_top {a b : H} (hH : bigInner a b ≠ 0)
    (hspan : Submodule.span ℂ ({a, b} : Set H) ≠ ⊤) :
    minpoly ℂ (unitaryGenerator a b) = annihilatingPoly a b := by
  have hv_ex : ∃ v : H, v ∉ Submodule.span ℂ ({a, b} : Set H) := by
    by_contra hall; push Not at hall; apply hspan; ext x; simp [hall x]
  rcases hv_ex with ⟨v, hv⟩
  have ha := bigInner_ne_zero_left_ne_zero_mp hH
  have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  let α : ℂ := ⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)
  let u : H := b - α • a
  have hau : ⟪a, u⟫_ℂ = 0 := by
    simp only [u, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_complex_mp]
    field_simp [ha_sq]; ring
  have hu : u ≠ 0 := fun hu0 ↦ hH (by
    rw [bigInner_def, sub_eq_zero.mp hu0, bigInnerSq_smul_right_mp, Real.sqrt_zero])
  have hu_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let c : H := v - (⟪a, v⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a -
    (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u
  have hac : ⟪a, c⟫_ℂ = 0 := by
    simp only [c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_complex_mp, hau,
      mul_zero, sub_zero]; field_simp [ha_sq]; ring
  have huc : ⟪u, c⟫_ℂ = 0 := by
    have hua : ⟪u, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hau, map_zero]
    simp only [c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_complex_mp, hua,
      mul_zero, sub_zero]; field_simp [hu_sq]; ring
  have hbc : ⟪b, c⟫_ℂ = 0 := by
    have hb : b = u + α • a := by dsimp [u]; abel
    rw [hb, inner_add_left, inner_smul_left, huc, hac, mul_zero, add_zero]
  have hc0 : c ≠ 0 := by
    intro hc; apply hv
    have hv_eq : v = (⟪a, v⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ) -
        (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) * α) • a +
        (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • b := by
      have hc' : v = (⟪a, v⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a +
          (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u := by
        calc v = c + (⟪a, v⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a +
                (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u := by dsimp [c]; abel
          _ = _ := by rw [hc, zero_add]
      calc v = (⟪a, v⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a +
            (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u := hc'
        _ = (⟪a, v⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a +
            (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • (b - α • a) := rfl
        _ = _ := by module
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have htc : unitaryGenerator a b c = (0 : ℂ) • c := by
    simp [unitaryGenerator_apply, hac, hbc]
  refine (minpoly.unique ℂ (unitaryGenerator a b)
    (annihilatingPoly_monic_mp a b) (aeval_annihilatingPoly a b) ?_).symm
  intro q hqm hqa
  have hr0 : q.IsRoot 0 := by
    have h0 : q.eval 0 • c = 0 := by
      rw [← aeval_apply_of_eigen htc q, hqa, zero_apply]
    exact (smul_eq_zero.mp h0).resolve_right hc0
  have hcop1 : IsCoprime X (X - C (eigOne a b)) := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.mpr (eigOne_ne_zero hH).symm))
  have hcop2 : IsCoprime X (X - C (eigTwo a b)) := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.mpr (eigTwo_ne_zero hH).symm))
  have hcop : IsCoprime X (quadFactorPoly a b) := by
    rw [quadFactorPoly_eq_factor]; exact hcop1.mul_right hcop2
  have hdvd : annihilatingPoly a b ∣ q := by
    rw [annihilatingPoly_def]
    exact hcop.mul_dvd (by simpa using dvd_iff_isRoot.mpr hr0)
      (quadFactorPoly_dvd_of_aeval_eq_zero hH hqa)
  exact Polynomial.degree_le_of_dvd hdvd hqm.ne_zero

private lemma unitaryGenerator_apply_left_collinear_mp {a b : H} (hH : bigInner a b = 0) :
    unitaryGenerator a b a = (-2 * Complex.I * (symplecticForm a b : ℂ)) • a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hb := eq_smul_of_bigInnerSq_eq_zero_mp ha (by rw [← bigInner_sq, hH, sq, mul_zero])
    have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
    have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
    have hω' : ⟪a, b⟫_ℂ - ⟪b, a⟫_ℂ = -2 * Complex.I * (symplecticForm a b : ℂ) := by
      apply Complex.ext <;> simp [symplecticForm_def, hre, him]; ring
    rw [unitaryGenerator_apply, inner_self_eq_norm_sq_complex_mp]
    nth_rw 1 [hb]
    rw [smul_smul, mul_div_cancel₀ _ ha_sq, ← sub_smul, hω']

/-- In the collinear regime `H(a, b) = 0, unitaryGenerator a b ≠ 0`, when `span ℂ {a} = ⊤`, the
minimal polynomial of `unitaryGenerator a b` over `ℂ` is `edgeLinearPoly a b`. -/
theorem minpoly_unitaryGenerator_of_edge_span_eq_top {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0)
    (hspan : Submodule.span ℂ ({a} : Set H) = ⊤) :
    minpoly ℂ (unitaryGenerator a b) = edgeLinearPoly a b := by
  have ha := left_ne_zero_of_unitaryGenerator_ne_zero_mp ht
  have hta := unitaryGenerator_apply_left_collinear_mp hH
  have haeval : Polynomial.aeval (unitaryGenerator a b) (edgeLinearPoly a b) = 0 := by
    ext c
    rcases Submodule.mem_span_singleton.mp (by rw [hspan]; trivial :
        c ∈ Submodule.span ℂ ({a} : Set H)) with ⟨γ, rfl⟩
    rw [edgeLinearPoly_def, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      add_apply, smul_apply, one_apply_eq_self,
      map_smul, hta, smul_smul, smul_smul, ← add_smul, zero_apply]
    exact Eq.trans (congrArg (· • a) (by ring)) (zero_smul ℂ a)
  refine (minpoly.unique ℂ (unitaryGenerator a b)
    (edgeLinearPoly_monic_mp a b) haeval ?_).symm
  intro q hqm hqa
  have hr : q.IsRoot (-2 * Complex.I * (symplecticForm a b : ℂ)) := by
    have h0 : q.eval (-2 * Complex.I * (symplecticForm a b : ℂ)) • a = 0 := by
      rw [← aeval_apply_of_eigen hta q, hqa, zero_apply]
    exact (smul_eq_zero.mp h0).resolve_right ha
  have hdvd : edgeLinearPoly a b ∣ q := by
    rw [edgeLinearPoly_eq_X_sub_C_mp]; exact dvd_iff_isRoot.mpr hr
  exact Polynomial.degree_le_of_dvd hdvd hqm.ne_zero

/-- In the collinear regime `H(a, b) = 0, unitaryGenerator a b ≠ 0`, when `span ℂ {a} ≠ ⊤`, the
minimal polynomial of `unitaryGenerator a b` over `ℂ` is `edgeAnnihilatingPoly a b`. -/
theorem minpoly_unitaryGenerator_of_edge_span_ne_top {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0)
    (hspan : Submodule.span ℂ ({a} : Set H) ≠ ⊤) :
    minpoly ℂ (unitaryGenerator a b) = edgeAnnihilatingPoly a b := by
  have ha := left_ne_zero_of_unitaryGenerator_ne_zero_mp ht
  have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hb := eq_smul_of_bigInnerSq_eq_zero_mp ha (by rw [← bigInner_sq, hH, sq, mul_zero])
  have hv_ex : ∃ v : H, v ∉ Submodule.span ℂ ({a} : Set H) := by
    by_contra hall; push Not at hall; apply hspan; ext x; simp [hall x]
  rcases hv_ex with ⟨v, hv⟩
  let c : H := v - (⟪a, v⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
  have hac : ⟪a, c⟫_ℂ = 0 := by
    simp only [c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_complex_mp]
    field_simp [ha_sq]; ring
  have hbc : ⟪b, c⟫_ℂ = 0 := by rw [hb, inner_smul_left, hac, mul_zero]
  have hc0 : c ≠ 0 := fun hc ↦ hv (by
    rw [sub_eq_zero.mp hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have htc : unitaryGenerator a b c = (0 : ℂ) • c := by
    simp [unitaryGenerator_apply, hac, hbc]
  have hta := unitaryGenerator_apply_left_collinear_mp hH
  have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hμ : (-2 * Complex.I * (symplecticForm a b : ℂ)) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
  refine (minpoly.unique ℂ (unitaryGenerator a b)
    (edgeAnnihilatingPoly_monic_mp a b) (aeval_edgeAnnihilatingPoly hH) ?_).symm
  intro q hqm hqa
  have hr0 : q.IsRoot 0 := by
    have h0 : q.eval 0 • c = 0 := by
      rw [← aeval_apply_of_eigen htc q, hqa, zero_apply]
    exact (smul_eq_zero.mp h0).resolve_right hc0
  have hr1 : q.IsRoot (-2 * Complex.I * (symplecticForm a b : ℂ)) := by
    have h0 : q.eval (-2 * Complex.I * (symplecticForm a b : ℂ)) • a = 0 := by
      rw [← aeval_apply_of_eigen hta q, hqa, zero_apply]
    exact (smul_eq_zero.mp h0).resolve_right ha
  have hdvdX : X ∣ q := by simpa using dvd_iff_isRoot.mpr hr0
  have hdvdL : edgeLinearPoly a b ∣ q := by
    rw [edgeLinearPoly_eq_X_sub_C_mp]; exact dvd_iff_isRoot.mpr hr1
  have hcop : IsCoprime X (edgeLinearPoly a b) := by
    rw [edgeLinearPoly_eq_X_sub_C_mp]
    simpa using isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hμ.symm))
  have hdvd : edgeAnnihilatingPoly a b ∣ q := by
    rw [edgeAnnihilatingPoly_def]; exact hcop.mul_dvd hdvdX hdvdL
  exact Polynomial.degree_le_of_dvd hdvd hqm.ne_zero

end MinimalPolynomialClassification

end InnerProductSpace
