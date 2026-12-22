module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.WeakSolution

/-!
# Penalized Saddle-Point Problems and Uniform Braess Stability

This module develops continuous well-posedness and parameter-uniform stability for penalized
mixed saddle-point systems on real Hilbert spaces `X` and `M`:
$$a(x, y) + b(y, \lambda) = F(y) \quad (\forall y \in X), \qquad
  b(x, \mu) - \varepsilon^2 \langle \lambda, \mu \rangle_M = G(\mu) \quad (\forall \mu \in M),$$
following Braess's stability framework for saddle-point problems with penalty terms:

1. **Combined penalized saddle-point bilinear form (`ContinuousLinearMap.penalizedSaddleForm`)**:
   construction on the `L²`-product Hilbert space `WithLp 2 (X × M)` and evaluation/symmetry API.
2. **Uniform inf–sup stability and Nečas–Babuška isomorphism**: explicit positive inf–sup constant
   `penalizedSaddleInfSupConst α β ‖a‖ εMax` independent of `ε ∈ [-εMax, εMax]` whenever `a` is
   symmetric, globally positive semidefinite, and `α`-coercive on `b.ker`, and `b.flip` satisfies
   the LBB inf–sup condition with constant `β > 0`.
3. **Existence, uniqueness, and uniform stability (`existsUnique_penalizedSaddlePoint`,
   `penalizedSaddleSolution`, `penalizedSaddlePrimal`, `penalizedSaddleMultiplier`)**: unique
   solvability and `ε`-uniform a priori estimates on `[-εMax, εMax]`, with specialization to
   unit-bounded penalties `|ε| ≤ 1`.
4. **Domain-authentic non-vacuity and sharpness witnesses**: concrete realization on
   `EuclideanSpace ℝ (Fin 2) × ℝ` where `a` is positive semidefinite without global coercivity
   and `ε` varies across `[-1, 1]`.

## Main declarations

- `ContinuousLinearMap.penalizedSaddleForm`, `ContinuousLinearMap.penalizedSaddleForm_def`,
  `ContinuousLinearMap.penalizedSaddleForm_apply`, `ContinuousLinearMap.penalizedSaddleForm_symm`.
- `ContinuousLinearMap.penalizedSaddleInfSupConst`,
  `ContinuousLinearMap.penalizedSaddleInfSupConst_pos`,
  `ContinuousLinearMap.penalizedSaddleForm_satisfiesInfSupWith`,
  `ContinuousLinearMap.penalizedSaddleForm_isAdjointNondegenerate`.
- `ContinuousLinearMap.existsUnique_penalizedSaddlePoint`,
  `ContinuousLinearMap.penalizedSaddleSolution`,
  `ContinuousLinearMap.penalizedSaddlePrimal`,
  `ContinuousLinearMap.penalizedSaddleMultiplier`,
  `ContinuousLinearMap.penalizedSaddlePrimal_eq`,
  `ContinuousLinearMap.penalizedSaddleConstraint_eq`,
  `ContinuousLinearMap.eq_penalizedSaddleSolution`,
  `ContinuousLinearMap.norm_penalizedSaddleSolution_le`,
  `ContinuousLinearMap.norm_penalizedSaddlePrimal_le`,
  `ContinuousLinearMap.norm_penalizedSaddleMultiplier_le`,
  `ContinuousLinearMap.existsUnique_penalizedSaddlePoint_of_abs_le_one`.
- `ContinuousLinearMap.semidefSaddlePrimalWitness`,
  `ContinuousLinearMap.penalizedSaddleWitness_hypotheses`,
  `ContinuousLinearMap.penalizedSaddleWitness_existsUnique`.

## References

* Kent-Andre Mardal, Jarle Sogn, Marius Zeinhofer, *Variational Formulations of the Strong
  Formulation - Forward and Inverse Modeling using Isogeometric Analysis and Physics-Informed
  Networks*, arXiv:2312.03496 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### 1. Combined Penalized Saddle-Point Bilinear Form -/

section BilinearForm

variable {X : Type*} {M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- Combined symmetric bilinear form on `WithLp 2 (X × M)` associated with the penalized
saddle-point system `a x y + b y lam = F y` and `b x mu - ε ^ 2 * ⟪lam, mu⟫_ℝ = G mu`. -/
noncomputable def penalizedSaddleForm (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ) (ε : ℝ) :
    WithLp 2 (X × M) →L[ℝ] WithLp 2 (X × M) →L[ℝ] ℝ :=
  let π₁ : WithLp 2 (X × M) →L[ℝ] X :=
    (fst ℝ X M).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X M).toContinuousLinearMap
  let π₂ : WithLp 2 (X × M) →L[ℝ] M :=
    (snd ℝ X M).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X M).toContinuousLinearMap
  let innM : M →L[ℝ] M →L[ℝ] ℝ := (innerSL ℝ : M →L[ℝ] M →L[ℝ] ℝ)
  a.bilinearComp π₁ π₁ + (b.bilinearComp π₁ π₂).flip + b.bilinearComp π₁ π₂ -
    (ε ^ 2) • (innM.bilinearComp π₂ π₂)

/-- Definitional unfolding of `ContinuousLinearMap.penalizedSaddleForm`. -/
lemma penalizedSaddleForm_def (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ) (ε : ℝ) :
    penalizedSaddleForm a b ε =
      let π₁ : WithLp 2 (X × M) →L[ℝ] X :=
        (fst ℝ X M).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X M).toContinuousLinearMap
      let π₂ : WithLp 2 (X × M) →L[ℝ] M :=
        (snd ℝ X M).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X M).toContinuousLinearMap
      let innM : M →L[ℝ] M →L[ℝ] ℝ := (innerSL ℝ : M →L[ℝ] M →L[ℝ] ℝ)
      a.bilinearComp π₁ π₁ + (b.bilinearComp π₁ π₂).flip + b.bilinearComp π₁ π₂ -
        (ε ^ 2) • (innM.bilinearComp π₂ π₂) := by
  rfl

/-- Pointwise evaluation formula for `ContinuousLinearMap.penalizedSaddleForm`. -/
@[simp, grind =]
lemma penalizedSaddleForm_apply (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ) (ε : ℝ)
    (p q : WithLp 2 (X × M)) :
    penalizedSaddleForm a b ε p q =
      a p.ofLp.1 q.ofLp.1 + b q.ofLp.1 p.ofLp.2 + b p.ofLp.1 q.ofLp.2 -
        ε ^ 2 * ⟪p.ofLp.2, q.ofLp.2⟫_ℝ := by
  rfl

/-- Symmetry of `ContinuousLinearMap.penalizedSaddleForm` whenever `a` is symmetric. -/
theorem penalizedSaddleForm_symm {a : X →L[ℝ] X →L[ℝ] ℝ} (ha_symm : ∀ x y : X, a x y = a y x)
    (b : X →L[ℝ] M →L[ℝ] ℝ) (ε : ℝ) (p q : WithLp 2 (X × M)) :
    penalizedSaddleForm a b ε p q = penalizedSaddleForm a b ε q p := by
  simp only [penalizedSaddleForm_apply, ha_symm p.ofLp.1 q.ofLp.1,
    real_inner_comm p.ofLp.2 q.ofLp.2]
  ring

end BilinearForm

/-! ### 2. Parameter-Uniform Inf–Sup Stability and Braess Well-Posedness -/

section BraessStability

variable {X : Type*} {M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- Explicit parameter-uniform inf–sup constant for `penalizedSaddleForm a b ε` valid across all
`ε` with `|ε| ≤ εMax`, depending only on the kernel coercivity constant `α`, the LBB constant `β`,
the operator norm `normA = ‖a‖`, and the penalty envelope `εMax`. -/
noncomputable def penalizedSaddleInfSupConst (α β normA εMax : ℝ) : ℝ :=
  let δ := min 1 (β ^ 2 / (normA + 1))
  let c₁ := min (α / 16) (β / (8 * (normA / α + 1) ^ (1 / 2 : ℝ) + 1))
  let θ := min (1 / 2) (β / (8 * (normA / α + 1) ^ (1 / 2 : ℝ) * (εMax ^ 2 + 1) + 1))
  min c₁ ((δ / 2) * θ ^ 2 / (1 + δ / β))

/-- Definitional unfolding of `ContinuousLinearMap.penalizedSaddleInfSupConst`. -/
lemma penalizedSaddleInfSupConst_def (α β normA εMax : ℝ) :
    penalizedSaddleInfSupConst α β normA εMax =
      let δ := min 1 (β ^ 2 / (normA + 1))
      let c₁ := min (α / 16) (β / (8 * (normA / α + 1) ^ (1 / 2 : ℝ) + 1))
      let θ := min (1 / 2) (β / (8 * (normA / α + 1) ^ (1 / 2 : ℝ) * (εMax ^ 2 + 1) + 1))
      min c₁ ((δ / 2) * θ ^ 2 / (1 + δ / β)) := by
  rfl

/-- Positivity of `ContinuousLinearMap.penalizedSaddleInfSupConst` whenever `0 < α`, `0 < β`,
and `0 ≤ normA`. -/
theorem penalizedSaddleInfSupConst_pos {α β normA εMax : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hnormA : 0 ≤ normA) :
    0 < penalizedSaddleInfSupConst α β normA εMax := by
  rw [penalizedSaddleInfSupConst_def]
  dsimp only
  have hδ : 0 < min 1 (β ^ 2 / (normA + 1)) := lt_min zero_lt_one (by positivity)
  have hc₁ : 0 < min (α / 16) (β / (8 * (normA / α + 1) ^ (1 / 2 : ℝ) + 1)) :=
    lt_min (by positivity) (by positivity)
  have hθ : 0 < min (1 / 2) (β / (8 * (normA / α + 1) ^ (1 / 2 : ℝ) * (εMax ^ 2 + 1) + 1)) :=
    lt_min (by norm_num) (by positivity)
  exact lt_min hc₁ (by positivity)

/-- Right inverse to `b : X →L[ℝ] StrongDual ℝ M` under `b.flip.SatisfiesInfSupWith β`, landing in
`(b.ker)ᗮ` with operator norm at most `β⁻¹`. -/
private lemma exists_rightInverse_of_infSup (b : X →L[ℝ] M →L[ℝ] ℝ) {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) :
    ∃ R : StrongDual ℝ M →L[ℝ] X, ‖R‖ ≤ β⁻¹ ∧
      (∀ (g : StrongDual ℝ M) (v₀ : X), v₀ ∈ b.ker → ⟪R g, v₀⟫_ℝ = 0) ∧
      (∀ (g : StrongDual ℝ M) (mu : M), b (R g) mu = g mu) := by
  let S : M →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip
  have hS_inner (mu : M) (v : X) : ⟪S mu, v⟫_ℝ = b v mu := by
    change ⟪(InnerProductSpace.toDual ℝ X).symm (b.flip mu), v⟫_ℝ = b v mu
    exact InnerProductSpace.toDual_symm_apply
  have hS_norm (mu : M) : ‖S mu‖ = ‖b.flip mu‖ :=
    (InnerProductSpace.toDual ℝ X).symm.norm_map (b.flip mu)
  have hS_bound (mu : M) : β * ‖(LinearMap.id : M →ₗ[ℝ] M) mu‖ ≤ ‖S.toLinearMap mu‖ := by
    simpa [hS_norm] using hb.mul_norm_le mu
  obtain ⟨R₀, hR₀_norm, hR₀_mem, hR₀_eq⟩ :=
    LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
      S.toLinearMap (LinearMap.id : M →ₗ[ℝ] M) hb.pos hS_bound
  let R : StrongDual ℝ M →L[ℝ] X :=
    R₀.comp (InnerProductSpace.toDual ℝ M).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨R, ?_, ?_, ?_⟩
  · refine R.opNorm_le_bound (inv_nonneg.mpr hb.pos.le) fun g ↦ ?_
    calc ‖R g‖ = ‖R₀ ((InnerProductSpace.toDual ℝ M).symm g)‖ := rfl
      _ ≤ ‖R₀‖ * ‖(InnerProductSpace.toDual ℝ M).symm g‖ := R₀.le_opNorm _
      _ = ‖R₀‖ * ‖g‖ := by rw [(InnerProductSpace.toDual ℝ M).symm.norm_map]
      _ ≤ β⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_right hR₀_norm (norm_nonneg g)
  · intro g v₀ hv₀
    have hv₀orth : v₀ ∈ S.toLinearMap.rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨mu, rfl⟩
      have hbq : b v₀ mu = 0 := by
        have hker : b v₀ = 0 := hv₀
        simp [hker]
      rw [show S.toLinearMap mu = S mu from rfl, hS_inner, hbq]
    have hRg_mem : R g ∈ S.toLinearMap.rangeᗮᗮ := hR₀_mem _
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hRg_mem v₀ hv₀orth
  · intro g mu
    have h1 := hR₀_eq ((InnerProductSpace.toDual ℝ M).symm g) mu
    rw [real_inner_comm] at h1
    calc b (R g) mu = ⟪S mu, R g⟫_ℝ := (hS_inner mu (R g)).symm
      _ = ⟪(InnerProductSpace.toDual ℝ M).symm g, mu⟫_ℝ := h1
      _ = g mu := InnerProductSpace.toDual_symm_apply

/-- Orthogonal projection decomposition `x = x₀ + xOrth` with `x₀ ∈ b.ker` and
`‖xOrth‖ ≤ β⁻¹ * ‖b x‖` under `b.flip.SatisfiesInfSupWith β`. -/
private lemma exists_ker_decomp_norm_le (b : X →L[ℝ] M →L[ℝ] ℝ) {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) (x : X) :
    ∃ x₀ xOrth : X, x₀ ∈ b.ker ∧ x = x₀ + xOrth ∧ ‖xOrth‖ ≤ β⁻¹ * ‖b x‖ := by
  let S : M →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip
  have hS_inner (mu : M) (v : X) : ⟪S mu, v⟫_ℝ = b v mu := by
    change ⟪(InnerProductSpace.toDual ℝ X).symm (b.flip mu), v⟫_ℝ = b v mu
    exact InnerProductSpace.toDual_symm_apply
  have hS_norm (mu : M) : ‖S mu‖ = ‖b.flip mu‖ :=
    (InnerProductSpace.toDual ℝ X).symm.norm_map (b.flip mu)
  have hanti : AntilipschitzWith β⁻¹.toNNReal S := by
    refine S.antilipschitz_of_bound fun mu ↦ ?_
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hb.pos.le),
      le_inv_mul_iff₀ hb.pos, hS_norm]
    exact hb.mul_norm_le mu
  have hclosed : IsClosed (S.range : Set X) := hanti.isClosed_range S.uniformContinuous
  have : CompleteSpace S.range := hclosed.completeSpace_coe
  let xOrth : X := Submodule.starProjection S.range x
  let x₀ : X := x - xOrth
  have hxOrth_mem : xOrth ∈ S.range := Submodule.starProjection_apply_mem S.range x
  have hx₀_orth : x₀ ∈ S.rangeᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hx₀_ker : x₀ ∈ b.ker := by
    rw [LinearMap.mem_ker]
    ext mu
    have h1 := (Submodule.mem_orthogonal S.range x₀).mp hx₀_orth (S mu) ⟨mu, rfl⟩
    rw [hS_inner] at h1
    exact h1
  obtain ⟨mu, hmu⟩ := hxOrth_mem
  have hmu' : S mu = xOrth := hmu
  have hxOrth_norm : ‖xOrth‖ ≤ β⁻¹ * ‖b x‖ := by
    by_cases hmu0 : mu = 0
    · have hxOrth0 : xOrth = 0 := by rw [← hmu', hmu0, map_zero]
      rw [hxOrth0, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hb.pos.le) (norm_nonneg _)
    · have hmupos : 0 < ‖mu‖ := norm_pos_iff.mpr hmu0
      have hsq : ‖xOrth‖ ^ 2 ≤ ‖b x‖ * ‖mu‖ := by
        calc ‖xOrth‖ ^ 2 = ⟪xOrth, xOrth⟫_ℝ := (real_inner_self_eq_norm_sq xOrth).symm
          _ = ⟪S mu, xOrth⟫_ℝ := by rw [hmu']
          _ = b xOrth mu := hS_inner mu xOrth
          _ = b (x - x₀) mu := by
              have hsub : xOrth = x - x₀ := by simp [x₀]
              rw [hsub]
          _ = b x mu - b x₀ mu := by simp [map_sub]
          _ = b x mu := by
              have hker : b x₀ = 0 := hx₀_ker
              simp [hker]
          _ ≤ ‖b x mu‖ := Real.le_norm_self _
          _ ≤ ‖b x‖ * ‖mu‖ := (b x).le_opNorm mu
      have hmul : ‖xOrth‖ ^ 2 ≤ ‖b x‖ * (β⁻¹ * ‖xOrth‖) := by
        have hmu_le : ‖mu‖ ≤ β⁻¹ * ‖xOrth‖ := by
          rw [le_inv_mul_iff₀ hb.pos, ← hmu', hS_norm]
          exact hb.mul_norm_le mu
        exact hsq.trans (mul_le_mul_of_nonneg_left hmu_le (norm_nonneg _))
      by_cases hxOrth0 : xOrth = 0
      · rw [hxOrth0, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hb.pos.le) (norm_nonneg _)
      · have hxOrthpos : 0 < ‖xOrth‖ := norm_pos_iff.mpr hxOrth0
        have hlin : ‖xOrth‖ ≤ ‖b x‖ * β⁻¹ := by
          refine le_of_mul_le_mul_right ?_ hxOrthpos
          calc ‖xOrth‖ * ‖xOrth‖ = ‖xOrth‖ ^ 2 := (sq _).symm
            _ ≤ ‖b x‖ * (β⁻¹ * ‖xOrth‖) := hmul
            _ = (‖b x‖ * β⁻¹) * ‖xOrth‖ := by ring
        rwa [mul_comm] at hlin
  exact ⟨x₀, xOrth, hx₀_ker, by simp [x₀], hxOrth_norm⟩

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ M] [CompleteSpace M] in
/-- Norm squared identity `‖WithLp.toLp 2 (x, lam)‖ ^ 2 = ‖x‖ ^ 2 + ‖lam‖ ^ 2`. -/
private lemma lpProd_norm_sq (x : X) (lam : M) :
    ‖WithLp.toLp 2 (x, lam)‖ ^ 2 = ‖x‖ ^ 2 + ‖lam‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ M] [CompleteSpace M] in
private lemma fst_norm_le_lpProd (p : WithLp 2 (X × M)) : ‖p.ofLp.1‖ ≤ ‖p‖ := by
  have hsq : ‖p.ofLp.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := lpProd_norm_sq p.ofLp.1 p.ofLp.2
    rw [WithLp.toLp_ofLp] at h
    nlinarith [sq_nonneg ‖p.ofLp.2‖]
  nlinarith [norm_nonneg p.ofLp.1, norm_nonneg p]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ M] [CompleteSpace M] in
private lemma snd_norm_le_lpProd (p : WithLp 2 (X × M)) : ‖p.ofLp.2‖ ≤ ‖p‖ := by
  have hsq : ‖p.ofLp.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := lpProd_norm_sq p.ofLp.1 p.ofLp.2
    rw [WithLp.toLp_ofLp] at h
    nlinarith [sq_nonneg ‖p.ofLp.1‖]
  nlinarith [norm_nonneg p.ofLp.2, norm_nonneg p]

/-- **Parameter-Uniform Penalized Inf–Sup Stability.** Let `X` and `M` be real Hilbert spaces,
`a : X →L[ℝ] X →L[ℝ] ℝ` symmetric, globally positive semidefinite, and `α`-coercive on `b.ker`,
and `b : X →L[ℝ] M →L[ℝ] ℝ` satisfying the LBB condition `b.flip.SatisfiesInfSupWith β`. Then
for every `ε` with `|ε| ≤ εMax`, `penalizedSaddleForm a b ε` satisfies the trial inf–sup
condition with the `ε`-independent constant `penalizedSaddleInfSupConst α β ‖a‖ εMax`. -/
theorem penalizedSaddleForm_satisfiesInfSupWith {a : X →L[ℝ] X →L[ℝ] ℝ}
    {b : X →L[ℝ] M →L[ℝ] ℝ} {α β ε εMax : ℝ}
    (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x) (ha_nonneg : ∀ x : X, 0 ≤ a x x)
    (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax) :
    (penalizedSaddleForm a b ε).SatisfiesInfSupWith
      (penalizedSaddleInfSupConst α β ‖a‖ εMax) := by
  have hβ : 0 < β := hb.pos
  have hnormA : 0 ≤ ‖a‖ := norm_nonneg a
  have hεMax : 0 ≤ εMax := (abs_nonneg ε).trans hε
  have hε_sq : ε ^ 2 ≤ εMax ^ 2 := by
    have habs : |ε| ^ 2 ≤ εMax ^ 2 := sq_le_sq.mpr
      (by rw [abs_abs, abs_of_nonneg hεMax]; exact hε)
    simpa [sq_abs] using habs
  rw [satisfiesInfSupWith_iff]
  refine ⟨penalizedSaddleInfSupConst_pos hα hβ hnormA, fun p ↦ ?_⟩
  set x : X := p.ofLp.1
  set lam : M := p.ofLp.2
  set A := penalizedSaddleForm a b ε
  set U := ‖p‖
  by_cases hU0 : U = 0
  · have hp0 : p = 0 := norm_eq_zero.mp hU0
    have hU0' : U = 0 := hU0
    rw [hp0, map_zero, norm_zero, hU0', mul_zero]
  have hUpos : 0 < U := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hU0)
  have hU_sq : U ^ 2 = ‖x‖ ^ 2 + ‖lam‖ ^ 2 := lpProd_norm_sq x lam
  generalize hδ_def : min 1 (β ^ 2 / (‖a‖ + 1)) = δ
  generalize hK_def : (‖a‖ / α + 1) ^ (1 / 2 : ℝ) = K
  generalize hc₁_def : min (α / 16) (β / (8 * K + 1)) = c₁
  generalize hθ_def : min (1 / 2) (β / (8 * K * (εMax ^ 2 + 1) + 1)) = θ
  have hK_pos : 0 < K := by rw [← hK_def]; positivity
  have hδ_pos : 0 < δ := by rw [← hδ_def]; exact lt_min zero_lt_one (by positivity)
  have hc₁_pos : 0 < c₁ := by rw [← hc₁_def]; exact lt_min (by positivity) (by positivity)
  have hθ_pos : 0 < θ := by rw [← hθ_def]; exact lt_min (by norm_num) (by positivity)
  have hθ_le_half : θ ≤ 1 / 2 := by rw [← hθ_def]; exact min_le_left _ _
  have hax_le : a x x ≤ ‖A p‖ * U := by
    let v₁ : WithLp 2 (X × M) := WithLp.toLp 2 (x, -lam)
    have hv1_norm : ‖v₁‖ = U := by
      have hsq : ‖v₁‖ ^ 2 = U ^ 2 := by
        rw [lpProd_norm_sq, norm_neg, hU_sq]
      nlinarith [norm_nonneg v₁, norm_nonneg p]
    have hval1 : A p v₁ = a x x + ε ^ 2 * ‖lam‖ ^ 2 := by
      simp only [A, v₁, x, lam, penalizedSaddleForm_apply, map_neg, inner_neg_right,
        real_inner_self_eq_norm_sq]
      ring
    have h1 : a x x ≤ A p v₁ := by
      rw [hval1]
      nlinarith [sq_nonneg ε, sq_nonneg ‖lam‖]
    calc a x x ≤ A p v₁ := h1
      _ ≤ ‖A p v₁‖ := Real.le_norm_self _
      _ ≤ ‖A p‖ * ‖v₁‖ := (A p).le_opNorm v₁
      _ = ‖A p‖ * U := by rw [hv1_norm]
  by_cases hlam : θ * U < ‖lam‖
  · obtain ⟨R, hR_norm, -, hR_eq⟩ := exists_rightInverse_of_infSup b hb
    let w : X := R ((InnerProductSpace.toDual ℝ M) lam)
    have hw_norm : ‖w‖ ≤ β⁻¹ * ‖lam‖ := by
      calc ‖w‖ ≤ ‖R‖ * ‖(InnerProductSpace.toDual ℝ M) lam‖ := R.le_opNorm _
        _ = ‖R‖ * ‖lam‖ := by rw [(InnerProductSpace.toDual ℝ M).norm_map]
        _ ≤ β⁻¹ * ‖lam‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg lam)
    have hbw : b w lam = ‖lam‖ ^ 2 := by
      rw [hR_eq, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
    have ha_quad : 0 ≤ a (x + δ • w) (x + δ • w) := ha_nonneg _
    have ha_expand : a (x + δ • w) (x + δ • w) =
        a x x + 2 * δ * a x w + δ ^ 2 * a w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha_symm w x]
      ring
    have haww_le : a w w ≤ ‖a‖ * β⁻¹ ^ 2 * ‖lam‖ ^ 2 := by
      calc a w w ≤ ‖a w w‖ := Real.le_norm_self _
        _ ≤ ‖a‖ * ‖w‖ * ‖w‖ := a.le_opNorm₂ w w
        _ = ‖a‖ * ‖w‖ ^ 2 := by ring
        _ ≤ ‖a‖ * (β⁻¹ * ‖lam‖) ^ 2 := by gcongr
        _ = ‖a‖ * β⁻¹ ^ 2 * ‖lam‖ ^ 2 := by ring
    have hδ_bound : δ * ‖a‖ * β⁻¹ ^ 2 ≤ 1 := by
      have hδ_le : δ ≤ β ^ 2 / (‖a‖ + 1) := by rw [← hδ_def]; exact min_le_right _ _
      have h1 : δ * (‖a‖ + 1) ≤ β ^ 2 := (le_div_iff₀ (by positivity)).mp hδ_le
      have h2 : δ * ‖a‖ ≤ β ^ 2 := by nlinarith
      calc δ * ‖a‖ * β⁻¹ ^ 2 ≤ β ^ 2 * β⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 1 := by field_simp
    let v₂ : WithLp 2 (X × M) := WithLp.toLp 2 (x + δ • w, -lam)
    have hax_plus : (δ / 2) * ‖lam‖ ^ 2 ≤ A p v₂ := by
      have hval2 : A p v₂ = a x x + δ * a x w + δ * b w lam + ε ^ 2 * ‖lam‖ ^ 2 := by
        simp only [A, v₂, x, lam, penalizedSaddleForm_apply, map_add, map_smul, map_neg, add_apply,
          smul_apply, smul_eq_mul, inner_neg_right, real_inner_self_eq_norm_sq]
        ring
      rw [hval2, hbw]
      have h_semidef : 0 ≤ a x x + 2 * δ * a x w + δ ^ 2 * a w w := by linarith
      have h_eps : 0 ≤ ε ^ 2 * ‖lam‖ ^ 2 := mul_nonneg (sq_nonneg ε) (sq_nonneg ‖lam‖)
      have h_aww : δ ^ 2 * a w w ≤ δ * ‖lam‖ ^ 2 := by
        calc δ ^ 2 * a w w ≤ δ ^ 2 * (‖a‖ * β⁻¹ ^ 2 * ‖lam‖ ^ 2) :=
              mul_le_mul_of_nonneg_left haww_le (sq_nonneg δ)
          _ = δ * (δ * ‖a‖ * β⁻¹ ^ 2) * ‖lam‖ ^ 2 := by ring
          _ ≤ δ * 1 * ‖lam‖ ^ 2 := by gcongr
          _ = δ * ‖lam‖ ^ 2 := by ring
      linarith [ha_nonneg x]
    have hv2_norm : ‖v₂‖ ≤ (1 + δ / β) * U := by
      have hw_le : ‖x + δ • w‖ ≤ ‖x‖ + (δ / β) * ‖lam‖ := by
        calc ‖x + δ • w‖ ≤ ‖x‖ + ‖δ • w‖ := norm_add_le _ _
          _ = ‖x‖ + δ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
          _ ≤ ‖x‖ + δ * (β⁻¹ * ‖lam‖) := by gcongr
          _ = ‖x‖ + (δ / β) * ‖lam‖ := by rw [div_eq_mul_inv]; ring
      have h1 : ‖x + δ • w‖ ^ 2 ≤ (‖x‖ + (δ / β) * ‖lam‖) ^ 2 :=
        sq_le_sq.mpr
          (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hw_le)
      have h2 : 2 * (δ / β) * ‖x‖ * ‖lam‖ ≤ (δ / β) * U ^ 2 := by
        have hdiff : 0 ≤ (δ / β) * (‖x‖ - ‖lam‖) ^ 2 := by positivity
        have halg : 2 * (δ / β) * ‖x‖ * ‖lam‖ ≤ (δ / β) * (‖x‖ ^ 2 + ‖lam‖ ^ 2) := by linarith
        rwa [← hU_sq] at halg
      have hlam_sq : ‖lam‖ ^ 2 ≤ U ^ 2 := by linarith [sq_nonneg ‖x‖]
      have hsq2 : ‖v₂‖ ^ 2 ≤ ((1 + δ / β) * U) ^ 2 := by
        calc ‖v₂‖ ^ 2 = ‖x + δ • w‖ ^ 2 + ‖lam‖ ^ 2 := by rw [lpProd_norm_sq, norm_neg]
          _ ≤ (‖x‖ + (δ / β) * ‖lam‖) ^ 2 + ‖lam‖ ^ 2 := add_le_add_left h1 _
          _ = (‖x‖ ^ 2 + ‖lam‖ ^ 2) + 2 * (δ / β) * ‖x‖ * ‖lam‖ +
                (δ / β) ^ 2 * ‖lam‖ ^ 2 := by ring
          _ ≤ U ^ 2 + (δ / β) * U ^ 2 + (δ / β) ^ 2 * U ^ 2 := by
              rw [← hU_sq]
              have : (δ / β) ^ 2 * ‖lam‖ ^ 2 ≤ (δ / β) ^ 2 * U ^ 2 := by gcongr
              linarith
          _ ≤ U ^ 2 + 2 * (δ / β) * U ^ 2 + (δ / β) ^ 2 * U ^ 2 := by
              have : 0 ≤ (δ / β) * U ^ 2 := by positivity
              linarith
          _ = ((1 + δ / β) * U) ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg v₂) (by positivity)).mp hsq2
    have hlow : (δ / 2) * θ ^ 2 * U ^ 2 ≤ ‖A p‖ * ((1 + δ / β) * U) := by
      have hθlam : (θ * U) ^ 2 ≤ ‖lam‖ ^ 2 :=
        sq_le_sq.mpr
          (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]; exact hlam.le)
      calc (δ / 2) * θ ^ 2 * U ^ 2 = (δ / 2) * (θ * U) ^ 2 := by ring
        _ ≤ (δ / 2) * ‖lam‖ ^ 2 := by gcongr
        _ ≤ A p v₂ := hax_plus
        _ ≤ ‖A p v₂‖ := Real.le_norm_self _
        _ ≤ ‖A p‖ * ‖v₂‖ := (A p).le_opNorm v₂
        _ ≤ ‖A p‖ * ((1 + δ / β) * U) :=
            mul_le_mul_of_nonneg_left hv2_norm (norm_nonneg _)
    have hbranch2 : ((δ / 2) * θ ^ 2 / (1 + δ / β)) * U ≤ ‖A p‖ := by
      have hpos1 : 0 < 1 + δ / β := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos1]
      refine le_of_mul_le_mul_right ?_ hUpos
      calc (δ / 2) * θ ^ 2 * U * U = (δ / 2) * θ ^ 2 * U ^ 2 := by ring
        _ ≤ ‖A p‖ * ((1 + δ / β) * U) := hlow
        _ = ‖A p‖ * (1 + δ / β) * U := by ring
    rw [penalizedSaddleInfSupConst_def]
    dsimp only
    rw [hδ_def, hK_def, hc₁_def, hθ_def]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hUpos.le).trans hbranch2
  · push Not at hlam
    have hx_sq_ge : (3 / 4) * U ^ 2 ≤ ‖x‖ ^ 2 := by
      have hlam_sq : ‖lam‖ ^ 2 ≤ (1 / 4) * U ^ 2 := by
        have h1 : ‖lam‖ ≤ (1 / 2) * U :=
          hlam.trans (mul_le_mul_of_nonneg_right hθ_le_half hUpos.le)
        nlinarith [norm_nonneg lam]
      linarith
    have hbx_le : ‖b x‖ ≤ ‖A p‖ + εMax ^ 2 * ‖lam‖ := by
      refine (b x).opNorm_le_bound (by positivity) fun mu ↦ ?_
      let q₀ : WithLp 2 (X × M) := WithLp.toLp 2 (0, mu)
      have hval3 : b x mu = A p q₀ + ε ^ 2 * ⟪lam, mu⟫_ℝ := by
        simp [A, q₀, x, lam, penalizedSaddleForm_apply]
      have hmu_norm : ‖q₀‖ = ‖mu‖ := by
        have hsq : ‖q₀‖ ^ 2 = ‖mu‖ ^ 2 := by rw [lpProd_norm_sq]; simp
        exact (sq_eq_sq₀ (norm_nonneg q₀) (norm_nonneg mu)).mp hsq
      calc ‖b x mu‖ = ‖A p q₀ + ε ^ 2 * ⟪lam, mu⟫_ℝ‖ := by rw [hval3]
        _ ≤ ‖A p q₀‖ + ‖ε ^ 2 * ⟪lam, mu⟫_ℝ‖ := norm_add_le _ _
        _ ≤ ‖A p‖ * ‖q₀‖ + ε ^ 2 * |⟪lam, mu⟫_ℝ| := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)]
            exact add_le_add ((A p).le_opNorm q₀) le_rfl
        _ ≤ ‖A p‖ * ‖mu‖ + εMax ^ 2 * (‖lam‖ * ‖mu‖) := by
            rw [hmu_norm]
            gcongr
            exact abs_real_inner_le_norm lam mu
        _ = (‖A p‖ + εMax ^ 2 * ‖lam‖) * ‖mu‖ := by ring
    obtain ⟨x₀, xOrth, hx₀_ker, hx_decomp, hxOrth_norm⟩ := exists_ker_decomp_norm_le b hb x
    by_contra hlt_c₀
    push Not at hlt_c₀
    have hc₀_le : penalizedSaddleInfSupConst α β ‖a‖ εMax ≤ c₁ := by
      rw [penalizedSaddleInfSupConst_def]
      dsimp only
      rw [hδ_def, hK_def, hc₁_def, hθ_def]
      exact min_le_left _ _
    have hN_lt_c₁ : ‖A p‖ < c₁ * U :=
      lt_of_lt_of_le hlt_c₀ (mul_le_mul_of_nonneg_right hc₀_le hUpos.le)
    have hK_sq : K ^ 2 = ‖a‖ / α + 1 := by
      rw [← hK_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hax₀_le : a x₀ x₀ ≤ 2 * a x x + 2 * a xOrth xOrth := by
      have hquad : 0 ≤ a (x₀ + (2 : ℝ) • xOrth) (x₀ + (2 : ℝ) • xOrth) := ha_nonneg _
      have h1 : a (x₀ + (2 : ℝ) • xOrth) (x₀ + (2 : ℝ) • xOrth) =
          a x₀ x₀ + 4 * a x₀ xOrth + 4 * a xOrth xOrth := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha_symm xOrth x₀]
        ring
      have h2 : a x x = a x₀ x₀ + 2 * a x₀ xOrth + a xOrth xOrth := by
        rw [hx_decomp]
        simp only [map_add, add_apply, ha_symm xOrth x₀]
        ring
      linarith
    have haxOrth_le : a xOrth xOrth ≤ ‖a‖ * ‖xOrth‖ ^ 2 := by
      calc a xOrth xOrth ≤ ‖a xOrth xOrth‖ := Real.le_norm_self _
        _ ≤ ‖a‖ * ‖xOrth‖ * ‖xOrth‖ := a.le_opNorm₂ xOrth xOrth
        _ = ‖a‖ * ‖xOrth‖ ^ 2 := by ring
    have hx₀_sq : ‖x₀‖ ^ 2 ≤ (2 / α) * (‖A p‖ * U) + (2 * ‖a‖ / α) * ‖xOrth‖ ^ 2 := by
      have hαx₀ : α * ‖x₀‖ ^ 2 ≤ 2 * (‖A p‖ * U) + 2 * ‖a‖ * ‖xOrth‖ ^ 2 := by
        calc α * ‖x₀‖ ^ 2 ≤ a x₀ x₀ := ha_ker x₀ hx₀_ker
          _ ≤ 2 * a x x + 2 * a xOrth xOrth := hax₀_le
          _ ≤ 2 * (‖A p‖ * U) + 2 * (‖a‖ * ‖xOrth‖ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hax_le zero_le_two)
                (mul_le_mul_of_nonneg_left haxOrth_le zero_le_two)
          _ = 2 * (‖A p‖ * U) + 2 * ‖a‖ * ‖xOrth‖ ^ 2 := by ring
      rw [← le_div_iff₀' hα] at hαx₀
      calc ‖x₀‖ ^ 2 ≤ (2 * (‖A p‖ * U) + 2 * ‖a‖ * ‖xOrth‖ ^ 2) / α := hαx₀
        _ = (2 / α) * (‖A p‖ * U) + (2 * ‖a‖ / α) * ‖xOrth‖ ^ 2 := by
            simp only [div_eq_mul_inv]
            ring
    have hx_sq : ‖x‖ ^ 2 ≤ (4 / α) * (‖A p‖ * U) + 4 * K ^ 2 * ‖xOrth‖ ^ 2 := by
      have htri : ‖x‖ ≤ ‖x₀‖ + ‖xOrth‖ := hx_decomp ▸ norm_add_le x₀ xOrth
      have htri_sq : ‖x‖ ^ 2 ≤ (‖x₀‖ + ‖xOrth‖) ^ 2 :=
        sq_le_sq.mpr
          (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact htri)
      have hsq1 : ‖x‖ ^ 2 ≤ 2 * ‖x₀‖ ^ 2 + 2 * ‖xOrth‖ ^ 2 := by
        have hdiff : 0 ≤ (‖x₀‖ - ‖xOrth‖) ^ 2 := sq_nonneg _
        linarith
      calc ‖x‖ ^ 2 ≤ 2 * ‖x₀‖ ^ 2 + 2 * ‖xOrth‖ ^ 2 := hsq1
        _ ≤ 2 * ((2 / α) * (‖A p‖ * U) + (2 * ‖a‖ / α) * ‖xOrth‖ ^ 2) + 2 * ‖xOrth‖ ^ 2 := by
            gcongr
        _ = (4 / α) * (‖A p‖ * U) + (4 * ‖a‖ / α + 2) * ‖xOrth‖ ^ 2 := by ring
        _ ≤ (4 / α) * (‖A p‖ * U) + 4 * (‖a‖ / α + 1) * ‖xOrth‖ ^ 2 := by
            have h2x : 0 ≤ 2 * ‖xOrth‖ ^ 2 := by positivity
            linarith [show 4 * (‖a‖ / α + 1) * ‖xOrth‖ ^ 2 =
              (4 * ‖a‖ / α + 2) * ‖xOrth‖ ^ 2 + 2 * ‖xOrth‖ ^ 2 by ring]
        _ = (4 / α) * (‖A p‖ * U) + 4 * K ^ 2 * ‖xOrth‖ ^ 2 := by rw [hK_sq]
    have hK_xOrth : K * ‖xOrth‖ ≤ (1 / 4) * U := by
      have hc₁_le : c₁ ≤ β / (8 * K + 1) := by rw [← hc₁_def]; exact min_le_right _ _
      have hθ_le : θ ≤ β / (8 * K * (εMax ^ 2 + 1) + 1) := by rw [← hθ_def]; exact min_le_right _ _
      have hpos8 : 0 < 8 * K + 1 := by linarith
      have hpos8e : 0 < 8 * K * (εMax ^ 2 + 1) + 1 :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg (mul_nonneg (by norm_num) hK_pos.le)
            (add_nonneg (sq_nonneg εMax) zero_le_one)) zero_lt_one
      have hc₁_K : c₁ * (8 * K + 1) ≤ β := (le_div_iff₀ hpos8).mp hc₁_le
      have hθ_K : θ * (8 * K * (εMax ^ 2 + 1) + 1) ≤ β := (le_div_iff₀ hpos8e).mp hθ_le
      have h1 : K * ‖A p‖ ≤ (β / 8) * U := by
        have hc₁_K' : 8 * K * c₁ ≤ β := by
          have : c₁ * (8 * K + 1) = 8 * K * c₁ + c₁ := by ring
          linarith [hc₁_pos]
        calc K * ‖A p‖ ≤ K * (c₁ * U) := by gcongr
          _ = (8 * K * c₁) / 8 * U := by ring
          _ ≤ β / 8 * U := by gcongr
      have h2 : K * (εMax ^ 2 * ‖lam‖) ≤ (β / 8) * U := by
        have hθ_K' : 8 * K * εMax ^ 2 * θ ≤ β := by
          have h1eq : θ * (8 * K * (εMax ^ 2 + 1) + 1) =
              8 * K * εMax ^ 2 * θ + 8 * K * θ + θ := by ring
          have hnonneg : 0 ≤ 8 * K * θ + θ :=
            add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_pos.le) hθ_pos.le) hθ_pos.le
          linarith
        calc K * (εMax ^ 2 * ‖lam‖) ≤ K * (εMax ^ 2 * (θ * U)) := by gcongr
          _ = (8 * K * εMax ^ 2 * θ) / 8 * U := by ring
          _ ≤ β / 8 * U := by gcongr
      have hsum : K * (‖A p‖ + εMax ^ 2 * ‖lam‖) ≤ (β / 4) * U := by linarith
      calc K * ‖xOrth‖ ≤ K * (β⁻¹ * ‖b x‖) := by gcongr
        _ ≤ K * (β⁻¹ * (‖A p‖ + εMax ^ 2 * ‖lam‖)) := by gcongr
        _ = β⁻¹ * (K * (‖A p‖ + εMax ^ 2 * ‖lam‖)) := by ring
        _ ≤ β⁻¹ * ((β / 4) * U) := by gcongr
        _ = (1 / 4) * U := by field_simp
    have hterm1 : (4 / α) * (‖A p‖ * U) < (1 / 4) * U ^ 2 := by
      have hc₁_α : c₁ ≤ α / 16 := by rw [← hc₁_def]; exact min_le_left _ _
      have h1 : (4 / α) * c₁ ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hα]
        linarith
      calc (4 / α) * (‖A p‖ * U) < (4 / α) * ((c₁ * U) * U) := by gcongr
        _ = ((4 / α) * c₁) * U ^ 2 := by ring
        _ ≤ (1 / 4) * U ^ 2 := by gcongr
    have hterm2 : 4 * K ^ 2 * ‖xOrth‖ ^ 2 ≤ (1 / 4) * U ^ 2 := by
      have hsqK : (K * ‖xOrth‖) ^ 2 ≤ ((1 / 4) * U) ^ 2 :=
        sq_le_sq.mpr
          (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; exact hK_xOrth)
      calc 4 * K ^ 2 * ‖xOrth‖ ^ 2 = 4 * (K * ‖xOrth‖) ^ 2 := by ring
        _ ≤ 4 * ((1 / 4) * U) ^ 2 := by gcongr
        _ = (1 / 4) * U ^ 2 := by ring
    linarith only [hU_sq, hx_sq_ge, hx_sq, hterm1, hterm2, sq_pos_of_pos hUpos]

/-- Adjoint nondegeneracy of `ContinuousLinearMap.penalizedSaddleForm` under Braess's hypotheses,
obtained immediately from symmetry and trial inf–sup stability. -/
theorem penalizedSaddleForm_isAdjointNondegenerate {a : X →L[ℝ] X →L[ℝ] ℝ}
    {b : X →L[ℝ] M →L[ℝ] ℝ} {α β ε εMax : ℝ}
    (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x) (ha_nonneg : ∀ x : X, 0 ≤ a x x)
    (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax) :
    (penalizedSaddleForm a b ε).IsAdjointNondegenerate := by
  have hinf := penalizedSaddleForm_satisfiesInfSupWith hα ha_symm ha_nonneg ha_ker hb hε
  rw [isAdjointNondegenerate_iff]
  intro q hq
  apply hinf.injective
  rw [map_zero]
  ext p
  rw [zero_apply, penalizedSaddleForm_symm ha_symm]
  exact hq p

/-- Bundled forcing functional `(y, mu) ↦ F y + G mu` on `WithLp 2 (X × M)`. -/
private noncomputable def lpProdDualFunctional (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    StrongDual ℝ (WithLp 2 (X × M)) :=
  F.comp
      ((fst ℝ X M).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X M).toContinuousLinearMap) +
    G.comp
      ((snd ℝ X M).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X M).toContinuousLinearMap)

omit [CompleteSpace X] [CompleteSpace M] in
private lemma lpProdDualFunctional_apply (F : StrongDual ℝ X) (G : StrongDual ℝ M)
    (p : WithLp 2 (X × M)) :
    lpProdDualFunctional F G p = F p.ofLp.1 + G p.ofLp.2 := by
  rfl

omit [CompleteSpace X] [CompleteSpace M] in
private lemma norm_lpProdDualFunctional_le (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    ‖lpProdDualFunctional F G‖ ≤ ‖F‖ + ‖G‖ := by
  refine (lpProdDualFunctional F G).opNorm_le_bound (by positivity) fun p ↦ ?_
  rw [lpProdDualFunctional_apply]
  have hp1 : ‖p.ofLp.1‖ ≤ ‖p‖ := fst_norm_le_lpProd p
  have hp2 : ‖p.ofLp.2‖ ≤ ‖p‖ := snd_norm_le_lpProd p
  calc |F p.ofLp.1 + G p.ofLp.2| ≤ |F p.ofLp.1| + |G p.ofLp.2| := abs_add_le _ _
    _ = ‖F p.ofLp.1‖ + ‖G p.ofLp.2‖ := by simp only [Real.norm_eq_abs]
    _ ≤ ‖F‖ * ‖p.ofLp.1‖ + ‖G‖ * ‖p.ofLp.2‖ :=
        add_le_add (F.le_opNorm _) (G.le_opNorm _)
    _ ≤ ‖F‖ * ‖p‖ + ‖G‖ * ‖p‖ := by gcongr
    _ = (‖F‖ + ‖G‖) * ‖p‖ := by ring

/-- **Braess's Penalized Saddle-Point Existence and Uniqueness Theorem.** Under kernel coercivity
of the symmetric positive semidefinite form `a`, LBB inf–sup stability of `b.flip`, and
`|ε| ≤ εMax`, for every `(F, G) ∈ X' × M'` there exists a unique pair `(x, lam) : X × M` solving
`a x y + b y lam = F y` (`∀ y : X`) and `b x mu - ε ^ 2 * ⟪lam, mu⟫_ℝ = G mu` (`∀ mu : M`). -/
theorem existsUnique_penalizedSaddlePoint {a : X →L[ℝ] X →L[ℝ] ℝ}
    {b : X →L[ℝ] M →L[ℝ] ℝ} {α β ε εMax : ℝ}
    (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x) (ha_nonneg : ∀ x : X, 0 ≤ a x x)
    (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    ∃! xlam : X × M,
      (∀ y : X, a xlam.1 y + b y xlam.2 = F y) ∧
      (∀ mu : M, b xlam.1 mu - ε ^ 2 * ⟪xlam.2, mu⟫_ℝ = G mu) := by
  have hinf := penalizedSaddleForm_satisfiesInfSupWith hα ha_symm ha_nonneg ha_ker hb hε
  have hnd := penalizedSaddleForm_isAdjointNondegenerate hα ha_symm ha_nonneg ha_ker hb hε
  obtain ⟨p, hp, huniq⟩ :=
    (penalizedSaddleForm a b ε).existsUnique_of_satisfiesInfSupWith hinf hnd
      (lpProdDualFunctional F G)
  refine ⟨p.ofLp, ⟨fun y ↦ ?_, fun mu ↦ ?_⟩, fun xlam ⟨h1, h2⟩ ↦ ?_⟩
  · have h := hp (WithLp.toLp 2 (y, 0))
    simpa [penalizedSaddleForm_apply, lpProdDualFunctional_apply] using h
  · have h := hp (WithLp.toLp 2 (0, mu))
    simpa [penalizedSaddleForm_apply, lpProdDualFunctional_apply] using h
  · have heq := huniq (WithLp.toLp 2 xlam) fun q ↦ by
      simp only [penalizedSaddleForm_apply, lpProdDualFunctional_apply]
      linarith [h1 q.ofLp.1, h2 q.ofLp.2]
    exact congrArg WithLp.ofLp heq

/-- Unique solution pair `(x, lam) : X × M` of the penalized saddle-point system. -/
noncomputable def penalizedSaddleSolution (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) : X × M :=
  (existsUnique_penalizedSaddlePoint hα ha_symm ha_nonneg ha_ker hb hε F G).choose

/-- Definitional unfolding of `ContinuousLinearMap.penalizedSaddleSolution`. -/
lemma penalizedSaddleSolution_def (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    penalizedSaddleSolution a b hα ha_symm ha_nonneg ha_ker hb hε F G =
      (existsUnique_penalizedSaddlePoint hα ha_symm ha_nonneg ha_ker hb hε F G).choose := by
  rfl

/-- Primal component `x : X` of `ContinuousLinearMap.penalizedSaddleSolution`. -/
noncomputable def penalizedSaddlePrimal (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) : X :=
  (penalizedSaddleSolution a b hα ha_symm ha_nonneg ha_ker hb hε F G).1

/-- Multiplier component `lam : M` of `ContinuousLinearMap.penalizedSaddleSolution`. -/
noncomputable def penalizedSaddleMultiplier (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) : M :=
  (penalizedSaddleSolution a b hα ha_symm ha_nonneg ha_ker hb hε F G).2

/-- First variational equation satisfied by `penalizedSaddlePrimal` and
`penalizedSaddleMultiplier`. -/
@[grind =]
theorem penalizedSaddlePrimal_eq (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) (y : X) :
    a (penalizedSaddlePrimal a b hα ha_symm ha_nonneg ha_ker hb hε F G) y +
      b y (penalizedSaddleMultiplier a b hα ha_symm ha_nonneg ha_ker hb hε F G) = F y :=
  (existsUnique_penalizedSaddlePoint hα ha_symm ha_nonneg ha_ker hb hε F G).choose_spec.1.1 y

/-- Second (penalized constraint) variational equation satisfied by `penalizedSaddleSolution`. -/
@[grind =]
theorem penalizedSaddleConstraint_eq (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) (mu : M) :
    b (penalizedSaddlePrimal a b hα ha_symm ha_nonneg ha_ker hb hε F G) mu -
      ε ^ 2 * ⟪penalizedSaddleMultiplier a b hα ha_symm ha_nonneg ha_ker hb hε F G, mu⟫_ℝ =
      G mu :=
  (existsUnique_penalizedSaddlePoint hα ha_symm ha_nonneg ha_ker hb hε F G).choose_spec.1.2 mu

/-- Uniqueness characterization of `ContinuousLinearMap.penalizedSaddleSolution`. -/
theorem eq_penalizedSaddleSolution {a : X →L[ℝ] X →L[ℝ] ℝ} {b : X →L[ℝ] M →L[ℝ] ℝ}
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    {F : StrongDual ℝ X} {G : StrongDual ℝ M} {xlam : X × M}
    (h1 : ∀ y : X, a xlam.1 y + b y xlam.2 = F y)
    (h2 : ∀ mu : M, b xlam.1 mu - ε ^ 2 * ⟪xlam.2, mu⟫_ℝ = G mu) :
    xlam = penalizedSaddleSolution a b hα ha_symm ha_nonneg ha_ker hb hε F G :=
  (existsUnique_penalizedSaddlePoint hα ha_symm ha_nonneg ha_ker hb hε F G).choose_spec.2
    xlam ⟨h1, h2⟩

/-- **Parameter-Uniform Joint `L²`-Product Stability Bound** for `penalizedSaddleSolution`,
independent of `ε ∈ [-εMax, εMax]`. -/
theorem norm_penalizedSaddleSolution_le (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    ‖WithLp.toLp 2 (penalizedSaddleSolution a b hα ha_symm ha_nonneg ha_ker hb hε F G)‖ ≤
      (‖F‖ + ‖G‖) / penalizedSaddleInfSupConst α β ‖a‖ εMax := by
  have hinf := penalizedSaddleForm_satisfiesInfSupWith hα ha_symm ha_nonneg ha_ker hb hε
  have hnd := penalizedSaddleForm_isAdjointNondegenerate hα ha_symm ha_nonneg ha_ker hb hε
  set sol := WithLp.toLp 2 (penalizedSaddleSolution a b hα ha_symm ha_nonneg ha_ker hb hε F G)
  have hsol_eq : sol = ((penalizedSaddleForm a b ε).necasBabuskaEquiv hinf hnd).symm
      (lpProdDualFunctional F G) := by
    refine (penalizedSaddleForm a b ε).eq_necasBabuskaEquiv_symm hinf hnd fun q ↦ ?_
    simp only [penalizedSaddleForm_apply, lpProdDualFunctional_apply]
    dsimp only [sol]
    have h1 := penalizedSaddlePrimal_eq a b hα ha_symm ha_nonneg ha_ker hb hε F G q.ofLp.1
    have h2 := penalizedSaddleConstraint_eq a b hα ha_symm ha_nonneg ha_ker hb hε F G q.ofLp.2
    change a (penalizedSaddlePrimal a b hα ha_symm ha_nonneg ha_ker hb hε F G) q.ofLp.1 +
      b q.ofLp.1 (penalizedSaddleMultiplier a b hα ha_symm ha_nonneg ha_ker hb hε F G) +
      b (penalizedSaddlePrimal a b hα ha_symm ha_nonneg ha_ker hb hε F G) q.ofLp.2 -
      ε ^ 2 * ⟪penalizedSaddleMultiplier a b hα ha_symm ha_nonneg ha_ker hb hε F G,
        q.ofLp.2⟫_ℝ = F q.ofLp.1 + G q.ofLp.2
    linarith
  rw [hsol_eq]
  have hc₀_pos := penalizedSaddleInfSupConst_pos hα hb.pos (norm_nonneg a) (εMax := εMax)
  calc ‖((penalizedSaddleForm a b ε).necasBabuskaEquiv hinf hnd).symm (lpProdDualFunctional F G)‖
      ≤ ‖lpProdDualFunctional F G‖ / penalizedSaddleInfSupConst α β ‖a‖ εMax :=
        (penalizedSaddleForm a b ε).norm_necasBabuskaEquiv_symm_apply_le hinf hnd _
    _ ≤ (‖F‖ + ‖G‖) / penalizedSaddleInfSupConst α β ‖a‖ εMax :=
        div_le_div_of_nonneg_right (norm_lpProdDualFunctional_le F G) hc₀_pos.le

/-- Parameter-uniform primal stability bound `‖x‖ ≤ (‖F‖ + ‖G‖) / c₀`. -/
theorem norm_penalizedSaddlePrimal_le (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    ‖penalizedSaddlePrimal a b hα ha_symm ha_nonneg ha_ker hb hε F G‖ ≤
      (‖F‖ + ‖G‖) / penalizedSaddleInfSupConst α β ‖a‖ εMax :=
  (fst_norm_le_lpProd _).trans
    (norm_penalizedSaddleSolution_le a b hα ha_symm ha_nonneg ha_ker hb hε F G)

/-- Parameter-uniform multiplier stability bound `‖lam‖ ≤ (‖F‖ + ‖G‖) / c₀`. -/
theorem norm_penalizedSaddleMultiplier_le (a : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] M →L[ℝ] ℝ)
    {α β ε εMax : ℝ} (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x)
    (ha_nonneg : ∀ x : X, 0 ≤ a x x) (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ εMax)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    ‖penalizedSaddleMultiplier a b hα ha_symm ha_nonneg ha_ker hb hε F G‖ ≤
      (‖F‖ + ‖G‖) / penalizedSaddleInfSupConst α β ‖a‖ εMax :=
  (snd_norm_le_lpProd _).trans
    (norm_penalizedSaddleSolution_le a b hα ha_symm ha_nonneg ha_ker hb hε F G)

/-- **Braess Unit-Bounded Penalty Specialization (`|ε| ≤ 1`).** When the penalty weight satisfies
`|ε| ≤ 1`, the penalized saddle-point system is uniquely solvable with stability constant
`penalizedSaddleInfSupConst α β ‖a‖ 1` independent of `ε`. -/
theorem existsUnique_penalizedSaddlePoint_of_abs_le_one {a : X →L[ℝ] X →L[ℝ] ℝ}
    {b : X →L[ℝ] M →L[ℝ] ℝ} {α β ε : ℝ}
    (hα : 0 < α) (ha_symm : ∀ x y : X, a x y = a y x) (ha_nonneg : ∀ x : X, 0 ≤ a x x)
    (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x)
    (hb : b.flip.SatisfiesInfSupWith β) (hε : |ε| ≤ 1)
    (F : StrongDual ℝ X) (G : StrongDual ℝ M) :
    ∃! xlam : X × M,
      (∀ y : X, a xlam.1 y + b y xlam.2 = F y) ∧
      (∀ mu : M, b xlam.1 mu - ε ^ 2 * ⟪xlam.2, mu⟫_ℝ = G mu) :=
  existsUnique_penalizedSaddlePoint hα ha_symm ha_nonneg ha_ker hb hε F G

end BraessStability

/-! ### 3. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive-semidefinite rank-one primal form `(x, y) ↦ x 0 * y 0` on
`EuclideanSpace ℝ (Fin 2)`: non-coercive on the full space yet coercive with constant `1` on
`brezziConstraintWitness.ker = {x | x 1 = 0}`. -/
noncomputable abbrev semidefSaddlePrimalWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  degenerateInfSupWitness

/-- Active non-vacuity witness for Braess's penalized saddle-point theorem:
`semidefSaddlePrimalWitness` is NOT coercive on `EuclideanSpace ℝ (Fin 2)`, yet is symmetric,
positive semidefinite, and coercive with constant `1` on `brezziConstraintWitness.ker`, while
`brezziConstraintWitness.flip` satisfies `SatisfiesInfSupWith 1`. -/
theorem penalizedSaddleWitness_hypotheses :
    ¬ IsCoercive semidefSaddlePrimalWitness ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        semidefSaddlePrimalWitness x y = semidefSaddlePrimalWitness y x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ semidefSaddlePrimalWitness x x) ∧
      (∀ x ∈ brezziConstraintWitness.ker, 1 * ‖x‖ ^ 2 ≤ semidefSaddlePrimalWitness x x) ∧
      brezziConstraintWitness.flip.SatisfiesInfSupWith 1 := by
  refine ⟨?_, fun x y ↦ by simp [mul_comm], fun x ↦ by simp [mul_self_nonneg], fun x hx ↦ ?_,
    brezziWitness_hypotheses.2.2⟩
  · rintro ⟨c, hc, hle⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : e₁ ≠ 0 := by
      intro hzero
      have h1 : (1 : ℝ) = 0 := by simpa [e₁] using congr($hzero 1)
      exact one_ne_zero h1
    have hnorm : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁
    have h1 := hle e₁
    simp [e₁] at h1
    nlinarith [sq_pos_of_pos hnorm]
  · have hv1 : x 1 = 0 := by
      have hk : brezziConstraintWitness x = 0 := hx
      simpa using congr($hk 1)
    rw [one_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, degenerateInfSupWitness_apply]
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ x 0 * x 0
    rw [hv1]
    simp only [norm_zero, Real.norm_eq_abs, sq_abs]
    ring_nf
    exact le_rfl

/-- Concrete unique solvability witness for Braess's penalized saddle-point theorem across all
`|ε| ≤ 1` on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem penalizedSaddleWitness_existsUnique {ε : ℝ} (hε : |ε| ≤ 1)
    (F : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (G : StrongDual ℝ ℝ) :
    ∃! xlam : EuclideanSpace ℝ (Fin 2) × ℝ,
      (∀ y, semidefSaddlePrimalWitness xlam.1 y + brezziConstraintWitness y xlam.2 = F y) ∧
      (∀ mu, brezziConstraintWitness xlam.1 mu - ε ^ 2 * ⟪xlam.2, mu⟫_ℝ = G mu) :=
  existsUnique_penalizedSaddlePoint_of_abs_le_one zero_lt_one
    penalizedSaddleWitness_hypotheses.2.1
    penalizedSaddleWitness_hypotheses.2.2.1
    penalizedSaddleWitness_hypotheses.2.2.2.1
    penalizedSaddleWitness_hypotheses.2.2.2.2 hε F G

end Witnesses

end ContinuousLinearMap

end
