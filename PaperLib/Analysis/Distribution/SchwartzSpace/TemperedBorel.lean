/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.MeasureTheory.Constructions.LusinSpace
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Rat

/-!
# Polish, Lusin, Standard Borel, and Non-Metrizable Structure of Schwartz and Tempered Spaces

Separability and Polish structure of the Euclidean Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`,
Hermite sequence representation and synthesis for tempered distributions
`TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ`, Lusin and standard Borel structure of
`𝓢'(EuclideanSpace ℝ (Fin d), ℂ)`, Borel isomorphisms with `ℝ^ℕ` and `[0, 1]`, and failure of
first countability and pseudometrizability of `𝓢'(EuclideanSpace ℝ (Fin d), ℂ)` in the weak-*
(pointwise convergence) topology for `0 < d`.

## Main declarations

- `SchwartzMap.separableSpace_euclidean`, `SchwartzMap.polishSpace_euclidean`
- `TemperedDistribution.hermiteSeq`, `TemperedDistribution.hermiteSeq_def`,
  `TemperedDistribution.hermiteSeq_apply`
- `TemperedDistribution.hasSum_hermite_expansion`, `TemperedDistribution.tsum_hermite_expansion`,
  `TemperedDistribution.tsum_hermite_expansion_one`
- `TemperedDistribution.exists_pow_bound_hermiteSeq`
- `TemperedDistribution.ofHermiteSeq`, `TemperedDistribution.ofHermiteSeq_apply`,
  `TemperedDistribution.ofHermiteSeq_hermitePiSchwartz`,
  `TemperedDistribution.ofHermiteSeq_hermiteSeq`
- `TemperedDistribution.isLusinSpace_euclidean`,
  `TemperedDistribution.standardBorelSpace_euclidean`,
  `TemperedDistribution.uncountable_euclidean`, `TemperedDistribution.borelEquivPiReal`,
  `TemperedDistribution.borelEquivUnitIcc`
- `TemperedDistribution.not_firstCountableTopology_euclidean`,
  `TemperedDistribution.not_pseudoMetrizableSpace_euclidean`

## References

* Christian Ferko, James Halverson, Aaron Mutchler, *Universality of Neural Network Field
  Theory*, arXiv:2601.14453 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped BigOperators NNReal SchwartzMap

/-! ### Separability and Polish structure of Euclidean Schwartz space -/

namespace SchwartzMap

section SeparablePolish

private theorem seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : Seminorm ℂ E) (s : Finset ι) (f : ι → E) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)

private def ratComplex (p : ℚ × ℚ) : ℂ :=
  (p.1 : ℂ) + Complex.I * (p.2 : ℂ)

private noncomputable def hermiteRatCombo (d : ℕ)
    (c : Σ F : Finset (Fin d → ℕ), F → ℚ × ℚ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∑ α : c.1, ratComplex (c.2 α) • hermitePiSchwartz d α.val

private theorem exists_ratComplex_norm_sub_lt (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℚ × ℚ, ‖ratComplex p - z‖ < δ := by
  obtain ⟨q₁, hq₁⟩ :=
    (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt z.re (half_pos hδ)
  obtain ⟨q₂, hq₂⟩ :=
    (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt z.im (half_pos hδ)
  refine ⟨(q₁, q₂), ?_⟩
  have hre : (ratComplex (q₁, q₂) - z).re = (q₁ : ℝ) - z.re := by
    simp [ratComplex]
  have him : (ratComplex (q₁, q₂) - z).im = (q₂ : ℝ) - z.im := by
    simp [ratComplex]
  calc ‖ratComplex (q₁, q₂) - z‖
      ≤ |(ratComplex (q₁, q₂) - z).re| + |(ratComplex (q₁, q₂) - z).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = dist z.re (q₁ : ℝ) + dist z.im (q₂ : ℝ) := by
        rw [hre, him, ← Real.dist_eq, ← Real.dist_eq, dist_comm (q₁ : ℝ), dist_comm (q₂ : ℝ)]
    _ < δ / 2 + δ / 2 := add_lt_add hq₁ hq₂
    _ = δ := add_halves δ

/-- The Euclidean Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is separable for every
dimension `d : ℕ`. -/
theorem separableSpace_euclidean (d : ℕ) :
    SeparableSpace 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := by
  refine ⟨Set.range (hermiteRatCombo d), Set.countable_range _, fun f ↦ ?_⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  have hpre : (· + f) ⁻¹' U ∈ 𝓝 (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa [zero_add] using hU)
  obtain ⟨⟨s, r⟩, hr, hVU⟩ :=
    ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).hasBasis_zero_ball).mem_iff.mp hpre
  let q := s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
  have hball : {g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | q (g - f) < r / 2} ∈ 𝓝 f := by
    have hnhds : q.ball 0 (r / 2) ∈ 𝓝 (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).hasBasis_zero_ball.mem_of_mem
        (i := (s, r / 2)) (half_pos hr)
    have hpre_sub : (· - f) ⁻¹' q.ball 0 (r / 2) ∈ 𝓝 f :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [sub_self] using hnhds)
    convert hpre_sub using 1
    ext g
    simp
  have htend : Tendsto (fun F : Finset (Fin d → ℕ) ↦
      ∑ α ∈ F, hermiteCoeffCLM d α f • hermitePiSchwartz d α) atTop (𝓝 f) :=
    hasSum_hermite_expansion f
  obtain ⟨F, hF⟩ := (htend.eventually hball).exists
  let M : ℝ := (∑ α ∈ F, q (hermitePiSchwartz d α)) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ apply_nonneg q _) zero_lt_one
  let δ : ℝ := (r / 2) / M
  have hδ : 0 < δ := div_pos (half_pos hr) hM
  choose p hp using fun α : F ↦ exists_ratComplex_norm_sub_lt (hermiteCoeffCLM d α.val f) hδ
  let c : Σ F' : Finset (Fin d → ℕ), F' → ℚ × ℚ := ⟨F, p⟩
  have hmem_ball : hermiteRatCombo d c - f ∈ q.ball 0 r := by
    rw [Seminorm.mem_ball_zero]
    have hdiff : hermiteRatCombo d c - f =
        (hermiteRatCombo d c - ∑ α ∈ F, hermiteCoeffCLM d α f • hermitePiSchwartz d α) +
          ((∑ α ∈ F, hermiteCoeffCLM d α f • hermitePiSchwartz d α) - f) := by
      abel
    have hsum_eq : hermiteRatCombo d c - ∑ α ∈ F, hermiteCoeffCLM d α f • hermitePiSchwartz d α =
        ∑ α : F, (ratComplex (p α) - hermiteCoeffCLM d α.val f) • hermitePiSchwartz d α.val := by
      rw [hermiteRatCombo, ← Finset.sum_coe_sort F
        (fun α ↦ hermiteCoeffCLM d α f • hermitePiSchwartz d α), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [sub_smul]
    have hq_approx :
        q (hermiteRatCombo d c - ∑ α ∈ F, hermiteCoeffCLM d α f • hermitePiSchwartz d α) <
          r / 2 := by
      rw [hsum_eq]
      calc q (∑ α : F, (ratComplex (p α) - hermiteCoeffCLM d α.val f) • hermitePiSchwartz d α.val)
          ≤ ∑ α : F, q ((ratComplex (p α) - hermiteCoeffCLM d α.val f) •
              hermitePiSchwartz d α.val) := seminorm_sum_le q Finset.univ _
        _ = ∑ α : F, ‖ratComplex (p α) - hermiteCoeffCLM d α.val f‖ *
              q (hermitePiSchwartz d α.val) := by
            refine Finset.sum_congr rfl fun α _ ↦ map_smul_eq_mul q _ _
        _ ≤ ∑ α : F, δ * q (hermitePiSchwartz d α.val) := by
            refine Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_right (hp α).le (apply_nonneg q _)
        _ = δ * ∑ α ∈ F, q (hermitePiSchwartz d α) := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort F (fun α ↦ q (hermitePiSchwartz d α))]
        _ < δ * M := mul_lt_mul_of_pos_left (lt_add_one _) hδ
        _ = r / 2 := div_mul_cancel₀ _ hM.ne'
    calc q (hermiteRatCombo d c - f)
        ≤ q (hermiteRatCombo d c - ∑ α ∈ F, hermiteCoeffCLM d α f • hermitePiSchwartz d α) +
            q ((∑ α ∈ F, hermiteCoeffCLM d α f • hermitePiSchwartz d α) - f) := by
          rw [hdiff]; exact map_add_le_add q _ _
      _ < r / 2 + r / 2 := add_lt_add hq_approx hF
      _ = r := add_halves r
  have hmem_U : hermiteRatCombo d c ∈ U := by
    simpa [sub_add_cancel] using hVU hmem_ball
  exact ⟨hermiteRatCombo d c, hmem_U, mem_range_self c⟩

/-- The Euclidean Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a Polish topological space
for every dimension `d : ℕ`. -/
theorem polishSpace_euclidean (d : ℕ) :
    PolishSpace 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := by
  have := separableSpace_euclidean d
  have := (isFrechetSpace (𝕜 := ℂ) (E := EuclideanSpace ℝ (Fin d))
    (F := ℂ)).isCompletelyMetrizableSpace
  infer_instance

end SeparablePolish

end SchwartzMap

/-! ### Hermite sequence representation and synthesis for tempered distributions -/

namespace TemperedDistribution

section HermiteSequence

/-- The multi-index Hermite coefficient sequence `α ↦ T (Ψ_α)` of a tempered distribution
`T` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hermiteSeq (d : ℕ) (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)
    (α : Fin d → ℕ) : ℂ :=
  T (SchwartzMap.hermitePiSchwartz d α)

/-- Definitional equation for `TemperedDistribution.hermiteSeq`. -/
theorem hermiteSeq_def (d : ℕ) (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :
    hermiteSeq d T = fun α ↦ T (SchwartzMap.hermitePiSchwartz d α) := by
  funext α
  rw [hermiteSeq]

/-- Pointwise evaluation of `TemperedDistribution.hermiteSeq`. -/
@[simp, grind =]
theorem hermiteSeq_apply (d : ℕ) (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)
    (α : Fin d → ℕ) :
    hermiteSeq d T α = T (SchwartzMap.hermitePiSchwartz d α) := by
  rw [hermiteSeq]

/-- **Unconditional Hermite expansion for tempered distributions**: every tempered distribution `T`
on `EuclideanSpace ℝ (Fin d)` evaluates on `f` as the unconditionally convergent series
`∑' α, hermiteCoeffCLM d α f * T (hermitePiSchwartz d α)`. -/
theorem hasSum_hermite_expansion {d : ℕ}
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    HasSum (fun α : Fin d → ℕ ↦
      SchwartzMap.hermiteCoeffCLM d α f * T (SchwartzMap.hermitePiSchwartz d α)) (T f) := by
  have hT : HasSum (fun α : Fin d → ℕ ↦
      T (SchwartzMap.hermiteCoeffCLM d α f • SchwartzMap.hermitePiSchwartz d α)) (T f) :=
    (SchwartzMap.hasSum_hermite_expansion f).map T (map_continuous T)
  exact hT.congr_fun fun α ↦ by
    rw [map_smul, smul_eq_mul]

/-- Series identity for the Hermite expansion of a tempered distribution `T` tested against `f`. -/
theorem tsum_hermite_expansion {d : ℕ}
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑' α : Fin d → ℕ,
      SchwartzMap.hermiteCoeffCLM d α f * T (SchwartzMap.hermitePiSchwartz d α) = T f :=
  (hasSum_hermite_expansion T f).tsum_eq

/-- One-dimensional Hermite expansion of a tempered distribution on `EuclideanSpace ℝ (Fin 1)`,
indexed over `k : ℕ`. -/
theorem tsum_hermite_expansion_one
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ∑' k : ℕ, SchwartzMap.hermiteCoeffCLM 1 (fun _ ↦ k) f *
      T (SchwartzMap.hermitePiSchwartz 1 (fun _ ↦ k)) = T f :=
  ((Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq fun α ↦
    SchwartzMap.hermiteCoeffCLM 1 α f * T (SchwartzMap.hermitePiSchwartz 1 α)).trans
    (tsum_hermite_expansion T f)

private theorem one_le_one_add_sum (d : ℕ) (α : Fin d → ℕ) :
    (1 : ℝ) ≤ 1 + ∑ i : Fin d, (α i : ℝ) := by
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]

/-- **Polynomial growth of Hermite coefficients of tempered distributions**: for every tempered
distribution `T`, `‖T (Ψ_α)‖` is bounded by `C * (1 + ∑ i, α i) ^ N` for some `N : ℕ` and
`C ≥ 0`. -/
theorem exists_pow_bound_hermiteSeq {d : ℕ}
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ α : Fin d → ℕ,
      ‖T (SchwartzMap.hermitePiSchwartz d α)‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N := by
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
    ((normSeminorm ℂ ℂ).comp (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ).toLinearMap)
    (continuous_norm.comp (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ).continuous)
  choose Cp hCp Np hpp using fun p : ℕ × ℕ ↦
    SchwartzMap.exists_seminorm_hermitePiSchwartz_le d p.1 p.2
  let N : ℕ := s.sup Np
  have hsumC : 0 ≤ ∑ p ∈ s, Cp p := Finset.sum_nonneg fun p _ ↦ (hCp p).le
  refine ⟨N, (D : ℝ) * (∑ p ∈ s, Cp p), mul_nonneg D.coe_nonneg hsumC, fun α ↦ ?_⟩
  set W : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)
  have hW1 : 1 ≤ W := one_le_one_add_sum d α
  have hsup_le : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
      (SchwartzMap.hermitePiSchwartz d α) ≤ (∑ p ∈ s, Cp p) * W ^ N :=
    Seminorm.finset_sup_apply_le (mul_nonneg hsumC (by positivity)) fun p hp ↦
      (hpp p α).trans <| (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp)) (hCp p).le).trans <|
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)
  calc ‖T (SchwartzMap.hermitePiSchwartz d α)‖
      ≤ (D : ℝ) * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
          (SchwartzMap.hermitePiSchwartz d α) := hs _
    _ ≤ (D : ℝ) * ((∑ p ∈ s, Cp p) * W ^ N) := mul_le_mul_of_nonneg_left hsup_le D.coe_nonneg
    _ = ((D : ℝ) * ∑ p ∈ s, Cp p) * W ^ N := by ring

private theorem exists_seminorm_bound_hermiteCoeff_mul (d N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C₂ : ℝ), 0 ≤ C₂ ∧
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (y : (Fin d → ℕ) → ℂ) (C : ℝ)
        (_hy : ∀ α, ‖y α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N) (α : Fin d → ℕ),
        ‖SchwartzMap.hermiteCoeffCLM d α f * y α‖ ≤
          (C * C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f) *
            ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹ := by
  obtain ⟨s, C₂, hC₂, hdecay⟩ := SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le d (N + 2 * d)
  refine ⟨s, C₂, hC₂, fun f y C hy α ↦ ?_⟩
  set W : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)
  have hW1 : 1 ≤ W := one_le_one_add_sum d α
  have hWpos : 0 < W := zero_lt_one.trans_le hW1
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg (y 0)).trans (hy 0)
    simpa using h0
  have hc : ‖SchwartzMap.hermiteCoeffCLM d α f‖ ≤
      (C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f) *
        (W ^ (N + 2 * d))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos _), mul_comm]
    exact hdecay f α
  have hsup0 : 0 ≤ (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f :=
    apply_nonneg _ _
  calc ‖SchwartzMap.hermiteCoeffCLM d α f * y α‖
      = ‖SchwartzMap.hermiteCoeffCLM d α f‖ * ‖y α‖ := norm_mul _ _
    _ ≤ ((C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f) *
          (W ^ (N + 2 * d))⁻¹) * (C * W ^ N) :=
        mul_le_mul hc (hy α) (norm_nonneg _) (by positivity)
    _ = (C * C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f) *
          (W ^ (2 * d))⁻¹ := by
        rw [pow_add, mul_inv]
        have hWN : W ^ N ≠ 0 := (pow_pos hWpos N).ne'
        field_simp [hWN]

private theorem summable_hermiteCoeff_mul_of_pow_bound {d N : ℕ} {C : ℝ} {y : (Fin d → ℕ) → ℂ}
    (hy : ∀ α : Fin d → ℕ, ‖y α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Summable fun α : Fin d → ℕ ↦ SchwartzMap.hermiteCoeffCLM d α f * y α := by
  obtain ⟨s, C₂, -, hbound⟩ := exists_seminorm_bound_hermiteCoeff_mul d N
  refine Summable.of_norm (((SchwartzMap.summable_inv_one_add_sum_pow d).mul_left
    (C * C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun α ↦ hbound f y C hy α)

/-- **Synthesis of tempered distributions from polynomial-growth Hermite sequences**: any
sequence `y : (Fin d → ℕ) → ℂ` satisfying `‖y α‖ ≤ C * (1 + ∑ i, α i) ^ N` defines a unique
tempered distribution `T` with `T f = ∑' α, hermiteCoeffCLM d α f * y α`. -/
noncomputable def ofHermiteSeq {d : ℕ} (y : (Fin d → ℕ) → ℂ) (N : ℕ) (C : ℝ)
    (hy : ∀ α : Fin d → ℕ, ‖y α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N) :
    TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) ℂ <|
    SchwartzMap.mkCLMtoNormedSpace
      (fun f ↦ ∑' α : Fin d → ℕ, SchwartzMap.hermiteCoeffCLM d α f * y α)
      (fun f g ↦ by
        have hsum_f := summable_hermiteCoeff_mul_of_pow_bound hy f
        have hsum_g := summable_hermiteCoeff_mul_of_pow_bound hy g
        simp_rw [map_add, add_mul]
        exact hsum_f.tsum_add hsum_g)
      (fun a f ↦ by
        have hsum_f := summable_hermiteCoeff_mul_of_pow_bound hy f
        simp_rw [map_smul, smul_eq_mul, mul_assoc]
        exact hsum_f.tsum_mul_left a)
      (by
        obtain ⟨s, C₂, hC₂, hbound⟩ := exists_seminorm_bound_hermiteCoeff_mul d N
        have hC0 : 0 ≤ C := by
          have h0 := (norm_nonneg (y 0)).trans (hy 0)
          simpa using h0
        have hWsum := SchwartzMap.summable_inv_one_add_sum_pow d
        let S : ℝ := ∑' α : Fin d → ℕ, ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹
        have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
        refine ⟨s, C * C₂ * S, mul_nonneg (mul_nonneg hC0 hC₂) hS0, fun f ↦ ?_⟩
        have hsum_norm : Summable fun α : Fin d → ℕ ↦
            ‖SchwartzMap.hermiteCoeffCLM d α f * y α‖ :=
          (summable_hermiteCoeff_mul_of_pow_bound hy f).norm
        calc ‖∑' α : Fin d → ℕ, SchwartzMap.hermiteCoeffCLM d α f * y α‖
            ≤ ∑' α : Fin d → ℕ, ‖SchwartzMap.hermiteCoeffCLM d α f * y α‖ :=
              norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' α : Fin d → ℕ,
                (C * C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f) *
                  ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹ :=
              hsum_norm.tsum_le_tsum (fun α ↦ hbound f y C hy α) (hWsum.mul_left _)
          _ = (C * C₂ * S) *
                (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f := by
              rw [tsum_mul_left]; ring)

/-- Evaluation formula for `TemperedDistribution.ofHermiteSeq`. -/
theorem ofHermiteSeq_apply {d : ℕ} (y : (Fin d → ℕ) → ℂ) (N : ℕ) (C : ℝ)
    (hy : ∀ α : Fin d → ℕ, ‖y α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ofHermiteSeq y N C hy f = ∑' α : Fin d → ℕ, SchwartzMap.hermiteCoeffCLM d α f * y α := by
  rw [ofHermiteSeq]
  rfl

/-- Evaluating `TemperedDistribution.ofHermiteSeq` on the Hermite Schwartz function `Ψ_α`
recovers the `α`-th sequence entry `y α`. -/
@[simp, grind =]
theorem ofHermiteSeq_hermitePiSchwartz {d : ℕ} (y : (Fin d → ℕ) → ℂ) (N : ℕ) (C : ℝ)
    (hy : ∀ α : Fin d → ℕ, ‖y α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N) (α : Fin d → ℕ) :
    ofHermiteSeq y N C hy (SchwartzMap.hermitePiSchwartz d α) = y α := by
  rw [ofHermiteSeq_apply]
  refine (tsum_eq_single α ?_).trans ?_
  · intro β hβα
    rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    split_ifs with h
    · exact (hβα h).elim
    · exact zero_mul _
  · rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    split_ifs with h
    · exact one_mul _
    · exact (h rfl).elim

/-- Synthesizing a tempered distribution from its own Hermite sequence `hermiteSeq d T`
reconstructs `T`. -/
theorem ofHermiteSeq_hermiteSeq {d : ℕ}
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) (N : ℕ) (C : ℝ)
    (hy : ∀ α : Fin d → ℕ, ‖hermiteSeq d T α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N) :
    ofHermiteSeq (hermiteSeq d T) N C hy = T := by
  ext f
  rw [ofHermiteSeq_apply]
  exact tsum_hermite_expansion T f

end HermiteSequence

/-! ### Lusin, Standard Borel, Uncountable, and Borel Isomorphism Structure -/

section LusinBorel

private def polySeqBall (d n : ℕ) : Set ((Fin d → ℕ) → ℂ) :=
  {y | ∀ α : Fin d → ℕ, ‖y α‖ ≤ (n : ℝ) * (1 + ∑ i : Fin d, (α i : ℝ)) ^ n}

private def polySeqLayer (d : ℕ) : ℕ → Set ((Fin d → ℕ) → ℂ)
  | 0 => polySeqBall d 0
  | n + 1 => polySeqBall d (n + 1) \ polySeqBall d n

private theorem isClosed_polySeqBall (d n : ℕ) : IsClosed (polySeqBall d n) := by
  have heq : polySeqBall d n =
      ⋂ α : Fin d → ℕ, {y : (Fin d → ℕ) → ℂ |
        ‖y α‖ ≤ (n : ℝ) * (1 + ∑ i : Fin d, (α i : ℝ)) ^ n} := by
    ext y; simp [polySeqBall]
  rw [heq]
  exact isClosed_iInter fun α ↦ isClosed_Iic.preimage (continuous_norm.comp (continuous_apply α))

private theorem mono_polySeqBall (d : ℕ) : Monotone (polySeqBall d) := by
  intro m n hmn y hy α
  have hW1 : 1 ≤ 1 + ∑ i : Fin d, (α i : ℝ) := one_le_one_add_sum d α
  have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hpow : (1 + ∑ i : Fin d, (α i : ℝ)) ^ m ≤ (1 + ∑ i : Fin d, (α i : ℝ)) ^ n :=
    pow_le_pow_right₀ hW1 hmn
  exact (hy α).trans (mul_le_mul hm_le hpow (by positivity) (Nat.cast_nonneg n))

private theorem mem_polySeqBall_of_mem_polySeqLayer {d n : ℕ} {y : (Fin d → ℕ) → ℂ}
    (hy : y ∈ polySeqLayer d n) : y ∈ polySeqBall d n := by
  cases n with
  | zero => exact hy
  | succ n => exact hy.1

private theorem disjoint_polySeqLayer (d : ℕ) :
    Pairwise fun m n ↦ Disjoint (polySeqLayer d m) (polySeqLayer d n) := by
  intro m n hmn
  wlog hlt : m < n
  · exact (this d (m := n) (n := m) hmn.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  cases n with
  | zero => exact (Nat.not_lt_zero m hlt).elim
  | succ k =>
    refine Set.disjoint_left.2 fun y hym hyn ↦ hyn.2 ?_
    exact mono_polySeqBall d (Nat.lt_succ_iff.mp hlt) (mem_polySeqBall_of_mem_polySeqLayer hym)

private theorem exists_mem_polySeqLayer_of_pow_bound {d : ℕ} {y : (Fin d → ℕ) → ℂ} {N : ℕ}
    {C : ℝ} (hy : ∀ α : Fin d → ℕ, ‖y α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N) :
    ∃ n : ℕ, y ∈ polySeqLayer d n := by
  let m : ℕ := max N ⌈C⌉₊
  have hm : y ∈ polySeqBall d m := fun α ↦ by
    have hW1 : 1 ≤ 1 + ∑ i : Fin d, (α i : ℝ) := one_le_one_add_sum d α
    have hCm : C ≤ (m : ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_right N _))
    have hpow : (1 + ∑ i : Fin d, (α i : ℝ)) ^ N ≤ (1 + ∑ i : Fin d, (α i : ℝ)) ^ m :=
      pow_le_pow_right₀ hW1 (le_max_left N _)
    exact (hy α).trans (mul_le_mul hCm hpow (by positivity) (Nat.cast_nonneg m))
  classical
  have hex : ∃ k : ℕ, y ∈ polySeqBall d k := ⟨m, hm⟩
  let k : ℕ := Nat.find hex
  have hk : y ∈ polySeqBall d k := Nat.find_spec hex
  cases hk_eq : k with
  | zero =>
    rw [hk_eq] at hk
    exact ⟨0, hk⟩
  | succ r =>
    have hr_not : y ∉ polySeqBall d r := Nat.find_min hex (by omega)
    rw [hk_eq] at hk
    exact ⟨r + 1, hk, hr_not⟩

private theorem polishSpace_polySeqLayer (d n : ℕ) : PolishSpace (polySeqLayer d n) := by
  have : PolishSpace ((Fin d → ℕ) → ℂ) := inferInstance
  cases n with
  | zero => exact (isClosed_polySeqBall d 0).polishSpace
  | succ n =>
    have hpolB : PolishSpace (polySeqBall d (n + 1)) :=
      (isClosed_polySeqBall d (n + 1)).polishSpace
    let U : Set (polySeqBall d (n + 1)) :=
      (Subtype.val : polySeqBall d (n + 1) → (Fin d → ℕ) → ℂ) ⁻¹' (polySeqBall d n)ᶜ
    have hU_open : IsOpen U :=
      (isClosed_polySeqBall d n).isOpen_compl.preimage continuous_subtypeVal
    have hpolU : PolishSpace U := hU_open.polishSpace
    let e : U ≃ₜ polySeqLayer d (n + 1) :=
      { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
    exact e.symm.isClosedEmbedding.polishSpace

private noncomputable def sigmaLayerToTempered (d : ℕ)
    (p : Σ n : ℕ, polySeqLayer d n) :
    TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ :=
  ofHermiteSeq p.2.val p.1 p.1 (fun α ↦ mem_polySeqBall_of_mem_polySeqLayer p.2.property α)

private lemma sigmaLayerToTempered_hermitePiSchwartz (d : ℕ)
    (p : Σ n : ℕ, polySeqLayer d n) (α : Fin d → ℕ) :
    sigmaLayerToTempered d p (SchwartzMap.hermitePiSchwartz d α) = p.2.val α := by
  rw [sigmaLayerToTempered, ofHermiteSeq_hermitePiSchwartz]

private theorem continuous_sigmaLayerToTempered (d : ℕ) :
    Continuous (sigmaLayerToTempered d) := by
  rw [continuous_sigma_iff]
  intro n
  refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun f ↦ ?_
  have hfun : (fun y : polySeqLayer d n ↦ sigmaLayerToTempered d ⟨n, y⟩ f) =
      fun y : polySeqLayer d n ↦ ∑' α : Fin d → ℕ, SchwartzMap.hermiteCoeffCLM d α f * y.val α :=
    funext fun y ↦ ofHermiteSeq_apply _ _ _ _ f
  rw [hfun]
  obtain ⟨s, C₂, hC₂, hbound⟩ := exists_seminorm_bound_hermiteCoeff_mul d n
  let u : (Fin d → ℕ) → ℝ := fun α ↦
    ((n : ℝ) * C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f) *
      ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹
  refine continuous_tsum (u := u)
    (fun α ↦ continuous_const.mul ((continuous_apply α).comp continuous_subtypeVal))
    ((SchwartzMap.summable_inv_one_add_sum_pow d).mul_left _)
    fun α y ↦ hbound f y.val (n : ℝ) (mem_polySeqBall_of_mem_polySeqLayer y.property) α

private theorem bijective_sigmaLayerToTempered (d : ℕ) :
    Function.Bijective (sigmaLayerToTempered d) := by
  refine ⟨fun p₁ p₂ h ↦ ?_, fun T ↦ ?_⟩
  · have heq_val : p₁.2.val = p₂.2.val := funext fun α ↦ by
      have hα := DFunLike.congr_fun h (SchwartzMap.hermitePiSchwartz d α)
      rwa [sigmaLayerToTempered_hermitePiSchwartz, sigmaLayerToTempered_hermitePiSchwartz] at hα
    have hn : p₁.1 = p₂.1 := by
      by_contra hne
      exact (disjoint_polySeqLayer d hne).notMem_of_mem_left p₁.2.property (heq_val ▸ p₂.2.property)
    rcases p₁ with ⟨n₁, y₁, hy₁⟩
    rcases p₂ with ⟨n₂, y₂, hy₂⟩
    subst hn
    congr 1
    exact Subtype.ext heq_val
  · obtain ⟨N, C, -, hy⟩ := exists_pow_bound_hermiteSeq T
    obtain ⟨n, hn⟩ := exists_mem_polySeqLayer_of_pow_bound (y := hermiteSeq d T)
      fun α ↦ by simpa [hermiteSeq_apply] using hy α
    refine ⟨⟨n, hermiteSeq d T, hn⟩, ?_⟩
    exact ofHermiteSeq_hermiteSeq T n n (fun α ↦ mem_polySeqBall_of_mem_polySeqLayer hn α)

/-- The space `TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ` equipped with the weak-*
(pointwise convergence) topology is a Lusin space for every `d : ℕ`. -/
theorem isLusinSpace_euclidean (d : ℕ) :
    MeasureTheory.IsLusinSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
  have : ∀ n : ℕ, MeasureTheory.IsLusinSpace (polySeqLayer d n) := fun n ↦
    have := polishSpace_polySeqLayer d n
    MeasureTheory.IsLusinSpace.of_polishSpace _
  have : MeasureTheory.IsLusinSpace (Σ n : ℕ, polySeqLayer d n) :=
    MeasureTheory.IsLusinSpace.sigma
  exact MeasureTheory.IsLusinSpace.of_continuous_bijective
    (continuous_sigmaLayerToTempered d) (bijective_sigmaLayerToTempered d)

/-- Equipped with its Borel `σ`-algebra, `TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ` is a
standard Borel space for every `d : ℕ`. -/
theorem standardBorelSpace_euclidean (d : ℕ)
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)] :
    StandardBorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
  have := isLusinSpace_euclidean d
  MeasureTheory.IsLusinSpace.standardBorelSpace _

/-- The space `TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ` is uncountable for every
`d : ℕ`. -/
theorem uncountable_euclidean (d : ℕ) :
    Uncountable (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
  classical
  let ι : ℂ → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ := fun z ↦
    ofHermiteSeq (fun α ↦ if α = 0 then z else 0) 0 ‖z‖ fun α ↦ by
      rw [pow_zero, mul_one]
      split_ifs <;> simp
  have hinj : Function.Injective ι := fun z₁ z₂ h ↦ by
    have h0 := DFunLike.congr_fun h (SchwartzMap.hermitePiSchwartz d 0)
    simpa [ι] using h0
  have : Uncountable ℂ := Function.Injective.uncountable Complex.ofReal_injective
  exact Function.Injective.uncountable hinj

/-- **Borel isomorphism with `ℕ → ℝ`**: equipped with its Borel `σ`-algebra,
`TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ` is Borel isomorphic to `ℕ → ℝ`. -/
noncomputable def borelEquivPiReal (d : ℕ)
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)] :
    TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ ≃ᵐ (ℕ → ℝ) :=
  have := standardBorelSpace_euclidean d
  have hncT : ¬ Countable (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
    (uncountable_euclidean d).not_countable
  have hncPi : ¬ Countable (ℕ → ℝ) :=
    (Function.Injective.uncountable (f := fun (r : ℝ) (_ : ℕ) ↦ r)
      fun _ _ h ↦ congrFun h 0).not_countable
  PolishSpace.measurableEquivOfNotCountable hncT hncPi

/-- **Borel isomorphism with `[0, 1]`**: equipped with its Borel `σ`-algebra,
`TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ` is Borel isomorphic to `Set.Icc (0 : ℝ) 1`. -/
noncomputable def borelEquivUnitIcc (d : ℕ)
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)] :
    TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ ≃ᵐ Set.Icc (0 : ℝ) 1 :=
  have := standardBorelSpace_euclidean d
  have : PolishSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.polishSpace
  have hncT : ¬ Countable (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
    (uncountable_euclidean d).not_countable
  have hncIcc : ¬ Countable (Set.Icc (0 : ℝ) 1) := by
    rw [Set.countable_coe_iff, Cardinal.Real.Icc_countable_iff]
    norm_num
  PolishSpace.measurableEquivOfNotCountable hncT hncIcc

end LusinBorel

/-! ### Failure of first countability and pseudometrizability for `0 < d` -/

section NonMetrizable

private theorem linearIndependent_hermitePiSchwartz (d : ℕ) :
    LinearIndependent ℂ (SchwartzMap.hermitePiSchwartz d) := by
  rw [linearIndependent_iff']
  intro s g hg α hα
  have h0 := congrArg (SchwartzMap.hermiteCoeffCLM d α) hg
  rw [map_sum, map_zero] at h0
  simp_rw [map_smul, smul_eq_mul, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz] at h0
  simpa [Finset.sum_ite_eq', hα] using h0

private theorem not_finiteDimensional_schwartz_euclidean {d : ℕ} (hd : 0 < d) :
    ¬ FiniteDimensional ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := by
  intro hfin
  have : Infinite (Fin d → ℕ) :=
    Infinite.of_injective (fun k : ℕ ↦ fun _ : Fin d ↦ k) fun _ _ h ↦
      congrFun h ⟨0, hd⟩
  exact Infinite.not_finite (linearIndependent_hermitePiSchwartz d).finite

/-- For every positive dimension `0 < d`, `TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ`
equipped with the weak-* (pointwise convergence) topology is not first-countable. -/
theorem not_firstCountableTopology_euclidean {d : ℕ} (hd : 0 < d) :
    ¬ FirstCountableTopology (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
  intro hfc
  obtain ⟨U, hU⟩ :=
    Filter.exists_antitone_basis (𝓝 (0 : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ))
  have hU_fin : ∀ n : ℕ, ∃ (F : Finset 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (r : ℝ),
      0 < r ∧ {T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ |
        ∀ φ ∈ F, ‖T φ‖ < r} ⊆ U n := fun n ↦ by
    classical
    obtain ⟨⟨S, r⟩, ⟨hS, hr⟩, hsub⟩ :=
      (PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis (𝕜₁ := ℂ) (𝕜₂ := ℂ)
        (σ := RingHom.id ℂ) (E := 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (F := ℂ)
        Metric.nhds_basis_ball).mem_iff.mp (hU.mem n)
    have hSfin : S.Finite := hS
    refine ⟨hSfin.toFinset, r, hr, fun T hT ↦ hsub fun φ hφ ↦ ?_⟩
    simpa [Metric.mem_ball, dist_zero_right] using hT φ (hSfin.mem_toFinset.mpr hφ)
  choose F r hr hFsub using hU_fin
  let W : ℕ → Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun n ↦
    Submodule.span ℂ (F n : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
  let J : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    SchwartzMap.toLpCLM ℂ ℂ 2 volume
  have hcov : (⋃ n : ℕ, (W n : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) = Set.univ := by
    ext f
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    let V : Set (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
      {T | ‖T f‖ < 1}
    have hV_mem : V ∈ 𝓝 (0 : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
      have hcont : Continuous (fun T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ ↦ T f) :=
        continuous_eval_const f
      have hpre : (fun T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ ↦ T f) ⁻¹'
          Metric.ball (0 : ℂ) 1 ∈
          𝓝 (0 : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
        (hcont.continuousAt (x := 0)).preimage_mem_nhds
          (by simpa using Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
      convert hpre using 1
      ext T
      simp [V, Metric.mem_ball, dist_zero_right]
    obtain ⟨n, hn⟩ := hU.mem_iff.mp hV_mem
    refine ⟨n, ?_⟩
    let K : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
      (W n).map J.toLinearMap
    have hWfin : FiniteDimensional ℂ (W n) :=
      FiniteDimensional.span_of_finite ℂ (F n).finite_toSet
    have hKfin : FiniteDimensional ℂ K := inferInstance
    have hKcomp : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
    let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := J f - K.starProjection (J f)
    have hg_orth : g ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (J f)
    have hTf_zero : ∀ T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ,
        (∀ φ ∈ F n, T φ = 0) → T f = 0 := by
      intro T hTφ
      by_contra hTf
      let c : ℂ := ((‖T f‖⁻¹ : ℝ) : ℂ)
      have hT_mem : c • T ∈ V := by
        refine hn (hFsub n fun φ hφ ↦ ?_)
        simp [hTφ φ hφ, hr n]
      have hnorm_ge : 1 ≤ ‖(c • T) f‖ := by
        have hpos : 0 < ‖T f‖ := norm_pos_iff.mpr hTf
        change 1 ≤ ‖c * T f‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      exact not_lt_of_ge hnorm_ge hT_mem
    let T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ :=
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        𝓢(EuclideanSpace ℝ (Fin d), ℂ) ℂ ((innerSL ℂ g).comp J)
    have hT_van : ∀ φ ∈ F n, T φ = 0 := fun φ hφ ↦ by
      have hJφ : J φ ∈ K := Submodule.mem_map_of_mem (Submodule.subset_span hφ)
      change inner ℂ g (J φ) = 0
      rw [inner_eq_zero_symm]
      exact hg_orth (J φ) hJφ
    have hTf0 : inner ℂ g (J f) = 0 := hTf_zero T hT_van
    have hTp0 : inner ℂ g (K.starProjection (J f)) = 0 := by
      rw [inner_eq_zero_symm]
      exact hg_orth (K.starProjection (J f)) (K.starProjection_apply_mem (J f))
    have hgg : inner ℂ g g = 0 := by
      change inner ℂ g (J f - K.starProjection (J f)) = 0
      rw [inner_sub_right, hTf0, hTp0, sub_zero]
    have hg0 : g = 0 := inner_self_eq_zero.mp hgg
    have hJf_mem : J f ∈ K := by
      have heq : J f = K.starProjection (J f) := sub_eq_zero.mp hg0
      rw [heq]
      exact K.starProjection_apply_mem (J f)
    obtain ⟨w, hw, hJw⟩ := Submodule.mem_map.mp hJf_mem
    have hfw : w = f := SchwartzMap.injective_toLp (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
      (p := 2) (by norm_num) volume hJw
    exact hfw ▸ hw
  have hclosed : ∀ n : ℕ, IsClosed (W n : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := fun n ↦ by
    have hWfin : FiniteDimensional ℂ (W n) :=
      FiniteDimensional.span_of_finite ℂ (F n).finite_toSet
    exact (W n).isClosed_of_finiteDimensional
  have hnd : ∀ n : ℕ, IsNowhereDense (W n : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := fun n ↦ by
    rw [IsNowhereDense, (hclosed n).closure_eq]
    by_contra hne
    have htop : W n = ⊤ := (W n).eq_top_of_nonempty_interior' (Set.ne_empty_iff_nonempty.mp hne)
    have hWfin : FiniteDimensional ℂ (W n) :=
      FiniteDimensional.span_of_finite ℂ (F n).finite_toSet
    have hfin : FiniteDimensional ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      ((LinearEquiv.ofEq (W n) ⊤ htop).trans Submodule.topEquiv).finiteDimensional
    exact not_finiteDimensional_schwartz_euclidean hd hfin
  have hbaire : BaireSpace 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (SchwartzMap.isFrechetSpace (𝕜 := ℂ) (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)).baireSpace
  have hempty : interior (⋃ n : ℕ, (W n : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) = ∅ :=
    interior_iUnion_eq_empty_of_isClosed_nat hclosed hnd
  rw [hcov, interior_univ] at hempty
  exact Set.notMem_empty (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hempty ▸ Set.mem_univ _)

/-- For every positive dimension `0 < d`, `TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ`
equipped with the weak-* (pointwise convergence) topology is not pseudometrizable. -/
theorem not_pseudoMetrizableSpace_euclidean {d : ℕ} (hd : 0 < d) :
    ¬ TopologicalSpace.PseudoMetrizableSpace
        (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
  intro h
  have : FirstCountableTopology (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
    @TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology _ _ h
  exact not_firstCountableTopology_euclidean hd this

end NonMetrizable

end TemperedDistribution
