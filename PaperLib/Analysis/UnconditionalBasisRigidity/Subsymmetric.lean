module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic

import TauCeti.Analysis.Normed.Module.Bases.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Equivalence, Subsymmetric Bases, Dual Unconditional Bases, and Block Sequences

This module develops quantitative equivalence, subsymmetry, dual unconditional basic sequences,
complemented subspaces, block basic sequences, and quasi-multiplicative growth bounds for
unconditional Schauder bases:
1. **Quantitative equivalence**: `GeneralSchauderBasis.IsKEquivalent` and
   `UnconditionalSchauderBasis.IsKEquivalentToSeq` comparing an unconditional Schauder basis with
   an arbitrary target sequence via uniform finite-sum norm bounds.
2. **Subsymmetric bases**: `UnconditionalSchauderBasis.IsSubsymmetric`.
3. **Dual unconditional basic sequence**: `UnconditionalSchauderBasis.dualBasis` on the closed
   linear span `(Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure` in `StrongDual 𝕜 X`,
   with projection bound `nnnormProjBound_dualBasis_le`.
4. **Complemented subspaces and block basic sequences**: `Submodule.IsKComplemented` and
   `UnconditionalSchauderBasis.IsBlockBasicSequence`.
5. **Growth criteria for `C₀` and `ℓ¹` and quasi-multiplicative bounds**:
   `UnconditionalSchauderBasis.isEquivalent_zeroAtInfty_of_bddAbove_norm_sum_one`,
   `UnconditionalSchauderBasis.isEquivalent_lp_one_of_bddAbove_dual_norm_sum_one`, and
   `UnconditionalSchauderBasis.exists_rpow_bounds_of_quasiMultiplicative`.

## Main declarations

- `GeneralSchauderBasis.IsKEquivalent`, `GeneralSchauderBasis.isKEquivalent_def`,
  `GeneralSchauderBasis.IsKEquivalent.isEquivalent`,
  `GeneralSchauderBasis.IsKEquivalent.norm_sum_le`
- `UnconditionalSchauderBasis.IsKEquivalentToSeq`,
  `UnconditionalSchauderBasis.isKEquivalentToSeq_def`,
  `UnconditionalSchauderBasis.isKEquivalent_iff_isKEquivalentToSeq`
- `UnconditionalSchauderBasis.IsSubsymmetric`, `UnconditionalSchauderBasis.isSubsymmetric_def`
- `UnconditionalSchauderBasis.dualBasis`, `UnconditionalSchauderBasis.coe_dualBasis_apply`,
  `UnconditionalSchauderBasis.dualBasis_coord_apply`,
  `UnconditionalSchauderBasis.nnnormProjBound_dualBasis_le`
- `Submodule.IsKComplemented`, `UnconditionalSchauderBasis.IsBlockBasicSequence`
- `UnconditionalSchauderBasis.isEquivalent_zeroAtInfty_of_bddAbove_norm_sum_one`,
  `UnconditionalSchauderBasis.isEquivalent_lp_one_of_bddAbove_dual_norm_sum_one`,
  `UnconditionalSchauderBasis.exists_rpow_bounds_of_quasiMultiplicative`

## References

* P. G. Casazza, *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*,
  arXiv:2202.07057 (2022) (source licensed under CC BY 4.0).
-/

open Filter Topology

public section

namespace GeneralSchauderBasis

section KEquiv

variable {β 𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {L : SummationFilter β}

/-- Two generalized Schauder bases are `K`-equivalent (`1 ≤ K`) if there is a topological
linear isomorphism sending `b₁ i` to `b₂ i` with both operator norms bounded by `K`. -/
def IsKEquivalent (b₁ : GeneralSchauderBasis β 𝕜 X L)
    (b₂ : GeneralSchauderBasis β 𝕜 Y L) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∃ T : X ≃L[𝕜] Y, (∀ i, T (b₁ i) = b₂ i) ∧
    ‖(T : X →L[𝕜] Y)‖ ≤ K ∧ ‖(T.symm : Y →L[𝕜] X)‖ ≤ K

theorem isKEquivalent_def (b₁ : GeneralSchauderBasis β 𝕜 X L)
    (b₂ : GeneralSchauderBasis β 𝕜 Y L) (K : ℝ) :
    b₁.IsKEquivalent b₂ K ↔ 1 ≤ K ∧ ∃ T : X ≃L[𝕜] Y, (∀ i, T (b₁ i) = b₂ i) ∧
      ‖(T : X →L[𝕜] Y)‖ ≤ K ∧ ‖(T.symm : Y →L[𝕜] X)‖ ≤ K :=
  Iff.rfl

theorem IsKEquivalent.isEquivalent {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} {K : ℝ} (h : b₁.IsKEquivalent b₂ K) :
    b₁.IsEquivalent b₂ := by
  rcases h with ⟨_, T, hT, _, _⟩
  exact (b₁.isEquivalent_def b₂).2 ⟨T, hT⟩

theorem IsKEquivalent.refl (b : GeneralSchauderBasis β 𝕜 X L) :
    b.IsKEquivalent b 1 := by
  refine ⟨le_rfl, ContinuousLinearEquiv.refl 𝕜 X, fun _ ↦ rfl, ?_, ?_⟩ <;>
    simp [ContinuousLinearMap.norm_id_le]

theorem IsKEquivalent.symm {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} {K : ℝ} (h : b₁.IsKEquivalent b₂ K) :
    b₂.IsKEquivalent b₁ K := by
  rcases h with ⟨hK, T, hT, hT1, hT2⟩
  refine ⟨hK, T.symm, fun i ↦ ?_, hT2, hT1⟩
  rw [← hT i, ContinuousLinearEquiv.symm_apply_apply]

theorem IsKEquivalent.trans {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} {b₃ : GeneralSchauderBasis β 𝕜 Z L}
    {K₁ K₂ : ℝ} (h₁₂ : b₁.IsKEquivalent b₂ K₁) (h₂₃ : b₂.IsKEquivalent b₃ K₂) :
    b₁.IsKEquivalent b₃ (K₁ * K₂) := by
  rcases h₁₂ with ⟨hK₁, T₁, hT₁, h1a, h1b⟩
  rcases h₂₃ with ⟨hK₂, T₂, hT₂, h2a, h2b⟩
  have hK₁0 : 0 ≤ K₁ := by linarith
  have hK₂0 : 0 ≤ K₂ := by linarith
  refine ⟨by nlinarith, T₁.trans T₂, fun i ↦ ?_, ?_, ?_⟩
  · simp [hT₁ i, hT₂ i]
  · calc ‖((T₁.trans T₂ : X ≃L[𝕜] Z) : X →L[𝕜] Z)‖
        = ‖(T₂ : Y →L[𝕜] Z).comp (T₁ : X →L[𝕜] Y)‖ := rfl
      _ ≤ ‖(T₂ : Y →L[𝕜] Z)‖ * ‖(T₁ : X →L[𝕜] Y)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K₂ * K₁ := mul_le_mul h2a h1a (norm_nonneg _) hK₂0
      _ = K₁ * K₂ := mul_comm _ _
  · calc ‖(((T₁.trans T₂).symm : Z ≃L[𝕜] X) : Z →L[𝕜] X)‖
        = ‖(T₁.symm : Y →L[𝕜] X).comp (T₂.symm : Z →L[𝕜] Y)‖ := rfl
      _ ≤ ‖(T₁.symm : Y →L[𝕜] X)‖ * ‖(T₂.symm : Z →L[𝕜] Y)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K₁ * K₂ := mul_le_mul h1b h2b (norm_nonneg _) hK₁0

theorem IsKEquivalent.norm_sum_le {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} {K : ℝ} (h : b₁.IsKEquivalent b₂ K)
    (A : Finset β) (a : β → 𝕜) :
    ‖∑ i ∈ A, a i • b₂ i‖ ≤ K * ‖∑ i ∈ A, a i • b₁ i‖ ∧
      ‖∑ i ∈ A, a i • b₁ i‖ ≤ K * ‖∑ i ∈ A, a i • b₂ i‖ := by
  rcases h with ⟨_, T, hT, hT1, hT2⟩
  have heq : (T : X →L[𝕜] Y) (∑ i ∈ A, a i • b₁ i) = ∑ i ∈ A, a i • b₂ i := by
    simp [map_sum, map_smul, hT]
  have heq' : (T.symm : Y →L[𝕜] X) (∑ i ∈ A, a i • b₂ i) = ∑ i ∈ A, a i • b₁ i := by
    rw [← heq]
    exact T.symm_apply_apply _
  refine ⟨?_, ?_⟩
  · calc ‖∑ i ∈ A, a i • b₂ i‖
        = ‖(T : X →L[𝕜] Y) (∑ i ∈ A, a i • b₁ i)‖ := by rw [heq]
      _ ≤ ‖(T : X →L[𝕜] Y)‖ * ‖∑ i ∈ A, a i • b₁ i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖∑ i ∈ A, a i • b₁ i‖ :=
        mul_le_mul_of_nonneg_right hT1 (norm_nonneg _)
  · calc ‖∑ i ∈ A, a i • b₁ i‖
        = ‖(T.symm : Y →L[𝕜] X) (∑ i ∈ A, a i • b₂ i)‖ := by rw [heq']
      _ ≤ ‖(T.symm : Y →L[𝕜] X)‖ * ‖∑ i ∈ A, a i • b₂ i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖∑ i ∈ A, a i • b₂ i‖ :=
        mul_le_mul_of_nonneg_right hT2 (norm_nonneg _)

end KEquiv

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

section SubsymmetricDefs

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- An unconditional Schauder basis `b` on `ℕ` is `K`-equivalent (`1 ≤ K`) to a sequence
`u : ℕ → Y` if `(1 / K) * ‖∑ i ∈ A, a i • u i‖ ≤ ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ i ∈ A, a i • u i‖`
for all finite subsets `A : Finset ℕ` and scalar families `a : ℕ → 𝕜`. -/
def IsKEquivalentToSeq (b : UnconditionalSchauderBasis ℕ 𝕜 X) (K : ℝ) (u : ℕ → Y) : Prop :=
  1 ≤ K ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
    (1 / K) * ‖∑ i ∈ A, a i • u i‖ ≤ ‖∑ i ∈ A, a i • b i‖ ∧
      ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ i ∈ A, a i • u i‖

theorem isKEquivalentToSeq_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) (K : ℝ) (u : ℕ → Y) :
    b.IsKEquivalentToSeq K u ↔ 1 ≤ K ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      (1 / K) * ‖∑ i ∈ A, a i • u i‖ ≤ ‖∑ i ∈ A, a i • b i‖ ∧
        ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ i ∈ A, a i • u i‖ :=
  Iff.rfl

theorem IsKEquivalentToSeq.refl (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.IsKEquivalentToSeq 1 b := by
  refine ⟨le_rfl, fun A a ↦ ?_⟩
  simp

theorem IsKEquivalentToSeq.norm_basis_sum_le {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {K : ℝ} {u : ℕ → Y} (h : b.IsKEquivalentToSeq K u) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ i ∈ A, a i • u i‖ :=
  (h.2 A a).2

theorem IsKEquivalentToSeq.norm_seq_sum_le {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {K : ℝ} {u : ℕ → Y} (h : b.IsKEquivalentToSeq K u) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • u i‖ ≤ K * ‖∑ i ∈ A, a i • b i‖ := by
  have hK : 0 < K := by linarith [h.1]
  have h1 := (h.2 A a).1
  rw [one_div, inv_mul_le_iff₀ hK] at h1
  exact h1

theorem IsKEquivalentToSeq.of_isKEquivalent {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X}
    {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y} {K : ℝ} (h : b₁.IsKEquivalent b₂ K) :
    b₁.IsKEquivalentToSeq K b₂ := by
  refine ⟨h.1, fun A a ↦ ?_⟩
  have hK : 0 < K := by linarith [h.1]
  obtain ⟨h21, h12⟩ := h.norm_sum_le A a
  refine ⟨?_, h12⟩
  rw [one_div, inv_mul_le_iff₀ hK]
  exact h21

/-- On Banach spaces, `K`-equivalence of two unconditional bases on `ℕ` coincides with
`K`-equivalence of their finite-sum norms. -/
theorem isKEquivalent_iff_isKEquivalentToSeq [CompleteSpace X] [CompleteSpace Y]
    (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X) (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) {K : ℝ} :
    b₁.IsKEquivalent b₂ K ↔ b₁.IsKEquivalentToSeq K b₂ := by
  refine ⟨IsKEquivalentToSeq.of_isKEquivalent, fun h ↦ ?_⟩
  rcases h with ⟨hK, hbounds⟩
  have hK0 : 0 < K := by linarith
  have heq : b₁.IsEquivalent b₂ := by
    rw [b₁.isEquivalent_iff_exists_norm_sum_bounds b₂]
    refine ⟨K⁻¹, inv_pos.mpr hK0, K, hK0, fun A a ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hbounds A a
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ hK0]
      exact hhi
    · rw [one_div, inv_mul_le_iff₀ hK0] at hlo
      exact hlo
  obtain ⟨T, hT⟩ := (b₁.isEquivalent_def b₂).1 heq
  refine ⟨hK, T, hT, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro x
    have hsum1 : Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₁.coord i x • b₁ i) atTop (𝓝 x) :=
      b₁.expansion x
    have hsum2 : Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₁.coord i x • b₂ i) atTop (𝓝 (T x)) := by
      have hc : Tendsto (fun A : Finset ℕ ↦ T (∑ i ∈ A, b₁.coord i x • b₁ i)) atTop (𝓝 (T x)) :=
        T.continuous.tendsto x |>.comp hsum1
      simpa [map_sum, map_smul, hT] using hc
    apply le_of_tendsto_of_tendsto' hsum2.norm (hsum1.norm.const_mul K)
    intro A
    have h1 := (hbounds A (fun i ↦ b₁.coord i x)).1
    rw [one_div, inv_mul_le_iff₀ hK0] at h1
    exact h1
  · apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro y
    have hsum2 : Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₂.coord i y • b₂ i) atTop (𝓝 y) :=
      b₂.expansion y
    have hsum1 :
        Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₂.coord i y • b₁ i) atTop (𝓝 (T.symm y)) := by
      have hc :
          Tendsto (fun A : Finset ℕ ↦ T.symm (∑ i ∈ A, b₂.coord i y • b₂ i))
            atTop (𝓝 (T.symm y)) :=
        T.symm.continuous.tendsto y |>.comp hsum2
      have hTsymm : ∀ i, T.symm (b₂ i) = b₁ i := fun i ↦ by
        rw [← hT i]
        exact T.symm_apply_apply _
      simpa [map_sum, map_smul, hTsymm] using hc
    apply le_of_tendsto_of_tendsto' hsum1.norm (hsum2.norm.const_mul K)
    intro A
    exact (hbounds A (fun i ↦ b₂.coord i y)).2

/-- An unconditional Schauder basis `b` on `ℕ` is subsymmetric if there is a uniform constant
`K ≥ 1` such that `b` is `K`-equivalent to every strictly increasing subsequence `b ∘ φ`. -/
def IsSubsymmetric (b : UnconditionalSchauderBasis ℕ 𝕜 X) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ φ : ℕ → ℕ, StrictMono φ → b.IsKEquivalentToSeq K (fun i ↦ b (φ i))

theorem isSubsymmetric_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.IsSubsymmetric ↔
      ∃ K : ℝ, 1 ≤ K ∧ ∀ φ : ℕ → ℕ, StrictMono φ → b.IsKEquivalentToSeq K (fun i ↦ b (φ i)) :=
  Iff.rfl

private def dualBasisVec (b : UnconditionalSchauderBasis ℕ 𝕜 X) (i : ℕ) :
    (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure :=
  ⟨b.coord i, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩

private noncomputable def dualBasisCoord (b : UnconditionalSchauderBasis ℕ 𝕜 X) (i : ℕ) :
    StrongDual 𝕜 (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure :=
  (ContinuousLinearMap.apply 𝕜 𝕜 (b i)).comp (Submodule.subtypeL _)

private theorem tendsto_dualBasis_partialSum [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (f : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure) :
    Tendsto (fun A : Finset ℕ ↦
      ∑ i ∈ A, dualBasisCoord b i f • dualBasisVec b i)
      atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := (b.nnNormProjBound : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hC1 : 0 < C + 1 := by linarith
  have hmem : (f : StrongDual 𝕜 X) ∈ closure (Submodule.span 𝕜 (Set.range b.coord)) :=
    f.property
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ := hmem (ε / (C + 1)) (div_pos hε hC1)
  change g₀ ∈ Submodule.span 𝕜 (Set.range b.coord) at hg₀_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg₀_mem
  rcases hg₀_mem with ⟨c, rfl⟩
  let B : Finset ℕ := c.support
  refine ⟨B, fun A hBA ↦ ?_⟩
  rw [dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub]
  have hSA : ∀ (h : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure),
      ((∑ i ∈ A, dualBasisCoord b i h • dualBasisVec b i :
        (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure) : StrongDual 𝕜 X) =
      (h : StrongDual 𝕜 X).comp (b.proj A) := by
    intro h
    rw [Submodule.coe_sum, b.comp_proj_eq_sum]
    simp only [Submodule.coe_smul_of_tower, dualBasisCoord, dualBasisVec,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearMap.apply_apply]
  let gSub : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure :=
    ⟨c.sum fun i a ↦ a • b.coord i, Submodule.le_topologicalClosure _
      (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩)⟩
  have hSg : (gSub : StrongDual 𝕜 X).comp (b.proj A) = (gSub : StrongDual 𝕜 X) := by
    ext x
    simp only [gSub, ContinuousLinearMap.comp_apply, Finsupp.sum, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [b.proj_apply, b.coord_sum _ (hBA hi)]
  rw [hSA f]
  have hdecomp : (f : StrongDual 𝕜 X).comp (b.proj A) - (f : StrongDual 𝕜 X) =
      ((f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)).comp (b.proj A) +
        ((gSub : StrongDual 𝕜 X) - (f : StrongDual 𝕜 X)) := by
    ext x
    simp [hSg]
  rw [hdecomp]
  have h1 : ‖((f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)).comp (b.proj A)‖ ≤
      C * ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ := by
    calc ‖((f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)).comp (b.proj A)‖
        ≤ ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ * ‖b.proj A‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ * C :=
          mul_le_mul_of_nonneg_left (b.norm_proj_le_nnNormProjBound A) (norm_nonneg _)
      _ = C * ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ := mul_comm _ _
  have hdist : ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ < ε / (C + 1) := by
    simpa [gSub, dist_eq_norm] using hg₀_dist
  calc ‖((f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)).comp (b.proj A) +
          ((gSub : StrongDual 𝕜 X) - (f : StrongDual 𝕜 X))‖
      ≤ ‖((f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)).comp (b.proj A)‖ +
          ‖(gSub : StrongDual 𝕜 X) - (f : StrongDual 𝕜 X)‖ := norm_add_le _ _
    _ = ‖((f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)).comp (b.proj A)‖ +
          ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ := by rw [norm_sub_rev]
    _ ≤ C * ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ +
          ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ := by linarith
    _ = (C + 1) * ‖(f : StrongDual 𝕜 X) - (gSub : StrongDual 𝕜 X)‖ := by ring
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist hC1
    _ = ε := mul_div_cancel₀ _ (ne_of_gt hC1)

/-- The biorthogonal coordinate functionals of an unconditional Schauder basis on `ℕ` form
an unconditional Schauder basis of their closed linear span in `StrongDual 𝕜 X`. -/
noncomputable def dualBasis [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    UnconditionalSchauderBasis ℕ 𝕜
      (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure where
  basis := dualBasisVec b
  coord := dualBasisCoord b
  ortho i j := by
    simp [dualBasisCoord, dualBasisVec, b.ortho, Pi.single_apply, eq_comm]
  expansion f := tendsto_dualBasis_partialSum b f

@[simp]
theorem coe_dualBasis_apply [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) (i : ℕ) :
    (b.dualBasis i : StrongDual 𝕜 X) = b.coord i := by
  simp [dualBasis, dualBasisVec]

@[simp]
theorem dualBasis_coord_apply [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (f : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure) (i : ℕ) :
    b.dualBasis.coord i f = (f : StrongDual 𝕜 X) (b i) := by
  simp [dualBasis, dualBasisCoord]

/-- Finite coordinate projections of `b.dualBasis` are the restricted adjoint projections. -/
theorem coe_dualBasis_proj [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (A : Finset ℕ) (f : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure) :
    (b.dualBasis.proj A f : StrongDual 𝕜 X) = (f : StrongDual 𝕜 X).comp (b.proj A) := by
  rw [GeneralSchauderBasis.proj_apply, Submodule.coe_sum, b.comp_proj_eq_sum]
  simp [coe_dualBasis_apply, dualBasis_coord_apply]

/-- The unconditional projection constant of `b.dualBasis` is bounded by `b.nnnormProjBound`. -/
theorem nnnormProjBound_dualBasis_le [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.dualBasis.nnNormProjBound ≤ b.nnNormProjBound := by
  apply ciSup_le
  intro A
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro f
  rw [← Submodule.norm_coe, coe_dualBasis_proj]
  calc ‖(f : StrongDual 𝕜 X).comp (b.proj A)‖
      ≤ ‖(f : StrongDual 𝕜 X)‖ * ‖b.proj A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f‖ * (b.nnNormProjBound : ℝ) :=
        mul_le_mul_of_nonneg_left (b.norm_proj_le_nnNormProjBound A) (norm_nonneg _)
    _ = (b.nnNormProjBound : ℝ) * ‖f‖ := mul_comm _ _

/-- A sequence `u : ℕ → X` is a block basic sequence of `b : UnconditionalSchauderBasis ℕ 𝕜 X`
if there exist a strictly increasing sequence `p : ℕ → ℕ` and scalars `c : ℕ → 𝕜` such that
`u j = ∑ n ∈ Finset.Ico (p j) (p (j + 1)), c n • b n ≠ 0` for all `j`. -/
def IsBlockBasicSequence (b : UnconditionalSchauderBasis ℕ 𝕜 X) (u : ℕ → X) : Prop :=
  ∃ (p : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono p ∧
    ∀ j : ℕ, u j ≠ 0 ∧ u j = ∑ n ∈ Finset.Ico (p j) (p (j + 1)), c n • b n

theorem isBlockBasicSequence_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) (u : ℕ → X) :
    b.IsBlockBasicSequence u ↔ ∃ (p : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono p ∧
      ∀ j : ℕ, u j ≠ 0 ∧ u j = ∑ n ∈ Finset.Ico (p j) (p (j + 1)), c n • b n :=
  Iff.rfl

end SubsymmetricDefs

section GrowthCriteria

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- If `b` is a seminormalized unconditional basis on `ℕ` whose partial sums `∑ i ∈ range n, b i`
are uniformly bounded in norm, then `b` is equivalent to the canonical unit vector basis of
`C₀(ℕ, 𝕜)`. -/
theorem isEquivalent_zeroAtInfty_of_bddAbove_norm_sum_one
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSeminormalized)
    (hbdd : BddAbove (Set.range (fun n : ℕ ↦ ‖∑ i ∈ Finset.range n, b i‖))) :
    b.IsEquivalent (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) := by
  rw [b.isEquivalent_iff_exists_norm_sum_bounds
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))]
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨_, _⟩⟩ := b.isSeminormalized_iff.1 hb
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 1
  have hM : 0 < M := by positivity
  let C : ℝ := (b.nnNormProjBound : ℝ)
  have hC1 : 1 ≤ C := by
    have h0 : ‖b.proj ∅‖ ≤ C := b.norm_proj_le_nnNormProjBound ∅
    have h1 : ‖b.proj {0}‖ ≤ C := b.norm_proj_le_nnNormProjBound {0}
    rw [b.norm_proj_singleton 0] at h1
    linarith [b.one_le_norm_coord_mul_norm 0]
  refine ⟨(4 * C * M)⁻¹, inv_pos.mpr (by positivity), C / δ, div_pos (by linarith) hδ, ?_⟩
  intro A a
  let e0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ (by positivity)]
    by_cases hA : A = ∅
    · subst hA; simp
    · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA
      let t : ℝ := A.sup' hAne (fun i ↦ ‖a i‖)
      have ht : 0 ≤ t := le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖a i‖) hAne.choose_spec)
      let N : ℕ := A.sup id + 1
      have hAN : A ⊆ Finset.range N := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      have hnorm_sum : ‖∑ i ∈ A, a i • b i‖ ≤ 4 * t * C * ‖∑ i ∈ Finset.range N, b i‖ := by
        have hsum1 : ∑ j ∈ Finset.range N, b j = ∑ j ∈ Finset.range N, (1 : 𝕜) • b j := by simp
        have heq : ∑ i ∈ A, a i • b i =
            ∑ i ∈ Finset.range N, (if i ∈ A then a i else 0) •
              b.coord i (∑ j ∈ Finset.range N, b j) • b i := by
          rw [← Finset.sum_subset hAN]
          · apply Finset.sum_congr rfl
            intro i hi
            rw [hsum1, b.coord_sum _ (hAN hi)]
            simp [hi]
          · intro i _ hiA
            simp [hiA]
        rw [heq]
        refine b.norm_sum_smul_coord_smul_le (fun S ↦ b.norm_proj_le_nnNormProjBound S)
          (Finset.range N) ht ?_ _
        intro i _
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte]
          exact Finset.le_sup' (fun j ↦ ‖a j‖) hi
        · simp [hi, ht]
      have hNle : ‖∑ i ∈ Finset.range N, b i‖ ≤ M :=
        le_trans (hM₀ ⟨N, rfl⟩) (le_max_left _ _)
      have htle : t ≤ ‖∑ i ∈ A, a i • e0 i‖ := by
        apply Finset.sup'_le
        intro i hi
        have hproj : e0.proj {i} (∑ j ∈ A, a j • e0 j) = a i • e0 i := by
          rw [map_sum, Finset.sum_eq_single i]
          · rw [map_smul, e0.proj_apply_basis_mem]
            simp
          · intro j _ hji
            rw [map_smul, e0.proj_apply_basis_mem]
            simp [hji]
          · intro hiA; exact absurd hi hiA
        have hnorm1 : ‖e0 i‖ = 1 :=
          GeneralSchauderBasis.isNormalized_iff.1
            ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis i
        calc ‖a i‖ = ‖a i • e0 i‖ := by rw [norm_smul, hnorm1, mul_one]
          _ = ‖e0.proj {i} (∑ j ∈ A, a j • e0 j)‖ := by rw [hproj]
          _ ≤ ‖e0.proj {i}‖ * ‖∑ j ∈ A, a j • e0 j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖∑ j ∈ A, a j • e0 j‖ :=
            mul_le_mul_of_nonneg_right
              (ZeroAtInftyContinuousMap.norm_unconditionalBasis_proj_le _) (norm_nonneg _)
          _ = ‖∑ j ∈ A, a j • e0 j‖ := one_mul _
      calc ‖∑ i ∈ A, a i • b i‖
          ≤ 4 * t * C * ‖∑ i ∈ Finset.range N, b i‖ := hnorm_sum
        _ ≤ 4 * t * C * M := mul_le_mul_of_nonneg_left hNle (by positivity)
        _ = (4 * C * M) * t := by ring
        _ ≤ (4 * C * M) * ‖∑ i ∈ A, a i • e0 i‖ :=
          mul_le_mul_of_nonneg_left htle (by positivity)
  · -- Coordinate-wise lower bound: for each `i ∈ A`, `‖a i‖ * δ ≤ C * ‖∑ j ∈ A, a j • b j‖`
    have hcoeff : ∀ i ∈ A, ‖a i‖ ≤ (C / δ) * ‖∑ j ∈ A, a j • b j‖ := by
      intro i hi
      have hproj : b.proj {i} (∑ j ∈ A, a j • b j) = a i • b i := by
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_smul, b.proj_apply_basis_mem]; simp
        · intro j _ hji; rw [map_smul, b.proj_apply_basis_mem]; simp [hji]
        · intro hiA; exact absurd hi hiA
      have h1 : ‖a i‖ * δ ≤ C * ‖∑ j ∈ A, a j • b j‖ := by
        calc ‖a i‖ * δ ≤ ‖a i‖ * ‖b i‖ := mul_le_mul_of_nonneg_left (hlow i) (norm_nonneg _)
          _ = ‖a i • b i‖ := (norm_smul _ _).symm
          _ = ‖b.proj {i} (∑ j ∈ A, a j • b j)‖ := by rw [hproj]
          _ ≤ ‖b.proj {i}‖ * ‖∑ j ∈ A, a j • b j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖∑ j ∈ A, a j • b j‖ :=
            mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound _) (norm_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact h1
    -- Bound the sup norm of `∑ i ∈ A, a i • e0 i` in `C₀(ℕ, 𝕜)`
    rw [ZeroAtInftyContinuousMap.norm_le (by positivity)]
    intro n
    have heval : (∑ i ∈ A, a i • e0 i) n = ∑ i ∈ A, a i * (if i = n then (1 : 𝕜) else 0) := by
      simp [e0, ZeroAtInftyContinuousMap.unconditionalBasis_apply,
        ZeroAtInftyContinuousMap.single_apply]
    rw [heval]
    by_cases hn : n ∈ A
    · rw [Finset.sum_eq_single n]
      · simpa using hcoeff n hn
      · intro i _ hin; simp [hin]
      · intro hnA; exact absurd hn hnA
    · have hzero : ∑ i ∈ A, a i * (if i = n then (1 : 𝕜) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hin : i ≠ n := fun h ↦ hn (h ▸ hi)
        simp [hin]
      rw [hzero, norm_zero]
      positivity

/-- If `b` is a seminormalized unconditional basis on `ℕ` whose dual partial sums
`∑ i ∈ range n, b.coord i` are uniformly bounded in norm, then `b` is equivalent to the canonical
unit vector basis of `ℓ^1(ℕ, 𝕜)`. -/
theorem isEquivalent_lp_one_of_bddAbove_dual_norm_sum_one
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSeminormalized)
    (hbdd : BddAbove (Set.range (fun n : ℕ ↦ ‖∑ i ∈ Finset.range n, b.coord i‖))) :
    b.IsEquivalent (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top) := by
  rw [b.isEquivalent_iff_exists_norm_sum_bounds
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top)]
  obtain ⟨⟨_, _, _⟩, ⟨M, hupp⟩⟩ := b.isSeminormalized_iff.1 hb
  let M' : ℝ := max M 1
  have hM' : 0 < M' := by positivity
  obtain ⟨K₀, hK₀⟩ := hbdd
  let K : ℝ := max K₀ 1
  have hK : 0 < K := by positivity
  let C : ℝ := (b.nnNormProjBound : ℝ)
  have hC1 : 1 ≤ C := by
    have h1 : ‖b.proj {0}‖ ≤ C := b.norm_proj_le_nnNormProjBound {0}
    rw [b.norm_proj_singleton 0] at h1
    linarith [b.one_le_norm_coord_mul_norm 0]
  refine ⟨M'⁻¹, inv_pos.mpr hM', 4 * C * K, by positivity, ?_⟩
  intro A a
  let e1 := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top
  have he1_norm : ‖∑ i ∈ A, a i • e1 i‖ = ∑ i ∈ A, ‖a i‖ := by
    have heq : ∑ i ∈ A, a i • e1 i = ∑ i ∈ A, lp.single 1 i (a i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [e1]
      rw [lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
    have hpow := lp.norm_sum_single (by simp : (0 : ℝ) < (1 : ENNReal).toReal) a A
    simpa [heq] using hpow
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ hM', he1_norm]
    calc ‖∑ i ∈ A, a i • b i‖
        ≤ ∑ i ∈ A, ‖a i • b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ A, ‖a i‖ * ‖b i‖ := by simp [norm_smul]
      _ ≤ ∑ i ∈ A, ‖a i‖ * M' := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (le_trans (hupp i) (le_max_left _ _)) (norm_nonneg _)
      _ = M' * ∑ i ∈ A, ‖a i‖ := by rw [← Finset.sum_mul, mul_comm]
  · rw [he1_norm]
    let N : ℕ := A.sup id + 1
    have hAN : A ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    let s : ℕ → 𝕜 := fun i ↦
      if i ∈ A then (if a i = 0 then 0 else (RCLike.ofReal ‖a i‖) / a i) else 0
    have hs_bound : ∀ i ∈ Finset.range N, ‖s i‖ ≤ 1 := by
      intro i _
      by_cases hi : i ∈ A
      · simp only [s, hi, ↓reduceIte]
        by_cases hai : a i = 0
        · simp [hai]
        · simp only [hai, ↓reduceIte, norm_div, RCLike.norm_ofReal, abs_norm]
          rw [div_self (norm_ne_zero_iff.mpr hai)]
      · simp [s, hi]
    let φ : StrongDual 𝕜 X := ∑ i ∈ A, s i • b.coord i
    have hφ_apply : φ (∑ j ∈ A, a j • b j) = ∑ i ∈ A, RCLike.ofReal ‖a i‖ := by
      simp only [φ, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_smul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp only [b.ortho, Pi.single_eq_same, mul_one, s, hi, ↓reduceIte]
        by_cases hai : a i = 0
        · simp [hai]
        · simp only [hai, ↓reduceIte]
          rw [mul_comm (a i), div_mul_cancel₀ _ hai]
      · intro j _ hji
        simp [b.ortho, hji.symm]
      · intro hiA; exact absurd hi hiA
    have hφ_norm : ‖φ‖ ≤ 4 * C * K := by
      let ψ : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure :=
        ⟨φ, Submodule.le_topologicalClosure _
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_range_self i)))⟩
      let gN : (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure :=
        ⟨∑ j ∈ Finset.range N, b.coord j, Submodule.le_topologicalClosure _
          (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span (Set.mem_range_self j))⟩
      have hψ_eq : ψ = ∑ i ∈ Finset.range N, s i • b.dualBasis.coord i gN • b.dualBasis i := by
        ext x
        simp only [ψ, φ, gN, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          coe_dualBasis_apply, dualBasis_coord_apply, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_subset hAN]
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_eq_single i]
          · simp [b.ortho]
          · intro j _ hji
            simp [b.ortho, hji]
          · intro hiN
            exact absurd (hAN hi) hiN
        · intro i _ hiA
          simp [s, hiA]
      have hC_dual : ∀ S : Finset ℕ, ‖b.dualBasis.proj S‖ ≤ C := fun S ↦
        le_trans (b.dualBasis.norm_proj_le_nnNormProjBound S)
          (NNReal.coe_le_coe.mpr b.nnnormProjBound_dualBasis_le)
      calc ‖φ‖ = ‖ψ‖ := (Submodule.norm_coe ψ).symm
        _ = ‖∑ i ∈ Finset.range N, s i • b.dualBasis.coord i gN • b.dualBasis i‖ := by
          rw [hψ_eq]
        _ ≤ 4 * 1 * C * ‖gN‖ :=
          b.dualBasis.norm_sum_smul_coord_smul_le hC_dual (Finset.range N) zero_le_one hs_bound gN
        _ = 4 * C * ‖∑ j ∈ Finset.range N, b.coord j‖ := by
          have hgN : ‖gN‖ = ‖∑ j ∈ Finset.range N, b.coord j‖ := Submodule.norm_coe gN
          rw [hgN]
          ring
        _ ≤ 4 * C * K :=
          mul_le_mul_of_nonneg_left (le_trans (hK₀ ⟨N, rfl⟩) (le_max_left _ _)) (by positivity)
    have hsum_norm : ‖∑ i ∈ A, (RCLike.ofReal ‖a i‖ : 𝕜)‖ = ∑ i ∈ A, ‖a i‖ := by
      rw [← map_sum, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
    calc ∑ i ∈ A, ‖a i‖
        = ‖φ (∑ j ∈ A, a j • b j)‖ := by rw [hφ_apply, hsum_norm]
      _ ≤ ‖φ‖ * ‖∑ j ∈ A, a j • b j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (4 * C * K) * ‖∑ j ∈ A, a j • b j‖ :=
        mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)

/-- Quasi-multiplicative growth dichotomy (Lindenstrauss–Tzafriri, Theorem 2.a.9): if `f : ℕ → ℝ`
is positive on `n ≥ 1`, quasi-monotone (`f m ≤ C_m * f n` for `1 ≤ m ≤ n`), linearly bounded
(`f n ≤ M₀ * n`), and satisfies `(1 / K) * (f m * f n) ≤ f (m * n) ≤ K * (f m * f n)` for all
`m, n ≥ 1`, then either `(f (n + 1))` is bounded above or there exist `1 ≤ p` and `C > 0` with
`(1 / C) * n ^ (1 / p) ≤ f n ≤ C * n ^ (1 / p)` for all `n ≥ 1`. -/
theorem exists_rpow_bounds_of_quasiMultiplicative {f : ℕ → ℝ} {K C_m M₀ : ℝ}
    (hK : 1 ≤ K) (hCm : 1 ≤ C_m) (hM₀ : 0 < M₀)
    (hf_pos : ∀ n : ℕ, 1 ≤ n → 0 < f n)
    (hf_qmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → f m ≤ C_m * f n)
    (hf_lin : ∀ n : ℕ, 1 ≤ n → f n ≤ M₀ * (n : ℝ))
    (hf_qmult : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n →
      (1 / K) * (f m * f n) ≤ f (m * n) ∧ f (m * n) ≤ K * (f m * f n)) :
    BddAbove (Set.range (fun n : ℕ ↦ f (n + 1))) ∨
      ∃ p : ℝ, 1 ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (1 / C) * (n : ℝ) ^ (1 / p) ≤ f n ∧ f n ≤ C * (n : ℝ) ^ (1 / p) := by
  have hK0 : 0 < K := by linarith
  let g : ℕ → ℝ := fun k ↦ f (2 ^ k)
  have hg_pos : ∀ k : ℕ, 0 < g k := fun k ↦ hf_pos (2 ^ k) Nat.one_le_two_pow
  have hg_qmult : ∀ k l : ℕ, (1 / K) * (g k * g l) ≤ g (k + l) ∧ g (k + l) ≤ K * (g k * g l) := by
    intro k l
    simpa [g, pow_add] using hf_qmult (2 ^ k) Nat.one_le_two_pow (2 ^ l) Nat.one_le_two_pow
  let u : ℕ → ℝ := fun k ↦ Real.log (K * g k)
  let v : ℕ → ℝ := fun k ↦ Real.log (g k / K)
  have hu_sub : ∀ k l : ℕ, u (k + l) ≤ u k + u l := by
    intro k l
    have h1 : K * g (k + l) ≤ (K * g k) * (K * g l) := by
      have := (hg_qmult k l).2
      nlinarith
    rw [← Real.log_mul (mul_pos hK0 (hg_pos k)).ne' (mul_pos hK0 (hg_pos l)).ne']
    exact Real.log_le_log (mul_pos hK0 (hg_pos (k + l))) h1
  have hv_sup : ∀ k l : ℕ, v k + v l ≤ v (k + l) := by
    intro k l
    have h1 : (g k / K) * (g l / K) ≤ g (k + l) / K := by
      have := (hg_qmult k l).1
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hK0 hK0) hK0]
      rw [one_div] at this
      have h2 : g k * g l ≤ K * g (k + l) := by
        rwa [inv_mul_le_iff₀ hK0] at this
      nlinarith
    rw [← Real.log_mul (div_pos (hg_pos k) hK0).ne' (div_pos (hg_pos l) hK0).ne']
    exact Real.log_le_log (mul_pos (div_pos (hg_pos k) hK0) (div_pos (hg_pos l) hK0)) h1
  have hu_mul : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, u (m * k) ≤ (m : ℝ) * u k := by
    intro m hm k
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      linarith [hu_sub (m * k) k]
  have hv_mul : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, (m : ℝ) * v k ≤ v (m * k) := by
    intro m hm k
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      linarith [hv_sup (m * k) k]
  have hv_le_u : ∀ k : ℕ, v k ≤ u k := by
    intro k
    apply Real.log_le_log (div_pos (hg_pos k) hK0)
    rw [div_le_iff₀ hK0]
    have h1 : g k ≤ K * g k := le_mul_of_one_le_left (hg_pos k).le hK
    have h2 : K * g k ≤ K * g k * K :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) (hg_pos k).le) hK
    linarith
  let S : Set ℝ := {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = u k / (k : ℝ)}
  have hS_ne : S.Nonempty := ⟨u 1 / (1 : ℕ), ⟨1, le_rfl, rfl⟩⟩
  have hS_bdd : BddBelow S := by
    refine ⟨v 1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [le_div_iff₀ hk0]
    calc v 1 * (k : ℝ) = (k : ℝ) * v 1 := mul_comm _ _
      _ ≤ v (k * 1) := hv_mul k hk 1
      _ = v k := by rw [mul_one]
      _ ≤ u k := hv_le_u k
  let α : ℝ := sInf S
  have hα_upper : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * α ≤ u k := by
    intro k hk
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [mul_comm, ← le_div_iff₀ hk0]
    exact csInf_le hS_bdd ⟨k, hk, rfl⟩
  have hα_lower : ∀ r : ℕ, 1 ≤ r → v r ≤ (r : ℝ) * α := by
    intro r hr
    have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    rw [mul_comm, ← div_le_iff₀ hr0]
    apply le_csInf hS_ne
    rintro _ ⟨k, hk, rfl⟩
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [div_le_div_iff₀ hr0 hk0]
    calc v r * (k : ℝ) = (k : ℝ) * v r := mul_comm _ _
      _ ≤ v (k * r) := hv_mul k hk r
      _ ≤ u (k * r) := hv_le_u (k * r)
      _ = u (r * k) := by rw [mul_comm]
      _ ≤ (r : ℝ) * u k := hu_mul r hr k
      _ = u k * (r : ℝ) := mul_comm _ _
  have hg_exp : ∀ k : ℕ, (1 / K) * Real.exp (α * (k : ℝ)) ≤ g k ∧
      g k ≤ K * Real.exp (α * (k : ℝ)) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have h0 := hg_qmult 0 0
      simp only [zero_add, one_div] at h0
      refine ⟨?_, ?_⟩
      · have h1 : 1 * g 0 ≤ (K * g 0) * g 0 := by
          simpa [mul_assoc] using h0.2
        have h2 : 1 ≤ K * g 0 := le_of_mul_le_mul_right h1 (hg_pos 0)
        rw [one_div]
        rwa [inv_le_iff_one_le_mul₀' hK0]
      · have h1 : g 0 * g 0 ≤ K * g 0 := by
          have := h0.1
          rwa [inv_mul_le_iff₀ hK0] at this
        exact le_of_mul_le_mul_right h1 (hg_pos 0)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hlo : g k / K ≤ Real.exp (α * (k : ℝ)) := by
        rw [← Real.log_le_iff_le_exp (div_pos (hg_pos k) hK0)]
        simpa [v, mul_comm] using hα_lower k hk1
      have hhi : Real.exp (α * (k : ℝ)) ≤ K * g k := by
        rw [← Real.le_log_iff_exp_le (mul_pos hK0 (hg_pos k))]
        simpa [u, mul_comm] using hα_upper k hk1
      refine ⟨?_, ?_⟩
      · rw [one_div, inv_mul_le_iff₀ hK0]
        exact hhi
      · exact (div_le_iff₀' hK0).1 hlo
  by_cases hα : α ≤ 0
  · left
    refine ⟨C_m * K, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hpow : n + 1 ≤ 2 ^ (n + 1) := le_of_lt (Nat.lt_two_pow_self)
    have h1 : f (n + 1) ≤ C_m * g (n + 1) := hf_qmono (n + 1) (2 ^ (n + 1)) hn1 hpow
    have h2 : g (n + 1) ≤ K := by
      have hexp : Real.exp (α * ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg _)
      nlinarith [(hg_exp (n + 1)).2]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
  · push Not at hα
    right
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hα_le_log2 : α ≤ Real.log 2 := by
      by_contra hgt
      push Not at hgt
      have hdiff : 0 < α - Real.log 2 := sub_pos.mpr hgt
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((Real.log (K * M₀) + 1) / (α - Real.log 2))
      let k : ℕ := max k₀ 1
      have hk1 : 1 ≤ k := le_max_right _ _
      have hk : (Real.log (K * M₀) + 1) / (α - Real.log 2) < (k : ℝ) :=
        lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_left _ _))
      have hlin_k : g k ≤ M₀ * (2 : ℝ) ^ k := by
        simpa [g] using hf_lin (2 ^ k) Nat.one_le_two_pow
      have hexp_k : Real.exp (α * (k : ℝ)) ≤ K * M₀ * (2 : ℝ) ^ k := by
        have hlo_k := (hg_exp k).1
        rw [one_div, inv_mul_le_iff₀ hK0] at hlo_k
        calc Real.exp (α * (k : ℝ)) ≤ K * g k := hlo_k
          _ ≤ K * (M₀ * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hlin_k (by linarith)
          _ = K * M₀ * (2 : ℝ) ^ k := by ring
      have hlog_k : α * (k : ℝ) ≤ Real.log (K * M₀) + (k : ℝ) * Real.log 2 := by
        have h1 := Real.log_le_log (Real.exp_pos _) hexp_k
        rw [Real.log_exp, Real.log_mul (mul_pos hK0 hM₀).ne' (pow_ne_zero _ two_ne_zero),
          Real.log_pow] at h1
        exact h1
      have h2 := (div_lt_iff₀ hdiff).mp hk
      nlinarith
    let p : ℝ := Real.log 2 / α
    have hp1 : 1 ≤ p := (one_le_div hα).mpr hα_le_log2
    have hp0 : 0 < p := by linarith
    let C : ℝ := 2 * C_m * K
    have hC0 : 0 < C := by positivity
    refine ⟨p, hp1, C, hC0, fun (n : ℕ) (hn : 1 ≤ n) ↦ ?_⟩
    let r : ℕ := Nat.log 2 n
    have hr_lo : 2 ^ r ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hr_hi : n ≤ 2 ^ (r + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
    have hr_pow1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h_exp_r : Real.exp (α * (r : ℝ)) = ((2 : ℝ) ^ r) ^ (1 / p) := by
      have hαp : α * (r : ℝ) = ((r : ℝ) * Real.log 2) * (1 / p) := by
        simp only [p, one_div, inv_div]
        field_simp [hα.ne', hlog2_pos.ne']
      rw [hαp, ← Real.log_pow, Real.rpow_def_of_pos (by positivity)]
    have h_exp_r1 : Real.exp (α * ((r + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (r + 1)) ^ (1 / p) := by
      have hαp : α * ((r + 1 : ℕ) : ℝ) = (((r + 1 : ℕ) : ℝ) * Real.log 2) * (1 / p) := by
        simp only [p, one_div, inv_div]
        field_simp [hα.ne', hlog2_pos.ne']
      rw [hαp, ← Real.log_pow, Real.rpow_def_of_pos (by positivity)]
    have h1p_nonneg : 0 ≤ 1 / p := by positivity
    have h1p_le_one : 1 / p ≤ 1 := div_le_one_of_le₀ hp1 (by linarith)
    have h_n_lo : ((2 : ℝ) ^ r) ^ (1 / p) ≤ (n : ℝ) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr_lo) h1p_nonneg
    have h_n_hi : (n : ℝ) ^ (1 / p) ≤ ((2 : ℝ) ^ (r + 1)) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr_hi) h1p_nonneg
    have h_step2 : ((2 : ℝ) ^ (r + 1)) ^ (1 / p) ≤ 2 * ((2 : ℝ) ^ r) ^ (1 / p) := by
      rw [pow_succ, Real.mul_rpow (by positivity) zero_le_two]
      have h2le : (2 : ℝ) ^ (1 / p) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1p_le_one
          _ = 2 := Real.rpow_one 2
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r) (1 / p)]
    refine ⟨?_, ?_⟩
    · rw [one_div, inv_mul_le_iff₀ hC0]
      have hmono1 : g r ≤ C_m * f n := hf_qmono (2 ^ r) n hr_pow1 hr_lo
      have hlo_g : Real.exp (α * (r : ℝ)) ≤ K * g r := by
        have := (hg_exp r).1
        rw [one_div, inv_mul_le_iff₀ hK0] at this
        exact this
      rw [h_exp_r] at hlo_g
      have h_n_le2 : (n : ℝ) ^ (1 / p) ≤ 2 * ((2 : ℝ) ^ r) ^ (1 / p) := le_trans h_n_hi h_step2
      calc (n : ℝ) ^ (1 / p) ≤ 2 * ((2 : ℝ) ^ r) ^ (1 / p) := h_n_le2
        _ ≤ 2 * (K * g r) := by linarith
        _ ≤ 2 * (K * (C_m * f n)) := by nlinarith
        _ = C * f n := by simp only [C]; ring
    · have hmono2 : f n ≤ C_m * g (r + 1) := hf_qmono n (2 ^ (r + 1)) hn hr_hi
      have hhi_g : g (r + 1) ≤ K * ((2 : ℝ) ^ (r + 1)) ^ (1 / p) := by
        rw [← h_exp_r1]
        exact (hg_exp (r + 1)).2
      calc f n ≤ C_m * g (r + 1) := hmono2
        _ ≤ C_m * (K * ((2 : ℝ) ^ (r + 1)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hhi_g (by linarith)
        _ ≤ C_m * (K * (2 * ((2 : ℝ) ^ r) ^ (1 / p))) := by nlinarith
        _ ≤ C_m * (K * (2 * (n : ℝ) ^ (1 / p))) := by nlinarith
        _ = C * (n : ℝ) ^ (1 / p) := by simp only [C]; ring

end GrowthCriteria

end UnconditionalSchauderBasis

namespace Submodule

/-- A submodule `M` of a normed space `X` is `K`-complemented if there exists a bounded
linear projection `P : X →L[𝕜] X` onto `M` with `‖P‖ ≤ K`. -/
def IsKComplemented {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) (K : ℝ) : Prop :=
  ∃ P : X →L[𝕜] X, LinearMap.range P.toLinearMap = M ∧ P.comp P = P ∧ ‖P‖ ≤ K

theorem isKComplemented_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) (K : ℝ) :
    M.IsKComplemented K ↔
      ∃ P : X →L[𝕜] X, LinearMap.range P.toLinearMap = M ∧ P.comp P = P ∧ ‖P‖ ≤ K :=
  Iff.rfl

end Submodule

end

