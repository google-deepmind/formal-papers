module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Complement

import PaperLib.Analysis.Normed.MonotoneBasisSuppression.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Basis Constants, `1`-Complementation, and Shrinking Markushevich Bases

This module develops quantitative projection constants, unconditional basis constants, block
sequences, and shrinking Markushevich bases in seminormed, normed, and Banach spaces:
1. **`1`-complemented subspaces and monotone/bimonotone Schauder bases**: `IsOneComplemented`,
   `ClosedComplemented.completeSpace`, `IsMonotone`, `IsBimonotone`, interval-projection
   equivalence `isBimonotone_iff_norm_proj_sub_le_one`, and compact tail decay
   `tendsto_id_sub_proj_comp_of_isCompactOperator` from any seminormed domain.
2. **Unconditional constant of an unconditional Schauder basis**: `unconditionalConstant`, finite
   Abel multiplier bounds, two-sided `nnnormProjBound` comparison (`4 *` over `ℝ`/`ℂ` and `2 *`
   over `ℝ`), exact `ℓ^∞`-multiplier identity
   `‖b.unconditional_toProjectionFamily.multiplier‖ = b.unconditionalConstant`,
   rescaling/normalization invariance, bimonotonicity when `unconditionalConstant ≤ 1`, exact
   evaluation `= 1` on `ℓ^p(ι, 𝕜)` and `C₀(ι, 𝕜)`, and a non-monotone shear witness on `ℓ^2(ℕ, ℝ)`.
3. **Block sequences, shrinking Markushevich bases, and sharpness benchmarks**: `IsBlockSequence`,
   `IsShrinkingMarkushevichBasis`, seminormed dual-to-primal separability, weak-null bounded block
   sequences, tail-span kernel identities for fundamental biorthogonal systems and M-bases,
   compact-operator complete continuity, Markushevich's theorem, and benchmarks on `C₀(ℕ, 𝕜)`,
   `ℓ^p(ℕ, 𝕜)` (`1 < p < ∞`), finite-dimensional spaces, and `ℓ^1(ℕ, 𝕜)`.

## Main declarations

- `ClosedComplemented.completeSpace`, `IsOneComplemented`, `IsOneComplemented.closedComplemented`,
  `isOneComplemented_iff_exists_norm_eq_one`, `IsMonotone`, `IsBimonotone`,
  `isBimonotone_iff_norm_proj_sub_le_one`, `tendsto_id_sub_proj_comp_of_isCompactOperator`
- `unconditionalConstant`, `one_le_unconditionalConstant`,
  `bddAbove_unconditionalConstantSet`, `nnnormProjBound_le_unconditionalConstant`,
  `norm_sum_smul_coord_smul_le_four_mul_nnnormProjBound`,
  `norm_sum_real_smul_coord_smul_le_two_mul_nnnormProjBound`,
  `unconditionalConstant_le_four_mul_nnnormProjBound`, `norm_sum_le_unconditionalConstant_mul`,
  `unconditionalConstant_le_two_mul_nnnormProjBound`, `unconditionalConstant_le_iff`,
  `norm_multiplier_le_unconditionalConstant`, `norm_multiplier_eq_unconditionalConstant`,
  `unconditionalConstant_eq_sSup_norm_multiplier`, `unconditionalConstant_le_iff_norm_multiplier`,
  `norm_proj_le_unconditionalConstant`, `unconditionalConstant_scale`,
  `unconditionalConstant_normalize`, `isBimonotone_toSchauderBasis_of_unconditionalConstant_le_one`,
  `lp.unconditionalConstant_unconditionalBasis`,
  `ZeroAtInftyContinuousMap.unconditionalConstant_unconditionalBasis`
- `IsBlockSequence`, `IsBlockSequence.subseq`, `isBlockSequence_iff_exists_intervals`,
  `IsShrinkingMarkushevichBasis`, `separableSpace_of_separableSpace_strongDual_seminormed`,
  `Submodule.separableSpace_strongDual`, `tendsto_weak_zero_of_isBlockSequence`,
  `tendsto_weak_zero`, `IsBiorthogonal.closure_span_gt_eq_iInter_ker`,
  `IsBiorthogonal.closure_span_ge_eq_iInter_ker`, `tendsto_norm_zero_of_weak_null`,
  `IsMarkushevichBasis.closure_span_gt_eq_iInter_ker`, `tendsto_norm_zero_of_weak_null'`,
  `IsMarkushevichBasis.closure_span_ge_eq_iInter_ker`, `not_isBiorthogonal_of_finiteDimensional`,
  `exists_normalized_isShrinkingMarkushevichBasis`, `not_separableSpace_infty`,
  `not_isShrinkingMarkushevichBasis_of_finiteDimensional`, `not_separableSpace_strongDual_one`,
  `ZeroAtInftyContinuousMap.isShrinkingMarkushevichBasis_unconditionalBasis`,
  `lp.isShrinkingMarkushevichBasis_unconditionalBasis`, `not_isShrinkingMarkushevichBasis_one`

## References

* Sreejith Siju, Bentuo Zheng, *Ball Covering Property on Operators and Calkin Algebra*,
  arXiv:2607.14879 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

/-! ### `1`-complemented subspaces and monotone/bimonotone Schauder bases -/

namespace Submodule

section CompleteComplemented
variable {R M : Type*} [Ring R] [UniformSpace M] [AddCommGroup M] [IsUniformAddGroup M]
  [T1Space M] [CompleteSpace M] [Module R M]

/-- In a complete Hausdorff uniform additive group, every topologically complemented submodule is
complete. -/
theorem ClosedComplemented.completeSpace {p : Submodule R M} (hp : p.ClosedComplemented) :
    CompleteSpace p := hp.isClosed.completeSpace_coe
end CompleteComplemented

section SeminormedOneComplemented
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A submodule `p ≤ E` of a seminormed `𝕜`-space is **`1`-complemented** if there exists a
continuous linear retraction `P : E →L[𝕜] p` satisfying `P x = x` for all `x : p` and `‖P‖ ≤ 1`. -/
def IsOneComplemented (p : Submodule 𝕜 E) : Prop :=
  ∃ P : E →L[𝕜] p, (∀ x : p, P x = x) ∧ ‖P‖ ≤ 1

/-- Definitional unfolding of `Submodule.IsOneComplemented`. -/
theorem isOneComplemented_def (p : Submodule 𝕜 E) :
    p.IsOneComplemented = ∃ P : E →L[𝕜] p, (∀ x : p, P x = x) ∧ ‖P‖ ≤ 1 := by rfl

/-- Characterization of `Submodule.IsOneComplemented` via a norm-`≤ 1` retraction. -/
@[simp, grind =] theorem isOneComplemented_iff {p : Submodule 𝕜 E} :
    p.IsOneComplemented ↔ ∃ P : E →L[𝕜] p, (∀ x : p, P x = x) ∧ ‖P‖ ≤ 1 := by rfl

/-- Every `1`-complemented submodule is topologically complemented (`ClosedComplemented`). -/
theorem IsOneComplemented.closedComplemented {p : Submodule 𝕜 E} (hp : p.IsOneComplemented) :
    p.ClosedComplemented := let ⟨P, hP, _⟩ := hp; ⟨P, hP⟩

/-- The zero submodule `⊥` is `1`-complemented in every seminormed space. -/
theorem isOneComplemented_bot : (⊥ : Submodule 𝕜 E).IsOneComplemented :=
  ⟨0, fun _ ↦ Subsingleton.elim _ _, by simp⟩

/-- The full submodule `⊤` is `1`-complemented in every seminormed space. -/
theorem isOneComplemented_top : (⊤ : Submodule 𝕜 E).IsOneComplemented :=
  ⟨(ContinuousLinearMap.id 𝕜 E).codRestrict ⊤ fun _ ↦ Submodule.mem_top, fun _ ↦ rfl,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp⟩
end SeminormedOneComplemented

section NormedOneComplemented
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In a normed space, every `1`-complemented submodule is norm-closed. -/
theorem IsOneComplemented.isClosed {p : Submodule 𝕜 E} (hp : p.IsOneComplemented) :
    IsClosed (p : Set E) := hp.closedComplemented.isClosed

/-- In a Banach space, every `1`-complemented submodule is complete. -/
theorem IsOneComplemented.completeSpace [CompleteSpace E] {p : Submodule 𝕜 E}
    (hp : p.IsOneComplemented) : CompleteSpace p := hp.closedComplemented.completeSpace

/-- A nontrivial submodule of a normed space is `1`-complemented if and only if it admits a
continuous linear retraction of exact operator norm `1`. -/
theorem isOneComplemented_iff_exists_norm_eq_one {p : Submodule 𝕜 E} [Nontrivial p] :
    p.IsOneComplemented ↔ ∃ P : E →L[𝕜] p, (∀ x : p, P x = x) ∧ ‖P‖ = 1 := by
  refine ⟨fun ⟨P, hP, hle⟩ ↦ ⟨P, hP, le_antisymm hle ?_⟩, fun ⟨P, hP, heq⟩ ↦ ⟨P, hP, heq.le⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : p)
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx)).mp
    (by simpa [hP x] using P.le_opNorm (x : E))

end NormedOneComplemented

end Submodule

namespace SchauderBasis

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A classical Schauder basis `b` of `E` is **monotone** if every initial projection `b.proj n` has
operator norm at most `1`. -/
def IsMonotone (b : SchauderBasis 𝕜 E) : Prop := ∀ n : ℕ, ‖b.proj n‖ ≤ 1

/-- Definitional unfolding of `SchauderBasis.IsMonotone`. -/
theorem isMonotone_def (b : SchauderBasis 𝕜 E) : b.IsMonotone = ∀ n : ℕ, ‖b.proj n‖ ≤ 1 := by rfl

/-- Characterization of `SchauderBasis.IsMonotone` by contractive initial projections. -/
@[simp, grind =] theorem isMonotone_iff {b : SchauderBasis 𝕜 E} :
    b.IsMonotone ↔ ∀ n : ℕ, ‖b.proj n‖ ≤ 1 := by rfl

/-- Every initial projection of a monotone Schauder basis has operator norm at most `1`. -/
theorem IsMonotone.norm_proj_le_one {b : SchauderBasis 𝕜 E} (hb : b.IsMonotone) (n : ℕ) :
    ‖b.proj n‖ ≤ 1 := hb n

/-- For a monotone Schauder basis, the range of each initial projection `b.proj n` is
`1`-complemented in `E`. -/
theorem IsMonotone.isOneComplemented_range_proj {b : SchauderBasis 𝕜 E} (hb : b.IsMonotone)
    (n : ℕ) : (LinearMap.range (b.proj n : E →ₗ[𝕜] E)).IsOneComplemented := by
  let R : Submodule 𝕜 E := LinearMap.range (b.proj n : E →ₗ[𝕜] E)
  refine ⟨(b.proj n).codRestrict R fun x ↦ ⟨x, rfl⟩, ?_,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      ((b.proj n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))⟩
  rintro ⟨_, y, rfl⟩; ext; exact (b.proj_comp n n y).trans (by simp)

/-- A classical Schauder basis `b` of `E` is **bimonotone** if both `b.proj n` and `id - b.proj n`
have operator norm at most `1` for every `n : ℕ`. -/
def IsBimonotone (b : SchauderBasis 𝕜 E) : Prop :=
  ∀ n : ℕ, ‖b.proj n‖ ≤ 1 ∧ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖ ≤ 1

/-- Definitional unfolding of `SchauderBasis.IsBimonotone`. -/
theorem isBimonotone_def (b : SchauderBasis 𝕜 E) :
    b.IsBimonotone = ∀ n : ℕ, ‖b.proj n‖ ≤ 1 ∧ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖ ≤ 1 := by rfl

/-- Characterization of `SchauderBasis.IsBimonotone` by contractive initial and tail projections. -/
@[simp, grind =] theorem isBimonotone_iff {b : SchauderBasis 𝕜 E} :
    b.IsBimonotone ↔ ∀ n : ℕ, ‖b.proj n‖ ≤ 1 ∧ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖ ≤ 1 := by rfl

/-- Every bimonotone Schauder basis is monotone. -/
theorem IsBimonotone.isMonotone {b : SchauderBasis 𝕜 E} (hb : b.IsBimonotone) : b.IsMonotone :=
  fun n ↦ (hb n).1

/-- Every initial projection of a bimonotone Schauder basis has operator norm at most `1`. -/
theorem IsBimonotone.norm_proj_le_one {b : SchauderBasis 𝕜 E} (hb : b.IsBimonotone) (n : ℕ) :
    ‖b.proj n‖ ≤ 1 := (hb n).1

/-- Every tail projection `id - b.proj n` of a bimonotone Schauder basis has operator norm at
most `1`. -/
theorem IsBimonotone.norm_id_sub_proj_le_one {b : SchauderBasis 𝕜 E} (hb : b.IsBimonotone)
    (n : ℕ) : ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖ ≤ 1 := (hb n).2

/-- A Schauder basis `b` is bimonotone if and only if every interval projection
`b.proj n - b.proj m` (`m ≤ n`) has operator norm at most `1`. -/
theorem isBimonotone_iff_norm_proj_sub_le_one {b : SchauderBasis 𝕜 E} :
    b.IsBimonotone ↔ ∀ m n : ℕ, m ≤ n → ‖b.proj n - b.proj m‖ ≤ 1 := by
  constructor
  · intro hb m n hmn
    have hcomp : b.proj n - b.proj m =
        (b.proj n).comp (ContinuousLinearMap.id 𝕜 E - b.proj m) := by
      ext x
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_sub, b.proj_comp, Nat.min_eq_right hmn]
    rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hb.norm_proj_le_one n) (hb.norm_id_sub_proj_le_one m)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  · intro h n
    refine ⟨by simpa using h 0 n (Nat.zero_le n),
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
    refine le_of_tendsto (((b.tendsto_proj x).sub tendsto_const_nhds).norm) ?_
    filter_upwards [eventually_ge_atTop n] with k hnk
    exact ((b.proj k - b.proj n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (h n k hnk) (norm_nonneg x))

/-- In a Banach space `E` with a Schauder basis `b`, precomposing the tail projections
`id - b.proj n` with any compact operator `K : F →L[𝕜] E` from a seminormed space `F` converges to
`0` in operator norm as `n → ∞`. -/
theorem tendsto_id_sub_proj_comp_of_isCompactOperator {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace E] (b : SchauderBasis 𝕜 E)
    {K : F →L[𝕜] E} (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ (ContinuousLinearMap.id 𝕜 E - b.proj n).comp K) atTop (𝓝 0) := by
  let A (n : ℕ) : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E - b.proj n
  let C : ℝ := 1 + b.nnNormProjBound
  have hC_pos : 0 < C := by positivity
  have hA (n : ℕ) : ‖A n‖ ≤ C := (norm_sub_le _ _).trans
    (add_le_add ContinuousLinearMap.norm_id_le (b.norm_proj_le_nnNormProjBound n))
  obtain ⟨s, hs, hKs⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) 1
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / 2 / ‖c‖
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (zero_lt_one.trans hc)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hs.totallyBounded (δ / (2 * C)) (by positivity)
  have hev : ∀ᶠ n in atTop, ∀ w ∈ t, ‖A n w‖ < δ / 2 := ht_fin.eventually_all.mpr fun w _ ↦ by
    have hlim : Tendsto (fun n ↦ ‖A n w‖) atTop (𝓝 0) := by
      simpa [A, sub_self] using ((tendsto_const_nhds (x := w)).sub (b.tendsto_proj w)).norm
    exact hlim.eventually (gt_mem_nhds (half_pos hδ_pos))
  filter_upwards [hev] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_shell zero_lt_one (half_pos hε).le hc
    fun y hcy hy ↦ ?_) (half_lt_self hε)
  obtain ⟨w, hwt, hw_dist⟩ := mem_iUnion₂.mp <| ht_cov <|
    hKs (mem_image_of_mem K (by simpa only [mem_closedBall, dist_zero_right] using hy.le))
  rw [mem_ball, dist_eq_norm] at hw_dist
  have hAKy : ‖A n (K y)‖ ≤ δ := by
    calc ‖A n (K y)‖ = ‖A n (K y - w) + A n w‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ C * (δ / (2 * C)) + δ / 2 := (norm_add_le _ _).trans <| add_le_add
          (((A n).le_opNorm _).trans (mul_le_mul (hA n) hw_dist.le (norm_nonneg _) hC_pos.le))
          (hn w hwt).le
      _ = δ := by field_simp; ring
  exact hAKy.trans ((show δ = (ε / 2) * (1 / ‖c‖) by dsimp only [δ]; ring) ▸
    mul_le_mul_of_nonneg_left hcy (half_pos hε).le)

end SchauderBasis

/-! ### Unconditional constant of an unconditional Schauder basis -/

private noncomputable def indicatorLp {β 𝕜 : Type*} [NontriviallyNormedField 𝕜] (S : Set β)
    [DecidablePred (· ∈ S)] : ℓ^∞(β, 𝕜) :=
  ⟨fun i ↦ if i ∈ S then 1 else 0,
    memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

@[simp] private lemma indicatorLp_apply {β 𝕜 : Type*} [NontriviallyNormedField 𝕜] (S : Set β)
    [DecidablePred (· ∈ S)] (i : β) : indicatorLp (𝕜 := 𝕜) S i = if i ∈ S then 1 else 0 := rfl

private lemma norm_indicatorLp_le_one {β 𝕜 : Type*} [NontriviallyNormedField 𝕜] (S : Set β)
    [DecidablePred (· ∈ S)] : ‖indicatorLp (𝕜 := 𝕜) S‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun i ↦ by rw [indicatorLp_apply]; split_ifs <;> simp

namespace UnconditionalSchauderBasis

section GeneralField

variable {β 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **unconditional constant** of an unconditional Schauder basis `b`: the supremum of
`‖∑ i ∈ s, a i • b i‖` over all finite subsets `s : Finset β` and scalar families `a c : β → 𝕜`
satisfying `‖a i‖ ≤ ‖c i‖` for `i ∈ s` and `‖∑ i ∈ s, c i • b i‖ ≤ 1`. -/
noncomputable def unconditionalConstant (b : UnconditionalSchauderBasis β 𝕜 E) : ℝ :=
  sSup {r : ℝ | ∃ (s : Finset β) (a c : β → 𝕜),
    (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖}

/-- Definitional unfolding of `UnconditionalSchauderBasis.unconditionalConstant`. -/
theorem unconditionalConstant_def (b : UnconditionalSchauderBasis β 𝕜 E) :
    b.unconditionalConstant = sSup {r : ℝ | ∃ (s : Finset β) (a c : β → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖} := by rfl

private lemma unconditionalConstantSet_nonempty (b : UnconditionalSchauderBasis β 𝕜 E) :
    {r : ℝ | ∃ (s : Finset β) (a c : β → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖}.Nonempty :=
  ⟨0, ∅, 0, 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp, by simp⟩

/-- The unconditional constant of any unconditional Schauder basis is nonnegative. -/
theorem unconditionalConstant_nonneg (b : UnconditionalSchauderBasis β 𝕜 E) :
    0 ≤ b.unconditionalConstant :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Diagonal rescaling of an unconditional Schauder basis by nonzero scalars preserves its
unconditional constant. -/
@[simp, grind =] theorem unconditionalConstant_scale (b : UnconditionalSchauderBasis β 𝕜 E)
    {d : β → 𝕜} (hd : ∀ i, d i ≠ 0) :
    unconditionalConstant (b.scale hd) = b.unconditionalConstant := by
  rw [unconditionalConstant_def, unconditionalConstant_def]
  congr 1; ext r; constructor
  · rintro ⟨s, a, c, hac, hnorm, rfl⟩
    refine ⟨s, fun i ↦ a i * d i, fun i ↦ c i * d i, fun i hi ↦ ?_,
      by simpa [GeneralSchauderBasis.scale_apply, mul_smul] using hnorm,
      by simp [GeneralSchauderBasis.scale_apply, mul_smul]⟩
    simpa [norm_mul] using mul_le_mul_of_nonneg_right (hac i hi) (norm_nonneg (d i))
  · rintro ⟨s, a, c, hac, hnorm, rfl⟩
    have hcancel (f : β → 𝕜) :
        ∑ i ∈ s, (f i * (d i)⁻¹) • (b.scale hd) i = ∑ i ∈ s, f i • b i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [GeneralSchauderBasis.scale_apply, ← mul_smul, mul_assoc, inv_mul_cancel₀ (hd i),
          mul_one]
    refine ⟨s, fun i ↦ a i * (d i)⁻¹, fun i ↦ c i * (d i)⁻¹, fun i hi ↦ ?_,
      by rwa [hcancel c], by rw [hcancel a]⟩
    simpa [norm_mul] using mul_le_mul_of_nonneg_right (hac i hi) (norm_nonneg (d i)⁻¹)

private lemma unconditionalConstantSet_le_of_coord_bound (b : UnconditionalSchauderBasis β 𝕜 E)
    {K : ℝ} (hK : 0 ≤ K)
    (hmult : ∀ (s : Finset β) (t : β → 𝕜), (∀ i ∈ s, ‖t i‖ ≤ 1) → ∀ x : E,
      ‖∑ i ∈ s, t i • b.coord i x • b i‖ ≤ K * ‖x‖)
    {r : ℝ} (hr : r ∈ {r : ℝ | ∃ (s : Finset β) (a c : β → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖}) :
    r ≤ K := by
  classical
  rcases hr with ⟨s, a, c, hac, hc_norm, rfl⟩
  let x : E := ∑ i ∈ s, c i • b i
  let t : β → 𝕜 := fun i ↦ if c i = 0 then 0 else a i / c i
  have ht_le : ∀ i ∈ s, ‖t i‖ ≤ 1 := fun i hi ↦ by
    dsimp only [t]; split_ifs with hci
    · simp
    · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hci)).mpr (hac i hi)
  have hsum_eq : ∑ i ∈ s, a i • b i = ∑ i ∈ s, t i • b.coord i x • b i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [b.coord_sum c hi, ← mul_smul]; dsimp only [t]; split_ifs with hci
      · simp [norm_le_zero_iff.mp ((hac i hi).trans (by simp [hci]))]
      · rw [div_mul_cancel₀ _ hci]
  exact hsum_eq ▸ (hmult s t ht_le x).trans (by simpa using mul_le_mul_of_nonneg_left hc_norm hK)

end GeneralField

section RCLike

variable {β 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Canonical unit normalization of an unconditional Schauder basis preserves its unconditional
constant. -/
@[simp, grind =] theorem unconditionalConstant_normalize (b : UnconditionalSchauderBasis β 𝕜 E) :
    unconditionalConstant b.normalize = b.unconditionalConstant := by
  have heq : b.normalize = b.scale (c := fun i ↦ ((‖b i‖ : ℝ) : 𝕜)⁻¹)
      (fun i ↦ inv_ne_zero (RCLike.ofReal_ne_zero.mpr (b.norm_pos i).ne')) := by ext i x <;> simp
  rw [heq, b.unconditionalConstant_scale]

section CompleteSpace

variable [CompleteSpace E]

/-- Finite Abel coordinate-multiplier bound over `ℝ` or `ℂ`: for scalar weights bounded in norm by
`t ≥ 0` on `s : Finset β`,
`‖∑ i ∈ s, m i • b.coord i x • b i‖ ≤ 4 * t * b.nnnormProjBound * ‖x‖`. -/
theorem norm_sum_smul_coord_smul_le_four_mul_nnnormProjBound
    (b : UnconditionalSchauderBasis β 𝕜 E) (s : Finset β) {m : β → 𝕜} {t : ℝ}
    (ht : 0 ≤ t) (hm : ∀ i ∈ s, ‖m i‖ ≤ t) (x : E) :
    ‖∑ i ∈ s, m i • b.coord i x • b i‖ ≤ 4 * t * b.nnNormProjBound * ‖x‖ :=
  b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound s ht hm x

private lemma unconditionalConstantSet_le_four_mul (b : UnconditionalSchauderBasis β 𝕜 E) {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ (s : Finset β) (a c : β → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖}) :
    r ≤ 4 * b.nnNormProjBound :=
  b.unconditionalConstantSet_le_of_coord_bound (by positivity)
    (fun s t ht x ↦ by
      simpa using b.norm_sum_smul_coord_smul_le_four_mul_nnnormProjBound s zero_le_one ht x) hr

/-- In a Banach space over `ℝ` or `ℂ`, the defining set of `b.unconditionalConstant` is bounded
above. -/
theorem bddAbove_unconditionalConstantSet (b : UnconditionalSchauderBasis β 𝕜 E) :
    BddAbove {r : ℝ | ∃ (s : Finset β) (a c : β → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖} :=
  ⟨4 * b.nnNormProjBound, fun _ hr ↦ b.unconditionalConstantSet_le_four_mul hr⟩

/-- In a Banach space over `ℝ` or `ℂ`, `b.unconditionalConstant ≤ 4 * b.nnnormProjBound`. -/
theorem unconditionalConstant_le_four_mul_nnnormProjBound (b : UnconditionalSchauderBasis β 𝕜 E) :
    b.unconditionalConstant ≤ 4 * b.nnNormProjBound :=
  csSup_le b.unconditionalConstantSet_nonempty fun _ hr ↦ b.unconditionalConstantSet_le_four_mul hr

/-- Sharp finite-sum domination inequality: whenever `‖a i‖ ≤ ‖c i‖` on `s : Finset β`,
`‖∑ i ∈ s, a i • b i‖ ≤ b.unconditionalConstant * ‖∑ i ∈ s, c i • b i‖`. -/
theorem norm_sum_le_unconditionalConstant_mul (b : UnconditionalSchauderBasis β 𝕜 E)
    (s : Finset β) {a c : β → 𝕜} (h : ∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) :
    ‖∑ i ∈ s, a i • b i‖ ≤ b.unconditionalConstant * ‖∑ i ∈ s, c i • b i‖ := by
  set x : E := ∑ i ∈ s, c i • b i
  by_cases hx : x = 0
  · have ha0 : ∑ i ∈ s, a i • b i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hci : c i = 0 := by
        rw [← b.coord_sum c hi, show ∑ j ∈ s, c j • b j = x from rfl, hx, map_zero]
      simp [norm_le_zero_iff.mp ((h i hi).trans (by simp [hci]))]
    simp [hx, ha0]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let r : 𝕜 := ((‖x‖ : ℝ) : 𝕜)⁻¹
    have hr_norm : ‖r‖ = ‖x‖⁻¹ := by
      dsimp only [r]; rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos]
    have hmem : ‖x‖⁻¹ * ‖∑ i ∈ s, a i • b i‖ ≤ b.unconditionalConstant := by
      refine le_csSup b.bddAbove_unconditionalConstantSet
        ⟨s, fun i ↦ r * a i, fun i ↦ r * c i,
          fun i hi ↦ by simpa [norm_mul] using mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg r),
          ?_, ?_⟩
      · simp only [mul_smul, ← Finset.smul_sum, x, norm_smul, hr_norm,
          inv_mul_cancel₀ hx_pos.ne', le_rfl]
      · simp only [mul_smul, ← Finset.smul_sum, norm_smul, hr_norm]
    exact mul_comm b.unconditionalConstant ‖x‖ ▸ (inv_mul_le_iff₀ hx_pos).mp hmem

/-- Universal property of `b.unconditionalConstant`: it is bounded above by `C` if and only if
`0 ≤ C` and every dominated finite linear combination satisfies `‖∑ a_i b_i‖ ≤ C * ‖∑ c_i b_i‖`. -/
theorem unconditionalConstant_le_iff (b : UnconditionalSchauderBasis β 𝕜 E) {C : ℝ} :
    b.unconditionalConstant ≤ C ↔
      0 ≤ C ∧ ∀ (s : Finset β) (a c : β → 𝕜),
        (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) → ‖∑ i ∈ s, a i • b i‖ ≤ C * ‖∑ i ∈ s, c i • b i‖ := by
  refine ⟨fun hC ↦ ⟨b.unconditionalConstant_nonneg.trans hC, fun s a c hac ↦
    (b.norm_sum_le_unconditionalConstant_mul s hac).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩, fun ⟨hC0, hdom⟩ ↦ ?_⟩
  refine csSup_le b.unconditionalConstantSet_nonempty ?_
  rintro _ ⟨s, a, c, hac, hc1, rfl⟩
  exact (hdom s a c hac).trans (by simpa using mul_le_mul_of_nonneg_left hc1 hC0)

/-- Every bounded coordinate multiplier `b.unconditional_toProjectionFamily.multiplier m`
(`m : ℓ^∞(β, 𝕜)`) has operator norm at most `b.unconditionalConstant * ‖m‖`. -/
theorem norm_multiplier_le_unconditionalConstant (b : UnconditionalSchauderBasis β 𝕜 E)
    (m : ℓ^∞(β, 𝕜)) :
    ‖b.unconditional_toProjectionFamily.multiplier m‖ ≤ b.unconditionalConstant * ‖m‖ := by
  refine (b.unconditional_toProjectionFamily.multiplier m).opNorm_le_bound
    (mul_nonneg b.unconditionalConstant_nonneg (norm_nonneg m)) fun x ↦ ?_
  refine le_of_tendsto_of_tendsto (b.unconditional_toProjectionFamily.hasSum_multiplier m x).norm
    ((b.tendsto_proj x).norm.const_mul (b.unconditionalConstant * ‖m‖))
    (Eventually.of_forall fun s ↦ ?_)
  have hac : ∀ i ∈ s, ‖m i * b.coord i x‖ ≤ ‖((‖m‖ : ℝ) : 𝕜) * b.coord i x‖ := fun i _ ↦ by
    simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg m)]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero m i) (norm_nonneg _)
  have hsum_c : ∑ i ∈ s, (((‖m‖ : ℝ) : 𝕜) * b.coord i x) • b i = ((‖m‖ : ℝ) : 𝕜) • b.proj s x := by
    rw [GeneralSchauderBasis.proj_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
  calc ‖∑ i ∈ s, m i • b.toProjectionFamily.component i x‖
      = ‖∑ i ∈ s, (m i * b.coord i x) • b i‖ := by
        simp only [GeneralSchauderBasis.toProjectionFamily_component_apply, mul_smul]
    _ ≤ b.unconditionalConstant * ‖∑ i ∈ s, (((‖m‖ : ℝ) : 𝕜) * b.coord i x) • b i‖ :=
        b.norm_sum_le_unconditionalConstant_mul s hac
    _ = (b.unconditionalConstant * ‖m‖) * ‖b.proj s x‖ := by
        rw [hsum_c, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg m), mul_assoc]

private lemma exists_multiplier_norm_le_one (b : UnconditionalSchauderBasis β 𝕜 E)
    (s : Finset β) {a c : β → 𝕜} (hac : ∀ i ∈ s, ‖a i‖ ≤ ‖c i‖)
    (hc1 : ‖∑ i ∈ s, c i • b i‖ ≤ 1) :
    ∃ m : ℓ^∞(β, 𝕜), ‖m‖ ≤ 1 ∧
      ‖∑ i ∈ s, a i • b i‖ ≤ ‖b.unconditional_toProjectionFamily.multiplier m‖ := by
  classical
  let f : β → 𝕜 := fun i ↦ if i ∈ s then (if c i = 0 then 0 else a i / c i) else 0
  have hf_le (i : β) : ‖f i‖ ≤ 1 := by
    dsimp only [f]; split_ifs with his hci
    · simp
    · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hci)).mpr (hac i his)
    · simp
  let m : ℓ^∞(β, 𝕜) := ⟨f, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; exact hf_le i⟩⟩
  have hsum : b.unconditional_toProjectionFamily.multiplier m (∑ i ∈ s, c i • b i) =
      ∑ i ∈ s, a i • b i := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, b.multiplier_apply_basis, smul_smul]; congr 1
    change c i * f i = a i; dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    split_ifs with hci
    · simp [hci, norm_le_zero_iff.mp ((hac i hi).trans (by simp [hci]))]
    · exact mul_div_cancel₀ (a i) hci
  refine ⟨m, lp.norm_le_of_forall_le zero_le_one hf_le,
    hsum ▸ ((b.unconditional_toProjectionFamily.multiplier m).le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_left hc1 (norm_nonneg _))⟩

/-- In a Banach space over `ℝ` or `ℂ`, the operator norm of the `ℓ^∞`-coordinate multiplier map
`b.unconditional_toProjectionFamily.multiplier : ℓ^∞(β, 𝕜) →L[𝕜] E →L[𝕜] E` equals
`b.unconditionalConstant`. -/
@[simp, grind =] theorem norm_multiplier_eq_unconditionalConstant
    (b : UnconditionalSchauderBasis β 𝕜 E) :
    ‖b.unconditional_toProjectionFamily.multiplier‖ = b.unconditionalConstant := by
  refine le_antisymm
    (b.unconditional_toProjectionFamily.multiplier.opNorm_le_bound b.unconditionalConstant_nonneg
      b.norm_multiplier_le_unconditionalConstant)
    (csSup_le b.unconditionalConstantSet_nonempty ?_)
  rintro _ ⟨s, a, c, hac, hc1, rfl⟩
  obtain ⟨m, hm1, hm_le⟩ := b.exists_multiplier_norm_le_one s hac hc1
  exact hm_le.trans ((b.unconditional_toProjectionFamily.multiplier.le_opNorm m).trans
    (by simpa using mul_le_mul_of_nonneg_left hm1 (norm_nonneg _)))

/-- Unit-ball `ℓ^∞`-multiplier characterization of `b.unconditionalConstant`: it equals
`sSup {‖b.unconditional_toProjectionFamily.multiplier m‖ | ‖m‖ ≤ 1}`. -/
theorem unconditionalConstant_eq_sSup_norm_multiplier (b : UnconditionalSchauderBasis β 𝕜 E) :
    b.unconditionalConstant = sSup {r : ℝ | ∃ m : ℓ^∞(β, 𝕜), ‖m‖ ≤ 1 ∧
      r = ‖b.unconditional_toProjectionFamily.multiplier m‖} := by
  have hub : ∀ r ∈ {r : ℝ | ∃ m : ℓ^∞(β, 𝕜), ‖m‖ ≤ 1 ∧
      r = ‖b.unconditional_toProjectionFamily.multiplier m‖}, r ≤ b.unconditionalConstant := by
    rintro _ ⟨m, hm1, rfl⟩
    exact (b.norm_multiplier_le_unconditionalConstant m).trans
      (by simpa using mul_le_mul_of_nonneg_left hm1 b.unconditionalConstant_nonneg)
  refine le_antisymm (csSup_le b.unconditionalConstantSet_nonempty ?_)
    (csSup_le ⟨0, 0, by simp, by simp⟩ hub)
  rintro _ ⟨s, a, c, hac, hc1, rfl⟩
  obtain ⟨m, hm1, hm_le⟩ := b.exists_multiplier_norm_le_one s hac hc1
  exact hm_le.trans (le_csSup ⟨b.unconditionalConstant, hub⟩ ⟨m, hm1, rfl⟩)

/-- Multiplier-norm universal property of `b.unconditionalConstant`: it is bounded above by `C`
if and only if `0 ≤ C` and `‖b.unconditional_toProjectionFamily.multiplier m‖ ≤ C * ‖m‖` for every
`m : ℓ^∞(β, 𝕜)`. -/
theorem unconditionalConstant_le_iff_norm_multiplier (b : UnconditionalSchauderBasis β 𝕜 E)
    {C : ℝ} : b.unconditionalConstant ≤ C ↔
      0 ≤ C ∧ ∀ m : ℓ^∞(β, 𝕜), ‖b.unconditional_toProjectionFamily.multiplier m‖ ≤ C * ‖m‖ := by
  rw [← b.norm_multiplier_eq_unconditionalConstant]
  exact ⟨fun hC ↦ ⟨(norm_nonneg b.unconditional_toProjectionFamily.multiplier).trans hC, fun m ↦
      (b.unconditional_toProjectionFamily.multiplier.le_opNorm m).trans
        (mul_le_mul_of_nonneg_right hC (norm_nonneg m))⟩,
    fun ⟨hC0, hm⟩ ↦ b.unconditional_toProjectionFamily.multiplier.opNorm_le_bound hC0 hm⟩

private lemma norm_multiplier_indicatorLp_le (b : UnconditionalSchauderBasis β 𝕜 E) (S : Set β)
    [DecidablePred (· ∈ S)] :
    ‖b.unconditional_toProjectionFamily.multiplier (indicatorLp (𝕜 := 𝕜) S)‖ ≤
      b.unconditionalConstant := by
  refine (b.norm_multiplier_le_unconditionalConstant _).trans ?_
  simpa using mul_le_mul_of_nonneg_left (norm_indicatorLp_le_one S) b.unconditionalConstant_nonneg

/-- Every finite coordinate projection `b.proj A` (`A : Finset β`) has operator norm at most
`b.unconditionalConstant`. -/
theorem norm_proj_le_unconditionalConstant (b : UnconditionalSchauderBasis β 𝕜 E) (A : Finset β) :
    ‖b.proj A‖ ≤ b.unconditionalConstant := by
  classical
  have hproj : b.unconditional_toProjectionFamily.multiplier (indicatorLp (𝕜 := 𝕜) (A : Set β)) =
      b.proj A :=
    b.multiplier_eq_iff.mpr fun i ↦ by
      rw [GeneralSchauderBasis.proj_apply_basis_mem, indicatorLp_apply]; simp
  exact hproj ▸ b.norm_multiplier_indicatorLp_le (A : Set β)

/-- In a Banach space over `ℝ` or `ℂ`, the unconditional projection constant `b.nnnormProjBound`
is bounded above by `b.unconditionalConstant`. -/
theorem nnnormProjBound_le_unconditionalConstant (b : UnconditionalSchauderBasis β 𝕜 E) :
    (b.nnNormProjBound : ℝ) ≤ b.unconditionalConstant :=
  b.coe_nnNormProjBound_le b.norm_proj_le_unconditionalConstant

/-- In a Banach space over `ℝ` or `ℂ` with a nonempty index type `β`,
`1 ≤ b.unconditionalConstant`. -/
theorem one_le_unconditionalConstant [Nonempty β] (b : UnconditionalSchauderBasis β 𝕜 E) :
    1 ≤ b.unconditionalConstant :=
  (NNReal.coe_le_coe.mpr
    (PaperLib.Analysis.Normed.MonotoneBasisSuppression.one_le_nnnormProjBound b)).trans
    b.nnnormProjBound_le_unconditionalConstant

/-- Every complementary finite projection `id - b.proj A` (`A : Finset β`) has operator norm at
most `b.unconditionalConstant`. -/
theorem norm_id_sub_proj_le_unconditionalConstant (b : UnconditionalSchauderBasis β 𝕜 E)
    (A : Finset β) : ‖ContinuousLinearMap.id 𝕜 E - b.proj A‖ ≤ b.unconditionalConstant := by
  classical
  have hcompl :
      b.unconditional_toProjectionFamily.multiplier (indicatorLp (𝕜 := 𝕜) (A : Set β)ᶜ) =
      ContinuousLinearMap.id 𝕜 E - b.proj A :=
    b.multiplier_eq_iff.mpr fun i ↦ by
      rw [sub_apply, ContinuousLinearMap.id_apply, GeneralSchauderBasis.proj_apply_basis_mem,
        indicatorLp_apply]
      by_cases hi : i ∈ A <;> simp [hi]
  exact hcompl ▸ b.norm_multiplier_indicatorLp_le (A : Set β)ᶜ

end CompleteSpace

end RCLike

section RealCompleteSpace
variable {β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Sharp real finite Abel coordinate-multiplier bound: for real weights bounded in norm by
`t ≥ 0` on `s : Finset β`,
`‖∑ i ∈ s, m i • b.coord i x • b i‖ ≤ 2 * t * b.nnnormProjBound * ‖x‖`. -/
theorem norm_sum_real_smul_coord_smul_le_two_mul_nnnormProjBound
    (b : UnconditionalSchauderBasis β ℝ E) (s : Finset β) {m : β → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hm : ∀ i ∈ s, ‖m i‖ ≤ t) (x : E) :
    ‖∑ i ∈ s, m i • b.coord i x • b i‖ ≤ 2 * t * b.nnNormProjBound * ‖x‖ :=
  b.norm_sum_ofReal_smul_coord_smul_le b.norm_proj_le_nnNormProjBound s ht
    (fun i hi ↦ by simpa only [Real.norm_eq_abs] using hm i hi) x

/-- In a real Banach space, `b.unconditionalConstant ≤ 2 * b.nnnormProjBound`. -/
theorem unconditionalConstant_le_two_mul_nnnormProjBound (b : UnconditionalSchauderBasis β ℝ E) :
    b.unconditionalConstant ≤ 2 * b.nnNormProjBound :=
  csSup_le b.unconditionalConstantSet_nonempty fun _ hr ↦
    b.unconditionalConstantSet_le_of_coord_bound (by positivity)
      (fun s t ht x ↦ by
        simpa using b.norm_sum_real_smul_coord_smul_le_two_mul_nnnormProjBound s zero_le_one ht x)
      hr
end RealCompleteSpace

section NatBimonotone
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- If an `ℕ`-indexed unconditional Schauder basis `b` of a Banach space over `ℝ` or `ℂ` has
`b.unconditionalConstant ≤ 1`, then `b.toSchauderBasis` is bimonotone. -/
theorem isBimonotone_toSchauderBasis_of_unconditionalConstant_le_one
    (b : UnconditionalSchauderBasis ℕ 𝕜 E) (h : b.unconditionalConstant ≤ 1) :
    b.toSchauderBasis.IsBimonotone := fun n ↦ by
  rw [b.toSchauderBasis_proj n]
  exact ⟨(b.norm_proj_le_unconditionalConstant (Finset.range n)).trans h,
    (b.norm_id_sub_proj_le_unconditionalConstant (Finset.range n)).trans h⟩
end NatBimonotone

end UnconditionalSchauderBasis

/-! ### Exact unconditional constants on `ℓ^p` and `C₀` and non-monotone witness on `ℓ²` -/

namespace lp
variable {ι 𝕜 : Type*} [DecidableEq ι] [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On any nonempty index type `ι`, the canonical coordinate unconditional basis of `ℓ^p(ι, 𝕜)`
(`1 ≤ p < ∞`) has unconditional constant equal to `1`. -/
@[simp, grind =] theorem unconditionalConstant_unconditionalBasis [Nonempty ι] (hp : p ≠ ∞) :
    (lp.unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp).unconditionalConstant = 1 := by
  let b := lp.unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hub : ∀ r ∈ {r : ℝ | ∃ (s : Finset ι) (a c : ι → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖}, r ≤ 1 := by
    rintro _ ⟨s, a, c, hac, hc1, rfl⟩; refine (lp.norm_mono hp0 fun j ↦ ?_).trans hc1
    have hval (d : ι → 𝕜) : (∑ i ∈ s, d i • b i) j = if j ∈ s then d j else 0 := by
      rw [← lp.evalCLM_apply (𝕜 := 𝕜) j, map_sum]; simp [b, lp.single_apply, Pi.single_apply]
    rw [hval a, hval c]; split_ifs with hj
    · exact hac j hj
    · simp
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hb1 : ‖b i₀‖ = 1 :=
    GeneralSchauderBasis.isNormalized_iff.mp (lp.isNormalized_unconditionalBasis hp) i₀
  have h1 : (1 : ℝ) ∈ {r : ℝ | ∃ (s : Finset ι) (a c : ι → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖} :=
    ⟨{i₀}, 1, 1, fun _ _ ↦ le_rfl, by simp [hb1], by simp [hb1]⟩
  exact le_antisymm (csSup_le ⟨1, h1⟩ hub) (le_csSup ⟨1, hub⟩ h1)

/-- For `1 ≤ p < ∞`, the classical coordinate Schauder basis of `ℓ^p(ℕ, 𝕜)` is bimonotone. -/
theorem isBimonotone_toSchauderBasis_unconditionalBasis (hp : p ≠ ∞) :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.IsBimonotone := fun n ↦ by
  refine ⟨by simpa [UnconditionalSchauderBasis.toSchauderBasis_proj] using
      lp.norm_unconditionalBasis_proj_le hp (Finset.range n),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  rw [one_mul]; refine lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun i ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    UnconditionalSchauderBasis.toSchauderBasis_proj, lp.unconditionalBasis_proj_apply]
  split_ifs <;> simp
end lp

namespace ZeroAtInftyContinuousMap
variable {ι 𝕜 : Type*} [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [NontriviallyNormedField 𝕜]

/-- On any nonempty discrete index type `ι`, the canonical coordinate unconditional basis of
`C₀(ι, 𝕜)` has unconditional constant equal to `1`. -/
@[simp, grind =] theorem unconditionalConstant_unconditionalBasis [Nonempty ι] :
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ι) (𝕜 := 𝕜)).unconditionalConstant = 1 := by
  let b := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ι) (𝕜 := 𝕜)
  have hub : ∀ r ∈ {r : ℝ | ∃ (s : Finset ι) (a c : ι → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖}, r ≤ 1 := by
    rintro _ ⟨s, a, c, hac, hc1, rfl⟩
    refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun j ↦ ?_
    have hval (d : ι → 𝕜) : (∑ i ∈ s, d i • b i) j = if j ∈ s then d j else 0 := by
      rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) j, map_sum]; simp [b, Pi.single_apply]
    rw [hval a]; split_ifs with hj
    · exact (hac j hj).trans ((by simp [hval c, hj] : ‖c j‖ = _).trans_le
        ((ZeroAtInftyContinuousMap.norm_coe_le_norm _ j).trans hc1))
    · simp
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hb1 : ‖b i₀‖ = 1 := GeneralSchauderBasis.isNormalized_iff.mp
    ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis i₀
  have h1 : (1 : ℝ) ∈ {r : ℝ | ∃ (s : Finset ι) (a c : ι → 𝕜),
      (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) ∧ ‖∑ i ∈ s, c i • b i‖ ≤ 1 ∧ r = ‖∑ i ∈ s, a i • b i‖} :=
    ⟨{i₀}, 1, 1, fun _ _ ↦ le_rfl, by simp [hb1], by simp [hb1]⟩
  exact le_antisymm (csSup_le ⟨1, h1⟩ hub) (le_csSup ⟨1, hub⟩ h1)

/-- The classical coordinate Schauder basis of `C₀(ℕ, 𝕜)` is bimonotone. -/
theorem isBimonotone_toSchauderBasis_unconditionalBasis :
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.IsBimonotone :=
  fun n ↦ by
    refine ⟨by simpa [UnconditionalSchauderBasis.toSchauderBasis_proj] using
        ZeroAtInftyContinuousMap.norm_unconditionalBasis_proj_le (Finset.range n),
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
    rw [one_mul]; refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).mpr fun i ↦ ?_
    simp only [_root_.sub_apply, ContinuousLinearMap.id_apply,
      UnconditionalSchauderBasis.toSchauderBasis_proj,
      ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply]
    split_ifs
    · simp
    · simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm x i
end ZeroAtInftyContinuousMap

namespace UnconditionalSchauderBasis

/-- **Negative non-tautology witness on `ℓ²(ℕ, ℝ)`**: shearing the first two coordinates produces an
unconditional Schauder basis `b` of `ℓ²(ℕ, ℝ)` with `1 < b.unconditionalConstant`,
`¬ b.toSchauderBasis.IsMonotone`, and `¬ b.toSchauderBasis.IsBimonotone`. -/
theorem exists_not_isMonotone_lp_two :
    ∃ b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ),
      1 < b.unconditionalConstant ∧ ¬ b.toSchauderBasis.IsMonotone ∧
        ¬ b.toSchauderBasis.IsBimonotone := by
  let e := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top
  let N : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 1).smulRight (lp.single 2 0 1)
  have hNN (x : ℓ^2(ℕ, ℝ)) : N (N x) = 0 := by simp [N, lp.single_apply]
  let U : ℓ^2(ℕ, ℝ) ≃L[ℝ] ℓ^2(ℕ, ℝ) := ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ _ + N) (ContinuousLinearMap.id ℝ _ - N)
    (by ext x; simp [hNN x]) (by ext x; simp [hNN x])
  let b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ) := e.map U
  have hnot_mono : ¬ b.toSchauderBasis.IsMonotone := fun hmono ↦ by
    let v : ℓ^2(ℕ, ℝ) := (2 : ℝ) • b 0 - b 1
    have hp0 : b.toSchauderBasis.proj 1 (b 0) = b 0 := by
      simpa using b.toSchauderBasis.proj_apply_basis_mem 1 0
    have hp1 : b.toSchauderBasis.proj 1 (b 1) = 0 := by
      simpa using b.toSchauderBasis.proj_apply_basis_mem 1 1
    have hb0 : b 0 = lp.single 2 0 1 := by
      ext i; simp [b, GeneralSchauderBasis.map_apply, U, N, e, lp.single_apply]
    have hb1 : b 1 = lp.single 2 0 1 + lp.single 2 1 1 := by
      ext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
        simp [b, GeneralSchauderBasis.map_apply, U, N, e, lp.single_apply, h0, h1]
    have hv_sum : v = ∑ i ∈ ({0, 1} : Finset ℕ),
        lp.single 2 i (if i = 0 then (1 : ℝ) else -1) := by
      ext i
      have hv_eq : v = lp.single 2 0 1 - lp.single 2 1 1 := by
        rw [show v = (2 : ℝ) • b 0 - b 1 from rfl, hb0, hb1, two_smul]; abel
      simp [hv_eq, Finset.sum_pair zero_ne_one, lp.single_apply, sub_eq_add_neg]
    have hnorm_proj : ‖b.toSchauderBasis.proj 1 v‖ = 2 := by
      have hpv : b.toSchauderBasis.proj 1 v = (2 : ℝ) • b 0 := by
        dsimp only [v]; rw [map_sub, map_smul, hp0, hp1, sub_zero]
      rw [hpv, hb0, norm_smul, Real.norm_ofNat, lp.norm_single (by norm_num), norm_one, mul_one]
    have hnorm_v_sq : ‖v‖ ^ 2 = 2 := by
      rw [hv_sum, lp.norm_sum_single_sq]; norm_num [Finset.sum_pair zero_ne_one]
    have hle : ‖b.toSchauderBasis.proj 1 v‖ ≤ 1 * ‖v‖ :=
      ((b.toSchauderBasis.proj 1).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hmono 1) (norm_nonneg v))
    nlinarith [norm_nonneg v]
  have hgt_one : 1 < b.unconditionalConstant := by
    by_contra hle
    exact hnot_mono
      (b.isBimonotone_toSchauderBasis_of_unconditionalConstant_le_one (not_lt.mp hle)).isMonotone
  exact ⟨b, hgt_one, hnot_mono, fun hbi ↦ hnot_mono hbi.isMonotone⟩

end UnconditionalSchauderBasis

/-! ### Block sequences, shrinking Markushevich bases, and Markushevich's theorem -/

namespace NormedSpace

section BlockSequence

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- A sequence `x : ℕ → E` is a **block sequence** with respect to `f : ℕ → E` over `𝕜` if there
exists a strictly increasing sequence `q : ℕ → ℕ` with `q 0 = 0` such that each `x j` lies in the
`𝕜`-linear span of `{f i | q j ≤ i ∧ i < q (j + 1)}`. -/
def IsBlockSequence (f : ℕ → E) (x : ℕ → E) : Prop :=
  ∃ q : ℕ → ℕ, q 0 = 0 ∧ StrictMono q ∧
    ∀ j, x j ∈ Submodule.span 𝕜 (f '' {i | q j ≤ i ∧ i < q (j + 1)})

/-- Definitional unfolding of `NormedSpace.IsBlockSequence`. -/
theorem isBlockSequence_def (f : ℕ → E) (x : ℕ → E) :
    IsBlockSequence (𝕜 := 𝕜) f x = (∃ q : ℕ → ℕ, q 0 = 0 ∧ StrictMono q ∧
      ∀ j, x j ∈ Submodule.span 𝕜 (f '' {i | q j ≤ i ∧ i < q (j + 1)})) := by rfl

/-- Characterization of `NormedSpace.IsBlockSequence` via half-open blocks `[q j, q (j + 1))`. -/
@[simp, grind =] theorem isBlockSequence_iff {f x : ℕ → E} :
    IsBlockSequence (𝕜 := 𝕜) f x ↔ ∃ q : ℕ → ℕ, q 0 = 0 ∧ StrictMono q ∧
      ∀ j, x j ∈ Submodule.span 𝕜 (f '' {i | q j ≤ i ∧ i < q (j + 1)}) := by rfl

/-- Every sequence `f : ℕ → E` is a block sequence of itself (with `q j = j`). -/
theorem isBlockSequence_self (f : ℕ → E) : IsBlockSequence (𝕜 := 𝕜) f f :=
  ⟨id, rfl, strictMono_id, fun j ↦ Submodule.subset_span ⟨j, ⟨le_rfl, Nat.lt_succ_self j⟩, rfl⟩⟩

/-- Passing to any strictly increasing subsequence `x ∘ σ` preserves `IsBlockSequence`. -/
theorem IsBlockSequence.subseq {f x : ℕ → E} (hx : IsBlockSequence (𝕜 := 𝕜) f x) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : IsBlockSequence (𝕜 := 𝕜) f (x ∘ σ) := by
  obtain ⟨q, hq0, hq_mono, hqx⟩ := hx
  let q' : ℕ → ℕ := fun j ↦ match j with | 0 => 0 | k + 1 => q (σ k + 1)
  have hq'_mono : StrictMono q' := strictMono_nat_of_lt_succ fun j ↦ by
    cases j with
    | zero => change 0 < q (σ 0 + 1); rw [← hq0]; exact hq_mono (Nat.succ_pos _)
    | succ k => exact hq_mono (Nat.add_lt_add_right (hσ (Nat.lt_succ_self k)) 1)
  have hq'_le (j : ℕ) : q' j ≤ q (σ j) := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ k => exact hq_mono.monotone (Nat.succ_le_of_lt (hσ (Nat.lt_succ_self k)))
  refine ⟨q', rfl, hq'_mono, fun j ↦ Submodule.span_mono (Set.image_mono ?_) (hqx (σ j))⟩
  rintro i ⟨hlow, hhigh⟩; exact ⟨(hq'_le j).trans hlow, hhigh⟩

/-- Disjoint closed-interval characterization of `IsBlockSequence`: `x` is a block sequence of `f`
if and only if there exist endpoints `m M : ℕ → ℕ` with `m j ≤ M j < m (j + 1)` and
`x j ∈ span {f i | m j ≤ i ≤ M j}` for every `j`. -/
theorem isBlockSequence_iff_exists_intervals {f x : ℕ → E} :
    IsBlockSequence (𝕜 := 𝕜) f x ↔
      ∃ m M : ℕ → ℕ, (∀ j, m j ≤ M j ∧ M j < m (j + 1)) ∧
        ∀ j, x j ∈ Submodule.span 𝕜 (f '' {i | m j ≤ i ∧ i ≤ M j}) := by
  constructor
  · rintro ⟨q, _, hq_mono, hqx⟩
    refine ⟨q, fun j ↦ q (j + 1) - 1, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hlt : q j < q (j + 1) := hq_mono (Nat.lt_succ_self j); dsimp only; omega
    · have hlt : q j < q (j + 1) := hq_mono (Nat.lt_succ_self j)
      have hset : {i | q j ≤ i ∧ i < q (j + 1)} = {i | q j ≤ i ∧ i ≤ q (j + 1) - 1} := by
        ext i; simp only [Set.mem_ofPred_eq]; omega
      rw [← hset]; exact hqx j
  · rintro ⟨m, M, hmM, hxmM⟩
    let q : ℕ → ℕ := fun j ↦ match j with | 0 => 0 | k + 1 => M k + 1
    have hq_mono : StrictMono q := strictMono_nat_of_lt_succ fun j ↦ by
      cases j with
      | zero => exact Nat.succ_pos (M 0)
      | succ k => exact Nat.succ_lt_succ ((hmM k).2.trans_le (hmM (k + 1)).1)
    have hq_le_m (j : ℕ) : q j ≤ m j := by
      cases j with | zero => exact Nat.zero_le _ | succ k => exact Nat.succ_le_of_lt (hmM k).2
    refine ⟨q, rfl, hq_mono, fun j ↦ Submodule.span_mono (Set.image_mono ?_) (hxmM j)⟩
    rintro i ⟨hlow, hhigh⟩; exact ⟨(hq_le_m j).trans hlow, Nat.lt_succ_of_le hhigh⟩

end BlockSequence

section ShrinkingMarkushevichSeminormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A countable Markushevich basis `(x, f)` of `E` is **shrinking** if the linear span of the dual
functionals `Set.range f` is norm-dense in `StrongDual 𝕜 E`. -/
def IsShrinkingMarkushevichBasis (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E) : Prop :=
  IsMarkushevichBasis x f ∧ Dense (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E))

/-- Definitional unfolding of `NormedSpace.IsShrinkingMarkushevichBasis`. -/
theorem isShrinkingMarkushevichBasis_def (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E) :
    IsShrinkingMarkushevichBasis x f = (IsMarkushevichBasis x f ∧
      Dense (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E))) := by rfl

/-- Characterization of `NormedSpace.IsShrinkingMarkushevichBasis`. -/
@[simp, grind =] theorem isShrinkingMarkushevichBasis_iff {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E} :
    IsShrinkingMarkushevichBasis x f ↔ IsMarkushevichBasis x f ∧
      Dense (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E)) := by rfl

/-- Underlying Markushevich basis of a shrinking Markushevich basis. -/
theorem IsShrinkingMarkushevichBasis.isMarkushevichBasis {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (h : IsShrinkingMarkushevichBasis x f) : IsMarkushevichBasis x f := h.1

/-- Norm-density of `span (range f)` in `StrongDual 𝕜 E` for a shrinking Markushevich basis. -/
theorem IsShrinkingMarkushevichBasis.dense_span_dual {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (h : IsShrinkingMarkushevichBasis x f) :
    Dense (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E)) := h.2

/-- Every bounded block sequence with respect to a shrinking Markushevich basis is weakly null. -/
theorem IsShrinkingMarkushevichBasis.tendsto_weak_zero_of_isBlockSequence
    {x y : ℕ → E} {f : ℕ → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichBasis x f)
    (hy : IsBlockSequence (𝕜 := 𝕜) x y) (hbdd : ∃ C, ∀ j, ‖y j‖ ≤ C)
    (φ : StrongDual 𝕜 E) : Tendsto (fun j ↦ φ (y j)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd; obtain ⟨q, _, hq_mono, hqy⟩ := hy
  let B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ψ, hψ_mem, hψ_dist⟩ :=
    Metric.mem_closure_iff.mp (h.dense_span_dual φ) (ε / (2 * B)) (by positivity)
  rw [dist_eq_norm] at hψ_dist
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hψ_mem
  refine ⟨c.support.sup id + 1, fun j hj ↦ ?_⟩
  have hKJ : c.support.sup id + 1 ≤ q j := (hq_mono.id_le _).trans (hq_mono.monotone hj)
  have hψ_zero : (c.sum fun k ck ↦ ck • f k) (y j) = 0 := by
    rw [Finsupp.sum, sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < q j :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) hKJ
    have hker : Submodule.span 𝕜 (x '' {i | q j ≤ i ∧ i < q (j + 1)}) ≤
        LinearMap.ker (f k : E →ₗ[𝕜] 𝕜) := by
      rw [Submodule.span_le]; rintro _ ⟨i, ⟨hqji, _⟩, rfl⟩
      exact h.isMarkushevichBasis.isBiorthogonal.apply_ne (Nat.ne_of_lt (lt_of_lt_of_le hk_lt hqji))
    simp [show f k (y j) = 0 from hker (hqy j)]
  rw [dist_zero_right, show φ (y j) = (φ - c.sum fun k ck ↦ ck • f k) (y j) by
    rw [sub_apply, hψ_zero, sub_zero]]
  have hy_le : ‖y j‖ ≤ B := (hC j).trans (le_max_left C 1)
  calc ‖(φ - c.sum fun k ck ↦ ck • f k) (y j)‖
      ≤ (ε / (2 * B)) * B := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hψ_dist.le hy_le (norm_nonneg _) (by positivity))
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- If the primal vectors of a shrinking Markushevich basis `(x, f)` are bounded in norm, then
`x` itself is weakly null. -/
theorem IsShrinkingMarkushevichBasis.tendsto_weak_zero {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (h : IsShrinkingMarkushevichBasis x f) (hbdd : ∃ C, ∀ i, ‖x i‖ ≤ C)
    (φ : StrongDual 𝕜 E) : Tendsto (fun i ↦ φ (x i)) atTop (𝓝 0) :=
  h.tendsto_weak_zero_of_isBlockSequence (isBlockSequence_self x) hbdd φ

private lemma IsBiorthogonal.closure_span_compl_eq_iInter_ker {ι : Type*} {x : ι → E}
    {f : ι → StrongDual 𝕜 E} (hbi : IsBiorthogonal x f) (hfund : IsFundamental 𝕜 x)
    (s : Finset ι) :
    (Submodule.span 𝕜 (x '' {j | j ∉ s})).topologicalClosure =
      ⨅ i ∈ s, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜) := by
  let W : Submodule 𝕜 E := (Submodule.span 𝕜 (x '' {j | j ∉ s})).topologicalClosure
  apply le_antisymm
  · refine le_iInf₂ fun i hi ↦ Submodule.topologicalClosure_minimal _ ?_ (f i).isClosed_ker
    rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; exact hbi.apply_ne fun hij ↦ hj (hij ▸ hi)
  · let Q : E →L[𝕜] E := ∑ i ∈ s, (f i).smulRight (x i)
    let R : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E - Q
    have hspan_le : Submodule.span 𝕜 (Set.range x) ≤ W.comap (R : E →ₗ[𝕜] E) := by
      rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; change R (x m) ∈ W
      by_cases hm : m ∈ s
      · have hQ : Q (x m) = x m := by
          simp only [Q, sum_apply, ContinuousLinearMap.smulRight_apply]
          rw [Finset.sum_eq_single m (fun i _ him ↦ by simp [hbi.apply_ne him])
            (fun hnot ↦ (hnot hm).elim)]; simp [hbi.apply_same]
        simp [R, hQ]
      · have hQ : Q (x m) = 0 := by
          simp only [Q, sum_apply, ContinuousLinearMap.smulRight_apply]
          exact Finset.sum_eq_zero fun i hi ↦ by
            rw [hbi.apply_ne (fun h : i = m ↦ hm (h ▸ hi)), zero_smul]
        have hmem : x m ∈ W := Submodule.le_topologicalClosure
          (Submodule.span 𝕜 (x '' {j | j ∉ s})) (Submodule.subset_span ⟨m, hm, rfl⟩)
        simpa [R, hQ] using hmem
    have htop_le : ⊤ ≤ W.comap (R : E →ₗ[𝕜] E) := by
      rw [← isFundamental_iff.mp hfund]
      exact Submodule.topologicalClosure_minimal _ hspan_le
        ((Submodule.isClosed_topologicalClosure _).preimage R.continuous)
    intro v hv
    have hQv : Q v = 0 := by
      simp only [Q, sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hker : f i v = 0 :=
          (iInf₂_le (f := fun j _ ↦ LinearMap.ker (f j : E →ₗ[𝕜] 𝕜)) i hi) hv
        rw [hker, zero_smul]
    simpa [R, hQv] using (htop_le Submodule.mem_top : R v ∈ W)

/-- For any fundamental biorthogonal system `(x, f)` indexed by `ℕ` and any cutoff `N : ℕ`, the
closed linear span of `{x j | N < j}` equals
`⨅ i ∈ Finset.Iic N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜)`. -/
theorem IsBiorthogonal.closure_span_gt_eq_iInter_ker {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (hbi : IsBiorthogonal x f) (hfund : IsFundamental 𝕜 x) (N : ℕ) :
    (Submodule.span 𝕜 (x '' {j | N < j})).topologicalClosure =
      ⨅ i ∈ Finset.Iic N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜) := by
  convert hbi.closure_span_compl_eq_iInter_ker hfund (Finset.Iic N) using 3
  ext j; simp [Finset.mem_Iic]

/-- For any Markushevich basis `(x, f)` indexed by `ℕ` and any cutoff `N : ℕ`, the closed linear
span of the tail `{x j | N < j}` equals `⨅ i ∈ Finset.Iic N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜)`. -/
theorem IsMarkushevichBasis.closure_span_gt_eq_iInter_ker {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (h : IsMarkushevichBasis x f) (N : ℕ) :
    (Submodule.span 𝕜 (x '' {j | N < j})).topologicalClosure =
      ⨅ i ∈ Finset.Iic N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜) :=
  h.isBiorthogonal.closure_span_gt_eq_iInter_ker h.isFundamental N

/-- For any fundamental biorthogonal system `(x, f)` indexed by `ℕ` and any cutoff `N : ℕ`, the
closed linear span of `{x j | N ≤ j}` equals
`⨅ i ∈ Finset.Iio N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜)`. -/
theorem IsBiorthogonal.closure_span_ge_eq_iInter_ker {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (hbi : IsBiorthogonal x f) (hfund : IsFundamental 𝕜 x) (N : ℕ) :
    (Submodule.span 𝕜 (x '' {j | N ≤ j})).topologicalClosure =
      ⨅ i ∈ Finset.Iio N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜) := by
  convert hbi.closure_span_compl_eq_iInter_ker hfund (Finset.Iio N) using 3
  ext j; simp [Finset.mem_Iio]

/-- For any Markushevich basis `(x, f)` indexed by `ℕ` and any cutoff `N : ℕ`, the closed linear
span of the tail `{x j | N ≤ j}` equals `⨅ i ∈ Finset.Iio N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜)`. -/
theorem IsMarkushevichBasis.closure_span_ge_eq_iInter_ker {x : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (h : IsMarkushevichBasis x f) (N : ℕ) :
    (Submodule.span 𝕜 (x '' {j | N ≤ j})).topologicalClosure =
      ⨅ i ∈ Finset.Iio N, LinearMap.ker (f i : E →ₗ[𝕜] 𝕜) :=
  h.isBiorthogonal.closure_span_ge_eq_iInter_ker h.isFundamental N

/-- No finite-dimensional seminormed space over a nontrivially normed field `𝕜` admits an
infinite continuous biorthogonal system. -/
theorem not_isBiorthogonal_of_finiteDimensional {ι : Type*} [Infinite ι] [FiniteDimensional 𝕜 E]
    (x : ι → E) (f : ι → StrongDual 𝕜 E) : ¬ IsBiorthogonal x f :=
  fun h ↦ Module.Finite.not_linearIndependent_of_infinite x h.toModule.linearIndependent_left

/-- No finite-dimensional seminormed space over a nontrivially normed field `𝕜` admits a
shrinking Markushevich basis. -/
theorem not_isShrinkingMarkushevichBasis_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E) : ¬ IsShrinkingMarkushevichBasis x f :=
  fun h ↦ not_isBiorthogonal_of_finiteDimensional x f h.isMarkushevichBasis.isBiorthogonal

end ShrinkingMarkushevichSeminormed

end NormedSpace

namespace SchauderBasis

/-- Every shrinking classical Schauder basis `(b, b.coord)` forms a shrinking Markushevich basis. -/
theorem IsShrinking.isShrinkingMarkushevichBasis {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {b : SchauderBasis 𝕜 E} (hb : b.IsShrinking) :
    NormedSpace.IsShrinkingMarkushevichBasis b b.coord :=
  ⟨b.isMarkushevichBasis,
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (b.isShrinking_iff.mp hb)⟩

end SchauderBasis

section CompactWeakNull

/-- Over `ℝ` or `ℂ`, every compact linear operator `K : E →L[𝕜] F` from a seminormed space `E` to
a normed space `F` maps any bounded weakly null sequence `y : ℕ → E` to a norm-null sequence in
`F`. -/
theorem IsCompactOperator.tendsto_norm_zero_of_weak_null {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) {y : ℕ → E}
    (hbdd : ∃ C, ∀ n, ‖y n‖ ≤ C)
    (hw : ∀ φ : StrongDual 𝕜 E, Tendsto (fun n ↦ φ (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖K (y n)‖) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex_step (k : ℕ) : ∃ n ≥ k, ε ≤ ‖K (y n)‖ := by
    obtain ⟨n, hnk, hdist⟩ := hfreq k
    exact ⟨n, hnk, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hdist⟩
  let σ : ℕ → ℕ := Nat.rec (hex_step 0).choose fun _ prev ↦ (hex_step (prev + 1)).choose
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hex_step (σ j + 1)).choose_spec.1
  have hσ_ge : ∀ j, ε ≤ ‖K (y (σ j))‖
    | 0 => (hex_step 0).choose_spec.2
    | j + 1 => (hex_step (σ j + 1)).choose_spec.2
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨z, ψ, hψ_mono, hz_tend⟩ :=
    hK.exists_subseq_tendsto (u := fun j ↦ y (σ j)) (fun j ↦ hC (σ j))
  have hz_pos : 0 < ‖z‖ :=
    lt_of_lt_of_le hε (ge_of_tendsto hz_tend.norm (Eventually.of_forall fun j ↦ hσ_ge (ψ j)))
  obtain ⟨η, _, hηz⟩ := exists_dual_vector 𝕜 z hz_pos.ne'
  have hηz_zero : η z = 0 := tendsto_nhds_unique ((η.continuous.tendsto z).comp hz_tend)
    ((hw (η.comp K)).comp (hσ_mono.comp hψ_mono).tendsto_atTop)
  exact hz_pos.ne' (RCLike.ofReal_eq_zero.mp (hηz ▸ hηz_zero))

/-- Over `ℝ` or `ℂ`, every compact linear operator `K : E →L[𝕜] F` from a seminormed space `E` to
a normed space `F` maps any weakly null sequence `y : ℕ → E` to a norm-null sequence in `F` (with
norm boundedness deduced via Banach–Steinhaus on `StrongDual 𝕜 E`). -/
theorem IsCompactOperator.tendsto_norm_zero_of_weak_null' {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) {y : ℕ → E}
    (hw : ∀ φ : StrongDual 𝕜 E, Tendsto (fun n ↦ φ (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖K (y n)‖) atTop (𝓝 0) := by
  let g : ℕ → StrongDual 𝕜 E →L[𝕜] 𝕜 := fun n ↦ ContinuousLinearMap.apply 𝕜 𝕜 (y n)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun φ ↦
    let ⟨B, hB⟩ := (hw φ).norm.bddAbove_range; ⟨B, fun n ↦ hB (Set.mem_range_self n)⟩
  refine hK.tendsto_norm_zero_of_weak_null ⟨C, fun n ↦ ?_⟩ hw
  obtain ⟨φ, hφ1, hφy⟩ := exists_dual_vector'' 𝕜 (y n)
  calc ‖y n‖ = ‖g n φ‖ := by
        rw [ContinuousLinearMap.apply_apply, hφy, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ ≤ C := ((g n).le_opNorm φ).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hφ1).trans (hC n))

end CompactWeakNull

namespace NormedSpace

section DualSeparabilitySeminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_dual_vanishing_of_notMem_closure {S : Submodule 𝕜 E} {x₀ : E}
    (hx₀ : x₀ ∉ S.topologicalClosure) :
    ∃ φ : StrongDual 𝕜 E, ‖φ‖ = 1 ∧ φ x₀ ≠ 0 ∧ ∀ y ∈ S.topologicalClosure, φ y = 0 := by
  let M : Submodule 𝕜 E := S.topologicalClosure
  let π : E →L[𝕜] E ⧸ M := M.mkQL
  have hd_ne : Metric.infDist x₀ (S : Set E) ≠ 0 := fun hd0 ↦ hx₀ <| by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact (Metric.mem_closure_iff_infDist_zero ⟨0, S.zero_mem⟩).mpr hd0
  have hπ_norm : ‖π x₀‖ = Metric.infDist x₀ (S : Set E) := by
    change ‖(x₀ : E ⧸ M.toAddSubgroup)‖ = _
    rw [QuotientAddGroup.norm_mk]
    exact (Metric.infDist_closure (x := x₀) (s := (S : Set E))).trans rfl
  obtain ⟨g₀, _, hg₀_val⟩ := exists_dual_vector 𝕜 (π x₀) (hπ_norm ▸ hd_ne)
  let φ₀ : StrongDual 𝕜 E := g₀.comp π
  have hφ₀_x₀ : φ₀ x₀ ≠ 0 := by
    change g₀ (π x₀) ≠ 0; rw [hg₀_val, hπ_norm]; exact RCLike.ofReal_ne_zero.mpr hd_ne
  have hφ₀_pos : 0 < ‖φ₀‖ := lt_of_le_of_ne (norm_nonneg φ₀) fun h0 ↦
    hφ₀_x₀ <| norm_le_zero_iff.mp <| (φ₀.le_opNorm x₀).trans (by simp [← h0])
  refine ⟨((‖φ₀‖ : ℝ) : 𝕜)⁻¹ • φ₀,
    by rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hφ₀_pos,
      inv_mul_cancel₀ hφ₀_pos.ne'],
    mul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr hφ₀_pos.ne')) hφ₀_x₀, fun y hy ↦ ?_⟩
  have hπy : π y = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hy
  simp [φ₀, hπy]

/-- If the strong dual `StrongDual 𝕜 E` of a seminormed space over `ℝ` or `ℂ` is separable, then
`E` itself is separable. -/
theorem separableSpace_of_separableSpace_strongDual_seminormed
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)] :
    TopologicalSpace.SeparableSpace E := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨g, hg_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 E)
  have hpick (n : ℕ) : ∃ v : E, ‖v‖ ≤ 1 ∧ ‖g n‖ / 2 ≤ ‖g n v‖ := by
    by_cases hg0 : ‖g n‖ = 0
    · exact ⟨0, by simp, by simp [hg0]⟩
    · have hg_pos : 0 < ‖g n‖ := lt_of_le_of_ne (norm_nonneg (g n)) (Ne.symm hg0)
      by_contra hno; push Not at hno
      have hle : ‖g n‖ ≤ ‖g n‖ / 2 := (g n).opNorm_le_bound (by positivity) fun x ↦ by
        by_cases hx : ‖x‖ = 0
        · exact ((g n).le_opNorm x).trans (by simp [hx])
        · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
          have hlt := hno (((‖x‖ : ℝ) : 𝕜)⁻¹ • x) (by
            rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
              inv_mul_cancel₀ hx_pos.ne'])
          rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
            inv_mul_lt_iff₀ hx_pos, mul_comm] at hlt
          exact hlt.le
      linarith
  choose v hv_norm hv_eval using hpick
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
  have hM_top : S.topologicalClosure = ⊤ := by
    by_contra hne
    rw [Submodule.eq_top_iff'] at hne; push Not at hne; obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨φ, hφ_norm, _, hφ_zero⟩ := exists_dual_vanishing_of_notMem_closure hx₀
    obtain ⟨n, hn⟩ := hg_dense.exists_mem_open Metric.isOpen_ball
      ⟨φ, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 3)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hn
    have hgn_gt : (2 / 3 : ℝ) < ‖g n‖ := by
      have htri := norm_le_norm_sub_add φ (g n); rw [norm_sub_rev] at htri; linarith
    have hφ_vn : φ (v n) = 0 :=
      hφ_zero (v n) (Submodule.le_topologicalClosure S (Submodule.subset_span ⟨n, rfl⟩))
    have hval_le : ‖g n (v n)‖ < 1 / 3 := by
      rw [show g n (v n) = (g n - φ) (v n) by simp [hφ_vn]]
      exact (((g n - φ).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hv_norm n))).trans_lt hn
    linarith [hv_eval n]
  rw [← TopologicalSpace.isSeparable_univ_iff]
  exact ((Set.countable_range v).isSeparable.span (R := 𝕜)).closure.mono
    (by rw [(Submodule.dense_iff_topologicalClosure_eq_top.mpr hM_top).closure_eq])

/-- Any seminormed space over `ℝ` or `ℂ` admitting a shrinking Markushevich basis has a separable
strong dual. -/
theorem IsShrinkingMarkushevichBasis.separableSpace_strongDual {x : ℕ → E}
    {f : ℕ → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichBasis x f) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  rw [← TopologicalSpace.isSeparable_univ_iff]
  exact ((Set.countable_range f).isSeparable.span (R := 𝕜)).closure.mono
    (by rw [h.dense_span_dual.closure_eq])

/-- Every `𝕜`-submodule of a seminormed space over `ℝ` or `ℂ` with separable strong dual inherits
a separable strong dual via Hahn–Banach extension. -/
theorem _root_.Submodule.separableSpace_strongDual
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)] (p : Submodule 𝕜 E) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 p) := by
  let R : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 p :=
    (ContinuousLinearMap.compL 𝕜 p E 𝕜).flip p.subtypeL
  have hsurj : Function.Surjective R := fun f ↦
    let ⟨g, hg, _⟩ := exists_extension_norm_eq p f; ⟨g, ContinuousLinearMap.ext hg⟩
  exact hsurj.denseRange.separableSpace R.continuous

end DualSeparabilitySeminormed

section MarkushevichSeparableDual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private structure MarkushevichStage (u : ℕ → E) (g : ℕ → StrongDual 𝕜 E) (m : ℕ) where
  x : Fin m → E
  f : Fin m → StrongDual 𝕜 E
  norm_x : ∀ i : Fin m, ‖x i‖ = 1
  biorth : IsBiorthogonal x f
  mem_primal : ∀ k : ℕ, 2 * k < m → u k ∈ Submodule.span 𝕜 (Set.range x)
  mem_dual : ∀ k : ℕ, 2 * k + 1 < m → g k ∈ Submodule.span 𝕜 (Set.range f)

private lemma range_subset_range_snoc {m : ℕ} {α : Type*} (v : Fin m → α) (a : α) :
    Set.range v ⊆ Set.range (Fin.snoc v a) := by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp⟩

private lemma biorthogonal_sub_sum_ker {m : ℕ} {x : Fin m → E} {f : Fin m → StrongDual 𝕜 E}
    (hbi : IsBiorthogonal x f) (z : E) (j : Fin m) :
    f j (z - ∑ i : Fin m, f i z • x i) = 0 := by
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hbi.apply_ne hij.symm])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp [hbi.apply_same]

private lemma IsBiorthogonal.snoc {m : ℕ} {x : Fin m → E} {f : Fin m → StrongDual 𝕜 E}
    (hbi : IsBiorthogonal x f) {x_new : E} {f_new : StrongDual 𝕜 E}
    (hsame : f_new x_new = 1) (hfx : ∀ i : Fin m, f i x_new = 0)
    (hxf : ∀ j : Fin m, f_new (x j) = 0) :
    IsBiorthogonal (Fin.snoc x x_new) (Fin.snoc f f_new) :=
  isBiorthogonal_iff.mpr
    ⟨fun i ↦ Fin.lastCases (by simpa using hsame) (fun i₀ ↦ by simpa using hbi.apply_same i₀) i,
      fun i j ↦ Fin.lastCases
        (Fin.lastCases (fun hij ↦ (hij rfl).elim) (fun j₀ _ ↦ by simpa using hxf j₀) j)
        (fun i₀ ↦ Fin.lastCases (fun _ ↦ by simpa using hfx i₀)
          (fun j₀ hij ↦ by simpa using hbi.apply_ne fun h ↦ hij (congrArg Fin.castSucc h)) j) i⟩

private lemma exists_nonzero_mem_iInf_ker (hinf : ¬ FiniteDimensional 𝕜 E) {m : ℕ}
    (f : Fin m → StrongDual 𝕜 E) : ∃ v : E, v ≠ 0 ∧ ∀ i : Fin m, f i v = 0 := by
  by_contra hno; push Not at hno
  refine hinf <| FiniteDimensional.of_injective (LinearMap.pi fun i ↦ (f i : E →ₗ[𝕜] 𝕜)) <|
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun v hv ↦ ?_
  by_contra hv0; obtain ⟨i, hi⟩ := hno v hv0; exact hi (congrFun hv i)

private lemma exists_biorthogonal_snoc_of_ker {m : ℕ} {x : Fin m → E}
    {f : Fin m → StrongDual 𝕜 E} (hbi : IsBiorthogonal x f) {v : E} (hv0 : v ≠ 0)
    (hv_ker : ∀ i : Fin m, f i v = 0) :
    ∃ f_new : StrongDual 𝕜 E,
      ‖((‖v‖ : ℝ) : 𝕜)⁻¹ • v‖ = 1 ∧
      IsBiorthogonal (Fin.snoc x (((‖v‖ : ℝ) : 𝕜)⁻¹ • v)) (Fin.snoc f f_new) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let x_new : E := ((‖v‖ : ℝ) : 𝕜)⁻¹ • v
  have hx_norm : ‖x_new‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hx_ker (i : Fin m) : f i x_new = 0 := by simp [x_new, hv_ker i]
  let P : E →L[𝕜] E := ∑ i : Fin m, (f i).smulRight (x i)
  have hx_notMem : x_new ∉ (Submodule.span 𝕜 (Set.range x)).topologicalClosure := fun hmem ↦ by
    have hle : Submodule.span 𝕜 (Set.range x) ≤
        LinearMap.ker ((ContinuousLinearMap.id 𝕜 E - P) : E →ₗ[𝕜] E) := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      change (ContinuousLinearMap.id 𝕜 E - P) (x j) = 0
      simp only [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, P, sum_apply,
        ContinuousLinearMap.smulRight_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hbi.apply_ne hij])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp [hbi.apply_same]
    have hzero : (ContinuousLinearMap.id 𝕜 E - P) x_new = 0 :=
      Submodule.topologicalClosure_minimal _ hle
        (ContinuousLinearMap.id 𝕜 E - P).isClosed_ker hmem
    have hx0 : x_new = 0 := by simpa [P, hx_ker] using hzero
    simp [hx0] at hx_norm
  obtain ⟨φ, _, hφ_x, hφ_M⟩ := exists_dual_vanishing_of_notMem_closure hx_notMem
  refine ⟨(φ x_new)⁻¹ • φ, hx_norm, hbi.snoc (inv_mul_cancel₀ hφ_x) hx_ker fun j ↦ ?_⟩
  simp [hφ_M (x j) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩))]

private noncomputable def markushevichStepEven (hinf : ¬ FiniteDimensional 𝕜 E) (u : ℕ → E)
    (g : ℕ → StrongDual 𝕜 E) (k : ℕ) (s : MarkushevichStage u g (2 * k)) :
    MarkushevichStage u g (2 * k + 1) := by
  classical
  let u' : E := u k - ∑ i : Fin (2 * k), s.f i (u k) • s.x i
  let v : E := if u' = 0 then (exists_nonzero_mem_iInf_ker hinf s.f).choose else u'
  have hv_spec : v ≠ 0 ∧ ∀ i : Fin (2 * k), s.f i v = 0 := by
    dsimp only [v]; split_ifs with h0
    · exact (exists_nonzero_mem_iInf_ker hinf s.f).choose_spec
    · exact ⟨h0, biorthogonal_sub_sum_ker s.biorth (u k)⟩
  let x_new : E := ((‖v‖ : ℝ) : 𝕜)⁻¹ • v
  let hex := exists_biorthogonal_snoc_of_ker s.biorth hv_spec.1 hv_spec.2
  refine ⟨Fin.snoc s.x x_new, Fin.snoc s.f hex.choose,
    fun i ↦ Fin.lastCases (by simpa using hex.choose_spec.1)
      (fun i₀ ↦ by simpa using s.norm_x i₀) i,
    hex.choose_spec.2, fun k' hk' ↦ ?_,
    fun k' hk' ↦ Submodule.span_mono (range_subset_range_snoc s.f _) (s.mem_dual k' (by omega))⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | heq
  · exact Submodule.span_mono (range_subset_range_snoc s.x x_new) (s.mem_primal k' hlt)
  · obtain rfl : k' = k := by omega
    have hsum_mem : ∑ i : Fin (2 * k'), s.f i (u k') • s.x i ∈
        Submodule.span 𝕜 (Set.range (Fin.snoc s.x x_new)) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (range_subset_range_snoc s.x x_new ⟨i, rfl⟩))
    by_cases h0 : u' = 0
    · rwa [sub_eq_zero.mp h0]
    · have hv_eq : v = u' := ite_eq_right_iff.mpr fun h ↦ (h0 h).elim
      have hu'_eq : u' = ((‖v‖ : ℝ) : 𝕜) • x_new := by
        dsimp only [x_new]
        rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr
          (norm_pos_iff.mpr hv_spec.1).ne'), one_smul, hv_eq]
      rw [show u k' = (∑ i : Fin (2 * k'), s.f i (u k') • s.x i) + ((‖v‖ : ℝ) : 𝕜) • x_new by
        rw [← hu'_eq]; dsimp only [u']; abel]
      exact add_mem hsum_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (2 * k'), by simp⟩))

private noncomputable def markushevichStepOdd (hinf : ¬ FiniteDimensional 𝕜 E) (u : ℕ → E)
    (g : ℕ → StrongDual 𝕜 E) (k : ℕ) (s : MarkushevichStage u g (2 * k + 1)) :
    MarkushevichStage u g (2 * k + 2) := by
  classical
  let g' : StrongDual 𝕜 E := g k - ∑ i : Fin (2 * k + 1), g k (s.x i) • s.f i
  have hg'_x (j : Fin (2 * k + 1)) : g' (s.x j) = 0 := by
    simp only [g', sub_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [s.biorth.apply_ne hij])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp [s.biorth.apply_same]
  have hex : ∃ p : E × StrongDual 𝕜 E,
      ‖p.1‖ = 1 ∧ IsBiorthogonal (Fin.snoc s.x p.1) (Fin.snoc s.f p.2) ∧
      g k ∈ Submodule.span 𝕜 (Set.range (Fin.snoc s.f p.2)) := by
    by_cases hg'0 : g' = 0
    · obtain ⟨v, hv0, hv_ker⟩ := exists_nonzero_mem_iInf_ker hinf s.f
      obtain ⟨f_new, hx_norm, hbi⟩ := exists_biorthogonal_snoc_of_ker s.biorth hv0 hv_ker
      refine ⟨(((‖v‖ : ℝ) : 𝕜)⁻¹ • v, f_new), hx_norm, hbi, ?_⟩
      rw [sub_eq_zero.mp hg'0]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (range_subset_range_snoc s.f f_new ⟨i, rfl⟩))
    · have hex_w : ∃ w : E, (∀ i : Fin (2 * k + 1), s.f i w = 0) ∧ g' w ≠ 0 := by
        by_contra hno; push Not at hno; obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hg'0
        let w : E := z - ∑ i : Fin (2 * k + 1), s.f i z • s.x i
        refine hz ?_
        rw [show z = w + ∑ i : Fin (2 * k + 1), s.f i z • s.x i by dsimp only [w]; abel,
          map_add, hno w (biorthogonal_sub_sum_ker s.biorth z), zero_add, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hg'_x i]
      obtain ⟨w, hw_ker, hw_g'⟩ := hex_w
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ hw_g' (by simp [h0])
      let x_new : E := ((‖w‖ : ℝ) : 𝕜)⁻¹ • w
      have hx_norm : ‖x_new‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
      have hg'x_ne : g' x_new ≠ 0 := by
        simpa [x_new] using mul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr hw_pos.ne')) hw_g'
      let f_new : StrongDual 𝕜 E := (g' x_new)⁻¹ • g'
      refine ⟨(x_new, f_new), hx_norm, s.biorth.snoc (inv_mul_cancel₀ hg'x_ne)
        (fun i ↦ by simp [x_new, hw_ker i]) (fun j ↦ by simp [f_new, hg'_x j]), ?_⟩
      rw [show g k = (∑ i : Fin (2 * k + 1), g k (s.x i) • s.f i) + (g' x_new) • f_new by
        dsimp only [f_new, g']; rw [smul_smul, mul_inv_cancel₀ hg'x_ne, one_smul]; abel]
      exact add_mem
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (range_subset_range_snoc s.f f_new ⟨i, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (2 * k + 1), by simp⟩))
  refine ⟨Fin.snoc s.x hex.choose.1, Fin.snoc s.f hex.choose.2,
    fun i ↦ Fin.lastCases (by simpa using hex.choose_spec.1)
      (fun i₀ ↦ by simpa using s.norm_x i₀) i,
    hex.choose_spec.2.1,
    fun k' hk' ↦ Submodule.span_mono (range_subset_range_snoc s.x _) (s.mem_primal k' (by omega)),
    fun k' hk' ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | heq
  · exact Submodule.span_mono (range_subset_range_snoc s.f _) (s.mem_dual k' hlt)
  · obtain rfl : k' = k := by omega
    exact hex.choose_spec.2.2

private lemma tower_eq_at {α : Type*} (V : ∀ k : ℕ, Fin (2 * k) → α)
    (hstep : ∀ (k : ℕ) (i : Fin (2 * k)), V (k + 1) i.castSucc.castSucc = V k i)
    (k n : ℕ) (hn : n < 2 * k) : V k ⟨n, hn⟩ = V (n + 1) ⟨n, by omega⟩ := by
  have hmono : ∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (hn₁ : n < 2 * k₁),
      V k₂ ⟨n, by omega⟩ = V k₁ ⟨n, hn₁⟩ := by
    intro k₁ k₂; induction k₂ with
    | zero => intro hk _; obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
    | succ m ih =>
      intro hk hn₁; rcases eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · exact (hstep m ⟨n, by omega⟩).trans (ih (Nat.le_of_lt_succ hlt) hn₁)
  exact (le_total k (n + 1)).elim (fun h ↦ (hmono k (n + 1) h hn).symm)
    fun h ↦ hmono (n + 1) k h (by omega)

/-- **Markushevich's Theorem for Separable Duals**: every infinite-dimensional normed space `E` over
`ℝ` or `ℂ` whose strong dual `StrongDual 𝕜 E` is separable admits a normalized shrinking
Markushevich basis `(x, f)` (`∀ n, ‖x n‖ = 1` and `IsShrinkingMarkushevichBasis x f`). -/
theorem exists_normalized_isShrinkingMarkushevichBasis
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
      (∀ n, ‖x n‖ = 1) ∧ IsShrinkingMarkushevichBasis x f := by
  have : TopologicalSpace.SeparableSpace E :=
    separableSpace_of_separableSpace_strongDual_seminormed (𝕜 := 𝕜)
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq E
  obtain ⟨g, hg_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 E)
  let T : ∀ k : ℕ, MarkushevichStage u g (2 * k) :=
    Nat.rec ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0,
      isBiorthogonal_iff.mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _), fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
      fun k s ↦ markushevichStepOdd hinf u g k (markushevichStepEven hinf u g k s)
  let x : ℕ → E := fun n ↦ (T (n + 1)).x ⟨n, by omega⟩
  let f : ℕ → StrongDual 𝕜 E := fun n ↦ (T (n + 1)).f ⟨n, by omega⟩
  have hx_eq (k n : ℕ) (hn : n < 2 * k) : (T k).x ⟨n, hn⟩ = x n :=
    tower_eq_at (fun k ↦ (T k).x)
      (fun k i ↦ by simp [T, markushevichStepOdd, markushevichStepEven]) k n hn
  have hf_eq (k n : ℕ) (hn : n < 2 * k) : (T k).f ⟨n, hn⟩ = f n :=
    tower_eq_at (fun k ↦ (T k).f)
      (fun k i ↦ by simp [T, markushevichStepOdd, markushevichStepEven]) k n hn
  have hbi : IsBiorthogonal x f := isBiorthogonal_iff.mpr
    ⟨fun i ↦ (T (i + 1)).biorth.apply_same ⟨i, by omega⟩, fun i j hij ↦ by
      rw [← hf_eq (max i j + 1) i (by omega), ← hx_eq (max i j + 1) j (by omega)]
      exact (T (max i j + 1)).biorth.apply_ne fun h ↦ hij (congrArg Fin.val h)⟩
  have hfund : IsFundamental 𝕜 x := by
    rw [isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
    refine hu_dense.mono ?_; rintro _ ⟨k, rfl⟩
    refine Submodule.span_mono ?_ ((T (k + 1)).mem_primal k (by omega))
    rintro _ ⟨idx, rfl⟩; exact ⟨idx.val, (hx_eq (k + 1) idx.val idx.isLt).symm⟩
  have hdense_f : Dense (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E)) := by
    refine hg_dense.mono ?_; rintro _ ⟨k, rfl⟩
    refine Submodule.span_mono ?_ ((T (k + 1)).mem_dual k (by omega))
    rintro _ ⟨idx, rfl⟩; exact ⟨idx.val, (hf_eq (k + 1) idx.val idx.isLt).symm⟩
  have htot : IsTotalDual f := isTotalDual_iff.mpr fun v hv ↦ by
    by_contra hv0
    obtain ⟨φ, _, hφv⟩ := exists_dual_vector 𝕜 v (norm_pos_iff.mpr hv0).ne'
    have hker : Submodule.span 𝕜 (Set.range f) ≤
        LinearMap.ker (ContinuousLinearMap.apply 𝕜 𝕜 v : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hv i)
    have hφ0 : φ v = 0 := Submodule.topologicalClosure_minimal _ hker
      (ContinuousLinearMap.apply 𝕜 𝕜 v).isClosed_ker
      (by rw [Submodule.dense_iff_topologicalClosure_eq_top.mp hdense_f]; trivial)
    exact (norm_pos_iff.mpr hv0).ne' (RCLike.ofReal_eq_zero.mp (hφv ▸ hφ0))
  exact ⟨x, f, fun n ↦ (T (n + 1)).norm_x ⟨n, by omega⟩,
    isShrinkingMarkushevichBasis_iff.mpr ⟨isMarkushevichBasis_iff.mpr ⟨hbi, hfund, htot⟩,
      hdense_f⟩⟩

/-- An infinite-dimensional normed space `E` over `ℝ` or `ℂ` has a separable strong dual if and
only if `E` admits a normalized shrinking Markushevich basis. -/
theorem separableSpace_strongDual_iff_exists_normalized_isShrinkingMarkushevichBasis
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) ↔
      ∃ (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
        (∀ n, ‖x n‖ = 1) ∧ IsShrinkingMarkushevichBasis x f :=
  ⟨fun hsep ↦ let _ := hsep; exists_normalized_isShrinkingMarkushevichBasis hinf,
    fun ⟨_, _, _, h⟩ ↦ h.separableSpace_strongDual⟩

end MarkushevichSeparableDual

end NormedSpace

/-! ### Positive and negative benchmarks for shrinking Markushevich bases -/

namespace ZeroAtInftyContinuousMap

/-- Over `ℝ` or `ℂ`, the canonical coordinate vectors and evaluation functionals of `C₀(ℕ, 𝕜)` form
a shrinking Markushevich basis. -/
theorem isShrinkingMarkushevichBasis_unconditionalBasis {𝕜 : Type*} [RCLike 𝕜] :
    NormedSpace.IsShrinkingMarkushevichBasis
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).coord := by
  simpa using ZeroAtInftyContinuousMap.isShrinking_toSchauderBasis_unconditionalBasis (𝕜 := 𝕜)
    |>.isShrinkingMarkushevichBasis

end ZeroAtInftyContinuousMap

namespace lp

/-- Over `ℝ` or `ℂ` and for `1 < p < ∞`, the canonical coordinate vectors and evaluation
functionals of `ℓ^p(ℕ, 𝕜)` form a shrinking Markushevich basis. -/
theorem isShrinkingMarkushevichBasis_unconditionalBasis {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    NormedSpace.IsShrinkingMarkushevichBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp)
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).coord := by
  simpa using ((lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis
    |>.isShrinking_of_surjective_inclusionInDoubleDual
      (lp.surjective_inclusionInDoubleDual hp₁ hp)).isShrinkingMarkushevichBasis

/-- On any infinite index type `ι` over a nontrivially normed field `𝕜`, the space `ℓ^∞(ι, 𝕜)` is
non-separable. -/
theorem not_separableSpace_infty {ι 𝕜 : Type*} [Infinite ι] [NontriviallyNormedField 𝕜] :
    ¬ TopologicalSpace.SeparableSpace ℓ^∞(ι, 𝕜) := fun hsep ↦ by
  classical
  have : TopologicalSpace.SeparableSpace ℓ^∞(ι, 𝕜) := hsep
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let c (S : Set ℕ) : ℓ^∞(ι, 𝕜) := indicatorLp (𝕜 := 𝕜) (emb '' S)
  have hdist : Pairwise (Disjoint on fun S : Set ℕ ↦ Metric.ball (c S) (1 / 2)) :=
    fun S₁ S₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨n, hn⟩ := not_forall.mp (Set.ext_iff.not.mp hne)
      have h1 : (1 : ℝ) ≤ ‖(c S₁ - c S₂) (emb n)‖ := by
        simp only [FunLike.coe_sub, Pi.sub_apply, c, indicatorLp_apply, emb.injective.mem_set_image]
        by_cases hS₁ : n ∈ S₁ <;> by_cases hS₂ : n ∈ S₂ <;> simp_all
      have hnorm : (1 : ℝ) ≤ dist (c S₁) (c S₂) := by
        rw [dist_eq_norm]
        exact h1.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (c S₁ - c S₂) (emb n))
      linarith [dist_triangle_left (c S₁) (c S₂) z, Metric.mem_ball.mp hz₁, Metric.mem_ball.mp hz₂]
  have : Countable (Set ℕ) := hdist.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf

/-- Over `ℝ` or `ℂ` on an infinite index type `ι`, the strong dual of `ℓ^1(ι, 𝕜)` is
non-separable. -/
theorem not_separableSpace_strongDual_one {ι 𝕜 : Type*} [Infinite ι] [RCLike 𝕜] :
    ¬ TopologicalSpace.SeparableSpace (StrongDual 𝕜 ℓ^1(ι, 𝕜)) := fun hsep ↦ by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 ℓ^1(ι, 𝕜)) := hsep
  let e := (lp.dualEquiv 𝕜 ι ∞ 1 ENNReal.one_ne_top).symm
  exact not_separableSpace_infty (e.surjective.denseRange.separableSpace e.continuous)

/-- Over `ℝ` or `ℂ`, the separable Banach space `ℓ^1(ℕ, 𝕜)` admits no shrinking Markushevich
basis. -/
theorem not_isShrinkingMarkushevichBasis_one {𝕜 : Type*} [RCLike 𝕜]
    (x : ℕ → ℓ^1(ℕ, 𝕜)) (f : ℕ → StrongDual 𝕜 ℓ^1(ℕ, 𝕜)) :
    ¬ NormedSpace.IsShrinkingMarkushevichBasis x f :=
  fun h ↦ not_separableSpace_strongDual_one h.separableSpace_strongDual

end lp
