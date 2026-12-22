module

public import PaperLib.Combinatorics.BohrRank.BohrRegularity
public import PaperLib.Combinatorics.BohrRank.CompactSumsets

/-!
# Trilinear Correlation Averages, Uniformity Estimates, and Bohr Stability

This module builds on `PaperLib.Combinatorics.BohrRank.BohrRegularity` and
`PaperLib.Combinatorics.BohrRank.CompactSumsets` to establish Fourier uniformity estimates
and Bohr-set stability for compact-group trilinear correlation averages along finite-index
continuous endomorphisms:
1. Complex and real trilinear correlation averages (`TopologicalAddGroup.haarTrilinearAvg` and
   `TopologicalAddGroup.haarRealTrilinearAvg`), their real-to-complex compatibility bridge, and
   the shifted-variable identity when `φ₁ + φ₂ + φ₃ = 0`.
2. Quantitative trilinear Fourier uniformity estimates in each of the three arguments
   (`norm_haarTrilinearAvg_le_third`, `norm_haarTrilinearAvg_le_first`,
   `norm_haarTrilinearAvg_le_second`) controlled by the square root of the product of range
   indices and the $L^2$ norms of the remaining two factors.
3. Quantitative Bohr-set stability (`containsBohrSetOfRank_roth_integral_of_zero_pos`): positivity
   of the diagonal correlation average at `0` propagates to a Bohr-`(k, η)` neighborhood whose
   rank and radius depend only on the lower bound and the range indices.

## Main declarations

- `TopologicalAddGroup.haarTrilinearAvg`, `TopologicalAddGroup.haarTrilinearAvg_def`,
  `TopologicalAddGroup.haarRealTrilinearAvg`, `TopologicalAddGroup.haarRealTrilinearAvg_def`,
  `TopologicalAddGroup.ofReal_haarRealTrilinearAvg`,
  `TopologicalAddGroup.haarRealTrilinearAvg_shifted`:
  complex and real trilinear correlation averages and change-of-variables identities.
- `TopologicalAddGroup.norm_haarTrilinearAvg_le_third`,
  `TopologicalAddGroup.norm_haarTrilinearAvg_le_first`,
  `TopologicalAddGroup.norm_haarTrilinearAvg_le_second`:
  trilinear Fourier uniformity bounds via Parseval and finite-index dual fiber counting.
- `TopologicalAddGroup.containsBohrSetOfRank_roth_integral_of_zero_pos`:
  Bohr-set stability of positive trilinear correlation averages around `0`.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ComplexConjugate ENNReal Pointwise Topology

namespace TopologicalAddGroup

/-! ### 1. Trilinear Correlation Averages -/

section TrilinearDefs

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Complex trilinear correlation average
`∫ t, ∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂(addHaarProb K) ∂(addHaarProb K)`. -/
def haarTrilinearAvg (φ₁ φ₂ : K →ₜ+ K) (f₁ f₂ f₃ : K → ℂ) (w : K) : ℂ :=
  ∫ t, ∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂(addHaarProb K) ∂(addHaarProb K)

/-- Definitional unfolding of `TopologicalAddGroup.haarTrilinearAvg`. -/
theorem haarTrilinearAvg_def (φ₁ φ₂ : K →ₜ+ K) (f₁ f₂ f₃ : K → ℂ) (w : K) :
    haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w =
      ∫ t, ∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂(addHaarProb K) ∂(addHaarProb K) := by
  rfl

/-- Real trilinear correlation average
`∫ t, ∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂(addHaarProb K) ∂(addHaarProb K)`. -/
def haarRealTrilinearAvg (φ₁ φ₂ : K →ₜ+ K) (f₁ f₂ f₃ : K → ℝ) (w : K) : ℝ :=
  ∫ t, ∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂(addHaarProb K) ∂(addHaarProb K)

/-- Definitional unfolding of `TopologicalAddGroup.haarRealTrilinearAvg`. -/
theorem haarRealTrilinearAvg_def (φ₁ φ₂ : K →ₜ+ K) (f₁ f₂ f₃ : K → ℝ) (w : K) :
    haarRealTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w =
      ∫ t, ∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂(addHaarProb K) ∂(addHaarProb K) := by
  rfl

/-- Compatibility bridge between `haarRealTrilinearAvg` and `haarTrilinearAvg` along `ℝ → ℂ`. -/
@[simp]
theorem ofReal_haarRealTrilinearAvg (φ₁ φ₂ : K →ₜ+ K) (f₁ f₂ f₃ : K → ℝ) (w : K) :
    (haarRealTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w : ℂ) =
      haarTrilinearAvg φ₁ φ₂ (fun x ↦ (f₁ x : ℂ)) (fun x ↦ (f₂ x : ℂ))
        (fun x ↦ (f₃ x : ℂ)) w := by
  rw [haarRealTrilinearAvg_def, haarTrilinearAvg_def]
  calc ((∫ t, ∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂addHaarProb K ∂addHaarProb K : ℝ) :
        ℂ)
      = ∫ t, ((∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂addHaarProb K : ℝ) : ℂ)
          ∂addHaarProb K := integral_ofReal.symm
    _ = ∫ t, ∫ z, (f₁ (z + φ₂ t) : ℂ) * (f₂ (z - φ₁ t) : ℂ) * (f₃ (z + w) : ℂ)
          ∂addHaarProb K ∂addHaarProb K := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        calc ((∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) ∂addHaarProb K : ℝ) : ℂ)
            = ∫ z, ((f₁ (z + φ₂ t) * f₂ (z - φ₁ t) * f₃ (z + w) : ℝ) : ℂ) ∂addHaarProb K :=
              integral_ofReal.symm
          _ = ∫ z, (f₁ (z + φ₂ t) : ℂ) * (f₂ (z - φ₁ t) : ℂ) * (f₃ (z + w) : ℂ)
                ∂addHaarProb K := by
              refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
              simp [Complex.ofReal_mul]

/-- Shifted-variable form of `haarRealTrilinearAvg`: when `φ₁ + φ₂ + φ₃ = 0`, changing variables
`z ↦ z + φ₂ t` gives `∫ t, ∫ z, f₁ z * f₂ (z + φ₃ t) * f₃ (z + w - φ₂ t)`. -/
theorem haarRealTrilinearAvg_shifted {φ₁ φ₂ φ₃ : K →ₜ+ K}
    (hsum : ∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0) (f₁ f₂ f₃ : K → ℝ) (w : K) :
    haarRealTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w =
      ∫ t, ∫ z, f₁ z * f₂ (z + φ₃ t) * f₃ (z + w - φ₂ t) ∂(addHaarProb K) ∂(addHaarProb K) := by
  rw [haarRealTrilinearAvg_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← integral_addHaarProb_add_right (φ₂ t)
    (fun z ↦ f₁ z * f₂ (z + φ₃ t) * f₃ (z + w - φ₂ t))]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hsub : φ₂ t + φ₃ t = -φ₁ t := eq_neg_of_add_eq_zero_right (by
    calc φ₁ t + (φ₂ t + φ₃ t) = φ₁ t + φ₂ t + φ₃ t := by abel
      _ = 0 := hsum t)
  have h1 : z + φ₂ t + φ₃ t = z - φ₁ t := by
    calc z + φ₂ t + φ₃ t = z + (φ₂ t + φ₃ t) := by abel
      _ = z - φ₁ t := by rw [hsub, sub_eq_add_neg]
  have h2 : z + φ₂ t + w - φ₂ t = z + w := by abel
  rw [h1, h2]

end TrilinearDefs

/-! ### 2. Trilinear Fourier Uniformity Estimates and Bohr Stability -/

section TrilinearUniformity

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]

omit [CompactSpace K] in
private lemma measurable_sub_of_measurableAdd₂ :
    Measurable (fun p : K × K ↦ p.1 - p.2) := by
  rw [show (fun p : K × K ↦ p.1 - p.2) = fun p : K × K ↦ p.1 + (-p.2) from
    funext fun p ↦ sub_eq_add_neg p.1 p.2]
  exact measurable_add.comp (measurable_fst.prodMk (continuous_neg.measurable.comp measurable_snd))

private lemma trilinear_prod_integrable {f₁ f₂ f₃ : K → ℂ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    {C₁ C₂ C₃ : ℝ} (hC₁ : ∀ x, ‖f₁ x‖ ≤ C₁) (hC₂ : ∀ x, ‖f₂ x‖ ≤ C₂)
    (hC₃ : ∀ x, ‖f₃ x‖ ≤ C₃) (φ₁ φ₂ : K →ₜ+ K) (w : K) :
    Integrable (fun p : K × K ↦ f₁ (p.2 + φ₂ p.1) * f₂ (p.2 - φ₁ p.1) * f₃ (p.2 + w))
      ((addHaarProb K).prod (addHaarProb K)) := by
  have hm1 := hf₁.comp (measurable_snd.add (φ₂.continuous.measurable.comp measurable_fst))
  have hm2 := hf₂.comp (measurable_sub_of_measurableAdd₂.comp
    (measurable_snd.prodMk (φ₁.continuous.measurable.comp measurable_fst)))
  have hm3 : Measurable (fun p : K × K ↦ f₃ (p.2 + w)) :=
    hf₃.comp ((continuous_id.add (continuous_const (y := w))).measurable.comp measurable_snd)
  have hC1_nn : 0 ≤ C₁ := (norm_nonneg (f₁ 0)).trans (hC₁ 0)
  have hC2_nn : 0 ≤ C₂ := (norm_nonneg (f₂ 0)).trans (hC₂ 0)
  exact (MemLp.of_bound ((hm1.mul hm2).mul hm3).aestronglyMeasurable (C₁ * C₂ * C₃)
    (Eventually.of_forall fun p ↦ by
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (norm_nonneg _) hC1_nn)
        (hC₃ _) (norm_nonneg _) (mul_nonneg hC1_nn hC2_nn))).integrable one_le_two

omit [MeasurableAdd₂ K] in
private lemma fiber_weighted_sum_le [DecidableEq (PontryaginDual (Multiplicative K))]
    {φ₁ φ₂ : K →ₜ+ K}
    [φ₁.toAddMonoidHom.range.FiniteIndex] [φ₂.toAddMonoidHom.range.FiniteIndex]
    {m₁ m₂ : ℕ} (hm₁ : φ₁.toAddMonoidHom.range.index ≤ m₁)
    (hm₂ : φ₂.toAddMonoidHom.range.index ≤ m₂)
    {f₁ f₂ : K → ℂ} (hf₁ : MemLp f₁ 2 (addHaarProb K)) (hf₂ : MemLp f₂ 2 (addHaarProb K))
    (F : Finset (PontryaginDual (Multiplicative K) × PontryaginDual (Multiplicative K))) :
    (∑ p ∈ F, if compChar φ₂.toAddMonoidHom φ₂.continuous p.1 =
        compChar φ₁.toAddMonoidHom φ₁.continuous p.2
      then ‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖ else 0) ≤
      Real.sqrt (m₁ * m₂) * Real.sqrt (∫ x, ‖f₁ x‖ ^ 2 ∂(addHaarProb K)) *
        Real.sqrt (∫ x, ‖f₂ x‖ ^ 2 ∂(addHaarProb K)) := by
  set L1 := ∫ x, ‖f₁ x‖ ^ 2 ∂(addHaarProb K) with hL1_def
  set L2 := ∫ x, ‖f₂ x‖ ^ 2 ∂(addHaarProb K) with hL2_def
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ ↦ sq_nonneg _
  have hL2_nn : 0 ≤ L2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hm₁_pos : (0 : ℝ) < m₁ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le φ₁.toAddMonoidHom.range.index_pos hm₁)
  have hm₂_pos : (0 : ℝ) < m₂ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le φ₂.toAddMonoidHom.range.index_pos hm₂)
  by_cases h0 : L1 = 0 ∨ L2 = 0
  · have hzero : ∀ p ∈ F, (if compChar φ₂.toAddMonoidHom φ₂.continuous p.1 =
        compChar φ₁.toAddMonoidHom φ₁.continuous p.2
        then ‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖ else 0) = 0 := fun p _ ↦ by
      split_ifs
      · rcases h0 with hL1 | hL2
        · have hts := tsum_norm_haarFourierCoeff_sq hf₁; rw [← hL1_def, hL1] at hts
          have hp1 : ‖haarFourierCoeff f₁ p.1‖ ^ 2 = 0 := by
            have := (summable_norm_haarFourierCoeff_sq hf₁).le_tsum p.1 (fun _ _ ↦ sq_nonneg _)
            linarith [sq_nonneg ‖haarFourierCoeff f₁ p.1‖]
          simp [sq_eq_zero_iff.mp hp1]
        · have hts := tsum_norm_haarFourierCoeff_sq hf₂; rw [← hL2_def, hL2] at hts
          have hp2 : ‖haarFourierCoeff f₂ p.2‖ ^ 2 = 0 := by
            have := (summable_norm_haarFourierCoeff_sq hf₂).le_tsum p.2 (fun _ _ ↦ sq_nonneg _)
            linarith [sq_nonneg ‖haarFourierCoeff f₂ p.2‖]
          simp [sq_eq_zero_iff.mp hp2]
      · rfl
    rw [Finset.sum_eq_zero hzero]
    rcases h0 with hL1 | hL2
    · rw [hL1]; simp
    · rw [hL2]; simp
  push Not at h0
  have hL1_pos : 0 < L1 := lt_of_le_of_ne hL1_nn (Ne.symm h0.1)
  have hL2_pos : 0 < L2 := lt_of_le_of_ne hL2_nn (Ne.symm h0.2)
  let F' := F.filter fun p ↦
    compChar φ₂.toAddMonoidHom φ₂.continuous p.1 = compChar φ₁.toAddMonoidHom φ₁.continuous p.2
  rw [show (∑ p ∈ F, if compChar φ₂.toAddMonoidHom φ₂.continuous p.1 =
      compChar φ₁.toAddMonoidHom φ₁.continuous p.2
      then ‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖ else 0) =
      ∑ p ∈ F', ‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖ from
    (Finset.sum_filter _ _).symm]
  let a : ℝ := Real.sqrt ((m₂ : ℝ) / m₁) * (Real.sqrt L2 / Real.sqrt L1)
  have ha_pos : 0 < a := by positivity
  have hpt : ∀ p ∈ F', ‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖ ≤
      (1 / 2) * (a * ‖haarFourierCoeff f₁ p.1‖ ^ 2 + a⁻¹ * ‖haarFourierCoeff f₂ p.2‖ ^ 2) :=
    fun p _ ↦ by
      have hsq : 0 ≤ (Real.sqrt a * ‖haarFourierCoeff f₁ p.1‖ -
          Real.sqrt a⁻¹ * ‖haarFourierCoeff f₂ p.2‖) ^ 2 := sq_nonneg _
      have hsqrt_mul : Real.sqrt a * Real.sqrt a⁻¹ = 1 := by
        rw [← Real.sqrt_mul ha_pos.le, mul_inv_cancel₀ ha_pos.ne', Real.sqrt_one]
      have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hsq2 : Real.sqrt a⁻¹ ^ 2 = a⁻¹ := Real.sq_sqrt (inv_pos.mpr ha_pos).le
      have hexp : (Real.sqrt a * ‖haarFourierCoeff f₁ p.1‖ -
          Real.sqrt a⁻¹ * ‖haarFourierCoeff f₂ p.2‖) ^ 2 =
          a * ‖haarFourierCoeff f₁ p.1‖ ^ 2 + a⁻¹ * ‖haarFourierCoeff f₂ p.2‖ ^ 2 -
          2 * (‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖) := by
        calc (Real.sqrt a * ‖haarFourierCoeff f₁ p.1‖ -
              Real.sqrt a⁻¹ * ‖haarFourierCoeff f₂ p.2‖) ^ 2
            = Real.sqrt a ^ 2 * ‖haarFourierCoeff f₁ p.1‖ ^ 2 +
              Real.sqrt a⁻¹ ^ 2 * ‖haarFourierCoeff f₂ p.2‖ ^ 2 -
              2 * (Real.sqrt a * Real.sqrt a⁻¹) *
              (‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖) := by ring
          _ = a * ‖haarFourierCoeff f₁ p.1‖ ^ 2 + a⁻¹ * ‖haarFourierCoeff f₂ p.2‖ ^ 2 -
              2 * (‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖) := by
              rw [hsq1, hsq2, hsqrt_mul, mul_one]
      linarith
  have hsum1 : (∑ p ∈ F', ‖haarFourierCoeff f₁ p.1‖ ^ 2) ≤ (m₁ : ℝ) * L1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ hx ↦ Finset.mem_image_of_mem Prod.fst hx)]
    calc ∑ ξ₁ ∈ F'.image Prod.fst, ∑ p ∈ F'.filter (fun q ↦ q.1 = ξ₁),
            ‖haarFourierCoeff f₁ p.1‖ ^ 2
        = ∑ ξ₁ ∈ F'.image Prod.fst, ((F'.filter (fun q ↦ q.1 = ξ₁)).card : ℝ) *
            ‖haarFourierCoeff f₁ ξ₁‖ ^ 2 := Finset.sum_congr rfl fun ξ₁ _ ↦ by
          rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ₁ ∈ F'.image Prod.fst, (m₁ : ℝ) * ‖haarFourierCoeff f₁ ξ₁‖ ^ 2 := by
          refine Finset.sum_le_sum fun ξ₁ _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          let fib : Finset (PontryaginDual (Multiplicative K) ×
              PontryaginDual (Multiplicative K)) := F'.filter (fun q ↦ q.1 = ξ₁)
          have hinj : Set.InjOn Prod.snd
              (fib : Set (PontryaginDual (Multiplicative K) ×
                PontryaginDual (Multiplicative K))) := by
            rintro ⟨a₁, b₁⟩ ha ⟨a₂, b₂⟩ hb hsnd
            have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
            have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            exact Prod.ext (ha'.trans hb'.symm) hsnd
          have hsub : ((fib.image Prod.snd : Finset (PontryaginDual (Multiplicative K))) :
              Set (PontryaginDual (Multiplicative K))) ⊆
              {ξ₂ | compChar φ₁.toAddMonoidHom φ₁.continuous ξ₂ =
                compChar φ₂.toAddMonoidHom φ₂.continuous ξ₁} := by
            intro ξ₂ hmem
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨⟨a₁, b₁⟩, hq, rfl⟩
            have hq1 := (Finset.mem_filter.mp hq).1
            have hq2 := (Finset.mem_filter.mp hq).2
            have hf' := (Finset.mem_filter.mp hq1).2
            exact hf'.symm.trans (congrArg (compChar φ₂.toAddMonoidHom φ₂.continuous) hq2)
          exact_mod_cast (by
            change fib.card ≤ m₁
            rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
            exact ((Set.ncard_le_ncard hsub (finite_fiber_compChar_of_finiteIndex φ₁ _)).trans
              (ncard_fiber_compChar_le_index φ₁ _)).trans hm₁ :
              (F'.filter (fun q ↦ q.1 = ξ₁)).card ≤ m₁)
      _ = (m₁ : ℝ) * ∑ ξ₁ ∈ F'.image Prod.fst, ‖haarFourierCoeff f₁ ξ₁‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (m₁ : ℝ) * L1 := by
          rw [hL1_def, ← tsum_norm_haarFourierCoeff_sq hf₁]
          exact mul_le_mul_of_nonneg_left
            ((summable_norm_haarFourierCoeff_sq hf₁).sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
            hm₁_pos.le
  have hsum2 : (∑ p ∈ F', ‖haarFourierCoeff f₂ p.2‖ ^ 2) ≤ (m₂ : ℝ) * L2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ hx ↦ Finset.mem_image_of_mem Prod.snd hx)]
    calc ∑ ξ₂ ∈ F'.image Prod.snd, ∑ p ∈ F'.filter (fun q ↦ q.2 = ξ₂),
            ‖haarFourierCoeff f₂ p.2‖ ^ 2
        = ∑ ξ₂ ∈ F'.image Prod.snd, ((F'.filter (fun q ↦ q.2 = ξ₂)).card : ℝ) *
            ‖haarFourierCoeff f₂ ξ₂‖ ^ 2 := Finset.sum_congr rfl fun ξ₂ _ ↦ by
          rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ₂ ∈ F'.image Prod.snd, (m₂ : ℝ) * ‖haarFourierCoeff f₂ ξ₂‖ ^ 2 := by
          refine Finset.sum_le_sum fun ξ₂ _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          let fib : Finset (PontryaginDual (Multiplicative K) ×
              PontryaginDual (Multiplicative K)) := F'.filter (fun q ↦ q.2 = ξ₂)
          have hinj : Set.InjOn Prod.fst
              (fib : Set (PontryaginDual (Multiplicative K) ×
                PontryaginDual (Multiplicative K))) := by
            rintro ⟨a₁, b₁⟩ ha ⟨a₂, b₂⟩ hb hfst
            have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
            have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            exact Prod.ext hfst (ha'.trans hb'.symm)
          have hsub : ((fib.image Prod.fst : Finset (PontryaginDual (Multiplicative K))) :
              Set (PontryaginDual (Multiplicative K))) ⊆
              {ξ₁ | compChar φ₂.toAddMonoidHom φ₂.continuous ξ₁ =
                compChar φ₁.toAddMonoidHom φ₁.continuous ξ₂} := by
            intro ξ₁ hmem
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨⟨a₁, b₁⟩, hq, rfl⟩
            have hq1 := (Finset.mem_filter.mp hq).1
            have hq2 := (Finset.mem_filter.mp hq).2
            have hf' := (Finset.mem_filter.mp hq1).2
            exact hf'.trans (congrArg (compChar φ₁.toAddMonoidHom φ₁.continuous) hq2)
          exact_mod_cast (by
            change fib.card ≤ m₂
            rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
            exact ((Set.ncard_le_ncard hsub (finite_fiber_compChar_of_finiteIndex φ₂ _)).trans
              (ncard_fiber_compChar_le_index φ₂ _)).trans hm₂ :
              (F'.filter (fun q ↦ q.2 = ξ₂)).card ≤ m₂)
      _ = (m₂ : ℝ) * ∑ ξ₂ ∈ F'.image Prod.snd, ‖haarFourierCoeff f₂ ξ₂‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (m₂ : ℝ) * L2 := by
          rw [hL2_def, ← tsum_norm_haarFourierCoeff_sq hf₂]
          exact mul_le_mul_of_nonneg_left
            ((summable_norm_haarFourierCoeff_sq hf₂).sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
            hm₂_pos.le
  have hterm1 : a * ((m₁ : ℝ) * L1) = Real.sqrt (m₁ * m₂) * Real.sqrt L1 * Real.sqrt L2 := by
    have hsqrt_m : Real.sqrt ((m₂ : ℝ) / m₁) * (m₁ : ℝ) = Real.sqrt (m₁ * m₂) := by
      have hm1_sq : Real.sqrt (m₁ : ℝ) * Real.sqrt (m₁ : ℝ) = m₁ := Real.mul_self_sqrt hm₁_pos.le
      rw [Real.sqrt_div hm₂_pos.le, Real.sqrt_mul hm₁_pos.le]
      field_simp [(Real.sqrt_pos.mpr hm₁_pos).ne']
      nlinarith [hm1_sq]
    have hsqrt_L : (Real.sqrt L2 / Real.sqrt L1) * L1 = Real.sqrt L1 * Real.sqrt L2 := by
      have hL1_sq : Real.sqrt L1 * Real.sqrt L1 = L1 := Real.mul_self_sqrt hL1_pos.le
      field_simp [(Real.sqrt_pos.mpr hL1_pos).ne']
      nlinarith [hL1_sq]
    calc a * ((m₁ : ℝ) * L1) = (Real.sqrt ((m₂ : ℝ) / m₁) * m₁) *
        ((Real.sqrt L2 / Real.sqrt L1) * L1) := by ring
      _ = Real.sqrt (m₁ * m₂) * Real.sqrt L1 * Real.sqrt L2 := by rw [hsqrt_m, hsqrt_L]; ring
  have hterm2 : a⁻¹ * ((m₂ : ℝ) * L2) = Real.sqrt (m₁ * m₂) * Real.sqrt L1 * Real.sqrt L2 := by
    have hainv : a⁻¹ = Real.sqrt ((m₁ : ℝ) / m₂) * (Real.sqrt L1 / Real.sqrt L2) := by
      simp only [a, mul_inv, inv_div, Real.sqrt_div hm₂_pos.le, Real.sqrt_div hm₁_pos.le]
    have hsqrt_m : Real.sqrt ((m₁ : ℝ) / m₂) * (m₂ : ℝ) = Real.sqrt (m₁ * m₂) := by
      have hm2_sq : Real.sqrt (m₂ : ℝ) * Real.sqrt (m₂ : ℝ) = m₂ := Real.mul_self_sqrt hm₂_pos.le
      rw [Real.sqrt_div hm₁_pos.le, Real.sqrt_mul hm₁_pos.le]
      field_simp [(Real.sqrt_pos.mpr hm₂_pos).ne']
      nlinarith [hm2_sq]
    have hsqrt_L : (Real.sqrt L1 / Real.sqrt L2) * L2 = Real.sqrt L1 * Real.sqrt L2 := by
      have hL2_sq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2_pos.le
      field_simp [(Real.sqrt_pos.mpr hL2_pos).ne']
      nlinarith [hL2_sq]
    calc a⁻¹ * ((m₂ : ℝ) * L2) = (Real.sqrt ((m₁ : ℝ) / m₂) * m₂) *
        ((Real.sqrt L1 / Real.sqrt L2) * L2) := by rw [hainv]; ring
      _ = Real.sqrt (m₁ * m₂) * Real.sqrt L1 * Real.sqrt L2 := by rw [hsqrt_m, hsqrt_L]; ring
  calc ∑ p ∈ F', ‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖
      ≤ ∑ p ∈ F', (1 / 2) * (a * ‖haarFourierCoeff f₁ p.1‖ ^ 2 +
          a⁻¹ * ‖haarFourierCoeff f₂ p.2‖ ^ 2) := Finset.sum_le_sum hpt
    _ = (1 / 2) * (a * ∑ p ∈ F', ‖haarFourierCoeff f₁ p.1‖ ^ 2 +
          a⁻¹ * ∑ p ∈ F', ‖haarFourierCoeff f₂ p.2‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / 2) * (a * ((m₁ : ℝ) * L1) + a⁻¹ * ((m₂ : ℝ) * L2)) := by gcongr
    _ = Real.sqrt (m₁ * m₂) * Real.sqrt L1 * Real.sqrt L2 := by rw [hterm1, hterm2]; ring

/-- **Trilinear uniformity bound (third argument)**: when `[MeasurableAdd₂ K]` holds and `φ₁, φ₂`
have finite-index ranges of index `≤ m₁, m₂`, any bounded measurable `f₁, f₂, f₃ : K → ℂ` with
`∀ χ, ‖haarFourierCoeff f₃ χ‖ ≤ θ` satisfy
`‖haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w‖ ≤ √(m₁ * m₂) * θ * ‖f₁‖_2 * ‖f₂‖_2`. -/
theorem norm_haarTrilinearAvg_le_third (φ₁ φ₂ : K →ₜ+ K)
    [φ₁.toAddMonoidHom.range.FiniteIndex] [φ₂.toAddMonoidHom.range.FiniteIndex]
    {m₁ m₂ : ℕ} (hm₁ : φ₁.toAddMonoidHom.range.index ≤ m₁)
    (hm₂ : φ₂.toAddMonoidHom.range.index ≤ m₂)
    {f₁ f₂ f₃ : K → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    (hC₁ : ∃ C₁, ∀ x, ‖f₁ x‖ ≤ C₁) (hC₂ : ∃ C₂, ∀ x, ‖f₂ x‖ ≤ C₂)
    (hC₃ : ∃ C₃, ∀ x, ‖f₃ x‖ ≤ C₃) {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hθ : ∀ χ : PontryaginDual (Multiplicative K), ‖haarFourierCoeff f₃ χ‖ ≤ θ) (w : K) :
    ‖haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w‖ ≤
      Real.sqrt (m₁ * m₂) * θ *
        Real.sqrt (∫ x, ‖f₁ x‖ ^ 2 ∂(addHaarProb K)) *
        Real.sqrt (∫ x, ‖f₂ x‖ ^ 2 ∂(addHaarProb K)) := by
  classical
  rcases hC₁ with ⟨C₁, hC₁⟩; rcases hC₂ with ⟨C₂, hC₂⟩; rcases hC₃ with ⟨C₃, hC₃⟩
  have hC1_nn : 0 ≤ C₁ := (norm_nonneg (f₁ 0)).trans (hC₁ 0)
  let μ := addHaarProb K
  have hf₁_lp : MemLp f₁ 2 μ :=
    MemLp.of_bound hf₁.aestronglyMeasurable C₁ (Eventually.of_forall hC₁)
  have hf₂_lp : MemLp f₂ 2 μ :=
    MemLp.of_bound hf₂.aestronglyMeasurable C₂ (Eventually.of_forall hC₂)
  have hf₃_lp : MemLp f₃ 2 μ :=
    MemLp.of_bound hf₃.aestronglyMeasurable C₃ (Eventually.of_forall hC₃)
  let H : K → ℂ := fun z ↦ ∫ t, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) ∂μ
  have hpair_meas : Measurable (fun p : K × K ↦ f₁ (p.1 + φ₂ p.2) * f₂ (p.1 - φ₁ p.2)) :=
    (hf₁.comp (measurable_fst.add (φ₂.continuous.measurable.comp measurable_snd))).mul
      (hf₂.comp (measurable_sub_of_measurableAdd₂.comp
        (measurable_fst.prodMk (φ₁.continuous.measurable.comp measurable_snd))))
  have hH_lp : MemLp H 2 μ := MemLp.of_bound
    hpair_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable (C₁ * C₂)
    (Eventually.of_forall fun z ↦ (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae ((MemLp.of_bound
        (hpair_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (C₁ * C₂)
        (Eventually.of_forall fun t ↦ by
          dsimp only [Function.comp_apply, id_eq]
          rw [norm_mul]; exact mul_le_mul (hC₁ _) (hC₂ _) (norm_nonneg _) hC1_nn)).integrable
          one_le_two).norm (integrable_const (C₁ * C₂)) (Eventually.of_forall fun t ↦ by
          dsimp only [Function.comp_apply, id_eq]; rw [norm_mul]
          exact mul_le_mul (hC₁ _) (hC₂ _) (norm_nonneg _) hC1_nn)).trans_eq (by simp))
  have hT_eq : haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w = ∫ z, H z * f₃ (z + w) ∂μ := by
    rw [haarTrilinearAvg_def,
      integral_integral_swap (trilinear_prod_integrable hf₁ hf₂ hf₃ hC₁ hC₂ hC₃ φ₁ φ₂ w)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only [H]; rw [← integral_mul_const])
  let g₃ : K → ℂ := fun z ↦ star (f₃ (z + w))
  have hg₃_lp : MemLp g₃ 2 μ := Complex.conjCLE.toContinuousLinearMap.comp_memLp'
    (hf₃_lp.comp_measurePreserving (measurePreserving_add_right μ w))
  have hT_sum : haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w =
      ∑' χ : PontryaginDual (Multiplicative K),
        haarFourierCoeff H χ * haarFourierCoeff f₃ χ⁻¹ * (χ⁻¹ (Multiplicative.ofAdd w) : ℂ) := by
    rw [hT_eq]
    have hp := (hasSum_haarFourierCoeff_mul_star hH_lp hg₃_lp).tsum_eq
    rw [show (fun z ↦ H z * star (g₃ z)) = fun z ↦ H z * f₃ (z + w) from
      funext fun z ↦ by simp [g₃]] at hp
    rw [← hp]
    refine tsum_congr fun χ ↦ ?_
    have h1 : star (haarFourierCoeff g₃ χ) = haarFourierCoeff (fun z ↦ f₃ (z + w)) χ⁻¹ := by
      have hconj := haarFourierCoeff_star (fun z ↦ f₃ (z + w)) χ
      rw [show (fun z ↦ star (f₃ (z + w))) = g₃ from rfl] at hconj
      rw [hconj, star_star]
    rw [h1,
      show (fun z : K ↦ f₃ (z + w)) = fun z ↦ f₃ (w + z) from
        funext fun z ↦ congrArg f₃ (add_comm z w),
      haarFourierCoeff_translate_add, mul_assoc]
  have hH_coeff : ∀ χ : PontryaginDual (Multiplicative K),
      haarFourierCoeff H χ =
        ∑' ξ : PontryaginDual (Multiplicative K),
          if compChar φ₂.toAddMonoidHom φ₂.continuous ξ =
              compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹)
            then haarFourierCoeff f₁ ξ * haarFourierCoeff f₂ (χ * ξ⁻¹) else 0 := fun χ ↦ by
    have hχ_meas : Measurable (fun z : K ↦ star (χ (Multiplicative.ofAdd z) : ℂ)) :=
      (continuous_star.comp
        (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_ofAdd))).measurable
    have hp_pair : Integrable (fun p : K × K ↦ f₁ (p.2 + φ₂ p.1) * f₂ (p.2 - φ₁ p.1) *
        star (χ (Multiplicative.ofAdd p.2) : ℂ)) (μ.prod μ) :=
      (trilinear_prod_integrable hf₁ hf₂ hχ_meas hC₁ hC₂
        (fun z ↦ by rw [norm_star, Circle.norm_coe]) φ₁ φ₂ 0).congr
        (Eventually.of_forall fun p ↦ by simp only [add_zero])
    calc haarFourierCoeff H χ
        = ∫ z, (∫ t, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) *
            star (χ (Multiplicative.ofAdd z) : ℂ) ∂μ) ∂μ := by
          rw [haarFourierCoeff_def]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only [H]; rw [← integral_mul_const])
      _ = ∫ t, (∫ z, f₁ (z + φ₂ t) * f₂ (z - φ₁ t) *
            star (χ (Multiplicative.ofAdd z) : ℂ) ∂μ) ∂μ := (integral_integral_swap hp_pair).symm
      _ = ∫ t, (∑' ξ : PontryaginDual (Multiplicative K),
            haarFourierCoeff f₁ ξ * haarFourierCoeff f₂ (χ * ξ⁻¹) *
              (((compChar φ₂.toAddMonoidHom φ₂.continuous ξ *
                (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹))⁻¹)
                  (Multiplicative.ofAdd t) : Circle) : ℂ)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
          let u : K → ℂ := fun z ↦ f₁ (z + φ₂ t)
          let v : K → ℂ := fun z ↦ star (f₂ (z - φ₁ t)) * (χ (Multiplicative.ofAdd z) : ℂ)
          have hu_lp : MemLp u 2 μ := hf₁_lp.comp_measurePreserving
            (measurePreserving_add_right μ (φ₂ t))
          have hv_meas : Measurable v :=
            (continuous_star.measurable.comp
              (hf₂.comp (continuous_id.sub continuous_const).measurable)).mul
              (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_ofAdd)).measurable
          have hv_lp : MemLp v 2 μ := MemLp.of_bound hv_meas.aestronglyMeasurable C₂
            (Eventually.of_forall fun z ↦ by
              dsimp only [v]; rw [norm_mul, norm_star, Circle.norm_coe, mul_one]; exact hC₂ _)
          have hp_t := (hasSum_haarFourierCoeff_mul_star hu_lp hv_lp).tsum_eq
          rw [show (fun z ↦ u z * star (v z)) = fun z ↦ f₁ (z + φ₂ t) * f₂ (z - φ₁ t) *
              star (χ (Multiplicative.ofAdd z) : ℂ) from
            funext fun z ↦ by dsimp only [u, v]; simp [mul_assoc]] at hp_t
          rw [← hp_t]
          refine tsum_congr fun ξ ↦ ?_
          have hu_c : haarFourierCoeff u ξ =
              haarFourierCoeff f₁ ξ * (ξ (Multiplicative.ofAdd (φ₂ t)) : ℂ) := by
            rw [show u = fun z ↦ f₁ (φ₂ t + z) from
              funext fun z ↦ congrArg f₁ (add_comm z (φ₂ t))]
            exact haarFourierCoeff_translate_add f₁ (φ₂ t) ξ
          have hv_c : star (haarFourierCoeff v ξ) =
              haarFourierCoeff f₂ (χ * ξ⁻¹) *
                star (((χ * ξ⁻¹) (Multiplicative.ofAdd (φ₁ t)) : Circle) : ℂ) := by
            have hconj : star (haarFourierCoeff v ξ) =
                haarFourierCoeff (fun z ↦ f₂ (z - φ₁ t)) (χ * ξ⁻¹) := by
              rw [haarFourierCoeff_def, haarFourierCoeff_def, RCLike.star_def, ← integral_conj]
              refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only [v]
              simp only [map_mul, ← RCLike.star_def, star_star, mul_assoc]
              congr 1
              change star (χ (Multiplicative.ofAdd z) : ℂ) * (ξ (Multiplicative.ofAdd z) : ℂ) =
                star (((χ (Multiplicative.ofAdd z) * (ξ (Multiplicative.ofAdd z))⁻¹ : Circle) : ℂ))
              rw [Circle.coe_mul, Circle.coe_inv_eq_conj, star_mul', ← RCLike.star_def, star_star,
                mul_comm]
            rw [hconj, haarFourierCoeff_translate_sub f₂ (φ₁ t) (χ * ξ⁻¹)]
          rw [hu_c, hv_c]
          have hfac : (ξ (Multiplicative.ofAdd (φ₂ t)) : ℂ) *
              star (((χ * ξ⁻¹) (Multiplicative.ofAdd (φ₁ t)) : Circle) : ℂ) =
              (((compChar φ₂.toAddMonoidHom φ₂.continuous ξ *
                (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹))⁻¹)
                  (Multiplicative.ofAdd t) : Circle) : ℂ) := by
            change (ξ (Multiplicative.ofAdd (φ₂ t)) : ℂ) *
                star (((χ * ξ⁻¹) (Multiplicative.ofAdd (φ₁ t)) : Circle) : ℂ) =
              ((compChar φ₂.toAddMonoidHom φ₂.continuous ξ (Multiplicative.ofAdd t) *
                (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹)
                  (Multiplicative.ofAdd t))⁻¹ : Circle) : ℂ)
            rw [Circle.coe_mul, Circle.coe_inv_eq_conj, ← RCLike.star_def]
            rfl
          rw [← hfac]; ring
      _ = ∑' ξ : PontryaginDual (Multiplicative K),
            haarFourierCoeff f₁ ξ * haarFourierCoeff f₂ (χ * ξ⁻¹) *
              ∫ t, (((compChar φ₂.toAddMonoidHom φ₂.continuous ξ *
                (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹))⁻¹)
                  (Multiplicative.ofAdd t) : Circle) : ℂ) ∂μ := by
          let S_supp := Function.support (haarFourierCoeff f₁)
          have hS_eq : S_supp = Function.support (fun γ ↦ ‖haarFourierCoeff f₁ γ‖ ^ 2) := by
            ext ξ; simp [S_supp]
          have hS_count : Countable S_supp :=
            (hS_eq ▸ (summable_norm_haarFourierCoeff_sq hf₁_lp).countable_support).to_subtype
          let term : PontryaginDual (Multiplicative K) → K → ℂ := fun ξ t ↦
            haarFourierCoeff f₁ ξ * haarFourierCoeff f₂ (χ * ξ⁻¹) *
              (((compChar φ₂.toAddMonoidHom φ₂.continuous ξ *
                (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹))⁻¹)
                  (Multiplicative.ofAdd t) : Circle) : ℂ)
          have hsupp : ∀ ξ ∉ S_supp, ∀ t, term ξ t = 0 := fun ξ hξ t ↦ by
            simp [term, Classical.not_not.mp hξ]
          have hsum_t : ∀ t, (∑' ξ, term ξ t) = ∑' ξ : S_supp, term ξ.val t := fun t ↦
            (tsum_subtype_eq_of_support_subset fun ξ h ↦ by
              by_contra hnot; exact h (hsupp ξ hnot t)).symm
          have hsum_int : (∑' ξ, ∫ t, term ξ t ∂μ) = ∑' ξ : S_supp, ∫ t, term ξ.val t ∂μ :=
            (tsum_subtype_eq_of_support_subset fun ξ h ↦ by
              by_contra hnot; exact h (by simp [show ∀ t, term ξ t = 0 from hsupp ξ hnot])).symm
          have hint_t : ∀ ξ : S_supp, Integrable (term ξ.val) μ := fun ξ ↦
            (continuous_const.mul
              (continuous_subtypeVal.comp
                ((map_continuous _).comp continuous_ofAdd))).integrable_of_hasCompactSupport
              (.of_compactSpace _)
          have hnorm_sum : Summable (fun ξ : S_supp ↦ ∫ t, ‖term ξ.val t‖ ∂μ) := by
            rw [show (fun ξ : S_supp ↦ ∫ t, ‖term ξ.val t‖ ∂μ) =
                fun ξ : S_supp ↦
                  ‖haarFourierCoeff f₁ ξ.val‖ * ‖haarFourierCoeff f₂ (χ * ξ.val⁻¹)‖ from
              funext fun ξ ↦ by
                simp only [term, norm_mul, Circle.norm_coe, mul_one, integral_const, smul_eq_mul,
                  Measure.real, measure_univ, ENNReal.toReal_one, one_mul]]
            have hinv_sum : Summable (fun ξ : PontryaginDual (Multiplicative K) ↦
                ‖haarFourierCoeff f₂ (χ * ξ⁻¹)‖ ^ 2) :=
              (summable_norm_haarFourierCoeff_sq hf₂_lp).comp_injective
                (fun a b h ↦ inv_injective (mul_left_cancel h))
            have hfull : Summable (fun ξ : PontryaginDual (Multiplicative K) ↦
                ‖haarFourierCoeff f₁ ξ‖ * ‖haarFourierCoeff f₂ (χ * ξ⁻¹)‖) :=
              Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (fun ξ ↦ by
                  have hsq := sq_nonneg (‖haarFourierCoeff f₁ ξ‖ - ‖haarFourierCoeff f₂ (χ * ξ⁻¹)‖)
                  linarith)
                (((summable_norm_haarFourierCoeff_sq hf₁_lp).add hinv_sum).div_const 2)
            exact hfull.subtype (· ∈ S_supp)
          calc ∫ t, (∑' ξ, term ξ t) ∂μ
              = ∫ t, (∑' ξ : S_supp, term ξ.val t) ∂μ :=
                integral_congr_ae (Eventually.of_forall hsum_t)
            _ = ∑' ξ : S_supp, ∫ t, term ξ.val t ∂μ :=
                (integral_tsum_of_summable_integral_norm hint_t hnorm_sum).symm
            _ = ∑' ξ, ∫ t, term ξ t ∂μ := hsum_int.symm
            _ = ∑' ξ, haarFourierCoeff f₁ ξ * haarFourierCoeff f₂ (χ * ξ⁻¹) *
                  ∫ t, (((compChar φ₂.toAddMonoidHom φ₂.continuous ξ *
                    (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹))⁻¹)
                      (Multiplicative.ofAdd t) : Circle) : ℂ) ∂μ :=
                tsum_congr fun ξ ↦ by dsimp only [term]; rw [integral_const_mul]
      _ = ∑' ξ : PontryaginDual (Multiplicative K),
            if compChar φ₂.toAddMonoidHom φ₂.continuous ξ =
                compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹)
              then haarFourierCoeff f₁ ξ * haarFourierCoeff f₂ (χ * ξ⁻¹) else 0 := by
          refine tsum_congr fun ξ ↦ ?_
          let η := compChar φ₂.toAddMonoidHom φ₂.continuous ξ *
            (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹))⁻¹
          have hint_η : (∫ t, (η (Multiplicative.ofAdd t) : ℂ) ∂μ) = if η = 1 then 1 else 0 := by
            have heq_f : (∫ t, (η (Multiplicative.ofAdd t) : ℂ) ∂μ) =
                haarFourierCoeff (haarCharacterCMap η) 1 := by
              rw [haarFourierCoeff_def]
              refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
              dsimp only
              have h1 :
                  ((1 : PontryaginDual (Multiplicative K)) (Multiplicative.ofAdd t) : ℂ) = 1 :=
                rfl
              rw [h1, star_one, mul_one, haarCharacterCMap_apply]
            rw [heq_f]
            split_ifs with h1
            · rw [h1, haarFourierCoeff_char_self]
            · exact haarFourierCoeff_char_of_ne h1
          rw [show (∫ t, (((compChar φ₂.toAddMonoidHom φ₂.continuous ξ *
              (compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹))⁻¹)
                (Multiplicative.ofAdd t) : Circle) : ℂ) ∂μ) =
              if compChar φ₂.toAddMonoidHom φ₂.continuous ξ =
                  compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹)
                then 1 else 0 by simpa [η, mul_inv_eq_one] using hint_η]
          split_ifs <;> simp
  let B : PontryaginDual (Multiplicative K) × PontryaginDual (Multiplicative K) → ℝ := fun p ↦
    if compChar φ₂.toAddMonoidHom φ₂.continuous p.1 =
        compChar φ₁.toAddMonoidHom φ₁.continuous p.2
      then ‖haarFourierCoeff f₁ p.1‖ * ‖haarFourierCoeff f₂ p.2‖ else 0
  have hB_sum : Summable B := summable_of_sum_le
    (fun p ↦ by dsimp only [B]; split_ifs <;> positivity)
    (fiber_weighted_sum_le hm₁ hm₂ hf₁_lp hf₂_lp)
  have hB_tsum : (∑' p, B p) ≤
      Real.sqrt (m₁ * m₂) * Real.sqrt (∫ x, ‖f₁ x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖f₂ x‖ ^ 2 ∂μ) :=
    Real.tsum_le_of_sum_le (fun p ↦ by dsimp only [B]; split_ifs <;> positivity)
      (fiber_weighted_sum_le hm₁ hm₂ hf₁_lp hf₂_lp)
  let e_dual : PontryaginDual (Multiplicative K) × PontryaginDual (Multiplicative K) ≃
      PontryaginDual (Multiplicative K) × PontryaginDual (Multiplicative K) :=
    { toFun := fun p ↦ (p.2, p.1 * p.2⁻¹), invFun := fun q ↦ (q.1 * q.2, q.1),
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp [mul_left_comm]) rfl,
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp) }
  have hBe_sum : Summable (B ∘ e_dual) := hB_sum.comp_injective e_dual.injective
  have hχ_B_sum : ∀ χ, Summable fun ξ ↦ B (ξ, χ * ξ⁻¹) := fun χ ↦ hBe_sum.prod_factor χ
  have hH_norm_le : ∀ χ, ‖haarFourierCoeff H χ‖ ≤ ∑' ξ, B (ξ, χ * ξ⁻¹) := fun χ ↦ by
    rw [hH_coeff χ]
    have hterm_sum : Summable fun ξ ↦
        ‖if compChar φ₂.toAddMonoidHom φ₂.continuous ξ =
            compChar φ₁.toAddMonoidHom φ₁.continuous (χ * ξ⁻¹)
          then haarFourierCoeff f₁ ξ * haarFourierCoeff f₂ (χ * ξ⁻¹) else 0‖ :=
      (hχ_B_sum χ).congr fun ξ ↦ by dsimp only [B]; split_ifs <;> simp
    exact (norm_tsum_le_tsum_norm hterm_sum).trans_eq (tsum_congr fun ξ ↦ by
      dsimp only [B]; split_ifs <;> simp)
  have hH_norm_sum : Summable fun χ ↦ ‖haarFourierCoeff H χ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hH_norm_le hBe_sum.prod
  have hH_norm_tsum : (∑' χ, ‖haarFourierCoeff H χ‖) ≤ ∑' p, B p := calc
    ∑' χ, ‖haarFourierCoeff H χ‖ ≤ ∑' χ, ∑' ξ, B (ξ, χ * ξ⁻¹) :=
      hH_norm_sum.tsum_le_tsum hH_norm_le hBe_sum.prod
    _ = ∑' q, (B ∘ e_dual) q := (hBe_sum.tsum_prod).symm
    _ = ∑' p, B p := Equiv.tsum_eq e_dual B
  have hT_norm_sum : Summable fun χ : PontryaginDual (Multiplicative K) ↦
      ‖haarFourierCoeff H χ * haarFourierCoeff f₃ χ⁻¹ * (χ⁻¹ (Multiplicative.ofAdd w) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun χ ↦ by
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
      exact mul_le_mul_of_nonneg_left (hθ χ⁻¹) (norm_nonneg _)) (hH_norm_sum.mul_right θ)
  calc ‖haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w‖
      = ‖∑' χ, haarFourierCoeff H χ * haarFourierCoeff f₃ χ⁻¹ *
          (χ⁻¹ (Multiplicative.ofAdd w) : ℂ)‖ := by rw [hT_sum]
    _ ≤ ∑' χ, ‖haarFourierCoeff H χ * haarFourierCoeff f₃ χ⁻¹ *
          (χ⁻¹ (Multiplicative.ofAdd w) : ℂ)‖ := norm_tsum_le_tsum_norm hT_norm_sum
    _ ≤ ∑' χ, ‖haarFourierCoeff H χ‖ * θ := hT_norm_sum.tsum_le_tsum (fun χ ↦ by
        rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
        exact mul_le_mul_of_nonneg_left (hθ χ⁻¹) (norm_nonneg _)) (hH_norm_sum.mul_right θ)
    _ = θ * ∑' χ, ‖haarFourierCoeff H χ‖ := by rw [tsum_mul_right, mul_comm]
    _ ≤ θ * ∑' p, B p := mul_le_mul_of_nonneg_left hH_norm_tsum hθ_nn
    _ ≤ θ * (Real.sqrt (m₁ * m₂) * Real.sqrt (∫ x, ‖f₁ x‖ ^ 2 ∂μ) *
          Real.sqrt (∫ x, ‖f₂ x‖ ^ 2 ∂μ)) := mul_le_mul_of_nonneg_left hB_tsum hθ_nn
    _ = Real.sqrt (m₁ * m₂) * θ * Real.sqrt (∫ x, ‖f₁ x‖ ^ 2 ∂μ) *
          Real.sqrt (∫ x, ‖f₂ x‖ ^ 2 ∂μ) := by ring

/-- **Trilinear uniformity bound (first argument)**: when `[MeasurableAdd₂ K]` holds,
`∀ x, φ₁ x + φ₂ x + φ₃ x = 0`, and `φ₂, φ₃` have finite-index ranges of index `≤ m₂, m₃`, any
bounded measurable `f₁, f₂, f₃ : K → ℂ` with `∀ χ, ‖haarFourierCoeff f₁ χ‖ ≤ θ` satisfy
`‖haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w‖ ≤ √(m₂ * m₃) * θ * ‖f₂‖_2 * ‖f₃‖_2`. -/
theorem norm_haarTrilinearAvg_le_first {φ₁ φ₂ φ₃ : K →ₜ+ K}
    (hsum : ∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0)
    [φ₂.toAddMonoidHom.range.FiniteIndex] [φ₃.toAddMonoidHom.range.FiniteIndex]
    {m₂ m₃ : ℕ} (hm₂ : φ₂.toAddMonoidHom.range.index ≤ m₂)
    (hm₃ : φ₃.toAddMonoidHom.range.index ≤ m₃)
    {f₁ f₂ f₃ : K → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    (hC₁ : ∃ C₁, ∀ x, ‖f₁ x‖ ≤ C₁) (hC₂ : ∃ C₂, ∀ x, ‖f₂ x‖ ≤ C₂)
    (hC₃ : ∃ C₃, ∀ x, ‖f₃ x‖ ≤ C₃) {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hθ : ∀ χ : PontryaginDual (Multiplicative K), ‖haarFourierCoeff f₁ χ‖ ≤ θ) (w : K) :
    ‖haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w‖ ≤
      Real.sqrt (m₂ * m₃) * θ *
        Real.sqrt (∫ x, ‖f₂ x‖ ^ 2 ∂(addHaarProb K)) *
        Real.sqrt (∫ x, ‖f₃ x‖ ^ 2 ∂(addHaarProb K)) := by
  have heq : haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w =
      haarTrilinearAvg φ₂ φ₃ f₂ (fun x ↦ f₃ (x + w)) f₁ 0 := by
    rw [haarTrilinearAvg_def, haarTrilinearAvg_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [← integral_addHaarProb_add_right (φ₂ t)
      (fun z ↦ f₂ (z + φ₃ t) * f₃ (z - φ₂ t + w) * f₁ (z + 0))]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    have hsub : φ₂ t + φ₃ t = -φ₁ t := eq_neg_of_add_eq_zero_right (by
      calc φ₁ t + (φ₂ t + φ₃ t) = φ₁ t + φ₂ t + φ₃ t := by abel
        _ = 0 := hsum t)
    have h1 : z + φ₂ t + φ₃ t = z - φ₁ t := by
      calc z + φ₂ t + φ₃ t = z + (φ₂ t + φ₃ t) := by abel
        _ = z - φ₁ t := by rw [hsub, sub_eq_add_neg]
    have h2 : z + φ₂ t - φ₂ t + w = z + w := by abel
    rw [add_zero, h1, h2]; ring
  rw [heq]; rcases hC₃ with ⟨C₃, hC₃⟩
  have hbd := norm_haarTrilinearAvg_le_third φ₂ φ₃ hm₂ hm₃ hf₂
    (hf₃.comp (continuous_id.add (continuous_const (y := w))).measurable) hf₁ hC₂
    ⟨C₃, fun x ↦ hC₃ (x + w)⟩ hC₁ hθ_nn hθ 0
  have hint : (∫ x, ‖(f₃ ∘ (id + fun _ : K ↦ w)) x‖ ^ 2 ∂(addHaarProb K)) =
      ∫ x, ‖f₃ x‖ ^ 2 ∂(addHaarProb K) :=
    integral_addHaarProb_add_right w (fun x ↦ ‖f₃ x‖ ^ 2)
  exact hbd.trans_eq (by rw [hint])

/-- **Trilinear uniformity bound (second argument)**: when `[MeasurableAdd₂ K]` holds,
`∀ x, φ₁ x + φ₂ x + φ₃ x = 0`, and `φ₁, φ₃` have finite-index ranges of index `≤ m₁, m₃`, any
bounded measurable `f₁, f₂, f₃ : K → ℂ` with `∀ χ, ‖haarFourierCoeff f₂ χ‖ ≤ θ` satisfy
`‖haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w‖ ≤ √(m₁ * m₃) * θ * ‖f₁‖_2 * ‖f₃‖_2`. -/
theorem norm_haarTrilinearAvg_le_second {φ₁ φ₂ φ₃ : K →ₜ+ K}
    (hsum : ∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0)
    [φ₁.toAddMonoidHom.range.FiniteIndex] [φ₃.toAddMonoidHom.range.FiniteIndex]
    {m₁ m₃ : ℕ} (hm₁ : φ₁.toAddMonoidHom.range.index ≤ m₁)
    (hm₃ : φ₃.toAddMonoidHom.range.index ≤ m₃)
    {f₁ f₂ f₃ : K → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    (hC₁ : ∃ C₁, ∀ x, ‖f₁ x‖ ≤ C₁) (hC₂ : ∃ C₂, ∀ x, ‖f₂ x‖ ≤ C₂)
    (hC₃ : ∃ C₃, ∀ x, ‖f₃ x‖ ≤ C₃) {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hθ : ∀ χ : PontryaginDual (Multiplicative K), ‖haarFourierCoeff f₂ χ‖ ≤ θ) (w : K) :
    ‖haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w‖ ≤
      Real.sqrt (m₁ * m₃) * θ *
        Real.sqrt (∫ x, ‖f₁ x‖ ^ 2 ∂(addHaarProb K)) *
        Real.sqrt (∫ x, ‖f₃ x‖ ^ 2 ∂(addHaarProb K)) := by
  let ψ₁ : K →ₜ+ K := -φ₁; let ψ₃ : K →ₜ+ K := -φ₃
  have hr1 : ψ₁.toAddMonoidHom.range = φ₁.toAddMonoidHom.range := by
    ext x; simp only [AddMonoidHom.mem_range, ContinuousAddMonoidHom.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨-y, ?_⟩
      change φ₁ (-y) = x
      rw [map_neg]
      exact hy
    · rintro ⟨y, hy⟩
      refine ⟨-y, ?_⟩
      change -(φ₁ (-y)) = x
      rw [map_neg, neg_neg]
      exact hy
  have hr3 : ψ₃.toAddMonoidHom.range = φ₃.toAddMonoidHom.range := by
    ext x; simp only [AddMonoidHom.mem_range, ContinuousAddMonoidHom.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨-y, ?_⟩
      change φ₃ (-y) = x
      rw [map_neg]
      exact hy
    · rintro ⟨y, hy⟩
      refine ⟨-y, ?_⟩
      change -(φ₃ (-y)) = x
      rw [map_neg, neg_neg]
      exact hy
  have _ : ψ₁.toAddMonoidHom.range.FiniteIndex := hr1 ▸ inferInstance
  have _ : ψ₃.toAddMonoidHom.range.FiniteIndex := hr3 ▸ inferInstance
  have hm₁' : ψ₁.toAddMonoidHom.range.index ≤ m₁ := by rw [hr1]; exact hm₁
  have hm₃' : ψ₃.toAddMonoidHom.range.index ≤ m₃ := by rw [hr3]; exact hm₃
  have heq : haarTrilinearAvg φ₁ φ₂ f₁ f₂ f₃ w =
      haarTrilinearAvg ψ₁ ψ₃ f₁ (fun x ↦ f₃ (x + w)) f₂ 0 := by
    rw [haarTrilinearAvg_def, haarTrilinearAvg_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [← integral_addHaarProb_sub_right (φ₁ t)
      (fun z ↦ f₁ (z + ψ₃ t) * f₃ (z - ψ₁ t + w) * f₂ (z + 0))]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    have h0 := hsum t
    have h1 : z - φ₁ t + ψ₃ t = z + φ₂ t := by
      change z - φ₁ t + (-φ₃ t) = z + φ₂ t
      have : -φ₁ t - φ₃ t = φ₂ t := by
        calc -φ₁ t - φ₃ t = (φ₁ t + φ₂ t + φ₃ t) - φ₁ t - φ₃ t := by rw [h0]; abel
          _ = φ₂ t := by abel
      calc z - φ₁ t + (-φ₃ t) = z + (-φ₁ t - φ₃ t) := by abel
        _ = z + φ₂ t := by rw [this]
    have h2 : z - φ₁ t - ψ₁ t + w = z + w := by
      change z - φ₁ t - (-φ₁ t) + w = z + w; abel
    rw [add_zero, h1, h2]; ring
  rw [heq]; rcases hC₃ with ⟨C₃, hC₃⟩
  have hbd := norm_haarTrilinearAvg_le_third ψ₁ ψ₃ hm₁' hm₃' hf₁
    (hf₃.comp (continuous_id.add (continuous_const (y := w))).measurable) hf₂ hC₁
    ⟨C₃, fun x ↦ hC₃ (x + w)⟩ hC₂ hθ_nn hθ 0
  have hint : (∫ x, ‖(f₃ ∘ (id + fun _ : K ↦ w)) x‖ ^ 2 ∂(addHaarProb K)) =
      ∫ x, ‖f₃ x‖ ^ 2 ∂(addHaarProb K) :=
    integral_addHaarProb_add_right w (fun x ↦ ‖f₃ x‖ ^ 2)
  exact hbd.trans_eq (by rw [hint])

/-- **Bohr stability from positivity at `0`**: whenever
`haarRealTrilinearAvg φ₁ φ₂ f f f 0 ≥ c > 0`, the set
`{w : K | 0 < haarRealTrilinearAvg φ₁ φ₂ f f f w}` contains a Bohr-`(k, η)` set whose rank and
radius depend only on `c`, `m₁`, and `m₂`. -/
theorem containsBohrSetOfRank_roth_integral_of_zero_pos
    (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
    [φ₂.toAddMonoidHom.range.FiniteIndex] {m₁ m₂ : ℕ}
    (hm₁ : φ₁.toAddMonoidHom.range.index ≤ m₁) (hm₂ : φ₂.toAddMonoidHom.range.index ≤ m₂)
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) (hc0 : c ≤ haarRealTrilinearAvg φ₁ φ₂ f f f 0) :
    ContainsBohrSetOfRank
      ⌊1 / (c / (4 * Real.sqrt ((m₁ : ℝ) * m₂))) ^ 2⌋₊
      (c / (2 * Real.sqrt ((m₁ : ℝ) * m₂)))
      {w : K | 0 < haarRealTrilinearAvg φ₁ φ₂ f f f w} := by
  have hm₁_pos : (0 : ℝ) < m₁ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le φ₁.toAddMonoidHom.range.index_pos hm₁)
  have hm₂_pos : (0 : ℝ) < m₂ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le φ₂.toAddMonoidHom.range.index_pos hm₂)
  let R := Real.sqrt ((m₁ : ℝ) * m₂)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos hm₁_pos hm₂_pos)
  let θ := c / (4 * R); have hθ_pos : 0 < θ := div_pos hc (mul_pos (by norm_num) hR_pos)
  let η := c / (2 * R); have hη_pos : 0 < η := div_pos hc (mul_pos two_pos hR_pos)
  have h2θ : 2 * θ = η := by simp only [θ, η]; ring
  let μ := addHaarProb K
  let fC : K → ℂ := fun x ↦ (f x : ℂ)
  have hfC_meas := Complex.continuous_ofReal.measurable.comp hf_meas
  have hfC_bd : ∀ x, ‖fC x‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2
  have hfC_lp : MemLp fC 2 μ :=
    MemLp.of_bound hfC_meas.aestronglyMeasurable 1 (Eventually.of_forall hfC_bd)
  let S := largeSpectrumFinset fC hfC_lp θ hθ_pos
  refine ⟨hη_pos, S,
    card_largeSpectrumFinset_le_natFloor hfC_lp hθ_pos (Eventually.of_forall hfC_bd),
    fun w hw ↦ ?_⟩
  rw [Set.mem_ofPred]
  let fw : K → ℂ := fun x ↦ fC (x + w) - fC x
  have hfw_meas : Measurable fw :=
    (hfC_meas.comp (continuous_id.add (continuous_const (y := w))).measurable).sub hfC_meas
  have hfw_bd : ∀ x, ‖fw x‖ ≤ 2 := fun x ↦
    (norm_sub_le _ _).trans (by linarith [hfC_bd (x + w), hfC_bd x])
  have hfw_coeff_bound : ∀ χ : PontryaginDual (Multiplicative K), ‖haarFourierCoeff fw χ‖ ≤ η :=
    fun χ ↦ by
      have hfw_c : haarFourierCoeff fw χ =
          ((χ (Multiplicative.ofAdd w) : ℂ) - 1) * haarFourierCoeff fC χ := by
        have hsmul : haarFourierCoeff ((-1 : ℂ) • fC) χ = (-1 : ℂ) * haarFourierCoeff fC χ := by
          rw [haarFourierCoeff_def, haarFourierCoeff_def, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; ring)
        have hshift_int : Integrable (fun x ↦ fC (w + x)) μ :=
          (hfC_lp.comp_measurePreserving (measurePreserving_add_left μ w)).integrable one_le_two
        rw [show fw = (fun x ↦ fC (w + x)) + ((-1 : ℂ) • fC) from by
            ext x; simp [fw, add_comm, sub_eq_add_neg],
          haarFourierCoeff_add hshift_int ((hfC_lp.integrable one_le_two).smul (-1)),
          haarFourierCoeff_translate_add, hsmul]; ring
      rw [hfw_c, norm_mul]
      by_cases hχ : χ ∈ S
      · have h1 := (mem_bohrSet.mp hw) χ hχ
        have h2 : ‖haarFourierCoeff fC χ‖ ≤ 1 :=
          (norm_haarFourierCoeff_le_integral_norm fC χ).trans
            ((integral_mono_ae (hfC_lp.integrable one_le_two).norm (integrable_const 1)
              (Eventually.of_forall hfC_bd)).trans_eq (by simp))
        exact (mul_le_mul h1.le h2 (norm_nonneg _) hη_pos.le).trans_eq (mul_one _)
      · have h1 : ‖(χ (Multiplicative.ofAdd w) : ℂ) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [Circle.norm_coe, norm_one]; norm_num)
        have h2 := not_le.mp ((mem_largeSpectrumFinset hfC_lp hθ_pos).not.mp hχ)
        exact (mul_le_mul h1 h2.le (norm_nonneg _) zero_le_two).trans_eq h2θ
  have hdiff_eq : ((haarRealTrilinearAvg φ₁ φ₂ f f f w -
      haarRealTrilinearAvg φ₁ φ₂ f f f 0 : ℝ) : ℂ) = haarTrilinearAvg φ₁ φ₂ fC fC fw 0 := by
    have hp_w : Integrable
        (fun t ↦ ∫ z, fC (z + φ₂ t) * fC (z - φ₁ t) * fC (z + w) ∂μ) μ :=
      (trilinear_prod_integrable hfC_meas hfC_meas hfC_meas hfC_bd hfC_bd hfC_bd φ₁ φ₂ w)
        |>.integral_prod_left
    have hp_0 : Integrable
        (fun t ↦ ∫ z, fC (z + φ₂ t) * fC (z - φ₁ t) * fC (z + 0) ∂μ) μ :=
      (trilinear_prod_integrable hfC_meas hfC_meas hfC_meas hfC_bd hfC_bd hfC_bd φ₁ φ₂ 0)
        |>.integral_prod_left
    rw [Complex.ofReal_sub, ofReal_haarRealTrilinearAvg, ofReal_haarRealTrilinearAvg,
      haarTrilinearAvg_def, haarTrilinearAvg_def, haarTrilinearAvg_def]
    change (∫ t, ∫ z, fC (z + φ₂ t) * fC (z - φ₁ t) * fC (z + w) ∂μ ∂μ) -
        (∫ t, ∫ z, fC (z + φ₂ t) * fC (z - φ₁ t) * fC (z + 0) ∂μ ∂μ) = _
    rw [← integral_sub hp_w hp_0]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    have hit : ∀ a : K, Integrable (fun z ↦ fC (z + φ₂ t) * fC (z - φ₁ t) * fC (z + a)) μ :=
      fun a ↦ (MemLp.of_bound
        (((hfC_meas.comp (continuous_id.add (continuous_const (y := φ₂ t))).measurable).mul
          (hfC_meas.comp (continuous_id.sub (continuous_const (y := φ₁ t))).measurable)).mul
          (hfC_meas.comp (continuous_id.add
            (continuous_const (y := a))).measurable)).aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ by
          change ‖fC (z + φ₂ t) * fC (z - φ₁ t) * fC (z + a)‖ ≤ 1
          rw [norm_mul, norm_mul]
          have h12 : ‖fC (z + φ₂ t)‖ * ‖fC (z - φ₁ t)‖ ≤ 1 := by
            simpa only [mul_one] using mul_le_mul (hfC_bd _) (hfC_bd _) (norm_nonneg _) zero_le_one
          simpa only [mul_one] using
            mul_le_mul h12 (hfC_bd _) (norm_nonneg _) zero_le_one)).integrable one_le_two
    rw [← integral_sub (hit w) (hit 0)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only [fw]; rw [add_zero]; ring
  have hnorm_le : |haarRealTrilinearAvg φ₁ φ₂ f f f w - haarRealTrilinearAvg φ₁ φ₂ f f f 0| ≤
      c / 2 := by
    have hL2 : Real.sqrt (∫ x, ‖fC x‖ ^ 2 ∂μ) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt <| (integral_mono_ae (hfC_lp.integrable_norm_pow (by norm_num))
        (integrable_const (1 : ℝ)) (Eventually.of_forall fun x ↦ by
          simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hfC_bd x) 2)).trans_eq
        (by simp)
    have hbd := norm_haarTrilinearAvg_le_third φ₁ φ₂ hm₁ hm₂ hfC_meas hfC_meas hfw_meas
      ⟨1, hfC_bd⟩ ⟨1, hfC_bd⟩ ⟨2, hfw_bd⟩ hη_pos.le hfw_coeff_bound 0
    have hbd' : ‖haarTrilinearAvg φ₁ φ₂ fC fC fw 0‖ ≤ R * η := calc
      ‖haarTrilinearAvg φ₁ φ₂ fC fC fw 0‖
          ≤ R * η * Real.sqrt (∫ x, ‖fC x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖fC x‖ ^ 2 ∂μ) := hbd
      _ ≤ R * η * 1 * 1 := by gcongr
      _ = R * η := by ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_eq]
    exact hbd'.trans_eq (by simp only [η]; field_simp [hR_pos.ne'])
  linarith [(abs_le.mp hnorm_le).1]

end TrilinearUniformity

end TopologicalAddGroup

end
