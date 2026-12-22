module

public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Mercer Trace Identity, Kernel Composition Bounds, and Compact-Interval Specializations

On a compact metric space `X` equipped with a finite open-positive Borel measure `μ`, this module
connects finite-matrix positive semidefiniteness of continuous symmetric kernels `K : C(X × X, ℝ)`
to trace-class operator theory on `Lp ℝ 2 μ` (building on
`PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace`):

1. **Finite-matrix positive semidefiniteness iff operator positivity**:
   for symmetric `K : C(X × X, ℝ)`, every finite evaluation matrix `(K (x_i, x_j))_{i, j}` is
   positive semidefinite if and only if `hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` is a
   positive operator on `Lp ℝ 2 μ`.
2. **Mercer diagonal trace theorem and rank-`k` truncation**:
   when `K` is continuous and positive semidefinite, its integral operator `T_K` is trace-class
   (`T_K.nuclearENorm < ⊤`) with operator trace and nuclear norm equal to the diagonal integral
   `∫ x, K (x, x) ∂μ`, bounding `‖K.toLp 2 (μ.prod μ) ℝ‖ ≤ ∫ x, K (x, x) ∂μ` and yielding rank-`≤ k`
   approximations with Hilbert–Schmidt error at most `(1 / (2 * Real.sqrt k)) * ∫ x, K (x, x) ∂μ`.
3. **Kernel composition trace bounds and `Set.Icc a b` specializations**:
   for continuous `K, V : C(X × X, ℝ)` with `V` positive semidefinite,
   `|∫ x, ∫ z, K (x, z) * V (z, x) ∂μ ∂μ| ≤ ‖T_K‖ * ∫ x, V (x, x) ∂μ` (and the integral is
   nonnegative when `K` is also positive semidefinite). For `a < b`, equipping `Set.Icc a b` with
   the canonical Lebesgue subtype measure `Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume`
   gives `IsFiniteMeasure`, `IsOpenPosMeasure`, set-integral and interval-integral bridges, full
   Mercer specializations, and concrete positive/negative/sharpness witnesses on `[0, 1]`.

## Main declarations

- `MeasureTheory.posSemidef_of_isPositive_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.isPositive_hilbertSchmidtIntegralCLM_of_posSemidef`,
  `MeasureTheory.forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.mercer_nuclearENorm_lt_top_and_operatorTrace_eq`,
  `MeasureTheory.nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef`,
  `MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag`,
  `MeasureTheory.nuclearENorm_toReal_hilbertSchmidtIntegralCLM_eq_integral_diag`,
  `MeasureTheory.norm_toLp_le_integral_diag_of_posSemidef`,
  `MeasureTheory.exists_rank_le_hilbertSchmidtNorm_sub_le_integral_diag`,
  `MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM_continuousMap`,
  `MeasureTheory.abs_integral_kernel_comp_diag_le`,
  `MeasureTheory.integral_kernel_comp_diag_nonneg`.
- `MeasureTheory.instIsFiniteMeasureComapSubtypeIcc`,
  `MeasureTheory.measureReal_comap_subtype_Icc_univ`,
  `MeasureTheory.isOpenPosMeasure_comap_subtype_Icc`,
  `MeasureTheory.integral_comap_subtype_Icc_eq_setIntegral`,
  `MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral`,
  `MeasureTheory.forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM_Icc`,
  `MeasureTheory.mercer_nuclearENorm_lt_top_and_operatorTrace_eq_Icc`,
  `MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_eq_intervalIntegral`,
  `MeasureTheory.exists_rank_le_hilbertSchmidtNorm_sub_le_Icc`,
  `MeasureTheory.exists_rank_le_hilbertSchmidtNorm_sub_le_intervalIntegral`,
  `MeasureTheory.abs_integral_kernel_comp_diag_le_Icc`,
  `MeasureTheory.abs_intervalIntegral_kernel_comp_diag_le`,
  `MeasureTheory.instNontrivialLpComapIccZeroOne`,
  `MeasureTheory.mercer_const_one_witness_Icc_zero_one`,
  `MeasureTheory.not_posSemidef_const_neg_one_Icc_zero_one`,
  `MeasureTheory.not_isOpenPosMeasure_comap_subtype_Icc_self`.

## References

* Jennifer Zvonek, Andrew Horning, Alex Townsend, *ContHutch++: Stochastic trace estimation for
  implicit integral operators*, arXiv:2311.07035 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace MeasureTheory

/-! ### Mercer trace theorem and kernel composition bounds on compact metric spaces -/

section MercerTrace

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem inner_hilbertSchmidtIntegralCLM_toLp (K : C(X × X, ℝ)) (u v : Lp ℝ 2 μ) :
    ⟪v, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u⟫_ℝ =
      ∫ p : X × X, v p.1 * K p * u p.2 ∂(μ.prod μ) := by
  rw [inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with p hp
  rw [hp, conj_trivial]

private theorem continuousMap_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem measureReal_pos_of_ne_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {s : Set α} (hs : ν s ≠ 0) : 0 < ν.real s :=
  lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top ν s)).2 hs))

private theorem measure_eq_zero_of_measureReal_le_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {s : Set α} (hs : ν.real s ≤ 0) : ν s = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top ν s)).1 (le_antisymm hs measureReal_nonneg)

private theorem isSelfAdjoint_hilbertSchmidtIntegralCLM_toLp_of_symm {K : C(X × X, ℝ)}
    (hK_symm : ∀ x y, K (x, y) = K (y, x)) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)) := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq (adjointKernelL2_eq_iff.2 ?_)
  filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with p hp hpswap
  change starRingEnd ℝ ((K.toLp 2 (μ.prod μ) ℝ) p.swap) = (K.toLp 2 (μ.prod μ) ℝ) p
  have hpswap' : (K.toLp 2 (μ.prod μ) ℝ) p.swap = K p.swap := hpswap
  rw [hpswap', hp, conj_trivial, Prod.swap, hK_symm]

private theorem exists_measurable_partition_diam_lt (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → Set Y),
      (∀ k, MeasurableSet (E k)) ∧ Pairwise (Disjoint on E) ∧ (⋃ k, E k) = Set.univ ∧
      ∀ k, ∀ y ∈ E k, ∀ y' ∈ E k, dist y y' < δ := by
  obtain ⟨t, ht_univ⟩ := CompactSpace.elim_nhds_subcover (fun x : Y ↦ Metric.ball x (δ / 2))
    fun x ↦ Metric.ball_mem_nhds x (half_pos hδ)
  let e : t ≃ Fin t.card := t.equivFin
  let B : Fin t.card → Set Y := fun k ↦ Metric.ball (e.symm k : Y) (δ / 2)
  let E : Fin t.card → Set Y := disjointed B
  refine ⟨t.card, E, fun k ↦ ?_, disjoint_disjointed B, ?_, fun k y hy y' hy' ↦ ?_⟩
  · dsimp only [E]; rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter
      (MeasurableSet.biInter (Set.to_countable _) fun _ _ ↦ measurableSet_ball.compl)
  · rw [iUnion_disjointed]; ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ (⊤ : Set Y) := trivial
    rw [← ht_univ, Set.mem_iUnion₂] at hx; obtain ⟨c, hc, hxc⟩ := hx
    exact ⟨e ⟨c, hc⟩, by simpa [B] using hxc⟩
  · have hyB := Metric.mem_ball.1 (disjointed_subset B k hy)
    have hy'B := Metric.mem_ball.1 (disjointed_subset B k hy')
    calc dist y y' ≤ dist y (e.symm k : Y) + dist (e.symm k : Y) y' := dist_triangle _ _ _
      _ = dist y (e.symm k : Y) + dist y' (e.symm k : Y) := by rw [dist_comm (e.symm k : Y) y']
      _ < δ / 2 + δ / 2 := add_lt_add hyB hy'B
      _ = δ := add_halves δ

private theorem inner_indicatorConstLp_hilbertSchmidt_toLp (K : C(X × X, ℝ))
    {s₁ s₂ : Set X} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) (c₁ c₂ : ℝ) :
    ⟪indicatorConstLp 2 hs₁ (measure_ne_top μ s₁) c₁,
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
        (indicatorConstLp 2 hs₂ (measure_ne_top μ s₂) c₂)⟫_ℝ =
      c₁ * c₂ * ∫ p in s₁ ×ˢ s₂, K p ∂(μ.prod μ) := by
  rw [inner_hilbertSchmidtIntegralCLM_toLp]
  have hae1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs₁) (hμs := measure_ne_top μ s₁) (c := c₁))
  have hae2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs₂) (hμs := measure_ne_top μ s₂) (c := c₂))
  have hint_eq : (∫ p : X × X,
      indicatorConstLp 2 hs₁ (measure_ne_top μ s₁) c₁ p.1 * K p *
        indicatorConstLp 2 hs₂ (measure_ne_top μ s₂) c₂ p.2 ∂(μ.prod μ)) =
      ∫ p : X × X, (s₁ ×ˢ s₂).indicator (fun q ↦ c₁ * c₂ * K q) p ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2] with p hp1 hp2
    dsimp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2]
    by_cases h1 : p.1 ∈ s₁ <;> by_cases h2 : p.2 ∈ s₂
    · have hp_mem : p ∈ s₁ ×ˢ s₂ := ⟨h1, h2⟩
      simp only [h1, h2, hp_mem, Set.indicator_of_mem]; ring
    · have hp_not : p ∉ s₁ ×ˢ s₂ := fun h ↦ h2 h.2; simp [h1, h2, hp_not]
    · have hp_not : p ∉ s₁ ×ˢ s₂ := fun h ↦ h1 h.1; simp [h1, h2, hp_not]
    · have hp_not : p ∉ s₁ ×ˢ s₂ := fun h ↦ h1 h.1; simp [h1, h2, hp_not]
  rw [hint_eq, integral_indicator (hs₁.prod hs₂), integral_const_mul]

/-- If `hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` is positive and `μ` is open-positive,
then every finite evaluation matrix `(K (x_i, x_j))_{i, j}` is positive semidefinite. -/
theorem posSemidef_of_isPositive_hilbertSchmidtIntegralCLM [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK_symm : ∀ x y, K (x, y) = K (y, x))
    (hpos : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive)
    (n : ℕ) (x : Fin n → X) :
    (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j; simp [Matrix.conjTranspose_apply, hK_symm]
  have hquad_eq : star c ⬝ᵥ ((Matrix.of fun i j ↦ K (x i, x j)) *ᵥ c) =
      ∑ i, ∑ j, c i * c j * K (x i, x j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad_eq]
  suffices h_le : -(∑ i, ∑ j, c i * c j * K (x i, x j)) ≤ 0 by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set S : ℝ := ∑ i : Fin n, |c i|
  have hS_pos : 0 < S ^ 2 + 1 := by positivity
  obtain ⟨r, hr_pos, hr_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / (S ^ 2 + 1))
    (div_pos hε hS_pos)
  let b (i : Fin n) : Lp ℝ 2 μ :=
    indicatorConstLp 2 measurableSet_ball (measure_ne_top μ (Metric.ball (x i) r))
      (c i / μ.real (Metric.ball (x i) r))
  have hu_pos : 0 ≤ ∑ i, ∑ j, ⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ := by
    have h0 := hpos.inner_nonneg_right (∑ i : Fin n, b i)
    rw [map_sum, sum_inner] at h0
    simpa only [inner_sum] using h0
  have hball_pos (i : Fin n) : 0 < μ.real (Metric.ball (x i) r) :=
    measureReal_pos_of_ne_zero
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.2 hr_pos)).ne'
  have hterm_diff (i j : Fin n) :
      ⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ -
        c i * c j * K (x i, x j) ≤ |c i| * |c j| * (ε / (S ^ 2 + 1)) := by
    let B_ij : Set (X × X) := Metric.ball (x i) r ×ˢ Metric.ball (x j) r
    have hB_real : (μ.prod μ).real B_ij =
        μ.real (Metric.ball (x i) r) * μ.real (Metric.ball (x j) r) := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
    have hB_pos : 0 < (μ.prod μ).real B_ij := hB_real ▸ mul_pos (hball_pos i) (hball_pos j)
    have hK_int : IntegrableOn K B_ij (μ.prod μ) := (continuousMap_integrable K).integrableOn
    have hrewrite :
        ⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ -
          c i * c j * K (x i, x j) =
        ((c i * c j) / (μ.prod μ).real B_ij) *
          ∫ p in B_ij, (K p - K (x i, x j)) ∂(μ.prod μ) := by
      rw [inner_indicatorConstLp_hilbertSchmidt_toLp,
        integral_sub hK_int (integrableOn_const (measure_ne_top _ _)),
        setIntegral_const, smul_eq_mul, hB_real]
      change _ * ∫ p in B_ij, K p ∂(μ.prod μ) - _ = _
      have h1 := (hball_pos i).ne'; have h2 := (hball_pos j).ne'; field_simp
    have hint_abs : |∫ p in B_ij, (K p - K (x i, x j)) ∂(μ.prod μ)| ≤
        (μ.prod μ).real B_ij * (ε / (S ^ 2 + 1)) := by
      calc |∫ p in B_ij, (K p - K (x i, x j)) ∂(μ.prod μ)|
          = ‖∫ p in B_ij, (K p - K (x i, x j)) ∂(μ.prod μ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p in B_ij, ‖K p - K (x i, x j)‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in B_ij, (ε / (S ^ 2 + 1)) ∂(μ.prod μ) :=
            setIntegral_mono_on (hK_int.sub (integrableOn_const (measure_ne_top _ _))).norm
              (integrableOn_const (measure_ne_top _ _)) (measurableSet_ball.prod measurableSet_ball)
              fun p hp ↦ by
                have hp_dist : dist p (x i, x j) < r := by
                  rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.1 hp.1) (Metric.mem_ball.1 hp.2)
                rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hr_uc hp_dist).le
        _ = (μ.prod μ).real B_ij * (ε / (S ^ 2 + 1)) := by rw [setIntegral_const, smul_eq_mul]
    calc ⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ -
          c i * c j * K (x i, x j)
        ≤ |⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ -
            c i * c j * K (x i, x j)| := le_abs_self _
      _ = (|c i| * |c j| / (μ.prod μ).real B_ij) *
            |∫ p in B_ij, (K p - K (x i, x j)) ∂(μ.prod μ)| := by
          rw [hrewrite, abs_mul, abs_div, abs_mul, abs_of_pos hB_pos]
      _ ≤ (|c i| * |c j| / (μ.prod μ).real B_ij) * ((μ.prod μ).real B_ij * (ε / (S ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hint_abs (by positivity)
      _ = |c i| * |c j| * (ε / (S ^ 2 + 1)) := by have hne := hB_pos.ne'; field_simp
  have hsum_diff :
      (∑ i, ∑ j, ⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ) -
        ∑ i, ∑ j, c i * c j * K (x i, x j) ≤ S ^ 2 * (ε / (S ^ 2 + 1)) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i, ((∑ j, ⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ) -
            ∑ j, c i * c j * K (x i, x j))
        = ∑ i, ∑ j, (⟪b i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b j)⟫_ℝ -
            c i * c j * K (x i, x j)) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ i, ∑ j, |c i| * |c j| * (ε / (S ^ 2 + 1)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_diff i j
      _ = S ^ 2 * (ε / (S ^ 2 + 1)) := by
          have hsq : S ^ 2 = ∑ i, ∑ j, |c i| * |c j| := by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          rw [hsq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hS : S ^ 2 * (ε / (S ^ 2 + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hS_pos]; nlinarith
  linarith

/-- If every finite evaluation matrix `(K (x_i, x_j))_{i, j}` of a continuous kernel
`K : C(X × X, ℝ)` is positive semidefinite, then `hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)`
is a positive operator on `Lp ℝ 2 μ`. -/
theorem isPositive_hilbertSchmidtIntegralCLM_of_posSemidef {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive := by
  have hK_symm : ∀ x y, K (x, y) = K (y, x) := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![x, y]).1 1) 0
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_hilbertSchmidtIntegralCLM_toLp_of_symm hK_symm, fun u ↦ ?_⟩
  rw [real_inner_comm]
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hu_int : Integrable u μ := (Lp.memLp u).integrable one_le_two
    have hu_norm_int : Integrable (fun x ↦ |u x|) μ := by simpa using hu_int.norm
    suffices hneg : -⟪u, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u⟫_ℝ ≤ 0 by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set I : ℝ := ∫ x, |u x| ∂μ
    have hI_pos : 0 < I ^ 2 + 1 := by positivity
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / (I ^ 2 + 1))
      (div_pos hε hI_pos)
    obtain ⟨m, E, hE_meas, hE_disj, hE_univ, hE_diam⟩ :=
      exists_measurable_partition_diam_lt X hδ_pos
    classical
    let pt (k : Fin m) : X := if hk : (E k).Nonempty then hk.choose else x₀
    let w (k : Fin m) : ℝ := ∫ x in E k, u x ∂μ
    have hmat_nonneg : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, w j * w k * K (pt j, pt k) := by
      have h0 := (hK_psd m pt).dotProduct_mulVec_nonneg w
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        conj_trivial, Finset.mul_sum] at h0
      refine h0.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    let C (p : Fin m × Fin m) : Set (X × X) := E p.1 ×ˢ E p.2
    have hcell_pair : Pairwise (Disjoint on C) := by
      rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hne
      dsimp only [Function.onFun, C]; rw [Set.disjoint_prod]
      by_cases hj : j₁ = j₂
      · subst hj; exact Or.inr (hE_disj fun hk ↦ hne (Prod.ext rfl hk))
      · exact Or.inl (hE_disj hj)
    have hcell_univ : (⋃ p : Fin m × Fin m, C p) = Set.univ := by
      ext ⟨x, y⟩; simp only [C, Set.mem_iUnion, Set.mem_prod, Prod.exists, Set.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hE_univ.symm ▸ Set.mem_univ x)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hE_univ.symm ▸ Set.mem_univ y)
      exact ⟨j, k, hj, hk⟩
    have hprod_int : Integrable (fun p : X × X ↦ u p.1 * K p * u p.2) (μ.prod μ) :=
      (memLp_one_iff_integrable.1
        ((K.memLp (p := 2) (μ := μ.prod μ) ℝ).mul ((Lp.memLp u).mul_prod (Lp.memLp u)))).congr
        (.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)
    have hnorm_prod_int : Integrable (fun p : X × X ↦ |u p.1| * |u p.2|) (μ.prod μ) :=
      hu_norm_int.mul_prod hu_norm_int
    have hinner_decomp :
        ⟪u, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u⟫_ℝ =
          ∑ j : Fin m, ∑ k : Fin m, ∫ p in E j ×ˢ E k, u p.1 * K p * u p.2 ∂(μ.prod μ) := by
      rw [inner_hilbertSchmidtIntegralCLM_toLp, ← setIntegral_univ, ← hcell_univ,
        integral_iUnion_fintype (fun p : Fin m × Fin m ↦ (hE_meas p.1).prod (hE_meas p.2))
          hcell_pair (fun _ ↦ hprod_int.integrableOn), Fintype.sum_prod_type]
    have hw_prod (j k : Fin m) :
        w j * w k * K (pt j, pt k) =
          ∫ p in E j ×ˢ E k, u p.1 * K (pt j, pt k) * u p.2 ∂(μ.prod μ) := by
      have h1 : (fun p : X × X ↦ u p.1 * K (pt j, pt k) * u p.2) =
          fun p ↦ (K (pt j, pt k) * u p.1) * u p.2 := by ext p; ring
      rw [h1, setIntegral_prod_mul (fun x ↦ K (pt j, pt k) * u x) (fun y ↦ u y),
        integral_const_mul]
      simp only [w]; ring
    have hcell_bound (j k : Fin m) :
        w j * w k * K (pt j, pt k) - ∫ p in E j ×ˢ E k, u p.1 * K p * u p.2 ∂(μ.prod μ) ≤
          (ε / (I ^ 2 + 1)) * ∫ p in E j ×ˢ E k, |u p.1| * |u p.2| ∂(μ.prod μ) := by
      rcases (E j).eq_empty_or_nonempty with hj0 | hj_ne
      · simp [w, hj0]
      rcases (E k).eq_empty_or_nonempty with hk0 | hk_ne
      · simp [w, hk0]
      have hpt_j : pt j ∈ E j := by simp only [pt, dite_eq_left hj_ne]; exact hj_ne.choose_spec
      have hpt_k : pt k ∈ E k := by simp only [pt, dite_eq_left hk_ne]; exact hk_ne.choose_spec
      have hconst_int : IntegrableOn (fun p : X × X ↦ u p.1 * K (pt j, pt k) * u p.2)
          (E j ×ˢ E k) (μ.prod μ) := by
        have h1 : (fun p : X × X ↦ u p.1 * K (pt j, pt k) * u p.2) =
            fun p ↦ K (pt j, pt k) * (u p.1 * u p.2) := by ext p; ring
        rw [h1]; exact ((hu_int.mul_prod hu_int).const_mul _).integrableOn
      rw [hw_prod, ← integral_sub hconst_int hprod_int.integrableOn, ← integral_const_mul]
      calc ∫ p in E j ×ˢ E k,
              (u p.1 * K (pt j, pt k) * u p.2 - u p.1 * K p * u p.2) ∂(μ.prod μ)
          ≤ ‖∫ p in E j ×ˢ E k,
              (u p.1 * K (pt j, pt k) * u p.2 - u p.1 * K p * u p.2) ∂(μ.prod μ)‖ :=
            (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
        _ ≤ ∫ p in E j ×ˢ E k,
              ‖u p.1 * K (pt j, pt k) * u p.2 - u p.1 * K p * u p.2‖ ∂(μ.prod μ) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p in E j ×ˢ E k, (ε / (I ^ 2 + 1)) * (|u p.1| * |u p.2|) ∂(μ.prod μ) := by
            refine setIntegral_mono_on (hconst_int.sub hprod_int.integrableOn).norm
              (hnorm_prod_int.const_mul _).integrableOn ((hE_meas j).prod (hE_meas k)) fun p hp ↦ ?_
            have hp_dist : dist (pt j, pt k) p < δ := by
              rw [Prod.dist_eq]
              exact max_lt (hE_diam j (pt j) hpt_j p.1 hp.1) (hE_diam k (pt k) hpt_k p.2 hp.2)
            have hK_diff : |K (pt j, pt k) - K p| ≤ ε / (I ^ 2 + 1) := by
              rw [← Real.dist_eq]; exact (hδ_uc hp_dist).le
            rw [Real.norm_eq_abs, show u p.1 * K (pt j, pt k) * u p.2 - u p.1 * K p * u p.2 =
              (K (pt j, pt k) - K p) * (u p.1 * u p.2) by ring, abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right hK_diff (by positivity)
    have hnorm_total :
        (∑ j : Fin m, ∑ k : Fin m, ∫ p in E j ×ˢ E k, |u p.1| * |u p.2| ∂(μ.prod μ)) = I ^ 2 := by
      have hpair : (∑ j : Fin m, ∑ k : Fin m, ∫ p in E j ×ˢ E k, |u p.1| * |u p.2| ∂(μ.prod μ)) =
          ∑ p : Fin m × Fin m, ∫ q in C p, |u q.1| * |u q.2| ∂(μ.prod μ) :=
        (Fintype.sum_prod_type fun p : Fin m × Fin m ↦
          ∫ q in C p, |u q.1| * |u q.2| ∂(μ.prod μ)).symm
      rw [hpair, ← integral_iUnion_fintype
          (fun p : Fin m × Fin m ↦ (hE_meas p.1).prod (hE_meas p.2))
          hcell_pair (fun _ ↦ hnorm_prod_int.integrableOn),
        hcell_univ, setIntegral_univ, integral_prod_mul (fun x ↦ |u x|) (fun y ↦ |u y|)]
      simp [I, sq]
    have hsum_diff :
        (∑ j : Fin m, ∑ k : Fin m, w j * w k * K (pt j, pt k)) -
          ⟪u, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u⟫_ℝ ≤
          (ε / (I ^ 2 + 1)) * I ^ 2 := by
      rw [hinner_decomp, ← Finset.sum_sub_distrib]
      calc ∑ j, ((∑ k, w j * w k * K (pt j, pt k)) -
              ∑ k, ∫ p in E j ×ˢ E k, u p.1 * K p * u p.2 ∂(μ.prod μ))
          = ∑ j, ∑ k, (w j * w k * K (pt j, pt k) -
              ∫ p in E j ×ˢ E k, u p.1 * K p * u p.2 ∂(μ.prod μ)) :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ j, ∑ k, (ε / (I ^ 2 + 1)) * ∫ p in E j ×ˢ E k, |u p.1| * |u p.2| ∂(μ.prod μ) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcell_bound j k
        _ = (ε / (I ^ 2 + 1)) * I ^ 2 := by simp_rw [← Finset.mul_sum]; rw [hnorm_total]
    have hI_le : (ε / (I ^ 2 + 1)) * I ^ 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hI_pos]; nlinarith
    linarith
  · have hEmptyP : IsEmpty (X × X) := ⟨fun p ↦ (not_nonempty_iff.1 hne).false p.1⟩
    rw [inner_hilbertSchmidtIntegralCLM_toLp, integral_of_isEmpty]

/-- **Finite-matrix positive semidefiniteness iff operator positivity**: on a compact metric space
`X` equipped with a finite open-positive Borel measure `μ`, a continuous symmetric kernel
`K : C(X × X, ℝ)` is positive semidefinite on all finite point configurations if and only if
`hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` is positive on `Lp ℝ 2 μ`. -/
theorem forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK_symm : ∀ x y, K (x, y) = K (y, x)) :
    (∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) ↔
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive :=
  ⟨isPositive_hilbertSchmidtIntegralCLM_of_posSemidef,
    posSemidef_of_isPositive_hilbertSchmidtIntegralCLM hK_symm⟩

private theorem continuous_integral_kernel_mul (K : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
    Continuous (fun x : X ↦ ∫ y : X, K (x, y) * u y ∂μ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hu_int : Integrable (fun y : X ↦ |u y|) μ := by
    simpa using ((Lp.memLp u).integrable one_le_two).norm
  set I : ℝ := ∫ y : X, |u y| ∂μ
  have hI_pos : 0 < I + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / (I + 1)) (div_pos hε hI_pos)
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  have hint_x (z : X) : Integrable (fun y : X ↦ K (z, y) * u y) μ :=
    memLp_one_iff_integrable.1 (((⟨fun y ↦ K (z, y),
      K.continuous.comp (Continuous.prodMk_right z)⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul
      (Lp.memLp u))
  rw [Real.dist_eq, ← integral_sub (hint_x x') (hint_x x)]
  calc |∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂μ|
      = ‖∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : X, ‖K (x', y) * u y - K (x, y) * u y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : X, (ε / (I + 1)) * |u y| ∂μ := by
        refine integral_mono ((hint_x x').sub (hint_x x)).norm (hu_int.const_mul _) fun y ↦ ?_
        have hp : dist (x', y) (x, y) < δ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt hx' hδ_pos
        have hK : |K (x', y) - K (x, y)| ≤ ε / (I + 1) := (Real.dist_eq _ _ ▸ hδ_uc hp).le
        rw [Real.norm_eq_abs, show K (x', y) * u y - K (x, y) * u y =
          (K (x', y) - K (x, y)) * u y by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    _ = (ε / (I + 1)) * I := integral_const_mul _ _
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hI_pos]; linarith

private theorem hilbertSchmidtIntegralCLM_rankOne_continuousMap (φ ψ : C(X, ℝ)) (u : Lp ℝ 2 μ) :
    hilbertSchmidtIntegralCLM
        ((⟨fun p : X × X ↦ φ p.1 * ψ p.2,
          (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩ :
          C(X × X, ℝ)).toLp 2 (μ.prod μ) ℝ) u =
      ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ • φ.toLp 2 μ ℝ := by
  set P : C(X × X, ℝ) := ⟨fun p : X × X ↦ φ p.1 * ψ p.2,
    (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩
  have hinner : ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ = ∫ y : X, ψ y * u y ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (P.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    Lp.coeFn_smul (⟪ψ.toLp 2 μ ℝ, u⟫_ℝ) (φ.toLp 2 μ ℝ),
    φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx hsmul hφ
  have hint : (∫ y : X, (P.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) =
      ∫ y : X, φ x * (ψ y * u y) ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hx] with y hy
    rw [hy]; dsimp only [P, ContinuousMap.coe_mk]; ring
  rw [hint, integral_const_mul, hsmul, Pi.smul_apply, hφ, smul_eq_mul, hinner, mul_comm]

private theorem sum_eigenvalue_le_integral_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_symm : ∀ x y, K (x, y) = K (y, x))
    (hTK_pos : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive)
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    (hnu_nn : ∀ i, 0 ≤ nu i) (g : Finset ι) :
    (∑ i ∈ g, nu i) ≤ ∫ x, K (x, x) ∂μ := by
  classical
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  let φ (i : {i : ι // 0 < nu i}) : C(X, ℝ) :=
    ⟨fun x ↦ (nu i.val)⁻¹ * ∫ y, K (x, y) * (e i.val) y ∂μ,
      continuous_const.mul (continuous_integral_kernel_mul K (e i.val))⟩
  have hφ_toLp (i : {i : ι // 0 < nu i}) : (φ i).toLp 2 μ ℝ = e i.val := by
    have h1 : (φ i).toLp 2 μ ℝ = (nu i.val)⁻¹ • T_K (e i.val) := by
      refine Lp.ext ?_
      filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
        Lp.coeFn_smul (nu i.val)⁻¹ (T_K (e i.val)), coeFn_hilbertSchmidtIntegralCLM K_Lp (e i.val),
        Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
        with x hφx hsmul hTKx hKx
      rw [hφx, hsmul, Pi.smul_apply, hTKx, smul_eq_mul]; dsimp only [φ, ContinuousMap.coe_mk]
      congr 1; refine integral_congr_ae ?_; filter_upwards [hKx] with y hy; rw [hy]
    rw [h1, hTe i.val, smul_smul, inv_mul_cancel₀ i.property.ne', one_smul]
  have hφ_sq_int (i : {i : ι // 0 < nu i}) : ∫ x, (φ i x) ^ 2 ∂μ = 1 := by
    have he_norm : ‖(φ i).toLp 2 μ ℝ‖ ^ 2 = 1 := by rw [hφ_toLp i, e.orthonormal.1 i.val, one_pow]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def] at he_norm
    rw [← he_norm]; refine integral_congr_ae ?_
    filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
    continuousMap_integrable
      ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
  let f : Finset {i : ι // 0 < nu i} := g.subtype fun i ↦ 0 < nu i
  have hsum_eq : ∑ i ∈ g, nu i = ∑ j ∈ f, nu j.val := by
    rw [Finset.sum_subtype_eq_sum_filter]; symm
    refine Finset.sum_subset (Finset.filter_subset _ g) fun i hig hnot ↦ ?_
    simp only [Finset.mem_filter, hig, true_and, not_lt] at hnot
    exact le_antisymm hnot (hnu_nn i)
  rw [hsum_eq]
  let P_i (i : {i : ι // 0 < nu i}) : C(X × X, ℝ) :=
    ⟨fun p ↦ φ i p.1 * φ i p.2,
      ((φ i).continuous.comp continuous_fst).mul ((φ i).continuous.comp continuous_snd)⟩
  let R_f : C(X × X, ℝ) := K - ∑ i ∈ f, nu i.val • P_i i
  have hRf_symm (x y : X) : R_f (x, y) = R_f (y, x) := by
    simp only [R_f, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, P_i, ContinuousMap.coe_mk, hK_symm x y]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hTR_apply (u : Lp ℝ 2 μ) :
      hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ) u =
        T_K u - ∑ i ∈ f, (nu i.val * ⟪e i.val, u⟫_ℝ) • e i.val := by
    simp only [R_f, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hilbertSchmidtIntegralCLM_rankOne_continuousMap, hφ_toLp i, smul_smul]
  have hTR_pos : (hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ)).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨isSelfAdjoint_hilbertSchmidtIntegralCLM_toLp_of_symm hRf_symm, fun u ↦ ?_⟩
    rw [real_inner_comm, hTR_apply]
    let u_proj : Lp ℝ 2 μ := ∑ i ∈ f, ⟪e i.val, u⟫_ℝ • e i.val
    let u_rem : Lp ℝ 2 μ := u - u_proj
    have hu_rem_orth (i : {i : ι // 0 < nu i}) (hi : i ∈ f) : ⟪e i.val, u_rem⟫_ℝ = 0 := by
      simp only [u_rem, u_proj, inner_sub_right, inner_sum, inner_smul_right]
      have hterm (j : {i : ι // 0 < nu i}) :
          ⟪e j.val, u⟫_ℝ * ⟪e i.val, e j.val⟫_ℝ = if j = i then ⟪e i.val, u⟫_ℝ else 0 := by
        by_cases hji : j = i
        · subst hji; simp [e.orthonormal.1]
        · simp [hji, e.orthonormal.inner_eq_zero fun h ↦ hji (Subtype.ext h.symm)]
      simp_rw [hterm, Finset.sum_ite_eq' f i]; simp [hi]
    have hTK_proj : T_K u_proj = ∑ i ∈ f, (nu i.val * ⟪e i.val, u⟫_ℝ) • e i.val := by
      simp only [u_proj, map_sum, map_smul, hTe, smul_smul, mul_comm]
    have hproj_orth_TK : ⟪u_proj, T_K u_rem⟫_ℝ = 0 := by
      refine (hTK_pos.isSymmetric u_proj u_rem).symm.trans ?_
      change ⟪T_K u_proj, u_rem⟫_ℝ = 0; rw [hTK_proj, sum_inner]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [inner_smul_left, conj_trivial, hu_rem_orth i hi, mul_zero]
    rw [← hTK_proj, ← map_sub]; nth_rw 1 [(sub_add_cancel u u_proj).symm]
    rw [inner_add_left, add_comm ⟪u_rem, _⟫_ℝ, hproj_orth_TK, zero_add]
    exact hTK_pos.inner_nonneg_right u_rem
  have hRf_diag_nn (x : X) : 0 ≤ R_f (x, x) := by
    simpa [dotProduct, Matrix.mulVec] using (posSemidef_of_isPositive_hilbertSchmidtIntegralCLM
      hRf_symm hTR_pos 1 ![x]).dotProduct_mulVec_nonneg ![1]
  have hRf_int : 0 ≤ ∫ x, R_f (x, x) ∂μ := integral_nonneg hRf_diag_nn
  have hterm_int_mem (i : {i : ι // 0 < nu i}) :
      Integrable (fun x : X ↦ nu i.val * (φ i x) ^ 2) μ :=
    continuousMap_integrable ⟨_, ((φ i).continuous.pow 2).const_mul _⟩
  have hRf_eval : (fun x : X ↦ R_f (x, x)) =
      fun x ↦ K (x, x) - ∑ i ∈ f, nu i.val * (φ i x) ^ 2 := by ext x; simp [R_f, P_i, sq]
  rw [hRf_eval, integral_sub hdiag_int (integrable_finsetSum f fun i _ ↦ hterm_int_mem i),
    integral_finsetSum f fun i _ ↦ hterm_int_mem i] at hRf_int
  have hterm_int : ∑ i ∈ f, (∫ x, nu i.val * (φ i x) ^ 2 ∂μ) = ∑ i ∈ f, nu i.val :=
    Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hφ_sq_int i, mul_one]
  linarith

private theorem integral_diag_le_tsum_eigenvalue {K : C(X × X, ℝ)}
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    (hnu_nn : ∀ i, 0 ≤ nu i) (hnu_sum : Summable nu) :
    ∫ x, K (x, x) ∂μ ≤ ∑' i : ι, nu i := by
  classical
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  rcases eq_or_ne (μ Set.univ) 0 with hμ0 | hμ_pos
  · rw [Measure.measure_univ_eq_zero.1 hμ0, integral_zero_measure]; exact tsum_nonneg hnu_nn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have huniv_pos : 0 < μ.real Set.univ := measureReal_pos_of_ne_zero hμ_pos
  have hη_pos : 0 < ε / μ.real Set.univ := div_pos hε huniv_pos
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / μ.real Set.univ) hη_pos
  obtain ⟨m, E, hE_meas, hE_disj, hE_univ, hE_diam⟩ :=
    exists_measurable_partition_diam_lt X hδ_pos
  have hdiag_cont : Continuous (fun x : X ↦ K (x, x)) :=
    K.continuous.comp (continuous_id.prodMk continuous_id)
  have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
    continuousMap_integrable ⟨fun x ↦ K (x, x), hdiag_cont⟩
  have hquad_spectral (u : Lp ℝ 2 μ) :
      ⟪u, T_K u⟫_ℝ = ∑' i : ι, nu i * (⟪e i, u⟫_ℝ) ^ 2 := by
    refine ((innerSL ℝ u).hasSum
      (ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul T_K e nu hTe u)).tsum_eq.symm.trans
      (tsum_congr fun i ↦ ?_)
    rw [innerSL_apply_apply, e.repr_apply_apply, smul_smul, inner_smul_right, real_inner_comm u,
      sq, mul_assoc]
  let posCells : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < μ.real (E k)
  let u_cell (k : Fin m) : Lp ℝ 2 μ :=
    indicatorConstLp 2 (hE_meas k) (measure_ne_top μ (E k)) (1 : ℝ)
  have hcs_cell (k : Fin m) (i : ι) :
      (⟪e i, u_cell k⟫_ℝ) ^ 2 ≤ μ.real (E k) * ∫ x in E k, (e i x) ^ 2 ∂μ := by
    have hinner_eq : ⟪e i, u_cell k⟫_ℝ = ∫ x in E k, e i x ∂μ := by
      rw [L2.inner_def, ← integral_indicator (hE_meas k)]; refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hE_meas k)
        (hμs := measure_ne_top μ (E k)) (c := (1 : ℝ))] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; by_cases hxk : x ∈ E k <;> simp [hxk]
    rw [hinner_eq]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := E k)) with h0 | hpos_k
    · simp [Measure.restrict_eq_zero.2 (measure_eq_zero_of_measureReal_le_zero h0.symm.le), ← h0]
    · set c : ℝ := (∫ x in E k, e i x ∂μ) / μ.real (E k)
      have hei_sq_int : IntegrableOn (fun x : X ↦ (e i x) ^ 2) (E k) μ := by
        simpa only [sq] using ((Lp.memLp (e i)).integrable_sq).integrableOn
      have hei_int : IntegrableOn (e i) (E k) μ :=
        ((Lp.memLp (e i)).integrable one_le_two).integrableOn
      have hquad_nn : 0 ≤ ∫ x in E k, (e i x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun x : X ↦ (e i x - c) ^ 2) =
          fun x ↦ ((e i x) ^ 2 - (2 * c) * e i x) + c ^ 2 := by ext x; ring
      rw [hexp, integral_add (f := fun x ↦ (e i x) ^ 2 - (2 * c) * e i x) (g := fun _ ↦ c ^ 2)
          (Integrable.sub hei_sq_int (hei_int.const_mul (2 * c)))
          (integrableOn_const (measure_ne_top μ (E k))),
        integral_sub (f := fun x ↦ (e i x) ^ 2) (g := fun x ↦ (2 * c) * e i x)
          hei_sq_int (hei_int.const_mul (2 * c)),
        integral_const_mul, setIntegral_const, smul_eq_mul] at hquad_nn
      nlinarith [div_mul_cancel₀ (∫ x in E k, e i x ∂μ) hpos_k.ne',
        mul_le_mul_of_nonneg_left hquad_nn hpos_k.le]
  have hsum_cells_ei (i : ι) :
      (∑ k ∈ posCells, (⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)) ≤ 1 := by
    have hei_sq_int : Integrable (fun x : X ↦ (e i x) ^ 2) μ := by
      simpa only [sq] using (Lp.memLp (e i)).integrable_sq
    calc ∑ k ∈ posCells, (⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)
        ≤ ∑ k ∈ posCells, ∫ x in E k, (e i x) ^ 2 ∂μ := Finset.sum_le_sum fun k hk ↦ by
          rw [div_le_iff₀ (Finset.mem_filter.1 hk).2, mul_comm]; exact hcs_cell k i
      _ ≤ ∑ k : Fin m, ∫ x in E k, (e i x) ^ 2 ∂μ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      _ = ∫ x in ⋃ k, E k, (e i x) ^ 2 ∂μ :=
          (integral_iUnion_fintype hE_meas hE_disj fun _ ↦ hei_sq_int.integrableOn).symm
      _ = ∫ x, (e i x) ^ 2 ∂μ := by rw [hE_univ, setIntegral_univ]
      _ = 1 := by
          have hnorm1 : ‖e i‖ ^ 2 = 1 := by rw [e.orthonormal.1 i, one_pow]
          rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hnorm1
          simpa only [RCLike.inner_apply, conj_trivial, sq] using hnorm1
  have hsum_quad_le_tsum :
      (∑ k ∈ posCells, ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k)) ≤ ∑' i : ι, nu i := by
    have hcell_summ (k : Fin m) :
        Summable fun i : ι ↦ nu i * ((⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)) := by
      by_cases hk : k ∈ posCells
      · refine .of_nonneg_of_le (fun i ↦ mul_nonneg (hnu_nn i)
          (div_nonneg (sq_nonneg _) measureReal_nonneg)) (fun i ↦ ?_) hnu_sum
        exact mul_le_of_le_one_right (hnu_nn i)
          ((Finset.single_le_sum (f := fun k' ↦ (⟪e i, u_cell k'⟫_ℝ) ^ 2 / μ.real (E k'))
            (fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg) hk).trans (hsum_cells_ei i))
      · simp only [posCells, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        simp [le_antisymm hk measureReal_nonneg]
    have hterm_eq (k : Fin m) :
        ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k) =
          ∑' i : ι, nu i * ((⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)) := by
      rw [hquad_spectral, ← tsum_div_const]; exact tsum_congr fun _ ↦ mul_div_assoc _ _ _
    simp_rw [hterm_eq]
    rw [← Summable.tsum_finsetSum fun k _ ↦ hcell_summ k]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (summable_sum fun k _ ↦ hcell_summ k) hnu_sum
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hnu_nn i) (hsum_cells_ei i)
  have hdiag_decomp : ∫ x, K (x, x) ∂μ = ∑ k ∈ posCells, ∫ x in E k, K (x, x) ∂μ := by
    rw [← setIntegral_univ, ← hE_univ,
      integral_iUnion_fintype hE_meas hE_disj fun _ ↦ hdiag_int.integrableOn]
    symm; refine Finset.sum_subset (Finset.subset_univ posCells) fun k _ hk_not ↦ ?_
    simp only [posCells, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
    simp [Measure.restrict_eq_zero.2 (measure_eq_zero_of_measureReal_le_zero hk_not)]
  have hcell_diag_diff (k : Fin m) (hk : k ∈ posCells) :
      (∫ x in E k, K (x, x) ∂μ) - (∫ p in E k ×ˢ E k, K p ∂(μ.prod μ)) / μ.real (E k) ≤
        (ε / μ.real Set.univ) * μ.real (E k) := by
    have hk_pos : 0 < μ.real (E k) := (Finset.mem_filter.1 hk).2
    have h1 : ∫ x in E k, K (x, x) ∂μ =
        (∫ p in E k ×ˢ E k, K (p.1, p.1) ∂(μ.prod μ)) / μ.real (E k) := by
      have hfub : ∫ p in E k ×ˢ E k, K (p.1, p.1) ∂(μ.prod μ) =
          (∫ x in E k, K (x, x) ∂μ) * μ.real (E k) := by
        have hrew : (fun p : X × X ↦ K (p.1, p.1)) = fun p ↦ K (p.1, p.1) * (1 : ℝ) := by
          ext p; ring
        rw [hrew, setIntegral_prod_mul (fun x ↦ K (x, x)) (fun _ : X ↦ (1 : ℝ))]; simp
      rw [hfub, mul_div_cancel_right₀ _ hk_pos.ne']
    have hK1_int : IntegrableOn (fun p : X × X ↦ K (p.1, p.1)) (E k ×ˢ E k) (μ.prod μ) :=
      (continuousMap_integrable ⟨_, hdiag_cont.comp continuous_fst⟩).integrableOn
    have hK_int : IntegrableOn K (E k ×ˢ E k) (μ.prod μ) :=
      (continuousMap_integrable K).integrableOn
    rw [h1, ← sub_div, ← integral_sub hK1_int hK_int, div_le_iff₀ hk_pos]
    have hprod_meas_real : (μ.prod μ).real (E k ×ˢ E k) = μ.real (E k) * μ.real (E k) := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def]
    calc ∫ p in E k ×ˢ E k, (K (p.1, p.1) - K p) ∂(μ.prod μ)
        ≤ ‖∫ p in E k ×ˢ E k, (K (p.1, p.1) - K p) ∂(μ.prod μ)‖ :=
          (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
      _ ≤ ∫ p in E k ×ˢ E k, ‖K (p.1, p.1) - K p‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in E k ×ˢ E k, (ε / μ.real Set.univ) ∂(μ.prod μ) :=
          setIntegral_mono_on (hK1_int.sub hK_int).norm
            (integrableOn_const (measure_ne_top _ _)) ((hE_meas k).prod (hE_meas k)) fun p hp ↦ by
            have hp_dist : dist (p.1, p.1) p < δ := by
              rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos (hE_diam k p.1 hp.1 p.2 hp.2)
            rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hδ_uc hp_dist).le
      _ = (ε / μ.real Set.univ) * μ.real (E k) * μ.real (E k) := by
          rw [setIntegral_const, smul_eq_mul, hprod_meas_real]; ring
  have hsum_meas_le : ∑ k ∈ posCells, μ.real (E k) ≤ μ.real Set.univ := by
    calc ∑ k ∈ posCells, μ.real (E k)
        ≤ ∑ k : Fin m, μ.real (E k) := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      _ = ∑ k : Fin m, ∫ _ in E k, (1 : ℝ) ∂μ := by simp
      _ = ∫ _ in ⋃ k, E k, (1 : ℝ) ∂μ :=
          (integral_iUnion_fintype hE_meas hE_disj
            fun _ ↦ (integrable_const (1 : ℝ)).integrableOn).symm
      _ = μ.real Set.univ := by rw [hE_univ, setIntegral_univ, integral_const, smul_eq_mul, mul_one]
  have htot_diff :
      (∫ x, K (x, x) ∂μ) - ∑ k ∈ posCells, ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k) ≤ ε := by
    rw [hdiag_decomp, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ posCells, ((∫ x in E k, K (x, x) ∂μ) -
            ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k))
        = ∑ k ∈ posCells, ((∫ x in E k, K (x, x) ∂μ) -
            (∫ p in E k ×ˢ E k, K p ∂(μ.prod μ)) / μ.real (E k)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [inner_indicatorConstLp_hilbertSchmidt_toLp, mul_one, one_mul]
      _ ≤ ∑ k ∈ posCells, (ε / μ.real Set.univ) * μ.real (E k) := Finset.sum_le_sum hcell_diag_diff
      _ = (ε / μ.real Set.univ) * ∑ k ∈ posCells, μ.real (E k) := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / μ.real Set.univ) * μ.real Set.univ :=
          mul_le_mul_of_nonneg_left hsum_meas_le hη_pos.le
      _ = ε := div_mul_cancel₀ ε huniv_pos.ne'
  linarith

/-- **Mercer diagonal trace theorem**: on a compact metric space `X` with a finite open-positive
Borel measure `μ`, if `K : C(X × X, ℝ)` is continuous and finite-matrix positive semidefinite,
then `T_K = hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` is trace-class and its operator
trace equals `∫ x, K (x, x) ∂μ`. -/
theorem mercer_nuclearENorm_lt_top_and_operatorTrace_eq [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).nuclearENorm < ⊤ ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).operatorTrace = ∫ x, K (x, x) ∂μ := by
  have hK_symm : ∀ x y, K (x, y) = K (y, x) := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![x, y]).1 1) 0
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  have hTK_pos : T_K.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hTK_comp : IsCompactOperator T_K := isCompactOperator_hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTK_comp hTK_pos.isSymmetric
  have hTe (i : s) : T_K (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have hpos := hTK_pos.inner_nonneg_right (e i)
    rwa [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
      at hpos
  have horth : Pairwise fun i j ↦ ⟪T_K (e i), T_K (e j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only; rw [hTe i, hTe j, inner_smul_left, inner_smul_right,
      e.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm_eq (i : s) : ‖T_K (e i)‖ = nu i := by
    rw [hTe i, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one, abs_of_nonneg (hnu_nn i)]
  have hnull : Tendsto nu cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using e.orthonormal.tendsto_norm_apply_cofinite hTK_comp
  have hfin_all_le : ∀ g : Finset s, (∑ i ∈ g, nu i) ≤ ∫ x, K (x, x) ∂μ :=
    sum_eigenvalue_le_integral_diag hK_symm hTK_pos e nu hTe hnu_nn
  have hnu_sum : Summable nu := summable_of_sum_le hnu_nn hfin_all_le
  have hsing_sum : Summable fun n : ℕ ↦ (T_K.singularValue n : ℝ) := by
    have hfun : (fun n : ℕ ↦ (T_K.singularValue n : ℝ)) = TauCeti.decreasingRearrangement nu := by
      ext n; simpa only [hnorm_eq] using e.singularValue_eq_decreasingRearrangement horth n
    rw [hfun]; exact (TauCeti.summable_decreasingRearrangement_iff hnu_nn hnull).2 hnu_sum
  have hTK_fin : T_K.nuclearENorm < ⊤ :=
    lt_top_iff_ne_top.2 ((T_K.nuclearENorm_ne_top_iff_summable).2 (NNReal.summable_coe.1 hsing_sum))
  have hTK_mem : T_K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have htrace_eq_tsum : T_K.operatorTrace = ∑' i : s, nu i := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTK_mem e]
    exact tsum_congr fun i ↦ by
      rw [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  exact ⟨hTK_fin, htrace_eq_tsum.trans (le_antisymm (hnu_sum.tsum_le_of_sum_le hfin_all_le)
    (integral_diag_le_tsum_eigenvalue e nu hTe hnu_nn hnu_sum))⟩

/-- For a continuous positive-semidefinite kernel `K : C(X × X, ℝ)` on a compact metric space with
a finite open-positive Borel measure `μ`, `hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` is
trace-class. -/
theorem nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).nuclearENorm < ⊤ :=
  (mercer_nuclearENorm_lt_top_and_operatorTrace_eq hK_psd).1

/-- **Mercer trace identity**: for a continuous positive-semidefinite kernel `K : C(X × X, ℝ)` on
a compact metric space with a finite open-positive Borel measure `μ`,
`(hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).operatorTrace = ∫ x, K (x, x) ∂μ`. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).operatorTrace = ∫ x, K (x, x) ∂μ :=
  (mercer_nuclearENorm_lt_top_and_operatorTrace_eq hK_psd).2

/-- For a continuous positive-semidefinite kernel `K : C(X × X, ℝ)` on a compact metric space with
a finite open-positive Borel measure `μ`, the real nuclear norm equals `∫ x, K (x, x) ∂μ`. -/
theorem nuclearENorm_toReal_hilbertSchmidtIntegralCLM_eq_integral_diag [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).nuclearENorm.toReal = ∫ x, K (x, x) ∂μ := by
  rw [← PaperLib.ContinuousLinearMap.operatorTrace_eq_nuclearENorm_real_of_isPositive
      (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd)
      (nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef hK_psd),
    operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag hK_psd]

/-- **Hilbert–Schmidt / $L^2$ kernel norm bound by diagonal trace**: for a continuous
positive-semidefinite kernel `K : C(X × X, ℝ)` on a compact metric space with a finite
open-positive Borel measure `μ`, `‖K.toLp 2 (μ.prod μ) ℝ‖ ≤ ∫ x, K (x, x) ∂μ`. -/
theorem norm_toLp_le_integral_diag_of_posSemidef [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ‖K.toLp 2 (μ.prod μ) ℝ‖ ≤ ∫ x, K (x, x) ∂μ := by
  rw [← PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ),
    ← nuclearENorm_toReal_hilbertSchmidtIntegralCLM_eq_integral_diag hK_psd]
  exact PaperLib.ContinuousLinearMap.hilbertSchmidtNorm_le_nuclearENorm_toReal
    (nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef hK_psd)

/-- **Mercer rank-`k` truncation bound**: for a continuous positive-semidefinite kernel
`K : C(X × X, ℝ)` on a compact metric space with a finite open-positive Borel measure `μ` and
`1 ≤ k`, there exists a rank-`≤ k` operator `T_k` on `Lp ℝ 2 μ` with
`(T_K - T_k).hilbertSchmidtNorm ≤ (1 / (2 * Real.sqrt k)) * ∫ x, K (x, x) ∂μ`. -/
theorem exists_rank_le_hilbertSchmidtNorm_sub_le_integral_diag [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ T_k : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (T_k : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).rank ≤ k ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) - T_k).hilbertSchmidtNorm ≤
        (1 / (2 * Real.sqrt k)) * ∫ x, K (x, x) ∂μ := by
  obtain ⟨T_k, hrank, hle⟩ := PaperLib.ContinuousLinearMap.exists_rank_le_hilbertSchmidtNorm_sub_le
    (nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef (μ := μ) hK_psd) hk
  rw [nuclearENorm_toReal_hilbertSchmidtIntegralCLM_eq_integral_diag hK_psd] at hle
  exact ⟨T_k, hrank, hle⟩

/-- **Trace of composed continuous-kernel integral operators**: for `K, V : C(X × X, ℝ)`,
`operatorTrace (T_K ∘L T_V) = ∫ x, ∫ z, K (x, z) * V (z, x) ∂μ ∂μ`. -/
theorem operatorTrace_comp_hilbertSchmidtIntegralCLM_continuousMap (K V : C(X × X, ℝ)) :
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) ∘L
        hilbertSchmidtIntegralCLM (V.toLp 2 (μ.prod μ) ℝ)).operatorTrace =
      ∫ x, (∫ z, K (x, z) * V (z, x) ∂μ) ∂μ := by
  rw [PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]
  have hprod_eq : (∫ p : X × X,
      (K.toLp 2 (μ.prod μ) ℝ) p.swap * (V.toLp 2 (μ.prod μ) ℝ) p ∂(μ.prod μ)) =
      ∫ p : X × X, K p.swap * V p ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
      |>.ae_eq_comp (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
      V.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with p hpK hpV
    have hpK' : (K.toLp 2 (μ.prod μ) ℝ) p.swap = K p.swap := hpK
    rw [hpK', hpV]
  rw [hprod_eq, ← integral_prod_swap]
  simp only [Prod.swap_swap]
  exact integral_prod _ (continuousMap_integrable ⟨fun p : X × X ↦ K p * V p.swap,
    K.continuous.mul (V.continuous.comp continuous_swap)⟩)

/-- **Kernel composition trace bound**: for any continuous kernel `K : C(X × X, ℝ)` and continuous
positive-semidefinite kernel `V : C(X × X, ℝ)` on a compact metric space with a finite
open-positive Borel measure `μ`,
`|∫ x, ∫ z, K (x, z) * V (z, x) ∂μ ∂μ| ≤ ‖hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)‖ *
∫ x, V (x, x) ∂μ`. -/
theorem abs_integral_kernel_comp_diag_le [μ.IsOpenPosMeasure] (K : C(X × X, ℝ)) {V : C(X × X, ℝ)}
    (hV_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ V (x i, x j)).PosSemidef) :
    |∫ x, (∫ z, K (x, z) * V (z, x) ∂μ) ∂μ| ≤
      ‖hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)‖ * ∫ x, V (x, x) ∂μ := by
  have hcomp := (PaperLib.ContinuousLinearMap.norm_operatorTrace_comp_le_of_isPositive
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ))
    (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hV_psd)
    (nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef (μ := μ) hV_psd)).2
  rwa [operatorTrace_comp_hilbertSchmidtIntegralCLM_continuousMap, Real.norm_eq_abs,
    RCLike.re_to_real, operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag hV_psd] at hcomp

/-- When both continuous kernels `K, V : C(X × X, ℝ)` are positive semidefinite on a compact metric
space with a finite open-positive Borel measure `μ`, `0 ≤ ∫ x, ∫ z, K (x, z) * V (z, x) ∂μ ∂μ`. -/
theorem integral_kernel_comp_diag_nonneg [μ.IsOpenPosMeasure] {K V : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hV_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ V (x i, x j)).PosSemidef) :
    0 ≤ ∫ x, (∫ z, K (x, z) * V (z, x) ∂μ) ∂μ := by
  have hnn := PaperLib.ContinuousLinearMap.re_operatorTrace_comp_nonneg_of_isPositive
    (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hK_psd)
    (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hV_psd)
    (nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef (μ := μ) hV_psd)
  rwa [operatorTrace_comp_hilbertSchmidtIntegralCLM_continuousMap, RCLike.re_to_real] at hnn

end MercerTrace

/-! ### Compact-interval `Set.Icc a b` Lebesgue-measure specialization -/

section IccSpecialization

/-- The canonical Lebesgue subtype measure `Measure.comap Subtype.val volume` on `Set.Icc a b` is
finite. -/
instance instIsFiniteMeasureComapSubtypeIcc (a b : ℝ) :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) :=
  ⟨by rw [comap_subtypeVal_apply measurableSet_Icc, Subtype.coe_image_univ]
      exact isCompact_Icc.measure_lt_top⟩

/-- For `a ≤ b`, `(Measure.comap Subtype.val volume).real Set.univ = b - a` on `Set.Icc a b`. -/
theorem measureReal_comap_subtype_Icc_univ {a b : ℝ} (hab : a ≤ b) :
    (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).real Set.univ = b - a := by
  rw [measureReal_def, comap_subtypeVal_apply measurableSet_Icc, Subtype.coe_image_univ,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- For `a < b`, the canonical Lebesgue subtype measure on `Set.Icc a b` is open-positive. -/
theorem isOpenPosMeasure_comap_subtype_Icc {a b : ℝ} (hab : a < b) :
    (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  rw [comap_subtypeVal_apply measurableSet_Icc]
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.1 hU
  have hne : (V ∩ Set.Ioo a b).Nonempty :=
    mem_closure_iff.1 ((closure_Ioo hab.ne).symm ▸ x₀.property) V hV_open hx₀
  refine (((hV_open.inter isOpen_Ioo).measure_pos volume hne).trans_le (measure_mono ?_)).ne'
  rintro y ⟨hyV, hyIoo⟩; exact ⟨⟨y, Set.Ioo_subset_Icc_self hyIoo⟩, hyV, rfl⟩

/-- Bridge from Bochner integration on `Set.Icc a b` to the set integral `∫ x in Set.Icc a b, g' x`.
-/
theorem integral_comap_subtype_Icc_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {g : Set.Icc a b → E} {g' : ℝ → E}
    (hg : ∀ x : Set.Icc a b, g x = g' x) :
    ∫ x : Set.Icc a b, g x ∂(Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) =
      ∫ x in Set.Icc a b, g' x := by
  simp_rw [hg]; exact integral_subtype_comap measurableSet_Icc g'

/-- Bridge from Bochner integration on `Set.Icc a b` (`a ≤ b`) to `∫ x in a..b, g' x`. -/
theorem integral_comap_subtype_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {g : Set.Icc a b → E} {g' : ℝ → E}
    (hg : ∀ x : Set.Icc a b, g x = g' x) :
    ∫ x : Set.Icc a b, g x ∂(Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) =
      ∫ x in a..b, g' x := by
  rw [integral_comap_subtype_Icc_eq_setIntegral hg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Finite-matrix positive semidefiniteness iff operator positivity on `L²(Set.Icc a b)` (`a < b`).
-/
theorem forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} (hK_symm : ∀ x y, K (x, y) = K (y, x)) :
    (∀ (n : ℕ) (x : Fin n → Set.Icc a b), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) ↔
      (hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ)).IsPositive := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM hK_symm

/-- **Mercer trace theorem on `Set.Icc a b`** (`a < b`). -/
theorem mercer_nuclearENorm_lt_top_and_operatorTrace_eq_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).nuclearENorm < ⊤ ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).operatorTrace =
        ∫ x : Set.Icc a b, K (x, x) ∂μ := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact mercer_nuclearENorm_lt_top_and_operatorTrace_eq hK_psd

/-- Interval-integral form of Mercer's trace identity on `Set.Icc a b` (`a < b`). -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {d : ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hd : ∀ x : Set.Icc a b, K (x, x) = d x) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).operatorTrace = ∫ x in a..b, d x ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).nuclearENorm.toReal =
        ∫ x in a..b, d x := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact ⟨(operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag hK_psd).trans
      (integral_comap_subtype_Icc_eq_intervalIntegral hab.le hd),
    (nuclearENorm_toReal_hilbertSchmidtIntegralCLM_eq_integral_diag hK_psd).trans
      (integral_comap_subtype_Icc_eq_intervalIntegral hab.le hd)⟩

/-- **Mercer rank-`k` truncation bound on `Set.Icc a b`** (`a < b`, `1 ≤ k`). -/
theorem exists_rank_le_hilbertSchmidtNorm_sub_le_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    ∃ T_k : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (T_k : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).rank ≤ k ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) - T_k).hilbertSchmidtNorm ≤
        (1 / (2 * Real.sqrt k)) * ∫ x : Set.Icc a b, K (x, x) ∂μ := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact exists_rank_le_hilbertSchmidtNorm_sub_le_integral_diag hK_psd hk

/-- Interval-integral form of Mercer's rank-`k` truncation bound on `Set.Icc a b` (`a < b`). -/
theorem exists_rank_le_hilbertSchmidtNorm_sub_le_intervalIntegral {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {d : ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hd : ∀ x : Set.Icc a b, K (x, x) = d x) {k : ℕ} (hk : 1 ≤ k) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    ∃ T_k : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (T_k : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).rank ≤ k ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) - T_k).hilbertSchmidtNorm ≤
        (1 / (2 * Real.sqrt k)) * ∫ x in a..b, d x := by
  obtain ⟨T_k, hrank, hle⟩ := exists_rank_le_hilbertSchmidtNorm_sub_le_Icc hab hK_psd hk
  rw [integral_comap_subtype_Icc_eq_intervalIntegral hab.le hd] at hle
  exact ⟨T_k, hrank, hle⟩

/-- **Kernel composition trace bound on `Set.Icc a b`** (`a < b`). -/
theorem abs_integral_kernel_comp_diag_le_Icc {a b : ℝ} (hab : a < b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {V : C(Set.Icc a b × Set.Icc a b, ℝ)}
    (hV_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ V (x i, x j)).PosSemidef) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    |∫ x : Set.Icc a b, (∫ z : Set.Icc a b, K (x, z) * V (z, x) ∂μ) ∂μ| ≤
      ‖hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)‖ * ∫ x : Set.Icc a b, V (x, x) ∂μ := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact abs_integral_kernel_comp_diag_le K hV_psd

/-- **Interval-integral kernel composition trace bound** on `Set.Icc a b` (`a < b`). -/
theorem abs_intervalIntegral_kernel_comp_diag_le {a b : ℝ} (hab : a < b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {V : C(Set.Icc a b × Set.Icc a b, ℝ)}
    {K' V' : ℝ → ℝ → ℝ}
    (hV_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ V (x i, x j)).PosSemidef)
    (hK : ∀ x z : Set.Icc a b, K (x, z) = K' x z)
    (hV : ∀ x z : Set.Icc a b, V (x, z) = V' x z) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    |∫ x in a..b, (∫ z in a..b, K' x z * V' z x)| ≤
      ‖hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)‖ * ∫ x in a..b, V' x x := by
  have hbound := abs_integral_kernel_comp_diag_le_Icc hab K hV_psd
  dsimp only at hbound ⊢
  have hlhs := integral_comap_subtype_Icc_eq_intervalIntegral hab.le
    (g := fun x : Set.Icc a b ↦ ∫ z : Set.Icc a b, K (x, z) * V (z, x)
      ∂(Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume))
    (g' := fun x ↦ ∫ z in a..b, K' x z * V' z x) fun x ↦
      integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun z ↦ by rw [hK, hV]
  have hrhs := integral_comap_subtype_Icc_eq_intervalIntegral hab.le
    (g := fun x : Set.Icc a b ↦ V (x, x)) (g' := fun x ↦ V' x x) fun x ↦ hV x x
  rwa [hlhs, hrhs] at hbound

end IccSpecialization

/-! ### Concrete `[Nontrivial]` positive, negative, and sharpness witnesses on `[0, 1]` -/

section UnitIntervalWitnesses

/-- Non-vacuity witness: `Lp ℝ 2 (Measure.comap Subtype.val volume)` on `[0, 1]` is nontrivial. -/
instance instNontrivialLpComapIccZeroOne :
    Nontrivial (Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  refine ⟨⟨Lp.const 2 μ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have hn : ‖Lp.const 2 μ (1 : ℝ)‖ = 0 := by rw [h, norm_zero]
  rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top,
    measureReal_comap_subtype_Icc_univ zero_le_one] at hn
  norm_num at hn

/-- **Positive witness on `Set.Icc (0 : ℝ) 1`**: the constant kernel `K ≡ 1` is positive
semidefinite, induces a positive trace-class integral operator with exact operator trace `1`, and
satisfies `‖K.toLp 2 (μ.prod μ) ℝ‖ = 1` (saturating `norm_toLp_le_integral_diag_of_posSemidef`). -/
theorem mercer_const_one_witness_Icc_zero_one :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
    (∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).nuclearENorm < ⊤ ∧
      (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).operatorTrace = 1 ∧
      ‖K.toLp 2 (μ.prod μ) ℝ‖ = 1 := by
  intro μ K
  have hpsd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := fun n x ↦ by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [K]) fun c ↦ ?_
    have hsq : star c ⬝ᵥ ((Matrix.of fun i j ↦ K (x i, x j)) *ᵥ c) = (∑ i, c i) ^ 2 := by
      simp only [K, ContinuousMap.const_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
        Pi.star_apply, RCLike.star_def, conj_trivial, one_mul, ← Finset.sum_mul, sq]
    rw [hsq]; exact sq_nonneg _
  have hpos : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive :=
    (forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM_Icc zero_lt_one
      (fun _ _ ↦ rfl)).1 hpsd
  have hmercer := mercer_nuclearENorm_lt_top_and_operatorTrace_eq_Icc zero_lt_one hpsd
  have htr : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).operatorTrace = 1 := by
    rw [(operatorTrace_hilbertSchmidtIntegralCLM_eq_intervalIntegral zero_lt_one hpsd
      (d := fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)).1, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hnorm : ‖K.toLp 2 (μ.prod μ) ℝ‖ = 1 := by
    have hsq : ‖K.toLp 2 (μ.prod μ) ℝ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hint : (∫ p, ⟪(K.toLp 2 (μ.prod μ) ℝ) p, (K.toLp 2 (μ.prod μ) ℝ) p⟫_ℝ ∂(μ.prod μ)) =
          ∫ _, (1 : ℝ) ∂(μ.prod μ) := by
        refine integral_congr_ae ?_
        filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with p hp
        rw [hp]; simp [K]
      rw [hint, integral_const, smul_eq_mul, mul_one, measureReal_def, ← Set.univ_prod_univ,
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        measureReal_comap_subtype_Icc_univ zero_le_one]
      norm_num
    nlinarith [norm_nonneg (K.toLp 2 (μ.prod μ) ℝ)]
  exact ⟨hpsd, hpos, hmercer.1, htr, hnorm⟩

/-- **Negative witness on `Set.Icc (0 : ℝ) 1`**: the constant kernel `K ≡ -1` is neither
finite-matrix positive semidefinite nor positive as an integral operator on `L²([0, 1])`. -/
theorem not_posSemidef_const_neg_one_Icc_zero_one :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (-1)
    ¬ (∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
        (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) ∧
      ¬ (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive := by
  intro μ K
  have hnot_psd : ¬ ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := fun h ↦ by
    have h0 := (h 1 ![⟨0, le_rfl, zero_le_one⟩]).dotProduct_mulVec_nonneg ![1]
    simp [K, dotProduct, Matrix.mulVec] at h0; linarith
  refine ⟨hnot_psd, fun hpos ↦ hnot_psd ?_⟩
  exact (forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM_Icc zero_lt_one
    (fun _ _ ↦ rfl)).2 hpos

/-- **Sharpness of `a < b` in `isOpenPosMeasure_comap_subtype_Icc`**: on the degenerate singleton
interval `Set.Icc a a`, `Measure.comap Subtype.val volume` is not open-positive. -/
theorem not_isOpenPosMeasure_comap_subtype_Icc_self (a : ℝ) :
    ¬ (Measure.comap (Subtype.val : Set.Icc a a → ℝ) volume).IsOpenPosMeasure := fun h ↦ by
  have hpos : 0 < (Measure.comap (Subtype.val : Set.Icc a a → ℝ) volume) Set.univ :=
    @IsOpen.measure_pos _ _ _ _ h Set.univ isOpen_univ ⟨⟨a, le_rfl, le_rfl⟩, trivial⟩
  rw [comap_subtypeVal_apply measurableSet_Icc, Subtype.coe_image_univ, Real.volume_Icc,
    sub_self, ENNReal.ofReal_zero] at hpos
  exact lt_irrefl 0 hpos

end UnitIntervalWitnesses

end MeasureTheory
