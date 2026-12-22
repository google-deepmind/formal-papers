module

public import PaperLib.Probability.Tightness
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.EmpiricalProcess.Chaining
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import TauCeti.Probability.McDiarmid.Basic

/-!
# Hilbert-Space Sample Mean, Covariance Concentration, and Rademacher Symmetrization

Hilbert-space sample mean and rank-one covariance $L^2$ concentration and $O_P(n^{-1/2})$
tightness, Hilbert-space Rademacher concentration via McDiarmid's bounded-differences inequality,
and Hilbert-space Gini--Vapnik--Chervonenkis symmetrization.

## Main declarations

- `ProbabilityTheory.integral_norm_sq_sum_indepFun`,
  `ProbabilityTheory.integral_norm_sq_empiricalMean_sub_eq`,
  `ProbabilityTheory.integral_norm_sq_empiricalMean_sub_le`,
  `ProbabilityTheory.isTightFamily_sqrt_mul_empiricalMean_sub`.
- `ProbabilityTheory.aestronglyMeasurable_rankOne_self`,
  `ProbabilityTheory.aemeasurable_enorm_of_separableSpace`,
  `ProbabilityTheory.integral_opNorm_sq_empiricalRankOne_sub_le`,
  `ProbabilityTheory.isTightFamily_sqrt_mul_empiricalRankOne_sub`,
  `ProbabilityTheory.isTightFamily_sqrt_mul_centeredEmpiricalCov_sub`.
- `ProbabilityTheory.expect_norm_rademacherSum_le`,
  `ProbabilityTheory.expect_sup'_norm_rademacherSum_le`,
  `ProbabilityTheory.integrable_sup'_of_finset`,
  `ProbabilityTheory.integral_sup'_norm_empiricalProcess_le_two_mul_rademacher`.

## References

* Satarupa Bhattacharjee, Bing Li, Lingzhou Xue, *Nonlinear global Fréchet regression for random
  objects via weak conditional expectation*, arXiv:2310.07817 (2023) (source licensed under CC0
  1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Hilbert-Space Sample Mean and Rank-One Covariance Concentration -/

section HilbertMeanCov
variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Composition of an a.e. strongly measurable Hilbert-valued map with $x \mapsto x \otimes x$ is
a.e. strongly measurable into `H →L[ℝ] H`, without separability assumptions on `H`. -/
theorem aestronglyMeasurable_rankOne_self [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Ω → H} (hf : AEStronglyMeasurable f P) :
    AEStronglyMeasurable (fun ω ↦ InnerProductSpace.rankOne ℝ (f ω) (f ω)) P :=
  ((InnerProductSpace.rankOne ℝ (E := H) (F := H)).continuous.clm_apply
    continuous_id).comp_aestronglyMeasurable hf

/-- On a separable normed space `E`, if $x \mapsto \|S(\omega) x\|_e$ is a.e. measurable for every
$x \in E$, then the operator extended-norm $\omega \mapsto \|S(\omega)\|_e$ is a.e. measurable. -/
theorem aemeasurable_enorm_of_separableSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Ω → (E →L[ℝ] F)} (hS : ∀ x : E, AEMeasurable (fun ω ↦ ‖S ω x‖ₑ) P) :
    AEMeasurable (fun ω ↦ ‖S ω‖ₑ) P := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_count.to_subtype
  have hle : ∀ ω, ⨆ d : D, ‖S ω d‖ₑ / ‖(d : E)‖ₑ ≤ ‖S ω‖ₑ := fun ω ↦ iSup_le fun d ↦ by
    by_cases hd : (d : E) = 0; · simp [hd]
    · exact ENNReal.div_le_of_le_mul ((S ω).le_opENorm d)
  have heq : ∀ ω, ‖S ω‖ₑ = ⨆ d : D, ‖S ω d‖ₑ / ‖(d : E)‖ₑ := fun ω ↦ by
    refine le_antisymm ((S ω).opENorm_le_bound fun x ↦ ?_) (hle ω)
    by_cases hx : x = 0; · simp [hx]
    · obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense x)
      let u : ℕ → D := fun k ↦ ⟨v k, hv_mem k⟩
      have hu : Tendsto (fun k ↦ (u k : E)) atTop (𝓝 x) := hv_tend
      refine le_of_tendsto_of_tendsto (((continuous_eNorm.comp (S ω).continuous).tendsto x).comp hu)
        (ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto x).comp hu)
          (Or.inr ((hle ω).trans_lt eNorm_lt_top).ne))
        ((hu.eventually (isOpen_ne.mem_nhds hx)).mono fun k hk ↦ ?_)
      have hdk : ‖(u k : E)‖ₑ ≠ 0 := by simpa [eNorm_eq_zero] using hk
      calc ‖S ω (u k)‖ₑ = (‖S ω (u k)‖ₑ / ‖(u k : E)‖ₑ) * ‖(u k : E)‖ₑ :=
            (ENNReal.div_mul_cancel hdk eNorm_ne_top).symm
        _ ≤ (⨆ d : D, ‖S ω d‖ₑ / ‖(d : E)‖ₑ) * ‖(u k : E)‖ₑ := by
            gcongr; exact le_iSup (fun d : D ↦ ‖S ω d‖ₑ / ‖(d : E)‖ₑ) (u k)
  simp_rw [heq]; exact AEMeasurable.iSup fun d ↦ (hS d).div_const ‖(d : E)‖ₑ

section CompleteBorel
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- Hilbert-space Pythagorean identity: for pairwise independent centered square-integrable
random vectors $Z_i : \Omega \to H$ on a finite measure space,
$\mathbb{E}[\|\sum_i Z_i\|^2] = \sum_i \mathbb{E}[\|Z_i\|^2]$. -/
theorem integral_norm_sq_sum_indepFun [IsFiniteMeasure P] {κ : Type*} [Fintype κ]
    {Z : κ → Ω → H} (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, ‖∑ i, Z i ω‖ ^ 2 ∂P = ∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P := by
  classical
  have hinner_int : ∀ i j : κ, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ) P := fun i j ↦
    ((hZ i).norm.integrable_mul (hZ j).norm).mono'
      (continuous_inner.comp_aestronglyMeasurable₂ (hZ i).aestronglyMeasurable
        (hZ j).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (Z i ω) (Z j ω))
  have hexpand : ∀ ω, ‖∑ i, Z i ω‖ ^ 2 = ∑ i, ∑ j, ⟪Z i ω, Z j ω⟫_ℝ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hinner_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hinner_int i j, Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
  · intro j _ hji
    have hbil := (hindep hji.symm).integral_bilin
      ((hZ i).integrable one_le_two) ((hZ j).integrable one_le_two) (innerSL ℝ)
    have hinner : ∀ x y : H, (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) x y = ⟪x, y⟫_ℝ :=
      innerSL_apply_apply ℝ
    simp only [hinner, hmean i, inner_zero_left] at hbil
    exact hbil
  · simp

/-- Exact $L^2$ error of the Hilbert-space empirical mean for pairwise independent, identically
distributed square-integrable observations ($n > 0$). -/
theorem integral_norm_sq_empiricalMean_sub_eq [IsProbabilityMeasure P] {Z : ℕ → Ω → H}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hZ : MemLp (Z 0) 2 P) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - ∫ ω', Z 0 ω' ∂P‖ ^ 2 ∂P =
      (n : ℝ)⁻¹ * ∫ ω, ‖Z 0 ω - ∫ ω', Z 0 ω' ∂P‖ ^ 2 ∂P := by
  set μ₀ : H := ∫ ω', Z 0 ω' ∂P; let Y : Fin n → Ω → H := fun i ω ↦ Z i ω - μ₀
  have hsub_m : Measurable (fun x : H ↦ x - μ₀) := (continuous_id.sub continuous_const).measurable
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hY_indep : Pairwise fun i j : Fin n ↦ Y i ⟂ᵢ[P] Y j := fun i j hij ↦
    (hindep (Fin.val_ne_of_ne hij)).comp hsub_m hsub_m
  have hY_ident : ∀ i : Fin n, IdentDistrib (Y i) (fun ω ↦ Z 0 ω - μ₀) P P := fun i ↦
    (hident i).comp hsub_m
  have hY_lp : ∀ i : Fin n, MemLp (Y i) 2 P := fun i ↦
    ((hident i).symm.memLp_snd hZ).sub (memLp_const μ₀)
  have hY_mean : ∀ i : Fin n, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    rw [integral_sub (((hident i).symm.memLp_snd hZ).integrable one_le_two) (integrable_const μ₀),
      (hident i).integral_eq, integral_const, probReal_univ, one_smul, sub_self]
  have hrewrite : ∀ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - μ₀‖ ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, Y i ω‖ ^ 2 := fun ω ↦ by
    have hdiff : (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - μ₀ = (n : ℝ)⁻¹ • ∑ i : Fin n, Y i ω := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n μ₀, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  simp_rw [hrewrite]; rw [integral_const_mul, integral_norm_sq_sum_indepFun hY_indep hY_lp hY_mean]
  have hterm : ∀ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P = ∫ ω, ‖Z 0 ω - μ₀‖ ^ 2 ∂P := fun i ↦
    ((hY_ident i).comp (continuous_norm.pow 2).measurable).integral_eq
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- Second-moment upper bound for the Hilbert-space empirical mean of pairwise independent,
identically distributed square-integrable observations ($n > 0$). -/
theorem integral_norm_sq_empiricalMean_sub_le [IsProbabilityMeasure P] {Z : ℕ → Ω → H}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hZ : MemLp (Z 0) 2 P) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - ∫ ω', Z 0 ω' ∂P‖ ^ 2 ∂P ≤
      (n : ℝ)⁻¹ * ∫ ω, ‖Z 0 ω‖ ^ 2 ∂P := by
  rw [integral_norm_sq_empiricalMean_sub_eq hindep hident hZ hn]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  set μ₀ : H := ∫ ω', Z 0 ω' ∂P with hμ₀_def
  have hZ_int := hZ.integrable one_le_two; have hsq_int := hZ.norm.integrable_sq
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪Z 0 ω, μ₀⟫_ℝ) P :=
    (((innerSL ℝ).flip μ₀).integrable_comp hZ_int).const_mul 2
  have hsub_int : Integrable (fun ω ↦ ‖Z 0 ω‖ ^ 2 - 2 * ⟪Z 0 ω, μ₀⟫_ℝ) P := hsq_int.sub hinner_int
  have hinner_eval : ∫ ω, ⟪Z 0 ω, μ₀⟫_ℝ ∂P = ‖μ₀‖ ^ 2 := by
    have hcomm := ((innerSL ℝ).flip μ₀).integral_comp_comm hZ_int
    simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] at hcomm
    rw [hcomm, ← hμ₀_def, real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real]
  rw [integral_add hsub_int (integrable_const _), integral_sub hsq_int hinner_int,
    integral_const_mul, hinner_eval, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [sq_nonneg ‖μ₀‖]

/-- $O_P(n^{-1/2})$ tightness of the Hilbert-space empirical mean for pairwise independent,
identically distributed square-integrable observations. -/
theorem isTightFamily_sqrt_mul_empiricalMean_sub [IsProbabilityMeasure P] {Z : ℕ → Ω → H}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hZ : MemLp (Z 0) 2 P) :
    IsTightFamily P atTop
      (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - ∫ ω', Z 0 ω' ∂P)) := by
  set μ₀ : H := ∫ ω', Z 0 ω' ∂P
  refine isTightFamily_of_lintegral_rpow_le (r := 2) zero_lt_two (Eventually.of_forall fun n ↦
    ((((Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
      ((hident i).symm.memLp_snd hZ).aestronglyMeasurable).const_smul (n : ℝ)⁻¹).sub
      aestronglyMeasurable_const).const_smul √(n : ℝ)).eNorm)
    ⟨ENNReal.ofReal (∫ ω, ‖Z 0 ω‖ ^ 2 ∂P), ENNReal.ofReal_ne_top,
      eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hnorm_sq : ∀ ω, ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - μ₀)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - μ₀‖ ^ 2) := fun ω ↦ by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hnorm_sq]
  have hlp_diff : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - μ₀) 2 P :=
    ((memLp_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
      (hident i).symm.memLp_snd hZ).const_smul _).sub (memLp_const μ₀)
  rw [← ofReal_integral_eq_lintegral_ofReal (hlp_diff.norm.integrable_sq.const_mul (n : ℝ))
    (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal <|
    (mul_le_mul_of_nonneg_left (integral_norm_sq_empiricalMean_sub_le hindep hident hZ hn_pos)
      (Nat.cast_nonneg n)).trans_eq (mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn_pos.ne') _)

/-- Hilbert--Schmidt $L^2$ concentration for the uncentered empirical rank-one covariance operator
$n^{-1} \sum_{i < n} \Phi_i \otimes \Phi_i - \mathbb{E}[\Phi_0 \otimes \Phi_0]$ of pairwise
independent, identically distributed Hilbert-valued random vectors with finite fourth moment
($n > 0$). -/
theorem integral_opNorm_sq_empiricalRankOne_sub_le [IsProbabilityMeasure P] {Φ : ℕ → Ω → H}
    (hindep : Pairwise fun i j ↦ Φ i ⟂ᵢ[P] Φ j)
    (hident : ∀ i, IdentDistrib (Φ i) (Φ 0) P P)
    (hΦ_meas : AEStronglyMeasurable (Φ 0) P)
    (hΦ_lp : MemLp (fun ω ↦ ‖Φ 0 ω‖ ^ 2) 2 P) {n : ℕ} (hn : 0 < n) :
    ∫⁻ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) -
        ∫ ω', InnerProductSpace.rankOne ℝ (Φ 0 ω') (Φ 0 ω') ∂P‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ ω, ‖Φ 0 ω‖ ^ 4 ∂P) := by
  have hΦi_meas : ∀ i : ℕ, AEStronglyMeasurable (Φ i) P := fun i ↦
    (hident i).symm.aestronglyMeasurable_snd hΦ_meas
  have hrank_int : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (Φ 0 ω) (Φ 0 ω)) P :=
    Integrable.mono' (hΦ_lp.integrable one_le_two) (aestronglyMeasurable_rankOne_self hΦ_meas)
      (ae_of_all _ fun ω ↦ by rw [InnerProductSpace.norm_rankOne, ← sq])
  obtain ⟨s, hs_sep, hs_ae⟩ := hΦ_meas.isSeparable_ae_range
  let K : Submodule ℝ H := (Submodule.span ℝ s).topologicalClosure
  have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : SeparableSpace K := hs_sep.span.closure.separableSpace
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hΦ0_mem : ∀ᵐ ω ∂P, Φ 0 ω ∈ K :=
    hs_ae.mono fun ω hω ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hω)
  have hΦall_mem : ∀ᵐ ω ∂P, ∀ i : Fin n, Φ i ω ∈ K :=
    ae_all_iff.mpr fun i ↦ (hident i).symm.ae_mem_snd hK_closed.measurableSet hΦ0_mem
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ K
  have : Countable ι := b.separableSpace_iff_countable.mp inferInstance
  let cov₀ : H →L[ℝ] H := ∫ ω', InnerProductSpace.rankOne ℝ (Φ 0 ω') (Φ 0 ω') ∂P
  let S : Ω → H →L[ℝ] H := fun ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) - cov₀
  have hS_enorm_le : ∀ᵐ ω ∂P, ‖S ω‖ₑ ^ 2 ≤ ∑' j : ι, ‖S ω (b j : H)‖ₑ ^ 2 := by
    filter_upwards [hΦall_mem] with ω hω
    have hcomp_le : ‖S ω‖ₑ ≤ ‖(S ω).comp K.subtypeL‖ₑ := (S ω).opENorm_le_bound fun x ↦ by
      have horth : ∀ v ∈ Kᗮ, S ω v = 0 := fun v hv ↦ by
        have hcovv : cov₀ v = 0 := by
          rw [ContinuousLinearMap.integral_apply hrank_int v]
          exact integral_eq_zero_of_ae (hΦ0_mem.mono fun ω' hω' ↦ by
            simp [InnerProductSpace.rankOne_apply, Submodule.inner_right_of_mem_orthogonal hω' hv])
        simp only [S, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply,
          Pi.smul_apply, Finset.sum_apply, hcovv, sub_zero]
        rw [Finset.sum_eq_zero fun i _ ↦ by
          rw [InnerProductSpace.rankOne_apply, Submodule.inner_right_of_mem_orthogonal (hω i) hv,
            zero_smul], smul_zero]
      have hx_eq : S ω x = S ω (K.starProjection x) := sub_eq_zero.mp <|
        (map_sub (S ω) x (K.starProjection x)).symm.trans <|
          horth _ (Submodule.sub_starProjection_mem_orthogonal x)
      have hproj_le : ‖K.orthogonalProjectionOnto x‖ₑ ≤ ‖x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (K.norm_starProjection_apply_le x)
      calc ‖S ω x‖ₑ = ‖((S ω).comp K.subtypeL) (K.orthogonalProjectionOnto x)‖ₑ := by
            rw [hx_eq, Submodule.starProjection_apply]; rfl
        _ ≤ ‖(S ω).comp K.subtypeL‖ₑ * ‖K.orthogonalProjectionOnto x‖ₑ :=
            ((S ω).comp K.subtypeL).le_opENorm _
        _ ≤ ‖(S ω).comp K.subtypeL‖ₑ * ‖x‖ₑ := mul_le_mul_right hproj_le _
    calc ‖S ω‖ₑ ^ 2 ≤ ‖(S ω).comp K.subtypeL‖ₑ ^ 2 := pow_le_pow_left₀ zero_le hcomp_le 2
      _ ≤ ((S ω).comp K.subtypeL).hilbertSchmidtEnergy b :=
          ContinuousLinearMap.enorm_sq_le_hilbertSchmidtEnergy _ b
      _ = ∑' j : ι, ‖S ω (b j : H)‖ₑ ^ 2 := by
          rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]; rfl
  have hterm_le : ∀ j : ι, ∫⁻ ω, ‖S ω (b j : H)‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ ω, ‖⟪Φ 0 ω, (b j : H)⟫_ℝ‖ₑ ^ 2 * ‖Φ 0 ω‖ₑ ^ 2 ∂P := fun j ↦ by
    let v : H := (b j : H)
    let Z : ℕ → Ω → H := fun i ω ↦ InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) v
    have hZ_cont : Continuous (fun x : H ↦ InnerProductSpace.rankOne ℝ x x v) :=
      (ContinuousLinearMap.apply ℝ H v).continuous.comp
        ((InnerProductSpace.rankOne ℝ (E := H) (F := H)).continuous.clm_apply continuous_id)
    have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ (hident i).comp hZ_cont.measurable
    have hZ_lp : MemLp (Z 0) 2 P :=
      hΦ_lp.mono' (hZ_cont.comp_aestronglyMeasurable hΦ_meas) (ae_of_all _ fun ω ↦ by
        simp only [Z, InnerProductSpace.rankOne_apply, norm_smul, Real.norm_eq_abs]
        calc |⟪Φ 0 ω, v⟫_ℝ| * ‖Φ 0 ω‖ ≤ (‖Φ 0 ω‖ * ‖v‖) * ‖Φ 0 ω‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖Φ 0 ω‖ ^ 2 := by rw [show ‖v‖ = 1 by simpa [v] using b.orthonormal.1 j, mul_one, sq])
    have hSv : ∀ ω, S ω v = (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω - ∫ ω', Z 0 ω' ∂P := fun ω ↦ by
      simp only [S, cov₀, Z, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply,
        Pi.smul_apply, Finset.sum_apply, ContinuousLinearMap.integral_apply hrank_int v]
    have hSv_lp : MemLp (fun ω ↦ S ω v) 2 P := by
      simp_rw [hSv]
      exact ((memLp_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (hZ_ident i).symm.memLp_snd hZ_lp).const_smul (n : ℝ)⁻¹).sub (memLp_const _)
    have hlint_eq : ∫⁻ ω, ‖S ω v‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖S ω v‖ ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hSv_lp.norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun ω ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hZ0_lint : ENNReal.ofReal (∫ ω, ‖Z 0 ω‖ ^ 2 ∂P) =
        ∫⁻ ω, ‖⟪Φ 0 ω, v⟫_ℝ‖ₑ ^ 2 * ‖Φ 0 ω‖ₑ ^ 2 ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hZ_lp.norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      have hsq : ‖Z 0 ω‖ ^ 2 = ⟪Φ 0 ω, v⟫_ℝ ^ 2 * ‖Φ 0 ω‖ ^ 2 := by
        simp only [Z, InnerProductSpace.rankOne_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hsq, ENNReal.ofReal_mul (sq_nonneg _), ← sq_abs (⟪Φ 0 ω, v⟫_ℝ),
        ← Real.norm_eq_abs (⟪Φ 0 ω, v⟫_ℝ), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [hlint_eq, ← hZ0_lint, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine ENNReal.ofReal_le_ofReal ?_; simp_rw [hSv]
    exact integral_norm_sq_empiricalMean_sub_le
      (fun i₁ i₂ hne ↦ (hindep hne).comp hZ_cont.measurable hZ_cont.measurable) hZ_ident hZ_lp hn
  have hS_aem : ∀ j : ι, AEMeasurable (fun ω ↦ ‖S ω (b j : H)‖ₑ ^ 2) P := fun j ↦ by
    have hsum : AEStronglyMeasurable
        (fun ω ↦ ∑ i : Fin n, InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) (b j : H)) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        ((ContinuousLinearMap.apply ℝ H (b j : H)).continuous.comp
          ((InnerProductSpace.rankOne ℝ (E := H) (F := H)).continuous.clm_apply
            continuous_id)).comp_aestronglyMeasurable (hΦi_meas i)
    have hSv_sm : AEStronglyMeasurable (fun ω ↦ S ω (b j : H)) P := by
      have heq : (fun ω ↦ S ω (b j : H)) = fun ω ↦
          (n : ℝ)⁻¹ • (∑ i : Fin n, InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) (b j : H)) -
            cov₀ (b j : H) := funext fun ω ↦ by
        simp only [S, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply,
          Pi.smul_apply, Finset.sum_apply]
      rw [heq]; exact (hsum.const_smul (n : ℝ)⁻¹).sub aestronglyMeasurable_const
    exact hSv_sm.eNorm.pow_const 2
  have hinner_aem : ∀ j : ι, AEMeasurable (fun ω ↦ ‖⟪Φ 0 ω, (b j : H)⟫_ℝ‖ₑ ^ 2 * ‖Φ 0 ω‖ₑ ^ 2) P :=
    fun j ↦ ((((innerSL ℝ).flip (b j : H)).continuous.comp_aestronglyMeasurable
      hΦ_meas).eNorm.pow_const 2).mul (hΦ_meas.eNorm.pow_const 2)
  calc ∫⁻ ω, ‖S ω‖ₑ ^ 2 ∂P
    _ ≤ ∫⁻ ω, ∑' j : ι, ‖S ω (b j : H)‖ₑ ^ 2 ∂P := lintegral_mono_ae hS_enorm_le
    _ = ∑' j : ι, ∫⁻ ω, ‖S ω (b j : H)‖ₑ ^ 2 ∂P := lintegral_tsum hS_aem
    _ ≤ ∑' j : ι, ENNReal.ofReal (n : ℝ)⁻¹ *
          ∫⁻ ω, ‖⟪Φ 0 ω, (b j : H)⟫_ℝ‖ₑ ^ 2 * ‖Φ 0 ω‖ₑ ^ 2 ∂P := _root_.tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (n : ℝ)⁻¹ *
          ∫⁻ ω, ∑' j : ι, ‖⟪Φ 0 ω, (b j : H)⟫_ℝ‖ₑ ^ 2 * ‖Φ 0 ω‖ₑ ^ 2 ∂P := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum hinner_aem]
    _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ ω, ‖Φ 0 ω‖ₑ ^ 4 ∂P := by
        congr 1; refine lintegral_congr_ae (hΦ0_mem.mono fun ω hω ↦ ?_)
        dsimp only; rw [ENNReal.tsum_mul_right]
        have h1 : ∑' j : ι, ‖⟪(b j : H), Φ 0 ω⟫_ℝ‖ₑ ^ 2 = ‖Φ 0 ω‖ₑ ^ 2 :=
          b.tsum_eNorm_inner_sq (⟨Φ 0 ω, hω⟩ : K)
        have hparseval : ∑' j : ι, ‖⟪Φ 0 ω, (b j : H)⟫_ℝ‖ₑ ^ 2 = ‖Φ 0 ω‖ₑ ^ 2 := by
          simpa only [real_inner_comm] using h1
        rw [hparseval, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    _ = ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ ω, ‖Φ 0 ω‖ ^ 4 ∂P) := by
        have h4 : Integrable (fun ω ↦ ‖Φ 0 ω‖ ^ 4) P := by
          simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using hΦ_lp.integrable_sq
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun _ ↦ by positivity)]
        congr 1
        exact lintegral_congr fun ω ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- $O_P(n^{-1/2})$ tightness of the uncentered empirical rank-one covariance operator
$n^{-1} \sum_{i < n} \Phi_i \otimes \Phi_i - \mathbb{E}[\Phi_0 \otimes \Phi_0]$ in operator norm
for pairwise independent, identically distributed Hilbert-valued observations with finite fourth
moment. -/
theorem isTightFamily_sqrt_mul_empiricalRankOne_sub [IsProbabilityMeasure P] {Φ : ℕ → Ω → H}
    (hindep : Pairwise fun i j ↦ Φ i ⟂ᵢ[P] Φ j)
    (hident : ∀ i, IdentDistrib (Φ i) (Φ 0) P P)
    (hΦ_meas : AEStronglyMeasurable (Φ 0) P)
    (hΦ_lp : MemLp (fun ω ↦ ‖Φ 0 ω‖ ^ 2) 2 P) :
    IsTightFamily P atTop
      (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) -
        ∫ ω', InnerProductSpace.rankOne ℝ (Φ 0 ω') (Φ 0 ω') ∂P)) := by
  set cov₀ : H →L[ℝ] H := ∫ ω', InnerProductSpace.rankOne ℝ (Φ 0 ω') (Φ 0 ω') ∂P
  refine isTightFamily_of_lintegral_rpow_le (r := 2) zero_lt_two (Eventually.of_forall fun n ↦
    (((continuous_const_smul (n : ℝ)⁻¹).sub continuous_const).const_smul
      √(n : ℝ) |>.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        aestronglyMeasurable_rankOne_self
          ((hident i).symm.aestronglyMeasurable_snd hΦ_meas))).eNorm)
    ⟨ENNReal.ofReal (∫ ω, ‖Φ 0 ω‖ ^ 4 ∂P), ENNReal.ofReal_ne_top,
      eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hscale : ∀ ω, ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
      InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) - cov₀)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        InnerProductSpace.rankOne ℝ (Φ i ω) (Φ i ω) - cov₀‖ₑ ^ 2 := fun ω ↦ by
    rw [ENNReal.rpow_two, eNorm_smul, mul_pow, ← ofReal_norm,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hscale]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul_right (integral_opNorm_sq_empiricalRankOne_sub_le hindep hident hΦ_meas hΦ_lp
    hn_pos) _).trans_eq (by rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn_pos.ne')])

/-- $O_P(n^{-1/2})$ tightness of the centered empirical covariance operator
$n^{-1} \sum_{i < n} (\Phi_i - \bar{\Phi}_n) \otimes (\Phi_i - \bar{\Phi}_n) -
\mathbb{E}[(\Phi_0 - \mu) \otimes (\Phi_0 - \mu)]$ in operator norm for pairwise independent,
identically distributed Hilbert-valued observations with finite fourth moment. -/
theorem isTightFamily_sqrt_mul_centeredEmpiricalCov_sub [IsProbabilityMeasure P] {Φ : ℕ → Ω → H}
    (hindep : Pairwise fun i j ↦ Φ i ⟂ᵢ[P] Φ j)
    (hident : ∀ i, IdentDistrib (Φ i) (Φ 0) P P)
    (hΦ_meas : AEStronglyMeasurable (Φ 0) P)
    (hΦ_lp : MemLp (fun ω ↦ ‖Φ 0 ω‖ ^ 2) 2 P) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) •
      ((n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ
          (Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω)
          (Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω) -
        ∫ ω', InnerProductSpace.rankOne ℝ
          (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) ∂P)) := by
  let μ₀ : H := ∫ ω', Φ 0 ω' ∂P; let Ψ : ℕ → Ω → H := fun i ω ↦ Φ i ω - μ₀
  have hsub_m : Measurable (fun x : H ↦ x - μ₀) := (continuous_id.sub continuous_const).measurable
  have hΨ_indep : Pairwise fun i j ↦ Ψ i ⟂ᵢ[P] Ψ j := fun i j hij ↦
    (hindep hij).comp hsub_m hsub_m
  have hΨ_ident : ∀ i, IdentDistrib (Ψ i) (Ψ 0) P P := fun i ↦ (hident i).comp hsub_m
  have hΨ_meas : AEStronglyMeasurable (Ψ 0) P := hΦ_meas.sub aestronglyMeasurable_const
  have hΨ_lp2 : MemLp (Ψ 0) 2 P :=
    ((memLp_two_iff_integrable_sq_norm hΦ_meas).mpr (hΦ_lp.integrable one_le_two)).sub
      (memLp_const μ₀)
  have hΨ_lp4 : MemLp (fun ω ↦ ‖Ψ 0 ω‖ ^ 2) 2 P := by
    have hdom : MemLp (fun ω ↦ 2 * ‖Φ 0 ω‖ ^ 2 + 2 * ‖μ₀‖ ^ 2) 2 P :=
      (hΦ_lp.const_mul 2).add (memLp_const _)
    refine hdom.mono' (hΨ_meas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖Ψ 0 ω‖ ≤ ‖Φ 0 ω‖ + ‖μ₀‖ := norm_sub_le (Φ 0 ω) μ₀
    nlinarith [sq_nonneg (‖Φ 0 ω‖ - ‖μ₀‖), norm_nonneg (Φ 0 ω), norm_nonneg μ₀, norm_nonneg (Ψ 0 ω)]
  have hΨ_mean : ∫ ω', Ψ 0 ω' ∂P = 0 := by
    rw [integral_sub (((memLp_two_iff_integrable_sq_norm hΦ_meas).mpr
      (hΦ_lp.integrable one_le_two)).integrable one_le_two) (integrable_const μ₀),
      integral_const, probReal_univ, one_smul, sub_self]
  let covCent : H →L[ℝ] H := ∫ ω', InnerProductSpace.rankOne ℝ (Ψ 0 ω') (Ψ 0 ω') ∂P
  let A : ℕ → Ω → H →L[ℝ] H := fun n ω ↦
    √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (Ψ i ω) (Ψ i ω) - covCent)
  let B : ℕ → Ω → H →L[ℝ] H := fun n ω ↦
    √(n : ℝ) • InnerProductSpace.rankOne ℝ
      ((n : ℝ)⁻¹ • ∑ j : Fin n, Ψ j ω) ((n : ℝ)⁻¹ • ∑ j : Fin n, Ψ j ω)
  have hA_tight := isTightFamily_sqrt_mul_empiricalRankOne_sub hΨ_indep hΨ_ident hΨ_meas hΨ_lp4
  have hB_tight : IsTightFamily P atTop B := by
    refine isTightFamily_of_lintegral_rpow_le (r := 1) zero_lt_one (Eventually.of_forall fun n ↦
      ((aestronglyMeasurable_rankOne_self ((Finset.aestronglyMeasurable_fun_sum
        (Finset.univ : Finset (Fin n)) fun j _ ↦
        ((hΨ_ident j).symm.aestronglyMeasurable_snd hΨ_meas)).const_smul _)).const_smul
        √(n : ℝ)).eNorm)
      ⟨ENNReal.ofReal (∫ ω, ‖Ψ 0 ω‖ ^ 2 ∂P), ENNReal.ofReal_ne_top,
        eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
    have hbar_lp : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, Ψ j ω) 2 P :=
      (memLp_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦
        (hΨ_ident j).symm.memLp_snd hΨ_lp2).const_smul _
    have hB_norm : ∀ ω, ‖B n ω‖ₑ ^ (1 : ℝ) =
        ENNReal.ofReal (√(n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, Ψ j ω‖ ^ 2) := fun ω ↦ by
      rw [ENNReal.rpow_one, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        InnerProductSpace.norm_rankOne, ← sq]
    simp_rw [hB_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal (hbar_lp.norm.integrable_sq.const_mul √(n : ℝ))
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmse := integral_norm_sq_empiricalMean_sub_le hΨ_indep hΨ_ident hΨ_lp2 hn_pos
    simp only [hΨ_mean, sub_zero] at hmse
    have hsqrt_le : √(n : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hsq : √(n : ℝ) ≤ n := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
      exact (mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
        (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'))
    exact (mul_le_mul_of_nonneg_left hmse (Real.sqrt_nonneg _)).trans
      ((mul_assoc _ _ _).symm.trans_le ((mul_le_mul_of_nonneg_right hsqrt_le
        (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq (one_mul _)))
  refine (hA_tight.sub hB_tight).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ae_of_all _ fun ω ↦ ?_⟩)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp hn).ne'
  let ψbar : H := (n : ℝ)⁻¹ • ∑ j : Fin n, Ψ j ω
  have hshift : ∀ i : Fin n, Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω = Ψ i ω - ψbar := fun i ↦ by
    simp only [Ψ, ψbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n μ₀, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul]; abel
  have hsum_ψ : ∑ i : Fin n, Ψ i ω = (n : ℝ) • ψbar := by
    simp [ψbar, smul_smul, mul_inv_cancel₀ hn_ne]
  have hexpand : (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (Ψ i ω - ψbar)
      (Ψ i ω - ψbar) = (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (Ψ i ω) (Ψ i ω) -
        InnerProductSpace.rankOne ℝ ψbar ψbar := by
    have hbilin : ∀ i : Fin n, InnerProductSpace.rankOne ℝ (Ψ i ω - ψbar) (Ψ i ω - ψbar) =
        InnerProductSpace.rankOne ℝ (Ψ i ω) (Ψ i ω) - InnerProductSpace.rankOne ℝ (Ψ i ω) ψbar -
        InnerProductSpace.rankOne ℝ ψbar (Ψ i ω) + InnerProductSpace.rankOne ℝ ψbar ψbar := by
      intro i; ext v; simp only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
        InnerProductSpace.rankOne_apply, inner_sub_left, sub_smul, smul_sub]; abel
    simp_rw [hbilin, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, InnerProductSpace.rankOne ℝ (Ψ i ω) ψbar =
        (n : ℝ) • InnerProductSpace.rankOne ℝ ψbar ψbar := by
      ext v; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        InnerProductSpace.rankOne_apply]; rw [← Finset.smul_sum, hsum_ψ, smul_comm]
    have h2 : ∑ i : Fin n, InnerProductSpace.rankOne ℝ ψbar (Ψ i ω) =
        (n : ℝ) • InnerProductSpace.rankOne ℝ ψbar ψbar := by
      ext v; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        InnerProductSpace.rankOne_apply]
      rw [← Finset.sum_smul, ← sum_inner, hsum_ψ, inner_smul_left, RCLike.conj_to_real, mul_smul]
    have h3 : ∑ _i : Fin n, InnerProductSpace.rankOne ℝ ψbar ψbar =
        (n : ℝ) • InnerProductSpace.rankOne ℝ ψbar ψbar := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [h1, h2, h3]; simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    abel
  simp only [B, hshift, hexpand, smul_sub]; abel

end CompleteBorel
end HilbertMeanCov

/-! ### 2. Hilbert-Space Rademacher Concentration and Symmetrization -/

section HilbertRademacher
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hilbert-space Khintchine/Cauchy--Schwarz Rademacher first-moment bound:
$\mathbb{E}_\varepsilon \bigl[\|\sum_{i < n} \varepsilon_i v_i\|\bigr] \le
\sqrt{\sum_{i < n} \|v_i\|^2}$. -/
theorem expect_norm_rademacherSum_le {n : ℕ} (v : Fin n → H) :
    (𝔼 ε : Fin n → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • v i‖) ≤ √(∑ i, ‖v i‖ ^ 2) := by
  have hsmul : ∀ (ε : Fin n → ℤˣ) (i : Fin n), ((ε i : ℤ) : ℝ) • v i = ε i • v i :=
    fun ε i ↦ by rw [Units.smul_def, Int.cast_smul_eq_zsmul ℝ]
  simp_rw [hsmul]
  calc (𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • v i‖)
    _ = TauCeti.rademacherMoment 1 v := (TauCeti.rademacherMoment_one v).symm
    _ ≤ TauCeti.rademacherMoment 2 v :=
        TauCeti.rademacherMoment_mono_exponent zero_lt_one one_le_two v
    _ = TauCeti.rademacherSecondMoment v := TauCeti.rademacherMoment_two v
    _ = √(∑ i, ‖v i‖ ^ 2) := by
        rw [TauCeti.rademacherSecondMoment_def, TauCeti.expect_norm_sum_units_smul_sq ℝ v]

private lemma measurable_sup'_of_finset {β ι : Type*} [MeasurableSpace β] {s : Finset ι}
    (hs : s.Nonempty) {g : ι → β → ℝ} (hg : ∀ j ∈ s, Measurable (g j)) :
    Measurable (fun x ↦ s.sup' hs fun j ↦ g j x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq : (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun j ↦ g j x)) =
        fun x ↦ g a x ⊔ t.sup' hne (fun j ↦ g j x) := funext fun _ ↦ Finset.sup'_cons hne _
    rw [heq]
    exact (hg a (Finset.mem_cons_self a t)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-- Hilbert-space finite-class Rademacher maximal inequality via McDiarmid's bounded-differences
sub-Gaussian MGF bound: if $\sum_{i < n} \|v_{j, i}\|^2 \le R^2$ for all $j \in s$, then
$\mathbb{E}_\varepsilon \bigl[\max_{j \in s} \|\sum_{i < n} \varepsilon_i v_{j, i}\|\bigr] \le
R (1 + \sqrt{2 \log |s|})$. -/
theorem expect_sup'_norm_rademacherSum_le {ι : Type*} {n : ℕ} {s : Finset ι} (hs : s.Nonempty)
    {v : ι → Fin n → H} {R : ℝ} (hR : 0 ≤ R) (hv : ∀ j ∈ s, ∑ i, ‖v j i‖ ^ 2 ≤ R ^ 2) :
    (𝔼 ε : Fin n → ℤˣ, s.sup' hs fun j ↦ ‖∑ i, ((ε i : ℤ) : ℝ) • v j i‖) ≤
      R * (1 + √(2 * Real.log s.card)) := by
  let π : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let clamp : ℝ → ℝ := fun r ↦ max (-1) (min 1 r)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_unit : ∀ u : ℤˣ, clamp ((u : ℤ) : ℝ) = ((u : ℤ) : ℝ) := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [clamp]
  have hclamp_diff : ∀ a b : ℝ, |clamp a - clamp b| ≤ 2 := fun a b ↦ by
    have h1 : ∀ r : ℝ, -1 ≤ clamp r ∧ clamp r ≤ 1 := fun r ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact abs_le.mpr ⟨by linarith [(h1 a).1, (h1 b).2], by linarith [(h1 a).2, (h1 b).1]⟩
  let F : ι → (Fin n → ℝ) → ℝ := fun j x ↦ ‖∑ i, clamp (x i) • v j i‖
  let μF : ι → ℝ := fun j ↦ ∫ x, F j x ∂π
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦ (by fun_prop : Continuous (F j)).measurable
  have hF_bd : ∀ j (i : Fin n) (x x' : Fin n → ℝ), (∀ l, l ≠ i → x l = x' l) →
      |F j x - F j x'| ≤ 2 * ‖v j i‖ := fun j i x x' hxx' ↦ calc
    |F j x - F j x'| ≤ ‖(∑ l, clamp (x l) • v j l) - (∑ l, clamp (x' l) • v j l)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖∑ l, (clamp (x l) - clamp (x' l)) • v j l‖ := by
        rw [← Finset.sum_sub_distrib]
        exact congrArg norm (Finset.sum_congr rfl fun l _ ↦ (sub_smul _ _ _).symm)
    _ = |clamp (x i) - clamp (x' i)| * ‖v j i‖ := by
        rw [Finset.sum_eq_single i (fun l _ hli ↦ by rw [hxx' l hli, sub_self, zero_smul])
          (by simp), norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * ‖v j i‖ := mul_le_mul_of_nonneg_right (hclamp_diff _ _) (norm_nonneg _)
  have hsubg : ∀ j ∈ s, HasSubgaussianMGF (fun x ↦ F j x - μF j) (R.toNNReal ^ 2) π := fun j hj ↦ by
    refine (TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
      (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) (F j) (hF_meas j)
      (fun i ↦ 2 * ‖v j i‖) (hF_bd j)).mono ?_
    rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal R hR]
    have hproxy : ∑ i : Fin n, (((2 * ‖v j i‖).toNNReal : ℝ) ^ 2 / 4) = ∑ i : Fin n, ‖v j i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.coe_toNNReal _ (by positivity)]; ring
    simpa only [hproxy] using hv j hj
  have hμF_le : ∀ j ∈ s, μF j ≤ R := fun j hj ↦ by
    have hbr := integral_pi_rademacherMeasure_eq_expect (κ := Fin n) (F j); dsimp only at hbr
    have hEq : μF j = 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • v j i‖ := by
      rw [show μF j = ∫ x, F j x ∂π from rfl, hbr]
      exact Finset.expect_congr (by ext; simp) fun ε _ ↦ by simp only [F, hclamp_unit]
    rw [hEq]; exact (expect_norm_rademacherSum_le (v j)).trans <|
      (Real.sqrt_le_sqrt (hv j hj)).trans_eq (Real.sqrt_sq hR)
  have hmax := integral_sup'_le_sqrt_of_hasSubgaussianMGF hs hsubg
  have hmax_rhs : √(2 * ((R.toNNReal ^ 2 : ℝ≥0) : ℝ) * Real.log s.card) =
      R * √(2 * Real.log s.card) := by
    push_cast; rw [Real.coe_toNNReal R hR,
      show 2 * R ^ 2 * Real.log s.card = R ^ 2 * (2 * Real.log s.card) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]
  rw [hmax_rhs] at hmax
  have hbr_sup := integral_pi_rademacherMeasure_eq_expect (κ := Fin n)
    (fun x ↦ s.sup' hs fun j ↦ F j x); dsimp only at hbr_sup
  have hLHS : (𝔼 ε : Fin n → ℤˣ, s.sup' hs fun j ↦ ‖∑ i, ((ε i : ℤ) : ℝ) • v j i‖) =
      ∫ x, s.sup' hs (fun j ↦ F j x) ∂π := by
    rw [hbr_sup]
    exact Finset.expect_congr (by ext; simp) fun ε _ ↦
      Finset.sup'_congr hs rfl fun j _ ↦ by simp only [F, hclamp_unit]
  have hdom_int : Integrable (fun x ↦ (s.sup' hs fun j ↦ F j x - μF j) + R) π :=
    (integrable_sup'_of_hasSubgaussianMGF hs hsubg).add (integrable_const R)
  have hint_F : Integrable (fun x ↦ s.sup' hs fun j ↦ F j x) π := by
    refine hdom_int.mono' (measurable_sup'_of_finset hs fun j _ ↦ hF_meas j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ F j x) hs.choose_spec))]
    exact Finset.sup'_le hs _ fun j hj ↦ by
      linarith [Finset.le_sup' (fun k ↦ F k x - μF k) hj, hμF_le j hj]
  rw [hLHS]
  calc ∫ x, s.sup' hs (fun j ↦ F j x) ∂π
    _ ≤ ∫ x, (s.sup' hs (fun j ↦ F j x - μF j) + R) ∂π :=
        integral_mono hint_F hdom_int fun x ↦ Finset.sup'_le hs _ fun j hj ↦ by
          linarith [Finset.le_sup' (fun k ↦ F k x - μF k) hj, hμF_le j hj]
    _ = (∫ x, s.sup' hs (fun j ↦ F j x - μF j) ∂π) + R := by
        rw [integral_add (integrable_sup'_of_hasSubgaussianMGF hs hsubg) (integrable_const R),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ R * √(2 * Real.log s.card) + R := by gcongr
    _ = R * (1 + √(2 * Real.log s.card)) := by ring

end HilbertRademacher

section HilbertSymmetrization

private def signSwap {α : Type*} {n : ℕ} (ε : Fin n → ℤˣ) :
    (Fin n → α) × (Fin n → α) ≃ (Fin n → α) × (Fin n → α) where
  toFun p := (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)
  invFun p := (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)
  left_inv p := by ext i <;> by_cases h : ε i = 1 <;> simp [h]
  right_inv p := by ext i <;> by_cases h : ε i = 1 <;> simp [h]

private lemma measurable_signSwap {α : Type*} [MeasurableSpace α] {n : ℕ} (ε : Fin n → ℤˣ) :
    Measurable (signSwap (α := α) ε) := by
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (Measurable.of_eval fun i ↦ ?_)
  · by_cases h : ε i = 1 <;> simp only [h, ↓reduceIte]
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  · by_cases h : ε i = 1 <;> simp only [h, ↓reduceIte]
    · exact (measurable_pi_apply i).comp measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst

private def signSwapMeasEquiv {α : Type*} [MeasurableSpace α] {n : ℕ} (ε : Fin n → ℤˣ) :
    ((Fin n → α) × (Fin n → α)) ≃ᵐ ((Fin n → α) × (Fin n → α)) :=
  ⟨signSwap ε, measurable_signSwap ε, measurable_signSwap ε⟩

private lemma measurePreserving_signSwap {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (ε : Fin n → ℤˣ) :
    MeasurePreserving (signSwapMeasEquiv (α := α) ε)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  let swapI (i : Fin n) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_swapI : ∀ i : Fin n, MeasurePreserving (swapI i) (μ.prod μ) (μ.prod μ) := fun i ↦ by
    by_cases h : ε i = 1 <;> simp [swapI, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ μ) (fun _ ↦ μ)
  have hcomp : (e1 ∘ (fun (z : Fin n → α × α) i ↦ swapI i (z i)) ∘ e1.symm) =
      signSwapMeasEquiv ε := by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, swapI, signSwapMeasEquiv, signSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [← hcomp]; exact mp2.comp ((measurePreserving_pi _ _ mp_swapI).comp mp2.symm)

private lemma aestronglyMeasurable_sup'_of_finset {β ι : Type*} [MeasurableSpace β] {ν : Measure β}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → β → ℝ}
    (hg : ∀ j ∈ s, AEStronglyMeasurable (g j) ν) :
    AEStronglyMeasurable (fun x ↦ s.sup' hs fun j ↦ g j x) ν := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq : (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun j ↦ g j x)) =
        fun x ↦ g a x ⊔ t.sup' hne (fun j ↦ g j x) := funext fun _ ↦ Finset.sup'_cons hne _
    rw [heq]
    exact (hg a (Finset.mem_cons_self a t)).sup (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-- Integrability of a finite pointwise supremum of integrable real-valued functions. -/
lemma integrable_sup'_of_finset {β ι : Type*} [MeasurableSpace β] {ν : Measure β}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → β → ℝ} (hg : ∀ j ∈ s, Integrable (g j) ν) :
    Integrable (fun x ↦ s.sup' hs fun j ↦ g j x) ν := by
  refine (integrable_finsetSum s fun j hj ↦ (hg j hj).norm).mono'
    (aestronglyMeasurable_sup'_of_finset hs fun j hj ↦ (hg j hj).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ g j x
  rw [Real.norm_eq_abs, hsup]; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (g j x)) hj₀

/-- **Hilbert-space Rademacher symmetrization**: for $n > 0$ mutually independent random variables
$X_i : \Omega \to \alpha$ with common law $\mu$ and a nonempty finite family of $\mu$-integrable
maps $f_j : \alpha \to H$ into a real Hilbert space,
$\mathbb{E}\bigl[\max_{j \in s} \|n^{-1}\sum_i f_j(X_i) - \mathbb{E}[f_j(X_0)]\|\bigr] \le
2\,\mathbb{E}\bigl[\mathbb{E}_\varepsilon[\max_{j \in s}
\|n^{-1}\sum_i \varepsilon_i f_j(X_i)\|]\bigr]$. -/
theorem integral_sup'_norm_empiricalProcess_le_two_mul_rademacher
    {Ω α H ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → α}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    (hX_map : ∀ i, P.map (X i) = μ) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → H} (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ ω, s.sup' hs (fun j ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f j (X i ω) - ∫ a, f j a ∂μ‖) ∂P ≤
      2 * ∫ ω, (𝔼 ε : Fin n → ℤˣ, s.sup' hs fun j ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • f j (X i ω)‖) ∂P := by
  have : IsProbabilityMeasure μ := ⟨by
    let i₀ : Fin n := ⟨0, hn⟩
    rw [← hX_map i₀, Measure.map_apply_of_aemeasurable (hX_meas i₀) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let π : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let φ : Ω → Fin n → α := fun ω i ↦ X i ω
  have hφ_meas : AEMeasurable φ P := AEMeasurable.of_eval hX_meas
  have hφ_map : P.map φ = π := by
    rw [hX_indep.map_fun_eq_pi_map hX_meas]; exact congrArg Measure.pi (funext hX_map)
  have hcoord_int : ∀ j ∈ s, ∀ i : Fin n, Integrable (fun x : Fin n → α ↦ f j (x i)) π :=
    fun j hj i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable
      (hf j hj)
  let L : (Fin n → α) → ℝ := fun x ↦
    s.sup' hs fun j ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f j (x i) - ∫ a, f j a ∂μ‖
  let radSup : (Fin n → ℤˣ) → (Fin n → α) → ℝ := fun ε x ↦
    s.sup' hs fun j ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • f j (x i)‖
  let R : (Fin n → α) → ℝ := fun x ↦ 𝔼 ε : Fin n → ℤˣ, radSup ε x
  let diffSup : (Fin n → α) × (Fin n → α) → ℝ := fun p ↦
    s.sup' hs fun j ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (f j (p.1 i) - f j (p.2 i))‖
  have hL_int : Integrable L π := integrable_sup'_of_finset hs fun j hj ↦
    (((integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int j hj i).smul (n : ℝ)⁻¹).sub
      (integrable_const _)).norm
  have hrad_int : ∀ ε : Fin n → ℤˣ, Integrable (radSup ε) π := fun ε ↦
    integrable_sup'_of_finset hs fun j hj ↦ ((integrable_finsetSum Finset.univ fun i _ ↦
      (hcoord_int j hj i).smul ((ε i : ℤ) : ℝ)).smul (n : ℝ)⁻¹).norm
  have hR_int : Integrable R π := by
    have : R = fun x ↦ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ ε : Fin n → ℤˣ, radSup ε x := by
      ext x; simp [R, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [this]; exact (integrable_finsetSum Finset.univ fun ε _ ↦ hrad_int ε).const_mul _
  have hdiff_int : Integrable diffSup (π.prod π) := integrable_sup'_of_finset hs fun j hj ↦
    ((integrable_finsetSum Finset.univ fun i _ ↦
      ((hcoord_int j hj i).comp_fst π).sub ((hcoord_int j hj i).comp_snd π)).smul (n : ℝ)⁻¹).norm
  have hLHS_eq : ∫ ω, L (φ ω) ∂P = ∫ x, L x ∂π := by
    rw [← hφ_map]; exact (integral_map hφ_meas (hφ_map.symm ▸ hL_int.aestronglyMeasurable)).symm
  have hRHS_eq : ∫ ω, R (φ ω) ∂P = ∫ x, R x ∂π := by
    rw [← hφ_map]; exact (integral_map hφ_meas (hφ_map.symm ▸ hR_int.aestronglyMeasurable)).symm
  change ∫ ω, L (φ ω) ∂P ≤ 2 * ∫ ω, R (φ ω) ∂P; rw [hLHS_eq, hRHS_eq]
  have hdesym : ∫ x, L x ∂π ≤ ∫ p, diffSup p ∂(π.prod π) := by
    refine (integral_mono_ae hL_int hdiff_int.integral_prod_left ?_).trans_eq
      (integral_prod diffSup hdiff_int).symm
    filter_upwards [hdiff_int.prod_right_ae] with x hx_int
    refine Finset.sup'_le hs _ fun j hj ↦ ?_
    have hint_diff : Integrable
        (fun x' : Fin n → α ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (f j (x i) - f j (x' i))) π :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_const (f j (x i))).sub (hcoord_int j hj i)).smul (n : ℝ)⁻¹
    have hmean_eq : ∫ x', (n : ℝ)⁻¹ • ∑ i : Fin n, (f j (x i) - f j (x' i)) ∂π =
        (n : ℝ)⁻¹ • ∑ i : Fin n, f j (x i) - ∫ a, f j a ∂μ := by
      rw [integral_smul, integral_finsetSum (f := fun (i : Fin n) (x' : Fin n → α) ↦
        f j (x i) - f j (x' i)) Finset.univ fun i _ ↦
        (integrable_const (f j (x i))).sub (hcoord_int j hj i)]
      have hterm : ∀ i : Fin n, ∫ x', (f j (x i) - f j (x' i)) ∂π = f j (x i) - ∫ a, f j a ∂μ :=
        fun i ↦ by
          rw [integral_sub (integrable_const _) (hcoord_int j hj i), integral_const, probReal_univ,
            one_smul]; congr 1
          have hmp := (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
          rw [← integral_map (measurable_pi_apply i).aemeasurable
            (hmp.symm ▸ (hf j hj).aestronglyMeasurable), hmp]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n (∫ a, f j a ∂μ), smul_smul,
        inv_mul_cancel₀ hn_ne, one_smul]
    calc ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f j (x i) - ∫ a, f j a ∂μ‖
      _ = ‖∫ x', (n : ℝ)⁻¹ • ∑ i : Fin n, (f j (x i) - f j (x' i)) ∂π‖ := by rw [hmean_eq]
      _ ≤ ∫ x', ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (f j (x i) - f j (x' i))‖ ∂π :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x', diffSup (x, x') ∂π :=
          integral_mono hint_diff.norm hx_int fun x' ↦ Finset.le_sup' (s := s)
            (fun k ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (f k (x i) - f k (x' i))‖) hj
  have hswap_le : ∀ ε : Fin n → ℤˣ,
      ∫ p, diffSup p ∂(π.prod π) ≤ 2 * ∫ x, radSup ε x ∂π := fun ε ↦ by
    have hmp := measurePreserving_signSwap μ ε
    have hi1 := (hrad_int ε).comp_fst π; have hi2 := (hrad_int ε).comp_snd π
    rw [← hmp.integral_comp' diffSup]
    calc ∫ p, diffSup (signSwapMeasEquiv ε p) ∂(π.prod π)
      _ ≤ ∫ p, (radSup ε p.1 + radSup ε p.2) ∂(π.prod π) := by
          refine integral_mono (hmp.integrable_comp_of_integrable hdiff_int) (hi1.add hi2)
            fun p ↦ Finset.sup'_le hs _ fun j hj ↦ ?_
          have hsign_eq : (n : ℝ)⁻¹ • ∑ i : Fin n,
              (f j ((signSwapMeasEquiv ε p).1 i) - f j ((signSwapMeasEquiv ε p).2 i)) =
              (n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • f j (p.1 i) -
              (n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • f j (p.2 i) := by
            rw [← smul_sub, ← Finset.sum_sub_distrib]; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases Int.units_eq_one_or (ε i) with h | h <;>
              simp [signSwapMeasEquiv, signSwap, h, sub_eq_add_neg, add_comm]
          rw [hsign_eq]
          exact (norm_sub_le _ _).trans (add_le_add
            (Finset.le_sup' (fun k ↦ ‖(n : ℝ)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • f k (p.1 i)‖) hj)
            (Finset.le_sup' (fun k ↦ ‖(n : ℝ)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • f k (p.2 i)‖) hj))
      _ = 2 * ∫ x, radSup ε x ∂π := by
          rw [integral_add hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]; simp [two_mul]
  have havg := Finset.le_expect Finset.univ_nonempty fun ε _ ↦ hswap_le ε
  have hexp_eq : (𝔼 ε : Fin n → ℤˣ, ∫ x, radSup ε x ∂π) = ∫ x, R x ∂π := by
    simp only [R, Fintype.expect_eq_sum_div_card]
    rw [← integral_finsetSum Finset.univ fun ε _ ↦ hrad_int ε, integral_div]
  rw [← Finset.mul_expect, hexp_eq] at havg; exact hdesym.trans havg

end HilbertSymmetrization

end ProbabilityTheory
