module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Moments.OrliczPsiNorm

import PaperLib.Probability.EmpiricalProcess.KleinRio
import PaperLib.Probability.EmpiricalProcess.TalagrandOrlicz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Unbounded Intrinsic-Dimension Matrix Bernstein Inequality

This module formalizes Klochkov–Zhivotovskiy (2020) Proposition 4.1: an unbounded
intrinsic-dimension Matrix Bernstein inequality for sums of mutually independent centered
symmetric random matrices whose maximum spectral norm has finite $\psi_1$ Orlicz norm.

Given mutually independent, a.e.-measurable, symmetric, mean-zero random matrices
$A_0, \dots, A_{n-1} : \Omega \to \mathrm{Matrix}\,d\,d\,\mathbb{R}$ with
$\sum_{i=0}^{n-1} \mathbb{E}[A_i^2] \preceq V$ ($V \succeq 0$), weak variance proxy
$\sup_{\|u\|_2 = 1} \sum_{i=0}^{n-1} \mathbb{E}[\langle u, A_i u\rangle^2] \le \sigma_*^2$, and
$\|\max_{i < n} \|A_i\|\|_{\psi_1} \le M$, we establish:

1. **Independent tail-truncation sum bound** (`sum_integral_norm_indicator_gt_le_of_iIndepFun`):
   for mutually independent random vectors $X_0, \dots, X_{n-1}$ with
   $\|\max_{i < n} \|X_i\|\|_{\psi_1} \le M$ ($M > 0$),
   $\sum_{i=0}^{n-1} \mathbb{E}[\|X_i\|\,\mathbf{1}_{\{\|X_i\| > 2M\}}] \le 2 M$.
2. **Truncation decomposition** at $\tau = 2 M$: splitting $A_i = B'_i + B''_i$ into centered
   bounded summands $\|B'_i\| \le 4 M$ (preserving Loewner variance $\preceq V$ and weak variance
   $\le \min(\sigma_*^2, \|V\|)$) and centered tail summands satisfying
   $\mathbb{E}[\|\sum_i B''_i\|] \le 4 M$.
3. **Expected operator norm bound** (`exists_integral_norm_sum_symm_matrix_le`): integrating the
   bounded intrinsic-dimension Matrix Bernstein tail (`Matrix.intrinsic_matrix_bernstein_norm`)
   for $\sum_i B'_i$ and adding the tail expectation yields
   $\mathbb{E}[\|\sum_i A_i\|] \le C (\sqrt{\|V\| \log \tilde{r}} + M \log \tilde{r})$ with
   $\tilde{r} = \max(2, \mathrm{intrinsicDim}(V))$.
4. **Klochkov–Zhivotovskiy Proposition 4.1** (`exists_unbounded_intrinsic_matrix_bernstein` and
   its high-probability complement `exists_unbounded_intrinsic_matrix_bernstein_prob`): combining
   the Einmahl–Li / Klein–Rio empirical-process split on a countable dense subset of the unit
   sphere for $\sum_i B'_i$ with the Ledoux–Talagrand $\psi_1$ Orlicz inequality for
   $\sum_i B''_i$ yields
   $$
     \mu_{\mathbb{R}}\Bigl\{\Bigl\|\sum_{i < n} A_i\Bigr\| >
       C\bigl(\sqrt{\|V\| \log \tilde{r}} + \sigma_* \sqrt{t} + M(t + \log \tilde{r})\bigr)\Bigr\}
     \le e^{-t} \qquad (t > 0).
   $$
5. **Variance-only corollary** (`exists_unbounded_intrinsic_matrix_bernstein_of_var`): eliminating
   $\sigma_*$ via $\sigma_*^2 \le \|V\|$.
6. **Non-vacuity witness** (`exists_unbounded_matrix_bernstein_rademacher_witness`): concrete
   independent Rademacher matrix witness on `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

* `Matrix.sum_integral_norm_indicator_gt_le_of_iIndepFun`,
  `Matrix.exists_integral_norm_sum_symm_matrix_le`
* `Matrix.exists_unbounded_intrinsic_matrix_bernstein`,
  `Matrix.exists_unbounded_intrinsic_matrix_bernstein_prob`,
  `Matrix.exists_unbounded_intrinsic_matrix_bernstein_of_var`
* `Matrix.exists_unbounded_matrix_bernstein_rademacher_witness`

## References

* Karim Lounici, Grégoire Pacreau, *Robust covariance estimation with missing values and
  cell-wise contamination*, arXiv:2306.00752 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### 1. Independent Tail-Truncation Sum Lemma -/

private lemma iSup_norm_eq_maxSingleNorm {n : ℕ} {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → Ω → E) (ω : Ω) :
    (⨆ i : Fin n, ‖X i ω‖) = maxSingleNorm X ω := by
  cases n with
  | zero =>
    have h0 : maxSingleNorm X ω = 0 :=
      le_antisymm (maxSingleNorm_le_iff.mpr ⟨le_rfl, fun i ↦ Fin.elim0 i⟩)
        (maxSingleNorm_nonneg X ω)
    rw [h0]; simp
  | succ m =>
    refine le_antisymm
      (Real.iSup_le (fun i ↦ norm_le_maxSingleNorm X ω i) (maxSingleNorm_nonneg X ω))
      (maxSingleNorm_le_iff.mpr ⟨Real.iSup_nonneg fun _ ↦ norm_nonneg _,
        fun i ↦ le_ciSup (f := fun j : Fin (m + 1) ↦ ‖X j ω‖) (Set.finite_range _).bddAbove i⟩)

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hmul : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)]
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀' (Real.exp_pos (2 * x))).mpr (by linarith)

private lemma sum_measureReal_gt_le_two_mul_iSup {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    {t : ℝ} (ht : 0 ≤ t) (hle : μ.real {ω | t < ⨆ i : Fin n, ‖X i ω‖} ≤ 1 / 2) :
    ∑ i : Fin n, μ.real {ω | t < ‖X i ω‖} ≤ 2 * μ.real {ω | t < ⨆ i : Fin n, ‖X i ω‖} := by
  have _ : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let X' (i : Fin n) := (hX i).mk (X i)
  have hX'_m (i : Fin n) : Measurable (X' i) := (hX i).measurable_mk
  have h_ae (i : Fin n) : X' i =ᵐ[μ] X i := (hX i).ae_eq_mk.symm
  have h_all : ∀ᵐ ω ∂μ, ∀ i, X' i ω = X i ω := ae_all_iff.mpr h_ae
  have hind' : iIndepFun X' μ := hind.congr fun i ↦ (hX i).ae_eq_mk
  let S : Set E := {x : E | ‖x‖ ≤ t}
  have hS_m : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have hA_eq (i : Fin n) : μ.real {ω | ‖X' i ω‖ ≤ t} = 1 - μ.real {ω | t < ‖X i ω‖} := by
    have hmt : MeasurableSet {ω | t < ‖X' i ω‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.preimage (hX'_m i)
    rw [show {ω | ‖X' i ω‖ ≤ t} = ({ω | t < ‖X' i ω‖})ᶜ by ext ω; simp,
      probReal_compl_eq_one_sub hmt]
    congr 1; exact measureReal_congr (by filter_upwards [h_ae i] with ω hω; simp [hω])
  have hmax_compl :
      (⋂ i ∈ (Finset.univ : Finset (Fin n)), X' i ⁻¹' S) = {ω | (⨆ i : Fin n, ‖X' i ω‖) ≤ t} := by
    ext ω
    simp only [mem_iInter, Finset.mem_univ, true_imp_iff, Set.mem_preimage, S, mem_ofPred_eq,
      iSup_norm_eq_maxSingleNorm, maxSingleNorm_le_iff, ht, true_and]
  have hmax_meas : MeasurableSet {ω | t < ⨆ i : Fin n, ‖X' i ω‖} := by
    rw [show {ω | t < ⨆ i : Fin n, ‖X' i ω‖} =
        (⋂ i ∈ (Finset.univ : Finset (Fin n)), X' i ⁻¹' S)ᶜ by rw [hmax_compl]; ext ω; simp]
    exact (Finset.measurableSet_biInter _ fun i _ ↦ hS_m.preimage (hX'_m i)).compl
  have hprod : 1 - μ.real {ω | t < ⨆ i : Fin n, ‖X i ω‖} =
      ∏ i : Fin n, (1 - μ.real {ω | t < ‖X i ω‖}) := by
    have hto := congrArg ENNReal.toReal (hind'.meas_biInter (S := Finset.univ)
      (s := fun i ↦ X' i ⁻¹' S) (fun i _ ↦ ⟨S, hS_m, rfl⟩))
    rw [ENNReal.toReal_prod] at hto
    have hlhs : (μ (⋂ i ∈ (Finset.univ : Finset (Fin n)), X' i ⁻¹' S)).toReal =
        1 - μ.real {ω | t < ⨆ i : Fin n, ‖X i ω‖} := by
      rw [hmax_compl, show {ω | (⨆ i : Fin n, ‖X' i ω‖) ≤ t} =
          ({ω | t < ⨆ i : Fin n, ‖X' i ω‖})ᶜ by ext ω; simp,
        ← measureReal_def, probReal_compl_eq_one_sub hmax_meas]
      congr 1; exact measureReal_congr (by filter_upwards [h_all] with ω hω; simp [hω])
    rw [hlhs] at hto; rw [hto]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def]; exact hA_eq i
  have hprod_le : ∏ i : Fin n, (1 - μ.real {ω | t < ‖X i ω‖}) ≤
      Real.exp (-∑ i : Fin n, μ.real {ω | t < ‖X i ω‖}) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr measureReal_le_one)
      fun i _ ↦ by linarith [Real.add_one_le_exp (-μ.real {ω | t < ‖X i ω‖})]
  have hlow := exp_neg_two_mul_le_one_sub measureReal_nonneg hle
  linarith [Real.exp_le_exp.mp (show Real.exp (-2 * μ.real {ω | t < ⨆ i : Fin n, ‖X i ω‖}) ≤
      Real.exp (-∑ i : Fin n, μ.real {ω | t < ‖X i ω‖}) by linarith)]

private lemma integrableOn_exp_neg_div_Ioi {c a : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / c)) (Ioi a) volume :=
  (integrableOn_exp_mul_Ioi (a := -c⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hc)) a).congr_fun
    (fun t _ ↦ by dsimp only; congr 1; ring) measurableSet_Ioi

private lemma integral_exp_neg_div_Ioi {c a : ℝ} (hc : 0 < c) :
    ∫ t in Ioi a, Real.exp (-t / c) = c * Real.exp (-a / c) := by
  have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-t / c)) (fun t ↦ Real.exp ((-c⁻¹) * t)) (Ioi a) :=
    fun t _ ↦ by dsimp only; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_exp_mul_Ioi (a := -c⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hc)) a,
    show -c⁻¹ * a = -a / c by ring]
  field_simp [hc.ne']

private lemma integrableOn_measureReal_gt_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ) (hnn : ∀ ω, 0 ≤ g ω) :
    IntegrableOn (fun t : ℝ ↦ μ.real {ω | t < g ω}) (Ioi (0 : ℝ)) volume := by
  have hanti : Antitone (fun t : ℝ ↦ μ.real {ω | t < g ω}) := fun _ _ h ↦
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt h (mem_ofPred.mp hω)
  refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)],
    ← lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hnn) hg.aemeasurable]
  exact hg.lintegral_lt_top

/-- **Independent tail-truncation sum bound**: for mutually independent a.e.-measurable random
vectors `X : Fin n → Ω → E` with `‖⨆ i, ‖X i‖‖_{ψ_1} ≤ M` (`0 < M`), the sum of truncated tail
expectations above `2 * M` satisfies
`∑ i, ∫ ω, (if 2 * M < ‖X i ω‖ then ‖X i ω‖ else 0) ∂μ ≤ 2 * M`. -/
theorem sum_integral_norm_indicator_gt_le_of_iIndepFun {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    {M : ℝ} (hM : 0 < M)
    (hM_mem : MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖X i ω‖) μ)
    (hM_le : psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖X i ω‖) μ ≤ M) :
    ∑ i : Fin n, ∫ ω, (if 2 * M < ‖X i ω‖ then ‖X i ω‖ else 0) ∂μ ≤ 2 * M := by
  have _ : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ ⨆ i : Fin n, ‖X i ω‖
  have hZ_eq (ω : Ω) : Z ω = maxSingleNorm X ω := iSup_norm_eq_maxSingleNorm X ω
  have hZ_nn (ω : Ω) : 0 ≤ Z ω := hZ_eq ω ▸ maxSingleNorm_nonneg X ω
  have hZ_ae : AEStronglyMeasurable Z μ :=
    (aemeasurable_maxSingleNorm hX).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ (hZ_eq ω).symm)
  have hZ_tail (t : ℝ) (ht : 0 ≤ t) : μ.real {ω | t < Z ω} ≤ 2 * Real.exp (-t / M) := by
    have hmono : μ.real {ω | t < Z ω} ≤ μ.real {ω | t ≤ |Z ω|} :=
      measureReal_mono fun ω hω ↦ by
        simp only [mem_ofPred_eq, abs_of_nonneg (hZ_nn ω)] at hω ⊢; exact le_of_lt hω
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 Z μ) with hs0 | hs_pos
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
        exact measureReal_le_one.trans one_le_two
      · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_one hZ_ae hM_mem hs0.symm
          ht_pos] at hmono
        exact hmono.trans (by positivity)
    · refine hmono.trans ((measureReal_abs_ge_le_of_memOrliczPsi zero_lt_one hZ_ae hM_mem
        hs_pos ht).trans ?_)
      rw [Real.rpow_one, neg_div]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left ht hs_pos hM_le))) zero_le_two
  have hsum_tail (t : ℝ) (ht : 2 * M ≤ t) :
      ∑ i : Fin n, μ.real {ω | t < ‖X i ω‖} ≤ 4 * Real.exp (-t / M) := by
    have he2 : Real.exp (-2) ≤ 1 / 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 4)).mpr
        (by norm_num; linarith)
    have hhalf : μ.real {ω | t < Z ω} ≤ 1 / 2 := by
      have h2 : -t / M ≤ -2 := by rw [div_le_iff₀ hM]; linarith
      have := (Real.exp_le_exp.mpr h2).trans he2; linarith [hZ_tail t (by linarith)]
    exact (sum_measureReal_gt_le_two_mul_iSup hX hind (by linarith) hhalf).trans
      (by linarith [hZ_tail t (by linarith)])
  let W (i : Fin n) (ω : Ω) : ℝ := if 2 * M < ‖X i ω‖ then ‖X i ω‖ else 0
  have hW_nn (i : Fin n) (ω : Ω) : 0 ≤ W i ω := by dsimp [W]; split_ifs <;> positivity
  have hW_int (i : Fin n) : Integrable (W i) μ :=
    (hM_mem.integrable zero_lt_one hZ_ae).mono'
      ((Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
        continuous_norm.measurable measurable_const).comp_aemeasurable (hX i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hW_nn i ω)]; dsimp [W]; split_ifs
        · rw [hZ_eq]; exact norm_le_maxSingleNorm X ω i
        · exact hZ_nn ω)
  have hW_layer (i : Fin n) : ∫ ω, W i ω ∂μ =
      (2 * M) * μ.real {ω | 2 * M < ‖X i ω‖} + ∫ t in Ioi (2 * M), μ.real {ω | t < ‖X i ω‖} := by
    rw [(hW_int i).integral_eq_integral_meas_lt (Eventually.of_forall (hW_nn i))]
    have hint_Ioi := integrableOn_measureReal_gt_local (hW_int i) (hW_nn i)
    rw [(Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ 2 * M)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi (by linarith)))]
    have hpart1 : ∫ t in Ioc (0 : ℝ) (2 * M), μ.real {ω | t < W i ω} =
        (2 * M) * μ.real {ω | 2 * M < ‖X i ω‖} := by
      have hcongr : EqOn (fun t : ℝ ↦ μ.real {ω | t < W i ω})
          (fun _ ↦ μ.real {ω | 2 * M < ‖X i ω‖}) (Ioc 0 (2 * M)) := fun t ht ↦
        congrArg μ.real (by
          ext ω; simp only [mem_ofPred_eq, W]; split_ifs with hgt
          · exact ⟨fun _ ↦ hgt, fun _ ↦ lt_of_le_of_lt ht.2 hgt⟩
          · exact ⟨fun h ↦ absurd h (not_lt.mpr ht.1.le), fun h ↦ absurd h hgt⟩)
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by linarith)]
    have hpart2 : ∫ t in Ioi (2 * M), μ.real {ω | t < W i ω} =
        ∫ t in Ioi (2 * M), μ.real {ω | t < ‖X i ω‖} :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 2 * M < t) ↦
        congrArg μ.real (by
          ext ω; simp only [mem_ofPred_eq, W]; split_ifs with hgt
          · rfl
          · exact ⟨fun h ↦ absurd h (not_lt.mpr (by linarith)), fun h ↦ absurd (ht.trans h) hgt⟩)
    rw [hpart1, hpart2]
  have hint_exp4 : IntegrableOn (fun t : ℝ ↦ 4 * Real.exp (-t / M)) (Ioi (2 * M)) volume :=
    (integrableOn_exp_neg_div_Ioi hM).const_mul 4
  have hint_tail (i : Fin n) :
      IntegrableOn (fun t : ℝ ↦ μ.real {ω | t < ‖X i ω‖}) (Ioi (2 * M)) volume := by
    have hanti : Antitone (fun t : ℝ ↦ μ.real {ω | t < ‖X i ω‖}) := fun _ _ h ↦
      measureReal_mono fun _ hω ↦ lt_of_le_of_lt h (mem_ofPred.mp hω)
    exact hint_exp4.mono' hanti.measurable.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 2 * M < t) ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (Finset.single_le_sum (f := fun j : Fin n ↦ μ.real {ω | t < ‖X j ω‖})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i)).trans (hsum_tail t ht.le))
  have hsum_eq : ∑ i : Fin n, ∫ ω, W i ω ∂μ =
      (2 * M) * (∑ i : Fin n, μ.real {ω | 2 * M < ‖X i ω‖}) +
        ∫ t in Ioi (2 * M), ∑ i : Fin n, μ.real {ω | t < ‖X i ω‖} := by
    simp_rw [hW_layer]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint_tail i]
  rw [show (∑ i : Fin n, ∫ ω, (if 2 * M < ‖X i ω‖ then ‖X i ω‖ else 0) ∂μ) =
      ∑ i : Fin n, ∫ ω, W i ω ∂μ from rfl, hsum_eq]
  have hterm1 : (2 * M) * (∑ i : Fin n, μ.real {ω | 2 * M < ‖X i ω‖}) ≤
      8 * M * Real.exp (-2) := by
    have h := hsum_tail (2 * M) le_rfl
    rw [show -(2 * M) / M = -2 by field_simp [hM.ne']] at h; nlinarith
  have hterm2 : ∫ t in Ioi (2 * M), (∑ i : Fin n, μ.real {ω | t < ‖X i ω‖}) ≤
      4 * M * Real.exp (-2) := by
    have hle := setIntegral_mono_on (integrable_finsetSum _ fun i _ ↦ hint_tail i)
      hint_exp4 measurableSet_Ioi fun t (ht : 2 * M < t) ↦ hsum_tail t ht.le
    have hval : ∫ t in Ioi (2 * M), 4 * Real.exp (-t / M) = 4 * M * Real.exp (-2) := by
      rw [integral_const_mul, integral_exp_neg_div_Ioi hM,
        show -(2 * M) / M = -2 by field_simp [hM.ne']]; ring
    linarith
  have he2 : Real.exp (-2) ≤ 1 / 6 := by
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h3 := Real.sum_le_exp_of_nonneg zero_le_one 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.factorial] at h3; norm_num at h3; linarith
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 6)).mpr
      (by norm_num; linarith)
  nlinarith

/-! ### 2. Symmetric Matrix Helpers & Truncation Decomposition -/

section MatrixHelpers

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma isSymm_integral_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ) (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ; rw [hT]; exact integral_congr_ae hf_symm

private lemma integral_mono_loewner_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := by
    filter_upwards [hfg] with ω hω; exact Matrix.le_iff.mp hω
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_integral_local
    (hg.sub hf) (by filter_upwards [hpsd] with ω hω; exact isHermitian_iff_isSymm.mp hω.1)))
    fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, (g ω - f ω) ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ (g ω - f ω) *ᵥ v) ∂μ :=
    (L.integral_comp_comm (hg.sub hf)).symm
  rw [hL]
  exact integral_nonneg_of_ae (by filter_upwards [hpsd] with ω hω; exact hω.re_dotProduct_nonneg v)

private lemma posSemidef_sq_of_isSymm {A : Matrix d d ℝ} (hA : A.IsSymm) : (A ^ 2).PosSemidef := by
  have h : A ^ 2 = Aᴴ * A := by rw [sq, conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [h]; exact posSemidef_conjTranspose_mul_self A

private lemma integral_sq_sub_mean_le_loewner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix d d ℝ} (hX_int : Integrable X μ)
    (hXsq_int : Integrable (fun ω ↦ (X ω) ^ 2) μ) (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, (X ω) ^ 2 ∂μ := by
  set m : Matrix d d ℝ := ∫ ω', X ω' ∂μ
  let Lmul : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M * m
      map_add' := fun M N ↦ add_mul M N m
      map_smul' := fun c M ↦ smul_mul_assoc c M m }
  let Rmul : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ m * M
      map_add' := fun M N ↦ mul_add m M N
      map_smul' := fun c M ↦ mul_smul_comm c m M }
  have h1 : Integrable (fun ω ↦ X ω * m) μ := Lmul.integrable_comp hX_int
  have h2 : Integrable (fun ω ↦ m * X ω) μ := Rmul.integrable_comp hX_int
  have hsub1 : Integrable (fun ω ↦ (X ω) ^ 2 - X ω * m) μ := hXsq_int.sub h1
  have hsub2 : Integrable (fun ω ↦ ((X ω) ^ 2 - X ω * m) - m * X ω) μ := hsub1.sub h2
  have hexpand (ω : Ω) : (X ω - m) ^ 2 = ((X ω) ^ 2 - X ω * m - m * X ω) + m ^ 2 := by
    simp only [sq]; noncomm_ring
  have hint_eq : ∫ ω, (X ω - m) ^ 2 ∂μ = (∫ ω, (X ω) ^ 2 ∂μ) - m ^ 2 := by
    simp_rw [hexpand]
    rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 h2, integral_sub hXsq_int h1,
      integral_const, probReal_univ, one_smul]
    have hL : ∫ ω, X ω * m ∂μ = m * m := Lmul.integral_comp_comm hX_int
    have hR : ∫ ω, m * X ω ∂μ = m * m := Rmul.integral_comp_comm hX_int
    rw [hL, hR, ← sq]; abel
  rw [hint_eq, Matrix.le_iff]
  simpa only [sub_sub_cancel] using posSemidef_sq_of_isSymm (isSymm_integral_local hX_int hX_symm)

private lemma integral_sq_sub_mean_real_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hfsq_int : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set m : ℝ := ∫ ω', f ω' ∂μ
  have h1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) μ :=
    hfsq_int.sub (hf_int.const_mul (2 * m))
  simp_rw [show ∀ ω, (f ω - m) ^ 2 = ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 from fun _ ↦ by ring]
  rw [integral_add h1 (integrable_const _), integral_sub hfsq_int (hf_int.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg m]

private lemma inner_toEuclideanLin_sq_le_inner_sq {A : Matrix d d ℝ} (hA : A.IsSymm)
    (u : EuclideanSpace ℝ d) (hu : ‖u‖ = 1) :
    (⟪u, A.toEuclideanLin u⟫_ℝ) ^ 2 ≤ ⟪u, (A ^ 2).toEuclideanLin u⟫_ℝ := by
  have hcs := abs_real_inner_le_norm u (A.toEuclideanLin u)
  rw [hu, one_mul] at hcs
  have hsq : (⟪u, A.toEuclideanLin u⟫_ℝ) ^ 2 ≤ ‖A.toEuclideanLin u‖ ^ 2 := by
    rw [← sq_abs (⟪u, A.toEuclideanLin u⟫_ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hnorm_eq : ‖A.toEuclideanLin u‖ ^ 2 = ⟪u, (A ^ 2).toEuclideanLin u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 := A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix d d ℝ) u
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] at h1
    rw [h1, conjTranspose_eq_transpose_of_trivial, hA.eq, ← sq]
  linarith

private lemma abs_inner_toEuclideanLin_le_norm (V : Matrix d d ℝ)
    (u : EuclideanSpace ℝ d) (hu : ‖u‖ = 1) :
    |⟪u, V.toEuclideanLin u⟫_ℝ| ≤ ‖V‖ := by
  have h1 := abs_real_inner_le_norm u (V.toEuclideanLin u)
  have h2 : ‖V.toEuclideanLin u‖ ≤ ‖V‖ * ‖u‖ := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) V).le_opNorm u |>.trans_eq (by
      rw [Matrix.l2_opNorm_toEuclideanCLM])
  rw [hu, one_mul] at h1; rw [hu, mul_one] at h2
  exact h1.trans h2

private lemma inner_toEuclideanLin_le_of_le {A B : Matrix d d ℝ} (hAB : A ≤ B)
    (u : EuclideanSpace ℝ d) :
    ⟪u, A.toEuclideanLin u⟫_ℝ ≤ ⟪u, B.toEuclideanLin u⟫_ℝ := by
  have hnn : 0 ≤ star u.ofLp ⬝ᵥ (B - A) *ᵥ u.ofLp := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg _
  have heq (M : Matrix d d ℝ) : ⟪u, M.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply, dotProduct_comm]
  rw [heq A, heq B]; simp only [sub_mulVec, dotProduct_sub, sub_nonneg] at hnn; exact hnn

private lemma inner_toEuclideanLin_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℝ)
    (u : EuclideanSpace ℝ d) :
    ⟪u, (∑ i ∈ s, f i).toEuclideanLin u⟫_ℝ = ∑ i ∈ s, ⟪u, (f i).toEuclideanLin u⟫_ℝ := by
  let L : Matrix d d ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ ⟪u, X.toEuclideanLin u⟫_ℝ
      map_add' := fun X Y ↦ by simp [map_add, inner_add_right]
      map_smul' := fun c X ↦ by simp [map_smul, inner_smul_right] }
  exact map_sum L f s

private lemma weak_variance_le_norm_of_loewner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {A : Fin n → Ω → Matrix d d ℝ} {V : Matrix d d ℝ}
    (hAsym : ∀ i, ∀ᵐ ω ∂μ, (A i ω).IsSymm)
    (hAsq_int : ∀ i, Integrable (fun ω ↦ (A i ω) ^ 2) μ)
    (hV_le : ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V)
    (u : EuclideanSpace ℝ d) (hu : ‖u‖ = 1) :
    ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ ‖V‖ := by
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ⟪u, X.toEuclideanLin u⟫_ℝ
      map_add' := fun X Y ↦ by simp [map_add, inner_add_right]
      map_smul' := fun c X ↦ by simp [map_smul, inner_smul_right] }
  have hterm (i : Fin n) :
      ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
        ⟪u, (∫ ω, (A i ω) ^ 2 ∂μ).toEuclideanLin u⟫_ℝ := by
    have hcomm : ⟪u, (∫ ω, (A i ω) ^ 2 ∂μ).toEuclideanLin u⟫_ℝ =
        ∫ ω, ⟪u, ((A i ω) ^ 2).toEuclideanLin u⟫_ℝ ∂μ :=
      (L.integral_comp_comm (hAsq_int i)).symm
    rw [hcomm]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (L.integrable_comp (hAsq_int i)) ?_
    filter_upwards [hAsym i] with ω hω; exact inner_toEuclideanLin_sq_le_inner_sq hω u hu
  calc ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ
      ≤ ∑ i : Fin n, ⟪u, (∫ ω, (A i ω) ^ 2 ∂μ).toEuclideanLin u⟫_ℝ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ⟪u, (∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ).toEuclideanLin u⟫_ℝ :=
        (inner_toEuclideanLin_sum _ _ u).symm
    _ ≤ ⟪u, V.toEuclideanLin u⟫_ℝ := inner_toEuclideanLin_le_of_le hV_le u
    _ ≤ ‖V‖ := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_norm V u hu)

private lemma isSymm_l2_opNorm_eq_iSup_dense [Nonempty d] :
    ∃ (u : ℕ → EuclideanSpace ℝ d),
      (∀ q, ‖u q‖ = 1) ∧
      ∀ B : Matrix d d ℝ, B.IsSymm → ‖B‖ = ⨆ q : ℕ, |⟪u q, B.toEuclideanLin (u q)⟫_ℝ| := by
  classical
  let S : Set (EuclideanSpace ℝ d) := Metric.sphere 0 1
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense S
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty d›
    exact ⟨PiLp.single 2 i₀ (1 : ℝ), by simp [S, PiLp.norm_single]⟩
  have hs_ne : s.Nonempty := hs_dense.nonempty_iff.mpr hS_ne.to_subtype
  have _ : Countable s := hs_count.to_subtype
  have _ : Nonempty s := hs_ne.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat s
  let u : ℕ → EuclideanSpace ℝ d := fun q ↦ (e q).val.val
  have hu_norm : ∀ q : ℕ, ‖u q‖ = 1 := fun q ↦ by
    have hmem : (e q).val.val ∈ S := (e q).val.property
    simp only [S, Metric.mem_sphere, dist_zero_right] at hmem; exact hmem
  refine ⟨u, hu_norm, fun B hB ↦ ?_⟩
  have hle_q (q : ℕ) : |⟪u q, B.toEuclideanLin (u q)⟫_ℝ| ≤ ‖B‖ :=
    abs_inner_toEuclideanLin_le_norm B (u q) (hu_norm q)
  have hbdd : BddAbove (range fun q : ℕ ↦ |⟪u q, B.toEuclideanLin (u q)⟫_ℝ|) :=
    ⟨‖B‖, by rintro _ ⟨q, rfl⟩; exact hle_q q⟩
  refine le_antisymm ?_ (Real.iSup_le hle_q (norm_nonneg B))
  have hH : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)).mpr fun i ↦ ?_
  let v : EuclideanSpace ℝ d := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hv_mem : v ∈ S := by simp [S, hv_norm]
  have hv_val : |⟪v, B.toEuclideanLin v⟫_ℝ| = ‖hH.eigenvalues i‖ := by
    have heig : B.toEuclideanLin v = hH.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul,
        v] using hH.mulVec_eigenvectorBasis i
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
      Real.norm_eq_abs]
  rw [← hv_val]
  let g : S → ℝ := fun x ↦ |⟪x.val, B.toEuclideanLin x.val⟫_ℝ|
  have hg_cont : Continuous g := by
    have hlin : Continuous (fun x : S ↦ B.toEuclideanLin x.val) :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.comp continuous_subtypeVal).congr fun _ ↦ by
        simp
    exact continuous_abs.comp (continuous_subtypeVal.inner hlin)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hopen : IsOpen {x : S | g ⟨v, hv_mem⟩ - ε < g x} := isOpen_lt continuous_const hg_cont
  obtain ⟨x, hx_open, hx_s⟩ := hs_dense.inter_open_nonempty _ hopen
    ⟨⟨v, hv_mem⟩, by simp only [mem_ofPred_eq]; linarith⟩
  obtain ⟨q, hq⟩ := he ⟨x, hx_s⟩
  have hq_le := le_ciSup hbdd q
  have hlt : g ⟨v, hv_mem⟩ - ε < g x := hx_open
  have hux : u q = x.val := by dsimp [u]; rw [hq]
  dsimp only [g] at hlt; rw [← hux] at hlt; linarith

/-! ### 3. Expected Operator Norm Bound for Unbounded Symmetric Matrix Sums -/

private lemma half_le_log_of_two_le {R : ℝ} (hR : 2 ≤ R) : (1 / 2 : ℝ) ≤ Real.log R := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]; linarith
  by_contra h; push Not at h
  have : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le_two (by linarith) 2
  linarith

private lemma integral_nonneg_le_of_bernstein_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_int : Integrable Y μ) (hY_nn : ∀ ω, 0 ≤ Y ω)
    {R v b : ℝ} (hR : 2 ≤ R) (hv : 0 ≤ v) (hb : 0 < b)
    (htail : ∀ s : ℝ, 0 < s → μ.real {ω | s ≤ Y ω} ≤
      4 * R * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3))) :
    ∫ ω, Y ω ∂μ ≤ 7 * (Real.sqrt (v * Real.log R) + b * Real.log R) := by
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlog4R_pos : 0 < Real.log (4 * R) := Real.log_pos (by linarith)
  have hlog4R_le : Real.log (4 * R) ≤ 3 * Real.log R := by
    have h4 : (4 : ℝ) * R ≤ R ^ (3 : ℕ) := by
      have : (4 : ℝ) ≤ R ^ 2 := by nlinarith
      nlinarith
    have := Real.log_le_log (by linarith) h4
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  set s₀ : ℝ := Real.sqrt (4 * v * Real.log (4 * R)) + (4 / 3) * b * Real.log (4 * R)
  have hs₀_pos : 0 < s₀ := by positivity
  have hIoi := integrableOn_measureReal_gt_local hY_int hY_nn
  rw [hY_int.integral_eq_integral_meas_lt (Eventually.of_forall hY_nn),
    (Ioc_union_Ioi_eq_Ioi hs₀_pos.le).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hIoi.mono_set Ioc_subset_Ioi_self) (hIoi.mono_set (Ioi_subset_Ioi hs₀_pos.le))]
  have hpart1 : ∫ t in Ioc (0 : ℝ) s₀, μ.real {ω | t < Y ω} ≤ s₀ := by
    have h1 : ∫ t in Ioc (0 : ℝ) s₀, μ.real {ω | t < Y ω} ≤ ∫ _ in Ioc (0 : ℝ) s₀, (1 : ℝ) :=
      setIntegral_mono_on (hIoi.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun t _ ↦ measureReal_le_one (μ := μ) (s := {ω | t < Y ω})
    rwa [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hs₀_pos.le] at h1
  have hint_e : IntegrableOn (fun s : ℝ ↦ 4 * R * Real.exp (-(3 * s / (4 * b))))
      (Ioi s₀) volume := by
    have h : IntegrableOn (fun s : ℝ ↦ (4 * R) * Real.exp (-s / ((4 / 3) * b))) (Ioi s₀) volume :=
      (integrableOn_exp_neg_div_Ioi (a := s₀) (by positivity : 0 < (4 / 3) * b)).const_mul (4 * R)
    exact h.congr_fun (fun s _ ↦ by dsimp only; congr 2; field_simp [hb.ne']) measurableSet_Ioi
  have hpart2_exp : ∫ s in Ioi s₀, 4 * R * Real.exp (-(3 * s / (4 * b))) ≤ (4 / 3) * b := by
    have hrew : EqOn (fun s : ℝ ↦ 4 * R * Real.exp (-(3 * s / (4 * b))))
        (fun s ↦ (4 * R) * Real.exp (-s / ((4 / 3) * b))) (Ioi s₀) := fun s _ ↦ by
      dsimp only; congr 2; field_simp [hb.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
      integral_exp_neg_div_Ioi (by positivity : 0 < (4 / 3) * b)]
    have hs₀_ge : (4 / 3) * b * Real.log (4 * R) ≤ s₀ := by
      dsimp [s₀]; linarith [Real.sqrt_nonneg (4 * v * Real.log (4 * R))]
    have hexp : Real.exp (-s₀ / ((4 / 3) * b)) ≤ (4 * R)⁻¹ := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < 4 * R), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity : 0 < (4 / 3) * b)).mpr (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * R * ((4 / 3) * b))
    calc 4 * R * ((4 / 3) * b * Real.exp (-s₀ / ((4 / 3) * b)))
        = 4 * R * ((4 / 3) * b) * Real.exp (-s₀ / ((4 / 3) * b)) := by ring
      _ ≤ 4 * R * ((4 / 3) * b) * (4 * R)⁻¹ := hmul
      _ = (4 / 3) * b := by field_simp [show (4 * R : ℝ) ≠ 0 by linarith]
  have hpart2 : ∫ s in Ioi s₀, μ.real {ω | s < Y ω} ≤
      (4 / 3) * b + Real.sqrt (v / Real.log (4 * R)) := by
    have hlt_le (s : ℝ) : μ.real {ω | s < Y ω} ≤ μ.real {ω | s ≤ Y ω} :=
      measureReal_mono fun _ hω ↦ le_of_lt (show s < Y _ from hω)
    rcases hv.eq_or_lt with rfl | hv_pos
    · have htail0 (s : ℝ) (hs : 0 < s) :
          μ.real {ω | s < Y ω} ≤ 4 * R * Real.exp (-(3 * s / (4 * b))) := by
        refine (hlt_le s).trans ((htail s hs).trans ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
        rw [zero_add, neg_div]
        refine neg_le_neg ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      simp only [zero_div, Real.sqrt_zero, add_zero]
      exact (setIntegral_mono_on (hIoi.mono_set (Ioi_subset_Ioi hs₀_pos.le)) hint_e
        measurableSet_Ioi fun s (hs : s₀ < s) ↦ htail0 s (hs₀_pos.trans hs)).trans hpart2_exp
    · set a₁ : ℝ := Real.sqrt (4 * v * Real.log (4 * R))
      have ha₁_pos : 0 < a₁ := Real.sqrt_pos.mpr (by positivity)
      have ha₁_le : a₁ ≤ s₀ := by
        have hnn : 0 ≤ (4 / 3) * b * Real.log (4 * R) := by positivity
        dsimp [s₀, a₁]; linarith
      have ha₁_sq : a₁ ^ 2 = 4 * v * Real.log (4 * R) := Real.sq_sqrt (by positivity)
      have htail_split (s : ℝ) (hs : s₀ < s) :
          μ.real {ω | s < Y ω} ≤
            (s / a₁) * (4 * R * Real.exp (-(s ^ 2 / (4 * v)))) +
              4 * R * Real.exp (-(3 * s / (4 * b))) := by
        have hs_pos : 0 < s := hs₀_pos.trans hs
        have h1 : μ.real {ω | s < Y ω} ≤
            4 * R * Real.exp (-(s ^ 2 / (4 * v))) + 4 * R * Real.exp (-(3 * s / (4 * b))) := by
          refine (hlt_le s).trans ((htail s hs_pos).trans ?_)
          have hden_pos : 0 < v + b * s / 3 := by positivity
          rcases le_total (b * s / 3) v with hle | hle
          · have h2 : Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) ≤
                Real.exp (-(s ^ 2 / (4 * v))) := by
              rw [neg_div]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
              rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
            nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * R by linarith),
              show 0 ≤ 4 * R * Real.exp (-(3 * s / (4 * b))) by positivity]
          · have h2 : Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) ≤
                Real.exp (-(3 * s / (4 * b))) := by
              rw [neg_div]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
              rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
            nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * R by linarith),
              show 0 ≤ 4 * R * Real.exp (-(s ^ 2 / (4 * v))) by positivity]
        have hge1 : 1 ≤ s / a₁ := (one_le_div ha₁_pos).mpr (ha₁_le.trans hs.le)
        nlinarith [show 0 ≤ 4 * R * Real.exp (-(s ^ 2 / (4 * v))) by positivity]
      have hgauss_int : IntegrableOn
          (fun s : ℝ ↦ (s / a₁) * (4 * R * Real.exp (-(s ^ 2 / (4 * v))))) (Ioi s₀) volume := by
        have h1 : IntegrableOn
            (fun s : ℝ ↦ (4 * R / a₁) * (s * Real.exp (-(4 * v)⁻¹ * s ^ 2))) (Ioi s₀) volume :=
          ((integrable_mul_exp_neg_mul_sq (b := (4 * v)⁻¹) (by positivity)).integrableOn
            (s := Ioi s₀)).const_mul (4 * R / a₁)
        exact h1.congr_fun (fun s _ ↦ by
          dsimp only; rw [show -(4 * v)⁻¹ * s ^ 2 = -(s ^ 2 / (4 * v)) by ring]; ring)
          measurableSet_Ioi
      have hgauss_val :
          ∫ s in Ioi s₀, (s / a₁) * (4 * R * Real.exp (-(s ^ 2 / (4 * v)))) ≤
            Real.sqrt (v / Real.log (4 * R)) := by
        let F (s : ℝ) : ℝ := -(8 * R * v / a₁) * Real.exp (-(s ^ 2 / (4 * v)))
        have hF_deriv (s : ℝ) :
            HasDerivAt F ((s / a₁) * (4 * R * Real.exp (-(s ^ 2 / (4 * v))))) s := by
          have hd1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / (4 * v))) (-(2 * s / (4 * v))) s := by
            convert ((hasDerivAt_pow 2 s).div_const (4 * v)).neg using 1; ring
          convert (hd1.exp.const_mul (-(8 * R * v / a₁))) using 1
          field_simp [hv_pos.ne', ha₁_pos.ne']; ring
        have hF_tendsto : Tendsto F atTop (nhds 0) := by
          have hq : Tendsto (fun s : ℝ ↦ -(s ^ 2 / (4 * v))) atTop atBot := by
            have h1 : Tendsto (fun s : ℝ ↦ (4 * v)⁻¹ * (s * s)) atTop atTop :=
              (tendsto_id.atTop_mul_atTop₀ tendsto_id).const_mul_atTop (by positivity)
            exact tendsto_neg_atTop_atBot.comp (h1.congr fun s ↦ by ring)
          simpa [F] using (Real.tendsto_exp_atBot.comp hq).const_mul (-(8 * R * v / a₁))
        rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hF_deriv s) hgauss_int hF_tendsto,
          zero_sub]
        have hs₀_sq : 4 * v * Real.log (4 * R) ≤ s₀ ^ 2 := by nlinarith
        have hexp_le : Real.exp (-(s₀ ^ 2 / (4 * v))) ≤ (4 * R)⁻¹ := by
          rw [← Real.exp_log (by linarith : (0 : ℝ) < 4 * R), ← Real.exp_neg]
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [show -F s₀ = (8 * R * v / a₁) * Real.exp (-(s₀ ^ 2 / (4 * v))) by dsimp [F]; ring]
        calc (8 * R * v / a₁) * Real.exp (-(s₀ ^ 2 / (4 * v)))
            ≤ (8 * R * v / a₁) * (4 * R)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 2 * v / a₁ := by field_simp [show (4 * R : ℝ) ≠ 0 by linarith, ha₁_pos.ne']; ring
          _ = Real.sqrt (v / Real.log (4 * R)) := by
              rw [← Real.sqrt_sq (show 0 ≤ 2 * v / a₁ by positivity), div_pow, ha₁_sq]
              congr 1; field_simp [hv_pos.ne', hlog4R_pos.ne']; ring
      have hmono := setIntegral_mono_on (hIoi.mono_set (Ioi_subset_Ioi hs₀_pos.le))
        (hgauss_int.add hint_e) measurableSet_Ioi fun s (hs : s₀ < s) ↦ htail_split s hs
      have hadd := integral_add hgauss_int hint_e
      change ∫ s in Ioi s₀, μ.real {ω | s < Y ω} ≤
        ∫ s in Ioi s₀, ((s / a₁) * (4 * R * Real.exp (-(s ^ 2 / (4 * v)))) +
          4 * R * Real.exp (-(3 * s / (4 * b)))) at hmono
      linarith
  have hlog4R_ge1 : 1 ≤ Real.log (4 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans Real.exp_one_lt_d9.le (by linarith)
  have hlogR_ge := half_le_log_of_two_le hR
  have hsqrt_le : Real.sqrt (4 * v * Real.log (4 * R)) + Real.sqrt (v / Real.log (4 * R)) ≤
      6 * Real.sqrt (v * Real.log R) := by
    have h12 : Real.sqrt (4 * v * Real.log (4 * R)) ≤ 4 * Real.sqrt (v * Real.log R) := by
      have h1 : Real.sqrt (4 * v * Real.log (4 * R)) ≤ Real.sqrt (12 * (v * Real.log R)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : Real.sqrt (12 * (v * Real.log R)) = Real.sqrt 12 * Real.sqrt (v * Real.log R) :=
        Real.sqrt_mul (by norm_num) _
      have h3 : Real.sqrt 12 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (v * Real.log R)]
    have h2 : Real.sqrt (v / Real.log (4 * R)) ≤ 2 * Real.sqrt (v * Real.log R) := by
      have hv_div : v / Real.log (4 * R) ≤ 2 * (v * Real.log R) := by
        rw [div_le_iff₀ hlog4R_pos]
        have hprod : (1 : ℝ) ≤ 2 * Real.log R * Real.log (4 * R) := by nlinarith
        nlinarith
      have hsq := Real.sqrt_le_sqrt hv_div
      rw [Real.sqrt_mul zero_le_two] at hsq
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg (v * Real.log R)]
    linarith
  have hb_le : (4 / 3) * b * Real.log (4 * R) + (4 / 3) * b ≤ 7 * (b * Real.log R) := by
    have h1 : (4 / 3) * b * Real.log (4 * R) ≤ 4 * (b * Real.log R) := by nlinarith
    have h2 : (4 / 3) * b ≤ 3 * (b * Real.log R) := by nlinarith
    linarith
  have hs₀_eq : s₀ = Real.sqrt (4 * v * Real.log (4 * R)) + (4 / 3) * b * Real.log (4 * R) := rfl
  have hsqrt_nn : 0 ≤ Real.sqrt (v * Real.log R) := Real.sqrt_nonneg _
  linarith

private lemma bounded_symm_truncation_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {A : Fin n → Ω → Matrix d d ℝ} {V : Matrix d d ℝ} {M : ℝ}
    (hind : iIndepFun A μ) (hAm : ∀ i, AEMeasurable (A i) μ)
    (hAsym : ∀ i, ∀ᵐ ω ∂μ, (A i ω).IsSymm) (hAmean : ∀ i, ∫ ω, A i ω ∂μ = 0)
    (hV_le : ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V)
    (hM_pos : 0 < M) (hM_mem : MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ)
    (hM_le : psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ≤ M) :
    ∃ (A₀ B' B'' : Fin n → Ω → Matrix d d ℝ),
      (∀ i, Measurable (A₀ i)) ∧ (∀ i, Measurable (B' i)) ∧ (∀ i, Measurable (B'' i)) ∧
      (∀ᵐ ω ∂μ, ∀ i, A₀ i ω = A i ω) ∧
      (∀ i ω, A₀ i ω = B' i ω + B'' i ω) ∧
      iIndepFun B' μ ∧ iIndepFun B'' μ ∧
      (∀ i ω, (B' i ω).IsSymm) ∧ (∀ i, ∫ ω, B' i ω ∂μ = 0) ∧
      (∀ i ω, ‖B' i ω‖ ≤ 4 * M) ∧
      (∑ i : Fin n, ∫ ω, (B' i ω) ^ 2 ∂μ ≤ V) ∧
      (∀ i, Integrable (A₀ i) μ) ∧ (∀ i, Integrable (B' i) μ) ∧ (∀ i, Integrable (B'' i) μ) ∧
      (∀ i, Integrable (fun ω ↦ (B' i ω) ^ 2) μ) ∧
      (∀ u : EuclideanSpace ℝ d, ‖u‖ = 1 →
        ∑ i : Fin n, ∫ ω, (⟪u, (B' i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
          ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ) ∧
      (∫ ω, ‖∑ i : Fin n, B'' i ω‖ ∂μ ≤ 4 * M) ∧
      MemOrliczPsi 1 (maxSingleNorm B'') μ ∧
      psiOrliczNorm 1 (maxSingleNorm B'') μ ≤ (1 + 2 / Real.log 2) * M := by
  let symProj (X : Matrix d d ℝ) : Matrix d d ℝ := if X.IsSymm then X else 0
  have hsymProj_m : Measurable symProj := by
    classical
    have hclosed : IsClosed {X : Matrix d d ℝ | X.IsSymm} := by
      have hcont : Continuous (fun X : Matrix d d ℝ ↦ Xᵀ) :=
        (LinearMap.toContinuousLinearMap
          { toFun := transpose, map_add' := transpose_add,
            map_smul' := transpose_smul } : Matrix d d ℝ →L[ℝ] Matrix d d ℝ).continuous
      exact isClosed_eq hcont continuous_id
    exact Measurable.ite hclosed.measurableSet measurable_id measurable_const
  let A₀ (i : Fin n) (ω : Ω) : Matrix d d ℝ := symProj ((hAm i).mk (A i) ω)
  have hA₀_m (i : Fin n) : Measurable (A₀ i) := hsymProj_m.comp (hAm i).measurable_mk
  have hA₀_ae (i : Fin n) : A₀ i =ᵐ[μ] A i := by
    filter_upwards [(hAm i).ae_eq_mk, hAsym i] with ω hmk hsym
    dsimp [A₀, symProj]; rw [← hmk]; simp [hsym]
  have hA₀_all : ∀ᵐ ω ∂μ, ∀ i, A₀ i ω = A i ω := ae_all_iff.mpr hA₀_ae
  have hA₀_symm (i : Fin n) (ω : Ω) : (A₀ i ω).IsSymm := by
    dsimp [A₀, symProj]; split_ifs with h; exacts [h, isSymm_zero]
  have hA₀_ind : iIndepFun A₀ μ := hind.congr fun i ↦ (hA₀_ae i).symm
  have hA₀_mean (i : Fin n) : ∫ ω, A₀ i ω ∂μ = 0 := by
    rw [integral_congr_ae (hA₀_ae i), hAmean i]
  have hA₀_var : ∑ i : Fin n, ∫ ω, (A₀ i ω) ^ 2 ∂μ ≤ V := by
    have heq : ∑ i : Fin n, ∫ ω, (A₀ i ω) ^ 2 ∂μ = ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ((hA₀_ae i).mono fun ω hω ↦ by simp [hω])
    rw [heq]; exact hV_le
  have hZ₀_ae : (fun ω ↦ ⨆ i : Fin n, ‖A₀ i ω‖) =ᵐ[μ] fun ω ↦ ⨆ i : Fin n, ‖A i ω‖ :=
    hA₀_all.mono fun ω hω ↦ by simp [hω]
  have hM₀_mem : MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A₀ i ω‖) μ := by
    rwa [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hZ₀_ae]
  have hM₀_le : psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A₀ i ω‖) μ ≤ M := by
    rwa [psiOrliczNorm_congr_ae hZ₀_ae]
  let φ₁ (X : Matrix d d ℝ) : Matrix d d ℝ := if ‖X‖ ≤ 2 * M then X else 0
  let φ₂ (X : Matrix d d ℝ) : Matrix d d ℝ := if 2 * M < ‖X‖ then X else 0
  have hφ₁_m : Measurable φ₁ := Measurable.ite
    (isClosed_le continuous_norm continuous_const).measurableSet measurable_id measurable_const
  have hφ₂_m : Measurable φ₂ := Measurable.ite
    (isOpen_lt continuous_const continuous_norm).measurableSet measurable_id measurable_const
  let A' (i : Fin n) (ω : Ω) : Matrix d d ℝ := φ₁ (A₀ i ω)
  let A'' (i : Fin n) (ω : Ω) : Matrix d d ℝ := φ₂ (A₀ i ω)
  let B' (i : Fin n) (ω : Ω) : Matrix d d ℝ := A' i ω - ∫ ω', A' i ω' ∂μ
  let B'' (i : Fin n) (ω : Ω) : Matrix d d ℝ := A'' i ω - ∫ ω', A'' i ω' ∂μ
  have hA'_m (i : Fin n) : Measurable (A' i) := hφ₁_m.comp (hA₀_m i)
  have hA''_m (i : Fin n) : Measurable (A'' i) := hφ₂_m.comp (hA₀_m i)
  have hB'_m (i : Fin n) : Measurable (B' i) := (hA'_m i).sub measurable_const
  have hB''_m (i : Fin n) : Measurable (B'' i) := (hA''_m i).sub measurable_const
  have hA'_bdd (i : Fin n) (ω : Ω) : ‖A' i ω‖ ≤ 2 * M := by
    dsimp [A', φ₁]; split_ifs with h; exacts [h, by simpa using (by positivity : 0 ≤ 2 * M)]
  have hA'_int (i : Fin n) : Integrable (A' i) μ :=
    Integrable.of_bound (hA'_m i).aestronglyMeasurable (2 * M) (Eventually.of_forall (hA'_bdd i))
  have hZ₀_aesm : AEStronglyMeasurable (fun ω ↦ ⨆ i : Fin n, ‖A₀ i ω‖) μ :=
    (aemeasurable_maxSingleNorm fun i ↦ (hA₀_m i).aemeasurable).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ (iSup_norm_eq_maxSingleNorm A₀ ω).symm)
  have hA₀_int (i : Fin n) : Integrable (A₀ i) μ :=
    (hM₀_mem.integrable zero_lt_one hZ₀_aesm).mono' (hA₀_m i).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [iSup_norm_eq_maxSingleNorm]; exact norm_le_maxSingleNorm A₀ ω i)
  have hA₀_sq_int (i : Fin n) : Integrable (fun ω ↦ (A₀ i ω) ^ 2) μ := by
    have hZsq : Integrable (fun ω ↦ (⨆ j : Fin n, ‖A₀ j ω‖) ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (hM₀_mem.memLp zero_lt_one hZ₀_aesm 2).integrable_sq
    refine hZsq.mono' ((hA₀_m i).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have h1 : ‖(A₀ i ω) ^ 2‖ ≤ ‖A₀ i ω‖ ^ 2 := norm_pow_le' _ (by omega)
    have h2 : ‖A₀ i ω‖ ≤ ⨆ j : Fin n, ‖A₀ j ω‖ := by
      rw [iSup_norm_eq_maxSingleNorm]; exact norm_le_maxSingleNorm A₀ ω i
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have hA'_sq_int (i : Fin n) : Integrable (fun ω ↦ (A' i ω) ^ 2) μ :=
    Integrable.of_bound ((hA'_m i).pow_const 2).aestronglyMeasurable ((2 * M) ^ 2)
      (Eventually.of_forall fun ω ↦
        (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) (hA'_bdd i ω) 2))
  have hA''_int (i : Fin n) : Integrable (A'' i) μ :=
    (hA₀_int i).norm.mono' (hA''_m i).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      dsimp [A'', φ₂]; split_ifs; exacts [le_rfl, by simp])
  have hA₀_decomp (i : Fin n) (ω : Ω) : A₀ i ω = A' i ω + A'' i ω := by
    dsimp [A', A'', φ₁, φ₂]; by_cases h : ‖A₀ i ω‖ ≤ 2 * M
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hB_decomp (i : Fin n) (ω : Ω) : A₀ i ω = B' i ω + B'' i ω := by
    have hm_sum : (∫ ω', A' i ω' ∂μ) + (∫ ω', A'' i ω' ∂μ) = 0 := by
      rw [← integral_add (hA'_int i) (hA''_int i),
        show (fun ω' ↦ A' i ω' + A'' i ω') = A₀ i from funext fun ω' ↦ (hA₀_decomp i ω').symm,
        hA₀_mean i]
    have hcalc : B' i ω + B'' i ω =
        (A' i ω + A'' i ω) - ((∫ ω', A' i ω' ∂μ) + ∫ ω', A'' i ω' ∂μ) := by
      dsimp [B', B'']; abel
    rw [hcalc, hm_sum, sub_zero, ← hA₀_decomp i ω]
  have hA'_symm (i : Fin n) (ω : Ω) : (A' i ω).IsSymm := by
    dsimp [A', φ₁]; split_ifs; exacts [hA₀_symm i ω, isSymm_zero]
  have hB'_symm (i : Fin n) (ω : Ω) : (B' i ω).IsSymm :=
    (hA'_symm i ω).sub (isSymm_integral_local (hA'_int i) (Eventually.of_forall (hA'_symm i)))
  have hB'_bdd (i : Fin n) (ω : Ω) : ‖B' i ω‖ ≤ 4 * M := by
    have hm_le : ‖∫ ω', A' i ω' ∂μ‖ ≤ 2 * M :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono (hA'_int i).norm (integrable_const (2 * M)) (hA'_bdd i)).trans_eq (by simp)
    exact (norm_sub_le _ _).trans (by linarith [hA'_bdd i ω])
  have hB'_var : ∑ i : Fin n, ∫ ω, (B' i ω) ^ 2 ∂μ ≤ V := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hA₀_var
    refine (integral_sq_sub_mean_le_loewner (hA'_int i) (hA'_sq_int i)
      (Eventually.of_forall (hA'_symm i))).trans ?_
    refine integral_mono_loewner_local (hA'_sq_int i) (hA₀_sq_int i)
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp [A', φ₁]; split_ifs
    · exact le_rfl
    · rw [zero_pow (by decide : 2 ≠ 0), Matrix.le_iff, sub_zero]
      exact posSemidef_sq_of_isSymm (hA₀_symm i ω)
  have hB'_weak (u : EuclideanSpace ℝ d) (hu : ‖u‖ = 1) :
      ∑ i : Fin n, ∫ ω, (⟪u, (B' i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
        ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ := by
    have heq_w : ∑ i : Fin n, ∫ ω, (⟪u, (A₀ i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ =
        ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ((hA₀_ae i).mono fun ω hω ↦ by simp [hω])
    rw [← heq_w]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ ⟪u, X.toEuclideanLin u⟫_ℝ
        map_add' := fun X Y ↦ by simp [map_add, inner_add_right]
        map_smul' := fun c X ↦ by simp [map_smul, inner_smul_right] }
    have hL_comm : L (∫ ω', A' i ω' ∂μ) = ∫ ω', L (A' i ω') ∂μ :=
      (L.integral_comp_comm (hA'_int i)).symm
    have hf_eq (ω : Ω) : ⟪u, (B' i ω).toEuclideanLin u⟫_ℝ =
        L (A' i ω) - ∫ ω', L (A' i ω') ∂μ := by
      rw [← hL_comm]; dsimp [B', L]; simp [map_sub, inner_sub_right]
    have hf_sq : Integrable (fun ω ↦ (L (A' i ω)) ^ 2) μ :=
      Integrable.of_bound ((L.continuous.measurable.comp (hA'_m i)).pow_const
        2).aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_inner_toEuclideanLin_le_norm (A' i ω) u hu).trans (hA'_bdd i ω)) 2)
    have hA₀u_sq : Integrable (fun ω ↦ (⟪u, (A₀ i ω).toEuclideanLin u⟫_ℝ) ^ 2) μ :=
      (L.integrable_comp (hA₀_sq_int i)).mono'
        ((L.continuous.measurable.comp (hA₀_m i)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact inner_toEuclideanLin_sq_le_inner_sq (hA₀_symm i ω) u hu)
    simp_rw [hf_eq]
    refine (integral_sq_sub_mean_real_le (L.integrable_comp (hA'_int i)) hf_sq).trans ?_
    refine integral_mono hf_sq hA₀u_sq fun ω ↦ ?_
    dsimp [L, A', φ₁]; split_ifs
    · exact le_rfl
    · simp only [map_zero, LinearMap.zero_apply, inner_zero_right, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  have hnorm_A'' (i : Fin n) (ω : Ω) :
      ‖A'' i ω‖ = if 2 * M < ‖A₀ i ω‖ then ‖A₀ i ω‖ else 0 := by
    dsimp [A'', φ₂]; split_ifs <;> simp
  have hsum_A''_le : ∑ i : Fin n, ∫ ω, ‖A'' i ω‖ ∂μ ≤ 2 * M := by
    simpa only [hnorm_A''] using sum_integral_norm_indicator_gt_le_of_iIndepFun
      (fun i ↦ (hA₀_m i).aemeasurable) hA₀_ind hM_pos hM₀_mem hM₀_le
  have hB''_int_i (i : Fin n) : Integrable (B'' i) μ := (hA''_int i).sub (integrable_const _)
  have hB''_exp : ∫ ω, ‖∑ i : Fin n, B'' i ω‖ ∂μ ≤ 4 * M := by
    have hstep1 : ∫ ω, ‖∑ i : Fin n, B'' i ω‖ ∂μ ≤ ∑ i : Fin n, ∫ ω, ‖B'' i ω‖ ∂μ := by
      rw [← integral_finsetSum _ fun i _ ↦ (hB''_int_i i).norm]
      exact integral_mono (integrable_finsetSum _ fun i _ ↦ hB''_int_i i).norm
        (integrable_finsetSum _ fun i _ ↦ (hB''_int_i i).norm) (fun ω ↦ norm_sum_le _ _)
    have hstep2 (i : Fin n) : ∫ ω, ‖B'' i ω‖ ∂μ ≤ 2 * ∫ ω, ‖A'' i ω‖ ∂μ := by
      have h1 := integral_mono (hB''_int_i i).norm ((hA''_int i).norm.add (integrable_const _))
        (fun ω ↦ norm_sub_le _ _)
      have hadd := integral_add (hA''_int i).norm (integrable_const ‖∫ ω', A'' i ω' ∂μ‖)
      change ∫ ω, ‖B'' i ω‖ ∂μ ≤ ∫ ω, (‖A'' i ω‖ + ‖∫ ω', A'' i ω' ∂μ‖) ∂μ at h1
      rw [hadd, integral_const, probReal_univ, one_smul] at h1
      linarith [norm_integral_le_integral_norm (μ := μ) (A'' i)]
    calc ∫ ω, ‖∑ i : Fin n, B'' i ω‖ ∂μ
        ≤ ∑ i : Fin n, ∫ ω, ‖B'' i ω‖ ∂μ := hstep1
      _ ≤ ∑ i : Fin n, 2 * ∫ ω, ‖A'' i ω‖ ∂μ := Finset.sum_le_sum fun i _ ↦ hstep2 i
      _ = 2 * ∑ i : Fin n, ∫ ω, ‖A'' i ω‖ ∂μ := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * M := by linarith
  have hmean_A''_le (i : Fin n) : ‖∫ ω', A'' i ω' ∂μ‖ ≤ 2 * M :=
    (norm_integral_le_integral_norm (μ := μ) (A'' i)).trans <|
      (Finset.single_le_sum (f := fun j : Fin n ↦ ∫ ω, ‖A'' j ω‖ ∂μ)
        (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans hsum_A''_le
  have hmax_B''_le (ω : Ω) :
      |maxSingleNorm B'' ω| ≤ |(⨆ i : Fin n, ‖A₀ i ω‖) + 2 * M| := by
    rw [abs_of_nonneg (maxSingleNorm_nonneg B'' ω),
      abs_of_nonneg (add_nonneg (iSup_norm_eq_maxSingleNorm A₀ ω ▸ maxSingleNorm_nonneg A₀ ω)
        (by positivity)), maxSingleNorm_le_iff]
    refine ⟨by linarith [iSup_norm_eq_maxSingleNorm A₀ ω ▸ maxSingleNorm_nonneg A₀ ω], fun i ↦ ?_⟩
    have hA''_le : ‖A'' i ω‖ ≤ ⨆ j : Fin n, ‖A₀ j ω‖ := by
      have h1 : ‖A'' i ω‖ ≤ ‖A₀ i ω‖ := by dsimp [A'', φ₂]; split_ifs; exacts [le_rfl, by simp]
      exact h1.trans (by rw [iSup_norm_eq_maxSingleNorm]; exact norm_le_maxSingleNorm A₀ ω i)
    exact (norm_sub_le _ _).trans (add_le_add hA''_le (hmean_A''_le i))
  have hconst_mem : MemOrliczPsi 1 (fun _ : Ω ↦ 2 * M) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]; exact ENNReal.ofReal_ne_top
  have hsum_mem_orlicz : MemOrliczPsi 1
      ((fun ω ↦ ⨆ i : Fin n, ‖A₀ i ω‖) + fun _ : Ω ↦ 2 * M) μ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hM₀_mem, hconst_mem⟩))
      (eOrliczPsiNorm_add_le zero_lt_one le_rfl hZ₀_aesm aestronglyMeasurable_const)
  have hmax_B''_norm : psiOrliczNorm 1 (maxSingleNorm B'') μ ≤ (1 + 2 / Real.log 2) * M := by
    have h1 := (psiOrliczNorm_mono_ae zero_lt_one hsum_mem_orlicz
      (Eventually.of_forall hmax_B''_le)).trans
      (psiOrliczNorm_add_le zero_lt_one le_rfl hZ₀_aesm aestronglyMeasurable_const hM₀_mem
        hconst_mem)
    rw [div_self one_ne_zero, sub_self, Real.rpow_zero, one_mul, psiOrliczNorm_const zero_lt_one,
      abs_of_pos (by positivity), div_self one_ne_zero, Real.rpow_one] at h1
    linarith [show (1 + 2 / Real.log 2) * M = M + 2 * M / Real.log 2 by ring]
  exact ⟨A₀, B', B'', hA₀_m, hB'_m, hB''_m, hA₀_all, hB_decomp,
    hA₀_ind.comp (fun i X ↦ φ₁ X - ∫ ω', A' i ω' ∂μ) (fun _ ↦ hφ₁_m.sub measurable_const),
    hA₀_ind.comp (fun i X ↦ φ₂ X - ∫ ω', A'' i ω' ∂μ) (fun _ ↦ hφ₂_m.sub measurable_const),
    hB'_symm, fun i ↦ by dsimp [B']; rw [integral_sub (hA'_int i) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self],
    hB'_bdd, hB'_var, hA₀_int, fun i ↦ (hA'_int i).sub (integrable_const _), hB''_int_i,
    fun i ↦ Integrable.of_bound ((hB'_m i).pow_const 2).aestronglyMeasurable ((4 * M) ^ 2)
      (Eventually.of_forall fun ω ↦
        (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) (hB'_bdd i ω) 2)),
    hB'_weak, hB''_exp, ne_top_of_le_ne_top hsum_mem_orlicz
      (eOrliczPsiNorm_mono_ae zero_lt_one (Eventually.of_forall hmax_B''_le)), hmax_B''_norm⟩

end MatrixHelpers

private lemma ae_sum_eq_zero_of_psiOrliczNorm_le_zero {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ)
    (hmem : MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖X i ω‖) μ)
    (hle : psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖X i ω‖) μ ≤ 0) :
    (fun ω ↦ ‖∑ i : Fin n, X i ω‖) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
  have hZ_ae : AEStronglyMeasurable (fun ω ↦ ⨆ i : Fin n, ‖X i ω‖) μ :=
    (aemeasurable_maxSingleNorm hX).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ (iSup_norm_eq_maxSingleNorm X ω).symm)
  have hZ0 : (fun ω ↦ ⨆ i : Fin n, ‖X i ω‖) =ᵐ[μ] 0 :=
    (eOrliczPsiNorm_eq_zero_iff zero_lt_one hZ_ae).mp
      ((ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm hle (psiOrliczNorm_nonneg _ _ _)) |>.resolve_right hmem)
  filter_upwards [hZ0] with ω hω
  have hi0 (i : Fin n) : X i ω = 0 := norm_le_zero_iff.mp <| by
    calc ‖X i ω‖ ≤ maxSingleNorm X ω := norm_le_maxSingleNorm X ω i
      _ = ⨆ j : Fin n, ‖X j ω‖ := (iSup_norm_eq_maxSingleNorm X ω).symm
      _ = 0 := hω
  simp [hi0]

private lemma integral_norm_sum_bdd_symm_le {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {B' : Fin n → Ω → Matrix d d ℝ} {V : Matrix d d ℝ} {M : ℝ}
    (hB'_ind : iIndepFun B' μ) (hB'_m : ∀ i, Measurable (B' i))
    (hB'_symm : ∀ i ω, (B' i ω).IsSymm) (hB'_mean : ∀ i, ∫ ω, B' i ω ∂μ = 0)
    (hM_pos : 0 < M) (hB'_bdd : ∀ i ω, ‖B' i ω‖ ≤ 4 * M)
    (hV : V.PosSemidef) (hB'_var : ∑ i : Fin n, ∫ ω, (B' i ω) ^ 2 ∂μ ≤ V)
    (hB'_int : ∀ i, Integrable (B' i) μ) :
    ∫ ω, ‖∑ i : Fin n, B' i ω‖ ∂μ ≤
      7 * (Real.sqrt (‖V‖ * Real.log (max 2 V.intrinsicDim)) +
        (4 * M) * Real.log (max 2 V.intrinsicDim)) := by
  refine integral_nonneg_le_of_bernstein_tail
    (integrable_finsetSum _ fun i _ ↦ hB'_int i).norm (fun _ ↦ norm_nonneg _)
    (le_max_left 2 V.intrinsicDim) (norm_nonneg V) (by positivity) fun s hs ↦ ?_
  have hbern := intrinsic_matrix_bernstein_norm hB'_ind (fun i ↦ (hB'_m i).aemeasurable)
    (b := 4 * M) (by positivity) (fun i _ ↦ Eventually.of_forall (hB'_symm i))
    (fun i _ ↦ hB'_mean i) (fun i _ ↦ Eventually.of_forall (hB'_bdd i)) hV hB'_var hs.le (Or.inl hs)
  exact hbern.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right 2 V.intrinsicDim) (by norm_num)) (Real.exp_nonneg _))

/-- **Expected operator norm bound for unbounded independent symmetric matrix sums**:
there exists an absolute constant `C > 0` such that for any mutually independent a.e.-measurable
symmetric mean-zero random matrices `A : Fin n → Ω → Matrix d d ℝ` with
`∑ i, ∫ (A i) ^ 2 ≤ V` (`V.PosSemidef`) and `‖⨆ i, ‖A i‖‖_{ψ_1} ≤ M` (`0 ≤ M`),
`∫ ω, ‖∑ i, A i ω‖ ∂μ ≤ C * (√(‖V‖ * log rTilde) + M * log rTilde)` where
`rTilde = max 2 V.intrinsicDim`. -/
theorem exists_integral_norm_sum_symm_matrix_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
        {A : Fin n → Ω → Matrix d d ℝ} {V : Matrix d d ℝ} {M : ℝ},
        iIndepFun A μ → (∀ i, AEMeasurable (A i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, (A i ω).IsSymm) → (∀ i, ∫ ω, A i ω ∂μ = 0) →
        V.PosSemidef → ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V →
        0 ≤ M → MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ →
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ≤ M →
        ∫ ω, ‖∑ i : Fin n, A i ω‖ ∂μ ≤
          C * (Real.sqrt (‖V‖ * Real.log (max 2 V.intrinsicDim)) +
            M * Real.log (max 2 V.intrinsicDim)) := by
  refine ⟨36, by norm_num, fun {d Ω} _ _ _ {μ} _ {n A V M} hind hAm hAsym hAmean hV hV_le hM
      hM_mem hM_le ↦ ?_⟩
  set rTilde : ℝ := max 2 V.intrinsicDim
  have hlogr_ge := half_le_log_of_two_le (le_max_left 2 V.intrinsicDim)
  rcases hM.eq_or_lt with rfl | hM_pos
  · rw [integral_congr_ae (ae_sum_eq_zero_of_psiOrliczNorm_le_zero hAm hM_mem hM_le), integral_zero]
    positivity
  · obtain ⟨A₀, B', B'', _, hB'_m, _, hA₀_all, hB_decomp, hB'_ind, _, hB'_symm, hB'_mean,
      hB'_bdd, hB'_var, hA₀_int, hB'_int, hB''_int, _, _, hB''_exp, _, _⟩ :=
      bounded_symm_truncation_decomp hind hAm hAsym hAmean hV_le hM_pos hM_mem hM_le
    have hB'_sum_int : Integrable (fun ω ↦ ‖∑ i : Fin n, B' i ω‖) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hB'_int i).norm
    have hB''_sum_int : Integrable (fun ω ↦ ‖∑ i : Fin n, B'' i ω‖) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hB''_int i).norm
    have hB'_exp := integral_norm_sum_bdd_symm_le hB'_ind hB'_m hB'_symm hB'_mean hM_pos hB'_bdd
      hV hB'_var hB'_int
    have hcongr : ∫ ω, ‖∑ i : Fin n, A i ω‖ ∂μ = ∫ ω, ‖∑ i : Fin n, A₀ i ω‖ ∂μ :=
      integral_congr_ae (hA₀_all.mono fun ω hω ↦ by simp [hω])
    have hsplit : ∫ ω, ‖∑ i : Fin n, A₀ i ω‖ ∂μ ≤
        (∫ ω, ‖∑ i : Fin n, B' i ω‖ ∂μ) + ∫ ω, ‖∑ i : Fin n, B'' i ω‖ ∂μ := by
      rw [← integral_add hB'_sum_int hB''_sum_int]
      refine integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hA₀_int i).norm
        (hB'_sum_int.add hB''_sum_int) fun ω ↦ ?_
      rw [show ∑ i : Fin n, A₀ i ω = (∑ i : Fin n, B' i ω) + ∑ i : Fin n, B'' i ω by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hB_decomp i ω]
      exact norm_add_le _ _
    have hsqrt_nn : 0 ≤ Real.sqrt (‖V‖ * Real.log rTilde) := Real.sqrt_nonneg _
    rw [hcongr]; nlinarith

/-! ### 4. Klochkov–Zhivotovskiy (2020) Proposition 4.1 -/

private lemma kle_subgaussian_exp_le_half_exp {σEff M t σsq : ℝ} (hσ : 0 ≤ σEff)
    (hM : 0 < M) (ht : 0 < t) (hσsq_pos : 0 < σsq) (hσsq_le : σsq ≤ σEff ^ 2) :
    let u : ℝ := 2 * σEff * Real.sqrt (t + Real.log 4) + 40 * M * (t + Real.log 4)
    Real.exp (-(u ^ 2 / (2 * (1 + 1) * σsq))) +
      Real.exp (-(u / ((1 + (1 : ℝ)⁻¹) * (3 + 2 * (1 : ℝ)⁻¹) * (4 * M)))) ≤
      Real.exp (-t) / 2 := by
  intro u
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht4 : 0 < t + Real.log 4 := by linarith
  have hexp_t4 : Real.exp (-(t + Real.log 4)) = Real.exp (-t) / 4 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4),
      Real.exp_log (by norm_num : (0 : ℝ) < 4), div_eq_mul_inv]
  have hterm2 : Real.exp (-(u / ((1 + (1 : ℝ)⁻¹) * (3 + 2 * (1 : ℝ)⁻¹) * (4 * M)))) ≤
      Real.exp (-t) / 4 := by
    rw [show (1 + (1 : ℝ)⁻¹) * (3 + 2 * (1 : ℝ)⁻¹) * (4 * M) = 40 * M by ring, ← hexp_t4]
    refine Real.exp_le_exp.mpr (neg_le_neg
      ((le_div_iff₀ (by positivity : (0 : ℝ) < 40 * M)).mpr ?_))
    dsimp [u]; linarith [mul_nonneg (mul_nonneg zero_le_two hσ) (Real.sqrt_nonneg (t + Real.log 4))]
  have hterm1 : Real.exp (-(u ^ 2 / (2 * (1 + 1) * σsq))) ≤ Real.exp (-t) / 4 := by
    rw [← hexp_t4]
    refine Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ (by positivity)).mpr ?_))
    have hu1 : 2 * σEff * Real.sqrt (t + Real.log 4) ≤ u := by
      dsimp [u]; linarith [show (0 : ℝ) ≤ 40 * M * (t + Real.log 4) by positivity]
    have hsq1 := pow_le_pow_left₀ (by positivity) hu1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt ht4.le] at hsq1; nlinarith
  linarith

private lemma bounded_part_tail_of_kleinRio {d Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {B' : Fin n → Ω → Matrix d d ℝ} (hB'_ind : iIndepFun B' μ)
    (hB'_m : ∀ i, Measurable (B' i)) (hB'_symm : ∀ i ω, (B' i ω).IsSymm)
    (hB'_mean : ∀ i, ∫ ω, B' i ω ∂μ = 0) {M : ℝ} (hM : 0 < M)
    (hB'_bdd : ∀ i ω, ‖B' i ω‖ ≤ 4 * M) {σEff : ℝ} (hσ : 0 ≤ σEff)
    (hB'_weak : ∀ u : EuclideanSpace ℝ d, ‖u‖ = 1 →
      ∑ i : Fin n, ∫ ω, (⟪u, (B' i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ σEff ^ 2)
    {t : ℝ} (ht : 0 < t) :
    let u : ℝ := 2 * σEff * Real.sqrt (t + Real.log 4) + 40 * M * (t + Real.log 4)
    μ.real {ω | 2 * ∫ ω', ‖∑ i : Fin n, B' i ω'‖ ∂μ + u ≤ ‖∑ i : Fin n, B' i ω‖} ≤
      Real.exp (-t) / 2 := by
  intro u
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨v, hv_norm, hnorm_sup⟩ := isSymm_l2_opNorm_eq_iSup_dense (d := d)
  let clamp (X : Matrix d d ℝ) : Matrix d d ℝ := if ‖X‖ ≤ 4 * M then X else 0
  have hclamp_m : Measurable clamp := Measurable.ite
    (isClosed_le continuous_norm continuous_const).measurableSet measurable_id measurable_const
  let f : ℕ → Matrix d d ℝ → ℝ := fun q X ↦ ⟪v q, (clamp X).toEuclideanLin (v q)⟫_ℝ
  have hf_m (q : ℕ) : Measurable (f q) := by
    let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ ⟪v q, X.toEuclideanLin (v q)⟫_ℝ
        map_add' := fun X Y ↦ by simp [map_add, inner_add_right]
        map_smul' := fun c X ↦ by simp [map_smul, inner_smul_right] }
    exact L.continuous.measurable.comp hclamp_m
  have hf_bdd (q : ℕ) (X : Matrix d d ℝ) : |f q X| ≤ 4 * M := by
    dsimp [f, clamp]; split_ifs with hle
    · exact (abs_inner_toEuclideanLin_le_norm X (v q) (hv_norm q)).trans hle
    · simp only [map_zero, LinearMap.zero_apply, inner_zero_right, abs_zero]; positivity
  have hf_eq (q : ℕ) (i : Fin n) (ω : Ω) :
      f q (B' i ω) = ⟪v q, (B' i ω).toEuclideanLin (v q)⟫_ℝ := by
    dsimp [f, clamp]; simp [hB'_bdd i ω]
  have hf_mean (q : ℕ) (i : Fin n) : ∫ ω, f q (B' i ω) ∂μ = 0 := by
    simp_rw [hf_eq]
    let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ ⟪v q, X.toEuclideanLin (v q)⟫_ℝ
        map_add' := fun X Y ↦ by simp [map_add, inner_add_right]
        map_smul' := fun c X ↦ by simp [map_smul, inner_smul_right] }
    have hint : Integrable (B' i) μ :=
      Integrable.of_bound (hB'_m i).aestronglyMeasurable (4 * M) (Eventually.of_forall (hB'_bdd i))
    have hcomm := L.integral_comp_comm hint
    change ∫ ω, ⟪v q, (B' i ω).toEuclideanLin (v q)⟫_ℝ ∂μ =
      ⟪v q, (∫ ω, B' i ω ∂μ).toEuclideanLin (v q)⟫_ℝ at hcomm
    rw [hcomm, hB'_mean i]; simp
  have hZ_eq (ω : Ω) : (⨆ q : ℕ, |∑ i : Fin n, f q (B' i ω)|) = ‖∑ i : Fin n, B' i ω‖ := by
    have hsym : (∑ i : Fin n, B' i ω).IsSymm := by
      have h1 : ∀ s : Finset (Fin n), (∑ i ∈ s, B' i ω).IsSymm := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [IsSymm]
        | insert a s' ha ih => rw [Finset.sum_insert ha]; exact (hB'_symm a ω).add ih
      exact h1 Finset.univ
    rw [hnorm_sup _ hsym]
    refine congrArg iSup (funext fun q ↦ congrArg abs ?_)
    simp_rw [hf_eq]; exact (inner_toEuclideanLin_sum _ _ (v q)).symm
  set σsq : ℝ := ⨆ q : ℕ, ∑ i : Fin n, ∫ ω, (f q (B' i ω)) ^ 2 ∂μ
  have hσsq_nn : 0 ≤ σsq := Real.iSup_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hσsq_le : σsq ≤ σEff ^ 2 := Real.iSup_le (fun q ↦ by
    simp_rw [hf_eq]; exact hB'_weak (v q) (hv_norm q)) (sq_nonneg σEff)
  have hkr := measureReal_iSup_abs_sum_ge_le_subgaussian_add_exp hB'_m hB'_ind hf_m
    (by positivity : 0 ≤ 4 * M) hf_bdd hf_mean zero_lt_one zero_lt_one hu_nn
  dsimp only at hkr; simp_rw [hZ_eq] at hkr
  rcases eq_or_lt_of_le hσsq_nn with hσ0 | hσ_pos
  · have hsum0 : ∀ᵐ ω ∂μ, ‖∑ i : Fin n, B' i ω‖ = 0 := by
      have hq0 (q : ℕ) (i : Fin n) : ∀ᵐ ω ∂μ, f q (B' i ω) = 0 := by
        have hbdd : BddAbove (range fun r : ℕ ↦ ∑ j : Fin n, ∫ ω, (f r (B' j ω)) ^ 2 ∂μ) :=
          ⟨σEff ^ 2, by
            rintro _ ⟨r, rfl⟩
            dsimp only
            have hcongr : ∑ j : Fin n, ∫ ω, (f r (B' j ω)) ^ 2 ∂μ =
                ∑ j : Fin n, ∫ ω, (⟪v r, (B' j ω).toEuclideanLin (v r)⟫_ℝ) ^ 2 ∂μ :=
              Finset.sum_congr rfl fun j _ ↦ by simp_rw [hf_eq]
            rw [hcongr]; exact hB'_weak (v r) (hv_norm r)⟩
        have hsum_le0 : ∑ j : Fin n, ∫ ω, (f q (B' j ω)) ^ 2 ∂μ ≤ 0 := by
          rw [hσ0]; exact le_ciSup hbdd q
        have hi0 : ∫ ω, (f q (B' i ω)) ^ 2 ∂μ = 0 := le_antisymm
          ((Finset.single_le_sum (f := fun j : Fin n ↦ ∫ ω, (f q (B' j ω)) ^ 2 ∂μ)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum_le0)
          (integral_nonneg fun _ ↦ sq_nonneg _)
        have hint_sq : Integrable (fun ω ↦ (f q (B' i ω)) ^ 2) μ :=
          Integrable.of_bound (((hf_m q).comp (hB'_m i)).pow_const 2).aestronglyMeasurable
            ((4 * M) ^ 2) (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd q _) 2)
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hi0]
          with ω hω; exact sq_eq_zero_iff.mp hω
      filter_upwards [ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦ hq0 q i] with ω hω
      rw [← hZ_eq ω]; simp [hω]
    have hE0 : ∫ ω', ‖∑ i : Fin n, B' i ω'‖ ∂μ = 0 := by
      rw [integral_congr_ae hsum0, integral_zero]
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hnull : μ {ω | 2 * ∫ ω', ‖∑ i : Fin n, B' i ω'‖ ∂μ + u ≤ ‖∑ i : Fin n, B' i ω‖} = 0 :=
      measure_mono_null (t := {ω | ‖∑ i : Fin n, B' i ω‖ ≠ 0})
        (fun ω hω h0 ↦ by simp only [mem_ofPred_eq, hE0, mul_zero, zero_add, h0] at hω; linarith)
        (ae_iff.mp hsum0)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · rw [show (1 + 1 : ℝ) * ∫ ω', ‖∑ i : Fin n, B' i ω'‖ ∂μ + u =
        2 * ∫ ω', ‖∑ i : Fin n, B' i ω'‖ ∂μ + u by ring] at hkr
    exact hkr.trans (kle_subgaussian_exp_le_half_exp hσ hM ht hσ_pos hσsq_le)

/-- **Klochkov–Zhivotovskiy (2020) Proposition 4.1 (unbounded intrinsic-dimension Matrix Bernstein
inequality, tail form)**: there exists an absolute constant `C > 0` such that for any finite
index type `d`, mutually independent a.e.-measurable symmetric mean-zero random matrices
`A : Fin n → Ω → Matrix d d ℝ` with Loewner variance `∑ i, ∫ (A i) ^ 2 ≤ V` (`V.PosSemidef`),
weak variance proxy `∑ i, ∫ (⟪u, A i u⟫) ^ 2 ≤ σWeak ^ 2` (`0 ≤ σWeak`), and
`‖⨆ i, ‖A i‖‖_{ψ_1} ≤ M` (`0 ≤ M`), for every `t > 0`,
`μ.real {ω | C * (√(‖V‖ * log rTilde) + σWeak * √t + M * (t + log rTilde)) < ‖∑ i, A i ω‖}`
is at most `exp (-t)`, where `rTilde = max 2 V.intrinsicDim`. -/
theorem exists_unbounded_intrinsic_matrix_bernstein :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
        {A : Fin n → Ω → Matrix d d ℝ} {V : Matrix d d ℝ} {σWeak M : ℝ},
        iIndepFun A μ → (∀ i, AEMeasurable (A i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, (A i ω).IsSymm) → (∀ i, ∫ ω, A i ω ∂μ = 0) →
        V.PosSemidef → ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V →
        0 ≤ σWeak →
        (∀ u : EuclideanSpace ℝ d, ‖u‖ = 1 →
          ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ σWeak ^ 2) →
        0 ≤ M → MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ →
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ≤ M →
        ∀ t : ℝ, 0 < t →
          μ.real {ω | C * (Real.sqrt (‖V‖ * Real.log (max 2 V.intrinsicDim)) +
            σWeak * Real.sqrt t + M * (t + Real.log (max 2 V.intrinsicDim))) <
              ‖∑ i : Fin n, A i ω‖} ≤ Real.exp (-t) := by
  obtain ⟨K_tal, hK_tal_pos, hTal⟩ := exists_psiOrliczNorm_norm_sum_le (α := 1) zero_lt_one le_rfl
  set C₁ : ℝ := 14 + 2 * Real.sqrt (Real.log 4 / Real.log 2)
  set C₂ : ℝ := 2
  set C₃ : ℝ := 56 + 40 * (1 + Real.log 4 / Real.log 2) +
    K_tal * (4 + (1 + 2 / Real.log 2)) * (1 + Real.log 4 / Real.log 2)
  set C : ℝ := max (max C₁ C₂) C₃
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < C₂)
    ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun {d Ω} _ _ _ {μ} _ {n A V σWeak M} hind hAm hAsym hAmean hV hV_le
      hσ hweak hM hM_mem hM_le t ht ↦ ?_⟩
  set rTilde : ℝ := max 2 V.intrinsicDim
  have hr2 : 2 ≤ rTilde := le_max_left _ _
  have hlogr_ge_log2 : Real.log 2 ≤ Real.log rTilde := Real.log_le_log zero_lt_two hr2
  have hlogr_pos : 0 < Real.log rTilde := hlog2.trans_le hlogr_ge_log2
  by_cases hd_empty : IsEmpty d
  · have hzero (ω : Ω) : ‖∑ i : Fin n, A i ω‖ = 0 := by
      have : ∑ i : Fin n, A i ω = 0 := Subsingleton.elim _ _; rw [this, norm_zero]
    have hempty : {ω | C * (Real.sqrt (‖V‖ * Real.log rTilde) + σWeak * Real.sqrt t +
        M * (t + Real.log rTilde)) < ‖∑ i : Fin n, A i ω‖} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hzero]; positivity
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  have _ : Nonempty d := not_isEmpty_iff.mp hd_empty
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hsum0 := ae_sum_eq_zero_of_psiOrliczNorm_le_zero hAm hM_mem hM_le
    have hnull : μ {ω | C * (Real.sqrt (‖V‖ * Real.log rTilde) + σWeak * Real.sqrt t +
        0 * (t + Real.log rTilde)) < ‖∑ i : Fin n, A i ω‖} = 0 :=
      measure_mono_null (t := {ω | ‖∑ i : Fin n, A i ω‖ ≠ 0}) (fun ω hω h0 ↦ by
        simp only [mem_ofPred_eq, h0] at hω
        linarith [show 0 ≤ C * (Real.sqrt (‖V‖ * Real.log rTilde) + σWeak * Real.sqrt t +
          0 * (t + Real.log rTilde)) by positivity]) (ae_iff.mp hsum0)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · obtain ⟨A₀, B', B'', _, hB'_m, hB''_m, hA₀_all, hB_decomp, hB'_ind, hB''_ind, hB'_symm,
      hB'_mean, hB'_bdd, hB'_var, _, hB'_int, _, hB'_sq_int, hB'_weak_A, hB''_exp,
      hmax_B''_mem, hmax_B''_norm⟩ :=
      bounded_symm_truncation_decomp hind hAm hAsym hAmean hV_le hM_pos hM_mem hM_le
    set σEff : ℝ := min σWeak (Real.sqrt ‖V‖)
    have hσEff_nn : 0 ≤ σEff := le_min hσ (Real.sqrt_nonneg _)
    have hB'_weak_eff (u : EuclideanSpace ℝ d) (hu : ‖u‖ = 1) :
        ∑ i : Fin n, ∫ ω, (⟪u, (B' i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ σEff ^ 2 := by
      rcases le_total σWeak (Real.sqrt ‖V‖) with h | h
      · rw [show σEff = σWeak from min_eq_left h]; exact (hB'_weak_A u hu).trans (hweak u hu)
      · rw [show σEff = Real.sqrt ‖V‖ from min_eq_right h, Real.sq_sqrt (norm_nonneg V)]
        exact weak_variance_le_norm_of_loewner (fun i ↦ Eventually.of_forall (hB'_symm i))
          hB'_sq_int hB'_var u hu
    have hB'_exp := integral_norm_sum_bdd_symm_le hB'_ind hB'_m hB'_symm hB'_mean hM_pos hB'_bdd
      hV hB'_var hB'_int
    set u₁ : ℝ := 2 * ∫ ω', ‖∑ i : Fin n, B' i ω'‖ ∂μ +
      (2 * σEff * Real.sqrt (t + Real.log 4) + 40 * M * (t + Real.log 4))
    have htail_B' : μ.real {ω | u₁ ≤ ‖∑ i : Fin n, B' i ω‖} ≤ Real.exp (-t) / 2 :=
      bounded_part_tail_of_kleinRio hB'_ind hB'_m hB'_symm hB'_mean hM_pos hB'_bdd hσEff_nn
        hB'_weak_eff ht
    obtain ⟨hB''_orlicz_mem, hB''_orlicz_norm⟩ :=
      hTal (fun i ↦ (hB''_m i).aemeasurable) hB''_ind hmax_B''_mem
    set M'' : ℝ := K_tal * (4 + (1 + 2 / Real.log 2)) * M
    have hB''_norm_le : psiOrliczNorm 1 (fun ω ↦ ‖∑ i : Fin n, B'' i ω‖) μ ≤ M'' := by
      have h1 : (∫ ω, ‖∑ i : Fin n, B'' i ω‖ ∂μ) + psiOrliczNorm 1 (maxSingleNorm B'') μ ≤
          (4 + (1 + 2 / Real.log 2)) * M := by linarith
      exact hB''_orlicz_norm.trans ((mul_le_mul_of_nonneg_left h1 hK_tal_pos.le).trans_eq (by
        dsimp [M'']; ring))
    set u₂ : ℝ := M'' * (t + Real.log 4)
    have hu₂_pos : 0 < u₂ := by positivity
    have htail_B'' : μ.real {ω | u₂ ≤ ‖∑ i : Fin n, B'' i ω‖} ≤ Real.exp (-t) / 2 := by
      have hB''_aesm : AEStronglyMeasurable (fun ω ↦ ‖∑ i : Fin n, B'' i ω‖) μ :=
        (continuous_norm.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦ hB''_m i)).aestronglyMeasurable
      rw [show {ω | u₂ ≤ ‖∑ i : Fin n, B'' i ω‖} = {ω | u₂ ≤ |‖∑ i : Fin n, B'' i ω‖|} by
        ext ω; simp [abs_of_nonneg (norm_nonneg _)]]
      rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 (fun ω ↦ ‖∑ i : Fin n, B'' i ω‖) μ) with
          hs0 | hs_pos
      · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_one hB''_aesm
          hB''_orlicz_mem hs0.symm hu₂_pos]; positivity
      · refine (measureReal_abs_ge_le_of_memOrliczPsi zero_lt_one hB''_aesm hB''_orlicz_mem
          hs_pos hu₂_pos.le).trans ?_
        rw [Real.rpow_one]
        have hdiv : t + Real.log 4 ≤ u₂ / psiOrliczNorm 1 (fun ω ↦ ‖∑ i : Fin n, B'' i ω‖) μ := by
          rw [le_div_iff₀ hs_pos]; dsimp [u₂]; nlinarith [show (0 : ℝ) < t + Real.log 4 by linarith]
        have hexp := Real.exp_le_exp.mpr (neg_le_neg hdiv)
        have hval : 2 * Real.exp (-(t + Real.log 4)) = Real.exp (-t) / 2 := by
          rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4),
            Real.exp_log (by norm_num : (0 : ℝ) < 4)]; ring
        linarith
    have hu_le : u₁ + u₂ ≤ C * (Real.sqrt (‖V‖ * Real.log rTilde) + σWeak * Real.sqrt t +
        M * (t + Real.log rTilde)) := by
      have hsqrt_add : Real.sqrt (t + Real.log 4) ≤ Real.sqrt t + Real.sqrt (Real.log 4) := by
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
        rw [add_sq, Real.sq_sqrt ht.le, Real.sq_sqrt hlog4.le]
        linarith [mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg (Real.log 4))]
      have hlog4_le : Real.log 4 ≤ (Real.log 4 / Real.log 2) * Real.log rTilde := by
        simpa only [div_mul_cancel₀ _ hlog2.ne'] using
          mul_le_mul_of_nonneg_left hlogr_ge_log2 (div_nonneg hlog4.le hlog2.le)
      have ht4_le : t + Real.log 4 ≤ (1 + Real.log 4 / Real.log 2) * (t + Real.log rTilde) := by
        nlinarith [div_pos hlog4 hlog2]
      have hσ_sqrt_t : σEff * Real.sqrt t ≤ σWeak * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg t)
      have hσ_sqrt_log4 : σEff * Real.sqrt (Real.log 4) ≤
          Real.sqrt (Real.log 4 / Real.log 2) * Real.sqrt (‖V‖ * Real.log rTilde) :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans <| by
          rw [← Real.sqrt_mul (norm_nonneg V), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg V])
      have hσ_term : 2 * σEff * Real.sqrt (t + Real.log 4) ≤
          2 * (σWeak * Real.sqrt t) +
            2 * Real.sqrt (Real.log 4 / Real.log 2) * Real.sqrt (‖V‖ * Real.log rTilde) := by
        have h1 := mul_le_mul_of_nonneg_left hsqrt_add (mul_nonneg zero_le_two hσEff_nn)
        linarith [hσ_sqrt_t, hσ_sqrt_log4]
      have hM_term1 : 56 * M * Real.log rTilde ≤ 56 * (M * (t + Real.log rTilde)) := by nlinarith
      have hM_term2 : 40 * M * (t + Real.log 4) ≤
          40 * (1 + Real.log 4 / Real.log 2) * (M * (t + Real.log rTilde)) := by nlinarith
      have hM_term3 : u₂ ≤ K_tal * (4 + (1 + 2 / Real.log 2)) * (1 + Real.log 4 / Real.log 2) *
          (M * (t + Real.log rTilde)) := by
        dsimp only [u₂, M'']
        exact (mul_le_mul_of_nonneg_left ht4_le (by positivity)).trans_eq (by ring)
      have hC1_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      have hC2_le : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      have hC3_le : C₃ ≤ C := le_max_right _ _
      have hsum_step : u₁ + u₂ ≤ C₁ * Real.sqrt (‖V‖ * Real.log rTilde) +
          C₂ * (σWeak * Real.sqrt t) + C₃ * (M * (t + Real.log rTilde)) := by
        dsimp only [u₁, C₁, C₂, C₃]; linarith [hB'_exp, hσ_term, hM_term1, hM_term2, hM_term3]
      have hnn1 : 0 ≤ Real.sqrt (‖V‖ * Real.log rTilde) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ σWeak * Real.sqrt t := by positivity
      have hnn3 : 0 ≤ M * (t + Real.log rTilde) := by positivity
      nlinarith
    have hsub : {ω | C * (Real.sqrt (‖V‖ * Real.log rTilde) + σWeak * Real.sqrt t +
          M * (t + Real.log rTilde)) < ‖∑ i : Fin n, A₀ i ω‖} ⊆
        {ω | u₁ ≤ ‖∑ i : Fin n, B' i ω‖} ∪ {ω | u₂ ≤ ‖∑ i : Fin n, B'' i ω‖} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, not_or, mem_ofPred_eq, not_le] at hnot
      have htri : ‖∑ i : Fin n, A₀ i ω‖ ≤ ‖∑ i : Fin n, B' i ω‖ + ‖∑ i : Fin n, B'' i ω‖ := by
        rw [show ∑ i : Fin n, A₀ i ω = (∑ i : Fin n, B' i ω) + ∑ i : Fin n, B'' i ω by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hB_decomp i ω]
        exact norm_add_le _ _
      simp only [mem_ofPred_eq] at hω; linarith
    have hcongr_A : μ.real {ω | C * (Real.sqrt (‖V‖ * Real.log rTilde) + σWeak * Real.sqrt t +
          M * (t + Real.log rTilde)) < ‖∑ i : Fin n, A i ω‖} =
        μ.real {ω | C * (Real.sqrt (‖V‖ * Real.log rTilde) + σWeak * Real.sqrt t +
          M * (t + Real.log rTilde)) < ‖∑ i : Fin n, A₀ i ω‖} :=
      measureReal_congr (by filter_upwards [hA₀_all] with ω hω; simp [hω])
    rw [hcongr_A]
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Klochkov–Zhivotovskiy (2020) Proposition 4.1 (high-probability complement form)**:
under the hypotheses of `exists_unbounded_intrinsic_matrix_bernstein`, for every `t > 0`,
`1 - exp (-t) ≤ μ.real {ω | ‖∑ i, A i ω‖ ≤
  C * (√(‖V‖ * log rTilde) + σWeak * √t + M * (t + log rTilde))}`. -/
theorem exists_unbounded_intrinsic_matrix_bernstein_prob :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
        {A : Fin n → Ω → Matrix d d ℝ} {V : Matrix d d ℝ} {σWeak M : ℝ},
        iIndepFun A μ → (∀ i, AEMeasurable (A i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, (A i ω).IsSymm) → (∀ i, ∫ ω, A i ω ∂μ = 0) →
        V.PosSemidef → ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V →
        0 ≤ σWeak →
        (∀ u : EuclideanSpace ℝ d, ‖u‖ = 1 →
          ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ σWeak ^ 2) →
        0 ≤ M → MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ →
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ≤ M →
        ∀ t : ℝ, 0 < t →
          1 - Real.exp (-t) ≤
            μ.real {ω | ‖∑ i : Fin n, A i ω‖ ≤
              C * (Real.sqrt (‖V‖ * Real.log (max 2 V.intrinsicDim)) +
                σWeak * Real.sqrt t + M * (t + Real.log (max 2 V.intrinsicDim)))} := by
  obtain ⟨C, hC_pos, htail⟩ := exists_unbounded_intrinsic_matrix_bernstein
  refine ⟨C, hC_pos, fun {d Ω} _ _ _ {μ} _ {n A V σWeak M} hind hAm hAsym hAmean hV hV_le
      hσ hweak hM hM_mem hM_le t ht ↦ ?_⟩
  set R : ℝ := C * (Real.sqrt (‖V‖ * Real.log (max 2 V.intrinsicDim)) +
    σWeak * Real.sqrt t + M * (t + Real.log (max 2 V.intrinsicDim)))
  let S : Ω → ℝ := fun ω ↦ ‖∑ i : Fin n, A i ω‖
  have hS_m : AEMeasurable S μ :=
    continuous_norm.measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum _ fun i _ ↦ hAm i)
  let S' : Ω → ℝ := hS_m.mk S; have hS'_eq : S' =ᵐ[μ] S := hS_m.ae_eq_mk.symm
  have hmeas : MeasurableSet {ω | R < S' ω} :=
    (isOpen_lt continuous_const continuous_id).measurableSet.preimage hS_m.measurable_mk
  change 1 - Real.exp (-t) ≤ μ.real {ω | S ω ≤ R}
  rw [measureReal_congr (hS'_eq.mono fun ω hω ↦ by simp [hω] :
        ({ω | S ω ≤ R} : Set Ω) =ᵐ[μ] {ω | S' ω ≤ R}),
    show {ω | S' ω ≤ R} = ({ω | R < S' ω})ᶜ by ext ω; simp,
    probReal_compl_eq_one_sub hmeas,
    measureReal_congr (hS'_eq.mono fun ω hω ↦ by simp [hω] :
        ({ω | R < S' ω} : Set Ω) =ᵐ[μ] {ω | R < S ω})]
  linarith [htail hind hAm hAsym hAmean hV hV_le hσ hweak hM hM_mem hM_le t ht]

/-! ### 5. Variance-Only Corollary -/

/-- **Unbounded intrinsic-dimension Matrix Bernstein inequality (variance-only form)**:
eliminating the separate weak-variance parameter via `σWeak ^ 2 ≤ ‖V‖`, there exists an absolute
constant `C > 0` such that for every `t > 0`,
`1 - exp (-t) ≤ μ.real {ω | ‖∑ i, A i ω‖ ≤ C * (√(‖V‖ * (t + log rTilde)) + M * (t + log rTilde))}`
where `rTilde = max 2 V.intrinsicDim`. -/
theorem exists_unbounded_intrinsic_matrix_bernstein_of_var :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
        {A : Fin n → Ω → Matrix d d ℝ} {V : Matrix d d ℝ} {M : ℝ},
        iIndepFun A μ → (∀ i, AEMeasurable (A i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, (A i ω).IsSymm) → (∀ i, ∫ ω, A i ω ∂μ = 0) →
        V.PosSemidef → ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V →
        0 ≤ M → MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ →
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ≤ M →
        ∀ t : ℝ, 0 < t →
          1 - Real.exp (-t) ≤
            μ.real {ω | ‖∑ i : Fin n, A i ω‖ ≤
              C * (Real.sqrt (‖V‖ * (t + Real.log (max 2 V.intrinsicDim))) +
                M * (t + Real.log (max 2 V.intrinsicDim)))} := by
  obtain ⟨C₀, hC₀_pos, hprob⟩ := exists_unbounded_intrinsic_matrix_bernstein_prob
  refine ⟨2 * C₀, by positivity, fun {d Ω} _ _ _ {μ} _ {n A V M} hind hAm hAsym hAmean hV hV_le
      hM hM_mem hM_le t ht ↦ ?_⟩
  set rTilde : ℝ := max 2 V.intrinsicDim
  have hlogr : 0 < Real.log rTilde := Real.log_pos (by linarith [le_max_left 2 V.intrinsicDim])
  have hZ_aesm : AEStronglyMeasurable (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ :=
    (aemeasurable_maxSingleNorm hAm).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ (iSup_norm_eq_maxSingleNorm A ω).symm)
  have hAsq_int (i : Fin n) : Integrable (fun ω ↦ (A i ω) ^ 2) μ := by
    have hZsq : Integrable (fun ω ↦ (⨆ j : Fin n, ‖A j ω‖) ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hM_mem.memLp zero_lt_one hZ_aesm 2).integrable_sq
    refine hZsq.mono' ((hAm i).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _)
      (by rw [iSup_norm_eq_maxSingleNorm]; exact norm_le_maxSingleNorm A ω i) 2)
  have hweak (u : EuclideanSpace ℝ d) (hu : ‖u‖ = 1) :
      ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ (Real.sqrt ‖V‖) ^ 2 := by
    rw [Real.sq_sqrt (norm_nonneg V)]
    exact weak_variance_le_norm_of_loewner hAsym hAsq_int hV_le u hu
  refine (hprob hind hAm hAsym hAmean hV hV_le (Real.sqrt_nonneg ‖V‖) hweak hM hM_mem
    hM_le t ht).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  have hsq1 := Real.sqrt_le_sqrt (show ‖V‖ * Real.log rTilde ≤ ‖V‖ * (t + Real.log rTilde) by
    nlinarith [norm_nonneg V])
  have hsq2 : Real.sqrt ‖V‖ * Real.sqrt t ≤ Real.sqrt (‖V‖ * (t + Real.log rTilde)) := by
    rw [← Real.sqrt_mul (norm_nonneg V)]; exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg V])
  have hM_nn : 0 ≤ M * (t + Real.log rTilde) := by positivity
  nlinarith

/-! ### 6. Concrete Non-Vacuity Witness on `Matrix (Fin 2) (Fin 2) ℝ` -/

/-- Positive non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: two mutually independent
Rademacher-signed rank-1 symmetric matrices `ε₀ • diag(1, 0)` and `ε₁ • diag(0, 1)` satisfy all
hypotheses of `exists_unbounded_intrinsic_matrix_bernstein` with `V = I₂` (`intrinsicDim = 2`),
`σWeak = 1`, `M = (log 2)⁻¹`, and strictly positive spectral norm `1` everywhere. -/
theorem exists_unbounded_matrix_bernstein_rademacher_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Fin 2 → Ω → Matrix (Fin 2) (Fin 2) ℝ),
      let V : Matrix (Fin 2) (Fin 2) ℝ := 1
      let σWeak : ℝ := 1
      let M : ℝ := (Real.log 2)⁻¹
      iIndepFun A μ ∧ (∀ i, AEMeasurable (A i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, (A i ω).IsSymm) ∧ (∀ i, ∫ ω, A i ω ∂μ = 0) ∧
      V.PosSemidef ∧ ∑ i : Fin 2, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V ∧
      0 ≤ σWeak ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
        ∑ i : Fin 2, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ σWeak ^ 2) ∧
      0 < M ∧ MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin 2, ‖A i ω‖) μ ∧
      psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin 2, ‖A i ω‖) μ ≤ M ∧
      (∀ ω, ‖∑ i : Fin 2, A i ω‖ = 1) := by
  let Ω := Fin 2 → Bool; let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  let μ : Measure Ω := Measure.pi fun _ : Fin 2 ↦ ν
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Emat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![diagonal ![1, 0], diagonal ![0, 1]]
  let A : Fin 2 → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun i ω ↦ sgn (ω i) • Emat i
  have hE_symm (i : Fin 2) : (Emat i).IsSymm := by fin_cases i <;> simp [Emat, isSymm_diagonal]
  have hE_norm (i : Fin 2) : ‖Emat i‖ = 1 := by
    fin_cases i
    · dsimp [Emat]; rw [l2_opNorm_diagonal]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        fin_cases j <;> norm_num) (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
    · dsimp [Emat]; rw [l2_opNorm_diagonal]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        fin_cases j <;> norm_num) (by simpa using norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1)
  have hsgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
  have hsgn_sq (b : Bool) : (sgn b) ^ 2 = 1 := by cases b <;> norm_num [sgn]
  have hA_norm (i : Fin 2) (ω : Ω) : ‖A i ω‖ = 1 := by
    dsimp [A]; rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul, hE_norm i]
  have hA_ind : iIndepFun A μ :=
    (iIndepFun_pi (X := fun (_ : Fin 2) ↦ (id : Bool → Bool)) (fun _ ↦ aemeasurable_id)).comp
      (fun i b ↦ sgn b • Emat i) (fun _ ↦ measurable_of_finite _)
  have hA_symm (i : Fin 2) : ∀ᵐ ω ∂μ, (A i ω).IsSymm :=
    Eventually.of_forall fun ω ↦ (hE_symm i).smul _
  have hν_int_sgn : ∫ b, sgn b ∂ν = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [ν, Measure.real, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      Fintype.sum_bool, sgn, ↓reduceIte, Bool.false_eq_true]; ring
  have hA_mean (i : Fin 2) : ∫ ω, A i ω ∂μ = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
    have h1 : ∫ ω, A i ω ∂μ = ∫ b, (sgn b • Emat i) ∂ν := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    rw [h1, integral_smul_const, hν_int_sgn, zero_smul]
  have hA_sq (i : Fin 2) (ω : Ω) : (A i ω) ^ 2 = Emat i := by
    dsimp [A]; rw [smul_pow, hsgn_sq, one_smul]
    fin_cases i
    · dsimp [Emat]; rw [sq, diagonal_mul_diagonal]; ext j k; fin_cases j <;> fin_cases k <;> simp
    · dsimp [Emat]; rw [sq, diagonal_mul_diagonal]; ext j k; fin_cases j <;> fin_cases k <;> simp
  have hvar : ∑ i : Fin 2, ∫ ω, (A i ω) ^ 2 ∂μ ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp_rw [hA_sq, integral_const, probReal_univ, one_smul]
    rw [Fin.sum_univ_two, show Emat 0 + Emat 1 = 1 by
      ext j k; fin_cases j <;> fin_cases k <;> simp [Emat]]
  have hsup1 : (fun ω : Ω ↦ ⨆ i : Fin 2, ‖A i ω‖) = fun _ ↦ (1 : ℝ) := by
    ext ω; simp_rw [hA_norm]; exact ciSup_const
  refine ⟨Ω, inferInstance, μ, inferInstance, A, hA_ind,
    fun i ↦ (measurable_of_finite (A i)).aemeasurable, hA_symm, hA_mean, PosDef.one.posSemidef,
    hvar, zero_le_one, fun u hu ↦ ?_, inv_pos.mpr (Real.log_pos one_lt_two),
    by rw [hsup1, memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]; exact ENNReal.ofReal_ne_top,
    by rw [hsup1, (psiOrliczNorm_one_const_one μ).1], fun ω ↦ ?_⟩
  · rw [one_pow]
    exact (weak_variance_le_norm_of_loewner hA_symm (fun _ ↦ Integrable.of_finite) hvar u hu).trans
      l2_opNorm_one_le
  · rw [show ∑ i : Fin 2, A i ω = diagonal ![sgn (ω 0), sgn (ω 1)] by
      rw [Fin.sum_univ_two]; ext j k; fin_cases j <;> fin_cases k <;> simp [A, Emat],
      l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      fin_cases j <;> simp [Real.norm_eq_abs, hsgn_abs])
      (by simpa [Real.norm_eq_abs, hsgn_abs] using
        norm_le_pi_norm (![sgn (ω 0), sgn (ω 1)] : Fin 2 → ℝ) 0)

end Matrix
