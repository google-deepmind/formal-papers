module

public import PaperLib.Probability.Concentration.AndersonSidak
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Talagrand's Gaussian Small-Ball Lower Bound and Dudley Diameter Tail Bound

Building on Anderson's and Šidák's inequalities from
`PaperLib.Probability.Concentration.AndersonSidak`, this module establishes chaining-based
small-ball and supremum tail bounds for centered Gaussian processes together with strict
separation and non-vacuity witnesses:

- `ProbabilityTheory.talagrand_gaussian_smallBall_le`: Talagrand's small-ball lower bound
  `exp(-k * Ψ(u)) ≤ P(sup_{s, t ∈ D₀} |X_s - X_t| ≤ u)` for centered Gaussian processes on
  compact metric spaces whose covering numbers `N(ε, K)` are controlled by a doubling gauge `Ψ`.
- `ProbabilityTheory.talagrand_gaussian_sup_ge_le`: Talagrand--Dudley diameter upper tail bound
  `P(96 * (u + D_ent) ≤ sup_{s, t ∈ D₀} |X_s - X_t|) ≤ exp(-u^2 / D^2)` via Borell--TIS Gaussian
  Lipschitz concentration and Dudley chaining.
- `ProbabilityTheory.anderson_gaussianReal_strict_shift_witness`: strict separation witness
  showing that shifting `[-1, 1]` by `1` strictly decreases standard Gaussian mass.
- `ProbabilityTheory.sidak_two_dim_witness`: non-vacuity witness instantiating Šidák's inequality
  on a correlated `2 × 2` positive semidefinite covariance matrix.

## Main declarations

- `ProbabilityTheory.talagrand_gaussian_smallBall_le`: Talagrand's Gaussian small-ball lower bound.
- `ProbabilityTheory.talagrand_gaussian_sup_ge_le`: Talagrand--Dudley diameter upper tail bound.
- `ProbabilityTheory.anderson_gaussianReal_strict_shift_witness`: strict separation witness for
  Anderson's inequality.
- `ProbabilityTheory.sidak_two_dim_witness`: two-dimensional correlated witness for Šidák's
  inequality.

## References

* Marco Carfagnini, *A note on small probabilities for spherical random fields at a critical
  regime*, arXiv:2508.08562 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Talagrand's Small-Ball Lower Bound, Diameter Tail Bound, and Witnesses -/

section TalagrandSmallBall

private lemma gaussianReal_Icc_real_eq_integral {μ a b : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hab : a ≤ b) :
    (gaussianReal μ v).real (Set.Icc a b) = ∫ x in a..b, gaussianPDFReal μ v x := by
  rw [Measure.real, gaussianReal_apply_eq_integral μ hv, ENNReal.toReal_ofReal (setIntegral_nonneg
    measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg μ v x),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]


private lemma small_ball_gaussianReal_zero_one_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 / √(2 * π)) * Real.exp (-1 / 2) * t ≤ (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  rw [show {x : ℝ | |x| ≤ t} = Set.Icc (-t) t by ext x; simp [abs_le],
    gaussianReal_Icc_real_eq_integral one_ne_zero (by linarith), show (2 / √(2 * π)) *
    Real.exp (-1 / 2) * t = ∫ _ in (-t)..t, (√(2 * π))⁻¹ * Real.exp (-1 / 2) by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (integrable_gaussianPDFReal 0 1).intervalIntegrable fun x hx ↦ ?_
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, ht1]))
    (by positivity)

private lemma large_ball_gaussianReal_zero_one_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤ (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  have hsubg : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    ⟨fun s ↦ integrable_exp_mul_gaussianReal s, fun s ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have htail : (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) :=
    (measureReal_mono (s₁ := {x : ℝ | t < |x|}) (s₂ := {x : ℝ | t ≤ id x} ∪ {x : ℝ | t ≤ (-id) x})
      fun x (hx : t < |x|) ↦
      (lt_abs.mp hx).imp (fun h : t < x ↦ h.le) (fun h : t < -x ↦ by change t ≤ -x; linarith)).trans
      ((measureReal_union_le _ _).trans (by
      linarith [show (gaussianReal 0 1).real {x : ℝ | t ≤ id x} ≤ Real.exp (-t ^ 2 / 2) by
        simpa using hsubg.measure_ge_le ht,
        show (gaussianReal 0 1).real {x : ℝ | t ≤ (-id) x} ≤ Real.exp (-t ^ 2 / 2) by
        simpa using hsubg.neg.measure_ge_le ht]))
  have hsum := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (s := {x : ℝ | |x| ≤ t})
    (measurableSet_le continuous_abs.measurable measurable_const)
  rw [probReal_univ, show {x : ℝ | |x| ≤ t}ᶜ = {x : ℝ | t < |x|} by ext x; simp [not_le]] at hsum
  linarith


open scoped Matrix MatrixOrder

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
  rw [neg_le]
  exact ((by linarith : -(2 * x) ≤ 1 - (1 - x)⁻¹)).trans (Real.one_sub_inv_le_log_of_pos hpos)

private lemma gaussianReal_abs_le_of_var_le {v : ℝ≥0} {σ c : ℝ} (hσ : 0 < σ)
    (hv : (v : ℝ) ≤ σ ^ 2) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ c / σ} ≤
      (gaussianReal 0 v).real {x : ℝ | |x| ≤ c} := by
  by_cases hv0 : v = 0
  · subst hv0; rw [gaussianReal_zero_var]; simp only [Measure.real_def]
    rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_le continuous_abs.measurable measurable_const)]
    simp only [Set.mem_ofPred_eq, abs_zero, hc, Set.indicator_of_mem, Pi.one_apply,
      ENNReal.toReal_one]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let s := √(v : ℝ)
    have hsp : 0 < s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0))
    have hmp : (gaussianReal 0 1).map (fun x ↦ s * x) = gaussianReal 0 v := by
      simpa [s, Real.sq_sqrt (NNReal.coe_nonneg v)] using
      gaussianReal_map_const_mul (μ := 0) (v := 1) s
    rw [← hmp]; simp only [Measure.real_def]; rw [Measure.map_apply (measurable_const_mul s)
      (measurableSet_le continuous_abs.measurable measurable_const)]
    refine measureReal_mono fun x (hx : |x| ≤ c / σ) ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hsp]
    exact (le_div_iff₀' hsp).mp (hx.trans
      (div_le_div_of_nonneg_left hc hsp (Real.sqrt_le_iff.mpr ⟨hσ.le, hv⟩)))

private lemma coveringNumber_ne_top_of_totallyBounded {K : Type*} [PseudoMetricSpace K]
    {S : Set K} (hStb : TotallyBounded S) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r S ≠ ⊤ := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hStb ((r / 2 : ℝ≥0) : ℝ) (by positivity)
  have hcov : Metric.IsCover (r / 2) S t := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    refine ⟨y, hy, ?_⟩; change edist x y ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, ENNReal.ofReal_le_coe]; exact (Metric.mem_ball.mp hxy).le
  rw [show r = 2 * (r / 2) by ring]
  exact ne_top_of_lt (((Metric.coveringNumber_two_mul_le_externalCoveringNumber (r / 2) S).trans
    hcov.externalCoveringNumber_le_encard).trans_lt ht_fin.encard_lt_top)

private lemma coveringNumber_toNat_pos {K : Type*} [PseudoMetricSpace K] {S : Set K}
    (hStb : TotallyBounded S) (hSne : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    1 ≤ (Metric.coveringNumber (Real.toNNReal r) S).toNat := by
  rcases eq_or_ne (Metric.coveringNumber (Real.toNNReal r) S) 0 with h0 | hne
  · exact absurd h0 (Metric.coveringNumber_pos_iff.mpr hSne).ne'
  · exact Nat.one_le_iff_ne_zero.mpr fun hto ↦ hne ((ENat.toNat_eq_zero.mp hto).resolve_right
      (coveringNumber_ne_top_of_totallyBounded hStb (Real.toNNReal_pos.mpr hr)))

private lemma measurable_toLp_pi {ι Ω : Type*} [MeasurableSpace Ω]
    {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ f i ω)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hf)

private lemma multivariateGaussian_linear_increments {K Ω : Type*} [PseudoMetricSpace K]
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : K → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)) = multivariateGaussian 0 S)
    (hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2)
    {m : ℕ} (a b : Fin m → K) :
    ∃ S : Matrix (Fin m) (Fin m) ℝ, S.PosSemidef ∧
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ X (a i) ω - X (b i) ω)) =
      multivariateGaussian 0 S ∧ ∀ i : Fin m, (S i i : ℝ) ≤ dist (a i) (b i) ^ 2 := by
  classical
  let V := Finset.univ.image a ∪ Finset.univ.image b; obtain ⟨SV, hSV⟩ := hX_gauss V
  let L : Matrix (Fin m) V ℝ := fun i v ↦
    (if v.val = a i then (1 : ℝ) else 0) - (if v.val = b i then (1 : ℝ) else 0)
  have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ X (a i) ω - X (b i) ω)) =
    L.toEuclideanLin ∘ (fun ω ↦ WithLp.toLp 2 (fun v : V ↦ X v.val ω)) := by
    funext ω; ext i; change X (a i) ω - X (b i) ω = (L *ᵥ (fun v : V ↦ X v.val ω)) i
    simp only [L, Matrix.mulVec, dotProduct, sub_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib]
    have hsum (z : K) (hz : z ∈ V) : (∑ x : V, if (x : K) = z then X x.val ω else 0) = X z ω := by
      rw [show (fun x : V ↦ if (x : K) = z then X x.val ω else 0) =
        fun x : V ↦ if x = (⟨z, hz⟩ : V) then X x.val ω else 0 by funext x; simp [Subtype.ext_iff]]
      exact (Finset.sum_ite_eq' Finset.univ (⟨z, hz⟩ : V) (fun x : V ↦ X x.val ω)).trans (by simp)
    rw [hsum (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
    hsum (b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  have hL_meas : Measurable L.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable
  have hV_meas : Measurable (fun ω ↦ WithLp.toLp 2 (fun v : V ↦ X v.val ω)) :=
    measurable_toLp_pi fun v ↦ hX_meas v.val; by_cases hSV_psd : SV.PosSemidef; swap
  · refine ⟨0, Matrix.PosSemidef.zero, ?_, fun _ ↦ by simp⟩
    rw [multivariateGaussian_of_not_posSemidef 0 hSV_psd] at hSV
    rw [show multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 0 = Measure.dirac 0 by
      simp [multivariateGaussian], hcomp, ← Measure.map_map hL_meas hV_meas, hSV]
    ext s hs; rw [Measure.map_apply hL_meas hs, Measure.dirac_apply' _ (hL_meas hs),
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.indicator_apply, Set.mem_preimage,
      map_zero]; rfl
  · let Se := L * SV * L.transpose
    have hSe_psd : Se.PosSemidef := by
      simpa [Se, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSV_psd.mul_mul_conjTranspose_same L
    have hmap_e : P.map (fun ω ↦ WithLp.toLp 2 (fun j : Fin m ↦ X (a j) ω - X (b j) ω)) =
      multivariateGaussian 0 Se := by
      have haff := TauCeti.Probability.map_affine_multivariateGaussian 0 hSV_psd L 0
      simp only [add_zero, map_zero] at haff
      rw [hcomp, ← Measure.map_map hL_meas hV_meas, hSV, haff]
    refine ⟨Se, hSe_psd, hmap_e, fun i ↦ ?_⟩
    have heval_i : P.map (fun ω ↦ X (a i) ω - X (b i) ω) = gaussianReal 0 (Se i i).toNNReal := by
      have hmp := (measurePreserving_eval_multivariateGaussian (μ := 0) hSe_psd (i := i)).map_eq
      change Measure.map (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) (multivariateGaussian 0 Se) = _
      at hmp; simp only [PiLp.zero_apply] at hmp
      have hm_eval : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable
      have hm_vec : Measurable (fun ω ↦ WithLp.toLp 2 (fun j : Fin m ↦ X (a j) ω - X (b j) ω)) :=
      measurable_toLp_pi fun j : Fin m ↦ (hX_meas (a j)).sub (hX_meas (b j))
      rw [← hmp, ← hmap_e, Measure.map_map hm_eval hm_vec]; rfl
    have hvar_g : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (Se i i).toNNReal = (Se i i).toNNReal := by
      have hv := variance_id_gaussianReal (μ := 0) (v := (Se i i).toNNReal)
      rw [variance_eq_integral aemeasurable_id] at hv; simpa [integral_id_gaussianReal] using hv
    rw [← Real.coe_toNNReal (Se i i) hSe_psd.diag_nonneg, ← hvar_g, ← heval_i]
    exact (integral_map (μ := P) ((hX_meas (a i)).sub (hX_meas (b i))).aemeasurable
      (f := fun y : ℝ ↦ y ^ 2)
      (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable).le.trans
      (hX_dist (a i) (b i))

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    rw [← neg_div_neg_eq]; ring, inv_eq_one_div, div_le_div_iff_of_pos_right h1r]
  linarith [pow_nonneg hr0 N]

private lemma arith_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * r ^ j ≤ r * ((1 - r)⁻¹) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff_eq : (1 - r) * (∑ j ∈ Finset.range N, (j : ℝ) * r ^ j) =
    r * (∑ j ∈ Finset.range N, r ^ j) - (N : ℝ) * r ^ N := by
    induction N with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, mul_add, mul_add, ih,
    pow_succ]; ring
  rw [show r * ((1 - r)⁻¹) ^ 2 = (1 - r)⁻¹ * (r * (1 - r)⁻¹) by ring,
    ← div_eq_inv_mul, le_div_iff₀ h1r, mul_comm]
  exact (by linarith [mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 N)] :
    (1 - r) * ∑ j ∈ Finset.range N, (j : ℝ) * r ^ j ≤ r * ∑ j ∈ Finset.range N, r ^ j).trans
    (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 N) hr0)

private lemma down_tail_log_le {a₂ : ℝ} (ha₂ : 1 < a₂) {K₁ k : ℕ}
    (hK₁_20 : 20 ≤ K₁) (hK₁_log : 4000 * max 0 (Real.log (2 * a₂)) ≤ (K₁ : ℝ))
    (hk : K₁ ≤ k) {t : ℝ} (ht : (3 / 80 : ℝ) * (3 / 2 : ℝ) ^ k ≤ t) :
    -Real.log ((gaussianReal 0 1).real {x : ℝ | |x| ≤ t}) ≤ ((2 * a₂) ^ k)⁻¹ := by
  have hpow_ge : (4 : ℝ) * k ≤ (3 / 2 : ℝ) ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ k by omega)
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) m; norm_num at h1
    rw [pow_add, Nat.cast_add, Nat.cast_ofNat]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) m,
    (by norm_num : (57 : ℝ) ≤ (3 / 2 : ℝ) ^ 10)]
  have htsq : 2 + (k : ℝ) * max 0 (Real.log (2 * a₂)) ≤ t ^ 2 / 2 := by
    have hk_real : (20 : ℝ) ≤ k := by exact_mod_cast (hK₁_20.trans hk)
    have hK_real : (K₁ : ℝ) ≤ k := by exact_mod_cast hk
    have hK20_real : (20 : ℝ) ≤ K₁ := by exact_mod_cast hK₁_20
    have hsq1 : ((3 / 20 : ℝ) * k) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [le_max_left (0 : ℝ) (Real.log (2 * a₂))]
  let x_k := 2 * Real.exp (-t ^ 2 / 2); have hexp2 : 2 * Real.exp (-2) ≤ 1 / 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hexp_t : Real.exp (-t ^ 2 / 2) ≤
    Real.exp (-(2 + (k : ℝ) * max 0 (Real.log (2 * a₂)))) :=
    Real.exp_le_exp.mpr (by linarith [htsq])
  have hx_le_pow : x_k ≤ (1 / 2) * ((2 * a₂) ^ k)⁻¹ := by
    rw [← Real.exp_log (by linarith : 0 < 2 * a₂), ← exp_natCast_mul, ← Real.exp_neg]
    refine (mul_le_mul_of_nonneg_left hexp_t zero_le_two).trans ?_
    rw [show -(2 + (k : ℝ) * max 0 (Real.log (2 * a₂))) =
    -2 + -((k : ℝ) * max 0 (Real.log (2 * a₂))) by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul hexp2
      (Real.exp_le_exp.mpr (by nlinarith [le_max_right (0 : ℝ) (Real.log (2 * a₂))]))
      (Real.exp_nonneg _) (by norm_num)
  have hx_le_half : x_k ≤ 1 / 2 := hx_le_pow.trans (mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))))
  have hp_ge := large_ball_gaussianReal_zero_one_lower
    ((by positivity : (0 : ℝ) ≤ (3 / 80) * (3 / 2) ^ k).trans ht)
  exact (neg_le_neg (Real.log_le_log (by linarith) hp_ge)).trans
    ((neg_log_one_sub_le_two_mul (by dsimp [x_k]; positivity) hx_le_half).trans (by linarith))

private lemma leaf_edge_neg_log_le {n : ℕ} (hn : 1 ≤ n) {M : ℕ}
    (hM : 32 * (n : ℝ) * √(2 * Real.log (4 * (n : ℝ) + 4)) ≤ (2 : ℝ) ^ M)
    {r_term p : ℝ} (hratio : r_term = (2 : ℝ) ^ M / (16 * (n : ℝ)))
    (hp_std : (gaussianReal 0 1).real {x | |x| ≤ r_term} ≤ p) :
    -Real.log p ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h4_pos : 0 < 4 * (n : ℝ) + 4 := by linarith
  have ht_ge : 2 * √(2 * Real.log (4 * (n : ℝ) + 4)) ≤ r_term := by
    rw [hratio, le_div_iff₀ (by positivity)]; linarith
  have htsq : Real.log (4 * (n : ℝ) + 4) ≤ r_term ^ 2 / 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) ht_ge 2
    rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two (Real.log_pos (by linarith))).le] at hsq
    have hsq8 : 8 * Real.log (4 * (n : ℝ) + 4) ≤ r_term ^ 2 := by linarith [hsq]
    nlinarith [hsq8, Real.log_pos (by linarith : (1 : ℝ) < 4 * (n : ℝ) + 4)]
  let x_term := 2 * Real.exp (-r_term ^ 2 / 2)
  have hexp_r : Real.exp (-r_term ^ 2 / 2) ≤ Real.exp (-Real.log (4 * (n : ℝ) + 4)) :=
    Real.exp_le_exp.mpr (by linarith [htsq]); have hx_le : x_term ≤ (2 * (n : ℝ))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hexp_r zero_le_two).trans ?_
    rw [Real.exp_neg, Real.exp_log h4_pos, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ h4_pos (mul_pos zero_lt_two hn_pos)]; linarith
  have hx_half : x_term ≤ 1 / 2 := hx_le.trans (by
    rw [← one_div, one_div_le_one_div (mul_pos zero_lt_two hn_pos) zero_lt_two]; linarith)
  have hp_ge := (large_ball_gaussianReal_zero_one_lower (t := r_term)
    (by rw [hratio]; positivity)).trans hp_std
  have h2eq : 2 * (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by field_simp
  exact (neg_le_neg (Real.log_le_log (by linarith) hp_ge)).trans
    ((neg_log_one_sub_le_two_mul (by dsimp [x_term]; positivity) hx_half).trans (by linarith))

private lemma talagrand_chain_reach {K Ω : Type*} {X : K → Ω → ℝ} {u : ℝ} (hu0 : 0 < u)
    {F₀ : Finset K} (hF₀_ne : F₀.Nonempty) (J M : ℕ) (net : ℝ → Finset K)
    (v₀ : net (2 ^ J * u))
    (π_up : ∀ j : Fin J, net (2 ^ (j : ℕ) * u) → K)
    (hπ_up : ∀ (j : Fin J) (v : net (2 ^ (j : ℕ) * u)), π_up j v ∈ net (2 ^ ((j : ℕ) + 1) * u))
    (π_dn : ∀ k : Fin M, net (u / 2 ^ ((k : ℕ) + 1)) → K)
    (hπ_dn : ∀ (k : Fin M) (v : net (u / 2 ^ ((k : ℕ) + 1))), π_dn k v ∈ net (u / 2 ^ (k : ℕ)))
    (q : F₀ → K) (hq : ∀ s : F₀, q s ∈ net (u / 2 ^ M))
    {ω : Ω}
    (hω_up : ∀ (j : Fin J) (v : net (2 ^ (j : ℕ) * u)),
      |X v.val ω - X (π_up j v) ω| ≤ (1 / 20) * (3 / 4 : ℝ) ^ (j : ℕ) * u)
    (hω_rt : ∀ v : net (2 ^ J * u), |X v.val ω - X v₀.val ω| ≤ (1 / 20) * (3 / 4 : ℝ) ^ J * u)
    (hω_dn : ∀ (k : Fin M) (v : net (u / 2 ^ ((k : ℕ) + 1))),
      |X v.val ω - X (π_dn k v) ω| ≤ (1 / 20) * (3 / 4 : ℝ) ^ ((k : ℕ) + 1) * u)
    (hω_tm : ∀ s : F₀, |X s.val ω - X (q s) ω| ≤ u / (16 * (F₀.card : ℝ)))
    (s : K) (hs : s ∈ F₀) : |X s ω - X v₀.val ω| ≤ u / 2 := by
  let w_dn : ∀ d : ℕ, {x : K // d ≤ M → x ∈ net (u / 2 ^ (M - d))} := Nat.rec
    ⟨q ⟨s, hs⟩, fun _ ↦ by rw [Nat.sub_zero]; exact hq ⟨s, hs⟩⟩
    fun d prev ↦ if h : d < M then ⟨π_dn ⟨M - (d + 1), by omega⟩ ⟨prev.val, by
    rw [show (M - (d + 1)) + 1 = M - d by omega]; exact prev.property h.le⟩,
    fun _ ↦ hπ_dn ⟨M - (d + 1), by omega⟩ _⟩
    else ⟨prev.val, fun hd ↦ absurd hd (not_le.mpr (lt_of_not_ge h))⟩
  let w_up : ∀ j : ℕ, {x : K // j ≤ J → x ∈ net (2 ^ j * u)} := Nat.rec
    ⟨(w_dn M).val, fun _ ↦ by simpa using (w_dn M).property le_rfl⟩
    fun j prev ↦ if h : j < J then ⟨π_up ⟨j, h⟩ ⟨prev.val, prev.property h.le⟩, fun _ ↦ hπ_up ⟨j,
        h⟩ _⟩
    else ⟨prev.val, fun hj ↦ absurd hj (not_le.mpr (lt_of_not_ge h))⟩
  have hdn_chain (d : ℕ) (hd : d ≤ M) : |X (w_dn 0).val ω - X (w_dn d).val ω| ≤
    ∑ i ∈ Finset.range d, (1 / 20) * (3 / 4 : ℝ) ^ ((M - (i + 1)) + 1) * u := by
    induction d with | zero => simp | succ m ihm =>
    have hm : m ≤ M := Nat.le_of_succ_le hd; have hlt : m < M := Nat.lt_of_succ_le hd
    let v_prev : net (u / 2 ^ ((M - (m + 1)) + 1)) := ⟨(w_dn m).val, by
      have hpow : M - m = (M - (m + 1)) + 1 := by omega
      exact hpow ▸ (w_dn m).property hm⟩
    have hedge := hω_dn ⟨M - (m + 1), by omega⟩ v_prev
    rw [show (w_dn (m + 1)).val = π_dn ⟨M - (m + 1), by omega⟩ v_prev by
    simp only [w_dn, dite_eq_left hlt, v_prev], Finset.sum_range_succ]
    exact (abs_sub_le _ (X (w_dn m).val ω) _).trans (add_le_add (ihm hm) hedge)
  have hup_chain (j : ℕ) (hj : j ≤ J) : |X (w_up j).val ω - X (w_up 0).val ω| ≤
    ∑ i ∈ Finset.range j, (1 / 20) * (3 / 4 : ℝ) ^ i * u := by
    induction j with | zero => simp | succ m ihm =>
    have hm : m ≤ J := Nat.le_of_succ_le hj; have hlt : m < J := Nat.lt_of_succ_le hj
    let v_prev : net (2 ^ m * u) := ⟨(w_up m).val, (w_up m).property hm⟩
    have hedge := hω_up ⟨m, hlt⟩ v_prev
    rw [abs_sub_comm (X (w_up m).val ω) (X (π_up ⟨m, hlt⟩ v_prev) ω)] at hedge
    rw [show (w_up (m + 1)).val = π_up ⟨m, hlt⟩ v_prev by
    simp only [w_up, dite_eq_left hlt, v_prev], Finset.sum_range_succ]
    exact (abs_sub_le _ (X (w_up m).val ω) _).trans
      ((add_le_add hedge (ihm hm)).trans_eq (add_comm _ _))
  have hsum_dn :
    ∑ i ∈ Finset.range M, (1 / 20) * (3 / 4 : ℝ) ^ ((M - (i + 1)) + 1) * u ≤ 3 / 20 * u := by
    rw [show (∑ i ∈ Finset.range M, (1 / 20) * (3 / 4 : ℝ) ^ ((M - (i + 1)) + 1) * u) =
    (3 / 80 * u) * ∑ i ∈ Finset.range M, (3 / 4 : ℝ) ^ i by
      rw [Finset.mul_sum]; exact Finset.sum_bij (fun i _ ↦ M - (i + 1))
        (fun _ hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun _ hi₁ _ hi₂ _ ↦ by
          have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
        (fun j hj ↦ ⟨M - (j + 1), Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun i hi ↦ by have := Finset.mem_range.mp hi; rw [pow_succ]; ring)]
    have hg := geom_sum_le_inv_one_sub (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) M
    norm_num at hg; nlinarith
  have hsum_up : ∑ i ∈ Finset.range J, (1 / 20) * (3 / 4 : ℝ) ^ i * u ≤ 4 / 20 * u := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hg := geom_sum_le_inv_one_sub (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) J
    norm_num at hg; nlinarith
  have hterm : |X s ω - X (w_dn 0).val ω| ≤ 1 / 16 * u :=
    (hω_tm ⟨s, hs⟩).trans ((div_le_iff₀ (by positivity)).mpr (by
      have : (1 : ℝ) ≤ F₀.card := Nat.one_le_cast.mpr hF₀_ne.card_pos; nlinarith))
  have hroot : |X (w_up J).val ω - X v₀.val ω| ≤ 1 / 20 * u := by
    have h0 := hω_rt ⟨(w_up J).val, (w_up J).property le_rfl⟩
    nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) (n := J)]
  have htri1 := abs_sub_le (X s ω) (X (w_dn 0).val ω) (X v₀.val ω)
  have htri2 := abs_sub_le (X (w_dn 0).val ω) (X (w_dn M).val ω) (X v₀.val ω)
  have htri3 := abs_sub_le (X (w_up 0).val ω) (X (w_up J).val ω) (X v₀.val ω)
  rw [show (w_up 0).val = (w_dn M).val from rfl, abs_sub_comm (X (w_dn M).val ω) (X (w_up J).val ω)]
    at htri3
  have hdn_le := (hdn_chain M le_rfl).trans hsum_dn
  have hup_le := (hup_chain J le_rfl).trans hsum_up
  rw [show (w_up 0).val = (w_dn M).val from rfl] at hup_le; linarith

private lemma forall_finset_le_of_countable
    {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : T → Ω → ℝ} (hZ_meas : ∀ t, Measurable (Z t))
    {D₀ : Set T} (hD₀ : D₀.Countable) (u : ℝ) {c : ℝ}
    (hfin : ∀ F : Finset T, (F : Set T) ⊆ D₀ →
      c ≤ P.real {ω | ∀ s ∈ F, ∀ t ∈ F, |Z t ω - Z s ω| ≤ u}) :
    c ≤ P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |Z t ω - Z s ω| ≤ u} := by
  classical
  rcases D₀.eq_empty_or_nonempty with rfl | hD₀_ne
  · simpa using hfin ∅ (by simp)
  obtain ⟨f, hf_eq⟩ := hD₀.exists_eq_range hD₀_ne
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image f
  let A : ℕ → Set Ω := fun n ↦ {ω | ∀ s ∈ F n, ∀ t ∈ F n, |Z t ω - Z s ω| ≤ u}
  have hA_meas (n : ℕ) : MeasurableSet (A n) := by
    rw [show A n = ⋂ s ∈ F n, ⋂ t ∈ F n, {ω | |Z t ω - Z s ω| ≤ u} by
      refine Set.ext fun ω ↦ ?_; simp [A]]
    exact MeasurableSet.biInter (F n).countable_toSet fun s _ ↦
      MeasurableSet.biInter (F n).countable_toSet fun t _ ↦
      measurableSet_le ((hZ_meas t).sub (hZ_meas s)).norm measurable_const
  have hA_iInter : ⋂ n, A n = {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |Z t ω - Z s ω| ≤ u} := by
    refine Set.ext fun ω ↦ ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, hf_eq, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, A, F]
    exact ⟨fun h i j ↦ h (max i j) _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_max_left i j)), rfl⟩) _ (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j)), rfl⟩),
      fun h n s hs t ht ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact h i j⟩
  have htend : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 (P.real (⋂ n, A n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (MeasureTheory.tendsto_measure_iInter_atTop (μ := P) (fun n ↦ (hA_meas n).nullMeasurableSet)
    (fun m n hmn ω hω s hs t ht ↦ hω s
    (Finset.image_mono (f := f) (Finset.range_mono (Nat.add_le_add_right hmn 1)) hs) t
    (Finset.image_mono (f := f) (Finset.range_mono (Nat.add_le_add_right hmn 1)) ht))
    ⟨0, measure_ne_top P _⟩)
  rw [hA_iInter] at htend; exact ge_of_tendsto htend (.of_forall fun n ↦ hfin (F n) fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [hf_eq]; exact Set.mem_range_self i)

/-- **Talagrand's Gaussian small-ball lower bound**: if `(X_t)_{t ∈ K}` is a centered Gaussian
process on a nonempty compact metric space `(K, dist)` of diameter `≤ δ` with canonical metric
dominated by `dist`, and `Ψ : ℝ → ℝ` dominates the covering numbers `N(ε, K)` on `(0, δ)` with
doubling bounds `a₁ * Ψ ε ≤ Ψ (ε / 2) ≤ a₂ * Ψ ε` (`1 < a₁ ≤ a₂`), then there exists `k > 0`
depending only on `a₁, a₂` such that for every countable `D₀ ⊆ K` and every `u ∈ (0, δ)`,
`Real.exp (-k * Ψ u) ≤ P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |X s ω - X t ω| ≤ u}`. -/
theorem talagrand_gaussian_smallBall_le
    {K Ω : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : K → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)) = multivariateGaussian 0 S)
    (hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2)
    {δ : ℝ} (_hδ : 0 < δ) (hdiam : ∀ s t : K, dist s t ≤ δ)
    {D₀ : Set K} (hD₀ : D₀.Countable)
    {Ψ : ℝ → ℝ} {a₁ a₂ : ℝ} (ha₁ : 1 < a₁) (ha₂ : a₁ ≤ a₂)
    (hΨ_cov : ∀ ε ∈ Set.Ioo 0 δ,
      ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set K)).toNat : ℝ) ≤ Ψ ε)
    (hΨ_scale : ∀ ε ∈ Set.Ioo 0 δ, a₁ * Ψ ε ≤ Ψ (ε / 2) ∧ Ψ (ε / 2) ≤ a₂ * Ψ ε) :
    ∃ k > 0, ∀ u ∈ Set.Ioo 0 δ,
      Real.exp (-k * Ψ u) ≤ P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |X s ω - X t ω| ≤ u} := by
  classical
  have ha₂_pos : 0 < a₂ := by linarith
  let c₀ := (2 / √(2 * π)) * Real.exp (-1 / 2); have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let C_up1 := max 1 (Real.log (40 / c₀)); let C_up2 := max 1 (Real.log (8 / 3))
  let r₁ := a₁⁻¹; have hr₁0 : 0 ≤ r₁ := inv_nonneg.mpr (by linarith)
  have hr₁1 : r₁ < 1 := inv_lt_one_of_one_lt₀ ha₁
  let K₁ := max 20 ⌈4000 * max 0 (Real.log (2 * a₂))⌉₊
  let C_sm := max 1 (Real.log (80 / (3 * c₀)))
  let k_const := (C_up1 * (1 - r₁)⁻¹ + C_up2 * r₁ * ((1 - r₁)⁻¹) ^ 2) +
    ((K₁ : ℝ) * a₂ ^ K₁ * C_sm + 2 * a₂ + 1)
  refine ⟨k_const, by dsimp [k_const, C_up1, C_up2, C_sm]; positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hu.1; have huδ : u < δ := hu.2
  have hΨu_ge_one : 1 ≤ Ψ u := (Nat.one_le_cast.mpr (coveringNumber_toNat_pos
    (isCompact_univ : IsCompact (Set.univ : Set K)).totallyBounded Set.univ_nonempty hu0)).trans
    (hΨ_cov u hu); refine (forall_finset_le_of_countable hX_meas hD₀ u fun F₀ _ ↦ ?_).trans
    (measureReal_mono fun ω hω s hs t ht ↦ by simpa [abs_sub_comm] using hω s hs t ht)
  rcases F₀.eq_empty_or_nonempty with rfl | hF₀_ne
  · rw [show {ω | ∀ s ∈ (∅ : Finset K), ∀ t ∈ (∅ : Finset K), |X t ω - X s ω| ≤ u} = Set.univ by
      ext; simp, probReal_univ]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (by dsimp [k_const, C_up1, C_up2, C_sm]; positivity)) (by linarith))
  have hexJ : ∃ n : ℕ, δ ≤ 2 ^ (n + 1) * u := ⟨⌈δ / u⌉₊,
    (by have := Nat.le_ceil (δ / u); rw [div_le_iff₀ hu0] at this; linarith :
    δ ≤ ((⌈δ / u⌉₊ : ℝ) + 2) * u).trans (mul_le_mul_of_nonneg_right (by
    exact_mod_cast (show ⌈δ / u⌉₊ + 2 ≤ 2 ^ (⌈δ / u⌉₊ + 1) by
    induction ⌈δ / u⌉₊ with | zero => norm_num | succ m ihm => rw [pow_succ]; omega)) hu0.le)⟩
  let J := Nat.find hexJ; have hJ_upper : δ ≤ 2 ^ (J + 1) * u := Nat.find_spec hexJ
  have hJ_lower (j : ℕ) (hj : j ≤ J) : 2 ^ j * u < δ := by
    have hJ_lt : 2 ^ J * u < δ := by cases hJ0 : J with
      | zero => simpa [hJ0] using huδ
      | succ m => have hm := Nat.find_min hexJ (show m < J by omega); push Not at hm; exact hm
    rcases eq_or_lt_of_le hj with rfl | hlt; · exact hJ_lt
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) hlt) hu0).trans hJ_lt
  have hΨ_up_le (j : ℕ) (hj : j ≤ J) : Ψ (2 ^ j * u) ≤ r₁ ^ j * Ψ u := by
    induction j with | zero => simp | succ m ihm =>
    have hsc := (hΨ_scale (2 ^ (m + 1) * u) ⟨by positivity, hJ_lower (m + 1) hj⟩).1
    rw [show 2 ^ (m + 1) * u / 2 = 2 ^ m * u by rw [pow_succ]; ring] at hsc
    have hstep : Ψ (2 ^ (m + 1) * u) ≤ r₁ * Ψ (2 ^ m * u) := by
      dsimp [r₁]; rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    exact hstep.trans ((mul_le_mul_of_nonneg_left (ihm (Nat.le_of_succ_le hj)) hr₁0).trans_eq
    (by rw [pow_succ']; ring))
  have hΨ_dn_le (k : ℕ) : Ψ (u / 2 ^ k) ≤ a₂ ^ k * Ψ u := by
    induction k with | zero => simp | succ m ihm =>
    have hsc := (hΨ_scale (u / 2 ^ m) ⟨by positivity,
    (div_le_self hu0.le (one_le_pow₀ (by norm_num))).trans_lt huδ⟩).2
    rw [show u / 2 ^ m / 2 = u / 2 ^ (m + 1) by rw [pow_succ]; ring] at hsc
    exact hsc.trans ((mul_le_mul_of_nonneg_left ihm ha₂_pos.le).trans_eq (by rw [pow_succ']; ring))
  obtain ⟨M, hM_bound⟩ :
    ∃ M : ℕ, 32 * (F₀.card : ℝ) * √(2 * Real.log (4 * (F₀.card : ℝ) + 4)) ≤ (2 : ℝ) ^ M :=
    ⟨⌈32 * (F₀.card : ℝ) * √(2 * Real.log (4 * (F₀.card : ℝ) + 4))⌉₊,
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  let net (r : ℝ) : Finset K :=
    (Metric.finite_minimalCover (ε := Real.toNNReal r) (A := (Set.univ : Set K))).toFinset
  have hnet_cover {r : ℝ} (hr : 0 < r) (x : K) : ∃ y ∈ net r, dist x y ≤ r := by
    have hcov : Metric.IsCover (Real.toNNReal r) (Set.univ : Set K) (net r : Set K) := by
      rw [Set.Finite.coe_toFinset]; exact Metric.isCover_minimalCover
        (coveringNumber_ne_top_of_totallyBounded
          (isCompact_univ : IsCompact (Set.univ : Set K)).totallyBounded (Real.toNNReal_pos.mpr hr))
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov.subset_iUnion_closedBall (Set.mem_univ x))
    exact ⟨y, Finset.mem_coe.mp hy,
    by have hd := Metric.mem_closedBall.mp hxy; rwa [Real.coe_toNNReal r hr.le] at hd⟩
  have hnet_card {r : ℝ} (hr : r ∈ Set.Ioo 0 δ) : ((net r).card : ℝ) ≤ Ψ r := by
    have henc := Metric.encard_minimalCover (coveringNumber_ne_top_of_totallyBounded
    (isCompact_univ : IsCompact (Set.univ : Set K)).totallyBounded (Real.toNNReal_pos.mpr hr.1))
    rw [← Set.Finite.coe_toFinset (Metric.finite_minimalCover),
    Set.encard_coe_eq_coe_finsetCard] at henc
    rw [show (net r).card = (Metric.coveringNumber (Real.toNNReal r) (Set.univ : Set K)).toNat from
    (ENat.toNat_natCast _).symm.trans (congrArg ENat.toNat henc)]; exact hΨ_cov r hr
  let V_up : Fin (J + 1) → Finset K := fun j ↦ net (2 ^ (j : ℕ) * u)
  let V_dn : Fin (M + 1) → Finset K := fun k ↦ net (u / 2 ^ (k : ℕ))
  obtain ⟨v₀_raw, hv₀_mem, _⟩ := hnet_cover (show (0 : ℝ) < 2 ^ J * u by positivity)
    (Classical.arbitrary K); let v₀ : V_up ⟨J, Nat.lt_succ_self J⟩ := ⟨v₀_raw, hv₀_mem⟩
  choose π_up hπ_up using fun (j : Fin J) (v : V_up j.castSucc) ↦
    hnet_cover (show (0 : ℝ) < 2 ^ ((j : ℕ) + 1) * u by positivity) v.val
  choose π_dn hπ_dn using fun (k : Fin M) (v : V_dn k.succ) ↦
    hnet_cover (show (0 : ℝ) < u / 2 ^ (k : ℕ) by positivity) v.val
  choose q hq using fun (s : F₀) ↦ hnet_cover (show (0 : ℝ) < u / 2 ^ M by positivity) s.val
  let Edge := (Σ j : Fin J, V_up j.castSucc) ⊕ V_up ⟨J, Nat.lt_succ_self J⟩ ⊕
    (Σ k : Fin M, V_dn k.succ) ⊕ F₀; let src : Edge → K
    | Sum.inl ⟨_, v⟩ | Sum.inr (Sum.inl v) | Sum.inr (Sum.inr (Sum.inl ⟨_, v⟩)) => v.val
    | Sum.inr (Sum.inr (Sum.inr s)) => s.val
  let dst : Edge → K
    | Sum.inl ⟨j, v⟩ => π_up j v | Sum.inr (Sum.inl _) => v₀.val
    | Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩)) => π_dn k v | Sum.inr (Sum.inr (Sum.inr s)) => q s
  let thresh : Edge → ℝ
    | Sum.inl ⟨j, _⟩ => (1 / 20) * (3 / 4 : ℝ) ^ (j : ℕ) * u
    | Sum.inr (Sum.inl _) => (1 / 20) * (3 / 4 : ℝ) ^ J * u
    | Sum.inr (Sum.inr (Sum.inl ⟨k, _⟩)) => (1 / 20) * (3 / 4 : ℝ) ^ ((k : ℕ) + 1) * u
    | Sum.inr (Sum.inr (Sum.inr _)) => u / (16 * (F₀.card : ℝ))
  let bound : Edge → ℝ
    | Sum.inl ⟨j, _⟩ => 2 ^ ((j : ℕ) + 1) * u
    | Sum.inr (Sum.inl _) => 2 ^ (J + 1) * u
    | Sum.inr (Sum.inr (Sum.inl ⟨k, _⟩)) => u / 2 ^ (k : ℕ)
    | Sum.inr (Sum.inr (Sum.inr _)) => u / 2 ^ M
  have hbound_pos (e : Edge) : 0 < bound e := by
    rcases e with ⟨j, _⟩ | _ | ⟨k, _⟩ | _ <;> dsimp [bound] <;> positivity
  have hthresh_nn (e : Edge) : 0 ≤ thresh e := by
    rcases e with ⟨j, _⟩ | _ | ⟨k, _⟩ | _ <;> dsimp [thresh] <;> positivity
  have hdist_le_bound (e : Edge) : dist (src e) (dst e) ≤ bound e := by
    rcases e with ⟨j, v⟩ | v | ⟨k, v⟩ | s
    exacts [(hπ_up j v).2, (hdiam v.val v₀.val).trans hJ_upper, (hπ_dn k v).2, (hq s).2]
  have hinc_subset : {ω | ∀ e : Edge, |X (src e) ω - X (dst e) ω| ≤ thresh e} ⊆
    {ω | ∀ s ∈ F₀, ∀ t ∈ F₀, |X t ω - X s ω| ≤ u} := fun ω hω s hs t ht ↦ by
    have hreach := talagrand_chain_reach (X := X) (ω := ω) hu0 hF₀_ne J M net v₀ π_up
      (fun j v ↦ (hπ_up j v).1) π_dn (fun k v ↦ (hπ_dn k v).1) q (fun r ↦ (hq r).1)
      (fun j v ↦ hω (Sum.inl ⟨j, v⟩)) (fun v ↦ hω (Sum.inr (Sum.inl v)))
      (fun k v ↦ hω (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))
      (fun r ↦ hω (Sum.inr (Sum.inr (Sum.inr r))))
    exact (abs_sub_le (X t ω) (X v₀.val ω) (X s ω)).trans
      (by rw [abs_sub_comm (X v₀.val ω)]; linarith [hreach t ht, hreach s hs])
  obtain ⟨nEdge, hnEdge⟩ : ∃ n : ℕ, n = Fintype.card Edge := ⟨_, rfl⟩
  have : NeZero nEdge := ⟨hnEdge ▸ (Fintype.card_pos_iff.mpr ⟨Sum.inr (Sum.inl v₀)⟩).ne'⟩
  let e_enum : Fin nEdge ≃ Edge :=
    (Fin.castOrderIso hnEdge).toEquiv.trans (Fintype.equivFin Edge).symm
  obtain ⟨S_e, hSe_psd, hSe_map, hSe_diag⟩ := multivariateGaussian_linear_increments
    hX_meas hX_gauss hX_dist (fun i ↦ src (e_enum i)) (fun i ↦ dst (e_enum i))
  let p_edge : Edge → ℝ := fun e ↦
    (gaussianReal 0 (S_e (e_enum.symm e) (e_enum.symm e)).toNNReal).real {x : ℝ | |x| ≤ thresh e}
  have hp_std (e : Edge) : (gaussianReal 0 1).real {x : ℝ | |x| ≤ thresh e / bound e} ≤ p_edge e :=
    gaussianReal_abs_le_of_var_le (hbound_pos e)
    ((Real.coe_toNNReal _ hSe_psd.diag_nonneg).le.trans
    ((by simpa using hSe_diag (e_enum.symm e) :
    (S_e (e_enum.symm e) (e_enum.symm e) : ℝ) ≤ dist (src e) (dst e) ^ 2).trans
    (pow_le_pow_left₀ dist_nonneg (hdist_le_bound e) 2))) (hthresh_nn e)
  have hp_pos (e : Edge) : 0 < p_edge e := by
    have htr : 0 < thresh e / bound e := div_pos (by
      have hcard_pos : (0 : ℝ) < F₀.card := Nat.cast_pos.mpr hF₀_ne.card_pos
      rcases e with ⟨j, _⟩ | _ | ⟨k, _⟩ | _ <;> dsimp only [thresh] <;> positivity) (hbound_pos e)
    have hmin_pos : 0 < min 1 (thresh e / bound e) := lt_min zero_lt_one htr
    exact (mul_pos hc₀ hmin_pos).trans_le
      ((small_ball_gaussianReal_zero_one_lower hmin_pos.le (min_le_left _ _)).trans
        ((measureReal_mono (s₁ := {x : ℝ | |x| ≤ min 1 (thresh e / bound e)})
          fun _ (hx : |_| ≤ min 1 (thresh e / bound e)) ↦ hx.trans (min_le_right _ _)).trans
          (hp_std e)))
  have hprod_le : ∏ e : Edge, p_edge e ≤
    P.real {ω | ∀ e : Edge, |X (src e) ω - X (dst e) ω| ≤ thresh e} := by
    have hsidak := sidak_multivariateGaussian S_e hSe_psd (fun i ↦ thresh (e_enum i))
      (fun i ↦ hthresh_nn (e_enum i))
    rw [Fintype.prod_equiv e_enum (fun i ↦ (gaussianReal 0 (S_e i i).toNNReal).real
    {x : ℝ | |x| ≤ thresh (e_enum i)}) p_edge fun i ↦ by simp [p_edge]] at hsidak
    refine hsidak.trans_eq ?_
    let B_e : Set (EuclideanSpace ℝ (Fin nEdge)) := {x | ∀ i, |x i| ≤ thresh (e_enum i)}
    have hB_meas : MeasurableSet B_e := by
      rw [show B_e = ⋂ i : Fin nEdge,
        {x : EuclideanSpace ℝ (Fin nEdge) | |x i| ≤ thresh (e_enum i)} by ext x; simp [B_e]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le
        (PiLp.continuous_apply 2 (fun _ : Fin nEdge ↦ ℝ) i).measurable.norm measurable_const
    let f_e : Ω → EuclideanSpace ℝ (Fin nEdge) := fun ω ↦
      WithLp.toLp 2 (fun i : Fin nEdge ↦ X (src (e_enum i)) ω - X (dst (e_enum i)) ω)
    have hpre : f_e ⁻¹' B_e = {ω | ∀ e : Edge, |X (src e) ω - X (dst e) ω| ≤ thresh e} := by
      ext ω; dsimp only [Set.mem_preimage, Set.mem_ofPred_eq, B_e, f_e]
      exact ⟨fun h e ↦ by simpa using h (e_enum.symm e), fun h i ↦ h (e_enum i)⟩
    rw [← hpre]; change (multivariateGaussian 0 S_e).real B_e = P.real (f_e ⁻¹' B_e)
    have hf_meas : Measurable (fun ω ↦ WithLp.toLp 2
      (fun i : Fin nEdge ↦ X (src (e_enum i)) ω - X (dst (e_enum i)) ω)) :=
      measurable_toLp_pi fun i ↦ (hX_meas (src (e_enum i))).sub (hX_meas (dst (e_enum i)))
    rw [Measure.real, Measure.real, ← hSe_map, Measure.map_apply (μ := P) hf_meas hB_meas]
  have hlog_up : ∀ (j : ℕ) (hj : j ≤ J) (v : V_up ⟨j, Nat.lt_succ_of_le hj⟩),
    -Real.log (p_edge (if hlt : j < J then Sum.inl ⟨⟨j, hlt⟩, v⟩ else
    Sum.inr (Sum.inl ⟨v.val, (le_antisymm hj (not_lt.mp hlt)) ▸ v.property⟩))) ≤
    C_up1 + (j : ℝ) * C_up2 := fun j hj v ↦ by
    set e : Edge := if hlt : j < J then Sum.inl ⟨⟨j, hlt⟩, v⟩ else
      Sum.inr (Sum.inl ⟨v.val, (le_antisymm hj (not_lt.mp hlt)) ▸ v.property⟩)
    have hratio : thresh e / bound e = (1 / 40 : ℝ) * (3 / 8 : ℝ) ^ j := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero; have hu_ne : u ≠ 0 := hu0.ne'
      have h38 : (3 / 8 : ℝ) ^ j = (3 / 4 : ℝ) ^ j / (2 : ℝ) ^ j := by rw [← div_pow]; norm_num
      dsimp only [e]; split_ifs with hlt
      · dsimp only [thresh, bound]; rw [pow_succ 2 j, h38]; field_simp [h2j, hu_ne]; norm_num
      · have hjJ : j = J := le_antisymm hj (not_lt.mp hlt); subst hjJ
        dsimp only [thresh, bound]; rw [pow_succ 2 J, h38]; field_simp [h2j, hu_ne]; norm_num
    have hp_lo : (c₀ / 40) * (3 / 8 : ℝ) ^ j ≤ p_edge e := by
      have h1 := small_ball_gaussianReal_zero_one_lower (t := thresh e / bound e)
        (by rw [hratio]; positivity) (by
          rw [hratio]; have : (3 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith)
      rw [hratio, show 2 / √(2 * π) * Real.exp (-1 / 2) * ((1 / 40 : ℝ) * (3 / 8 : ℝ) ^ j) =
        (c₀ / 40) * (3 / 8 : ℝ) ^ j by dsimp [c₀]; ring, ← hratio] at h1
      exact h1.trans (hp_std e)
    have hlog_le := Real.log_le_log (by positivity) hp_lo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      show c₀ / 40 = (40 / c₀)⁻¹ by field_simp,
      show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_inv] at hlog_le
    nlinarith [le_max_right (1 : ℝ) (Real.log (40 / c₀)), le_max_right (1 : ℝ) (Real.log (8 / 3)),
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hC1_nn : 0 ≤ C_up1 := zero_le_one.trans (le_max_left _ _)
  have hC2_nn : 0 ≤ C_up2 := zero_le_one.trans (le_max_left _ _)
  have hCsm_nn : 0 ≤ C_sm := zero_le_one.trans (le_max_left _ _)
  have hsum_up_root : (∑ p : Σ j : Fin J, V_up j.castSucc, -Real.log (p_edge (Sum.inl p))) +
    (∑ v : V_up ⟨J, Nat.lt_succ_self J⟩, -Real.log (p_edge (Sum.inr (Sum.inl v)))) ≤
    (C_up1 * (1 - r₁)⁻¹ + C_up2 * r₁ * ((1 - r₁)⁻¹) ^ 2) * Ψ u := by
    have hterm_j (j : ℕ) (hj : j ≤ J) :
        (∑ v : V_up ⟨j, Nat.lt_succ_of_le hj⟩, -Real.log (p_edge (if hlt : j < J then
          Sum.inl ⟨⟨j, hlt⟩, v⟩ else
          Sum.inr (Sum.inl ⟨v.val, (le_antisymm hj (not_lt.mp hlt)) ▸ v.property⟩)))) ≤
        (r₁ ^ j * (C_up1 + (j : ℝ) * C_up2)) * Ψ u := by
      have hsum_le := Finset.sum_le_sum
        (s := (Finset.univ : Finset (V_up ⟨j, Nat.lt_succ_of_le hj⟩))) fun v _ ↦ hlog_up j hj v
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe (V_up _), nsmul_eq_mul] at hsum_le
      have hcard_j :=
        (hnet_card (r := 2 ^ j * u) ⟨by positivity, hJ_lower j hj⟩).trans (hΨ_up_le j hj)
      exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcard_j
        (add_nonneg hC1_nn (mul_nonneg (Nat.cast_nonneg j) hC2_nn))).trans_eq (by ring))
    rw [Fintype.sum_sigma]
    have hfinJ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J))) fun j _ ↦ by
      simpa only [dite_eq_left j.isLt] using hterm_j j j.isLt.le
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (r₁ ^ j * (C_up1 + (j : ℝ) * C_up2)) * Ψ u)] at hfinJ
    have hcomb : (∑ j ∈ Finset.range J, (r₁ ^ j * (C_up1 + (j : ℝ) * C_up2)) * Ψ u) +
        (r₁ ^ J * (C_up1 + (J : ℝ) * C_up2)) * Ψ u = (C_up1 * ∑ j ∈ Finset.range (J + 1), r₁ ^ j +
        C_up2 * ∑ j ∈ Finset.range (J + 1), (j : ℝ) * r₁ ^ j) * Ψ u := by
      rw [← Finset.sum_range_succ (fun j ↦ r₁ ^ j * (C_up1 + (j : ℝ) * C_up2) * Ψ u) J,
        ← Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ((add_le_add hfinJ
      (by simpa only [dite_eq_right (lt_irrefl J)] using hterm_j J le_rfl)).trans_eq
      hcomb).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact (add_le_add (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr₁0 hr₁1 (J + 1)) hC1_nn)
      (mul_le_mul_of_nonneg_left (arith_geom_sum_le hr₁0 hr₁1 (J + 1)) hC2_nn)).trans_eq (by ring)
  have hdn_ratio (k : Fin M) (v : V_dn k.succ) : thresh (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))) /
    bound (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))) = (3 / 80 : ℝ) * (3 / 2 : ℝ) ^ (k : ℕ) := by
    have h2k : (2 : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero (k : ℕ) two_ne_zero
    have hu_ne : u ≠ 0 := hu0.ne'; dsimp only [thresh, bound]; rw [pow_succ]; field_simp
    rw [← mul_pow, show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num]; ring
  have hdn_p_lo (k : Fin M) (v : V_dn k.succ) :
      (3 * c₀) / 80 ≤ p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))) := by
    set e : Edge := Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))
    have hge_380 : (3 / 80 : ℝ) ≤ thresh e / bound e := by
      rw [hdn_ratio k v]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := (k : ℕ))]
    exact ((by dsimp only [c₀]; ring : (3 * c₀) / 80 =
      2 / √(2 * π) * Real.exp (-1 / 2) * (3 / 80)).le.trans
      ((small_ball_gaussianReal_zero_one_lower (t := 3 / 80) (by norm_num) (by norm_num)).trans
      (measureReal_mono (s₁ := {x : ℝ | |x| ≤ (3 / 80 : ℝ)})
      fun _ (hx : |_| ≤ (3 / 80 : ℝ)) ↦ hx.trans hge_380))).trans (hp_std e)
  have hsum_dn : (∑ p : Σ k : Fin M, V_dn k.succ,
      -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl p))))) ≤
      ((K₁ : ℝ) * a₂ ^ K₁ * C_sm + 2 * a₂) * Ψ u := by
    rw [Fintype.sum_sigma,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M ↦ (k : ℕ) < K₁)]
    have hsmall_k (k : Fin M) (hk : (k : ℕ) < K₁) :
        (∑ v : V_dn k.succ, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        a₂ ^ K₁ * C_sm * Ψ u := by
      have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset (V_dn k.succ))) fun v _ ↦ show
          -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩)))) ≤ C_sm by
        have h1 := Real.log_le_log (by positivity) (hdn_p_lo k v)
        rw [show (3 * c₀) / 80 = (80 / (3 * c₀))⁻¹ by field_simp, Real.log_inv] at h1
        exact ((neg_le_neg h1).trans_eq (neg_neg _)).trans (le_max_right 1 _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe (V_dn k.succ), nsmul_eq_mul]
        at hsum_v
      have hcard_le := ((hnet_card (r := u / 2 ^ ((k : ℕ) + 1)) ⟨by positivity,
        (div_le_self hu0.le (one_le_pow₀ (by norm_num))).trans_lt huδ⟩).trans
        (hΨ_dn_le (k + 1))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt hk))
        (by linarith))
      exact hsum_v.trans ((mul_le_mul_of_nonneg_right hcard_le hCsm_nn).trans_eq (by ring))
    have hlarge_k (k : Fin M) (hk_not : ¬ (k : ℕ) < K₁) :
        (∑ v : V_dn k.succ, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        a₂ * (1 / 2 : ℝ) ^ (k : ℕ) * Ψ u := by
      have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset (V_dn k.succ))) fun v _ ↦ show
          -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩)))) ≤ ((2 * a₂) ^ (k : ℕ))⁻¹ by
        set e : Edge := Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))
        have hge380 : (3 / 80 : ℝ) ≤ thresh e / bound e := by
          rw [hdn_ratio k v]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := (k : ℕ))]
        have hpos_e : 0 < (gaussianReal 0 1).real {x : ℝ | |x| ≤ thresh e / bound e} :=
          lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / √(2 * π) * Real.exp (-1 / 2) * (3 / 80))
            ((small_ball_gaussianReal_zero_one_lower (t := 3 / 80) (by norm_num)
              (by norm_num)).trans
            (measureReal_mono (s₁ := {x : ℝ | |x| ≤ (3 / 80 : ℝ)})
            fun _ (hx : |_| ≤ (3 / 80 : ℝ)) ↦ hx.trans hge380))
        exact (neg_le_neg (Real.log_le_log hpos_e (hp_std e))).trans
          (down_tail_log_le (ha₁.trans_le ha₂) (le_max_left 20 _)
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 20 _)))
          (not_lt.mp hk_not) (hdn_ratio k v).ge)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe (V_dn k.succ), nsmul_eq_mul]
        at hsum_v
      have hcard_le := (hnet_card (r := u / 2 ^ ((k : ℕ) + 1)) ⟨by positivity,
        (div_le_self hu0.le (one_le_pow₀ (by norm_num))).trans_lt huδ⟩).trans (hΨ_dn_le (k + 1))
      refine hsum_v.trans ((mul_le_mul_of_nonneg_right hcard_le
        (inv_nonneg.mpr (pow_nonneg (by linarith) _))).trans_eq ?_)
      have ha₂_ne : a₂ ≠ 0 := by linarith
      rw [pow_succ a₂, mul_pow, mul_inv, one_div, ← inv_pow]
      field_simp [pow_ne_zero (k : ℕ) ha₂_ne]
    let filt := Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < K₁)
    have hpart1 : (∑ k ∈ filt, ∑ v : V_dn k.succ,
        -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        (K₁ : ℝ) * a₂ ^ K₁ * C_sm * Ψ u := by
      have hcard_f : (filt.card : ℝ) ≤ K₁ := by
        exact_mod_cast (Finset.card_image_of_injective filt Fin.val_injective).symm.trans_le
          ((Finset.card_le_card fun _ hn ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans_eq
            (Finset.card_range K₁))
      exact ((Finset.sum_le_sum fun k hk ↦ hsmall_k k (Finset.mem_filter.mp hk).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hcard_f (by positivity)).trans_eq (by ring))
    have hpart2 : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ ¬ (k : ℕ) < K₁),
        ∑ v : V_dn k.succ, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        2 * a₂ * Ψ u := by
      refine (((Finset.sum_le_sum fun k hk ↦ hlarge_k k (Finset.mem_filter.mp hk).2).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)).trans_eq (by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ a₂ * (1 / 2 : ℝ) ^ k * Ψ u),
            ← Finset.sum_mul, ← Finset.mul_sum])).trans ?_
      have hg := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) M
      norm_num at hg; nlinarith [mul_nonneg ha₂_pos.le (by linarith : 0 ≤ Ψ u)]
    exact (add_le_add hpart1 hpart2).trans_eq (by ring)
  have hsum_term : (∑ s : F₀, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inr s))))) ≤ Ψ u := by
    have hsum_s := Finset.sum_le_sum (s := (Finset.univ : Finset F₀)) fun s _ ↦
      leaf_edge_neg_log_le hF₀_ne.card_pos hM_bound (by
        dsimp only [thresh, bound]
        rw [div_div_div_eq, mul_comm u, mul_div_mul_right _ _ hu0.ne'])
        (hp_std (Sum.inr (Sum.inr (Sum.inr s))))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hF₀_ne.card_pos).ne'] at hsum_s
    exact hsum_s.trans hΨu_ge_one
  have htotal_log : -Real.log (∏ e : Edge, p_edge e) ≤ k_const * Ψ u := by
    rw [Real.log_prod fun e _ ↦ (hp_pos e).ne', ← Finset.sum_neg_distrib,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [k_const]; linarith [hsum_up_root, hsum_dn, hsum_term]
  have hexp_le : Real.exp (-k_const * Ψ u) ≤ ∏ e : Edge, p_edge e := by
    have h1 := Real.exp_le_exp.mpr (neg_le.mp htotal_log)
    rwa [Real.exp_log (Finset.prod_pos fun e _ ↦ hp_pos e), ← neg_mul] at h1
  exact hexp_le.trans (hprod_le.trans (measureReal_mono hinc_subset))

private lemma hasSubgaussianIncrementProcess_of_gaussian_dist
    {K Ω : Type*} [PseudoMetricSpace K] [MeasurableSpace Ω]
    {P : Measure Ω}
    {X : K → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)) = multivariateGaussian 0 S)
    (hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2) :
    IsSubgaussianIncrementProcess X 1 P := by
  classical
  refine isSubgaussianIncrementProcess_iff.mpr ⟨hX_meas, fun s t ↦ ?_⟩
  obtain ⟨S₁, hS₁_psd, hS₁_map, hS₁_diag⟩ := multivariateGaussian_linear_increments
    hX_meas hX_gauss hX_dist (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ t)
  have hdX_meas : Measurable (fun ω ↦ X s ω - X t ω) := (hX_meas s).sub (hX_meas t)
  have hlaw : P.map (fun ω ↦ X s ω - X t ω) = gaussianReal 0 (S₁ 0 0).toNNReal := by
    have hev :=
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS₁_psd (i := (0 : Fin 1))).map_eq
    change Measure.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (multivariateGaussian 0 S₁) = _
      at hev
    rwa [← hS₁_map, Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      (measurable_toLp_pi fun _ ↦ hdX_meas)] at hev
  have hv_le : (S₁ 0 0).toNNReal ≤ (1 * nnDist s t) ^ 2 := by
    rw [one_mul, ← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnDist]
    exact (Real.coe_toNNReal _ hS₁_psd.diag_nonneg).le.trans (hS₁_diag 0)
  refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
  · rw [show (fun ω ↦ Real.exp (lam * (X s ω - X t ω))) = (fun x ↦ Real.exp (lam * x)) ∘
      (fun ω ↦ X s ω - X t ω) from rfl,
      ← integrable_map_measure (by fun_prop) hdX_meas.aemeasurable, hlaw]
    exact integrable_exp_mul_gaussianReal lam
  · rw [mgf, show (fun ω ↦ Real.exp (lam * (X s ω - X t ω))) = (fun x ↦ Real.exp (lam * x)) ∘
      (fun ω ↦ X s ω - X t ω) from rfl, Function.comp_def, ← integral_map hdX_meas.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (lam * x)).aestronglyMeasurable, hlaw,
      show ∫ x, Real.exp (lam * x) ∂gaussianReal 0 (S₁ 0 0).toNNReal =
        mgf id (gaussianReal 0 (S₁ 0 0).toNNReal) lam from rfl, mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]; exact Real.exp_le_exp.mpr (by
      have : ((S₁ 0 0).toNNReal : ℝ) ≤ ((1 * nnDist s t) ^ 2 : ℝ≥0) := hv_le
      nlinarith [sq_nonneg lam])

private lemma measurable_finset_sup' {α Ω : Type*} [MeasurableSpace Ω]
    (s : Finset α) (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · rw [show (fun ω ↦ (insert a t).sup' hs (fun b ↦ f b ω)) =
        fun ω ↦ max (f a ω) (t.sup' ht (fun b ↦ f b ω)) by ext ω; exact Finset.sup'_insert ht _]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_finset_sup' {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · rw [show (fun ω ↦ (insert a t).sup' hs (fun b ↦ f b ω)) =
        fun ω ↦ max (f a ω) (t.sup' ht (fun b ↦ f b ω)) by ext ω; exact Finset.sup'_insert ht _]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma talagrand_gaussian_finset_sup_ge_le
    {K Ω : Type*} [PseudoMetricSpace K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : K → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S_F : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)) = multivariateGaussian 0 S_F)
    (hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2)
    (hX_subg : IsSubgaussianIncrementProcess X 1 P)
    {S : Set K} (hS_tb : TotallyBounded S) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    (h_int : IntegrableOn
      (fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) (Set.Ioc 0 D))
    {F : Finset K} (hF : F.Nonempty) (hFS : (F : Set K) ⊆ S) {v : ℝ} (hv : 0 < v) :
    P.real {ω | 96 * (v + dudleyEntropyIntegral D S) ≤
      (F ×ˢ F).sup' (hF.product hF) (fun p ↦ |X p.1 ω - X p.2 ω|)} ≤
      Real.exp (-v ^ 2 / D ^ 2) := by
  classical
  have ht₀ := hF.choose_spec; set t₀ := hF.choose; have : Nonempty F := ⟨⟨t₀, ht₀⟩⟩
  let F2 := F ×ˢ F; have hF2 : F2.Nonempty := hF.product hF
  have hdud_F : dudleyEntropyIntegral D (F : Set K) ≤ 2 * dudleyEntropyIntegral D S := by
    let g : ℝ → ℝ := fun t ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal t) S).toNat : ℝ))
    have h_half_ii : IntervalIntegrable (fun ε ↦ g (ε / 2)) volume 0 D := by
      have h1 : IntervalIntegrable g volume 0 (D / 2) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
          (h_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      convert h1.comp_mul_right (c := (2 : ℝ)⁻¹) using 1 <;> [ext; norm_num; ring]; ring_nf
    have hpt_le : ∀ ε ∈ Set.Ioc (0 : ℝ) D,
        √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (F : Set K)).toNat : ℝ)) ≤
        g (ε / 2) := fun ε hε ↦ by
      refine Real.sqrt_le_sqrt (Real.log_le_log (lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr
        (coveringNumber_toNat_pos (hS_tb.subset hFS) (Finset.coe_nonempty.mpr ⟨t₀, ht₀⟩) hε.1))) ?_)
      have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (F : Set K) ≤
          Metric.coveringNumber (Real.toNNReal (ε / 2)) S := by
        rw [Real.toNNReal_div' (by norm_num : (0 : ℝ) ≤ 2), Real.toNNReal_ofNat]
        exact Metric.coveringNumber_subset_le hFS
      exact Nat.cast_le.mpr (ENat.toNat_le_toNat hcov_le
        (coveringNumber_ne_top_of_totallyBounded hS_tb
          (Real.toNNReal_pos.mpr (by linarith [hε.1]))))
    refine (setIntegral_mono_on (integrableOn_dudleyEntropyIntegrand_of_finite F.finite_toSet D)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le).mp h_half_ii)
      measurableSet_Ioc hpt_le).trans ?_
    rw [← intervalIntegral.integral_of_le hD.le,
      intervalIntegral.integral_comp_div (f := g) (by norm_num : (2 : ℝ) ≠ 0), zero_div,
      smul_eq_mul, intervalIntegral.integral_of_le (by linarith)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set h_int
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
      (Set.Ioc_subset_Ioc_right (by linarith)).eventuallySubset) zero_le_two
  let Φ_fin : (F → ℝ) → ℝ := fun z ↦
    (Finset.univ : Finset (F × F)).sup' Finset.univ_nonempty fun p ↦ |z p.1 - z p.2|
  let U : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)
  have hU_meas : Measurable U := measurable_toLp_pi fun i ↦ hX_meas i.val
  have hsup_eq (ω : Ω) : F2.sup' hF2 (fun p ↦ |X p.1 ω - X p.2 ω|) = Φ_fin (WithLp.ofLp (U ω)) :=
    le_antisymm (Finset.sup'_le _ _ fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact Finset.le_sup' (f := fun q : F × F ↦ |X q.1.val ω - X q.2.val ω|)
        (Finset.mem_univ (⟨p.1, hp1⟩, ⟨p.2, hp2⟩)))
    (Finset.sup'_le _ _ fun p _ ↦ Finset.le_sup' (f := fun q : K × K ↦ |X q.1 ω - X q.2 ω|)
      (b := (p.1.val, p.2.val)) (Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩))
  have hΦ_cont : Continuous Φ_fin := by dsimp only [Φ_fin]; fun_prop
  have h_abs_int : Integrable (fun ω ↦ F.sup' hF (fun t ↦ |X t ω - X t₀ ω|)) P :=
    integrable_finset_sup' F hF fun t _ ↦ (hX_subg.hasSubgaussianMGF_sub t t₀).integrable.norm
  have hE_le_t₀ : ∫ ω, F.sup' hF (fun t ↦ |X t ω - X t₀ ω|) ∂P ≤
    48 * dudleyEntropyIntegral D S := by
    let M_pos : Ω → ℝ := fun ω ↦ F.sup' hF (fun t ↦ X t ω - X t₀ ω)
    let M_neg : Ω → ℝ := fun ω ↦ F.sup' hF (fun t ↦ (-X) t ω - (-X) t₀ ω)
    have hMp := integrable_finset_sup' F hF fun t _ ↦
    (hX_subg.hasSubgaussianMGF_sub t t₀).integrable
    have hMn := integrable_finset_sup' F hF fun t _ ↦
    (hX_subg.neg.hasSubgaussianMGF_sub t t₀).integrable
    have hd1 := hX_subg.integral_sup'_sub_le_dudleyEntropyIntegral hF ht₀ hD.le
      fun s hs t ht ↦ hdiam s (hFS hs) t (hFS ht)
    have hd2 := hX_subg.neg.integral_sup'_sub_le_dudleyEntropyIntegral hF ht₀ hD.le
      fun s hs t ht ↦ hdiam s (hFS hs) t (hFS ht)
    simp only [NNReal.coe_one, mul_one] at hd1 hd2
    refine (integral_mono h_abs_int (hMp.add hMn) fun ω ↦
      Finset.sup'_le _ _ fun t ht ↦ abs_le.mpr ⟨?_, ?_⟩).trans ?_
    · have h1 : -X t ω - -X t₀ ω ≤ M_neg ω :=
        Finset.le_sup' (f := fun r ↦ (-X) r ω - (-X) t₀ ω) ht
      have h2 : 0 ≤ M_pos ω := (by simp : (0 : ℝ) ≤ X t₀ ω - X t₀ ω).trans
        (Finset.le_sup' (f := fun r ↦ X r ω - X t₀ ω) ht₀)
      change -(M_pos ω + M_neg ω) ≤ X t ω - X t₀ ω; linarith
    · have h1 := Finset.le_sup' (f := fun r ↦ X r ω - X t₀ ω) ht
      have h2 : 0 ≤ M_neg ω := (by simp : (0 : ℝ) ≤ (-X) t₀ ω - (-X) t₀ ω).trans
        (Finset.le_sup' (f := fun r ↦ (-X) r ω - (-X) t₀ ω) ht₀)
      change X t ω - X t₀ ω ≤ M_pos ω + M_neg ω; linarith
    · rw [Pi.add_def, integral_add hMp hMn]; linarith [hdud_F]
  have hE_diam : ∫ ω, Φ_fin (WithLp.ofLp (U ω)) ∂P ≤ 96 * dudleyEntropyIntegral D S := by
    have hpt2 (ω : Ω) : Φ_fin (WithLp.ofLp (U ω)) ≤ 2 * F.sup' hF (fun t ↦ |X t ω - X t₀ ω|) :=
      (hsup_eq ω).symm ▸ Finset.sup'_le _ _ fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have h1 := Finset.le_sup' (f := fun r ↦ |X r ω - X t₀ ω|) hp1
        have h2 := Finset.le_sup' (f := fun r ↦ |X r ω - X t₀ ω|) hp2
        calc |X p.1 ω - X p.2 ω| ≤ |X p.1 ω - X t₀ ω| + |X p.2 ω - X t₀ ω| := by
              rw [abs_sub_comm (X p.2 ω)]; exact abs_sub_le _ _ _
          _ ≤ 2 * F.sup' hF (fun r ↦ |X r ω - X t₀ ω|) := by linarith
    have hint_Φ : Integrable (fun ω ↦ Φ_fin (WithLp.ofLp (U ω))) P :=
      (h_abs_int.const_mul 2).mono' ((hΦ_cont.comp (PiLp.continuous_ofLp 2 _)).measurable.comp
      hU_meas).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg ((hsup_eq ω).symm ▸ (abs_nonneg _).trans
      (Finset.le_sup' (f := fun p : K × K ↦ |X p.1 ω - X p.2 ω|) (b := (t₀, t₀))
      (Finset.mem_product.mpr ⟨ht₀, ht₀⟩)))]; exact hpt2 ω)
    exact ((integral_mono hint_Φ (h_abs_int.const_mul 2) hpt2).trans_eq
      (integral_const_mul _ _)).trans (by linarith)
  obtain ⟨S_F, hSF_map⟩ := hX_gauss F; let T : EuclideanSpace ℝ F →L[ℝ] EuclideanSpace ℝ F :=
    if hSF : S_F.PosSemidef then Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_F) else 0
  have hT_map : (stdGaussian (EuclideanSpace ℝ F)).map T = P.map U := by
    rw [hSF_map]; dsimp only [T]; split_ifs with hSF
    · simp only [multivariateGaussian]; congr 1; ext x i; simp [Matrix.toEuclideanCLM_apply]
    · rw [multivariateGaussian_of_not_posSemidef 0 hSF]; ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : EuclideanSpace ℝ F) ∈ s <;> simp [Set.preimage, h0]
  let g : EuclideanSpace ℝ F → ℝ := fun x ↦ Φ_fin (WithLp.ofLp (T x))
  have hg_lip : LipschitzWith ⟨D, hD.le⟩ g := by
    have h_side (x y : EuclideanSpace ℝ F) : g x - g y ≤ D * dist x y := by
      simp only [g, Φ_fin, sub_le_iff_le_add]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
      let L : StrongDual ℝ (EuclideanSpace ℝ F) :=
        { toFun := fun z ↦ (T z) p.1 - (T z) p.2
          map_add' := fun a b ↦ by simp [map_add]; ring
          map_smul' := fun c a ↦ by simp [map_smul]; ring
          cont := by fun_prop }
      have hL_norm : ‖L‖ ≤ D := by
        have hvar := variance_dual_stdGaussian (E := EuclideanSpace ℝ F) L
        rw [variance_eq_integral L.measurable.aemeasurable, integral_strongDual_stdGaussian] at hvar
        simp_rw [sub_zero] at hvar
        have hint_eq : ∫ z, L z ^ 2 ∂stdGaussian (EuclideanSpace ℝ F) =
            ∫ ω, (X p.1.val ω - X p.2.val ω) ^ 2 ∂P := by
          have hψc : Continuous fun w : EuclideanSpace ℝ F ↦ (w p.1 - w p.2) ^ 2 := by fun_prop
          change ∫ z, ((fun w : EuclideanSpace ℝ F ↦ (w p.1 - w p.2) ^ 2) (T z))
            ∂stdGaussian (EuclideanSpace ℝ F) = _
          rw [← integral_map T.measurable.aemeasurable hψc.aestronglyMeasurable,
            hT_map, integral_map hU_meas.aemeasurable hψc.aestronglyMeasurable]
        have hsq : ‖L‖ ^ 2 ≤ D ^ 2 := by
          rw [← hvar, hint_eq]; exact (hX_dist p.1.val p.2.val).trans
            (pow_le_pow_left₀ dist_nonneg (hdiam p.1.val (hFS p.1.property) p.2.val
                (hFS p.2.property)) 2)
        nlinarith [norm_nonneg L]
      have hstep : |(T x) p.1 - (T x) p.2| - |(T y) p.1 - (T y) p.2| ≤ D * dist x y := by
        have heq : ((T x) p.1 - (T x) p.2) - ((T y) p.1 - (T y) p.2) = L (x - y) := by
          simp [L, map_sub]
        exact (abs_sub_abs_le_abs_sub _ _).trans ((by rw [heq] :
          |((T x) p.1 - (T x) p.2) - ((T y) p.1 - (T y) p.2)| ≤ |L (x - y)|).trans
            ((L.le_opNorm (x - y)).trans (by rw [← dist_eq_norm]; gcongr)))
      linarith [Finset.le_sup' (f := fun q : F × F ↦ |(T y) q.1 - (T y) q.2|) (Finset.mem_univ p)]
    exact LipschitzWith.of_dist_le_mul fun x y ↦ abs_sub_le_iff.mpr
      ⟨h_side x y, by rw [dist_comm]; exact h_side y x⟩
  have hg_mean : ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ F) ≤ 96 * dudleyEntropyIntegral D S := by
    have hψg : AEStronglyMeasurable (fun w : EuclideanSpace ℝ F ↦ Φ_fin (WithLp.ofLp w))
        ((stdGaussian (EuclideanSpace ℝ F)).map T) :=
    (hΦ_cont.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable
    change ∫ z, Φ_fin (WithLp.ofLp (T z)) ∂stdGaussian (EuclideanSpace ℝ F) ≤ _
    rw [← integral_map T.measurable.aemeasurable hψg, hT_map,
    integral_map hU_meas.aemeasurable (hT_map ▸ hψg)]; exact hE_diam
  have hm1 : MeasurableSet {w : EuclideanSpace ℝ F |
    96 * v ≤ Φ_fin (WithLp.ofLp w) - ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ F)} :=
    measurableSet_le measurable_const
    (((hΦ_cont.comp (PiLp.continuous_ofLp 2 _)).measurable).sub measurable_const)
  calc P.real {ω | 96 * (v + dudleyEntropyIntegral D S) ≤
        F2.sup' hF2 (fun p ↦ |X p.1 ω - X p.2 ω|)}
    _ ≤ P.real (U ⁻¹' {w | 96 * v ≤
      Φ_fin (WithLp.ofLp w) - ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ F)}) :=
      measureReal_mono fun ω hω ↦ by
        rw [Set.mem_preimage, Set.mem_ofPred_eq, ← hsup_eq ω]
        rw [Set.mem_ofPred_eq] at hω; linarith
    _ = (stdGaussian (EuclideanSpace ℝ F)).real
      {z | 96 * v ≤ g z - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ F)} := by
      rw [Measure.real, ← Measure.map_apply hU_meas hm1, ← hT_map,
      Measure.map_apply T.measurable hm1]; rfl
    _ ≤ Real.exp (-(96 * v) ^ 2 / (2 * (D : ℝ) ^ 2)) :=
      measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
      (E := EuclideanSpace ℝ F) hg_lip (ε := 96 * v) (by positivity)
    _ ≤ Real.exp (-v ^ 2 / D ^ 2) := Real.exp_le_exp.mpr (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg v, sq_nonneg D])

/-- **Talagrand--Dudley diameter upper tail bound**: for any centered Gaussian process
`(X_t)_{t ∈ K}` whose canonical metric is bounded by `dist` on a totally bounded set `S ⊆ K` of
diameter `≤ D` (`0 < D`) with integrable Dudley entropy integrand, and any countable subset
`D₀ ⊆ S`, the countable diameter `⨆ s : D₀, ⨆ t : D₀, |X s.1 ω - X t.1 ω|` satisfies
`P.real {ω | 96 * (u + dudleyEntropyIntegral D S) ≤ ⨆ s : D₀, ⨆ t : D₀, |X s.1 ω - X t.1 ω|} ≤
  Real.exp (-u ^ 2 / D ^ 2)` for all `0 < u`. -/
theorem talagrand_gaussian_sup_ge_le
    {K Ω : Type*} [PseudoMetricSpace K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : K → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S_F : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)) = multivariateGaussian 0 S_F)
    (hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2)
    {S : Set K} (hS_tb : TotallyBounded S) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    (h_int : IntegrableOn
      (fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) (Set.Ioc 0 D))
    {D₀ : Set K} (hD₀ : D₀.Countable) (hD₀S : D₀ ⊆ S) {u : ℝ} (hu : 0 < u) :
    P.real {ω | 96 * (u + dudleyEntropyIntegral D S) ≤
      ⨆ s : D₀, ⨆ t : D₀, |X s.val ω - X t.val ω|} ≤ Real.exp (-u ^ 2 / D ^ 2) := by
  classical
  have hX_subg := hasSubgaussianIncrementProcess_of_gaussian_dist hX_meas hX_gauss hX_dist
  have hfin_bound : ∀ {F : Finset K} (hF : F.Nonempty) (_ : (F : Set K) ⊆ S) {v : ℝ}, 0 < v →
    P.real {ω | 96 * (v + dudleyEntropyIntegral D S) ≤
    (F ×ˢ F).sup' (hF.product hF) (fun p ↦ |X p.1 ω - X p.2 ω|)} ≤
    Real.exp (-v ^ 2 / D ^ 2) := fun {F} hF hFS v hv ↦
    talagrand_gaussian_finset_sup_ge_le hX_meas hX_gauss hX_dist hX_subg hS_tb hD hdiam h_int
    hF hFS hv; rcases D₀.eq_empty_or_nonempty with rfl | hD₀_ne
  · rw [show {ω | 96 * (u + dudleyEntropyIntegral D S) ≤
        ⨆ s : (∅ : Set K), ⨆ t : (∅ : Set K), |X s.val ω - X t.val ω|} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : (⨆ s : (∅ : Set K), ⨆ t : (∅ : Set K), |X s.val ω - X t.val ω|) = 0 := by simp
      rw [h0]; linarith [dudleyEntropyIntegral_nonneg D S], measureReal_empty]; positivity
  obtain ⟨f, hf_eq⟩ := hD₀.exists_eq_range hD₀_ne
  let F : ℕ → Finset K := fun n ↦ (Finset.range (n + 1)).image f
  have hFn_ne (n : ℕ) : (F n).Nonempty :=
    ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  have hFn_sub (n : ℕ) : (F n : Set K) ⊆ S := fun _ hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hD₀S (hf_eq ▸ Set.mem_range_self i)
  let B : ℝ := 96 * (u + dudleyEntropyIntegral D S); let M₀ : ℕ := ⌈(96 * u)⁻¹⌉₊ + 1
  have hM₀_gt (m : ℕ) : 1 < 96 * u * ((m + M₀ : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (96 * u)⁻¹) (by positivity : (0 : ℝ) ≤ 96 * u)
    rw [mul_inv_cancel₀ (by positivity)] at h1
    have h2 : ((⌈(96 * u)⁻¹⌉₊ : ℝ) + 1) ≤ ((m + M₀ : ℕ) : ℝ) := by dsimp [M₀]; push_cast; linarith
    nlinarith
  let E : ℕ → ℕ → Set Ω := fun m n ↦ {ω | B - 1 / ((m + M₀ : ℕ) : ℝ) ≤
    (F n ×ˢ F n).sup' ((hFn_ne n).product (hFn_ne n)) (fun p ↦ |X p.1 ω - X p.2 ω|)}
  have hE_meas (m n : ℕ) : MeasurableSet (E m n) := measurableSet_le measurable_const
    (measurable_finset_sup' (F n ×ˢ F n) ((hFn_ne n).product (hFn_ne n)) fun p _ ↦
    ((hX_meas p.1).sub (hX_meas p.2)).norm)
  have h_sub_iInter : {ω | B ≤ ⨆ s : D₀, ⨆ t : D₀, |X s.val ω - X t.val ω|} ⊆
    ⋂ m : ℕ, ⋃ n : ℕ, E m n := fun ω hω ↦ Set.mem_iInter.mpr fun m ↦ by
    have hinv_lt : 1 / ((m + M₀ : ℕ) : ℝ) < B := (div_lt_iff₀ (by positivity)).mpr (by
    have := hM₀_gt m; dsimp [B]; have := dudleyEntropyIntegral_nonneg D S; nlinarith)
    have hlt_sup : B - 1 / ((m + M₀ : ℕ) : ℝ) < ⨆ s : D₀, ⨆ t : D₀, |X s.val ω - X t.val ω| :=
    lt_of_lt_of_le (sub_lt_self B (by positivity)) hω
    have hbdd_s : BddAbove (Set.range fun s : D₀ ↦ ⨆ t : D₀, |X s.val ω - X t.val ω|) := by
      by_contra hnot; rw [iSup_of_not_bddAbove hnot] at hlt_sup; linarith
    have : Nonempty D₀ := hD₀_ne.to_subtype
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt_sup
    have hbdd_t : BddAbove (Set.range fun t : D₀ ↦ |X s.val ω - X t.val ω|) := by
      by_contra hnot; dsimp only at hs; rw [iSup_of_not_bddAbove hnot] at hs; linarith
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hs
    obtain ⟨i, hi⟩ := show s.val ∈ Set.range f from hf_eq ▸ s.property
    obtain ⟨j, hj⟩ := show t.val ∈ Set.range f from hf_eq ▸ t.property
    exact Set.mem_iUnion.mpr ⟨max i j, ht.le.trans (Finset.le_sup'
    (f := fun p : K × K ↦ |X p.1 ω - X p.2 ω|) (b := (s.val, t.val)) (Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left i j)), hi⟩,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j)),
    hj⟩⟩))⟩
  have hlim_m : Filter.Tendsto
    (fun m : ℕ ↦ Real.exp (-(u - 1 / (96 * ((m + M₀ : ℕ) : ℝ))) ^ 2 / D ^ 2))
    Filter.atTop (nhds (Real.exp (-u ^ 2 / D ^ 2))) := by
    have hdiv0 : Filter.Tendsto (fun m : ℕ ↦ 1 / (96 * ((m + M₀ : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat M₀)).const_mul_atTop (by norm_num))
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      ((((tendsto_const_nhds (x := u)).sub hdiv0).pow 2).neg.div_const (D ^ 2))
  refine (measureReal_mono h_sub_iInter).trans (le_of_tendsto_of_tendsto'
    ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (MeasureTheory.tendsto_measure_iInter_atTop (μ := P)
    (fun m ↦ (MeasurableSet.iUnion fun n ↦ hE_meas m n).nullMeasurableSet)
    (fun m₁ m₂ hm ↦ Set.iUnion_mono fun n _ hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m₁ + M₀ : ℕ))
        (by exact_mod_cast Nat.add_le_add_right hm M₀ : ((m₁ + M₀ : ℕ) : ℝ) ≤ ((m₂ + M₀ : ℕ) : ℝ))
      linarith) ⟨0, measure_ne_top P _⟩)) hlim_m fun m ↦ ?_)
  refine le_of_tendsto' ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) fun n₁ n₂ hn _ hω ↦ hω.trans
    (Finset.sup'_mono (f := fun p : K × K ↦ |X p.1 _ - X p.2 _|) (Finset.product_subset_product
    ((Finset.image_mono (f := f)) (Finset.range_mono (Nat.add_le_add_right hn 1)))
    ((Finset.image_mono (f := f)) (Finset.range_mono (Nat.add_le_add_right hn 1))))
    ((hFn_ne n₁).product (hFn_ne n₁))))) fun n ↦ ?_
  let v : ℝ := u - 1 / (96 * ((m + M₀ : ℕ) : ℝ)); have hv_pos : 0 < v := by
    dsimp [v]; rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith [hM₀_gt m]
  have hE_eq : E m n = {ω | 96 * (v + dudleyEntropyIntegral D S) ≤
    (F n ×ˢ F n).sup' ((hFn_ne n).product (hFn_ne n)) (fun p ↦ |X p.1 ω - X p.2 ω|)} := by
    have h96 : 96 * (1 / (96 * ((m + M₀ : ℕ) : ℝ))) = 1 / ((m + M₀ : ℕ) : ℝ) := by field_simp
    ext ω; simp only [E, Set.mem_ofPred_eq, B, v]; constructor <;> intro <;> linarith
  dsimp only [Function.comp_def]; rw [hE_eq]; exact hfin_bound (hFn_ne n) (hFn_sub n) hv_pos

/-- **Strict separation witness for Anderson's inequality**: under the standard one-dimensional
Gaussian measure `gaussianReal 0 1`, shifting the symmetric unit interval `[-1, 1]` by `1`
strictly decreases its probability mass. -/
theorem anderson_gaussianReal_strict_shift_witness :
    (gaussianReal 0 1).real {x : ℝ | |x + 1| ≤ 1} <
      (gaussianReal 0 1).real {x : ℝ | |x| ≤ 1} := by
  rw [show {x : ℝ | |x + 1| ≤ 1} = Set.Icc (-2) 0 by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]; constructor <;> intro ⟨a, b⟩ <;>
    exact ⟨by linarith, by linarith⟩,
    show {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 by ext x; simp [abs_le],
    gaussianReal_Icc_real_eq_integral one_ne_zero (by norm_num),
    gaussianReal_Icc_real_eq_integral one_ne_zero (by norm_num)]
  have hint := integrable_gaussianPDFReal 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (a := -2) (b := -1)) (hint.intervalIntegrable (a := -1) (b := 0)),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (a := -1) (b := 0)) (hint.intervalIntegrable (a := 0) (b := 1)),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (a := 0) (b := 1 / 2))
    (hint.intervalIntegrable (a := 1 / 2) (b := 1))]
  suffices hlt : ∫ x in (-2 : ℝ)..(-1), gaussianPDFReal 0 1 x <
    (∫ x in (0 : ℝ)..(1 / 2), gaussianPDFReal 0 1 x) +
    ∫ x in (1 / 2 : ℝ)..1, gaussianPDFReal 0 1 x by linarith
  let c₁ : ℝ := (√(2 * π))⁻¹ * Real.exp (-1 / 2); let c₂ : ℝ := (√(2 * π))⁻¹ * Real.exp (-1 / 8)
  have h_lb {a b r : ℝ} (hab : a ≤ b) (hr : ∀ x ∈ Set.Icc a b, x ^ 2 ≤ r) :
    (b - a) * ((√(2 * π))⁻¹ * Real.exp (-r / 2)) ≤ ∫ x in a..b, gaussianPDFReal 0 1 x := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on (f := fun _ ↦ (√(2 * π))⁻¹ * Real.exp (-r / 2)) hab
      intervalIntegrable_const hint.intervalIntegrable fun x hx ↦ by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hr x hx]))
          (by positivity)
  have hleft : ∫ x in (-2 : ℝ)..(-1), gaussianPDFReal 0 1 x ≤ c₁ :=
    (intervalIntegral.integral_mono_on (g := fun _ ↦ c₁) (by norm_num) hint.intervalIntegrable
      intervalIntegrable_const fun x hx ↦ by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, c₁]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2]))
          (by positivity)).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hr1 : (1 / 2 : ℝ) * c₂ ≤ ∫ x in (0 : ℝ)..(1 / 2), gaussianPDFReal 0 1 x :=
    (by dsimp [c₂]; norm_num : (1 / 2 : ℝ) * c₂ =
    (1 / 2 - 0 : ℝ) * ((√(2 * π))⁻¹ * Real.exp (-(1 / 4) / 2))).le.trans
    (h_lb (by norm_num) fun x hx ↦ by nlinarith [hx.1, hx.2])
  have hr2 : (1 / 2 : ℝ) * c₁ ≤ ∫ x in (1 / 2 : ℝ)..1, gaussianPDFReal 0 1 x :=
    (by dsimp [c₁]; ring : (1 / 2 : ℝ) * c₁ =
    (1 - 1 / 2 : ℝ) * ((√(2 * π))⁻¹ * Real.exp (-1 / 2))).le.trans
    (h_lb (by norm_num) fun x hx ↦ by nlinarith [hx.1, hx.2])
  have hc12 : c₁ < c₂ := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by positivity)
  linarith

/-- **Non-vacuity witness for Šidák's inequality**: on the correlated two-dimensional centered
Gaussian covariance matrix `!![1, 1 / 2; 1 / 2, 1]`, the covariance is positive semidefinite and
the joint unit-cube probability dominates the product of standard normal unit-interval masses. -/
theorem sidak_two_dim_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    S.PosSemidef ∧ ∏ i : Fin 2, (gaussianReal 0 (S i i).toNNReal).real {x : ℝ | |x| ≤ 1} ≤
      (multivariateGaussian 0 S).real {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1} := by
  intro S; let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, √3 / 2]
  have hS : S.PosSemidef := (show S = Aᴴ * A by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); ext i j; fin_cases i <;> fin_cases j <;>
    simp [S, A, Matrix.mul_apply, Fin.sum_univ_two]; nlinarith)
    ▸ Matrix.posSemidef_conjTranspose_mul_self A
  exact ⟨hS, sidak_multivariateGaussian S hS (fun _ ↦ 1) (fun _ ↦ zero_le_one)⟩

end TalagrandSmallBall

end ProbabilityTheory
