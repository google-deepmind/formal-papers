module

public import PaperLib.Probability.GeneratingFunction.Laurent.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Determinacy

/-!
# Multivariate Laurent Probability Generating Functions

This module develops multivariate real and complex Laurent probability generating functions for
integer random vectors $X : \Omega \to \mathbb{Z}^\iota$ on finite index types $\iota$, building
on `PaperLib.Probability.GeneratingFunction.Laurent.Basic`.

## Main declarations

- `ProbabilityTheory.mvLaurentPGF`, `ProbabilityTheory.mvLaurentPGF_def`,
  `ProbabilityTheory.mvLaurentPGF_apply`, `ProbabilityTheory.mvLaurentPGF_congr`,
  `ProbabilityTheory.mvLaurentPGF_map`, `ProbabilityTheory.HasLaw.mvLaurentPGF_eq`:
  multivariate real Laurent PGF $u \mapsto \int_\Omega \prod_{i \in \iota} u_i^{X_i(\omega)} \,
  dP(\omega)$ and its pushforward/evaluation API.
- `ProbabilityTheory.mvLaurentPGF_piecewise_one`,
  `ProbabilityTheory.mvLaurentPGF_singleton_piecewise`:
  subset marginalization and single-coordinate specialization recovering univariate `laurentPGF`.
- `ProbabilityTheory.iIndepFun.mvLaurentPGF_eq_prod_laurentPGF`:
  factorization under mutual coordinate independence and integrable factor powers.
- `ProbabilityTheory.mvLaurentPGF_pow_eq_laurentPGF_sum`,
  `ProbabilityTheory.mvLaurentPGF_exp_eq_mgf`:
  reduction along power curves $i \mapsto w^{c_i}$ ($w \ne 0$) and exponential rays
  $i \mapsto \exp(s t_i)$ to univariate Laurent PGFs and MGFs.
- `ProbabilityTheory.hasDerivAt_update_mvLaurentPGF`,
  `ProbabilityTheory.hasDerivAt_update_mvLaurentPGF_one`:
  dominated-convergence coordinate-slice differentiation at $u_j > 0$ under local integrability.
- `ProbabilityTheory.mvComplexLaurentPGF`,
  `ProbabilityTheory.mvComplexLaurentPGF_exp_mul_I_eq_charFun`,
  `ProbabilityTheory.measure_eq_of_mvComplexLaurentPGF_sphere_eq`,
  `ProbabilityTheory.identDistrib_of_mvComplexLaurentPGF_sphere_eq`:
  multivariate complex Laurent PGF, identification with the characteristic function on
  `EuclideanSpace ℝ ι` over the unit torus, and moment-free unit-torus uniqueness.
- `ProbabilityTheory.measure_eq_of_mvLaurentPGF_eventuallyEq`,
  `ProbabilityTheory.measure_eq_of_mvLaurentPGF_eqOn_box`,
  `ProbabilityTheory.identDistrib_of_mvLaurentPGF_eventuallyEq`,
  `ProbabilityTheory.identDistrib_of_mvLaurentPGF_eqOn_box`:
  real-neighborhood and open-box uniqueness near $1$ via 1D ray reduction to
  `TauCeti.charFun_eq_of_mgf_eq` and `MeasureTheory.Measure.ext_of_charFun`.
- `ProbabilityTheory.mvLaurentPGF_pi_skellamMeasure`:
  positive multivariate product-Skellam witness.

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PrivateHelpers

private lemma measurableEmbedding_toLp_intCast {ι : Type*} [Finite ι] :
    MeasurableEmbedding (fun k : ι → ℤ ↦ WithLp.toLp 2 (fun i : ι ↦ (k i : ℝ))) := by
  refine Measurable.of_discrete.measurableEmbedding fun k₁ k₂ h ↦ ?_
  ext i
  exact Int.cast_injective (congrFun (congrArg WithLp.ofLp h) i)

private lemma zpow_sum₀_univ {ι : Type*} [Fintype ι] {u : ℝ} (hu : u ≠ 0) (f : ι → ℤ) :
    u ^ (∑ i : ι, f i) = ∏ i : ι, u ^ (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hu, ih]

private lemma exp_mul_intCast_mv (t : ℝ) (k : ℤ) : Real.exp (t * (k : ℝ)) = Real.exp t ^ k := by
  rw [Real.exp_mul, Real.rpow_intCast]

private lemma cexp_intCast_mul_I_mv (θ : ℝ) (k : ℤ) :
    Complex.exp (((k : ℝ) * θ : ℂ) * Complex.I) =
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
  rw [← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

private lemma zpow_deriv_bound_Icc {a b c d : ℝ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (hdb : d < b) :
    ∃ C : ℝ, ∀ v ∈ Icc c d, ∀ k : ℤ, |(k : ℝ) * v ^ (k - 1)| ≤ C * (a ^ k + b ^ k) := by
  let δ : ℝ := min (Real.log c - Real.log a) (Real.log b - Real.log d)
  have hc : 0 < c := ha.trans hac
  have hb : 0 < b := (hc.trans_le hcd).trans hdb
  have hδ : 0 < δ := lt_min (sub_pos.mpr (Real.log_lt_log ha hac))
    (sub_pos.mpr (Real.log_lt_log (hc.trans_le hcd) hdb))
  refine ⟨(c * δ)⁻¹, fun v hv k ↦ ?_⟩
  have hvpos : 0 < v := hc.trans_le hv.1
  have hkv : |(k : ℝ) * v ^ (k - 1)| = |(k : ℝ)| * v⁻¹ * v ^ k := by
    rw [abs_mul, abs_of_pos (zpow_pos hvpos _), sub_eq_add_neg, zpow_add₀ hvpos.ne',
      zpow_neg_one]
    ring
  have hle_exp : |(k : ℝ)| ≤ δ⁻¹ * Real.exp (δ * |(k : ℝ)|) := by
    have h1 : δ * |(k : ℝ)| + 1 ≤ Real.exp (δ * |(k : ℝ)|) :=
      Real.add_one_le_exp (δ * |(k : ℝ)|)
    have h2 : δ * |(k : ℝ)| ≤ Real.exp (δ * |(k : ℝ)|) := le_trans (by linarith) h1
    calc |(k : ℝ)| = δ⁻¹ * (δ * |(k : ℝ)|) := by field_simp
      _ ≤ δ⁻¹ * Real.exp (δ * |(k : ℝ)|) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hexp_bound : Real.exp (δ * |(k : ℝ)|) * v ^ k ≤ a ^ k + b ^ k := by
    have hvlog : v ^ k = Real.exp (Real.log v * (k : ℝ)) := by
      rw [exp_mul_intCast_mv (Real.log v) k, Real.exp_log hvpos]
    rw [hvlog, ← Real.exp_add]
    rcases le_total 0 k with hk0 | hk0
    · have hk_real : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg hk0
      rw [abs_of_nonneg hk_real]
      have harg : δ * (k : ℝ) + Real.log v * (k : ℝ) ≤ Real.log b * (k : ℝ) := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hk_real
        have h1 : Real.log v ≤ Real.log d := Real.log_le_log hvpos hv.2
        have h2 : δ ≤ Real.log b - Real.log d := min_le_right _ _
        linarith
      calc Real.exp (δ * (k : ℝ) + Real.log v * (k : ℝ))
          ≤ Real.exp (Real.log b * (k : ℝ)) := Real.exp_le_exp.mpr harg
        _ = b ^ k := by rw [exp_mul_intCast_mv, Real.exp_log hb]
        _ ≤ a ^ k + b ^ k := le_add_of_nonneg_left (zpow_pos ha _).le
    · have hk_real : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      rw [abs_of_nonpos hk_real]
      have harg : δ * -(k : ℝ) + Real.log v * (k : ℝ) ≤ Real.log a * (k : ℝ) := by
        have : δ * -(k : ℝ) + Real.log v * (k : ℝ) = (Real.log v - δ) * (k : ℝ) := by ring
        rw [this]
        refine mul_le_mul_of_nonpos_right ?_ hk_real
        have h1 : Real.log c ≤ Real.log v := Real.log_le_log hc hv.1
        have h2 : δ ≤ Real.log c - Real.log a := min_le_left _ _
        linarith
      calc Real.exp (δ * -(k : ℝ) + Real.log v * (k : ℝ))
          ≤ Real.exp (Real.log a * (k : ℝ)) := Real.exp_le_exp.mpr harg
        _ = a ^ k := by rw [exp_mul_intCast_mv, Real.exp_log ha]
        _ ≤ a ^ k + b ^ k := le_add_of_nonneg_right (zpow_pos hb _).le
  rw [hkv]
  calc |(k : ℝ)| * v⁻¹ * v ^ k
      ≤ (δ⁻¹ * Real.exp (δ * |(k : ℝ)|)) * c⁻¹ * v ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hvpos _).le
        exact mul_le_mul hle_exp (inv_anti₀ hc hv.1) (by positivity) (by positivity)
    _ = (c * δ)⁻¹ * (Real.exp (δ * |(k : ℝ)|) * v ^ k) := by rw [mul_inv]; ring
    _ ≤ (c * δ)⁻¹ * (a ^ k + b ^ k) :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)

end PrivateHelpers

section MultivariateBasic

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- The multivariate real Laurent probability generating function of an integer random vector
$X : \Omega \to \mathbb{Z}^\iota$ on a finite index type $\iota$, defined as
$u \mapsto \int_\Omega \prod_{i \in \iota} u_i^{X_i(\omega)} \, dP(\omega)$. -/
def mvLaurentPGF (X : Ω → ι → ℤ) (P : Measure Ω) (u : ι → ℝ) : ℝ :=
  ∫ ω, ∏ i : ι, u i ^ (X ω i) ∂P

/-- Function-level unfolding formula for `ProbabilityTheory.mvLaurentPGF`. -/
lemma mvLaurentPGF_def (X : Ω → ι → ℤ) (P : Measure Ω) :
    mvLaurentPGF X P = fun u ↦ ∫ ω, ∏ i : ι, u i ^ (X ω i) ∂P := (rfl)

/-- Pointwise integral formula for `ProbabilityTheory.mvLaurentPGF` (left untagged for `simp`). -/
@[grind =]
lemma mvLaurentPGF_apply (X : Ω → ι → ℤ) (P : Measure Ω) (u : ι → ℝ) :
    mvLaurentPGF X P u = ∫ ω, ∏ i : ι, u i ^ (X ω i) ∂P := rfl

/-- Almost-everywhere equal integer random vectors have identical multivariate Laurent PGFs. -/
theorem mvLaurentPGF_congr {X Y : Ω → ι → ℤ} (hXY : X =ᵐ[P] Y) :
    mvLaurentPGF X P = mvLaurentPGF Y P := by
  funext u
  rw [mvLaurentPGF_apply, mvLaurentPGF_apply]
  refine integral_congr_ae ?_
  filter_upwards [hXY] with ω hω
  rw [hω]

/-- The multivariate Laurent PGF of the zero measure vanishes everywhere. -/
@[simp, grind =]
theorem mvLaurentPGF_zero_measure (X : Ω → ι → ℤ) (u : ι → ℝ) :
    mvLaurentPGF X (0 : Measure Ω) u = 0 := by
  simp [mvLaurentPGF_apply]

/-- Evaluating `mvLaurentPGF` at the all-ones vector `1` yields `P.real Set.univ`. -/
@[simp, grind =]
theorem mvLaurentPGF_one (X : Ω → ι → ℤ) (P : Measure Ω) :
    mvLaurentPGF X P 1 = P.real Set.univ := by
  simp [mvLaurentPGF_apply]

/-- The multivariate Laurent PGF of a constant integer vector `k` is
`P.real Set.univ * ∏ i, u i ^ k i`. -/
@[simp]
theorem mvLaurentPGF_const (k : ι → ℤ) (P : Measure Ω) (u : ι → ℝ) :
    mvLaurentPGF (fun _ : Ω ↦ k) P u = P.real Set.univ * ∏ i : ι, u i ^ (k i) := by
  simp [mvLaurentPGF_apply]

/-- The multivariate Laurent PGF under a Dirac point mass evaluates directly to
`∏ i, u i ^ X ω i`. -/
@[simp, grind =]
theorem mvLaurentPGF_dirac [MeasurableSingletonClass Ω] (X : Ω → ι → ℤ) (ω : Ω) (u : ι → ℝ) :
    mvLaurentPGF X (Measure.dirac ω) u = ∏ i : ι, u i ^ (X ω i) := by
  rw [mvLaurentPGF_apply, integral_dirac]

/-- The multivariate Laurent PGF of an a.e.-measurable random vector equals that of the identity on
its pushforward law. -/
theorem mvLaurentPGF_map {X : Ω → ι → ℤ} (hX : AEMeasurable X P) (u : ι → ℝ) :
    mvLaurentPGF id (P.map X) u = mvLaurentPGF X P u := by
  rw [mvLaurentPGF_apply, mvLaurentPGF_apply,
    integral_map hX Measurable.of_discrete.aestronglyMeasurable]
  simp only [id_eq]

/-- Random vectors with a prescribed law `ν` on `ι → ℤ` share the multivariate Laurent PGF of
`ν`. -/
theorem HasLaw.mvLaurentPGF_eq {X : Ω → ι → ℤ} {ν : Measure (ι → ℤ)} (hX : HasLaw X ν P)
    (u : ι → ℝ) :
    mvLaurentPGF X P u = mvLaurentPGF id ν u := by
  rw [← hX.map_eq, mvLaurentPGF_map hX.aemeasurable]

/-- Subset marginalization of `mvLaurentPGF`: setting `u i = 1` outside `S ⊆ ι` yields the
multivariate Laurent PGF of the restricted vector `ω ↦ S.domRestrict (X ω)`. -/
theorem mvLaurentPGF_piecewise_one (X : Ω → ι → ℤ) (P : Measure Ω) (S : Set ι)
    [DecidablePred (· ∈ S)] (u : ι → ℝ) :
    mvLaurentPGF X P (S.piecewise u 1) =
      mvLaurentPGF (fun ω ↦ S.domRestrict (X ω)) P (S.domRestrict u) := by
  rw [mvLaurentPGF_apply, mvLaurentPGF_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hsplit : (∏ i : ι, (S.piecewise u 1 i) ^ (X ω i)) =
      ∏ i ∈ Finset.univ.filter (· ∈ S), u i ^ (X ω i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S), (S.piecewise u 1 i) ^ (X ω i) =
        ∏ i ∈ Finset.univ.filter (· ∈ S), u i ^ (X ω i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Set.piecewise_eq_of_mem _ _ _ (Finset.mem_filter.mp hi).2]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), (S.piecewise u 1 i) ^ (X ω i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Set.piecewise_eq_of_notMem _ _ _ (Finset.mem_filter.mp hi).2, Pi.one_apply, one_zpow]
    rw [h1, h2, mul_one]
  rw [hsplit]
  exact Finset.prod_subtype (Finset.univ.filter (· ∈ S)) (fun _ ↦ Finset.mem_filter.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) (fun i : ι ↦ u i ^ (X ω i))

/-- Single-coordinate marginal specialization of `mvLaurentPGF` recovering the univariate
`laurentPGF` of `ω ↦ X ω i`. -/
theorem mvLaurentPGF_singleton_piecewise (X : Ω → ι → ℤ) (P : Measure Ω) (i : ι)
    [DecidablePred (· ∈ ({i} : Set ι))] (w : ℝ) :
    mvLaurentPGF X P (Set.piecewise {i} (Function.const ι w) 1) =
      laurentPGF (fun ω ↦ X ω i) P w := by
  classical
  rw [mvLaurentPGF_apply, laurentPGF_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    have hj : j ∉ ({i} : Set ι) := by simpa using hji
    simp [Set.piecewise_eq_of_notMem _ _ _ hj]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Factorization of `mvLaurentPGF` when the coordinate projections `i ↦ (ω ↦ X ω i)` are mutually
independent and every coordinate integrand `ω ↦ u i ^ (X ω i)` is integrable. -/
theorem iIndepFun.mvLaurentPGF_eq_prod_laurentPGF {X : Ω → ι → ℤ}
    (h_indep : iIndepFun (fun (i : ι) (ω : Ω) ↦ X ω i) P) {u : ι → ℝ}
    (h_int : ∀ i : ι, Integrable (fun ω ↦ u i ^ (X ω i)) P) :
    mvLaurentPGF X P u = ∏ i : ι, laurentPGF (fun ω ↦ X ω i) P (u i) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ u i ^ (X ω i)
  have hY_indep : iIndepFun Y P := by
    simpa only [Y, Function.comp_def] using
      h_indep.comp (fun i (k : ℤ) ↦ u i ^ k) fun _ ↦ Measurable.of_discrete
  have hY_meas : ∀ i : ι, AEStronglyMeasurable (Y i) P :=
    fun i ↦ (h_int i).aestronglyMeasurable
  rw [mvLaurentPGF_apply]
  simpa only [Y, laurentPGF_apply] using
    iIndepFun.integral_fun_prod_eq_prod_integral hY_indep hY_meas

/-- Evaluating `mvLaurentPGF X P` along the power curve `i ↦ w ^ c i` (`w ≠ 0`) recovers the
univariate Laurent PGF of the integer linear combination `∑ i, c i * X ω i`. -/
theorem mvLaurentPGF_pow_eq_laurentPGF_sum (X : Ω → ι → ℤ) (P : Measure Ω) (c : ι → ℤ)
    {w : ℝ} (hw : w ≠ 0) :
    mvLaurentPGF X P (fun i ↦ w ^ c i) = laurentPGF (fun ω ↦ ∑ i : ι, c i * X ω i) P w := by
  rw [mvLaurentPGF_apply, laurentPGF_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [zpow_sum₀_univ hw]
  exact Finset.prod_congr rfl fun i _ ↦ (zpow_mul w (c i) (X ω i)).symm

/-- Evaluating `mvLaurentPGF X P` at `i ↦ Real.exp (s * t i)` recovers the univariate MGF of
`ω ↦ ∑ i, t i * (X ω i : ℝ)` at `s`. -/
theorem mvLaurentPGF_exp_eq_mgf (X : Ω → ι → ℤ) (P : Measure Ω) (t : ι → ℝ) (s : ℝ) :
    mvLaurentPGF X P (fun i ↦ Real.exp (s * t i)) =
      mgf (fun ω ↦ ∑ i : ι, t i * (X ω i : ℝ)) P s := by
  rw [mvLaurentPGF_apply, mgf]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp_rw [← exp_mul_intCast_mv, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Coordinate-slice derivative of `mvLaurentPGF X P` with respect to `u j` at `u j > 0` when
`v ↦ ∏ i, Function.update u j v i ^ (X ω i)` is integrable for `v` near `u j`. -/
theorem hasDerivAt_update_mvLaurentPGF [DecidableEq ι] {X : Ω → ι → ℤ} (hX : AEMeasurable X P)
    (j : ι) {u : ι → ℝ} (huj : 0 < u j)
    (hint : ∀ᶠ v in 𝓝 (u j), Integrable (fun ω ↦ ∏ i : ι, Function.update u j v i ^ (X ω i)) P) :
    HasDerivAt (fun v : ℝ ↦ mvLaurentPGF X P (Function.update u j v))
      (∫ ω, (X ω j : ℝ) * u j ^ (X ω j - 1) *
        ∏ i ∈ Finset.univ.erase j, u i ^ (X ω i) ∂P) (u j) := by
  have hint_nhds : ∃ a b : ℝ, 0 < a ∧ a < u j ∧ u j < b ∧
      Integrable (fun ω ↦ ∏ i : ι, Function.update u j a i ^ (X ω i)) P ∧
      Integrable (fun ω ↦ ∏ i : ι, Function.update u j b i ^ (X ω i)) P := by
    rw [eventually_nhds_iff] at hint
    obtain ⟨U, hU_int, hU_open, hu_mem⟩ := hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (u j) hu_mem
    let δ : ℝ := min (ε / 2) (u j / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos huj)
    refine ⟨u j - δ, u j + δ, by linarith [min_le_right (ε / 2) (u j / 2)], by linarith,
      by linarith, ?_, ?_⟩
    · refine hU_int _ (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) (u j / 2)]
    · refine hU_int _ (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) (u j / 2)]
  obtain ⟨a, b, ha, hau, hub, ha_int, hb_int⟩ := hint_nhds
  let c : ℝ := (a + u j) / 2
  let d : ℝ := (u j + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcu : c < u j := by dsimp [c]; linarith
  have hud : u j < d := by dsimp [d]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  obtain ⟨C, hCbound⟩ := zpow_deriv_bound_Icc ha hac (hcu.le.trans hud.le) hdb
  let W : Ω → ℝ := fun ω ↦ ∏ i ∈ Finset.univ.erase j, u i ^ (X ω i)
  have hW_meas : AEStronglyMeasurable W P :=
    (Measurable.of_discrete
      (f := fun k : ι → ℤ ↦ ∏ i ∈ Finset.univ.erase j, u i ^ (k i))).comp_aemeasurable
      hX |>.aestronglyMeasurable
  have hprod_split : ∀ (v : ℝ) (ω : Ω),
      (∏ i : ι, Function.update u j v i ^ (X ω i)) = v ^ (X ω j) * W ω := by
    intro v ω
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update u j v i ^ (X ω i))
      (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  let F : ℝ → Ω → ℝ := fun v ω ↦ v ^ (X ω j) * W ω
  let F' : ℝ → Ω → ℝ := fun v ω ↦ (X ω j : ℝ) * v ^ (X ω j - 1) * W ω
  let bound : Ω → ℝ := fun ω ↦
    C * (‖∏ i : ι, Function.update u j a i ^ (X ω i)‖ +
      ‖∏ i : ι, Function.update u j b i ^ (X ω i)‖)
  have hF_meas : ∀ᶠ v in 𝓝 (u j), AEStronglyMeasurable (F v) P := by
    refine Eventually.of_forall fun v ↦ ?_
    exact ((Measurable.of_discrete (f := fun k : ι → ℤ ↦ v ^ (k j))).comp_aemeasurable
      hX).aestronglyMeasurable.mul hW_meas
  have hF_int : Integrable (F (u j)) P := by
    have hmem : Integrable (fun ω ↦ ∏ i : ι, Function.update u j (u j) i ^ (X ω i)) P :=
      hint.self_of_nhds
    exact hmem.congr (Eventually.of_forall fun ω ↦ hprod_split (u j) ω)
  have hF'_meas : AEStronglyMeasurable (F' (u j)) P :=
    ((Measurable.of_discrete
      (f := fun k : ι → ℤ ↦ (k j : ℝ) * u j ^ (k j - 1))).comp_aemeasurable
      hX).aestronglyMeasurable.mul hW_meas
  have h_bound : ∀ᵐ ω ∂P, ∀ v ∈ Ioo c d, ‖F' v ω‖ ≤ bound ω := by
    refine ae_of_all P fun ω v hv ↦ ?_
    dsimp only [F', bound]
    rw [norm_mul, Real.norm_eq_abs, hprod_split a ω, hprod_split b ω, norm_mul, norm_mul,
      Real.norm_eq_abs (a ^ (X ω j)), abs_of_pos (zpow_pos ha _),
      Real.norm_eq_abs (b ^ (X ω j)), abs_of_pos (zpow_pos (ha.trans hau |>.trans hub) _)]
    calc |(X ω j : ℝ) * v ^ (X ω j - 1)| * ‖W ω‖
        ≤ (C * (a ^ (X ω j) + b ^ (X ω j))) * ‖W ω‖ :=
          mul_le_mul_of_nonneg_right (hCbound v ⟨hv.1.le, hv.2.le⟩ (X ω j)) (norm_nonneg _)
      _ = C * (a ^ (X ω j) * ‖W ω‖ + b ^ (X ω j) * ‖W ω‖) := by ring
  have hbound_int : Integrable bound P := (ha_int.norm.add hb_int.norm).const_mul C
  have h_diff : ∀ᵐ ω ∂P, ∀ v ∈ Ioo c d, HasDerivAt (fun x ↦ F x ω) (F' v ω) v := by
    refine ae_of_all P fun ω v hv ↦ ?_
    have hvpos : 0 < v := ((ha.trans hac).trans hv.1)
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ (X ω j)) ((X ω j : ℝ) * v ^ (X ω j - 1)) v := by
      simpa using hasDerivAt_zpow (X ω j) v (.inl hvpos.ne')
    exact hd.mul_const (W ω)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hcu hud)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  refine hres.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [mvLaurentPGF_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ hprod_split v ω)

/-- Single-coordinate derivative of `mvLaurentPGF X P` at `u = 1` along coordinate `j` when
`v ↦ ∏ i, Function.update 1 j v i ^ (X ω i)` is integrable for `v` near `1`. -/
theorem hasDerivAt_update_mvLaurentPGF_one [DecidableEq ι] {X : Ω → ι → ℤ}
    (hX : AEMeasurable X P) (j : ι)
    (hint : ∀ᶠ v in 𝓝 (1 : ℝ),
      Integrable (fun ω ↦ ∏ i : ι, Function.update (1 : ι → ℝ) j v i ^ (X ω i)) P) :
    HasDerivAt (fun v : ℝ ↦ mvLaurentPGF X P (Function.update (1 : ι → ℝ) j v))
      (∫ ω, (X ω j : ℝ) ∂P) 1 := by
  simpa using hasDerivAt_update_mvLaurentPGF hX j one_pos hint

end MultivariateBasic

section MultivariateComplexAndUniqueness

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- The multivariate complex Laurent probability generating function of an integer random vector
$X : \Omega \to \mathbb{Z}^\iota$ on a finite index type $\iota$, defined as
$z \mapsto \int_\Omega \prod_{i \in \iota} z_i^{X_i(\omega)} \, dP(\omega)$. -/
def mvComplexLaurentPGF (X : Ω → ι → ℤ) (P : Measure Ω) (z : ι → ℂ) : ℂ :=
  ∫ ω, ∏ i : ι, z i ^ (X ω i) ∂P

/-- Function-level unfolding formula for `ProbabilityTheory.mvComplexLaurentPGF`. -/
lemma mvComplexLaurentPGF_def (X : Ω → ι → ℤ) (P : Measure Ω) :
    mvComplexLaurentPGF X P = fun z ↦ ∫ ω, ∏ i : ι, z i ^ (X ω i) ∂P := (rfl)

/-- Pointwise integral formula for `ProbabilityTheory.mvComplexLaurentPGF` (left untagged for
`simp`). -/
@[grind =]
lemma mvComplexLaurentPGF_apply (X : Ω → ι → ℤ) (P : Measure Ω) (z : ι → ℂ) :
    mvComplexLaurentPGF X P z = ∫ ω, ∏ i : ι, z i ^ (X ω i) ∂P := rfl

/-- The multivariate complex Laurent PGF of the zero measure vanishes everywhere. -/
@[simp, grind =]
theorem mvComplexLaurentPGF_zero_measure (X : Ω → ι → ℤ) (z : ι → ℂ) :
    mvComplexLaurentPGF X (0 : Measure Ω) z = 0 := by
  simp [mvComplexLaurentPGF_apply]

/-- Evaluating `mvComplexLaurentPGF` at `1` gives the real total mass `P.real Set.univ`. -/
@[simp, grind =]
theorem mvComplexLaurentPGF_one (X : Ω → ι → ℤ) (P : Measure Ω) :
    mvComplexLaurentPGF X P 1 = P.real Set.univ := by
  simp [mvComplexLaurentPGF_apply]

/-- The multivariate complex Laurent PGF of a constant integer vector `k` is
`(P.real Set.univ : ℂ) * ∏ i, z i ^ k i`. -/
@[simp]
theorem mvComplexLaurentPGF_const (k : ι → ℤ) (P : Measure Ω) (z : ι → ℂ) :
    mvComplexLaurentPGF (fun _ : Ω ↦ k) P z = (P.real Set.univ : ℂ) * ∏ i : ι, z i ^ (k i) := by
  simp [mvComplexLaurentPGF_apply]

/-- The multivariate complex Laurent PGF under a Dirac point mass evaluates directly to
`∏ i, z i ^ X ω i`. -/
@[simp, grind =]
theorem mvComplexLaurentPGF_dirac [MeasurableSingletonClass Ω] (X : Ω → ι → ℤ) (ω : Ω)
    (z : ι → ℂ) :
    mvComplexLaurentPGF X (Measure.dirac ω) z = ∏ i : ι, z i ^ (X ω i) := by
  rw [mvComplexLaurentPGF_apply, integral_dirac]

/-- On real parameter vectors `u : ι → ℝ`, `mvComplexLaurentPGF` agrees with the complex cast of
`mvLaurentPGF`. -/
theorem mvComplexLaurentPGF_ofReal (X : Ω → ι → ℤ) (P : Measure Ω) (u : ι → ℝ) :
    mvComplexLaurentPGF X P (fun i ↦ (u i : ℂ)) = (mvLaurentPGF X P u : ℂ) := by
  rw [mvComplexLaurentPGF_apply, mvLaurentPGF_apply]
  simp_rw [← Complex.ofReal_zpow, ← Complex.ofReal_prod]
  exact integral_ofReal

/-- The multivariate complex Laurent PGF of an a.e.-measurable vector equals that of the identity on
its pushforward law. -/
theorem mvComplexLaurentPGF_map {X : Ω → ι → ℤ} (hX : AEMeasurable X P) (z : ι → ℂ) :
    mvComplexLaurentPGF id (P.map X) z = mvComplexLaurentPGF X P z := by
  rw [mvComplexLaurentPGF_apply, mvComplexLaurentPGF_apply,
    integral_map hX Measurable.of_discrete.aestronglyMeasurable]
  simp only [id_eq]

/-- On the unit polycircle `∀ i, ‖z i‖ = 1`, `ω ↦ ∏ i, z i ^ (X ω i)` is integrable under any
finite measure. -/
theorem integrable_prod_zpow_complex_of_norm_eq_one [IsFiniteMeasure P] {X : Ω → ι → ℤ}
    (hX : AEMeasurable X P) {z : ι → ℂ} (hz : ∀ i : ι, ‖z i‖ = 1) :
    Integrable (fun ω ↦ ∏ i : ι, z i ^ (X ω i)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete (f := fun k : ι → ℤ ↦ ∏ i : ι, z i ^ (k i))).comp_aemeasurable
      hX).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_prod]
  simp [norm_zpow, hz]

/-- Evaluating `mvComplexLaurentPGF` on the unit torus `i ↦ Complex.exp (θ i * Complex.I)`
recovers the characteristic function on `EuclideanSpace ℝ ι` of the real-embedded pushforward
law of `X`. -/
theorem mvComplexLaurentPGF_exp_mul_I_eq_charFun {X : Ω → ι → ℤ} (hX : AEMeasurable X P)
    (θ : EuclideanSpace ℝ ι) :
    mvComplexLaurentPGF X P (fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I)) =
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ (X ω i : ℝ)))) θ := by
  let e : (ι → ℤ) → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (fun i ↦ (k i : ℝ))
  have he_meas : Measurable e := Measurable.of_discrete
  rw [mvComplexLaurentPGF_apply, charFun_apply,
    integral_map (φ := fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ (X ω i : ℝ)))
      (f := fun x : EuclideanSpace ℝ ι ↦ Complex.exp ((inner ℝ x θ : ℂ) * Complex.I))
      (he_meas.aemeasurable.comp_aemeasurable hX) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hinner : inner ℝ (WithLp.toLp 2 (fun i : ι ↦ (X ω i : ℝ))) θ =
      ∑ i : ι, (X ω i : ℝ) * θ i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hc := cexp_intCast_mul_I_mv (θ i) (X ω i)
  push_cast at hc ⊢
  exact hc.symm

/-- A finite measure on `ι → ℤ` is uniquely determined by its multivariate complex Laurent PGF on
the unit torus `∀ i, ‖z i‖ = 1` (requiring no moment assumptions). -/
theorem measure_eq_of_mvComplexLaurentPGF_sphere_eq {μ ν : Measure (ι → ℤ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ z : ι → ℂ, (∀ i : ι, ‖z i‖ = 1) →
      mvComplexLaurentPGF id μ z = mvComplexLaurentPGF id ν z) :
    μ = ν := by
  refine measurableEmbedding_toLp_intCast.map_injective ?_
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  have hmap : ∀ ρ : Measure (ι → ℤ),
      charFun (ρ.map (fun k : ι → ℤ ↦ WithLp.toLp 2 (fun i : ι ↦ (k i : ℝ)))) θ =
        mvComplexLaurentPGF id ρ (fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I)) := fun ρ ↦ by
    simpa only [id_eq] using (mvComplexLaurentPGF_exp_mul_I_eq_charFun aemeasurable_id θ).symm
  rw [hmap μ, hmap ν]
  exact h _ fun i ↦ Complex.norm_exp_ofReal_mul_I (θ i)

/-- Two a.e.-measurable integer random vectors on finite measure spaces are identically
distributed if their multivariate complex Laurent PGFs coincide on the unit torus
`∀ i, ‖z i‖ = 1`. -/
theorem identDistrib_of_mvComplexLaurentPGF_sphere_eq {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → ι → ℤ} {Y : Ω' → ι → ℤ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h : ∀ z : ι → ℂ, (∀ i : ι, ‖z i‖ = 1) →
      mvComplexLaurentPGF X P z = mvComplexLaurentPGF Y Q z) :
    IdentDistrib X Y P Q := by
  have := P.isFiniteMeasure_map X
  have := Q.isFiniteMeasure_map Y
  refine ⟨hX, hY, measure_eq_of_mvComplexLaurentPGF_sphere_eq fun z hz ↦ ?_⟩
  rw [mvComplexLaurentPGF_map hX, mvComplexLaurentPGF_map hY]
  exact h z hz

/-- A finite measure on `ι → ℤ` whose real multivariate Laurent PGF is locally integrable near `1`
is uniquely determined among finite measures by the germ of `mvLaurentPGF id ·` at `1`, proved
by 1D ray reduction to `TauCeti.charFun_eq_of_mgf_eq` and `Measure.ext_of_charFun`. -/
theorem measure_eq_of_mvLaurentPGF_eventuallyEq {μ ν : Measure (ι → ℤ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᶠ u in 𝓝 (1 : ι → ℝ), Integrable (fun k : ι → ℤ ↦ ∏ i, u i ^ k i) μ)
    (heq : mvLaurentPGF id μ =ᶠ[𝓝 (1 : ι → ℝ)] mvLaurentPGF id ν) :
    μ = ν := by
  refine measurableEmbedding_toLp_intCast.map_injective ?_
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  let S : (ι → ℤ) → ℝ := fun k ↦ ∑ i : ι, θ i * (k i : ℝ)
  have hS_meas : Measurable S := Measurable.of_discrete
  let φ : ℝ → (ι → ℝ) := fun s i ↦ Real.exp (s * θ i)
  have hφ_cont : Continuous φ :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hφ_zero : φ 0 = 1 := by ext i; simp [φ]
  have hφ_tend : Tendsto φ (𝓝 (0 : ℝ)) (𝓝 (1 : ι → ℝ)) := by
    simpa only [hφ_zero] using hφ_cont.tendsto 0
  have hS_int : (0 : ℝ) ∈ interior (integrableExpSet id (μ.map S)) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hφ_tend.eventually hμ] with s hs
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    rw [integrable_map_measure (by fun_prop) hS_meas.aemeasurable]
    refine hs.congr (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, S]
    simp_rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← exp_mul_intCast_mv]
    congr 1
    ring
  have hmgf : mgf id (μ.map S) =ᶠ[𝓝 (0 : ℝ)] mgf id (ν.map S) := by
    filter_upwards [hφ_tend.eventually heq] with s hs
    rw [mgf_id_map hS_meas.aemeasurable, mgf_id_map hS_meas.aemeasurable,
      ← mvLaurentPGF_exp_eq_mgf, ← mvLaurentPGF_exp_eq_mgf]
    exact hs
  have hchar := congrArg (fun f : ℝ → ℂ ↦ f 1) (TauCeti.charFun_eq_of_mgf_eq hS_int hmgf)
  have hchar_eq : ∀ ρ : Measure (ι → ℤ),
      charFun (ρ.map S) 1 =
        charFun (ρ.map (fun k : ι → ℤ ↦ WithLp.toLp 2 (fun i : ι ↦ (k i : ℝ)))) θ := by
    intro ρ
    rw [charFun_apply_real, charFun_apply,
      integral_map (φ := S)
        (f := fun x : ℝ ↦ Complex.exp ((((1 : ℝ) : ℂ) * (x : ℂ)) * Complex.I))
        hS_meas.aemeasurable (by fun_prop),
      integral_map (φ := fun k : ι → ℤ ↦ WithLp.toLp 2 (fun i : ι ↦ (k i : ℝ)))
        (f := fun x : EuclideanSpace ℝ ι ↦ Complex.exp ((inner ℝ x θ : ℂ) * Complex.I))
        Measurable.of_discrete.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hinner : inner ℝ (WithLp.toLp 2 (fun i : ι ↦ (k i : ℝ))) θ = S k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [S, dotProduct, mul_comm]
    rw [hinner, Complex.ofReal_one, one_mul]
  simpa only [id_eq, hchar_eq μ, hchar_eq ν] using hchar

/-- A finite measure on `ι → ℤ` whose real multivariate Laurent PGF is integrable on an open box
`Set.univ.pi (fun _ ↦ Ioo a b)` (`a < 1 < b`) is uniquely determined among finite measures by
its values on that open box. -/
theorem measure_eq_of_mvLaurentPGF_eqOn_box {μ ν : Measure (ι → ℤ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (ha1 : a < 1) (h1b : 1 < b)
    (hμ : ∀ u : ι → ℝ, (∀ i : ι, u i ∈ Ioo a b) →
      Integrable (fun k : ι → ℤ ↦ ∏ i : ι, u i ^ (k i)) μ)
    (heq : ∀ u : ι → ℝ, (∀ i : ι, u i ∈ Ioo a b) →
      mvLaurentPGF id μ u = mvLaurentPGF id ν u) :
    μ = ν := by
  let U : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Ioo a b
  have hU_mem : U ∈ 𝓝 (1 : ι → ℝ) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
      fun i _ ↦ ⟨ha1, h1b⟩
  refine measure_eq_of_mvLaurentPGF_eventuallyEq ?_ ?_
  · exact Eventually.mono hU_mem fun u hu ↦ hμ u fun i ↦ hu i (Set.mem_univ i)
  · exact eventuallyEq_of_mem hU_mem fun u hu ↦ heq u fun i ↦ hu i (Set.mem_univ i)

/-- Two a.e.-measurable integer random vectors on finite measure spaces are identically
distributed if `ω ↦ ∏ i, u i ^ (X ω i)` is locally integrable near `1` and their multivariate real
Laurent PGFs agree near `1`. -/
theorem identDistrib_of_mvLaurentPGF_eventuallyEq {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → ι → ℤ} {Y : Ω' → ι → ℤ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hX_int : ∀ᶠ u in 𝓝 (1 : ι → ℝ), Integrable (fun ω ↦ ∏ i : ι, u i ^ (X ω i)) P)
    (heq : mvLaurentPGF X P =ᶠ[𝓝 (1 : ι → ℝ)] mvLaurentPGF Y Q) :
    IdentDistrib X Y P Q := by
  have := P.isFiniteMeasure_map X
  have := Q.isFiniteMeasure_map Y
  refine ⟨hX, hY, measure_eq_of_mvLaurentPGF_eventuallyEq ?_ ?_⟩
  · filter_upwards [hX_int] with u hu
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hX).mpr hu
  · filter_upwards [heq] with u hu
    rw [mvLaurentPGF_map hX, mvLaurentPGF_map hY]
    exact hu

/-- Two a.e.-measurable integer random vectors on finite measure spaces are identically
distributed if `ω ↦ ∏ i, u i ^ (X ω i)` is integrable on an open box `Ioo a b` (`a < 1 < b`)
per coordinate and their multivariate real Laurent PGFs agree on that box. -/
theorem identDistrib_of_mvLaurentPGF_eqOn_box {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → ι → ℤ} {Y : Ω' → ι → ℤ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q) {a b : ℝ} (ha1 : a < 1) (h1b : 1 < b)
    (hX_int : ∀ u : ι → ℝ, (∀ i : ι, u i ∈ Ioo a b) →
      Integrable (fun ω ↦ ∏ i : ι, u i ^ (X ω i)) P)
    (heq : ∀ u : ι → ℝ, (∀ i : ι, u i ∈ Ioo a b) →
      mvLaurentPGF X P u = mvLaurentPGF Y Q u) :
    IdentDistrib X Y P Q := by
  let U : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Ioo a b
  have hU_mem : U ∈ 𝓝 (1 : ι → ℝ) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
      fun i _ ↦ ⟨ha1, h1b⟩
  exact identDistrib_of_mvLaurentPGF_eventuallyEq hX hY
    (Eventually.mono hU_mem fun u hu ↦ hX_int u fun i ↦ hu i (Set.mem_univ i))
    (eventuallyEq_of_mem hU_mem fun u hu ↦ heq u fun i ↦ hu i (Set.mem_univ i))

end MultivariateComplexAndUniqueness

section MultivariateWitnesses

/-- Positive multivariate witness: the multivariate Laurent PGF of a finite product of Skellam
measures factors as the product of coordinate Skellam Laurent PGFs whenever every coordinate
parameter is nonzero. -/
theorem mvLaurentPGF_pi_skellamMeasure {ι : Type*} [Fintype ι] (r₁ r₂ : ι → ℝ≥0)
    {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) :
    mvLaurentPGF id (Measure.pi fun i : ι ↦ TauCeti.Probability.skellamMeasure (r₁ i) (r₂ i)) u =
      ∏ i : ι, Real.exp ((r₁ i : ℝ) * (u i - 1) + (r₂ i : ℝ) * ((u i)⁻¹ - 1)) := by
  let μ : (i : ι) → Measure ℤ := fun i ↦ TauCeti.Probability.skellamMeasure (r₁ i) (r₂ i)
  have hindep : iIndepFun (fun (i : ι) (k : ι → ℤ) ↦ k i) (Measure.pi μ) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hint : ∀ i : ι, Integrable (fun k : ι → ℤ ↦ u i ^ (k i)) (Measure.pi μ) := fun i ↦
    integrable_comp_eval (integrable_zpow_skellamMeasure (r₁ i) (r₂ i) (hu i))
  have hprod := hindep.mvLaurentPGF_eq_prod_laurentPGF hint
  rw [show (Measure.pi fun i ↦ TauCeti.Probability.skellamMeasure (r₁ i) (r₂ i)) =
    Measure.pi μ from rfl, show mvLaurentPGF id (Measure.pi μ) u =
    mvLaurentPGF (fun k ↦ k) (Measure.pi μ) u from rfl, hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlaw : HasLaw (fun k : ι → ℤ ↦ k i) (μ i) (Measure.pi μ) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval μ i).map_eq⟩
  rw [hlaw.laurentPGF_eq, laurentPGF_skellamMeasure (r₁ i) (r₂ i) (hu i)]

end MultivariateWitnesses

end ProbabilityTheory
