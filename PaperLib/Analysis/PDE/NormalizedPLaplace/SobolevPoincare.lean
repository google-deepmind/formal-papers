module

public import PaperLib.Analysis.PDE.NormalizedPLaplace.WeakJacobian
public import Mathlib.MeasureTheory.Integral.Average

import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Integral.Average

/-!
# Vector-Valued Sobolev–Poincaré Inequality on Euclidean Balls

Concentric-ball vector-valued Sobolev–Poincaré oscillation inequality at exponent
$\frac{2n}{n + 1}$ for local Sobolev vector fields `PaperLib.MemW1pLoc volume ⟨U, hU⟩ 2 F`:

* `NormalizedPLaplace.sobolevPoincareVecConst`: explicit dimensional Sobolev–Poincaré constant
  $C_{\mathrm{SP}}(n) > 0$.
* `NormalizedPLaplace.setAverage_norm_sub_setAverage_le_sobolevPoincare`: $L^2$ ball-oscillation
  bound controlled by the $\frac{2n}{n+1}$-average of the weak Jacobian Frobenius norm.

## Main declarations

* `NormalizedPLaplace.sobolevPoincareVecConst`
* `NormalizedPLaplace.sobolevPoincareVecConst_def`
* `NormalizedPLaplace.sobolevPoincareVecConst_pos`
* `NormalizedPLaplace.setAverage_norm_sub_setAverage_le_sobolevPoincare`

## References

* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module PaperLib Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ENNReal Gradient Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace NormalizedPLaplace

/-! ### Section 1: Vector Sobolev–Poincaré Oscillation Bound on Balls -/

section VectorSobolevPoincare

private lemma aestronglyMeasurable_rpow_of_nonneg_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ (μ.restrict S)) (hnn : ∀ x ∈ S, 0 ≤ φ x) {p : ℝ} (hp : 0 ≤ p) :
    AEStronglyMeasurable (fun x ↦ φ x ^ p) (μ.restrict S) := by
  have hc : Continuous fun t : ℝ ↦ max t 0 ^ p :=
    (Real.continuous_rpow_const hp).comp (continuous_id.max continuous_const)
  refine (hc.comp_aestronglyMeasurable hφ).congr ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  simp [max_eq_left (hnn x hx)]


private lemma rpow_le_one_add_rpow_of_le {t p q : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hpq : p ≤ q) :
    t ^ p ≤ 1 + t ^ q := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : t ^ p ≤ 1 := Real.rpow_le_one ht ht1 hp.le
    have h2 : 0 ≤ t ^ q := Real.rpow_nonneg ht q
    linarith
  · have h1 : t ^ p ≤ t ^ q := Real.rpow_le_rpow_of_exponent_le ht1.le hpq
    linarith


private lemma integrableOn_rpow_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hSfin : μ S ≠ ∞) {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ (μ.restrict S)) (hnn : ∀ x ∈ S, 0 ≤ φ x)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : IntegrableOn (fun x ↦ φ x ^ q) S μ) :
    IntegrableOn (fun x ↦ φ x ^ p) S μ := by
  refine ((integrableOn_const (C := (1 : ℝ)) hSfin).add hq).mono'
    (aestronglyMeasurable_rpow_of_nonneg_on hS hφ hnn hp.le) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn x hx) p)]
  exact rpow_le_one_add_rpow_of_le (hnn x hx) hp hpq


private lemma setAverage_nonneg_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {φ : α → ℝ} (hnn : ∀ᵐ x ∂μ.restrict S, 0 ≤ φ x) :
    0 ≤ ⨍ x in S, φ x ∂μ := by
  rw [setAverage_eq]
  exact smul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg_of_ae hnn)

private lemma setLAverage_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {φ : α → ℝ} (hInt : IntegrableOn φ S μ)
    (hnn : ∀ x ∈ S, 0 ≤ φ x) :
    ⨍⁻ x in S, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal (⨍ x in S, φ x ∂μ) := by
  rw [setLAverage_eq, ofReal_setAverage hInt (ae_restrict_of_forall_mem hS hnn)]


private lemma integrableOn_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {S : Set α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | insert a s' ha ih =>
    have h1 : IntegrableOn (fun x ↦ f a x + ∑ i ∈ s', f i x) S μ :=
      (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr_fun_ae
      (Eventually.of_forall fun x ↦ (Finset.sum_insert ha (f := fun i ↦ f i x)).symm)

private lemma setIntegral_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {S : Set α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    ∫ x in S, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in S, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    have hs' : IntegrableOn (fun x ↦ ∑ i ∈ s', f i x) S μ :=
      integrableOn_finset_sum s' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : ∫ x in S, (∑ i ∈ insert a s', f i x) ∂μ =
        ∫ x in S, (f a x + ∑ i ∈ s', f i x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ Finset.sum_insert ha)
    rw [hcongr, integral_add (hf a (Finset.mem_insert_self a s')) hs',
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]


private lemma aestronglyMeasurable_weakJacobianMatrix {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F) :
    AEStronglyMeasurable (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x))
      (volume.restrict U) := by
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_memW1pLoc hU hF
  have hD_meas : AEStronglyMeasurable D (volume.restrict U) :=
    hD.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hcont_sum : ∀ s : Finset (Fin n), Continuous
      (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, ∑ j ∈ (Finset.univ : Finset (Fin n)),
          ((T (EuclideanSpace.single j (1 : ℝ))) i) ^ 2) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s' ha ih =>
      have hrow : ∀ t : Finset (Fin n), Continuous
          (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
            ∑ j ∈ t, ((T (EuclideanSpace.single j (1 : ℝ))) a) ^ 2) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert b t' hb iht =>
          have h1 : Continuous
              (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
                T (EuclideanSpace.single b (1 : ℝ))) :=
            continuous_id.clm_apply continuous_const
          have h2 : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v a) := by
            simpa [EuclideanSpace.inner_single_left] using
              (innerSL ℝ (EuclideanSpace.single a (1 : ℝ))).continuous
          simp_rw [Finset.sum_insert hb]
          exact ((continuous_pow 2).comp (h2.comp h1)).add iht
      simp_rw [Finset.sum_insert ha]
      exact (hrow Finset.univ).add ih
  have hcont : Continuous
      (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        √(∑ i : Fin n, ∑ j : Fin n, ((T (EuclideanSpace.single j (1 : ℝ))) i) ^ 2)) :=
    Real.continuous_sqrt.comp (hcont_sum Finset.univ)
  refine (hcont.comp_aestronglyMeasurable hD_meas).congr ?_
  filter_upwards [weakJacobianMatrix_ae_eq hU hD] with x hx
  rw [frobeniusNorm_eq_sqrt_sum, hx]
  rfl

/-- Explicit dimensional constant
$C_{\mathrm{SP}}(n) = n \left(\frac{2^n}{n} (2n - 1)^{1 - 1/(2n)}\right)^2$
for the vector-valued ball Sobolev–Poincaré inequality at exponent $\frac{2n}{n + 1}$. -/
def sobolevPoincareVecConst (n : ℕ) : ℝ :=
  (n : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) * (2 * (n : ℝ) - 1) ^ (1 - 1 / (2 * (n : ℝ)))) ^ 2

/-- Definitional unfolding of `NormalizedPLaplace.sobolevPoincareVecConst`. -/
theorem sobolevPoincareVecConst_def (n : ℕ) :
    sobolevPoincareVecConst n =
      (n : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) * (2 * (n : ℝ) - 1) ^ (1 - 1 / (2 * (n : ℝ)))) ^ 2 := by
  rw [sobolevPoincareVecConst]

/-- For $n \ge 2$, `sobolevPoincareVecConst n` is strictly positive. -/
theorem sobolevPoincareVecConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sobolevPoincareVecConst n := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  rw [sobolevPoincareVecConst_def]
  positivity

/-- Concentric-ball vector Sobolev–Poincaré inequality for $F \in W^{1,2}_{\mathrm{loc}}(U)$
($n \ge 2$): on any ball $B = B(y, \rho)$ with $\rho > 0$ and $\overline{B(y, \rho)} \subseteq U$,
the Bochner mean $c_{\mathrm{avg}} = \dashint_{B(y, \rho)} F$ satisfies
$(c_{\mathrm{avg}})_i = \dashint_{B(y, \rho)} F_i$ and
$\frac{1}{\rho^2} \dashint_{B(y, \rho)} \|F(x) - c_{\mathrm{avg}}\|^2\,dx \le C_{\mathrm{SP}}(n)
  \left(\dashint_{B(y, \rho)} |DF(x)|_F^{\frac{2n}{n+1}}\,dx\right)^{\frac{n+1}{n}}$,
together with the associated ball integrability properties. -/
theorem setAverage_norm_sub_setAverage_le_sobolevPoincare {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : Metric.closedBall y ρ ⊆ U) :
    IntegrableOn F (Metric.ball y ρ) volume ∧
      IntegrableOn (fun x ↦ ‖F x - ⨍ z in Metric.ball y ρ, F z ∂volume‖ ^ 2)
        (Metric.ball y ρ) volume ∧
      IntegrableOn
        (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 * (n : ℝ) / ((n : ℝ) + 1)))
        (Metric.ball y ρ) volume ∧
      IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2)
        (Metric.ball y ρ) volume ∧
      (∀ i : Fin n,
        (⨍ z in Metric.ball y ρ, F z ∂volume) i = ⨍ z in Metric.ball y ρ, F z i ∂volume) ∧
      1 / ρ ^ 2 * ⨍ x in Metric.ball y ρ, ‖F x - ⨍ z in Metric.ball y ρ, F z ∂volume‖ ^ 2 ∂volume ≤
        sobolevPoincareVecConst n *
          (⨍ x in Metric.ball y ρ,
            frobeniusNorm (weakJacobianMatrix U F x) ^
              (2 * (n : ℝ) / ((n : ℝ) + 1)) ∂volume) ^ (((n : ℝ) + 1) / (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  let B := Metric.ball y ρ
  have hB_sub_U : B ⊆ U := Metric.ball_subset_closedBall.trans hB
  let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨B, Metric.isOpen_ball⟩
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    Metric.isBounded_ball.isCompact_closure
  have hVU : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ U :=
    Metric.closure_ball_subset_closedBall.trans hB
  obtain ⟨w_vec, hw_vec⟩ := (memW1pLoc_iff_forall_w1pVec.mp hF) V hVc hVU
  let w : Fin n → W1p volume V 2 := fun i ↦ w_vec i
  have hw : ∀ i : Fin n,
      W1p.value (w i) =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ F x i := fun i ↦ by
    filter_upwards [W1pVec.value_apply_ae w_vec, hw_vec] with x hx1 hx2
    exact (hx1 i).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx2)
  have hB_fin : volume B ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB_fin
  have hFi_memLp2 : ∀ i : Fin n, MemLp (fun x ↦ F x i) 2 (volume.restrict B) := fun i ↦
    (Lp.memLp (W1p.value (w i))).ae_eq (hw i)
  have hFi_int : ∀ i : Fin n, IntegrableOn (fun x ↦ F x i) B volume := fun i ↦
    (hFi_memLp2 i).integrable one_le_two
  have hF_int : IntegrableOn F B volume := by
    have hsum : IntegrableOn (fun x ↦ ∑ i : Fin n, F x i • EuclideanSpace.single i (1 : ℝ))
        B volume :=
      integrableOn_finset_sum Finset.univ fun i _ ↦ (hFi_int i).smul_const _
    refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_ball
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (F x)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hc_coord : ∀ i : Fin n, (⨍ z in B, F z ∂volume) i = ⨍ z in B, F z i ∂volume := fun i ↦ by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    have hL : ∀ v : EuclideanSpace ℝ (Fin n), L v = v i := fun v ↦ by
      simp [L, EuclideanSpace.inner_single_left]
    rw [← hL, setAverage_eq, setAverage_eq, map_smul, ← L.integral_comp_comm hF_int]
    simp_rw [hL]
  let c_avg : EuclideanSpace ℝ (Fin n) := ⨍ z in B, F z ∂volume
  have hnorm_sub_sq : ∀ x, ‖F x - c_avg‖ ^ 2 = ∑ i : Fin n, (F x i - c_avg i) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hFi_sub_int : ∀ i : Fin n, IntegrableOn (fun x ↦ (F x i - c_avg i) ^ 2) B volume :=
    fun i ↦ by
      have h := ((hFi_memLp2 i).sub (memLp_const (c_avg i))).integrable_norm_pow two_ne_zero
      refine h.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, sq_abs]
  have hF_sub_sq_int : IntegrableOn (fun x ↦ ‖F x - c_avg‖ ^ 2) B volume := by
    simp_rw [hnorm_sub_sq]
    exact integrableOn_finset_sum Finset.univ fun i _ ↦ hFi_sub_int i
  have hgrad_row : ∀ i : Fin n, ∀ᵐ x ∂volume.restrict B,
      ∀ j : Fin n, W1p.gradient (w i) x j = weakJacobianMatrix U F x i j := fun i ↦
    gradient_ae_eq_weakJacobianMatrix_of_memW1pLoc hU hF hB_sub_U i (hw i)
  have hfrob_ae : ∀ᵐ x ∂volume.restrict B,
      frobeniusNorm (weakJacobianMatrix U F x) ^ 2 = ∑ i : Fin n, ‖W1p.gradient (w i) x‖ ^ 2 := by
    rw [← eventually_all] at hgrad_row
    filter_upwards [hgrad_row] with x hx
    rw [frobeniusNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hx i j, Real.norm_eq_abs, sq_abs]
  have hfrobSq_int : IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2)
      B volume := by
    have hsum : IntegrableOn (fun x ↦ ∑ i : Fin n, ‖W1p.gradient (w i) x‖ ^ 2) B volume :=
      integrableOn_finset_sum Finset.univ fun i _ ↦
        (Lp.memLp (W1p.gradient (w i))).norm.integrable_sq
    exact hsum.congr_fun_ae (EventuallyEq.symm hfrob_ae)
  let p_exp : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
  have hp_gt1 : 1 < p_exp := by
    dsimp [p_exp]
    rw [one_lt_div (by positivity)]
    linarith
  have hp_le2 : p_exp ≤ 2 := by
    dsimp [p_exp]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hfrob_nn : ∀ x ∈ B, 0 ≤ frobeniusNorm (weakJacobianMatrix U F x) := fun x _ ↦
    frobeniusNorm_nonneg _
  have hfrob_meas : AEStronglyMeasurable (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x))
      (volume.restrict B) :=
    (aestronglyMeasurable_weakJacobianMatrix hU hF).mono_measure
      (Measure.restrict_mono hB_sub_U le_rfl)
  have hfrob_p_int : IntegrableOn
      (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp) B volume := by
    have hfrob2 : IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 : ℝ))
        B volume := by
      refine hfrobSq_int.congr_fun (fun x _ ↦ ?_) measurableSet_ball
      dsimp only
      rw [Real.rpow_two]
    exact integrableOn_rpow_of_le measurableSet_ball hB_fin hfrob_meas hfrob_nn
      (zero_lt_one.trans hp_gt1) hp_le2 hfrob2
  refine ⟨hF_int, hF_sub_sq_int, hfrob_p_int, hfrobSq_int, hc_coord, ?_⟩
  let p_enn : ℝ≥0∞ := ENNReal.ofReal p_exp
  have : Fact (1 ≤ p_enn) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_gt1.le⟩
  have hp_ne_top : p_enn ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_le_two : p_enn ≤ (2 : ℝ≥0∞) := by
    simpa [p_enn] using ENNReal.ofReal_le_ofReal hp_le2
  have hp_toReal : p_enn.toReal = p_exp := ENNReal.toReal_ofReal (by positivity)
  let δ_sp : ℝ := 1 / (2 * (n : ℝ))
  have hδ_eq : p_enn.toReal⁻¹ - ((2 : ℝ≥0) : ℝ)⁻¹ = δ_sp := by
    rw [hp_toReal]
    dsimp [p_exp, δ_sp]
    field_simp
    ring
  have hδ_lt : δ_sp < (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← one_div]
    exact one_div_lt_one_div_of_lt hn_pos (by linarith)
  let K_sp : ℝ := (2 : ℝ) ^ n / (n : ℝ) * (2 * (n : ℝ) - 1) ^ (1 - 1 / (2 * (n : ℝ)))
  have hK_sp_nn : 0 ≤ K_sp := by
    dsimp [K_sp]
    have : 0 < 2 * (n : ℝ) - 1 := by linarith
    positivity
  have hcoord_sp : ∀ i : Fin n,
      ⨍ x in B, (F x i - c_avg i) ^ 2 ∂volume ≤
        (K_sp * ρ) ^ 2 *
          (⨍ x in B, frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp ∂volume) ^
            (((n : ℝ) + 1) / (n : ℝ)) := by
    intro i
    have hsp := W1p.setLAverage_rpow_enorm_value_sub_setAverage_le_of_ball_subset
      (mu := volume) (Omega := V) (p₀ := 2) (p := p_enn) (q := 2) (δ := δ_sp)
      hp_ne_top hp_le_two hρ subset_rfl hp_le_two hδ_eq hδ_lt (w i)
    have havg_wi : ⨍ z in B, W1p.value (w i) z ∂volume = c_avg i := by
      rw [hc_coord i]
      exact average_congr (hw i)
    have hlhs_ae : ∀ᵐ x ∂volume.restrict B,
        ‖W1p.value (w i) x - ⨍ z in B, W1p.value (w i) z ∂volume‖ₑ ^ ((2 : ℝ≥0) : ℝ) =
          ENNReal.ofReal ((F x i - c_avg i) ^ 2) := by
      filter_upwards [hw i] with x hx
      rw [hx, havg_wi, NNReal.coe_ofNat, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
    have hgrad_le_ae : ∀ᵐ x ∂volume.restrict B,
        ‖W1p.gradient (w i) x‖ₑ ^ p_enn.toReal ≤
          ENNReal.ofReal (frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp) := by
      filter_upwards [ae_restrict_mem measurableSet_ball, hfrob_ae] with x hxB hfx
      rw [hp_toReal, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity))
      have hsq_le : ‖W1p.gradient (w i) x‖ ^ 2 ≤ frobeniusNorm (weakJacobianMatrix U F x) ^ 2 := by
        rw [hfx]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W1p.gradient (w k) x‖) (Finset.mem_univ i)
      nlinarith [hfrob_nn x hxB, norm_nonneg (W1p.gradient (w i) x)]
    have hconst_eq : (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) /
        (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) *
        ((1 - δ_sp) / ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)⁻¹ - δ_sp)) ^ (1 - δ_sp) * ρ =
        K_sp * ρ := by
      rw [finrank_euclideanSpace_fin]
      have hrat : (1 - δ_sp) / ((n : ℝ)⁻¹ - δ_sp) = 2 * (n : ℝ) - 1 := by
        dsimp [δ_sp]
        field_simp
        ring
      rw [hrat]
    rw [laverage_congr hlhs_ae, setLAverage_ofReal_eq measurableSet_ball (hFi_sub_int i)
      (fun x _ ↦ sq_nonneg _), NNReal.coe_ofNat, hconst_eq] at hsp
    have hrhs_le : (⨍⁻ x in B, ‖W1p.gradient (w i) x‖ₑ ^ p_enn.toReal ∂volume) ^ p_enn.toReal⁻¹ ≤
        (ENNReal.ofReal (⨍ x in B,
          frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp ∂volume)) ^ p_enn.toReal⁻¹ := by
      rw [← setLAverage_ofReal_eq measurableSet_ball hfrob_p_int
        (fun x hx ↦ Real.rpow_nonneg (hfrob_nn x hx) _)]
      exact ENNReal.rpow_le_rpow (laverage_mono_ae hgrad_le_ae) (by positivity)
    have hsp' := hsp.trans (mul_le_mul_right hrhs_le _)
    have hDF_avg_nn : 0 ≤ ⨍ x in B, frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp ∂volume :=
      setAverage_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx ↦ Real.rpow_nonneg (hfrob_nn x hx) _)
    rw [hp_toReal, ENNReal.ofReal_rpow_of_nonneg (setAverage_nonneg_of_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _)) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hDF_avg_nn (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hK_sp_nn hρ.le)] at hsp'
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsp'
    have hsq := pow_le_pow_left₀
      (Real.rpow_nonneg (setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)) _)
      hreal 2
    have hlhs_sq : ((⨍ x in B, (F x i - c_avg i) ^ 2 ∂volume) ^ (2 : ℝ)⁻¹) ^ 2 =
        ⨍ x in B, (F x i - c_avg i) ^ 2 ∂volume := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (setAverage_nonneg_of_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _))]
      norm_num
    have hrhs_sq : (K_sp * ρ * (⨍ x in B,
        frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp ∂volume) ^ p_exp⁻¹) ^ 2 =
        (K_sp * ρ) ^ 2 * (⨍ x in B, frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp ∂volume) ^
          (((n : ℝ) + 1) / (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ p_exp⁻¹), ← Real.rpow_mul hDF_avg_nn]
      congr 2
      dsimp [p_exp]
      field_simp
    rwa [hlhs_sq, hrhs_sq] at hsq
  have hsum_avg : ⨍ x in B, ‖F x - c_avg‖ ^ 2 ∂volume =
      ∑ i : Fin n, ⨍ x in B, (F x i - c_avg i) ^ 2 ∂volume := by
    simp_rw [hnorm_sub_sq, setAverage_eq]
    rw [setIntegral_finset_sum Finset.univ fun i _ ↦ hFi_sub_int i, Finset.smul_sum]
  have hsum_le : ⨍ x in B, ‖F x - c_avg‖ ^ 2 ∂volume ≤
      (n : ℝ) * (K_sp * ρ) ^ 2 *
        (⨍ x in B, frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp ∂volume) ^
          (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [hsum_avg]
    calc ∑ i : Fin n, ⨍ x in B, (F x i - c_avg i) ^ 2 ∂volume
        ≤ ∑ _i : Fin n, (K_sp * ρ) ^ 2 *
            (⨍ x in B, frobeniusNorm (weakJacobianMatrix U F x) ^ p_exp ∂volume) ^
              (((n : ℝ) + 1) / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_sp i
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (sq_nonneg ρ))
  have hcoef : 1 / ρ ^ 2 * ((n : ℝ) * (K_sp * ρ) ^ 2) = sobolevPoincareVecConst n := by
    rw [sobolevPoincareVecConst_def]
    dsimp only [K_sp]
    field_simp [hρ.ne']
  refine hmul.trans_eq ?_
  rw [← mul_assoc, hcoef]

end VectorSobolevPoincare

end NormalizedPLaplace
