module

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimEuler.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Adaptedness, $L^p$ Integrability, and Uniform Moment Bounds for Euler–Maruyama Schemes

Filtration adaptedness, $L^p$ integrability ($2 \le p$), and mesh-independent uniform $L^p$
moment bounds for the multidimensional discrete and continuous-time Euler–Maruyama schemes
introduced in `PaperLib.Probability.StochasticDifferentialEquation.MultidimEuler.Basic`,
under linear growth of the drift and diffusion coefficients.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.stronglyMeasurable_matrixEulerGrid`: filtration adaptedness of the
  discrete multidimensional Euler–Maruyama iterates `matrixEulerGrid`.
- `ProbabilityTheory.memLp_matrixEulerGrid`, `ProbabilityTheory.memLp_matrixEulerCont`:
  $L^p$ integrability ($2 \le p$) of the discrete and continuous-time Euler–Maruyama schemes.
- `ProbabilityTheory.multidimEulerMomentRate`, `ProbabilityTheory.multidimEulerMomentRate_def`,
  `ProbabilityTheory.multidimEulerMomentRate_nonneg`: explicit exponential growth rate in the
  uniform $L^p$ moment bound.
- `ProbabilityTheory.integral_rpow_norm_matrixEulerCont_le`: mesh-independent uniform $L^p$
  moment bound on `[0, T]` via the monotone bounded integral Grönwall inequality and the vector
  $L^p$ Burkholder–Davis–Gundy inequality.

## References

* Paweł Przybyłowicz, Michał Sobieraj, *On the randomized Euler scheme for SDEs with
  integral-form drift*, arXiv:2405.20481 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Set Matrix TauCeti TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Topology Matrix.Norms.Frobenius

section AdaptedAndMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma norm_euclidean_sq_eq' {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, |v.ofLp i| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]

private lemma rpow_sum_le_card_rpow_mul_sum_rpow' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ s, f i) ^ q ≤ (max (s.card : ℝ) 1) ^ (q - 1) * ∑ i ∈ s, (f i) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hq0.ne']
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
    rw [max_eq_left hcard_ge1]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_rpow hq
    have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
    have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hjensen := hconv.map_sum_le hw_nn hw_sum (fun i hi ↦ hf i hi)
    simp only [smul_eq_mul, ← mul_sum] at hjensen
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hf
    have hmul : (s.card : ℝ) ^ q * (((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i) ^ q) ≤
        (s.card : ℝ) ^ q * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (f i) ^ q) :=
      mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hcard_pos.le q)
    rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) hsum_nn, ← mul_assoc,
      ← Real.mul_rpow hcard_pos.le (inv_nonneg.mpr hcard_pos.le),
      mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow, one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_neg_one (s.card : ℝ), ← Real.rpow_add hcard_pos, sub_eq_add_neg]

private lemma memLp_toLp_of_coord' {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {q : ℝ≥0∞} {f : Fin d → α → ℝ} (hf : ∀ i : Fin d, MemLp (f i) q μ) :
    MemLp (fun a ↦ WithLp.toLp 2 fun i : Fin d ↦ f i a) q μ := by
  have haesm : AEStronglyMeasurable (fun a ↦ WithLp.toLp 2 fun i : Fin d ↦ f i a) μ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun i ↦ (hf i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
  have hsum : MemLp (fun a ↦ ∑ i : Fin d, ‖f i a‖) q μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hf i).norm
  refine hsum.mono' haesm (.of_forall fun a ↦ ?_)
  have hle : ‖WithLp.toLp 2 fun i : Fin d ↦ f i a‖ ^ 2 ≤ (∑ i : Fin d, ‖f i a‖) ^ 2 := by
    rw [norm_euclidean_sq_eq']
    have hnn (i : Fin d) : 0 ≤ ‖f i a‖ := norm_nonneg _
    calc ∑ i : Fin d, |f i a| ^ 2
        = ∑ i : Fin d, ‖f i a‖ ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i : Fin d, ‖f i a‖) ^ 2 := by
          rw [sq, sum_mul]
          refine sum_le_sum fun i _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (single_le_sum (fun j _ ↦ hnn j) (mem_univ i)) (hnn i)
  nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin d ↦ f i a),
    sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (f i a)]

private lemma memLp_entry_of_memLp_matrix' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d m : ℕ} {q : ℝ≥0∞} {Φ : α → Matrix (Fin d) (Fin m) ℝ}
    (hΦ : MemLp Φ q μ) (i : Fin d) (j : Fin m) :
    MemLp (fun a ↦ Φ a i j) q μ := by
  have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  refine hΦ.norm.mono' (hcont.comp_aestronglyMeasurable hΦ.aestronglyMeasurable)
    (.of_forall fun a ↦ Matrix.norm_apply_le_frobenius_norm (Φ a) i j)

private lemma stronglyMeasurable_comp_matrix {α : Type*} {mα : MeasurableSpace α} {d m : ℕ}
    {E : Type*} [MeasurableSpace E] {b : E → Matrix (Fin d) (Fin m) ℝ} {X : α → E}
    (hb : Measurable b) (hX : Measurable[mα] X) :
    StronglyMeasurable[mα] (fun ω ↦ b (X ω)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin m) ℝ) :=
    PseudoEMetricSpace.pseudoMetrizableSpace
  have : SecondCountableTopology (Matrix (Fin d) (Fin m) ℝ) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  exact (hb.comp hX).stronglyMeasurable

/-- Filtration adaptedness of the discrete multidimensional Euler–Maruyama iterates:
`matrixEulerGrid a b τ W X₀ k` is `ℱ (τ k)`-strongly measurable for every `k ≤ N`. -/
theorem stronglyMeasurable_matrixEulerGrid {d m N k : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {τ : ℕ → ℝ≥0} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b) (hτ : MonotoneOn τ (Set.Iic N))
    (hW : ∀ j : Fin m, Adapted ℱ (W j))
    (hX₀ : StronglyMeasurable[ℱ (τ 0)] X₀) (hk : k ≤ N) :
    StronglyMeasurable[ℱ (τ k)] (matrixEulerGrid a b τ W X₀ k) := by
  induction k with
  | zero =>
    rw [matrixEulerGrid_zero]
    exact hX₀
  | succ r ih =>
    have hrN : r < N := Nat.lt_of_succ_le hk
    have hstep : τ r ≤ τ (r + 1) := hτ hrN.le hk (Nat.le_succ r)
    have hXr : StronglyMeasurable[ℱ (τ (r + 1))] (matrixEulerGrid a b τ W X₀ r) :=
      (ih hrN.le).mono (ℱ.mono hstep)
    have haX : StronglyMeasurable[ℱ (τ (r + 1))] (fun ω ↦ a (matrixEulerGrid a b τ W X₀ r ω)) :=
      (ha.comp hXr.measurable).stronglyMeasurable
    have hbX : StronglyMeasurable[ℱ (τ (r + 1))] (fun ω ↦ b (matrixEulerGrid a b τ W X₀ r ω)) :=
      stronglyMeasurable_comp_matrix hb hXr.measurable
    have hdw_coord (j : Fin m) :
        StronglyMeasurable[ℱ (τ (r + 1))] (fun ω ↦ W j (τ (r + 1)) ω - W j (τ r) ω) :=
      ((hW j (τ (r + 1))).sub ((hW j (τ r)).mono (ℱ.mono hstep) le_rfl)).stronglyMeasurable
    have hdiff_coord (i : Fin d) :
        StronglyMeasurable[ℱ (τ (r + 1))]
          (fun ω ↦ ∑ j : Fin m,
            b (matrixEulerGrid a b τ W X₀ r ω) i j * (W j (τ (r + 1)) ω - W j (τ r) ω)) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hbij : StronglyMeasurable[ℱ (τ (r + 1))]
          (fun ω ↦ b (matrixEulerGrid a b τ W X₀ r ω) i j) :=
        hcont.comp_stronglyMeasurable hbX
      exact hbij.mul (hdw_coord j)
    have hdiff : StronglyMeasurable[ℱ (τ (r + 1))]
        (fun ω ↦ WithLp.toLp 2 (b (matrixEulerGrid a b τ W X₀ r ω) *ᵥ
          (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp)) := by
      have hmeas_vec : Measurable[ℱ (τ (r + 1))]
          (fun ω (i : Fin d) ↦ ∑ j : Fin m,
            b (matrixEulerGrid a b τ W X₀ r ω) i j * (W j (τ (r + 1)) ω - W j (τ r) ω)) :=
        (@measurable_pi_iff _ _ _ (ℱ (τ (r + 1))) _ _).mpr fun i ↦ (hdiff_coord i).measurable
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable
        hmeas_vec.stronglyMeasurable
    have hsucc : matrixEulerGrid a b τ W X₀ (r + 1) = fun ω ↦
        matrixEulerGrid a b τ W X₀ r ω +
          ((τ (r + 1) : ℝ) - (τ r : ℝ)) • a (matrixEulerGrid a b τ W X₀ r ω) +
          WithLp.toLp 2 (b (matrixEulerGrid a b τ W X₀ r ω) *ᵥ
            (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp) := by
      funext ω
      simp [matrixEulerGrid_succ, matrixEulerStep_apply]
    rw [hsucc]
    exact (hXr.add (haX.const_smul ((τ (r + 1) : ℝ) - (τ r : ℝ)))).add hdiff

private lemma memLp_sub_preBrownian {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t) (p : ℝ) :
    MemLp (fun ω ↦ W t ω - W s ω) (ENNReal.ofReal p) P := by
  have hlaw := hW.hasLaw_sub_of_le hst
  have hmem_gauss : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (gaussianReal 0 (t - s)) :=
    memLp_id_gaussianReal p.toNNReal
  rw [← hlaw.map_eq] at hmem_gauss
  exact (memLp_map_measure_iff hmem_gauss.aestronglyMeasurable hlaw.aemeasurable).mp hmem_gauss

private lemma memLp_mul_of_indepFun_past {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {U : Ω → ℝ} (hU_meas : StronglyMeasurable[ℱ s] U)
    {p : ℝ} (hp : 0 < p) (hU_lp : MemLp U (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ U ω * (W t ω - W s ω)) (ENNReal.ofReal p) P := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hV_lp : MemLp (fun ω ↦ W t ω - W s ω) (ENNReal.ofReal p) P :=
    memLp_sub_preBrownian hW hst p
  have hindep : IndepFun U (fun ω ↦ W t ω - W s ω) P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (hW.indep_sub hst).symm hU_meas.measurable.comap_le)
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hUp : Integrable (fun ω ↦ |U ω| ^ p) P :=
    (hU_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs])
  have hVp : Integrable (fun ω ↦ |W t ω - W s ω| ^ p) P :=
    (hV_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs])
  have hindep_pow : IndepFun (fun ω ↦ |U ω| ^ p) (fun ω ↦ |W t ω - W s ω| ^ p) P := by
    have hm : Measurable (fun x : ℝ ↦ |x| ^ p) := continuous_abs.measurable.pow_const p
    exact hindep.comp hm hm
  have hprod_int : Integrable (fun ω ↦ |U ω * (W t ω - W s ω)| ^ p) P := by
    have heq : (fun ω ↦ |U ω * (W t ω - W s ω)| ^ p) =
        fun ω ↦ |U ω| ^ p * |W t ω - W s ω| ^ p := by
      ext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [heq]
    exact hindep_pow.integrable_mul hUp hVp
  have hprod_aem : AEStronglyMeasurable (fun ω ↦ U ω * (W t ω - W s ω)) P :=
    hU_lp.aestronglyMeasurable.mul hV_lp.aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
    hprod_aem, ENNReal.toReal_ofReal hp.le]
  have hcongr : (fun ω ↦ ‖U ω * (W t ω - W s ω)‖ₑ ^ p) =
      fun ω ↦ ENNReal.ofReal (|U ω * (W t ω - W s ω)| ^ p) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hcongr]
  exact (hasFiniteIntegral_iff_ofReal
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hprod_int.2

private lemma memLp_comp_linear_growth {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [IsFiniteMeasure P]
    {f : E → F} {X : Ω → E} {C : ℝ} {q : ℝ≥0∞}
    (hfX_aem : AEStronglyMeasurable (fun ω ↦ f (X ω)) P)
    (hf_growth : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖))
    (hX_lp : MemLp X q P) :
    MemLp (fun ω ↦ f (X ω)) q P := by
  have hbound : MemLp (fun ω ↦ |C| * (1 + ‖X ω‖)) q P :=
    ((memLp_const (1 : ℝ)).add hX_lp.norm).const_mul |C|
  refine hbound.mono' hfX_aem (.of_forall fun ω ↦ ?_)
  exact (hf_growth (X ω)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- `L^p` integrability (`2 ≤ p`) of every discrete multidimensional Euler–Maruyama iterate
`matrixEulerGrid a b τ W X₀ k` (`k ≤ N`) under linear growth of `a` and `b`. -/
theorem memLp_matrixEulerGrid {d m N k : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {τ : ℕ → ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {C_a C_b p : ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖))
    (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hτ : MonotoneOn τ (Set.Iic N))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hX₀_meas : StronglyMeasurable[ℱ (τ 0)] X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) (hk : k ≤ N) :
    MemLp (matrixEulerGrid a b τ W X₀ k) (ENNReal.ofReal p) P := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  induction k with
  | zero =>
    rw [matrixEulerGrid_zero]
    exact hX₀_lp
  | succ r ih =>
    have hrN : r < N := Nat.lt_of_succ_le hk
    have hstep : τ r ≤ τ (r + 1) := hτ hrN.le hk (Nat.le_succ r)
    have hXr_lp : MemLp (matrixEulerGrid a b τ W X₀ r) (ENNReal.ofReal p) P := ih hrN.le
    have hXr_sm : StronglyMeasurable[ℱ (τ r)] (matrixEulerGrid a b τ W X₀ r) :=
      stronglyMeasurable_matrixEulerGrid ha_meas hb_meas hτ hW_ad hX₀_meas hrN.le
    have hXr_meas : Measurable (matrixEulerGrid a b τ W X₀ r) :=
      hXr_sm.measurable.mono (ℱ.le (τ r)) le_rfl
    have haX_lp : MemLp (fun ω ↦ a (matrixEulerGrid a b τ W X₀ r ω)) (ENNReal.ofReal p) P :=
      memLp_comp_linear_growth (f := a)
        (ha_meas.comp hXr_meas).aestronglyMeasurable ha_growth hXr_lp
    have hbX_lp : MemLp (fun ω ↦ b (matrixEulerGrid a b τ W X₀ r ω)) (ENNReal.ofReal p) P :=
      memLp_comp_linear_growth (f := b)
        (stronglyMeasurable_comp_matrix hb_meas hXr_meas).aestronglyMeasurable hb_growth hXr_lp
    have hbX_sm : StronglyMeasurable[ℱ (τ r)] (fun ω ↦ b (matrixEulerGrid a b τ W X₀ r ω)) :=
      stronglyMeasurable_comp_matrix hb_meas hXr_sm.measurable
    have hdiff_lp : MemLp (fun ω ↦ WithLp.toLp 2 (b (matrixEulerGrid a b τ W X₀ r ω) *ᵥ
        (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp)) (ENNReal.ofReal p) P := by
      refine memLp_toLp_of_coord' fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
      have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hbij_sm : StronglyMeasurable[ℱ (τ r)]
          (fun ω ↦ b (matrixEulerGrid a b τ W X₀ r ω) i j) :=
        hcont.comp_stronglyMeasurable hbX_sm
      have hbij_lp : MemLp (fun ω ↦ b (matrixEulerGrid a b τ W X₀ r ω) i j)
          (ENNReal.ofReal p) P :=
        memLp_entry_of_memLp_matrix' hbX_lp i j
      exact memLp_mul_of_indepFun_past (hW.coord_isFilteredPreBrownianReal j) hstep
        hbij_sm hp0 hbij_lp
    have hsucc : matrixEulerGrid a b τ W X₀ (r + 1) = fun ω ↦
        matrixEulerGrid a b τ W X₀ r ω +
          ((τ (r + 1) : ℝ) - (τ r : ℝ)) • a (matrixEulerGrid a b τ W X₀ r ω) +
          WithLp.toLp 2 (b (matrixEulerGrid a b τ W X₀ r ω) *ᵥ
            (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp) := by
      funext ω
      simp [matrixEulerGrid_succ, matrixEulerStep_apply]
    rw [hsucc]
    exact (hXr_lp.add (haX_lp.const_smul ((τ (r + 1) : ℝ) - (τ r : ℝ)))).add hdiff_lp

/-- `L^p` integrability (`2 ≤ p`) of the continuous-time multidimensional Euler–Maruyama
interpolation `matrixEulerCont a b τ n W X₀ t` under linear growth of `a` and `b`. -/
theorem memLp_matrixEulerCont {d m n : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {τ : ℕ → ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {C_a C_b p : ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖))
    (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hτ : MonotoneOn τ (Set.Iic n))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX₀_meas : StronglyMeasurable[ℱ (τ 0)] X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) (t : ℝ≥0) :
    MemLp (matrixEulerCont a b τ n W X₀ t) (ENNReal.ofReal p) P := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  have hgrid_sm (k : ℕ) (hk : k < n) :
      StronglyMeasurable[ℱ (τ k)] (matrixEulerGrid a b τ W X₀ k) :=
    stronglyMeasurable_matrixEulerGrid ha_meas hb_meas hτ hW_ad hX₀_meas hk.le
  have hgrid_lp (k : ℕ) (hk : k < n) :
      MemLp (matrixEulerGrid a b τ W X₀ k) (ENNReal.ofReal p) P :=
    memLp_matrixEulerGrid ha_meas hb_meas ha_growth hb_growth hτ hW hX₀_meas hp hX₀_lp hk.le
  have hdrift_lp : MemLp (fun ω ↦ ∑ k ∈ range n,
      ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
        a (matrixEulerGrid a b τ W X₀ k ω)) (ENNReal.ofReal p) P := by
    refine memLp_finsetSum (range n) fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have haX : MemLp (fun ω ↦ a (matrixEulerGrid a b τ W X₀ k ω)) (ENNReal.ofReal p) P :=
      memLp_comp_linear_growth (f := a)
        (ha_meas.comp ((hgrid_sm k hk').measurable.mono (ℱ.le (τ k)) le_rfl)).aestronglyMeasurable
        ha_growth (hgrid_lp k hk')
    exact haX.const_smul ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ))
  have hdiff_lp : MemLp (vecSimpleGains τ n (fun k ω' ↦ b (matrixEulerGrid a b τ W X₀ k ω')) W t)
      (ENNReal.ofReal p) P := by
    refine memLp_vecSimpleGains hW hW_cont hτ ?_ hp ?_ t
    · intro k hk
      exact stronglyMeasurable_comp_matrix hb_meas (hgrid_sm k hk).measurable
    · intro k hk
      exact memLp_comp_linear_growth (f := b)
        (stronglyMeasurable_comp_matrix hb_meas
          ((hgrid_sm k hk).measurable.mono (ℱ.le (τ k)) le_rfl)).aestronglyMeasurable
        hb_growth (hgrid_lp k hk)
  have hcont : matrixEulerCont a b τ n W X₀ t = fun ω ↦
      X₀ ω + (∑ k ∈ range n,
        ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
          a (matrixEulerGrid a b τ W X₀ k ω)) +
        vecSimpleGains τ n (fun k ω' ↦ b (matrixEulerGrid a b τ W X₀ k ω')) W t ω := by
    funext ω
    exact matrixEulerCont_apply a b τ n W X₀ t ω
  rw [hcont]
  exact (hX₀_lp.add hdrift_lp).add hdiff_lp

/-- Explicit exponential growth rate appearing in the uniform `L^p` moment bound for
multidimensional Euler–Maruyama interpolations on `[0, T]`. -/
def multidimEulerMomentRate (d m : ℕ) (p T C_a C_b : ℝ) : ℝ :=
  6 ^ (p - 1) * (T ^ (p - 1) * C_a ^ p + multidimBdgConst d m p * T ^ (p / 2 - 1) * C_b ^ p)

/-- Definitional formula for `multidimEulerMomentRate`. -/
theorem multidimEulerMomentRate_def (d m : ℕ) (p T C_a C_b : ℝ) :
    multidimEulerMomentRate d m p T C_a C_b =
      6 ^ (p - 1) *
        (T ^ (p - 1) * C_a ^ p + multidimBdgConst d m p * T ^ (p / 2 - 1) * C_b ^ p) := by rfl

/-- Nonnegativity of `multidimEulerMomentRate` for `1 < p` and `0 ≤ T, C_a, C_b`. -/
theorem multidimEulerMomentRate_nonneg (d m : ℕ) {p T C_a C_b : ℝ}
    (hp : 1 < p) (hT : 0 ≤ T) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b) :
    0 ≤ multidimEulerMomentRate d m p T C_a C_b := by
  rw [multidimEulerMomentRate_def]
  have hbdg := (multidimBdgConst_pos d m hp).le
  positivity

private lemma rpow_add_three_le {x y z p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 1 ≤ p) :
    (x + y + z) ^ p ≤ 3 ^ (p - 1) * (x ^ p + y ^ p + z ^ p) := by
  have h := rpow_sum_le_card_rpow_mul_sum_rpow' (Finset.univ : Finset (Fin 3))
    (f := ![x, y, z]) (fun i _ ↦ by fin_cases i <;> assumption) hp
  simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  have hmax : max (3 : ℝ) 1 = 3 := max_eq_left (by norm_num)
  rw [hmax] at h
  linarith

private lemma rpow_one_add_le {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    (1 + x) ^ p ≤ 2 ^ (p - 1) * (1 + x ^ p) := by
  have h := rpow_sum_le_card_rpow_mul_sum_rpow' (Finset.univ : Finset (Fin 2))
    (f := ![1, x]) (fun i _ ↦ by fin_cases i <;> [exact zero_le_one; exact hx]) hp
  simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow] at h
  have hmax : max (2 : ℝ) 1 = 2 := max_eq_left (by norm_num)
  rw [hmax] at h
  exact h

private lemma weighted_sum_rpow_le {n : ℕ} {w v : ℕ → ℝ} {T p : ℝ}
    (hw : ∀ k < n, 0 ≤ w k) (hv : ∀ k < n, 0 ≤ v k)
    (hw_sum : ∑ k ∈ range n, w k ≤ T) (hp : 1 ≤ p) :
    (∑ k ∈ range n, w k * v k) ^ p ≤ T ^ (p - 1) * ∑ k ∈ range n, w k * (v k) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set W := ∑ k ∈ range n, w k
  have hW_nn : 0 ≤ W := sum_nonneg fun k hk ↦ hw k (Finset.mem_range.mp hk)
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have hwk0 : ∀ k ∈ range n, w k = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k hk ↦ hw k (Finset.mem_range.mp hk)).mp hW0.symm
    have hlhs : ∑ k ∈ range n, w k * v k = 0 :=
      sum_eq_zero fun k hk ↦ by rw [hwk0 k hk, zero_mul]
    have hrhs : ∑ k ∈ range n, w k * (v k) ^ p = 0 :=
      sum_eq_zero fun k hk ↦ by rw [hwk0 k hk, zero_mul]
    rw [hlhs, hrhs, Real.zero_rpow hp0.ne', mul_zero]
  · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
    have hwt_nn : ∀ k ∈ range n, 0 ≤ w k / W :=
      fun k hk ↦ div_nonneg (hw k (Finset.mem_range.mp hk)) hW_pos.le
    have hwt_sum : ∑ k ∈ range n, w k / W = 1 := by
      rw [← sum_div, div_self hW_pos.ne']
    have hjensen := hconv.map_sum_le hwt_nn hwt_sum (fun k hk ↦ hv k (Finset.mem_range.mp hk))
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hjensen
    have hmul : W ^ p * ((∑ k ∈ range n, w k * v k) / W) ^ p ≤
        W ^ p * ((∑ k ∈ range n, w k * (v k) ^ p) / W) :=
      mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hW_pos.le p)
    have hnum_nn : 0 ≤ ∑ k ∈ range n, w k * v k :=
      sum_nonneg fun k hk ↦
        mul_nonneg (hw k (Finset.mem_range.mp hk)) (hv k (Finset.mem_range.mp hk))
    rw [Real.div_rpow hnum_nn hW_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hW_pos p).ne'] at hmul
    have hrhs_eq : W ^ p * ((∑ k ∈ range n, w k * (v k) ^ p) / W) =
        W ^ (p - 1) * ∑ k ∈ range n, w k * (v k) ^ p := by
      rw [Real.rpow_sub hW_pos, Real.rpow_one]
      ring
    rw [hrhs_eq] at hmul
    refine hmul.trans ?_
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hW_pos.le hw_sum (by linarith)) ?_
    exact sum_nonneg fun k hk ↦
      mul_nonneg (hw k (Finset.mem_range.mp hk))
        (Real.rpow_nonneg (hv k (Finset.mem_range.mp hk)) p)

private lemma sum_delta_eq_sub {τ : ℕ → ℝ≥0} (n : ℕ) (s : ℝ≥0) :
    ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) =
      (min (τ n) s : ℝ) - (min (τ 0) s : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

private lemma delta_eq_max_min {u v s : ℝ≥0} (huv : u ≤ v) :
    (min (v : ℝ) (s : ℝ)) - (min (u : ℝ) (s : ℝ)) = max 0 (min (s : ℝ) (v : ℝ) - (u : ℝ)) := by
  rcases le_total s u with hsu | hus
  · have hsv : s ≤ v := hsu.trans huv
    rw [min_eq_right (NNReal.coe_le_coe.mpr hsv), min_eq_right (NNReal.coe_le_coe.mpr hsu),
      sub_self, min_eq_left (NNReal.coe_le_coe.mpr hsv),
      max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hsu))]
  · rw [min_eq_left (NNReal.coe_le_coe.mpr hus), min_comm (v : ℝ) (s : ℝ)]
    have hnn : 0 ≤ min (s : ℝ) (v : ℝ) - (u : ℝ) :=
      sub_nonneg.mpr (le_min (NNReal.coe_le_coe.mpr hus) (NNReal.coe_le_coe.mpr huv))
    rw [max_eq_right hnn]

/-- **Uniform `L^p` moment bound (`2 ≤ p`) for multidimensional Euler–Maruyama interpolations**:
under linear growth of `a` and `b` with constants `C_a, C_b ≥ 0`, every monotone partition `τ`
satisfies a mesh-independent `L^p` bound on `[0, T]` with exponential rate
`multidimEulerMomentRate d m p T C_a C_b`. -/
theorem integral_rpow_norm_matrixEulerCont_le {d m n : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {τ : ℕ → ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {C_a C_b p : ℝ} {T : ℝ≥0}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖))
    (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hτ : MonotoneOn τ (Set.Iic n))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX₀_meas : StronglyMeasurable[ℱ (τ 0)] X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {t : ℝ≥0} (ht : t ≤ T) :
    let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
    ∫ ω, ‖matrixEulerCont a b τ n W X₀ t ω‖ ^ p ∂P ≤
      (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (t : ℝ)) := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  let Y := matrixEulerCont a b τ n W X₀
  let Yg := matrixEulerGrid a b τ W X₀
  let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
  have hB_nn : 0 ≤ B := multidimEulerMomentRate_nonneg d m hp_gt1 T.coe_nonneg hCa hCb
  have hX₀_int : Integrable (fun ω ↦ ‖X₀ ω‖ ^ p) P :=
    (hX₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
  have hYg_sm (k : ℕ) (hk : k < n) : StronglyMeasurable[ℱ (τ k)] (Yg k) :=
    stronglyMeasurable_matrixEulerGrid ha_meas hb_meas hτ hW_ad hX₀_meas hk.le
  have hYg_lp (k : ℕ) (hk : k < n) : MemLp (Yg k) (ENNReal.ofReal p) P :=
    memLp_matrixEulerGrid ha_meas hb_meas ha_growth hb_growth hτ hW hX₀_meas hp hX₀_lp hk.le
  have hYg_pow_int (k : ℕ) (hk : k < n) : Integrable (fun ω ↦ ‖Yg k ω‖ ^ p) P :=
    ((hYg_lp k hk).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
  have hbYg_sm (k : ℕ) (hk : k < n) : StronglyMeasurable[ℱ (τ k)] (fun ω ↦ b (Yg k ω)) :=
    stronglyMeasurable_comp_matrix hb_meas (hYg_sm k hk).measurable
  have hbYg_lp (k : ℕ) (hk : k < n) : MemLp (fun ω ↦ b (Yg k ω)) (ENNReal.ofReal p) P :=
    memLp_comp_linear_growth (f := b)
      (stronglyMeasurable_comp_matrix hb_meas
        ((hYg_sm k hk).measurable.mono (ℱ.le (τ k)) le_rfl)).aestronglyMeasurable
      hb_growth (hYg_lp k hk)
  have haYg_pow_int (k : ℕ) (hk : k < n) : Integrable (fun ω ↦ ‖a (Yg k ω)‖ ^ p) P := by
    have hlp := memLp_comp_linear_growth (f := a)
      (ha_meas.comp ((hYg_sm k hk).measurable.mono (ℱ.le (τ k)) le_rfl)).aestronglyMeasurable
      ha_growth (hYg_lp k hk)
    exact (hlp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
  have hbYg_pow_int (k : ℕ) (hk : k < n) : Integrable (fun ω ↦ ‖b (Yg k ω)‖ ^ p) P :=
    ((hbYg_lp k hk).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
  have ha_int_le (k : ℕ) (hk : k < n) :
      ∫ ω, ‖a (Yg k ω)‖ ^ p ∂P ≤ C_a ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
    have hpt (ω : Ω) : ‖a (Yg k ω)‖ ^ p ≤ C_a ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) := by
      calc ‖a (Yg k ω)‖ ^ p
          ≤ (C_a * (1 + ‖Yg k ω‖)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (ha_growth (Yg k ω)) hp0.le
        _ = C_a ^ p * (1 + ‖Yg k ω‖) ^ p := Real.mul_rpow hCa (by positivity)
        _ ≤ C_a ^ p * (2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p)) :=
            mul_le_mul_of_nonneg_left (rpow_one_add_le (norm_nonneg _) hp1)
              (Real.rpow_nonneg hCa p)
        _ = C_a ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) := by ring
    calc ∫ ω, ‖a (Yg k ω)‖ ^ p ∂P
        ≤ ∫ ω, C_a ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) ∂P :=
          integral_mono (haYg_pow_int k hk)
            (((integrable_const (1 : ℝ)).add (hYg_pow_int k hk)).const_mul _) hpt
      _ = C_a ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hYg_pow_int k hk),
            integral_const, probReal_univ, one_smul]
  have hb_int_le (k : ℕ) (hk : k < n) :
      ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P ≤ C_b ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
    have hpt (ω : Ω) : ‖b (Yg k ω)‖ ^ p ≤ C_b ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) := by
      calc ‖b (Yg k ω)‖ ^ p
          ≤ (C_b * (1 + ‖Yg k ω‖)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hb_growth (Yg k ω)) hp0.le
        _ = C_b ^ p * (1 + ‖Yg k ω‖) ^ p := Real.mul_rpow hCb (by positivity)
        _ ≤ C_b ^ p * (2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p)) :=
            mul_le_mul_of_nonneg_left (rpow_one_add_le (norm_nonneg _) hp1)
              (Real.rpow_nonneg hCb p)
        _ = C_b ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) := by ring
    calc ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P
        ≤ ∫ ω, C_b ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) ∂P :=
          integral_mono (hbYg_pow_int k hk)
            (((integrable_const (1 : ℝ)).add (hYg_pow_int k hk)).const_mul _) hpt
      _ = C_b ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hYg_pow_int k hk),
            integral_const, probReal_univ, one_smul]
  -- Core moment inequality at any `s ≤ T`
  have hmoment_s (s : ℝ≥0) (hs : s ≤ T) :
      ∫ ω, ‖Y s ω‖ ^ p ∂P ≤
        3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) +
          B * ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
    let D : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) • a (Yg k ω)
    let S : Ω → EuclideanSpace ℝ (Fin d) :=
      vecSimpleGains τ n (fun k ω' ↦ b (Yg k ω')) W s
    have hΔ_nn (k : ℕ) (hk : k < n) : 0 ≤ (min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ) := by
      have hstep : τ k ≤ τ (k + 1) := hτ hk.le (Nat.succ_le_of_lt hk) (Nat.le_succ k)
      exact sub_nonneg.mpr (min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr hstep))
    have hΔ_sum : ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) ≤ (T : ℝ) := by
      rw [sum_delta_eq_sub]
      have h1 : min (τ n : ℝ) (s : ℝ) ≤ (T : ℝ) :=
        (min_le_right _ _).trans (NNReal.coe_le_coe.mpr hs)
      have h0 : (0 : ℝ) ≤ min (τ 0 : ℝ) (s : ℝ) := le_min (τ 0).coe_nonneg s.coe_nonneg
      linarith
    have hY_lp : MemLp (Y s) (ENNReal.ofReal p) P :=
      memLp_matrixEulerCont ha_meas hb_meas ha_growth hb_growth hτ hW hW_cont hX₀_meas hp hX₀_lp s
    have hY_pow_int : Integrable (fun ω ↦ ‖Y s ω‖ ^ p) P :=
      (hY_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
    have hD_lp : MemLp D (ENNReal.ofReal p) P :=
      memLp_finsetSum (range n) fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        exact (memLp_comp_linear_growth (f := a)
          (ha_meas.comp ((hYg_sm k hk').measurable.mono (ℱ.le (τ k)) le_rfl)).aestronglyMeasurable
          ha_growth (hYg_lp k hk')).const_smul
          ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ))
    have hD_pow_int : Integrable (fun ω ↦ ‖D ω‖ ^ p) P :=
      (hD_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
    have hS_lp : MemLp S (ENNReal.ofReal p) P :=
      memLp_vecSimpleGains hW hW_cont hτ hbYg_sm hp hbYg_lp s
    have hS_pow_int : Integrable (fun ω ↦ ‖S ω‖ ^ p) P :=
      (hS_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
    have h3 : ∫ ω, ‖Y s ω‖ ^ p ∂P ≤
        3 ^ (p - 1) * ((∫ ω, ‖X₀ ω‖ ^ p ∂P) + (∫ ω, ‖D ω‖ ^ p ∂P) + ∫ ω, ‖S ω‖ ^ p ∂P) := by
      have hpt (ω : Ω) : ‖Y s ω‖ ^ p ≤ 3 ^ (p - 1) * (‖X₀ ω‖ ^ p + ‖D ω‖ ^ p + ‖S ω‖ ^ p) := by
        have htri : ‖Y s ω‖ ≤ ‖X₀ ω‖ + ‖D ω‖ + ‖S ω‖ := by
          have : Y s ω = X₀ ω + D ω + S ω := matrixEulerCont_apply a b τ n W X₀ s ω
          rw [this]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (rpow_add_three_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hp1)
      have hXD_int : Integrable (fun ω ↦ ‖X₀ ω‖ ^ p + ‖D ω‖ ^ p) P := hX₀_int.add hD_pow_int
      calc ∫ ω, ‖Y s ω‖ ^ p ∂P
          ≤ ∫ ω, 3 ^ (p - 1) * (‖X₀ ω‖ ^ p + ‖D ω‖ ^ p + ‖S ω‖ ^ p) ∂P :=
            integral_mono hY_pow_int ((hXD_int.add hS_pow_int).const_mul _) hpt
        _ = 3 ^ (p - 1) * ((∫ ω, ‖X₀ ω‖ ^ p ∂P) + (∫ ω, ‖D ω‖ ^ p ∂P) + ∫ ω, ‖S ω‖ ^ p ∂P) := by
            rw [integral_const_mul, integral_add hXD_int hS_pow_int,
              integral_add hX₀_int hD_pow_int]
    have hD_bound : ∫ ω, ‖D ω‖ ^ p ∂P ≤
        (T : ℝ) ^ (p - 1) * C_a ^ p * 2 ^ (p - 1) *
          ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
      have hD_pt (ω : Ω) : ‖D ω‖ ^ p ≤
          (T : ℝ) ^ (p - 1) * ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * ‖a (Yg k ω)‖ ^ p := by
        have htri : ‖D ω‖ ≤ ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * ‖a (Yg k ω)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hΔ_nn k (Finset.mem_range.mp hk))]
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (weighted_sum_rpow_le hΔ_nn (fun _ _ ↦ norm_nonneg _) hΔ_sum hp1)
      calc ∫ ω, ‖D ω‖ ^ p ∂P
          ≤ ∫ ω, (T : ℝ) ^ (p - 1) * ∑ k ∈ range n,
              ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * ‖a (Yg k ω)‖ ^ p ∂P :=
            integral_mono hD_pow_int
              ((integrable_finsetSum _ fun k hk ↦
                (haYg_pow_int k (Finset.mem_range.mp hk)).const_mul _).const_mul _) hD_pt
        _ = (T : ℝ) ^ (p - 1) * ∑ k ∈ range n,
              ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * ∫ ω, ‖a (Yg k ω)‖ ^ p ∂P := by
            rw [integral_const_mul, integral_finsetSum _ fun k hk ↦
              (haYg_pow_int k (Finset.mem_range.mp hk)).const_mul _]
            congr 1; refine sum_congr rfl fun k _ ↦ integral_const_mul _ _
        _ ≤ (T : ℝ) ^ (p - 1) * ∑ k ∈ range n,
              ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) *
                (C_a ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ ?_)
              (Real.rpow_nonneg T.coe_nonneg _)
            exact mul_le_mul_of_nonneg_left (ha_int_le k (Finset.mem_range.mp hk))
              (hΔ_nn k (Finset.mem_range.mp hk))
        _ = (T : ℝ) ^ (p - 1) * C_a ^ p * 2 ^ (p - 1) *
              ∑ k ∈ range n,
                ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    have hS_bound : ∫ ω, ‖S ω‖ ^ p ∂P ≤
        multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * C_b ^ p * 2 ^ (p - 1) *
          ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
      have hbdg := integral_rpow_norm_vecSimpleGains_le hW hW_cont hτ hbYg_sm hp hbYg_lp s
      have hs_pow : (s : ℝ) ^ (p / 2 - 1) ≤ (T : ℝ) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow s.coe_nonneg (NNReal.coe_le_coe.mpr hs) (by linarith)
      have hbdg_nn := (multidimBdgConst_pos d m hp_gt1).le
      have hsum_nn : 0 ≤ ∑ k ∈ range n,
          max 0 (min (s : ℝ) (τ (k + 1) : ℝ) - (τ k : ℝ)) * ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P :=
        sum_nonneg fun k _ ↦ mul_nonneg (le_max_left _ _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      calc ∫ ω, ‖S ω‖ ^ p ∂P
          ≤ multidimBdgConst d m p * (s : ℝ) ^ (p / 2 - 1) *
              ∑ k ∈ range n,
                max 0 (min (s : ℝ) (τ (k + 1) : ℝ) - (τ k : ℝ)) * ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P := hbdg
        _ ≤ multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
              ∑ k ∈ range n,
                max 0 (min (s : ℝ) (τ (k + 1) : ℝ) - (τ k : ℝ)) * ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_pow hbdg_nn) hsum_nn
        _ ≤ multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
              ∑ k ∈ range n,
                ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) *
                  (C_b ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ ?_)
              (mul_nonneg hbdg_nn (Real.rpow_nonneg T.coe_nonneg _))
            have hk' := Finset.mem_range.mp hk
            have hstep : τ k ≤ τ (k + 1) := hτ hk'.le (Nat.succ_le_of_lt hk') (Nat.le_succ k)
            rw [← delta_eq_max_min hstep]
            exact mul_le_mul_of_nonneg_left (hb_int_le k hk') (hΔ_nn k hk')
        _ = multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * C_b ^ p * 2 ^ (p - 1) *
              ∑ k ∈ range n,
                ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    have h6 : (3 : ℝ) ^ (p - 1) * 2 ^ (p - 1) = 6 ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h3_nn : (0 : ℝ) ≤ 3 ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
    calc ∫ ω, ‖Y s ω‖ ^ p ∂P
        ≤ 3 ^ (p - 1) * ((∫ ω, ‖X₀ ω‖ ^ p ∂P) + (∫ ω, ‖D ω‖ ^ p ∂P) + ∫ ω, ‖S ω‖ ^ p ∂P) := h3
      _ ≤ 3 ^ (p - 1) * ((∫ ω, ‖X₀ ω‖ ^ p ∂P) +
            ((T : ℝ) ^ (p - 1) * C_a ^ p * 2 ^ (p - 1) *
              ∑ k ∈ range n,
                ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P)) +
            (multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * C_b ^ p * 2 ^ (p - 1) *
              ∑ k ∈ range n,
                ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P))) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hD_bound) hS_bound) h3_nn
      _ = 3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) +
            B * ∑ k ∈ range n,
              ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          dsimp only [B]
          rw [multidimEulerMomentRate_def, ← h6]
          ring
  -- Uniform finite upper bound `M` on `∫ ‖Y s‖^p` for `s ≤ T`
  let M : ℝ := 3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) +
    B * ((T : ℝ) * (1 + ∑ k ∈ range n, ∫ ω, ‖Yg k ω‖ ^ p ∂P))
  have hY_le_M (s : ℝ≥0) (hs : s ≤ T) : ∫ ω, ‖Y s ω‖ ^ p ∂P ≤ M := by
    refine (hmoment_s s hs).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hB_nn)
    have hΔ_nn (k : ℕ) (hk : k < n) : 0 ≤ (min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ) :=
      sub_nonneg.mpr (min_le_min_right (s : ℝ)
        (NNReal.coe_le_coe.mpr (hτ hk.le (Nat.succ_le_of_lt hk) (Nat.le_succ k))))
    have hΔ_sum : ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) ≤ (T : ℝ) := by
      rw [sum_delta_eq_sub]
      have h1 : min (τ n : ℝ) (s : ℝ) ≤ (T : ℝ) :=
        (min_le_right _ _).trans (NNReal.coe_le_coe.mpr hs)
      have h0 : (0 : ℝ) ≤ min (τ 0 : ℝ) (s : ℝ) := le_min (τ 0).coe_nonneg s.coe_nonneg
      linarith
    have hsum_yg_nn : 0 ≤ ∑ k ∈ range n, ∫ ω, ‖Yg k ω‖ ^ p ∂P :=
      sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    calc ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P)
        ≤ ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) *
              (1 + ∑ j ∈ range n, ∫ ω, ‖Yg j ω‖ ^ p ∂P) := by
          refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
            (hΔ_nn k (Finset.mem_range.mp hk))
          refine add_le_add le_rfl ?_
          exact single_le_sum (f := fun j ↦ ∫ ω, ‖Yg j ω‖ ^ p ∂P)
            (fun j _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hk
      _ = (∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ))) *
            (1 + ∑ j ∈ range n, ∫ ω, ‖Yg j ω‖ ^ p ∂P) := (sum_mul _ _ _).symm
      _ ≤ (T : ℝ) * (1 + ∑ j ∈ range n, ∫ ω, ‖Yg j ω‖ ^ p ∂P) :=
          mul_le_mul_of_nonneg_right hΔ_sum (by linarith)
  -- Running supremum `φ` on `[0, T]`
  let φ : ℝ → ℝ := fun r ↦ sSup ((fun s : ℝ≥0 ↦ ∫ ω, ‖Y s ω‖ ^ p ∂P) '' Set.Icc 0 r.toNNReal)
  have hImg_ne (r : ℝ) : ((fun s : ℝ≥0 ↦ ∫ ω, ‖Y s ω‖ ^ p ∂P) '' Set.Icc 0 r.toNNReal).Nonempty :=
    ⟨∫ ω, ‖Y 0 ω‖ ^ p ∂P, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hImg_bdd (r : ℝ) (hr : r ≤ (T : ℝ)) :
      BddAbove ((fun s : ℝ≥0 ↦ ∫ ω, ‖Y s ω‖ ^ p ∂P) '' Set.Icc 0 r.toNNReal) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hY_le_M s (hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr))
  have hle_φ (s : ℝ≥0) {r : ℝ} (hsr : s ≤ r.toNNReal) (hr : r ≤ (T : ℝ)) :
      ∫ ω, ‖Y s ω‖ ^ p ∂P ≤ φ r :=
    le_csSup (hImg_bdd r hr) ⟨s, ⟨zero_le, hsr⟩, rfl⟩
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) (T : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h12
    exact csSup_le_csSup (hImg_bdd r₂ hr₂.2) (hImg_ne r₁)
      (Set.image_mono (Set.Icc_subset_Icc_right (Real.toNNReal_le_toNNReal h12)))
  have hφ_nn : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ φ r := fun r hr ↦
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p).trans
      (hle_φ 0 zero_le hr.2)
  have hφ_bdd : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ M := fun r hr ↦
    csSup_le (hImg_ne r) fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ hY_le_M s (hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  -- Integral Grönwall inequality for `φ`
  let A : ℝ := 3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)
  have hφ_le : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ A + B * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    refine csSup_le (hImg_ne r) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsT : s ≤ T := hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    have hsr_coe : (s : ℝ) ≤ r := by
      have := NNReal.coe_le_coe.mpr hs.2
      rwa [Real.coe_toNNReal r hr.1] at this
    have hφ_int_on : IntegrableOn φ (Set.Ioc 0 r) volume := by
      have hsub : Set.Icc 0 r ⊆ Set.Icc 0 (T : ℝ) := fun u hu ↦ ⟨hu.1, hu.2.trans hr.2⟩
      exact ((Set.uIcc_of_le hr.1 ▸ hφ_mono.mono hsub).intervalIntegrable).1
    -- Relate the discrete sum to the integral of `φ` on `(0, r]`
    have hsum_le_int :
        ∑ k ∈ range n,
          ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (∫ ω, ‖Yg k ω‖ ^ p ∂P) ≤
          ∫ u in Set.Ioc (0 : ℝ) r, φ u := by
      have hterm_le (k : ℕ) (hk : k < n) :
          ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (∫ ω, ‖Yg k ω‖ ^ p ∂P) ≤
            ∫ u in Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ), φ u := by
        have hstep : τ k ≤ τ (k + 1) := hτ hk.le (Nat.succ_le_of_lt hk) (Nat.le_succ k)
        have hmin_le : (min (τ k) s : ℝ) ≤ (min (τ (k + 1)) s : ℝ) :=
          min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr hstep)
        rcases eq_or_lt_of_le hmin_le with heq | hlt
        · rw [heq, sub_self, zero_mul, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
        · have hIoc_sub : Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ) ⊆ Set.Ioc 0 r := by
            intro u hu
            exact ⟨lt_of_le_of_lt (le_min (τ k).coe_nonneg s.coe_nonneg) hu.1,
              hu.2.trans ((min_le_right _ _).trans hsr_coe)⟩
          have hconst_le : ∀ u ∈ Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ),
              ∫ ω, ‖Yg k ω‖ ^ p ∂P ≤ φ u := by
            intro u hu
            have hu_nn : 0 ≤ u := (le_min (τ k).coe_nonneg s.coe_nonneg).trans hu.1.le
            have hu_T : u ≤ (T : ℝ) := (hIoc_sub hu).2.trans hr.2
            have hτk_le_u : τ k ≤ u.toNNReal := by
              rw [Real.le_toNNReal_iff_coe_le hu_nn]
              have hτk_lt_s : (τ k : ℝ) < (s : ℝ) := by
                by_contra hnot
                push Not at hnot
                have hs_le_succ : (s : ℝ) ≤ (τ (k + 1) : ℝ) :=
                  hnot.trans (NNReal.coe_le_coe.mpr hstep)
                rw [min_eq_right hnot, min_eq_right hs_le_succ] at hlt
                exact lt_irrefl _ hlt
              rw [min_eq_left hτk_lt_s.le] at hu
              exact hu.1.le
            have hmesh : ∫ ω, ‖Yg k ω‖ ^ p ∂P = ∫ ω, ‖Y (τ k) ω‖ ^ p ∂P := by
              congr 1; ext ω
              rw [show Y (τ k) ω = Yg k ω from matrixEulerCont_mesh a b hτ hk.le W X₀ ω]
            rw [hmesh]
            exact hle_φ (τ k) hτk_le_u hu_T
          have hint_sub : IntegrableOn φ (Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ)) :=
            hφ_int_on.mono_set hIoc_sub
          have hint_const : IntegrableOn (fun _ : ℝ ↦ ∫ ω, ‖Yg k ω‖ ^ p ∂P)
              (Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ)) :=
            integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          have hmono_int := setIntegral_mono_on hint_const hint_sub measurableSet_Ioc hconst_le
          rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hmin_le] at hmono_int
      have hdisj : Set.PairwiseDisjoint (↑(range n) : Set ℕ)
          (fun k ↦ Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ)) := by
        intro k₁ hk₁ k₂ hk₂ hne
        have hk₁' := Finset.mem_range.mp hk₁
        have hk₂' := Finset.mem_range.mp hk₂
        rw [Function.onFun, Set.disjoint_left]
        intro u hu₁ hu₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (min (τ (k₁ + 1)) s : ℝ) ≤ (min (τ k₂) s : ℝ) :=
            min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr
              (hτ (Nat.succ_le_of_lt hk₁') hk₂'.le (Nat.succ_le_of_lt hlt)))
          linarith [hu₁.2, hu₂.1]
        · have hle : (min (τ (k₂ + 1)) s : ℝ) ≤ (min (τ k₁) s : ℝ) :=
            min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr
              (hτ (Nat.succ_le_of_lt hk₂') hk₁'.le (Nat.succ_le_of_lt hgt)))
          linarith [hu₂.2, hu₁.1]
      have hunion_sub :
          (⋃ k ∈ range n, Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ)) ⊆ Set.Ioc 0 r := by
        intro u hu
        simp only [Set.mem_iUnion, Finset.mem_range] at hu
        obtain ⟨k, _, huk⟩ := hu
        exact ⟨lt_of_le_of_lt (le_min (τ k).coe_nonneg s.coe_nonneg) huk.1,
          huk.2.trans ((min_le_right _ _).trans hsr_coe)⟩
      calc ∑ k ∈ range n,
              ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (∫ ω, ‖Yg k ω‖ ^ p ∂P)
          ≤ ∑ k ∈ range n, ∫ u in Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ), φ u :=
            sum_le_sum fun k hk ↦ hterm_le k (Finset.mem_range.mp hk)
        _ = ∫ u in ⋃ k ∈ Finset.range n,
              Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ), φ u := by
            rw [integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ioc) hdisj
              (fun k hk ↦ hφ_int_on.mono_set (fun u hu ↦ hunion_sub
                (Set.mem_biUnion (by simpa using hk) hu)))]
        _ ≤ ∫ u in Set.Ioc (0 : ℝ) r, φ u := by
            refine setIntegral_mono_set hφ_int_on ?_ (Eventually.of_forall hunion_sub)
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hφ_nn u ⟨hu.1.le, hu.2.trans hr.2⟩
    have hΔ_sum : ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) ≤ (T : ℝ) := by
      rw [sum_delta_eq_sub]
      have h1 : min (τ n : ℝ) (s : ℝ) ≤ (T : ℝ) :=
        (min_le_right _ _).trans (NNReal.coe_le_coe.mpr hsT)
      have h0 : (0 : ℝ) ≤ min (τ 0 : ℝ) (s : ℝ) := le_min (τ 0).coe_nonneg s.coe_nonneg
      linarith
    have hsplit :
        ∑ k ∈ range n,
          ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) =
        (∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ))) +
          ∑ k ∈ range n,
            ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * ∫ ω, ‖Yg k ω‖ ^ p ∂P := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ by ring
    calc ∫ ω, ‖Y s ω‖ ^ p ∂P
        ≤ 3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) +
            B * ((∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ))) +
              ∑ k ∈ range n,
                ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          rw [← hsplit]; exact hmoment_s s hsT
      _ ≤ 3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) +
            B * ((T : ℝ) + ∫ u in Set.Ioc (0 : ℝ) r, φ u) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hΔ_sum hsum_le_int) hB_nn)
      _ = A + B * ∫ u in (0 : ℝ)..r, φ u := by
          rw [intervalIntegral.integral_of_le hr.1]
          dsimp only [A]; ring
  have hgron := le_mul_exp_of_monotoneOn_le_add_mul_integral
    hB_nn hφ_mono hφ_bdd hφ_le
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  refine (hle_φ t (by rw [Real.toNNReal_coe]) (NNReal.coe_le_coe.mpr ht)).trans hgron

end AdaptedAndMoments

end ProbabilityTheory
