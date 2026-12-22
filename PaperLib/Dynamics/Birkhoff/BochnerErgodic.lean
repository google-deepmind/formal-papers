module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Banach-Valued Bochner–Birkhoff Ergodic Theorems

This module extends Birkhoff's pointwise and mean ergodic theorems from scalar observables to
Bochner-integrable observables $f : \Omega \to E$ valued in an arbitrary real Banach space $E$:

- Pointwise norm domination of Banach-valued Birkhoff sums and time averages by scalar Birkhoff
  sums and time averages of the pointwise norm observable $y \mapsto \|f(y)\|$
  (`MeasureTheory.norm_birkhoffSum_le_birkhoffSum_norm`,
  `MeasureTheory.norm_birkhoffAverage_le_birkhoffAverage_norm`), together with the weak-type
  $(1, 1)$ maximal inequality on finite measure spaces
  (`MeasureTheory.MeasurePreserving.mul_measureReal_norm_birkhoffAverage_gt_le_integral_norm`).
- The **Bochner–Birkhoff Pointwise Ergodic Theorem** on finite measure spaces
  (`MeasureTheory.MeasurePreserving.ae_tendsto_bochner_birkhoffAverage_condExp`), proving
  $\mu$-almost-everywhere convergence of $A_n^T f(x)$ to the Bochner conditional expectation
  $\mu[f \mid \mathcal{I}_T](x)$ given `MeasurableSpace.invariants T`.
- **Bochner $L^p$ Mean Ergodic Convergence** for $1 \le p < \infty$
  (`MeasureTheory.MeasurePreserving.tendsto_eLpNorm_bochner_birkhoffAverage_sub_condExp`) and its
  $L^1$ norm-integral specialization
  (`MeasureTheory.MeasurePreserving.tendsto_integral_norm_birkhoffAverage_sub_condExp`), together
  with ergodic conditional-expectation collapse to the space average
  (`Ergodic.condExp_invariants_bochner_ae_eq_average`,
  `Ergodic.ae_tendsto_bochner_birkhoffAverage_average`,
  `Ergodic.tendsto_integral_norm_birkhoffAverage_sub_average`) and probability-space
  specializations (`Ergodic.ae_tendsto_bochner_birkhoffAverage_integral`,
  `Ergodic.tendsto_integral_norm_birkhoffAverage_sub_integral`).
- Concrete two-dimensional Euclidean witnesses on $\Omega = \mathrm{Fin}\,2$ equipped with the
  uniform probability measure `MeasureTheory.uniformFinTwoMeasure` and basis observable
  `MeasureTheory.bochnerFinTwoObs`, contrasting ergodic convergence to $(1/2, 1/2)$ under the swap
  $x \mapsto 1 - x$ against non-ergodic stationary persistence under $\mathrm{id}$.

## Main declarations

- `MeasureTheory.norm_birkhoffSum_le_birkhoffSum_norm`: pointwise norm domination
  $\|S_n^T f(x)\| \le S_n^T \|f\|(x)$.
- `MeasureTheory.norm_birkhoffAverage_le_birkhoffAverage_norm`: pointwise norm domination
  $\|A_n^T f(x)\| \le A_n^T \|f\|(x)$.
- `MeasureTheory.MeasurePreserving.mul_measureReal_norm_birkhoffAverage_gt_le_integral_norm`:
  Banach-space weak-type $(1, 1)$ maximal inequality for Birkhoff time averages.
- `MeasureTheory.MeasurePreserving.ae_tendsto_bochner_birkhoffAverage_condExp`: Bochner–Birkhoff
  pointwise ergodic theorem on finite measure spaces.
- `MeasureTheory.MeasurePreserving.tendsto_eLpNorm_bochner_birkhoffAverage_sub_condExp`: Bochner
  $L^p$ mean ergodic convergence ($1 \le p < \infty$).
- `MeasureTheory.MeasurePreserving.tendsto_integral_norm_birkhoffAverage_sub_condExp`: Bochner
  $L^1$ norm-integral mean ergodic convergence.
- `Ergodic.condExp_invariants_bochner_ae_eq_average`: $\mu$-a.e. identification of
  $\mu[f \mid \mathcal{I}_T]$ with the constant space average $\fint_\Omega f\,\mathrm{d}\mu$ under
  ergodicity.
- `Ergodic.ae_tendsto_bochner_birkhoffAverage_average`,
  `Ergodic.tendsto_integral_norm_birkhoffAverage_sub_average`,
  `Ergodic.ae_tendsto_bochner_birkhoffAverage_integral`,
  `Ergodic.tendsto_integral_norm_birkhoffAverage_sub_integral`: pointwise and $L^1$ ergodic
  specializations on finite measure spaces and probability spaces.
- `MeasureTheory.uniformFinTwoMeasure`, `MeasureTheory.bochnerFinTwoObs`,
  `MeasureTheory.ergodic_swap_uniformFinTwoMeasure`,
  `MeasureTheory.integral_bochnerFinTwoObs_uniformFinTwoMeasure`,
  `MeasureTheory.tendsto_birkhoffAverage_swap_bochnerFinTwoObs`,
  `MeasureTheory.not_ergodic_id_uniformFinTwoMeasure`,
  `MeasureTheory.birkhoffAverage_id_bochnerFinTwoObs`,
  `MeasureTheory.tendsto_birkhoffAverage_id_bochnerFinTwoObs`: two-dimensional Euclidean ergodic
  and non-ergodic witnesses.

## References

* Valerie Berthe, Karma Dajani, Charlene Kalle, Ela Krawczyk, Hamide Suluyer, et al., *Rational
  approximations, multidimensional continued fractions and lattice reduction*, arXiv:2303.07777
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

section NormDomination

variable {Ω E : Type*}

/-- **Pointwise norm domination for Birkhoff sums**: for any self-map $T : \Omega \to \Omega$,
seminormed group observable $f : \Omega \to E$, horizon $n \in \mathbb{N}$, and $x \in \Omega$,
$\|S_n^T f(x)\| \le S_n^T \|f\|(x)$. -/
theorem norm_birkhoffSum_le_birkhoffSum_norm [SeminormedAddCommGroup E] (T : Ω → Ω) (f : Ω → E)
    (n : ℕ) (x : Ω) :
    ‖birkhoffSum T f n x‖ ≤ birkhoffSum T (fun y ↦ ‖f y‖) n x := by
  simp only [birkhoffSum]
  exact norm_sum_le (Finset.range n) (fun k ↦ f (T^[k] x))

/-- **Pointwise norm domination for Birkhoff averages**: for any self-map $T : \Omega \to \Omega$,
real seminormed vector space observable $f : \Omega \to E$, horizon $n \in \mathbb{N}$, and point
$x \in \Omega$, $\|A_n^T f(x)\| \le A_n^T \|f\|(x)$. -/
theorem norm_birkhoffAverage_le_birkhoffAverage_norm [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Ω → Ω) (f : Ω → E) (n : ℕ) (x : Ω) :
    ‖birkhoffAverage ℝ T f n x‖ ≤ birkhoffAverage ℝ T (fun y ↦ ‖f y‖) n x := by
  rw [birkhoffAverage, birkhoffAverage, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  gcongr
  exact norm_birkhoffSum_le_birkhoffSum_norm T f n x

end NormDomination

section WeakTypeMaximal

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Banach-space weak-type $(1, 1)$ maximal inequality for Birkhoff averages**: on a finite
measure space $(\Omega, \mathcal{F}, \mu)$, for any measure-preserving map $T : \Omega \to \Omega$,
integrable observable $f : \Omega \to E$ into a real seminormed space, and threshold $c \ge 0$,
$c \cdot \mu(\{x \in \Omega \mid \exists n \ge 1,\, \|A_n^T f(x)\| > c\}) \le
\int_\Omega \|f(x)\|\,\mathrm{d}\mu(x)$. -/
theorem MeasurePreserving.mul_measureReal_norm_birkhoffAverage_gt_le_integral_norm
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → E} (hf : Integrable f μ)
    {c : ℝ} (hc : 0 ≤ c) :
    c * μ.real {x : Ω | ∃ n : ℕ, 1 ≤ n ∧ c < ‖birkhoffAverage ℝ T f n x‖} ≤
      ∫ x, ‖f x‖ ∂μ := by
  have hfnorm : Integrable (fun y ↦ ‖f y‖) μ :=
    ⟨hf.aestronglyMeasurable.norm,
      hf.hasFiniteIntegral.congr'_eNorm (Eventually.of_forall fun y ↦ (eNorm_norm (f y)).symm)⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_mul]; exact integral_nonneg fun x ↦ norm_nonneg (f x)
  · set S_norm : Set Ω := {x : Ω | ∃ n : ℕ, 1 ≤ n ∧ c < ‖birkhoffAverage ℝ T f n x‖}
    set S_mod : Set Ω := {x : Ω | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T (fun y ↦ ‖f y‖) n x}
    have hsub : S_norm ⊆ S_mod := fun x ⟨n, hn, hgt⟩ ↦
      ⟨n, hn, hgt.trans_le (norm_birkhoffAverage_le_birkhoffAverage_norm T f n x)⟩
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (h₂ := measure_ne_top μ _))
      hc_pos.le).trans ((hT.mul_measureReal_birkhoffAverage_gt_le_setIntegral hfnorm c).trans
      (setIntegral_le_integral hfnorm (Eventually.of_forall fun x ↦ norm_nonneg (f x))))

end WeakTypeMaximal

section Helpers

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma mul_measureReal_le_integral_of_nonneg_real {u : Ω → ℝ} (hu : Integrable u μ)
    (hu0 : ∀ x, 0 ≤ u x) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * μ.real {x | ε ≤ u x} ≤ ∫ x, u x ∂μ := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (u x)) μ :=
    hu.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal ε)
  have hset : {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (u x)} = {x | ε ≤ u x} :=
    Set.ext fun x ↦ ENNReal.ofReal_le_ofReal_iff (hu0 x)
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hu0)] at hmarkov
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ← measureReal_def,
    ENNReal.toReal_ofReal (integral_nonneg hu0)] at htr

private lemma eLpNorm_birkhoffAverage_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {g : Ω → E} (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    eLpNorm (birkhoffAverage ℝ T g n) p μ ≤ eLpNorm g p μ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hfn : birkhoffAverage ℝ T g n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g ∘ T^[k] := by
      ext x; simp [birkhoffAverage, birkhoffSum]
    rw [hfn, eLpNorm_const_smul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hen : ‖(n : ℝ)⁻¹‖ₑ = ((n : ℝ≥0∞))⁻¹ := by
      rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hn_pos,
        ENNReal.ofReal_natCast]
    rw [hen]
    have hsum : eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) p μ ≤ (n : ℝ≥0∞) * eLpNorm g p μ := by
      calc eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) p μ
          ≤ ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) p μ := eLpNorm_sum_le hp1
        _ = ∑ _k ∈ Finset.range n, eLpNorm g p μ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact eLpNorm_comp_measurePreserving hg (hT.iterate k)
        _ = (n : ℝ≥0∞) * eLpNorm g p μ := by simp
    calc ((n : ℝ≥0∞))⁻¹ * eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) p μ
        ≤ ((n : ℝ≥0∞))⁻¹ * ((n : ℝ≥0∞) * eLpNorm g p μ) := by gcongr
      _ = (((n : ℝ≥0∞))⁻¹ * (n : ℝ≥0∞)) * eLpNorm g p μ := by rw [mul_assoc]
      _ = eLpNorm g p μ := by
          rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn0) (ENNReal.natCast_ne_top n),
            one_mul]

private lemma aestronglyMeasurable_birkhoffAverage [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → E} (hg : AEStronglyMeasurable g μ)
    (n : ℕ) :
    AEStronglyMeasurable (birkhoffAverage ℝ T g n) μ := by
  have hfn : birkhoffAverage ℝ T g n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g ∘ T^[k] := by
    ext x; simp [birkhoffAverage, birkhoffSum]
  rw [hfn]
  refine AEStronglyMeasurable.const_smul ?_ _
  exact Finset.aestronglyMeasurable_sum (Finset.range n) fun k _ ↦
    hg.comp_measurePreserving (hT.iterate k)

end Helpers

section BochnerErgodic

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma ae_tendsto_birkhoffAverage_condExp_simpleFunc
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (s : SimpleFunc Ω E) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T (s : Ω → E) n x) atTop
      (𝓝 (μ[(s : Ω → E) | MeasurableSpace.invariants T] x)) := by
  induction s using SimpleFunc.induction with
  | @const c A hA =>
    classical
    let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c
    have hL_comp : L ∘ A.indicator (1 : Ω → ℝ) =
        ((SimpleFunc.piecewise A hA (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0) :
          SimpleFunc Ω E) : Ω → E) := by
      ext x
      rw [Function.comp_apply, SimpleFunc.coe_piecewise]
      by_cases hx : x ∈ A <;> simp [L, hx]
    have hind_int : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA
    have hce : L ∘ μ[A.indicator (1 : Ω → ℝ) | MeasurableSpace.invariants T] =ᵐ[μ]
        μ[L ∘ A.indicator (1 : Ω → ℝ) | MeasurableSpace.invariants T] :=
      L.comp_condExp_comm hind_int
    have hscalar := hT.ae_tendsto_birkhoffAverage_condExp hind_int
    filter_upwards [hscalar, hce] with x hx hcex
    rw [← hL_comp, ← hcex]
    have hba : ∀ n, birkhoffAverage ℝ T (L ∘ A.indicator (1 : Ω → ℝ)) n x =
        L (birkhoffAverage ℝ T (A.indicator (1 : Ω → ℝ)) n x) :=
      fun n ↦ (map_birkhoffAverage ℝ ℝ L T (A.indicator (1 : Ω → ℝ)) n x).symm
    simp_rw [hba]
    exact (L.continuous.tendsto _).comp hx
  | @add f g _ hf hg =>
    have hce := condExp_add (f.integrable_of_isFiniteMeasure (μ := μ))
      (g.integrable_of_isFiniteMeasure (μ := μ)) (MeasurableSpace.invariants T)
    filter_upwards [hf, hg, hce] with x hfx hgx hcex
    rw [FunLike.coe_add, hcex, Pi.add_apply]
    simp_rw [birkhoffAverage_add_apply]
    exact hfx.add hgx

/-- **Bochner–Birkhoff Pointwise Ergodic Theorem**: for a measure-preserving map
$T : \Omega \to \Omega$ on a finite measure space $(\Omega, \mathcal{F}, \mu)$ and a
Bochner-integrable observable $f : \Omega \to E$ valued in a real Banach space $E$, the Birkhoff
time averages $A_n^T f(x) = \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x)$ converge $\mu$-almost everywhere
to the Bochner conditional expectation $\mu[f \mid \mathcal{I}_T](x)$ with respect to
`MeasurableSpace.invariants T`. -/
theorem MeasurePreserving.ae_tendsto_bochner_birkhoffAverage_condExp
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  set Φ : Ω → E := μ[f | MeasurableSpace.invariants T]
  suffices h_null : ∀ k : ℕ,
      μ {x : Ω | ∃ᶠ n in atTop, (1 / ((k : ℝ) + 1)) ≤ ‖birkhoffAverage ℝ T f n x - Φ x‖} = 0 by
    have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
        ∀ᶠ n in atTop, ‖birkhoffAverage ℝ T f n x - Φ x‖ < 1 / ((k : ℝ) + 1) := by
      rw [ae_all_iff]; intro k
      have hk := h_null k; rw [← compl_compl {x : Ω | _}, ← mem_ae_iff] at hk
      filter_upwards [hk] with x hx
      simpa only [mem_compl_iff, Set.mem_ofPred_eq, not_frequently, not_le] using hx
    filter_upwards [hall] with x hx
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx k)
    exact ⟨N, fun n hn ↦
      by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN n hn).trans hk⟩
  intro k; set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  set B : Set Ω := {x : Ω | ∃ᶠ n in atTop, ε ≤ ‖birkhoffAverage ℝ T f n x - Φ x‖}
  have hB_real_zero : μ.real B = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) measureReal_nonneg
    rw [zero_add]
    have hδ : 0 < (ε / 3) * (η / 2) := by positivity
    have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
    obtain ⟨s, hs_dist, _⟩ :=
      hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hδ)
    have hs_int : Integrable (s : Ω → E) μ := s.integrable_of_isFiniteMeasure
    let h : Ω → E := f - (s : Ω → E)
    have hh_int : Integrable h μ := hf.sub hs_int
    have hh_bound : ∫ x, ‖h x‖ ∂μ < (ε / 3) * (η / 2) := by
      have h_eq : ∫ x, ‖h x‖ ∂μ = (eLpNorm h 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hh_int.aestronglyMeasurable,
          integral_norm_eq_lintegral_eNorm hh_int.aestronglyMeasurable]
      rw [h_eq, ← ENNReal.toReal_ofReal hδ.le]
      exact (ENNReal.toReal_lt_toReal (hs_dist.trans_le le_top).ne ENNReal.ofReal_ne_top).mpr
        hs_dist
    set Ψ : Ω → E := μ[(s : Ω → E) | MeasurableSpace.invariants T]
    have h_ce_sub : Φ - Ψ =ᵐ[μ] μ[h | MeasurableSpace.invariants T] :=
      (condExp_sub hf hs_int (MeasurableSpace.invariants T)).symm
    have hs_tendsto := ae_tendsto_birkhoffAverage_condExp_simpleFunc hT s
    let N₀ : Set Ω := {x : Ω | ¬ Tendsto (fun n ↦ birkhoffAverage ℝ T (s : Ω → E) n x)
      atTop (𝓝 (Ψ x))} ∪ {x : Ω | Φ x - Ψ x ≠ μ[h | MeasurableSpace.invariants T] x}
    have hN₀_zero : μ N₀ = 0 :=
      measure_union_null (ae_iff.mp hs_tendsto) h_ce_sub
    let E₁ : Set Ω := {x : Ω | ∃ n : ℕ, 1 ≤ n ∧ ε / 3 < ‖birkhoffAverage ℝ T h n x‖}
    let E₂ : Set Ω := {x : Ω | ε / 3 ≤ ‖μ[h | MeasurableSpace.invariants T] x‖}
    have hB_sub : B ⊆ N₀ ∪ (E₁ ∪ E₂) := by
      intro x hx
      by_cases hx0 : x ∈ N₀
      · exact Or.inl hx0
      · refine Or.inr (by_contra fun h_not ↦ ?_)
        have hsx : Tendsto (fun n ↦ birkhoffAverage ℝ T (s : Ω → E) n x) atTop (𝓝 (Ψ x)) :=
          not_not.mp fun hn ↦ hx0 (Or.inl hn)
        have hce_x : Φ x - Ψ x = μ[h | MeasurableSpace.invariants T] x :=
          not_ne_iff.mp fun hn ↦ hx0 (Or.inr hn)
        have hnot1 : ∀ n : ℕ, 1 ≤ n → ‖birkhoffAverage ℝ T h n x‖ ≤ ε / 3 := fun n hn1 ↦
          not_lt.mp fun hgt ↦ h_not (Or.inl ⟨n, hn1, hgt⟩)
        have hnot2 : ‖μ[h | MeasurableSpace.invariants T] x‖ < ε / 3 :=
          not_le.mp fun hge ↦ h_not (Or.inr hge)
        have hs_ev : ∀ᶠ n in atTop, ‖birkhoffAverage ℝ T (s : Ω → E) n x - Ψ x‖ < ε / 3 := by
          filter_upwards [hsx.eventually (Metric.ball_mem_nhds (Ψ x) (by positivity : 0 < ε / 3))]
            with n hn
          rwa [← dist_eq_norm]
        have h_ev_lt : ∀ᶠ n in atTop, ‖birkhoffAverage ℝ T f n x - Φ x‖ < ε := by
          filter_upwards [eventually_ge_atTop 1, hs_ev] with n hn1 hsn
          have hf_eq : f = (s : Ω → E) + h := by ext y; simp [h]
          have hAn_f : birkhoffAverage ℝ T f n x =
              birkhoffAverage ℝ T (s : Ω → E) n x + birkhoffAverage ℝ T h n x := by
            rw [hf_eq, birkhoffAverage_add_apply]
          have h_diff : birkhoffAverage ℝ T f n x - Φ x =
              (birkhoffAverage ℝ T (s : Ω → E) n x - Ψ x) + birkhoffAverage ℝ T h n x -
                μ[h | MeasurableSpace.invariants T] x := by
            rw [hAn_f, ← hce_x]; abel
          have hh_n : ‖birkhoffAverage ℝ T h n x‖ ≤ ε / 3 := hnot1 n hn1
          calc ‖birkhoffAverage ℝ T f n x - Φ x‖
              = ‖(birkhoffAverage ℝ T (s : Ω → E) n x - Ψ x) + birkhoffAverage ℝ T h n x -
                  μ[h | MeasurableSpace.invariants T] x‖ := by rw [h_diff]
            _ ≤ ‖(birkhoffAverage ℝ T (s : Ω → E) n x - Ψ x) + birkhoffAverage ℝ T h n x‖ +
                  ‖μ[h | MeasurableSpace.invariants T] x‖ := norm_sub_le _ _
            _ ≤ ‖birkhoffAverage ℝ T (s : Ω → E) n x - Ψ x‖ + ‖birkhoffAverage ℝ T h n x‖ +
                  ‖μ[h | MeasurableSpace.invariants T] x‖ := by
                gcongr; exact norm_add_le _ _
            _ < ε / 3 + ε / 3 + ε / 3 := by linarith
            _ = ε := by ring
        refine (not_frequently.mpr ?_) hx
        filter_upwards [h_ev_lt] with n hn using not_le.mpr hn
    have hE₁_bound : μ.real E₁ ≤ η / 2 := by
      have hw := hT.mul_measureReal_norm_birkhoffAverage_gt_le_integral_norm hh_int
        (c := ε / 3) (by positivity)
      exact le_of_mul_le_mul_left (hw.trans hh_bound.le) (by positivity)
    have hE₂_bound : μ.real E₂ ≤ η / 2 := by
      have hm := mul_measureReal_le_integral_of_nonneg_real (μ := μ)
        (integrable_condExp (m := MeasurableSpace.invariants T) (f := h)).norm
        (fun x ↦ norm_nonneg _) (ε := ε / 3) (by positivity)
      have h_ce_le : ∫ x, ‖μ[h | MeasurableSpace.invariants T] x‖ ∂μ ≤ ∫ x, ‖h x‖ ∂μ :=
        integral_norm_condExp_le h
      exact le_of_mul_le_mul_left (hm.trans (h_ce_le.trans hh_bound.le)) (by positivity)
    have hN₀_real : μ.real N₀ = 0 := by simp [measureReal_def, hN₀_zero]
    calc μ.real B
        ≤ μ.real (N₀ ∪ (E₁ ∪ E₂)) := measureReal_mono hB_sub (h₂ := measure_ne_top μ _)
      _ ≤ μ.real N₀ + μ.real (E₁ ∪ E₂) := measureReal_union_le _ _
      _ ≤ 0 + (μ.real E₁ + μ.real E₂) := by
          rw [hN₀_real]; gcongr; exact measureReal_union_le _ _
      _ ≤ η / 2 + η / 2 := by linarith
      _ = η := by ring
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB_real_zero
  exact hB_real_zero.resolve_right (measure_ne_top μ B)

/-- **Bochner $L^p$ Mean Ergodic Theorem**: for a measure-preserving map $T : \Omega \to \Omega$ on
a finite measure space $(\Omega, \mathcal{F}, \mu)$, an exponent $1 \le p < \infty$, and a
Banach-valued observable $f \in L^p(\mu; E)$, the Birkhoff time averages $A_n^T f$ converge in
$L^p(\mu; E)$ to $\mu[f \mid \mathcal{I}_T]$. -/
theorem MeasurePreserving.tendsto_eLpNorm_bochner_birkhoffAverage_sub_condExp
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) p μ)
      atTop (𝓝 0) := by
  set Φ : Ω → E := μ[f | MeasurableSpace.invariants T]
  have hf_int : Integrable f μ := hf.integrable hp1
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨s, hs_dist, hs_mem⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hpt hε3.ne'
  obtain ⟨C, hC⟩ := s.exists_forall_norm_le
  set M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hs_le_M : ∀ x, ‖s x‖ ≤ M := fun x ↦ (hC x).trans (le_max_left C 0)
  have hs_int : Integrable (s : Ω → E) μ := s.integrable_of_isFiniteMeasure
  set Ψ : Ω → E := μ[(s : Ω → E) | MeasurableSpace.invariants T]
  have hΨ_mem : MemLp Ψ p μ := hs_mem.condExp hp1
  have hbound_mem : MemLp (fun x ↦ M + ‖Ψ x‖) p μ :=
    (memLp_const M).add hΨ_mem.norm
  have hs_conv : Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T (s : Ω → E) n - Ψ) p μ)
      atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt
      (Eventually.of_forall fun n ↦
        aestronglyMeasurable_birkhoffAverage hT s.aestronglyMeasurable n)
      hbound_mem (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (ae_tendsto_birkhoffAverage_condExp_simpleFunc hT s)
    rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le]
    have hAn_le : ‖birkhoffAverage ℝ T (s : Ω → E) n x‖ ≤ M := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa [birkhoffAverage_zero_apply] using hM_nonneg
      · refine (norm_birkhoffAverage_le_birkhoffAverage_norm T (s : Ω → E) n x).trans ?_
        have hsum_le : birkhoffSum T (fun y ↦ ‖s y‖) n x ≤ (n : ℝ) * M := by
          calc birkhoffSum T (fun y ↦ ‖s y‖) n x
              = ∑ k ∈ Finset.range n, ‖s (T^[k] x)‖ := rfl
            _ ≤ ∑ _k ∈ Finset.range n, M := Finset.sum_le_sum fun k _ ↦ hs_le_M (T^[k] x)
            _ = (n : ℝ) * M := by simp
        rw [birkhoffAverage, smul_eq_mul]
        calc (n : ℝ)⁻¹ * birkhoffSum T (fun y ↦ ‖s y‖) n x
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M) := by gcongr
          _ = M := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn0) M
    calc ‖birkhoffAverage ℝ T (s : Ω → E) n x - Ψ x‖
        ≤ ‖birkhoffAverage ℝ T (s : Ω → E) n x‖ + ‖Ψ x‖ := norm_sub_le _ _
      _ ≤ M + ‖Ψ x‖ := by gcongr
      _ ≤ ‖M + ‖Ψ x‖‖ := Real.le_norm_self _
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hs_conv (ε / 3) hε3] with n hn
  let h : Ω → E := f - (s : Ω → E)
  have hh_meas : AEStronglyMeasurable h μ := hf.aestronglyMeasurable.sub s.aestronglyMeasurable
  have h_ce_sub : Φ - Ψ =ᵐ[μ] μ[h | MeasurableSpace.invariants T] :=
    (condExp_sub hf_int hs_int (MeasurableSpace.invariants T)).symm
  have h_split : birkhoffAverage ℝ T f n - Φ =ᵐ[μ]
      (birkhoffAverage ℝ T (s : Ω → E) n - Ψ) +
        (birkhoffAverage ℝ T h n - μ[h | MeasurableSpace.invariants T]) := by
    have hf_eq : f = (s : Ω → E) + h := by ext x; simp [h]
    filter_upwards [h_ce_sub] with x hcex
    simp only [Pi.sub_apply, Pi.add_apply] at hcex ⊢
    have hAn : birkhoffAverage ℝ T f n x =
        birkhoffAverage ℝ T (s : Ω → E) n x + birkhoffAverage ℝ T h n x := by
      rw [hf_eq, birkhoffAverage_add_apply]
    rw [hAn, ← hcex]; abel
  have hAn_h_le : eLpNorm (birkhoffAverage ℝ T h n) p μ ≤ ε / 3 :=
    (eLpNorm_birkhoffAverage_le hT hp1 hh_meas n).trans hs_dist.le
  have hce_h_le : eLpNorm (μ[h | MeasurableSpace.invariants T]) p μ ≤ ε / 3 :=
    (eLpNorm_condExp_le_eLpNorm h hp1).trans hs_dist.le
  calc eLpNorm (birkhoffAverage ℝ T f n - Φ) p μ
      = eLpNorm ((birkhoffAverage ℝ T (s : Ω → E) n - Ψ) +
          (birkhoffAverage ℝ T h n - μ[h | MeasurableSpace.invariants T])) p μ :=
        eLpNorm_congr_ae h_split
    _ ≤ eLpNorm (birkhoffAverage ℝ T (s : Ω → E) n - Ψ) p μ +
          (eLpNorm (birkhoffAverage ℝ T h n) p μ +
            eLpNorm (μ[h | MeasurableSpace.invariants T]) p μ) := by
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_sub_le hp1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- **Bochner $L^1$ Mean Ergodic Theorem**: for a measure-preserving map $T : \Omega \to \Omega$ on
a finite measure space $(\Omega, \mathcal{F}, \mu)$ and a Bochner-integrable observable
$f : \Omega \to E$ valued in a real Banach space $E$,
$\lim_{n \to \infty} \int_\Omega \|A_n^T f(x) - \mu[f \mid \mathcal{I}_T](x)\|\,\mathrm{d}\mu(x)
= 0$. -/
theorem MeasurePreserving.tendsto_integral_norm_birkhoffAverage_sub_condExp
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ x, ‖birkhoffAverage ℝ T f n x -
        μ[f | MeasurableSpace.invariants T] x‖ ∂μ) atTop (𝓝 0) :=
  TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm le_rfl
    (hT.tendsto_eLpNorm_bochner_birkhoffAverage_sub_condExp le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hf))

/-- **Ergodic Collapse of Bochner Conditional Expectation**: for an ergodic transformation
$T : \Omega \to \Omega$ of a finite measure space $(\Omega, \mathcal{F}, \mu)$ and a
Bochner-integrable observable $f : \Omega \to E$ valued in a real Banach space $E$, the conditional
expectation $\mu[f \mid \mathcal{I}_T]$ agrees $\mu$-almost everywhere with the constant space
average $\fint_\Omega f\,\mathrm{d}\mu$. -/
theorem _root_.Ergodic.condExp_invariants_bochner_ae_eq_average
    {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → E} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] Function.const Ω (⨍ x, f x ∂μ) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T) hf
    (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  obtain ⟨hA_meas, hA_inv⟩ := hA
  have hpre : T ⁻¹' A =ᵐ[μ] A := by rw [hA_inv]
  rcases hT.measure_self_or_compl_eq_zero hA_meas.nullMeasurableSet hpre with hA0 | hAc0
  · rw [Measure.restrict_eq_zero.mpr hA0, integral_zero_measure, integral_zero_measure]
  · rcases eq_zero_or_neZero μ with rfl | hμ
    · simp
    · have hA_ae : A ∈ ae μ := by rwa [mem_ae_iff]
      have hrest : μ.restrict A = μ := Measure.restrict_eq_self_of_ae_mem hA_ae
      rw [hrest]; change ∫ _x : Ω, (⨍ y, f y ∂μ) ∂μ = ∫ x, f x ∂μ
      rw [integral_const, average_eq, smul_smul, mul_inv_cancel₀, one_smul]
      rw [Ne, measureReal_def, ENNReal.toReal_eq_zero_iff, not_or]
      exact ⟨NeZero.ne _, measure_ne_top μ univ⟩

/-- **Bochner–Birkhoff Pointwise Ergodic Theorem (Ergodic Finite-Measure Form)**: for an ergodic
transformation $T : \Omega \to \Omega$ of a finite measure space $(\Omega, \mathcal{F}, \mu)$ and a
Bochner-integrable observable $f : \Omega \to E$ valued in a real Banach space $E$, the Birkhoff
time averages $A_n^T f(x)$ converge $\mu$-almost everywhere to the space average
$\fint_\Omega f\,\mathrm{d}\mu$. -/
theorem _root_.Ergodic.ae_tendsto_bochner_birkhoffAverage_average
    {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (⨍ y, f y ∂μ)) := by
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_bochner_birkhoffAverage_condExp hf,
    hT.condExp_invariants_bochner_ae_eq_average hf] with x hx hce
  rwa [hce, Function.const_apply] at hx

/-- **Bochner $L^1$ Mean Ergodic Theorem (Ergodic Finite-Measure Form)**: for an ergodic
transformation $T : \Omega \to \Omega$ of a finite measure space $(\Omega, \mathcal{F}, \mu)$ and a
Bochner-integrable observable $f : \Omega \to E$ valued in a real Banach space $E$,
$\lim_{n \to \infty} \int_\Omega \|A_n^T f(x) - \fint_\Omega f\,\mathrm{d}\mu\|\,\mathrm{d}\mu(x)
= 0$. -/
theorem _root_.Ergodic.tendsto_integral_norm_birkhoffAverage_sub_average
    {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ x, ‖birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ‖ ∂μ) atTop (𝓝 0) := by
  refine (hT.toMeasurePreserving.tendsto_integral_norm_birkhoffAverage_sub_condExp hf).congr
    fun n ↦ integral_congr_ae ?_
  filter_upwards [hT.condExp_invariants_bochner_ae_eq_average hf] with x hce
  rw [hce, Function.const_apply]

end BochnerErgodic

section ProbabilitySpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bochner–Birkhoff Pointwise Ergodic Theorem (Probability-Space Form)**: for an ergodic
transformation $T : \Omega \to \Omega$ of a probability space $(\Omega, \mathcal{F}, \mu)$ and a
Bochner-integrable observable $f : \Omega \to E$ valued in a real Banach space $E$, the Birkhoff
time averages $A_n^T f(x)$ converge $\mu$-almost everywhere to $\int_\Omega f\,\mathrm{d}\mu$. -/
theorem _root_.Ergodic.ae_tendsto_bochner_birkhoffAverage_integral
    {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  simpa only [average_eq_integral] using hT.ae_tendsto_bochner_birkhoffAverage_average hf

/-- **Bochner $L^1$ Mean Ergodic Theorem (Probability-Space Form)**: for an ergodic transformation
$T : \Omega \to \Omega$ of a probability space $(\Omega, \mathcal{F}, \mu)$ and a
Bochner-integrable observable $f : \Omega \to E$ valued in a real Banach space $E$,
$\lim_{n \to \infty} \int_\Omega \|A_n^T f(x) - \int_\Omega f\,\mathrm{d}\mu\|\,\mathrm{d}\mu(x)
= 0$. -/
theorem _root_.Ergodic.tendsto_integral_norm_birkhoffAverage_sub_integral
    {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ x, ‖birkhoffAverage ℝ T f n x - ∫ y, f y ∂μ‖ ∂μ) atTop (𝓝 0) := by
  simpa only [average_eq_integral] using hT.tendsto_integral_norm_birkhoffAverage_sub_average hf

end ProbabilitySpace

section EuclideanWitnesses

/-- The uniform probability measure $\mu = \frac{1}{2}(\delta_0 + \delta_1)$ on the two-element
discrete space `Fin 2`. -/
noncomputable def uniformFinTwoMeasure : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

/-- Definitional expansion of `MeasureTheory.uniformFinTwoMeasure`. -/
lemma uniformFinTwoMeasure_def :
    uniformFinTwoMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) :=
  rfl

/-- `MeasureTheory.uniformFinTwoMeasure` is a probability measure on `Fin 2`. -/
scoped instance instIsProbabilityMeasureUniformFinTwoMeasure :
    IsProbabilityMeasure uniformFinTwoMeasure where
  measure_univ := by
    rw [uniformFinTwoMeasure_def, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- Each singleton `{i}` in `Fin 2` has `MeasureTheory.uniformFinTwoMeasure`-measure `1 / 2`. -/
@[simp, grind =]
lemma uniformFinTwoMeasure_singleton (i : Fin 2) :
    uniformFinTwoMeasure {i} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformFinTwoMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton i),
    Measure.dirac_apply' _ (MeasurableSet.singleton i)]
  fin_cases i <;> simp

/-- Each singleton `{i}` in `Fin 2` has real-valued `MeasureTheory.uniformFinTwoMeasure`-measure
`1 / 2`. -/
@[simp, grind =]
lemma measureReal_uniformFinTwoMeasure_singleton (i : Fin 2) :
    uniformFinTwoMeasure.real {i} = 2⁻¹ := by
  simp [measureReal_def]

/-- The two-dimensional Euclidean basis observable $v : \mathrm{Fin}\,2 \to \mathbb{R}^2$ sending
$0 \mapsto (1, 0)$ and $1 \mapsto (0, 1)$. -/
noncomputable def bochnerFinTwoObs (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]

/-- Definitional expansion of `MeasureTheory.bochnerFinTwoObs`. -/
lemma bochnerFinTwoObs_def (i : Fin 2) :
    bochnerFinTwoObs i =
      if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1] :=
  rfl

/-- Evaluation of `MeasureTheory.bochnerFinTwoObs` at `0 : Fin 2` yields `(1, 0)`. -/
@[simp, grind =]
lemma bochnerFinTwoObs_zero :
    bochnerFinTwoObs 0 = WithLp.toLp 2 ![1, 0] :=
  rfl

/-- Evaluation of `MeasureTheory.bochnerFinTwoObs` at `1 : Fin 2` yields `(0, 1)`. -/
@[simp, grind =]
lemma bochnerFinTwoObs_one :
    bochnerFinTwoObs 1 = WithLp.toLp 2 ![0, 1] :=
  rfl

/-- The two-dimensional Euclidean observable `bochnerFinTwoObs` separates $0$ and $1$ in `Fin 2`. -/
theorem bochnerFinTwoObs_zero_ne_one :
    bochnerFinTwoObs 0 ≠ bochnerFinTwoObs 1 := by
  intro h
  have h0 : (bochnerFinTwoObs 0).ofLp 0 = (bochnerFinTwoObs 1).ofLp 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  norm_num [bochnerFinTwoObs] at h0

/-- The involution $T(x) = 1 - x$ on `Fin 2` preserves `uniformFinTwoMeasure`. -/
theorem measurePreserving_swap_uniformFinTwoMeasure :
    MeasurePreserving (fun x : Fin 2 ↦ 1 - x) uniformFinTwoMeasure uniformFinTwoMeasure := by
  refine ⟨measurable_of_countable _, ?_⟩
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton i),
    uniformFinTwoMeasure_singleton]
  have hpre : (fun x : Fin 2 ↦ 1 - x) ⁻¹' {i} = {1 - i} := by
    ext x; fin_cases i <;> fin_cases x <;> simp
  rw [hpre, uniformFinTwoMeasure_singleton]

/-- The involution $T(x) = 1 - x$ on `Fin 2` is ergodic with respect to `uniformFinTwoMeasure`. -/
theorem ergodic_swap_uniformFinTwoMeasure :
    Ergodic (fun x : Fin 2 ↦ 1 - x) uniformFinTwoMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_swap_uniformFinTwoMeasure fun s _ hs ↦ ?_
  by_cases h0 : (0 : Fin 2) ∈ s
  · have h1 : (1 : Fin 2) ∈ s := by
      have hpre : (1 : Fin 2) ∈ (fun x : Fin 2 ↦ 1 - x) ⁻¹' s := by simpa using h0
      rwa [hs] at hpre
    refine eventuallyEmptyOrUniv_iff.mpr (Or.inl (Eventually.of_forall fun i ↦ ?_))
    fin_cases i
    · exact h0
    · exact h1
  · have h1 : (1 : Fin 2) ∉ s := by
      intro h1
      have hpre : (0 : Fin 2) ∈ (fun x : Fin 2 ↦ 1 - x) ⁻¹' s := by simpa using h1
      rw [hs] at hpre
      exact h0 hpre
    refine eventuallyEmptyOrUniv_iff.mpr (Or.inr (Eventually.of_forall fun i ↦ ?_))
    fin_cases i
    · exact h0
    · exact h1

/-- The Bochner integral of `bochnerFinTwoObs` against `uniformFinTwoMeasure` equals
$(1/2, 1/2) \in \mathbb{R}^2$. -/
theorem integral_bochnerFinTwoObs_uniformFinTwoMeasure :
    ∫ x, bochnerFinTwoObs x ∂uniformFinTwoMeasure = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  rw [uniformFinTwoMeasure_def, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, bochnerFinTwoObs_zero, bochnerFinTwoObs_one]
  ext j
  fin_cases j <;> norm_num

private lemma iterate_two_mul_finTwo_swap (m : ℕ) (x : Fin 2) :
    ((fun y : Fin 2 ↦ 1 - y)^[2 * m]) x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : ((fun y : Fin 2 ↦ 1 - y)^[2]) x = x := by
      fin_cases x <;> rfl
    rw [Nat.mul_succ, Function.iterate_add_apply, h2, ih]

private lemma birkhoffSum_swap_bochnerFinTwoObs_even (m : ℕ) (x : Fin 2) :
    birkhoffSum (fun y : Fin 2 ↦ 1 - y) bochnerFinTwoObs (2 * m) x =
      WithLp.toLp 2 ![(m : ℝ), (m : ℝ)] := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, birkhoffSum_zero_apply]
    ext j; fin_cases j <;> simp
  | succ m ih =>
    rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih, iterate_two_mul_finTwo_swap m x,
      birkhoffSum_succ_apply, birkhoffSum_one_apply, Function.iterate_one]
    fin_cases x <;> (ext j; fin_cases j <;> simp)

/-- Under the ergodic swap $T(x) = 1 - x$ on `Fin 2`, the Birkhoff time averages of
`bochnerFinTwoObs` converge at every $x \in \mathrm{Fin}\,2$ to
$(1/2, 1/2) = \int v\,\mathrm{d}\mu$. -/
theorem tendsto_birkhoffAverage_swap_bochnerFinTwoObs (x : Fin 2) :
    Tendsto (fun n ↦ birkhoffAverage ℝ (fun y : Fin 2 ↦ 1 - y) bochnerFinTwoObs n x)
      atTop (𝓝 (WithLp.toLp 2 ![1 / 2, 1 / 2])) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖birkhoffAverage ℝ (fun y : Fin 2 ↦ 1 - y) bochnerFinTwoObs n x -
        WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ≤ 1 / (n : ℝ) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have h_eq : birkhoffAverage ℝ (fun y : Fin 2 ↦ 1 - y) bochnerFinTwoObs (2 * m) x =
          WithLp.toLp 2 ![1 / 2, 1 / 2] := by
        rw [birkhoffAverage, birkhoffSum_swap_bochnerFinTwoObs_even m x]
        ext j; fin_cases j <;> (simp; field_simp [hm_pos.ne'])
      rw [h_eq, sub_self, norm_zero]
      positivity
    · rw [birkhoffAverage, birkhoffSum_succ_apply, birkhoffSum_swap_bochnerFinTwoObs_even m x,
        iterate_two_mul_finTwo_swap m x]
      have hdiff : ((2 * m + 1 : ℕ) : ℝ)⁻¹ •
          (WithLp.toLp 2 ![(m : ℝ), (m : ℝ)] + bochnerFinTwoObs x) -
            WithLp.toLp 2 ![1 / 2, 1 / 2] =
          ((2 * m + 1 : ℕ) : ℝ)⁻¹ •
            (bochnerFinTwoObs x - WithLp.toLp 2 ![1 / 2, 1 / 2]) := by
        fin_cases x <;>
          (ext j; fin_cases j <;> (simp; field_simp [hn_ne]; ring))
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv_norm : ‖bochnerFinTwoObs x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ≤ 1 := by
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
        fin_cases x <;> norm_num [Fin.sum_univ_two]
      calc ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ‖bochnerFinTwoObs x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖
          ≤ ((2 * m + 1 : ℕ) : ℝ)⁻¹ * 1 := by gcongr
        _ = 1 / ((2 * m + 1 : ℕ) : ℝ) := by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono hbound) ?_
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- The identity map $\mathrm{id} : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$ is not ergodic with
respect to `uniformFinTwoMeasure`. -/
theorem not_ergodic_id_uniformFinTwoMeasure :
    ¬ Ergodic (id : Fin 2 → Fin 2) uniformFinTwoMeasure := by
  intro herg
  have h01 :=
    herg.prob_eq_zero_or_one (MeasurableSet.singleton (0 : Fin 2)).nullMeasurableSet
      (by rfl)
  rw [uniformFinTwoMeasure_singleton] at h01
  rcases h01 with h0 | h1
  · exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
  · have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 * 1 := congrArg (2 * ·) h1
    rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h2
    norm_num at h2

/-- Under the identity map $\mathrm{id} : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$, each positive-length
Birkhoff time average of `bochnerFinTwoObs` equals `bochnerFinTwoObs` pointwise. -/
theorem birkhoffAverage_id_bochnerFinTwoObs {n : ℕ} (hn : 1 ≤ n) (x : Fin 2) :
    birkhoffAverage ℝ (id : Fin 2 → Fin 2) bochnerFinTwoObs n x = bochnerFinTwoObs x :=
  (Function.isFixedPt_id x).birkhoffAverage_eq ℝ bochnerFinTwoObs
    (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn))

/-- Under the non-ergodic identity map $\mathrm{id} : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$, the
Birkhoff time averages of `bochnerFinTwoObs` at $x$ converge to the non-constant observable value
`bochnerFinTwoObs x`. -/
theorem tendsto_birkhoffAverage_id_bochnerFinTwoObs (x : Fin 2) :
    Tendsto (fun n ↦ birkhoffAverage ℝ (id : Fin 2 → Fin 2) bochnerFinTwoObs n x)
      atTop (𝓝 (bochnerFinTwoObs x)) :=
  (Function.isFixedPt_id x).tendsto_birkhoffAverage ℝ bochnerFinTwoObs

end EuclideanWitnesses

end MeasureTheory
