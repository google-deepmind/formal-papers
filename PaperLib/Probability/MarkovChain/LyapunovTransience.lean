module

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovChain.PotentialTheory

import PaperLib.Probability.MarkovChain.FosterDrift
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication

/-!
# Foster–Lyapunov Transience Criteria

Classical Lyapunov drift criteria for transience of irreducible discrete-time Markov chains on
countable state spaces (Foster 1953; Mertens–Samuel-Cahn–Zamir 1978; Fayolle–Malyshev–Menshikov
1995).

Starting from the minimal exterior Dirichlet characterization of entrance hitting probabilities, we
prove the extended nonnegative superharmonic transience criterion
(`isTransient_of_lyapunov_ennreal`) and the bounded real supermartingale transience criteria
(`isTransient_of_lyapunov_bounded` and `isTransient_of_lyapunov_bounded_finite`). Combining
Bernstein's quadratic exponential upper bound (`Real.exp_le_one_add_add_sq_div_of_le`) with
exponential tilting `x ↦ e ^ (-α * f x)` yields the Fayolle–Malyshev–Menshikov bounded-jump
positive-drift transience criteria (`isTransient_of_fayolle_lyapunov` and
`isTransient_of_fayolle_lyapunov_finite`). Finally, we apply `isTransient_of_fayolle_lyapunov` to
the biased nearest-neighbor integer walk (`p = 2 / 3`) and positive-recurrent Markov chain on `ℕ`
showing that the boundary-dominance hypothesis `∃ k, ∀ a ∈ A, f a < f k` cannot be omitted.

## Main declarations

* `ProbabilityTheory.Kernel.isTransient_of_lyapunov_ennreal`,
  `ProbabilityTheory.Kernel.isTransient_of_lyapunov_bounded`,
  `ProbabilityTheory.Kernel.isTransient_of_lyapunov_bounded_finite`: exterior superharmonic and
  bounded real supermartingale transience criteria.
* `ProbabilityTheory.Kernel.isTransient_of_fayolle_lyapunov`,
  `ProbabilityTheory.Kernel.isTransient_of_fayolle_lyapunov_finite`: Fayolle–Malyshev–Menshikov
  bounded-jump positive-drift transience criteria.
* `ProbabilityTheory.Kernel.isTransient_integerWalk_two_thirds_of_fayolle`,
  `ProbabilityTheory.Kernel.exists_isPositiveRecurrent_fayolle_without_exceeding_set`: concrete
  application to the biased walk on `ℤ` and boundary-dominance sharpness witness on `ℕ`.

## References

* Dan Andrei Tudor, *A Transience Criterion for Uniformly Bounded Markov Chains with
  Asymptotically Zero Mean Drift*, arXiv:2510.03937 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory

namespace Kernel

section Criteria

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma summable_and_tsum_real_singleton [Countable S] (μ : Measure S)
    [IsProbabilityMeasure μ] :
    Summable (fun y : S ↦ μ.real {y}) ∧ ∑' y : S, μ.real {y} = 1 := by
  have h1 : ∑' y : S, μ {y} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ENNReal.ofReal_eq_one.mp <| by
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun y ↦ μ.real {y})
      (fun _ ↦ ENNReal.toReal_nonneg) hs]
    exact (tsum_congr fun y ↦ by
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ {y})]).trans h1⟩

/-- **Exterior superharmonic transience criterion (`ℝ≥0∞`-valued).** For an irreducible Markov
kernel `κ` on a state space with measurable singletons, if `v : S → ℝ≥0∞` has nonpositive drift
`κ.transitionOp v x ≤ v x` outside a nonempty set `A ⊆ S` and satisfies `v k < c ≤ v a` for all
`a ∈ A` at some state `k : S` and finite threshold `c ≠ ∞`, then every state `x₀ : S` is transient
for `κ`. -/
theorem isTransient_of_lyapunov_ennreal
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {A : Set S} (hAne : A.Nonempty) {v : S → ℝ≥0∞}
    (hdrift : ∀ x, x ∉ A → κ.transitionOp v x ≤ v x)
    {k : S} {c : ℝ≥0∞} (hc_top : c ≠ ∞)
    (hk_lt : v k < c) (hA_ge : ∀ a ∈ A, c ≤ v a) (x₀ : S) :
    κ.IsTransient x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have : DiscreteMeasurableSpace S := ⟨fun s ↦ s.to_countable.measurableSet⟩
  have hA_meas : MeasurableSet A := A.to_countable.measurableSet
  have hc0 : c ≠ 0 := (zero_le.trans_lt hk_lt).ne'
  let w : S → ℝ≥0∞ := c⁻¹ • v
  have hwA : ∀ a ∈ A, 1 ≤ w a := fun a ha ↦ by
    dsimp only [w, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.inv_mul_cancel hc0 hc_top]
    exact mul_le_mul_right (hA_ge a ha) c⁻¹
  have hw_sub : ∀ x ∉ A, κ.transitionOp w x ≤ w x := fun x hx ↦ by
    have hsmul := congrFun (κ.transitionOp_smul c⁻¹ (u := v) Measurable.of_discrete) x
    rw [hsmul]
    exact mul_le_mul_right (hdrift x hx) c⁻¹
  have hprob_le : κ.entranceProb A k ≤ w k :=
    κ.entranceProb_le_of_exterior_dirichlet hA_meas hwA hw_sub k
  have hwk_lt : w k < 1 := by
    dsimp only [w, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.inv_mul_cancel hc0 hc_top]
    exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hc_top)
      (ENNReal.inv_ne_top.mpr hc0) hk_lt
  have hprob_lt : κ.entranceProb A k < 1 := hprob_le.trans_lt hwk_lt
  obtain ⟨a₀, ha₀⟩ := hAne
  rw [isTransient_iff]
  intro hx₀
  have hae_a₀ := hx₀.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac k) a₀
  have hae_A : ∀ᵐ ω ∂markovChainLaw (Measure.dirac k) κ,
      Function.hittingAfter ω A 0 ≠ ⊤ := by
    filter_upwards [hae_a₀] with ω hω htop
    apply hω
    rw [Function.hittingAfter_eq_top_iff] at htop ⊢
    intro j hj hmem
    exact htop j hj ((Set.mem_singleton_iff.mp hmem) ▸ ha₀)
  have hprob_eq_one : κ.entranceProb A k = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top hA_meas 0)).mp
      (ae_iff.mp hae_A)
  exact hprob_lt.ne hprob_eq_one

/-- **Bounded real supermartingale transience criterion (Foster; Mertens–Samuel-Cahn–Zamir).** For
an irreducible Markov kernel `κ` on a state space with measurable singletons, if a bounded function
`f : S → ℝ` has nonpositive expected increment outside a nonempty set `A ⊆ S` and satisfies
`f k < m ≤ f a` for all `a ∈ A` at some `k : S` and `m : ℝ`, then every state `x₀ : S` is
transient for `κ`. -/
theorem isTransient_of_lyapunov_bounded
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {A : Set S} (hAne : A.Nonempty) {f : S → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hdrift : ∀ x, x ∉ A → ∑' y, (κ x).real {y} * (f y - f x) ≤ 0)
    {k : S} {m : ℝ} (hk_lt : f k < m) (hA_ge : ∀ a ∈ A, m ≤ f a) (x₀ : S) :
    κ.IsTransient x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  obtain ⟨B, hB⟩ := hbdd
  have hB0 : 0 ≤ B := (abs_nonneg (f k)).trans (hB k)
  have hfB_nonneg : ∀ x, 0 ≤ f x + B := fun x ↦ by linarith [(abs_le.mp (hB x)).1]
  let v : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x + B)
  let c : ℝ≥0∞ := ENNReal.ofReal (m + B)
  have hvk_lt : v k < c :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [hfB_nonneg k])).mpr (by linarith)
  have hvA_ge : ∀ a ∈ A, c ≤ v a := fun a ha ↦
    ENNReal.ofReal_le_ofReal (by linarith [hA_ge a ha])
  refine κ.isTransient_of_lyapunov_ennreal hAne (fun x hx ↦ ?_) ENNReal.ofReal_ne_top hvk_lt
    hvA_ge x₀
  obtain ⟨hsp, hp1⟩ := summable_and_tsum_real_singleton (κ x)
  have hs_diff : Summable fun y ↦ (κ x).real {y} * (f y - f x) :=
    Summable.of_norm_bounded (hsp.mul_right (2 * B)) fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by linarith [abs_sub (f y) (f x), hB y, hB x]) measureReal_nonneg
  have hs_const : Summable fun y ↦ (κ x).real {y} * (f x + B) := hsp.mul_right (f x + B)
  have hs_v : Summable fun y ↦ (κ x).real {y} * (f y + B) := by
    refine (hs_diff.add hs_const).congr fun y ↦ ?_
    ring
  have htsum_le : ∑' y, (κ x).real {y} * (f y + B) ≤ f x + B := by
    have heq : (fun y ↦ (κ x).real {y} * (f y + B)) =
        fun y ↦ (κ x).real {y} * (f y - f x) + (κ x).real {y} * (f x + B) :=
      funext fun _ ↦ by ring
    rw [heq, hs_diff.tsum_add hs_const, tsum_mul_right, hp1, one_mul]
    linarith [hdrift x hx]
  have hP_eq : κ.transitionOp v x = ENNReal.ofReal (∑' y, (κ x).real {y} * (f y + B)) := by
    rw [transitionOp_apply, lintegral_countable']
    have hterm : ∀ y : S, v y * κ x {y} = ENNReal.ofReal ((κ x).real {y} * (f y + B)) := fun y ↦ by
      dsimp only [v]
      rw [mul_comm, Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (f := fun y ↦ (κ x).real {y} * (f y + B))
      (fun y ↦ mul_nonneg measureReal_nonneg (hfB_nonneg y)) hs_v).symm
  rw [hP_eq]
  exact ENNReal.ofReal_le_ofReal htsum_le

/-- **Finite-boundary specialization of `isTransient_of_lyapunov_bounded`.** When `A ⊆ S` is finite
and nonempty, `∀ a ∈ A, f k < f a` suffices to separate `f k` strictly below `f` on `A`. -/
theorem isTransient_of_lyapunov_bounded_finite
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {A : Set S} (hA : A.Finite) (hAne : A.Nonempty) {f : S → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hdrift : ∀ x, x ∉ A → ∑' y, (κ x).real {y} * (f y - f x) ≤ 0)
    {k : S} (hlt : ∀ a ∈ A, f k < f a) (x₀ : S) :
    κ.IsTransient x₀ := by
  obtain ⟨a_min, ha_min_mem, ha_min_le⟩ :=
    Finset.exists_min_image hA.toFinset f (hA.toFinset_nonempty.mpr hAne)
  exact κ.isTransient_of_lyapunov_bounded hAne hbdd hdrift
    (hlt a_min (hA.mem_toFinset.mp ha_min_mem))
    (fun a ha ↦ ha_min_le a (hA.mem_toFinset.mpr ha)) x₀

/-- **Fayolle–Malyshev–Menshikov bounded-jump positive-drift transience criterion.** For an
irreducible Markov kernel `κ` on a state space with measurable singletons, suppose `f : S → ℝ` is
nonnegative, has uniformly positive drift `≥ ε > 0` and bounded jumps `≤ d` (`d > 0`) outside a
nonempty set `A ⊆ S`, and satisfies `f a ≤ M < f k` for all `a ∈ A` at some `k : S` and `M : ℝ`.
Then every state `x₀ : S` is transient for `κ`. -/
theorem isTransient_of_fayolle_lyapunov
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {A : Set S} (hAne : A.Nonempty) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {f : S → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hdrift : ∀ x, x ∉ A → ε ≤ ∑' y, (κ x).real {y} * (f y - f x))
    (hjump : ∀ x, x ∉ A → ∀ y, d < |f x - f y| → (κ x).real {y} = 0)
    {k : S} {M : ℝ} (hA_le : ∀ a ∈ A, f a ≤ M) (hk_gt : M < f k) (x₀ : S) :
    κ.IsTransient x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  let α : ℝ := min (1 / (2 * d)) (ε / d ^ 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hαd : α * d ≤ 1 / 2 := by
    calc α * d ≤ (1 / (2 * d)) * d := mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le
      _ = 1 / 2 := by field_simp [hd.ne']
  have hαd2 : α * d ^ 2 ≤ ε := by
    calc α * d ^ 2 ≤ (ε / d ^ 2) * d ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg d)
      _ = ε := div_mul_cancel₀ ε (pow_ne_zero 2 hd.ne')
  let g : S → ℝ := fun x ↦ Real.exp (-α * f x)
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hf x])
  let m : ℝ := Real.exp (-α * M)
  have hgk_lt : g k < m := Real.exp_lt_exp.mpr (by nlinarith)
  have hgA_ge : ∀ a ∈ A, m ≤ g a := fun a ha ↦ Real.exp_le_exp.mpr (by nlinarith [hA_le a ha])
  refine κ.isTransient_of_lyapunov_bounded hAne ⟨1, hg_bdd⟩ (fun x hx ↦ ?_) hgk_lt hgA_ge x₀
  obtain ⟨hsp, hp1⟩ := summable_and_tsum_real_singleton (κ x)
  have hs_g : Summable fun y ↦ (κ x).real {y} * (g y - g x) :=
    Summable.of_norm_bounded (hsp.mul_right 2) fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by linarith [abs_sub (g y) (g x), hg_bdd y, hg_bdd x]) measureReal_nonneg
  have hs_f : Summable fun y ↦ (κ x).real {y} * (f y - f x) :=
    Summable.of_norm_bounded (hsp.mul_right d) fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      rcases le_or_gt |f x - f y| d with hle | hgt
      · rw [abs_sub_comm] at hle
        exact mul_le_mul_of_nonneg_left hle measureReal_nonneg
      · rw [hjump x hx y hgt, zero_mul, zero_mul]
  have hs_rhs : Summable fun y ↦
      g x * (-α * ((κ x).real {y} * (f y - f x)) + α ^ 2 * d ^ 2 * (κ x).real {y}) :=
    ((hs_f.mul_left (-α)).add (hsp.mul_left (α ^ 2 * d ^ 2))).mul_left (g x)
  have hpt : ∀ y : S, (κ x).real {y} * (g y - g x) ≤
      g x * (-α * ((κ x).real {y} * (f y - f x)) + α ^ 2 * d ^ 2 * (κ x).real {y}) := fun y ↦ by
    rcases le_or_gt |f x - f y| d with hle | hgt
    · have hu_le : α * (f x - f y) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle) hα_pos.le).trans hαd
      have hexp_le :
          Real.exp (α * (f x - f y)) ≤ 1 + α * (f x - f y) + (α * (f x - f y)) ^ 2 := by
        have h := Real.exp_le_one_add_add_sq_div_of_le (x := α * (f x - f y)) (c := 3 / 2)
          (by linarith) (by norm_num) (by norm_num)
        norm_num at h
        exact h
      have hgy_sub : g y - g x = g x * (Real.exp (α * (f x - f y)) - 1) := by
        dsimp only [g]
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have hsq_le : (f x - f y) ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hd])
      have hquad : Real.exp (α * (f x - f y)) - 1 ≤ -α * (f y - f x) + α ^ 2 * d ^ 2 := by
        calc Real.exp (α * (f x - f y)) - 1
            ≤ α * (f x - f y) + (α * (f x - f y)) ^ 2 := by linarith
          _ = -α * (f y - f x) + α ^ 2 * (f x - f y) ^ 2 := by ring
          _ ≤ -α * (f y - f x) + α ^ 2 * d ^ 2 := by nlinarith [sq_nonneg α]
      have hgx_nn : 0 ≤ g x := (Real.exp_pos _).le
      have hp_nn : 0 ≤ (κ x).real {y} := ENNReal.toReal_nonneg
      calc (κ x).real {y} * (g y - g x)
          = (κ x).real {y} * (g x * (Real.exp (α * (f x - f y)) - 1)) := by rw [hgy_sub]
        _ ≤ (κ x).real {y} * (g x * (-α * (f y - f x) + α ^ 2 * d ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad hgx_nn) hp_nn
        _ = g x * (-α * ((κ x).real {y} * (f y - f x)) + α ^ 2 * d ^ 2 * (κ x).real {y}) := by
            ring
    · rw [hjump x hx y hgt]; ring_nf; exact le_rfl
  calc ∑' y, (κ x).real {y} * (g y - g x)
      ≤ ∑' y, g x * (-α * ((κ x).real {y} * (f y - f x)) + α ^ 2 * d ^ 2 * (κ x).real {y}) :=
        hs_g.tsum_le_tsum hpt hs_rhs
    _ = g x * (-α * (∑' y, (κ x).real {y} * (f y - f x)) +
          α ^ 2 * d ^ 2 * ∑' y, (κ x).real {y}) := by
        rw [tsum_mul_left, (hs_f.mul_left (-α)).tsum_add (hsp.mul_left (α ^ 2 * d ^ 2)),
          tsum_mul_left, tsum_mul_left]
    _ = g x * (-α * (∑' y, (κ x).real {y} * (f y - f x)) + α ^ 2 * d ^ 2) := by
        rw [hp1, mul_one]
    _ ≤ g x * (-α * ε + α ^ 2 * d ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        nlinarith [hdrift x hx]
    _ = g x * α * (α * d ^ 2 - ε) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le hα_pos.le) (by linarith)

/-- **Finite-boundary specialization of `isTransient_of_fayolle_lyapunov`.** When `A ⊆ S` is finite
and nonempty, `∀ a ∈ A, f a < f k` suffices to dominate `f` on `A`. -/
theorem isTransient_of_fayolle_lyapunov_finite
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {A : Set S} (hA : A.Finite) (hAne : A.Nonempty) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {f : S → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hdrift : ∀ x, x ∉ A → ε ≤ ∑' y, (κ x).real {y} * (f y - f x))
    (hjump : ∀ x, x ∉ A → ∀ y, d < |f x - f y| → (κ x).real {y} = 0)
    {k : S} (hlt : ∀ a ∈ A, f a < f k) (x₀ : S) :
    κ.IsTransient x₀ := by
  obtain ⟨a_max, ha_max_mem, ha_max_ge⟩ :=
    Finset.exists_max_image hA.toFinset f (hA.toFinset_nonempty.mpr hAne)
  exact κ.isTransient_of_fayolle_lyapunov hAne hε hd hf hdrift hjump
    (fun a ha ↦ ha_max_ge a (hA.mem_toFinset.mpr ha))
    (hlt a_max (hA.mem_toFinset.mp ha_max_mem)) x₀

end Criteria

/-! ### Concrete application on `ℤ` and boundary-dominance sharpness witness on `ℕ` -/

section Witnesses

/-- **Concrete application on `ℤ` (`p = 2 / 3`):** applying `isTransient_of_fayolle_lyapunov` with
infinite boundary set `A = {z : ℤ | z ≤ 0}`, `M = 0`, `k = 1`, `f z = max (z : ℝ) 0`, `ε = 1 / 3`,
and `d = 1` proves transience of every state of the biased nearest-neighbor integer walk. -/
theorem isTransient_integerWalk_two_thirds_of_fayolle (z : ℤ) :
    (TauCeti.Probability.integerWalk ⟨2 / 3, by constructor <;> norm_num⟩).IsTransient z := by
  let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have : (integerWalk p).IsIrreducible Measure.count :=
    (integerWalk_isIrreducible_iff p).2 ⟨by norm_num [p], by norm_num [p]⟩
  let A : Set ℤ := {x : ℤ | x ≤ 0}
  let f : ℤ → ℝ := fun x ↦ max (x : ℝ) 0
  have hzero_outside (x y : ℤ) (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) :
      (integerWalk p x).real {y} = 0 := by
    rw [Measure.real_def, integerWalk_apply, bernoulliMeasure_def, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ (measurableSet_singleton y),
      Measure.dirac_apply' _ (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h1.symm),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h2.symm),
      smul_zero, smul_zero, add_zero, ENNReal.toReal_zero]
  refine (integerWalk p).isTransient_of_fayolle_lyapunov (A := A) ⟨0, show (0 : ℤ) ≤ 0 from le_rfl⟩
    (ε := 1 / 3) (d := 1) (by norm_num) (by norm_num) (f := f) (fun _ ↦ le_max_right _ _)
    (fun x hx ↦ ?_) (fun x hx y hgt ↦ ?_) (k := 1) (M := 0)
    (fun a ha ↦ max_le (by exact_mod_cast ha) le_rfl)
    (by simp [f]) z
  · have hx1 : 1 ≤ x := by
      change ¬ x ≤ 0 at hx
      omega
    rw [tsum_eq_sum (s := ({x + 1, x - 1} : Finset ℤ)) fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [hzero_outside x y hy.1 hy.2, zero_mul]]
    rw [Finset.sum_pair (by omega : x + 1 ≠ x - 1)]
    have hp1 : (integerWalk p x).real {x + 1} = 2 / 3 := by
      rw [Measure.real_def, integerWalk_apply_add_one]
      have hp_val : (p : ℝ) = 2 / 3 := rfl
      rw [hp_val, ENNReal.toReal_ofReal (by norm_num)]
    have hp2 : (integerWalk p x).real {x - 1} = 1 / 3 := by
      rw [Measure.real_def, integerWalk_apply_sub_one]
      have hp_val : (1 : ℝ) - (p : ℝ) = 1 / 3 := by norm_num [p]
      rw [hp_val, ENNReal.toReal_ofReal (by norm_num)]
    have hfx : f x = (x : ℝ) := max_eq_left (by exact_mod_cast (by omega : 0 ≤ x))
    have hfx_add : f (x + 1) = (x : ℝ) + 1 := by
      dsimp only [f]
      rw [max_eq_left (by exact_mod_cast (by omega : 0 ≤ x + 1))]
      push_cast; ring
    have hfx_sub : f (x - 1) = (x : ℝ) - 1 := by
      dsimp only [f]
      rw [max_eq_left (by exact_mod_cast (by omega : 0 ≤ x - 1))]
      push_cast; ring
    rw [hp1, hp2, hfx, hfx_add, hfx_sub]
    norm_num
  · have hx1 : 1 ≤ x := by
      change ¬ x ≤ 0 at hx
      omega
    refine hzero_outside x y (fun hy1 ↦ ?_) (fun hy2 ↦ ?_)
    · subst hy1
      have hfx : f x = (x : ℝ) := max_eq_left (by exact_mod_cast (by omega : 0 ≤ x))
      have hfx_add : f (x + 1) = (x : ℝ) + 1 := by
        dsimp only [f]
        rw [max_eq_left (by exact_mod_cast (by omega : 0 ≤ x + 1))]
        push_cast; ring
      rw [hfx, hfx_add, show (x : ℝ) - ((x : ℝ) + 1) = -1 by ring] at hgt
      norm_num at hgt
    · subst hy2
      have hfx : f x = (x : ℝ) := max_eq_left (by exact_mod_cast (by omega : 0 ≤ x))
      have hfx_sub : f (x - 1) = (x : ℝ) - 1 := by
        dsimp only [f]
        rw [max_eq_left (by exact_mod_cast (by omega : 0 ≤ x - 1))]
        push_cast; ring
      rw [hfx, hfx_sub, show (x : ℝ) - ((x : ℝ) - 1) = 1 by ring] at hgt
      norm_num at hgt

private noncomputable def fayolleCounterexampleKernel : Kernel ℕ ℕ where
  toFun
    | 0 => Measure.sum fun j : ℕ ↦ (1 / 2 ^ (j + 1) : ℝ≥0∞) • Measure.dirac (j + 1)
    | i + 1 => (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (i + 2)
  measurable' := measurable_of_countable _

@[simp]
private lemma fayolleCounterexampleKernel_zero :
    fayolleCounterexampleKernel 0 =
      Measure.sum fun j : ℕ ↦ (1 / 2 ^ (j + 1) : ℝ≥0∞) • Measure.dirac (j + 1) := rfl

@[simp]
private lemma fayolleCounterexampleKernel_succ (i : ℕ) :
    fayolleCounterexampleKernel (i + 1) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (i + 2) := rfl

private lemma tsum_geometric_two_succ : ∑' j : ℕ, (1 / 2 ^ (j + 1) : ℝ≥0∞) = 1 := by
  have hterm : ∀ j : ℕ, (1 / 2 ^ (j + 1) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ j := fun j ↦ by
    rw [one_div, ENNReal.inv_pow, pow_succ']
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    nth_rw 1 [← ENNReal.add_halves 1]
    simp only [one_div]
    exact ENNReal.add_sub_cancel_right (by norm_num)
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma isMarkovKernel_fayolleCounterexampleKernel :
    IsMarkovKernel fayolleCounterexampleKernel := by
  refine ⟨fun n ↦ ⟨?_⟩⟩
  cases n with
  | zero =>
    rw [fayolleCounterexampleKernel_zero, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact tsum_geometric_two_succ
  | succ i =>
    rw [fayolleCounterexampleKernel_succ]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1

private lemma isIrreducible_fayolleCounterexampleKernel :
    fayolleCounterexampleKernel.IsIrreducible Measure.count := by
  let _ := isMarkovKernel_fayolleCounterexampleKernel
  rw [isIrreducible_count_iff_forall_reaches]
  have hfrom0 (b : ℕ) : fayolleCounterexampleKernel.Reaches 0 b := by
    cases b with
    | zero => exact Reaches.refl 0
    | succ j =>
      refine reaches_of_pos ?_
      rw [fayolleCounterexampleKernel_zero, Measure.sum_apply _ (measurableSet_singleton (j + 1))]
      refine lt_of_lt_of_le ?_
        (le_tsum (fun m : ℕ ↦ ((1 / 2 ^ (m + 1) : ℝ≥0∞) • Measure.dirac (m + 1)) {j + 1}) j)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (j + 1)),
        mul_one, one_div, ENNReal.inv_pos]
      exact ENNReal.pow_ne_top (by norm_num)
  have hto0 (a : ℕ) : fayolleCounterexampleKernel.Reaches a 0 := by
    cases a with
    | zero => exact Reaches.refl 0
    | succ i =>
      refine reaches_of_pos ?_
      rw [fayolleCounterexampleKernel_succ, add_apply]
      refine lt_of_lt_of_le ?_ le_self_add
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one]
      norm_num
  exact fun a b ↦ (hto0 a).trans (hfrom0 b)

/-- **Sharpness of boundary dominance in Fayolle–Malyshev–Menshikov:** there exists an explicit
irreducible Markov kernel `κ` on `ℕ` (`0 ↦ ∑' j, 2 ^ (-(j + 1)) • δ_{j + 1}` and
`i + 1 ↦ (1 / 2) • δ_0 + (1 / 2) • δ_{i + 2}`) together with `A = {0}`, `ε = 1`, `d = 3`, and
`f 0 = 2`, `f (i + 1) = 0`, satisfying every hypothesis of
`isTransient_of_fayolle_lyapunov_finite` except `∃ k, ∀ a ∈ A, f a < f k`, yet every state of `κ`
is positive recurrent and not transient. -/
theorem exists_isPositiveRecurrent_fayolle_without_exceeding_set :
    ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count)
      (A : Set ℕ) (ε d : ℝ) (f : ℕ → ℝ),
      A = {0} ∧ A.Finite ∧ A.Nonempty ∧ 0 < ε ∧ 0 < d ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, x ∉ A → Summable fun y ↦ (κ x).real {y} * (f y - f x)) ∧
      (∀ x, x ∉ A → ε ≤ ∑' y, (κ x).real {y} * (f y - f x)) ∧
      (∀ x y, d < |f x - f y| → κ x {y} = 0) ∧
      (∀ x, x ∉ A → ∀ y, d < |f x - f y| → (κ x).real {y} = 0) ∧
      (¬ ∃ k, ∀ a ∈ A, f a < f k) ∧
      (∀ x, κ.IsPositiveRecurrent x) ∧ ∀ x, ¬ κ.IsTransient x := by
  let κ := fayolleCounterexampleKernel
  let hmarkov := isMarkovKernel_fayolleCounterexampleKernel
  let hirr := isIrreducible_fayolleCounterexampleKernel
  let f : ℕ → ℝ
    | 0 => 2
    | _ + 1 => 0
  have hf_bounds (x : ℕ) : 0 ≤ f x ∧ f x ≤ 2 := by
    cases x <;> constructor <;> norm_num [f]
  have hjump_all (x y : ℕ) (hgt : (3 : ℝ) < |f x - f y|) : κ x {y} = 0 := by
    exfalso
    have hx := hf_bounds x
    have hy := hf_bounds y
    have habs : |f x - f y| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hzero_succ (i y : ℕ) (hy0 : y ≠ 0) (hy2 : y ≠ i + 2) :
      (κ (i + 1)).real {y} = 0 := by
    rw [Measure.real_def, fayolleCounterexampleKernel_succ, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y),
      Measure.dirac_apply' _ (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hy0.symm),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hy2.symm)]
    simp
  have hsumm_succ (x : ℕ) (hx : x ∉ ({0} : Set ℕ)) :
      Summable fun y ↦ (κ x).real {y} * (f y - f x) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hx)
    refine summable_of_ne_finset_zero (s := ({0, i + 2} : Finset ℕ)) fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [hzero_succ i y hy.1 hy.2, zero_mul]
  have hdrift_succ (x : ℕ) (hx : x ∉ ({0} : Set ℕ)) :
      (1 : ℝ) ≤ ∑' y, (κ x).real {y} * (f y - f x) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hx)
    rw [tsum_eq_sum (s := ({0, i + 2} : Finset ℕ)) fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [hzero_succ i y hy.1 hy.2, zero_mul]]
    rw [Finset.sum_pair (by omega : 0 ≠ i + 2)]
    have hp0 : (κ (i + 1)).real {0} = 1 / 2 := by
      rw [Measure.real_def, fayolleCounterexampleKernel_succ, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton 0),
        Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (by simp), mul_one, mul_zero, add_zero]
      norm_num
    have hp2 : (κ (i + 1)).real {i + 2} = 1 / 2 := by
      rw [Measure.real_def, fayolleCounterexampleKernel_succ, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton (i + 2)),
        Measure.dirac_apply_of_mem (Set.mem_singleton (i + 2)),
        Set.indicator_of_notMem (by simp), mul_zero, mul_one, zero_add]
      norm_num
    rw [hp0, hp2]
    norm_num [f]
  have hpos_rec : ∀ x : ℕ, κ.IsPositiveRecurrent x := by
    let V : ℕ → ℝ≥0∞
      | 0 => 0
      | _ + 1 => 2
    refine isPositiveRecurrent_of_foster κ ({0} : Set ℕ) (Set.finite_singleton 0)
      (Set.singleton_nonempty 0) 1 zero_lt_one ENNReal.one_ne_top V
      (fun x hx ↦ ?_) (fun a ha ↦ ?_)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hx)
      rw [transitionOp_apply, fayolleCounterexampleKernel_succ,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
      change 1 + ((1 / 2 : ℝ≥0∞) * 0 + (1 / 2 : ℝ≥0∞) * 2) ≤ 2
      rw [mul_zero, zero_add, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      exact one_add_one_eq_two.le
    · rw [Set.mem_singleton_iff.mp ha, transitionOp_apply, fayolleCounterexampleKernel_zero,
        lintegral_sum_measure]
      have hterm : ∀ j : ℕ, (∫⁻ y, V y ∂((1 / 2 ^ (j + 1) : ℝ≥0∞) • Measure.dirac (j + 1))) =
          (1 / 2 ^ (j + 1) : ℝ≥0∞) * 2 := fun j ↦ by
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right, tsum_geometric_two_succ, one_mul]
      exact ENNReal.ofNat_ne_top
  refine ⟨κ, hmarkov, hirr, {0}, 1, 3, f, rfl, Set.finite_singleton 0, Set.singleton_nonempty 0,
    zero_lt_one, by norm_num, fun x ↦ (hf_bounds x).1, hsumm_succ, hdrift_succ, hjump_all,
    fun x _ y hgt ↦ by rw [Measure.real_def, hjump_all x y hgt, ENNReal.toReal_zero],
    fun ⟨k, hk⟩ ↦ by linarith [hk 0 (Set.mem_singleton 0), (hf_bounds k).2],
    hpos_rec, fun x ↦ (hpos_rec x).not_isTransient⟩

end Witnesses

end Kernel

end ProbabilityTheory
