module

public import PaperLib.NumberTheory.Discrepancy.HalfSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Obstruction and Higher-Dimensional Half-Space Discrepancy of Centered Grids

While W. W. L. Chen and G. Travaglini, "An $L^1$ estimate for half-space discrepancy",
*Acta Arithmetica* 146 (2011), no. 3, 203–214, Theorem 1 (`doi:10.4064/aa146-3-1`), proves the
*existence* of an $N$-point configuration in $[-1, 1]^d$ whose spherical $L^1(\mathbb{S}^{d-1})$
half-space discrepancy is $O_d((\log N)^d)$ (via translation averaging), and while the unshifted
centered subcube grid `centeredGrid 2 M` in dimension $d = 2$ satisfies the explicit uniform bound
`8 * (log ((2M + 1)^2))^2` (`PlanarDiscrepancy.lean`), the deterministic unshifted subcube-center
grid `centeredGrid d M` fails every polylogarithmic $L^1(\mathbb{S}^{d-1})$ half-space discrepancy
bound in all dimensions $d \ge 3$.

This module establishes, under standard Lean axioms alone:

1. **Unconditional central-hyperplane evaluation at $t = 0$ and $M \ge 1$ sharpness ($d \ge 2$)**:
   - At threshold $t = 0$, central symmetry and great-sphere avoidance give
     $D_{d, M}(\theta, 0) = 1 / 2$ for $\sigma_d$-almost every $\theta \in \mathbb{S}^{d-1}$
     (`ae_halfSpaceDiscrepancy_zero`), whence
     $\int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, 0)|\,d\sigma_d(\theta) = 1 / 2$
     (`integral_abs_halfSpaceDiscrepancy_zero`) and the polylogarithmic bound holds at $t = 0$ with
     constant $1 / 2$ whenever $M \ge 1$ (`integral_abs_halfSpaceDiscrepancy_zero_le`).
   - Dropping $M \ge 1$ refutes the polylogarithmic bound at $M = 0$ and $t = 0$ for every real
     constant $c \in \mathbb{R}$ (`not_exists_halfSpaceDiscrepancy_bound_zero`).
2. **Exact directional second moments and the threshold-moment identity ($d \ge 2$)**:
   - For every unit vector $\theta \in \mathbb{S}^{d-1}$,
     $$\sum_{y \in \Lambda_{d, M}} \langle \theta, y \rangle^2
       = (2M + 1)^{d - 2}\,\frac{4 M (M + 1)}{3}, \qquad
       \int_{[-1, 1]^d} \langle \theta, x \rangle^2\,dx = \frac{2^d}{3}$$
     (`sum_centeredGrid_inner_sq`, `integral_centeredCube_inner_sq`).
   - Symmetrizing $\theta$ and $-\theta$ yields the exact direction-independent moment identity
     $$\int_0^{\sqrt{d}} t\,D_{d, M}(\theta, t)\,dt = \frac{(2M + 1)^{d - 2}}{12}$$
     for every $d \ge 2$, $M \in \mathbb{N}$, and $\theta \in \mathbb{S}^{d-1}$
     (`integral_mul_halfSpaceDiscrepancy`), together with the directional $L^1([0, \sqrt{d}])$
     lower bound $(2M + 1)^{d - 2} / (12\sqrt{d})$ (`le_intervalIntegral_abs_halfSpaceDiscrepancy`)
     and the spherical supremum lower bound $(2M + 1)^{d - 2} / (6 d)$
     (`le_of_forall_integral_abs_halfSpaceDiscrepancy_le`).
3. **Polynomial growth obstruction and refutation for all $d \ge 3$**:
   - Whenever $d \ge 3$, $(2M + 1)^{d - 2} / (6 d)$ grows at least linearly in $M$, refuting any
     eventual polylogarithmic $L^1(\mathbb{S}^{d-1})$ half-space discrepancy bound on
     `centeredGrid d M` (`not_exists_halfSpaceDiscrepancy_bound_of_three_le`,
     `not_chen_travaglini_halfSpace_l1_discrepancy_of_three_le`,
     `not_chen_travaglini_halfSpace_l1_discrepancy_three`,
     `not_chen_travaglini_halfSpace_l1_discrepancy`).

## Main declarations

- `NumberTheory.Discrepancy.ae_halfSpaceDiscrepancy_zero`,
  `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_zero`,
  `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_zero_le`,
  `NumberTheory.Discrepancy.not_exists_halfSpaceDiscrepancy_bound_zero`
- `NumberTheory.Discrepancy.sum_centeredGrid_inner_sq`,
  `NumberTheory.Discrepancy.integral_centeredCube_inner_sq`,
  `NumberTheory.Discrepancy.integral_mul_halfSpaceDiscrepancy`,
  `NumberTheory.Discrepancy.le_intervalIntegral_abs_halfSpaceDiscrepancy`,
  `NumberTheory.Discrepancy.le_of_forall_integral_abs_halfSpaceDiscrepancy_le`
- `NumberTheory.Discrepancy.not_exists_mul_pow_sub_two_le_log_pow`,
  `NumberTheory.Discrepancy.not_exists_halfSpaceDiscrepancy_bound_of_three_le`,
  `NumberTheory.Discrepancy.not_chen_travaglini_halfSpace_l1_discrepancy_of_three_le`,
  `NumberTheory.Discrepancy.not_chen_travaglini_halfSpace_l1_discrepancy_three`,
  `NumberTheory.Discrepancy.not_chen_travaglini_halfSpace_l1_discrepancy`

## References

* Jonathan Niles-Weed, Jacob Shkrob, *Nearly sharp comparison results for sliced and max-sliced
  Wasserstein distances*, arXiv:2608.13374 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Interval

namespace NumberTheory.Discrepancy

/-! ### 1. Unconditional Base Case at $t = 0$ and Sharpness of $M \ge 1$ -/

/-- **Almost-everywhere central-hyperplane discrepancy ($d \ge 2$).** For every $d \ge 2$ and
$M \in \mathbb{N}$, at threshold $t = 0$ one has $D_{d, M}(\theta, 0) = 1 / 2$ for
`uniformSphereMeasure`-almost every $\theta \in \mathbb{S}^{d-1}$. -/
theorem ae_halfSpaceDiscrepancy_zero {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∀ᵐ θ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
      halfSpaceDiscrepancy d M θ 0 = 1 / 2 := by
  classical
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hae_avoid : ∀ y ∈ (centeredGrid d M).erase 0,
      ∀ᵐ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂σ,
        ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≠ 0 := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    rw [ae_iff]
    simpa only [Classical.not_not] using uniformSphereMeasure_inner_eq_zero hd hy0 0
  have hae_all : ∀ᵐ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂σ,
      ∀ y ∈ (centeredGrid d M).erase 0, ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≠ 0 :=
    (ae_ball_iff (Finset.countable_toSet ((centeredGrid d M).erase 0))).mpr hae_avoid
  filter_upwards [hae_all] with θ hθ
  let S_le : Finset (EuclideanSpace ℝ (Fin d)) :=
    (centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ 0
  let S_ge : Finset (EuclideanSpace ℝ (Fin d)) :=
    (centeredGrid d M).filter fun y ↦ 0 ≤ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ
  have hcard_eq : S_le.card = S_ge.card := by
    refine Finset.card_bij (fun y _ ↦ -y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      fun y hy ↦ ⟨-y, ?_, neg_neg y⟩
    · rw [Finset.mem_filter] at hy ⊢
      have hin : ⟪(θ : EuclideanSpace ℝ (Fin d)), -y⟫_ℝ =
          -⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ := inner_neg_right _ _
      exact ⟨neg_mem_centeredGrid_iff.mpr hy.1, by linarith [hin, hy.2]⟩
    · rw [Finset.mem_filter] at hy ⊢
      have hin : ⟪(θ : EuclideanSpace ℝ (Fin d)), -y⟫_ℝ =
          -⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ := inner_neg_right _ _
      exact ⟨neg_mem_centeredGrid_iff.mpr hy.1, by linarith [hin, hy.2]⟩
  have hunion : S_le ∪ S_ge = centeredGrid d M := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, S_le, S_ge]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hy ↦ (le_total ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ 0).imp (⟨hy, ·⟩) (⟨hy, ·⟩)⟩
  have hinter : S_le ∩ S_ge = {0} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton, S_le, S_ge]
    constructor
    · rintro ⟨⟨hy, hle⟩, _, hge⟩
      have heq0 : ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = 0 := le_antisymm hle hge
      by_contra hy0
      exact hθ y (Finset.mem_erase.mpr ⟨hy0, hy⟩) heq0
    · rintro rfl
      exact ⟨⟨zero_mem_centeredGrid d M, by simp⟩, ⟨zero_mem_centeredGrid d M, by simp⟩⟩
  have hsum_nat : 2 * S_le.card = (2 * M + 1) ^ d + 1 := by
    have hu := Finset.card_union_add_card_inter S_le S_ge
    rw [hunion, hinter, card_centeredGrid, Finset.card_singleton, ← hcard_eq] at hu
    omega
  have hsum_R : 2 * (S_le.card : ℝ) = (2 * (M : ℝ) + 1) ^ d + 1 := by
    have hc : ((2 * S_le.card : ℕ) : ℝ) = (((2 * M + 1) ^ d + 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hsum_nat
    push_cast at hc
    exact hc
  have hvol : ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ 0)).toReal =
      (2 * (M : ℝ) + 1) ^ d / 2 := by
    rw [volume_real_halfSpaceCube_zero, div_pow, mul_div_assoc',
      div_mul_cancel₀ _ (by positivity)]
  rw [halfSpaceDiscrepancy_def, hvol]
  change (S_le.card : ℝ) - (2 * (M : ℝ) + 1) ^ d / 2 = 1 / 2
  linarith

/-- **Exact central-hyperplane $L^1$ discrepancy in all dimensions $d \ge 2$.** For every
$d \ge 2$ and every $M \in \mathbb{N}$,
$$\int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, 0)|\,d\sigma_d(\theta) = \frac{1}{2}.$$ -/
theorem integral_abs_halfSpaceDiscrepancy_zero {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∫ θ, |halfSpaceDiscrepancy d M θ 0|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 1 / 2 := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hae : ∀ᵐ θ ∂σ, |halfSpaceDiscrepancy d M θ 0| = (1 / 2 : ℝ) :=
    (ae_halfSpaceDiscrepancy_zero hd M).mono fun _ hθ ↦ by rw [hθ]; norm_num
  rw [integral_congr_ae hae]
  simp [σ]

/-- **Unconditional polylogarithmic bound at $t = 0$ ($d \ge 2$, $M \ge 1$).** For every $d \ge 2$
and $M \ge 1$,
$$\int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, 0)|\,d\sigma_d(\theta)
  \le \frac{1}{2}\,\bigl(\log((2M + 1)^d)\bigr)^d.$$ -/
theorem integral_abs_halfSpaceDiscrepancy_zero_le {d : ℕ} (hd : 2 ≤ d) {M : ℕ} (hM : 1 ≤ M) :
    ∫ θ, |halfSpaceDiscrepancy d M θ 0|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
      (1 / 2) * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d := by
  rw [integral_abs_halfSpaceDiscrepancy_zero hd M]
  have hlog : 1 ≤ Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) := by
    have hexp : Real.exp 1 ≤ (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) := by
      have hn : 3 ≤ (2 * M + 1) ^ d := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ (2 * M + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      have h3 : (3 : ℝ) ≤ (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) := by exact_mod_cast hn
      exact (le_trans Real.exp_one_lt_d9.le (by norm_num)).trans h3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hpow : 1 ≤ (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d :=
    one_le_pow₀ hlog
  linarith

/-- **Hypothesis sharpness of $M \ge 1$ ($d \ge 2$).** At $M = 0$ and $t = 0$, no real constant
$c \in \mathbb{R}$ can satisfy
$\int_{\mathbb{S}^{d-1}} |D_{d, 0}(\theta, 0)|\,d\sigma_d(\theta) \le
c\,\bigl(\log((2 \cdot 0 + 1)^d)\bigr)^d$. -/
theorem not_exists_halfSpaceDiscrepancy_bound_zero {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ c : ℝ,
      ∫ θ, |halfSpaceDiscrepancy d 0 θ 0|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
        c * (Real.log (((2 * 0 + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d := by
  rintro ⟨c, hc⟩
  rw [integral_abs_halfSpaceDiscrepancy_zero_zero (by omega)] at hc
  have hd0 : d ≠ 0 := by omega
  simp only [mul_zero, zero_add, one_pow, Nat.cast_one, Real.log_one, zero_pow hd0] at hc
  linarith

/-! ### 2. Exact Directional Second Moments and the Threshold-Moment Identity ($d \ge 2$) -/

private lemma integrable_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a ↦ ∑ b ∈ s, f b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    (∫ a, ∑ b ∈ s, f b a ∂μ) = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    rw [integral_add (hf b (Finset.mem_insert_self b s))
      (integrable_sum_finset s fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)),
      ih (fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))]

private lemma weighted_step_symm {R a : ℝ} (hR : 0 ≤ R) (ha : |a| ≤ R) :
    (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..R, if a ≤ t then t else 0) +
      (∫ t in (0 : ℝ)..R, if -a ≤ t then t else 0)) =
      R ^ 2 / 2 - a ^ 2 / 4 := by
  have hint : ∀ c p q : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ if c ≤ t then t else 0) volume p q := by
    intro c p q
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      ((Measurable.ite measurableSet_Ici measurable_id measurable_const).aestronglyMeasurable)
      (max |p| |q|) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    split_ifs
    · rw [Real.norm_eq_abs]
      rcases le_total p q with hpq | hqp
      · rw [Set.uIoc_of_le hpq] at ht
        exact abs_le.mpr ⟨by linarith [ht.1, neg_abs_le p, le_max_left |p| |q|],
          by linarith [ht.2, le_abs_self q, le_max_right |p| |q|]⟩
      · rw [Set.uIoc_of_ge hqp] at ht
        exact abs_le.mpr ⟨by linarith [ht.1, neg_abs_le q, le_max_right |p| |q|],
          by linarith [ht.2, le_abs_self p, le_max_left |p| |q|]⟩
    · simp
  have haux : ∀ {b : ℝ}, 0 ≤ b → b ≤ R →
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..R, if b ≤ t then t else 0) +
        (∫ t in (0 : ℝ)..R, if -b ≤ t then t else 0)) =
        R ^ 2 / 2 - b ^ 2 / 4 := by
    intro b hb0 hbR
    have hneg : ∫ t in (0 : ℝ)..R, (if -b ≤ t then t else 0) = R ^ 2 / 2 := by
      have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) R, (if -b ≤ t then t else 0) = t := by
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        split_ifs with hle
        · rfl
        · linarith [ht.1]
      rw [intervalIntegral.integral_congr hcongr, integral_id]
      ring
    have hpos : ∫ t in (0 : ℝ)..R, (if b ≤ t then t else 0) = (R ^ 2 - b ^ 2) / 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint b 0 b) (hint b b R)]
      have h1 : ∫ t in (0 : ℝ)..b, (if b ≤ t then t else 0) = 0 := by
        have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) b, (if b ≤ t then t else 0) = (0 : ℝ) := by
          intro t ht
          split_ifs with hle
          · linarith [ht.2]
          · rfl
        rw [intervalIntegral.integral_congr_Ioo_of_le hb0 hcongr]
        simp
      have h2 : ∫ t in b..R, (if b ≤ t then t else 0) = (R ^ 2 - b ^ 2) / 2 := by
        have hcongr : ∀ t ∈ Set.uIcc b R, (if b ≤ t then t else 0) = t := by
          intro t ht
          rw [Set.uIcc_of_le hbR] at ht
          split_ifs with hle
          · rfl
          · linarith [ht.1]
        rw [intervalIntegral.integral_congr hcongr, integral_id]
      rw [h1, h2, zero_add]
    rw [hpos, hneg]
    ring
  rcases le_or_gt 0 a with ha0 | ha0
  · exact haux ha0 ((abs_le.mp ha).2)
  · have h := haux (b := -a) (by linarith) (by linarith [(abs_le.mp ha).1])
    simpa [neg_neg, add_comm] using h

private lemma sum_Icc_int_sq (M : ℕ) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, (j : ℝ) ^ 2 =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3 := by
  induction M with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ))
          (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (-((n + 1 : ℕ) : ℤ)) ∉
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    push_cast
    ring

/-- **Exact directional second moment of `centeredGrid d M` ($d \ge 2$).** For every $d \ge 2$,
$M \in \mathbb{N}$, and unit vector $\theta \in \mathbb{S}^{d-1}$,
$$\sum_{y \in \Lambda_{d, M}} \langle \theta, y \rangle^2
  = (2M + 1)^{d - 2}\,\frac{4 M (M + 1)}{3}.$$ -/
theorem sum_centeredGrid_inner_sq {d : ℕ} (hd : 2 ≤ d) (M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∑ y ∈ centeredGrid d M, ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ^ 2 =
      (2 * (M : ℝ) + 1) ^ (d - 2) * (4 * (M : ℝ) * ((M : ℝ) + 1) / 3) := by
  classical
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  set h : ℝ := 2 / L
  let IM : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hcard_IM : (IM.card : ℝ) = L := by
    have hc : IM.card = 2 * M + 1 := by dsimp [IM]; rw [Int.card_Icc]; omega
    rw [hc]; dsimp [L]; push_cast; ring
  have hoff : ∀ i k : Fin d, i ≠ k →
      ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM),
        centeredGridPt d M j i * centeredGridPt d M j k = 0 := by
    intro i k hik
    have hsym : (∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM),
        centeredGridPt d M j i * centeredGridPt d M j k) =
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM),
          -(centeredGridPt d M j i * centeredGridPt d M j k) := by
      refine Finset.sum_bij (fun j _ ↦ Function.update j i (-j i)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Fintype.mem_piFinset] at hj ⊢
        intro r
        by_cases hr : r = i
        · subst hr
          simp only [Function.update_self]
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hj r)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · simpa [Function.update_of_ne hr] using hj r
      · intro j₁ _ j₂ _ heq
        funext r
        have hr := congrArg (fun f ↦ f r) heq
        by_cases hri : r = i
        · subst hri; simp only [Function.update_self] at hr; exact neg_inj.mp hr
        · simpa [Function.update_of_ne hri] using hr
      · intro j hj
        refine ⟨Function.update j i (-j i), ?_, ?_⟩
        · rw [Fintype.mem_piFinset] at hj ⊢
          intro r
          by_cases hr : r = i
          · subst hr
            simp only [Function.update_self]
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hj r)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · simpa [Function.update_of_ne hr] using hj r
        · funext r
          by_cases hr : r = i
          · subst hr; simp
          · simp [Function.update_of_ne hr]
      · intro j _
        simp [centeredGridPt_apply, Function.update_self, Function.update_of_ne hik.symm]
    rw [Finset.sum_neg_distrib] at hsym
    linarith
  have hdiag : ∀ i : Fin d,
      ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM), (centeredGridPt d M j i) ^ 2 =
        L ^ (d - 2) * (4 * (M : ℝ) * ((M : ℝ) + 1) / 3) := by
    intro i
    let S_rest : Finset ({k : Fin d // k ≠ i} → ℤ) :=
      Fintype.piFinset fun _ ↦ IM
    have hbij_gen : ∀ g : ℤ → ℝ,
        (∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM), g (j i)) =
          ∑ p ∈ IM ×ˢ S_rest, g p.1 := by
      intro g
      refine Finset.sum_bij (fun j _ ↦ (j i, fun k ↦ j k.val)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Fintype.mem_piFinset] at hj
        exact Finset.mem_product.mpr ⟨hj i, Fintype.mem_piFinset.mpr fun k ↦ hj k.val⟩
      · intro j₁ _ j₂ _ heq
        obtain ⟨hi_eq, hrest_eq⟩ := Prod.mk.inj heq
        funext r
        by_cases hr : r = i
        · subst hr; exact hi_eq
        · exact congrArg (fun f ↦ f ⟨r, hr⟩) hrest_eq
      · rintro ⟨a, q⟩ hp
        obtain ⟨ha, hq⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at hq
        refine ⟨fun r ↦ if hr : r = i then a else q ⟨r, hr⟩,
          Fintype.mem_piFinset.mpr fun r ↦ ?_, ?_⟩
        · by_cases hr : r = i
          · simp [hr, ha]
          · simp [hr, hq ⟨r, hr⟩]
        · ext1
          · simp
          · funext k; simp [k.property]
      · intro _ _; rfl
    have hcard_rest : (S_rest.card : ℝ) = L ^ (d - 2) * L := by
      have h1 := hbij_gen (fun _ ↦ (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
        Fintype.card_piFinset_const, Nat.cast_pow, Nat.cast_mul, hcard_IM] at h1
      have hpow_d : L ^ d = L * (L ^ (d - 2) * L) := by
        conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add, sq]
        ring
      rw [hpow_d] at h1
      exact mul_left_cancel₀ hL_pos.ne' h1.symm
    have hprod_sum : (∑ p ∈ IM ×ˢ S_rest, (p.1 : ℝ) ^ 2) =
        (L ^ (d - 2) * L) * ((M : ℝ) * ((M : ℝ) + 1) * L / 3) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_rest]
      rw [← Finset.mul_sum, sum_Icc_int_sq M]
    have heq_sum : (∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM), (centeredGridPt d M j i) ^ 2) =
        h ^ 2 * ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM), (j i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [centeredGridPt_apply]
      dsimp [h, L]
      ring
    rw [heq_sum, hbij_gen (fun a : ℤ ↦ (a : ℝ) ^ 2), hprod_sum]
    dsimp [h]
    field_simp [hL_pos.ne']
    ring
  rw [sum_centeredGrid d M]
  have hexp : ∀ j : Fin d → ℤ,
      ⟪(θ : EuclideanSpace ℝ (Fin d)), centeredGridPt d M j⟫_ℝ ^ 2 =
        ∑ i : Fin d, ∑ k : Fin d,
          (θ : EuclideanSpace ℝ (Fin d)) i * (θ : EuclideanSpace ℝ (Fin d)) k *
            (centeredGridPt d M j i * centeredGridPt d M j k) := by
    intro j
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  have hrow : ∀ i : Fin d,
      (∑ k : Fin d, ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ IM),
        (θ : EuclideanSpace ℝ (Fin d)) i * (θ : EuclideanSpace ℝ (Fin d)) k *
          (centeredGridPt d M j i * centeredGridPt d M j k)) =
        ((θ : EuclideanSpace ℝ (Fin d)) i) ^ 2 *
          (L ^ (d - 2) * (4 * (M : ℝ) * ((M : ℝ) + 1) / 3)) := by
    intro i
    rw [Fintype.sum_eq_single i]
    · rw [← Finset.mul_sum]
      have hsq_fn : (fun x : Fin d → ℤ ↦ centeredGridPt d M x i * centeredGridPt d M x i) =
          fun x ↦ (centeredGridPt d M x i) ^ 2 := by ext x; ring
      rw [hsq_fn, hdiag i]
      ring
    · intro k hki
      rw [← Finset.mul_sum, hoff i k hki.symm, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.sum_mul]
  have hnorm : ∑ i : Fin d, ((θ : EuclideanSpace ℝ (Fin d)) i) ^ 2 = 1 := by
    have hn2 : ⟪(θ : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ]; norm_num
    rw [PiLp.inner_apply] at hn2
    simp only [RCLike.inner_apply, conj_trivial] at hn2
    simpa only [sq] using hn2
  rw [hnorm, one_mul]

private def reflCoordLinearEquiv (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (-x i))
  map_add' x y := by
    ext r
    by_cases hr : r = i
    · subst hr; simp [neg_add_rev, add_comm]
    · simp [Function.update_of_ne hr]
  map_smul' c x := by
    ext r
    by_cases hr : r = i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  invFun x := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (-x i))
  left_inv x := by
    ext r
    by_cases hr : r = i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  right_inv x := by
    ext r
    by_cases hr : r = i
    · subst hr; simp
    · simp [Function.update_of_ne hr]

private def reflCoord (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (reflCoordLinearEquiv d i).isometryOfInner fun x y ↦ by
    simp only [reflCoordLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r = i
    · subst hr; simp
    · simp [Function.update_of_ne hr]

private lemma reflCoord_apply (d : ℕ) (i r : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    reflCoord d i x r = if r = i then -x i else x r := by
  change Function.update (WithLp.ofLp x) i (-x i) r = _
  split_ifs with hr
  · subst hr; simp
  · simp [Function.update_of_ne hr]

private lemma reflCoord_preimage_centeredCube (d : ℕ) (i : Fin d) :
    reflCoord d i ⁻¹' centeredCube d = centeredCube d := by
  ext x
  simp only [Set.mem_preimage, mem_centeredCube_iff, reflCoord_apply, Set.mem_Icc]
  refine forall_congr' fun r ↦ ?_
  split_ifs with hr
  · subst hr; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rfl

/-- **Exact directional second moment of `centeredCube d` ($d \ge 1$).** For every $d \ge 1$ and
unit vector $\theta \in \mathbb{S}^{d-1}$,
$$\int_{[-1, 1]^d} \langle \theta, x \rangle^2\,dx = \frac{2^d}{3}.$$ -/
theorem integral_centeredCube_inner_sq {d : ℕ} (hd : 1 ≤ d)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ x in centeredCube d, ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ ^ 2 = (2 : ℝ) ^ d / 3 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let Ed := EuclideanSpace ℝ (Fin (n + 1))
  have hoff : ∀ i k : Fin (n + 1), i ≠ k →
      ∫ x in centeredCube (n + 1), x i * x k = 0 := by
    intro i k hik
    have hmp : MeasurePreserving (reflCoord (n + 1) i)
        (volume.restrict (centeredCube (n + 1)))
        (volume.restrict (centeredCube (n + 1))) := by
      have hm := (reflCoord (n + 1) i).measurePreserving
      refine ⟨(reflCoord (n + 1) i).continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (reflCoord (n + 1) i).continuous.measurable hs,
        Measure.restrict_apply hs,
        Measure.restrict_apply ((reflCoord (n + 1) i).continuous.measurable hs)]
      have hinter : reflCoord (n + 1) i ⁻¹' s ∩ centeredCube (n + 1) =
          reflCoord (n + 1) i ⁻¹' (s ∩ centeredCube (n + 1)) := by
        rw [Set.preimage_inter, reflCoord_preimage_centeredCube (n + 1) i]
      rw [hinter,
        hm.measure_preimage (hs.inter (measurableSet_centeredCube (n + 1))).nullMeasurableSet]
    have heq := hmp.integral_comp (reflCoord (n + 1) i).toHomeomorph.measurableEmbedding
      (fun x : Ed ↦ x i * x k)
    have hneg : (fun x : Ed ↦ reflCoord (n + 1) i x i * reflCoord (n + 1) i x k) =
        fun x : Ed ↦ -(x i * x k) := by
      ext x
      simp [reflCoord_apply, hik.symm]
    rw [hneg, integral_neg] at heq
    linarith
  have hdiag0 : ∫ x in centeredCube (n + 1), (x 0) ^ 2 = (2 : ℝ) ^ (n + 1) / 3 := by
    let e1 : Ed ≃ᵐ (Fin (n + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
    let e2 : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let e : Ed ≃ᵐ ℝ × (Fin n → ℝ) := e1.trans e2
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
    let Sn : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1
    have hpre : e.symm ⁻¹' centeredCube (n + 1) = Set.Icc (-1 : ℝ) 1 ×ˢ Sn := by
      ext ⟨u, v⟩
      rw [Set.mem_preimage, mem_centeredCube_iff]
      simp only [Set.mem_prod, Set.mem_univ_pi, e, e1, e2, MeasurableEquiv.trans_symm,
        MeasurableEquiv.symm_symm, MeasurableEquiv.trans_apply, Sn]
      change (∀ i : Fin (n + 1), (e2.symm (u, v)) i ∈ Set.Icc (-1 : ℝ) 1) ↔ _
      rw [Fin.forall_fin_succ]
      simp [e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmeas_Sn : MeasurableSet Sn := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hind : ∫ x in centeredCube (n + 1), (x 0) ^ 2 =
        ∫ x : Ed, (centeredCube (n + 1)).indicator (fun x : Ed ↦ (x 0) ^ 2) x :=
      (integral_indicator (measurableSet_centeredCube (n + 1))).symm
    rw [hind, ← hmp.symm.integral_comp']
    have hcomp : (fun p : ℝ × (Fin n → ℝ) ↦
        (centeredCube (n + 1)).indicator (fun x : Ed ↦ (x 0) ^ 2) (e.symm p)) =
        fun p ↦ ((Set.Icc (-1 : ℝ) 1).indicator (fun u : ℝ ↦ u ^ 2) p.1) *
          (Sn.indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ)) p.2) := by
      ext ⟨u, v⟩
      have hx0 : (e.symm (u, v)) 0 = u := by
        change (e2.symm (u, v)) 0 = u
        simp [e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hp : (u, v) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Sn
      · have hm : e.symm (u, v) ∈ centeredCube (n + 1) := by
          change (u, v) ∈ e.symm ⁻¹' centeredCube (n + 1)
          rwa [hpre]
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2,
          hx0, mul_one]
      · have hm : e.symm (u, v) ∉ centeredCube (n + 1) := by
          intro h; apply hp; rw [← hpre]; exact h
        rw [Set.indicator_of_notMem hm]
        rw [Set.mem_prod] at hp
        by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
        · have hv : v ∉ Sn := fun h ↦ hp ⟨hu, h⟩
          rw [Set.indicator_of_notMem hv, mul_zero]
        · rw [Set.indicator_of_notMem hu, zero_mul]
    rw [hcomp, integral_prod_mul, integral_indicator measurableSet_Icc,
      integral_indicator hmeas_Sn]
    have hint1 : ∫ u in Set.Icc (-1 : ℝ) 1, u ^ 2 = 2 / 3 := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hant : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (u ^ 2) u := fun u _ ↦ by
        convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant
        ((continuous_pow 2).intervalIntegrable _ _)]
      norm_num
    have hint2 : ∫ _v in Sn, (1 : ℝ) = (2 : ℝ) ^ n := by
      rw [setIntegral_const, Measure.real, volume_pi_pi]
      simp [Real.volume_Icc]
      norm_num
    rw [hint1, hint2, pow_succ]
    ring
  have hdiag : ∀ i : Fin (n + 1),
      ∫ x in centeredCube (n + 1), (x i) ^ 2 = (2 : ℝ) ^ (n + 1) / 3 := by
    intro i
    let sw : Ed ≃ₗᵢ[ℝ] Ed := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 0)
    have hpre_sw : sw ⁻¹' centeredCube (n + 1) = centeredCube (n + 1) := by
      have hsw_apply : ∀ (y : Ed) (s : Fin (n + 1)), sw y s = y ((Equiv.swap i 0).symm s) :=
        fun _ _ ↦ rfl
      ext x
      rw [Set.mem_preimage, mem_centeredCube_iff, mem_centeredCube_iff]
      refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
      · have hr := h (Equiv.swap i 0 r)
        rwa [hsw_apply, Equiv.symm_apply_apply] at hr
      · rw [hsw_apply]
        exact h _
    have hmp_sw : MeasurePreserving sw (volume.restrict (centeredCube (n + 1)))
        (volume.restrict (centeredCube (n + 1))) := by
      have hm := sw.measurePreserving
      refine ⟨sw.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply sw.continuous.measurable hs,
        Measure.restrict_apply hs,
        Measure.restrict_apply (sw.continuous.measurable hs)]
      have hinter : sw ⁻¹' s ∩ centeredCube (n + 1) = sw ⁻¹' (s ∩ centeredCube (n + 1)) := by
        rw [Set.preimage_inter, hpre_sw]
      rw [hinter,
        hm.measure_preimage (hs.inter (measurableSet_centeredCube (n + 1))).nullMeasurableSet]
    have heq := hmp_sw.integral_comp sw.toHomeomorph.measurableEmbedding
      (fun x : Ed ↦ (x 0) ^ 2)
    have hval : (fun x : Ed ↦ (sw x 0) ^ 2) = fun x : Ed ↦ (x i) ^ 2 := by
      ext x
      have hx : sw x 0 = x i := by
        change x ((Equiv.swap i 0).symm 0) = x i
        simp
      rw [hx]
    rwa [hval, hdiag0] at heq
  have hexp : ∀ x : Ed, ⟪(θ : Ed), x⟫_ℝ ^ 2 =
      ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), (θ : Ed) i * (θ : Ed) k * (x i * x k) := by
    intro x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_prod : ∀ i k : Fin (n + 1),
      IntegrableOn (fun x : Ed ↦ (θ : Ed) i * (θ : Ed) k * (x i * x k))
        (centeredCube (n + 1)) := by
    intro i k
    exact (continuous_const.mul
      ((PiLp.continuous_apply 2 _ i).mul
        (PiLp.continuous_apply 2 _ k))).continuousOn.integrableOn_compact
      (isCompact_centeredCube (n + 1))
  simp_rw [hexp]
  rw [integral_finset_sum_eq Finset.univ fun i _ ↦
    integrable_sum_finset Finset.univ fun k _ ↦ hint_prod i k]
  have hrow : ∀ i : Fin (n + 1),
      (∫ x in centeredCube (n + 1), ∑ k : Fin (n + 1),
        (θ : Ed) i * (θ : Ed) k * (x i * x k)) =
        ((θ : Ed) i) ^ 2 * ((2 : ℝ) ^ (n + 1) / 3) := by
    intro i
    rw [integral_finset_sum_eq Finset.univ fun k _ ↦ hint_prod i k, Fintype.sum_eq_single i]
    · rw [integral_const_mul]
      have hsq_fn : (fun x : Ed ↦ x i * x i) = fun x ↦ (x i) ^ 2 := by ext x; ring
      rw [hsq_fn, hdiag i]
      ring
    · intro k hki
      rw [integral_const_mul, hoff i k hki.symm, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.sum_mul]
  have hnorm : ∑ i : Fin (n + 1), ((θ : Ed) i) ^ 2 = 1 := by
    have hn2 : ⟪(θ : Ed), (θ : Ed)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ]; norm_num
    rw [PiLp.inner_apply] at hn2
    simp only [RCLike.inner_apply, conj_trivial] at hn2
    simpa only [sq] using hn2
  rw [hnorm, one_mul]

/-- **Exact threshold-moment identity for `halfSpaceDiscrepancy` ($d \ge 2$).** For every
dimension $d \ge 2$, grid parameter $M \in \mathbb{N}$, and direction $\theta \in \mathbb{S}^{d-1}$,
$$\int_0^{\sqrt{d}} t\,D_{d, M}(\theta, t)\,dt = \frac{(2M + 1)^{d - 2}}{12}.$$ -/
theorem integral_mul_halfSpaceDiscrepancy {d : ℕ} (hd : 2 ≤ d) (M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ t in (0 : ℝ)..Real.sqrt d, t * halfSpaceDiscrepancy d M θ t =
      (2 * (M : ℝ) + 1) ^ (d - 2) / 12 := by
  let Ed := EuclideanSpace ℝ (Fin d)
  set R : ℝ := Real.sqrt d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hd_pos
  have hR_sq : R ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  set L : ℝ := 2 * (M : ℝ) + 1
  have habs_le : ∀ x ∈ centeredCube d, |⟪(θ : Ed), x⟫_ℝ| ≤ R := fun x hx ↦ by
    calc |⟪(θ : Ed), x⟫_ℝ|
        ≤ ‖(θ : Ed)‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [norm_eq_of_mem_sphere θ, one_mul]
      _ ≤ R := by simpa [R] using norm_le_sqrt_of_mem_centeredCube hx
  have hint_disc : ∀ ω : Metric.sphere (0 : Ed) 1,
      IntervalIntegrable (fun t : ℝ ↦ t * halfSpaceDiscrepancy d M ω t) volume 0 R := by
    intro ω
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      ((measurable_id.mul (measurable_halfSpaceDiscrepancy_right d M ω)).aestronglyMeasurable)
      (R * ((2 * M + 1 : ℕ) ^ d : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hR_pos.le] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    exact mul_le_mul ht.2 (abs_halfSpaceDiscrepancy_le d M ω t) (abs_nonneg _) hR_pos.le
  have hsym_eq : ∫ t in (0 : ℝ)..R, t * halfSpaceDiscrepancy d M θ t =
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..R, t * halfSpaceDiscrepancy d M θ t) +
        (∫ t in (0 : ℝ)..R, t * halfSpaceDiscrepancy d M (-θ) t)) := by
    simp_rw [halfSpaceDiscrepancy_neg_left]
    ring
  have hvol_indicator : ∀ (ω : Metric.sphere (0 : Ed) 1) (t : ℝ),
      (volume (halfSpaceCube d ω t)).toReal =
        ∫ x in centeredCube d, if ⟪(ω : Ed), x⟫_ℝ ≤ t then (1 : ℝ) else 0 := by
    intro ω t
    have hms : MeasurableSet {x : Ed | ⟪(ω : Ed), x⟫_ℝ ≤ t} :=
      (isClosed_le (continuous_const.inner continuous_id') continuous_const).measurableSet
    have hset : ∫ x in centeredCube d, (if ⟪(ω : Ed), x⟫_ℝ ≤ t then (1 : ℝ) else 0) =
        ∫ x in centeredCube d,
          ({x : Ed | ⟪(ω : Ed), x⟫_ℝ ≤ t} : Set Ed).indicator (fun _ ↦ (1 : ℝ)) x :=
      rfl
    rw [hset, integral_indicator hms, Measure.restrict_restrict hms,
      Set.inter_comm, ← halfSpaceCube_def, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hint_ite : ∀ c : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ if c ≤ t then t else 0) volume 0 R := by
    intro c
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      ((Measurable.ite measurableSet_Ici measurable_id measurable_const).aestronglyMeasurable)
      R ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hR_pos.le] at ht
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
    · simp [hR_pos.le]
  have hcount_int : ∀ ω : Metric.sphere (0 : Ed) 1,
      ∫ t in (0 : ℝ)..R,
          t * (((centeredGrid d M).filter fun y ↦ ⟪(ω : Ed), y⟫_ℝ ≤ t).card : ℝ) =
        ∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R, if ⟪(ω : Ed), y⟫_ℝ ≤ t then t else 0 := by
    intro ω
    have hfn : (fun t : ℝ ↦
        t * (((centeredGrid d M).filter fun y ↦ ⟪(ω : Ed), y⟫_ℝ ≤ t).card : ℝ)) =
        fun t : ℝ ↦ ∑ y ∈ centeredGrid d M, if ⟪(ω : Ed), y⟫_ℝ ≤ t then t else 0 := by
      ext t
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    rw [hfn]
    simp_rw [intervalIntegral.integral_of_le hR_pos.le]
    exact integral_finset_sum_eq (centeredGrid d M) fun y _ ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp (hint_ite _)
  have hvol_int : ∀ ω : Metric.sphere (0 : Ed) 1,
      ∫ t in (0 : ℝ)..R, t * (volume (halfSpaceCube d ω t)).toReal =
        ∫ x in centeredCube d, ∫ t in (0 : ℝ)..R, if ⟪(ω : Ed), x⟫_ℝ ≤ t then t else 0 := by
    intro ω
    simp_rw [hvol_indicator ω, intervalIntegral.integral_of_le hR_pos.le,
      ← integral_const_mul]
    have hswap : ∫ t in Set.Ioc 0 R, ∫ x in centeredCube d,
        t * (if ⟪(ω : Ed), x⟫_ℝ ≤ t then (1 : ℝ) else 0) =
        ∫ x in centeredCube d, ∫ t in Set.Ioc 0 R,
          t * (if ⟪(ω : Ed), x⟫_ℝ ≤ t then (1 : ℝ) else 0) := by
      let μt := volume.restrict (Set.Ioc 0 R)
      let μx := volume.restrict (centeredCube d)
      have : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioc]⟩
      have : IsFiniteMeasure μx := ⟨by simp [μx, volume_centeredCube]⟩
      refine integral_integral_swap ?_
      refine Integrable.of_bound ?_ R ?_
      · have hm : Measurable fun p : ℝ × Ed ↦
            p.1 * (if ⟪(ω : Ed), p.2⟫_ℝ ≤ p.1 then (1 : ℝ) else 0) :=
          measurable_fst.mul (Measurable.ite
            (isClosed_le (continuous_const.inner continuous_snd) continuous_fst).measurableSet
            measurable_const measurable_const)
        exact hm.aestronglyMeasurable
      · have hae : ∀ᵐ p : ℝ × Ed ∂μt.prod μx, p.1 ∈ Set.Ioc 0 R :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hae] with p hp
        dsimp only [Function.uncurry]
        split_ifs
        · rw [mul_one, Real.norm_eq_abs, abs_of_pos hp.1]; exact hp.2
        · simp [hR_pos.le]
    rw [hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp only
    split_ifs <;> simp
  have hsplit_disc : ∀ ω : Metric.sphere (0 : Ed) 1,
      ∫ t in (0 : ℝ)..R, t * halfSpaceDiscrepancy d M ω t =
        (∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R, if ⟪(ω : Ed), y⟫_ℝ ≤ t then t else 0) -
          (L / 2) ^ d *
            (∫ x in centeredCube d, ∫ t in (0 : ℝ)..R,
              if ⟪(ω : Ed), x⟫_ℝ ≤ t then t else 0) := by
    intro ω
    have hfn : (fun t : ℝ ↦ t * halfSpaceDiscrepancy d M ω t) =
        fun t : ℝ ↦ t * (((centeredGrid d M).filter fun y ↦ ⟪(ω : Ed), y⟫_ℝ ≤ t).card : ℝ) -
          (L / 2) ^ d * (t * (volume (halfSpaceCube d ω t)).toReal) := by
      ext t; rw [halfSpaceDiscrepancy_def]; dsimp [L]; ring
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ t * (((centeredGrid d M).filter fun y ↦ ⟪(ω : Ed), y⟫_ℝ ≤ t).card : ℝ))
        volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le]
      have hfn1 : (fun t : ℝ ↦
          t * (((centeredGrid d M).filter fun y ↦ ⟪(ω : Ed), y⟫_ℝ ≤ t).card : ℝ)) =
          fun t : ℝ ↦ ∑ y ∈ centeredGrid d M, if ⟪(ω : Ed), y⟫_ℝ ≤ t then t else 0 := by
        ext t; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hfn1]
      exact integrable_sum_finset _ fun y _ ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp (hint_ite _)
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ (L / 2) ^ d * (t * (volume (halfSpaceCube d ω t)).toReal))
        volume 0 R := by
      have hsub := hi1.sub (hint_disc ω)
      refine hsub.congr fun t _ ↦ ?_
      rw [halfSpaceDiscrepancy_def]; dsimp [L]; ring
    rw [hfn, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      hcount_int ω, hvol_int ω]
  rw [hsym_eq, hsplit_disc θ, hsplit_disc (-θ)]
  have hgrid_avg :
      (1 / 2 : ℝ) *
        ((∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R, if ⟪(θ : Ed), y⟫_ℝ ≤ t then t else 0) +
         (∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R,
            if ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), y⟫_ℝ ≤ t then t else 0)) =
      ∑ y ∈ centeredGrid d M, ((d : ℝ) / 2 - ⟪(θ : Ed), y⟫_ℝ ^ 2 / 4) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hin : ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), y⟫_ℝ = -⟪(θ : Ed), y⟫_ℝ :=
      inner_neg_left _ _
    rw [hin, weighted_step_symm hR_pos.le (habs_le y (centeredGrid_subset_centeredCube d M hy)),
      hR_sq]
  have hint_vol_part : ∀ ω : Metric.sphere (0 : Ed) 1,
      IntegrableOn (fun x : Ed ↦ ∫ t in (0 : ℝ)..R, if ⟪(ω : Ed), x⟫_ℝ ≤ t then t else 0)
        (centeredCube d) := by
    intro ω
    have : IsFiniteMeasure (volume.restrict (centeredCube d)) :=
      ⟨by simp [volume_centeredCube]⟩
    refine Integrable.of_bound ?_ (R ^ 2) ?_
    · simp_rw [intervalIntegral.integral_of_le hR_pos.le]
      have hm : Measurable fun p : Ed × ℝ ↦ if ⟪(ω : Ed), p.1⟫_ℝ ≤ p.2 then p.2 else 0 :=
        Measurable.ite
          (isClosed_le (continuous_const.inner continuous_fst) continuous_snd).measurableSet
          measurable_snd measurable_const
      have : SigmaFinite (volume.restrict (Set.Ioc 0 R)) := inferInstance
      exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg
        (intervalIntegral.integral_nonneg hR_pos.le fun t ht ↦ by
          split_ifs
          · exact ht.1
          · exact le_rfl)]
      calc ∫ t in (0 : ℝ)..R, (if ⟪(ω : Ed), x⟫_ℝ ≤ t then t else 0)
          ≤ ∫ _t in (0 : ℝ)..R, R := by
            refine intervalIntegral.integral_mono_on hR_pos.le (hint_ite _)
              intervalIntegrable_const fun t ht ↦ ?_
            split_ifs
            · exact ht.2
            · exact hR_pos.le
        _ = R ^ 2 := by rw [intervalIntegral.integral_const]; simp; ring
  have hvol_avg :
      (1 / 2 : ℝ) *
        ((∫ x in centeredCube d, ∫ t in (0 : ℝ)..R, if ⟪(θ : Ed), x⟫_ℝ ≤ t then t else 0) +
         (∫ x in centeredCube d, ∫ t in (0 : ℝ)..R,
            if ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), x⟫_ℝ ≤ t then t else 0)) =
      ∫ x in centeredCube d, ((d : ℝ) / 2 - ⟪(θ : Ed), x⟫_ℝ ^ 2 / 4) := by
    rw [← integral_add (hint_vol_part θ) (hint_vol_part (-θ)), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_centeredCube d) fun x hx ↦ ?_
    have hin : ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), x⟫_ℝ = -⟪(θ : Ed), x⟫_ℝ :=
      inner_neg_left _ _
    rw [hin, weighted_step_symm hR_pos.le (habs_le x hx), hR_sq]
  have halg :
      (1 / 2 : ℝ) *
        (((∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R, if ⟪(θ : Ed), y⟫_ℝ ≤ t then t else 0) -
          (L / 2) ^ d * ∫ x in centeredCube d, ∫ t in (0 : ℝ)..R,
            if ⟪(θ : Ed), x⟫_ℝ ≤ t then t else 0) +
         ((∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R,
            if ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), y⟫_ℝ ≤ t then t else 0) -
          (L / 2) ^ d * ∫ x in centeredCube d, ∫ t in (0 : ℝ)..R,
            if ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), x⟫_ℝ ≤ t then t else 0)) =
      (∑ y ∈ centeredGrid d M, ((d : ℝ) / 2 - ⟪(θ : Ed), y⟫_ℝ ^ 2 / 4)) -
        (L / 2) ^ d * ∫ x in centeredCube d, ((d : ℝ) / 2 - ⟪(θ : Ed), x⟫_ℝ ^ 2 / 4) := by
    set A1 := ∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R, if ⟪(θ : Ed), y⟫_ℝ ≤ t then t else 0
    set A2 := ∑ y ∈ centeredGrid d M, ∫ t in (0 : ℝ)..R,
      if ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), y⟫_ℝ ≤ t then t else 0
    set B1 := ∫ x in centeredCube d, ∫ t in (0 : ℝ)..R, if ⟪(θ : Ed), x⟫_ℝ ≤ t then t else 0
    set B2 := ∫ x in centeredCube d, ∫ t in (0 : ℝ)..R,
      if ⟪((-θ : Metric.sphere (0 : Ed) 1) : Ed), x⟫_ℝ ≤ t then t else 0
    calc (1 / 2 : ℝ) * ((A1 - (L / 2) ^ d * B1) + (A2 - (L / 2) ^ d * B2))
        = (1 / 2 : ℝ) * (A1 + A2) - (L / 2) ^ d * ((1 / 2 : ℝ) * (B1 + B2)) := by ring
      _ = _ := by rw [hgrid_avg, hvol_avg]
  rw [halg, Finset.sum_sub_distrib, Finset.sum_const, card_centeredGrid, nsmul_eq_mul]
  have hcast_Ld : (((2 * M + 1) ^ d : ℕ) : ℝ) = L ^ d := by dsimp [L]; push_cast; ring
  rw [hcast_Ld, ← Finset.sum_div, sum_centeredGrid_inner_sq hd M θ]
  have hint_sq : IntegrableOn (fun x : Ed ↦ ⟪(θ : Ed), x⟫_ℝ ^ 2 / 4) (centeredCube d) :=
    ((continuous_const.inner continuous_id).pow 2 |>.div_const 4).continuousOn.integrableOn_compact
      (isCompact_centeredCube d)
  have hint_c : IntegrableOn (fun _ : Ed ↦ ((d : ℝ) / 2)) (centeredCube d) :=
    continuousOn_const.integrableOn_compact (isCompact_centeredCube d)
  rw [integral_sub hint_c hint_sq, setIntegral_const, Measure.real, volume_real_centeredCube,
    smul_eq_mul, integral_div, integral_centeredCube_inner_sq (by omega) θ]
  have hL_div : (L / 2) ^ d * ((2 : ℝ) ^ d * ((d : ℝ) / 2) - (2 : ℝ) ^ d / 3 / 4) =
      L ^ d * ((d : ℝ) / 2) - L ^ d / 12 := by
    have hmul : (L / 2) ^ d * (2 : ℝ) ^ d = L ^ d := by
      rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    calc (L / 2) ^ d * ((2 : ℝ) ^ d * ((d : ℝ) / 2) - (2 : ℝ) ^ d / 3 / 4)
        = ((L / 2) ^ d * (2 : ℝ) ^ d) * ((d : ℝ) / 2 - 1 / 12) := by ring
      _ = L ^ d * ((d : ℝ) / 2 - 1 / 12) := by rw [hmul]
      _ = L ^ d * ((d : ℝ) / 2) - L ^ d / 12 := by ring
  have hLd_split : L ^ d = L ^ (d - 2) * L ^ 2 := by
    rw [← pow_add, show d - 2 + 2 = d by omega]
  rw [hL_div, hLd_split]
  dsimp [L]
  ring

/-- **Pointwise directional $L^1([0, \sqrt{d}])$ lower bound ($d \ge 2$).** For every dimension
$d \ge 2$, grid parameter $M \in \mathbb{N}$, and direction $\theta \in \mathbb{S}^{d-1}$,
$$\frac{(2M + 1)^{d - 2}}{12\sqrt{d}} \le \int_0^{\sqrt{d}} |D_{d, M}(\theta, t)|\,dt.$$ -/
theorem le_intervalIntegral_abs_halfSpaceDiscrepancy {d : ℕ} (hd : 2 ≤ d) (M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (2 * (M : ℝ) + 1) ^ (d - 2) / (12 * Real.sqrt d) ≤
      ∫ t in (0 : ℝ)..Real.sqrt d, |halfSpaceDiscrepancy d M θ t| := by
  set R : ℝ := Real.sqrt d
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t * halfSpaceDiscrepancy d M θ t) volume 0 R := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      ((measurable_id.mul (measurable_halfSpaceDiscrepancy_right d M θ)).aestronglyMeasurable)
      (R * ((2 * M + 1 : ℕ) ^ d : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hR_pos.le] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    exact mul_le_mul ht.2 (abs_halfSpaceDiscrepancy_le d M θ t) (abs_nonneg _) hR_pos.le
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ R * |halfSpaceDiscrepancy d M θ t|) volume 0 R := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      ((measurable_const.mul
        (continuous_abs.measurable.comp
          (measurable_halfSpaceDiscrepancy_right d M θ))).aestronglyMeasurable)
      (R * ((2 * M + 1 : ℕ) ^ d : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR_pos, abs_abs]
    exact mul_le_mul_of_nonneg_left (abs_halfSpaceDiscrepancy_le d M θ t) hR_pos.le
  have hmono : (2 * (M : ℝ) + 1) ^ (d - 2) / 12 ≤
      R * ∫ t in (0 : ℝ)..R, |halfSpaceDiscrepancy d M θ t| := by
    rw [← integral_mul_halfSpaceDiscrepancy hd M θ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR_pos.le hint1 hint2 fun t ht ↦ ?_
    calc t * halfSpaceDiscrepancy d M θ t
        ≤ t * |halfSpaceDiscrepancy d M θ t| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht.1
      _ ≤ R * |halfSpaceDiscrepancy d M θ t| :=
          mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < 12 * R)]
  nlinarith

/-- **Quantitative lower bound on uniform spherical $L^1$ half-space discrepancy bounds
($d \ge 2$).** If $\int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, t)|\,d\sigma_d(\theta) \le B$ for
every nonnegative threshold $t \ge 0$, then $(2M + 1)^{d - 2} / (6 d) \le B$. -/
theorem le_of_forall_integral_abs_halfSpaceDiscrepancy_le {d : ℕ} (hd : 2 ≤ d) (M : ℕ)
    {B : ℝ}
    (hB : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ∫ θ, |halfSpaceDiscrepancy d M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤ B) :
    (2 * (M : ℝ) + 1) ^ (d - 2) / (6 * (d : ℝ)) ≤ B := by
  let Ed := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial Ed := inferInstance
  let σ := TauCeti.Probability.uniformSphereMeasure Ed
  set R : ℝ := Real.sqrt d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hd_pos
  have hR_sq : R ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  let μt := volume.restrict (Set.Ioc 0 R)
  have : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioc]⟩
  have hprod_int : Integrable (fun p : ℝ × Metric.sphere (0 : Ed) 1 ↦
      p.1 * halfSpaceDiscrepancy d M p.2 p.1) (μt.prod σ) := by
    refine Integrable.of_bound ?_ (R * ((2 * M + 1 : ℕ) ^ d : ℝ)) ?_
    · exact (measurable_fst.mul ((measurable_uncurry_halfSpaceDiscrepancy d M).comp
        (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
    · have hae : ∀ᵐ p : ℝ × Metric.sphere (0 : Ed) 1 ∂μt.prod σ, p.1 ∈ Set.Ioc 0 R :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp.1]
      exact mul_le_mul hp.2 (abs_halfSpaceDiscrepancy_le d M p.2 p.1) (abs_nonneg _) hR_pos.le
  have hswap : (∫ t, (∫ ω, t * halfSpaceDiscrepancy d M ω t ∂σ) ∂μt) =
      ∫ ω, (∫ t, t * halfSpaceDiscrepancy d M ω t ∂μt) ∂σ :=
    integral_integral_swap hprod_int
  have hrhs_eq : (∫ ω, (∫ t, t * halfSpaceDiscrepancy d M ω t ∂μt) ∂σ) =
      (2 * (M : ℝ) + 1) ^ (d - 2) / 12 := by
    have hpt : ∀ ω : Metric.sphere (0 : Ed) 1,
        (∫ t, t * halfSpaceDiscrepancy d M ω t ∂μt) = (2 * (M : ℝ) + 1) ^ (d - 2) / 12 :=
      fun ω ↦ by
        rw [← intervalIntegral.integral_of_le hR_pos.le]
        exact integral_mul_halfSpaceDiscrepancy hd M ω
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  have hle_t : ∀ᵐ t ∂μt, (∫ ω, t * halfSpaceDiscrepancy d M ω t ∂σ) ≤ t * B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ ht.1.le
    calc ∫ ω, halfSpaceDiscrepancy d M ω t ∂σ
        ≤ ∫ ω, |halfSpaceDiscrepancy d M ω t| ∂σ :=
          integral_mono (integrable_halfSpaceDiscrepancy d M t)
            (integrable_abs_halfSpaceDiscrepancy d M t) fun _ ↦ le_abs_self _
      _ ≤ B := hB ht.1.le
  have hint_lhs : Integrable (fun t : ℝ ↦ ∫ ω, t * halfSpaceDiscrepancy d M ω t ∂σ) μt :=
    hprod_int.integral_prod_left
  have hint_rhs : Integrable (fun t : ℝ ↦ t * B) μt :=
    (continuous_id.mul continuous_const).integrableOn_Ioc
  have hmain : (2 * (M : ℝ) + 1) ^ (d - 2) / 12 ≤ ((d : ℝ) / 2) * B := by
    rw [← hrhs_eq, ← hswap]
    calc ∫ t, (∫ ω, t * halfSpaceDiscrepancy d M ω t ∂σ) ∂μt
        ≤ ∫ t, t * B ∂μt := integral_mono_ae hint_lhs hint_rhs hle_t
      _ = (∫ t in (0 : ℝ)..R, t) * B := by
          rw [integral_mul_const, intervalIntegral.integral_of_le hR_pos.le]
      _ = ((d : ℝ) / 2) * B := by rw [integral_id, hR_sq]; ring
  rw [div_le_iff₀ (by positivity : 0 < 6 * (d : ℝ))]
  nlinarith

/-! ### 3. Polynomial Growth Obstruction and Refutation for $d \ge 3$ -/

/-- **Asymptotic impossibility of polylogarithmic domination of $(2M + 1)^{d - 2}$ ($d \ge 3$).**
For every dimension $d \ge 3$, every cutoff $M_0 \in \mathbb{N}$, and every $\alpha > 0$, no
constant $c > 0$ satisfies $\alpha\,(2M + 1)^{d - 2} \le c\,(\log((2M + 1)^d))^d$ across all
$M \ge M_0$. -/
theorem not_exists_mul_pow_sub_two_le_log_pow {d : ℕ} (hd : 3 ≤ d) (M₀ : ℕ)
    {α : ℝ} (hα : 0 < α) :
    ¬ ∃ c > (0 : ℝ), ∀ ⦃M : ℕ⦄, M₀ ≤ M →
      α * (2 * (M : ℝ) + 1) ^ (d - 2) ≤
        c * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d := by
  rintro ⟨c, hc, hbound⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set C_star : ℝ := (c / α) * (3 * (d : ℝ) ^ 2) ^ d
  have hC_pos : 0 < C_star := by positivity
  set K : ℕ := max (max 2 M₀) (Nat.ceil C_star + 1)
  have hK_ge2 : 2 ≤ K := (le_max_left 2 M₀).trans (le_max_left _ _)
  have hK_geM0 : M₀ ≤ K := (le_max_right 2 M₀).trans (le_max_left _ _)
  have hK_gt : C_star < (K : ℝ) := by
    have h1 : C_star ≤ (Nat.ceil C_star : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil C_star + 1 ≤ K := le_max_right _ _
    have h2R : (Nat.ceil C_star : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h2
    linarith
  set M : ℕ := K ^ (2 * d)
  have hK_le_M : K ≤ M := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hM_geM0 : M₀ ≤ M := hK_geM0.trans hK_le_M
  have hstep := hbound hM_geM0
  have hKR_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
  have hKR_ge1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
  have hL_le : 2 * (M : ℝ) + 1 ≤ (K : ℝ) ^ (3 * d) := by
    have hM_eq : (M : ℝ) = (K : ℝ) ^ (2 * d) := by dsimp [M]; push_cast; rfl
    rw [hM_eq]
    have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hK2d : (1 : ℝ) ≤ (K : ℝ) ^ (2 * d) := one_le_pow₀ hKR_ge1
    calc 2 * (K : ℝ) ^ (2 * d) + 1
        ≤ 4 * (K : ℝ) ^ (2 * d) := by linarith
      _ ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_right hK2 (by positivity)
      _ = (K : ℝ) ^ (2 + 2 * d) := (pow_add (K : ℝ) 2 (2 * d)).symm
      _ ≤ (K : ℝ) ^ (3 * d) := pow_le_pow_right₀ hKR_ge1 (by omega)
  have hN_pos : (0 : ℝ) < (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) := by positivity
  have hN_le : (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) ≤ (K : ℝ) ^ (3 * d ^ 2) := by
    have hcast : (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) = (2 * (M : ℝ) + 1) ^ d := by push_cast; ring
    rw [hcast]
    calc (2 * (M : ℝ) + 1) ^ d
        ≤ ((K : ℝ) ^ (3 * d)) ^ d := pow_le_pow_left₀ (by positivity) hL_le d
      _ = (K : ℝ) ^ (3 * d ^ 2) := by rw [← pow_mul, show 3 * d * d = 3 * d ^ 2 by ring]
  have hlog_le : Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) ≤ 3 * (d : ℝ) ^ 2 * (K : ℝ) := by
    calc Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)
        ≤ Real.log ((K : ℝ) ^ (3 * d ^ 2)) := Real.log_le_log hN_pos hN_le
      _ = ((3 * d ^ 2 : ℕ) : ℝ) * Real.log (K : ℝ) := Real.log_pow _ _
      _ ≤ ((3 * d ^ 2 : ℕ) : ℝ) * (K : ℝ) := by
          have hlk : Real.log (K : ℝ) ≤ (K : ℝ) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          exact mul_le_mul_of_nonneg_left hlk (Nat.cast_nonneg _)
      _ = 3 * (d : ℝ) ^ 2 * (K : ℝ) := by push_cast; ring
  have hlog_nn : 0 ≤ Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow d (2 * M + 1) (by omega))
  have hpow_le : (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d ≤
      (3 * (d : ℝ) ^ 2) ^ d * (K : ℝ) ^ d := by
    calc (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d
        ≤ (3 * (d : ℝ) ^ 2 * (K : ℝ)) ^ d := pow_le_pow_left₀ hlog_nn hlog_le d
      _ = (3 * (d : ℝ) ^ 2) ^ d * (K : ℝ) ^ d := mul_pow _ _ d
  have hlhs_ge : α * (2 * (K : ℝ) ^ (2 * d)) ≤ α * (2 * (M : ℝ) + 1) ^ (d - 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    have hM_eq : (M : ℝ) = (K : ℝ) ^ (2 * d) := by dsimp [M]; push_cast; rfl
    calc 2 * (K : ℝ) ^ (2 * d)
        ≤ 2 * (M : ℝ) + 1 := by rw [hM_eq]; linarith
      _ = (2 * (M : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (M : ℝ) + 1) ^ (d - 2) :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by omega)
  have hrhs_le : c * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d ≤
      c * ((3 * (d : ℝ) ^ 2) ^ d * (K : ℝ) ^ d) :=
    mul_le_mul_of_nonneg_left hpow_le hc.le
  have hcomb : α * (2 * ((K : ℝ) ^ d * (K : ℝ) ^ d)) ≤
      c * ((3 * (d : ℝ) ^ 2) ^ d * (K : ℝ) ^ d) := by
    have hK2d : (K : ℝ) ^ (2 * d) = (K : ℝ) ^ d * (K : ℝ) ^ d := by
      rw [← pow_add, show d + d = 2 * d by ring]
    rw [← hK2d]
    exact hlhs_ge.trans (hstep.trans hrhs_le)
  have hKd_pos : 0 < (K : ℝ) ^ d := by positivity
  have hKd_le : (K : ℝ) ^ d ≤ C_star := by
    have hmul_le : (2 * α * (K : ℝ) ^ d) * (K : ℝ) ^ d ≤
        (2 * α * C_star) * (K : ℝ) ^ d := by
      have hrew : (2 * α * C_star) * (K : ℝ) ^ d =
          2 * (c * ((3 * (d : ℝ) ^ 2) ^ d * (K : ℝ) ^ d)) := by
        dsimp [C_star]
        field_simp [hα.ne']
      have hrhs_nn : 0 ≤ c * ((3 * (d : ℝ) ^ 2) ^ d * (K : ℝ) ^ d) := by positivity
      calc (2 * α * (K : ℝ) ^ d) * (K : ℝ) ^ d
          = α * (2 * ((K : ℝ) ^ d * (K : ℝ) ^ d)) := by ring
        _ ≤ 2 * (c * ((3 * (d : ℝ) ^ 2) ^ d * (K : ℝ) ^ d)) := by linarith
        _ = (2 * α * C_star) * (K : ℝ) ^ d := hrew.symm
    have hcancel := le_of_mul_le_mul_right hmul_le hKd_pos
    exact le_of_mul_le_mul_left hcancel (by positivity : 0 < 2 * α)
  have hK_le_Kd : (K : ℝ) ≤ (K : ℝ) ^ d := by
    calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (K : ℝ) ^ d := pow_le_pow_right₀ hKR_ge1 (by omega)
  linarith

/-- **Eventual polylogarithmic refutation for `centeredGrid d M` in every dimension $d \ge 3$.**
For every dimension $d \ge 3$ and every cutoff $M_0 \in \mathbb{N}$, no constant $c > 0$ satisfies
$\int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, t)|\,d\sigma_d(\theta) \le c\,(\log((2M + 1)^d))^d$
across all $M \ge M_0$ and $t \ge 0$. -/
theorem not_exists_halfSpaceDiscrepancy_bound_of_three_le {d : ℕ} (hd : 3 ≤ d) (M₀ : ℕ) :
    ¬ ∃ c > (0 : ℝ), ∀ ⦃M : ℕ⦄, M₀ ≤ M → ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ∫ θ, |halfSpaceDiscrepancy d M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
        c * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d := by
  rintro ⟨c, hc, hbound⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine not_exists_mul_pow_sub_two_le_log_pow hd M₀ (α := 1 / (6 * (d : ℝ))) (by positivity)
    ⟨c, hc, fun {M} hM ↦ ?_⟩
  simpa [div_eq_inv_mul, one_div] using
    le_of_forall_integral_abs_halfSpaceDiscrepancy_le (by omega) M (hbound hM)

/-- **Refutation of the deterministic-grid polylogarithmic $L^1$ bound for all $d \ge 3$
($M \ge 1$).** For every $d \ge 3$, `centeredGrid d M` violates the polylogarithmic
$L^1(\mathbb{S}^{d-1})$ half-space discrepancy bound across $M \ge 1$ and $t \ge 0$ for every
constant $c > 0$. -/
theorem not_chen_travaglini_halfSpace_l1_discrepancy_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ c > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M → ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ∫ θ, |halfSpaceDiscrepancy d M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
        c * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d :=
  not_exists_halfSpaceDiscrepancy_bound_of_three_le hd 1

/-- **Refutation of the deterministic-grid polylogarithmic $L^1$ bound at $d = 3$.** -/
theorem not_chen_travaglini_halfSpace_l1_discrepancy_three :
    ¬ ∃ c > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M → ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ∫ θ, |halfSpaceDiscrepancy 3 M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) ≤
        c * (Real.log (((2 * M + 1 : ℕ) ^ 3 : ℕ) : ℝ)) ^ 3 :=
  not_chen_travaglini_halfSpace_l1_discrepancy_of_three_le (by norm_num)

/-- **Refutation of the all-dimensions ($d \ge 2$) deterministic-grid polylogarithmic $L^1$ bound.**
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem not_chen_travaglini_halfSpace_l1_discrepancy :
    ¬ ∀ {d : ℕ}, 2 ≤ d →
      ∃ c > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        ∫ θ, |halfSpaceDiscrepancy d M θ t|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
          c * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d :=
  fun h ↦ not_chen_travaglini_halfSpace_l1_discrepancy_three (h (by norm_num))

end NumberTheory.Discrepancy
