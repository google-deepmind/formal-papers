module

public import PaperLib.Probability.MarkovChain.GibbsAveraging

/-!
# Weighted $L^p(\pi)$ Norms, Markov Contractions, and Adjoint Density Propagation

Finite-state $\pi$-weighted $L^p(\pi)$ norms (`weightedLpNorm`) for $p \in [1, \infty]$,
operator norms (`weightedLpOpNorm`), Hölder and Minkowski inequalities, Markov contraction under
$\pi$-stationary row-stochastic matrices, and density propagation via `weightedAdjoint π P`
(including degenerate stationary weights $\pi \ge 0$).

## Main declarations

* `ProbabilityTheory.weightedLpNorm`, `ProbabilityTheory.weightedLpNorm_add_le`,
  `ProbabilityTheory.weightedLpNorm_mono_exponent`,
  `ProbabilityTheory.sum_mul_abs_le_weightedLpNorm`,
  `ProbabilityTheory.abs_l2Inner_le_weightedLpNorm`,
  `ProbabilityTheory.weightedLpNorm_one_sub_div_one`, `ProbabilityTheory.one_le_weightedLpNorm_div`:
  discrete $\pi$-weighted $L^p(\pi)$ norm API, Minkowski/Hölder/monotonicity inequalities, and
  total-variation/density bounds.
* `ProbabilityTheory.IsStochasticMatrix.weightedLpNorm_mulVec_le`,
  `ProbabilityTheory.weightedLpOpNorm`,
  `ProbabilityTheory.IsStochasticMatrix.weightedLpOpNorm_eq_one`: $L^p(\pi)$ contraction and
  unit operator norm for $\pi$-stationary stochastic matrices ($1 \le p \le \infty$).
* `ProbabilityTheory.isStochasticMatrix_weightedAdjoint`,
  `ProbabilityTheory.isStationaryMeasure_weightedAdjoint`,
  `ProbabilityTheory.weightedAdjoint_pow`, `ProbabilityTheory.weightedAdjoint_mulVec_div`,
  `ProbabilityTheory.weightedAdjoint_pow_mulVec_div`,
  `ProbabilityTheory.l2Inner_div_sub_one_eq_zero`,
  `ProbabilityTheory.weightedAdjoint_mulVec_div_sub_one`,
  `ProbabilityTheory.weightedLpNorm_vecMul_pow_div_le`,
  `ProbabilityTheory.weightedLpNorm_vecMul_pow_div_sub_one_le`: adjoint stochasticity,
  forward-density propagation, and $L^p(\pi)$ contraction without strict positivity of $\pi$.
* `ProbabilityTheory.biasedCycleFinThree`,
  `ProbabilityTheory.biasedCycleFinThree_weightedLp_witness`,
  `ProbabilityTheory.degenerateFinThree_vecMul_pow_div_witness`,
  `ProbabilityTheory.exists_stochastic_not_stationary_weightedLpNorm_mulVec_gt`: concrete
  `[Nontrivial (Fin 3)]` witnesses.

## References

* Jason Gaitonde, Elchanan Mossel, *On Algorithmic Robustness of Corrupted Markov Chains*,
  arXiv:2507.15176 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset Matrix

namespace ProbabilityTheory

/-! ### 1. Weighted $L^p(\pi)$ norm and basic inequalities -/

section WeightedLpNorm

private lemma bddAbove_weightedLpNorm_top_set {S : Type*} [Finite S] (π f : S → ℝ) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ x : S, 0 < π x ∧ r = |f x|}) := by
  refine ((Set.finite_univ.image (fun x : S ↦ |f x|)).insert 0).bddAbove.mono ?_
  rintro r (rfl | ⟨x, _, rfl⟩)
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨x, Set.mem_univ x, rfl⟩

variable {S : Type*} [Fintype S]

/-- The $\pi$-weighted $L^p(\pi)$ norm of $f : S \to \mathbb{R}$ for $p \in [0, \infty]$:
$\mathrm{ess\,sup}_\pi |f|$ at $p = \infty$, $0$ at $p = 0$, and
$(\sum_x \pi(x) |f(x)|^p)^{1/p}$ for $0 < p < \infty$ (guard with $\pi \ge 0$, $p \ge 1$). -/
noncomputable def weightedLpNorm (π f : S → ℝ) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then sSup (insert 0 {r : ℝ | ∃ x : S, 0 < π x ∧ r = |f x|})
  else if p = 0 then 0
  else (∑ x : S, π x * |f x| ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional equality for `ProbabilityTheory.weightedLpNorm`. -/
lemma weightedLpNorm_def (π f : S → ℝ) (p : ℝ≥0∞) :
    weightedLpNorm π f p =
      if p = ⊤ then sSup (insert 0 {r : ℝ | ∃ x : S, 0 < π x ∧ r = |f x|})
      else if p = 0 then 0
      else (∑ x : S, π x * |f x| ^ p.toReal) ^ (1 / p.toReal) := rfl

@[simp, grind =]
lemma weightedLpNorm_top (π f : S → ℝ) :
    weightedLpNorm π f ⊤ = sSup (insert 0 {r : ℝ | ∃ x : S, 0 < π x ∧ r = |f x|}) := by
  simp [weightedLpNorm_def]

@[simp, grind =]
lemma weightedLpNorm_exponent_zero (π f : S → ℝ) : weightedLpNorm π f 0 = 0 := by
  simp [weightedLpNorm_def]

lemma weightedLpNorm_of_ne_zero_ne_top (π f : S → ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    weightedLpNorm π f p = (∑ x : S, π x * |f x| ^ p.toReal) ^ (1 / p.toReal) := by
  simp [weightedLpNorm_def, hp0, hp]

@[simp, grind =]
lemma weightedLpNorm_one (π f : S → ℝ) : weightedLpNorm π f 1 = ∑ x : S, π x * |f x| := by
  rw [weightedLpNorm_of_ne_zero_ne_top π f one_ne_zero ENNReal.one_ne_top]
  simp

/-- At $p = 2$, `weightedLpNorm` agrees with `weightedL2Norm`. -/
lemma weightedLpNorm_two (π f : S → ℝ) :
    weightedLpNorm π f 2 = weightedL2Norm π f := by
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [weightedLpNorm_of_ne_zero_ne_top π f (by norm_num) h2ne, weightedL2Norm_def,
    Real.sqrt_eq_rpow]
  have hsum : ∑ x : S, π x * |f x| ^ (2 : ℝ≥0∞).toReal = ∑ x : S, π x * (f x) ^ 2 := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hsum, ENNReal.toReal_ofNat]

lemma weightedLpNorm_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) (p : ℝ≥0∞) :
    0 ≤ weightedLpNorm π f p := by
  by_cases htop : p = ⊤
  · subst htop; rw [weightedLpNorm_top]
    exact le_csSup (bddAbove_weightedLpNorm_top_set π f) (Set.mem_insert 0 _)
  · by_cases hzero : p = 0
    · subst hzero; simp
    · rw [weightedLpNorm_of_ne_zero_ne_top π f hzero htop]
      exact Real.rpow_nonneg
        (sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (Real.rpow_nonneg (abs_nonneg _) _)) _

@[simp, grind =]
lemma weightedLpNorm_zero (π : S → ℝ) (p : ℝ≥0∞) : weightedLpNorm π 0 p = 0 := by
  by_cases htop : p = ⊤
  · subst htop; rw [weightedLpNorm_top]
    refine le_antisymm (Real.sSup_le (by rintro r (rfl | ⟨_, _, rfl⟩) <;> simp) le_rfl)
      (le_csSup (bddAbove_weightedLpNorm_top_set π 0) (Set.mem_insert 0 _))
  · by_cases hzero : p = 0
    · subst hzero; simp
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hzero htop
      rw [weightedLpNorm_of_ne_zero_ne_top π 0 hzero htop]
      simp [hpos.ne', one_div]

@[simp, grind =]
lemma weightedLpNorm_neg (π f : S → ℝ) (p : ℝ≥0∞) :
    weightedLpNorm π (-f) p = weightedLpNorm π f p := by
  simp [weightedLpNorm_def, abs_neg]

@[simp]
lemma weightedLpNorm_abs (π f : S → ℝ) (p : ℝ≥0∞) :
    weightedLpNorm π (fun x ↦ |f x|) p = weightedLpNorm π f p := by
  simp [weightedLpNorm_def, abs_abs]

lemma weightedLpNorm_congr_pos {π f g : S → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hfg : ∀ x, 0 < π x → f x = g x) (p : ℝ≥0∞) :
    weightedLpNorm π f p = weightedLpNorm π g p := by
  by_cases htop : p = ⊤
  · subst htop; simp only [weightedLpNorm_top]; congr 1; ext r
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    exact or_congr_right (exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [hfg x hx])
  · by_cases hzero : p = 0
    · subst hzero; simp
    · rw [weightedLpNorm_of_ne_zero_ne_top π f hzero htop,
        weightedLpNorm_of_ne_zero_ne_top π g hzero htop]
      congr 1; refine sum_congr rfl fun x _ ↦ ?_
      rcases eq_or_lt_of_le (hπ x) with hx0 | hxpos
      · simp [← hx0]
      · rw [hfg x hxpos]

lemma abs_apply_le_weightedLpNorm_top {π : S → ℝ} {x : S} (hx : 0 < π x) (f : S → ℝ) :
    |f x| ≤ weightedLpNorm π f ⊤ := by
  rw [weightedLpNorm_top]
  exact le_csSup (bddAbove_weightedLpNorm_top_set π f) (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)

lemma weightedLpNorm_top_le_iff {π f : S → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    weightedLpNorm π f ⊤ ≤ c ↔ ∀ x : S, 0 < π x → |f x| ≤ c := by
  refine ⟨fun h x hx ↦ (abs_apply_le_weightedLpNorm_top hx f).trans h, fun h ↦ ?_⟩
  rw [weightedLpNorm_top]
  exact Real.sSup_le (by rintro r (rfl | ⟨x, hx, rfl⟩) <;> [exact hc; exact h x hx]) hc

/-- On a probability distribution $\pi$, the constant function $c$ has $L^p(\pi)$ norm $|c|$
for all $1 \le p \le \infty$. -/
theorem weightedLpNorm_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedLpNorm π (fun _ ↦ c) p = |c| := by
  by_cases htop : p = ⊤
  · subst htop; obtain ⟨x₀, hx₀⟩ := hπ.exists_pos
    exact le_antisymm ((weightedLpNorm_top_le_iff (abs_nonneg c)).mpr fun _ _ ↦ le_rfl)
      (abs_apply_le_weightedLpNorm_top hx₀ (fun _ ↦ c))
  · have hzero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hpos : 0 < p.toReal := ENNReal.toReal_pos hzero htop
    rw [weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop, ← sum_mul, hπ.sum_eq_one, one_mul,
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hpos.ne', Real.rpow_one]

lemma weightedLpNorm_smul {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (c : ℝ) (f : S → ℝ) (p : ℝ≥0∞) :
    weightedLpNorm π (c • f) p = |c| * weightedLpNorm π f p := by
  by_cases htop : p = ⊤
  · subst htop
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, weightedLpNorm_zero, abs_zero, zero_mul]
    have hcp : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · rw [weightedLpNorm_top_le_iff (mul_nonneg (abs_nonneg c) (weightedLpNorm_nonneg hπ f ⊤))]
      intro x hx
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (abs_apply_le_weightedLpNorm_top hx f) (abs_nonneg c)
    · rw [← le_div_iff₀' hcp,
        weightedLpNorm_top_le_iff (div_nonneg (weightedLpNorm_nonneg hπ (c • f) ⊤) (abs_nonneg c))]
      intro x hx; rw [le_div_iff₀' hcp]
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
        abs_apply_le_weightedLpNorm_top hx (c • f)
  · by_cases hzero : p = 0
    · subst hzero; simp
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hzero htop
      rw [weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop,
        weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop]
      have hsum : ∑ x : S, π x * |(c • f) x| ^ p.toReal =
          |c| ^ p.toReal * ∑ x : S, π x * |f x| ^ p.toReal := by
        rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
          Real.mul_rpow (abs_nonneg c) (abs_nonneg (f x))]
        ring
      have hsnn : 0 ≤ ∑ x : S, π x * |f x| ^ p.toReal :=
        sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) hsnn,
        ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hpos.ne', Real.rpow_one]

/-- Minkowski's triangle inequality for `weightedLpNorm` when $\pi \ge 0$ and
$1 \le p \le \infty$. -/
theorem weightedLpNorm_add_le {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : S → ℝ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : weightedLpNorm π (f + g) p ≤ weightedLpNorm π f p + weightedLpNorm π g p := by
  by_cases htop : p = ⊤
  · subst htop
    rw [weightedLpNorm_top_le_iff
      (add_nonneg (weightedLpNorm_nonneg hπ f ⊤) (weightedLpNorm_nonneg hπ g ⊤))]
    intro x hx
    exact (abs_add_le (f x) (g x)).trans
      (add_le_add (abs_apply_le_weightedLpNorm_top hx f) (abs_apply_le_weightedLpNorm_top hx g))
  · have hzero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    let w : S → ℝ := fun x ↦ π x ^ (1 / p.toReal)
    have hw (h : S → ℝ) :
        ∑ x : S, |w x * h x| ^ p.toReal = ∑ x : S, π x * |h x| ^ p.toReal := by
      refine sum_congr rfl fun x _ ↦ ?_
      have hwnn : 0 ≤ w x := Real.rpow_nonneg (hπ x) _
      rw [abs_mul, abs_of_nonneg hwnn, Real.mul_rpow hwnn (abs_nonneg (h x)),
        ← Real.rpow_mul (hπ x), one_div_mul_cancel hpos.ne', Real.rpow_one]
    have hmink := Real.Lp_add_le univ (fun x ↦ w x * f x) (fun x ↦ w x * g x) hp1
    have hadd : ∑ x : S, |w x * f x + w x * g x| ^ p.toReal =
        ∑ x : S, π x * |(f + g) x| ^ p.toReal := by
      rw [← hw (f + g)]; exact sum_congr rfl fun x _ ↦ by rw [← mul_add, Pi.add_apply]
    rw [hadd, hw f, hw g] at hmink
    simpa only [weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop] using hmink

/-- Monotonicity of `weightedLpNorm` in the exponent $1 \le p \le p' \le \infty$ when $\pi$ is
a probability distribution. -/
theorem weightedLpNorm_mono_exponent {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) {p p' : ℝ≥0∞}
    (hp : 1 ≤ p) (hpp' : p ≤ p') : weightedLpNorm π f p ≤ weightedLpNorm π f p' := by
  by_cases htop' : p' = ⊤
  · subst htop'
    by_cases htop : p = ⊤
    · subst htop; exact le_rfl
    · have hzero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
      have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
      rw [weightedLpNorm_of_ne_zero_ne_top π f hzero htop]
      have hsum : ∑ x : S, π x * |f x| ^ p.toReal ≤ weightedLpNorm π f ⊤ ^ p.toReal := by
        calc ∑ x : S, π x * |f x| ^ p.toReal
            ≤ ∑ x : S, π x * weightedLpNorm π f ⊤ ^ p.toReal := sum_le_sum fun x _ ↦ by
              rcases eq_or_lt_of_le (hπ.nonneg x) with hx0 | hxpos
              · simp [← hx0]
              · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
                  (abs_apply_le_weightedLpNorm_top hxpos f) hpos.le) (hπ.nonneg x)
          _ = weightedLpNorm π f ⊤ ^ p.toReal := by rw [← sum_mul, hπ.sum_eq_one, one_mul]
      calc (∑ x : S, π x * |f x| ^ p.toReal) ^ (1 / p.toReal)
          ≤ (weightedLpNorm π f ⊤ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow
              (sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (Real.rpow_nonneg (abs_nonneg _) _))
              hsum (by positivity)
        _ = weightedLpNorm π f ⊤ := by
            rw [← Real.rpow_mul (weightedLpNorm_nonneg hπ.nonneg f ⊤),
              mul_one_div_cancel hpos.ne', Real.rpow_one]
  · have htop : p ≠ ⊤ := (lt_of_le_of_lt hpp' (lt_top_iff_ne_top.mpr htop')).ne
    have hzero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hzero' : p' ≠ 0 := (lt_of_lt_of_le zero_lt_one (hp.trans hpp')).ne'
    have hpos : 0 < p.toReal := ENNReal.toReal_pos hzero htop
    have hpos' : 0 < p'.toReal := ENNReal.toReal_pos hzero' htop'
    have hα : 1 ≤ p'.toReal / p.toReal :=
      (one_le_div hpos).mpr ((ENNReal.toReal_le_toReal htop htop').mpr hpp')
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow univ π
      (fun x ↦ |f x| ^ p.toReal) (fun x _ ↦ hπ.nonneg x) hπ.sum_eq_one
      (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα
    have hrpow : ∀ x : S, (|f x| ^ p.toReal) ^ (p'.toReal / p.toReal) = |f x| ^ p'.toReal :=
      fun x ↦ by rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hpos.ne']
    simp_rw [hrpow] at hjensen
    rw [weightedLpNorm_of_ne_zero_ne_top π f hzero htop,
      weightedLpNorm_of_ne_zero_ne_top π f hzero' htop']
    have hsnn : 0 ≤ ∑ x : S, π x * |f x| ^ p.toReal :=
      sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (Real.rpow_nonneg (abs_nonneg _) _)
    calc (∑ x : S, π x * |f x| ^ p.toReal) ^ (1 / p.toReal)
        = ((∑ x : S, π x * |f x| ^ p.toReal) ^ (p'.toReal / p.toReal)) ^ (1 / p'.toReal) := by
          rw [← Real.rpow_mul hsnn,
            show (p'.toReal / p.toReal) * (1 / p'.toReal) = 1 / p.toReal from by
              field_simp [hpos'.ne']]
      _ ≤ (∑ x : S, π x * |f x| ^ p'.toReal) ^ (1 / p'.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hsnn _) hjensen (by positivity)

private lemma sum_mul_abs_le_one_top {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : S → ℝ) :
    ∑ x : S, π x * |f x * g x| ≤ weightedLpNorm π f 1 * weightedLpNorm π g ⊤ := by
  rw [weightedLpNorm_one, sum_mul]
  refine sum_le_sum fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hπ x) with hx0 | hxpos
  · simp [← hx0]
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_apply_le_weightedLpNorm_top hxpos g) (abs_nonneg _))
      hxpos.le

/-- Hölder's inequality for `weightedLpNorm` in absolute-sum form when $\pi \ge 0$. -/
theorem sum_mul_abs_le_weightedLpNorm {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : S → ℝ)
    {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q] :
    ∑ x : S, π x * |f x * g x| ≤ weightedLpNorm π f p * weightedLpNorm π g q := by
  by_cases hp1 : p = 1
  · have hq : q = ⊤ := by have h := hpq.inv_add_inv_eq_one; rw [hp1] at h; simpa using h
    rw [hp1, hq]; exact sum_mul_abs_le_one_top hπ f g
  · by_cases hptop : p = ⊤
    · have hq : q = 1 := by have h := hpq.inv_add_inv_eq_one; rw [hptop] at h; simpa using h
      rw [hptop, hq, mul_comm (weightedLpNorm π f ⊤)]
      simpa only [mul_comm (f _) (g _)] using sum_mul_abs_le_one_top hπ g f
    · have hp_gt : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr
          (lt_of_le_of_ne hpq.one_le (Ne.symm hp1))
      have hr : p.toReal.HolderConjugate q.toReal := hpq.toReal hp_gt
      have hp_ne : p ≠ 0 ∧ p ≠ ⊤ := ENNReal.toReal_ne_zero.mp hr.left_pos.ne'
      have hq_ne : q ≠ 0 ∧ q ≠ ⊤ := ENNReal.toReal_ne_zero.mp hr.right_pos.ne'
      let u : S → ℝ := fun x ↦ π x ^ (1 / p.toReal) * |f x|
      let v : S → ℝ := fun x ↦ π x ^ (1 / q.toReal) * |g x|
      have hhold := Real.inner_le_Lp_mul_Lq univ u v hr
      have huv : ∑ x : S, u x * v x = ∑ x : S, π x * |f x * g x| := by
        refine sum_congr rfl fun x _ ↦ ?_
        have hsum_inv : 1 / p.toReal + 1 / q.toReal = 1 := by
          simpa [one_div] using hr.inv_add_inv_eq_one
        calc u x * v x = (π x ^ (1 / p.toReal) * π x ^ (1 / q.toReal)) * (|f x| * |g x|) := by
              dsimp only [u, v]; ring
          _ = π x ^ (1 / p.toReal + 1 / q.toReal) * |f x * g x| := by
              rw [← Real.rpow_add' (hπ x) (by rw [hsum_inv]; exact one_ne_zero), abs_mul]
          _ = π x * |f x * g x| := by rw [hsum_inv, Real.rpow_one]
      have hnorm_uv (w : S → ℝ) (r : ℝ) (hr0 : r ≠ 0) :
          ∑ x : S, abs (π x ^ (1 / r) * |w x|) ^ r = ∑ x : S, π x * |w x| ^ r := by
        refine sum_congr rfl fun x _ ↦ ?_
        have hwnn : 0 ≤ π x ^ (1 / r) := Real.rpow_nonneg (hπ x) _
        rw [abs_mul, abs_of_nonneg hwnn, abs_abs, Real.mul_rpow hwnn (abs_nonneg _),
          ← Real.rpow_mul (hπ x), one_div_mul_cancel hr0, Real.rpow_one]
      rw [huv, hnorm_uv f p.toReal hr.left_pos.ne', hnorm_uv g q.toReal hr.right_pos.ne'] at hhold
      rwa [weightedLpNorm_of_ne_zero_ne_top π f hp_ne.1 hp_ne.2,
        weightedLpNorm_of_ne_zero_ne_top π g hq_ne.1 hq_ne.2]

/-- Hölder's inequality for the weighted inner product `l2Inner` when $\pi \ge 0$. -/
theorem abs_l2Inner_le_weightedLpNorm {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : S → ℝ)
    {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q] :
    |l2Inner π f g| ≤ weightedLpNorm π f p * weightedLpNorm π g q := by
  rw [l2Inner_def]
  have hle : |∑ x : S, π x * (f x * g x)| ≤ ∑ x : S, π x * |f x * g x| :=
    (abs_sum_le_sum_abs _ _).trans_eq
      (sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg (hπ x)])
  exact hle.trans (sum_mul_abs_le_weightedLpNorm hπ f g)

/-- For $\pi \ge 0$ and $\nu$ absolutely continuous with respect to $\pi$, the $L^1(\pi)$ norm
of the centered density $\nu / \pi - 1$ equals $\sum_x |\pi(x) - \nu(x)|$. -/
theorem weightedLpNorm_one_sub_div_one {π ν : S → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (habs : ∀ x, π x = 0 → ν x = 0) :
    weightedLpNorm π (fun x ↦ ν x / π x - 1) 1 = ∑ x : S, |π x - ν x| := by
  rw [weightedLpNorm_one]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hπ x) with hx0 | hxpos
  · simp [← hx0, habs x hx0.symm]
  · have h1 : π x * |ν x / π x - 1| = |π x| * |ν x / π x - 1| := by rw [abs_of_pos hxpos]
    rw [h1, ← abs_mul, mul_sub, mul_div_cancel₀ _ hxpos.ne', mul_one, abs_sub_comm]

/-- For $\pi \ge 0$ and $\nu$ absolutely continuous with respect to $\pi$, the $L^1(\pi)$ norm
of $\nu / \pi - 1$ equals $2\,d_{\mathrm{TV}}(\nu, \pi)$. -/
theorem weightedLpNorm_one_sub_div_one_eq_two_mul_tvDistVec {π ν : S → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (habs : ∀ x, π x = 0 → ν x = 0) :
    weightedLpNorm π (fun x ↦ ν x / π x - 1) 1 = 2 * tvDistVec ν π := by
  rw [weightedLpNorm_one_sub_div_one hπ habs, tvDistVec_apply,
    show ∑ x : S, |π x - ν x| = ∑ x : S, |ν x - π x| from sum_congr rfl fun _ _ ↦ abs_sub_comm _ _]
  ring

/-- For $\pi \ge 0$ and a probability distribution $\nu \ll \pi$, the density $\nu / \pi$
has unit $L^1(\pi)$ norm. -/
theorem weightedLpNorm_one_div_eq_one {π ν : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (hν : IsProbDist ν)
    (habs : ∀ x, π x = 0 → ν x = 0) :
    weightedLpNorm π (fun x ↦ ν x / π x) 1 = 1 := by
  rw [weightedLpNorm_one]
  calc ∑ x : S, π x * |ν x / π x| = ∑ x : S, ν x := sum_congr rfl fun x _ ↦ ?_
    _ = 1 := hν.sum_eq_one
  rcases eq_or_lt_of_le (hπ x) with hx0 | hxpos
  · simp [← hx0, habs x hx0.symm]
  · rw [abs_of_nonneg (div_nonneg (hν.nonneg x) hxpos.le), mul_div_cancel₀ _ hxpos.ne']

/-- For probability distributions $\pi, \nu$ with $\nu \ll \pi$ and $1 \le p \le \infty$, the
density $\nu / \pi$ satisfies $1 \le \|\nu / \pi\|_{L^p(\pi)}$. -/
theorem one_le_weightedLpNorm_div {π ν : S → ℝ} (hπ : IsProbDist π) (hν : IsProbDist ν)
    (habs : ∀ x, π x = 0 → ν x = 0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    1 ≤ weightedLpNorm π (fun x ↦ ν x / π x) p := by
  rw [← weightedLpNorm_one_div_eq_one hπ.nonneg hν habs]
  exact weightedLpNorm_mono_exponent hπ _ le_rfl hp

end WeightedLpNorm

/-! ### 2. Markov contraction in $L^p(\pi)$ and operator norm -/

section Contraction

variable {S : Type*} [Fintype S]

private lemma pos_of_pos_of_isStationaryMeasure {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {x y : S} (hx : 0 < π x) (hxy : 0 < P x y) : 0 < π y := by
  have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
  simp only [Matrix.vecMul, dotProduct] at hy
  exact lt_of_lt_of_le (mul_pos hx hxy)
    ((single_le_sum (fun z _ ↦ mul_nonneg (hπ z) (hP.nonneg z y)) (mem_univ x)).trans_eq hy)

/-- A row-stochastic matrix $P$ with stationary weight $\pi \ge 0$ is a contraction on $L^p(\pi)$
for every $1 \le p \le \infty$: $\|P f\|_{L^p(\pi)} \le \|f\|_{L^p(\pi)}$. -/
theorem IsStochasticMatrix.weightedLpNorm_mulVec_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (f : S → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedLpNorm π (P *ᵥ f) p ≤ weightedLpNorm π f p := by
  by_cases htop : p = ⊤
  · subst htop
    rw [weightedLpNorm_top_le_iff (weightedLpNorm_nonneg hπ f ⊤)]
    intro x hx
    calc |(P *ᵥ f) x| = |∑ y : S, P x y * f y| := rfl
      _ ≤ ∑ y : S, |P x y * f y| := abs_sum_le_sum_abs _ _
      _ = ∑ y : S, P x y * |f y| :=
          sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hP.nonneg x y)]
      _ ≤ ∑ y : S, P x y * weightedLpNorm π f ⊤ := sum_le_sum fun y _ ↦ by
          rcases eq_or_lt_of_le (hP.nonneg x y) with hxy0 | hxypos
          · simp [← hxy0]
          · exact mul_le_mul_of_nonneg_left (abs_apply_le_weightedLpNorm_top
              (pos_of_pos_of_isStationaryMeasure hP hstat hπ hx hxypos) f) hxypos.le
      _ = weightedLpNorm π f ⊤ := by rw [← sum_mul, hP.row_sum x, one_mul]
  · have hzero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    have hpt (x : S) : |(P *ᵥ f) x| ^ p.toReal ≤ ∑ y : S, P x y * |f y| ^ p.toReal := by
      have habs : |(P *ᵥ f) x| ≤ ∑ y : S, P x y * |f y| :=
        (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hP.nonneg x y)])
      exact (Real.rpow_le_rpow (abs_nonneg _) habs hpos.le).trans
        (Real.rpow_arith_mean_le_arith_mean_rpow univ (P x) (fun y ↦ |f y|)
          (fun y _ ↦ hP.nonneg x y) (hP.row_sum x) (fun _ _ ↦ abs_nonneg _) hp1)
    have hsum : ∑ x : S, π x * |(P *ᵥ f) x| ^ p.toReal ≤ ∑ y : S, π y * |f y| ^ p.toReal := by
      calc ∑ x : S, π x * |(P *ᵥ f) x| ^ p.toReal
          ≤ ∑ x : S, π x * ∑ y : S, P x y * |f y| ^ p.toReal :=
            sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hπ x)
        _ = ∑ y : S, (∑ x : S, π x * P x y) * |f y| ^ p.toReal := by
            simp_rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun y _ ↦ ?_
            rw [sum_mul]; exact sum_congr rfl fun x _ ↦ by ring
        _ = ∑ y : S, π y * |f y| ^ p.toReal := sum_congr rfl fun y _ ↦ by
            have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
            simp only [Matrix.vecMul, dotProduct] at hy; rw [hy]
    rw [weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop,
      weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop]
    exact Real.rpow_le_rpow
      (sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (Real.rpow_nonneg (abs_nonneg _) _))
      hsum (by positivity)

/-- Iterated $L^p(\pi)$ contraction for powers $P^k$ of a $\pi$-stationary stochastic matrix. -/
theorem IsStochasticMatrix.weightedLpNorm_pow_mulVec_le [DecidableEq S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (f : S → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) :
    weightedLpNorm π (P ^ k *ᵥ f) p ≤ weightedLpNorm π f p :=
  (hP.pow k).weightedLpNorm_mulVec_le (hstat.pow k) hπ f hp

/-- The $L^p(\pi) \to L^p(\pi)$ operator norm of a finite matrix $M$:
$\sup\{\|M f\|_{L^p(\pi)} : \|f\|_{L^p(\pi)} \le 1\}$ (with $0$ inserted). -/
noncomputable def weightedLpOpNorm (π : S → ℝ) (M : Matrix S S ℝ) (p : ℝ≥0∞) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ f : S → ℝ, weightedLpNorm π f p ≤ 1 ∧ r = weightedLpNorm π (M *ᵥ f) p})

/-- Definitional equality for `ProbabilityTheory.weightedLpOpNorm`. -/
lemma weightedLpOpNorm_def (π : S → ℝ) (M : Matrix S S ℝ) (p : ℝ≥0∞) :
    weightedLpOpNorm π M p =
      sSup (insert 0 {r : ℝ | ∃ f : S → ℝ,
        weightedLpNorm π f p ≤ 1 ∧ r = weightedLpNorm π (M *ᵥ f) p}) := rfl

lemma weightedLpOpNorm_le_of_mulVec_le {π : S → ℝ} {M : Matrix S S ℝ} {p : ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ f : S → ℝ, weightedLpNorm π (M *ᵥ f) p ≤ C * weightedLpNorm π f p) :
    weightedLpOpNorm π M p ≤ C := by
  rw [weightedLpOpNorm_def]
  exact Real.sSup_le
    (by rintro r (rfl | ⟨f, hf, rfl⟩) <;> [exact hC; exact (hbound f).trans (by nlinarith)]) hC

/-- Every $\pi$-stationary row-stochastic matrix $P$ for a probability distribution $\pi$ has unit
$L^p(\pi) \to L^p(\pi)$ operator norm for all $1 \le p \le \infty$. -/
theorem IsStochasticMatrix.weightedLpOpNorm_eq_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : weightedLpOpNorm π P p = 1 := by
  have hbdd : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ f : S → ℝ,
      weightedLpNorm π f p ≤ 1 ∧ r = weightedLpNorm π (P *ᵥ f) p}) :=
    ⟨1, by rintro r (rfl | ⟨f, hf, rfl⟩) <;>
           [exact zero_le_one; exact (hP.weightedLpNorm_mulVec_le hstat hπ.nonneg f hp).trans hf]⟩
  refine le_antisymm
    (weightedLpOpNorm_le_of_mulVec_le zero_le_one fun f ↦ by
      rw [one_mul]; exact hP.weightedLpNorm_mulVec_le hstat hπ.nonneg f hp)
    ?_
  have h1 : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext x; simp [Matrix.mulVec, dotProduct, hP.row_sum x]
  have hnorm : weightedLpNorm π (fun _ : S ↦ (1 : ℝ)) p = 1 := by
    simpa using weightedLpNorm_const hπ 1 hp
  rw [weightedLpOpNorm_def]
  exact le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨fun _ ↦ 1, hnorm.le, by rw [h1, hnorm]⟩)

end Contraction

/-! ### 3. Adjoint stochastic matrix and density propagation -/

section AdjointDensity

variable {S : Type*} [Fintype S]

/-- When $P$ is row-stochastic, $\pi$ is stationary for $P$, and $\pi > 0$, the weighted adjoint
`weightedAdjoint π P` is row-stochastic. -/
theorem isStochasticMatrix_weightedAdjoint {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) :
    IsStochasticMatrix (weightedAdjoint π P) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [weightedAdjoint_apply]
    exact mul_nonneg (div_nonneg (hπ y).le (hπ x).le) (hP.nonneg y x)
  · simp only [weightedAdjoint_apply]
    calc ∑ y : S, (π y / π x) * P y x
        = (∑ y : S, π y * P y x) / π x := by
          rw [sum_div]; exact sum_congr rfl fun y _ ↦ by ring
      _ = π x / π x := by
          have hx := congrFun ((isStationaryMeasure_iff P π).mp hstat) x
          simp only [Matrix.vecMul, dotProduct] at hx; rw [hx]
      _ = 1 := div_self (hπ x).ne'

/-- When every row of $P$ sums to $1$ and $\pi$ is nowhere zero, $\pi$ is stationary for
`weightedAdjoint π P`. -/
theorem isStationaryMeasure_weightedAdjoint {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, π x ≠ 0) :
    IsStationaryMeasure (weightedAdjoint π P) π := by
  rw [isStationaryMeasure_iff]; ext y
  simp only [Matrix.vecMul, dotProduct, weightedAdjoint_apply]
  calc ∑ x : S, π x * ((π y / π x) * P y x)
      = ∑ x : S, π y * P y x := sum_congr rfl fun x _ ↦ by field_simp [hπ x]
    _ = π y * ∑ x : S, P y x := (mul_sum ..).symm
    _ = π y := by rw [hP.row_sum y, mul_one]

/-- Powers commute with `weightedAdjoint π` when $\pi$ is nowhere zero. -/
theorem weightedAdjoint_pow [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, π x ≠ 0)
    (P : Matrix S S ℝ) (k : ℕ) :
    (weightedAdjoint π P) ^ k = weightedAdjoint π (P ^ k) := by
  induction k with
  | zero => simp [weightedAdjoint_one hπ]
  | succ k ih => rw [pow_succ, ih, pow_succ', weightedAdjoint_mul hπ]

/-- Action of `weightedAdjoint π P` on a density $\mu / \pi$ pushes $\mu$ forward by $P$
when $\pi$ is nowhere zero. -/
theorem weightedAdjoint_mulVec_div {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) (P : Matrix S S ℝ)
    (μ : S → ℝ) :
    weightedAdjoint π P *ᵥ (fun x ↦ μ x / π x) = fun x ↦ (μ ᵥ* P) x / π x := by
  ext x
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, weightedAdjoint_apply, sum_div]
  exact sum_congr rfl fun y _ ↦ by field_simp [hπ x, hπ y]

/-- Iterated action of `(weightedAdjoint π P) ^ k` on $\mu / \pi$ pushes $\mu$ forward by $P^k$
when $\pi$ is nowhere zero. -/
theorem weightedAdjoint_pow_mulVec_div [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, π x ≠ 0)
    (P : Matrix S S ℝ) (μ : S → ℝ) (k : ℕ) :
    (weightedAdjoint π P) ^ k *ᵥ (fun x ↦ μ x / π x) = fun x ↦ (μ ᵥ* P ^ k) x / π x := by
  rw [weightedAdjoint_pow hπ, weightedAdjoint_mulVec_div hπ]

/-- For probability distributions $\pi, \mu$ with $\mu \ll \pi$, the centered density
$\mu / \pi - 1$ is $\pi$-orthogonal to the constant vector $\mathbf{1}$. -/
theorem l2Inner_div_sub_one_eq_zero {π μ : S → ℝ} (hπ : IsProbDist π) (hμ : IsProbDist μ)
    (habs : ∀ x, π x = 0 → μ x = 0) :
    l2Inner π (fun x ↦ μ x / π x - 1) (fun _ ↦ 1) = 0 := by
  rw [l2Inner_def]
  have hterm : ∑ x : S, π x * ((μ x / π x - 1) * 1) = ∑ x : S, (μ x - π x) :=
    sum_congr rfl fun x _ ↦ by
      by_cases hx : π x = 0
      · simp [hx, habs x hx]
      · field_simp [hx]
  rw [hterm, sum_sub_distrib, hμ.sum_eq_one, hπ.sum_eq_one, sub_self]

/-- When $\pi$ is nowhere zero and stationary for $P$, `weightedAdjoint π P` fixes $\mathbf{1}$. -/
lemma weightedAdjoint_mulVec_one {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) {P : Matrix S S ℝ}
    (hstat : IsStationaryMeasure P π) :
    weightedAdjoint π P *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, weightedAdjoint_apply, mul_one]
  calc ∑ y : S, (π y / π x) * P y x
      = (∑ y : S, π y * P y x) / π x := by rw [sum_div]; exact sum_congr rfl fun y _ ↦ by ring
    _ = π x / π x := by
        have hx := congrFun ((isStationaryMeasure_iff P π).mp hstat) x
        simp only [Matrix.vecMul, dotProduct] at hx; rw [hx]
    _ = 1 := div_self (hπ x)

/-- Action of `weightedAdjoint π P` on the centered density $\mu / \pi - 1$ when $\pi$ is
nowhere zero and stationary for $P$. -/
theorem weightedAdjoint_mulVec_div_sub_one {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) {P : Matrix S S ℝ}
    (hstat : IsStationaryMeasure P π) (μ : S → ℝ) :
    weightedAdjoint π P *ᵥ (fun x ↦ μ x / π x - 1) = fun x ↦ (μ ᵥ* P) x / π x - 1 := by
  rw [show (fun x ↦ μ x / π x - 1) = (fun x ↦ μ x / π x) - fun _ ↦ 1 from rfl,
    Matrix.mulVec_sub, weightedAdjoint_mulVec_div hπ, weightedAdjoint_mulVec_one hπ hstat]
  rfl

private lemma sum_subtype_pos (p : S → Prop) [DecidablePred p] (g : S → ℝ)
    (hg : ∀ x, ¬ p x → g x = 0) :
    ∑ x : {x : S // p x}, g x.val = ∑ x : S, g x := by
  have hsub : ∑ x : {x : S // p x}, g x.val = ∑ x ∈ univ.filter p, g x := by
    symm; exact Finset.sum_subtype (univ.filter p) (p := p) (fun x ↦ by simp) g
  rw [hsub, sum_filter]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : p x <;> simp [hx, hg x]

private lemma weightedLpNorm_subtype_pos {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ)
    (p : ℝ≥0∞) [DecidablePred (fun x : S ↦ 0 < π x)] :
    weightedLpNorm π f p =
      weightedLpNorm (fun x : {x : S // 0 < π x} ↦ π x.val)
        (fun x : {x : S // 0 < π x} ↦ f x.val) p := by
  by_cases htop : p = ⊤
  · subst htop; simp only [weightedLpNorm_top]; congr 1; ext r
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Subtype.exists]
    exact or_congr_right ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, hx, h⟩, fun ⟨x, hx, _, h⟩ ↦ ⟨x, hx, h⟩⟩
  · by_cases hzero : p = 0
    · subst hzero; simp
    · rw [weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop,
        weightedLpNorm_of_ne_zero_ne_top _ _ hzero htop]
      congr 1; symm
      exact sum_subtype_pos (fun x ↦ 0 < π x) (fun x ↦ π x * |f x| ^ p.toReal) fun x hx ↦ by
        simp [le_antisymm (not_lt.mp hx) (hπ x)]

/-- Without assuming $\pi > 0$ everywhere, pushing forward any measure $\mu$ absolutely
continuous with respect to $\pi$ under a $\pi$-stationary stochastic matrix $P$ contracts
the $L^p(\pi)$ norm of the density $\mu / \pi$ for all $1 \le p \le \infty$. -/
theorem weightedLpNorm_vecMul_pow_div_le [DecidableEq S] {P : Matrix S S ℝ} {π μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 ≤ π x) (hstat : IsStationaryMeasure P π)
    (habs : ∀ x, π x = 0 → μ x = 0) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) :
    weightedLpNorm π (fun x ↦ (μ ᵥ* P ^ k) x / π x) p ≤
      weightedLpNorm π (fun x ↦ μ x / π x) p := by
  classical
  let Spos := {x : S // 0 < π x}
  let π_sub : Spos → ℝ := fun x ↦ π x.val
  let P_sub : Matrix Spos Spos ℝ := fun x y ↦ P x.val y.val
  let μ_sub : Spos → ℝ := fun x ↦ μ x.val
  have hπ_pos : ∀ x : Spos, 0 < π_sub x := fun x ↦ x.property
  have hclosed (m : ℕ) {x y : S} (hx : 0 < π x) (hy : π y = 0) : (P ^ m) x y = 0 := by
    by_contra hne
    have hpos : 0 < (P ^ m) x y := lt_of_le_of_ne ((hP.pow m).nonneg x y) (Ne.symm hne)
    linarith [pos_of_pos_of_isStationaryMeasure (hP.pow m) (hstat.pow m) hπ hx hpos]
  have hP_sub : IsStochasticMatrix P_sub := by
    refine ⟨fun x y ↦ hP.nonneg x.val y.val, fun x ↦ ?_⟩
    exact (sum_subtype_pos (fun z ↦ 0 < π z) (fun y ↦ P x.val y) fun y hy ↦ by
      simpa using hclosed 1 x.property (le_antisymm (not_lt.mp hy) (hπ y))).trans (hP.row_sum x.val)
  have hstat_sub : IsStationaryMeasure P_sub π_sub := by
    rw [isStationaryMeasure_iff]; ext y; simp only [Matrix.vecMul, dotProduct]
    refine (sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ π x * P x y.val) fun x hx ↦ by
      simp [le_antisymm (not_lt.mp hx) (hπ x)]).trans ?_
    have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y.val
    simpa [Matrix.vecMul, dotProduct] using hy
  have hpow_sub (m : ℕ) (x y : Spos) : (P_sub ^ m) x y = (P ^ m) x.val y.val := by
    induction m generalizing x y with
    | zero =>
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, Subtype.ext_iff.not.mp hxy]
    | succ m ih =>
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        simp_rw [show ∀ z : Spos, (P_sub ^ m) x z * P_sub z y =
            (P ^ m) x.val z.val * P z.val y.val from
          fun z ↦ by rw [ih x z]]
        exact sum_subtype_pos (fun w ↦ 0 < π w) (fun z ↦ (P ^ m) x.val z * P z y.val) fun z hz ↦ by
          simp [hclosed m x.property (le_antisymm (not_lt.mp hz) (hπ z))]
  have hvec_sub (y : Spos) : (μ_sub ᵥ* P_sub ^ k) y = (μ ᵥ* P ^ k) y.val := by
    simp only [Matrix.vecMul, dotProduct]
    simp_rw [show ∀ x : Spos, μ_sub x * (P_sub ^ k) x y = μ x.val * (P ^ k) x.val y.val from
      fun x ↦ by rw [hpow_sub k x y]]
    exact sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ μ x * (P ^ k) x y.val) fun x hx ↦ by
      simp [habs x (le_antisymm (not_lt.mp hx) (hπ x))]
  have hcon :=
    (isStochasticMatrix_weightedAdjoint hP_sub hstat_sub hπ_pos).weightedLpNorm_pow_mulVec_le
      (isStationaryMeasure_weightedAdjoint hP_sub (fun x ↦ (hπ_pos x).ne'))
      (fun x ↦ (hπ_pos x).le) (fun x ↦ μ_sub x / π_sub x) hp k
  rw [weightedAdjoint_pow_mulVec_div (fun x ↦ (hπ_pos x).ne') P_sub μ_sub k] at hcon
  have hcon' : weightedLpNorm π_sub (fun x : Spos ↦ (μ ᵥ* P ^ k) x.val / π x.val) p ≤
      weightedLpNorm π_sub (fun x : Spos ↦ μ x.val / π x.val) p := by
    simpa only [hvec_sub] using hcon
  rw [weightedLpNorm_subtype_pos hπ (fun x ↦ (μ ᵥ* P ^ k) x / π x) p,
    weightedLpNorm_subtype_pos hπ (fun x ↦ μ x / π x) p]
  exact hcon'

/-- Centered density contraction without strict positivity of $\pi$: for any $\mu \ll \pi$ and
$1 \le p \le \infty$, $\|(\mu P^k)/\pi - 1\|_{L^p(\pi)} \le \|\mu/\pi - 1\|_{L^p(\pi)}$. -/
theorem weightedLpNorm_vecMul_pow_div_sub_one_le [DecidableEq S] {P : Matrix S S ℝ} {π μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 ≤ π x) (hstat : IsStationaryMeasure P π)
    (habs : ∀ x, π x = 0 → μ x = 0) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) :
    weightedLpNorm π (fun x ↦ (μ ᵥ* P ^ k) x / π x - 1) p ≤
      weightedLpNorm π (fun x ↦ μ x / π x - 1) p := by
  have habs_sub : ∀ x, π x = 0 → (μ - π) x = 0 := fun x hx ↦ by simp [habs x hx, hx]
  have hstat_k : π ᵥ* P ^ k = π := (isStationaryMeasure_iff _ _).mp (hstat.pow k)
  rw [weightedLpNorm_congr_pos hπ (fun x hx ↦ by
        rw [Matrix.sub_vecMul, Pi.sub_apply, hstat_k]; field_simp [hx.ne'] :
        ∀ x, 0 < π x → (μ ᵥ* P ^ k) x / π x - 1 = ((μ - π) ᵥ* P ^ k) x / π x) p,
    weightedLpNorm_congr_pos hπ (fun x hx ↦ by
        rw [Pi.sub_apply]; field_simp [hx.ne'] :
        ∀ x, 0 < π x → μ x / π x - 1 = (μ - π) x / π x) p]
  exact weightedLpNorm_vecMul_pow_div_le hP hπ hstat habs_sub hp k

end AdjointDensity

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 3` -/

section Witnesses

/-- Biased 3-cycle transition matrix on `Fin 3`: step $i \mapsto i + 1$ with probability $2/3$
and stay at $i$ with probability $1/3$. -/
noncomputable def biasedCycleFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then (2 / 3 : ℝ) else if j = i then (1 / 3 : ℝ) else 0

lemma biasedCycleFinThree_def :
    biasedCycleFinThree = Matrix.of
      (fun i j : Fin 3 ↦ if j = i + 1 then (2 / 3 : ℝ) else if j = i then (1 / 3 : ℝ) else 0) :=
  rfl

@[simp, grind =]
lemma biasedCycleFinThree_apply (i j : Fin 3) :
    biasedCycleFinThree i j =
      if j = i + 1 then (2 / 3 : ℝ) else if j = i then (1 / 3 : ℝ) else 0 := rfl

private lemma isProbDist_unifFinThree : IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- `biasedCycleFinThree` is row-stochastic on `Fin 3`. -/
lemma isStochasticMatrix_biasedCycleFinThree : IsStochasticMatrix biasedCycleFinThree := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [biasedCycleFinThree_apply]; split_ifs <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three, biasedCycleFinThree_apply]

/-- The uniform distribution `(1/3, 1/3, 1/3)` is stationary for `biasedCycleFinThree`. -/
lemma isStationaryMeasure_biasedCycleFinThree :
    IsStationaryMeasure biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  rw [isStationaryMeasure_iff]; ext j
  fin_cases j <;>
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, biasedCycleFinThree_apply]

/-- `biasedCycleFinThree` is not reversible with respect to any strictly positive weight. -/
lemma not_isReversibleMeasure_biasedCycleFinThree :
    ∀ π : Fin 3 → ℝ, (∀ x, 0 < π x) → ¬ IsReversibleMeasure biasedCycleFinThree π := by
  intro π hπ hrev
  have h01 := hrev 0 1
  simp only [biasedCycleFinThree_apply] at h01
  norm_num at h01
  linarith [hπ 0]

/-- Concrete `[Nontrivial (Fin 3)]` witness for the non-reversible biased 3-cycle: its weighted
adjoint differs from itself while remaining row-stochastic and uniform-stationary, its $L^p(\pi)$
operator norm equals $1$ for all $1 \le p \le \infty$, and it strictly contracts a non-constant
vector in $L^2(\pi)$. -/
theorem biasedCycleFinThree_weightedLp_witness :
    Nontrivial (Fin 3) ∧
      IsStochasticMatrix biasedCycleFinThree ∧
      IsStationaryMeasure biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      weightedAdjoint (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) biasedCycleFinThree ≠
        biasedCycleFinThree ∧
      IsStochasticMatrix (weightedAdjoint (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) biasedCycleFinThree) ∧
      IsStationaryMeasure (weightedAdjoint (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) biasedCycleFinThree)
        (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p →
        weightedLpOpNorm (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) biasedCycleFinThree p = 1) ∧
      weightedLpNorm (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
        (biasedCycleFinThree *ᵥ (fun i : Fin 3 ↦ if i = 0 then 1 else 0)) 2 <
        weightedLpNorm (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
          (fun i : Fin 3 ↦ if i = 0 then 1 else 0) 2 := by
  have hπ_pos : ∀ _ : Fin 3, (0 : ℝ) < 1 / 3 := fun _ ↦ by norm_num
  refine ⟨inferInstance, isStochasticMatrix_biasedCycleFinThree,
    isStationaryMeasure_biasedCycleFinThree, ?_,
    isStochasticMatrix_weightedAdjoint isStochasticMatrix_biasedCycleFinThree
      isStationaryMeasure_biasedCycleFinThree hπ_pos,
    isStationaryMeasure_weightedAdjoint isStochasticMatrix_biasedCycleFinThree
      (fun x ↦ (hπ_pos x).ne'),
    fun _ hp ↦ isStochasticMatrix_biasedCycleFinThree.weightedLpOpNorm_eq_one
      isProbDist_unifFinThree isStationaryMeasure_biasedCycleFinThree hp, ?_⟩
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [weightedAdjoint_apply, biasedCycleFinThree_apply] at h01
    norm_num at h01
  · rw [weightedLpNorm_two, weightedLpNorm_two, weightedL2Norm_def, weightedL2Norm_def]
    refine Real.sqrt_lt_sqrt (sum_nonneg fun x _ ↦ mul_nonneg (hπ_pos x).le (sq_nonneg _)) ?_
    have hmul : ∀ i : Fin 3,
        (biasedCycleFinThree *ᵥ (fun i : Fin 3 ↦ if i = 0 then 1 else 0)) i =
          if i = 0 then (1 / 3 : ℝ) else if i = 2 then (2 / 3 : ℝ) else 0 := fun i ↦ by
      fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, biasedCycleFinThree_apply]
    simp_rw [hmul]
    norm_num [Fin.sum_univ_three]

/-- Concrete `[Nontrivial (Fin 3)]` witness for `weightedLpNorm_vecMul_pow_div_le` on a
degenerate stationary probability distribution $\pi = (1/2, 1/2, 0)$ (where $\pi$ vanishes at $2$),
showing strict $L^2(\pi)$ contraction of the density ratio for $\mu = (1, 0, 0)$. -/
theorem degenerateFinThree_vecMul_pow_div_witness :
    Nontrivial (Fin 3) ∧
      ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (π μ : Fin 3 → ℝ),
        IsStochasticMatrix P ∧ IsProbDist π ∧ IsStationaryMeasure P π ∧
          (¬ ∀ x, 0 < π x) ∧ IsProbDist μ ∧ (∀ x, π x = 0 → μ x = 0) ∧
          weightedLpNorm π (fun x ↦ (μ ᵥ* P ^ 1) x / π x) 2 <
            weightedLpNorm π (fun x ↦ μ x / π x) 2 ∧
          (∀ (p : ℝ≥0∞) (k : ℕ), 1 ≤ p →
            weightedLpNorm π (fun x ↦ (μ ᵥ* P ^ k) x / π x) p ≤
              weightedLpNorm π (fun x ↦ μ x / π x) p) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ j : Fin 3 ↦ if j = 2 then 0 else 1 / 2
  let π : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1 / 2
  let μ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hP : IsStochasticMatrix P := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [Matrix.of_apply, P]; split_ifs <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_three, P]
  have hπ : IsProbDist π :=
    ⟨fun i ↦ by dsimp only [π]; split_ifs <;> norm_num, by norm_num [Fin.sum_univ_three, π]⟩
  have hstat : IsStationaryMeasure P π := by
    rw [isStationaryMeasure_iff]; ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, P, π]
  have hnotpos : ¬ ∀ x, 0 < π x := fun h ↦ by have := h 2; norm_num [π] at this
  have hμ : IsProbDist μ :=
    ⟨fun i ↦ by dsimp only [μ]; split_ifs <;> norm_num, by norm_num [Fin.sum_univ_three, μ]⟩
  have habs : ∀ x : Fin 3, π x = 0 → μ x = 0 := fun x hx ↦ by
    fin_cases x <;> [norm_num [π] at hx; norm_num [π] at hx; norm_num [μ]]
  refine ⟨inferInstance, P, π, μ, hP, hπ, hstat, hnotpos, hμ, habs, ?_,
    fun p k hp ↦ weightedLpNorm_vecMul_pow_div_le hP hπ.nonneg hstat habs hp k⟩
  rw [weightedLpNorm_two, weightedLpNorm_two, weightedL2Norm_def, weightedL2Norm_def]
  refine Real.sqrt_lt_sqrt (sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (sq_nonneg _)) ?_
  have hvec : ∀ j : Fin 3, (μ ᵥ* P ^ 1) j = if j = 2 then 0 else 1 / 2 := fun j ↦ by
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, pow_one, P, μ]
  simp_rw [hvec]
  norm_num [Fin.sum_univ_three, π, μ]

/-- Negative `[Nontrivial (Fin 3)]` witness showing that
`IsStochasticMatrix.weightedLpNorm_mulVec_le` fails without stationarity `IsStationaryMeasure P π`:
collapsing all mass onto state `0` against $\pi = (1/2, 1/4, 1/4)$ increases $L^1(\pi)$ and
$L^2(\pi)$ norms. -/
theorem exists_stochastic_not_stationary_weightedLpNorm_mulVec_gt :
    Nontrivial (Fin 3) ∧
      ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (π f : Fin 3 → ℝ),
        IsStochasticMatrix P ∧ IsProbDist π ∧ (∀ x, 0 < π x) ∧
          ¬ IsStationaryMeasure P π ∧
          weightedLpNorm π f 1 < weightedLpNorm π (P *ᵥ f) 1 ∧
          weightedLpNorm π f 2 < weightedLpNorm π (P *ᵥ f) 2 := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ j : Fin 3 ↦ if j = 0 then 1 else 0
  let π : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 4
  let f : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hP : IsStochasticMatrix P := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [Matrix.of_apply, P]; split_ifs <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_three, P]
  have hπ : IsProbDist π :=
    ⟨fun i ↦ by dsimp only [π]; split_ifs <;> norm_num, by norm_num [Fin.sum_univ_three, π]⟩
  have hπ_pos : ∀ i : Fin 3, 0 < π i := fun i ↦ by dsimp only [π]; split_ifs <;> norm_num
  have hnotstat : ¬ IsStationaryMeasure P π := fun h ↦ by
    have h0 := congrFun ((isStationaryMeasure_iff P π).mp h) 0
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, P, π] at h0
  have hPf : P *ᵥ f = fun _ ↦ 1 := by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, P, f]
  refine ⟨inferInstance, P, π, f, hP, hπ, hπ_pos, hnotstat, ?_, ?_⟩
  · rw [hPf, weightedLpNorm_const hπ 1 le_rfl, weightedLpNorm_one]
    norm_num [Fin.sum_univ_three, π, f]
  · rw [hPf, weightedLpNorm_const hπ 1 (by norm_num), weightedLpNorm_two, weightedL2Norm_def,
      show ∑ x : Fin 3, π x * f x ^ 2 = 1 / 2 by norm_num [Fin.sum_univ_three, π, f],
      Real.sqrt_lt' (by norm_num)]
    norm_num

end Witnesses

end ProbabilityTheory
