module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Discrepancy.MeasureDiscrepancy

import PaperLib.NumberTheory.Equidistribution.Discrepancy.DyadicDiscrepancy
import PaperLib.NumberTheory.Equidistribution.Discrepancy.TusnadyDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Aistleitner–Bilyk–Nikolov Non-Uniform Discrepancy Bound

Proves unconditionally under standard Lean axioms the Aistleitner–Bilyk–Nikolov transference
theorem for closed-box star discrepancy of arbitrary Borel probability measures supported on
$[0, 1]^d$, accompanies it with direct one-dimensional base-case and hypothesis-sharpness theorems,
and derives consequences for all sample sizes $N \ge 1$, closed axis-aligned rectangles,
two-dimensional probability measures, and planar permutons.

## Main results

* `NumberTheory.Discrepancy.aistleitner_bilyk_nikolov_measureStarDiscrepancy`: for every dimension
  $d \ge 1$, there exists $C_d > 0$ such that for every Borel probability measure $\mu$ on
  $\mathbb{R}^d$ with $\mu(([0, 1]^d)^c) = 0$ and every $N \ge 2$, some $N$-point configuration
  $\mathcal{P}$ in $[0, 1]^d$ satisfies
  $D^*(\mu_{\mathcal{P}}, \mu) \le C_d (\log N)^{d - 1/2} / N$.
* `NumberTheory.Discrepancy.exists_aistleitner_bound_dim_one`,
  `NumberTheory.Discrepancy.not_exists_aistleitner_bound_at_one`,
  `NumberTheory.Discrepancy.not_exists_aistleitner_bound_without_support`:
  direct $d = 1$ quantile proof of the Aistleitner–Bilyk–Nikolov bound and sharpness refutations
  for $N = 1$ and unsupported measures under standard Lean axioms.
* `NumberTheory.Discrepancy.exists_measureStarDiscrepancy_le_all_nat`,
  `NumberTheory.Discrepancy.exists_measureRectDiscrepancy_le`,
  `NumberTheory.Discrepancy.exists_measureRectDiscrepancy_le_all_nat`,
  `NumberTheory.Discrepancy.exists_measureStarDiscrepancy_two_le`,
  `NumberTheory.Discrepancy.exists_measureRectDiscrepancy_two_le`,
  `NumberTheory.Discrepancy.exists_planar_empiricalPointMeasure_rect_le`,
  `NumberTheory.Discrepancy.exists_permuton_empiricalPointMeasure_rect_le`:
  extensions to all $N \ge 1$, rectangular discrepancy, $d = 2$ exponent $3 / 2$, planar measures
  on $\mathbb{R} \times \mathbb{R}$, and permutons.

## References

* C. Aistleitner, D. Bilyk, and A. Nikolov, *Tusnády's problem, the transference principle, and
  non-uniform QMC sampling*, in *Monte Carlo and Quasi-Monte Carlo Methods (MCQMC 2016)*,
  Springer Proceedings in Mathematics & Statistics, vol. 241 (2018), pp. 169–180.
* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NumberTheory.Discrepancy

/-! ### 1. Aistleitner–Bilyk–Nikolov Non-Uniform Star Discrepancy Theorem -/

/-- **Aistleitner–Bilyk–Nikolov non-uniform star discrepancy theorem**: for every dimension
$d \ge 1$, there exists a constant $C > 0$ (depending only on $d$) such that for every Borel
probability measure $\mu$ on $\mathbb{R}^d$ supported on $[0, 1]^d$ and every integer $N \ge 2$,
there exists an $N$-point configuration $\mathcal{P} : \mathrm{Fin}\,N \to \mathbb{R}^d$ in
$[0, 1]^d$ satisfying
$D^*(\mu_{\mathcal{P}}, \mu) \le C (\log N)^{d - 1/2} / N$.

Reference: Christoph Aistleitner, Dmitriy Bilyk, and Aleksandar Nikolov (2018), *Tusnády's problem,
the transference principle, and non-uniform QMC sampling*, in *Monte Carlo and Quasi-Monte Carlo
Methods (MCQMC 2016)*, Springer Proceedings in Mathematics & Statistics, vol. 241, pp. 169–180. -/
theorem aistleitner_bilyk_nikolov_measureStarDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → Fin d → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          measureStarDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
  obtain ⟨K, hK, htusnady⟩ :=
    PaperLib.NumberTheory.Discrepancy.exists_signVector_tusnady_box_discrepancy_le d hd
  exact
    PaperLib.NumberTheory.Discrepancy.exists_measureStarDiscrepancy_le_of_tusnady_bound
      d hd hK htusnady

/-! ### 2. Unconditional Base-Case and Sharpness Witnesses under standard Lean axioms -/

/-- Unconditional $d = 1$ case of the Aistleitner–Bilyk–Nikolov bound, proved in Lean with standard
axioms from the $1 / N$ midpoint-quantile construction `exists_measureStarDiscrepancy_dim_one_le`.
-/
theorem exists_aistleitner_bound_dim_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin 1 → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → Fin 1 → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin 1 → ℝ) 1) ∧
          measureStarDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (Real.log (N : ℝ)) ^ ((1 : ℝ) - 1 / 2) / (N : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (Real.log 2) ^ (-(1 / 2 : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hlog2_pos _
  refine ⟨C, hC_pos, fun μ _ hμ N hN ↦ ?_⟩
  obtain ⟨P, hP_mem, hP_disc⟩ := exists_measureStarDiscrepancy_dim_one_le μ hμ (by omega : 1 ≤ N)
  refine ⟨P, hP_mem, hP_disc.trans ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hexp]
  have h1_le : 1 ≤ C * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hrpow : (Real.log 2) ^ (1 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hlog2_pos.le hlog_ge (by norm_num)
    have hmul : C * (Real.log 2) ^ (1 / 2 : ℝ) = 1 := by
      dsimp only [C]
      rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]
    calc (1 : ℝ) = C * (Real.log 2) ^ (1 / 2 : ℝ) := hmul.symm
      _ ≤ C * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow hC_pos.le
  exact div_le_div_of_nonneg_right h1_le hNpos.le

/-- Sharpness of `2 ≤ N` in `aistleitner_bilyk_nikolov_measureStarDiscrepancy` (proved in Lean with
standard axioms): at `N = 1`, `(Real.log 1) ^ (d - 1/2) = 0`, whereas every 1-point configuration
has star discrepancy at least `1 / 2` from `unitCubeMeasure d`. -/
theorem not_exists_aistleitner_bound_at_one {d : ℕ} (hd : 1 ≤ d) (C : ℝ) :
    ¬ ∃ P : Fin 1 → Fin d → ℝ,
        measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure d) ≤
          C * (Real.log (1 : ℝ)) ^ ((d : ℝ) - 1 / 2) / (1 : ℝ) := by
  rintro ⟨P, hP⟩
  have hd_pos : 0 < (d : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hzero : C * (Real.log (1 : ℝ)) ^ ((d : ℝ) - 1 / 2) / (1 : ℝ) = 0 := by
    rw [Real.log_one, Real.zero_rpow hd_pos.ne', mul_zero, zero_div]
  have hhalf : (1 : ℝ) / 2 ≤
      measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure d) := by
    have hfun : P = (fun _ : Fin 1 ↦ P 0) := funext fun k ↦ congrArg P (Subsingleton.elim k 0)
    rw [hfun]
    exact half_le_measureStarDiscrepancy_singleton hd (P 0)
  linarith

/-- Sharpness of the support hypothesis `μ (Set.Icc 0 1)ᶜ = 0` in
`aistleitner_bilyk_nikolov_measureStarDiscrepancy` (proved under standard Lean axioms): for
`μ = Measure.dirac (fun _ ↦ -1)`, no constant `C` can bound the discrepancy of configurations in
`[0, 1]^d` by `C * (log N) ^ (d - 1/2) / N` for all `N ≥ 2`. -/
theorem not_exists_aistleitner_bound_without_support {d : ℕ} (hd : 1 ≤ d) (C : ℝ) :
    ¬ ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → Fin d → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          measureStarDiscrepancy (empiricalPointMeasure P)
              (Measure.dirac (fun _ : Fin d ↦ (-1 : ℝ))) ≤
            C * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
  intro hall
  have htend :
      Tendsto (fun N : ℕ ↦ C * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ))
        atTop (𝓝 0) := by
    have h0 :
        Tendsto (fun x : ℝ ↦ (Real.log x) ^ ((d : ℝ) - 1 / 2) / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop ((d : ℝ) - 1 / 2) zero_lt_one).tendsto_div_nhds_zero
    simpa [mul_div_assoc] using (h0.comp tendsto_natCast_atTop_atTop).const_mul C
  have hev : ∀ᶠ N : ℕ in atTop,
      C * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N, hN2, hlt⟩ := (eventually_ge_atTop 2 |>.and hev).exists
  obtain ⟨P, hP_mem, hP_disc⟩ := hall N hN2
  rw [measureStarDiscrepancy_empiricalPointMeasure_dirac_neg_one hd (by omega) hP_mem] at hP_disc
  linarith

/-! ### 3. Standard Corollaries (`N ≥ 1`, Rectangular Discrepancy, and Planar/Permuton Bounds) -/

/-- **All-`N ≥ 1` star discrepancy corollary**: for every `d ≥ 1`, there exists `C > 0` such that
for every Borel probability measure `μ` supported on `[0, 1]^d` and every `N ≥ 1`, some $N$-point
configuration `P` in `[0, 1]^d` achieves
$D^*(\mu_{\mathcal{P}}, \mu) \le C (1 + \log N)^{d - 1/2} / N$. -/
theorem exists_measureStarDiscrepancy_le_all_nat (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ P : Fin N → Fin d → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          measureStarDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (1 + Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hABN⟩ := aistleitner_bilyk_nikolov_measureStarDiscrepancy d hd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  refine ⟨C, hC_pos, fun μ _ hμ N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with h1 | hN_gt
  · subst h1
    refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, fun _ ↦ zero_le_one⟩, ?_⟩
    rw [Nat.cast_one, Real.log_one, add_zero, Real.one_rpow, mul_one, div_one]
    exact (measureStarDiscrepancy_le_one _ _).trans (le_max_right C₀ 1)
  · obtain ⟨P, hP_mem, hP_disc⟩ := hABN μ hμ N (by omega)
    refine ⟨P, hP_mem, hP_disc.trans ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hd_nn : 0 ≤ (d : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hrpow : (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) ≤
        (1 + Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) :=
      Real.rpow_le_rpow hlog_nn (by linarith) hd_nn
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact mul_le_mul (le_max_left C₀ 1) hrpow (Real.rpow_nonneg hlog_nn _) hC_pos.le

/-- **Closed-rectangle discrepancy corollary** (`N ≥ 2`): combining
`aistleitner_bilyk_nikolov_measureStarDiscrepancy` with `measureRectDiscrepancy_le_two_pow_mul_star`
yields $D^{\mathrm{rect}}(\mu_{\mathcal{P}}, \mu) \le C (\log N)^{d - 1/2} / N$. -/
theorem exists_measureRectDiscrepancy_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → Fin d → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          measureRectDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hABN⟩ := aistleitner_bilyk_nikolov_measureStarDiscrepancy d hd
  refine ⟨(2 : ℝ) ^ d * C₀, by positivity, fun μ _ hμ N hN ↦ ?_⟩
  obtain ⟨P, hP_mem, hP_disc⟩ := hABN μ hμ N hN
  have : NeZero N := ⟨by omega⟩
  refine ⟨P, hP_mem, (measureRectDiscrepancy_le_two_pow_mul_star _ _).trans ?_⟩
  rw [show ((2 : ℝ) ^ d * C₀) * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) =
      (2 : ℝ) ^ d * (C₀ * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hP_disc (by positivity)

/-- **All-`N ≥ 1` closed-rectangle discrepancy corollary**: for every `d ≥ 1`, there exists `C > 0`
such that for every Borel probability measure `μ` supported on `[0, 1]^d` and every `N ≥ 1`, some
`P : Fin N → Fin d → ℝ` in `[0, 1]^d` achieves
$D^{\mathrm{rect}}(\mu_{\mathcal{P}}, \mu) \le C (1 + \log N)^{d - 1/2} / N$. -/
theorem exists_measureRectDiscrepancy_le_all_nat (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ P : Fin N → Fin d → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          measureRectDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (1 + Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hall⟩ := exists_measureStarDiscrepancy_le_all_nat d hd
  refine ⟨(2 : ℝ) ^ d * C₀, by positivity, fun μ _ hμ N hN ↦ ?_⟩
  obtain ⟨P, hP_mem, hP_disc⟩ := hall μ hμ N hN
  have : NeZero N := ⟨by omega⟩
  refine ⟨P, hP_mem, (measureRectDiscrepancy_le_two_pow_mul_star _ _).trans ?_⟩
  rw [show ((2 : ℝ) ^ d * C₀) * (1 + Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) =
      (2 : ℝ) ^ d * (C₀ * (1 + Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hP_disc (by positivity)

/-- **Two-dimensional star discrepancy specialization**: there exists `C > 0` such that for every
Borel probability measure `μ` supported on `[0, 1]^2` and every `N ≥ 2`, some $N$-point
configuration `P` in `[0, 1]^2` achieves
$D^*(\mu_{\mathcal{P}}, \mu) \le C (\log N)^{3/2} / N$. -/
theorem exists_measureStarDiscrepancy_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → Fin 2 → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin 2 → ℝ) 1) ∧
          measureStarDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) / (N : ℝ) := by
  obtain ⟨C, hC, hABN⟩ := aistleitner_bilyk_nikolov_measureStarDiscrepancy 2 (by decide)
  refine ⟨C, hC, fun μ _ hμ N hN ↦ ?_⟩
  obtain ⟨P, hP_mem, hP_disc⟩ := hABN μ hμ N hN
  have hexp : ((2 : ℕ) : ℝ) - 1 / 2 = (3 : ℝ) / 2 := by norm_num
  exact ⟨P, hP_mem, by simpa only [hexp] using hP_disc⟩

/-- **Two-dimensional rectangular discrepancy specialization**: there exists `C > 0` such that for
every Borel probability measure `μ` supported on `[0, 1]^2` and every `N ≥ 2`, some $N$-point
configuration `P` in `[0, 1]^2` achieves
$D^{\mathrm{rect}}(\mu_{\mathcal{P}}, \mu) \le C (\log N)^{3/2} / N$. -/
theorem exists_measureRectDiscrepancy_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → Fin 2 → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin 2 → ℝ) 1) ∧
          measureRectDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) / (N : ℝ) := by
  obtain ⟨C, hC, hrect⟩ := exists_measureRectDiscrepancy_le 2 (by decide)
  refine ⟨C, hC, fun μ _ hμ N hN ↦ ?_⟩
  obtain ⟨P, hP_mem, hP_disc⟩ := hrect μ hμ N hN
  have hexp : ((2 : ℕ) : ℝ) - 1 / 2 = (3 : ℝ) / 2 := by norm_num
  exact ⟨P, hP_mem, by simpa only [hexp] using hP_disc⟩

/-- **Planar `ℝ × ℝ` closed-rectangle discrepancy bound**: there exists `C > 0` such that for every
Borel probability measure `μ` on `ℝ × ℝ` supported on `[0, 1] × [0, 1]` and every `N ≥ 2`, there
exists `P : Fin N → ℝ × ℝ` in `[0, 1] × [0, 1]` whose empirical measure approximates `μ` on every
closed rectangle `[a₁, b₁] × [a₂, b₂] ⊆ [0, 1]^2` within `C * (log N) ^ (3 / 2) / N`. -/
theorem exists_planar_empiricalPointMeasure_rect_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → ℝ × ℝ,
          (∀ k, P k ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
          ∀ ⦃a₁ b₁ a₂ b₂ : ℝ⦄,
            a₁ ∈ Set.Icc (0 : ℝ) 1 → b₁ ∈ Set.Icc (0 : ℝ) 1 →
            a₂ ∈ Set.Icc (0 : ℝ) 1 → b₂ ∈ Set.Icc (0 : ℝ) 1 →
            a₁ ≤ b₁ → a₂ ≤ b₂ →
            |(empiricalPointMeasure P).real (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) -
                μ.real (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)| ≤
              C * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) / (N : ℝ) := by
  obtain ⟨C, hC, hrect⟩ := exists_measureRectDiscrepancy_two_le
  refine ⟨C, hC, fun μ _ hμ N hN ↦ ?_⟩
  let μ' : Measure (Fin 2 → ℝ) := μ.map MeasurableEquiv.finTwoArrow.symm
  have : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply MeasurableEquiv.finTwoArrow.symm.measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  have hμ'_supp : μ' (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 := map_finTwoArrow_symm_compl_Icc hμ
  obtain ⟨Q, hQ_mem, hQ_disc⟩ := hrect μ' hμ'_supp N hN
  have : NeZero N := ⟨by omega⟩
  let P : Fin N → ℝ × ℝ := MeasurableEquiv.finTwoArrow ∘ Q
  have hP_mem (k : Fin N) : P k ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    have hk := hQ_mem k
    exact ⟨⟨hk.1 0, hk.2 0⟩, ⟨hk.1 1, hk.2 1⟩⟩
  have hpull : (empiricalPointMeasure P).map MeasurableEquiv.finTwoArrow.symm =
      empiricalPointMeasure Q := by
    rw [empiricalPointMeasure_map P MeasurableEquiv.finTwoArrow.symm.measurable]
    congr 1
    ext k i
    exact congrFun (MeasurableEquiv.finTwoArrow.symm_apply_apply (Q k)) i
  refine ⟨P, hP_mem, fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ ↦ ?_⟩
  exact (abs_planar_measureReal_Icc_prod_sub_le ha₁ hb₁ ha₂ hb₂ hab₁ hab₂).trans
    (hpull ▸ hQ_disc)

/-- **Permuton empirical approximation corollary**: there exists `C > 0` such that for every
permuton `μ` on `ℝ × ℝ` and every `N ≥ 2`, there exists `P : Fin N → ℝ × ℝ` in `[0, 1] × [0, 1]`
whose empirical measure approximates `μ` uniformly over all closed rectangles in `[0, 1]^2` within
`C * (log N) ^ (3 / 2) / N`. -/
theorem exists_permuton_empiricalPointMeasure_rect_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure (ℝ × ℝ)}, ProbabilityTheory.IsPermuton μ →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → ℝ × ℝ,
          (∀ k, P k ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
          ∀ ⦃a₁ b₁ a₂ b₂ : ℝ⦄,
            a₁ ∈ Set.Icc (0 : ℝ) 1 → b₁ ∈ Set.Icc (0 : ℝ) 1 →
            a₂ ∈ Set.Icc (0 : ℝ) 1 → b₂ ∈ Set.Icc (0 : ℝ) 1 →
            a₁ ≤ b₁ → a₂ ≤ b₂ →
            |(empiricalPointMeasure P).real (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) -
                μ.real (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)| ≤
              C * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) / (N : ℝ) := by
  obtain ⟨C, hC, hplanar⟩ := exists_planar_empiricalPointMeasure_rect_le
  refine ⟨C, hC, fun {μ} hμ N hN ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact hplanar μ hμ.measure_compl_Icc_prod_Icc N hN

end NumberTheory.Discrepancy
