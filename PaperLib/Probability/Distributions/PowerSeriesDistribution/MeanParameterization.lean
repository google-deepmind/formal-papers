module

public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.Cumulant
public import PaperLib.Probability.Distributions.PowerSeriesDistribution.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Power Series Distributions: Mean Parameterization, Variance Functions, and Recurrences

This module develops the mean-parameterized theory of non-degenerate univariate power series
distributions on $\mathbb{N}$. Given a power series $w(y) = \sum_{k=0}^\infty a_k y^k$ with
nonnegative coefficients ($a_k \ge 0$), at least two strictly positive terms
($\exists j \ne k,\, a_j > 0 \land a_k > 0$), and radius of convergence $R > 0$, the mean map
$\mu(y) = y w'(y) / w(y)$ is strictly increasing and real-analytic on the natural parameter domain
$D = \{y \in \mathbb{R} \mid 0 < y \land \mathrm{ENNReal.ofReal}\,y < R\}$.

Consequently, $\mu$ maps $D$ real-analytically onto an open interval $X = \mu(D)$ (the mean
parameter domain) with strictly increasing real-analytic inverse $x \mapsto y(x)$ and strictly
positive real-analytic variance function $v(x) = y(x) / y'(x) = \mathrm{Var}(\xi_{y(x)})$.
Re-indexing the probability-, moment-, central-moment-, and cumulant-generating functions by
$x \in X$ yields four first-order partial differential equations in $(x, z)$ governed by $v(x)$,
which upon repeated $z$-differentiation at $z = 0$ produce differential recurrence relations for
all raw moments, central moments, and classical cumulants.

## Main definitions

- `PaperLib.ProbabilityTheory.natDomain`, `PaperLib.ProbabilityTheory.powerSeriesMean`,
  `PaperLib.ProbabilityTheory.meanDomain`, `PaperLib.ProbabilityTheory.powerSeriesMeanInv`:
  natural and mean parameter domains, mean map, and inverse map.
- `PaperLib.ProbabilityTheory.powerSeriesVarianceFun`: variance function $v(x) = y(x) / y'(x)$.
- `PaperLib.ProbabilityTheory.powerSeriesPGF`, `PaperLib.ProbabilityTheory.powerSeriesMGF`,
  `PaperLib.ProbabilityTheory.powerSeriesCentralMGF`,
  `PaperLib.ProbabilityTheory.powerSeriesCGF`: mean-parameterized generating functions.

## Main results

- `PaperLib.ProbabilityTheory.isOpen_natDomain`,
  `PaperLib.ProbabilityTheory.ordConnected_natDomain`,
  `PaperLib.ProbabilityTheory.powerSeriesMeanInv_mem_natDomain`,
  `PaperLib.ProbabilityTheory.powerSeriesMean_powerSeriesMeanInv`,
  `PaperLib.ProbabilityTheory.powerSeriesMeanInv_powerSeriesMean`,
  `PaperLib.ProbabilityTheory.isOpen_meanDomain`,
  `PaperLib.ProbabilityTheory.ordConnected_meanDomain`,
  `PaperLib.ProbabilityTheory.analyticAt_powerSeriesMeanInv`,
  `PaperLib.ProbabilityTheory.hasDerivAt_powerSeriesMeanInv`,
  `PaperLib.ProbabilityTheory.deriv_powerSeriesMeanInv_pos`,
  `PaperLib.ProbabilityTheory.meanDomain_eq_Ioo_of_tendsto`,
  `PaperLib.ProbabilityTheory.meanDomain_eq_Ioi_of_tendsto`: analyticity, positivity of
  derivative, inverse identities, and boundary interval characterizations of the mean parameter
  domain.
- `PaperLib.ProbabilityTheory.powerSeriesVarianceFun_pos`,
  `PaperLib.ProbabilityTheory.analyticAt_powerSeriesVarianceFun`,
  `PaperLib.ProbabilityTheory.variance_natCast_meanParam_eq`: positivity and analyticity of the
  variance function and identification with `variance`.
- `PaperLib.ProbabilityTheory.pgf_id_meanParam_eq`,
  `PaperLib.ProbabilityTheory.mgf_natCast_meanParam_eq`,
  `PaperLib.ProbabilityTheory.mgf_sub_meanParam_eq`,
  `PaperLib.ProbabilityTheory.cgf_natCast_meanParam_eq`,
  `PaperLib.ProbabilityTheory.powerSeriesPGF_pde`,
  `PaperLib.ProbabilityTheory.powerSeriesMGF_pde`,
  `PaperLib.ProbabilityTheory.powerSeriesCentralMGF_pde`,
  `PaperLib.ProbabilityTheory.powerSeriesCGF_pde`: measure-theoretic bridges and first-order
  PDEs.
- `PaperLib.ProbabilityTheory.moment_natCast_meanParam_zero`,
  `PaperLib.ProbabilityTheory.moment_natCast_meanParam_one`,
  `PaperLib.ProbabilityTheory.moment_natCast_meanParam_succ`,
  `PaperLib.ProbabilityTheory.centralMoment_natCast_meanParam_zero`,
  `PaperLib.ProbabilityTheory.centralMoment_natCast_meanParam_one`,
  `PaperLib.ProbabilityTheory.centralMoment_natCast_meanParam_succ`,
  `PaperLib.ProbabilityTheory.cumulant_natCast_meanParam_one`,
  `PaperLib.ProbabilityTheory.cumulant_natCast_meanParam_succ`,
  `PaperLib.ProbabilityTheory.moment_natCast_meanParam_two`,
  `PaperLib.ProbabilityTheory.moment_natCast_meanParam_three`,
  `PaperLib.ProbabilityTheory.centralMoment_natCast_meanParam_two`,
  `PaperLib.ProbabilityTheory.centralMoment_natCast_meanParam_three`,
  `PaperLib.ProbabilityTheory.cumulant_natCast_meanParam_two`,
  `PaperLib.ProbabilityTheory.cumulant_natCast_meanParam_three`: differential recurrences and
  explicit order-2 and order-3 evaluations for raw moments, central moments, and cumulants.

## References

- N. L. Johnson, A. W. Kemp, and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, DOI `10.1002/0471715816`.
- G. Letac and M. Mora, *Natural real exponential families with cubic variance functions*,
  Ann. Statist. **18** (1990), 1–37, DOI `10.1214/aos/1176347491`.
- C. N. Morris, *Natural exponential families with quadratic variance functions*, Ann. Statist.
  **10** (1982), no. 1, 65–80, DOI `10.1214/aos/1176345690`.
- G. P. Patil, *Certain properties of the generalized power series distribution II*,
  Ann. Inst. Statist. Math. **14** (1962), 179–182, DOI `10.1007/bf02868639`.
* Oleksandr Volkov, Nataliia Voinalovych, *On a power series distribution with mean
  parameterization*, arXiv:2511.00069 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open FormalMultilinearSeries (ofScalars ofScalars_norm)

/-! ### Natural and mean parameter domains and inverse -/

section DomainsAndInverse

/-- The natural canonical parameter domain $\{y \in \mathbb{R} \mid 0 < y \land
\mathrm{ENNReal.ofReal}\,y < R\}$ for a power series with radius of convergence $R$. -/
def natDomain (R : ℝ≥0∞) : Set ℝ := {y : ℝ | 0 < y ∧ ENNReal.ofReal y < R}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.natDomain`. -/
theorem natDomain_def (R : ℝ≥0∞) :
    natDomain R = {y : ℝ | 0 < y ∧ ENNReal.ofReal y < R} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.natDomain`. -/
@[simp, grind =]
theorem mem_natDomain {R : ℝ≥0∞} {y : ℝ} :
    y ∈ natDomain R ↔ 0 < y ∧ ENNReal.ofReal y < R := by rfl

/-- `PaperLib.ProbabilityTheory.natDomain R` is open in $\mathbb{R}$. -/
theorem isOpen_natDomain (R : ℝ≥0∞) : IsOpen (natDomain R) :=
  isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)

/-- `PaperLib.ProbabilityTheory.natDomain R` is convex in $\mathbb{R}$. -/
theorem convex_natDomain (R : ℝ≥0∞) : Convex ℝ (natDomain R) := by
  change Convex ℝ (Set.Ioi 0 ∩ {y : ℝ | ENNReal.ofReal y < R})
  refine (convex_Ioi (0 : ℝ)).inter
    ((convex_iff_forall_pos (𝕜 := ℝ)).mpr fun x hx y hy c d hc hd hcd ↦ ?_)
  have hle : c * x + d * y ≤ max x y := by
    calc
      c * x + d * y ≤ c * max x y + d * max x y :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) hc.le)
          (mul_le_mul_of_nonneg_left (le_max_right x y) hd.le)
      _ = max x y := by rw [← add_mul, hcd, one_mul]
  exact (ENNReal.ofReal_le_ofReal hle).trans_lt ((ENNReal.ofReal_max x y).symm ▸ max_lt hx hy)

/-- `PaperLib.ProbabilityTheory.natDomain R` is order-connected in $\mathbb{R}$. -/
theorem ordConnected_natDomain (R : ℝ≥0∞) : (natDomain R).OrdConnected :=
  (convex_natDomain R).ordConnected

/-- The power series mean function $\mu(y) = y w'(y) / w(y)$. -/
def powerSeriesMean (w : ℝ → ℝ) (y : ℝ) : ℝ := y * deriv w y / w y

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesMean`. -/
theorem powerSeriesMean_def (w : ℝ → ℝ) (y : ℝ) :
    powerSeriesMean w y = y * deriv w y / w y := by rfl

/-- The mean parameter domain $X = \mu(\mathrm{natDomain}\,R)$ associated with $w$ and $R$. -/
def meanDomain (w : ℝ → ℝ) (R : ℝ≥0∞) : Set ℝ := powerSeriesMean w '' natDomain R

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.meanDomain`. -/
theorem meanDomain_def (w : ℝ → ℝ) (R : ℝ≥0∞) :
    meanDomain w R = powerSeriesMean w '' natDomain R := by rfl

/-- The canonical-parameter inverse map $x \mapsto y(x)$ on
`PaperLib.ProbabilityTheory.meanDomain w R`. -/
def powerSeriesMeanInv (w : ℝ → ℝ) (R : ℝ≥0∞) : ℝ → ℝ :=
  Function.invFunOn (powerSeriesMean w) (natDomain R)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesMeanInv`. -/
theorem powerSeriesMeanInv_def (w : ℝ → ℝ) (R : ℝ≥0∞) :
    powerSeriesMeanInv w R = Function.invFunOn (powerSeriesMean w) (natDomain R) := by rfl

/-- Every point $x \in \mathrm{meanDomain}\,w\,R$ maps into $\mathrm{natDomain}\,R$ under
`PaperLib.ProbabilityTheory.powerSeriesMeanInv w R`. -/
theorem powerSeriesMeanInv_mem_natDomain {w : ℝ → ℝ} {R : ℝ≥0∞} {x : ℝ}
    (hx : x ∈ meanDomain w R) : powerSeriesMeanInv w R x ∈ natDomain R :=
  Function.invFunOn_mem hx

/-- `PaperLib.ProbabilityTheory.powerSeriesMeanInv w R` is a right inverse to
`PaperLib.ProbabilityTheory.powerSeriesMean w` on `PaperLib.ProbabilityTheory.meanDomain w R`. -/
theorem powerSeriesMean_powerSeriesMeanInv {w : ℝ → ℝ} {R : ℝ≥0∞} {x : ℝ}
    (hx : x ∈ meanDomain w R) : powerSeriesMean w (powerSeriesMeanInv w R x) = x :=
  Function.invFunOn_eq hx

variable {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}

private lemma w_pos_of_mem_natDomain
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {y : ℝ} (hy : y ∈ natDomain R) :
    0 < w y := by
  obtain ⟨j, _, _, haj, _⟩ := hnd
  have hy_ball : ‖y‖ₑ < R := by simpa [Real.eNorm_of_nonneg hy.1.le] using hy.2
  have hsum : Summable (fun k : ℕ ↦ a k * y ^ k) := by
    simpa using (summable_natCast_pow_mul_of_hasFPowerSeriesOnBall hw hy_ball 0).1
  rw [← powerSeriesSum_eq_of_hasFPowerSeriesOnBall hw hy_ball]
  exact powerSeriesSum_pos_of_exists_pos ha hy.1 hsum ⟨j, haj⟩

private lemma analyticAt_powerSeriesMean
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {y : ℝ} (hy : y ∈ natDomain R) :
    AnalyticAt ℝ (powerSeriesMean w) y := by
  have hy_ball : ‖y‖ₑ < R := by simpa [Real.eNorm_of_nonneg hy.1.le] using hy.2
  have haw : AnalyticAt ℝ w y := hw.analyticOnNhd y (mem_eball_zero_iff.mpr hy_ball)
  exact (analyticAt_id.mul haw.deriv).div haw (w_pos_of_mem_natDomain hw ha hnd hy).ne'

/-- Under non-degeneracy, `PaperLib.ProbabilityTheory.powerSeriesMeanInv w R` is a left inverse to
`PaperLib.ProbabilityTheory.powerSeriesMean w` on `PaperLib.ProbabilityTheory.natDomain R`. -/
theorem powerSeriesMeanInv_powerSeriesMean
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {y : ℝ} (hy : y ∈ natDomain R) :
    powerSeriesMeanInv w R (powerSeriesMean w y) = y :=
  (strictMonoOn_powerSeriesMean hw ha hnd).injOn.leftInvOn_invFunOn hy

/-- Under non-degeneracy, `PaperLib.ProbabilityTheory.meanDomain w R` is open in $\mathbb{R}$. -/
theorem isOpen_meanDomain
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) : IsOpen (meanDomain w R) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_natDomain R) y hy
  let y₁ : ℝ := y - ε / 2
  let y₂ : ℝ := y + ε / 2
  have hy₁_ball : y₁ ∈ Metric.ball y ε := by
    simp only [y₁, Metric.mem_ball, Real.dist_eq]
    rw [show y - ε / 2 - y = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hy₂_ball : y₂ ∈ Metric.ball y ε := by
    simp only [y₂, Metric.mem_ball, Real.dist_eq]
    rw [show y + ε / 2 - y = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hIcc_sub : Set.Icc y₁ y₂ ⊆ natDomain R :=
    (ordConnected_natDomain R).out (hball hy₁_ball) (hball hy₂_ball)
  have hcont : ContinuousOn (powerSeriesMean w) (Set.Icc y₁ y₂) :=
    fun u hu ↦ (analyticAt_powerSeriesMean hw ha hnd (hIcc_sub hu)).continuousAt.continuousWithinAt
  have hy12 : y₁ ≤ y₂ := by
    dsimp [y₁, y₂]
    linarith
  have himg := hcont.image_Ioo_of_strictMonoOn hy12
    ((strictMonoOn_powerSeriesMean hw ha hnd).mono hIcc_sub)
  have hy_in : y ∈ Set.Ioo y₁ y₂ := by
    dsimp [y₁, y₂]
    exact ⟨by linarith, by linarith⟩
  have hx_mem : powerSeriesMean w y ∈ Set.Ioo (powerSeriesMean w y₁) (powerSeriesMean w y₂) :=
    himg ▸ Set.mem_image_of_mem _ hy_in
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_Ioo _ hx_mem
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := himg ▸ hδ_ball hz
  exact Set.mem_image_of_mem _ (hIcc_sub (Set.Ioo_subset_Icc_self hu))

/-- Under non-degeneracy, `PaperLib.ProbabilityTheory.meanDomain w R` is order-connected in
$\mathbb{R}$. -/
theorem ordConnected_meanDomain
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) : (meanDomain w R).OrdConnected := by
  refine Set.ordConnected_iff.mpr fun x₁ hx₁ x₂ hx₂ hx12 ↦ ?_
  obtain ⟨y₁, hy₁, rfl⟩ := hx₁
  obtain ⟨y₂, hy₂, rfl⟩ := hx₂
  have hmono := strictMonoOn_powerSeriesMean hw ha hnd
  have hIcc_sub : Set.Icc y₁ y₂ ⊆ natDomain R := (ordConnected_natDomain R).out hy₁ hy₂
  have hcont : ContinuousOn (powerSeriesMean w) (Set.Icc y₁ y₂) :=
    fun u hu ↦ (analyticAt_powerSeriesMean hw ha hnd (hIcc_sub hu)).continuousAt.continuousWithinAt
  have himg := hcont.image_Icc_of_monotoneOn
    ((hmono.le_iff_le hy₁ hy₂).mp hx12) (hmono.mono hIcc_sub).monotoneOn
  intro z hz
  obtain ⟨u, hu, rfl⟩ := himg ▸ hz
  exact Set.mem_image_of_mem _ (hIcc_sub hu)

/-- Under non-degeneracy, `PaperLib.ProbabilityTheory.powerSeriesMeanInv w R` is real-analytic at
every point of `PaperLib.ProbabilityTheory.meanDomain w R`. -/
theorem analyticAt_powerSeriesMeanInv
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    AnalyticAt ℝ (powerSeriesMeanInv w R) x := by
  let y := powerSeriesMeanInv w R x
  have hy : y ∈ natDomain R := powerSeriesMeanInv_mem_natDomain hx
  have hμy : powerSeriesMean w y = x := powerSeriesMean_powerSeriesMeanInv hx
  have hμ_an : AnalyticAt ℝ (powerSeriesMean w) y := analyticAt_powerSeriesMean hw ha hnd hy
  have hμ_deriv : 0 < deriv (powerSeriesMean w) y :=
    deriv_powerSeriesMean_pos hw ha hnd hy.1 hy.2
  let g := hμ_an.hasStrictDerivAt.localInverse (powerSeriesMean w)
    (deriv (powerSeriesMean w) y) y hμ_deriv.ne'
  have hg_an : AnalyticAt ℝ g x := by
    simpa [g, hμy] using hμ_an.analyticAt_localInverse hμ_deriv.ne'
  have hg_right : ∀ᶠ z in 𝓝 x, powerSeriesMean w (g z) = z := by
    simpa [g, hμy] using hμ_an.hasStrictDerivAt.eventually_right_inverse hμ_deriv.ne'
  have hg_mem : ∀ᶠ z in 𝓝 x, g z ∈ natDomain R := by
    have hgx : g x = y := by
      dsimp [g]
      rw [← hμy]
      exact HasStrictFDerivAt.localInverse_apply_image _
    exact hg_an.continuousAt.eventually_mem ((isOpen_natDomain R).mem_nhds (hgx ▸ hy))
  have heq : powerSeriesMeanInv w R =ᶠ[𝓝 x] g := by
    filter_upwards [hg_right, hg_mem] with z hgz hzm
    conv_lhs => rw [← hgz]
    exact powerSeriesMeanInv_powerSeriesMean hw ha hnd hzm
  exact hg_an.congr heq.symm

/-- Under non-degeneracy, `PaperLib.ProbabilityTheory.powerSeriesMeanInv w R` has derivative
`(deriv (powerSeriesMean w) (powerSeriesMeanInv w R x))⁻¹` at every
$x \in \mathrm{meanDomain}\,w\,R$. -/
theorem hasDerivAt_powerSeriesMeanInv
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    HasDerivAt (powerSeriesMeanInv w R)
      (deriv (powerSeriesMean w) (powerSeriesMeanInv w R x))⁻¹ x := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  have hleft : ∀ᶠ z in 𝓝 x, powerSeriesMean w (powerSeriesMeanInv w R z) = z :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      (fun _ hz ↦ powerSeriesMean_powerSeriesMeanInv hz)
  exact (analyticAt_powerSeriesMean hw ha hnd hy).differentiableAt.hasDerivAt.of_local_left_inverse
    (analyticAt_powerSeriesMeanInv hw ha hnd hx).continuousAt
    (deriv_powerSeriesMean_pos hw ha hnd hy.1 hy.2).ne' hleft

/-- Under non-degeneracy, the derivative of `PaperLib.ProbabilityTheory.powerSeriesMeanInv w R` is
strictly positive at every $x \in \mathrm{meanDomain}\,w\,R$. -/
theorem deriv_powerSeriesMeanInv_pos
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    0 < deriv (powerSeriesMeanInv w R) x := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  rw [(hasDerivAt_powerSeriesMeanInv hw ha hnd hx).deriv]
  exact inv_pos.mpr (deriv_powerSeriesMean_pos hw ha hnd hy.1 hy.2)

private lemma tendsto_powerSeriesMean_nhdsGT_zero
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha0 : 0 < a 0) :
    Tendsto (powerSeriesMean w) (𝓝[>] 0) (𝓝 0) := by
  have haw0 : AnalyticAt ℝ w 0 := hw.analyticOnNhd 0 (Metric.mem_eball_self hw.r_pos)
  have hw0_eq : w 0 = a 0 := by
    have hball : ‖(0 : ℝ)‖ₑ < R := by simpa using hw.r_pos
    rw [← powerSeriesSum_eq_of_hasFPowerSeriesOnBall hw hball, powerSeriesSum_zero]
  have hcont : ContinuousAt (powerSeriesMean w) 0 :=
    (continuousAt_id.mul haw0.deriv.continuousAt).div haw0.continuousAt (hw0_eq ▸ ha0.ne')
  have hval : powerSeriesMean w 0 = 0 := by simp [powerSeriesMean]
  have ht : Tendsto (powerSeriesMean w) (𝓝 0) (𝓝 0) := by simpa [hval] using hcont.tendsto
  exact ht.mono_left nhdsWithin_le_nhds

private lemma natDomain_eq_Ioo_of_lt_top {R : ℝ≥0∞} (hR0 : 0 < R) (hR : R < ⊤) :
    natDomain R = Set.Ioo 0 R.toReal := by
  have htoReal : 0 < R.toReal := ENNReal.toReal_pos hR0.ne' hR.ne
  ext y
  simp only [mem_natDomain, Set.mem_Ioo, and_congr_right_iff]
  intro _
  rw [← ENNReal.ofReal_toReal hR.ne, ENNReal.ofReal_lt_ofReal_iff htoReal,
    ENNReal.ofReal_toReal hR.ne]

private lemma powerSeriesMean_pos_of_mem_natDomain
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) (ha0 : 0 < a 0)
    {y : ℝ} (hy : y ∈ natDomain R) : 0 < powerSeriesMean w y := by
  have hy1 : y / 2 ∈ natDomain R :=
    ⟨half_pos hy.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hy.1])) hy.2⟩
  have hmono := strictMonoOn_powerSeriesMean hw ha hnd
  have hpos1 : 0 ≤ powerSeriesMean w (y / 2) := le_of_tendsto
    (tendsto_powerSeriesMean_nhdsGT_zero hw ha0)
    (Filter.Eventually.mono (Ioo_mem_nhdsGT (half_pos hy.1)) fun u hu ↦
      (hmono ⟨hu.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2.le) hy1.2⟩ hy1 hu.2).le)
  exact lt_of_le_of_lt hpos1 (hmono hy1 hy (by linarith [hy.1]))

/-- When $a_0 > 0$, $R < \infty$, and $\lim_{y \to R^-} \mu(y) = M$, the mean parameter domain
`PaperLib.ProbabilityTheory.meanDomain w R` equals the open interval $(0, M)$. -/
theorem meanDomain_eq_Ioo_of_tendsto
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) (ha0 : 0 < a 0) (hR : R < ⊤) {M : ℝ}
    (hM : Tendsto (powerSeriesMean w) (𝓝[<] R.toReal) (𝓝 M)) :
    meanDomain w R = Set.Ioo 0 M := by
  have htoReal : 0 < R.toReal := ENNReal.toReal_pos hw.r_pos.ne' hR.ne
  have hnat := natDomain_eq_Ioo_of_lt_top hw.r_pos hR
  have hmono : StrictMonoOn (powerSeriesMean w) (Set.Ioo 0 R.toReal) :=
    hnat ▸ strictMonoOn_powerSeriesMean hw ha hnd
  have hcont : ContinuousOn (powerSeriesMean w) (Set.Ioo 0 R.toReal) :=
    fun y hy ↦ (analyticAt_powerSeriesMean hw ha hnd (hnat ▸ hy)).continuousAt.continuousWithinAt
  have hsup : Set.Ioo 0 M ⊆ meanDomain w R := by
    rw [meanDomain, hnat]
    exact isPreconnected_Ioo.intermediate_value_Ioo
      (le_principal_iff.mpr (Ioo_mem_nhdsGT htoReal))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT htoReal))
      hcont (tendsto_powerSeriesMean_nhdsGT_zero hw ha0) hM
  refine Set.Subset.antisymm ?_ hsup
  rintro x ⟨y, hy, rfl⟩
  have hpos := powerSeriesMean_pos_of_mem_natDomain hw ha hnd ha0 hy
  rw [hnat] at hy
  have hy2 : (y + R.toReal) / 2 ∈ Set.Ioo 0 R.toReal :=
    ⟨by linarith [hy.1, hy.2], by linarith [hy.2]⟩
  have hle2 : powerSeriesMean w ((y + R.toReal) / 2) ≤ M :=
    ge_of_tendsto hM (Filter.Eventually.mono (Ioo_mem_nhdsLT hy2.2) fun u hu ↦
      (hmono hy2 ⟨hy2.1.trans hu.1, hu.2⟩ hu.1).le)
  exact ⟨hpos, lt_of_lt_of_le (hmono hy hy2 (by linarith [hy.2])) hle2⟩

/-- When $a_0 > 0$, $R < \infty$, and $\lim_{y \to R^-} \mu(y) = +\infty$, the mean parameter
domain `PaperLib.ProbabilityTheory.meanDomain w R` equals $(0, \infty)$. -/
theorem meanDomain_eq_Ioi_of_tendsto_nhdsLT
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) (ha0 : 0 < a 0) (hR : R < ⊤)
    (htop : Tendsto (powerSeriesMean w) (𝓝[<] R.toReal) atTop) :
    meanDomain w R = Set.Ioi 0 := by
  have htoReal : 0 < R.toReal := ENNReal.toReal_pos hw.r_pos.ne' hR.ne
  have hnat := natDomain_eq_Ioo_of_lt_top hw.r_pos hR
  have hcont : ContinuousOn (powerSeriesMean w) (Set.Ioo 0 R.toReal) :=
    fun y hy ↦ (analyticAt_powerSeriesMean hw ha hnd (hnat ▸ hy)).continuousAt.continuousWithinAt
  have hsup : Set.Ioi 0 ⊆ meanDomain w R := by
    rw [meanDomain, hnat]
    exact isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr (Ioo_mem_nhdsGT htoReal))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT htoReal))
      hcont (tendsto_powerSeriesMean_nhdsGT_zero hw ha0) htop
  refine Set.Subset.antisymm ?_ hsup
  rintro x ⟨y, hy, rfl⟩
  exact powerSeriesMean_pos_of_mem_natDomain hw ha hnd ha0 hy

/-- When $a_0 > 0$, $R = \infty$, and $\lim_{y \to \infty} \mu(y) = +\infty$, the mean parameter
domain `PaperLib.ProbabilityTheory.meanDomain w R` equals $(0, \infty)$. -/
theorem meanDomain_eq_Ioi_of_tendsto_atTop
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) (ha0 : 0 < a 0) (hR : R = ⊤)
    (htop : Tendsto (powerSeriesMean w) atTop atTop) :
    meanDomain w R = Set.Ioi 0 := by
  have hnat : natDomain R = Set.Ioi 0 := by
    subst hR
    ext y
    simp [natDomain]
  have hcont : ContinuousOn (powerSeriesMean w) (Set.Ioi 0) :=
    fun y hy ↦ (analyticAt_powerSeriesMean hw ha hnd (hnat ▸ hy)).continuousAt.continuousWithinAt
  have hsup : Set.Ioi 0 ⊆ meanDomain w R := by
    rw [meanDomain, hnat]
    exact isPreconnected_Ioi.intermediate_value_Ioi
      (le_principal_iff.mpr self_mem_nhdsWithin) (le_principal_iff.mpr (Ioi_mem_atTop 0))
      hcont (tendsto_powerSeriesMean_nhdsGT_zero hw ha0) htop
  refine Set.Subset.antisymm ?_ hsup
  rintro x ⟨y, hy, rfl⟩
  exact powerSeriesMean_pos_of_mem_natDomain hw ha hnd ha0 hy

/-- Unified characterization of `PaperLib.ProbabilityTheory.meanDomain w R = Set.Ioi 0` when
$a_0 > 0$ and $\mu(y) \to +\infty$ at the upper endpoint of `PaperLib.ProbabilityTheory.natDomain R`
(either $R < \infty$ with $y \to R^-$ or $R = \infty$ with $y \to \infty$). -/
theorem meanDomain_eq_Ioi_of_tendsto
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) (ha0 : 0 < a 0)
    (htop : (R < ⊤ ∧ Tendsto (powerSeriesMean w) (𝓝[<] R.toReal) atTop) ∨
      (R = ⊤ ∧ Tendsto (powerSeriesMean w) atTop atTop)) :
    meanDomain w R = Set.Ioi 0 := by
  rcases htop with ⟨hR, hlim⟩ | ⟨hR, hlim⟩
  · exact meanDomain_eq_Ioi_of_tendsto_nhdsLT hw ha hnd ha0 hR hlim
  · exact meanDomain_eq_Ioi_of_tendsto_atTop hw ha hnd ha0 hR hlim

end DomainsAndInverse

/-! ### Variance function and mean-parameterized distribution -/

section VarianceFunction

variable {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}

/-- The variance function $v(x) = y(x) / y'(x)$ of a mean-parameterized power series
distribution. -/
def powerSeriesVarianceFun (w : ℝ → ℝ) (R : ℝ≥0∞) (x : ℝ) : ℝ :=
  powerSeriesMeanInv w R x / deriv (powerSeriesMeanInv w R) x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesVarianceFun`. -/
theorem powerSeriesVarianceFun_def (w : ℝ → ℝ) (R : ℝ≥0∞) (x : ℝ) :
    powerSeriesVarianceFun w R x =
      powerSeriesMeanInv w R x / deriv (powerSeriesMeanInv w R) x := by rfl

/-- Expressing `PaperLib.ProbabilityTheory.powerSeriesVarianceFun w R x` as
$y(x) \mu'(y(x))$ for $x \in \mathrm{meanDomain}\,w\,R$. -/
theorem powerSeriesVarianceFun_eq_mul_deriv
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    powerSeriesVarianceFun w R x =
      powerSeriesMeanInv w R x * deriv (powerSeriesMean w) (powerSeriesMeanInv w R x) := by
  rw [powerSeriesVarianceFun_def, (hasDerivAt_powerSeriesMeanInv hw ha hnd hx).deriv,
    div_inv_eq_mul]

/-- Under non-degeneracy, `PaperLib.ProbabilityTheory.powerSeriesVarianceFun w R x` is strictly
positive on `PaperLib.ProbabilityTheory.meanDomain w R`. -/
theorem powerSeriesVarianceFun_pos
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    0 < powerSeriesVarianceFun w R x :=
  div_pos (powerSeriesMeanInv_mem_natDomain hx).1 (deriv_powerSeriesMeanInv_pos hw ha hnd hx)

/-- Under non-degeneracy, `PaperLib.ProbabilityTheory.powerSeriesVarianceFun w R` is real-analytic
at every point of `PaperLib.ProbabilityTheory.meanDomain w R`. -/
theorem analyticAt_powerSeriesVarianceFun
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    AnalyticAt ℝ (powerSeriesVarianceFun w R) x :=
  (analyticAt_powerSeriesMeanInv hw ha hnd hx).div
    (analyticAt_powerSeriesMeanInv hw ha hnd hx).deriv
    (deriv_powerSeriesMeanInv_pos hw ha hnd hx).ne'

/-- Under non-degeneracy, the mean of the real cast under the mean-parameterized distribution
`scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)` equals $x$ for every
$x \in \mathrm{meanDomain}\,w\,R$. -/
theorem integral_natCast_meanParam_eq
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    ∫ k : ℕ, (k : ℝ) ∂(scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) = x := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  rw [integral_natCast_scalarPowerSeriesMeasure_eq hw ha hy.1 hy.2
    (w_pos_of_mem_natDomain hw ha hnd hy)]
  exact powerSeriesMean_powerSeriesMeanInv hx

/-- Under non-degeneracy, the variance of the real cast under the mean-parameterized distribution
`scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)` equals
`PaperLib.ProbabilityTheory.powerSeriesVarianceFun w R x` for every
$x \in \mathrm{meanDomain}\,w\,R$. -/
theorem variance_natCast_meanParam_eq
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    variance (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      powerSeriesVarianceFun w R x := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  rw [variance_natCast_scalarPowerSeriesMeasure_eq hw ha hy.1 hy.2
    (w_pos_of_mem_natDomain hw ha hnd hy),
    powerSeriesVarianceFun_eq_mul_deriv hw ha hnd hx]
  rfl

end VarianceFunction

/-! ### Generating functions and partial differential equations -/

section GeneratingFunctionPDEs

/-- The mean-parameterized probability-generating function $P(x, z) = w(y(x) z) / w(y(x))$. -/
def powerSeriesPGF (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) : ℝ :=
  w (powerSeriesMeanInv w R x * z) / w (powerSeriesMeanInv w R x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesPGF`. -/
theorem powerSeriesPGF_def (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) :
    powerSeriesPGF w R x z =
      w (powerSeriesMeanInv w R x * z) / w (powerSeriesMeanInv w R x) := by rfl

/-- The mean-parameterized moment-generating function $A(x, z) = w(y(x) e^z) / w(y(x))$. -/
def powerSeriesMGF (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) : ℝ :=
  w (powerSeriesMeanInv w R x * Real.exp z) / w (powerSeriesMeanInv w R x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesMGF`. -/
theorem powerSeriesMGF_def (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) :
    powerSeriesMGF w R x z =
      w (powerSeriesMeanInv w R x * Real.exp z) / w (powerSeriesMeanInv w R x) := by rfl

/-- The mean-parameterized central moment-generating function
$C(x, z) = e^{-x z} A(x, z)$. -/
def powerSeriesCentralMGF (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) : ℝ :=
  Real.exp (-x * z) * powerSeriesMGF w R x z

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesCentralMGF`. -/
theorem powerSeriesCentralMGF_def (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) :
    powerSeriesCentralMGF w R x z = Real.exp (-x * z) * powerSeriesMGF w R x z := by rfl

/-- The mean-parameterized cumulant-generating function $K(x, z) = \log A(x, z)$. -/
def powerSeriesCGF (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) : ℝ :=
  Real.log (powerSeriesMGF w R x z)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesCGF`. -/
theorem powerSeriesCGF_def (w : ℝ → ℝ) (R : ℝ≥0∞) (x z : ℝ) :
    powerSeriesCGF w R x z = Real.log (powerSeriesMGF w R x z) := by rfl

variable {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}

/-- Evaluation of `PaperLib.ProbabilityTheory.powerSeriesPGF` at $z = 1$ gives $1$ for every
$x \in \mathrm{meanDomain}\,w\,R$. -/
theorem powerSeriesPGF_one
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    powerSeriesPGF w R x 1 = 1 := by
  have hwy := w_pos_of_mem_natDomain hw ha hnd (powerSeriesMeanInv_mem_natDomain hx)
  simp [powerSeriesPGF_def, div_self hwy.ne']

/-- Evaluation of `PaperLib.ProbabilityTheory.powerSeriesMGF` at $z = 0$ gives $1$ for every
$x \in \mathrm{meanDomain}\,w\,R$. -/
theorem powerSeriesMGF_zero
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    powerSeriesMGF w R x 0 = 1 := by
  simpa [powerSeriesMGF_def, powerSeriesPGF_def] using powerSeriesPGF_one hw ha hnd hx

/-- Evaluation of `PaperLib.ProbabilityTheory.powerSeriesCentralMGF` at $z = 0$ gives $1$ for every
$x \in \mathrm{meanDomain}\,w\,R$. -/
theorem powerSeriesCentralMGF_zero
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    powerSeriesCentralMGF w R x 0 = 1 := by
  simp [powerSeriesCentralMGF_def, powerSeriesMGF_zero hw ha hnd hx]

/-- Evaluation of `PaperLib.ProbabilityTheory.powerSeriesCGF` at $z = 0$ gives $0$ for every
$x \in \mathrm{meanDomain}\,w\,R$. -/
theorem powerSeriesCGF_zero
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    powerSeriesCGF w R x 0 = 0 := by
  simp [powerSeriesCGF_def, powerSeriesMGF_zero hw ha hnd hx]

private lemma powerSeriesMGF_pos
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    0 < powerSeriesMGF w R x z := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  exact div_pos (w_pos_of_mem_natDomain hw ha hnd ⟨mul_pos hy.1 (Real.exp_pos z), hyz⟩)
    (w_pos_of_mem_natDomain hw ha hnd hy)

/-- Bridge between `TauCeti.Probability.pgf` under the mean-parameterized measure and
`PaperLib.ProbabilityTheory.powerSeriesPGF` on the disk of convergence. -/
theorem pgf_id_meanParam_eq
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {x z : ℝ} (hx : x ∈ meanDomain w R) (hyz : ‖powerSeriesMeanInv w R x * z‖ₑ < R) :
    TauCeti.Probability.pgf id (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) z =
      powerSeriesPGF w R x z := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  exact pgf_id_scalarPowerSeriesMeasure_eq hw ha hy.1 hy.2 (w_pos_of_mem_natDomain hw ha hnd hy) hyz

/-- Bridge between `ProbabilityTheory.mgf` of `Nat.cast` under the mean-parameterized measure
and `PaperLib.ProbabilityTheory.powerSeriesMGF` on the convergence half-line. -/
theorem mgf_natCast_meanParam_eq
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    mgf (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) z =
      powerSeriesMGF w R x z := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  exact mgf_natCast_scalarPowerSeriesMeasure_eq hw ha hy.1 hy.2
    (w_pos_of_mem_natDomain hw ha hnd hy) hyz

/-- Bridge between `ProbabilityTheory.mgf` of the centered variable `k ↦ (k : ℝ) - x` under the
mean-parameterized measure and `PaperLib.ProbabilityTheory.powerSeriesCentralMGF`. -/
theorem mgf_sub_meanParam_eq
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    mgf (fun k : ℕ ↦ (k : ℝ) - x) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) z =
      powerSeriesCentralMGF w R x z := by
  rw [powerSeriesCentralMGF_def, ← mgf_natCast_meanParam_eq hw ha hnd hx hyz]
  simp only [mgf]
  have hexp : ∀ k : ℕ,
      Real.exp (z * ((k : ℝ) - x)) = Real.exp (-x * z) * Real.exp (z * (k : ℝ)) :=
    fun k ↦ by
      rw [← Real.exp_add]
      ring_nf
  simp_rw [hexp]
  exact integral_const_mul _ _

/-- Bridge between `ProbabilityTheory.cgf` of `Nat.cast` under the mean-parameterized measure
and `PaperLib.ProbabilityTheory.powerSeriesCGF` on the convergence half-line. -/
theorem cgf_natCast_meanParam_eq
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    cgf (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) z =
      powerSeriesCGF w R x z := by
  rw [cgf, mgf_natCast_meanParam_eq hw ha hnd hx hyz, powerSeriesCGF_def]

private lemma hasDerivAt_powerSeriesPGF_fst
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {x z : ℝ} (hx : x ∈ meanDomain w R) (hyz : ‖powerSeriesMeanInv w R x * z‖ₑ < R) :
    HasDerivAt (fun u ↦ powerSeriesPGF w R u z)
      ((z * deriv (powerSeriesMeanInv w R) x * deriv w (powerSeriesMeanInv w R x * z) *
        w (powerSeriesMeanInv w R x) -
        w (powerSeriesMeanInv w R x * z) *
          (deriv (powerSeriesMeanInv w R) x * deriv w (powerSeriesMeanInv w R x))) /
        w (powerSeriesMeanInv w R x) ^ 2) x := by
  let y := powerSeriesMeanInv w R
  have hy_mem := powerSeriesMeanInv_mem_natDomain hx
  have hy_ball : ‖y x‖ₑ < R := by simpa [y, Real.eNorm_of_nonneg hy_mem.1.le] using hy_mem.2
  have hwy := w_pos_of_mem_natDomain hw ha hnd hy_mem
  have hy_d := (analyticAt_powerSeriesMeanInv hw ha hnd hx).differentiableAt.hasDerivAt
  have hw_yx :=
    (hw.analyticOnNhd (y x) (mem_eball_zero_iff.mpr hy_ball)).differentiableAt.hasDerivAt
  have hw_yxz :=
    (hw.analyticOnNhd (y x * z) (mem_eball_zero_iff.mpr hyz)).differentiableAt.hasDerivAt
  refine ((hw_yxz.comp x (hy_d.mul_const z)).div (hw_yx.comp x hy_d) hwy.ne').congr_deriv ?_
  dsimp [y]
  ring

private lemma hasDerivAt_powerSeriesPGF_snd
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R)
    {x z : ℝ} (hyz : ‖powerSeriesMeanInv w R x * z‖ₑ < R) :
    HasDerivAt (fun ζ ↦ powerSeriesPGF w R x ζ)
      (powerSeriesMeanInv w R x * deriv w (powerSeriesMeanInv w R x * z) /
        w (powerSeriesMeanInv w R x)) z := by
  let y := powerSeriesMeanInv w R x
  have hw_yxz :=
    (hw.analyticOnNhd (y * z) (mem_eball_zero_iff.mpr hyz)).differentiableAt.hasDerivAt
  refine ((hw_yxz.comp z ((hasDerivAt_id' z).const_mul y)).div_const (w y)).congr_deriv ?_
  dsimp [y]
  ring

/-- **Probability generating function PDE**: for $x \in \mathrm{meanDomain}\,w\,R$ and
$\|y(x) z\| < R$,
$v(x) \frac{\partial P}{\partial x}(x, z) - z \frac{\partial P}{\partial z}(x, z) + x P(x, z) = 0$
and $P(x, 1) = 1$. -/
theorem powerSeriesPGF_pde
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {x z : ℝ} (hx : x ∈ meanDomain w R) (hyz : ‖powerSeriesMeanInv w R x * z‖ₑ < R) :
    (powerSeriesVarianceFun w R x * deriv (fun u ↦ powerSeriesPGF w R u z) x -
      z * deriv (fun ζ ↦ powerSeriesPGF w R x ζ) z + x * powerSeriesPGF w R x z = 0) ∧
      powerSeriesPGF w R x 1 = 1 := by
  refine ⟨?_, powerSeriesPGF_one hw ha hnd hx⟩
  let y := powerSeriesMeanInv w R x
  have hdy_ne : deriv (powerSeriesMeanInv w R) x ≠ 0 :=
    (deriv_powerSeriesMeanInv_pos hw ha hnd hx).ne'
  have hmean : y * deriv w y / w y = x := powerSeriesMean_powerSeriesMeanInv hx
  rw [(hasDerivAt_powerSeriesPGF_fst hw ha hnd hx hyz).deriv,
    (hasDerivAt_powerSeriesPGF_snd hw hyz).deriv,
    powerSeriesVarianceFun_def, powerSeriesPGF_def]
  conv_lhs =>
    rhs
    lhs
    rw [← hmean]
  dsimp [y]
  field_simp
  ring

private lemma hasDerivAt_powerSeriesMGF_fst
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    HasDerivAt (fun u ↦ powerSeriesMGF w R u z)
      (deriv (fun u ↦ powerSeriesPGF w R u (Real.exp z)) x) x := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  have hyz_ball : ‖powerSeriesMeanInv w R x * Real.exp z‖ₑ < R := by
    simpa [Real.eNorm_of_nonneg (mul_pos hy.1 (Real.exp_pos z)).le] using hyz
  exact (hasDerivAt_powerSeriesPGF_fst hw ha hnd hx hyz_ball).differentiableAt.hasDerivAt

private lemma hasDerivAt_powerSeriesMGF_snd
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    HasDerivAt (fun ζ ↦ powerSeriesMGF w R x ζ)
      (deriv (fun η ↦ powerSeriesPGF w R x η) (Real.exp z) * Real.exp z) z := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  have hyz_ball : ‖powerSeriesMeanInv w R x * Real.exp z‖ₑ < R := by
    simpa [Real.eNorm_of_nonneg (mul_pos hy.1 (Real.exp_pos z)).le] using hyz
  exact (hasDerivAt_powerSeriesPGF_snd hw hyz_ball).differentiableAt.hasDerivAt.comp z
    (Real.hasDerivAt_exp z)

/-- **Moment generating function PDE**: for $x \in \mathrm{meanDomain}\,w\,R$ and
$\mathrm{ENNReal.ofReal}(y(x) e^z) < R$,
$v(x) \frac{\partial A}{\partial x}(x, z) - \frac{\partial A}{\partial z}(x, z) + x A(x, z) = 0$
and $A(x, 0) = 1$. -/
theorem powerSeriesMGF_pde
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    (powerSeriesVarianceFun w R x * deriv (fun u ↦ powerSeriesMGF w R u z) x -
      deriv (fun ζ ↦ powerSeriesMGF w R x ζ) z + x * powerSeriesMGF w R x z = 0) ∧
      powerSeriesMGF w R x 0 = 1 := by
  refine ⟨?_, powerSeriesMGF_zero hw ha hnd hx⟩
  have hy := powerSeriesMeanInv_mem_natDomain hx
  have hyz_ball : ‖powerSeriesMeanInv w R x * Real.exp z‖ₑ < R := by
    simpa [Real.eNorm_of_nonneg (mul_pos hy.1 (Real.exp_pos z)).le] using hyz
  have hpde := (powerSeriesPGF_pde hw ha hnd hx hyz_ball).1
  rw [(hasDerivAt_powerSeriesMGF_fst hw ha hnd hx hyz).deriv,
    (hasDerivAt_powerSeriesMGF_snd hw hx hyz).deriv]
  change powerSeriesVarianceFun w R x * deriv (fun u ↦ powerSeriesPGF w R u (Real.exp z)) x -
    deriv (fun η ↦ powerSeriesPGF w R x η) (Real.exp z) * Real.exp z +
    x * powerSeriesPGF w R x (Real.exp z) = 0
  linear_combination hpde

private lemma hasDerivAt_powerSeriesCentralMGF_fst
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    HasDerivAt (fun u ↦ powerSeriesCentralMGF w R u z)
      (-z * powerSeriesCentralMGF w R x z +
        Real.exp (-x * z) * deriv (fun u ↦ powerSeriesMGF w R u z) x) x := by
  have hexp := ((hasDerivAt_id' x).neg.mul_const z).exp
  have hA := (hasDerivAt_powerSeriesMGF_fst hw ha hnd hx hyz).differentiableAt.hasDerivAt
  refine (hexp.mul hA).congr_deriv ?_
  dsimp only [powerSeriesCentralMGF]
  simp only [Pi.neg_apply]
  ring

private lemma hasDerivAt_powerSeriesCentralMGF_snd
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    HasDerivAt (fun ζ ↦ powerSeriesCentralMGF w R x ζ)
      (-x * powerSeriesCentralMGF w R x z +
        Real.exp (-x * z) * deriv (fun ζ ↦ powerSeriesMGF w R x ζ) z) z := by
  have hexp := ((hasDerivAt_id' z).const_mul (-x)).exp
  have hA := (hasDerivAt_powerSeriesMGF_snd hw hx hyz).differentiableAt.hasDerivAt
  refine (hexp.mul hA).congr_deriv ?_
  rw [powerSeriesCentralMGF_def]
  ring

/-- **Central moment generating function PDE**: for $x \in \mathrm{meanDomain}\,w\,R$ and
$\mathrm{ENNReal.ofReal}(y(x) e^z) < R$,
$v(x) \bigl(\frac{\partial C}{\partial x}(x, z) + z C(x, z)\bigr) -
\frac{\partial C}{\partial z}(x, z) = 0$ and $C(x, 0) = 1$. -/
theorem powerSeriesCentralMGF_pde
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    (powerSeriesVarianceFun w R x *
        (deriv (fun u ↦ powerSeriesCentralMGF w R u z) x + z * powerSeriesCentralMGF w R x z) -
      deriv (fun ζ ↦ powerSeriesCentralMGF w R x ζ) z = 0) ∧
      powerSeriesCentralMGF w R x 0 = 1 := by
  refine ⟨?_, powerSeriesCentralMGF_zero hw ha hnd hx⟩
  have hpde := (powerSeriesMGF_pde hw ha hnd hx hyz).1
  rw [(hasDerivAt_powerSeriesCentralMGF_fst hw ha hnd hx hyz).deriv,
    (hasDerivAt_powerSeriesCentralMGF_snd hw hx hyz).deriv, powerSeriesCentralMGF_def]
  linear_combination Real.exp (-x * z) * hpde

/-- **Cumulant generating function PDE**: for $x \in \mathrm{meanDomain}\,w\,R$ and
$\mathrm{ENNReal.ofReal}(y(x) e^z) < R$,
$v(x) \frac{\partial K}{\partial x}(x, z) - \frac{\partial K}{\partial z}(x, z) + x = 0$ and
$K(x, 0) = 0$. -/
theorem powerSeriesCGF_pde
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x z : ℝ} (hx : x ∈ meanDomain w R)
    (hyz : ENNReal.ofReal (powerSeriesMeanInv w R x * Real.exp z) < R) :
    (powerSeriesVarianceFun w R x * deriv (fun u ↦ powerSeriesCGF w R u z) x -
      deriv (fun ζ ↦ powerSeriesCGF w R x ζ) z + x = 0) ∧
      powerSeriesCGF w R x 0 = 0 := by
  refine ⟨?_, powerSeriesCGF_zero hw ha hnd hx⟩
  have hA_ne : powerSeriesMGF w R x z ≠ 0 := (powerSeriesMGF_pos hw ha hnd hx hyz).ne'
  have hK_fst :=
    (hasDerivAt_powerSeriesMGF_fst hw ha hnd hx hyz).differentiableAt.hasDerivAt.log hA_ne
  have hK_snd := (hasDerivAt_powerSeriesMGF_snd hw hx hyz).differentiableAt.hasDerivAt.log hA_ne
  have hpde := (powerSeriesMGF_pde hw ha hnd hx hyz).1
  dsimp only [powerSeriesCGF]
  rw [hK_fst.deriv, hK_snd.deriv]
  field_simp
  linear_combination hpde

end GeneratingFunctionPDEs

/-! ### Moment and cumulant differential recurrences -/

section MomentAndCumulantRecurrences

private lemma iteratedDeriv_partial_snd_eq_iteratedFDeriv
    {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : AnalyticOnNhd ℝ F U)
    (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedDeriv m (fun t ↦ F (p.1, t)) p.2 = iteratedFDeriv ℝ m F p (fun _ ↦ (0, 1)) := by
  induction m generalizing p with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hev : (fun t ↦ iteratedDeriv m (fun s ↦ F (p.1, s)) t) =ᶠ[𝓝 p.2]
        fun t ↦ iteratedFDeriv ℝ m F (p.1, t) (fun _ ↦ (0, 1)) :=
      Filter.Eventually.mono
        ((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hp))
        fun _ ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m F) p :=
      (((hF p hp).contDiffAt (n := ⊤)).iteratedFDeriv_right le_top).differentiableAt one_ne_zero
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ (fun _ ↦ (0, 1))
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ m F (p.1, t) (fun _ ↦ (0, 1)))
        ((evalCLM.comp ((fderiv ℝ (iteratedFDeriv ℝ m F) p).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1) p.2 :=
      (evalCLM.hasFDerivAt.comp p.2
        (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2))).hasDerivAt
    rw [hcomp.deriv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
      evalCLM, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma deriv_iteratedDeriv_comm_of_contDiffAt_two
    {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hG : ContDiffAt ℝ 2 G p) :
    deriv (fun u ↦ deriv (fun ζ ↦ G (u, ζ)) p.2) p.1 =
      deriv (fun ζ ↦ deriv (fun u ↦ G (u, ζ)) p.1) p.2 := by
  obtain ⟨U, hpU, hGU⟩ := hG.contDiffOn (m := (2 : ℕ∞)) le_rfl (by simp)
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hpU
  have hG_on : ContDiffOn ℝ 2 G V := hGU.mono hVU
  have h1 : (fun u ↦ deriv (fun ζ ↦ G (u, ζ)) p.2) =ᶠ[𝓝 p.1]
      fun u ↦ fderiv ℝ G (u, p.2) (0, 1) :=
    Filter.Eventually.mono
      ((continuous_id.prodMk continuous_const).continuousAt.eventually (hV.mem_nhds hpV))
      fun u hu ↦ by
        have hdiff := ((hG_on (u, p.2) hu).contDiffAt (hV.mem_nhds hu)).differentiableAt two_ne_zero
        simpa [Function.comp_def] using
          (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right u p.2)).hasDerivAt.deriv
  have h2 : (fun ζ ↦ deriv (fun u ↦ G (u, ζ)) p.1) =ᶠ[𝓝 p.2]
      fun ζ ↦ fderiv ℝ G (p.1, ζ) (1, 0) :=
    Filter.Eventually.mono
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (hV.mem_nhds hpV))
      fun ζ hζ ↦ by
        have hdiff := ((hG_on (p.1, ζ) hζ).contDiffAt (hV.mem_nhds hζ)).differentiableAt two_ne_zero
        simpa [Function.comp_def] using
          (hdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 ζ)).hasDerivAt.deriv
  have hfdiff : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let eval01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let eval10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hd1 : HasDerivAt (fun u ↦ fderiv ℝ G (u, p.2) (0, 1))
      (fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1)) p.1 := by
    simpa [Function.comp_def, eval01] using (eval01.hasFDerivAt.comp p.1
      (hfdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2))).hasDerivAt
  have hd2 : HasDerivAt (fun ζ ↦ fderiv ℝ G (p.1, ζ) (1, 0))
      (fderiv ℝ (fderiv ℝ G) p (0, 1) (1, 0)) p.2 := by
    simpa [Function.comp_def, eval10] using (eval10.hasFDerivAt.comp p.2
      (hfdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2))).hasDerivAt
  rw [h1.deriv_eq, h2.deriv_eq, hd1.deriv, hd2.deriv]
  exact hG.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

private lemma deriv_iteratedDeriv_comm_of_analyticOnNhd
    {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : AnalyticOnNhd ℝ F U)
    (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedDeriv m (fun t ↦ deriv (fun u ↦ F (u, t)) p.1) p.2 =
      deriv (fun u ↦ iteratedDeriv m (fun t ↦ F (u, t)) p.2) p.1 := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    let G : ℝ × ℝ → ℝ := fun q ↦ iteratedFDeriv ℝ m F q (fun _ ↦ (0, 1))
    have hG_smooth : ContDiffAt ℝ 2 G p := by
      let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ (fun _ ↦ (0, 1))
      exact (evalCLM.contDiff.contDiffAt (n := 2)).comp p
        (((hF p hp).contDiffAt (n := ⊤)).iteratedFDeriv_right le_top)
    have h_lhs : (fun t ↦ deriv (fun u ↦ G (u, t)) p.1) =ᶠ[𝓝 p.2]
        fun t ↦ iteratedDeriv m (fun s ↦ deriv (fun u ↦ F (u, s)) p.1) t :=
      Filter.Eventually.mono
        ((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hp))
        fun t ht ↦ by
          have h_eq : (fun u ↦ G (u, t)) =ᶠ[𝓝 p.1]
              fun u ↦ iteratedDeriv m (fun s ↦ F (u, s)) t :=
            Filter.Eventually.mono
              ((continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds ht))
              fun _ hu ↦ (iteratedDeriv_partial_snd_eq_iteratedFDeriv hU hF m hu).symm
          dsimp only
          rw [h_eq.deriv_eq]
          exact (ih ht).symm
    have h_rhs : (fun u ↦ deriv (fun t ↦ G (u, t)) p.2) =ᶠ[𝓝 p.1]
        fun u ↦ iteratedDeriv (m + 1) (fun t ↦ F (u, t)) p.2 :=
      Filter.Eventually.mono
        ((continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hp))
        fun u hu ↦ by
          have h_eq : (fun t ↦ G (u, t)) =ᶠ[𝓝 p.2]
              fun t ↦ iteratedDeriv m (fun s ↦ F (u, s)) t :=
            Filter.Eventually.mono
              ((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hu))
              fun _ ht ↦ (iteratedDeriv_partial_snd_eq_iteratedFDeriv hU hF m ht).symm
          dsimp only
          rw [h_eq.deriv_eq, iteratedDeriv_succ]
    rw [iteratedDeriv_succ, ← h_lhs.deriv_eq, ← h_rhs.deriv_eq,
      deriv_iteratedDeriv_comm_of_contDiffAt_two hG_smooth]

private lemma analyticAt_deriv_fst_zero
    {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : AnalyticOnNhd ℝ F U)
    {x : ℝ} (hx0 : (x, (0 : ℝ)) ∈ U) :
    AnalyticAt ℝ (fun ζ ↦ deriv (fun u ↦ F (u, ζ)) x) 0 := by
  have h_eq : (fun ζ ↦ deriv (fun u ↦ F (u, ζ)) x) =ᶠ[𝓝 (0 : ℝ)]
      fun ζ ↦ fderiv ℝ F (x, ζ) (1, 0) :=
    Filter.Eventually.mono
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hx0))
      fun ζ hζ ↦ by
        simpa [Function.comp_def] using
          ((hF (x, ζ) hζ).differentiableAt.hasFDerivAt.comp x
            (hasFDerivAt_prodMk_left x ζ)).hasDerivAt.deriv
  refine AnalyticAt.congr ?_ h_eq.symm
  let eval10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hfderiv : AnalyticAt ℝ (fun ζ ↦ fderiv ℝ F (x, ζ)) 0 :=
    (hF.fderiv (x, 0) hx0).comp (analyticAt_const.prod analyticAt_id)
  exact (eval10.analyticAt (fderiv ℝ F (x, 0))).comp_of_eq hfderiv rfl

private def mgfDomain (w : ℝ → ℝ) (R : ℝ≥0∞) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ meanDomain w R ∧
    ENNReal.ofReal (powerSeriesMeanInv w R p.1 * Real.exp p.2) < R}

variable {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}

private lemma isOpen_mgfDomain
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) : IsOpen (mgfDomain w R) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, z⟩ ⟨hx, hyz⟩
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (powerSeriesMeanInv w R p.1 * Real.exp p.2)) (x, z) :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (((analyticAt_powerSeriesMeanInv hw ha hnd hx).continuousAt.comp continuousAt_fst).mul
        (Real.continuous_exp.continuousAt.comp continuousAt_snd))
  exact Filter.inter_mem (((isOpen_meanDomain hw ha hnd).preimage continuous_fst).mem_nhds hx)
    (hcont.eventually (isOpen_Iio.mem_nhds hyz))

private lemma mem_mgfDomain_zero {x : ℝ} (hx : x ∈ meanDomain w R) :
    (x, (0 : ℝ)) ∈ mgfDomain w R :=
  ⟨hx, by simpa using (powerSeriesMeanInv_mem_natDomain hx).2⟩

private lemma eventually_mem_mgfDomain_snd
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    ∀ᶠ ζ in 𝓝 (0 : ℝ), (x, ζ) ∈ mgfDomain w R :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_mgfDomain hw ha hnd).mem_nhds (mem_mgfDomain_zero hx))

private lemma analyticOnNhd_powerSeriesMGF
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ powerSeriesMGF w R p.1 p.2) (mgfDomain w R) := by
  rintro ⟨u, ζ⟩ ⟨hu, huz⟩
  have hy_mem := powerSeriesMeanInv_mem_natDomain hu
  have hy_ball : ‖powerSeriesMeanInv w R u‖ₑ < R := by
    simpa [Real.eNorm_of_nonneg hy_mem.1.le] using hy_mem.2
  have hyz_ball : ‖powerSeriesMeanInv w R u * Real.exp ζ‖ₑ < R := by
    simpa [Real.eNorm_of_nonneg (mul_pos hy_mem.1 (Real.exp_pos ζ)).le] using huz
  have hy_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ powerSeriesMeanInv w R p.1) (u, ζ) :=
    (analyticAt_powerSeriesMeanInv hw ha hnd hu).comp analyticAt_fst
  have hexp_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.exp p.2) (u, ζ) :=
    (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_analytic ζ).comp_of_eq analyticAt_snd rfl
  exact ((hw.analyticOnNhd _ (mem_eball_zero_iff.mpr hyz_ball)).comp_of_eq
    (hy_an.mul hexp_an) rfl).div
    ((hw.analyticOnNhd _ (mem_eball_zero_iff.mpr hy_ball)).comp_of_eq hy_an rfl)
    (w_pos_of_mem_natDomain hw ha hnd hy_mem).ne'

private lemma analyticOnNhd_powerSeriesCentralMGF
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ powerSeriesCentralMGF w R p.1 p.2) (mgfDomain w R) :=
  fun p hp ↦ ((Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_analytic (-p.1 * p.2)).comp_of_eq
    (analyticAt_fst.neg.mul analyticAt_snd) rfl).mul
    (analyticOnNhd_powerSeriesMGF hw ha hnd p hp)

private lemma analyticOnNhd_powerSeriesCGF
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ powerSeriesCGF w R p.1 p.2) (mgfDomain w R) := by
  rintro ⟨u, ζ⟩ ⟨hu, huz⟩
  exact (analyticAt_log (powerSeriesMGF_pos hw ha hnd hu huz)).comp_of_eq
    (analyticOnNhd_powerSeriesMGF hw ha hnd (u, ζ) ⟨hu, huz⟩) rfl

private lemma iteratedDeriv_powerSeriesMGF_zero_eq_moment
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) (m : ℕ) :
    iteratedDeriv m (fun ζ ↦ powerSeriesMGF w R x ζ) 0 =
      moment (Nat.cast : ℕ → ℝ) m (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  have hev : (fun ζ ↦ powerSeriesMGF w R x ζ) =ᶠ[𝓝 (0 : ℝ)]
      mgf (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) :=
    Filter.Eventually.mono (eventually_mem_mgfDomain_snd hw ha hnd hx)
      fun _ hζ ↦ (mgf_natCast_meanParam_eq hw ha hnd hx hζ.2).symm
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_mgf_zero_eq_moment
    (zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure hw ha hy.1 hy.2
      (w_pos_of_mem_natDomain hw ha hnd hy)) m]

private lemma iteratedDeriv_powerSeriesCentralMGF_zero_eq_centralMoment
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) (m : ℕ) :
    iteratedDeriv m (fun ζ ↦ powerSeriesCentralMGF w R x ζ) 0 =
      centralMoment (Nat.cast : ℕ → ℝ) m
        (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  let ν := scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)
  have h0_sub : (0 : ℝ) ∈ interior (integrableExpSet (fun k : ℕ ↦ (k : ℝ) - x) ν) := by
    simpa only [sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const
      (zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure hw ha hy.1 hy.2
        (w_pos_of_mem_natDomain hw ha hnd hy)) (-x)
  have hev : (fun ζ ↦ powerSeriesCentralMGF w R x ζ) =ᶠ[𝓝 (0 : ℝ)]
      mgf (fun k : ℕ ↦ (k : ℝ) - x) ν :=
    Filter.Eventually.mono (eventually_mem_mgfDomain_snd hw ha hnd hx)
      fun _ hζ ↦ (mgf_sub_meanParam_eq hw ha hnd hx hζ.2).symm
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_mgf_zero_eq_moment h0_sub m, moment_def, centralMoment]
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [integral_natCast_meanParam_eq hw ha hnd hx]

private lemma iteratedDeriv_powerSeriesCGF_zero_eq_cumulant
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) (m : ℕ) :
    iteratedDeriv m (fun ζ ↦ powerSeriesCGF w R x ζ) 0 =
      cumulant (Nat.cast : ℕ → ℝ) m (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) := by
  have hev : (fun ζ ↦ powerSeriesCGF w R x ζ) =ᶠ[𝓝 (0 : ℝ)]
      cgf (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) :=
    Filter.Eventually.mono (eventually_mem_mgfDomain_snd hw ha hnd hx)
      fun _ hζ ↦ (cgf_natCast_meanParam_eq hw ha hnd hx hζ.2).symm
  rw [hev.iteratedDeriv_eq m, cumulant_def]

private lemma iteratedDeriv_id_mul_zero {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiffAt ℝ m f 0) :
    iteratedDeriv m (fun ζ : ℝ ↦ ζ * f ζ) 0 = (m : ℝ) * iteratedDeriv (m - 1) f 0 := by
  have hid : ContDiffAt ℝ m (fun ζ : ℝ ↦ ζ) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid hf, Finset.sum_eq_single 1]
  · simp [Nat.choose_one_right]
  · intro k _ hk1
    rcases eq_or_ne k 0 with rfl | _
    · simp
    · simp [iteratedDeriv_fun_id_zero, hk1]
  · exact fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1

/-- Zeroth raw moment of the mean-parameterized power series distribution equals $1$. -/
theorem moment_natCast_meanParam_zero (w : ℝ → ℝ) (a : ℕ → ℝ) (R : ℝ≥0∞) (x : ℝ) :
    moment (Nat.cast : ℕ → ℝ) 0 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) = 1 := by
  simp

/-- First raw moment of the mean-parameterized power series distribution at
$x \in \mathrm{meanDomain}\,w\,R$ equals $x$. -/
theorem moment_natCast_meanParam_one
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    moment (Nat.cast : ℕ → ℝ) 1 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) = x := by
  rw [moment_one]
  exact integral_natCast_meanParam_eq hw ha hnd hx

/-- **Raw moment differential recurrence**: for every $m \in \mathbb{N}$ and
$x \in \mathrm{meanDomain}\,w\,R$,
$\alpha_{m+1}(x) = x \alpha_m(x) + v(x) \alpha_m'(x)$. -/
theorem moment_natCast_meanParam_succ
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) (m : ℕ) :
    moment (Nat.cast : ℕ → ℝ) (m + 1) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      x * moment (Nat.cast : ℕ → ℝ) m (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) +
        powerSeriesVarianceFun w R x * deriv (fun u ↦ moment (Nat.cast : ℕ → ℝ) m
          (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) x := by
  let M : ℝ × ℝ → ℝ := fun p ↦ powerSeriesMGF w R p.1 p.2
  have hU := isOpen_mgfDomain hw ha hnd
  have hM_an := analyticOnNhd_powerSeriesMGF hw ha hnd
  have hpde : (fun ζ ↦ deriv (fun ζ' ↦ M (x, ζ')) ζ) =ᶠ[𝓝 (0 : ℝ)]
      fun ζ ↦ x * M (x, ζ) + powerSeriesVarianceFun w R x * deriv (fun u ↦ M (u, ζ)) x :=
    Filter.Eventually.mono (eventually_mem_mgfDomain_snd hw ha hnd hx)
      fun _ hζ ↦ by linarith [(powerSeriesMGF_pde hw ha hnd hx hζ.2).1]
  have h0M : AnalyticAt ℝ (fun ζ ↦ M (x, ζ)) 0 :=
    (hM_an (x, 0) (mem_mgfDomain_zero hx)).comp (analyticAt_const.prod analyticAt_id)
  have h0dM := analyticAt_deriv_fst_zero hU hM_an (mem_mgfDomain_zero hx)
  have hev_u : (fun u ↦ iteratedDeriv m (fun ζ ↦ M (u, ζ)) 0) =ᶠ[𝓝 x]
      fun u ↦ moment (Nat.cast : ℕ → ℝ) m (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u)) :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      fun _ hu ↦ iteratedDeriv_powerSeriesMGF_zero_eq_moment hw ha hnd hu m
  rw [← iteratedDeriv_powerSeriesMGF_zero_eq_moment hw ha hnd hx (m + 1), iteratedDeriv_succ',
    hpde.iteratedDeriv_eq m,
    iteratedDeriv_fun_add (contDiffAt_const.mul (h0M.contDiffAt (n := m)))
      (contDiffAt_const.mul (h0dM.contDiffAt (n := m))),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_powerSeriesMGF_zero_eq_moment hw ha hnd hx m,
    deriv_iteratedDeriv_comm_of_analyticOnNhd hU hM_an m (mem_mgfDomain_zero hx),
    hev_u.deriv_eq]

/-- Zeroth central moment of the mean-parameterized power series distribution equals $1$. -/
theorem centralMoment_natCast_meanParam_zero (w : ℝ → ℝ) (a : ℕ → ℝ) (R : ℝ≥0∞) (x : ℝ) :
    centralMoment (Nat.cast : ℕ → ℝ) 0
      (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) = 1 := by
  simp

/-- First central moment of the mean-parameterized power series distribution equals $0$. -/
theorem centralMoment_natCast_meanParam_one (w : ℝ → ℝ) (a : ℕ → ℝ) (R : ℝ≥0∞) (x : ℝ) :
    centralMoment (Nat.cast : ℕ → ℝ) 1
      (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) = 0 := by
  simp

/-- **Central moment differential recurrence**: for every $m \ge 1$ and
$x \in \mathrm{meanDomain}\,w\,R$,
$\mu_{m+1}(x) = m v(x) \mu_{m-1}(x) + v(x) \mu_m'(x)$. -/
theorem centralMoment_natCast_meanParam_succ
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {x : ℝ} (hx : x ∈ meanDomain w R) {m : ℕ} (hm : 1 ≤ m) :
    centralMoment (Nat.cast : ℕ → ℝ) (m + 1)
        (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      (m : ℝ) * powerSeriesVarianceFun w R x *
        centralMoment (Nat.cast : ℕ → ℝ) (m - 1)
          (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) +
        powerSeriesVarianceFun w R x * deriv (fun u ↦ centralMoment (Nat.cast : ℕ → ℝ) m
          (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) x := by
  let C : ℝ × ℝ → ℝ := fun p ↦ powerSeriesCentralMGF w R p.1 p.2
  have hU := isOpen_mgfDomain hw ha hnd
  have hC_an := analyticOnNhd_powerSeriesCentralMGF hw ha hnd
  have hpde : (fun ζ ↦ deriv (fun ζ' ↦ C (x, ζ')) ζ) =ᶠ[𝓝 (0 : ℝ)]
      fun ζ ↦ powerSeriesVarianceFun w R x * (ζ * C (x, ζ)) +
        powerSeriesVarianceFun w R x * deriv (fun u ↦ C (u, ζ)) x :=
    Filter.Eventually.mono (eventually_mem_mgfDomain_snd hw ha hnd hx)
      fun _ hζ ↦ by linarith [(powerSeriesCentralMGF_pde hw ha hnd hx hζ.2).1]
  have h0C : AnalyticAt ℝ (fun ζ ↦ C (x, ζ)) 0 :=
    (hC_an (x, 0) (mem_mgfDomain_zero hx)).comp (analyticAt_const.prod analyticAt_id)
  have h0dC := analyticAt_deriv_fst_zero hU hC_an (mem_mgfDomain_zero hx)
  have hζC : ContDiffAt ℝ m (fun ζ : ℝ ↦ ζ * C (x, ζ)) 0 :=
    (contDiffAt_id : ContDiffAt ℝ m (fun ζ : ℝ ↦ ζ) 0).mul (h0C.contDiffAt (n := m))
  have hev_u : (fun u ↦ iteratedDeriv m (fun ζ ↦ C (u, ζ)) 0) =ᶠ[𝓝 x]
      fun u ↦ centralMoment (Nat.cast : ℕ → ℝ) m
        (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u)) :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      fun _ hu ↦ iteratedDeriv_powerSeriesCentralMGF_zero_eq_centralMoment hw ha hnd hu m
  rw [← iteratedDeriv_powerSeriesCentralMGF_zero_eq_centralMoment hw ha hnd hx (m + 1),
    iteratedDeriv_succ', hpde.iteratedDeriv_eq m,
    iteratedDeriv_fun_add (contDiffAt_const.mul hζC)
      (contDiffAt_const.mul (h0dC.contDiffAt (n := m))),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_id_mul_zero hm (h0C.contDiffAt (n := m)),
    iteratedDeriv_powerSeriesCentralMGF_zero_eq_centralMoment hw ha hnd hx (m - 1),
    deriv_iteratedDeriv_comm_of_analyticOnNhd hU hC_an m (mem_mgfDomain_zero hx),
    hev_u.deriv_eq]
  ring

/-- First classical cumulant of the mean-parameterized power series distribution at
$x \in \mathrm{meanDomain}\,w\,R$ equals $x$. -/
theorem cumulant_natCast_meanParam_one
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    cumulant (Nat.cast : ℕ → ℝ) 1 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) = x := by
  have hy := powerSeriesMeanInv_mem_natDomain hx
  rw [cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure
    hw ha hy.1 hy.2 (w_pos_of_mem_natDomain hw ha hnd hy))]
  exact integral_natCast_meanParam_eq hw ha hnd hx

/-- **Cumulant differential recurrence**: for every $m \ge 1$ and
$x \in \mathrm{meanDomain}\,w\,R$,
$\chi_{m+1}(x) = v(x) \chi_m'(x)$. -/
theorem cumulant_natCast_meanParam_succ
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {x : ℝ} (hx : x ∈ meanDomain w R) {m : ℕ} (hm : 1 ≤ m) :
    cumulant (Nat.cast : ℕ → ℝ) (m + 1) (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      powerSeriesVarianceFun w R x * deriv (fun u ↦ cumulant (Nat.cast : ℕ → ℝ) m
        (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) x := by
  let K : ℝ × ℝ → ℝ := fun p ↦ powerSeriesCGF w R p.1 p.2
  have hU := isOpen_mgfDomain hw ha hnd
  have hK_an := analyticOnNhd_powerSeriesCGF hw ha hnd
  have hpde : (fun ζ ↦ deriv (fun ζ' ↦ K (x, ζ')) ζ) =ᶠ[𝓝 (0 : ℝ)]
      fun ζ ↦ x + powerSeriesVarianceFun w R x * deriv (fun u ↦ K (u, ζ)) x :=
    Filter.Eventually.mono (eventually_mem_mgfDomain_snd hw ha hnd hx)
      fun _ hζ ↦ by linarith [(powerSeriesCGF_pde hw ha hnd hx hζ.2).1]
  have h0dK := analyticAt_deriv_fst_zero hU hK_an (mem_mgfDomain_zero hx)
  have hev_u : (fun u ↦ iteratedDeriv m (fun ζ ↦ K (u, ζ)) 0) =ᶠ[𝓝 x]
      fun u ↦ cumulant (Nat.cast : ℕ → ℝ) m
        (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u)) :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      fun _ hu ↦ iteratedDeriv_powerSeriesCGF_zero_eq_cumulant hw ha hnd hu m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hconst : iteratedDeriv (k + 1) (fun _ : ℝ ↦ x) 0 = 0 := by
    rw [iteratedDeriv_succ']
    simp
  rw [← iteratedDeriv_powerSeriesCGF_zero_eq_cumulant hw ha hnd hx (k + 1 + 1), iteratedDeriv_succ',
    hpde.iteratedDeriv_eq (k + 1),
    iteratedDeriv_fun_add contDiffAt_const (contDiffAt_const.mul (h0dK.contDiffAt (n := k + 1))),
    hconst, zero_add, iteratedDeriv_const_mul_field,
    deriv_iteratedDeriv_comm_of_analyticOnNhd hU hK_an (k + 1) (mem_mgfDomain_zero hx),
    hev_u.deriv_eq]

/-- Second raw moment of the mean-parameterized power series distribution equals $x^2 + v(x)$. -/
theorem moment_natCast_meanParam_two
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    moment (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      x ^ 2 + powerSeriesVarianceFun w R x := by
  have hev : (fun u ↦
      moment (Nat.cast : ℕ → ℝ) 1 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) =ᶠ[𝓝 x]
      id := Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
    fun _ hu ↦ moment_natCast_meanParam_one hw ha hnd hu
  rw [moment_natCast_meanParam_succ hw ha hnd hx 1, moment_natCast_meanParam_one hw ha hnd hx,
    hev.deriv_eq, deriv_id]
  ring

/-- Third raw moment of the mean-parameterized power series distribution equals
$x^3 + 3 x v(x) + v(x) v'(x)$. -/
theorem moment_natCast_meanParam_three
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    moment (Nat.cast : ℕ → ℝ) 3 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      x ^ 3 + 3 * x * powerSeriesVarianceFun w R x +
        powerSeriesVarianceFun w R x * deriv (powerSeriesVarianceFun w R) x := by
  have hev : (fun u ↦
      moment (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) =ᶠ[𝓝 x]
      fun u ↦ u ^ 2 + powerSeriesVarianceFun w R u :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      fun _ hu ↦ moment_natCast_meanParam_two hw ha hnd hu
  have hv_diff := (analyticAt_powerSeriesVarianceFun hw ha hnd hx).differentiableAt
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 + powerSeriesVarianceFun w R u)
      (↑2 * x ^ (2 - 1) + deriv (powerSeriesVarianceFun w R) x) x :=
    (hasDerivAt_pow 2 x).add hv_diff.hasDerivAt
  rw [moment_natCast_meanParam_succ hw ha hnd hx 2, moment_natCast_meanParam_two hw ha hnd hx,
    hev.deriv_eq, hd.deriv]
  ring

/-- Second central moment of the mean-parameterized power series distribution equals $v(x)$. -/
theorem centralMoment_natCast_meanParam_two
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    centralMoment (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      powerSeriesVarianceFun w R x := by
  rw [centralMoment_natCast_meanParam_succ hw ha hnd hx le_rfl,
    centralMoment_natCast_meanParam_zero]
  simp

/-- Third central moment of the mean-parameterized power series distribution equals
$v(x) v'(x)$. -/
theorem centralMoment_natCast_meanParam_three
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    centralMoment (Nat.cast : ℕ → ℝ) 3 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      powerSeriesVarianceFun w R x * deriv (powerSeriesVarianceFun w R) x := by
  have hev : (fun u ↦ centralMoment (Nat.cast : ℕ → ℝ) 2
      (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) =ᶠ[𝓝 x]
      powerSeriesVarianceFun w R :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      fun _ hu ↦ centralMoment_natCast_meanParam_two hw ha hnd hu
  rw [centralMoment_natCast_meanParam_succ hw ha hnd hx (by decide),
    centralMoment_natCast_meanParam_one, hev.deriv_eq]
  ring

/-- Second classical cumulant of the mean-parameterized power series distribution equals $v(x)$. -/
theorem cumulant_natCast_meanParam_two
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    cumulant (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      powerSeriesVarianceFun w R x := by
  have hev : (fun u ↦ cumulant (Nat.cast : ℕ → ℝ) 1
      (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      fun _ hu ↦ cumulant_natCast_meanParam_one hw ha hnd hu
  rw [cumulant_natCast_meanParam_succ hw ha hnd hx le_rfl, hev.deriv_eq, deriv_id, mul_one]

/-- Third classical cumulant of the mean-parameterized power series distribution equals
$v(x) v'(x)$. -/
theorem cumulant_natCast_meanParam_three
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) {x : ℝ} (hx : x ∈ meanDomain w R) :
    cumulant (Nat.cast : ℕ → ℝ) 3 (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R x)) =
      powerSeriesVarianceFun w R x * deriv (powerSeriesVarianceFun w R) x := by
  have hev : (fun u ↦ cumulant (Nat.cast : ℕ → ℝ) 2
      (scalarPowerSeriesMeasure a (powerSeriesMeanInv w R u))) =ᶠ[𝓝 x]
      powerSeriesVarianceFun w R :=
    Filter.Eventually.mono ((isOpen_meanDomain hw ha hnd).mem_nhds hx)
      fun _ hu ↦ cumulant_natCast_meanParam_two hw ha hnd hu
  rw [cumulant_natCast_meanParam_succ hw ha hnd hx (by decide), hev.deriv_eq]

end MomentAndCumulantRecurrences

end PaperLib.ProbabilityTheory
