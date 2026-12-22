module

public import PaperLib.Analysis.Sobolev.VisualBoundary

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weight-Shifting Reduction for Weighted Hardy Inequalities

Under standard Lean axioms, this module proves Lehrbäck's exponent- and weight-shifting reduction
for weighted $(p, \beta)$-Hardy inequalities on proper open subsets of $\mathbb{R}^n$: whenever
$1 < p$, $0 < \beta$, and $1 < p - \beta$, the unweighted $(p - \beta, 0)$-Hardy inequality on
$\Omega \subsetneq \mathbb{R}^n$ implies the weighted $(p, \beta)$-Hardy inequality on $\Omega$.

The proof regularizes the test function $u \in C_c^\infty(\Omega)$ via
$v_k(x) = (u(x)^2 + \varepsilon_k^2)^{\alpha / 2} - \varepsilon_k^\alpha$ with
$\alpha = p / (p - \beta) > 1$ and $\varepsilon_k = (k + 1)^{-1}$, applies the unweighted
$(p - \beta, 0)$-Hardy inequality to each $v_k$, passes to the limit by dominated convergence, and
closes the estimate with Hölder's inequality for the conjugate exponents $p / \beta$ and
$p / (p - \beta)$.

## Main results

* `PaperLib.MeasureTheory.admitsWeightedHardy_of_unweighted`: if $\Omega \subsetneq \mathbb{R}^n$
  is open, $1 < p$, $0 < \beta$, $1 < p - \beta$, and $\Omega$ admits the unweighted
  $(p - \beta, 0)$-Hardy inequality, then $\Omega$ admits the weighted $(p, \beta)$-Hardy
  inequality.

## References

* J. Lehrbäck, "Weighted Hardy inequalities beyond Lipschitz domains",
  *Proc. Amer. Math. Soc.* **142** (2014), no. 5, 1705–1715.
* H. Abbas, A. Azzouz, *Rectifiability of the straight visible boundary and the limits of
  segment-based Hardy criteria*, arXiv:2609.22407 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

private noncomputable def mollPower (α ε t : ℝ) : ℝ :=
  (t ^ 2 + ε ^ 2) ^ (α / 2) - ε ^ α

private lemma mollPower_zero {α ε : ℝ} (hε : 0 < ε) : mollPower α ε 0 = 0 := by
  unfold mollPower
  have h1 : (0 ^ 2 + ε ^ 2) ^ (α / 2) = ε ^ α := by
    rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
    congr 1
    ring
  rw [h1, sub_self]

private lemma mollPower_nonneg {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (t : ℝ) :
    0 ≤ mollPower α ε t := by
  unfold mollPower
  rw [sub_nonneg]
  have h1 : ε ^ α = (ε ^ 2) ^ (α / 2) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
    congr 1
    ring
  rw [h1]
  exact Real.rpow_le_rpow (sq_nonneg ε) (le_add_of_nonneg_left (sq_nonneg t)) (by positivity)

private lemma mollPower_le {α ε M : ℝ} (hα : 0 < α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {t : ℝ} (ht : |t| ≤ M) :
    mollPower α ε t ≤ (M ^ 2 + 1) ^ (α / 2) := by
  unfold mollPower
  have hsub : (t ^ 2 + ε ^ 2) ^ (α / 2) - ε ^ α ≤ (t ^ 2 + ε ^ 2) ^ (α / 2) :=
    sub_le_self _ (Real.rpow_nonneg hε_pos.le α)
  refine hsub.trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  have ht2 : t ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hε2 : ε ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hε_pos.le hε_le 2
    simpa using this
  linarith

private lemma hasDerivAt_mollPower {α ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (mollPower α ε) (α * (t ^ 2 + ε ^ 2) ^ (α / 2 - 1) * t) t := by
  unfold mollPower
  have hbase_pos : 0 < t ^ 2 + ε ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ε ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (ε ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (α / 2))
      ((α / 2) * (t ^ 2 + ε ^ 2) ^ (α / 2 - 1)) (t ^ 2 + ε ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')
  have h3 := (h2.comp t h1).sub_const (ε ^ α)
  have hval : (α / 2) * (t ^ 2 + ε ^ 2) ^ (α / 2 - 1) * (2 * t) =
      α * (t ^ 2 + ε ^ 2) ^ (α / 2 - 1) * t := by ring
  rw [hval] at h3
  exact h3

private lemma contDiff_mollPower_comp {n : ℕ} {α ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ mollPower α ε (u x)) := by
  unfold mollPower
  have hbase : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ u x ^ 2 + ε ^ 2) :=
    (hu.pow 2).add contDiff_const
  have hne : ∀ x, u x ^ 2 + ε ^ 2 ≠ 0 := fun x ↦ by positivity
  exact (hbase.rpow_const_of_ne hne).sub contDiff_const

private lemma norm_fderiv_mollPower_comp {n : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun y ↦ mollPower α ε (u y)) x‖ =
      α * (u x ^ 2 + ε ^ 2) ^ (α / 2 - 1) * |u x| * ‖fderiv ℝ u x‖ := by
  have hfu : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ mollPower α ε (u y))
      ((α * (u x ^ 2 + ε ^ 2) ^ (α / 2 - 1) * u x) • fderiv ℝ u x) x :=
    (hasDerivAt_mollPower hε (u x)).comp_hasFDerivAt x hfu
  rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]
  have hbase_pos : 0 < u x ^ 2 + ε ^ 2 := by positivity
  have hpos : 0 < α * (u x ^ 2 + ε ^ 2) ^ (α / 2 - 1) :=
    mul_pos hα (Real.rpow_pos_of_pos hbase_pos _)
  rw [abs_mul, abs_of_pos hpos]

private lemma rpow_mul_abs_le {α ε M : ℝ} (hα : 1 < α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {t : ℝ} (ht : |t| ≤ M) :
    (t ^ 2 + ε ^ 2) ^ (α / 2 - 1) * |t| ≤ (M ^ 2 + 1) ^ ((α - 1) / 2) := by
  have hbase_pos : 0 < t ^ 2 + ε ^ 2 := by positivity
  have habs_le : |t| ≤ (t ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (sq_nonneg t) (le_add_of_nonneg_right (sq_nonneg ε)) (by positivity)
  have h1 : (t ^ 2 + ε ^ 2) ^ (α / 2 - 1) * |t| ≤
      (t ^ 2 + ε ^ 2) ^ (α / 2 - 1) * (t ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg hbase_pos.le _)
  have h2 : (t ^ 2 + ε ^ 2) ^ (α / 2 - 1) * (t ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) =
      (t ^ 2 + ε ^ 2) ^ ((α - 1) / 2) := by
    rw [← Real.rpow_add hbase_pos]
    congr 1
    ring
  rw [h2] at h1
  refine h1.trans (Real.rpow_le_rpow hbase_pos.le ?_ (by linarith))
  have ht2 : t ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hε2 : ε ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hε_pos.le hε_le 2
    simpa using this
  linarith

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_mollPower_rpow {α q : ℝ} (hα : 0 < α) (hq : 0 < q) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ |mollPower α ((1 : ℝ) / ((k : ℝ) + 1)) t| ^ q)
      atTop (𝓝 (|t| ^ (α * q))) := by
  have hε := tendsto_inv_nat_add_one
  have hsq : Tendsto (fun k : ℕ ↦ t ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 (t ^ 2)) := by
    simpa using tendsto_const_nhds.add (hε.pow 2)
  have hterm1 : Tendsto (fun k : ℕ ↦ (t ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) ^ (α / 2))
      atTop (𝓝 ((t ^ 2) ^ (α / 2))) :=
    (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr (by positivity))).tendsto.comp hsq
  have hterm2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ α) 0 :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr hα)
    have hcomp : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
      hcont.tendsto.comp hε
    rwa [Real.zero_rpow hα.ne'] at hcomp
  have hφ : Tendsto (fun k : ℕ ↦ mollPower α ((1 : ℝ) / ((k : ℝ) + 1)) t)
      atTop (𝓝 (|t| ^ α)) := by
    have hlim : (t ^ 2) ^ (α / 2) - 0 = |t| ^ α := by
      rw [sub_zero, ← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
      congr 1
      ring
    simpa [mollPower, hlim] using hterm1.sub hterm2
  have habs : Tendsto (fun k : ℕ ↦ |mollPower α ((1 : ℝ) / ((k : ℝ) + 1)) t|)
      atTop (𝓝 (|t| ^ α)) := by
    simpa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)] using hφ.abs
  have hpow : Tendsto (fun k : ℕ ↦ |mollPower α ((1 : ℝ) / ((k : ℝ) + 1)) t| ^ q)
      atTop (𝓝 ((|t| ^ α) ^ q)) :=
    (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr hq)).tendsto.comp habs
  simpa [← Real.rpow_mul (abs_nonneg t)] using hpow

private lemma tendsto_mollPower_deriv_rpow {α q : ℝ} (hα : 1 < α) (hq : 0 < q) (t g : ℝ)
    (hg : 0 ≤ g) :
    Tendsto
      (fun k : ℕ ↦ (α * (t ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) ^ (α / 2 - 1) * |t| * g) ^ q)
      atTop (𝓝 (α ^ q * (|t| ^ ((α - 1) * q) * g ^ q))) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  by_cases ht : t = 0
  · subst ht
    have hβ_pos : 0 < (α - 1) * q := mul_pos (by linarith) hq
    simp [Real.zero_rpow hq.ne', Real.zero_rpow hβ_pos.ne']
  · have ht_pos : 0 < |t| := abs_pos.mpr ht
    have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have hε := tendsto_inv_nat_add_one
    have hsq : Tendsto (fun k : ℕ ↦ t ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2)
        atTop (𝓝 (t ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε.pow 2)
    have hrpow : Tendsto
        (fun k : ℕ ↦ (t ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) ^ (α / 2 - 1))
        atTop (𝓝 ((t ^ 2) ^ (α / 2 - 1))) :=
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht2_ne)).tendsto.comp hsq
    have hbase : Tendsto
        (fun k : ℕ ↦ α * (t ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) ^ (α / 2 - 1) * |t| * g)
        atTop (𝓝 (α * |t| ^ (α - 1) * g)) := by
      have hlim : (t ^ 2) ^ (α / 2 - 1) * |t| = |t| ^ (α - 1) := by
        rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul ht_pos.le]
        have h1 : (2 : ℕ) * (α / 2 - 1) = α - 2 := by push_cast; ring
        rw [h1]
        conv_lhs => rhs; rw [← Real.rpow_one |t|]
        rw [← Real.rpow_add ht_pos]
        congr 1
        ring
      have hmul := ((tendsto_const_nhds (x := α)).mul hrpow).mul
        (tendsto_const_nhds (x := |t|)) |>.mul (tendsto_const_nhds (x := g))
      simpa [mul_assoc, hlim] using hmul
    have hpow : Tendsto
        (fun k : ℕ ↦ (α * (t ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) ^ (α / 2 - 1) * |t| * g) ^ q)
        atTop (𝓝 ((α * |t| ^ (α - 1) * g) ^ q)) :=
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr hq)).tendsto.comp hbase
    have hrhs : (α * |t| ^ (α - 1) * g) ^ q = α ^ q * (|t| ^ ((α - 1) * q) * g ^ q) := by
      rw [mul_assoc, Real.mul_rpow hα_pos.le (mul_nonneg (Real.rpow_nonneg ht_pos.le _) hg),
        Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) hg, ← Real.rpow_mul ht_pos.le]
    rwa [hrhs] at hpow

private lemma norm_gradient_eq_norm_fderiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (u : F → ℝ) (x : F) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma weightedHardy_intermediate_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p β Cq : ℝ} (hp : 1 < p) (hβ : 0 < β) (hq : 1 < p - β)
    (hCq : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v → HasCompactSupport v → tsupport v ⊆ Ω →
        ∫ x in Ω, |v x| ^ (p - β) * Metric.infDist x (frontier Ω) ^ (0 - (p - β)) ≤
          Cq * ∫ x in Ω, ‖fderiv ℝ v x‖ ^ (p - β) * Metric.infDist x (frontier Ω) ^ (0 : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hu_supp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω)
    (hK_ne : (tsupport u).Nonempty) :
    ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) ≤
      Cq * (p / (p - β)) ^ (p - β) *
        ∫ x in Ω, |u x| ^ β * ‖fderiv ℝ u x‖ ^ (p - β) := by
  set q : ℝ := p - β
  set α : ℝ := p / q
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hα_gt : 1 < α := (one_lt_div hq_pos).mpr (by dsimp [q]; linarith)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hαq : α * q = p := div_mul_cancel₀ p hq_pos.ne'
  have hα1q : (α - 1) * q = β := by
    rw [sub_mul, one_mul, hαq]
    dsimp [q]
    ring
  set K : Set (EuclideanSpace ℝ (Fin n)) := tsupport u
  have hK_comp : IsCompact K := hu_supp
  have hK_closed : IsClosed K := isClosed_tsupport u
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hu_zero : ∀ x, x ∉ K → u x = 0 := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hdu_zero : ∀ x, x ∉ K → fderiv ℝ u x = 0 := fun x hx ↦ by
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx] with y hy
      exact hu_zero y hy
    rw [hev.fderiv_eq]
    simp
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn hu_diff.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn
    (hu_diff.continuous_fderiv (by simp)).norm.continuousOn
  set M : ℝ := max (max M₁ M₂) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hu_bdd : ∀ x ∈ K, |u x| ≤ M := fun x hx ↦ by
    have h1 := hM₁ x hx
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
  have hdu_bdd : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ M := fun x hx ↦ by
    have h1 := hM₂ x hx
    rw [Real.norm_eq_abs, abs_norm] at h1
    exact h1.trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
  obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
  set d_min : ℝ := Metric.infDist x₀ (frontier Ω)
  have hd_min_pos : 0 < d_min := Metric.infDist_frontier_pos hΩ_open hΩ_proper (hu_sub hx₀K)
  have hd_min_le : ∀ x ∈ K, d_min ≤ Metric.infDist x (frontier Ω) := fun x hx ↦ hx₀_min hx
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_le : ∀ k, ε k ≤ 1 := fun k ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  let v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ mollPower α (ε k) (u x)
  have hv_diff : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v k) :=
    fun k ↦ contDiff_mollPower_comp (hε_pos k) hu_diff
  have hv_zero : ∀ k x, x ∉ K → v k x = 0 := fun k x hx ↦ by
    simp [v, hu_zero x hx, mollPower_zero (hε_pos k)]
  have hv_supp_sub : ∀ k, Function.support (v k) ⊆ Function.support u := fun k x hx ↦ by
    intro hux
    exact hx (by simp [v, hux, mollPower_zero (hε_pos k)])
  have hv_tsupp : ∀ k, tsupport (v k) ⊆ K := fun k ↦ closure_mono (hv_supp_sub k)
  have hv_comp : ∀ k, HasCompactSupport (v k) := fun k ↦
    hu_supp.of_isClosed_subset (isClosed_tsupport (v k)) (hv_tsupp k)
  have hv_sub : ∀ k, tsupport (v k) ⊆ Ω := fun k ↦ (hv_tsupp k).trans hu_sub
  have hv_fderiv : ∀ k x,
      ‖fderiv ℝ (v k) x‖ = α * (u x ^ 2 + (ε k) ^ 2) ^ (α / 2 - 1) * |u x| * ‖fderiv ℝ u x‖ :=
    fun k x ↦ norm_fderiv_mollPower_comp hα_pos (hε_pos k) hu_diff x
  have hK_fin : (volume.restrict Ω) K < ⊤ :=
    (Measure.restrict_apply_le Ω K).trans_lt hK_comp.measure_lt_top
  -- Dominated convergence for the left-hand side
  let F₁ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ |v k x| ^ q * Metric.infDist x (frontier Ω) ^ (0 - q)
  let B₁ : ℝ := ((M ^ 2 + 1) ^ (α / 2)) ^ q * d_min ^ (0 - q)
  have hF₁_meas : ∀ k, AEStronglyMeasurable (F₁ k) (volume.restrict Ω) := fun k ↦
    (integrableOn_weightedHardy_lhs hΩ_open hΩ_proper hq_pos 0
      (hv_diff k) (hv_comp k) (hv_sub k)).aestronglyMeasurable
  have hB₁_int : Integrable (K.indicator (fun _ ↦ B₁)) (volume.restrict Ω) :=
    (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
  have hF₁_bound : ∀ k, ∀ᵐ x ∂(volume.restrict Ω), ‖F₁ k x‖ ≤ K.indicator (fun _ ↦ B₁) x :=
    fun k ↦ ae_restrict_of_forall_mem hΩ_open.measurableSet fun x _ ↦ by
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg Metric.infDist_nonneg _))]
        have hv_nonneg : 0 ≤ v k x := mollPower_nonneg hα_pos (hε_pos k) (u x)
        have hv_le : |v k x| ≤ (M ^ 2 + 1) ^ (α / 2) := by
          rw [abs_of_nonneg hv_nonneg]
          exact mollPower_le hα_pos (hε_pos k) (hε_le k) (hu_bdd x hxK)
        have hd_le : Metric.infDist x (frontier Ω) ^ (0 - q) ≤ d_min ^ (0 - q) :=
          Real.rpow_le_rpow_of_nonpos hd_min_pos (hd_min_le x hxK) (by linarith)
        exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hv_le hq_pos.le) hd_le
          (Real.rpow_nonneg Metric.infDist_nonneg _) (Real.rpow_nonneg (by positivity) _)
      · rw [indicator_of_notMem hxK]
        simp [F₁, hv_zero k x hxK, Real.zero_rpow hq_pos.ne']
  have hF₁_lim : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun k ↦ F₁ k x) atTop
        (𝓝 (|u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p))) :=
    Filter.Eventually.of_forall fun x ↦ by
      have hexp : (0 : ℝ) - q = β - p := by dsimp [q]; ring
      have hlim := (tendsto_mollPower_rpow hα_pos hq_pos (u x)).mul_const
        (Metric.infDist x (frontier Ω) ^ (0 - q))
      simpa [F₁, v, ε, hαq, hexp] using hlim
  have h_lhs_lim : Tendsto (fun k ↦ ∫ x in Ω, F₁ k x) atTop
      (𝓝 (∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p))) :=
    tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ B₁))
      hF₁_meas hB₁_int hF₁_bound hF₁_lim
  -- Dominated convergence for the right-hand side
  let F₂ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ ‖fderiv ℝ (v k) x‖ ^ q * Metric.infDist x (frontier Ω) ^ (0 : ℝ)
  let B₂ : ℝ := (α * (M ^ 2 + 1) ^ ((α - 1) / 2) * M) ^ q
  have hF₂_meas : ∀ k, AEStronglyMeasurable (F₂ k) (volume.restrict Ω) := fun k ↦ by
    have hint := integrableOn_weightedHardy_rhs hΩ_open hΩ_proper hq_pos 0
      (hv_diff k) (hv_comp k) (hv_sub k)
    simp_rw [norm_gradient_eq_norm_fderiv] at hint
    exact hint.aestronglyMeasurable
  have hB₂_int : Integrable (K.indicator (fun _ ↦ B₂)) (volume.restrict Ω) :=
    (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
  have hF₂_bound : ∀ k, ∀ᵐ x ∂(volume.restrict Ω), ‖F₂ k x‖ ≤ K.indicator (fun _ ↦ B₂) x :=
    fun k ↦ ae_restrict_of_forall_mem hΩ_open.measurableSet fun x _ ↦ by
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by simp))]
        simp only [Real.rpow_zero, mul_one]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
        rw [hv_fderiv k x]
        have h1 := rpow_mul_abs_le hα_gt (hε_pos k) (hε_le k) (hu_bdd x hxK)
        have h2 : α * (u x ^ 2 + (ε k) ^ 2) ^ (α / 2 - 1) * |u x| ≤
            α * (M ^ 2 + 1) ^ ((α - 1) / 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hα_pos.le
        exact mul_le_mul h2 (hdu_bdd x hxK) (norm_nonneg _) (by positivity)
      · rw [indicator_of_notMem hxK]
        simp [F₂, hv_fderiv k x, hdu_zero x hxK, Real.zero_rpow hq_pos.ne']
  have hF₂_lim : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun k ↦ F₂ k x) atTop (𝓝 (α ^ q * (|u x| ^ β * ‖fderiv ℝ u x‖ ^ q))) :=
    Filter.Eventually.of_forall fun x ↦ by
      have hlim := tendsto_mollPower_deriv_rpow hα_gt hq_pos (u x) ‖fderiv ℝ u x‖ (norm_nonneg _)
      simpa [F₂, hv_fderiv, ε, hα1q, Real.rpow_zero] using hlim
  have h_rhs_lim : Tendsto (fun k ↦ ∫ x in Ω, F₂ k x) atTop
      (𝓝 (α ^ q * ∫ x in Ω, |u x| ^ β * ‖fderiv ℝ u x‖ ^ q)) := by
    have h1 := tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ B₂))
      hF₂_meas hB₂_int hF₂_bound hF₂_lim
    simpa [integral_const_mul] using h1
  have h_step : ∀ k, ∫ x in Ω, F₁ k x ≤ Cq * ∫ x in Ω, F₂ k x :=
    fun k ↦ hCq (v k) (hv_diff k) (hv_comp k) (hv_sub k)
  have h_lim_le := le_of_tendsto_of_tendsto h_lhs_lim (h_rhs_lim.const_mul Cq)
    (Filter.Eventually.of_forall h_step)
  simpa [mul_assoc] using h_lim_le

private lemma weightedHardy_holder_step {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p β Cq : ℝ} (hp : 1 < p) (hβ : 0 < β) (hq : 1 < p - β) (hCq_pos : 0 < Cq)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hu_supp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω)
    (h_inter : ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) ≤
      Cq * (p / (p - β)) ^ (p - β) *
        ∫ x in Ω, |u x| ^ β * ‖fderiv ℝ u x‖ ^ (p - β)) :
    ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) ≤
      (Cq * (p / (p - β)) ^ (p - β)) ^ (p / (p - β)) *
        ∫ x in Ω, ‖fderiv ℝ u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β := by
  set q : ℝ := p - β
  set α : ℝ := p / q
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hα_pos : 0 < α := div_pos hp_pos hq_pos
  have hK_pos : 0 < Cq * α ^ q := mul_pos hCq_pos (Real.rpow_pos_of_pos hα_pos q)
  set p₁ : ℝ := p / β
  set p₂ : ℝ := p / q
  have hp₁_pos : 0 < p₁ := div_pos hp_pos hβ
  have hp₂_pos : 0 < p₂ := div_pos hp_pos hq_pos
  have hp₁p₂ : p₁.HolderConjugate p₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hβ).mpr (by dsimp [q] at hq; linarith), ?_⟩
    dsimp [p₁, p₂, q]
    field_simp
    ring
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ |u x| ^ β * Metric.infDist x (frontier Ω) ^ (β * (β - p) / p)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ‖fderiv ℝ u x‖ ^ q * Metric.infDist x (frontier Ω) ^ (q * β / p)
  have hf₁_nonneg : 0 ≤ᵐ[μ] f₁ := Filter.Eventually.of_forall fun x ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg Metric.infDist_nonneg _)
  have hf₂_nonneg : 0 ≤ᵐ[μ] f₂ := Filter.Eventually.of_forall fun x ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg Metric.infDist_nonneg _)
  have hf₁_cont : ContinuousOn f₁ Ω := by
    refine ContinuousOn.mul ?_ ?_
    · exact (hu_diff.continuous.abs.rpow_const (fun _ ↦ Or.inr hβ.le)).continuousOn
    · intro x hx
      have hd_ne : Metric.infDist x (frontier Ω) ≠ 0 :=
        (Metric.infDist_frontier_pos hΩ_open hΩ_proper hx).ne'
      exact ((Metric.continuous_infDist_pt (frontier Ω)).continuousAt.rpow
        continuousAt_const (Or.inl hd_ne)).continuousWithinAt
  have hf₂_cont : ContinuousOn f₂ Ω := by
    refine ContinuousOn.mul ?_ ?_
    · exact ((hu_diff.continuous_fderiv (by simp)).norm.rpow_const
        (fun _ ↦ Or.inr hq_pos.le)).continuousOn
    · intro x hx
      have hd_ne : Metric.infDist x (frontier Ω) ≠ 0 :=
        (Metric.infDist_frontier_pos hΩ_open hΩ_proper hx).ne'
      exact ((Metric.continuous_infDist_pt (frontier Ω)).continuousAt.rpow
        continuousAt_const (Or.inl hd_ne)).continuousWithinAt
  have hf₁_pow : ∀ x ∈ Ω, ‖f₁ x‖ ^ p₁ = |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) := by
    intro x hx
    have hd_pos : 0 < Metric.infDist x (frontier Ω) :=
      Metric.infDist_frontier_pos hΩ_open hΩ_proper hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hd_pos.le _))]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hd_pos.le]
    have h1 : β * p₁ = p := by dsimp [p₁]; field_simp
    have h2 : β * (β - p) / p * p₁ = β - p := by dsimp [p₁]; field_simp
    rw [h1, h2]
  have hf₂_pow : ∀ x ∈ Ω, ‖f₂ x‖ ^ p₂ = ‖fderiv ℝ u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β := by
    intro x hx
    have hd_pos : 0 < Metric.infDist x (frontier Ω) :=
      Metric.infDist_frontier_pos hΩ_open hΩ_proper hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hd_pos.le _))]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hd_pos.le]
    have h1 : q * p₂ = p := by dsimp [p₂]; field_simp
    have h2 : q * β / p * p₂ = β := by dsimp [p₂]; field_simp
    rw [h1, h2]
  have hf₁_memLp : MemLp f₁ (ENNReal.ofReal p₁) μ := by
    rw [← integrable_norm_rpow_iff (hf₁_cont.aestronglyMeasurable hΩ_open.measurableSet)
      (ENNReal.ofReal_pos.mpr hp₁_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₁_pos.le]
    have hint := integrableOn_weightedHardy_lhs hΩ_open hΩ_proper hp_pos β hu_diff hu_supp hu_sub
    exact hint.congr_fun (fun x hx ↦ (hf₁_pow x hx).symm) hΩ_open.measurableSet
  have hf₂_memLp : MemLp f₂ (ENNReal.ofReal p₂) μ := by
    rw [← integrable_norm_rpow_iff (hf₂_cont.aestronglyMeasurable hΩ_open.measurableSet)
      (ENNReal.ofReal_pos.mpr hp₂_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₂_pos.le]
    have hint := integrableOn_weightedHardy_rhs hΩ_open hΩ_proper hp_pos β hu_diff hu_supp hu_sub
    simp_rw [norm_gradient_eq_norm_fderiv] at hint
    exact hint.congr_fun (fun x hx ↦ (hf₂_pow x hx).symm) hΩ_open.measurableSet
  have hprod : ∀ x ∈ Ω, f₁ x * f₂ x = |u x| ^ β * ‖fderiv ℝ u x‖ ^ q := by
    intro x hx
    have hd_pos : 0 < Metric.infDist x (frontier Ω) :=
      Metric.infDist_frontier_pos hΩ_open hΩ_proper hx
    dsimp [f₁, f₂]
    calc |u x| ^ β * Metric.infDist x (frontier Ω) ^ (β * (β - p) / p) *
          (‖fderiv ℝ u x‖ ^ q * Metric.infDist x (frontier Ω) ^ (q * β / p))
        = |u x| ^ β * ‖fderiv ℝ u x‖ ^ q *
          (Metric.infDist x (frontier Ω) ^ (β * (β - p) / p) *
            Metric.infDist x (frontier Ω) ^ (q * β / p)) := by ring
      _ = |u x| ^ β * ‖fderiv ℝ u x‖ ^ q *
          Metric.infDist x (frontier Ω) ^ (β * (β - p) / p + q * β / p) := by
          rw [← Real.rpow_add hd_pos]
      _ = |u x| ^ β * ‖fderiv ℝ u x‖ ^ q := by
          have hexp : β * (β - p) / p + q * β / p = 0 := by
            dsimp [q]; field_simp; ring
          rw [hexp, Real.rpow_zero, mul_one]
  have hholder :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hp₁p₂ hf₁_nonneg hf₂_nonneg hf₁_memLp hf₂_memLp
  have hint_prod : ∫ x, f₁ x * f₂ x ∂μ = ∫ x in Ω, |u x| ^ β * ‖fderiv ℝ u x‖ ^ q :=
    setIntegral_congr_fun hΩ_open.measurableSet hprod
  have hint_f₁ : ∫ x, f₁ x ^ p₁ ∂μ =
      ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by
      have hnn : 0 ≤ f₁ x :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg Metric.infDist_nonneg _)
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hf₁_pow x hx
  have hint_f₂ : ∫ x, f₂ x ^ p₂ ∂μ =
      ∫ x in Ω, ‖fderiv ℝ u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by
      have hnn : 0 ≤ f₂ x :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg Metric.infDist_nonneg _)
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hf₂_pow x hx
  rw [hint_prod, hint_f₁, hint_f₂] at hholder
  set I : ℝ := ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p)
  set J : ℝ := ∫ x in Ω, ‖fderiv ℝ u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg Metric.infDist_nonneg _)
  have hIJ : I ≤ (Cq * α ^ q) * (I ^ (1 / p₁) * J ^ (1 / p₂)) :=
    h_inter.trans (mul_le_mul_of_nonneg_left hholder hK_pos.le)
  by_cases hI_pos : 0 < I
  · have hI_pow_pos : 0 < I ^ (1 / p₁) := Real.rpow_pos_of_pos hI_pos _
    have hdiv : I / I ^ (1 / p₁) ≤ (Cq * α ^ q) * J ^ (1 / p₂) := by
      rw [div_le_iff₀ hI_pow_pos]
      linarith
    have hI_div : I / I ^ (1 / p₁) = I ^ (1 / p₂) := by
      conv_lhs => lhs; rw [← Real.rpow_one I]
      rw [← Real.rpow_sub hI_pos]
      congr 1
      have hinv : 1 / p₁ + 1 / p₂ = 1 := by
        dsimp [p₁, p₂, q]
        field_simp
        ring
      linarith
    rw [hI_div] at hdiv
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_pos.le _) hdiv hp₂_pos.le
    rw [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp₂_pos.ne', Real.rpow_one,
      Real.mul_rpow hK_pos.le (Real.rpow_nonneg hJ_nonneg _),
      ← Real.rpow_mul hJ_nonneg, one_div_mul_cancel hp₂_pos.ne', Real.rpow_one] at hpow
    exact hpow
  · have hI_le : I ≤ 0 := not_lt.mp hI_pos
    exact hI_le.trans (mul_nonneg (Real.rpow_nonneg hK_pos.le _) hJ_nonneg)

/-- **Lehrbäck's Weight-Shifting Reduction** (J. Lehrbäck, *Proc. Amer. Math. Soc.* 142(5),
2014, 1705–1715): if $\Omega \subsetneq \mathbb{R}^n$ is open, $1 < p$, $0 < \beta$,
$1 < p - \beta$, and $\Omega$ admits the unweighted $(p - \beta, 0)$-Hardy inequality,
then $\Omega$ admits the weighted $(p, \beta)$-Hardy inequality. -/
theorem admitsWeightedHardy_of_unweighted
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) (hq : 1 < p - β)
    (hH : AdmitsWeightedHardy Ω (p - β) 0) :
    AdmitsWeightedHardy Ω p β := by
  obtain ⟨Cq, hCq_pos, hCq⟩ := (admitsWeightedHardy_iff_fderiv Ω (p - β) 0).mp hH
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < p - β := zero_lt_one.trans hq
  have hα_pos : 0 < p / (p - β) := div_pos hp_pos hq_pos
  have hC_pos : 0 < (Cq * (p / (p - β)) ^ (p - β)) ^ (p / (p - β)) :=
    Real.rpow_pos_of_pos (mul_pos hCq_pos (Real.rpow_pos_of_pos hα_pos _)) _
  rw [admitsWeightedHardy_iff_fderiv]
  refine ⟨(Cq * (p / (p - β)) ^ (p - β)) ^ (p / (p - β)), hC_pos, fun u hu_diff hu_supp hu_sub ↦ ?_⟩
  by_cases hK_ne : (tsupport u).Nonempty
  · have h_inter := weightedHardy_intermediate_bound hΩ_open hΩ_proper hp hβ hq hCq
      hu_diff hu_supp hu_sub hK_ne
    exact weightedHardy_holder_step hΩ_open hΩ_proper hp hβ hq hCq_pos
      hu_diff hu_supp hu_sub h_inter
  · have hu0 : ∀ x, u x = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (fun hx ↦ hK_ne ⟨x, hx⟩)
    have hlhs : ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) = 0 := by
      simp [hu0, Real.zero_rpow hp_pos.ne']
    rw [hlhs]
    exact mul_nonneg hC_pos.le (integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg Metric.infDist_nonneg _))

end PaperLib.MeasureTheory
