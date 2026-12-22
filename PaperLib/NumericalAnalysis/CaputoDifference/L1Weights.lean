module

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Lin–Xu L1 Caputo Quadrature Weights, Bernstein Representation, and Difference Operator

Develops the unnormalized Lin–Xu L1 Caputo quadrature weights, complete monotonicity and
Hausdorff–Bernstein–Widder Laplace probability representation, vector-valued discrete L1 Caputo
difference operator, and algebraic bridge lemmas connecting to
`PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme`:
1. L1 Caputo quadrature weights $b_k^{(\alpha)} = (k + 1)^{1 - \alpha} - k^{1 - \alpha}$, scaling
   factor $\alpha_0(\alpha, \Delta t) = \Gamma(2 - \alpha)(\Delta t)^\alpha$, and continuous profile
   $b_\alpha(x) = (x + 1)^{1 - \alpha} - x^{1 - \alpha}$.
2. Normalization, positivity, endpoint degeneration at $\alpha = 1$, telescoping partial sums,
   singular-power integral representation, strict monotonicity, decay rate
   $b_k^{(\alpha)} \le (1 - \alpha)k^{-\alpha}$, and bridge to `NumericalAnalysis.caputoL1Weight`.
3. Complete monotonicity of shifted negative powers and of $b_\alpha$ on $(0, \infty)$ with
   continuity on $[0, \infty)$, together with the Hausdorff–Bernstein–Widder Laplace probability
   measure representation of $b_k^{(\alpha)}$ and strictly positive open-half-line mass.
4. Discrete L1 Caputo difference operator $\delta_t^\alpha u^{k+1}$ on real vector spaces,
   linearity, commutation with linear and continuous linear maps, summation-by-parts convex history
   decomposition, and scalar bridge to `NumericalAnalysis.caputoL1Diff`.

## Main declarations

- `NumericalAnalysis.CaputoL1.caputoL1Weight`, `NumericalAnalysis.CaputoL1.caputoL1Scale`,
  `NumericalAnalysis.CaputoL1.caputoL1Profile`, `NumericalAnalysis.CaputoL1.caputoL1Diff`:
  unnormalized L1 Caputo weights, scaling factor, continuous profile, and vector-valued discrete
  difference operator.
- `NumericalAnalysis.CaputoL1.caputoL1Weight_div_gamma_eq_l1Scheme`,
  `NumericalAnalysis.CaputoL1.caputoL1Diff_eq_l1Scheme`: bridges to
  `PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme`.
- `NumericalAnalysis.CaputoL1.isContinuousCompletelyMonotoneOnIoi_caputoL1Profile`,
  `NumericalAnalysis.CaputoL1.caputoL1Weight_eq_integral_bernsteinMeasure`,
  `NumericalAnalysis.CaputoL1.bernsteinMeasure_caputoL1Profile_Ioi_pos`: complete monotonicity and
  Hausdorff–Bernstein–Widder Laplace representation.
- `NumericalAnalysis.CaputoL1.caputoL1Diff_eq_history`, `LinearMap.map_caputoL1Diff`,
  `ContinuousLinearMap.map_caputoL1Diff`: operator commutation and history decomposition.

## References

* Wenyuan Li, Anatoly Alikhanov, Yalchin Efendiev, Wing Tat Leung, *Partially Explicit Time
  Discretization for Nonlinear Time Fractional Diffusion Equations*, arXiv:2110.13248 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NumericalAnalysis.CaputoL1

/-! ### L1 Caputo Quadrature Weights, Scaling Factor, and Continuous Profile -/

section Weights

/-- The $k$-th unnormalized Lin–Xu L1 Caputo quadrature weight
$b_k^{(\alpha)} = (k + 1)^{1 - \alpha} - k^{1 - \alpha}$ for $\alpha \in \mathbb{R}$ and
$k \in \mathbb{N}$. -/
noncomputable def caputoL1Weight (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (1 - α) - (k : ℝ) ^ (1 - α)

/-- Definitional unfolding of `NumericalAnalysis.CaputoL1.caputoL1Weight`. -/
lemma caputoL1Weight_def (α : ℝ) (k : ℕ) :
    caputoL1Weight α k = ((k : ℝ) + 1) ^ (1 - α) - (k : ℝ) ^ (1 - α) := by
  rw [caputoL1Weight]

/-- Scaling factor $\alpha_0(\alpha, \Delta t) = \Gamma(2 - \alpha)(\Delta t)^\alpha$ of the
Lin–Xu L1 Caputo difference operator. -/
noncomputable def caputoL1Scale (α dt : ℝ) : ℝ :=
  Real.Gamma (2 - α) * dt ^ α

/-- Definitional unfolding of `NumericalAnalysis.CaputoL1.caputoL1Scale`. -/
lemma caputoL1Scale_def (α dt : ℝ) :
    caputoL1Scale α dt = Real.Gamma (2 - α) * dt ^ α := by
  rw [caputoL1Scale]

/-- Continuous profile $b_\alpha(x) = (x + 1)^{1 - \alpha} - x^{1 - \alpha}$ interpolating the
Lin–Xu L1 Caputo quadrature weights on $[0, \infty)$. -/
noncomputable def caputoL1Profile (α x : ℝ) : ℝ :=
  (x + 1) ^ (1 - α) - x ^ (1 - α)

/-- Definitional unfolding of `NumericalAnalysis.CaputoL1.caputoL1Profile`. -/
lemma caputoL1Profile_def (α x : ℝ) :
    caputoL1Profile α x = (x + 1) ^ (1 - α) - x ^ (1 - α) := by
  rw [caputoL1Profile]

/-- Evaluating `caputoL1Profile` at a natural number $k$ recovers `caputoL1Weight α k`. -/
@[simp, grind =] theorem caputoL1Profile_natCast (α : ℝ) (k : ℕ) :
    caputoL1Profile α (k : ℝ) = caputoL1Weight α k := by
  rw [caputoL1Profile_def, caputoL1Weight_def]

/-- Whenever $\alpha < 1$, the initial L1 Caputo weight satisfies $b_0^{(\alpha)} = 1$. -/
@[grind =] theorem caputoL1Weight_zero {α : ℝ} (hα : α < 1) :
    caputoL1Weight α 0 = 1 := by
  rw [caputoL1Weight_def]
  simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]

/-- Whenever $\alpha < 1$, the continuous profile satisfies $b_\alpha(0) = 1$. -/
@[grind =] theorem caputoL1Profile_zero {α : ℝ} (hα : α < 1) :
    caputoL1Profile α 0 = 1 := by
  rw [← Nat.cast_zero, caputoL1Profile_natCast, caputoL1Weight_zero hα]

/-- Endpoint degeneration at $\alpha = 1$: under $0^0 = 1$, $b_0^{(1)} = 0$. -/
@[simp, grind =] theorem caputoL1Weight_zero_at_one :
    caputoL1Weight 1 0 = 0 := by
  simp [caputoL1Weight_def]

/-- Whenever $\alpha < 1$, every L1 Caputo weight $b_k^{(\alpha)}$ is strictly positive. -/
theorem caputoL1Weight_pos {α : ℝ} (hα : α < 1) (k : ℕ) :
    0 < caputoL1Weight α k := by
  rw [caputoL1Weight_def, sub_pos]
  exact Real.rpow_lt_rpow (Nat.cast_nonneg k) (by linarith) (by linarith)

/-- Whenever $\alpha < 1$, every L1 Caputo weight $b_k^{(\alpha)}$ is nonnegative. -/
theorem caputoL1Weight_nonneg {α : ℝ} (hα : α < 1) (k : ℕ) :
    0 ≤ caputoL1Weight α k :=
  (caputoL1Weight_pos hα k).le

/-- Whenever $\alpha < 2$ and $\Delta t > 0$, the L1 Caputo scaling factor
$\alpha_0(\alpha, \Delta t)$ is strictly positive. -/
theorem caputoL1Scale_pos {α dt : ℝ} (hα : α < 2) (hdt : 0 < dt) :
    0 < caputoL1Scale α dt := by
  rw [caputoL1Scale_def]
  exact mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hdt α)

/-- Whenever $\alpha < 2$ and $\Delta t > 0$, `caputoL1Scale α dt` is nonzero. -/
theorem caputoL1Scale_ne_zero {α dt : ℝ} (hα : α < 2) (hdt : 0 < dt) :
    caputoL1Scale α dt ≠ 0 :=
  (caputoL1Scale_pos hα hdt).ne'

/-- Bridge to `NumericalAnalysis.caputoL1Weight`: dividing the unnormalized L1 weight by
$\Gamma(2 - \alpha)$ yields the normalized weight of `CaputoDifference.L1Scheme` for $\alpha < 1$.
-/
theorem caputoL1Weight_div_gamma_eq_l1Scheme {α : ℝ} (hα : α < 1) (k : ℕ) :
    caputoL1Weight α k / Real.Gamma (2 - α) = _root_.NumericalAnalysis.caputoL1Weight α k := by
  rw [_root_.NumericalAnalysis.caputoL1Weight_eq_sub hα k, caputoL1Weight_def, Nat.cast_add,
    Nat.cast_one]

/-- Telescoping partial sum $\sum_{k=0}^N b_k^{(\alpha)} = (N + 1)^{1 - \alpha}$ for
$\alpha < 1$. -/
theorem sum_caputoL1Weight_range {α : ℝ} (hα : α < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), caputoL1Weight α k = ((N : ℝ) + 1) ^ (1 - α) := by
  have hcongr : ∑ k ∈ Finset.range (N + 1), caputoL1Weight α k =
      ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) : ℝ) ^ (1 - α) - (k : ℝ) ^ (1 - α)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [caputoL1Weight_def, Nat.cast_add, Nat.cast_one]
  rw [hcongr, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - α)) (N + 1)]
  simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]

private lemma integrableOn_natCast_add_rpow_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ ((k : ℝ) + s) ^ (-α)) (Ioo 0 1) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (-α)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ((k : ℝ) + s) ^ (-α))
      (volume.restrict (Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun s hs ↦ Or.inl ?_
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hs.1]
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hks : 0 < (k : ℝ) + s := by linarith [hs.1]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hks _)]
  exact Real.rpow_le_rpow_of_nonpos hs.1 (by linarith) (neg_nonpos.mpr hα0.le)

/-- Singular-power integral representation
$b_k^{(\alpha)} = (1 - \alpha) \int_{(0, 1)} (k + s)^{-\alpha}\,\mathrm{d}s$ for
$\alpha \in (0, 1)$ and $k \in \mathbb{N}$. -/
theorem caputoL1Weight_eq_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    caputoL1Weight α k = (1 - α) * ∫ s in Ioo (0 : ℝ) 1, ((k : ℝ) + s) ^ (-α) := by
  have h1α : 1 - α ≠ 0 := by linarith
  have hint : IntervalIntegrable (fun s : ℝ ↦ ((k : ℝ) + s) ^ (-α)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_natCast_add_rpow_neg hα0 hα1 k)
  let F : ℝ → ℝ := fun s ↦ ((k : ℝ) + s) ^ (1 - α) / (1 - α)
  have hcont : ContinuousOn F (Icc 0 1) := by
    refine (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
      fun s _ ↦ Or.inr (by linarith)).div_const _
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (((k : ℝ) + s) ^ (-α)) s := by
    intro s hs
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hks : 0 < (k : ℝ) + s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun u : ℝ ↦ (k : ℝ) + u) 1 s :=
      (hasDerivAt_id s).const_add (k : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ ↦ ((k : ℝ) + u) ^ (1 - α))
        ((1 - α) * ((k : ℝ) + s) ^ (-α)) s := by
      simpa [show 1 - α - 1 = -α by ring] using hd1.rpow_const (p := 1 - α) (Or.inl hks.ne')
    simpa [F, mul_div_cancel_left₀ _ h1α] using hd2.div_const (1 - α)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  dsimp only [F]
  rw [add_zero, caputoL1Weight_def]
  field_simp [h1α]

private lemma hasDerivAt_caputoL1Profile {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (caputoL1Profile α) ((1 - α) * ((x + 1) ^ (-α) - x ^ (-α))) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hd1 : HasDerivAt (fun y : ℝ ↦ (y + 1) ^ (1 - α)) ((1 - α) * (x + 1) ^ (-α)) x := by
    simpa [show 1 - α - 1 = -α by ring] using
      ((hasDerivAt_id x).add_const (1 : ℝ)).rpow_const (p := 1 - α) (Or.inl hx1.ne')
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
    simpa [show 1 - α - 1 = -α by ring] using
      (hasDerivAt_id x).rpow_const (p := 1 - α) (Or.inl hx.ne')
  have hsub := hd1.sub hd2
  rw [← mul_sub] at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ caputoL1Profile_def α y)

private lemma continuousOn_caputoL1Profile {α : ℝ} (hα1 : α < 1) :
    ContinuousOn (caputoL1Profile α) (Ici 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ (x + 1) ^ (1 - α)) (Ici 0) :=
    ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
      fun _ _ ↦ Or.inr (by linarith)
  have h2 : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Ici 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)
  exact (h1.sub h2).congr fun x _ ↦ caputoL1Profile_def α x

/-- For $\alpha \in (0, 1)$, the continuous L1 profile $b_\alpha$ is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_caputoL1Profile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (caputoL1Profile α) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_caputoL1Profile hα1) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_caputoL1Profile hx).deriv]
  have hlt : (x + 1) ^ (-α) < x ^ (-α) :=
    Real.rpow_lt_rpow_of_neg hx (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hlt)

/-- For $\alpha \in (0, 1)$, the L1 Caputo weight sequence $k \mapsto b_k^{(\alpha)}$ is strictly
decreasing. -/
theorem caputoL1Weight_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAnti (caputoL1Weight α) := by
  intro j k hjk
  rw [← caputoL1Profile_natCast, ← caputoL1Profile_natCast]
  exact strictAntiOn_caputoL1Profile hα0 hα1 (Nat.cast_nonneg j) (Nat.cast_nonneg k)
    (Nat.cast_lt.mpr hjk)

/-- For $\alpha \in (0, 1)$, every L1 Caputo weight satisfies $b_k^{(\alpha)} \le 1$. -/
theorem caputoL1Weight_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    caputoL1Weight α k ≤ 1 :=
  ((caputoL1Weight_strictAnti hα0 hα1).antitone (Nat.zero_le k)).trans_eq (caputoL1Weight_zero hα1)

/-- For $\alpha \in (0, 1)$ and $k \ge 1$, the L1 Caputo weight satisfies $b_k^{(\alpha)} < 1$. -/
theorem caputoL1Weight_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k) :
    caputoL1Weight α k < 1 :=
  (caputoL1Weight_strictAnti hα0 hα1 hk).trans_eq (caputoL1Weight_zero hα1)

/-- Quantitative upper bound $b_k^{(\alpha)} \le (1 - \alpha) k^{-\alpha}$ for $\alpha \in (0, 1)$
and $k \ge 1$. -/
theorem caputoL1Weight_le_one_sub_mul_rpow_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    caputoL1Weight α k ≤ (1 - α) * (k : ℝ) ^ (-α) := by
  rw [caputoL1Weight_eq_integral hα0 hα1 k]
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (k : ℝ) ^ (-α)) (Ioo (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegrable_const
  have hmono : ∫ s in Ioo (0 : ℝ) 1, ((k : ℝ) + s) ^ (-α) ≤
      ∫ _ in Ioo (0 : ℝ) 1, (k : ℝ) ^ (-α) := by
    refine setIntegral_mono_on (integrableOn_natCast_add_rpow_neg hα0 hα1 k)
      hconst_int measurableSet_Ioo fun s hs ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos hk_pos (by linarith [hs.1]) (neg_nonpos.mpr hα0.le)
  have hconst : ∫ _ in Ioo (0 : ℝ) 1, (k : ℝ) ^ (-α) = (k : ℝ) ^ (-α) := by
    simp
  exact mul_le_mul_of_nonneg_left (hmono.trans_eq hconst) (by linarith)

/-- For $\alpha \in (0, 1)$, the L1 Caputo weights vanish at infinity:
$\lim_{k \to \infty} b_k^{(\alpha)} = 0$. -/
theorem tendsto_caputoL1Weight_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (caputoL1Weight α) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k : ℕ ↦ (1 - α) * (k : ℝ) ^ (-α)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).const_mul (1 - α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun k ↦ caputoL1Weight_nonneg hα1 k
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact caputoL1Weight_le_one_sub_mul_rpow_neg hα0 hα1 hk

/-- For $\alpha \in (0, 1)$, consecutive weight differences $b_j^{(\alpha)} - b_{j+1}^{(\alpha)}$
are strictly positive. -/
theorem caputoL1Weight_sub_succ_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) :
    0 < caputoL1Weight α j - caputoL1Weight α (j + 1) :=
  sub_pos.mpr (caputoL1Weight_strictAnti hα0 hα1 (Nat.lt_succ_self j))

/-- Whenever $\alpha < 1$, the history weights $(b_j^{(\alpha)} - b_{j+1}^{(\alpha)})_{0 \le j < k}$
together with $b_k^{(\alpha)}$ sum to $1$. -/
theorem sum_caputoL1Weight_sub_succ_add {α : ℝ} (hα : α < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, (caputoL1Weight α j - caputoL1Weight α (j + 1))) +
      caputoL1Weight α k = 1 := by
  rw [Finset.sum_range_sub' (caputoL1Weight α) k, sub_add_cancel, caputoL1Weight_zero hα]

end Weights

/-! ### Complete Monotonicity and Hausdorff–Bernstein–Widder Representation -/

section Bernstein

/-- For $\alpha \ge 0$ and $s > 0$, the shifted negative power $x \mapsto (x + s)^{-\alpha}$ is
$C^\infty$-completely monotone on $[0, \infty)$. -/
theorem isCompletelyMonotone_add_rpow_neg {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    TauCeti.IsCompletelyMonotone (fun x ↦ (x + s) ^ (-α)) :=
  (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hα).isCompletelyMonotone_comp_add_const hs

/-- For $\alpha \in (0, 1)$, the negated derivative profile
$x \mapsto (1 - \alpha)(x^{-\alpha} - (x + 1)^{-\alpha})$ is completely monotone on
$(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_neg_deriv_caputoL1Profile {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ (1 - α) * (x ^ (-α) - (x + 1) ^ (-α))) := by
  have hdiff : TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ x ^ (-α) - (x + 1) ^ (-α)) := by
    refine TauCeti.isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun a ha ↦ ?_
    have hshift : TauCeti.IsCompletelyMonotone
        (fun s ↦ (s + a) ^ (-α) - (s + a + 1) ^ (-α)) := by
      have hraw := (isCompletelyMonotone_add_rpow_neg hα0.le ha).sub_comp_add_const
        (zero_le_one : (0 : ℝ) ≤ 1)
      refine hraw.congr fun s _ ↦ ?_
      dsimp only
      rw [show s + a + 1 = s + 1 + a by ring]
    exact hshift.isCompletelyMonotoneOnIoi
  simpa [Pi.smul_def, smul_eq_mul] using hdiff.smul (by linarith : 0 ≤ 1 - α)

/-- For $\alpha \in (0, 1)$, `caputoL1Profile α` is continuous on $[0, \infty)$ and completely
monotone on $(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_caputoL1Profile {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (caputoL1Profile α) := by
  rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff]
  refine ⟨continuousOn_caputoL1Profile hα1, ?_⟩
  have hsmooth : ContDiffOn ℝ ∞ (caputoL1Profile α) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := mem_Ioi.mp hx
    have hx1 : (x + 1) ≠ 0 := by linarith
    have hc1 : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (y + 1) ^ (1 - α)) x := by
      simpa [Function.comp_def] using
        (Real.contDiffAt_rpow_const_of_ne hx1).comp x (contDiffAt_id.add contDiffAt_const)
    have hc2 : ContDiffAt ℝ ∞ (fun y : ℝ ↦ y ^ (1 - α)) x :=
      Real.contDiffAt_rpow_const_of_ne hx'.ne'
    have hfun : caputoL1Profile α = fun y ↦ (y + 1) ^ (1 - α) - y ^ (1 - α) :=
      funext (caputoL1Profile_def α)
    rw [hfun]
    exact (hc1.sub hc2).contDiffWithinAt
  refine ⟨hsmooth, fun n x hx ↦ ?_⟩
  rcases n with _ | m
  · simp only [pow_zero, iteratedDeriv_zero, one_mul, caputoL1Profile_def, sub_nonneg]
    exact Real.rpow_le_rpow hx.le (by linarith) (by linarith)
  · have hcm := isCompletelyMonotoneOnIoi_neg_deriv_caputoL1Profile hα0 hα1
    have heq : EqOn (fun y ↦ -deriv (caputoL1Profile α) y)
        (fun y ↦ (1 - α) * (y ^ (-α) - (y + 1) ^ (-α))) (Ioi 0) := by
      intro y hy
      dsimp only
      rw [(hasDerivAt_caputoL1Profile (mem_Ioi.mp hy)).deriv]
      ring
    have hcm' : TauCeti.IsCompletelyMonotoneOnIoi (fun y ↦ -deriv (caputoL1Profile α) y) :=
      hcm.congr heq
    have hsign := hcm'.neg_one_pow_mul_iteratedDeriv_nonneg m hx
    have hneg : iteratedDeriv m (fun y ↦ -deriv (caputoL1Profile α) y) x =
        -iteratedDeriv m (deriv (caputoL1Profile α)) x := by
      simp
    rw [iteratedDeriv_succ', pow_succ, mul_assoc, neg_one_mul]
    simpa [hneg, mul_neg] using hsign

/-- For $\alpha \in (0, 1)$, the canonical Bernstein measure of `caputoL1Profile α` represents
`caputoL1Profile α` via its Laplace transform on $[0, \infty)$. -/
theorem representsLaplace_caputoL1Profile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.RepresentsLaplace (TauCeti.bernsteinMeasure (caputoL1Profile α))
      (caputoL1Profile α) :=
  TauCeti.representsLaplace_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_caputoL1Profile hα0 hα1)

/-- For $\alpha \in (0, 1)$, the Bernstein representing measure of `caputoL1Profile α` is a Borel
probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_bernsteinMeasure_caputoL1Profile {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (TauCeti.bernsteinMeasure (caputoL1Profile α)) :=
  TauCeti.isProbabilityMeasure_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_caputoL1Profile hα0 hα1) (caputoL1Profile_zero hα1)

/-- Hausdorff–Bernstein–Widder Laplace integral representation of `caputoL1Profile α x` for
$\alpha \in (0, 1)$ and $x \ge 0$. -/
theorem caputoL1Profile_eq_integral_bernsteinMeasure {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    caputoL1Profile α x =
      ∫ τ : ℝ≥0, Real.exp (-(x * (τ : ℝ))) ∂TauCeti.bernsteinMeasure (caputoL1Profile α) := by
  rw [← TauCeti.laplaceTransform_bernsteinMeasure
      (isContinuousCompletelyMonotoneOnIoi_caputoL1Profile hα0 hα1) hx,
    TauCeti.laplaceTransform_apply]

/-- Hausdorff–Bernstein–Widder Laplace integral representation
$b_k^{(\alpha)} = \int_{[0, \infty)} \mathrm{e}^{-k\tau}\,\mathrm{d}\mu_\alpha(\tau)$ for
$\alpha \in (0, 1)$ and $k \in \mathbb{N}$. -/
theorem caputoL1Weight_eq_integral_bernsteinMeasure {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    caputoL1Weight α k =
      ∫ τ : ℝ≥0, Real.exp (-(k : ℝ) * (τ : ℝ)) ∂TauCeti.bernsteinMeasure (caputoL1Profile α) := by
  rw [← caputoL1Profile_natCast]
  simpa [neg_mul] using caputoL1Profile_eq_integral_bernsteinMeasure hα0 hα1 (Nat.cast_nonneg k)

/-- For $\alpha \in (0, 1)$, the Bernstein measure of `caputoL1Profile α` assigns strictly positive
mass to the open half-line $(0, \infty) \subseteq \mathbb{R}_{\ge 0}$. -/
theorem bernsteinMeasure_caputoL1Profile_Ioi_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < TauCeti.bernsteinMeasure (caputoL1Profile α) (Ioi (0 : ℝ≥0)) := by
  let μ := TauCeti.bernsteinMeasure (caputoL1Profile α)
  have hset : Ioi (0 : ℝ≥0) = ({0} : Set ℝ≥0)ᶜ := by
    ext τ
    simp [pos_iff_ne_zero]
  rw [pos_iff_ne_zero]
  intro hzero
  have hcompl : μ ({0} : Set ℝ≥0)ᶜ = 0 := by rwa [← hset]
  have hae : ∀ᵐ (τ : ℝ≥0) ∂μ, Real.exp (-((1 : ℕ) : ℝ) * (τ : ℝ)) =
      Real.exp (-((0 : ℕ) : ℝ) * (τ : ℝ)) := by
    rw [ae_iff]
    refine measure_mono_null (fun τ hτ ↦ ?_) hcompl
    intro hτ0
    rw [mem_singleton_iff] at hτ0
    subst hτ0
    exact hτ (by simp)
  have hb1 := caputoL1Weight_eq_integral_bernsteinMeasure hα0 hα1 1
  have hb0 := caputoL1Weight_eq_integral_bernsteinMeasure hα0 hα1 0
  have heq : caputoL1Weight α 1 = caputoL1Weight α 0 := by
    rw [hb1, hb0]
    exact integral_congr_ae hae
  exact (caputoL1Weight_strictAnti hα0 hα1 Nat.zero_lt_one).ne heq

end Bernstein

/-! ### Discrete L1 Caputo Difference Operator and History Decomposition -/

section DifferenceOperator

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Discrete Lin–Xu L1 Caputo difference operator
$\delta_t^\alpha u^{k+1} = \alpha_0(\alpha, \Delta t)^{-1}
\sum_{j=0}^k b_{k-j}^{(\alpha)}(u^{j+1} - u^j)$
acting on a vector-valued trajectory $u : \mathbb{N} \to E$. -/
noncomputable def caputoL1Diff (α dt : ℝ) (u : ℕ → E) (k : ℕ) : E :=
  (caputoL1Scale α dt)⁻¹ •
    ∑ j ∈ Finset.range (k + 1), caputoL1Weight α (k - j) • (u (j + 1) - u j)

/-- Definitional unfolding of `NumericalAnalysis.CaputoL1.caputoL1Diff`. -/
lemma caputoL1Diff_def (α dt : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1Diff α dt u k =
      (caputoL1Scale α dt)⁻¹ •
        ∑ j ∈ Finset.range (k + 1), caputoL1Weight α (k - j) • (u (j + 1) - u j) := by
  rw [caputoL1Diff]

@[simp, grind =] theorem caputoL1Diff_zero_fun (α dt : ℝ) (k : ℕ) :
    caputoL1Diff α dt (0 : ℕ → E) k = 0 := by
  simp [caputoL1Diff_def]

@[simp] theorem caputoL1Diff_const (α dt : ℝ) (c : E) (k : ℕ) :
    caputoL1Diff α dt (fun _ ↦ c) k = 0 := by
  simp [caputoL1Diff_def]

@[simp, grind =] theorem caputoL1Diff_neg (α dt : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1Diff α dt (-u) k = -caputoL1Diff α dt u k := by
  rw [caputoL1Diff_def, caputoL1Diff_def, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply, ← smul_neg]
  congr 1
  abel

@[simp, grind =] theorem caputoL1Diff_add (α dt : ℝ) (u v : ℕ → E) (k : ℕ) :
    caputoL1Diff α dt (u + v) k = caputoL1Diff α dt u k + caputoL1Diff α dt v k := by
  rw [caputoL1Diff_def, caputoL1Diff_def, caputoL1Diff_def, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  rw [add_sub_add_comm, smul_add]

@[simp, grind =] theorem caputoL1Diff_sub (α dt : ℝ) (u v : ℕ → E) (k : ℕ) :
    caputoL1Diff α dt (u - v) k = caputoL1Diff α dt u k - caputoL1Diff α dt v k := by
  rw [sub_eq_add_neg, caputoL1Diff_add, caputoL1Diff_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem caputoL1Diff_smul (α dt c : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1Diff α dt (c • u) k = c • caputoL1Diff α dt u k := by
  rw [caputoL1Diff_def, caputoL1Diff_def, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply]
  rw [← smul_sub, smul_comm]

/-- At the initial step $k = 0$ with $\alpha < 1$,
$\delta_t^\alpha u^1 = \alpha_0(\alpha, \Delta t)^{-1} (u^1 - u^0)$. -/
@[simp, grind =] theorem caputoL1Diff_step_zero {α : ℝ} (hα : α < 1) (dt : ℝ) (u : ℕ → E) :
    caputoL1Diff α dt u 0 = (caputoL1Scale α dt)⁻¹ • (u 1 - u 0) := by
  simp [caputoL1Diff_def, caputoL1Weight_zero hα]

/-- Scalar bridge to `NumericalAnalysis.caputoL1Diff` (`CaputoDifference.L1Scheme`): for
$\alpha < 1$ and $u : \mathbb{N} \to \mathbb{R}$, `CaputoL1.caputoL1Diff α dt u k` equals
`NumericalAnalysis.caputoL1Diff α dt u (k + 1)`. -/
theorem caputoL1Diff_eq_l1Scheme {α dt : ℝ} (hα : α < 1) (u : ℕ → ℝ) (k : ℕ) :
    caputoL1Diff α dt u k = _root_.NumericalAnalysis.caputoL1Diff α dt u (k + 1) := by
  rw [caputoL1Diff_def, caputoL1Scale_def,
    _root_.NumericalAnalysis.caputoL1Diff_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [smul_eq_mul, ← caputoL1Weight_div_gamma_eq_l1Scheme hα, div_mul_eq_mul_div,
    ← Finset.sum_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Summation-by-parts history decomposition of `caputoL1Diff`: for $\alpha < 1$,
$\delta_t^\alpha u^{k+1} = \alpha_0(\alpha, \Delta t)^{-1} \bigl(u^{k+1} -
\sum_{j=0}^{k-1} (b_j^{(\alpha)} - b_{j+1}^{(\alpha)}) u^{k-j} - b_k^{(\alpha)} u^0\bigr)$. -/
theorem caputoL1Diff_eq_history {α : ℝ} (hα : α < 1) (dt : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1Diff α dt u k =
      (caputoL1Scale α dt)⁻¹ •
        (u (k + 1) -
          (∑ j ∈ Finset.range k,
            (caputoL1Weight α j - caputoL1Weight α (j + 1)) • u (k - j)) -
          caputoL1Weight α k • u 0) := by
  rw [caputoL1Diff_def]
  congr 1
  have hrefl :
      ∑ j ∈ Finset.range (k + 1), caputoL1Weight α (k - j) • (u (j + 1) - u j) =
        ∑ m ∈ Finset.range (k + 1), caputoL1Weight α m • (u (k - m + 1) - u (k - m)) := by
    rw [← Finset.sum_range_reflect (fun j ↦ caputoL1Weight α (k - j) • (u (j + 1) - u j)) (k + 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.add_one_sub_one, Nat.sub_sub_self hmk]
  rw [hrefl]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib,
    Finset.sum_range_succ' (fun m ↦ caputoL1Weight α m • u (k - m + 1)) k,
    Finset.sum_range_succ (fun m ↦ caputoL1Weight α m • u (k - m)) k]
  simp only [Nat.sub_zero, Nat.sub_self, caputoL1Weight_zero hα, one_smul]
  have hshift :
      ∑ j ∈ Finset.range k, caputoL1Weight α (j + 1) • u (k - (j + 1) + 1) =
        ∑ j ∈ Finset.range k, caputoL1Weight α (j + 1) • u (k - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
    have hsub : k - (j + 1) + 1 = k - j := by omega
    rw [hsub]
  rw [hshift]
  have hcomb :
      ∑ j ∈ Finset.range k, (caputoL1Weight α j - caputoL1Weight α (j + 1)) • u (k - j) =
        (∑ j ∈ Finset.range k, caputoL1Weight α j • u (k - j)) -
          ∑ j ∈ Finset.range k, caputoL1Weight α (j + 1) • u (k - j) := by
    simp_rw [sub_smul]
    exact Finset.sum_sub_distrib _ _
  rw [hcomb]
  abel

end DifferenceOperator

end NumericalAnalysis.CaputoL1

namespace LinearMap

open NumericalAnalysis.CaputoL1 in
/-- Every $\mathbb{R}$-linear map commutes with `NumericalAnalysis.CaputoL1.caputoL1Diff`. -/
theorem map_caputoL1Diff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (α dt : ℝ) (u : ℕ → E) (k : ℕ) :
    L (caputoL1Diff α dt u k) = caputoL1Diff α dt (L ∘ u) k := by
  rw [caputoL1Diff_def, caputoL1Diff_def, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Function.comp_apply]

end LinearMap

namespace ContinuousLinearMap

open NumericalAnalysis.CaputoL1 in
/-- Every continuous $\mathbb{R}$-linear operator commutes with
`NumericalAnalysis.CaputoL1.caputoL1Diff`. -/
theorem map_caputoL1Diff {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (L : E →L[ℝ] F) (α dt : ℝ)
    (u : ℕ → E) (k : ℕ) :
    L (caputoL1Diff α dt u k) = caputoL1Diff α dt (L ∘ u) k :=
  L.toLinearMap.map_caputoL1Diff α dt u k

end ContinuousLinearMap
