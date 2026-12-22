module

public import PaperLib.Topology.MetricSpace.TameMetric.Spanning
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Averaged $\ell^p$ Product Metrics and Sparse-Coordinate Covering Bounds

This module defines the normalized $\ell^p$ product distance `PaperLib.Metric.lpAvgDist` and
pseudometric space structure `PaperLib.Metric.lpAvgPseudoMetricSpace` on `Fin d → X` for
$1 \le p \le \infty$ (`p : ℝ≥0∞`), proves the metric axioms, exponent monotonicity
$\rho_1 \le \rho_p \le \rho_q \le \rho_\infty$, permutation invariance, and $\ell^2$ comparison
estimates on bounded spaces, and establishes the combinatorial sparse-coordinate
$\ell^1$-to-$\ell^\infty$ open-spanning bound `PaperLib.Metric.openSpanNumber_lpAvg_top_le_sparse`
together with the binary-entropy binomial estimate `PaperLib.Nat.choose_le_exp_mul_binEntropy`.

## Main definitions

* `PaperLib.Metric.lpAvgDist`: normalized $\ell^p$ product distance on `Fin d → X` for
  $1 \le p \le \infty$.
* `PaperLib.Metric.lpAvgPseudoMetricSpace`, `PaperLib.Metric.lpAvgMetricSpace`: explicit
  non-instance `PseudoMetricSpace` and `MetricSpace` structures on `Fin d → X`.

## Main results

* `PaperLib.Metric.lpAvgDist_def`, `PaperLib.Metric.lpAvgDist_top`,
  `PaperLib.Metric.lpAvgDist_of_one_le_ne_top`, `PaperLib.Metric.lpAvgDist_one`,
  `PaperLib.Metric.lpAvgDist_zero_dim`: evaluation identities for `PaperLib.Metric.lpAvgDist`.
* `PaperLib.Metric.dist_le_lpAvgDist_top`, `PaperLib.Metric.lpAvgDist_top_lt_iff`,
  `PaperLib.Metric.lpAvgDist_nonneg`, `PaperLib.Metric.lpAvgDist_self`,
  `PaperLib.Metric.lpAvgDist_comm`, `PaperLib.Metric.lpAvgDist_triangle`,
  `PaperLib.Metric.lpAvgPseudoMetricSpace_dist`, `PaperLib.Metric.lpAvgDist_eq_zero_iff`:
  pseudometric and metric axioms.
* `PaperLib.Metric.lpAvgDist_le_of_le`, `PaperLib.Metric.lpAvgDist_one_le`,
  `PaperLib.Metric.lpAvgDist_le_top`, `PaperLib.Metric.lpAvgDist_le_of_dist_le`,
  `PaperLib.Metric.lpAvgDist_le_add_of_dist_le_add`, `PaperLib.Metric.lpAvgDist_le_add_const`,
  `PaperLib.Metric.lpAvgDist_comp_perm`, `PaperLib.Metric.lpAvgDist_le_two_of_le_two`,
  `PaperLib.Metric.lpAvgDist_le_rpow_two_of_bounded`: exponent monotonicity, pointwise metric
  monotonicity and sum/shift bounds, permutation invariance, and $\ell^2$ comparisons.
* `PaperLib.Nat.choose_le_exp_mul_binEntropy`,
  `PaperLib.Metric.sum_choose_mul_pow_le_of_binEntropy`: binary-entropy upper bounds for binomial
  coefficients and partial binomial sums.
* `PaperLib.Metric.openSpanNumber_lpAvg_top_le_sparse`: sparse-coordinate $\ell^1$-to-$\ell^\infty$
  open-spanning bound on `Fin m → X`.
* `PaperLib.Metric.lpAvgDist_real_eq_one_half`: explicit benchmark evaluation on `Fin 2 → ℝ`.

## References

* Elon Lindenstrauss, *Mean dimension, small entropy factors and an embedding theorem*,
  Publications Mathématiques de l'IHÉS, 1999, `doi:10.1007/bf02698858`.
* Elon Lindenstrauss and Benjamin Weiss, *Mean topological dimension*, Israel Journal of
  Mathematics, 2000, `doi:10.1007/bf02810577`.
* Michel Coornaert, *Topological Dimension and Dynamical Systems*, Springer, 2015,
  `doi:10.1007/978-3-319-19794-4`.
* Ryszard Engelking, *General Topology*, Heldermann Verlag, 1989, `ISBN:3-88538-006-4`.
* Xianqiang Li, Zhuowei Liu, *Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric
  Variational Formula*, arXiv:2607.21376 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal

namespace PaperLib.Metric

section LpAvgDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The normalized $\ell^p$ distance on `Fin d → X` for $1 \le p \le \infty$:
$\bigl(\frac{1}{d} \sum_{v} d(\varphi(v), \psi(v))^p\bigr)^{1/p}$ for $1 \le p < \infty$ (with $0$
when $d = 0$), $\max_v d(\varphi(v), \psi(v))$ for $p = \infty$, and $0$ for $p < 1$. -/
@[expose]
noncomputable def lpAvgDist {d : ℕ} (p : ℝ≥0∞) (φ ψ : Fin d → X) : ℝ :=
  if p = ⊤ then
    if hd : d = 0 then 0
    else (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
      fun v ↦ dist (φ v) (ψ v)
  else if 1 ≤ p then
    if d = 0 then 0
    else ((∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) / (d : ℝ)) ^ (1 / p.toReal)
  else 0

/-- Definitional unfolding of `PaperLib.Metric.lpAvgDist`. -/
theorem lpAvgDist_def {d : ℕ} (p : ℝ≥0∞) (φ ψ : Fin d → X) :
    lpAvgDist p φ ψ =
      if p = ⊤ then
        if hd : d = 0 then 0
        else (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
          fun v ↦ dist (φ v) (ψ v)
      else if 1 ≤ p then
        if d = 0 then 0
        else ((∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) / (d : ℝ)) ^ (1 / p.toReal)
      else 0 :=
  rfl

/-- Evaluation of `PaperLib.Metric.lpAvgDist` at $p = \infty$ for $0 < d$. -/
@[simp, grind =]
theorem lpAvgDist_top {d : ℕ} (hd : 0 < d) (φ ψ : Fin d → X) :
    lpAvgDist (⊤ : ℝ≥0∞) φ ψ =
      (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        fun v ↦ dist (φ v) (ψ v) := by
  simp [lpAvgDist_def, hd.ne']

/-- Evaluation of `PaperLib.Metric.lpAvgDist` for finite $1 \le p < \infty$ and $0 < d$. -/
theorem lpAvgDist_of_one_le_ne_top {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hptop : p ≠ ⊤) (φ ψ : Fin d → X) :
    lpAvgDist p φ ψ =
      ((∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) / (d : ℝ)) ^ (1 / p.toReal) := by
  simp [lpAvgDist_def, hptop, hp1, hd.ne']

/-- Evaluation of `PaperLib.Metric.lpAvgDist` at $p = 1$ for $0 < d$. -/
theorem lpAvgDist_one {d : ℕ} (hd : 0 < d) (φ ψ : Fin d → X) :
    lpAvgDist (1 : ℝ≥0∞) φ ψ = (∑ v : Fin d, dist (φ v) (ψ v)) / (d : ℝ) := by
  rw [lpAvgDist_of_one_le_ne_top hd le_rfl ENNReal.one_ne_top]
  simp

/-- In dimension $d = 0$, `PaperLib.Metric.lpAvgDist` vanishes. -/
@[simp, grind =]
theorem lpAvgDist_zero_dim (p : ℝ≥0∞) (φ ψ : Fin 0 → X) :
    lpAvgDist p φ ψ = 0 := by
  by_cases htop : p = ⊤
  · subst htop; simp [lpAvgDist_def]
  · simp [lpAvgDist_def, htop]

private lemma toReal_ge_one_of_one_le_ne_top {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) :
    1 ≤ p.toReal := by
  have hp1' : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp1
  simpa only [ENNReal.toReal_one] using hp1'

/-- For `p = ⊤`, `dist (φ v) (ψ v) ≤ lpAvgDist ⊤ φ ψ` for every coordinate `v`. -/
theorem dist_le_lpAvgDist_top {d : ℕ} (φ ψ : Fin d → X) (v : Fin d) :
    dist (φ v) (ψ v) ≤ lpAvgDist (⊤ : ℝ≥0∞) φ ψ := by
  rw [lpAvgDist_top (Fin.pos v)]
  exact Finset.le_sup' (fun w ↦ dist (φ w) (ψ w)) (Finset.mem_univ v)

/-- When `0 < d`, `lpAvgDist ⊤ φ ψ < ε` iff `dist (φ v) (ψ v) < ε` for all `v : Fin d`. -/
theorem lpAvgDist_top_lt_iff {d : ℕ} (hd : 0 < d) {φ ψ : Fin d → X} {ε : ℝ} :
    lpAvgDist (⊤ : ℝ≥0∞) φ ψ < ε ↔ ∀ v : Fin d, dist (φ v) (ψ v) < ε := by
  refine ⟨fun h v ↦ (dist_le_lpAvgDist_top φ ψ v).trans_lt h, fun h ↦ ?_⟩
  rw [lpAvgDist_top hd]
  obtain ⟨v₀, _, hv₀⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun v ↦ dist (φ v) (ψ v))
  rw [hv₀]
  exact h v₀

/-- Nonnegativity of `PaperLib.Metric.lpAvgDist`. -/
theorem lpAvgDist_nonneg {d : ℕ} (p : ℝ≥0∞) (φ ψ : Fin d → X) :
    0 ≤ lpAvgDist p φ ψ := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hd : d = 0
    · subst hd; simp
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      rw [lpAvgDist_top hd_pos]
      exact le_trans dist_nonneg
        (Finset.le_sup' (fun v : Fin d ↦ dist (φ v) (ψ v)) (Finset.mem_univ ⟨0, hd_pos⟩))
  · by_cases hp1 : 1 ≤ p
    · by_cases hd : d = 0
      · subst hd; simp
      · rw [lpAvgDist_of_one_le_ne_top (Nat.pos_of_ne_zero hd) hp1 htop]
        positivity
    · simp [lpAvgDist_def, htop, hp1]

/-- `PaperLib.Metric.lpAvgDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem lpAvgDist_self {d : ℕ} (p : ℝ≥0∞) (φ : Fin d → X) :
    lpAvgDist p φ φ = 0 := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hd : d = 0
    · subst hd; simp
    · rw [lpAvgDist_top (Nat.pos_of_ne_zero hd)]
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun v _ ↦ by simp
      · exact le_trans dist_nonneg
          (Finset.le_sup' (fun v : Fin d ↦ dist (φ v) (φ v))
            (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hd⟩))
  · by_cases hp1 : 1 ≤ p
    · by_cases hd : d = 0
      · subst hd; simp
      · have hp_pos : 0 < p.toReal :=
          lt_of_lt_of_le zero_lt_one (toReal_ge_one_of_one_le_ne_top hp1 htop)
        rw [lpAvgDist_of_one_le_ne_top (Nat.pos_of_ne_zero hd) hp1 htop]
        simp [hp_pos.ne']
    · simp [lpAvgDist_def, htop, hp1]

/-- Symmetry of `PaperLib.Metric.lpAvgDist`. -/
theorem lpAvgDist_comm {d : ℕ} (p : ℝ≥0∞) (φ ψ : Fin d → X) :
    lpAvgDist p φ ψ = lpAvgDist p ψ φ := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hd : d = 0
    · subst hd; simp
    · simp only [lpAvgDist_top (Nat.pos_of_ne_zero hd), dist_comm]
  · by_cases hp1 : 1 ≤ p
    · by_cases hd : d = 0
      · subst hd; simp
      · simp only [lpAvgDist_of_one_le_ne_top (Nat.pos_of_ne_zero hd) hp1 htop, dist_comm]
    · simp [lpAvgDist_def, htop, hp1]

private lemma rpow_mean_le_add {m : ℕ} (hm : 0 < m) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f g h : Fin m → ℝ} (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (hh : ∀ v, 0 ≤ h v)
    (hle : ∀ v, f v ≤ g v + h v) :
    ((∑ v : Fin m, f v ^ p.toReal) / (m : ℝ)) ^ (1 / p.toReal) ≤
      ((∑ v : Fin m, g v ^ p.toReal) / (m : ℝ)) ^ (1 / p.toReal) +
        ((∑ v : Fin m, h v ^ p.toReal) / (m : ℝ)) ^ (1 / p.toReal) := by
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpr : 1 ≤ p.toReal := toReal_ge_one_of_one_le_ne_top hp1 hptop
  have hpr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hmink := Real.Lp_add_le_of_nonneg Finset.univ (f := g) (g := h)
    hpr (fun v _ ↦ hg v) (fun v _ ↦ hh v)
  have hmono :
      (∑ v : Fin m, f v ^ p.toReal) ^ (1 / p.toReal) ≤
        (∑ v : Fin m, (g v + h v) ^ p.toReal) ^ (1 / p.toReal) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hf v) _) ?_
      (by positivity)
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact Real.rpow_le_rpow (hf v) (hle v) hpr_pos.le
  have hscaled := mul_le_mul_of_nonneg_right (hmono.trans hmink)
    (Real.rpow_nonneg (inv_nonneg.mpr hm_rpos.le) (1 / p.toReal))
  have hrew : ∀ (u : Fin m → ℝ), (∀ v, 0 ≤ u v) →
      ((∑ v : Fin m, u v ^ p.toReal) / (m : ℝ)) ^ (1 / p.toReal) =
        (∑ v : Fin m, u v ^ p.toReal) ^ (1 / p.toReal) * (m : ℝ)⁻¹ ^ (1 / p.toReal) := by
    intro u hu
    rw [div_eq_mul_inv, Real.mul_rpow
      (Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hu v) _)
      (inv_nonneg.mpr hm_rpos.le)]
  rw [hrew f hf, hrew g hg, hrew h hh]
  linarith

/-- Triangle inequality for `PaperLib.Metric.lpAvgDist` when `1 ≤ p`. -/
theorem lpAvgDist_triangle {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (φ ψ χ : Fin d → X) :
    lpAvgDist p φ χ ≤ lpAvgDist p φ ψ + lpAvgDist p ψ χ := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hd : d = 0
    · subst hd; simp
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      rw [lpAvgDist_top hd_pos, lpAvgDist_top hd_pos, lpAvgDist_top hd_pos]
      refine Finset.sup'_le _ _ fun v _ ↦ ?_
      exact (dist_triangle (φ v) (ψ v) (χ v)).trans (add_le_add
        (Finset.le_sup' (fun w : Fin d ↦ dist (φ w) (ψ w)) (Finset.mem_univ v))
        (Finset.le_sup' (fun w : Fin d ↦ dist (ψ w) (χ w)) (Finset.mem_univ v)))
  · by_cases hd : d = 0
    · subst hd; simp
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      rw [lpAvgDist_of_one_le_ne_top hd_pos hp1 htop,
        lpAvgDist_of_one_le_ne_top hd_pos hp1 htop,
        lpAvgDist_of_one_le_ne_top hd_pos hp1 htop]
      exact rpow_mean_le_add hd_pos hp1 htop
        (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg)
        (fun v ↦ dist_triangle (φ v) (ψ v) (χ v))

/-- Explicit `PseudoMetricSpace` structure on `Fin d → X` induced by
`PaperLib.Metric.lpAvgDist p`. Marked as a non-instance definition so it does not compete with
`Pi.pseudoMetricSpace`. -/
@[expose, instance_reducible]
noncomputable def lpAvgPseudoMetricSpace (d : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    PseudoMetricSpace (Fin d → X) where
  dist := lpAvgDist p
  dist_self := lpAvgDist_self p
  dist_comm := lpAvgDist_comm p
  dist_triangle φ ψ χ := lpAvgDist_triangle hp φ ψ χ

/-- The distance function of `PaperLib.Metric.lpAvgPseudoMetricSpace` is
`PaperLib.Metric.lpAvgDist`. -/
lemma lpAvgPseudoMetricSpace_dist (d : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) (φ ψ : Fin d → X) :
    @dist (Fin d → X) (lpAvgPseudoMetricSpace d p hp).toDist φ ψ = lpAvgDist p φ ψ :=
  rfl

/-- Point-separation of `PaperLib.Metric.lpAvgDist` on a metric space `X` when `1 ≤ p` and
`0 < d`. -/
theorem lpAvgDist_eq_zero_iff {Y : Type*} [MetricSpace Y] {d : ℕ} (hd : 0 < d)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {φ ψ : Fin d → Y} :
    lpAvgDist p φ ψ = 0 ↔ φ = ψ := by
  refine ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ h ▸ lpAvgDist_self p φ⟩
  by_cases htop : p = ⊤
  · subst htop
    have h0 := dist_le_lpAvgDist_top φ ψ v
    rw [h] at h0
    exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
  · have hpr_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (toReal_ge_one_of_one_le_ne_top hp htop)
    rw [lpAvgDist_of_one_le_ne_top hd hp htop] at h
    have hdiv0 : (∑ w : Fin d, dist (φ w) (ψ w) ^ p.toReal) / (d : ℝ) = 0 := by
      by_contra hne
      have hpos : 0 < (∑ w : Fin d, dist (φ w) (ψ w) ^ p.toReal) / (d : ℝ) :=
        lt_of_le_of_ne (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
          (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos (1 / p.toReal)).ne' h
    have hsum0 : ∑ w : Fin d, dist (φ w) (ψ w) ^ p.toReal = 0 :=
      (div_eq_zero_iff.mp hdiv0).resolve_right (Nat.cast_ne_zero.mpr hd.ne')
    have hterm0 : dist (φ v) (ψ v) ^ p.toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum0 v (Finset.mem_univ v)
    have hd0 : dist (φ v) (ψ v) = 0 := by
      by_contra hne
      have hpos : 0 < dist (φ v) (ψ v) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p.toReal).ne' hterm0
    exact dist_eq_zero.mp hd0

/-- Explicit `MetricSpace` structure on `Fin d → Y` induced by `PaperLib.Metric.lpAvgDist p` when
`0 < d` and `1 ≤ p`. Marked as a non-instance definition. -/
@[expose, instance_reducible]
noncomputable def lpAvgMetricSpace {Y : Type*} [MetricSpace Y] (d : ℕ) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : 1 ≤ p) : MetricSpace (Fin d → Y) :=
  { lpAvgPseudoMetricSpace d p hp with
    eq_of_dist_eq_zero := fun {_ _} h ↦ (lpAvgDist_eq_zero_iff hd hp).mp h }

/-- Monotonicity of `PaperLib.Metric.lpAvgDist` in the exponent: for `1 ≤ p ≤ q ≤ ∞`,
`lpAvgDist p φ ψ ≤ lpAvgDist q φ ψ`. -/
theorem lpAvgDist_le_of_le {d : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (φ ψ : Fin d → X) :
    lpAvgDist p φ ψ ≤ lpAvgDist q φ ψ := by
  by_cases hd : d = 0
  · subst hd; simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  by_cases hqtop : q = ⊤
  · subst hqtop
    by_cases hptop : p = ⊤
    · subst hptop; exact le_rfl
    have hpr_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (toReal_ge_one_of_one_le_ne_top hp hptop)
    rw [lpAvgDist_of_one_le_ne_top hd_pos hp hptop]
    set M := lpAvgDist (⊤ : ℝ≥0∞) φ ψ
    have hM_nonneg : 0 ≤ M := lpAvgDist_nonneg ⊤ φ ψ
    have hsum_le : (∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) ≤ (d : ℝ) * M ^ p.toReal := by
      calc
        ∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal
          ≤ ∑ _v : Fin d, M ^ p.toReal := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            exact Real.rpow_le_rpow dist_nonneg (dist_le_lpAvgDist_top φ ψ v) hpr_pos.le
        _ = (d : ℝ) * M ^ p.toReal := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have havg_le : (∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) / (d : ℝ) ≤ M ^ p.toReal :=
      (div_le_iff₀ hd_rpos).mpr (by linarith)
    calc
      ((∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) / (d : ℝ)) ^ (1 / p.toReal)
        ≤ (M ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_rpos.le)
            havg_le (by positivity)
      _ = M := by rw [← Real.rpow_mul hM_nonneg, mul_one_div_cancel hpr_pos.ne', Real.rpow_one]
  · have hptop : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hqtop)).ne
    have hpr_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (toReal_ge_one_of_one_le_ne_top hp hptop)
    have hq1 : 1 ≤ q := hp.trans hpq
    have hqr_pos : 0 < q.toReal :=
      lt_of_lt_of_le zero_lt_one (toReal_ge_one_of_one_le_ne_top hq1 hqtop)
    have hpqr : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop hpq
    have hr_ge : 1 ≤ q.toReal / p.toReal := (one_le_div hpr_pos).mpr hpqr
    rw [lpAvgDist_of_one_le_ne_top hd_pos hp hptop,
      lpAvgDist_of_one_le_ne_top hd_pos hq1 hqtop]
    have hjensen := Real.arith_mean_le_rpow_mean (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ) / (d : ℝ))
      (fun v ↦ dist (φ v) (ψ v) ^ p.toReal)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hd_rpos.ne'])
      (fun _ _ ↦ by positivity)
      hr_ge
    have hpow_simp : ∀ v : Fin d, (dist (φ v) (ψ v) ^ p.toReal) ^ (q.toReal / p.toReal) =
        dist (φ v) (ψ v) ^ q.toReal := fun v ↦ by
      rw [← Real.rpow_mul dist_nonneg, mul_div_cancel₀ _ hpr_pos.ne']
    simp_rw [hpow_simp] at hjensen
    have h1 : (∑ v : Fin d, (1 / (d : ℝ)) * dist (φ v) (ψ v) ^ p.toReal) =
        (∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) / (d : ℝ) := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    have h2 : (∑ v : Fin d, (1 / (d : ℝ)) * dist (φ v) (ψ v) ^ q.toReal) =
        (∑ v : Fin d, dist (φ v) (ψ v) ^ q.toReal) / (d : ℝ) := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    rw [h1, h2] at hjensen
    have hfinal := Real.rpow_le_rpow
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_rpos.le)
      hjensen (by positivity : 0 ≤ 1 / p.toReal)
    have hexp : (1 / (q.toReal / p.toReal)) * (1 / p.toReal) = 1 / q.toReal := by field_simp
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_rpos.le),
      hexp] at hfinal
    exact hfinal

/-- For $1 \le p \le \infty$, $\rho_1 \le \rho_p$. -/
theorem lpAvgDist_one_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (φ ψ : Fin d → X) :
    lpAvgDist (1 : ℝ≥0∞) φ ψ ≤ lpAvgDist p φ ψ :=
  lpAvgDist_le_of_le le_rfl hp φ ψ

/-- For $1 \le p \le \infty$, $\rho_p \le \rho_\infty$. -/
theorem lpAvgDist_le_top {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (φ ψ : Fin d → X) :
    lpAvgDist p φ ψ ≤ lpAvgDist (⊤ : ℝ≥0∞) φ ψ :=
  lpAvgDist_le_of_le hp le_top φ ψ

/-- Pointwise domination of base pseudometrics `d₀ ≤ d₁` implies pointwise domination of
`PaperLib.Metric.lpAvgDist p` for every `p : ℝ≥0∞`. -/
theorem lpAvgDist_le_of_dist_le {Y : Type*} (d₀ d₁ : PseudoMetricSpace Y)
    (hd : ∀ x y : Y, @dist Y d₀.toDist x y ≤ @dist Y d₁.toDist x y)
    {m : ℕ} (p : ℝ≥0∞) (φ ψ : Fin m → Y) :
    @lpAvgDist Y d₀ m p φ ψ ≤ @lpAvgDist Y d₁ m p φ ψ := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hm : m = 0
    · subst hm; rw [@lpAvgDist_zero_dim Y d₀, @lpAvgDist_zero_dim Y d₁]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [@lpAvgDist_top Y d₀ m hm_pos, @lpAvgDist_top Y d₁ m hm_pos]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    exact (hd (φ v) (ψ v)).trans
      (Finset.le_sup' (fun w : Fin m ↦ @dist Y d₁.toDist (φ w) (ψ w)) (Finset.mem_univ v))
  · by_cases hp1 : 1 ≤ p
    · by_cases hm : m = 0
      · subst hm; rw [@lpAvgDist_zero_dim Y d₀, @lpAvgDist_zero_dim Y d₁]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hpr_pos : 0 < p.toReal :=
        lt_of_lt_of_le zero_lt_one (toReal_ge_one_of_one_le_ne_top hp1 htop)
      rw [@lpAvgDist_of_one_le_ne_top Y d₀ m hm_pos p hp1 htop,
        @lpAvgDist_of_one_le_ne_top Y d₁ m hm_pos p hp1 htop]
      refine Real.rpow_le_rpow
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (@dist_nonneg Y d₀ _ _) _) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦
          Real.rpow_le_rpow (@dist_nonneg Y d₀ _ _) (hd (φ v) (ψ v)) hpr_pos.le)
          (Nat.cast_nonneg _))
        (by positivity)
    · simp [lpAvgDist_def, htop, hp1]

/-- Pointwise sum domination of pseudometrics `d₀ ≤ d₁ + d₂` implies
`@lpAvgDist Y d₀ m p φ ψ ≤ @lpAvgDist Y d₁ m p φ ψ + @lpAvgDist Y d₂ m p φ ψ` for `1 ≤ p`. -/
theorem lpAvgDist_le_add_of_dist_le_add {Y : Type*} (d₀ d₁ d₂ : PseudoMetricSpace Y)
    (hd : ∀ x y : Y, @dist Y d₀.toDist x y ≤ @dist Y d₁.toDist x y + @dist Y d₂.toDist x y)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (φ ψ : Fin m → Y) :
    @lpAvgDist Y d₀ m p φ ψ ≤ @lpAvgDist Y d₁ m p φ ψ + @lpAvgDist Y d₂ m p φ ψ := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hm : m = 0
    · subst hm
      rw [@lpAvgDist_zero_dim Y d₀, @lpAvgDist_zero_dim Y d₁, @lpAvgDist_zero_dim Y d₂]
      norm_num
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [@lpAvgDist_top Y d₀ m hm_pos, @lpAvgDist_top Y d₁ m hm_pos, @lpAvgDist_top Y d₂ m hm_pos]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    exact (hd (φ v) (ψ v)).trans (add_le_add
      (Finset.le_sup' (fun w : Fin m ↦ @dist Y d₁.toDist (φ w) (ψ w)) (Finset.mem_univ v))
      (Finset.le_sup' (fun w : Fin m ↦ @dist Y d₂.toDist (φ w) (ψ w)) (Finset.mem_univ v)))
  · by_cases hm : m = 0
    · subst hm
      rw [@lpAvgDist_zero_dim Y d₀, @lpAvgDist_zero_dim Y d₁, @lpAvgDist_zero_dim Y d₂]
      norm_num
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [@lpAvgDist_of_one_le_ne_top Y d₀ m hm_pos p hp htop,
      @lpAvgDist_of_one_le_ne_top Y d₁ m hm_pos p hp htop,
      @lpAvgDist_of_one_le_ne_top Y d₂ m hm_pos p hp htop]
    exact rpow_mean_le_add hm_pos hp htop
      (fun _ ↦ @dist_nonneg Y d₀ _ _) (fun _ ↦ @dist_nonneg Y d₁ _ _)
      (fun _ ↦ @dist_nonneg Y d₂ _ _) (fun v ↦ hd (φ v) (ψ v))

/-- Pointwise additive shift domination `d₀ ≤ d₁ + c` with `0 ≤ c` implies
`@lpAvgDist Y d₀ m p φ ψ ≤ @lpAvgDist Y d₁ m p φ ψ + c` for `1 ≤ p`. -/
theorem lpAvgDist_le_add_const {Y : Type*} (d₀ d₁ : PseudoMetricSpace Y) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ x y : Y, @dist Y d₀.toDist x y ≤ @dist Y d₁.toDist x y + c)
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (φ ψ : Fin m → Y) :
    @lpAvgDist Y d₀ m p φ ψ ≤ @lpAvgDist Y d₁ m p φ ψ + c := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hm : m = 0
    · subst hm
      rw [@lpAvgDist_zero_dim Y d₀, @lpAvgDist_zero_dim Y d₁]
      linarith
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [@lpAvgDist_top Y d₀ m hm_pos, @lpAvgDist_top Y d₁ m hm_pos]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    exact (hd (φ v) (ψ v)).trans (add_le_add
      (Finset.le_sup' (fun w : Fin m ↦ @dist Y d₁.toDist (φ w) (ψ w)) (Finset.mem_univ v))
      le_rfl)
  · by_cases hm : m = 0
    · subst hm
      rw [@lpAvgDist_zero_dim Y d₀, @lpAvgDist_zero_dim Y d₁]
      linarith
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hpr_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (toReal_ge_one_of_one_le_ne_top hp htop)
    rw [@lpAvgDist_of_one_le_ne_top Y d₀ m hm_pos p hp htop,
      @lpAvgDist_of_one_le_ne_top Y d₁ m hm_pos p hp htop]
    have hle := rpow_mean_le_add hm_pos hp htop
      (fun _ ↦ @dist_nonneg Y d₀ _ _) (fun _ ↦ @dist_nonneg Y d₁ _ _) (fun _ ↦ hc)
      (fun v ↦ hd (φ v) (ψ v))
    have hconst : ((∑ _v : Fin m, c ^ p.toReal) / (m : ℝ)) ^ (1 / p.toReal) = c := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hm_rpos.ne', ← Real.rpow_mul hc,
        mul_one_div_cancel hpr_pos.ne', Real.rpow_one]
    exact hle.trans_eq (by rw [hconst])

/-- Permutation invariance of `PaperLib.Metric.lpAvgDist`. -/
theorem lpAvgDist_comp_perm {d : ℕ} (p : ℝ≥0∞) (φ ψ : Fin d → X) (σ : Equiv.Perm (Fin d)) :
    lpAvgDist p (φ ∘ σ) (ψ ∘ σ) = lpAvgDist p φ ψ := by
  by_cases htop : p = ⊤
  · subst htop
    by_cases hd : d = 0
    · subst hd; rw [lpAvgDist_zero_dim, lpAvgDist_zero_dim]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    rw [lpAvgDist_top hd_pos, lpAvgDist_top hd_pos]
    refine le_antisymm
      (Finset.sup'_le _ _ fun v _ ↦
        Finset.le_sup' (fun w : Fin d ↦ dist (φ w) (ψ w)) (Finset.mem_univ (σ v)))
      (Finset.sup'_le _ _ fun v _ ↦ ?_)
    have hle := Finset.le_sup' (fun w : Fin d ↦ dist (φ (σ w)) (ψ (σ w)))
      (Finset.mem_univ (σ.symm v))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hle
  · by_cases hp1 : 1 ≤ p
    · by_cases hd : d = 0
      · subst hd; simp
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      rw [lpAvgDist_of_one_le_ne_top hd_pos hp1 htop,
        lpAvgDist_of_one_le_ne_top hd_pos hp1 htop]
      congr 2
      exact Finset.sum_equiv σ (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    · simp [lpAvgDist_def, htop, hp1]

/-- For $1 \le p \le 2$, `lpAvgDist p φ ψ ≤ lpAvgDist 2 φ ψ`. -/
theorem lpAvgDist_le_two_of_le_two {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (φ ψ : Fin d → X) :
    lpAvgDist p φ ψ ≤ lpAvgDist (2 : ℝ≥0∞) φ ψ :=
  lpAvgDist_le_of_le hp1 hp2 φ ψ

/-- On a space with pairwise distances bounded by `M ≥ 0`, for finite `2 ≤ p < ∞` we have
`lpAvgDist p φ ψ ≤ M ^ (1 - 2 / p.toReal) * lpAvgDist 2 φ ψ ^ (2 / p.toReal)`. -/
theorem lpAvgDist_le_rpow_two_of_bounded {d : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ⊤)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y : X, dist x y ≤ M) (φ ψ : Fin d → X) :
    lpAvgDist p φ ψ ≤ M ^ (1 - 2 / p.toReal) * lpAvgDist (2 : ℝ≥0∞) φ ψ ^ (2 / p.toReal) := by
  by_cases hd : d = 0
  · subst hd
    rw [lpAvgDist_zero_dim, lpAvgDist_zero_dim]
    positivity
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2
  have hp_ge2 : 2 ≤ p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono hptop hp2
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [lpAvgDist_of_one_le_ne_top hd_pos hp1 hptop,
    lpAvgDist_of_one_le_ne_top hd_pos (by norm_num) h2_ne_top]
  simp only [ENNReal.toReal_ofNat]
  have hsum_le :
      ∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal ≤
        M ^ (p.toReal - 2) * ∑ v : Fin d, dist (φ v) (ψ v) ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hsplit : dist (φ v) (ψ v) ^ p.toReal =
        dist (φ v) (ψ v) ^ (p.toReal - 2) * dist (φ v) (ψ v) ^ (2 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.mpr hp_ge2) (by norm_num),
        sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg (hM (φ v) (ψ v)) (sub_nonneg.mpr hp_ge2)) (by positivity)
  have hdiv_le :
      (∑ v : Fin d, dist (φ v) (ψ v) ^ p.toReal) / (d : ℝ) ≤
        M ^ (p.toReal - 2) * ((∑ v : Fin d, dist (φ v) (ψ v) ^ (2 : ℝ)) / (d : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hd_rpos.le
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_rpos.le) hdiv_le
    (by positivity : 0 ≤ 1 / p.toReal)
  have havg2_nn : 0 ≤ (∑ v : Fin d, dist (φ v) (ψ v) ^ (2 : ℝ)) / (d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_rpos.le
  rw [Real.mul_rpow (by positivity) havg2_nn, ← Real.rpow_mul hM0] at hpow
  have hexp1 : (p.toReal - 2) * (1 / p.toReal) = 1 - 2 / p.toReal := by field_simp
  have hexp2 : (1 / (2 : ℝ)) * (2 / p.toReal) = 1 / p.toReal := by field_simp
  rw [hexp1] at hpow
  refine hpow.trans_eq ?_
  rw [← Real.rpow_mul havg2_nn, hexp2]

end LpAvgDist

end PaperLib.Metric

namespace PaperLib.Nat

section BinaryEntropyBinomial

/-- Exponential binary-entropy bound for binomial coefficients: for every `0 < m` and `j ≤ m`,
`(m.choose j : ℝ) ≤ Real.exp ((m : ℝ) * Real.binEntropy ((j : ℝ) / (m : ℝ)))`. -/
theorem choose_le_exp_mul_binEntropy {m j : ℕ} (hm : 0 < m) (hjm : j ≤ m) :
    (m.choose j : ℝ) ≤ Real.exp ((m : ℝ) * Real.binEntropy ((j : ℝ) / (m : ℝ))) := by
  rcases _root_.Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  rcases eq_or_lt_of_le hjm with hjm_eq | hjm_lt
  · subst hjm_eq
    have hj0 : (j : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr hj_pos.ne'
    simp [div_self hj0]
  have hm_pos : (0 : ℝ) < m := _root_.Nat.cast_pos.mpr hm
  have hj_rpos : (0 : ℝ) < (j : ℝ) := _root_.Nat.cast_pos.mpr hj_pos
  let t : ℝ := (j : ℝ) / (m : ℝ)
  have ht0 : 0 < t := _root_.div_pos hj_rpos hm_pos
  have ht1 : t < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hjm_lt)
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hbin : (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j) ≤ (t + (1 - t)) ^ m := by
    have hsum := add_pow t (1 - t) m
    have hnonneg : ∀ k ∈ Finset.range (m + 1),
        0 ≤ t ^ k * (1 - t) ^ (m - k) * (m.choose k : ℝ) := fun k _ ↦ by positivity
    have hsingle := Finset.single_le_sum hnonneg
      (Finset.mem_range.mpr (_root_.Nat.lt_succ_of_le hjm))
    linarith
  have hpow_sum : (t + (1 - t)) ^ m = 1 := by simp
  have hj_coe : (m : ℝ) * t = j := by dsimp [t]; field_simp
  have hmj_coe : (m : ℝ) * (1 - t) = ((m - j : ℕ) : ℝ) := by
    dsimp [t]
    rw [_root_.Nat.cast_sub hjm]
    field_simp
  have hexp_eq : Real.exp (-(m : ℝ) * Real.binEntropy t) = t ^ j * (1 - t) ^ (m - j) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, neg_mul]
    have harg : -((m : ℝ) * (-(t * Real.log t) + -((1 - t) * Real.log (1 - t)))) =
        (j : ℝ) * Real.log t + ((m - j : ℕ) : ℝ) * Real.log (1 - t) := by
      calc
        -((m : ℝ) * (-(t * Real.log t) + -((1 - t) * Real.log (1 - t))))
          = ((m : ℝ) * t) * Real.log t + ((m : ℝ) * (1 - t)) * Real.log (1 - t) := by ring
        _ = (j : ℝ) * Real.log t + ((m - j : ℕ) : ℝ) * Real.log (1 - t) := by
            rw [hj_coe, hmj_coe]
    rw [harg, Real.exp_add, ← Real.rpow_natCast t j, ← Real.rpow_natCast (1 - t) (m - j),
      Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos h1mt, mul_comm (j : ℝ),
      mul_comm ((m - j : ℕ) : ℝ)]
  have hmul : (m.choose j : ℝ) * Real.exp (-(m : ℝ) * Real.binEntropy t) ≤ 1 := by
    calc
      (m.choose j : ℝ) * Real.exp (-(m : ℝ) * Real.binEntropy t)
        = (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j) := by rw [hexp_eq]; ring
      _ ≤ (t + (1 - t)) ^ m := hbin
      _ = 1 := hpow_sum
  have hpos_exp : 0 < Real.exp ((m : ℝ) * Real.binEntropy t) := Real.exp_pos _
  have hinv := mul_le_mul_of_nonneg_right hmul hpos_exp.le
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hinv
  exact hinv

end BinaryEntropyBinomial

end PaperLib.Nat

namespace PaperLib.Metric

section BinaryEntropyPartialSum

/-- Partial binomial sum upper bound via binary entropy: for `0 < m`, `0 ≤ θ ≤ 1 / 2`, and `1 ≤ s`,
`∑ j ∈ Finset.range (⌊θ * m⌋₊ + 1), (m.choose j : ℝ) * s ^ j ≤
  (m + 1) * Real.exp (m * Real.binEntropy θ) * s ^ (θ * m)`. -/
theorem sum_choose_mul_pow_le_of_binEntropy {m : ℕ} (hm : 0 < m) {θ s : ℝ}
    (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) (hs : 1 ≤ s) :
    (∑ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1), (m.choose j : ℝ) * s ^ j) ≤
      ((m : ℝ) + 1) * Real.exp ((m : ℝ) * Real.binEntropy θ) * s ^ (θ * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := _root_.Nat.cast_pos.mpr hm
  have hfl_le : (_root_.Nat.floor (θ * (m : ℝ)) : ℝ) ≤ θ * (m : ℝ) :=
    _root_.Nat.floor_le (by positivity)
  have hfl_nat_le : _root_.Nat.floor (θ * (m : ℝ)) ≤ m := by
    have hle_m : θ * (m : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast (hfl_le.trans hle_m)
  have hterm : ∀ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1),
      (m.choose j : ℝ) * s ^ j ≤ Real.exp ((m : ℝ) * Real.binEntropy θ) * s ^ (θ * (m : ℝ)) := by
    intro j hj
    have hj_le_fl : j ≤ _root_.Nat.floor (θ * (m : ℝ)) :=
      _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_le_m : j ≤ m := hj_le_fl.trans hfl_nat_le
    have hj_real_le : (j : ℝ) ≤ θ * (m : ℝ) := (_root_.Nat.cast_le.mpr hj_le_fl).trans hfl_le
    have hjm_div : (j : ℝ) / (m : ℝ) ≤ θ := (div_le_iff₀ hm_pos).mpr hj_real_le
    have hbin_le : Real.binEntropy ((j : ℝ) / (m : ℝ)) ≤ Real.binEntropy θ :=
      Real.binEntropy_strictMonoOn.monotoneOn
        ⟨div_nonneg (_root_.Nat.cast_nonneg _) hm_pos.le, hjm_div.trans (by linarith)⟩
        ⟨hθ0, by linarith⟩ hjm_div
    have hchoose_le : (m.choose j : ℝ) ≤ Real.exp ((m : ℝ) * Real.binEntropy θ) :=
      (PaperLib.Nat.choose_le_exp_mul_binEntropy hm hj_le_m).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbin_le hm_pos.le))
    have hpow_le : s ^ j ≤ s ^ (θ * (m : ℝ)) := by
      rw [← Real.rpow_natCast s j]
      exact Real.rpow_le_rpow_of_exponent_le hs hj_real_le
    exact mul_le_mul hchoose_le hpow_le (by positivity) (Real.exp_pos _).le
  calc
    (∑ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1), (m.choose j : ℝ) * s ^ j)
      ≤ ∑ _j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1),
          Real.exp ((m : ℝ) * Real.binEntropy θ) * s ^ (θ * (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((_root_.Nat.floor (θ * (m : ℝ)) + 1 : ℕ) : ℝ) *
          (Real.exp ((m : ℝ) * Real.binEntropy θ) * s ^ (θ * (m : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (Real.exp ((m : ℝ) * Real.binEntropy θ) * s ^ (θ * (m : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast _root_.Nat.succ_le_succ hfl_nat_le
    _ = ((m : ℝ) + 1) * Real.exp ((m : ℝ) * Real.binEntropy θ) * s ^ (θ * (m : ℝ)) := by ring

end BinaryEntropyPartialSum

section SparseCovering

private lemma card_finset_card_le {X : Type*} {m k : ℕ} (Q : Finset X) :
    Fintype.card (Σ J : {J : Finset (Fin m) // J.card ≤ k}, (J.val → Q)) =
      ∑ j ∈ Finset.range (k + 1), m.choose j * Q.card ^ j := by
  classical
  have h1 :
      Fintype.card (Σ J : {J : Finset (Fin m) // J.card ≤ k}, (J.val → Q)) =
        ∑ J : {J : Finset (Fin m) // J.card ≤ k}, Q.card ^ J.val.card := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
  rw [h1]
  let S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powerset.filter (·.card ≤ k)
  have hS :
      ∑ J : {J : Finset (Fin m) // J.card ≤ k}, Q.card ^ J.val.card =
        ∑ J ∈ S, Q.card ^ J.card := by
    refine Finset.sum_bij (fun J _ ↦ J.val)
      (fun J _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), J.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun J hJ ↦ ⟨⟨J, (Finset.mem_filter.mp hJ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hS]
  have hpart : S = (Finset.range (k + 1)).biUnion
      (fun j ↦ (Finset.univ : Finset (Fin m)).powersetCard j) := by
    ext J
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, _root_.Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨J.card, h, rfl⟩, fun ⟨_j, hj, hcard⟩ ↦ hcard ▸ hj⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst :
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard j, Q.card ^ J.card =
          ∑ _J ∈ (Finset.univ : Finset (Fin m)).powersetCard j, Q.card ^ j :=
      Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro J hJa hJb
    exact hab ((Finset.mem_powersetCard.mp hJa).2.symm.trans (Finset.mem_powersetCard.mp hJb).2)

/-- **Sparse-coordinate $\ell^1$-to-$\ell^\infty$ covering bound**: for any pseudometric space
`(X, ρ)`, `m : ℕ`, subset `A : Set (Fin m → X)`, and `0 < η`, `0 ≤ θ`, `ε ≤ θ * η`:
`openSpanNumber (2 * η) A (under ρ_∞) ≤
  openSpanNumber ε A (under ρ_1) * ∑_{j ≤ ⌊θ m⌋} C(m, j) S_η(X)^j`. -/
theorem openSpanNumber_lpAvg_top_le_sparse {X : Type*} [PseudoMetricSpace X] (m : ℕ)
    (A : Set (Fin m → X)) {ε η θ : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ) (hε_le : ε ≤ θ * η) :
    @openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m ⊤ le_top) (2 * η) A ≤
      @openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m 1 le_rfl) ε A *
        ∑ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1),
          (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  have hsum_pos : (0 : ℕ∞) <
      ∑ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1),
        (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j := by
    have h0_mem : 0 ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1) :=
      Finset.mem_range.mpr (_root_.Nat.succ_pos _)
    have hle : (1 : ℕ∞) ≤
        ∑ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1),
          (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦
        (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j) (fun _ _ ↦ zero_le) h0_mem)
      simp
    exact lt_of_lt_of_le zero_lt_one hle
  by_cases hE_top : @openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m 1 le_rfl) ε A = ⊤
  · rw [hE_top, ENat.top_mul hsum_pos.ne']
    exact le_top
  obtain ⟨E, hEA, hE_span, hE_card⟩ :=
    @exists_finset_encard_eq_openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m 1 le_rfl)
      ε A hE_top
  have hE_pos : 0 < E.card := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨e₀, he₀, _⟩ := hE_span a₀ ha₀
    exact Finset.card_pos.mpr ⟨e₀, he₀⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hle1 : @openSpanNumber (Fin 0 → X) (lpAvgPseudoMetricSpace 0 ⊤ le_top) (2 * η) A ≤ 1 := by
      obtain ⟨a₀, ha₀⟩ := hA_ne
      have hspan0 : @IsOpenSpanning (Fin 0 → X) (lpAvgPseudoMetricSpace 0 ⊤ le_top)
          (2 * η) A ({a₀} : Set (Fin 0 → X)) := by
        intro y _
        refine ⟨a₀, Set.mem_singleton a₀, ?_⟩
        change lpAvgDist (⊤ : ℝ≥0∞) y a₀ < 2 * η
        rw [lpAvgDist_zero_dim]
        linarith
      exact (@IsOpenSpanning.openSpanNumber_le_encard (Fin 0 → X)
        (lpAvgPseudoMetricSpace 0 ⊤ le_top) (2 * η) A {a₀}
        (Set.singleton_subset_iff.mpr ha₀) hspan0).trans_eq (Set.encard_singleton a₀)
    have h1_le_E : (1 : ℕ∞) ≤
        @openSpanNumber (Fin 0 → X) (lpAvgPseudoMetricSpace 0 1 le_rfl) ε A := by
      rw [← hE_card]
      exact_mod_cast hE_pos
    calc
      @openSpanNumber (Fin 0 → X) (lpAvgPseudoMetricSpace 0 ⊤ le_top) (2 * η) A
        ≤ 1 := hle1
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ @openSpanNumber (Fin 0 → X) (lpAvgPseudoMetricSpace 0 1 le_rfl) ε A *
            ∑ j ∈ Finset.range (_root_.Nat.floor (θ * ((0 : ℕ) : ℝ)) + 1),
              ((0 : ℕ).choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j :=
          mul_le_mul' h1_le_E (Order.one_le_iff_pos.mpr hsum_pos)
  have hm_pos : 0 < m := _root_.Nat.pos_of_ne_zero hm0
  by_cases hfl0 : _root_.Nat.floor (θ * (m : ℝ)) = 0
  · have hθm_lt : θ * (m : ℝ) < 1 := by
      simpa using ((_root_.Nat.floor_eq_iff (mul_nonneg hθ (_root_.Nat.cast_nonneg m))).mp hfl0).2
    have hE_span_top :
        @IsOpenSpanning (Fin m → X) (lpAvgPseudoMetricSpace m ⊤ le_top) (2 * η) A (E : Set _) := by
      intro φ hφ
      obtain ⟨ψ, hψE, hdist1⟩ := hE_span φ hφ
      refine ⟨ψ, hψE, ?_⟩
      change lpAvgDist (⊤ : ℝ≥0∞) φ ψ < 2 * η
      rw [lpAvgDist_top_lt_iff hm_pos]
      intro v
      have hv_sum : dist (φ v) (ψ v) ≤ ∑ w : Fin m, dist (φ w) (ψ w) :=
        Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ v)
      have h1 : (∑ w : Fin m, dist (φ w) (ψ w)) / (m : ℝ) < ε := by
        change lpAvgDist (1 : ℝ≥0∞) φ ψ < ε at hdist1
        rwa [lpAvgDist_one hm_pos] at hdist1
      have hm_rpos : (0 : ℝ) < m := _root_.Nat.cast_pos.mpr hm_pos
      have hlt : dist (φ v) (ψ v) < (m : ℝ) * ε :=
        hv_sum.trans_lt (by linarith [(div_lt_iff₀ hm_rpos).mp h1])
      have hbound : (m : ℝ) * ε ≤ η := by
        calc
          (m : ℝ) * ε ≤ (m : ℝ) * (θ * η) := mul_le_mul_of_nonneg_left hε_le hm_rpos.le
          _ = (θ * (m : ℝ)) * η := by ring
          _ ≤ 1 * η := mul_le_mul_of_nonneg_right hθm_lt.le hη.le
          _ = η := one_mul η
      linarith
    have hle_E := @IsOpenSpanning.openSpanNumber_le_encard (Fin m → X)
      (lpAvgPseudoMetricSpace m ⊤ le_top) (2 * η) A (E : Set _) hEA hE_span_top
    rw [Set.encard_coe_eq_coe_finsetCard, hE_card] at hle_E
    exact hle_E.trans (le_mul_of_one_le_right' (Order.one_le_iff_pos.mpr hsum_pos))
  have hfl_ge1 : 1 ≤ _root_.Nat.floor (θ * (m : ℝ)) := _root_.Nat.pos_of_ne_zero hfl0
  by_cases hQ_top : openSpanNumber η (Set.univ : Set X) = ⊤
  · have h1_mem : 1 ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1) :=
      Finset.mem_range.mpr (by omega)
    have hterm1 :
        (m.choose 1 : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ 1 ≤
          ∑ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1),
            (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j :=
      Finset.single_le_sum (f := fun j ↦
        (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j) (fun _ _ ↦ zero_le) h1_mem
    have hterm1_top : (m.choose 1 : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ 1 = ⊤ := by
      rw [_root_.Nat.choose_one_right, hQ_top, pow_one,
        ENat.mul_top (_root_.Nat.cast_ne_zero.mpr hm_pos.ne')]
    have hsum_top :
        ∑ j ∈ Finset.range (_root_.Nat.floor (θ * (m : ℝ)) + 1),
          (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j = ⊤ :=
      top_le_iff.mp (hterm1_top ▸ hterm1)
    have hE_ne0 : @openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m 1 le_rfl) ε A ≠ 0 := by
      rw [← hE_card]
      exact_mod_cast hE_pos.ne'
    rw [hsum_top, ENat.mul_top hE_ne0]
    exact le_top
  obtain ⟨Q, _, hQ_span, hQ_card⟩ := exists_finset_encard_eq_openSpanNumber hQ_top
  let k : ℕ := _root_.Nat.floor (θ * (m : ℝ))
  let Code := Σ (_ : E) (J : {J : Finset (Fin m) // J.card ≤ k}), (J.val → Q)
  let ψMap : A → E := fun φ ↦
    let h := hE_span φ.val φ.property
    ⟨h.choose, h.choose_spec.1⟩
  have hψ_dist : ∀ φ : A, lpAvgDist (1 : ℝ≥0∞) φ.val (ψMap φ).val < ε := fun φ ↦
    (hE_span φ.val φ.property).choose_spec.2
  let JMap : A → Finset (Fin m) := fun φ ↦
    Finset.univ.filter fun v : Fin m ↦ η ≤ dist (φ.val v) ((ψMap φ).val v)
  have hJ_card : ∀ φ : A, (JMap φ).card ≤ k := fun φ ↦ by
    have hsum_ge : ((JMap φ).card : ℝ) * η ≤ ∑ v : Fin m, dist (φ.val v) ((ψMap φ).val v) := by
      calc
        ((JMap φ).card : ℝ) * η = ∑ _v ∈ JMap φ, η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ JMap φ, dist (φ.val v) ((ψMap φ).val v) :=
            Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin m, dist (φ.val v) ((ψMap φ).val v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ dist_nonneg)
    have hdist1 := hψ_dist φ
    rw [lpAvgDist_one hm_pos] at hdist1
    have hlt_mε : ∑ v : Fin m, dist (φ.val v) ((ψMap φ).val v) < (m : ℝ) * ε := by
      linarith [(div_lt_iff₀ (_root_.Nat.cast_pos.mpr hm_pos)).mp hdist1]
    have hlt_mul : ((JMap φ).card : ℝ) * η < (θ * (m : ℝ)) * η := by
      calc
        ((JMap φ).card : ℝ) * η < (m : ℝ) * ε := hsum_ge.trans_lt hlt_mε
        _ ≤ (m : ℝ) * (θ * η) := mul_le_mul_of_nonneg_left hε_le (_root_.Nat.cast_nonneg _)
        _ = (θ * (m : ℝ)) * η := by ring
    have hlt_θm : ((JMap φ).card : ℝ) < θ * (m : ℝ) := lt_of_mul_lt_mul_right hlt_mul hη.le
    exact _root_.Nat.le_floor hlt_θm.le
  let qMap : ∀ (φ : A), JMap φ → Q := fun φ v ↦
    let h := hQ_span (φ.val v.val) (Set.mem_univ _)
    ⟨h.choose, h.choose_spec.1⟩
  have hq_dist : ∀ (φ : A) (v : JMap φ), dist (φ.val v.val) (qMap φ v).val < η := fun φ v ↦
    (hQ_span (φ.val v.val) (Set.mem_univ _)).choose_spec.2
  let code : A → Code := fun φ ↦ ⟨ψMap φ, ⟨JMap φ, hJ_card φ⟩, qMap φ⟩
  let usedCodes : Finset Code := Finset.univ.filter fun c : Code ↦ ∃ φ : A, code φ = c
  let rep : (c : Code) → c ∈ usedCodes → (Fin m → X) := fun c hc ↦
    ((Finset.mem_filter.mp hc).2).choose.val
  have hrep_mem : ∀ c hc, rep c hc ∈ A := fun c hc ↦ ((Finset.mem_filter.mp hc).2).choose.property
  have hrep_code : ∀ c hc, code ⟨rep c hc, hrep_mem c hc⟩ = c := fun c hc ↦
    ((Finset.mem_filter.mp hc).2).choose_spec
  let R : Finset (Fin m → X) := usedCodes.attach.image fun c ↦ rep c.val c.property
  have hRA : (R : Set (Fin m → X)) ⊆ A := by
    intro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨c, _, rfl⟩
    exact hrep_mem c.val c.property
  have hR_span :
      @IsOpenSpanning (Fin m → X) (lpAvgPseudoMetricSpace m ⊤ le_top) (2 * η) A (R : Set _) := by
    intro φ hφ
    let φA : A := ⟨φ, hφ⟩
    have hused : code φA ∈ usedCodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, φA, rfl⟩
    refine ⟨rep (code φA) hused, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨⟨code φA, hused⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
    change lpAvgDist (⊤ : ℝ≥0∞) φ (rep (code φA) hused) < 2 * η
    rw [lpAvgDist_top_lt_iff hm_pos]
    intro v
    let φ'A : A := ⟨rep (code φA) hused, hrep_mem (code φA) hused⟩
    have hceq : code φ'A = code φA := hrep_code (code φA) hused
    have hψ_eq : ψMap φ'A = ψMap φA := congrArg Sigma.fst hceq
    have hJ_eq : JMap φ'A = JMap φA := by
      have hsnd := congrArg (fun c : Code ↦ c.2.1.val) hceq
      exact hsnd
    by_cases hv : v ∈ JMap φA
    · have hv' : v ∈ JMap φ'A := hJ_eq ▸ hv
      have hq_eq : (qMap φ'A ⟨v, hv'⟩).val = (qMap φA ⟨v, hv⟩).val := by
        have hdep : ∀ (c₁ c₂ : Code) (h12 : c₁ = c₂) (x : c₁.2.1.val),
            (c₁.2.2 x).val = (c₂.2.2 ⟨x.val, by cases h12; exact x.property⟩).val := by
          intro c₁ c₂ h12 x; subst h12; rfl
        exact hdep (code φ'A) (code φA) hceq ⟨v, hv'⟩
      have h1 : dist (φ'A.val v) (qMap φA ⟨v, hv⟩).val < η := by
        rw [← hq_eq]
        exact hq_dist φ'A ⟨v, hv'⟩
      have h2 : dist (φA.val v) (qMap φA ⟨v, hv⟩).val < η := hq_dist φA ⟨v, hv⟩
      have htri := dist_triangle (φ v) (qMap φA ⟨v, hv⟩).val (φ'A.val v)
      rw [dist_comm (qMap φA ⟨v, hv⟩).val (φ'A.val v)] at htri
      change dist (φ v) (φ'A.val v) < 2 * η
      linarith
    · have hv' : v ∉ JMap φ'A := fun h ↦ hv (hJ_eq ▸ h)
      have h1 : dist (φ v) ((ψMap φA).val v) < η := by
        by_contra hge
        push Not at hge
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      have h2 : dist (φ'A.val v) ((ψMap φA).val v) < η := by
        rw [← hψ_eq]
        by_contra hge
        push Not at hge
        exact hv' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      have htri := dist_triangle (φ v) ((ψMap φA).val v) (φ'A.val v)
      rw [dist_comm ((ψMap φA).val v) (φ'A.val v)] at htri
      change dist (φ v) (φ'A.val v) < 2 * η
      linarith
  have hR_le : (R.card : ℕ∞) ≤ (Fintype.card Code : ℕ∞) := by
    exact_mod_cast (Finset.card_image_le.trans <| by
      rw [Finset.card_attach]
      exact Finset.card_le_univ usedCodes)
  have hCode_card :
      (Fintype.card Code : ℕ∞) =
        @openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m 1 le_rfl) ε A *
          ∑ j ∈ Finset.range (k + 1),
            (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j := by
    have hcard_code : Fintype.card Code =
        E.card * ∑ j ∈ Finset.range (k + 1), m.choose j * Q.card ^ j := by
      dsimp [Code]
      rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
        card_finset_card_le]
    have hQ_coe : (Q.card : ℕ∞) = openSpanNumber η (Set.univ : Set X) := hQ_card
    have hE_coe : (E.card : ℕ∞) =
        @openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m 1 le_rfl) ε A := hE_card
    calc
      (Fintype.card Code : ℕ∞)
        = (E.card : ℕ∞) * ((∑ j ∈ Finset.range (k + 1), m.choose j * Q.card ^ j : ℕ) : ℕ∞) := by
          rw [hcard_code, _root_.Nat.cast_mul]
      _ = @openSpanNumber (Fin m → X) (lpAvgPseudoMetricSpace m 1 le_rfl) ε A *
            ∑ j ∈ Finset.range (k + 1),
              (m.choose j : ℕ∞) * openSpanNumber η (Set.univ : Set X) ^ j := by
          rw [hE_coe]
          congr 1
          push_cast
          simp_rw [hQ_coe]
  have h_le_R := @IsOpenSpanning.openSpanNumber_le_encard (Fin m → X)
    (lpAvgPseudoMetricSpace m ⊤ le_top) (2 * η) A (R : Set _) hRA hR_span
  rw [Set.encard_coe_eq_coe_finsetCard] at h_le_R
  exact h_le_R.trans (hR_le.trans_eq hCode_card)

end SparseCovering

section Witnesses

/-- Explicit evaluation on `Fin 2 → ℝ`: for `![0, 1]` and `fun _ ↦ 0`,
`lpAvgDist 1 ![0, 1] (fun _ ↦ 0) = 1 / 2`. -/
theorem lpAvgDist_real_eq_one_half :
    lpAvgDist (1 : ℝ≥0∞) ![ (0 : ℝ), 1 ] (fun _ ↦ (0 : ℝ)) = 1 / 2 := by
  rw [lpAvgDist_one (by norm_num : 0 < 2), Fin.sum_univ_two]
  norm_num

end Witnesses

end PaperLib.Metric

end
