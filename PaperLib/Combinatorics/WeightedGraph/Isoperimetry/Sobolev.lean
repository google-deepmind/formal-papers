/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Coarea

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-!
# Discrete $\ell^1$- and $\ell^p$-Sobolev and Dirichlet Poincaré Inequalities

This module deduces discrete $\ell^1$- and $\ell^p$-Sobolev inequalities (both local with
small-volume cutoff $v_0$ and global) from subset isoperimetry via the coarea and layer-cake
formulas, derives homogeneous Dirichlet $\ell^2$-Sobolev and Dirichlet $\ell^p$-Poincaré bounds,
and verifies concrete benchmarks and sharpness on $K_3$.

## Main declarations

- **Discrete $\ell^1$- and $\ell^p$-Sobolev inequalities**: `WeightedGraph.sobolevCutoff`,
  `WeightedGraph.sobolevCutoff_le_inv_mul_rpow`, `WeightedGraph.l1_sobolev_of_isoperimetry`,
  `WeightedGraph.l1_sobolev_of_global_isoperimetry`, `WeightedGraph.lp_sobolev_of_isoperimetry`,
  `WeightedGraph.lp_sobolev_of_global_isoperimetry`.
- **Homogeneous Dirichlet $\ell^2$-Sobolev and $\ell^p$-Poincaré inequalities**:
  `WeightedGraph.dirichlet_l2_sobolev_of_isoperimetry`,
  `WeightedGraph.dirichlet_l2_sobolev_of_global_isoperimetry`,
  `WeightedGraph.dirichlet_lp_poincare_of_sobolev`,
  `WeightedGraph.dirichlet_lp_poincare_of_isoperimetry`,
  `WeightedGraph.dirichlet_l1_poincare_of_isoperimetry`.
- **Complete-graph $K_3$ benchmarks**: `WeightedGraph.isoperimetry_completeGraph_fin3`,
  `WeightedGraph.dirichlet_l2_sobolev_completeGraph_fin3`,
  `WeightedGraph.not_homogeneous_sobolev_completeGraph_fin3`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Discrete $\ell^1$- and $\ell^p$-Sobolev Inequalities from Isoperimetry -/

section SobolevInequalities

variable {X : Type*}


private lemma tsum_prod_eq_sum_support_fst (g : X → X → ℝ) {s : Finset X}
    (hg : Summable fun q : X × X ↦ g q.1 q.2) (hrow : ∀ x, Summable (g x))
    (hzero : ∀ x ∉ s, ∀ y, g x y = 0) :
    (∑' q : X × X, g q.1 q.2) = ∑ x ∈ s, ∑' y, g x y := by
  rw [hg.tsum_prod' hrow, tsum_eq_sum (s := s)]
  intro x hx
  simp [hzero x hx]

/-- The small-volume Sobolev cutoff factor $K(\Omega_0) = 0$ if $\mu(\Omega_0) \le v_0$, and
$v_0^{-1/n}$ if $\mu(\Omega_0) > v_0$. -/
noncomputable def sobolevCutoff (v₀ n μ₀ : ℝ) : ℝ :=
  if μ₀ ≤ v₀ then 0 else v₀ ^ (-(1 / n))

lemma sobolevCutoff_def (v₀ n μ₀ : ℝ) :
    sobolevCutoff v₀ n μ₀ = if μ₀ ≤ v₀ then 0 else v₀ ^ (-(1 / n)) := rfl

@[simp, grind =]
lemma sobolevCutoff_of_le {v₀ n μ₀ : ℝ} (h : μ₀ ≤ v₀) : sobolevCutoff v₀ n μ₀ = 0 := by
  simp [sobolevCutoff_def, h]

@[simp, grind =]
lemma sobolevCutoff_of_gt {v₀ n μ₀ : ℝ} (h : v₀ < μ₀) :
    sobolevCutoff v₀ n μ₀ = v₀ ^ (-(1 / n)) := by
  simp [sobolevCutoff_def, h.not_ge]

lemma sobolevCutoff_nonneg {v₀ n μ₀ : ℝ} (hv₀ : 0 ≤ v₀) : 0 ≤ sobolevCutoff v₀ n μ₀ := by
  rw [sobolevCutoff_def]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg hv₀ _]

/-- Upper bound $K(\Omega_0) = v_0^{-1/n} \le v_0^{-1} \mu_0^{1 - 1/n}$ whenever
$0 < v_0 < \mu_0$ and $n > 1$. -/
theorem sobolevCutoff_le_inv_mul_rpow {v₀ n μ₀ : ℝ} (hμ : v₀ < μ₀) (hv₀ : 0 < v₀)
    (hn : 1 < n) :
    sobolevCutoff v₀ n μ₀ ≤ v₀⁻¹ * μ₀ ^ (1 - 1 / n) := by
  rw [sobolevCutoff_of_gt hμ]
  have hexp : 0 ≤ 1 - 1 / n := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn.le)
  calc v₀ ^ (-(1 / n))
      = v₀ ^ (-1 + (1 - 1 / n)) := by ring_nf
    _ = v₀⁻¹ * v₀ ^ (1 - 1 / n) := by rw [Real.rpow_add hv₀, Real.rpow_neg_one]
    _ ≤ v₀⁻¹ * μ₀ ^ (1 - 1 / n) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₀.le hμ.le hexp) (inv_nonneg.mpr hv₀.le)

/-- **Discrete $\ell^1$-Sobolev inequality from local subset isoperimetry**: if every finite subset
$\Omega \subseteq X$ with $\mu(\Omega) \le v_0$ satisfies
$\sigma(\partial \Omega) \ge c\,\mu(\Omega)^{1 - 1/n}$ ($c > 0$, $v_0 > 0$, $n > 1$), then every
$f \in C_c(X)$ satisfies
$c \left(\sum_x |f(x)|^{n/(n-1)} \deg_b(x)\right)^{1 - 1/n} \le
\frac{1}{2} \sum_{x, y} b(x, y) |f(x) - f(y)| + c\,K(\mathrm{supp}(f)) \sum_x |f(x)| \deg_b(x)$. -/
theorem l1_sobolev_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c v₀ n : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 1 < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    c * (∑ x ∈ f.support, |f x| ^ (n / (n - 1)) * weightedDegree b x) ^ (1 - 1 / n) ≤
      (1 / 2) * (∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2|) +
        c * sobolevCutoff v₀ n (vertexMeasure b f.support) *
          ∑ x ∈ f.support, |f x| * weightedDegree b x := by
  let s : ℝ := n / (n - 1)
  have hn_pos : 0 < n := lt_trans zero_lt_one hn
  have hsub_pos : 0 < n - 1 := sub_pos.mpr hn
  have hs1 : 1 ≤ s := (le_div_iff₀ hsub_pos).mpr (by linarith)
  have h_inv_s : 1 / s = 1 - 1 / n := by dsimp [s]; field_simp [hn_pos.ne', hsub_pos.ne']
  have hexp_pos : 0 < 1 - 1 / n := h_inv_s ▸ one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hs1)
  let K : ℝ := sobolevCutoff v₀ n (vertexMeasure b f.support)
  have hK_nn : 0 ≤ K := sobolevCutoff_nonneg hv₀.le
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      c * (vertexMeasure b (superlevelFinset f t)) ^ (1 - 1 / n) ≤
        edgeBoundaryMeasure b (superlevelFinset f t) +
          c * K * vertexMeasure b (superlevelFinset f t) := by
    intro t _; let Ω := superlevelFinset f t
    by_cases hμ : vertexMeasure b Ω ≤ v₀
    · linarith [hiso Ω hμ,
        mul_nonneg (mul_nonneg hc.le hK_nn) (vertexMeasure_nonneg hb Ω)]
    · push Not at hμ
      have hK_eq : K = v₀ ^ (-(1 / n)) :=
        sobolevCutoff_of_gt
          (hμ.trans_le (vertexMeasure_mono hb (superlevelFinset_subset_support f t)))
      have hμ_pos : 0 < vertexMeasure b Ω := hv₀.trans hμ
      have hrpow_le : (vertexMeasure b Ω) ^ (-(1 / n)) ≤ v₀ ^ (-(1 / n)) := by
        rw [Real.rpow_neg hμ_pos.le, Real.rpow_neg hv₀.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hv₀ _)
          (Real.rpow_le_rpow hv₀.le hμ.le (one_div_nonneg.mpr hn_pos.le))
      have hprod : (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ K * vertexMeasure b Ω := by
        rw [hK_eq, show (1 : ℝ) - 1 / n = -(1 / n) + 1 by ring, Real.rpow_add hμ_pos,
          Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hrpow_le hμ_pos.le
      have hcmul : c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ c * K * vertexMeasure b Ω := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hc.le
      linarith [edgeBoundaryMeasure_nonneg hb Ω]
  have hlayer := h_inv_s ▸ layerCake_norm_le_integral_vertexMeasure_rpow hb f hs1
  have hint_lhs := (integrableOn_vertexMeasure_superlevelFinset_rpow b f hexp_pos).const_mul c
  have hint_edge := integrableOn_edgeBoundaryMeasure_superlevelFinset b f
  have hint_vert := (integrableOn_vertexMeasure_superlevelFinset b f).const_mul (c * K)
  calc c * (∑ x ∈ f.support, |f x| ^ s * weightedDegree b x) ^ (1 - 1 / n)
      ≤ c * ∫ t in Set.Ioi (0 : ℝ), (vertexMeasure b (superlevelFinset f t)) ^ (1 - 1 / n) :=
        mul_le_mul_of_nonneg_left hlayer hc.le
    _ = ∫ t in Set.Ioi (0 : ℝ), c * (vertexMeasure b (superlevelFinset f t)) ^ (1 - 1 / n) :=
        (MeasureTheory.integral_const_mul c _).symm
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          (edgeBoundaryMeasure b (superlevelFinset f t) +
            c * K * vertexMeasure b (superlevelFinset f t)) :=
        MeasureTheory.setIntegral_mono_on hint_lhs (hint_edge.add hint_vert) measurableSet_Ioi hpt
    _ = (∫ t in Set.Ioi (0 : ℝ), edgeBoundaryMeasure b (superlevelFinset f t)) +
          c * K * ∫ t in Set.Ioi (0 : ℝ), vertexMeasure b (superlevelFinset f t) := by
        rw [MeasureTheory.integral_add hint_edge hint_vert, MeasureTheory.integral_const_mul]
    _ ≤ (1 / 2) * (∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2|) +
          c * K * ∑ x ∈ f.support, |f x| * weightedDegree b x := by
        rw [← layerCake_vertexMeasure b f]
        linarith [coarea_edgeBoundaryMeasure_le hb f]

/-- **Global discrete $\ell^1$-Sobolev inequality ($v_0 = \infty$)**: if every finite subset
$\Omega \subseteq X$ satisfies $\sigma(\partial \Omega) \ge c\,\mu(\Omega)^{1 - 1/n}$, then
$c \left(\sum_x |f(x)|^{n/(n-1)} \deg_b(x)\right)^{1 - 1/n} \le
\frac{1}{2} \sum_{x, y} b(x, y) |f(x) - f(y)|$ for every $f \in C_c(X)$. -/
theorem l1_sobolev_of_global_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c n : ℝ} (hc : 0 < c) (hn : 1 < n)
    (hiso : ∀ Ω : Finset X, c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    c * (∑ x ∈ f.support, |f x| ^ (n / (n - 1)) * weightedDegree b x) ^ (1 - 1 / n) ≤
      (1 / 2) * ∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| := by
  let v₀ : ℝ := max (vertexMeasure b f.support) 1
  have hv₀ : 0 < v₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : vertexMeasure b f.support ≤ v₀ := le_max_left _ _
  have hsob := l1_sobolev_of_isoperimetry (v₀ := v₀) hb hc hv₀ hn (fun Ω _ ↦ hiso Ω) f
  rwa [sobolevCutoff_of_le hsupp, mul_zero, zero_mul, add_zero] at hsob

private lemma abs_rpow_sub_rpow_le {a u α : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hα : 1 < α) :
    |a ^ α - u ^ α| ≤ α * (a ^ (α - 1) + u ^ (α - 1)) * |a - u| := by
  have hstep : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ y →
      |x ^ α - y ^ α| ≤ α * (x ^ (α - 1) + y ^ (α - 1)) * |x - y| := by
    intro x y hx hy hxy
    have hα_pos : 0 < α := lt_trans zero_lt_one hα
    have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
    let α' : ℝ := α / (α - 1)
    have hconj : α.HolderConjugate α' := Real.holderConjugate_iff.mpr ⟨hα, by
      dsimp [α']; field_simp [hα_pos.ne', hα1_pos.ne']; ring⟩
    have hyoung := Real.young_inequality_of_nonneg hx (Real.rpow_nonneg hy (α - 1)) hconj
    rw [← Real.rpow_mul hy, show (α - 1) * α' = α from by
      dsimp [α']; field_simp [hα1_pos.ne']] at hyoung
    have hmul_α : α * (x * y ^ (α - 1)) ≤ x ^ α + (α - 1) * y ^ α := by
      have h1 := mul_le_mul_of_nonneg_left hyoung hα_pos.le
      have hrhs : α * (x ^ α / α + y ^ α / α') = x ^ α + (α - 1) * y ^ α := by
        dsimp [α']; field_simp [hα_pos.ne', hα1_pos.ne']
      linarith
    have hy_mul : α * (y ^ (α - 1) * y) = α * y ^ α := congrArg (α * ·) (by
      rcases hy.eq_or_lt with rfl | hy_pos
      · simp [Real.zero_rpow hα_pos.ne']
      · rw [← Real.rpow_add_one hy_pos.ne', sub_add_cancel])
    have hdiff : y ^ α - x ^ α ≤ α * y ^ (α - 1) * (y - x) := by
      have hexp : α * y ^ (α - 1) * (y - x) = α * (y ^ (α - 1) * y) - α * (x * y ^ (α - 1)) := by
        ring
      linarith
    have hx_nn : 0 ≤ α * x ^ (α - 1) * (y - x) :=
      mul_nonneg (mul_nonneg hα_pos.le (Real.rpow_nonneg hx _)) (sub_nonneg.mpr hxy)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hα_pos.le)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  rcases le_total a u with hau | hua
  · exact hstep ha hu hau
  · rw [abs_sub_comm (a ^ α), add_comm (a ^ (α - 1)), abs_sub_comm a u]
    exact hstep hu ha hua

private lemma holder_weight_rpow_edge {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ)
    {p p' α q : ℝ} (hp1 : 1 ≤ p) (hp_pos : 0 < p) (hp'_pos : 0 < p') (hq_pos : 0 < q)
    (hpq : p.HolderConjugate p') (hα_p' : (α - 1) * p' = q) :
    Summable (fun r : X × X ↦ b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2|) ∧
      (∑' r : X × X, b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2|) ≤
        (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) ^ (1 / p) *
          (∑ x ∈ f.support, |f x| ^ q * weightedDegree b x) ^ (1 / p') := by
  have hu₁_pow : ∀ r : X × X,
      ((b r.1 r.2) ^ (1 / p) * |f r.1 - f r.2|) ^ p = b r.1 r.2 * |f r.1 - f r.2| ^ p :=
    fun r ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hb.nonneg r.1 r.2) _) (abs_nonneg _),
        ← Real.rpow_mul (hb.nonneg r.1 r.2), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hu₂_pow : ∀ r : X × X,
      ((b r.1 r.2) ^ (1 / p') * |f r.1| ^ (α - 1)) ^ p' = b r.1 r.2 * |f r.1| ^ q :=
    fun r ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hb.nonneg r.1 r.2) _)
          (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (hb.nonneg r.1 r.2), one_div_mul_cancel hp'_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (abs_nonneg _), hα_p']
  have hsum_fst : Summable fun r : X × X ↦ b r.1 r.2 * |f r.1| ^ q := by
    classical
    let Mq : ℝ := ∑ z ∈ f.support, |f z| ^ q
    refine Summable.of_nonneg_of_le
      (fun r ↦ mul_nonneg (hb.nonneg r.1 r.2) (Real.rpow_nonneg (abs_nonneg _) q))
      (fun r ↦ ?_) (summable_ite_fst_support_mul hb f.support Mq)
    by_cases hr : r.1 ∈ f.support
    · have hle : |f r.1| ^ q ≤ Mq := Finset.single_le_sum (f := fun z ↦ |f z| ^ q)
        (fun z _ ↦ Real.rpow_nonneg (abs_nonneg (f z)) q) hr
      simpa [hr, mul_comm] using mul_le_mul_of_nonneg_left hle (hb.nonneg r.1 r.2)
    · simp [hr, Finsupp.notMem_support_iff.mp hr, Real.zero_rpow hq_pos.ne']
  have hu₁_sum : Summable fun r : X × X ↦ ((b r.1 r.2) ^ (1 / p) * |f r.1 - f r.2|) ^ p :=
    (summable_weight_mul_rpow_abs_sub hb f hp1).congr fun r ↦ (hu₁_pow r).symm
  have hu₂_sum : Summable fun r : X × X ↦ ((b r.1 r.2) ^ (1 / p') * |f r.1| ^ (α - 1)) ^ p' :=
    hsum_fst.congr fun r ↦ (hu₂_pow r).symm
  have hu₂_tsum : (∑' r : X × X, ((b r.1 r.2) ^ (1 / p') * |f r.1| ^ (α - 1)) ^ p') =
      ∑ x ∈ f.support, |f x| ^ q * weightedDegree b x := by
    rw [tsum_congr hu₂_pow, tsum_prod_eq_sum_support_fst (fun x y ↦ b x y * |f x| ^ q)
      hsum_fst (fun x ↦ (hb.summable x).mul_right (|f x| ^ q))
      (fun x hx _ ↦ by rw [Finsupp.notMem_support_iff.mp hx, abs_zero,
        Real.zero_rpow hq_pos.ne', mul_zero])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_mul_right, mul_comm, ← weightedDegree_def]
  have hprod_u : ∀ r : X × X,
      ((b r.1 r.2) ^ (1 / p) * |f r.1 - f r.2|) *
        ((b r.1 r.2) ^ (1 / p') * |f r.1| ^ (α - 1)) =
        b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2| := fun r ↦ by
    have hb_split : (b r.1 r.2) ^ (1 / p) * (b r.1 r.2) ^ (1 / p') = b r.1 r.2 := by
      rcases (hb.nonneg r.1 r.2).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (one_div_ne_zero hp_pos.ne'), zero_mul]
      · rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    calc (b r.1 r.2) ^ (1 / p) * |f r.1 - f r.2| *
          ((b r.1 r.2) ^ (1 / p') * |f r.1| ^ (α - 1))
        = ((b r.1 r.2) ^ (1 / p) * (b r.1 r.2) ^ (1 / p')) *
            |f r.1| ^ (α - 1) * |f r.1 - f r.2| := by ring
      _ = b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2| := by rw [hb_split]
  obtain ⟨hsum, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (f := fun r : X × X ↦ (b r.1 r.2) ^ (1 / p) * |f r.1 - f r.2|)
    (g := fun r : X × X ↦ (b r.1 r.2) ^ (1 / p') * |f r.1| ^ (α - 1))
    hpq
    (fun r ↦ mul_nonneg (Real.rpow_nonneg (hb.nonneg r.1 r.2) _) (abs_nonneg _))
    (fun r ↦ mul_nonneg (Real.rpow_nonneg (hb.nonneg r.1 r.2) _)
      (Real.rpow_nonneg (abs_nonneg _) _))
    hu₁_sum hu₂_sum
  refine ⟨hsum.congr hprod_u, ?_⟩
  rw [← tsum_congr hprod_u, ← tsum_congr hu₁_pow, ← hu₂_tsum]
  exact hle

private lemma holder_weight_rpow_vertex {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ)
    {p p' α q : ℝ} (hp_pos : 0 < p) (hp'_pos : 0 < p') (hpq : p.HolderConjugate p')
    (hα_p' : (α - 1) * p' = q) :
    ∑ x ∈ f.support, |f x| ^ α * weightedDegree b x ≤
      (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (1 / p) *
        (∑ x ∈ f.support, |f x| ^ q * weightedDegree b x) ^ (1 / p') := by
  let v₁ : X → ℝ := fun x ↦ |f x| * (weightedDegree b x) ^ (1 / p)
  let v₂ : X → ℝ := fun x ↦ |f x| ^ (α - 1) * (weightedDegree b x) ^ (1 / p')
  have hv_prod : ∀ x ∈ f.support, v₁ x * v₂ x = |f x| ^ α * weightedDegree b x := by
    intro x hx; dsimp [v₁, v₂]
    have hfx_pos : 0 < |f x| := abs_pos.mpr (Finsupp.mem_support_iff.mp hx)
    have hd_split : (weightedDegree b x) ^ (1 / p) * (weightedDegree b x) ^ (1 / p') =
        weightedDegree b x := by
      rcases (weightedDegree_nonneg hb x).eq_or_lt with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow (one_div_ne_zero hp_pos.ne'), zero_mul]
      · rw [← Real.rpow_add hd_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hf_split : |f x| * |f x| ^ (α - 1) = |f x| ^ α := by
      rw [mul_comm, ← Real.rpow_add_one hfx_pos.ne', sub_add_cancel]
    calc |f x| * (weightedDegree b x) ^ (1 / p) *
          (|f x| ^ (α - 1) * (weightedDegree b x) ^ (1 / p'))
        = (|f x| * |f x| ^ (α - 1)) *
            ((weightedDegree b x) ^ (1 / p) * (weightedDegree b x) ^ (1 / p')) := by ring
      _ = |f x| ^ α * weightedDegree b x := by rw [hf_split, hd_split]
  have hv₁_pow : ∀ x ∈ f.support, (v₁ x) ^ p = |f x| ^ p * weightedDegree b x := fun x _ ↦ by
    dsimp [v₁]
    rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (weightedDegree_nonneg hb x) _),
      ← Real.rpow_mul (weightedDegree_nonneg hb x), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hv₂_pow : ∀ x ∈ f.support, (v₂ x) ^ p' = |f x| ^ q * weightedDegree b x := fun x _ ↦ by
    dsimp [v₂]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (weightedDegree_nonneg hb x) _),
      ← Real.rpow_mul (abs_nonneg _), hα_p',
      ← Real.rpow_mul (weightedDegree_nonneg hb x), one_div_mul_cancel hp'_pos.ne', Real.rpow_one]
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg f.support hpq (f := v₁) (g := v₂)
    (fun x _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (weightedDegree_nonneg hb x) _))
    (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (weightedDegree_nonneg hb x) _))
  rwa [Finset.sum_congr rfl hv_prod, Finset.sum_congr rfl hv₁_pow,
    Finset.sum_congr rfl hv₂_pow] at hh

/-- **Discrete $\ell^p$-Sobolev inequality from local subset isoperimetry**: for $1 \le p < n$ and
$q = \frac{n p}{n - p}$, if every finite $\Omega \subseteq X$ with $\mu(\Omega) \le v_0$ satisfies
$\sigma(\partial \Omega) \ge c\,\mu(\Omega)^{1 - 1/n}$, then every $f \in C_c(X)$ satisfies
$c \left(\sum_x |f(x)|^q \deg_b(x)\right)^{1/q} \le
\frac{p(n - 1)}{n - p} \left(\sum_{x, y} b(x, y) |f(x) - f(y)|^p\right)^{1/p} +
c\,K(\mathrm{supp}(f)) \left(\sum_x |f(x)|^p \deg_b(x)\right)^{1/p}$. -/
theorem lp_sobolev_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c v₀ n p : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 1 < n) (hp1 : 1 ≤ p) (hpn : p < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    c * (∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * weightedDegree b x) ^
          ((n - p) / (n * p)) ≤
      (p * (n - 1) / (n - p)) *
          (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) ^ (1 / p) +
        c * sobolevCutoff v₀ n (vertexMeasure b f.support) *
          (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (1 / p) := by
  have hn_pos : 0 < n := lt_trans zero_lt_one hn
  have hsub_np : 0 < n - p := sub_pos.mpr hpn
  have hsub_n1 : 0 < n - 1 := sub_pos.mpr hn
  rcases hp1.eq_or_lt with rfl | hp_gt1
  · have hl1 := l1_sobolev_of_isoperimetry hb hc hv₀ hn hiso f
    rw [show (n - (1 : ℝ)) / (n * 1) = 1 - 1 / n by field_simp [hn_pos.ne'],
      show n * (1 : ℝ) / (n - 1) = n / (n - 1) by ring,
      show (1 : ℝ) * (n - 1) / (n - 1) = 1 by field_simp [hsub_n1.ne'],
      one_mul, div_one, Real.rpow_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
    have htsum_nn : 0 ≤ ∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| :=
      tsum_nonneg fun r : X × X ↦ mul_nonneg (hb.nonneg r.1 r.2) (abs_nonneg _)
    linarith
  · have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt1
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt1
    let q : ℝ := n * p / (n - p)
    have hq_pos : 0 < q := div_pos (mul_pos hn_pos hp_pos) hsub_np
    let α : ℝ := p * (n - 1) / (n - p)
    have hα_gt1 : 1 < α := (one_lt_div hsub_np).mpr (by nlinarith)
    have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt1
    let p' : ℝ := p / (p - 1)
    have hp'_pos : 0 < p' := div_pos hp_pos hp1_pos
    have hpq_conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
      dsimp [p']; field_simp [hp_pos.ne', hp1_pos.ne']; ring⟩
    have hα_mul : α * (n / (n - 1)) = q := by dsimp [α, q]; field_simp [hsub_np.ne', hsub_n1.ne']
    have hα_p' : (α - 1) * p' = q := by
      dsimp [α, p', q]; field_simp [hsub_np.ne', hp1_pos.ne']; ring
    let g : X →₀ ℝ := f.mapRange (fun u ↦ |u| ^ α) (by rw [abs_zero, Real.zero_rpow hα_pos.ne'])
    have hg_supp : g.support = f.support := by
      ext x; simp [g, Real.rpow_eq_zero (abs_nonneg (f x)) hα_pos.ne']
    let Q : ℝ := ∑ x ∈ f.support, |f x| ^ q * weightedDegree b x
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (weightedDegree_nonneg hb x)
    have hg_lhs : ∑ x ∈ g.support, |g x| ^ (n / (n - 1)) * weightedDegree b x = Q := by
      rw [hg_supp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [g]; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α),
        ← Real.rpow_mul (abs_nonneg _), hα_mul]
    have hg_l1 : ∑ x ∈ g.support, |g x| * weightedDegree b x =
        ∑ x ∈ f.support, |f x| ^ α * weightedDegree b x := by
      rw [hg_supp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [g]; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    obtain ⟨h_cross_sum, h_holder_edge⟩ :=
      holder_weight_rpow_edge hb f hp1 hp_pos hp'_pos hq_pos hpq_conj hα_p'
    have h_cross_swap_sum :
        Summable fun r : X × X ↦ b r.1 r.2 * |f r.2| ^ (α - 1) * |f r.1 - f r.2| :=
      ((Equiv.prodComm X X).summable_iff.mpr h_cross_sum).congr fun r ↦ by
        dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        rw [hb.symm r.2 r.1, abs_sub_comm (f r.2) (f r.1)]
    have hg_edge_le : (1 / 2) * (∑' r : X × X, b r.1 r.2 * |g r.1 - g r.2|) ≤
        α * ∑' r : X × X, b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2| := by
      have hdom_g : ∀ r : X × X, b r.1 r.2 * |g r.1 - g r.2| ≤
          α * (b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2| +
            b r.1 r.2 * |f r.2| ^ (α - 1) * |f r.1 - f r.2|) := fun r ↦ by
        dsimp [g]
        have h1 := (abs_rpow_sub_rpow_le (abs_nonneg (f r.1)) (abs_nonneg (f r.2)) hα_gt1).trans
          (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le (f r.1) (f r.2))
            (mul_nonneg hα_pos.le (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (abs_nonneg _) _))))
        calc b r.1 r.2 * |(|f r.1| ^ α - |f r.2| ^ α)|
            ≤ b r.1 r.2 * (α * (|f r.1| ^ (α - 1) + |f r.2| ^ (α - 1)) * |f r.1 - f r.2|) :=
              mul_le_mul_of_nonneg_left h1 (hb.nonneg r.1 r.2)
          _ = α * (b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2| +
                b r.1 r.2 * |f r.2| ^ (α - 1) * |f r.1 - f r.2|) := by ring
      have htsum_le := (summable_weight_mul_abs_sub hb g).tsum_le_tsum hdom_g
        ((h_cross_sum.add h_cross_swap_sum).mul_left α)
      have h_swap_eq : (∑' r : X × X, b r.1 r.2 * |f r.2| ^ (α - 1) * |f r.1 - f r.2|) =
          ∑' r : X × X, b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2| := by
        rw [← (Equiv.prodComm X X).tsum_eq
          (fun r : X × X ↦ b r.1 r.2 * |f r.1| ^ (α - 1) * |f r.1 - f r.2|)]
        exact tsum_congr fun r : X × X ↦ by
          dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
          rw [hb.symm r.2 r.1, abs_sub_comm (f r.2) (f r.1)]
      rw [tsum_mul_left, h_cross_sum.tsum_add h_cross_swap_sum, h_swap_eq] at htsum_le
      linarith
    have h_holder_vert := holder_weight_rpow_vertex hb f hp_pos hp'_pos hpq_conj hα_p'
    let K : ℝ := sobolevCutoff v₀ n (vertexMeasure b f.support)
    have hK_nn : 0 ≤ K := sobolevCutoff_nonneg hv₀.le
    have hsob_g := l1_sobolev_of_isoperimetry hb hc hv₀ hn hiso g
    rw [hg_lhs, hg_l1, show sobolevCutoff v₀ n (vertexMeasure b g.support) = K from by
      rw [hg_supp]] at hsob_g
    let RHS : ℝ := α * (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) ^ (1 / p) +
      c * K * (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (1 / p)
    have hRHS_nn : 0 ≤ RHS := add_nonneg
      (mul_nonneg hα_pos.le (Real.rpow_nonneg (tsum_nonneg fun r : X × X ↦
        mul_nonneg (hb.nonneg r.1 r.2) (Real.rpow_nonneg (abs_nonneg _) p)) _))
      (mul_nonneg (mul_nonneg hc.le hK_nn) (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (weightedDegree_nonneg hb x)) _))
    have hcombined : c * Q ^ (1 - 1 / n) ≤ RHS * Q ^ (1 / p') := by
      calc c * Q ^ (1 - 1 / n)
          ≤ (1 / 2) * (∑' r : X × X, b r.1 r.2 * |g r.1 - g r.2|) +
              c * K * ∑ x ∈ f.support, |f x| ^ α * weightedDegree b x := hsob_g
        _ ≤ α * ((∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) ^ (1 / p) * Q ^ (1 / p')) +
              c * K * ((∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (1 / p) *
                Q ^ (1 / p')) :=
            add_le_add (hg_edge_le.trans (mul_le_mul_of_nonneg_left h_holder_edge hα_pos.le))
              (mul_le_mul_of_nonneg_left h_holder_vert (mul_nonneg hc.le hK_nn))
        _ = RHS * Q ^ (1 / p') := by dsimp [RHS]; ring
    have hexp_q_pos : 0 < (n - p) / (n * p) := div_pos hsub_np (mul_pos hn_pos hp_pos)
    rcases hQ_nn.eq_or_lt with hQ0 | hQ_pos
    · change c * Q ^ ((n - p) / (n * p)) ≤ RHS
      rw [← hQ0, Real.zero_rpow hexp_q_pos.ne', mul_zero]; exact hRHS_nn
    · have hexp_add : (n - p) / (n * p) + 1 / p' = 1 - 1 / n := by
        dsimp [p']; field_simp [hn_pos.ne', hp_pos.ne', hp1_pos.ne']; ring
      rw [← hexp_add, Real.rpow_add hQ_pos, ← mul_assoc] at hcombined
      exact le_of_mul_le_mul_right hcombined (Real.rpow_pos_of_pos hQ_pos _)

/-- **Global discrete $\ell^p$-Sobolev inequality ($v_0 = \infty$)**: for $1 \le p < n$ and
$q = \frac{n p}{n - p}$, global subset isoperimetry
$\sigma(\partial \Omega) \ge c\,\mu(\Omega)^{1 - 1/n}$ yields
$c \left(\sum_x |f(x)|^q \deg_b(x)\right)^{1/q} \le
\frac{p(n - 1)}{n - p} \left(\sum_{x, y} b(x, y) |f(x) - f(y)|^p\right)^{1/p}$ for all
$f \in C_c(X)$. -/
theorem lp_sobolev_of_global_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c n p : ℝ} (hc : 0 < c) (hn : 1 < n) (hp1 : 1 ≤ p) (hpn : p < n)
    (hiso : ∀ Ω : Finset X, c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    c * (∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * weightedDegree b x) ^
          ((n - p) / (n * p)) ≤
      (p * (n - 1) / (n - p)) *
        (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) ^ (1 / p) := by
  let v₀ : ℝ := max (vertexMeasure b f.support) 1
  have hsob := lp_sobolev_of_isoperimetry (v₀ := v₀) hb hc
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hn hp1 hpn (fun Ω _ ↦ hiso Ω) f
  rwa [sobolevCutoff_of_le (le_max_left _ _), mul_zero, zero_mul, add_zero] at hsob

end SobolevInequalities

/-! ### Homogeneous Dirichlet $\ell^2$-Sobolev and $\ell^p$-Poincaré Inequalities -/

section DirichletAndPoincare

variable {X : Type*}

/-- **Homogeneous Dirichlet $\ell^2$-Sobolev inequality**: under local subset isoperimetry at
volume threshold $v_0 > 0$ with dimension $n > 2$, setting $p = \frac{2 n}{n - 2}$, every
$f \in C_c(X)$ satisfying $\mu(\mathrm{supp}(f)) \le v_0$ obeys
$\left(\sum_x |f(x)|^p \deg_b(x)\right)^{2/p} \le
\left(\frac{2(n - 1)}{c(n - 2)}\right)^2 \sum_{x, y} b(x, y)(f(y) - f(x))^2$. -/
theorem dirichlet_l2_sobolev_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c v₀ n : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 2 < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    {f : X →₀ ℝ} (hsupp : vertexMeasure b f.support ≤ v₀) :
    (∑ x ∈ f.support, |f x| ^ (2 * n / (n - 2)) * weightedDegree b x) ^
        (2 / (2 * n / (n - 2))) ≤
      (2 * (n - 1) / (c * (n - 2))) ^ 2 *
        ∑' r : X × X, b r.1 r.2 * (f r.2 - f r.1) ^ 2 := by
  have hsub2 : 0 < n - 2 := sub_pos.mpr hn
  have hsob := lp_sobolev_of_isoperimetry hb hc hv₀ (by linarith) (p := 2) (by norm_num) hn hiso f
  rw [sobolevCutoff_of_le hsupp, mul_zero, zero_mul, add_zero,
    show n * 2 / (n - 2) = 2 * n / (n - 2) by ring] at hsob
  let p : ℝ := 2 * n / (n - 2)
  let S : ℝ := ∑ x ∈ f.support, |f x| ^ p * weightedDegree b x
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (weightedDegree_nonneg hb x)
  let E : ℝ := ∑' r : X × X, b r.1 r.2 * (f r.2 - f r.1) ^ 2
  have hE_nn : 0 ≤ E := tsum_nonneg fun r : X × X ↦ mul_nonneg (hb.nonneg r.1 r.2) (sq_nonneg _)
  have hE_eq : (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ (2 : ℝ)) = E :=
    tsum_congr fun r ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sub_sq, sub_sq]; ring
  have hexp_p : (n - 2) / (n * 2) = 1 / p := by
    dsimp [p]; field_simp [hsub2.ne', (by linarith : n ≠ 0)]
  rw [hE_eq, hexp_p] at hsob
  have hdiv : S ^ (1 / p) ≤ (2 * (n - 1) / (c * (n - 2))) * E ^ (1 / (2 : ℝ)) := by
    have hmul := (div_le_div_iff_of_pos_right hc).mpr hsob
    calc S ^ (1 / p)
        = (c * S ^ (1 / p)) / c := by field_simp [hc.ne']
      _ ≤ (2 * (n - 1) / (n - 2) * E ^ (1 / (2 : ℝ))) / c := hmul
      _ = (2 * (n - 1) / (c * (n - 2))) * E ^ (1 / (2 : ℝ)) := by field_simp [hc.ne', hsub2.ne']
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hS_nn _) hdiv 2
  have hlhs_sq : (S ^ (1 / p)) ^ 2 = S ^ (2 / p) := by
    rw [← Real.rpow_natCast (S ^ (1 / p)) 2, ← Real.rpow_mul hS_nn]; congr 1; push_cast; ring
  have hrhs_sq : ((2 * (n - 1) / (c * (n - 2))) * E ^ (1 / (2 : ℝ))) ^ 2 =
      (2 * (n - 1) / (c * (n - 2))) ^ 2 * E := by
    rw [mul_pow, ← Real.rpow_natCast (E ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul hE_nn]; norm_num
  rwa [hlhs_sq, hrhs_sq] at hsq

/-- **Global homogeneous $\ell^2$-Sobolev inequality ($v_0 = \infty$)**: for $n > 2$ and
$p = \frac{2 n}{n - 2}$, global subset isoperimetry yields
$\left(\sum_x |f(x)|^p \deg_b(x)\right)^{2/p} \le
\left(\frac{2(n - 1)}{c(n - 2)}\right)^2 \sum_{x, y} b(x, y)(f(y) - f(x))^2$ for all
$f \in C_c(X)$. -/
theorem dirichlet_l2_sobolev_of_global_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c n : ℝ} (hc : 0 < c) (hn : 2 < n)
    (hiso : ∀ Ω : Finset X, c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    (∑ x ∈ f.support, |f x| ^ (2 * n / (n - 2)) * weightedDegree b x) ^
        (2 / (2 * n / (n - 2))) ≤
      (2 * (n - 1) / (c * (n - 2))) ^ 2 *
        ∑' r : X × X, b r.1 r.2 * (f r.2 - f r.1) ^ 2 := by
  let v₀ : ℝ := max (vertexMeasure b f.support) 1
  exact dirichlet_l2_sobolev_of_isoperimetry (v₀ := v₀) hb hc
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hn (fun Ω _ ↦ hiso Ω) (le_max_left _ _)

/-- **From $\ell^p$-Sobolev to $\ell^p$-Dirichlet Poincaré**: if $1 \le p < n$ and a homogeneous
$\ell^p$-Sobolev inequality with constant $C_S$ holds on $C_c(D)$ ($D \subseteq X$ finite,
$q = \frac{n p}{n - p}$), then every $f \in C_c(D)$ satisfies
$\left(\sum_x |f(x)|^p \deg_b(x)\right)^{1/p} \le
C_S\,\mu(D)^{1/n} \left(\sum_{x, y} b(x, y) |f(x) - f(y)|^p\right)^{1/p}$. -/
theorem dirichlet_lp_poincare_of_sobolev {b : X → X → ℝ} (hb : IsGraphWeight b)
    {D : Finset X} {p n C_S : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hsob : ∀ g : X →₀ ℝ, g.support ⊆ D →
      (∑ x ∈ g.support, |g x| ^ (n * p / (n - p)) * weightedDegree b x) ^
          ((n - p) / (n * p)) ≤
        C_S * (∑' r : X × X, b r.1 r.2 * |g r.1 - g r.2| ^ p) ^ (1 / p))
    {f : X →₀ ℝ} (hf : f.support ⊆ D) :
    (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (1 / p) ≤
      C_S * (vertexMeasure b D) ^ (1 / n) *
        (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hn_pos : 0 < n := hp_pos.trans hpn
  have hsub_np : 0 < n - p := sub_pos.mpr hpn
  let r : ℝ := n / (n - p)
  have hr1 : 1 ≤ r := (le_div_iff₀ hsub_np).mpr (by linarith)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have h_sum_p : ∑ x ∈ f.support, |f x| ^ p * weightedDegree b x =
      ∑ x ∈ D, weightedDegree b x * |f x| ^ p := by
    rw [Finset.sum_subset hf (fun x _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul])]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h_sum_q : ∑ x ∈ D, weightedDegree b x * (|f x| ^ p) ^ r =
      ∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * weightedDegree b x := by
    rw [← Finset.sum_subset hf (fun x _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, abs_zero, Real.zero_rpow hp_pos.ne',
        Real.zero_rpow hr_pos.ne', mul_zero])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg (f x)), show p * r = n * p / (n - p) from by dsimp [r]; ring,
      mul_comm]
  have hholder := Real.inner_le_weight_mul_Lp_of_nonneg D hr1
    (fun x ↦ weightedDegree b x) (fun x ↦ |f x| ^ p)
    (fun x ↦ weightedDegree_nonneg hb x) (fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p)
  rw [← h_sum_p, h_sum_q, ← vertexMeasure_def] at hholder
  have hLHS_nn : 0 ≤ ∑ x ∈ f.support, |f x| ^ p * weightedDegree b x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (weightedDegree_nonneg hb x)
  have hQ_nn : 0 ≤ ∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * weightedDegree b x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (weightedDegree_nonneg hb x)
  have hμ_nn : 0 ≤ vertexMeasure b D := vertexMeasure_nonneg hb D
  have hpow := Real.rpow_le_rpow hLHS_nn hholder (one_div_nonneg.mpr hp_pos.le)
  have hrhs_pow : ((vertexMeasure b D) ^ (1 - r⁻¹) *
        (∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * weightedDegree b x) ^ r⁻¹) ^ (1 / p) =
      (vertexMeasure b D) ^ (1 / n) *
        (∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * weightedDegree b x) ^
          ((n - p) / (n * p)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hμ_nn _) (Real.rpow_nonneg hQ_nn _),
      ← Real.rpow_mul hμ_nn, ← Real.rpow_mul hQ_nn]
    congr 2 <;> [ (dsimp [r]; field_simp [hn_pos.ne', hp_pos.ne']; ring);
      (dsimp [r]; field_simp [hn_pos.ne', hp_pos.ne']) ]
  rw [hrhs_pow] at hpow
  calc (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (1 / p)
      ≤ (vertexMeasure b D) ^ (1 / n) *
          (∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * weightedDegree b x) ^
            ((n - p) / (n * p)) := hpow
    _ ≤ (vertexMeasure b D) ^ (1 / n) *
          (C_S * (∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (hsob f hf) (Real.rpow_nonneg hμ_nn _)
    _ = C_S * (vertexMeasure b D) ^ (1 / n) *
          (∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| ^ p) ^ (1 / p) := by ring

/-- **$\ell^p$-Dirichlet Poincaré inequality from local subset isoperimetry**: under local subset
isoperimetry at volume threshold $v_0 > 0$ ($c > 0$, $1 \le p < n$), every finite subset
$D \subseteq X$ with $\mu(D) \le v_0$ and every $f \in C_c(D)$ satisfy
$\left(\sum_x |f(x)|^p \deg_b(x)\right)^{1/p} \le
\frac{p(n - 1)}{c(n - p)}\,\mu(D)^{1/n} \left(\sum_{x, y} b(x, y) |f(x) - f(y)|^p\right)^{1/p}$. -/
theorem dirichlet_lp_poincare_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c v₀ n p : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 1 < n) (hp1 : 1 ≤ p) (hpn : p < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    {D : Finset X} (hD : vertexMeasure b D ≤ v₀)
    {f : X →₀ ℝ} (hf : f.support ⊆ D) :
    (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (1 / p) ≤
      (p * (n - 1) / (c * (n - p))) * (vertexMeasure b D) ^ (1 / n) *
        (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) ^ (1 / p) := by
  refine dirichlet_lp_poincare_of_sobolev hb hp1 hpn (fun g hg ↦ ?_) hf
  have hsob := lp_sobolev_of_isoperimetry hb hc hv₀ hn hp1 hpn hiso g
  rw [sobolevCutoff_of_le ((vertexMeasure_mono hb hg).trans hD), mul_zero, zero_mul, add_zero]
    at hsob
  have hsub_np : n - p ≠ 0 := (sub_pos.mpr hpn).ne'
  calc (∑ x ∈ g.support, |g x| ^ (n * p / (n - p)) * weightedDegree b x) ^ ((n - p) / (n * p))
      = (c * (∑ x ∈ g.support, |g x| ^ (n * p / (n - p)) * weightedDegree b x) ^
          ((n - p) / (n * p))) / c := by field_simp [hc.ne']
    _ ≤ (p * (n - 1) / (n - p) *
          (∑' r : X × X, b r.1 r.2 * |g r.1 - g r.2| ^ p) ^ (1 / p)) / c :=
        (div_le_div_iff_of_pos_right hc).mpr hsob
    _ = (p * (n - 1) / (c * (n - p))) *
          (∑' r : X × X, b r.1 r.2 * |g r.1 - g r.2| ^ p) ^ (1 / p) := by
        field_simp [hc.ne', hsub_np]

/-- **Sharper $\ell^1$-Dirichlet Poincaré inequality from local subset isoperimetry**: at $p = 1$
($n > 1$), `l1_sobolev_of_isoperimetry` improves the constant to $\frac{1}{2 c}$, giving
$\sum_x |f(x)| \deg_b(x) \le \frac{1}{2 c}\,\mu(D)^{1/n} \sum_{x, y} b(x, y) |f(x) - f(y)|$ for
every $D \subseteq X$ with $\mu(D) \le v_0$ and $f \in C_c(D)$. -/
theorem dirichlet_l1_poincare_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c v₀ n : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 1 < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    {D : Finset X} (hD : vertexMeasure b D ≤ v₀)
    {f : X →₀ ℝ} (hf : f.support ⊆ D) :
    ∑ x ∈ f.support, |f x| * weightedDegree b x ≤
      (1 / (2 * c)) * (vertexMeasure b D) ^ (1 / n) *
        ∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| := by
  have hn_pos : 0 < n := lt_trans zero_lt_one hn
  have h1 := dirichlet_lp_poincare_of_sobolev hb (p := 1) (C_S := 1 / (2 * c))
    le_rfl hn (fun g hg ↦ ?_) hf
  · simpa [div_one, Real.rpow_one] using h1
  · have hsob := l1_sobolev_of_isoperimetry hb hc hv₀ hn hiso g
    rw [sobolevCutoff_of_le ((vertexMeasure_mono hb hg).trans hD), mul_zero, zero_mul, add_zero]
      at hsob
    rw [show (n - (1 : ℝ)) / (n * 1) = 1 - 1 / n by field_simp [hn_pos.ne'],
      show n * (1 : ℝ) / (n - 1) = n / (n - 1) by ring]
    simp_rw [div_one, Real.rpow_one]
    calc (∑ x ∈ g.support, |g x| ^ (n / (n - 1)) * weightedDegree b x) ^ (1 - 1 / n)
        = (c * (∑ x ∈ g.support, |g x| ^ (n / (n - 1)) * weightedDegree b x) ^ (1 - 1 / n)) / c :=
          by field_simp [hc.ne']
      _ ≤ (1 / 2 * ∑' q : X × X, b q.1 q.2 * |g q.1 - g q.2|) / c :=
          (div_le_div_iff_of_pos_right hc).mpr hsob
      _ = (1 / (2 * c)) * ∑' r : X × X, b r.1 r.2 * |g r.1 - g r.2| := by field_simp [hc.ne']

end DirichletAndPoincare

/-! ### Complete-Graph $K_3$ Benchmarks -/

section CompleteGraphBenchmarks

private lemma vertexMeasure_completeGraph_fin3 (Ω : Finset (Fin 3)) :
    vertexMeasure (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) Ω = 2 * (Ω.card : ℝ) := by
  rw [vertexMeasure_simpleGraphWeight]
  have hdeg : ∀ x : Fin 3, ((⊤ : SimpleGraph (Fin 3)).degree x : ℝ) = 2 := fun x ↦
    mod_cast (show (⊤ : SimpleGraph (Fin 3)).degree x = 2 by fin_cases x <;> decide)
  rw [Finset.sum_congr rfl fun x _ ↦ hdeg x, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma edgeBoundaryMeasure_completeGraph_fin3 (Ω : Finset (Fin 3)) :
    edgeBoundaryMeasure (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) Ω =
      (Ω.card : ℝ) * (3 - (Ω.card : ℝ)) := by
  rw [edgeBoundaryMeasure_simpleGraphWeight_fintype]
  have hnat :
      ((Ω ×ˢ Ωᶜ).filter fun p : Fin 3 × Fin 3 ↦ (⊤ : SimpleGraph (Fin 3)).Adj p.1 p.2).card =
        Ω.card * (3 - Ω.card) := by fin_cases Ω <;> decide
  have hle3 : Ω.card ≤ 3 := by simpa using Ω.card_le_univ
  rw [hnat, Nat.cast_mul, Nat.cast_sub hle3, Nat.cast_ofNat]

/-- Positive benchmark on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): every finite subset
$\Omega \subseteq \mathrm{Fin}\,3$ with $\mu(\Omega) \le 4$ (i.e. $|\Omega| \le 2$) satisfies the
3-dimensional subset isoperimetric inequality
$\frac{1}{2}\,\mu(\Omega)^{1 - 1/3} \le \sigma(\partial \Omega)$. -/
theorem isoperimetry_completeGraph_fin3 (Ω : Finset (Fin 3))
    (hΩ : vertexMeasure (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) Ω ≤ 4) :
    (1 / 2) * (vertexMeasure (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) Ω) ^
        (1 - 1 / (3 : ℝ)) ≤
      edgeBoundaryMeasure (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) Ω := by
  rw [vertexMeasure_completeGraph_fin3] at hΩ ⊢
  rw [edgeBoundaryMeasure_completeGraph_fin3]
  have hcard_le : Ω.card ≤ 3 := Ω.card_le_univ
  have hcard2 : Ω.card ≤ 2 := by
    by_contra hgt; have h3 : Ω.card = 3 := by omega
    rw [h3] at hΩ; norm_num at hΩ
  interval_cases h : Ω.card
  · norm_num [Real.zero_rpow]
  · norm_num
    linarith [Real.rpow_one (2 : ℝ) ▸ Real.rpow_le_rpow_of_exponent_le (x := 2)
      (y := 2 / 3) (z := 1) (by norm_num) (by norm_num)]
  · norm_num
    linarith [Real.rpow_one (4 : ℝ) ▸ Real.rpow_le_rpow_of_exponent_le (x := 4)
      (y := 2 / 3) (z := 1) (by norm_num) (by norm_num)]

/-- Concrete Dirichlet $\ell^2$-Sobolev benchmark on $K_3$: for $n = 3$ ($p = \frac{2n}{n-2} = 6$,
$c = \frac{1}{2}$, $v_0 = 4$), every $f : \mathrm{Fin}\,3 \to_0 \mathbb{R}$ vanishing at at least
one vertex ($\mu(\mathrm{supp}(f)) \le 4$) satisfies
$\left(\sum_x |f(x)|^6 \deg(x)\right)^{1/3} \le 64 \sum_{x, y} b_{K_3}(x, y)(f(y) - f(x))^2$. -/
theorem dirichlet_l2_sobolev_completeGraph_fin3 (f : Fin 3 →₀ ℝ)
    (hf : vertexMeasure (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) f.support ≤ 4) :
    (∑ x ∈ f.support, |f x| ^ (6 : ℝ) *
        weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x) ^ (1 / (3 : ℝ)) ≤
      64 * ∑' r : Fin 3 × Fin 3,
        simpleGraphWeight (⊤ : SimpleGraph (Fin 3)) r.1 r.2 * (f r.2 - f r.1) ^ 2 := by
  have h := dirichlet_l2_sobolev_of_isoperimetry
    (isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph (Fin 3)))
    (c := 1 / 2) (v₀ := 4) (n := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun Ω hΩ ↦ isoperimetry_completeGraph_fin3 Ω hΩ) hf
  rwa [show (2 : ℝ) * 3 / (3 - 2) = 6 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num,
    show (2 * ((3 : ℝ) - 1) / (1 / 2 * (3 - 2))) ^ 2 = 64 by norm_num] at h

/-- Sharpness benchmark on $K_3$: no homogeneous Sobolev inequality without the `sobolevCutoff`
correction term (or without the Dirichlet small-support restriction $\mu(\mathrm{supp}(f)) \le v_0$)
can hold for arbitrary $f : \mathrm{Fin}\,3 \to_0 \mathbb{R}$, as witnessed by $f \equiv 1$ where
the difference energy vanishes while $\mu(\mathrm{supp}(f)) = 6 > 0$. -/
theorem not_homogeneous_sobolev_completeGraph_fin3 {p : ℝ} (hp : 0 < p) (q C : ℝ) :
    ¬ (∀ f : Fin 3 →₀ ℝ,
      (∑ x ∈ f.support, |f x| ^ q *
          weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x) ^ (1 / q) ≤
        C * (∑' r : Fin 3 × Fin 3,
          simpleGraphWeight (⊤ : SimpleGraph (Fin 3)) r.1 r.2 *
            |f r.1 - f r.2| ^ p) ^ (1 / p)) := by
  intro hall
  let f : Fin 3 →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hf_apply : ∀ x : Fin 3, f x = 1 := fun _ ↦ rfl
  have hf_supp : f.support = Finset.univ := by ext x; simp [hf_apply]
  have hspec := hall f
  have hrhs_zero : (∑' r : Fin 3 × Fin 3,
      simpleGraphWeight (⊤ : SimpleGraph (Fin 3)) r.1 r.2 * |f r.1 - f r.2| ^ p) = 0 := by
    simp [hf_apply, Real.zero_rpow hp.ne']
  have hlhs_eq : ∑ x ∈ f.support, |f x| ^ q *
      weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x = 6 := by
    rw [hf_supp, Finset.sum_congr rfl (fun x _ ↦ by rw [hf_apply, abs_one, Real.one_rpow, one_mul]),
      ← vertexMeasure_def, vertexMeasure_completeGraph_fin3]
    norm_num
  rw [hrhs_zero, Real.zero_rpow (one_div_ne_zero hp.ne'), mul_zero, hlhs_eq] at hspec
  linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (1 / q)]

end CompleteGraphBenchmarks

end WeightedGraph
