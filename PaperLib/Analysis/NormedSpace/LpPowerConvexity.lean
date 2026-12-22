module

public import PaperLib.Analysis.NormedSpace.PowerUniformConvexity
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.NormedSpace.FrechetSmoothness
import TauCeti.Analysis.InnerProductSpace.Clarkson
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Power-Type Uniform Convexity and Fréchet Smoothness of $L^p$, $\ell^p$, and `PiLp`

This module establishes power-type ($r$-)uniform convexity, uniform smoothness, and Fréchet
differentiability of the norm on `MeasureTheory.Lp ℝ p μ`, `lp (fun _ : ι ↦ ℝ) p`, and
`PiLp p (fun _ : ι ↦ ℝ)` across the full reflexive exponent range $1 < p < \infty$, via
Clarkson's inequality for $2 \le p < \infty$ and the sharp Ball--Carlen--Lieb inequality for
$1 < p \le 2$, together with concrete non-vacuity and separation witnesses on `ℝ` and `Fin 2 → ℝ`.

## Main declarations

* `Real.rpow_ballCarlenLieb`: the sharp scalar Ball--Carlen--Lieb inequality
  `(a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2` for `1 < p ≤ 2`.
* `MeasureTheory.Lp.hasMidpointRUniformConvexity`, `MeasureTheory.Lp.isRUniformConvexWith`,
  `MeasureTheory.Lp.hasMidpointRUniformConvexity_two_ballCarlenLieb`,
  `MeasureTheory.Lp.isRUniformConvexWith_two_ballCarlenLieb`,
  `MeasureTheory.Lp.exists_isRUniformConvex`, `MeasureTheory.Lp.isUniformlySmooth`,
  `MeasureTheory.Lp.hasFrechetDiffNorm`.
* `lp.hasMidpointRUniformConvexity`, `lp.isRUniformConvexWith`,
  `lp.hasMidpointRUniformConvexity_two_ballCarlenLieb`,
  `lp.isRUniformConvexWith_two_ballCarlenLieb`, `lp.exists_isRUniformConvex`,
  `lp.isUniformlySmooth`, `lp.hasFrechetDiffNorm`.
* `PiLp.hasMidpointRUniformConvexity`, `PiLp.isRUniformConvexWith`,
  `PiLp.hasMidpointRUniformConvexity_two_ballCarlenLieb`,
  `PiLp.isRUniformConvexWith_two_ballCarlenLieb`, `PiLp.exists_isRUniformConvex`.
* `NormedSpace.isRUniformConvexWith_real_two_two`, `NormedSpace.metricProj_Ici_zero_real`,
  `NormedSpace.hasFrechetDiffNorm_real`, `NormedSpace.not_isRUniformConvex_pi_fin_two`,
  `NormedSpace.not_hasFrechetDiffNorm_pi_fin_two`.

## References

* Arian Bërdëllima, Gabriele Steidl, *On $α$-Firmly Nonexpansive Operators in $r$-Uniformly
  Convex Spaces*, arXiv:2104.05304 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Real Set
open scoped ENNReal Topology

/-! ### Sharp Ball--Carlen--Lieb scalar inequality -/

section BallCarlenLiebScalar

private lemma rpow_sub_two_ge_tangent {p z : ℝ} (_hp1 : 1 < p) (hp2 : p ≤ 2) (hz : 0 < z) :
    1 + (p - 2) * (z - 1) ≤ z ^ (p - 2) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ (p - 2) - 1 - (p - 2) * (t - 1)
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ ((p - 2) * (t ^ (p - 3) - 1)) t := by
    intro t (ht : 0 < t)
    have h1 := Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl ht.ne')
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + (p - 2) * (s - 1)) (p - 2) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (p - 2) |>.const_add 1
    have hsub := h1.sub h2
    have hfun : (fun s : ℝ ↦ s ^ (p - 2)) - (fun s : ℝ ↦ 1 + (p - 2) * (s - 1)) = φ := by
      ext s; dsimp [φ]; ring
    rw [hfun] at hsub
    convert hsub using 1
    rw [show p - 2 - 1 = p - 3 by ring]; ring
  have hφ1 : φ 1 = 0 := by simp [φ]
  rcases le_total z 1 with hz1 | hz1
  · have hanti : AntitoneOn φ (Set.Icc z 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ (p - 2) * (t ^ (p - 3) - 1)) (convex_Icc z 1) ?_ ?_ ?_
      · exact (continuousOn_id.rpow_const
          (fun t (ht : t ∈ Set.Icc z 1) ↦ Or.inl (lt_of_lt_of_le hz ht.1).ne')).sub
          (by fun_prop) |>.sub (by fun_prop)
      · intro t ht
        exact (hφ_deriv t (lt_of_lt_of_le hz (interior_subset ht).1)).hasDerivWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc z 1 := interior_subset ht
        have hrpow : 1 ≤ t ^ (p - 3) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_of_lt_of_le hz ht_mem.1) ht_mem.2
            (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hrpow)
    linarith [hanti ⟨le_rfl, hz1⟩ ⟨hz1, le_rfl⟩ hz1]
  · have hmono : MonotoneOn φ (Set.Icc 1 z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦ (p - 2) * (t ^ (p - 3) - 1)) (convex_Icc 1 z) ?_ ?_ ?_
      · exact (continuousOn_id.rpow_const
          (fun t (ht : t ∈ Set.Icc 1 z) ↦ Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')).sub
          (by fun_prop) |>.sub (by fun_prop)
      · intro t ht
        exact (hφ_deriv t (lt_of_lt_of_le zero_lt_one (interior_subset ht).1)).hasDerivWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc 1 z := interior_subset ht
        have hrpow : t ^ (p - 3) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ht_mem.1 (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hrpow)
    linarith [hmono ⟨le_rfl, hz1⟩ ⟨hz1, le_rfl⟩ hz1]

private lemma scalar_ballCarlenLieb_unit {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + (p - 1) * t ^ 2) ^ (p / 2) ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  have h1pt_ge : 1 ≤ 1 + (p - 1) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hconc : (1 + (p - 1) * t ^ 2) ^ (p / 2) ≤ 1 + p / 2 * ((p - 1) * t ^ 2) := by
    let g : ℝ → ℝ := fun u ↦ 1 + p / 2 * (u - 1) - u ^ (p / 2)
    have hg_mono : MonotoneOn g (Set.Icc 1 (1 + (p - 1) * t ^ 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun u ↦ p / 2 * (1 - u ^ (p / 2 - 1)))
        (convex_Icc 1 (1 + (p - 1) * t ^ 2)) ?_ ?_ ?_
      · exact ((continuousOn_id.sub continuousOn_const).const_mul (p / 2) |>.const_add 1).sub
          (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by positivity)))
      · intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (interior_subset hu).1
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + p / 2 * (s - 1)) (p / 2 * 1) u := by
          simpa using ((hasDerivAt_id u).sub_const 1).const_mul (p / 2) |>.const_add 1
        have hsub := h1.sub (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hu_pos.ne'))
        exact (by convert hsub.hasDerivWithinAt using 1; ring)
      · intro u hu
        have hu_mem : u ∈ Set.Icc 1 (1 + (p - 1) * t ^ 2) := interior_subset hu
        have hrpow : u ^ (p / 2 - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hu_mem.1 (by linarith)
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hrpow)
    have hle := hg_mono ⟨le_rfl, h1pt_ge⟩ ⟨h1pt_ge, le_rfl⟩ h1pt_ge
    dsimp [g] at hle
    linarith [show (1 : ℝ) ^ (p / 2) = 1 from Real.one_rpow _]
  have hpoly : 1 + p * (p - 1) / 2 * t ^ 2 ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 := by
    let ψ : ℝ → ℝ := fun s ↦ ((1 + s) ^ p + (1 - s) ^ p) / 2 - 1 - p * (p - 1) / 2 * s ^ 2
    let ψ' : ℝ → ℝ := fun s ↦ p / 2 * ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) - p * (p - 1) * s
    have hψ_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := by
      intro s hs
      have h1p : 0 < 1 + s := by linarith [hs.1]
      have h1m : 0 < 1 - s := by linarith [hs.2]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) (p * (1 + s) ^ (p - 1)) s := by
        have hc := (Real.hasDerivAt_rpow_const (p := p) (Or.inl h1p.ne')).comp s
          ((hasDerivAt_id s).const_add 1)
        exact hc.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ p) (-p * (1 - s) ^ (p - 1)) s := by
        have hc := (Real.hasDerivAt_rpow_const (p := p) (Or.inl h1m.ne')).comp s
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
        exact hc.congr_deriv (by ring)
      have hd3 : HasDerivAt (fun u : ℝ ↦ 1 + p * (p - 1) / 2 * u ^ 2) (p * (p - 1) * s) s := by
        have hid : HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id s
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s :=
          ((hid.mul hid).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ sq u)).congr_deriv
            (by ring)
        exact ((hsq.const_mul (p * (p - 1) / 2)).const_add 1).congr_deriv (by ring)
      have hcomb := ((hd1.add hd2).div_const 2).sub hd3
      exact (hcomb.congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by dsimp [ψ]; ring)).congr_deriv
        (by dsimp [ψ']; ring)
    have hψ'_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt ψ' (p * (p - 1) / 2 * ((1 + s) ^ (p - 2) + (1 - s) ^ (p - 2) - 2)) s := by
      intro s hs
      have h1p : 0 < 1 + s := by linarith [hs.1]
      have h1m : 0 < 1 - s := by linarith [hs.2]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (p - 1)) ((p - 1) * (1 + s) ^ (p - 2)) s := by
        have hc := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl h1p.ne')).comp s
          ((hasDerivAt_id s).const_add 1)
        exact hc.congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (p - 1)) (-(p - 1) * (1 - s) ^ (p - 2)) s := by
        have hc := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl h1m.ne')).comp s
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
        exact hc.congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
      have hd3 : HasDerivAt (fun u : ℝ ↦ p * (p - 1) * u) (p * (p - 1)) s := by
        simpa using (hasDerivAt_id s).const_mul (p * (p - 1))
      exact (((hd1.sub hd2).const_mul (p / 2)).sub hd3).congr_deriv (by ring)
    have hψ'_nonneg : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ ψ' s := by
      intro s hs
      have hmono : MonotoneOn ψ' (Set.Icc 0 s) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun u ↦ p * (p - 1) / 2 * ((1 + u) ^ (p - 2) + (1 - u) ^ (p - 2) - 2))
          (convex_Icc 0 s) ?_ ?_ ?_
        · exact (((continuous_const.add continuous_id).rpow_const
              fun _ ↦ Or.inr (by linarith)).sub
            ((continuous_const.sub continuous_id).rpow_const
              fun _ ↦ Or.inr (by linarith))).const_mul
              (p / 2) |>.sub (continuous_const.mul continuous_id) |>.continuousOn
        · intro u hu
          have hu_sub : u ∈ Set.Icc 0 s := interior_subset hu
          have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu_sub.1, lt_of_le_of_lt hu_sub.2 hs.2⟩
          exact (hψ'_deriv u hu_mem).hasDerivWithinAt
        · intro u hu
          have hu_mem : u ∈ Set.Icc 0 s := interior_subset hu
          have hu_lt1 : u < 1 := lt_of_le_of_lt hu_mem.2 hs.2
          have h1p := rpow_sub_two_ge_tangent hp1 hp2 (by linarith [hu_mem.1] : 0 < 1 + u)
          have h1m := rpow_sub_two_ge_tangent hp1 hp2 (by linarith [hu_lt1] : 0 < 1 - u)
          exact mul_nonneg (by positivity) (by linarith)
      simpa [ψ'] using hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hψ_cont : Continuous ψ := by
      have h1 : Continuous (fun u : ℝ ↦ (1 + u) ^ p) :=
        (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hp0.le
      have h2 : Continuous (fun u : ℝ ↦ (1 - u) ^ p) :=
        (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp0.le
      exact (((h1.add h2).div_const 2).sub continuous_const).sub
        (continuous_const.mul (continuous_pow 2))
    have hψ_on_Ico : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ ψ s := by
      intro s hs
      have hmono : MonotoneOn ψ (Set.Icc 0 s) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ψ')
          (convex_Icc 0 s) hψ_cont.continuousOn ?_ ?_
        · intro u hu
          have hu_sub : u ∈ Set.Icc 0 s := interior_subset hu
          have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu_sub.1, lt_of_le_of_lt hu_sub.2 hs.2⟩
          exact (hψ_deriv u hu_mem).hasDerivWithinAt
        · intro u hu
          have hu_mem : u ∈ Set.Icc 0 s := interior_subset hu
          exact hψ'_nonneg u ⟨hu_mem.1, lt_of_le_of_lt hu_mem.2 hs.2⟩
      simpa [ψ] using hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    rcases ht1.lt_or_eq with ht_lt | rfl
    · have := hψ_on_Ico t ⟨ht0, ht_lt⟩
      dsimp [ψ] at this; linarith
    · have hlim : Tendsto ψ (𝓝[<] 1) (𝓝 (ψ 1)) :=
        (hψ_cont.tendsto 1).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ ψ s := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
        exact hψ_on_Ico s ⟨hs.1.le, hs.2⟩
      have h1_nonneg : 0 ≤ ψ 1 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
      dsimp [ψ] at h1_nonneg; linarith
  have heq : p / 2 * ((p - 1) * t ^ 2) = p * (p - 1) / 2 * t ^ 2 := by ring
  linarith [hconc, hpoly]

/-- **Scalar sharp Ball--Carlen--Lieb inequality**: for `1 < p ≤ 2` and all `a b : ℝ`,
`(a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2`. -/
theorem Real.rpow_ballCarlenLieb {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : ℝ) :
    (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  have hsub : |a| ^ 2 + (p - 1) * |b| ^ 2 = a ^ 2 + (p - 1) * b ^ 2 := by simp [sq_abs]
  have hrhs_ge : (|(|a| + |b|)| ^ p + |(|a| - |b|)| ^ p) / 2 ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
    have hmax : max |a + b| |a - b| = |a| + |b| := by
      rcases le_total 0 (a * b) with hab | hab
      · have heq : |a + b| = |a| + |b| := by
          rcases mul_nonneg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
          · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]; ring
        exact le_antisymm (max_le (abs_add_le a b) (abs_sub a b)) (heq ▸ le_max_left _ _)
      · have heq : |a - b| = |a| + |b| := by
          have hmul : 0 ≤ a * (-b) := by nlinarith
          rcases mul_nonneg_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [sub_eq_add_neg, abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha,
              ← abs_neg b, abs_of_nonneg hb]
          · rw [sub_eq_add_neg, abs_of_nonpos (add_nonpos ha hb), abs_of_nonpos ha,
              ← abs_neg b, abs_of_nonpos hb]; ring
        exact le_antisymm (max_le (abs_add_le a b) (abs_sub a b)) (heq ▸ le_max_right _ _)
    have hmin_le : |(|a| - |b|)| ≤ min |a + b| |a - b| := by
      refine abs_le.mpr ⟨?_, le_min ?_ ?_⟩
      · rw [neg_le_sub_iff_le_add]
        have hb1 : |b| ≤ |a + b| + |a| := by simpa using abs_add_le (a + b) (-a)
        have hb2 : |b| ≤ |a - b| + |a| := by simpa [abs_sub_comm] using abs_add_le (b - a) a
        have hmin_add : |b| - |a| ≤ min |a + b| |a - b| :=
          le_min (sub_le_iff_le_add.mpr hb1) (sub_le_iff_le_add.mpr hb2)
        linarith
      · linarith [show |a| ≤ |a + b| + |b| by simpa using abs_add_le (a + b) (-b)]
      · linarith [show |a| ≤ |a - b| + |b| by simpa using abs_add_le (a - b) b]
    have h1 : |(|a| + |b|)| ^ p = (max |a + b| |a - b|) ^ p := by
      rw [hmax, abs_of_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b))]
    have h2 : |(|a| - |b|)| ^ p ≤ (min |a + b| |a - b|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hmin_le hp0.le
    have h3 : (max |a + b| |a - b|) ^ p + (min |a + b| |a - b|) ^ p =
        |a + b| ^ p + |a - b| ^ p := by
      rcases le_total |a + b| |a - b| with h | h
      · rw [max_eq_right h, min_eq_left h, add_comm]
      · rw [max_eq_left h, min_eq_right h]
    linarith
  suffices hpos : ∀ x y : ℝ, (|x| ^ 2 + (p - 1) * |y| ^ 2) ^ (p / 2) ≤
      (|(|x| + |y|)| ^ p + |(|x| - |y|)| ^ p) / 2 by
    rw [← hsub]; exact (hpos a b).trans hrhs_ge
  intro x y
  wlog hba : |y| ≤ |x| generalizing x y
  · have hab : |x| ≤ |y| := le_of_not_ge hba
    have hswap := this y x hab
    have hsym1 : (|x| ^ 2 + (p - 1) * |y| ^ 2) ^ (p / 2) ≤
        (|y| ^ 2 + (p - 1) * |x| ^ 2) ^ (p / 2) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have hsq : |x| ^ 2 ≤ |y| ^ 2 := by nlinarith [abs_nonneg x, abs_nonneg y]
      nlinarith
    rw [add_comm |y| |x|, abs_sub_comm |y| |x|] at hswap
    exact hsym1.trans hswap
  rcases eq_or_lt_of_le (abs_nonneg x) with ha0 | ha_pos
  · have hb0 : |y| = 0 := le_antisymm (hba.trans ha0.symm.le) (abs_nonneg y)
    rw [← ha0, hb0]; simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by positivity : p / 2 ≠ 0)]
  · let t : ℝ := |y| / |x|
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg y) ha_pos.le
    have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr hba
    have hu := scalar_ballCarlenLieb_unit hp1 hp2 ht0 ht1
    have hmul := mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos ha_pos p).le
    have hlhs : |x| ^ p * (1 + (p - 1) * t ^ 2) ^ (p / 2) =
        (|x| ^ 2 + (p - 1) * |y| ^ 2) ^ (p / 2) := by
      have hap : |x| ^ p = (|x| ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; congr 1; ring
      rw [hap, ← Real.mul_rpow (sq_nonneg _) (by positivity)]
      congr 1; dsimp [t]; field_simp [ha_pos.ne']
    have hrhs : |x| ^ p * (((1 + t) ^ p + (1 - t) ^ p) / 2) =
        (|(|x| + |y|)| ^ p + |(|x| - |y|)| ^ p) / 2 := by
      have h1 : |x| * (1 + t) = |(|x| + |y|)| := by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))]
        dsimp [t]; field_simp [ha_pos.ne']
      have h2 : |x| * (1 - t) = |(|x| - |y|)| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        dsimp [t]; field_simp [ha_pos.ne']
      rw [mul_div_assoc', mul_add, ← Real.mul_rpow ha_pos.le (by linarith),
        ← Real.mul_rpow ha_pos.le (by linarith [ht1]), h1, h2]
    rwa [hlhs, hrhs] at hmul

private lemma two_term_holder_le_rpow {θ A B u v : ℝ} (hθ : 1 ≤ θ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A ^ (θ - 1) * u + B ^ (θ - 1) * v ≤
      (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * (u ^ θ + v ^ θ) ^ θ⁻¹ := by
  have hθ₀ : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  rcases eq_or_lt_of_le hθ with rfl | hθ_lt
  · simp
  · have hpq : θ.HolderConjugate (θ / (θ - 1)) := Real.HolderConjugate.conjExponent hθ_lt
    have hinv_sub : (θ / (θ - 1))⁻¹ = 1 - θ⁻¹ := by
      field_simp [hθ₀.ne', (sub_ne_zero.mpr hθ_lt.ne')]
    have hq_eq : (θ - 1) * (θ / (θ - 1)) = θ := mul_div_cancel₀ θ (sub_ne_zero.mpr hθ_lt.ne')
    have hy := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 2))
      (f := ![u, v]) (g := ![A ^ (θ - 1), B ^ (θ - 1)]) hpq
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_nonneg hu, abs_of_nonneg hv,
      abs_of_nonneg (Real.rpow_nonneg hA (θ - 1)),
      abs_of_nonneg (Real.rpow_nonneg hB (θ - 1)),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB, hq_eq, one_div] at hy
    rw [hinv_sub, mul_comm] at hy
    simpa [mul_comm] using hy

private lemma ballCarlenLieb_finish_real {q A B S_f S_g u_norm v_norm : ℝ}
    (hq0 : 0 < q) (hq2 : q ≤ 2) (hq_sub : 0 < q - 1)
    (hu0 : 0 ≤ u_norm) (hv0 : 0 ≤ v_norm) (hf0 : 0 ≤ S_f) (hg0 : 0 ≤ S_g)
    (hA_def : A = u_norm ^ q) (hB_def : B = (q - 1) ^ (q / 2) * v_norm ^ q)
    (hmain : (A ^ (2 / q) + B ^ (2 / q)) ^ (2 / q)⁻¹ ≤ (S_f ^ q + S_g ^ q) / 2) :
    u_norm ^ 2 + (q - 1) * v_norm ^ 2 ≤ (S_f ^ 2 + S_g ^ 2) / 2 := by
  let θ : ℝ := 2 / q
  have hθ_ge : 1 ≤ θ := (one_le_div hq0).mpr hq2
  have hpow_AB : (u_norm ^ 2 + (q - 1) * v_norm ^ 2) ^ (q / 2) =
      (A ^ θ + B ^ θ) ^ θ⁻¹ := by
    have hA_θ : A ^ θ = u_norm ^ 2 := by
      rw [hA_def]; dsimp [θ]
      rw [← Real.rpow_mul hu0, mul_div_cancel₀ 2 hq0.ne', Real.rpow_two]
    have hB_θ : B ^ θ = (q - 1) * v_norm ^ 2 := by
      rw [hB_def]; dsimp [θ]
      rw [Real.mul_rpow (Real.rpow_nonneg hq_sub.le _) (Real.rpow_nonneg hv0 _),
        ← Real.rpow_mul hq_sub.le, ← Real.rpow_mul hv0,
        show q / 2 * (2 / q) = 1 by field_simp [hq0.ne'],
        mul_div_cancel₀ 2 hq0.ne', Real.rpow_one, Real.rpow_two]
    rw [hA_θ, hB_θ, show θ⁻¹ = q / 2 by dsimp [θ]; rw [inv_div]]
  have hpow_le : (u_norm ^ 2 + (q - 1) * v_norm ^ 2) ^ (q / 2) ≤ (S_f ^ q + S_g ^ q) / 2 :=
    hpow_AB.symm ▸ hmain
  have h1 : u_norm ^ 2 + (q - 1) * v_norm ^ 2 ≤ ((S_f ^ q + S_g ^ q) / 2) ^ θ := by
    have hinv := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : 0 ≤ θ)
    rwa [← Real.rpow_mul (by positivity), show q / 2 * θ = 1 by dsimp [θ]; field_simp [hq0.ne'],
      Real.rpow_one] at hinv
  have h2 : ((S_f ^ q + S_g ^ q) / 2) ^ θ ≤ (S_f ^ 2 + S_g ^ 2) / 2 := by
    have hconv := (convexOn_rpow hθ_ge).2 (Set.mem_Ici.mpr (Real.rpow_nonneg hf0 q))
      (Set.mem_Ici.mpr (Real.rpow_nonneg hg0 q))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hf2 : (S_f ^ q) ^ θ = S_f ^ 2 := by
      dsimp [θ]; rw [← Real.rpow_mul hf0, mul_div_cancel₀ 2 hq0.ne', Real.rpow_two]
    have hg2 : (S_g ^ q) ^ θ = S_g ^ 2 := by
      dsimp [θ]; rw [← Real.rpow_mul hg0, mul_div_cancel₀ 2 hq0.ne', Real.rpow_two]
    rw [hf2, hg2] at hconv
    have hleft : (S_f ^ q + S_g ^ q) / 2 = 1 / 2 * S_f ^ q + 1 / 2 * S_g ^ q := by ring
    have hright : (S_f ^ 2 + S_g ^ 2) / 2 = 1 / 2 * S_f ^ 2 + 1 / 2 * S_g ^ 2 := by ring
    rw [hleft, hright]
    exact hconv
  exact h1.trans h2

private lemma rpow_sub_one_mul_self_add {θ A B : ℝ} (hθ0 : 0 < θ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    A ^ (θ - 1) * A + B ^ (θ - 1) * B = A ^ θ + B ^ θ := by
  have hterm (X : ℝ) (hX : 0 ≤ X) : X ^ (θ - 1) * X = X ^ θ := by
    rcases eq_or_lt_of_le hX with rfl | hXp
    · rw [mul_zero, Real.zero_rpow hθ0.ne']
    · rw [mul_comm, ← Real.rpow_one_add' hXp.le (by linarith : 1 + (θ - 1) ≠ 0), add_sub_cancel]
  rw [hterm A hA0, hterm B hB0]

private lemma ballCarlenLieb_pointwise_holder {q A B fx gx ux vx : ℝ}
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hS_pos : 0 < A ^ (2 / q) + B ^ (2 / q))
    (hux : ux = (fx + gx) / 2) (hvx : vx = (fx - gx) / 2) :
    A ^ (2 / q - 1) * |ux| ^ q + B ^ (2 / q - 1) * ((q - 1) ^ (q / 2) * |vx| ^ q) ≤
      (A ^ (2 / q) + B ^ (2 / q)) ^ (1 - (2 / q)⁻¹) * ((|fx| ^ q + |gx| ^ q) / 2) := by
  have hq0 : 0 < q := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  let θ : ℝ := 2 / q
  have hθ_ge : 1 ≤ θ := (one_le_div hq0).mpr hq2
  have hhold := two_term_holder_le_rpow hθ_ge hA0 hB0 (by positivity : 0 ≤ |ux| ^ q)
    (by positivity : 0 ≤ (q - 1) ^ (q / 2) * |vx| ^ q)
  have hinner : ((|ux| ^ q) ^ θ + ((q - 1) ^ (q / 2) * |vx| ^ q) ^ θ) ^ θ⁻¹ ≤
      (|fx| ^ q + |gx| ^ q) / 2 := by
    have h1 : (|ux| ^ q) ^ θ = ux ^ 2 := by
      rw [← Real.rpow_mul (abs_nonneg _), show q * θ = 2 by dsimp [θ]; field_simp [hq0.ne'],
        Real.rpow_two, sq_abs]
    have h2 : ((q - 1) ^ (q / 2) * |vx| ^ q) ^ θ = (q - 1) * vx ^ 2 := by
      rw [Real.mul_rpow (Real.rpow_nonneg hq_sub.le _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul hq_sub.le, ← Real.rpow_mul (abs_nonneg _),
        show q / 2 * θ = 1 by dsimp [θ]; field_simp [hq0.ne'],
        show q * θ = 2 by dsimp [θ]; field_simp [hq0.ne'],
        Real.rpow_one, Real.rpow_two, sq_abs]
    rw [h1, h2, hux, hvx, show θ⁻¹ = q / 2 by dsimp [θ]; rw [inv_div]]
    have hbcl := Real.rpow_ballCarlenLieb hq1 hq2 ((fx + gx) / 2) ((fx - gx) / 2)
    have hsum1 : (fx + gx) / 2 + (fx - gx) / 2 = fx := by ring
    have hsum2 : (fx + gx) / 2 - (fx - gx) / 2 = gx := by ring
    rwa [hsum1, hsum2] at hbcl
  exact hhold.trans (mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hS_pos.le _))

private lemma exists_isRUniformConvex_of_split (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (_hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hle : p ≤ 2 → NormedSpace.IsRUniformConvexWith E 2 (2 * (p.toReal - 1)))
    (hge : 2 ≤ p → NormedSpace.IsRUniformConvexWith E p.toReal (4 / 2 ^ p.toReal)) :
    NormedSpace.IsRUniformConvex E (max 2 p.toReal) := by
  rcases le_or_gt p 2 with hp2 | hp2
  · have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
    rw [max_eq_left hq2]; exact ⟨_, hle hp2⟩
  · have hq2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2.le
    rw [max_eq_right hq2]; exact ⟨_, hge hp2.le⟩

end BallCarlenLiebScalar

/-! ### Realizations on `MeasureTheory.Lp`, `lp`, and `PiLp` -/

namespace MeasureTheory.Lp

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- For `2 ≤ p < ∞`, `MeasureTheory.Lp ℝ p μ` satisfies two-point midpoint $p$-uniform
convexity with constant `K = 1` (by Clarkson's inequality). -/
theorem hasMidpointRUniformConvexity {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.HasMidpointRUniformConvexity (Lp ℝ p μ) p.toReal 1 := by
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  refine ⟨hq, one_pos, fun f g ↦ ?_⟩
  have hcl := norm_add_rpow_add_norm_sub_rpow_le (E := ℝ) (μ := μ) hp hp_top f g
  have hpow : (2 : ℝ) ^ p.toReal = 2 * (2 : ℝ) ^ (p.toReal - 1) := by
    calc (2 : ℝ) ^ p.toReal = (2 : ℝ) ^ (1 + (p.toReal - 1)) := by ring_nf
      _ = 2 ^ (1 : ℝ) * 2 ^ (p.toReal - 1) := Real.rpow_add zero_lt_two 1 (p.toReal - 1)
      _ = 2 * 2 ^ (p.toReal - 1) := by rw [Real.rpow_one]
  have hmid : ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p.toReal = ‖f + g‖ ^ p.toReal / (2 : ℝ) ^ p.toReal := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity)
      (norm_nonneg _), Real.inv_rpow zero_le_two, div_eq_inv_mul, mul_comm]
  have hmul : (2 * (1 : ℝ))⁻¹ ^ p.toReal = ((2 : ℝ) ^ p.toReal)⁻¹ := by
    rw [mul_one, Real.inv_rpow zero_le_two]
  rw [hmid, hmul, div_eq_mul_inv (‖f + g‖ ^ p.toReal), mul_comm (‖f + g‖ ^ p.toReal),
    ← mul_add, ← div_eq_inv_mul, div_le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _) zero_lt_two,
    hpow]
  linarith

/-- For `2 ≤ p < ∞`, `MeasureTheory.Lp ℝ p μ` is $p$-uniformly convex with constant
`4 / 2 ^ p.toReal` (and sharp constant `2` at `p = 2`). -/
theorem isRUniformConvexWith {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.IsRUniformConvexWith (Lp ℝ p μ) p.toReal (4 / 2 ^ p.toReal) := by
  simpa using (hasMidpointRUniformConvexity (μ := μ) hp hp_top).isRUniformConvexWith

/-- For `1 < p ≤ 2`, `MeasureTheory.Lp ℝ p μ` satisfies two-point midpoint $2$-uniform convexity
with the sharp Ball--Carlen--Lieb constant `K = (√(p.toReal - 1))⁻¹`. -/
theorem hasMidpointRUniformConvexity_two_ballCarlenLieb {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.HasMidpointRUniformConvexity (Lp ℝ p μ) 2 (√(p.toReal - 1))⁻¹ := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  set q : ℝ := p.toReal
  have hq0 : 0 < q := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  refine ⟨le_rfl, inv_pos.mpr (Real.sqrt_pos.mpr hq_sub), fun f g ↦ ?_⟩
  let u : Lp ℝ p μ := (2 : ℝ)⁻¹ • (f + g)
  let v : Lp ℝ p μ := (2 : ℝ)⁻¹ • (f - g)
  have hcoeff : (2 * (√(q - 1))⁻¹)⁻¹ ^ (2 : ℝ) * ‖f - g‖ ^ (2 : ℝ) = (q - 1) * ‖v‖ ^ 2 := by
    have hv_norm : ‖v‖ = ‖f - g‖ / 2 := by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    rw [Real.rpow_two, Real.rpow_two, hv_norm, mul_inv, inv_inv, mul_pow,
      Real.sq_sqrt hq_sub.le]
    ring
  rw [Real.rpow_two, hcoeff, Real.rpow_two ‖f‖, Real.rpow_two ‖g‖]
  have hint (h : Lp ℝ p μ) : Integrable (fun x ↦ |h x| ^ q) μ := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp h).integrable_norm_rpow hp0 hp_top
  have hnorm (h : Lp ℝ p μ) : ‖h‖ ^ q = ∫ x, |h x| ^ q ∂μ := by
    simpa only [Real.norm_eq_abs] using (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top h).symm
  let A : ℝ := ‖u‖ ^ q
  let B : ℝ := (q - 1) ^ (q / 2) * ‖v‖ ^ q
  have hA0 : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hq_sub.le _) (Real.rpow_nonneg (norm_nonneg _) _)
  let θ : ℝ := 2 / q
  refine ballCarlenLieb_finish_real hq0 hq2 hq_sub (norm_nonneg u) (norm_nonneg v)
    (norm_nonneg f) (norm_nonneg g) rfl rfl ?_
  rcases eq_or_lt_of_le (add_nonneg (Real.rpow_nonneg hA0 θ) (Real.rpow_nonneg hB0 θ)) with
      hS0 | hS_pos
  · rw [show A ^ (2 / q) + B ^ (2 / q) = 0 from hS0.symm,
      Real.zero_rpow (by positivity : (2 / q)⁻¹ ≠ 0)]
    exact div_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) zero_le_two
  · have hint_lhs : Integrable (fun x ↦ A ^ (θ - 1) * |u x| ^ q +
        B ^ (θ - 1) * ((q - 1) ^ (q / 2) * |v x| ^ q)) μ :=
      ((hint u).const_mul _).add (((hint v).const_mul _).const_mul _)
    have hint_rhs : Integrable (fun x ↦ (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) *
        ((|f x| ^ q + |g x| ^ q) / 2)) μ :=
      (((hint f).add (hint g)).div_const 2).const_mul _
    have h_ae : ∀ᵐ x ∂μ,
        A ^ (θ - 1) * |u x| ^ q + B ^ (θ - 1) * ((q - 1) ^ (q / 2) * |v x| ^ q) ≤
          (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * ((|f x| ^ q + |g x| ^ q) / 2) := by
      filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (f + g), Lp.coeFn_add f g,
        Lp.coeFn_smul (2 : ℝ)⁻¹ (f - g), Lp.coeFn_sub f g] with x hu1 hu2 hv1 hv2
      exact ballCarlenLieb_pointwise_holder hq1 hq2 hA0 hB0 hS_pos
        (by dsimp [u]; rw [hu1, Pi.smul_apply, hu2, Pi.add_apply, smul_eq_mul]; ring)
        (by dsimp [v]; rw [hv1, Pi.smul_apply, hv2, Pi.sub_apply, smul_eq_mul]; ring)
    have hint_mono := integral_mono_ae hint_lhs hint_rhs h_ae
    have hint_l : ∫ x, (A ^ (θ - 1) * |u x| ^ q +
        B ^ (θ - 1) * ((q - 1) ^ (q / 2) * |v x| ^ q)) ∂μ = A ^ θ + B ^ θ := by
      rw [integral_add ((hint u).const_mul _) (((hint v).const_mul _).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, ← hnorm u, ← hnorm v]
      exact rpow_sub_one_mul_self_add (by positivity) hA0 hB0
    have hint_r : ∫ x, (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * ((|f x| ^ q + |g x| ^ q) / 2) ∂μ =
        (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * ((‖f‖ ^ q + ‖g‖ ^ q) / 2) := by
      rw [integral_const_mul, integral_div, integral_add (hint f) (hint g), ← hnorm f, ← hnorm g]
    rw [hint_l, hint_r] at hint_mono
    have hsplit : (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * (A ^ θ + B ^ θ) ^ θ⁻¹ = A ^ θ + B ^ θ := by
      rw [← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
    have hmul' : (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * (A ^ θ + B ^ θ) ^ θ⁻¹ ≤
        (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * ((‖f‖ ^ q + ‖g‖ ^ q) / 2) := by
      rwa [hsplit]
    exact le_of_mul_le_mul_left hmul' (Real.rpow_pos_of_pos hS_pos _)

/-- **Sharp Ball--Carlen--Lieb global $2$-uniform convexity** on `MeasureTheory.Lp ℝ p μ` for
`1 < p ≤ 2` with constant `2 * (p.toReal - 1)`. -/
theorem isRUniformConvexWith_two_ballCarlenLieb {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.IsRUniformConvexWith (Lp ℝ p μ) 2 (2 * (p.toReal - 1)) := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hmid :=
    (hasMidpointRUniformConvexity_two_ballCarlenLieb (μ := μ) hp1 hp2).isRUniformConvexWith_two
  have hconst : 8 / (2 * (√(p.toReal - 1))⁻¹) ^ 2 = 2 * (p.toReal - 1) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith)]
    field_simp [(by linarith : p.toReal - 1 ≠ 0)]; ring
  rwa [hconst] at hmid

/-- For every `1 < p < ∞`, `MeasureTheory.Lp ℝ p μ` is `max 2 p.toReal`-uniformly convex. -/
theorem exists_isRUniformConvex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsRUniformConvex (Lp ℝ p μ) (max 2 p.toReal) :=
  exists_isRUniformConvex_of_split (Lp ℝ p μ) hp1 hp_top
    (fun hp2 ↦ isRUniformConvexWith_two_ballCarlenLieb hp1 hp2)
    (fun hp2 ↦ isRUniformConvexWith hp2 hp_top)

/-- For `1 < p < ∞` and a σ-finite measure `μ`, `MeasureTheory.Lp ℝ p μ` is uniformly smooth. -/
theorem isUniformlySmooth [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsUniformlySmooth (Lp ℝ p μ) := by
  let q : ℝ≥0∞ := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have : UniformConvexSpace (Lp ℝ q μ) := uniformConvexSpace (E := ℝ) (μ := μ) hq1 hq_top
  let e : Lp ℝ q μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p μ) := dualEquiv ℝ μ q p hp_top
  have : UniformConvexSpace (StrongDual ℝ (Lp ℝ p μ)) := by
    rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
    intro ε hε; rw [← e.modulusOfConvexity_eq ε]
    exact TauCeti.modulusOfConvexity_pos (Lp ℝ q μ) hε
  exact (NormedSpace.isUniformlySmooth_iff_uniformConvexSpace_strongDual
    (𝕜 := ℝ) (E := Lp ℝ p μ)).mpr inferInstance

/-- For `1 < p < ∞` and a σ-finite measure `μ`, `MeasureTheory.Lp ℝ p μ` has a Fréchet
differentiable norm away from `0`. -/
theorem hasFrechetDiffNorm [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.HasFrechetDiffNorm (Lp ℝ p μ) := by
  have := isUniformlySmooth (μ := μ) hp1 hp_top
  infer_instance

end MeasureTheory.Lp

namespace lp

section SequenceLp

variable {ι : Type*}

private lemma norm_rpow_eq_tsum_abs {p : ℝ≥0∞} {f : lp (fun _ : ι ↦ ℝ) p}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    ‖f‖ ^ p.toReal = ∑' i, |f i| ^ p.toReal := by
  simpa only [Real.norm_eq_abs] using lp.norm_rpow_eq_tsum (ENNReal.toReal_pos hp0 hp_top) f

/-- For `2 ≤ p < ∞`, `lp (fun _ : ι ↦ ℝ) p` satisfies two-point midpoint $p$-uniform convexity
with constant `K = 1`. -/
theorem hasMidpointRUniformConvexity {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.HasMidpointRUniformConvexity (lp (fun _ : ι ↦ ℝ) p) p.toReal 1 := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq₀ : 0 < p.toReal := by linarith
  refine ⟨hq, one_pos, fun f g ↦ ?_⟩
  have hsum (h : lp (fun _ : ι ↦ ℝ) p) : Summable (fun i ↦ |h i| ^ p.toReal) := by
    simpa only [Real.norm_eq_abs] using (lp.memℓp h).summable hq₀
  have htsum_mono :
      ∑' i, (‖((2 : ℝ)⁻¹ • (f + g)) i‖ ^ p.toReal + (2 : ℝ)⁻¹ ^ p.toReal * ‖(f - g) i‖ ^ p.toReal) ≤
        ∑' i, (|f i| ^ p.toReal + |g i| ^ p.toReal) / 2 := by
    have hs1 : Summable (fun i ↦ ‖((2 : ℝ)⁻¹ • (f + g)) i‖ ^ p.toReal) := by
      simpa only [Real.norm_eq_abs] using hsum ((2 : ℝ)⁻¹ • (f + g))
    have hs2 : Summable (fun i ↦ (2 : ℝ)⁻¹ ^ p.toReal * ‖(f - g) i‖ ^ p.toReal) := by
      simpa only [Real.norm_eq_abs] using (hsum (f - g)).mul_left _
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (hs1.add hs2) (((hsum f).add (hsum g)).div_const 2)
    have hcl := TauCeti.norm_add_rpow_add_norm_sub_rpow_le hq (f i) (g i)
    have hpow : (2 : ℝ) ^ p.toReal = 2 * (2 : ℝ) ^ (p.toReal - 1) := by
      calc (2 : ℝ) ^ p.toReal = (2 : ℝ) ^ (1 + (p.toReal - 1)) := by ring_nf
        _ = 2 ^ (1 : ℝ) * 2 ^ (p.toReal - 1) := Real.rpow_add zero_lt_two 1 (p.toReal - 1)
        _ = 2 * 2 ^ (p.toReal - 1) := by rw [Real.rpow_one]
    have hl : ‖((2 : ℝ)⁻¹ • (f + g)) i‖ ^ p.toReal = |f i + g i| ^ p.toReal / 2 ^ p.toReal := by
      have happ : ((2 : ℝ)⁻¹ • (f + g)) i = 2⁻¹ * (f i + g i) := rfl
      rw [happ, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹),
        Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow zero_le_two,
        div_eq_inv_mul, mul_comm]
    have hr : ‖(f - g) i‖ ^ p.toReal = |f i - g i| ^ p.toReal := by
      have happ : (f - g) i = f i - g i := rfl
      rw [happ, Real.norm_eq_abs]
    rw [hl, hr, Real.inv_rpow zero_le_two, div_eq_inv_mul (|f i + g i| ^ p.toReal),
      ← mul_add, ← div_eq_inv_mul,
      div_le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _) zero_lt_two, hpow]
    linarith [show |f i + g i| ^ p.toReal + |f i - g i| ^ p.toReal ≤
      2 ^ (p.toReal - 1) * (|f i| ^ p.toReal + |g i| ^ p.toReal) from by
      simpa only [Real.norm_eq_abs] using hcl]
  have hl_eq :
      ∑' i, (‖((2 : ℝ)⁻¹ • (f + g)) i‖ ^ p.toReal + (2 : ℝ)⁻¹ ^ p.toReal * ‖(f - g) i‖ ^ p.toReal) =
        ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p.toReal + (2 * (1 : ℝ))⁻¹ ^ p.toReal * ‖f - g‖ ^ p.toReal := by
    have hs1 : Summable (fun i ↦ ‖((2 : ℝ)⁻¹ • (f + g)) i‖ ^ p.toReal) := by
      simpa only [Real.norm_eq_abs] using hsum ((2 : ℝ)⁻¹ • (f + g))
    have hs2 : Summable (fun i ↦ (2 : ℝ)⁻¹ ^ p.toReal * ‖(f - g) i‖ ^ p.toReal) := by
      simpa only [Real.norm_eq_abs] using (hsum (f - g)).mul_left _
    rw [Summable.tsum_add hs1 hs2, tsum_mul_left, mul_one]
    simpa only [Real.norm_eq_abs] using
      congrArg₂ (· + (2 : ℝ)⁻¹ ^ p.toReal * ·)
        (norm_rpow_eq_tsum_abs hp0 hp_top (f := (2 : ℝ)⁻¹ • (f + g))).symm
        (norm_rpow_eq_tsum_abs hp0 hp_top (f := f - g)).symm
  have hr_eq :
      ∑' i, (|f i| ^ p.toReal + |g i| ^ p.toReal) / 2 = (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) / 2 := by
    rw [tsum_div_const, Summable.tsum_add (hsum f) (hsum g),
      ← norm_rpow_eq_tsum_abs hp0 hp_top (f := f),
      ← norm_rpow_eq_tsum_abs hp0 hp_top (f := g)]
  rw [hl_eq, hr_eq] at htsum_mono
  exact htsum_mono

/-- For `2 ≤ p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is $p$-uniformly convex with constant
`4 / 2 ^ p.toReal`. -/
theorem isRUniformConvexWith {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.IsRUniformConvexWith (lp (fun _ : ι ↦ ℝ) p) p.toReal (4 / 2 ^ p.toReal) := by
  simpa using (hasMidpointRUniformConvexity (ι := ι) hp hp_top).isRUniformConvexWith

/-- For `1 < p ≤ 2`, `lp (fun _ : ι ↦ ℝ) p` satisfies two-point midpoint $2$-uniform convexity
with the sharp Ball--Carlen--Lieb constant `(√(p.toReal - 1))⁻¹`. -/
theorem hasMidpointRUniformConvexity_two_ballCarlenLieb {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.HasMidpointRUniformConvexity (lp (fun _ : ι ↦ ℝ) p) 2 (√(p.toReal - 1))⁻¹ := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  set q : ℝ := p.toReal
  have hq0 : 0 < q := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  refine ⟨le_rfl, inv_pos.mpr (Real.sqrt_pos.mpr hq_sub), fun f g ↦ ?_⟩
  let u : lp (fun _ : ι ↦ ℝ) p := (2 : ℝ)⁻¹ • (f + g)
  let v : lp (fun _ : ι ↦ ℝ) p := (2 : ℝ)⁻¹ • (f - g)
  have hcoeff : (2 * (√(q - 1))⁻¹)⁻¹ ^ (2 : ℝ) * ‖f - g‖ ^ (2 : ℝ) = (q - 1) * ‖v‖ ^ 2 := by
    have hv_norm : ‖v‖ = ‖f - g‖ / 2 := by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    rw [Real.rpow_two, Real.rpow_two, hv_norm, mul_inv, inv_inv, mul_pow,
      Real.sq_sqrt hq_sub.le]
    ring
  rw [Real.rpow_two, hcoeff, Real.rpow_two ‖f‖, Real.rpow_two ‖g‖]
  have hsum (h : lp (fun _ : ι ↦ ℝ) p) : Summable (fun i ↦ |h i| ^ q) := by
    simpa only [Real.norm_eq_abs] using (lp.memℓp h).summable hq0
  have hnorm (h : lp (fun _ : ι ↦ ℝ) p) : ‖h‖ ^ q = ∑' i, |h i| ^ q :=
    norm_rpow_eq_tsum_abs hp0 hp_top
  let A : ℝ := ‖u‖ ^ q
  let B : ℝ := (q - 1) ^ (q / 2) * ‖v‖ ^ q
  have hA0 : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hq_sub.le _) (Real.rpow_nonneg (norm_nonneg _) _)
  let θ : ℝ := 2 / q
  refine ballCarlenLieb_finish_real hq0 hq2 hq_sub (norm_nonneg u) (norm_nonneg v)
    (norm_nonneg f) (norm_nonneg g) rfl rfl ?_
  rcases eq_or_lt_of_le (add_nonneg (Real.rpow_nonneg hA0 θ) (Real.rpow_nonneg hB0 θ)) with
      hS0 | hS_pos
  · rw [show A ^ (2 / q) + B ^ (2 / q) = 0 from hS0.symm,
      Real.zero_rpow (by positivity : (2 / q)⁻¹ ≠ 0)]
    exact div_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) zero_le_two
  · have hsum_lhs : Summable (fun i ↦ A ^ (θ - 1) * |u i| ^ q +
        B ^ (θ - 1) * ((q - 1) ^ (q / 2) * |v i| ^ q)) :=
      ((hsum u).mul_left _).add (((hsum v).mul_left _).mul_left _)
    have hsum_rhs : Summable (fun i ↦ (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) *
        ((|f i| ^ q + |g i| ^ q) / 2)) :=
      (((hsum f).add (hsum g)).div_const 2).mul_left _
    have htsum := Summable.tsum_le_tsum (fun i ↦ ?_) hsum_lhs hsum_rhs
    · have hl_eq : ∑' i, (A ^ (θ - 1) * |u i| ^ q +
          B ^ (θ - 1) * ((q - 1) ^ (q / 2) * |v i| ^ q)) = A ^ θ + B ^ θ := by
        rw [Summable.tsum_add ((hsum u).mul_left _) (((hsum v).mul_left _).mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, ← hnorm u, ← hnorm v]
        exact rpow_sub_one_mul_self_add (by positivity) hA0 hB0
      have hr_eq : ∑' i, (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * ((|f i| ^ q + |g i| ^ q) / 2) =
          (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * ((‖f‖ ^ q + ‖g‖ ^ q) / 2) := by
        rw [tsum_mul_left, tsum_div_const, Summable.tsum_add (hsum f) (hsum g),
          ← hnorm f, ← hnorm g]
      rw [hl_eq, hr_eq] at htsum
      have hsplit : (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * (A ^ θ + B ^ θ) ^ θ⁻¹ = A ^ θ + B ^ θ := by
        rw [← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
      have hmul' : (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * (A ^ θ + B ^ θ) ^ θ⁻¹ ≤
          (A ^ θ + B ^ θ) ^ (1 - θ⁻¹) * ((‖f‖ ^ q + ‖g‖ ^ q) / 2) := by
        rwa [hsplit]
      exact le_of_mul_le_mul_left hmul' (Real.rpow_pos_of_pos hS_pos _)
    · exact ballCarlenLieb_pointwise_holder hq1 hq2 hA0 hB0 hS_pos
        (by change 2⁻¹ * (f i + g i) = (f i + g i) / 2; ring)
        (by change 2⁻¹ * (f i - g i) = (f i - g i) / 2; ring)

/-- **Sharp Ball--Carlen--Lieb global $2$-uniform convexity** on `lp (fun _ : ι ↦ ℝ) p` for
`1 < p ≤ 2` with constant `2 * (p.toReal - 1)`. -/
theorem isRUniformConvexWith_two_ballCarlenLieb {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.IsRUniformConvexWith (lp (fun _ : ι ↦ ℝ) p) 2 (2 * (p.toReal - 1)) := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hmid :=
    (hasMidpointRUniformConvexity_two_ballCarlenLieb (ι := ι) hp1 hp2).isRUniformConvexWith_two
  have hconst : 8 / (2 * (√(p.toReal - 1))⁻¹) ^ 2 = 2 * (p.toReal - 1) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith)]
    field_simp [(by linarith : p.toReal - 1 ≠ 0)]; ring
  rwa [hconst] at hmid

/-- For every `1 < p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is `max 2 p.toReal`-uniformly convex. -/
theorem exists_isRUniformConvex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsRUniformConvex (lp (fun _ : ι ↦ ℝ) p) (max 2 p.toReal) :=
  exists_isRUniformConvex_of_split (lp (fun _ : ι ↦ ℝ) p) hp1 hp_top
    (fun hp2 ↦ isRUniformConvexWith_two_ballCarlenLieb hp1 hp2)
    (fun hp2 ↦ isRUniformConvexWith hp2 hp_top)

/-- For every `1 < p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is uniformly smooth. -/
theorem isUniformlySmooth {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsUniformlySmooth (lp (fun _ : ι ↦ ℝ) p) := by
  let q : ℝ≥0∞ := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have : UniformConvexSpace (lp (fun _ : ι ↦ ℝ) q) :=
    (exists_isRUniformConvex hq1 hq_top).uniformConvexSpace
  let e : lp (fun _ : ι ↦ ℝ) q ≃ₗᵢ[ℝ] StrongDual ℝ (lp (fun _ : ι ↦ ℝ) p) :=
    dualEquiv ℝ ι q p hp_top
  have : UniformConvexSpace (StrongDual ℝ (lp (fun _ : ι ↦ ℝ) p)) := by
    rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
    intro ε hε; rw [← e.modulusOfConvexity_eq ε]
    exact TauCeti.modulusOfConvexity_pos (lp (fun _ : ι ↦ ℝ) q) hε
  exact (NormedSpace.isUniformlySmooth_iff_uniformConvexSpace_strongDual
    (𝕜 := ℝ) (E := lp (fun _ : ι ↦ ℝ) p)).mpr inferInstance

/-- For every `1 < p < ∞`, `lp (fun _ : ι ↦ ℝ) p` has a Fréchet differentiable norm away from
`0`. -/
theorem hasFrechetDiffNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.HasFrechetDiffNorm (lp (fun _ : ι ↦ ℝ) p) := by
  have := isUniformlySmooth (ι := ι) hp1 hp_top
  infer_instance

end SequenceLp

end lp

namespace PiLp

variable {ι : Type*} [Fintype ι]

/-- For `2 ≤ p < ∞`, `PiLp p (fun _ : ι ↦ ℝ)` satisfies two-point midpoint $p$-uniform convexity
with constant `K = 1`. -/
theorem hasMidpointRUniformConvexity {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.HasMidpointRUniformConvexity (PiLp p (fun _ : ι ↦ ℝ)) p.toReal 1 :=
  (lpPiLpₗᵢ (fun _ : ι ↦ ℝ) ℝ (p := p)).symm.toLinearIsometry.hasMidpointRUniformConvexity
    (lp.hasMidpointRUniformConvexity hp hp_top)

/-- For `2 ≤ p < ∞`, `PiLp p (fun _ : ι ↦ ℝ)` is $p$-uniformly convex with constant
`4 / 2 ^ p.toReal`. -/
theorem isRUniformConvexWith {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.IsRUniformConvexWith (PiLp p (fun _ : ι ↦ ℝ)) p.toReal (4 / 2 ^ p.toReal) := by
  simpa using (hasMidpointRUniformConvexity (ι := ι) hp hp_top).isRUniformConvexWith

/-- For `1 < p ≤ 2`, `PiLp p (fun _ : ι ↦ ℝ)` satisfies two-point midpoint $2$-uniform convexity
with the sharp Ball--Carlen--Lieb constant `(√(p.toReal - 1))⁻¹`. -/
theorem hasMidpointRUniformConvexity_two_ballCarlenLieb {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.HasMidpointRUniformConvexity (PiLp p (fun _ : ι ↦ ℝ)) 2 (√(p.toReal - 1))⁻¹ :=
  (lpPiLpₗᵢ (fun _ : ι ↦ ℝ) ℝ (p := p)).symm.toLinearIsometry.hasMidpointRUniformConvexity
    (lp.hasMidpointRUniformConvexity_two_ballCarlenLieb hp1 hp2)

/-- **Sharp Ball--Carlen--Lieb global $2$-uniform convexity** on `PiLp p (fun _ : ι ↦ ℝ)` for
`1 < p ≤ 2` with constant `2 * (p.toReal - 1)`. -/
theorem isRUniformConvexWith_two_ballCarlenLieb {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.IsRUniformConvexWith (PiLp p (fun _ : ι ↦ ℝ)) 2 (2 * (p.toReal - 1)) :=
  (lpPiLpₗᵢ (fun _ : ι ↦ ℝ) ℝ (p := p)).symm.toLinearIsometry.isRUniformConvexWith
    (lp.isRUniformConvexWith_two_ballCarlenLieb hp1 hp2)

/-- For every `1 < p < ∞`, `PiLp p (fun _ : ι ↦ ℝ)` is `max 2 p.toReal`-uniformly convex. -/
theorem exists_isRUniformConvex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsRUniformConvex (PiLp p (fun _ : ι ↦ ℝ)) (max 2 p.toReal) :=
  exists_isRUniformConvex_of_split (PiLp p (fun _ : ι ↦ ℝ)) hp1 hp_top
    (fun hp2 ↦ isRUniformConvexWith_two_ballCarlenLieb hp1 hp2)
    (fun hp2 ↦ isRUniformConvexWith hp2 hp_top)

end PiLp

/-! ### Non-vacuity and separation witnesses -/

namespace NormedSpace

/-- `ℝ` is $2$-uniformly convex with constant `2`. -/
theorem isRUniformConvexWith_real_two_two : IsRUniformConvexWith ℝ 2 2 :=
  InnerProductSpace.isRUniformConvexWith_two_two

/-- On `ℝ`, the metric projection onto `[0, ∞)` is `max x 0`. -/
theorem metricProj_Ici_zero_real (x : ℝ) : metricProj (Set.Ici (0 : ℝ)) x = max x 0 := by
  rw [metricProj_eq_iff isRUniformConvexWith_real_two_two Set.nonempty_Ici isClosed_Ici
    (convex_Ici (0 : ℝ))]
  refine ⟨le_max_right x 0, fun y (hy : 0 ≤ y) ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, sub_zero, abs_of_nonpos hx, abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, sub_self, abs_zero]
    exact abs_nonneg _

/-- `ℝ` has a Fréchet differentiable norm away from `0`. -/
theorem hasFrechetDiffNorm_real : HasFrechetDiffNorm ℝ :=
  InnerProductSpace.toIsFrechetSmoothNorm

/-- For every `r : ℝ`, `Fin 2 → ℝ` with the supremum norm is not $r$-uniformly convex. -/
theorem not_isRUniformConvex_pi_fin_two (r : ℝ) : ¬ IsRUniformConvex (Fin 2 → ℝ) r := by
  intro h
  have huc : UniformConvexSpace (Fin 2 → ℝ) := h.uniformConvexSpace
  obtain ⟨δ, hδ, hball⟩ := UniformConvexSpace.uniform_convex (E := Fin 2 → ℝ) zero_lt_one
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by
    rw [Pi.norm_def]
    have h1 : (Finset.univ.sup fun i : Fin 2 ↦ ‖y i‖₊) = (1 : NNReal) := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [y]
      · exact le_trans (by simp [y])
          (Finset.le_sup (f := fun i : Fin 2 ↦ ‖y i‖₊) (Finset.mem_univ 0))
    simp [h1]
  have hsub : 1 ≤ ‖x - y‖ := by
    have h1 : (1 : ℝ) = ‖(x - y) 1‖ := by simp [x, y]
    rw [h1]; exact norm_le_pi_norm (x - y) 1
  have hadd : 2 ≤ ‖x + y‖ := by
    have h0 : (2 : ℝ) = ‖(x + y) 0‖ := by simp [x, y]; norm_num
    rw [h0]; exact norm_le_pi_norm (x + y) 0
  have hle := hball hx hy hsub
  linarith

/-- `Fin 2 → ℝ` with the supremum norm does not have a Fréchet differentiable norm away from
`0`. -/
theorem not_hasFrechetDiffNorm_pi_fin_two : ¬ HasFrechetDiffNorm (Fin 2 → ℝ) :=
  not_isFrechetSmoothNorm_pi_fin_two

end NormedSpace
