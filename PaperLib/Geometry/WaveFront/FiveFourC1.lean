/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.WaveFront.CuspFiveFour

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# $C^1$ Classification of Planar $(4, 5)$-Cusps

Complete local classification of smooth planar curve germs $f : (\mathbb{R}, t_0) \to
\mathbb{R}^2$ under $C^1$ $\mathcal{A}$-equivalence to the $(4, 5)$-cusp model
$t \mapsto (t^4, t^5)$, together with $C^1$ model equivalences and separation witnesses, proved
entirely under standard Lean axioms:

1. **Collapsing the smooth $7$-jet modulus in $C^1$**: via the $C^1$ planar shear
   $(x, y) \mapsto (x, y + \varepsilon\, y |y|^{2/5})$ satisfying $(t^5) |t^5|^{2/5} = t^7$, both
   `WaveFront.cuspFiveFourPlusModel` and `WaveFront.cuspFiveFourMinusModel` become locally $C^1$
   $\mathcal{A}$-equivalent to `WaveFront.cuspModel 4 5` at $0$, yielding
   `WaveFront.IsCusp54PlusAt.isCusp54C1At`, `WaveFront.IsCusp54MinusAt.isCusp54C1At`, and the
   sufficiency theorem `WaveFront.isCusp54C1At_of_jet`.
2. **$C^1$ jet necessity and full classification**: `WaveFront.IsCusp54C1At.jet_nec` and
   `WaveFront.isCusp54C1At_iff` show that for a $C^\infty$ germ $(f, t_0)$, being a $C^1$
   $(4, 5)$-cusp is equivalent to $f'(t_0) = f''(t_0) = f'''(t_0) = 0$ and
   $\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq 0$, via order-$4$ asymptotic matching and a strict
   Fréchet derivative contradiction on conjugate points $s$ and $-s$ when $f^{(5)}(t_0)$ is
   collinear with $f^{(4)}(t_0)$.
3. **Model witnesses and separation**: `WaveFront.isCusp54C1At_cuspModel`,
   `WaveFront.isCusp54C1At_cuspFiveFourPlusModel`,
   `WaveFront.isCusp54C1At_cuspFiveFourMinusModel`, and
   `WaveFront.not_isCusp54C1At_cuspModel_four_seven`.

## Main declarations

* `WaveFront.IsCusp54PlusAt.isCusp54C1At`, `WaveFront.IsCusp54MinusAt.isCusp54C1At`.
* `WaveFront.isCusp54C1At_of_jet`, `WaveFront.IsCusp54C1At.jet_nec`,
  `WaveFront.isCusp54C1At_iff`.
* `WaveFront.isCusp54C1At_cuspModel`, `WaveFront.isCusp54C1At_cuspFiveFourPlusModel`,
  `WaveFront.isCusp54C1At_cuspFiveFourMinusModel`,
  `WaveFront.not_isCusp54C1At_cuspModel_four_seven`.

## References

* Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of
  Frontal Curves in the Euclidean Plane*, arXiv:2609.14653 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology WithLp
open scoped ContDiff Nat

namespace WaveFront

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. $C^1$ shear absorption of $t^7$ and sufficiency -/

section Sufficiency

private def c1ShearFunc (y : ℝ) : ℝ := y * |y| ^ ((2 : ℝ) / 5)

private lemma c1ShearFunc_pow5 (t : ℝ) : c1ShearFunc (t ^ 5) = t ^ 7 := by
  dsimp only [c1ShearFunc]
  rw [abs_pow, ← Real.rpow_natCast |t| 5, ← Real.rpow_mul (abs_nonneg t),
    show ((5 : ℕ) : ℝ) * ((2 : ℝ) / 5) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  ring

private lemma hasDerivAt_c1ShearFunc (y : ℝ) :
    HasDerivAt c1ShearFunc ((7 / 5 : ℝ) * |y| ^ ((2 : ℝ) / 5)) y := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : c1ShearFunc =ᶠ[𝓝 y] fun u : ℝ ↦ u * (-u) ^ ((2 : ℝ) / 5) := by
      filter_upwards [eventually_lt_nhds hy_neg] with u hu
      simp [c1ShearFunc, abs_of_neg hu]
    have hpow : HasDerivAt (fun u : ℝ ↦ (-u) ^ ((2 : ℝ) / 5))
        (((-1 : ℝ) * ((2 : ℝ) / 5)) * (-y) ^ ((2 : ℝ) / 5 - 1)) y :=
      ((hasDerivAt_id y).neg).rpow_const (Or.inl (neg_ne_zero.mpr hy_neg.ne))
    have hmul := (hasDerivAt_id y).mul hpow
    have hval : 1 * (-y) ^ ((2 : ℝ) / 5) +
        y * (-1 * ((2 : ℝ) / 5) * (-y) ^ ((2 : ℝ) / 5 - 1)) =
        (7 / 5 : ℝ) * |y| ^ ((2 : ℝ) / 5) := by
      have hy_pos' : 0 < -y := neg_pos.mpr hy_neg
      have hsub : (-y) ^ (1 : ℝ) * (-y) ^ ((2 : ℝ) / 5 - 1) = (-y) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add hy_pos']; congr 1; ring
      rw [Real.rpow_one] at hsub
      rw [abs_of_neg hy_neg]
      nlinarith
    exact (hmul.congr_of_eventuallyEq hev).congr_deriv hval
  · rw [abs_zero, Real.zero_rpow (by norm_num), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (c1ShearFunc (0 + t) - c1ShearFunc 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ |t| ^ ((2 : ℝ) / 5) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, c1ShearFunc, abs_zero, Real.zero_rpow (by norm_num : (2 : ℝ) / 5 ≠ 0),
        mul_zero, sub_zero, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ ((2 : ℝ) / 5)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousAt
    rw [tendsto_congr' hslope]
    simpa [Real.zero_rpow (by norm_num : (2 : ℝ) / 5 ≠ 0)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hev : c1ShearFunc =ᶠ[𝓝 y] fun u : ℝ ↦ u * u ^ ((2 : ℝ) / 5) := by
      filter_upwards [eventually_gt_nhds hy_pos] with u hu
      simp [c1ShearFunc, abs_of_pos hu]
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ ((2 : ℝ) / 5))
        ((1 * ((2 : ℝ) / 5)) * y ^ ((2 : ℝ) / 5 - 1)) y :=
      (hasDerivAt_id y).rpow_const (Or.inl hy_pos.ne')
    have hmul := (hasDerivAt_id y).mul hpow
    have hval : 1 * y ^ ((2 : ℝ) / 5) +
        y * (1 * ((2 : ℝ) / 5) * y ^ ((2 : ℝ) / 5 - 1)) =
        (7 / 5 : ℝ) * |y| ^ ((2 : ℝ) / 5) := by
      have hsub : y ^ (1 : ℝ) * y ^ ((2 : ℝ) / 5 - 1) = y ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add hy_pos]; congr 1; ring
      rw [Real.rpow_one] at hsub
      rw [abs_of_pos hy_pos]
      nlinarith
    exact (hmul.congr_of_eventuallyEq hev).congr_deriv hval

private lemma contDiff_one_c1ShearFunc : ContDiff ℝ 1 c1ShearFunc := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_c1ShearFunc y).differentiableAt, ?_⟩
  rw [show deriv c1ShearFunc = fun y : ℝ ↦ (7 / 5 : ℝ) * |y| ^ ((2 : ℝ) / 5) from
    funext fun y ↦ (hasDerivAt_c1ShearFunc y).deriv]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))

private lemma isCurveCrEquivAt_one_gModel_cuspModel (ε : ℝ) :
    IsCurveCrEquivAt 1 (fun t ↦ toLp 2 ![t ^ 4, t ^ 5 + ε * t ^ 7]) (cuspModel 4 5) 0 0 := by
  let p0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e0 : ℝ² := toLp 2 ![(1 : ℝ), 0]
  let e1 : ℝ² := toLp 2 ![(0 : ℝ), 1]
  let Ψ : ℝ² → ℝ² := fun q ↦ q 0 • e0 + (q 1 + ε * c1ShearFunc (q 1)) • e1
  have hΨ_eval (q : ℝ²) : Ψ q = toLp 2 ![q 0, q 1 + ε * c1ShearFunc (q 1)] := by
    ext i; fin_cases i <;> simp [Ψ, e0, e1]
  have hΨ_cd : ContDiffAt ℝ 1 Ψ 0 :=
    ((p0.contDiff.of_le le_top).smul contDiff_const).add
      (((p1.contDiff.of_le le_top).add
        (contDiff_const.mul (contDiff_one_c1ShearFunc.comp
          (p1.contDiff.of_le le_top)))).smul contDiff_const) |>.contDiffAt
  have hc0 : HasDerivAt c1ShearFunc 0 0 := by
    simpa [abs_zero, Real.zero_rpow (by norm_num : (2 : ℝ) / 5 ≠ 0)] using
      hasDerivAt_c1ShearFunc 0
  have hΨ_fd : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² →L[ℝ] ℝ²) 0 := by
    have hcomp : HasFDerivAt (fun q : ℝ² ↦ c1ShearFunc (q 1)) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa [Function.comp_def, p1] using hc0.comp_hasFDerivAt (0 : ℝ²) p1.hasFDerivAt
    have h0 : HasFDerivAt (fun q : ℝ² ↦ q 0 • e0) (p0.smulRight e0) 0 :=
      p0.hasFDerivAt.smul_const e0
    have h1 : HasFDerivAt (fun q : ℝ² ↦ (q 1 + ε * c1ShearFunc (q 1)) • e1)
        (p1.smulRight e1) 0 := by
      have h' := (p1.hasFDerivAt.add (hcomp.const_mul ε)).smul_const e1
      refine h'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp
    refine (h0.add h1).congr_fderiv ?_
    ext v i; fin_cases i <;> simp [p0, p1, e0, e1]
  have h0_cusp : cuspModel 4 5 0 = 0 := by
    ext i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one]
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ),
      Ψ (cuspModel 4 5 t) = toLp 2 ![t ^ 4, t ^ 5 + ε * t ^ 7] :=
    Eventually.of_forall fun t ↦ by
      rw [hΨ_eval, cuspModel_apply_zero, cuspModel_apply_one, c1ShearFunc_pow5]
  have hΨ0 : Ψ (cuspModel 4 5 0) = toLp 2 ![(0 : ℝ) ^ 4, 0 ^ 5 + ε * 0 ^ 7] := by
    rw [h0_cusp]
    ext i; fin_cases i <;> simp [Ψ, e0, e1, c1ShearFunc]
  have hf : IsCurveCrEquivAt 1 (cuspModel 4 5) (fun t ↦ toLp 2 ![t ^ 4, t ^ 5 + ε * t ^ 7]) 0 0 :=
    IsCurveCrEquivAt.of_maps (r := 1) le_rfl (σ := id) rfl contDiffAt_id (by simp)
      hΨ0 (by rw [h0_cusp]; exact hΨ_cd)
      (ContinuousLinearEquiv.refl ℝ ℝ²) (by rw [h0_cusp]; exact hΨ_fd) heq
  exact hf.symm (contDiff_cuspModel 4 5).continuous.continuousAt

private lemma isCurveCrEquivAt_trans {r : WithTop ℕ∞} {f g k : ℝ → ℝ²} {t₁ t₂ t₃ : ℝ}
    (h₁ : IsCurveCrEquivAt r f g t₁ t₂) (h₂ : IsCurveCrEquivAt r g k t₂ t₃) :
    IsCurveCrEquivAt r f k t₁ t₃ := by
  rw [isCurveCrEquivAt_iff] at h₁ h₂ ⊢
  obtain ⟨σ₁, Ψ₁, ht₁, hσ₁t, hσ₁, hσ₁s, hft₁, hΨ₁ft, hΨ₁, hΨ₁s, heq₁⟩ := h₁
  obtain ⟨σ₂, Ψ₂, ht₂, hσ₂t, hσ₂, hσ₂s, hgt₂, hΨ₂gt, hΨ₂, hΨ₂s, heq₂⟩ := h₂
  have hσ₂st : σ₂.symm t₃ = t₂ := hσ₂t ▸ σ₂.left_inv ht₂
  have hΨ₂st : Ψ₂.symm (k t₃) = g t₂ := hΨ₂gt ▸ Ψ₂.left_inv hgt₂
  refine ⟨σ₁.trans σ₂, Ψ₁.trans Ψ₂, ⟨ht₁, by simpa [hσ₁t] using ht₂⟩, by simp [hσ₁t, hσ₂t],
    (hσ₁t ▸ hσ₂).comp t₁ hσ₁, (hσ₂st ▸ hσ₁s).comp t₃ hσ₂s,
    ⟨hft₁, by simpa [hΨ₁ft] using hgt₂⟩, by simp [hΨ₁ft, hΨ₂gt],
    (hΨ₁ft ▸ hΨ₂).comp (f t₁) hΨ₁, (hΨ₂st ▸ hΨ₁s).comp (k t₃) hΨ₂s, ?_⟩
  have hpull := (σ₁.continuousAt ht₁).tendsto.eventually (hσ₁t ▸ heq₂)
  filter_upwards [heq₁, hpull] with t ht₁' ht₂'
  simp only [OpenPartialHomeomorph.trans_apply]
  rw [ht₁', ht₂']

/-- Every positive smooth $(4, 5)$-cusp is a $C^1$ $(4, 5)$-cusp. -/
theorem IsCusp54PlusAt.isCusp54C1At {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp54PlusAt f t₀) :
    IsCusp54C1At f t₀ := by
  have h1 : IsCurveCrEquivAt 1 f cuspFiveFourPlusModel t₀ 0 :=
    ((isCusp54PlusAt_def f t₀).mp h).isCurveCrEquivAt_one
  have h2 : IsCurveCrEquivAt 1 cuspFiveFourPlusModel (cuspModel 4 5) 0 0 := by
    simpa [cuspFiveFourPlusModel_def] using isCurveCrEquivAt_one_gModel_cuspModel 1
  exact (isCusp54C1At_def f t₀).mpr (isCurveCrEquivAt_trans h1 h2)

/-- Every negative smooth $(4, 5)$-cusp is a $C^1$ $(4, 5)$-cusp. -/
theorem IsCusp54MinusAt.isCusp54C1At {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp54MinusAt f t₀) :
    IsCusp54C1At f t₀ := by
  have h1 : IsCurveCrEquivAt 1 f cuspFiveFourMinusModel t₀ 0 :=
    ((isCusp54MinusAt_def f t₀).mp h).isCurveCrEquivAt_one
  have h2 : IsCurveCrEquivAt 1 cuspFiveFourMinusModel (cuspModel 4 5) 0 0 := by
    simpa [cuspFiveFourMinusModel_def, sub_eq_add_neg] using
      isCurveCrEquivAt_one_gModel_cuspModel (-1)
  exact (isCusp54C1At_def f t₀).mpr (isCurveCrEquivAt_trans h1 h2)

/-- **$C^1$ $(4, 5)$-cusp recognition (sufficiency)**: a smooth planar curve germ $(f, t_0)$ with
$f'(t_0) = f''(t_0) = f'''(t_0) = 0$ and $\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq 0$ is locally $C^1$
$\mathcal{A}$-equivalent to $(t^4, t^5)$ at $0$. -/
theorem isCusp54C1At_of_jet {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀)
    (h1 : deriv f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ = 0) (h3 : iteratedDeriv 3 f t₀ = 0)
    (hdet : curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0) :
    IsCusp54C1At f t₀ := by
  rcases lt_trichotomy (cusp54JetInvariant f t₀) 0 with hlt | heq | hgt
  · exact ((isCusp54MinusAt_iff hf.continuousAt).mpr ⟨hf, h1, h2, h3, hdet, hlt⟩).isCusp54C1At
  · exact ((isCusp54At_iff hf.continuousAt).mpr ⟨hf, h1, h2, h3, hdet, heq⟩).isCusp54C1At
  · exact ((isCusp54PlusAt_iff hf.continuousAt).mpr ⟨hf, h1, h2, h3, hdet, hgt⟩).isCusp54C1At

end Sufficiency

/-! ### 2. $C^1$ jet necessity and complete classification -/

section NecessityAndClassification

private lemma shift_contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀) :
    ContDiffAt ℝ ∞ (fun t ↦ f (t₀ + t) - f t₀) 0 :=
  ((by simpa using hf : ContDiffAt ℝ ∞ f (t₀ + 0)).comp 0
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

private lemma iteratedDeriv_shift_zero (f : ℝ → ℝ²) (t₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t ↦ f (t₀ + t) - f t₀) 0 = iteratedDeriv k f t₀ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply,
    show deriv (fun t ↦ f (t₀ + t) - f t₀) = deriv (fun t ↦ f (t₀ + t)) from
      funext fun _ ↦ deriv_sub_const _,
    ← Function.iterate_succ_apply, ← iteratedDeriv_eq_iterate, iteratedDeriv_comp_const_add]
  simp

private lemma exists_abs_comp_le_mul_abs_one {σ : ℝ → ℝ}
    (hσ : ContDiffAt ℝ 1 σ 0) (hσ0 : σ 0 = 0) :
    ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), |σ t| ≤ C * |t| := by
  obtain ⟨C₀, hC₀⟩ := (hσ.differentiableAt one_ne_zero).hasFDerivAt.isBigO_sub.bound
  refine ⟨max C₀ 1, by positivity, hC₀.mono fun t ht ↦ ?_⟩
  simp only [hσ0, sub_zero, Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (abs_nonneg t))

private lemma iteratedDeriv_eq_of_sub_isLittleO {k : ℕ} {f p : ℝ → ℝ²}
    (hf : ContDiffAt ℝ ∞ f 0) (hp : ContDiffAt ℝ ∞ p 0)
    (hlo : (fun t ↦ f t - p t) =o[𝓝 (0 : ℝ)] fun t ↦ t ^ k) :
    ∀ j ≤ k, iteratedDeriv j f 0 = iteratedDeriv j p 0 := fun j hj ↦ by
  have hr_van : ∀ m ≤ k, iteratedDeriv m (fun t ↦ f t - p t) 0 = 0 := fun m hm ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      obtain ⟨g, hg_cd, hg_eq, hg0, _⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero'
        (hf.sub hp) (fun i hi ↦ ih i hi (hi.le.trans hm))
      by_contra hne
      have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr fun h ↦ hne
        ((smul_eq_zero.mp (h.symm.trans hg0).symm).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)))
      suffices h_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), False from h_ev.exists.choose_spec
      filter_upwards [nhdsWithin_le_nhds (hg_eq.and ((hg_cd.continuousAt.norm.tendsto.eventually
        (lt_mem_nhds (half_lt_self hg0_pos))).and (((Asymptotics.isLittleO_iff.mp hlo)
        (show (0 : ℝ) < ‖g 0‖ / 4 by positivity)).and (Metric.ball_mem_nhds (0 : ℝ) one_pos)))),
        self_mem_nhdsWithin] with t ⟨ht_eq, hgt, hlt, hball⟩ (ht_ne : t ≠ 0)
      have hpow : |t| ^ k ≤ |t| ^ m :=
        pow_le_pow_of_le_one (abs_nonneg t) (by simpa [Real.dist_eq] using hball.le) hm
      have h1 : |t| ^ m * (‖g 0‖ / 2) < ‖f t - p t‖ := by
        rw [ht_eq, norm_smul, Real.norm_eq_abs, abs_pow]
        exact mul_lt_mul_of_pos_left hgt (pow_pos (abs_pos.mpr ht_ne) m)
      simp only [Real.norm_eq_abs, abs_pow] at hlt
      linarith [lt_of_mul_lt_mul_left (h1.trans_le (by nlinarith : ‖f t - p t‖ ≤ |t| ^ m *
        (‖g 0‖ / 4))) (pow_nonneg (abs_nonneg t) m)]
  simpa [sub_eq_zero, show (fun t ↦ f t - p t) = f - p from rfl,
    iteratedDeriv_sub (hf.of_le (by simp)) (hp.of_le (by simp))] using hr_van j hj

private lemma isLittleO_abs_pow_succ (k : ℕ) :
    (fun t : ℝ ↦ |t| ^ (k + 1)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) (k + 1)), pow_succ,
    Real.norm_eq_abs, abs_pow]
  exact (mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg _) k)).trans_eq (mul_comm _ _)

private lemma hasFDerivAt_symm_of_exists_diffeo {Ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {L : ℝ² ≃L[ℝ] ℝ²} (h0 : (0 : ℝ²) ∈ Ψ.source) (hΨ0 : Ψ 0 = 0) (hΨs : ContDiffAt ℝ 1 Ψ.symm 0)
    (hΨ' : HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) 0) :
    HasFDerivAt Ψ.symm (L.symm : ℝ² →L[ℝ] ℝ²) 0 := by
  have hΨ_d : DifferentiableAt ℝ Ψ 0 := hΨ'.differentiableAt
  have hΨs_d : DifferentiableAt ℝ Ψ.symm 0 := hΨs.differentiableAt one_ne_zero
  have h_id : (Ψ.symm ∘ Ψ) =ᶠ[𝓝 (0 : ℝ²)] id :=
    eventually_of_mem (Ψ.open_source.mem_nhds h0) fun _ hq ↦ Ψ.left_inv hq
  have hcomp : (fderiv ℝ Ψ.symm 0).comp (L : ℝ² →L[ℝ] ℝ²) = ContinuousLinearMap.id ℝ ℝ² := by
    have hf := h_id.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id (𝕜 := ℝ) (E := ℝ²)] at hf
    rw [← hf, fderiv_comp (0 : ℝ²) (hΨ0.symm ▸ hΨs_d) hΨ_d, hΨ0, hΨ'.fderiv]
  refine hΨs_d.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := DFunLike.congr_fun hcomp (L.symm v)
  simpa using hv

private lemma exists_smul_eq_of_curveDet2_eq_zero {v w : ℝ²} (hv : v ≠ 0)
    (hdet : curveDet2 v w = 0) : ∃ lam : ℝ, w = lam • v := by
  rw [curveDet2_apply, sub_eq_zero] at hdet
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ hv0]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
      rw [eq_div_iff hv0]
      linarith [hdet]
  · have hv1 : v 1 ≠ 0 := fun hv1' ↦ hv (by
      ext i; fin_cases i <;> [exact not_not.mp hv0; exact hv1'])
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
      rw [eq_div_iff hv1]
      linarith [hdet]
    · simp [div_mul_cancel₀ _ hv1]

private lemma iteratedDeriv_smul_const {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) (v : ℝ²) (k : ℕ) :
    iteratedDeriv k (fun t ↦ g t • v) 0 = (iteratedDeriv k g 0) • v := by
  let S : ℝ →L[ℝ] ℝ² := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  simpa [S, Function.comp_def] using
    (S.iteratedDeriv_comp_left hg (by simp : ((k : ℕ) : ℕ∞ω) ≤ ∞))

/-- **$C^1$ $(4, 5)$-cusp necessity**: if a smooth planar curve germ $(f, t_0)$ is locally $C^1$
$\mathcal{A}$-equivalent to $(t^4, t^5)$ at $0$, then $f'(t_0) = f''(t_0) = f'''(t_0) = 0$ and
$\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq 0$. -/
theorem IsCusp54C1At.jet_nec {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀)
    (h : IsCusp54C1At f t₀) :
    deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧ iteratedDeriv 3 f t₀ = 0 ∧
      curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 := by
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
  have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 := shift_contDiffAt hf
  have hf₀0 : f₀ 0 = 0 := by simp [f₀]
  have h₀ : IsCusp54C1At f₀ 0 :=
    (isCusp54C1At_def f₀ 0).mpr ((isCurveCrEquivAt_shift_iff hf.continuousAt).mp
      ((isCusp54C1At_def f t₀).mp h))
  obtain ⟨σ, Ψ, L, ht₁, hσt, hσ, hσs, hσ', hft₁, hΨft, hΨ, hΨs, hΨ', heq⟩ :=
    ((isCusp54C1At_def f₀ 0).mp h₀).exists_diffeo_data le_rfl
  have h0_cusp : cuspModel 4 5 0 = 0 := by
    ext i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one]
  rw [hf₀0] at hft₁ hΨft hΨ hΨ'
  rw [h0_cusp] at hΨft hΨs
  have hΨs0 : Ψ.symm 0 = 0 := by
    calc Ψ.symm 0 = Ψ.symm (Ψ 0) := by rw [hΨft]
      _ = 0 := Ψ.left_inv hft₁
  have hΨs' : HasFDerivAt Ψ.symm (L.symm : ℝ² →L[ℝ] ℝ²) 0 :=
    hasFDerivAt_symm_of_exists_diffeo hft₁ hΨft hΨs hΨ'
  have hσs0 : σ.symm 0 = 0 := by
    calc σ.symm 0 = σ.symm (σ 0) := by rw [hσt]
      _ = 0 := σ.left_inv ht₁
  have hmem_tgt : (0 : ℝ) ∈ σ.target := hσt ▸ σ.map_source ht₁
  let c : ℝ := deriv σ 0
  let e₁ : ℝ² := toLp 2 ![(1 : ℝ), 0]
  let e₂ : ℝ² := toLp 2 ![(0 : ℝ), 1]
  have hcusp_split (u : ℝ) : cuspModel 4 5 u = u ^ 4 • e₁ + u ^ 5 • e₂ := by
    ext i; fin_cases i <;> simp [e₁, e₂, cuspModel_apply_zero, cuspModel_apply_one]
  obtain ⟨Cσ, hCσ_pos, hσ_bd⟩ := exists_abs_comp_le_mul_abs_one hσ hσt
  have hf₀_eq_symm : ∀ᶠ t in 𝓝 (0 : ℝ), f₀ t = Ψ.symm (cuspModel 4 5 (σ t)) := by
    have hf₀_src : ∀ᶠ t in 𝓝 (0 : ℝ), f₀ t ∈ Ψ.source :=
      hf₀_cd.continuousAt.eventually (Ψ.open_source.mem_nhds (by simpa [hf₀0] using hft₁))
    filter_upwards [heq, hf₀_src] with t ht hmem
    rw [← ht, Ψ.left_inv hmem]
  have ht_abs : Tendsto (fun t ↦ |σ t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [hσt, Function.comp_def] using
      (continuous_abs.continuousAt (x := σ 0)).tendsto.comp hσ.continuousAt.tendsto
  have hcusp_norm_bd : ∀ᶠ t in 𝓝 (0 : ℝ), ‖cuspModel 4 5 (σ t)‖ ≤ 2 * Cσ ^ 4 * ‖t ^ 4‖ := by
    filter_upwards [Metric.tendsto_nhds.mp ht_abs 1 one_pos, hσ_bd] with t h1 hC'
    have h1' : |σ t| ≤ 1 := by simpa [Real.dist_eq] using h1.le
    have h54 : |σ t| ^ 5 ≤ |σ t| ^ 4 := pow_le_pow_of_le_one (abs_nonneg _) h1' (by decide)
    have hnorm : ‖cuspModel 4 5 (σ t)‖ ≤ |σ t| ^ 4 + |σ t| ^ 5 := by
      rw [hcusp_split]
      calc ‖σ t ^ 4 • e₁ + σ t ^ 5 • e₂‖
          ≤ ‖σ t ^ 4 • e₁‖ + ‖σ t ^ 5 • e₂‖ := norm_add_le _ _
        _ = |σ t| ^ 4 + |σ t| ^ 5 := by
            have he1 : ‖e₁‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
            have he2 : ‖e₂‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₂]
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
              he1, he2, mul_one, mul_one]
    have hpowC : |σ t| ^ 4 ≤ Cσ ^ 4 * |t| ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hC' 4
    calc ‖cuspModel 4 5 (σ t)‖ ≤ 2 * |σ t| ^ 4 := by linarith
      _ ≤ 2 * (Cσ ^ 4 * |t| ^ 4) := by gcongr
      _ = 2 * Cσ ^ 4 * ‖t ^ 4‖ := by rw [Real.norm_eq_abs, abs_pow]; ring
  have hsymm_lo : (fun t ↦ Ψ.symm (cuspModel 4 5 (σ t)) - L.symm (cuspModel 4 5 (σ t))) =o[𝓝 0]
      fun t : ℝ ↦ t ^ 4 := by
    have htend : Tendsto (fun t ↦ cuspModel 4 5 (σ t)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ²)) := by
      simpa [hσt, h0_cusp, Function.comp_def] using
        ((contDiff_cuspModel 4 5).continuous.continuousAt (x := σ 0)).tendsto.comp
          hσ.continuousAt.tendsto
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    have hMpos : 0 < 2 * Cσ ^ 4 + 1 := by positivity
    have h1 := Asymptotics.isLittleO_iff.mp (hΨs'.isLittleO.comp_tendsto htend)
      (div_pos hε hMpos)
    filter_upwards [h1, hcusp_norm_bd] with t ht1 hbd
    simp only [Function.comp_def, hΨs0, sub_zero] at ht1
    calc ‖Ψ.symm (cuspModel 4 5 (σ t)) - L.symm (cuspModel 4 5 (σ t))‖
        ≤ ε / (2 * Cσ ^ 4 + 1) * ‖cuspModel 4 5 (σ t)‖ := ht1
      _ ≤ ε / (2 * Cσ ^ 4 + 1) * (2 * Cσ ^ 4 * ‖t ^ 4‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ε * ((2 * Cσ ^ 4) / (2 * Cσ ^ 4 + 1)) * ‖t ^ 4‖ := by ring
      _ ≤ ε * 1 * ‖t ^ 4‖ := by
            gcongr
            exact (div_le_one hMpos).mpr (by linarith)
      _ = ε * ‖t ^ 4‖ := by ring
  have hσ_lo : (fun t ↦ σ t - c * t) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
    have hda : HasDerivAt σ c 0 := (hσ.differentiableAt one_ne_zero).hasDerivAt
    simpa [hσt, c, mul_comm] using hda.isLittleO
  have hpow4_lo : (fun t ↦ σ t ^ 4 - c ^ 4 * t ^ 4) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
    have hfac (t : ℝ) : σ t ^ 4 - c ^ 4 * t ^ 4 = (σ t - c * t) *
        (σ t ^ 3 + σ t ^ 2 * (c * t) + σ t * (c * t) ^ 2 + (c * t) ^ 3) := by ring
    have hcub_bigO : (fun t ↦ σ t ^ 3 + σ t ^ 2 * (c * t) + σ t * (c * t) ^ 2 + (c * t) ^ 3)
        =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
      refine Asymptotics.isBigO_iff.mpr
        ⟨Cσ ^ 3 + Cσ ^ 2 * |c| + Cσ * |c| ^ 2 + |c| ^ 3, ?_⟩
      filter_upwards [hσ_bd] with t hC'
      have h0 : ‖σ t ^ 3 + σ t ^ 2 * (c * t) + σ t * (c * t) ^ 2 + (c * t) ^ 3‖ ≤
          |σ t| ^ 3 + |σ t| ^ 2 * (|c| * |t|) + |σ t| * (|c| * |t|) ^ 2 + (|c| * |t|) ^ 3 := by
        rw [Real.norm_eq_abs]
        have := abs_add_le (σ t ^ 3 + σ t ^ 2 * (c * t) + σ t * (c * t) ^ 2) ((c * t) ^ 3)
        have := abs_add_le (σ t ^ 3 + σ t ^ 2 * (c * t)) (σ t * (c * t) ^ 2)
        have := abs_add_le (σ t ^ 3) (σ t ^ 2 * (c * t))
        simp only [abs_pow, abs_mul] at *
        linarith
      have h1 : |σ t| ^ 3 ≤ (Cσ * |t|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hC' 3
      have h2 : |σ t| ^ 2 * (|c| * |t|) ≤ (Cσ * |t|) ^ 2 * (|c| * |t|) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hC' 2) (by positivity)
      have h3 : |σ t| * (|c| * |t|) ^ 2 ≤ (Cσ * |t|) * (|c| * |t|) ^ 2 :=
        mul_le_mul_of_nonneg_right hC' (by positivity)
      calc ‖σ t ^ 3 + σ t ^ 2 * (c * t) + σ t * (c * t) ^ 2 + (c * t) ^ 3‖
          ≤ (Cσ * |t|) ^ 3 + (Cσ * |t|) ^ 2 * (|c| * |t|) +
              (Cσ * |t|) * (|c| * |t|) ^ 2 + (|c| * |t|) ^ 3 := by linarith
        _ = (Cσ ^ 3 + Cσ ^ 2 * |c| + Cσ * |c| ^ 2 + |c| ^ 3) * ‖t ^ 3‖ := by
            rw [Real.norm_eq_abs, abs_pow]; ring
    simpa [hfac, show (fun t : ℝ ↦ t * t ^ 3) = fun t ↦ t ^ 4 by ext t; ring] using
      hσ_lo.mul_isBigO hcub_bigO
  have hpow5_lo : (fun t ↦ σ t ^ 5) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
    have hbig5 : (fun t ↦ σ t ^ 5) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ 5 := by
      refine Asymptotics.isBigO_iff.mpr ⟨Cσ ^ 5, ?_⟩
      filter_upwards [hσ_bd] with t hC'
      rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (abs_nonneg t) 5), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hC' 5
    exact hbig5.trans_isLittleO (isLittleO_abs_pow_succ 4)
  let p : ℝ → ℝ² := fun t ↦ (c ^ 4 * t ^ 4) • L.symm e₁
  have hp_cd : ContDiffAt ℝ ∞ p 0 :=
    ((contDiffAt_const.mul (contDiffAt_id.pow 4)).smul contDiffAt_const)
  have hf₀_lo : (fun t ↦ f₀ t - p t) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
    have h0_lo : (fun t ↦ f₀ t - Ψ.symm (cuspModel 4 5 (σ t))) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 :=
      (Asymptotics.isLittleO_zero _ _).congr'
        (hf₀_eq_symm.mono fun t ht ↦ by simp [ht]) EventuallyEq.rfl
    have hsmul_lo (a : ℝ → ℝ) (w : ℝ²) (ha : a =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4) :
        (fun t ↦ a t • w) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
      let S : ℝ →L[ℝ] ℝ² := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w
      simpa [S] using (S.isBigO_comp a (𝓝 0)).trans_isLittleO ha
    have hsplit (t : ℝ) : f₀ t - p t =
        (f₀ t - Ψ.symm (cuspModel 4 5 (σ t))) +
        (Ψ.symm (cuspModel 4 5 (σ t)) - L.symm (cuspModel 4 5 (σ t))) +
        ((σ t ^ 4 - c ^ 4 * t ^ 4) • L.symm e₁ + (σ t ^ 5) • L.symm e₂) := by
      rw [hcusp_split, map_add, map_smul, map_smul]
      simp only [p, sub_smul]; abel
    simpa [hsplit] using (h0_lo.add hsymm_lo).add
      ((hsmul_lo _ (L.symm e₁) hpow4_lo).add (hsmul_lo _ (L.symm e₂) hpow5_lo))
  have hjet := iteratedDeriv_eq_of_sub_isLittleO hf₀_cd hp_cd hf₀_lo
  have hp_d (j : ℕ) : iteratedDeriv j p 0 =
      (c ^ 4 * iteratedDeriv j (fun t : ℝ ↦ t ^ 4) 0) • L.symm e₁ := by
    rw [show p = fun t ↦ (c ^ 4 * t ^ 4) • L.symm e₁ from rfl,
      iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ ↦ c ^ 4 * t ^ 4) 0),
      iteratedDeriv_const_mul_field (c ^ 4) (fun t : ℝ ↦ t ^ 4)]
  have hf1 : deriv f t₀ = 0 := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_shift_zero f t₀ le_rfl, hjet 1 (by decide), hp_d 1,
      iteratedDeriv_fun_pow_zero]
    simp
  have hf2 : iteratedDeriv 2 f t₀ = 0 := by
    rw [← iteratedDeriv_shift_zero f t₀ (by decide), hjet 2 (by decide), hp_d 2,
      iteratedDeriv_fun_pow_zero]
    simp
  have hf3 : iteratedDeriv 3 f t₀ = 0 := by
    rw [← iteratedDeriv_shift_zero f t₀ (by decide), hjet 3 (by decide), hp_d 3,
      iteratedDeriv_fun_pow_zero]
    simp
  have hf₀4 : iteratedDeriv 4 f₀ 0 = (24 * c ^ 4) • L.symm e₁ := by
    rw [hjet 4 (by decide), hp_d 4, iteratedDeriv_fun_pow_zero]
    norm_num [mul_comm]
  let v : ℝ² := iteratedDeriv 4 f₀ 0
  have hLv : L v = (24 * c ^ 4) • e₁ := by
    change L (iteratedDeriv 4 f₀ 0) = _
    rw [hf₀4, map_smul, L.apply_symm_apply]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 := congrArg (fun q : ℝ² ↦ q 0) hLv
    rw [hv0, map_zero] at h0
    simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, e₁, Matrix.cons_val_zero,
      mul_one] at h0
    exact hσ' (eq_zero_of_pow_eq_zero (by linarith : c ^ 4 = 0))
  refine ⟨hf1, hf2, hf3, ?_⟩
  by_contra hdet0
  rw [← iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 4),
    ← iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 5)] at hdet0
  obtain ⟨lam, hw⟩ := exists_smul_eq_of_curveDet2_eq_zero hv_ne hdet0
  let poly : ℝ → ℝ := fun u ↦ u ^ 4 / 24 + lam * u ^ 5 / 120
  let g : ℝ → ℝ² := fun u ↦ f₀ u - poly u • v
  have hpoly_cd : ContDiffAt ℝ ∞ poly 0 := by dsimp only [poly]; fun_prop
  have hg_van : ∀ k < 6, iteratedDeriv k g 0 = 0 := fun k hk ↦ by
    have hk_le : ((k : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hsmul_cd : ContDiffAt ℝ ∞ (fun u ↦ poly u • v) 0 := hpoly_cd.smul contDiffAt_const
    change iteratedDeriv k (f₀ - fun u ↦ poly u • v) 0 = 0
    rw [iteratedDeriv_sub (hf₀_cd.of_le hk_le) (hsmul_cd.of_le hk_le),
      iteratedDeriv_smul_const hpoly_cd v k]
    have hpoly_d : iteratedDeriv k poly 0 =
        iteratedDeriv k (fun u : ℝ ↦ u ^ 4) 0 / 24 +
          lam * iteratedDeriv k (fun u : ℝ ↦ u ^ 5) 0 / 120 := by
      dsimp only [poly]
      have hd4 : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (24 : ℝ)⁻¹ * u ^ 4) 0 := by fun_prop
      have hd5 : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (lam / 120) * u ^ 5) 0 := by fun_prop
      rw [show (fun u : ℝ ↦ u ^ 4 / 24 + lam * u ^ 5 / 120) =
          (fun u : ℝ ↦ (24 : ℝ)⁻¹ * u ^ 4) + fun u : ℝ ↦ (lam / 120) * u ^ 5 by
            ext u; simp only [Pi.add_apply]; ring,
        iteratedDeriv_add (hd4.of_le hk_le) (hd5.of_le hk_le),
        iteratedDeriv_const_mul_field (24 : ℝ)⁻¹ (fun u : ℝ ↦ u ^ 4),
        iteratedDeriv_const_mul_field (lam / 120) (fun u : ℝ ↦ u ^ 5)]
      ring
    rw [hpoly_d, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp [iteratedDeriv_zero, hf₀0]
    · have hf₀1 : iteratedDeriv 1 f₀ 0 = 0 := by
        rw [iteratedDeriv_shift_zero f t₀ le_rfl, iteratedDeriv_one]; exact hf1
      simp [hf₀1]
    · have hf₀2 : iteratedDeriv 2 f₀ 0 = 0 := by
        rw [iteratedDeriv_shift_zero f t₀ (by decide)]; exact hf2
      simp [hf₀2]
    · have hf₀3 : iteratedDeriv 3 f₀ 0 = 0 := by
        rw [iteratedDeriv_shift_zero f t₀ (by decide)]; exact hf3
      simp [hf₀3]
    · norm_num [v]
    · norm_num; rw [← hw, sub_self]
  obtain ⟨R, hR_cd, hR_eq, _, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_zero' (hf₀_cd.sub (hpoly_cd.smul contDiffAt_const)) hg_van
  let C_R : ℝ := ‖R 0‖ + 1
  have hC_R_pos : 0 < C_R := by positivity
  have hf₀_tay : ∀ᶠ u in 𝓝 (0 : ℝ), ‖f₀ u - poly u • v‖ ≤ C_R * |u| ^ 6 := by
    filter_upwards [hR_eq, Metric.tendsto_nhds.mp hR_cd.continuousAt.tendsto 1 one_pos] with u hu hR
    rw [dist_eq_norm] at hR
    have hRn : ‖R u‖ ≤ C_R := by
      have h1 := norm_add_le (R u - R 0) (R 0)
      simp only [sub_add_cancel] at h1
      linarith
    change ‖g u‖ ≤ _
    have hu' : g u = u ^ 6 • R u := hu
    rw [hu', norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hRn (by positivity)
  obtain ⟨C_u, hC_u_pos, hσs_bd⟩ := exists_abs_comp_le_mul_abs_one hσs hσs0
  let u_p : ℝ → ℝ := fun s ↦ σ.symm s
  let u_m : ℝ → ℝ := fun s ↦ σ.symm (-s)
  let p_s : ℝ → ℝ² := fun s ↦ f₀ (u_p s)
  let q_s : ℝ → ℝ² := fun s ↦ f₀ (u_m s)
  let d_s : ℝ → ℝ := fun s ↦ poly (u_p s) - poly (u_m s)
  let r_s : ℝ → ℝ² := fun s ↦ (p_s s - q_s s) - d_s s • v
  have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
  have hu_p_tend : Tendsto u_p (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [u_p, hσs0] using hσs.continuousAt.tendsto
  have hu_m_tend : Tendsto u_m (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h := hσs.continuousAt.tendsto.comp hneg
    rwa [hσs0] at h
  let K : ℝ := 2 * C_R * C_u ^ 6
  have hr_bd : ∀ᶠ s in 𝓝 (0 : ℝ), ‖r_s s‖ ≤ K * |s| ^ 6 := by
    filter_upwards [hσs_bd, hneg.eventually hσs_bd,
      hu_p_tend.eventually hf₀_tay, hu_m_tend.eventually hf₀_tay] with s hup hum hp_t hq_t
    have hr_eq : r_s s = (f₀ (u_p s) - poly (u_p s) • v) - (f₀ (u_m s) - poly (u_m s) • v) := by
      simp only [r_s, p_s, q_s, d_s, sub_smul]; abel
    have hpow_p : |u_p s| ^ 6 ≤ (C_u * |s|) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hup 6
    have hpow_m : |u_m s| ^ 6 ≤ (C_u * |s|) ^ 6 := by
      have hum' : |u_m s| ≤ C_u * |s| := by simpa [u_m] using hum
      exact pow_le_pow_left₀ (abs_nonneg _) hum' 6
    rw [hr_eq]
    calc ‖(f₀ (u_p s) - poly (u_p s) • v) - (f₀ (u_m s) - poly (u_m s) • v)‖
        ≤ ‖f₀ (u_p s) - poly (u_p s) • v‖ + ‖f₀ (u_m s) - poly (u_m s) • v‖ :=
            norm_sub_le _ _
      _ ≤ C_R * |u_p s| ^ 6 + C_R * |u_m s| ^ 6 := add_le_add hp_t hq_t
      _ ≤ C_R * (C_u * |s|) ^ 6 + C_R * (C_u * |s|) ^ 6 :=
            add_le_add (mul_le_mul_of_nonneg_left hpow_p hC_R_pos.le)
              (mul_le_mul_of_nonneg_left hpow_m hC_R_pos.le)
      _ = K * |s| ^ 6 := by simp only [K]; ring
  have hσ_right : ∀ᶠ s in 𝓝 (0 : ℝ), σ (σ.symm s) = s :=
    eventually_of_mem (σ.open_target.mem_nhds hmem_tgt) fun _ hs ↦ σ.right_inv hs
  have hΨ_diff : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ (p_s s) - Ψ (q_s s) = toLp 2 ![0, 2 * s ^ 5] := by
    have hp_ev : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ (p_s s) = cuspModel 4 5 s := by
      filter_upwards [hu_p_tend.eventually heq, hσ_right] with s hs hss
      simpa [p_s, u_p, hss] using hs
    have hq_ev : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ (q_s s) = cuspModel 4 5 (-s) := by
      filter_upwards [hu_m_tend.eventually heq, hneg.eventually hσ_right] with s hs hss
      simpa [q_s, u_m, hss] using hs
    filter_upwards [hp_ev, hq_ev] with s hps hqs
    rw [hps, hqs]
    ext i; fin_cases i
    · simp [cuspModel_apply_zero]; ring
    · simp [cuspModel_apply_one]; ring
  let ε : ℝ := 12 * c ^ 4 / (‖v‖ + 1)
  have hc4_pos : 0 < c ^ 4 := by
    have hc4_ne : c ^ 4 ≠ 0 := pow_ne_zero 4 hσ'
    positivity
  have hε_pos : 0 < ε := by positivity
  have hΨ_strict : HasStrictFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) 0 :=
    hΨ.hasStrictFDerivAt hΨ' one_ne_zero
  have hpq_tend : Tendsto (fun s ↦ (p_s s, q_s s)) (𝓝 (0 : ℝ)) (𝓝 (0, 0)) := by
    have hp_t : Tendsto p_s (𝓝 (0 : ℝ)) (𝓝 0) := by
      rw [← hf₀0]; exact hf₀_cd.continuousAt.tendsto.comp hu_p_tend
    have hq_t : Tendsto q_s (𝓝 (0 : ℝ)) (𝓝 0) := by
      rw [← hf₀0]; exact hf₀_cd.continuousAt.tendsto.comp hu_m_tend
    exact hp_t.prodMk_nhds hq_t
  have hstrict_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖(Ψ (p_s s) - Ψ (q_s s)) - L (p_s s - q_s s)‖ ≤ ε * ‖p_s s - q_s s‖ :=
    (Asymptotics.isLittleO_iff.mp (hΨ_strict.isLittleO.comp_tendsto hpq_tend)) hε_pos
  let K₁ : ℝ := (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * K / (12 * c ^ 4)
  let K₂ : ℝ := K₁ * ‖v‖ + K
  let K₃ : ℝ := (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * K₂
  have h_final : ∀ᶠ s in 𝓝 (0 : ℝ), 2 * |s| ^ 5 ≤ K₃ * |s| ^ 6 := by
    filter_upwards [hΨ_diff, hr_bd, hstrict_ev] with s hdiff hr hstr
    have hsplit : p_s s - q_s s = d_s s • v + r_s s := by simp [r_s]
    have h0_coord : |(L (p_s s - q_s s)) 0| ≤ ε * ‖p_s s - q_s s‖ := by
      have hle := PiLp.norm_apply_le ((Ψ (p_s s) - Ψ (q_s s)) - L (p_s s - q_s s)) 0
      simp only [PiLp.sub_apply, hdiff, Matrix.cons_val_zero, zero_sub, norm_neg,
        Real.norm_eq_abs] at hle
      rw [hdiff] at hstr
      exact hle.trans hstr
    have hL0 : (L (p_s s - q_s s)) 0 = d_s s * (24 * c ^ 4) + (L (r_s s)) 0 := by
      rw [hsplit, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hLv]
      simp [e₁]
    have hLr0 : |(L (r_s s)) 0| ≤ ‖(L : ℝ² →L[ℝ] ℝ²)‖ * ‖r_s s‖ :=
      (PiLp.norm_apply_le (L (r_s s)) 0).trans (L.toContinuousLinearMap.le_opNorm (r_s s))
    have hdpq : ‖p_s s - q_s s‖ ≤ |d_s s| * ‖v‖ + ‖r_s s‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    have hd_abs : 24 * c ^ 4 * |d_s s| ≤
        ε * (|d_s s| * ‖v‖ + ‖r_s s‖) + ‖(L : ℝ² →L[ℝ] ℝ²)‖ * ‖r_s s‖ := by
      have h1 : 24 * c ^ 4 * |d_s s| = |d_s s * (24 * c ^ 4)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 24 * c ^ 4), mul_comm]
      have h2 : |d_s s * (24 * c ^ 4)| ≤ |(L (p_s s - q_s s)) 0| + |(L (r_s s)) 0| := by
        have h' : d_s s * (24 * c ^ 4) = (L (p_s s - q_s s)) 0 - (L (r_s s)) 0 := by linarith
        rw [h']; exact abs_sub _ _
      have h3 : ε * ‖p_s s - q_s s‖ ≤ ε * (|d_s s| * ‖v‖ + ‖r_s s‖) :=
        mul_le_mul_of_nonneg_left hdpq hε_pos.le
      linarith
    have hεv : ε * ‖v‖ ≤ 12 * c ^ 4 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1)]
      nlinarith [hc4_pos]
    have hd_bd : 12 * c ^ 4 * |d_s s| ≤ (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * (K * |s| ^ 6) := by
      have h1 : (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * ‖r_s s‖ ≤ (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * (K * |s| ^ 6) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      have h2 : 12 * c ^ 4 * |d_s s| ≤ 24 * c ^ 4 * |d_s s| - ε * ‖v‖ * |d_s s| := by
        nlinarith [abs_nonneg (d_s s)]
      linarith
    have hd_le : |d_s s| ≤ K₁ * |s| ^ 6 := by
      dsimp only [K₁]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 12 * c ^ 4)]
      linarith
    have hpq_le : ‖p_s s - q_s s‖ ≤ K₂ * |s| ^ 6 := by
      have h1 : |d_s s| * ‖v‖ ≤ K₁ * |s| ^ 6 * ‖v‖ :=
        mul_le_mul_of_nonneg_right hd_le (norm_nonneg v)
      calc ‖p_s s - q_s s‖ ≤ |d_s s| * ‖v‖ + ‖r_s s‖ := hdpq
        _ ≤ K₁ * |s| ^ 6 * ‖v‖ + K * |s| ^ 6 := add_le_add h1 hr
        _ = K₂ * |s| ^ 6 := by simp only [K₂]; ring
    have hΨ_norm : ‖Ψ (p_s s) - Ψ (q_s s)‖ = 2 * |s| ^ 5 := by
      rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    have hΨ_ub : ‖Ψ (p_s s) - Ψ (q_s s)‖ ≤ (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * ‖p_s s - q_s s‖ := by
      have htri : ‖Ψ (p_s s) - Ψ (q_s s)‖ ≤
          ‖(Ψ (p_s s) - Ψ (q_s s)) - L (p_s s - q_s s)‖ + ‖L (p_s s - q_s s)‖ := by
        simpa using norm_add_le ((Ψ (p_s s) - Ψ (q_s s)) - L (p_s s - q_s s)) (L (p_s s - q_s s))
      have hL_bd : ‖L (p_s s - q_s s)‖ ≤ ‖(L : ℝ² →L[ℝ] ℝ²)‖ * ‖p_s s - q_s s‖ :=
        L.toContinuousLinearMap.le_opNorm _
      linarith
    calc 2 * |s| ^ 5 = ‖Ψ (p_s s) - Ψ (q_s s)‖ := hΨ_norm.symm
      _ ≤ (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * ‖p_s s - q_s s‖ := hΨ_ub
      _ ≤ (‖(L : ℝ² →L[ℝ] ℝ²)‖ + ε) * (K₂ * |s| ^ 6) :=
          mul_le_mul_of_nonneg_left hpq_le (by positivity)
      _ = K₃ * |s| ^ 6 := by simp only [K₃]; ring
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h_final
  let s : ℝ := min (δ / 2) (2 * (|K₃| + 1))⁻¹
  have hs_pos : 0 < s := by positivity
  have hs_lt : Dist.dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hpow_ineq := hball hs_lt
  rw [abs_of_pos hs_pos] at hpow_ineq
  have hs5 : 0 < s ^ 5 := pow_pos hs_pos 5
  have h2_le : 2 ≤ K₃ * s := by
    have : 2 * s ^ 5 ≤ (K₃ * s) * s ^ 5 := by linarith [show K₃ * s ^ 6 = (K₃ * s) * s ^ 5 by ring]
    exact le_of_mul_le_mul_right this hs5
  have hK₃_s : K₃ * s ≤ |K₃| * (2 * (|K₃| + 1))⁻¹ :=
    (le_abs_self (K₃ * s)).trans (by
      rw [abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg K₃))
  have hlt1 : |K₃| * (2 * (|K₃| + 1))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [abs_nonneg K₃]
  linarith

/-- **$C^1$ $(4, 5)$-cusp finite-jet classification**: a smooth planar curve germ $(f, t_0)$ is
locally $C^1$ $\mathcal{A}$-equivalent to $(t^4, t^5)$ at $0$ if and only if
$f'(t_0) = f''(t_0) = f'''(t_0) = 0$ and $\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq 0$. -/
theorem isCusp54C1At_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀) :
    IsCusp54C1At f t₀ ↔
      deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧ iteratedDeriv 3 f t₀ = 0 ∧
        curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 :=
  ⟨fun h ↦ h.jet_nec hf, fun ⟨h1, h2, h3, hdet⟩ ↦ isCusp54C1At_of_jet hf h1 h2 h3 hdet⟩

end NecessityAndClassification

/-! ### 3. $C^1$ model witnesses and separation -/

section Witnesses

/-- The canonical polynomial curve `cuspModel 4 5` is a $C^1$ $(4, 5)$-cusp at $0$. -/
theorem isCusp54C1At_cuspModel : IsCusp54C1At (cuspModel 4 5) 0 :=
  isCusp54At_cuspModel.isCusp54C1At

/-- The positive normal-form model `cuspFiveFourPlusModel` is a $C^1$ $(4, 5)$-cusp at $0$. -/
theorem isCusp54C1At_cuspFiveFourPlusModel : IsCusp54C1At cuspFiveFourPlusModel 0 :=
  isCusp54PlusAt_model.isCusp54C1At

/-- The negative normal-form model `cuspFiveFourMinusModel` is a $C^1$ $(4, 5)$-cusp at $0$. -/
theorem isCusp54C1At_cuspFiveFourMinusModel : IsCusp54C1At cuspFiveFourMinusModel 0 :=
  isCusp54MinusAt_model.isCusp54C1At

/-- The $(4, 7)$-cusp model $t \mapsto (t^4, t^7)$ is not a $C^1$ $(4, 5)$-cusp at $0$. -/
theorem not_isCusp54C1At_cuspModel_four_seven : ¬ IsCusp54C1At (cuspModel 4 7) 0 := by
  intro h
  have hdet := (h.jet_nec (contDiff_cuspModel 4 7).contDiffAt).2.2.2
  have hd5 : iteratedDeriv 5 (cuspModel 4 7) 0 = 0 := by
    let p0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hcd := (contDiff_cuspModel 4 7).contDiffAt (x := (0 : ℝ))
    have h0 := p0.iteratedDeriv_comp_left hcd (by simp : ((5 : ℕ) : ℕ∞ω) ≤ ∞)
    have h1 := p1.iteratedDeriv_comp_left hcd (by simp : ((5 : ℕ) : ℕ∞ω) ≤ ∞)
    ext i; fin_cases i
    · have hc : p0 ∘ cuspModel 4 7 = fun t : ℝ ↦ t ^ 4 := by
        ext t; simp [p0, cuspModel_apply_zero]
      rw [hc, iteratedDeriv_fun_pow_zero] at h0
      simpa [p0] using h0.symm
    · have hc : p1 ∘ cuspModel 4 7 = fun t : ℝ ↦ t ^ 7 := by
        ext t; simp [p1, cuspModel_apply_one]
      rw [hc, iteratedDeriv_fun_pow_zero] at h1
      simpa [p1] using h1.symm
  rw [hd5, curveDet2_apply] at hdet
  simp at hdet

end Witnesses

end WaveFront
