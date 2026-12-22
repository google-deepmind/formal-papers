module

public import PaperLib.Analysis.Sobolev.HalfLineRellich.Hardy

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Second-Order Rellich Equalities and Sharp Inequalities on the Half Line

Building on `PaperLib.Analysis.Sobolev.HalfLineRellich.Hardy`, this module develops the weighted
radial operator $\mathfrak{L}_{\alpha}$, the remainder operators $f^*$ and $f^{\#}$, weighted
second-order integration-by-parts identities (including the $\beta = 2$ case), and the
two-parameter weighted Rellich equalities and sharp inequalities on $(0, \infty)$.

## Main definitions

- `PaperLib.MeasureTheory.weightedRadialLaplacian`, `PaperLib.MeasureTheory.halfLineRellichStar`,
  `PaperLib.MeasureTheory.halfLineRellichSharp`.

## Main results

- `PaperLib.MeasureTheory.weighted_rellich_equality_first`,
  `PaperLib.MeasureTheory.weighted_rellich_equality_second`,
  `PaperLib.MeasureTheory.radial_rellich_equality_halfLine_first`,
  `PaperLib.MeasureTheory.radial_rellich_equality_halfLine_second`.
- `PaperLib.MeasureTheory.weighted_rellich_inequality_halfLine`,
  `PaperLib.MeasureTheory.one_dim_rellich_equality_and_inequality_halfLine`.

## References

- E. B. Davies and A. M. Hinz, *Explicit constants for Rellich inequalities in $L_p(\Omega)$*,
  Math. Z. **227** (1998), 511--523, DOI: 10.1007/pl00004389.
- F. Gesztesy and L. Littlejohn, *Factorizations and Hardy--Rellich-type inequalities*, in
  *Non-Linear Partial Differential Equations, Mathematical Physics, and Stochastic Analysis*,
  EMS Press, 2018, DOI: 10.4171/186-1/10.
- P. Caldiroli and R. Musina, *Rellich inequalities with weights*, Calc. Var. Partial
  Differential Equations **45** (2012), 147--164, DOI: 10.1007/s00526-011-0454-3.
- I. Kombe and M. Özaydin, *Improved Hardy and Rellich inequalities on Riemannian manifolds*,
  Trans. Amer. Math. Soc. **361** (2009), 6191--6203, DOI: 10.1090/s0002-9947-09-04642-x.
* Yi C. Huang, Fuping Shi, *Rellich type inequalities on the half line in the framework of
  equalities*, arXiv:2304.01061 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter _root_.MeasureTheory Set Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal Distributions

namespace PaperLib.MeasureTheory

private theorem continuousOn_rpow_Icc_of_pos {a b : ℝ} (ha : 0 < a) (γ : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ γ) (Icc a b) :=
  ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
    Or.inl (lt_of_lt_of_le ha hr.1).ne'

section Operators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Weighted second-order radial operator
$(\mathfrak{L}_\alpha f)(r) = f''(r) + \frac{\alpha}{r} f'(r)$ on $\mathbb{R}$. -/
noncomputable def weightedRadialLaplacian (α : ℝ) (f : ℝ → 𝕜) (r : ℝ) : 𝕜 :=
  iteratedDeriv 2 f r + (α / r) • deriv f r

theorem weightedRadialLaplacian_def (α : ℝ) (f : ℝ → 𝕜) :
    weightedRadialLaplacian α f = fun r ↦ iteratedDeriv 2 f r + (α / r) • deriv f r := by rfl

@[simp] theorem weightedRadialLaplacian_apply (α : ℝ) (f : ℝ → 𝕜) (r : ℝ) :
    weightedRadialLaplacian α f r = iteratedDeriv 2 f r + (α / r) • deriv f r := by rfl

theorem weightedRadialLaplacian_zero_left (f : ℝ → 𝕜) (r : ℝ) :
    weightedRadialLaplacian 0 f r = iteratedDeriv 2 f r := by simp

@[simp] theorem weightedRadialLaplacian_zero (f : ℝ → 𝕜) :
    weightedRadialLaplacian 0 f = iteratedDeriv 2 f := by ext r; simp

/-- First-order weighted Rellich remainder operator $f^*(r) = f'(r) + \frac{\beta - 3}{2r} f(r)$. -/
noncomputable def halfLineRellichStar (β : ℝ) (f : ℝ → 𝕜) (r : ℝ) : 𝕜 :=
  deriv f r + ((β - 3) / (2 * r)) • f r

theorem halfLineRellichStar_def (β : ℝ) (f : ℝ → 𝕜) :
    halfLineRellichStar β f = fun r ↦ deriv f r + ((β - 3) / (2 * r)) • f r := by rfl

@[simp] theorem halfLineRellichStar_apply (β : ℝ) (f : ℝ → 𝕜) (r : ℝ) :
    halfLineRellichStar β f r = deriv f r + ((β - 3) / (2 * r)) • f r := by rfl

theorem halfLineRellichStar_eq_hardyConst (β : ℝ) (f : ℝ → 𝕜) (r : ℝ) :
    halfLineRellichStar β f r = deriv f r + ((hardyConst (β + 1) - 1) / r) • f r := by
  rw [halfLineRellichStar_apply, hardyConst_add_one_sub_one, div_div]

/-- Second-order weighted Rellich remainder operator
$f^\#(r) = f''(r) + \frac{\beta - 2}{r} f'(r) + \frac{(\beta - 3)^2}{4r^2} f(r)$. -/
noncomputable def halfLineRellichSharp (β : ℝ) (f : ℝ → 𝕜) (r : ℝ) : 𝕜 :=
  iteratedDeriv 2 f r + ((β - 2) / r) • deriv f r + ((β - 3) ^ 2 / (4 * r ^ 2)) • f r

theorem halfLineRellichSharp_def (β : ℝ) (f : ℝ → 𝕜) :
    halfLineRellichSharp β f = fun r ↦
      iteratedDeriv 2 f r + ((β - 2) / r) • deriv f r + ((β - 3) ^ 2 / (4 * r ^ 2)) • f r := by
  rfl

@[simp] theorem halfLineRellichSharp_apply (β : ℝ) (f : ℝ → 𝕜) (r : ℝ) :
    halfLineRellichSharp β f r =
      iteratedDeriv 2 f r + ((β - 2) / r) • deriv f r + ((β - 3) ^ 2 / (4 * r ^ 2)) • f r := by
  rfl

/-- Pointwise algebraic identity relating $\mathfrak{L}_\alpha f + \mathbf{C}_{\alpha,\beta} f/r^2$,
$f^\#$, and $f^*/r$ away from $r = 0$:
$\mathfrak{L}_\alpha f(r) + \frac{\mathbf{C}_{\alpha,\beta}}{r^2} f(r) =
f^\#(r) - (\beta - \alpha - 2) \frac{f^*(r)}{r}$. -/
theorem weightedRadialLaplacian_add_const_eq_halfLineRellichSharp_sub (α β : ℝ)
    (f : ℝ → 𝕜) {r : ℝ} (hr : r ≠ 0) :
    weightedRadialLaplacian α f r + (weightedRellichConst α β / r ^ 2) • f r =
      halfLineRellichSharp β f r - (β - α - 2) • (r⁻¹ • halfLineRellichStar β f r) := by
  rw [weightedRadialLaplacian_apply, halfLineRellichSharp_apply, halfLineRellichStar_apply,
    weightedRellichConst_def]
  simp only [smul_add, smul_smul]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hc1 : α / r = (β - 2) / r - (β - α - 2) * r⁻¹ := by field_simp [hr]; ring
  have hc2 : (β - 3) * (2 * α - β + 1) / 4 / r ^ 2 =
      (β - 3) ^ 2 / (4 * r ^ 2) - (β - α - 2) * (r⁻¹ * ((β - 3) / (2 * r))) := by
    field_simp [hr, hr2]; ring
  rw [hc1, hc2, sub_smul, sub_smul]; abel

/-- First-order factorization of $f^\#$ in terms of $f^*$ away from $r = 0$: for a $C^2$ map $f$,
$f^\#(r) = (f^*)'(r) + \frac{\beta - 1}{2r} f^*(r)$. -/
theorem halfLineRellichSharp_eq_deriv_halfLineRellichStar (β : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : r ≠ 0) :
    halfLineRellichSharp β f r =
      deriv (halfLineRellichStar β f) r + ((β - 1) / (2 * r)) • halfLineRellichStar β f r := by
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f r) r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdf1.differentiable one_ne_zero r).hasDerivAt
  have hd_coef : HasDerivAt (fun s : ℝ ↦ (β - 3) / (2 * s)) (-(β - 3) / (2 * r ^ 2)) r := by
    have hfun : (fun s : ℝ ↦ (β - 3) / (2 * s)) = fun s ↦ ((β - 3) / 2) * s⁻¹ := by ext s; ring
    rw [hfun]
    convert (hasDerivAt_inv hr).const_mul ((β - 3) / 2) using 1
    field_simp [hr]
  have hd_star : HasDerivAt (halfLineRellichStar β f)
      (iteratedDeriv 2 f r + ((β - 3) / (2 * r)) • deriv f r +
        (-(β - 3) / (2 * r ^ 2)) • f r) r := by
    rw [halfLineRellichStar_def]
    convert hd_df.add (hd_coef.smul ((hf.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt)
      using 1
    abel
  rw [hd_star.deriv, halfLineRellichStar_apply, halfLineRellichSharp_apply, smul_add, smul_smul]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hc1 : (β - 3) / (2 * r) + (β - 1) / (2 * r) = (β - 2) / r := by field_simp [hr]; ring
  have hc2 : -(β - 3) / (2 * r ^ 2) + (β - 1) / (2 * r) * ((β - 3) / (2 * r)) =
      (β - 3) ^ 2 / (4 * r ^ 2) := by field_simp [hr, hr2]; ring
  rw [← hc1, ← hc2, add_smul, add_smul]; abel

end Operators

section ProofIdentities

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma zero_jets_of_eventuallyEq_zero {f : ℝ → 𝕜} {r : ℝ} (h : f =ᶠ[𝓝 r] 0) :
    f r = 0 ∧ deriv f r = 0 ∧ iteratedDeriv 2 f r = 0 := by
  refine ⟨h.eq_of_nhds, by simpa using h.deriv_eq, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv f =ᶠ[𝓝 r] (0 : ℝ → 𝕜) := h.deriv.trans (Eventually.of_forall fun _ ↦ by simp)
  simpa using hd.deriv_eq

private lemma weighted_norm_inv_pow_sq (β : ℝ) (k : ℕ) (g : ℝ → 𝕜) :
    weightedHalfLineNorm β (fun r ↦ (r ^ k)⁻¹ • g r) ^ 2 =
      weightedHalfLineNorm (β - (2 * k : ℕ)) g ^ 2 := by
  rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hpk : 0 ≤ r ^ k := pow_nonneg hr0.le k
  have hne : r ^ (2 * k) ≠ 0 := pow_ne_zero _ hr0.ne'
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpk), mul_pow, inv_pow, ← pow_mul,
    mul_comm k 2, Real.rpow_sub hr0, Real.rpow_natCast]
  field_simp [hne]

private lemma re_conj_real_smul_mul (c : ℝ) (z w : 𝕜) :
    RCLike.re (conj (c • z) * w) = c * RCLike.re (conj z * w) := by
  rw [RCLike.real_smul_eq_coe_mul, RingHom.map_mul, RCLike.conj_ofReal, mul_assoc,
    ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]

private lemma re_conj_mul_real_smul (c : ℝ) (z w : 𝕜) :
    RCLike.re (conj z * (c • w)) = c * RCLike.re (conj z * w) := by
  rw [RCLike.real_smul_eq_coe_mul, mul_left_comm, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]

private lemma integrableOn_weighted_conj_mul_of_outside_Ioo (β : ℝ) {u v : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 < a) (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hzero : ∀ r, r ∉ Ioo a b → u r = 0 ∨ v r = 0) :
    IntegrableOn (fun r ↦ (r ^ β) • (conj (u r) * v r)) (Ioi (0 : ℝ)) :=
  integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo
    ((continuousOn_rpow_Icc_of_pos ha β).smul
      ((RCLike.conjCLE.continuous.comp_continuousOn hu).mul hv))
    fun r hr ↦ by
      rcases hzero r hr with hu0 | hv0
      · simp [hu0]
      · simp [hv0]

private lemma integrableOn_re_weighted_conj_mul_of_outside_Ioo (β : ℝ) {u v : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 < a) (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hzero : ∀ r, r ∉ Ioo a b → u r = 0 ∨ v r = 0) :
    IntegrableOn (fun r ↦ RCLike.re (conj (u r) * v r) * r ^ β) (Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun
    (RCLike.reCLM.integrable_comp (integrableOn_weighted_conj_mul_of_outside_Ioo β ha hu hv hzero))
    (fun r _ ↦ by dsimp; rw [RCLike.smul_re, mul_comm]) measurableSet_Ioi

private lemma integrableOn_weighted_norm_sq_of_outside_Ioo (β : ℝ) {g : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 < a) (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ r, r ∉ Ioo a b → g r = 0) :
    IntegrableOn (fun r ↦ ‖g r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ)) :=
  integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo
    ((hg.norm.pow 2).mul (continuousOn_rpow_Icc_of_pos ha β))
    fun r hr ↦ by simp [hg0 r hr]

private lemma continuousOn_div_pow_smul {a : ℝ} (b : ℝ) (ha : 0 < a) (c : ℝ) (k : ℕ)
    {g : ℝ → 𝕜} (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun r ↦ (c / r ^ k) • g r) (Icc a b) :=
  (continuousOn_const.div (continuousOn_id.pow k) fun r (hr : r ∈ Icc a b) ↦
    pow_ne_zero k (lt_of_lt_of_le ha hr.1).ne').smul hg

private lemma continuousOn_inv_pow_smul {a : ℝ} (b : ℝ) (ha : 0 < a) (k : ℕ)
    {g : ℝ → 𝕜} (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun r ↦ (r ^ k)⁻¹ • g r) (Icc a b) :=
  ((continuousOn_id.pow k).inv₀ fun r (hr : r ∈ Icc a b) ↦
    pow_ne_zero k (lt_of_lt_of_le ha hr.1).ne').smul hg

private lemma continuousOn_ops_Icc {a : ℝ} (b : ℝ) (ha : 0 < a) (α β : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) :
    ContinuousOn (weightedRadialLaplacian α f) (Icc a b) ∧
    ContinuousOn (halfLineRellichStar β f) (Icc a b) ∧
    ContinuousOn (halfLineRellichSharp β f) (Icc a b) := by
  have hdf : Continuous (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2).continuous
  have hd2f : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  refine ⟨hd2f.continuousOn.add (by
      simpa only [pow_one] using continuousOn_div_pow_smul b ha α 1 hdf.continuousOn),
    hdf.continuousOn.add ((continuousOn_div_pow_smul b ha ((β - 3) / 2) 1
      hf.continuous.continuousOn).congr fun r _ ↦ by simp [div_div]),
    (hd2f.continuousOn.add (by
      simpa only [pow_one] using continuousOn_div_pow_smul b ha (β - 2) 1 hdf.continuousOn)).add
      ((continuousOn_div_pow_smul b ha ((β - 3) ^ 2 / 4) 2 hf.continuous.continuousOn).congr
        fun r _ ↦ by simp [div_div])⟩

/-- First integration-by-parts identity for $\|f/r^2\|_{L_\beta^2}^2$ when $\beta \ne 3$:
$\left\|\frac{f}{r^2}\right\|_{L_\beta^2}^2 =
-\frac{2}{\beta - 3}\Re\int_0^\infty \overline{f(r)} f'(r) r^{\beta - 3}\,\mathrm{d}r$. -/
theorem weighted_div_sq_first_ibp {β : ℝ} (hβ3 : β ≠ 3) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      -(2 / (β - 3)) * RCLike.re (weightedHalfLineInner (β - 3) f (deriv f)) := by
  obtain ⟨a, b, ha, _, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hint := integrableOn_weighted_conj_mul_of_outside_Ioo (β - 3) (a := a) (b := b) ha
    hf.continuous.continuousOn (hf.continuous_deriv le_rfl).continuousOn
    fun r hr ↦ Or.inl (hzero r hr).eq_of_nhds
  rw [weighted_norm_inv_pow_sq β 2 f, re_weightedHalfLineInner_of_integrableOn hint,
    weightedHalfLineNorm_sq]
  have hibp := integral_two_mul_re_conj_mul_deriv_rpow_eq hf hsupp ht (β - 3)
  have h1 : ∫ r in Ioi (0 : ℝ), RCLike.re (conj (f r) * deriv f r) * r ^ (β - 3) =
      (1 / 2) * ∫ r in Ioi (0 : ℝ), 2 * RCLike.re (conj (f r) * deriv f r) * r ^ (β - 3) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hexp : β - ((2 * 2 : ℕ) : ℝ) = β - 3 - 1 := by push_cast; ring
  have hne : β - 3 ≠ 0 := sub_ne_zero.mpr hβ3
  rw [hexp, h1, hibp]
  field_simp [hne]

/-- Double integration-by-parts identity for $\|f/r^2\|_{L_\beta^2}^2$ when $\beta \ne 2$ and
$\beta \ne 3$:
$\left\|\frac{f}{r^2}\right\|_{L_\beta^2}^2 =
\frac{2}{(\beta - 2)(\beta - 3)}\left(\left\|\frac{f'}{r}\right\|_{L_\beta^2}^2 +
\Re\left\langle \frac{f}{r^2}, f''\right\rangle_{L_\beta^2}\right)$. -/
theorem weighted_div_sq_second_ibp {β : ℝ} (hβ2 : β ≠ 2) (hβ3 : β ≠ 3) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      2 / ((β - 2) * (β - 3)) *
        (weightedHalfLineNorm β (fun r ↦ r⁻¹ • deriv f r) ^ 2 +
          RCLike.re (weightedHalfLineInner β (fun r ↦ (r ^ 2)⁻¹ • f r) (iteratedDeriv 2 f))) := by
  obtain ⟨a, b, ha, hab, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 ∧ deriv f r = 0 ∧ iteratedDeriv 2 f r = 0 :=
    fun r hr ↦ zero_jets_of_eventuallyEq_zero (hzero r hr)
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have hint_inner1 := integrableOn_weighted_conj_mul_of_outside_Ioo (β - 3) (a := a) (b := b) ha
    hf.continuous.continuousOn hdf1.continuous.continuousOn fun r hr ↦ Or.inl (hf0 r hr).1
  have hint_inner2 := integrableOn_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha
    (continuousOn_inv_pow_smul b ha 2 hf.continuous.continuousOn)
    (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn fun r hr ↦ Or.inl (by simp [(hf0 r hr).1])
  rw [weighted_div_sq_first_ibp hβ3 (hf.of_le one_le_two) hsupp ht,
    re_weightedHalfLineInner_of_integrableOn hint_inner1,
    re_weightedHalfLineInner_of_integrableOn hint_inner2, weightedHalfLineNorm_sq]
  let Φ : ℝ → ℝ := fun r ↦ RCLike.re (conj (f r) * deriv f r) * r ^ (β - 2)
  let ψ1 : ℝ → ℝ := fun r ↦
    (‖deriv f r‖ ^ 2 + RCLike.re (conj (f r) * iteratedDeriv 2 f r)) * r ^ (β - 2)
  let ψ2 : ℝ → ℝ := fun r ↦ (β - 2) * (RCLike.re (conj (f r) * deriv f r) * r ^ (β - 3))
  have hc1 : ContinuousOn ψ1 (Icc a b) :=
    (((hdf1.continuous.norm.pow 2).add (RCLike.reCLM.continuous.comp
      ((RCLike.conjCLE.continuous.comp hf.continuous).mul
        (hf.continuous_iteratedDeriv 2 le_rfl)))).continuousOn).mul
      (continuousOn_rpow_Icc_of_pos ha (β - 2))
  have hc_re1 : ContinuousOn (fun r ↦ RCLike.re (conj (f r) * deriv f r) * r ^ (β - 3))
      (Icc a b) :=
    ((RCLike.reCLM.continuous.comp
      ((RCLike.conjCLE.continuous.comp hf.continuous).mul hdf1.continuous)).continuousOn).mul
      (continuousOn_rpow_Icc_of_pos ha (β - 3))
  have hi1 := integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo hc1
    fun r hr ↦ by simp [ψ1, (hf0 r hr).1, (hf0 r hr).2.1]
  have hi2 := integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo hc_re1
    fun r hr ↦ by simp [(hf0 r hr).1]
  have hftc := (setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo (Φ := Φ) (ψ := ψ1 + ψ2)
    ha hab.le (by simp [Φ, (hf0 a (by simp)).1]) (by simp [Φ, (hf0 b (by simp)).1])
    (fun r hr ↦ by simp [ψ1, ψ2, (hf0 r hr).1, (hf0 r hr).2.1])
    (hc1.add (continuousOn_const.mul hc_re1))
    (fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      have hd_f := ((hf.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt
      have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f r) r := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdf1.differentiable one_ne_zero r).hasDerivAt
      convert (hasDerivAt_re_conj_mul hd_f hd_df).mul
        (Real.hasDerivAt_rpow_const (x := r) (p := β - 2) (Or.inl hr_pos.ne')) using 1
      dsimp [ψ1, ψ2]
      have hnorm : RCLike.re (conj (deriv f r) * deriv f r) = ‖deriv f r‖ ^ 2 := by
        simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_im]
      rw [hnorm, show β - 2 - 1 = β - 3 by ring]; ring)).2
  have hsplit1 : ∫ r in Ioi (0 : ℝ), ψ1 r =
      (∫ r in Ioi (0 : ℝ), ‖r⁻¹ • deriv f r‖ ^ 2 * r ^ β) +
        ∫ r in Ioi (0 : ℝ),
          RCLike.re (conj ((r ^ 2)⁻¹ • f r) * iteratedDeriv 2 f r) * r ^ β := by
    have h_a := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha
      (by simpa only [pow_one] using continuousOn_inv_pow_smul b ha 1 hdf1.continuous.continuousOn)
      fun r hr ↦ by simp [(hf0 r hr).2.1]
    have h_b := integrableOn_re_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha
      (continuousOn_inv_pow_smul b ha 2 hf.continuous.continuousOn)
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn fun r hr ↦ Or.inl (by simp [(hf0 r hr).1])
    rw [← integral_add h_a h_b]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    dsimp [ψ1]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), mul_pow, inv_pow,
      re_conj_real_smul_mul, show β - 2 = β - (2 : ℕ) by norm_num, Real.rpow_sub hr0,
      Real.rpow_natCast]
    field_simp [hr0.ne']
  have hadd := integral_add hi1 (hi2.const_mul (β - 2))
  dsimp only [Pi.add_apply] at hftc
  rw [hadd, integral_const_mul, hsplit1] at hftc
  have hne2 : β - 2 ≠ 0 := sub_ne_zero.mpr hβ2
  have hne3 : β - 3 ≠ 0 := sub_ne_zero.mpr hβ3
  have halg : ∀ X Y : ℝ, Y + (β - 2) * X = 0 →
      -(2 / (β - 3)) * X = 2 / ((β - 2) * (β - 3)) * Y := fun X Y hXY ↦ by
    have hX : X = -(Y / (β - 2)) := by
      apply mul_left_cancel₀ hne2
      have hmul : (β - 2) * -(Y / (β - 2)) = -Y := by field_simp [hne2]
      linarith
    rw [hX]; field_simp [hne2, hne3]
  exact halg _ _ hftc

/-- Decomposition of $\|f'/r\|_{L_\beta^2}^2$ into
$(\mathbf{H}_{\beta+1} - 1)^2 \|f/r^2\|_{L_\beta^2}^2$ and $\|f^*/r\|_{L_\beta^2}^2$. -/
theorem weighted_deriv_div_norm_sq_decomp (β : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedHalfLineNorm β (fun r ↦ r⁻¹ • deriv f r) ^ 2 =
      (hardyConst (β + 1) - 1) ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 +
        weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 := by
  have hhardy := weighted_hardy_equality_halfLine (β - 2) hf hsupp ht
  have hconst : hardyConst (β - 2 + 1) = hardyConst (β + 1) - 1 := by
    rw [hardyConst_add_one, hardyConst_add_one]; ring
  have h1 : weightedHalfLineNorm (β - 2) (fun r ↦ r⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 := by
    have ha := weighted_norm_inv_pow_sq (β - 2) 1 f
    have hb := weighted_norm_inv_pow_sq β 2 f
    simp only [pow_one] at ha
    have hexp : β - 2 - ((2 * 1 : ℕ) : ℝ) = β - ((2 * 2 : ℕ) : ℝ) := by push_cast; ring
    rw [ha, hb, hexp]
  have h2 : weightedHalfLineNorm (β - 2) (deriv f) ^ 2 =
      weightedHalfLineNorm β (fun r ↦ r⁻¹ • deriv f r) ^ 2 := by
    simpa only [pow_one, Nat.mul_one, Nat.cast_ofNat] using
      (weighted_norm_inv_pow_sq β 1 (deriv f)).symm
  have h3 : weightedHalfLineNorm (β - 2)
      (fun r ↦ deriv f r + (hardyConst (β - 2 + 1) / r) • f r) ^ 2 =
      weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 := by
    rw [hconst]
    have hb := weighted_norm_inv_pow_sq β 1 (halfLineRellichStar β f)
    simp only [pow_one, Nat.mul_one, Nat.cast_ofNat] at hb
    rw [hb]
    congr 2; ext r; exact (halfLineRellichStar_eq_hardyConst β f r).symm
  rw [h3, hconst, h1, h2] at hhardy
  linarith

/-- Decomposition of $\Re\langle f/r^2, f''\rangle_{L_\beta^2}$ in terms of $\mathfrak{L}_\alpha f$:
$\Re\left\langle \frac{f}{r^2}, f''\right\rangle_{L_\beta^2} =
\Re\left\langle \frac{f}{r^2}, \mathfrak{L}_\alpha f\right\rangle_{L_\beta^2} +
\frac{\alpha(\beta - 3)}{2}\left\|\frac{f}{r^2}\right\|_{L_\beta^2}^2$. -/
theorem re_weightedHalfLineInner_div_sq_iteratedDeriv_two (α β : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    RCLike.re (weightedHalfLineInner β (fun r ↦ (r ^ 2)⁻¹ • f r) (iteratedDeriv 2 f)) =
      RCLike.re (weightedHalfLineInner β (fun r ↦ (r ^ 2)⁻¹ • f r)
        (weightedRadialLaplacian α f)) +
        α * ((β - 3) / 2) * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 := by
  obtain ⟨a, b, ha, _, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 := fun r hr ↦ (hzero r hr).eq_of_nhds
  have hu_cont := continuousOn_inv_pow_smul b ha 2 hf.continuous.continuousOn
  have hc_La := (continuousOn_ops_Icc b ha α β hf).1
  have hint_d2 := integrableOn_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha hu_cont
    (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn fun r hr ↦ Or.inl (by simp [hf0 r hr])
  have hint_La := integrableOn_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha hu_cont hc_La
    fun r hr ↦ Or.inl (by simp [hf0 r hr])
  rw [weighted_norm_inv_pow_sq β 2 f, re_weightedHalfLineInner_of_integrableOn hint_d2,
    re_weightedHalfLineInner_of_integrableOn hint_La, weightedHalfLineNorm_sq]
  have hibp := integral_two_mul_re_conj_mul_deriv_rpow_eq (hf.of_le one_le_two) hsupp ht (β - 3)
  have hdiff : (∫ r in Ioi (0 : ℝ),
      RCLike.re (conj ((r ^ 2)⁻¹ • f r) * weightedRadialLaplacian α f r) * r ^ β) -
      (∫ r in Ioi (0 : ℝ), RCLike.re (conj ((r ^ 2)⁻¹ • f r) * iteratedDeriv 2 f r) * r ^ β) =
      (α / 2) * ∫ r in Ioi (0 : ℝ), 2 * RCLike.re (conj (f r) * deriv f r) * r ^ (β - 3) := by
    have hre1 := integrableOn_re_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha
      hu_cont hc_La fun r hr ↦ Or.inl (by simp [hf0 r hr])
    have hre2 := integrableOn_re_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha
      hu_cont (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn
      fun r hr ↦ Or.inl (by simp [hf0 r hr])
    rw [← integral_sub hre1 hre2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [weightedRadialLaplacian_apply, mul_add, map_add, add_mul, add_sub_cancel_left,
      re_conj_real_smul_mul, re_conj_mul_real_smul,
      show β - 3 = β - (3 : ℕ) by norm_num, Real.rpow_sub hr0, Real.rpow_natCast]
    field_simp [hr0.ne']
  have hexp : β - ((2 * 2 : ℕ) : ℝ) = β - 3 - 1 := by push_cast; ring
  rw [hibp, ← hexp] at hdiff
  linarith

/-- Sharp $\beta = 2$ inner-product identities: for every $C^2$ function $f$ with compact
support in $(0, \infty)$,
$\Re\left\langle \frac{f}{r^2}, f''\right\rangle_{L_2^2} = -\left\|\frac{f'}{r}\right\|_{L_2^2}^2$
and $\Re\left\langle \frac{f}{r}, \frac{f'}{r}\right\rangle_{L_2^2} = 0$. -/
theorem re_weightedHalfLineInner_div_sq_iteratedDeriv_two_beta_two {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    RCLike.re (weightedHalfLineInner 2 (fun r ↦ (r ^ 2)⁻¹ • f r) (iteratedDeriv 2 f)) =
      -weightedHalfLineNorm 2 (fun r ↦ r⁻¹ • deriv f r) ^ 2 ∧
    RCLike.re (weightedHalfLineInner 2 (fun r ↦ r⁻¹ • f r) (fun r ↦ r⁻¹ • deriv f r)) = 0 := by
  obtain ⟨a, b, ha, hab, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 ∧ deriv f r = 0 ∧ iteratedDeriv 2 f r = 0 :=
    fun r hr ↦ zero_jets_of_eventuallyEq_zero (hzero r hr)
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  refine ⟨?_, ?_⟩
  · have hint := integrableOn_weighted_conj_mul_of_outside_Ioo 2 (a := a) (b := b) ha
      (continuousOn_inv_pow_smul b ha 2 hf.continuous.continuousOn)
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn fun r hr ↦ Or.inl (by simp [(hf0 r hr).1])
    rw [re_weightedHalfLineInner_of_integrableOn hint, weightedHalfLineNorm_sq]
    let Φ : ℝ → ℝ := fun r ↦ RCLike.re (conj (f r) * deriv f r)
    let ψ1 : ℝ → ℝ := fun r ↦ RCLike.re (conj (f r) * iteratedDeriv 2 f r)
    let ψ2 : ℝ → ℝ := fun r ↦ ‖deriv f r‖ ^ 2
    have hc1 : ContinuousOn ψ1 (Icc a b) :=
      (RCLike.reCLM.continuous.comp ((RCLike.conjCLE.continuous.comp hf.continuous).mul
        (hf.continuous_iteratedDeriv 2 le_rfl))).continuousOn
    have hc2 : ContinuousOn ψ2 (Icc a b) := (hdf1.continuous.norm.pow 2).continuousOn
    have hi1 := integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo hc1
      fun r hr ↦ by simp [ψ1, (hf0 r hr).1]
    have hi2 := integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo hc2
      fun r hr ↦ by simp [ψ2, (hf0 r hr).2.1]
    have hftc := (setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo (Φ := Φ) (ψ := ψ1 + ψ2)
      ha hab.le (by simp [Φ, (hf0 a (by simp)).1]) (by simp [Φ, (hf0 b (by simp)).1])
      (fun r hr ↦ by simp [ψ1, ψ2, (hf0 r hr).1, (hf0 r hr).2.1])
      (hc1.add hc2)
      (fun r _ ↦ by
        have hd_f := ((hf.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt
        have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f r) r := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hdf1.differentiable one_ne_zero r).hasDerivAt
        convert hasDerivAt_re_conj_mul hd_f hd_df using 1
        dsimp [ψ1, ψ2]
        have hnorm : RCLike.re (conj (deriv f r) * deriv f r) = ‖deriv f r‖ ^ 2 := by
          simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_im]
        rw [hnorm]; ring)).2
    have hadd := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at hftc
    rw [hadd] at hftc
    have heq1 : (∫ r in Ioi (0 : ℝ),
        RCLike.re (conj ((r ^ 2)⁻¹ • f r) * iteratedDeriv 2 f r) * r ^ (2 : ℝ)) =
        ∫ r in Ioi (0 : ℝ), ψ1 r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      dsimp [ψ1]
      rw [Real.rpow_two, re_conj_real_smul_mul]
      field_simp [hr0.ne']
    have heq2 : (∫ r in Ioi (0 : ℝ), ‖r⁻¹ • deriv f r‖ ^ 2 * r ^ (2 : ℝ)) =
        ∫ r in Ioi (0 : ℝ), ψ2 r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      dsimp [ψ2]
      rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), mul_pow, inv_pow]
      field_simp [hr0.ne']
    rw [heq1, heq2]; linarith
  · have hint := integrableOn_weighted_conj_mul_of_outside_Ioo 2 (a := a) (b := b) ha
      (by simpa only [pow_one] using continuousOn_inv_pow_smul b ha 1 hf.continuous.continuousOn)
      (by simpa only [pow_one] using continuousOn_inv_pow_smul b ha 1 hdf1.continuous.continuousOn)
      fun r hr ↦ Or.inl (by simp [(hf0 r hr).1])
    rw [re_weightedHalfLineInner_of_integrableOn hint]
    have hibp := integral_two_mul_re_conj_mul_deriv_rpow_eq (hf.of_le one_le_two) hsupp ht 0
    simp only [neg_zero, zero_mul] at hibp
    have heq : (∫ r in Ioi (0 : ℝ),
        RCLike.re (conj (r⁻¹ • f r) * (r⁻¹ • deriv f r)) * r ^ (2 : ℝ)) =
        (1 / 2) * ∫ r in Ioi (0 : ℝ), 2 * RCLike.re (conj (f r) * deriv f r) * r ^ (0 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      rw [Real.rpow_two, Real.rpow_zero, re_conj_real_smul_mul, re_conj_mul_real_smul]
      field_simp [hr0.ne']
    rw [heq, hibp, mul_zero]

end ProofIdentities

section WeightedRellichTheorems

variable {𝕜 : Type*} [RCLike 𝕜]

/-- First weighted Rellich equality on the open half line $(0, \infty)$: for all
$\alpha, \beta \in \mathbb{R}$ and every $C^2$ function $f$ with compact support in $(0, \infty)$,
$\mathbf{C}_{\alpha,\beta}^2 \left\|\frac{f}{r^2}\right\|_{L_\beta^2}^2 =
\|\mathfrak{L}_\alpha f\|_{L_\beta^2}^2 -
\left\|\mathfrak{L}_\alpha f + \mathbf{C}_{\alpha,\beta}\frac{f}{r^2}\right\|_{L_\beta^2}^2 -
2\mathbf{C}_{\alpha,\beta}\left\|\frac{f^*}{r}\right\|_{L_\beta^2}^2$. -/
theorem weighted_rellich_equality_first (α β : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedRellichConst α β ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm β (weightedRadialLaplacian α f) ^ 2 -
        weightedHalfLineNorm β
          (fun r ↦ weightedRadialLaplacian α f r + (weightedRellichConst α β / r ^ 2) • f r) ^ 2 -
        2 * weightedRellichConst α β *
          weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 := by
  obtain ⟨a, b, ha, hab, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq, weightedHalfLineNorm_sq,
    weightedHalfLineNorm_sq]
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 ∧ deriv f r = 0 ∧ iteratedDeriv 2 f r = 0 :=
    fun r hr ↦ zero_jets_of_eventuallyEq_zero (hzero r hr)
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  obtain ⟨hc_La, hc_s, _⟩ := continuousOn_ops_Icc b ha α β hf
  have hc_star : ContinuousOn (fun r ↦ r⁻¹ • halfLineRellichStar β f r) (Icc a b) := by
    simpa only [pow_one] using continuousOn_inv_pow_smul b ha 1 hc_s
  set C := weightedRellichConst α β
  have hi_div := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha
    (continuousOn_inv_pow_smul b ha 2 hf.continuous.continuousOn) fun r hr ↦ by simp [(hf0 r hr).1]
  have hi_La := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha hc_La
    fun r hr ↦ by simp [weightedRadialLaplacian_apply, (hf0 r hr).2.1, (hf0 r hr).2.2]
  have hi_sum := integrableOn_weighted_norm_sq_of_outside_Ioo β
    (g := fun r ↦ weightedRadialLaplacian α f r + (C / r ^ 2) • f r) (a := a) (b := b) ha
    (hc_La.add (continuousOn_div_pow_smul b ha C 2 hf.continuous.continuousOn)) fun r hr ↦ by
      simp [weightedRadialLaplacian_apply, (hf0 r hr).1, (hf0 r hr).2.1, (hf0 r hr).2.2]
  have hi_star := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha hc_star
    fun r hr ↦ by simp [halfLineRellichStar_apply, (hf0 r hr).1, (hf0 r hr).2.1]
  let Φ : ℝ → ℝ := fun r ↦ C * ((α - 1) * ‖f r‖ ^ 2 * r ^ (β - 3) +
    2 * RCLike.re (conj (f r) * deriv f r) * r ^ (β - 2))
  let ψ : ℝ → ℝ := fun r ↦
    C ^ 2 * (‖(r ^ 2)⁻¹ • f r‖ ^ 2 * r ^ β) -
      (‖weightedRadialLaplacian α f r‖ ^ 2 * r ^ β -
        ‖weightedRadialLaplacian α f r + (C / r ^ 2) • f r‖ ^ 2 * r ^ β -
        2 * C * (‖r⁻¹ • halfLineRellichStar β f r‖ ^ 2 * r ^ β))
  have hψ_eq : ∀ r > 0, ψ r = C * (
      (α - 1) * (2 * RCLike.re (conj (f r) * deriv f r) * r ^ (β - 3) +
        (β - 3) * ‖f r‖ ^ 2 * r ^ (β - 4)) +
      2 * ((‖deriv f r‖ ^ 2 + RCLike.re (conj (f r) * iteratedDeriv 2 f r)) * r ^ (β - 2) +
        (β - 2) * RCLike.re (conj (f r) * deriv f r) * r ^ (β - 3))) := by
    intro r hr
    have hne : r ≠ 0 := hr.ne'
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hne
    dsimp only [ψ]
    have hnorm_sum : ‖weightedRadialLaplacian α f r + (C / r ^ 2) • f r‖ ^ 2 =
        ‖weightedRadialLaplacian α f r‖ ^ 2 +
          2 * (C / r ^ 2) * RCLike.re (conj (f r) * weightedRadialLaplacian α f r) +
          (C / r ^ 2) ^ 2 * ‖f r‖ ^ 2 := by
      simp only [RCLike.norm_sq_eq_def, map_add, RCLike.smul_re, RCLike.smul_im, RCLike.mul_re,
        RCLike.conj_re, RCLike.conj_im]
      ring
    have hre_La : RCLike.re (conj (f r) * weightedRadialLaplacian α f r) =
        RCLike.re (conj (f r) * iteratedDeriv 2 f r) +
          (α / r) * RCLike.re (conj (f r) * deriv f r) := by
      rw [weightedRadialLaplacian_apply, mul_add, map_add, re_conj_mul_real_smul]
    have hnorm_star : ‖r⁻¹ • halfLineRellichStar β f r‖ ^ 2 =
        r⁻¹ ^ 2 * (‖deriv f r‖ ^ 2 + 2 * ((β - 3) / (2 * r)) * RCLike.re (conj (f r) * deriv f r) +
          ((β - 3) / (2 * r)) ^ 2 * ‖f r‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow,
        halfLineRellichStar_apply]
      congr 1
      simp only [RCLike.norm_sq_eq_def, map_add, RCLike.smul_re, RCLike.smul_im, RCLike.mul_re,
        RCLike.conj_re, RCLike.conj_im]
      ring
    have hnorm_div : ‖(r ^ 2)⁻¹ • f r‖ ^ 2 = (r ^ 2)⁻¹ ^ 2 * ‖f r‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), mul_pow]
    have hr2 : r ^ β / r ^ 2 = r ^ (β - 2) := by
      rw [show β - 2 = β - (2 : ℕ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast]
    have hr3 : r ^ β / r ^ 3 = r ^ (β - 3) := by
      rw [show β - 3 = β - (3 : ℕ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast]
    have hr4 : r ^ β / r ^ 4 = r ^ (β - 4) := by
      rw [show β - 4 = β - (4 : ℕ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast]
    have h2C : 2 * C + (β - 3) ^ 2 / 2 = (α - 1) * (β - 3) := by
      dsimp [C]; rw [weightedRellichConst_def]; ring
    calc
      C ^ 2 * (‖(r ^ 2)⁻¹ • f r‖ ^ 2 * r ^ β) -
          (‖weightedRadialLaplacian α f r‖ ^ 2 * r ^ β -
            ‖weightedRadialLaplacian α f r + (C / r ^ 2) • f r‖ ^ 2 * r ^ β -
            2 * C * (‖r⁻¹ • halfLineRellichStar β f r‖ ^ 2 * r ^ β))
        = C * ((2 * C + (β - 3) ^ 2 / 2) * ‖f r‖ ^ 2 * (r ^ β / r ^ 4) +
            2 * (α + β - 3) * RCLike.re (conj (f r) * deriv f r) * (r ^ β / r ^ 3) +
            2 * (‖deriv f r‖ ^ 2 + RCLike.re (conj (f r) * iteratedDeriv 2 f r)) *
              (r ^ β / r ^ 2)) := by
          rw [hnorm_div, hnorm_sum, hre_La, hnorm_star]; field_simp [hne, hr2_ne]; ring
      _ = _ := by rw [hr2, hr3, hr4, h2C]; ring
  have hcont_ψ : ContinuousOn ψ (Icc a b) :=
    (((((continuousOn_inv_pow_smul b ha 2 hf.continuous.continuousOn).norm.pow 2).mul
      (continuousOn_rpow_Icc_of_pos ha β)).const_mul (C ^ 2))).sub <|
      (((hc_La.norm.pow 2).mul (continuousOn_rpow_Icc_of_pos ha β)).sub
        (((hc_La.add (continuousOn_div_pow_smul b ha C 2
          hf.continuous.continuousOn)).norm.pow 2).mul
          (continuousOn_rpow_Icc_of_pos ha β))).sub
        (((hc_star.norm.pow 2).mul (continuousOn_rpow_Icc_of_pos ha β)).const_mul (2 * C))
  have hftc := (setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo (Φ := Φ) (ψ := ψ)
    ha hab.le (by simp [Φ, (hf0 a (by simp)).1]) (by simp [Φ, (hf0 b (by simp)).1])
    (fun r hr ↦ by
      simp [ψ, weightedRadialLaplacian_apply, halfLineRellichStar_apply,
        (hf0 r hr).1, (hf0 r hr).2.1, (hf0 r hr).2.2])
    hcont_ψ
    (fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      rw [hψ_eq r hr_pos]
      have hd_f := ((hf.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt
      have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f r) r := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdf1.differentiable one_ne_zero r).hasDerivAt
      have hdA := ((hasDerivAt_norm_sq_rclike hd_f).const_mul (α - 1)).mul
        (Real.hasDerivAt_rpow_const (x := r) (p := β - 3) (Or.inl hr_pos.ne'))
      have hdB := ((hasDerivAt_re_conj_mul hd_f hd_df).const_mul 2).mul
        (Real.hasDerivAt_rpow_const (x := r) (p := β - 2) (Or.inl hr_pos.ne'))
      convert (hdA.add hdB).const_mul C using 1
      have hnorm : RCLike.re (conj (deriv f r) * deriv f r) = ‖deriv f r‖ ^ 2 := by
        simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_im]
      rw [hnorm, show β - 3 - 1 = β - 4 by ring, show β - 2 - 1 = β - 3 by ring]; ring)).2
  have hs1 := integral_sub hi_La hi_sum
  have hs2 := integral_sub (hi_La.sub hi_sum) (hi_star.const_mul (2 * C))
  have hs3 := integral_sub (hi_div.const_mul (C ^ 2))
    ((hi_La.sub hi_sum).sub (hi_star.const_mul (2 * C)))
  dsimp only [Pi.sub_apply] at hs1 hs2 hs3
  rw [hs1, integral_const_mul] at hs2
  rw [integral_const_mul, hs2] at hs3
  change ∫ r in Ioi 0, ψ r = _ at hs3
  linarith

/-- Inner-product representation of $\|f/r^2\|_{L_\beta^2}^2$ when
$\mathbf{C}_{\alpha,\beta} \ne 0$:
$\left\|\frac{f}{r^2}\right\|_{L_\beta^2}^2 =
-\frac{1}{\mathbf{C}_{\alpha,\beta}}
\Re\left\langle \frac{f}{r^2}, \mathfrak{L}_\alpha f\right\rangle_{L_\beta^2} -
\frac{1}{\mathbf{C}_{\alpha,\beta}}\left\|\frac{f^*}{r}\right\|_{L_\beta^2}^2$. -/
theorem weighted_div_sq_eq_neg_inv_const_re_inner_sub {α β : ℝ}
    (hC : weightedRellichConst α β ≠ 0) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      -(1 / weightedRellichConst α β) *
        RCLike.re (weightedHalfLineInner β (fun r ↦ (r ^ 2)⁻¹ • f r)
          (weightedRadialLaplacian α f)) -
      (1 / weightedRellichConst α β) *
        weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 := by
  obtain ⟨a, b, ha, _, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 ∧ deriv f r = 0 ∧ iteratedDeriv 2 f r = 0 :=
    fun r hr ↦ zero_jets_of_eventuallyEq_zero (hzero r hr)
  have hc_u := continuousOn_inv_pow_smul b ha 2 hf.continuous.continuousOn
  have hc_La := (continuousOn_ops_Icc b ha α β hf).1
  have hint_inner := integrableOn_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha hc_u hc_La
    fun r hr ↦ Or.inl (by simp [(hf0 r hr).1])
  have hr1 := weighted_rellich_equality_first α β hf hsupp ht
  set C := weightedRellichConst α β
  have hexp_sum : weightedHalfLineNorm β
      (fun r ↦ weightedRadialLaplacian α f r + (C / r ^ 2) • f r) ^ 2 =
      weightedHalfLineNorm β (weightedRadialLaplacian α f) ^ 2 +
        2 * C * RCLike.re (weightedHalfLineInner β (fun r ↦ (r ^ 2)⁻¹ • f r)
          (weightedRadialLaplacian α f)) +
        C ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 := by
    rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq, weightedHalfLineNorm_sq,
      re_weightedHalfLineInner_of_integrableOn hint_inner]
    have hi_La := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha hc_La
      fun r hr ↦ by simp [weightedRadialLaplacian_apply, (hf0 r hr).2.1, (hf0 r hr).2.2]
    have hi_re := integrableOn_re_weighted_conj_mul_of_outside_Ioo β (a := a) (b := b) ha
      hc_u hc_La fun r hr ↦ Or.inl (by simp [(hf0 r hr).1])
    have hi_div := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha hc_u
      fun r hr ↦ by simp [(hf0 r hr).1]
    have ha1 := integral_add hi_La (hi_re.const_mul (2 * C))
    have ha2 := integral_add (hi_La.add (hi_re.const_mul (2 * C))) (hi_div.const_mul (C ^ 2))
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [integral_const_mul] at ha1
    rw [ha1, integral_const_mul] at ha2
    rw [← ha2]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [show (C / r ^ 2) • f r = C • ((r ^ 2)⁻¹ • f r) by rw [smul_smul, div_eq_mul_inv]]
    simp only [RCLike.norm_sq_eq_def, map_add, RCLike.smul_re, RCLike.smul_im,
      RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]; ring
  rw [hexp_sum] at hr1
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have hlin : 2 * C ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      -2 * C * RCLike.re (weightedHalfLineInner β (fun r ↦ (r ^ 2)⁻¹ • f r)
        (weightedRadialLaplacian α f)) -
      2 * C * weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 := by linarith
  have hdiv := congrArg (fun t ↦ t / (2 * C ^ 2)) hlin
  field_simp [hC, hC2] at hdiv ⊢; linarith

/-- Remainder-decomposition identity for $\|f^*/r\|_{L_\beta^2}^2$ when $\beta - \alpha - 2 \ne 0$:
$\left\|\frac{f^*}{r}\right\|_{L_\beta^2}^2 =
\frac{1}{(\beta - \alpha - 2)^2}
\left\|\mathfrak{L}_\alpha f + \mathbf{C}_{\alpha,\beta}\frac{f}{r^2}\right\|_{L_\beta^2}^2 -
\frac{1}{(\beta - \alpha - 2)^2}\|f^\#\|_{L_\beta^2}^2$. -/
theorem weighted_rellichStar_norm_sq_eq {α β : ℝ} (h : β - α - 2 ≠ 0) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 =
      1 / (β - α - 2) ^ 2 *
        weightedHalfLineNorm β
          (fun r ↦ weightedRadialLaplacian α f r + (weightedRellichConst α β / r ^ 2) • f r) ^ 2 -
      1 / (β - α - 2) ^ 2 *
        weightedHalfLineNorm β (halfLineRellichSharp β f) ^ 2 := by
  obtain ⟨a, b, ha, hab, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq, weightedHalfLineNorm_sq]
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 ∧ deriv f r = 0 ∧ iteratedDeriv 2 f r = 0 :=
    fun r hr ↦ zero_jets_of_eventuallyEq_zero (hzero r hr)
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  obtain ⟨hc_La, hc_star, hc_sharp⟩ := continuousOn_ops_Icc b ha α β hf
  have hc_sum : ContinuousOn
      (fun r ↦ weightedRadialLaplacian α f r + (weightedRellichConst α β / r ^ 2) • f r)
      (Icc a b) := hc_La.add
    (continuousOn_div_pow_smul b ha (weightedRellichConst α β) 2 hf.continuous.continuousOn)
  have hc_inv_star : ContinuousOn (fun r ↦ r⁻¹ • halfLineRellichStar β f r) (Icc a b) := by
    simpa only [pow_one] using continuousOn_inv_pow_smul b ha 1 hc_star
  have hi_star := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha hc_inv_star
    fun r hr ↦ by simp [halfLineRellichStar_apply, (hf0 r hr).1, (hf0 r hr).2.1]
  have hi_sum := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha hc_sum
    fun r hr ↦ by simp [weightedRadialLaplacian_apply, (hf0 r hr).1, (hf0 r hr).2.1, (hf0 r hr).2.2]
  have hi_sharp := integrableOn_weighted_norm_sq_of_outside_Ioo β (a := a) (b := b) ha hc_sharp
    fun r hr ↦ by simp [halfLineRellichSharp_apply, (hf0 r hr).1, (hf0 r hr).2.1, (hf0 r hr).2.2]
  let Φ : ℝ → ℝ := fun r ↦ -(β - α - 2) * (‖halfLineRellichStar β f r‖ ^ 2 * r ^ (β - 1))
  let ψ : ℝ → ℝ := fun r ↦
    (‖weightedRadialLaplacian α f r + (weightedRellichConst α β / r ^ 2) • f r‖ ^ 2 * r ^ β -
      ‖halfLineRellichSharp β f r‖ ^ 2 * r ^ β) -
      (β - α - 2) ^ 2 * (‖r⁻¹ • halfLineRellichStar β f r‖ ^ 2 * r ^ β)
  have hψ_eq : ∀ r > 0, ψ r =
      -(β - α - 2) *
        (2 * RCLike.re (conj (halfLineRellichStar β f r) *
          deriv (halfLineRellichStar β f) r) * r ^ (β - 1) +
          (β - 1) * ‖halfLineRellichStar β f r‖ ^ 2 * r ^ (β - 2)) := by
    intro r hr
    have hne : r ≠ 0 := hr.ne'
    dsimp only [ψ]
    rw [weightedRadialLaplacian_add_const_eq_halfLineRellichSharp_sub α β f hne]
    set U := halfLineRellichSharp β f r
    set S := halfLineRellichStar β f r
    have hdiff_norm : ‖U - (β - α - 2) • (r⁻¹ • S)‖ ^ 2 - ‖U‖ ^ 2 -
        (β - α - 2) ^ 2 * ‖r⁻¹ • S‖ ^ 2 =
        -2 * (β - α - 2) * r⁻¹ * RCLike.re (conj S * U) := by
      simp only [sub_eq_add_neg, RCLike.norm_sq_eq_def, map_add, map_neg, RCLike.smul_re,
        RCLike.smul_im, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]; ring
    have hU : RCLike.re (conj S * U) =
        RCLike.re (conj S * deriv (halfLineRellichStar β f) r) +
          ((β - 1) / (2 * r)) * ‖S‖ ^ 2 := by
      rw [show U = halfLineRellichSharp β f r from rfl,
        halfLineRellichSharp_eq_deriv_halfLineRellichStar β hf hne, mul_add, map_add,
        RCLike.real_smul_eq_coe_mul,
        show conj S * (↑((β - 1) / (2 * r)) * S) = ↑((β - 1) / (2 * r)) * (conj S * S) by ring,
        ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
      congr 2; simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_im]
    have hr1 : r ^ β / r = r ^ (β - 1) := by
      rw [show β - 1 = β - (1 : ℕ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast, pow_one]
    have hr2 : r ^ β / r ^ 2 = r ^ (β - 2) := by
      rw [show β - 2 = β - (2 : ℕ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast]
    calc
      (‖U - (β - α - 2) • (r⁻¹ • S)‖ ^ 2 * r ^ β - ‖U‖ ^ 2 * r ^ β) -
          (β - α - 2) ^ 2 * (‖r⁻¹ • S‖ ^ 2 * r ^ β)
        = (-2 * (β - α - 2) * r⁻¹ * RCLike.re (conj S * U)) * r ^ β := by
          rw [← hdiff_norm]; ring
      _ = -(β - α - 2) * (2 * RCLike.re (conj S * deriv (halfLineRellichStar β f) r) *
            (r ^ β / r) + (β - 1) * ‖S‖ ^ 2 * (r ^ β / r ^ 2)) := by
          rw [hU]; field_simp [hne]
      _ = _ := by rw [hr1, hr2]
  have hcont_ψ : ContinuousOn ψ (Icc a b) :=
    (((hc_sum.norm.pow 2).mul (continuousOn_rpow_Icc_of_pos ha β)).sub
      ((hc_sharp.norm.pow 2).mul (continuousOn_rpow_Icc_of_pos ha β))).sub <|
      continuousOn_const.mul ((hc_inv_star.norm.pow 2).mul (continuousOn_rpow_Icc_of_pos ha β))
  have hftc := (setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo (Φ := Φ) (ψ := ψ)
    ha hab.le
    (by simp [Φ, halfLineRellichStar_apply, (hf0 a (by simp)).1, (hf0 a (by simp)).2.1])
    (by simp [Φ, halfLineRellichStar_apply, (hf0 b (by simp)).1, (hf0 b (by simp)).2.1])
    (fun r hr ↦ by
      simp [ψ, weightedRadialLaplacian_apply, halfLineRellichSharp_apply,
        halfLineRellichStar_apply, (hf0 r hr).1, (hf0 r hr).2.1, (hf0 r hr).2.2])
    hcont_ψ
    (fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      rw [hψ_eq r hr_pos]
      have hd_star : DifferentiableAt ℝ (halfLineRellichStar β f) r := by
        rw [halfLineRellichStar_def]
        exact (hdf1.differentiable one_ne_zero r).add <|
          ((differentiableAt_const _).div (differentiableAt_id.const_mul 2)
            (mul_ne_zero two_ne_zero hr_pos.ne')).smul
            ((hf.of_le one_le_two).differentiable one_ne_zero r)
      convert ((hasDerivAt_norm_sq_rclike hd_star.hasDerivAt).mul
        (Real.hasDerivAt_rpow_const (x := r) (p := β - 1) (Or.inl hr_pos.ne'))).const_mul
        (-(β - α - 2)) using 1
      rw [show β - 1 - 1 = β - 2 by ring]; ring)).2
  have hs1 := integral_sub hi_sum hi_sharp
  have hs2 := integral_sub (hi_sum.sub hi_sharp) (hi_star.const_mul ((β - α - 2) ^ 2))
  dsimp only [Pi.sub_apply] at hs1 hs2
  rw [hs1, integral_const_mul] at hs2
  change ∫ r in Ioi 0, ψ r = _ at hs2
  rw [hs2] at hftc
  have hsq : (β - α - 2) ^ 2 ≠ 0 := pow_ne_zero 2 h
  have halg : ∀ X Y Z : ℝ, (Y - Z) - (β - α - 2) ^ 2 * X = 0 →
      X = 1 / (β - α - 2) ^ 2 * Y - 1 / (β - α - 2) ^ 2 * Z := fun X Y Z h0 ↦ by
    field_simp [hsq]; linarith
  exact halg _ _ _ hftc

/-- Second weighted Rellich equality on $(0, \infty)$ when $\beta - \alpha - 2 \ne 0$:
$\mathbf{C}_{\alpha,\beta}^2 \|f/r^2\|_{L_\beta^2}^2 = \|\mathfrak{L}_\alpha f\|_{L_\beta^2}^2 -
(1 + \frac{2\mathbf{C}_{\alpha,\beta}}{(\beta-\alpha-2)^2})
\|\mathfrak{L}_\alpha f + \mathbf{C}_{\alpha,\beta} f/r^2\|_{L_\beta^2}^2 +
\frac{2\mathbf{C}_{\alpha,\beta}}{(\beta-\alpha-2)^2}\|f^\#\|_{L_\beta^2}^2$. -/
theorem weighted_rellich_equality_second {α β : ℝ} (h : β - α - 2 ≠ 0) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedRellichConst α β ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm β (weightedRadialLaplacian α f) ^ 2 -
        (1 + 2 * weightedRellichConst α β / (β - α - 2) ^ 2) *
          weightedHalfLineNorm β (fun r ↦ weightedRadialLaplacian α f r +
            (weightedRellichConst α β / r ^ 2) • f r) ^ 2 +
        (2 * weightedRellichConst α β / (β - α - 2) ^ 2) *
          weightedHalfLineNorm β (halfLineRellichSharp β f) ^ 2 := by
  rw [weighted_rellich_equality_first α β hf hsupp ht,
    weighted_rellichStar_norm_sq_eq h hf hsupp ht]; ring

/-- Test-function specialization of `weighted_rellich_equality_first`. -/
theorem weighted_rellich_equality_first_testFunction (α β : ℝ)
    (f : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    weightedRellichConst α β ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm β (weightedRadialLaplacian α f) ^ 2 -
        weightedHalfLineNorm β
          (fun r ↦ weightedRadialLaplacian α f r + (weightedRellichConst α β / r ^ 2) • f r) ^ 2 -
        2 * weightedRellichConst α β *
          weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 :=
  weighted_rellich_equality_first α β (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

/-- Test-function specialization of `weighted_rellich_equality_second`. -/
theorem weighted_rellich_equality_second_testFunction {α β : ℝ} (h : β - α - 2 ≠ 0)
    (f : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    weightedRellichConst α β ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm β (weightedRadialLaplacian α f) ^ 2 -
        (1 + 2 * weightedRellichConst α β / (β - α - 2) ^ 2) *
          weightedHalfLineNorm β (fun r ↦ weightedRadialLaplacian α f r +
            (weightedRellichConst α β / r ^ 2) • f r) ^ 2 +
        (2 * weightedRellichConst α β / (β - α - 2) ^ 2) *
          weightedHalfLineNorm β (halfLineRellichSharp β f) ^ 2 :=
  weighted_rellich_equality_second h (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

/-- Radially reduced first Rellich equality at $\alpha = \beta = Q - 1$. -/
theorem radial_rellich_equality_halfLine_first (Q : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    rellichConst Q ^ 2 * weightedHalfLineNorm (Q - 1) (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm (Q - 1) (weightedRadialLaplacian (Q - 1) f) ^ 2 -
        weightedHalfLineNorm (Q - 1)
          (fun r ↦ weightedRadialLaplacian (Q - 1) f r + (rellichConst Q / r ^ 2) • f r) ^ 2 -
        2 * rellichConst Q *
          weightedHalfLineNorm (Q - 1) (fun r ↦ r⁻¹ • halfLineRellichStar (Q - 1) f r) ^ 2 := by
  simpa only [weightedRellichConst_self_sub_one] using
    weighted_rellich_equality_first (Q - 1) (Q - 1) hf hsupp ht

/-- Radially reduced second Rellich equality at $\alpha = \beta = Q - 1$. -/
theorem radial_rellich_equality_halfLine_second (Q : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    rellichConst Q ^ 2 * weightedHalfLineNorm (Q - 1) (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm (Q - 1) (weightedRadialLaplacian (Q - 1) f) ^ 2 -
        (1 + rellichConst Q / 2) *
          weightedHalfLineNorm (Q - 1)
            (fun r ↦ weightedRadialLaplacian (Q - 1) f r + (rellichConst Q / r ^ 2) • f r) ^ 2 +
        (rellichConst Q / 2) *
          weightedHalfLineNorm (Q - 1) (halfLineRellichSharp (Q - 1) f) ^ 2 := by
  have hne : (Q - 1) - (Q - 1) - 2 ≠ 0 := by norm_num
  have h := weighted_rellich_equality_second hne hf hsupp ht
  rw [weightedRellichConst_self_sub_one] at h
  rwa [show 2 * rellichConst Q / ((Q - 1) - (Q - 1) - 2) ^ 2 = rellichConst Q / 2 by ring] at h

/-- Weighted Rellich inequality on $(0, \infty)$: for all $\alpha, \beta \in \mathbb{R}$ and every
$C^2$ function $f$ with compact support in $(0, \infty)$,
$\mathbf{C}_{\alpha,\beta}^2 \|f/r^2\|_{L_\beta^2}^2 \le
\|\mathfrak{L}_\alpha f\|_{L_\beta^2}^2$. -/
theorem weighted_rellich_inequality_halfLine (α β : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    weightedRellichConst α β ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 ≤
      weightedHalfLineNorm β (weightedRadialLaplacian α f) ^ 2 := by
  rcases le_or_gt 0 (weightedRellichConst α β) with hC0 | hClt
  · have h1 := weighted_rellich_equality_first α β hf hsupp ht
    have hrem2 : 0 ≤ 2 * weightedRellichConst α β *
        weightedHalfLineNorm β (fun r ↦ r⁻¹ • halfLineRellichStar β f r) ^ 2 :=
      mul_nonneg (mul_nonneg two_pos.le hC0) (sq_nonneg _)
    linarith [sq_nonneg (weightedHalfLineNorm β
      (fun r ↦ weightedRadialLaplacian α f r + (weightedRellichConst α β / r ^ 2) • f r))]
  · have hne : β - α - 2 ≠ 0 := sub_sub_two_ne_zero_of_weightedRellichConst_lt_zero hClt
    have h2 := weighted_rellich_equality_second hne hf hsupp ht
    have hrem1 : 0 ≤ (1 + 2 * weightedRellichConst α β / (β - α - 2) ^ 2) *
        weightedHalfLineNorm β (fun r ↦ weightedRadialLaplacian α f r +
          (weightedRellichConst α β / r ^ 2) • f r) ^ 2 :=
      mul_nonneg (one_add_two_mul_weightedRellichConst_div_sq_pos hne).le (sq_nonneg _)
    have hrem2 : (2 * weightedRellichConst α β / (β - α - 2) ^ 2) *
        weightedHalfLineNorm β (halfLineRellichSharp β f) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le hClt.le)
          (sq_nonneg _)) (sq_nonneg _)
    linarith

/-- Classical one-dimensional Rellich equality and inequality on $(0, \infty)$ at
$\alpha = \beta = 0$:
$\frac{9}{16}\|f/r^2\|_{L_0^2}^2 = \|f''\|_{L_0^2}^2 -
\frac{5}{8}\|f'' - \frac{3}{4r^2}f\|_{L_0^2}^2 -
\frac{3}{8}\|f^\#\|_{L_0^2}^2 \le \|f''\|_{L_0^2}^2$. -/
theorem one_dim_rellich_equality_and_inequality_halfLine {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    (9 / 16 : ℝ) * weightedHalfLineNorm 0 (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm 0 (iteratedDeriv 2 f) ^ 2 -
        (5 / 8 : ℝ) *
          weightedHalfLineNorm 0 (fun r ↦ iteratedDeriv 2 f r + (-3 / 4 / r ^ 2) • f r) ^ 2 -
        (3 / 8 : ℝ) * weightedHalfLineNorm 0 (halfLineRellichSharp 0 f) ^ 2 ∧
    (9 / 16 : ℝ) * weightedHalfLineNorm 0 (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 ≤
      weightedHalfLineNorm 0 (iteratedDeriv 2 f) ^ 2 := by
  have heq := radial_rellich_equality_halfLine_second 1 hf hsupp ht
  simp only [sub_self, rellichConst_one, weightedRadialLaplacian_zero,
    weightedRadialLaplacian_zero_left] at heq
  rw [show (1 + (-3 / 4 : ℝ) / 2) = 5 / 8 by norm_num,
    show ((-3 / 4 : ℝ) ^ 2) = 9 / 16 by norm_num,
    show (-3 / 4 : ℝ) / 2 = -(3 / 8) by norm_num] at heq
  refine ⟨by linarith, ?_⟩
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8) (sq_nonneg
    (weightedHalfLineNorm 0 (fun r ↦ iteratedDeriv 2 f r + (-3 / 4 / r ^ 2) • f r))),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) (sq_nonneg
      (weightedHalfLineNorm 0 (halfLineRellichSharp 0 f)))]

/-- Non-vacuity witness for `weighted_rellich_inequality_halfLine`: whenever
$\mathbf{C}_{\alpha,\beta} \ne 0$, there exists a smooth compactly supported function on
$(0, \infty)$ for which both sides of the weighted Rellich inequality are strictly positive. -/
private theorem exists_strict_pos_weighted_rellich_halfLine {α β : ℝ}
    (hC : weightedRellichConst α β ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi (0 : ℝ) ∧
      0 < weightedRellichConst α β ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 ∧
      weightedRellichConst α β ^ 2 * weightedHalfLineNorm β (fun r ↦ (r ^ 2)⁻¹ • f r) ^ 2 ≤
        weightedHalfLineNorm β (weightedRadialLaplacian α f) ^ 2 := by
  obtain ⟨f, hf, hsupp, ht, hpos, _⟩ := exists_contDiff_hasCompactSupport_Ioi_pos (β - 4)
  refine ⟨f, hf, hsupp, ht, ?_,
    weighted_rellich_inequality_halfLine α β (hf.of_le (by simp)) hsupp ht⟩
  have hb := weighted_norm_inv_pow_sq β 2 f
  have hexp : β - ((2 * 2 : ℕ) : ℝ) = β - 4 := by push_cast; ring
  rw [hb, hexp]
  exact mul_pos (sq_pos_of_ne_zero hC) (pow_pos hpos 2)

end WeightedRellichTheorems

end PaperLib.MeasureTheory
