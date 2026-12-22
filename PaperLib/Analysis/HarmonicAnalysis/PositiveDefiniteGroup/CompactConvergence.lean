/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.Bochner.PolyaCriterion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Group Convolution, Weak $L^2$ Sequential Compactness, and the Raikov--Sasvári Theorem

This module develops pointwise group convolution on locally compact abelian (LCA) groups, weak
convergence and weak sequential compactness in arbitrary Hilbert spaces, and the Raikov--Sasvári
compact-uniform upgrade for sequences of continuous positive-definite functions:

1. **Pointwise group convolution (`PaperLib.MeasureTheory.addGroupConv`)**: algebraic API, $L^2$
   integrability, Cauchy--Schwarz bound, a.e. congruence, commutativity, continuity, and $L^2$
   autocorrelations.
2. **Sasvári's averaged Krein inequality
   (`PaperLib.IsPositiveDefiniteSub.norm_sub_addGroupConv_indicator_sq_le`)**: uniform bound against
   $f * (\mu(V)^{-1}\mathbf{1}_V)$ over symmetric relatively compact neighborhoods of $0$.
3. **Hilbert-space weak sequential compactness (`PaperLib.InnerProductSpace`)**: inner-product test
   for `WeakSpace 𝕜 E` and weak sequential compactness of balls.
4. **Sasvári's weak-to-compact-uniform convolution lemma
   (`PaperLib.MeasureTheory.tendstoUniformlyOn_addGroupConv_of_tendsto_weak`)**:
   $\varphi_n \rightharpoonup \varphi_0$ in $L^2(G)$ upgrades to compact-uniform convergence of
   $k * \varphi_n$.
5. **The Raikov--Sasvári theorem
   (`PaperLib.IsPositiveDefiniteSub.tendstoUniformlyOn_of_tendsto_weak_L2`)**: weak $L^2(G)$
   convergence plus $f_n(0) \to f_0(0)$ implies compact-uniform convergence on $G$.
6. **Sharpness (`PaperLib.PositiveDefiniteGroup.modulatedTent`)**:
   $f_n(x) = \max(1 - |x|, 0)\cos(n x) \rightharpoonup 0$ in $L^2(\mathbb{R})$, while
   $f_n(0) = 1 \not\to 0$ and $f_n$ fails to converge on $\{0\}$.

## Main declarations

* `PaperLib.MeasureTheory.addGroupConv`, `PaperLib.MeasureTheory.norm_addGroupConv_le`,
  `PaperLib.MeasureTheory.addGroupConv_comm`,
  `PaperLib.MeasureTheory.continuous_addGroupConv_of_memLp_two`.
* `PaperLib.IsPositiveDefiniteSub.norm_sub_addGroupConv_indicator_sq_le`,
  `PaperLib.IsPositiveDefiniteSub.abs_sub_addGroupConv_indicator_sq_le`.
* `PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner`,
  `PaperLib.InnerProductSpace.exists_subseq_tendsto_toWeakSpace_of_norm_le`.
* `PaperLib.MeasureTheory.tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le`,
  `PaperLib.MeasureTheory.tendstoUniformlyOn_addGroupConv_of_tendsto_weak`.
* `PaperLib.IsPositiveDefiniteSub.tendstoUniformlyOn_of_tendsto_weak_L2`,
  `PaperLib.IsPositiveDefiniteSub.tendstoUniformlyOn_real_of_tendsto_weak_L2`.
* `PaperLib.PositiveDefiniteGroup.modulatedTent`,
  `PaperLib.PositiveDefiniteGroup.tendsto_toWeakSpace_modulatedTent`,
  `PaperLib.PositiveDefiniteGroup.not_tendstoUniformlyOn_modulatedTent_singleton_zero`.

## References

* Mita Dimpho Ramabulana, *On the Existence of an Extremal Function for the Delsarte Extremal
  Problem*, arXiv:2407.04410 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal FourierTransform InnerProductSpace Pointwise
  Topology

/-! ### 1. Pointwise group convolution -/

namespace PaperLib.MeasureTheory
section Basic
variable {G 𝕜 : Type*} [Sub G] [MeasurableSpace G] [RCLike 𝕜]

/-- Pointwise group convolution `(f * g)(x) = ∫ y, f y * g (x - y) ∂μ` of two `𝕜`-valued
functions on a measurable space equipped with subtraction. -/
noncomputable def addGroupConv (μ : Measure G) (f g : G → 𝕜) (x : G) : 𝕜 :=
  ∫ y, f y * g (x - y) ∂μ

/-- Function-level unfolding of `PaperLib.MeasureTheory.addGroupConv`. -/
theorem addGroupConv_def (μ : Measure G) (f g : G → 𝕜) :
    addGroupConv μ f g = fun x ↦ ∫ y, f y * g (x - y) ∂μ := by ext x; rw [addGroupConv]

@[grind =] theorem addGroupConv_apply (μ : Measure G) (f g : G → 𝕜) (x : G) :
    addGroupConv μ f g x = ∫ y, f y * g (x - y) ∂μ := by rw [addGroupConv]

@[simp] theorem addGroupConv_zero_left (μ : Measure G) (g : G → 𝕜) : addGroupConv μ 0 g = 0 := by
  ext x; simp [addGroupConv_apply]

@[simp] theorem addGroupConv_zero_right (μ : Measure G) (f : G → 𝕜) : addGroupConv μ f 0 = 0 := by
  ext x; simp [addGroupConv_apply]

/-- Left scalar linearity of `PaperLib.MeasureTheory.addGroupConv`. -/
theorem addGroupConv_smul_left (μ : Measure G) (c : 𝕜) (f g : G → 𝕜) :
    addGroupConv μ (c • f) g = c • addGroupConv μ f g := by
  ext x; simp only [addGroupConv_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Right scalar linearity of `PaperLib.MeasureTheory.addGroupConv`. -/
theorem addGroupConv_smul_right (μ : Measure G) (c : 𝕜) (f g : G → 𝕜) :
    addGroupConv μ f (c • g) = c • addGroupConv μ f g := by
  ext x; simp only [addGroupConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

@[simp] theorem addGroupConv_neg_left (μ : Measure G) (f g : G → 𝕜) :
    addGroupConv μ (-f) g = -addGroupConv μ f g := by
  simpa using addGroupConv_smul_left μ (-1 : 𝕜) f g

@[simp] theorem addGroupConv_neg_right (μ : Measure G) (f g : G → 𝕜) :
    addGroupConv μ f (-g) = -addGroupConv μ f g := by
  simpa using addGroupConv_smul_right μ (-1 : 𝕜) f g
end Basic

section InvariantMeasure
variable {G 𝕜 : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G]
  [RCLike 𝕜] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- On an additive commutative group with a left- and negation-invariant measure `μ`, if
`f, g ∈ L²(μ)`, then `y ↦ f y * g (x - y)` is `μ`-integrable at every `x : G`. -/
theorem integrable_mul_sub_of_memLp_two {f g : G → 𝕜} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) : Integrable (fun y ↦ f y * g (x - y)) μ :=
  hf.integrable_mul (hg.comp_measurePreserving (Measure.measurePreserving_sub_left μ x))

/-- Left additivity of `PaperLib.MeasureTheory.addGroupConv` on `L²(μ)`. -/
theorem addGroupConv_add_left {f₁ f₂ g : G → 𝕜} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ)
    (hg : MemLp g 2 μ) :
    addGroupConv μ (f₁ + f₂) g = addGroupConv μ f₁ g + addGroupConv μ f₂ g := by
  ext x; simp only [addGroupConv_apply, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_sub_of_memLp_two hf₁ hg x)
    (integrable_mul_sub_of_memLp_two hf₂ hg x)

/-- Right additivity of `PaperLib.MeasureTheory.addGroupConv` on `L²(μ)`. -/
theorem addGroupConv_add_right {f g₁ g₂ : G → 𝕜} (hf : MemLp f 2 μ) (hg₁ : MemLp g₁ 2 μ)
    (hg₂ : MemLp g₂ 2 μ) :
    addGroupConv μ f (g₁ + g₂) = addGroupConv μ f g₁ + addGroupConv μ f g₂ := by
  ext x; simp only [addGroupConv_apply, Pi.add_apply, mul_add]
  exact integral_add (integrable_mul_sub_of_memLp_two hf hg₁ x)
    (integrable_mul_sub_of_memLp_two hf hg₂ x)

/-- Left subtractiveness of `PaperLib.MeasureTheory.addGroupConv` on `L²(μ)`. -/
theorem addGroupConv_sub_left {f₁ f₂ g : G → 𝕜} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ)
    (hg : MemLp g 2 μ) :
    addGroupConv μ (f₁ - f₂) g = addGroupConv μ f₁ g - addGroupConv μ f₂ g := by
  rw [sub_eq_add_neg, addGroupConv_add_left hf₁ hf₂.neg hg, addGroupConv_neg_left, sub_eq_add_neg]

/-- Right subtractiveness of `PaperLib.MeasureTheory.addGroupConv` on `L²(μ)`. -/
theorem addGroupConv_sub_right {f g₁ g₂ : G → 𝕜} (hf : MemLp f 2 μ) (hg₁ : MemLp g₁ 2 μ)
    (hg₂ : MemLp g₂ 2 μ) :
    addGroupConv μ f (g₁ - g₂) = addGroupConv μ f g₁ - addGroupConv μ f g₂ := by
  rw [sub_eq_add_neg, addGroupConv_add_right hf hg₁ hg₂.neg, addGroupConv_neg_right, sub_eq_add_neg]

/-- Almost-everywhere congruence of `PaperLib.MeasureTheory.addGroupConv` at every point `x : G`. -/
theorem addGroupConv_congr_ae {f₁ f₂ g₁ g₂ : G → 𝕜} (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) (x : G) :
    addGroupConv μ f₁ g₁ x = addGroupConv μ f₂ g₂ x := by
  rw [addGroupConv_apply, addGroupConv_apply]; refine integral_congr_ae ?_
  filter_upwards [hf, (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae hg]
    with _ hy₁ hy₂; exact congrArg₂ (· * ·) hy₁ hy₂

/-- Commutativity of `PaperLib.MeasureTheory.addGroupConv` on an abelian group with a left- and
negation-invariant measure. -/
theorem addGroupConv_comm (f g : G → 𝕜) (x : G) :
    addGroupConv μ f g x = addGroupConv μ g f x := by
  rw [addGroupConv_apply, addGroupConv_apply,
    ← integral_sub_left_eq_self (fun y ↦ f y * g (x - y)) μ x]
  simp_rw [sub_sub_cancel, mul_comm]

private lemma addGroupConv_eq_inner_vadd {f g : G → 𝕜} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) :
    addGroupConv μ f g x = ⟪(DomAddAct.mk (-x) +ᵥ
      (hg.star.comp_measurePreserving (Measure.measurePreserving_neg μ)).toLp
        (fun z ↦ star (g (-z))) : Lp 𝕜 2 μ), hf.toLp f⟫_𝕜 := by
  let hgn : MemLp (fun z ↦ star (g (-z))) 2 μ :=
    hg.star.comp_measurePreserving (Measure.measurePreserving_neg μ)
  rw [addGroupConv_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-x)) (hgn.toLp _),
    (measurePreserving_add_left μ (-x)).quasiMeasurePreserving.ae hgn.coeFn_toLp,
    hf.coeFn_toLp] with y hv hgn_ae hf_ae
  have hgn_y : (hgn.toLp fun z ↦ star (g (-z))) (-x + y) = star (g (-(-x + y))) := hgn_ae
  rw [hv, DomAddAct.mk.symm_apply_apply, vadd_eq_add, hgn_y, hf_ae, RCLike.inner_apply,
    RCLike.star_def, starRingEnd_self_apply, show -(-x + y) = x - y by abel]

/-- Cauchy--Schwarz uniform bound for `PaperLib.MeasureTheory.addGroupConv` on `L²(μ)`. -/
theorem norm_addGroupConv_le {f g : G → 𝕜} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : G) :
    ‖addGroupConv μ f g x‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  let hgn : MemLp (fun z ↦ star (g (-z))) 2 μ :=
    hg.star.comp_measurePreserving (Measure.measurePreserving_neg μ)
  rw [addGroupConv_eq_inner_vadd hf hg x]
  have hcs := norm_inner_le_norm (𝕜 := 𝕜)
    (DomAddAct.mk (-x) +ᵥ hgn.toLp (fun z ↦ star (g (-z))) : Lp 𝕜 2 μ) (hf.toLp f)
  rw [DomAddAct.norm_vadd_Lp, Lp.norm_toLp, Lp.norm_toLp] at hcs
  have heq : eLpNorm (fun z ↦ star (g (-z))) 2 μ = eLpNorm g 2 μ :=
    (eLpNorm_comp_measurePreserving hg.star.aestronglyMeasurable
      (Measure.measurePreserving_neg μ)).trans
      (eLpNorm_congr_norm_ae hg.star.aestronglyMeasurable hg.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ norm_star _))
  rwa [heq, mul_comm] at hcs
end InvariantMeasure

section Continuity
variable {G 𝕜 : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [RCLike 𝕜]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- On an LCA group with a regular Haar measure `μ`, the group convolution of any two functions
in `L²(μ)` is everywhere continuous. -/
theorem continuous_addGroupConv_of_memLp_two {f g : G → 𝕜} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Continuous (addGroupConv μ f g) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let hgn : MemLp (fun z ↦ star (g (-z))) 2 μ :=
    hg.star.comp_measurePreserving (Measure.measurePreserving_neg μ)
  have heq : addGroupConv μ f g = fun x : G ↦
      ⟪(DomAddAct.mk (-x) +ᵥ hgn.toLp (fun z ↦ star (g (-z))) : Lp 𝕜 2 μ), hf.toLp f⟫_𝕜 :=
    funext (addGroupConv_eq_inner_vadd hf hg)
  rw [heq]
  exact ((DomAddAct.continuous_mk.comp (continuous_neg (G := G))).vadd continuous_const).inner
    continuous_const
end Continuity

private lemma integral_finset_sum_and_integrable
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {ι : Type*} (s : Finset ι)
    {g : ι → G → ℂ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun u : G ↦ ∑ i ∈ s, g i u) μ ∧
      ∫ u : G, (∑ i ∈ s, g i u) ∂μ = ∑ i ∈ s, ∫ u : G, g i u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_int := hg a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]; exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, heq]⟩

/-- On an additive commutative group with a left-invariant measure `μ`, the $L^2$ autocorrelation
`x ↦ addGroupConv μ g (fun y ↦ conj (g (-y))) x` of any `g ∈ L²(μ)` is positive definite. -/
theorem isPositiveDefiniteSub_addGroupConv_conj_neg
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddLeftInvariant] {g : G → ℂ} (hg : MemLp g 2 μ) :
    TauCeti.IsPositiveDefiniteSub (addGroupConv μ g fun y ↦ conj (g (-y))) := by
  refine TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c v ↦ ?_
  have hgv (i : Fin n) : MemLp (fun u ↦ g (u - v i)) 2 μ := by
    have hcomp : MemLp (fun u ↦ g (u + -v i)) 2 μ :=
      hg.comp_measurePreserving (measurePreserving_add_right μ (-v i))
    simpa only [sub_eq_add_neg] using hcomp
  have hterm (i j : Fin n) :
      c i * conj (c j) * addGroupConv μ g (fun y ↦ conj (g (-y))) (v i - v j) =
        ∫ u, c i * conj (c j) * (g (u - v j) * conj (g (u - v i))) ∂μ := by
    rw [addGroupConv_apply,
      ← integral_sub_right_eq_self (fun y ↦ g y * conj (g (-(v i - v j - y)))) (v j),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [show -(v i - v j - (u - v j)) = u - v i by abel, mul_assoc]
  simp_rw [hterm]
  have hint (i j : Fin n) :
      Integrable (fun u ↦ c i * conj (c j) * (g (u - v j) * conj (g (u - v i)))) μ :=
    ((hgv j).integrable_mul (hgv i).star).const_mul (c i * conj (c j))
  rw [show (∑ i, ∑ j, ∫ u, c i * conj (c j) * (g (u - v j) * conj (g (u - v i))) ∂μ) =
      ∫ u, (∑ i, ∑ j, c i * conj (c j) * (g (u - v j) * conj (g (u - v i)))) ∂μ by
    rw [(integral_finset_sum_and_integrable Finset.univ fun i _ ↦
      (integral_finset_sum_and_integrable Finset.univ fun j _ ↦ hint i j).1).2]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finset_sum_and_integrable Finset.univ fun j _ ↦ hint i j).2.symm,
    show (fun u ↦ ∑ i, ∑ j, c i * conj (c j) * (g (u - v j) * conj (g (u - v i)))) =
      fun u ↦ ((Complex.normSq (∑ i, conj (c i) * g (u - v i)) : ℝ) : ℂ) from funext fun u ↦ by
      rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_mul, Complex.conj_conj]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_complex_ofReal]
  exact RCLike.ofReal_nonneg.mpr (integral_nonneg fun _ ↦ Complex.normSq_nonneg _)

end PaperLib.MeasureTheory

/-! ### 2. Sasvári's averaged Krein inequality -/

namespace PaperLib.IsPositiveDefiniteSub
open TauCeti PaperLib.MeasureTheory

section LocalKrein
variable {G : Type*} [AddCommGroup G] {f : G → ℂ}

/-- Real-part Krein continuity estimate for a positive-definite function on an additive commutative
group: `‖f x - f y‖ ^ 2 ≤ 2 * (f 0).re * ((f 0).re - (f (x - y)).re)`. -/
theorem norm_sub_sq_le_two_mul_map_zero_re_mul_re_sub (hf : IsPositiveDefiniteSub f) (x y : G) :
    ‖f x - f y‖ ^ 2 ≤ 2 * (f 0).re * ((f 0).re - (f (x - y)).re) := by
  simpa [sub_eq_add_neg] using
    hf.isPositiveDefinite.norm_sub_sq_le_two_mul_map_zero_re_mul_re_sub_of_forall_star_eq_neg
      (fun _ ↦ rfl) (WithNegStar.toNegStar x) (WithNegStar.toNegStar y)

/-- Norm-form Krein continuity estimate for a positive-definite function on an additive commutative
group: `‖f x - f y‖ ^ 2 ≤ 2 * (f 0).re * ‖f (x - y) - f 0‖`. -/
theorem norm_sub_sq_le_two_mul_map_zero_re_mul_norm_sub (hf : IsPositiveDefiniteSub f) (x y : G) :
    ‖f x - f y‖ ^ 2 ≤ 2 * (f 0).re * ‖f (x - y) - f 0‖ := by
  simpa [sub_eq_add_neg] using
    hf.isPositiveDefinite.norm_sub_sq_le_two_mul_map_zero_re_mul_norm_sub_of_forall_star_eq_neg
      (fun _ ↦ rfl) (WithNegStar.toNegStar x) (WithNegStar.toNegStar y)
end LocalKrein

section AveragedKrein

private lemma integrableOn_of_continuous_of_norm_le
    {G E : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [NormedAddCommGroup E] [SecondCountableTopology E] {μ : Measure G} {V : Set G}
    (hV_top : μ V < ∞) {g : G → E} (hg_cont : Continuous g) {B : ℝ} (hg_bdd : ∀ y, ‖g y‖ ≤ B) :
    IntegrableOn g V μ :=
  (integrableOn_const (C := B) hV_top.ne).mono' hg_cont.aestronglyMeasurable (ae_of_all _ hg_bdd)

private lemma sq_setIntegral_le_toReal_mul_setIntegral_sq
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {V : Set G} (hV_pos : 0 < μ V)
    (hV_top : μ V < ∞) {h : G → ℝ} (hh : IntegrableOn h V μ)
    (hh2 : IntegrableOn (fun y ↦ h y ^ 2) V μ) :
    (∫ y in V, h y ∂μ) ^ 2 ≤ (μ V).toReal * ∫ y in V, h y ^ 2 ∂μ := by
  let M : ℝ := (μ V).toReal
  have hM : 0 < M := ENNReal.toReal_pos hV_pos.ne' hV_top.ne
  let I : ℝ := ∫ y in V, h y ∂μ
  let a : ℝ := M⁻¹ * I
  have hconst : IntegrableOn (fun _ : G ↦ a ^ 2) V μ := integrableOn_const hV_top.ne
  have hlin : IntegrableOn (fun y ↦ 2 * a * h y) V μ := hh.const_mul (2 * a)
  have hsub : IntegrableOn (fun y ↦ h y ^ 2 - 2 * a * h y) V μ := hh2.sub hlin
  have hnonneg : 0 ≤ ∫ y in V, (h y - a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun y ↦ (h y - a) ^ 2) = fun y ↦ (h y ^ 2 - 2 * a * h y) + a ^ 2 by ext y; ring,
    integral_add hsub hconst, integral_sub hh2 hlin, integral_const_mul,
    setIntegral_const, Measure.real_def, smul_eq_mul] at hnonneg
  have hcalc : (∫ y in V, h y ^ 2 ∂μ) - 2 * a * I + M * a ^ 2 =
      (∫ y in V, h y ^ 2 ∂μ) - M⁻¹ * I ^ 2 := by dsimp only [a]; field_simp [hM.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left (by linarith : M⁻¹ * I ^ 2 ≤ ∫ y in V, h y ^ 2 ∂μ) hM.le
  rwa [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hmul

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- **Sasvári's averaged Krein inequality (complex form).** On a topological additive commutative
group `G` with Borel Haar measure `μ`, if `f : G → ℂ` is continuous and positive definite and `V`
is a measurable symmetric neighborhood of `0` with compact closure, then for
`χ = V.indicator (fun _ ↦ ((μ V).toReal)⁻¹)` and every `x : G`,
`‖f x - addGroupConv μ f χ x‖ ^ 2 ≤
  2 * (f 0).re * ((μ V).toReal)⁻¹ * ∫ g in V, ((f 0).re - (f g).re) ∂μ`. -/
theorem norm_sub_addGroupConv_indicator_sq_le
    {f : G → ℂ} (hf : IsPositiveDefiniteSub f) (hf_cont : Continuous f)
    {V : Set G} (hV_nhds : V ∈ 𝓝 (0 : G)) (hV_meas : MeasurableSet V)
    (hV_symm : ∀ v ∈ V, -v ∈ V) (hV_cpt : IsCompact (closure V)) (x : G) :
    ‖f x - addGroupConv μ f (V.indicator fun _ ↦ (((μ V).toReal)⁻¹ : ℂ)) x‖ ^ 2 ≤
      2 * (f 0).re * ((μ V).toReal)⁻¹ * ∫ g in V, ((f 0).re - (f g).re) ∂μ := by
  have hV_pos : 0 < μ V :=
    (isOpen_interior.measure_pos μ ⟨0, mem_interior_iff_mem_nhds.mpr hV_nhds⟩).trans_le
      (measure_mono interior_subset)
  have hV_top : μ V < ∞ := (measure_mono subset_closure).trans_lt hV_cpt.measure_lt_top
  set M : ℝ := (μ V).toReal
  have hM : 0 < M := ENNReal.toReal_pos hV_pos.ne' hV_top.ne
  set c : ℝ := M⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM
  let χ : G → ℂ := V.indicator fun _ ↦ (M : ℂ)⁻¹
  have hχ_eq : ∀ y, χ y = V.indicator (fun _ ↦ (c : ℂ)) y := fun y ↦ by
    by_cases hy : y ∈ V <;> simp [χ, c, hy]
  have hV_neg : ∀ g : G, -g ∈ V ↔ g ∈ V :=
    fun g ↦ ⟨fun h ↦ by simpa using hV_symm (-g) h, fun h ↦ hV_symm g h⟩
  have hconv : addGroupConv μ f χ x = (c : ℂ) * ∫ g in V, f (x + g) ∂μ := by
    rw [addGroupConv_apply, ← integral_add_left_eq_self (fun y ↦ f y * χ (x - y)) x]
    have hpt : (fun g ↦ f (x + g) * χ (x - (x + g))) =
        V.indicator (fun g ↦ (c : ℂ) * f (x + g)) := by
      ext g; rw [show x - (x + g) = -g by abel, hχ_eq]
      by_cases hgV : g ∈ V
      · simp [(hV_neg g).mpr hgV, hgV, mul_comm]
      · simp [mt (hV_neg g).mp hgV, hgV]
    rw [hpt, integral_indicator hV_meas, integral_const_mul]
  have hint_shift : IntegrableOn (fun g : G ↦ f (x + g)) V μ :=
    integrableOn_of_continuous_of_norm_le hV_top (hf_cont.comp (continuous_const.add continuous_id))
      fun g ↦ hf.norm_apply_le_map_zero_re (x + g)
  have hfx : f x = (c : ℂ) * ∫ _ in V, f x ∂μ := by
    rw [setIntegral_const, Measure.real_def, Complex.real_smul, ← mul_assoc,
      show (c : ℂ) * (M : ℂ) = 1 by norm_cast; exact inv_mul_cancel₀ hM.ne', one_mul]
  have hdiff : f x - addGroupConv μ f χ x = (c : ℂ) * ∫ g in V, (f x - f (x + g)) ∂μ := by
    rw [congrArg₂ (· - ·) hfx hconv, ← mul_sub,
      ← integral_sub (integrableOn_const hV_top.ne) hint_shift]
  let h : G → ℝ := fun g ↦ ‖f x - f (x + g)‖
  have hh_cont : Continuous h :=
    (continuous_const.sub (hf_cont.comp (continuous_const.add continuous_id))).norm
  have hh_bdd (g : G) : ‖h g‖ ≤ 2 * (f 0).re := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans ((add_le_add (hf.norm_apply_le_map_zero_re x)
      (hf.norm_apply_le_map_zero_re (x + g))).trans_eq (by ring))
  have hh_int : IntegrableOn h V μ := integrableOn_of_continuous_of_norm_le hV_top hh_cont hh_bdd
  have hh2_int : IntegrableOn (fun g ↦ h g ^ 2) V μ :=
    integrableOn_of_continuous_of_norm_le hV_top (hh_cont.pow 2) fun g ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle := hh_bdd g; rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hre_int : IntegrableOn (fun g ↦ (f 0).re - (f g).re) V μ :=
    integrableOn_of_continuous_of_norm_le (B := 2 * (f 0).re) hV_top
      (continuous_const.sub (Complex.continuous_re.comp hf_cont)) fun g ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |(f 0).re| = (f 0).re := abs_of_nonneg hf.map_zero_re_nonneg
        have h2 : |(f g).re| ≤ (f 0).re :=
          (Complex.abs_re_le_norm _).trans (hf.norm_apply_le_map_zero_re g)
        linarith [abs_sub ((f 0).re) ((f g).re)]
  have hnorm_le : ‖f x - addGroupConv μ f χ x‖ ≤ c * ∫ g in V, h g ∂μ := by
    rw [hdiff, norm_mul, Complex.norm_of_nonneg hc_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc_pos.le
  have hsq1 : ‖f x - addGroupConv μ f χ x‖ ^ 2 ≤ c * ∫ g in V, h g ^ 2 ∂μ := by
    have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow] at hsq0; refine hsq0.trans ?_
    have hjensen := mul_le_mul_of_nonneg_left
      (sq_setIntegral_le_toReal_mul_setIntegral_sq hV_pos hV_top hh_int hh2_int) (sq_nonneg c)
    rwa [← mul_assoc, show c ^ 2 * M = c by dsimp only [c]; field_simp [hM.ne']] at hjensen
  have hkrein (g : G) : h g ^ 2 ≤ 2 * (f 0).re * ((f 0).re - (f g).re) := by
    have hk := norm_sub_sq_le_two_mul_map_zero_re_mul_re_sub hf x (x + g)
    rwa [show x - (x + g) = -g by abel, hf.map_neg g, Complex.conj_re] at hk
  have hint_mono : ∫ g in V, h g ^ 2 ∂μ ≤ 2 * (f 0).re * ∫ g in V, ((f 0).re - (f g).re) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hh2_int (hre_int.const_mul (2 * (f 0).re)) hkrein
  exact hsq1.trans ((mul_le_mul_of_nonneg_left hint_mono hc_pos.le).trans_eq (by ring))

/-- **Sasvári's averaged Krein inequality (real form).** On a topological additive commutative
group `G` with Borel Haar measure `μ`, if `f : G → ℝ` is continuous and `(f · : ℂ)` is positive
definite, and `V` is a measurable symmetric neighborhood of `0` with compact closure, then for
every `x : G`,
`|f x - addGroupConv μ f (V.indicator fun _ ↦ ((μ V).toReal)⁻¹) x| ^ 2 ≤
  2 * f 0 * ((μ V).toReal)⁻¹ * ∫ g in V, (f 0 - f g) ∂μ`. -/
theorem abs_sub_addGroupConv_indicator_sq_le
    {f : G → ℝ} (hf : IsPositiveDefiniteSub fun x ↦ (f x : ℂ)) (hf_cont : Continuous f)
    {V : Set G} (hV_nhds : V ∈ 𝓝 (0 : G)) (hV_meas : MeasurableSet V)
    (hV_symm : ∀ v ∈ V, -v ∈ V) (hV_cpt : IsCompact (closure V)) (x : G) :
    |f x - addGroupConv μ f (V.indicator fun _ ↦ ((μ V).toReal)⁻¹) x| ^ 2 ≤
      2 * f 0 * ((μ V).toReal)⁻¹ * ∫ g in V, (f 0 - f g) ∂μ := by
  have hc := norm_sub_addGroupConv_indicator_sq_le (μ := μ) hf
    (Complex.continuous_ofReal.comp hf_cont) hV_nhds hV_meas hV_symm hV_cpt x
  have hconv : addGroupConv μ (fun y ↦ (f y : ℂ))
      (V.indicator fun _ ↦ (((μ V).toReal)⁻¹ : ℂ)) x =
      ((addGroupConv μ f (V.indicator fun _ ↦ ((μ V).toReal)⁻¹) x : ℝ) : ℂ) := by
    rw [addGroupConv_apply, addGroupConv_apply, ← integral_complex_ofReal]
    congr 1 with y; by_cases hy : x - y ∈ V <;> simp [hy]
  rw [hconv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hc
  simpa using hc
end AveragedKrein

end PaperLib.IsPositiveDefiniteSub

/-! ### 3. Hilbert-space weak convergence and weak sequential compactness -/

namespace PaperLib.InnerProductSpace
open _root_.InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [CompleteSpace E]

/-- In a Hilbert space `E` over `𝕜`, convergence in the weak topology `WeakSpace 𝕜 E` is
equivalent to convergence of inner products against every test vector `v : E`. -/
theorem tendsto_toWeakSpace_iff_inner {ι : Type*} {l : Filter ι} {u : ι → E} {u₀ : E} :
    Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E u₀)) ↔
      ∀ v : E, Tendsto (fun i ↦ ⟪v, u i⟫_𝕜) l (𝓝 ⟪v, u₀⟫_𝕜) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact ⟨fun h v ↦ h (toDual 𝕜 E v), fun h φ ↦ by simpa using h ((toDual 𝕜 E).symm φ)⟩

/-- **Weak sequential compactness of closed balls in arbitrary Hilbert spaces.** Every
norm-bounded sequence `u : ℕ → E` with `∀ n, ‖u n‖ ≤ C` in a complete inner-product space admits
a strictly increasing subsequence `σ : ℕ → ℕ` converging weakly to some `u₀ : E` with
`‖u₀‖ ≤ C`. -/
theorem exists_subseq_tendsto_toWeakSpace_of_norm_le {u : ℕ → E} {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (u₀ : E), StrictMono σ ∧ ‖u₀‖ ≤ C ∧
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n))) atTop (𝓝 (toWeakSpace 𝕜 E u₀)) := by
  let S₀ : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range u)
  let S : Submodule 𝕜 E := S₀.topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hS_sep_set : TopologicalSpace.IsSeparable (S : Set E) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((Set.countable_range u).isSeparable.span (R := 𝕜)).closure
  have : TopologicalSpace.SeparableSpace S := hS_sep_set.separableSpace
  let w : ℕ → S := fun n ↦ ⟨u n, S₀.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)⟩
  let φ : ℕ → WeakDual 𝕜 S := fun n ↦ StrongDual.toWeakDual (toDual 𝕜 S (w n))
  have hφ_mem (n : ℕ) : φ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map]; exact hC n
  obtain ⟨φ₀, hφ₀_mem, σ, hσ, hφ_lim⟩ := (WeakDual.isSeqCompact_closedBall 𝕜 S 0 C) hφ_mem
  let w₀ : S := (toDual 𝕜 S).symm (WeakDual.toStrongDual φ₀)
  refine ⟨σ, (w₀ : E), hσ, ?_, ?_⟩
  · change ‖w₀‖ ≤ C; rw [LinearIsometryEquiv.norm_map]
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hφ₀_mem
  · rw [tendsto_toWeakSpace_iff_inner]; intro v
    let y : S := ⟨S.starProjection v, S.starProjection_apply_mem v⟩
    have hinner_proj (z : S) : ⟪v, (z : E)⟫_𝕜 = conj ⟪z, y⟫_𝕜 := by
      have horth : ⟪v - S.starProjection v, (z : E)⟫_𝕜 = 0 :=
        S.starProjection_inner_eq_zero v z z.property
      have hproj : ⟪v, (z : E)⟫_𝕜 = ⟪(y : E), (z : E)⟫_𝕜 :=
        sub_eq_zero.mp (by rwa [← inner_sub_left])
      rw [hproj, ← Submodule.coe_inner, inner_conj_symm]
    have hcongr : Tendsto (fun n ↦ ⟪v, u (σ n)⟫_𝕜) atTop (𝓝 (star (φ₀ y))) :=
      (((WeakDual.continuous_eval continuous_id y).tendsto φ₀).comp hφ_lim).star.congr'
        (Eventually.of_forall fun n ↦ by
          change star (⟪w (σ n), y⟫_𝕜) = ⟪v, u (σ n)⟫_𝕜
          rw [RCLike.star_def, ← hinner_proj (w (σ n))])
    have hlim_eq : star (φ₀ y) = ⟪v, (w₀ : E)⟫_𝕜 := by
      rw [RCLike.star_def, hinner_proj w₀]; congr 1
      exact (toDual_symm_apply (x := y) (y := WeakDual.toStrongDual φ₀)).symm
    rwa [hlim_eq] at hcongr

end PaperLib.InnerProductSpace

/-! ### 4. Sasvári's weak-to-compact-uniform convolution lemma -/

namespace PaperLib.MeasureTheory

section WeakUniformConv
variable {G 𝕜 : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [RCLike 𝕜]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- **Sasvári's weak-to-compact-uniform convolution lemma (with explicit $L^2$ norm bound).**
If `k ∈ L²(μ)` and `φ : ℕ → G → 𝕜` is an $L^2$-bounded sequence (`‖(hφ n).toLp (φ n)‖ ≤ C`)
converging weakly in `Lp 𝕜 2 μ` to `φ₀ ∈ L²(μ)`, then `addGroupConv μ k (φ n)` converges uniformly
to `addGroupConv μ k φ₀` on every compact subset `K` of `G`. -/
theorem tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le
    {k : G → 𝕜} (hk : MemLp k 2 μ) {φ : ℕ → G → 𝕜} (hφ : ∀ n, MemLp (φ n) 2 μ)
    {φ₀ : G → 𝕜} (hφ₀ : MemLp φ₀ 2 μ) {C : ℝ} (hC : ∀ n, ‖(hφ n).toLp (φ n)‖ ≤ C)
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 2 μ) ((hφ n).toLp (φ n)))
      atTop (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 2 μ) (hφ₀.toLp φ₀)))) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n ↦ addGroupConv μ k (φ n)) (addGroupConv μ k φ₀) atTop K := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let hkn : MemLp (fun z ↦ star (k (-z))) 2 μ :=
    hk.star.comp_measurePreserving (Measure.measurePreserving_neg μ)
  let W : G → Lp 𝕜 2 μ := fun x ↦ DomAddAct.mk (-x) +ᵥ hkn.toLp (fun z ↦ star (k (-z)))
  have hW_cont : Continuous W :=
    (DomAddAct.continuous_mk.comp (continuous_neg (G := G))).vadd continuous_const
  have hrep {ψ : G → 𝕜} (hψ : MemLp ψ 2 μ) (x : G) : addGroupConv μ k ψ x = ⟪W x, hψ.toLp ψ⟫_𝕜 := by
    rw [addGroupConv_comm, addGroupConv_eq_inner_vadd hψ hk x]
  have hinner := PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner.mp hweak
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M : ℝ := max (max C ‖hφ₀.toLp φ₀‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCM : C ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h0M : ‖hφ₀.toLp φ₀‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨t, ht_fin, ht_sub⟩ := (Metric.totallyBounded_iff.mp (hK.image hW_cont).totallyBounded)
    (ε / (3 * M)) (div_pos hε (mul_pos (by norm_num) hM_pos))
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t,
      dist ⟪y, hφ₀.toLp φ₀⟫_𝕜 ⟪y, (hφ n).toLp (φ n)⟫_𝕜 < ε / 3 :=
    (ht_fin.eventually_all).mpr fun y _ ↦
      ((Metric.tendsto_nhds.mp (hinner y)) (ε / 3) (div_pos hε (by norm_num))).mono
        fun _ hn ↦ by rwa [dist_comm]
  filter_upwards [hev] with n hn x hxK
  obtain ⟨y, hy_t, hy_dist⟩ := mem_iUnion₂.mp (ht_sub ⟨x, hxK, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hy_dist
  rw [hrep hφ₀ x, hrep (hφ n) x, dist_eq_norm]
  have h1 : ‖⟪W x - y, hφ₀.toLp φ₀⟫_𝕜‖ < ε / 3 :=
    ((norm_inner_le_norm (𝕜 := 𝕜) _ _).trans
      (mul_le_mul_of_nonneg_left h0M (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_right hy_dist hM_pos).trans_eq (by field_simp [hM_pos.ne']))
  have h2 : ‖⟪y, hφ₀.toLp φ₀⟫_𝕜 - ⟪y, (hφ n).toLp (φ n)⟫_𝕜‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hn y hy_t
  have h3 : ‖⟪W x - y, (hφ n).toLp (φ n)⟫_𝕜‖ < ε / 3 :=
    ((norm_inner_le_norm (𝕜 := 𝕜) _ _).trans
      (mul_le_mul_of_nonneg_left ((hC n).trans hCM) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_right hy_dist hM_pos).trans_eq (by field_simp [hM_pos.ne']))
  have htri1 := norm_sub_le
    (⟪W x - y, hφ₀.toLp φ₀⟫_𝕜 + (⟪y, hφ₀.toLp φ₀⟫_𝕜 - ⟪y, (hφ n).toLp (φ n)⟫_𝕜))
    ⟪W x - y, (hφ n).toLp (φ n)⟫_𝕜
  have htri2 := norm_add_le ⟪W x - y, hφ₀.toLp φ₀⟫_𝕜
    (⟪y, hφ₀.toLp φ₀⟫_𝕜 - ⟪y, (hφ n).toLp (φ n)⟫_𝕜)
  rw [show ⟪W x, hφ₀.toLp φ₀⟫_𝕜 - ⟪W x, (hφ n).toLp (φ n)⟫_𝕜 =
      ⟪W x - y, hφ₀.toLp φ₀⟫_𝕜 + (⟪y, hφ₀.toLp φ₀⟫_𝕜 - ⟪y, (hφ n).toLp (φ n)⟫_𝕜) -
        ⟪W x - y, (hφ n).toLp (φ n)⟫_𝕜 by simp only [inner_sub_left]; ring]
  linarith

/-- **Sasvári's weak-to-compact-uniform convolution lemma.** On an LCA group `G` with a regular
Haar measure `μ`, if `k ∈ L²(μ)` and `φ : ℕ → G → 𝕜` converges weakly in `Lp 𝕜 2 μ` to
`φ₀ ∈ L²(μ)`, then `addGroupConv μ k (φ n)` converges uniformly to `addGroupConv μ k φ₀` on every
compact subset `K` of `G` (the $L^2$ norm bound being automatic by Banach--Steinhaus). -/
theorem tendstoUniformlyOn_addGroupConv_of_tendsto_weak
    {k : G → 𝕜} (hk : MemLp k 2 μ) {φ : ℕ → G → 𝕜} (hφ : ∀ n, MemLp (φ n) 2 μ)
    {φ₀ : G → 𝕜} (hφ₀ : MemLp φ₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 2 μ) ((hφ n).toLp (φ n)))
      atTop (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 2 μ) (hφ₀.toLp φ₀)))) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n ↦ addGroupConv μ k (φ n)) (addGroupConv μ k φ₀) atTop K := by
  obtain ⟨C, hC⟩ := hweak.isBounded_range_of_toWeakSpace.exists_norm_le
  exact tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le hk hφ hφ₀
    (fun n ↦ hC _ ⟨n, rfl⟩) hweak hK

/-- Right-kernel form of Sasvári's weak-to-compact-uniform convolution lemma: if `φ n → φ₀`
weakly in `Lp 𝕜 2 μ` and `k ∈ L²(μ)`, then `addGroupConv μ (φ n) k` converges uniformly to
`addGroupConv μ φ₀ k` on every compact subset `K` of `G`. -/
theorem tendstoUniformlyOn_addGroupConv_left_of_tendsto_weak
    {k : G → 𝕜} (hk : MemLp k 2 μ) {φ : ℕ → G → 𝕜} (hφ : ∀ n, MemLp (φ n) 2 μ)
    {φ₀ : G → 𝕜} (hφ₀ : MemLp φ₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 2 μ) ((hφ n).toLp (φ n)))
      atTop (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 2 μ) (hφ₀.toLp φ₀)))) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n ↦ addGroupConv μ (φ n) k) (addGroupConv μ φ₀ k) atTop K :=
  ((tendstoUniformlyOn_addGroupConv_of_tendsto_weak hk hφ hφ₀ hweak hK).congr
    (Eventually.of_forall fun n x _ ↦ addGroupConv_comm k (φ n) x)).congr_right
    fun x _ ↦ addGroupConv_comm k φ₀ x
end WeakUniformConv
end PaperLib.MeasureTheory

/-! ### 5. The Raikov--Sasvári theorem -/

namespace PaperLib.IsPositiveDefiniteSub
open TauCeti PaperLib.MeasureTheory

section RaikovSasvari
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- **The Raikov--Sasvári theorem (complex form).** On an LCA group `G` with a regular Haar
measure `μ`, if a sequence `f : ℕ → G → ℂ` of continuous positive-definite functions in `L²(μ)`
converges weakly in `Lp ℂ 2 μ` to a continuous positive-definite function `f₀ ∈ L²(μ)` and
`f n 0 → f₀ 0`, then `f` converges to `f₀` uniformly on every compact subset `K` of `G`. -/
theorem tendstoUniformlyOn_of_tendsto_weak_L2 {f : ℕ → G → ℂ} {f₀ : G → ℂ}
    (hf_pd : ∀ n, IsPositiveDefiniteSub (f n)) (hf_cont : ∀ n, Continuous (f n))
    (hf₀_pd : IsPositiveDefiniteSub f₀) (hf₀_cont : Continuous f₀)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 μ) ((hf n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℂ (Lp ℂ 2 μ) (hf₀.toLp f₀))))
    (h0 : Tendsto (fun n ↦ f n 0) atTop (𝓝 (f₀ 0))) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn f f₀ atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  let M₀ : ℝ := max (f₀ 0).re 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := (ε / 3) ^ 2 / (4 * M₀)
  have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hε3) (mul_pos (by norm_num) hM₀_pos)
  have hU_nhds : {g : G | (f₀ 0).re - (f₀ g).re < δ} ∈ 𝓝 (0 : G) :=
    ((continuous_const.sub (Complex.continuous_re.comp hf₀_cont)).isOpen_preimage
      (Set.Iio δ) isOpen_Iio).mem_nhds (by simp [hδ_pos])
  obtain ⟨S, hS_nhds, hS_sub, hS_cpt⟩ := LocallyCompactSpace.local_compact_nhds (0 : G) _ hU_nhds
  let V : Set G := interior S ∩ -(interior S)
  have hV_open : IsOpen V := isOpen_interior.inter isOpen_interior.neg
  have h0_int : (0 : G) ∈ interior S := mem_interior_iff_mem_nhds.mpr hS_nhds
  have h0V : (0 : G) ∈ V := ⟨h0_int, by simpa using h0_int⟩
  have hV_nhds : V ∈ 𝓝 (0 : G) := hV_open.mem_nhds h0V
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hV_symm : ∀ v ∈ V, -v ∈ V := fun _ hv ↦ ⟨hv.2, by simpa using hv.1⟩
  have hV_sub_S : V ⊆ S := inter_subset_left.trans interior_subset
  have hV_cpt : IsCompact (closure V) :=
    hS_cpt.closure.of_isClosed_subset isClosed_closure (closure_mono hV_sub_S)
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨0, h0V⟩
  have hV_top : μ V < ∞ := (measure_mono subset_closure).trans_lt hV_cpt.measure_lt_top
  have hμV_pos : 0 < (μ V).toReal := ENNReal.toReal_pos hV_pos.ne' hV_top.ne
  let χ : G → ℂ := V.indicator fun _ ↦ (((μ V).toReal)⁻¹ : ℂ)
  have hχ : MemLp χ 2 μ :=
    memLp_indicator_const 2 hV_meas.nullMeasurableSet (((μ V).toReal)⁻¹ : ℂ) (Or.inr hV_top.ne)
  have hA₀_lt : 2 * (f₀ 0).re * ((μ V).toReal)⁻¹ *
      ∫ g in V, ((f₀ 0).re - (f₀ g).re) ∂μ < (ε / 3) ^ 2 := by
    have hf₀_int : IntegrableOn (fun g ↦ (f₀ 0).re - (f₀ g).re) V μ :=
      integrableOn_of_continuous_of_norm_le (B := 2 * (f₀ 0).re) hV_top
        (continuous_const.sub (Complex.continuous_re.comp hf₀_cont)) fun g ↦ by
          rw [Real.norm_eq_abs]
          have h1 : |(f₀ 0).re| = (f₀ 0).re := abs_of_nonneg hf₀_pd.map_zero_re_nonneg
          have h2 : |(f₀ g).re| ≤ (f₀ 0).re :=
            (Complex.abs_re_le_norm _).trans (hf₀_pd.norm_apply_le_map_zero_re g)
          linarith [abs_sub ((f₀ 0).re) ((f₀ g).re)]
    have hint_le : ∫ g in V, ((f₀ 0).re - (f₀ g).re) ∂μ ≤ (μ V).toReal * δ := by
      have hle_ae : ∀ᵐ g ∂(μ.restrict V), (f₀ 0).re - (f₀ g).re ≤ δ :=
        (ae_restrict_mem hV_meas).mono fun g hgV ↦ le_of_lt (hS_sub (hV_sub_S hgV))
      exact (integral_mono_ae hf₀_int (integrableOn_const hV_top.ne) hle_ae).trans_eq
        (by rw [setIntegral_const, Measure.real_def, smul_eq_mul])
    have hcoeff_nonneg : 0 ≤ 2 * (f₀ 0).re * ((μ V).toReal)⁻¹ :=
      mul_nonneg (mul_nonneg zero_le_two hf₀_pd.map_zero_re_nonneg) (inv_nonneg.mpr hμV_pos.le)
    calc
      2 * (f₀ 0).re * ((μ V).toReal)⁻¹ * ∫ g in V, ((f₀ 0).re - (f₀ g).re) ∂μ ≤
          2 * (f₀ 0).re * ((μ V).toReal)⁻¹ * ((μ V).toReal * δ) :=
        mul_le_mul_of_nonneg_left hint_le hcoeff_nonneg
      _ = 2 * (f₀ 0).re * δ := by field_simp [hμV_pos.ne']
      _ ≤ 2 * M₀ * δ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two) hδ_pos.le
      _ = (ε / 3) ^ 2 / 2 := by dsimp only [δ]; field_simp [hM₀_pos.ne']; ring
      _ < (ε / 3) ^ 2 := half_lt_self (sq_pos_of_pos hε3)
  have hf₀_conv_lt (x : G) : ‖f₀ x - addGroupConv μ f₀ χ x‖ < ε / 3 := by
    simpa only [abs_of_nonneg (norm_nonneg _), abs_of_pos hε3] using sq_lt_sq.mp
      ((norm_sub_addGroupConv_indicator_sq_le hf₀_pd hf₀_cont
        hV_nhds hV_meas hV_symm hV_cpt x).trans_lt hA₀_lt)
  have hint_V_tendsto :
      Tendsto (fun n ↦ ∫ g in V, (f n g).re ∂μ) atTop (𝓝 (∫ g in V, (f₀ g).re ∂μ)) := by
    have : IsFiniteMeasure (μ.restrict V) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    let indV : Lp ℂ 2 μ := indicatorConstLp 2 hV_meas hV_top.ne (1 : ℂ)
    have hinner := (PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner.mp hweak) indV
    have hind_eq {ψ : G → ℂ} (hψ : MemLp ψ 2 μ) :
        (⟪indV, hψ.toLp ψ⟫_ℂ).re = ∫ g in V, (ψ g).re ∂μ := by
      rw [L2.inner_indicatorConstLp_one hV_meas hV_top.ne (hψ.toLp ψ),
        setIntegral_congr_ae hV_meas (hψ.coeFn_toLp.mono fun _ hg _ ↦ hg)]
      exact (Complex.reCLM.integral_comp_comm ((hψ.restrict V).integrable one_le_two)).symm
    have hre_tendsto := (Complex.continuous_re.tendsto _).comp hinner
    rw [Function.comp_def, hind_eq hf₀] at hre_tendsto
    exact hre_tendsto.congr fun n ↦ hind_eq (hf n)
  have hAn_tendsto : Tendsto (fun n ↦ 2 * (f n 0).re * ((μ V).toReal)⁻¹ *
      ∫ g in V, ((f n 0).re - (f n g).re) ∂μ) atTop
      (𝓝 (2 * (f₀ 0).re * ((μ V).toReal)⁻¹ * ∫ g in V, ((f₀ 0).re - (f₀ g).re) ∂μ)) := by
    have h0_re : Tendsto (fun n ↦ (f n 0).re) atTop (𝓝 (f₀ 0).re) :=
      (Complex.continuous_re.tendsto _).comp h0
    have hsub_eq {ψ : G → ℂ} (hψ_pd : IsPositiveDefiniteSub ψ) (hψ_cont : Continuous ψ) :
        ∫ g in V, ((ψ 0).re - (ψ g).re) ∂μ = (μ V).toReal * (ψ 0).re - ∫ g in V, (ψ g).re ∂μ := by
      have hψ_int : IntegrableOn (fun g ↦ (ψ g).re) V μ :=
        integrableOn_of_continuous_of_norm_le hV_top (Complex.continuous_re.comp hψ_cont) fun g ↦
          (Complex.abs_re_le_norm _).trans (hψ_pd.norm_apply_le_map_zero_re g)
      rw [integral_sub (integrableOn_const hV_top.ne) hψ_int, setIntegral_const, Measure.real_def,
        smul_eq_mul]
    simp_rw [fun n ↦ hsub_eq (hf_pd n) (hf_cont n), hsub_eq hf₀_pd hf₀_cont]
    exact ((h0_re.const_mul 2).mul_const ((μ V).toReal)⁻¹).mul
      ((h0_re.const_mul (μ V).toReal).sub hint_V_tendsto)
  have hconv_ev := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_addGroupConv_left_of_tendsto_weak hχ hf hf₀ hweak hK)) (ε / 3) hε3
  filter_upwards [hAn_tendsto.eventually (gt_mem_nhds hA₀_lt), hconv_ev] with n hAn hconv_n x hxK
  have hfn_conv_lt : ‖f n x - addGroupConv μ (f n) χ x‖ < ε / 3 := by
    simpa only [abs_of_nonneg (norm_nonneg _), abs_of_pos hε3] using sq_lt_sq.mp
      ((norm_sub_addGroupConv_indicator_sq_le (hf_pd n) (hf_cont n)
        hV_nhds hV_meas hV_symm hV_cpt x).trans_lt hAn)
  have hmid_lt : ‖addGroupConv μ f₀ χ x - addGroupConv μ (f n) χ x‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hconv_n x hxK
  have htri1 := norm_sub_le
    ((f₀ x - addGroupConv μ f₀ χ x) + (addGroupConv μ f₀ χ x - addGroupConv μ (f n) χ x))
    (f n x - addGroupConv μ (f n) χ x)
  have htri2 := norm_add_le (f₀ x - addGroupConv μ f₀ χ x)
    (addGroupConv μ f₀ χ x - addGroupConv μ (f n) χ x)
  rw [dist_eq_norm, show f₀ x - f n x =
      (f₀ x - addGroupConv μ f₀ χ x) + (addGroupConv μ f₀ χ x - addGroupConv μ (f n) χ x) -
        (f n x - addGroupConv μ (f n) χ x) by ring]
  linarith [hf₀_conv_lt x]

private lemma inner_toLp_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℂ 2 μ) {g : α → ℝ} (hg : MemLp g 2 μ) :
    ⟪v, (hg.ofReal : MemLp (fun x ↦ (g x : ℂ)) 2 μ).toLp fun x ↦ (g x : ℂ)⟫_ℂ =
      ((⟪(Complex.reCLM.comp_memLp' (Lp.memLp v)).toLp fun x ↦ (v x).re, hg.toLp g⟫_ℝ : ℝ) : ℂ) -
        Complex.I * ((⟪(Complex.imCLM.comp_memLp' (Lp.memLp v)).toLp fun x ↦ (v x).im,
          hg.toLp g⟫_ℝ : ℝ) : ℂ) := by
  let hv_re : MemLp (fun x ↦ (v x).re) 2 μ := Complex.reCLM.comp_memLp' (Lp.memLp v)
  let hv_im : MemLp (fun x ↦ (v x).im) 2 μ := Complex.imCLM.comp_memLp' (Lp.memLp v)
  let hg_c : MemLp (fun x ↦ (g x : ℂ)) 2 μ := hg.ofReal
  have hae {u : α → ℝ} (hu : MemLp u 2 μ) :
      ∫ x, ⟪(hu.toLp u) x, (hg.toLp g) x⟫_ℝ ∂μ = ∫ x, u x * g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with _ hx₁ hx₂; simp [hx₁, hx₂, mul_comm]
  have hre_c : Integrable (fun x ↦ (((v x).re * g x : ℝ) : ℂ)) μ := (hv_re.integrable_mul hg).ofReal
  have him_c : Integrable (fun x ↦ Complex.I * (((v x).im * g x : ℝ) : ℂ)) μ :=
    ((hv_im.integrable_mul hg).ofReal :
      Integrable (fun x ↦ (((v x).im * g x : ℝ) : ℂ)) μ).const_mul Complex.I
  rw [L2.inner_def, L2.inner_def, L2.inner_def, hae hv_re, hae hv_im, ← integral_complex_ofReal,
    ← integral_complex_ofReal, ← integral_const_mul, ← integral_sub hre_c him_c]
  refine integral_congr_ae (hg_c.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, RCLike.inner_apply]; apply Complex.ext <;> simp [mul_comm]

private lemma tendsto_weak_L2_complex_of_real
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ) ((hf n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (hf₀.toLp f₀)))) :
    Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 μ)
      (((hf n).ofReal : MemLp (fun x ↦ (f n x : ℂ)) 2 μ).toLp fun x ↦ (f n x : ℂ)))
      atTop (𝓝 (toWeakSpace ℂ (Lp ℂ 2 μ)
        ((hf₀.ofReal : MemLp (fun x ↦ (f₀ x : ℂ)) 2 μ).toLp fun x ↦ (f₀ x : ℂ)))) := by
  rw [PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner]; intro v
  have hinner_real := PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner.mp hweak
  simp_rw [fun n ↦ inner_toLp_ofReal_eq v (hf n), inner_toLp_ofReal_eq v hf₀]
  exact ((Complex.continuous_ofReal.tendsto _).comp (hinner_real _)).sub
    (((Complex.continuous_ofReal.tendsto _).comp (hinner_real _)).const_mul Complex.I)

/-- **The Raikov--Sasvári theorem (real form).** On an LCA group `G` with a regular Haar measure
`μ`, if `f : ℕ → G → ℝ` and `f₀ : G → ℝ` are continuous positive-definite functions in `L²(μ)`
such that `(hf n).toLp (f n)` converges weakly in `Lp ℝ 2 μ` to `hf₀.toLp f₀` and
`f n 0 → f₀ 0`, then `f` converges to `f₀` uniformly on every compact subset `K` of `G`. -/
theorem tendstoUniformlyOn_real_of_tendsto_weak_L2
    {f : ℕ → G → ℝ} {f₀ : G → ℝ}
    (hf_pd : ∀ n, IsPositiveDefiniteSub fun x ↦ (f n x : ℂ)) (hf_cont : ∀ n, Continuous (f n))
    (hf₀_pd : IsPositiveDefiniteSub fun x ↦ (f₀ x : ℂ)) (hf₀_cont : Continuous f₀)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ) ((hf n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (hf₀.toLp f₀))))
    (h0 : Tendsto (fun n ↦ f n 0) atTop (𝓝 (f₀ 0))) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn f f₀ atTop K := by
  have hc := tendstoUniformlyOn_of_tendsto_weak_L2
    hf_pd (fun n ↦ Complex.continuous_ofReal.comp (hf_cont n))
    hf₀_pd (Complex.continuous_ofReal.comp hf₀_cont) (fun n ↦ (hf n).ofReal) hf₀.ofReal
    (tendsto_weak_L2_complex_of_real hf hf₀ hweak) ((Complex.continuous_ofReal.tendsto _).comp h0)
    hK
  rw [Metric.tendstoUniformlyOn_iff] at hc ⊢; intro ε hε
  filter_upwards [hc ε hε] with n hn x hxK
  have hx := hn x hxK
  rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hx
end RaikovSasvari

end PaperLib.IsPositiveDefiniteSub

/-! ### 6. Sharpness witness for the origin-convergence hypothesis -/

namespace PaperLib.PositiveDefiniteGroup

section SharpnessWitness

open TauCeti

/-- Modulated triangular tent sequence `x ↦ max (1 - |x|) 0 * Real.cos (n * x)` on `ℝ`,
witnessing that weak $L^2(\mathbb{R})$ convergence of continuous positive-definite functions does
not imply compact-uniform convergence when `f_n 0 ↛ f₀ 0`. -/
noncomputable def modulatedTent (n : ℕ) (x : ℝ) : ℝ := max (1 - |x|) 0 * Real.cos ((n : ℝ) * x)

/-- Function-level unfolding of `PaperLib.PositiveDefiniteGroup.modulatedTent`. -/
theorem modulatedTent_def (n : ℕ) :
    modulatedTent n = fun x ↦ max (1 - |x|) 0 * Real.cos ((n : ℝ) * x) := by
  ext x; rw [modulatedTent]

@[grind =] theorem modulatedTent_apply (n : ℕ) (x : ℝ) :
    modulatedTent n x = max (1 - |x|) 0 * Real.cos ((n : ℝ) * x) := by rw [modulatedTent]

/-- At the origin, every `modulatedTent n` takes the value `1`. -/
@[grind =] theorem modulatedTent_apply_zero (n : ℕ) : modulatedTent n 0 = 1 := by
  simp [modulatedTent_apply]

/-- Every `modulatedTent n` is continuous on `ℝ`. -/
theorem continuous_modulatedTent (n : ℕ) : Continuous (modulatedTent n) := by
  rw [modulatedTent_def]; fun_prop

private lemma isPositiveDefiniteSub_cos_mul (ω : ℝ) :
    IsPositiveDefiniteSub (fun x : ℝ ↦ (Real.cos (ω * x) : ℂ)) := by
  refine isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun m c v ↦ ?_
  have hsq (φ : ℝ → ℝ) :
      ((Complex.normSq (∑ i : Fin m, conj (c i) * (φ (ω * v i) : ℂ)) : ℝ) : ℂ) =
        ∑ i : Fin m, ∑ j : Fin m, c i * conj (c j) * ((φ (ω * v i) * φ (ω * v j) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show (∑ i : Fin m, ∑ j : Fin m, c i * conj (c j) * (Real.cos (ω * (v i - v j)) : ℂ)) =
      ((Complex.normSq (∑ i : Fin m, conj (c i) * (Real.cos (ω * v i) : ℂ)) +
        Complex.normSq (∑ i : Fin m, conj (c i) * (Real.sin (ω * v i) : ℂ)) : ℝ) : ℂ) by
    rw [Complex.ofReal_add, hsq Real.cos, hsq Real.sin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, Real.cos_sub, Complex.ofReal_add]; ring]
  exact RCLike.ofReal_nonneg.mpr (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-- Every `modulatedTent n` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_modulatedTent (n : ℕ) :
    IsPositiveDefiniteSub (fun x : ℝ ↦ (modulatedTent n x : ℂ)) := by
  rw [show (fun x : ℝ ↦ (modulatedTent n x : ℂ)) =
      fun x : ℝ ↦ (unnormalizedTent 1 x : ℂ) * (Real.cos ((n : ℝ) * x) : ℂ) from
    funext fun x ↦ by
      rw [modulatedTent_apply, unnormalizedTent_apply, max_comm, Complex.ofReal_mul]]
  exact (isPositiveDefiniteSub_unnormalizedTent 1).mul (isPositiveDefiniteSub_cos_mul n)

private lemma tent_one_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    max (1 - |x|) 0 = 0 := by rw [Set.mem_Icc, ← abs_le] at hx; exact max_eq_right (by linarith)

private lemma hasCompactSupport_tent_one : HasCompactSupport (fun x : ℝ ↦ max (1 - |x|) 0) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun _ hx ↦
    tent_one_eq_zero_of_notMem_Icc hx

/-- Every `modulatedTent n` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_modulatedTent (n : ℕ) : MemLp (modulatedTent n) 2 volume := by
  refine (continuous_modulatedTent n).memLp_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ ?_
  rw [modulatedTent_apply, tent_one_eq_zero_of_notMem_Icc hx, zero_mul]

/-- Every complex lift `x ↦ (modulatedTent n x : ℂ)` belongs to $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_modulatedTent_complex (n : ℕ) :
    MemLp (fun x : ℝ ↦ (modulatedTent n x : ℂ)) 2 volume := (memLp_modulatedTent n).ofReal

/-- **Weak $L^2(\mathbb{R})$ convergence to `0` of `modulatedTent` (real form).** By the
Riemann--Lebesgue lemma, `(memLp_modulatedTent n).toLp (modulatedTent n)` converges weakly in
`Lp ℝ 2 volume` to `0` as `n → ∞`. -/
theorem tendsto_toWeakSpace_modulatedTent :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 volume)
      ((memLp_modulatedTent n).toLp (modulatedTent n))) atTop (𝓝 0) := by
  rw [show (0 : WeakSpace ℝ (Lp ℝ 2 volume)) = toWeakSpace ℝ (Lp ℝ 2 volume) 0 from
    (map_zero _).symm, PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner]
  intro v; rw [inner_zero_right]
  have ht_mem : MemLp (fun x : ℝ ↦ max (1 - |x|) 0) 2 volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ max (1 - |x|) 0).memLp_of_hasCompactSupport
      hasCompactSupport_tent_one
  let g : ℝ → ℝ := fun x ↦ v x * max (1 - |x|) 0
  have hg_int : Integrable g volume := (Lp.memLp v).integrable_mul ht_mem
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) / (2 * Real.pi)
  have hw_cocompact : Tendsto w atTop (cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop.atTop_div_const Real.two_pi_pos).mono_right atTop_le_cocompact
  have hre := (Complex.continuous_re.tendsto 0).comp
    ((Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ ↦ (g x : ℂ))).comp hw_cocompact)
  rw [Complex.zero_re] at hre; refine hre.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
  have hint_exp : Integrable (fun x : ℝ ↦ 𝐞 (-(x * w n)) • (g x : ℂ)) volume := by
    have hc : AEStronglyMeasurable (fun x : ℝ ↦ (𝐞 (-(x * w n)) : ℂ)) volume :=
      (by fun_prop : Continuous fun x : ℝ ↦ (𝐞 (-(x * w n)) : ℂ)).aestronglyMeasurable
    have hg_c : AEStronglyMeasurable (fun x : ℝ ↦ (g x : ℂ)) volume :=
      hg_int.ofReal.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ 𝐞 (-(x * w n)) • (g x : ℂ)) volume := by
      simpa only [Circle.smul_def, smul_eq_mul, Pi.mul_def] using hc.mul hg_c
    exact hg_int.norm.mono' hmeas (ae_of_all _ fun _ ↦ by rw [Circle.norm_smul, Complex.norm_real])
  change Complex.reCLM (∫ x : ℝ, 𝐞 (-(x * w n)) • (g x : ℂ)) = _
  rw [← Complex.reCLM.integral_comp_comm hint_exp, L2.inner_def]
  refine integral_congr_ae ((memLp_modulatedTent n).coeFn_toLp.mono fun x hx ↦ ?_); dsimp only
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply, modulatedTent_apply]
  have harg : 2 * Real.pi * -(x * w n) = -((n : ℝ) * x) := by
    dsimp only [w]; field_simp [Real.pi_ne_zero]
  rw [harg, Complex.reCLM_apply, mul_comm _ (g x : ℂ), Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, g]; ring

/-- **Weak $L^2(\mathbb{R}, \mathbb{C})$ convergence to `0` of `modulatedTent` (complex form).** -/
theorem tendsto_toWeakSpace_modulatedTent_complex :
    Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 volume)
      ((memLp_modulatedTent_complex n).toLp fun x ↦ (modulatedTent n x : ℂ))) atTop (𝓝 0) := by
  rw [show (0 : WeakSpace ℂ (Lp ℂ 2 volume)) = toWeakSpace ℂ (Lp ℂ 2 volume) 0 from
    (map_zero _).symm, PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner]
  intro v; rw [inner_zero_right]
  have hreal := PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner.mp
    (show Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 volume)
        ((memLp_modulatedTent n).toLp (modulatedTent n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 volume) 0)) by simpa using tendsto_toWeakSpace_modulatedTent)
  simp_rw [fun n ↦ PaperLib.IsPositiveDefiniteSub.inner_toLp_ofReal_eq v (memLp_modulatedTent n)]
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp
    (by simpa using hreal ((Complex.reCLM.comp_memLp' (Lp.memLp v)).toLp fun x ↦ (v x).re))
  have h2 := ((Complex.continuous_ofReal.tendsto 0).comp
    (by simpa using hreal ((Complex.imCLM.comp_memLp' (Lp.memLp v)).toLp fun x ↦ (v x).im)))
  simpa using h1.sub (h2.const_mul Complex.I)

/-- The values `modulatedTent n 0 = 1` at the origin do not converge to `0`. -/
theorem not_tendsto_modulatedTent_zero : ¬ Tendsto (fun n ↦ modulatedTent n 0) atTop (𝓝 0) := by
  simp only [modulatedTent_apply_zero]
  exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- `modulatedTent` fails to converge uniformly to `0` on the compact singleton `{0}`. -/
theorem not_tendstoUniformlyOn_modulatedTent_singleton_zero :
    ¬ TendstoUniformlyOn modulatedTent 0 atTop ({0} : Set ℝ) :=
  fun h ↦ not_tendsto_modulatedTent_zero (h.tendsto_at (Set.mem_singleton 0))

/-- **Sharpness of the origin-convergence hypothesis in the Raikov--Sasvári theorem.** There
exists a sequence `f : ℕ → ℝ → ℂ` of continuous positive-definite functions in $L^2(\mathbb{R})$
converging weakly to `0` in $L^2(\mathbb{R})$ such that `f n 0 = 1` for all `n` and `f` fails to
converge uniformly to `0` on the compact set `{0}`. -/
theorem exists_tendsto_weak_L2_not_tendstoUniformlyOn_compact :
    ∃ (f : ℕ → ℝ → ℂ) (hf : ∀ n, MemLp (f n) 2 volume),
      (∀ n, Continuous (f n)) ∧ (∀ n, IsPositiveDefiniteSub (f n)) ∧
      Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 volume) ((hf n).toLp (f n))) atTop (𝓝 0) ∧
      (∀ n, f n 0 = 1) ∧ ¬ TendstoUniformlyOn f 0 atTop ({0} : Set ℝ) := by
  refine ⟨fun n x ↦ (modulatedTent n x : ℂ), memLp_modulatedTent_complex,
    fun n ↦ Complex.continuous_ofReal.comp (continuous_modulatedTent n),
    isPositiveDefiniteSub_modulatedTent, tendsto_toWeakSpace_modulatedTent_complex,
    fun n ↦ by simp [modulatedTent_apply_zero], fun hunif ↦ ?_⟩
  have h0 := hunif.tendsto_at (Set.mem_singleton (0 : ℝ))
  simp only [modulatedTent_apply_zero, Complex.ofReal_one, Pi.zero_apply] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
end SharpnessWitness
end PaperLib.PositiveDefiniteGroup
