/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Domain-Restricted Hessians, Lipschitz-Hessian Taylor Calculus, and Coordinate Bounds

Restricted-domain second-order differential calculus on real Hilbert spaces and Euclidean
domains:

1. **Restricted-domain Hessian operator** (`TauCeti.hessianOperatorWithin`): the Fréchet
   derivative within `s` of `gradientWithin f s`, its Riesz formula, agreement with
   `TauCeti.hessianOperator` under local unique differentiability (plus a counterexample showing
   pointwise `UniqueDiffWithinAt` alone fails), and Schwarz symmetry via `x ∈ closure (interior s)`
   and unconditionally on convex `UniqueDiffOn` sets in arbitrary Hilbert spaces.
2. **Domain-restricted Lipschitz Hessian predicate** (`TauCeti.HasLipschitzHessianOn`): regularity
   and operator-norm Lipschitz bounds on `s`, monotonicity, negation, `Set.univ` equivalence, and
   restriction from `PaperLib.Optimization.HasLipschitzHessian`.
3. **Convex-domain second-order Taylor calculus**: fundamental-theorem integral identities and
   sharp `L / 2` gradient and `L / 6` scalar Taylor remainder bounds on convex `UniqueDiffOn` sets.
4. **Euclidean coordinate Hessian matrices & $C^3$ Frobenius bound**
   (`TauCeti.hessianMatrixWithin`): `Matrix.toEuclideanCLM` identification and
   `TauCeti.HasLipschitzHessianOn.of_contDiffOn_three_bound`.
5. **Non-vacuity, sharpness, and separation witnesses** on `Set.Icc (-1) 1`.

## Main declarations

* `TauCeti.hessianOperatorWithin`, `TauCeti.hessianOperatorWithin_{def,univ,neg}`,
  `TauCeti.hessianOperatorWithin_eq_continuousLinearMapOfBilin`,
  `TauCeti.inner_hessianOperatorWithin_left`, `TauCeti.gradientWithin_eq_gradient`,
  `TauCeti.hessianOperatorWithin_eq_hessianOperator`,
  `TauCeti.hessianOperatorWithin_eq_hessianOperator_of_{uniqueDiffOn,mem_nhds}`,
  `TauCeti.exists_contDiff_uniqueDiffWithinAt_hessianOperatorWithin_ne_hessianOperator`,
  `TauCeti.isSymmetric_hessianOperatorWithin`,
  `TauCeti.isSymmetric_hessianOperatorWithin_of_convex`.
* `TauCeti.HasLipschitzHessianOn`, `TauCeti.hasLipschitzHessianOn_{def,iff,univ_iff}`,
  `TauCeti.HasLipschitzHessianOn.{nonneg,contDiffOn,lipschitz_hessian,mono,mono_set}`,
  `TauCeti.HasLipschitzHessianOn.{continuousOn_hessian,neg}`,
  `TauCeti.HasLipschitzHessian.{contDiff_two,hasLipschitzHessianOn}`.
* `TauCeti.HasLipschitzHessianOn.gradientWithin_sub_eq_integral_hessianWithin`,
  `TauCeti.HasLipschitzHessianOn.norm_gradientWithin_sub_sub_hessianWithin_le`,
  `TauCeti.HasLipschitzHessianOn.{sub_taylor2Within_eq_integral,abs_sub_taylor2Within_le}`.
* `TauCeti.hessianMatrixWithin`, `TauCeti.hessianMatrixWithin_{def,apply,transpose}`,
  `TauCeti.hessianMatrixWithin_transpose_of_convex`,
  `TauCeti.toEuclideanCLM_hessianMatrixWithin_eq`,
  `TauCeti.norm_hessianOperatorWithin_sub_eq_l2OpNorm`,
  `TauCeti.HasLipschitzHessianOn.of_contDiffOn_three_bound`.
* `TauCeti.hasLipschitzHessianOn_cube_div_six_Icc`, `TauCeti.hasLipschitzHessianOn_quartic_Icc`,
  `TauCeti.not_hasLipschitzHessianOn_quartic_Icc_of_lt`, `TauCeti.not_hasLipschitzHessian_quartic`.

## References

* Krishan Kumar, Ishan Bajaj, *A Cubic Underestimator for Deterministic Global Optimization*,
  arXiv:2610.33836 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped RealInnerProductSpace ContDiff

namespace TauCeti

private lemma hasDerivAt_seg_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x

private lemma continuousOn_gradientWithin_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {s : Set E}
    (hf : ContDiffOn ℝ 2 f s) (hs : UniqueDiffOn ℝ s) : ContinuousOn (gradientWithin f s) s :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin hs one_le_two)

private lemma mem_convex_add_smul_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {x y₁ y₂ : E} (hx : x ∈ s) (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    x + a • (y₁ - x) + b • (y₂ - x) ∈ s := by
  have hconv : (1 - a - b) • x + a • y₁ + b • y₂ ∈ s := by
    by_cases h0 : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simpa [ha0, hb0] using hx
    · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
      have hq : (a / (a + b)) • y₁ + (b / (a + b)) • y₂ ∈ s :=
        hs hy₁ hy₂ (div_nonneg ha hpos.le) (div_nonneg hb hpos.le) (by field_simp [hpos.ne'])
      convert hs hx hq (sub_nonneg.2 hab) hpos.le (by ring) using 1
      simp only [smul_add, smul_smul]
      rw [show (a + b) * (a / (a + b)) = a by field_simp [hpos.ne'],
        show (a + b) * (b / (a + b)) = b by field_simp [hpos.ne']]; module
  convert hconv using 1; module

private lemma integral_seg_eq_sub_of_hasFDerivWithinAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs_conv : Convex ℝ s) {g : E → F} {g' : E → E →L[ℝ] F}
    (hg_cont : ContinuousOn g s) (hg'_cont : ContinuousOn (fun z ↦ g' z) s)
    (hg_fd : ∀ z ∈ s, HasFDerivWithinAt g (g' z) s z) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ∫ t in (0 : ℝ)..1, g' (x + t • (y - x)) (y - x) = g y - g x := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hmaps : MapsTo γ (Set.Icc (0 : ℝ) 1) s := fun _ ht ↦ hs_conv.add_smul_sub_mem hx hy ht
  have hcont : ContinuousOn (fun t : ℝ ↦ g (γ t)) (Set.Icc (0 : ℝ) 1) :=
    hg_cont.comp (by fun_prop) hmaps
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ g (γ t)) (g' (γ t) (y - x)) (Set.Ioi t) t := by
    intro t ht
    have hmaps_Ico : MapsTo γ (Set.Ico t 1) s := fun _ hu ↦ hmaps ⟨ht.1.le.trans hu.1, hu.2.le⟩
    exact ((hg_fd (γ t) (hmaps ⟨ht.1.le, ht.2.le⟩)).comp_hasDerivWithinAt t
      (hasDerivAt_seg_domain x y t).hasDerivWithinAt hmaps_Ico).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGT ht.2)
  have hint : IntervalIntegrable (fun t : ℝ ↦ g' (γ t) (y - x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact ((hg'_cont.comp (by fun_prop) hmaps).clm_apply continuousOn_const).integrableOn_Icc
  simpa [γ] using intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont
    hderiv hint

/-! ### 1. Restricted-domain Hessian operator -/

section HessianOperatorWithin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restricted-domain Hessian operator of `f : E → ℝ` on `s : Set E` at `x : E`, defined as the
Fréchet derivative within `s` of `gradientWithin f s`. -/
def hessianOperatorWithin (f : E → ℝ) (s : Set E) (x : E) : E →L[ℝ] E :=
  fderivWithin ℝ (gradientWithin f s) s x

/-- Definitional unfolding of `TauCeti.hessianOperatorWithin`. -/
theorem hessianOperatorWithin_def (f : E → ℝ) (s : Set E) (x : E) :
    hessianOperatorWithin f s x = fderivWithin ℝ (gradientWithin f s) s x := rfl

private lemma hasFDerivWithinAt_gradientWithin_of_contDiffOn {f : E → ℝ} {s : Set E} {x : E}
    (hf : ContDiffOn ℝ 2 f s) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    HasFDerivWithinAt (gradientWithin f s) (hessianOperatorWithin f s x) s x := by
  have hfd : DifferentiableWithinAt ℝ (fderivWithin ℝ f s) s x :=
    ((hf x hx).fderivWithin_right hs (by norm_num) hx).differentiableWithinAt one_ne_zero
  exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt
    |>.comp_differentiableWithinAt x hfd).hasFDerivWithinAt

/-- On `Set.univ`, `hessianOperatorWithin` reduces to `TauCeti.hessianOperator`. -/
@[simp]
theorem hessianOperatorWithin_univ (f : E → ℝ) (x : E) :
    hessianOperatorWithin f Set.univ x = hessianOperator f x := by
  rw [hessianOperatorWithin_def, gradientWithin_univ, fderivWithin_univ, fderiv_gradient]

/-- Negation rule for `hessianOperatorWithin` when `s` has unique differentiability near `x`
within `s` and at `x`. -/
theorem hessianOperatorWithin_neg {f : E → ℝ} {s : Set E} {x : E}
    (hxs : UniqueDiffWithinAt ℝ s x) (hs_ev : ∀ᶠ y in 𝓝[s] x, UniqueDiffWithinAt ℝ s y) :
    hessianOperatorWithin (-f) s x = -hessianOperatorWithin f s x := by
  have hev : gradientWithin (-f) s =ᶠ[𝓝[s] x] -gradientWithin f s :=
    hs_ev.mono fun y hy ↦ by simp [gradientWithin, fderivWithin_neg hy]
  have hx : gradientWithin (-f) s x = (-gradientWithin f s) x := by
    simp [gradientWithin, fderivWithin_neg hxs]
  rw [hessianOperatorWithin_def, hessianOperatorWithin_def, hev.fderivWithin_eq hx,
    fderivWithin_neg hxs]

/-- Riesz bilinear representation of `hessianOperatorWithin` at any point of unique
differentiability within `s`. -/
theorem hessianOperatorWithin_eq_continuousLinearMapOfBilin {f : E → ℝ} {s : Set E} {x : E}
    (hxs : UniqueDiffWithinAt ℝ s x) :
    hessianOperatorWithin f s x =
      continuousLinearMapOfBilin (fderivWithin ℝ (fderivWithin ℝ f s) s x) := by
  rw [hessianOperatorWithin_def]
  have hcomp : gradientWithin f s =
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv :
        StrongDual ℝ E → E) ∘ fderivWithin ℝ f s := rfl
  rw [hcomp, (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.comp_fderivWithin hxs]
  rfl

/-- Inner-product evaluation of `hessianOperatorWithin` in terms of the iterated
`fderivWithin` at a point of unique differentiability within `s`. -/
theorem inner_hessianOperatorWithin_left {f : E → ℝ} {s : Set E} {x : E}
    (hxs : UniqueDiffWithinAt ℝ s x) (v w : E) :
    ⟪hessianOperatorWithin f s x v, w⟫_ℝ = fderivWithin ℝ (fderivWithin ℝ f s) s x v w := by
  rw [hessianOperatorWithin_eq_continuousLinearMapOfBilin hxs, continuousLinearMapOfBilin_apply]

/-- Agreement of `gradientWithin` with `gradient` at a point of differentiability and unique
differentiability within `s`. -/
theorem gradientWithin_eq_gradient {f : E → ℝ} {s : Set E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hxs : UniqueDiffWithinAt ℝ s x) :
    gradientWithin f s x = gradient f x := by
  rw [gradientWithin, gradient, hf.fderivWithin hxs]

/-- Agreement of `hessianOperatorWithin` with `hessianOperator` when `f` is `C²` at `x` and `s`
has unique differentiability near `x` within `s`. -/
theorem hessianOperatorWithin_eq_hessianOperator {f : E → ℝ} {s : Set E} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hxs : UniqueDiffWithinAt ℝ s x)
    (hs_ev : ∀ᶠ y in 𝓝[s] x, UniqueDiffWithinAt ℝ s y) :
    hessianOperatorWithin f s x = hessianOperator f x := by
  have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hgrad_ev : gradientWithin f s =ᶠ[𝓝[s] x] gradient f := by
    filter_upwards [nhdsWithin_le_nhds hdiff_ev, hs_ev] with y hyd hyu
    exact gradientWithin_eq_gradient hyd hyu
  have hgrad_x : gradientWithin f s x = gradient f x :=
    gradientWithin_eq_gradient (hf.differentiableAt (by norm_num)) hxs
  rw [hessianOperatorWithin_def,
    (hf.hasFDerivAt_gradient.hasFDerivWithinAt.congr_of_eventuallyEq hgrad_ev hgrad_x).fderivWithin
      hxs]

/-- On a `UniqueDiffOn` set `s`, `hessianOperatorWithin` agrees with `hessianOperator` at every
point `x ∈ s` where `f` is `C²`. -/
theorem hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn {f : E → ℝ} {s : Set E} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    hessianOperatorWithin f s x = hessianOperator f x :=
  hessianOperatorWithin_eq_hessianOperator hf (hs x hx)
    (eventually_nhdsWithin_of_forall fun _ hy ↦ hs _ hy)

/-- When `s ∈ 𝓝 x`, `hessianOperatorWithin f s x = hessianOperator f x` unconditionally. -/
theorem hessianOperatorWithin_eq_hessianOperator_of_mem_nhds {f : E → ℝ} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) : hessianOperatorWithin f s x = hessianOperator f x := by
  have hev : gradientWithin f s =ᶠ[𝓝 x] gradient f := by
    filter_upwards [eventually_eventually_nhds.2 hs] with y hy
    rw [gradientWithin, gradient, fderivWithin_of_mem_nhds hy]
  rw [hessianOperatorWithin_def, fderivWithin_of_mem_nhds hs, hev.fderiv_eq, fderiv_gradient]

/-- Pointwise `UniqueDiffWithinAt ℝ s x` alone (without `UniqueDiffOn` or local unique
differentiability along `𝓝[s] x`) is insufficient for
`hessianOperatorWithin f s x = hessianOperator f x`. -/
theorem exists_contDiff_uniqueDiffWithinAt_hessianOperatorWithin_ne_hessianOperator :
    ∃ (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ),
      ContDiff ℝ 2 f ∧ UniqueDiffWithinAt ℝ s x ∧ x ∈ s ∧
        hessianOperatorWithin f s x ≠ hessianOperator f x := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  let s : Set ℝ := insert 0 (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹)
  have hs0 : UniqueDiffWithinAt ℝ s 0 := by
    refine ⟨?_, subset_closure (Set.mem_insert 0 _)⟩
    have htan : (1 : ℝ) ∈ tangentConeAt ℝ s 0 :=
      mem_tangentConeAt_of_seq atTop (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹)
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        (Eventually.of_forall fun n ↦ Set.mem_insert_of_mem 0 ⟨n, by simp⟩)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
          have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          simp only [smul_eq_mul]; exact (mul_inv_cancel₀ hn).symm))
    have htop : Submodule.span ℝ (tangentConeAt ℝ s 0) = ⊤ := by
      rw [Submodule.eq_top_iff']; intro r
      simpa [smul_eq_mul] using Submodule.smul_mem _ r (Submodule.subset_span htan)
    rw [htop]; exact dense_univ
  refine ⟨f, s, 0, by fun_prop, hs0, Set.mem_insert 0 _, ?_⟩
  have hnotacc : ∀ n : ℕ, ¬ AccPt (((n + 1 : ℕ) : ℝ)⁻¹) (𝓟 s) := by
    intro n hacc
    let y : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
    let U : Set ℝ := Set.Ioo (((n + 2 : ℕ) : ℝ)⁻¹) (if n = 0 then 2 else ((n : ℕ) : ℝ)⁻¹)
    have hyU : y ∈ U := by
      refine ⟨?_, ?_⟩
      · dsimp [y]; rw [inv_lt_inv₀ (by positivity) (by positivity)]; push_cast; linarith
      · dsimp [y]; split_ifs with hn0
        · subst hn0; norm_num
        · have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
          rw [inv_lt_inv₀ (by positivity) hn_pos]; push_cast; linarith
    have hU_inter : s ∩ U = {y} := by
      ext z; refine ⟨fun ⟨hzs, hzU⟩ ↦ ?_, fun hzy ↦ hzy ▸ ⟨Set.mem_insert_of_mem 0 ⟨n, rfl⟩, hyU⟩⟩
      rcases hzs with rfl | ⟨m, rfl⟩
      · have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
        linarith [hzU.1]
      · rcases lt_trichotomy m n with hmn | rfl | hmn
        · rcases eq_or_ne n 0 with rfl | hn0
          · omega
          · have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
            have hle : ((n : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
              rw [inv_le_inv₀ hn_pos (by positivity)]; exact_mod_cast (hmn : m + 1 ≤ n)
            have hz2 := hzU.2; simp only [hn0, ↓reduceIte] at hz2; linarith
        · rfl
        · have hle : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 2 : ℕ) : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact_mod_cast (by omega : n + 2 ≤ m + 1)
          linarith [hzU.1]
    rw [accPt_iff_frequently] at hacc
    obtain ⟨z, ⟨hzne, hzs⟩, hzU⟩ := (hacc.and_eventually (isOpen_Ioo.mem_nhds hyU)).exists
    have hmem : z ∈ s ∩ U := ⟨hzs, hzU⟩
    rw [hU_inter, Set.mem_singleton_iff] at hmem; exact hzne hmem
  have hgrad_zero : ∀ y ∈ s, gradientWithin f s y = 0 := fun y hy ↦ by
    rcases hy with rfl | ⟨n, rfl⟩
    · have hd : HasDerivAt f 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
      rw [gradientWithin, hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin hs0]; simp
    · rw [gradientWithin, fderivWithin_zero_of_not_accPt (hnotacc n), map_zero]
  have hhess0 : hessianOperatorWithin f s 0 = 0 := by
    rw [hessianOperatorWithin_def,
      ((hasFDerivWithinAt_const (0 : ℝ) 0 s).congr hgrad_zero
        (hgrad_zero 0 (Set.mem_insert 0 _))).fderivWithin hs0]
  have hhess_full : hessianOperator f 0 = ContinuousLinearMap.id ℝ ℝ := by
    have hd : ∀ t : ℝ, HasDerivAt f t t := fun t ↦ by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hgrad : gradient f = id := funext fun t ↦
      (hasGradientAt_iff_hasFDerivAt.2 ((hd t).hasFDerivAt.congr_fderiv (by ext; simp))).gradient
    rw [← fderiv_gradient, hgrad, fderiv_id]
  intro heq; rw [hhess0, hhess_full] at heq
  simpa using congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) heq

/-- Symmetry of `hessianOperatorWithin f s x` at a point `x ∈ closure (interior s)` for a `C²`
function on a `UniqueDiffOn` set `s`. -/
theorem isSymmetric_hessianOperatorWithin {f : E → ℝ} {s : Set E} {x : E}
    (hf : ContDiffOn ℝ 2 f s) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hx_int : x ∈ closure (interior s)) :
    (hessianOperatorWithin f s x : E →ₗ[ℝ] E).IsSymmetric := by
  intro v w; simp only [ContinuousLinearMap.coe_coe]
  rw [inner_hessianOperatorWithin_left (hs x hx), real_inner_comm,
    inner_hessianOperatorWithin_left (hs x hx)]
  exact ((hf x hx).isSymmSndFDerivWithinAt (by simp) hs hx_int hx).eq v w

/-- Symmetry of `hessianOperatorWithin f s x` on an arbitrary convex `UniqueDiffOn` domain `s`
(without requiring `x ∈ closure (interior s)` or finite dimension). -/
theorem isSymmetric_hessianOperatorWithin_of_convex {f : E → ℝ} {s : Set E} {x : E}
    (hf : ContDiffOn ℝ 2 f s) (hs_conv : Convex ℝ s) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    (hessianOperatorWithin f s x : E →ₗ[ℝ] E).IsSymmetric := by
  let T : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have hT_conv : Convex ℝ T := (convex_Icc (0 : ℝ) (1 / 2)).prod (convex_Icc (0 : ℝ) (1 / 2))
  have hT_int : (interior T).Nonempty := ⟨(1 / 4, 1 / 4), by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hT_uniq : UniqueDiffOn ℝ T :=
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2)).prod (uniqueDiffOn_Icc (by norm_num))
  have h0T : ((0 : ℝ), (0 : ℝ)) ∈ T := ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  have h0_int : ((0 : ℝ), (0 : ℝ)) ∈ closure (interior T) :=
    hT_conv.closure_interior_eq_closure_of_nonempty_interior hT_int ▸ subset_closure h0T
  let B : E →L[ℝ] E →L[ℝ] ℝ := fderivWithin ℝ (fderivWithin ℝ f s) s x
  have hB_diff_s : ∀ y₁ ∈ s, ∀ y₂ ∈ s, B (y₁ - x) (y₂ - x) = B (y₂ - x) (y₁ - x) := by
    intro y₁ hy₁ y₂ hy₂
    let v : E := y₁ - x; let w : E := y₂ - x
    let L : ℝ × ℝ →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
    let φ : ℝ × ℝ → E := fun p ↦ x + L p
    have hMaps : MapsTo φ T s := fun p hp ↦ by
      convert mem_convex_add_smul_add_smul hs_conv hx hy₁ hy₂ hp.1.1 hp.2.1
        (by linarith [hp.1.2, hp.2.2]) using 1
      simp only [φ, L, add_apply, ContinuousLinearMap.smulRight_apply]
      dsimp [v, w]; simp [add_assoc]
    have hsymm_g := ((hf.comp (contDiff_const.add L.contDiff).contDiffOn hMaps) (0, 0) h0T
      ).isSymmSndFDerivWithinAt (by simp) hT_uniq h0_int h0T
    have hφ_fd : ∀ p : ℝ × ℝ, HasFDerivAt φ L p := fun p ↦ by
      have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ x + L q) L p :=
        ((hasFDerivAt_const x p).add L.hasFDerivAt).congr_fderiv (zero_add L)
      exact hsum
    have hg1 : ∀ p ∈ T, fderivWithin ℝ (f ∘ φ) T p = (fderivWithin ℝ f s (φ p)).comp L := fun p hp ↦
      (((hf (φ p) (hMaps hp)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp p
        (hφ_fd p).hasFDerivWithinAt hMaps).fderivWithin (hT_uniq p hp)
    let compR : (E →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ) E ℝ).flip L
    have hcompL_fd : HasFDerivWithinAt (fun p ↦ (fderivWithin ℝ f s (φ p)).comp L)
        (compR.comp (B.comp L)) T (0, 0) := by
      have hf2 : HasFDerivWithinAt (fderivWithin ℝ f s) B s x :=
        (((hf x hx).fderivWithin_right hs (by norm_num) hx).differentiableWithinAt
          one_ne_zero).hasFDerivWithinAt
      have hφ0 : φ (0, 0) = x := by simp [φ, L, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
      exact compR.hasFDerivAt.comp_hasFDerivWithinAt (0, 0)
        ((hφ0 ▸ hf2).comp (0, 0) (hφ_fd (0, 0)).hasFDerivWithinAt hMaps)
    have hfd2_eq : fderivWithin ℝ (fderivWithin ℝ (f ∘ φ) T) T (0, 0) = compR.comp (B.comp L) :=
      (hcompL_fd.congr hg1 (hg1 (0, 0) h0T)).fderivWithin (hT_uniq (0, 0) h0T)
    have hL10 : L (1, 0) = v := by simp [L]
    have hL01 : L (0, 1) = w := by simp [L]
    have heq := hsymm_g.eq (1, 0) (0, 1)
    rw [hfd2_eq] at heq
    simp only [compR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, hL10, hL01] at heq
    exact heq
  let t : Set E := (fun y ↦ y - x) '' s
  have ht_dense : Dense (Submodule.span ℝ t : Set E) := by
    have hsub : tangentConeAt ℝ s x ⊆ ((Submodule.span ℝ t).topologicalClosure : Set E) := by
      intro u hu
      obtain ⟨α, l, hl, c, d, _, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hu
      exact (Submodule.span ℝ t).isClosed_topologicalClosure.mem_of_tendsto hcd
        (hds.mono fun n hn ↦ Submodule.le_topologicalClosure _
          (Submodule.smul_mem _ (c n) (Submodule.subset_span
            ⟨x + d n, hn, add_sub_cancel_left x (d n)⟩)))
    have hcl := closure_mono (Submodule.span_le.2 hsub)
    rw [(hs x hx).dense_tangentConeAt.closure_eq,
      (Submodule.span ℝ t).isClosed_topologicalClosure.closure_eq] at hcl
    exact fun z ↦ hcl (Set.mem_univ z)
  have hB_left : ∀ v : E, ∀ y₂ ∈ s, B v (y₂ - x) = B (y₂ - x) v := by
    intro v y₂ hy₂
    have heq : (ContinuousLinearMap.apply ℝ ℝ (y₂ - x)).comp B = B (y₂ - x) := by
      refine ContinuousLinearMap.ext_on ht_dense ?_
      rintro u ⟨y₁, hy₁, rfl⟩; exact hB_diff_s y₁ hy₁ y₂ hy₂
    exact congrArg (fun T : E →L[ℝ] ℝ ↦ T v) heq
  have hB_all : ∀ v w : E, B v w = B w v := by
    intro v w
    have heq : B v = (ContinuousLinearMap.apply ℝ ℝ v).comp B := by
      refine ContinuousLinearMap.ext_on ht_dense ?_
      rintro u ⟨y₂, hy₂, rfl⟩; exact hB_left v y₂ hy₂
    exact congrArg (fun T : E →L[ℝ] ℝ ↦ T w) heq
  intro v w; simp only [ContinuousLinearMap.coe_coe]
  rw [inner_hessianOperatorWithin_left (hs x hx), real_inner_comm,
    inner_hessianOperatorWithin_left (hs x hx)]
  exact hB_all v w

end HessianOperatorWithin

/-! ### 2. Domain-restricted Lipschitz Hessian predicate -/

section HasLipschitzHessianOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Domain-restricted `L`-Lipschitz Hessian predicate on `s : Set E`: `0 ≤ L`, `f` is `C²` on
`s`, and `hessianOperatorWithin f s` is `L`-Lipschitz on `s`. -/
def HasLipschitzHessianOn (L : ℝ) (f : E → ℝ) (s : Set E) : Prop :=
  0 ≤ L ∧ ContDiffOn ℝ 2 f s ∧
    ∀ x ∈ s, ∀ y ∈ s, ‖hessianOperatorWithin f s x - hessianOperatorWithin f s y‖ ≤ L * ‖x - y‖

/-- Defining condition for `TauCeti.HasLipschitzHessianOn`. -/
theorem hasLipschitzHessianOn_def (L : ℝ) (f : E → ℝ) (s : Set E) :
    HasLipschitzHessianOn L f s =
      (0 ≤ L ∧ ContDiffOn ℝ 2 f s ∧
        ∀ x ∈ s, ∀ y ∈ s,
          ‖hessianOperatorWithin f s x - hessianOperatorWithin f s y‖ ≤ L * ‖x - y‖) := rfl

/-- Characterization of `TauCeti.HasLipschitzHessianOn`. -/
@[simp, grind =]
theorem hasLipschitzHessianOn_iff {L : ℝ} {f : E → ℝ} {s : Set E} :
    HasLipschitzHessianOn L f s ↔
      0 ≤ L ∧ ContDiffOn ℝ 2 f s ∧
        ∀ x ∈ s, ∀ y ∈ s,
          ‖hessianOperatorWithin f s x - hessianOperatorWithin f s y‖ ≤ L * ‖x - y‖ := Iff.rfl

namespace HasLipschitzHessianOn

/-- Nonnegativity of the Lipschitz constant `L`. -/
theorem nonneg {L : ℝ} {f : E → ℝ} {s : Set E} (h : HasLipschitzHessianOn L f s) : 0 ≤ L := h.1

/-- `C²` regularity of `f` on `s`. -/
theorem contDiffOn {L : ℝ} {f : E → ℝ} {s : Set E} (h : HasLipschitzHessianOn L f s) :
    ContDiffOn ℝ 2 f s := h.2.1

/-- Lipschitz bound on `hessianOperatorWithin f s` for points in `s`. -/
theorem lipschitz_hessian {L : ℝ} {f : E → ℝ} {s : Set E} (h : HasLipschitzHessianOn L f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖hessianOperatorWithin f s x - hessianOperatorWithin f s y‖ ≤ L * ‖x - y‖ :=
  h.2.2 x hx y hy

/-- Monotonicity of `HasLipschitzHessianOn` in the Lipschitz constant `L ≤ L'`. -/
theorem mono {L L' : ℝ} {f : E → ℝ} {s : Set E} (h : HasLipschitzHessianOn L f s)
    (hLL' : L ≤ L') : HasLipschitzHessianOn L' f s :=
  ⟨h.nonneg.trans hLL', h.contDiffOn, fun _ hx _ hy ↦
    (h.lipschitz_hessian hx hy).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Restriction of `HasLipschitzHessianOn` to a subset `t ⊆ s` preserving unique
differentiability. -/
theorem mono_set {L : ℝ} {f : E → ℝ} {s t : Set E} (h : HasLipschitzHessianOn L f s)
    (hts : t ⊆ s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) :
    HasLipschitzHessianOn L f t := by
  refine ⟨h.nonneg, h.contDiffOn.mono hts, fun x hx y hy ↦ ?_⟩
  have hhess_eq : ∀ z ∈ t,
      hessianOperatorWithin f t z = hessianOperatorWithin f s z := fun z hz ↦ by
    have hgrad_eq : ∀ w ∈ t, gradientWithin f t w = gradientWithin f s w := fun w hw ↦ by
      rw [gradientWithin, gradientWithin, fderivWithin_subset hts (ht w hw)
        ((h.contDiffOn w (hts hw)).differentiableWithinAt (by norm_num))]
    have hfd_t := ((hasFDerivWithinAt_gradientWithin_of_contDiffOn h.contDiffOn hs (hts hz)).mono
      hts).congr hgrad_eq (hgrad_eq z hz)
    rw [hessianOperatorWithin_def, hfd_t.fderivWithin (ht z hz)]
  rw [hhess_eq x hx, hhess_eq y hy]
  exact h.lipschitz_hessian (hts hx) (hts hy)

/-- Continuity of `hessianOperatorWithin f s` on `s`. -/
theorem continuousOn_hessian {L : ℝ} {f : E → ℝ} {s : Set E}
    (h : HasLipschitzHessianOn L f s) : ContinuousOn (hessianOperatorWithin f s) s :=
  (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx y hy ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal L h.nonneg] using h.lipschitz_hessian hx hy).continuousOn

/-- Negating `f` preserves `HasLipschitzHessianOn L` on any `UniqueDiffOn` set `s`. -/
theorem neg {L : ℝ} {f : E → ℝ} {s : Set E} (h : HasLipschitzHessianOn L f s)
    (hs : UniqueDiffOn ℝ s) : HasLipschitzHessianOn L (-f) s := by
  refine ⟨h.nonneg, h.contDiffOn.neg, fun x hx y hy ↦ ?_⟩
  rw [hessianOperatorWithin_neg (hs x hx) (eventually_nhdsWithin_of_forall fun _ hz ↦ hs _ hz),
    hessianOperatorWithin_neg (hs y hy) (eventually_nhdsWithin_of_forall fun _ hz ↦ hs _ hz),
    neg_sub_neg, norm_sub_rev]
  exact h.lipschitz_hessian hx hy

end HasLipschitzHessianOn

/-- Every function with a global Lipschitz Hessian (`PaperLib.Optimization.HasLipschitzHessian`)
is `C²`. -/
theorem HasLipschitzHessian.contDiff_two {L : ℝ} {f : E → ℝ}
    (h : PaperLib.Optimization.HasLipschitzHessian L f) :
    ContDiff ℝ 2 f := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := by
    rw [contDiff_one_iff_fderiv]
    let φ : E →L[ℝ] StrongDual ℝ E :=
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have hfd : fderiv ℝ f = φ ∘ gradient f := funext fun z ↦ by simp [φ, toDual_gradient]
    have hfd2 : fderiv ℝ (fderiv ℝ f) = fun z ↦ φ.comp (hessianOperator f z) := funext fun z ↦ by
      rw [hfd]
      exact (φ.hasFDerivAt.comp z (h.differentiable_gradient z).hasFDerivAt).fderiv.trans
        (by rw [fderiv_gradient])
    refine ⟨fun z ↦ by rw [hfd]; exact φ.differentiableAt.comp z (h.differentiable_gradient z), ?_⟩
    rw [hfd2]
    exact (ContinuousLinearMap.compL ℝ E E (StrongDual ℝ E) φ).continuous.comp h.continuous_hessian
  exact (contDiff_succ_iff_fderiv (n := (1 : ℕ∞ω))).2 ⟨h.differentiable, fun hω ↦ by simp at hω, h1⟩

/-- Restriction of a global `PaperLib.Optimization.HasLipschitzHessian` predicate to any
`UniqueDiffOn` domain `s`. -/
theorem HasLipschitzHessian.hasLipschitzHessianOn {L : ℝ} {f : E → ℝ} {s : Set E}
    (h : PaperLib.Optimization.HasLipschitzHessian L f) (hs : UniqueDiffOn ℝ s) :
    HasLipschitzHessianOn L f s := by
  have hf2 : ContDiff ℝ 2 f := HasLipschitzHessian.contDiff_two h
  refine ⟨h.nonneg, hf2.contDiffOn, fun x hx y hy ↦ ?_⟩
  rw [hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt hs hx,
    hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt hs hy]
  exact h.lipschitz_hessian x y

/-- On `Set.univ`, `HasLipschitzHessianOn L f Set.univ` is equivalent to
`PaperLib.Optimization.HasLipschitzHessian L f`. -/
theorem hasLipschitzHessianOn_univ_iff {L : ℝ} {f : E → ℝ} :
    HasLipschitzHessianOn L f Set.univ ↔ PaperLib.Optimization.HasLipschitzHessian L f := by
  refine ⟨fun h ↦ ?_, fun h ↦ HasLipschitzHessian.hasLipschitzHessianOn h uniqueDiffOn_univ⟩
  have hf1 : Differentiable ℝ f := fun x ↦
    (h.contDiffOn x (Set.mem_univ x)).differentiableWithinAt (by norm_num) |>.differentiableAt
      Filter.univ_mem
  have hg1 : Differentiable ℝ (gradient f) := fun x ↦ by
    have hfd := (hasFDerivWithinAt_gradientWithin_of_contDiffOn h.contDiffOn uniqueDiffOn_univ
      (Set.mem_univ x)).hasFDerivAt Filter.univ_mem
    rw [gradientWithin_univ] at hfd; exact hfd.differentiableAt
  refine ⟨h.nonneg, hf1, hg1, fun x y ↦ ?_⟩
  simpa only [hessianOperatorWithin_univ] using
    h.lipschitz_hessian (Set.mem_univ x) (Set.mem_univ y)

end HasLipschitzHessianOn

/-! ### 3. Convex-domain second-order Taylor calculus -/

section ConvexDomainTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace HasLipschitzHessianOn

/-- **Convex-domain integral representation of gradient increments:**
`gradientWithin f s y - gradientWithin f s x` equals
`∫ t in (0 : ℝ)..1, hessianOperatorWithin f s (x + t • (y - x)) (y - x)`. -/
theorem gradientWithin_sub_eq_integral_hessianWithin {L : ℝ} {f : E → ℝ} {s : Set E}
    (hs_conv : Convex ℝ s) (hs_uniq : UniqueDiffOn ℝ s) (hLip : HasLipschitzHessianOn L f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    gradientWithin f s y - gradientWithin f s x =
      ∫ t in (0 : ℝ)..1, hessianOperatorWithin f s (x + t • (y - x)) (y - x) :=
  (integral_seg_eq_sub_of_hasFDerivWithinAt hs_conv
    (continuousOn_gradientWithin_of_contDiffOn hLip.contDiffOn hs_uniq)
    hLip.continuousOn_hessian
    (fun _ hz ↦ hasFDerivWithinAt_gradientWithin_of_contDiffOn hLip.contDiffOn hs_uniq hz)
    hx hy).symm

/-- **Convex-domain quadratic gradient Taylor error bound:**
`‖gradientWithin f s y - gradientWithin f s x - hessianOperatorWithin f s x (y - x)‖`
is at most `(L / 2) * ‖y - x‖ ^ 2`. -/
theorem norm_gradientWithin_sub_sub_hessianWithin_le {L : ℝ} {f : E → ℝ} {s : Set E}
    (hs_conv : Convex ℝ s) (hs_uniq : UniqueDiffOn ℝ s) (hLip : HasLipschitzHessianOn L f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖gradientWithin f s y - gradientWithin f s x - hessianOperatorWithin f s x (y - x)‖ ≤
      (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hmaps : MapsTo γ (Set.Icc (0 : ℝ) 1) s := fun _ ht ↦ hs_conv.add_smul_sub_mem hx hy ht
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ hessianOperatorWithin f s (γ t) (y - x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact ((hLip.continuousOn_hessian.comp (by fun_prop) hmaps).clm_apply
      continuousOn_const).integrableOn_Icc
  rw [hLip.gradientWithin_sub_eq_integral_hessianWithin hs_conv hs_uniq hx hy]
  have hdiff : (∫ t in (0 : ℝ)..1, hessianOperatorWithin f s (γ t) (y - x)) -
        hessianOperatorWithin f s x (y - x) =
      ∫ t in (0 : ℝ)..1,
        (hessianOperatorWithin f s (γ t) - hessianOperatorWithin f s x) (y - x) := by
    conv_lhs => rw [show hessianOperatorWithin f s x (y - x) =
      ∫ _t in (0 : ℝ)..1, hessianOperatorWithin f s x (y - x) by simp]
    rw [← intervalIntegral.integral_sub hint₁ intervalIntegrable_const]; simp only [sub_apply]
  rw [hdiff]
  have hle : ‖∫ t in (0 : ℝ)..1,
      (hessianOperatorWithin f s (γ t) - hessianOperatorWithin f s x) (y - x)‖ ≤
      ∫ t in (0 : ℝ)..1, L * t * ‖y - x‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ L * t * ‖y - x‖ ^ 2).intervalIntegrable 0 1)
    filter_upwards with t ht
    calc ‖(hessianOperatorWithin f s (γ t) - hessianOperatorWithin f s x) (y - x)‖
        ≤ ‖hessianOperatorWithin f s (γ t) - hessianOperatorWithin f s x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖γ t - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hLip.lipschitz_hessian (hmaps ⟨ht.1.le, ht.2⟩) hx)
            (norm_nonneg _)
      _ = L * t * ‖y - x‖ ^ 2 := by
          dsimp [γ]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]; ring
  refine hle.trans_eq ?_
  rw [show (fun t : ℝ ↦ L * t * ‖y - x‖ ^ 2) = fun t ↦ (L * ‖y - x‖ ^ 2) * t from
      funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_id]; ring

/-- **Convex-domain integral representation of the second-order Taylor remainder.** -/
theorem sub_taylor2Within_eq_integral {L : ℝ} {f : E → ℝ} {s : Set E}
    (hs_conv : Convex ℝ s) (hs_uniq : UniqueDiffOn ℝ s) (hLip : HasLipschitzHessianOn L f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y - f x - ⟪gradientWithin f s x, y - x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪hessianOperatorWithin f s x (y - x), y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        ⟪gradientWithin f s (x + t • (y - x)) - gradientWithin f s x -
          t • hessianOperatorWithin f s x (y - x), y - x⟫_ℝ := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hmaps : MapsTo γ (Set.Icc (0 : ℝ) 1) s := fun _ ht ↦ hs_conv.add_smul_sub_mem hx hy ht
  have hftc : f y - f x = ∫ t in (0 : ℝ)..1, ⟪gradientWithin f s (γ t), y - x⟫_ℝ := by
    have hcont : ContinuousOn (fun z ↦ InnerProductSpace.toDual ℝ E (gradientWithin f s z)) s :=
      (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn
        (continuousOn_gradientWithin_of_contDiffOn hLip.contDiffOn hs_uniq)
    have hfd : ∀ z ∈ s,
        HasFDerivWithinAt f (InnerProductSpace.toDual ℝ E (gradientWithin f s z)) s z :=
      fun z hz ↦ by
        simpa [toDual_gradientWithin] using
          ((hLip.contDiffOn z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    simpa [γ, toDual_apply_apply] using (integral_seg_eq_sub_of_hasFDerivWithinAt hs_conv
      hLip.contDiffOn.continuousOn hcont hfd hx hy).symm
  have hint_f : IntervalIntegrable
      (fun t : ℝ ↦ ⟪gradientWithin f s (γ t), y - x⟫_ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (((continuousOn_gradientWithin_of_contDiffOn hLip.contDiffOn hs_uniq).comp
      (by fun_prop) hmaps).inner continuousOn_const).integrableOn_Icc
  have h2 : (1 / 2 : ℝ) * ⟪hessianOperatorWithin f s x (y - x), y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1, t * ⟪hessianOperatorWithin f s x (y - x), y - x⟫_ℝ := by
    rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
  have hint_t : IntervalIntegrable
      (fun t : ℝ ↦ t * ⟪hessianOperatorWithin f s x (y - x), y - x⟫_ℝ) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * _).intervalIntegrable 0 1
  rw [hftc]
  conv_lhs =>
    rw [show ⟪gradientWithin f s x, y - x⟫_ℝ =
      ∫ _t in (0 : ℝ)..1, ⟪gradientWithin f s x, y - x⟫_ℝ by simp, h2]
  rw [← intervalIntegral.integral_sub hint_f intervalIntegrable_const,
    ← intervalIntegral.integral_sub (hint_f.sub intervalIntegrable_const) hint_t]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left]

/-- **Convex-domain cubic second-order Taylor error bound:** the difference between `f y - f x` and
its second-order Taylor polynomial at `x` within `s` is at most `(L / 6) * ‖y - x‖ ^ 3`. -/
theorem abs_sub_taylor2Within_le {L : ℝ} {f : E → ℝ} {s : Set E}
    (hs_conv : Convex ℝ s) (hs_uniq : UniqueDiffOn ℝ s) (hLip : HasLipschitzHessianOn L f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x - ⟪gradientWithin f s x, y - x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪hessianOperatorWithin f s x (y - x), y - x⟫_ℝ| ≤
      (L / 6) * ‖y - x‖ ^ 3 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  rw [hLip.sub_taylor2Within_eq_integral hs_conv hs_uniq hx hy, ← Real.norm_eq_abs]
  have hle : ‖∫ t in (0 : ℝ)..1,
      ⟪gradientWithin f s (γ t) - gradientWithin f s x -
        t • hessianOperatorWithin f s x (y - x), y - x⟫_ℝ‖ ≤
      ∫ t in (0 : ℝ)..1, (L / 2) * t ^ 2 * ‖y - x‖ ^ 3 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ (L / 2) * t ^ 2 * ‖y - x‖ ^ 3).intervalIntegrable 0 1)
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    have hq := hLip.norm_gradientWithin_sub_sub_hessianWithin_le hs_conv hs_uniq hx
      (hs_conv.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2⟩)
    rw [show γ t - x = t • (y - x) from add_sub_cancel_left x _, norm_smul,
      Real.norm_of_nonneg ht.1.le, mul_pow] at hq
    rw [← map_smul]
    calc |⟪gradientWithin f s (γ t) - gradientWithin f s x -
            hessianOperatorWithin f s x (t • (y - x)), y - x⟫_ℝ|
        ≤ ‖gradientWithin f s (γ t) - gradientWithin f s x -
            hessianOperatorWithin f s x (t • (y - x))‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L / 2) * (t ^ 2 * ‖y - x‖ ^ 2)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = (L / 2) * t ^ 2 * ‖y - x‖ ^ 3 := by ring
  refine hle.trans_eq ?_
  rw [show (fun t : ℝ ↦ (L / 2) * t ^ 2 * ‖y - x‖ ^ 3) = fun t ↦ ((L / 2) * ‖y - x‖ ^ 3) * t ^ 2
      from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_pow]; ring

end HasLipschitzHessianOn

end ConvexDomainTaylor

/-! ### 4. Euclidean coordinate Hessian matrix and $C^3$ Frobenius bound -/

section EuclideanCoordinateHessian

open scoped Matrix

/-- Coordinate Hessian matrix of `f : EuclideanSpace ℝ (Fin n) → ℝ` on `s` at `x`, with
entries `⟪hessianOperatorWithin f s x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ`.
-/
def hessianMatrixWithin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ⟪hessianOperatorWithin f s x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ

/-- Definitional unfolding of `TauCeti.hessianMatrixWithin`. -/
theorem hessianMatrixWithin_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrixWithin f s x = Matrix.of fun i j ↦
      ⟪hessianOperatorWithin f s x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := rfl

/-- Entry evaluation of `TauCeti.hessianMatrixWithin`. -/
@[simp, grind =]
theorem hessianMatrixWithin_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrixWithin f s x i j =
      ⟪hessianOperatorWithin f s x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by
  rw [hessianMatrixWithin, Matrix.of_apply]

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
  have hs := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
  simp_rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply] at hs
  exact hs

/-- Exact identification between `Matrix.toEuclideanCLM (hessianMatrixWithin f s x)` and
`hessianOperatorWithin f s x` (holding unconditionally). -/
theorem toEuclideanCLM_hessianMatrixWithin_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrixWithin f s x) =
      hessianOperatorWithin f s x := by
  ext v i; rw [Matrix.ofLp_toEuclideanCLM]
  change (hessianMatrixWithin f s x *ᵥ v.ofLp) i = (hessianOperatorWithin f s x v) i
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, hessianMatrixWithin_apply,
    EuclideanSpace.inner_single_right, mul_comm]

/-- Symmetry of `hessianMatrixWithin f s x` at a closure-of-interior point. -/
theorem hessianMatrixWithin_transpose {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffOn ℝ 2 f s) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hx_int : x ∈ closure (interior s)) :
    (hessianMatrixWithin f s x)ᵀ = hessianMatrixWithin f s x := by
  ext i j; rw [Matrix.transpose_apply, hessianMatrixWithin_apply, hessianMatrixWithin_apply]
  simpa [ContinuousLinearMap.coe_coe, real_inner_comm] using
    (isSymmetric_hessianOperatorWithin hf hs hx hx_int)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Symmetry of `hessianMatrixWithin f s x` on any convex `UniqueDiffOn` domain. -/
theorem hessianMatrixWithin_transpose_of_convex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffOn ℝ 2 f s) (hs_conv : Convex ℝ s) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    (hessianMatrixWithin f s x)ᵀ = hessianMatrixWithin f s x := by
  ext i j; rw [Matrix.transpose_apply, hessianMatrixWithin_apply, hessianMatrixWithin_apply]
  simpa [ContinuousLinearMap.coe_coe, real_inner_comm] using
    (isSymmetric_hessianOperatorWithin_of_convex hf hs_conv hs hx)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- The operator norm difference of `hessianOperatorWithin` equals the `ℓ²` operator norm of the
difference of coordinate Hessian matrices `hessianMatrixWithin`. -/
theorem norm_hessianOperatorWithin_sub_eq_l2OpNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖hessianOperatorWithin f s x - hessianOperatorWithin f s y‖ =
      ‖hessianMatrixWithin f s x - hessianMatrixWithin f s y‖ := by
  rw [← toEuclideanCLM_hessianMatrixWithin_eq f s x,
    ← toEuclideanCLM_hessianMatrixWithin_eq f s y, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]

end L2OperatorNorm

/-- **$C^3$ Frobenius bound for domain-restricted Lipschitz Hessians:** on a convex
`UniqueDiffOn` subset `s ⊆ EuclideanSpace ℝ (Fin n)`, if `f` is `C^3` on `s` and the coordinate
third partial derivatives satisfy `|D³ f(z)(eᵢ, eⱼ, eₖ)| ≤ U i j k` for all `z ∈ s`, then
`HasLipschitzHessianOn (Real.sqrt (∑ i, ∑ j, ∑ k, (U i j k) ^ 2)) f s`. -/
theorem HasLipschitzHessianOn.of_contDiffOn_three_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs_conv : Convex ℝ s) (hs_uniq : UniqueDiffOn ℝ s) (hf3 : ContDiffOn ℝ 3 f s)
    (U : Fin n → Fin n → Fin n → ℝ)
    (hU : ∀ z ∈ s, ∀ i j k : Fin n,
      |iteratedFDerivWithin ℝ 3 f s z (fun r ↦ match r with
        | 0 => EuclideanSpace.single i 1
        | 1 => EuclideanSpace.single j 1
        | 2 => EuclideanSpace.single k 1)| ≤ U i j k) :
    HasLipschitzHessianOn (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2))
      f s := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨Real.sqrt_nonneg _, hf3.of_le (by norm_num), fun x hx y hy ↦ ?_⟩
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let eval_ij (i j : Fin n) : (EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ ![e j, e i]
  let B₃ (z : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (eval_ij i j).comp (fderivWithin ℝ (iteratedFDerivWithin ℝ 2 f s) s z)
  have hB₃_apply : ∀ z i j w, B₃ z i j w = iteratedFDerivWithin ℝ 3 f s z ![w, e j, e i] :=
    fun z i j w ↦ (iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (f := f) (s := s) (x := z)
      (n := 2) ![w, e j, e i]).symm
  have hdiff_ij : ∀ i j : Fin n, ∀ z ∈ s,
      HasFDerivWithinAt (fun z ↦ hessianMatrixWithin f s z i j) (B₃ z i j) s z := by
    intro i j z hz
    have hfd2 : HasFDerivWithinAt (iteratedFDerivWithin ℝ 2 f s)
        (fderivWithin ℝ (iteratedFDerivWithin ℝ 2 f s) s z) s z :=
      (((hf3 z hz).iteratedFDerivWithin_right hs_uniq (by norm_num) hz).differentiableWithinAt
        one_ne_zero).hasFDerivWithinAt
    have hcongr : ∀ w ∈ s, hessianMatrixWithin f s w i j =
        iteratedFDerivWithin ℝ 2 f s w ![e j, e i] := fun w hw ↦ by
      rw [hessianMatrixWithin_apply, inner_hessianOperatorWithin_left (hs_uniq w hw),
        iteratedFDerivWithin_two_apply' f hs_uniq hw]
    exact ((eval_ij i j).hasFDerivAt.comp_hasFDerivWithinAt z hfd2).congr hcongr (hcongr z hz)
  have hB₃_norm : ∀ i j : Fin n, ∀ z ∈ s,
      ‖B₃ z i j‖ ≤ Real.sqrt (∑ k : Fin n, (U k j i) ^ 2) := by
    intro i j z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
    have hsum_val : B₃ z i j w = ∑ k : Fin n, w k * B₃ z i j (e k) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single w, map_sum]
      simp [map_smul, smul_eq_mul, e]
    have hentry_le : ∀ k : Fin n, |B₃ z i j (e k)| ≤ U k j i := fun k ↦ by
      have hm : (![e k, e j, e i] : Fin 3 → EuclideanSpace ℝ (Fin n)) = fun r ↦ match r with
          | 0 => e k | 1 => e j | 2 => e i := by ext r; fin_cases r <;> rfl
      rw [hB₃_apply, hm]; exact hU z hz k j i
    have hsq_sum : |B₃ z i j w| ^ 2 ≤ (∑ k : Fin n, (U k j i) ^ 2) * ‖w‖ ^ 2 := by
      calc |B₃ z i j w| ^ 2 = |∑ k : Fin n, w k * B₃ z i j (e k)| ^ 2 := by rw [hsum_val]
        _ ≤ (∑ k : Fin n, |w k| * |B₃ z i j (e k)|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) 2
        _ ≤ (∑ k : Fin n, |w k| * U k j i) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hentry_le k) (abs_nonneg _)) 2
        _ ≤ (∑ k : Fin n, |w k| ^ 2) * (∑ k : Fin n, (U k j i) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ |w k|) (fun k ↦ U k j i)
        _ = (∑ k : Fin n, (U k j i) ^ 2) * ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_comm]; simp only [Real.norm_eq_abs]
    have hU_nn : 0 ≤ ∑ k : Fin n, (U k j i) ^ 2 := by positivity
    calc ‖B₃ z i j w‖ = Real.sqrt (|B₃ z i j w| ^ 2) := by
          rw [Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
      _ ≤ Real.sqrt ((∑ k : Fin n, (U k j i) ^ 2) * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsq_sum
      _ = Real.sqrt (∑ k : Fin n, (U k j i) ^ 2) * ‖w‖ := by
          rw [Real.sqrt_mul hU_nn, Real.sqrt_sq (norm_nonneg _)]
  have hmat_diff_sq : ∀ i j : Fin n,
      (hessianMatrixWithin f s x i j - hessianMatrixWithin f s y i j) ^ 2 ≤
        (∑ k : Fin n, (U k j i) ^ 2) * ‖x - y‖ ^ 2 := fun i j ↦ by
    have hmv := pow_le_pow_left₀ (norm_nonneg _)
      (hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le (hdiff_ij i j) (hB₃_norm i j) hy hx) 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hmv
    simpa [Real.norm_eq_abs, sq_abs] using hmv
  have hsum_sq : ∑ i : Fin n, ∑ j : Fin n,
      (hessianMatrixWithin f s x i j - hessianMatrixWithin f s y i j) ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2) * ‖x - y‖ ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n,
          (hessianMatrixWithin f s x i j - hessianMatrixWithin f s y i j) ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, (U k j i) ^ 2) * ‖x - y‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hmat_diff_sq i j
      _ = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U k j i) ^ 2) * ‖x - y‖ ^ 2 := by
          simp only [← Finset.sum_mul]
      _ = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2) * ‖x - y‖ ^ 2 := by
          congr 1
          calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U k j i) ^ 2
              = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, (U k j i) ^ 2 :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (U k j i) ^ 2 := Finset.sum_comm
            _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, (U k j i) ^ 2 :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hU3_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2 := by positivity
  calc ‖hessianOperatorWithin f s x - hessianOperatorWithin f s y‖
      = ‖hessianMatrixWithin f s x - hessianMatrixWithin f s y‖ :=
        norm_hessianOperatorWithin_sub_eq_l2OpNorm f s x y
    _ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
          (hessianMatrixWithin f s x i j - hessianMatrixWithin f s y i j) ^ 2) := by
        refine (Matrix.l2_opNorm_le_frobenius_norm _).trans_eq ?_
        rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
        simp [Real.norm_eq_abs]
    _ ≤ Real.sqrt ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2) * ‖x - y‖ ^ 2) :=
        Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2) * ‖x - y‖ := by
        rw [Real.sqrt_mul hU3_nn, Real.sqrt_sq (norm_nonneg _)]

end EuclideanCoordinateHessian

/-! ### 5. Non-vacuity, sharpness, and separation witnesses -/

section DomainTaylorWitnesses

private lemma hessianOperator_quartic_div_twelve (x : ℝ) :
    hessianOperator (fun y : ℝ ↦ y ^ 4 / 12) x = (x ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
  have hg : gradient (fun y : ℝ ↦ y ^ 4 / 12) = fun y : ℝ ↦ y ^ 3 / 3 := funext fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 4 / 12) (y ^ 3 / 3) y := by
      convert (hasDerivAt_pow 4 y).div_const 12 using 1; ring
    exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient
  rw [← fderiv_gradient, hg]
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
  exact (hd.hasFDerivAt.congr_fderiv (by ext; simp)).fderiv

/-- Non-vacuous positive-`L` witness on `Set.Icc (-1) 1`: `x ↦ x ^ 3 / 6` has `1`-Lipschitz
Hessian on `Set.Icc (-1) 1`. -/
theorem hasLipschitzHessianOn_cube_div_six_Icc :
    HasLipschitzHessianOn 1 (fun x : ℝ ↦ x ^ 3 / 6) (Set.Icc (-1) 1) :=
  HasLipschitzHessian.hasLipschitzHessianOn PaperLib.Optimization.hasLipschitzHessian_cube_div_six
    (uniqueDiffOn_Icc (by norm_num))

/-- Non-vacuous domain-restricted witness: `x ↦ x ^ 4 / 12` has `2`-Lipschitz Hessian on
`Set.Icc (-1) 1`. -/
theorem hasLipschitzHessianOn_quartic_Icc :
    HasLipschitzHessianOn 2 (fun x : ℝ ↦ x ^ 4 / 12) (Set.Icc (-1) 1) := by
  have hf2 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 4 / 12) := by fun_prop
  have hs : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  refine ⟨by norm_num, hf2.contDiffOn, fun x hx y hy ↦ ?_⟩
  rw [hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt hs hx,
    hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt hs hy,
    hessianOperator_quartic_div_twelve, hessianOperator_quartic_div_twelve, ← sub_smul,
    norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
    (abs_nonneg _)

/-- Sharpness witness: `2` is the sharp Lipschitz-Hessian constant for `x ↦ x ^ 4 / 12` on
`Set.Icc (-1) 1`. -/
theorem not_hasLipschitzHessianOn_quartic_Icc_of_lt {L : ℝ} (hL : L < 2) :
    ¬ HasLipschitzHessianOn L (fun x : ℝ ↦ x ^ 4 / 12) (Set.Icc (-1) 1) := by
  intro h
  have hf2 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 4 / 12) := by fun_prop
  have hs : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  let t : ℝ := max (L / 2) 0
  let y : ℝ := (t + 1) / 2
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt (by linarith) one_pos
  have hx : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hy : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hlip := h.lipschitz_hessian hx hy
  rw [hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt hs hx,
    hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt hs hy,
    hessianOperator_quartic_div_twelve, hessianOperator_quartic_div_twelve, ← sub_smul,
    norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    one_pow, abs_of_nonneg (by nlinarith [hy.1, hy.2] : 0 ≤ 1 - y ^ 2),
    abs_of_pos (by dsimp [y]; linarith : 0 < 1 - y)] at hlip
  have hlt_L : L < 1 + y := by have := le_max_left (L / 2) 0; dsimp [y] at *; linarith
  nlinarith [show 0 < 1 - y by dsimp [y]; linarith]

/-- Separation witness: `x ↦ x ^ 4 / 12` satisfies `HasLipschitzHessianOn 2` on `[-1, 1]`, yet
fails global `PaperLib.Optimization.HasLipschitzHessian L` for every `L : ℝ`. -/
theorem not_hasLipschitzHessian_quartic :
    ∀ L : ℝ, ¬ PaperLib.Optimization.HasLipschitzHessian L (fun x : ℝ ↦ x ^ 4 / 12) := by
  intro L h
  let x : ℝ := max L 0 + 1
  have hx_pos : 0 < x := by dsimp [x]; linarith [le_max_right L 0]
  have hlip := h.lipschitz_hessian x 0
  rw [hessianOperator_quartic_div_twelve, hessianOperator_quartic_div_twelve, zero_pow two_ne_zero,
    zero_smul, sub_zero, sub_zero, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_of_pos hx_pos] at hlip
  nlinarith [le_max_left L 0]

end DomainTaylorWitnesses

end TauCeti

end
