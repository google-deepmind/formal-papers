/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CauchyIsomorphism
public import PaperLib.Analysis.ParabolicCauchyRegularity.JapaneseBracketHolder

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import PaperLib.Analysis.ParabolicCauchyRegularity.WeakEnergyDissipation
import TauCeti.Analysis.Holder.Jet.Basic
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Exponentially Decaying Classical Parabolic Solver

Constructs classical $C^{2+\alpha, 1+\alpha/2}$ ($\alpha \in (0, 1)$) solutions with uniform
exponential spatial decay $w(t, x) = e^{-c \langle x - x_0 \rangle} v(x, t)$ to the linear
divergence-form parabolic equation $\partial_t w = \mathrm{div}_x (A(t, x) \nabla_x w)$ on a
closed space-time slab $[0, T_1]$ ($T_1 > 0$) for smooth compactly supported initial data
$g \in C_c^\infty(\mathbb{R}^d)$, together with derivative and Sobolev decay estimates,
maximum-principle nonnegativity, $L^2$ contraction against weak comparison solutions, uniqueness,
and finite-sum linearity.

## Main declarations

- `PaperLib.Analysis.ParabolicCauchyRegularity.japaneseBracketWeightFirstDeriv`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.japaneseBracketWeightSecondDeriv`: canonical
  $C^\alpha(\mathbb{R}^d)$ first and second partial derivative representatives of the exponential
  weight exponent $\ell(x) = -c \langle x - x_0 \rangle$ for any $\alpha \le 1$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.ckHolderSpaceTwoOfCompactSupport`: embedding of
  $C_c^\infty(\mathbb{R}^d)$ into `TauCeti.CkHolderSpace 2 α` for any $\alpha \le 1$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution`: minimal canonical
  structure for an exponentially decaying classical parabolic solution
  $w(t, x) = e^{-c \langle x - x_0 \rangle} v(x, t)$ on $[0, T_1]$ with conjugated slab profile
  $v \in C^{2+\alpha, 1+\alpha/2}$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.w`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.decayBound`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.contDiff_two`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.memWholeSpaceSobolevH1`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.memWeightedSpaceL`,
  `ClassicalExpDecaySolution.isWeakParabolicDivSolutionOn`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.nonneg_of_init_nonneg`:
  standalone decay bounds, Sobolev/weighted-$L^1$ regularity, weak-solution compatibility, and
  nonnegativity derived from `ClassicalExpDecaySolution`.
- `PaperLib.Analysis.ParabolicCauchyRegularity.exists_classicalExpDecaySolution_of_coeffs`:
  constructs a `ClassicalExpDecaySolution` for any $\alpha \in (0, 1)$ from uniformly parabolic
  `α`-Hölder slab coefficients $(a, b)$ representing $A(t, x)$ and its divergence drift.
- `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.eLpNorm_two_sub_le`:
  $L^2$ contraction between any weak solution $u \in C((0, T_1); H^1(\mathbb{R}^d))$ with $L^2$
  trace $u_0$ at $0^+$ and a `ClassicalExpDecaySolution` on $(0, T_1)$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.eq_linear_sum`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.eq_of_eq_init`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.eq_linear_comb`:
  finite-sum linearity, weight/exponent-independent uniqueness, and two-term linearity on
  $[0, T_1] \times \mathbb{R}^d$.
-/

public section

namespace PaperLib.Analysis.ParabolicCauchyRegularity

open Filter MeasureTheory Set TopologicalSpace TauCeti.PDE
open TauCeti (CkHolderSpace HolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open TauCeti.ParabolicSpaceTime (slab slabMk slabTime)
open TauCeti.ParabolicC2HolderSpace (valueL spatialFDerivL spatialSecondFDerivL timeDerivL
  euclideanParabolicOperatorL euclideanWeightedFirstOrderCoeff euclideanWeightedZerothOrderCoeff)
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### General-`α` Japanese bracket weight derivatives and $C_c^\infty$ embedding -/

section WeightHolderHelpers

variable {d : ℕ}

private lemma contDiff_neg_mul_japaneseBracket_sub (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦ -c * japaneseBracket (z - x₀)) :=
  contDiff_const.mul (contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const))

private lemma fderiv_neg_mul_japaneseBracket_sub (c : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) x =
      (-c) • fderiv ℝ japaneseBracket (x - x₀) := by
  have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
  have hc1 := ((contDiff_japaneseBracket.differentiable (by simp)
    (x - x₀)).hasFDerivAt.comp x htr).const_mul (-c)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc1.fderiv

private lemma fderiv_fderiv_neg_mul_japaneseBracket_sub (c : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀))) x =
      (-c) • fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) := by
  rw [show fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) =
      fun z ↦ (-c) • fderiv ℝ japaneseBracket (z - x₀) from
    funext (fderiv_neg_mul_japaneseBracket_sub c x₀)]
  have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
  have hc2 := (((contDiff_japaneseBracket.fderiv_right (m := 1) (by simp)).differentiable
    one_ne_zero (x - x₀)).hasFDerivAt.comp x htr).const_smul (-c)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, Pi.smul_def] using hc2.fderiv

private noncomputable def japaneseBracketWeightIteratedDeriv {α : ℝ≥0} (hα : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ japaneseBracket (z - x₀)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const)
  have hjb : g = fun z ↦ Real.sqrt (1 + ‖z - x₀‖ ^ 2) := funext fun z ↦ japaneseBracket_apply _
  have hM_ex := TauCeti.exists_forall_norm_iteratedFDeriv_sqrt_add_norm_sub_sq_le
    (E := EuclideanSpace ℝ (Fin d)) zero_lt_one 3
  let M : ℝ≥0 := ⟨max hM_ex.choose 0, le_max_right _ _⟩
  have hbound : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ (M : ℝ) := fun j hj1 hj3 z ↦
    hjb ▸ (hM_ex.choose_spec x₀ z j hj1 hj3).trans (le_max_left _ _)
  have hhol : HolderWith (M + 2 * M) α (iteratedFDeriv ℝ k g) := by
    have h := (hg_cd.of_le (by simp) : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g).contDiffOn
      |>.holderOnWith_iteratedFDeriv_of_lt (M := M) (L := M) (α := α) isOpen_univ convex_univ
      (Nat.lt_succ_self k) hα (fun z _ ↦ hbound k hk1 (by omega) z)
      (fun z _ ↦ hbound (k + 1) (by omega) (by omega) z)
    rwa [holderOnWith_univ] at h
  let H : HolderSpace α (EuclideanSpace ℝ (Fin d))
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ) :=
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ k g)
        (hg_cd.continuous_iteratedFDeriv (m := k) (by simp)) (M : ℝ) (hbound k hk1 (by omega)))
      (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hhol.memHolder)
  (-c) • HolderSpace.compLeftL
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ v) H

private lemma japaneseBracketWeightIteratedDeriv_apply {α : ℝ≥0} (hα : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    japaneseBracketWeightIteratedDeriv hα x₀ c k hk1 hk2 v x =
      (-c) * iteratedFDeriv ℝ k (fun z ↦ japaneseBracket (z - x₀)) x v := by
  simp [japaneseBracketWeightIteratedDeriv, HolderSpace.compLeftL_apply]

/-- First coordinate partial derivative $\partial_{x_i}(-c \langle x - x_0 \rangle)$ realized as
an element of `TauCeti.HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ` for any $\alpha \le 1$. -/
noncomputable def japaneseBracketWeightFirstDeriv {α : ℝ≥0} (hα : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (i : Fin d) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  japaneseBracketWeightIteratedDeriv hα x₀ c 1 le_rfl (by omega) ![EuclideanSpace.single i 1]

/-- Pointwise evaluation of `japaneseBracketWeightFirstDeriv` gives
$\partial_{x_i}(-c \langle x - x_0 \rangle)$. -/
theorem japaneseBracketWeightFirstDeriv_apply {α : ℝ≥0} (hα : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    japaneseBracketWeightFirstDeriv hα x₀ c i x =
      fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) x (EuclideanSpace.single i 1) := by
  have hg : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket (z - x₀)) :=
    contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const)
  rw [japaneseBracketWeightFirstDeriv, japaneseBracketWeightIteratedDeriv_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero,
    fderiv_const_mul (hg.differentiable (by simp) x)]
  simp [smul_eq_mul]

/-- Second coordinate partial derivative $\partial_{x_i} \partial_{x_j}(-c \langle x - x_0 \rangle)$
realized as an element of `TauCeti.HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ` for any
$\alpha \le 1$. -/
noncomputable def japaneseBracketWeightSecondDeriv {α : ℝ≥0} (hα : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (i j : Fin d) :
    HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  japaneseBracketWeightIteratedDeriv hα x₀ c 2 (by omega) le_rfl
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- Pointwise evaluation of `japaneseBracketWeightSecondDeriv` gives
$\partial_{x_i}\partial_{x_j}(-c \langle x - x_0 \rangle)$. -/
theorem japaneseBracketWeightSecondDeriv_apply {α : ℝ≥0} (hα : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    japaneseBracketWeightSecondDeriv hα x₀ c i j x =
      fderiv ℝ (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hg : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket (z - x₀)) :=
    contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const)
  have hfd : fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) =
      (-c) • fderiv ℝ (fun y ↦ japaneseBracket (y - x₀)) :=
    funext fun z ↦ fderiv_const_mul (hg.differentiable (by simp) z) (-c)
  rw [japaneseBracketWeightSecondDeriv, japaneseBracketWeightIteratedDeriv_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hfd, fderiv_const_smul ((hg.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
  simp [smul_eq_mul]

/-- Embed a smooth compactly supported function $g \in C_c^\infty(\mathbb{R}^d)$ into
`TauCeti.CkHolderSpace 2 α` for any $\alpha \le 1$. -/
noncomputable def ckHolderSpaceTwoOfCompactSupport {α : ℝ≥0} (hα : α ≤ 1)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ :=
  CkHolderSpace.ofContDiff g (hg.of_le (by simp))
    (fun i _ ↦ (hgc.iteratedFDeriv i).exists_bound_of_continuous
      (hg.continuous_iteratedFDeriv (m := i) (by simp)))
    (by
      obtain ⟨M, hM⟩ := (hgc.iteratedFDeriv 2).exists_bound_of_continuous
        (hg.continuous_iteratedFDeriv (m := 2) (by simp))
      obtain ⟨L, hL⟩ := (hgc.iteratedFDeriv 3).exists_bound_of_continuous
        (hg.continuous_iteratedFDeriv (m := 3) (by simp))
      have hhol :=
        (hg.of_le (by simp) : ContDiff ℝ (3 : ℕ) g).contDiffOn.holderOnWith_iteratedFDeriv_of_lt
          (M := ⟨max M 0, le_max_right _ _⟩) (L := ⟨max L 0, le_max_right _ _⟩) (α := α)
          isOpen_univ convex_univ (by norm_num : 2 < 3) hα
          (fun x _ ↦ (hM x).trans (le_max_left _ _)) (fun x _ ↦ (hL x).trans (le_max_left _ _))
      rw [holderOnWith_univ] at hhol
      exact hhol.memHolder)

/-- Pointwise evaluation of the `CkHolderSpace 2 α` embedding of a smooth compactly
supported function `g` recovers `g`. -/
@[simp]
theorem ckHolderSpaceTwoOfCompactSupport_apply {α : ℝ≥0} (hα : α ≤ 1)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ckHolderSpaceTwoOfCompactSupport hα g hg hgc x = g x := by
  simp [ckHolderSpaceTwoOfCompactSupport]

end WeightHolderHelpers

/-! ### Exponentially decaying classical parabolic solutions -/

section ClassicalExpDecay

variable {d : ℕ}

/-- Canonical exponentially decaying classical parabolic solution
$w(t, x) = e^{-c \langle x - x_0 \rangle} v(x, t)$ on $[0, T_1] \times \mathbb{R}^d$ solving
$\partial_t w = \mathrm{div}_x (A(t, x) \nabla_x w)$ with initial data $g$, conjugated
$C^{2+\alpha, 1+\alpha/2}$ slab profile $v$, spatial center $x_0$, and decay rate $c > 0$. -/
structure ClassicalExpDecaySolution
    {α : ℝ≥0} (hα : α ≤ 1)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) where
  /-- Conjugated parabolic Schauder solution in `ParabolicC2HolderSpace`. -/
  v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hT₁
  /-- Positivity of the exponential spatial decay rate `c`. -/
  hc : 0 < c
  /-- Positive semidefiniteness of the principal diffusion matrix `a` on the slab. -/
  ha_nonneg : ∀ q (ξ : EuclideanSpace ℝ (Fin d)),
    0 ≤ (Matrix.of fun i j ↦ a i j q).toQuadraticForm' ξ.ofLp
  /-- Pointwise initial condition $e^{-c \langle x - x_0 \rangle} v(x, 0) = g(x)$. -/
  hw_zero : ∀ x, Real.exp (-c * japaneseBracket (x - x₀)) *
    v (slabMk x ⟨0, Set.left_mem_Icc.mpr hT₁.le⟩) = g x
  /-- Conjugated parabolic PDE satisfied pointwise on the slab by `v`. -/
  hv_pde : ∀ p, euclideanParabolicOperatorL hα a
    (euclideanWeightedFirstOrderCoeff a b (japaneseBracketWeightFirstDeriv hα x₀ c))
    (euclideanWeightedZerothOrderCoeff a b 0 (japaneseBracketWeightFirstDeriv hα x₀ c)
      (japaneseBracketWeightSecondDeriv hα x₀ c)) v p = 0
  /-- The unconjugated function $w(t, x) = e^{-c \langle x - x_0 \rangle} v(x, t)$ is a
  classical divergence-form parabolic solution on $(0, T_1) \times \mathbb{R}^d$. -/
  hw_classical : IsClassicalParabolicDivSolutionOn T₁ A (fun t x ↦
    Real.exp (-c * japaneseBracket (x - x₀)) * v (slabMk x (Set.projIcc 0 T₁ hT₁.le t)))

namespace ClassicalExpDecaySolution

section Operations

variable {α : ℝ≥0} {hα : α ≤ 1}
  {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : EuclideanSpace ℝ (Fin d) → ℝ} {T₁ : ℝ} {hT₁ : 0 < T₁}
  {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
  {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}

/-- Unconjugated classical parabolic solution $w(t, x) = e^{-c \langle x - x_0 \rangle} v(x, t)$
associated with a `ClassicalExpDecaySolution`. -/
@[expose] noncomputable def w (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-c * japaneseBracket (x - x₀)) * S.v (slabMk x (Set.projIcc 0 T₁ hT₁.le t))

/-- Conjugation formula relating `S.w` to the exponentially weighted slab profile `S.v`. -/
theorem w_def (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    S.w t x = Real.exp (-c * japaneseBracket (x - x₀)) *
      S.v (slabMk x (Set.projIcc 0 T₁ hT₁.le t)) := rfl

/-- Pointwise initial condition `S.w 0 x = g x`. -/
theorem w_zero (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    (x : EuclideanSpace ℝ (Fin d)) : S.w 0 x = g x := by
  simpa only [w, Set.projIcc_left] using S.hw_zero x

/-- Uniform decay-envelope constant controlling `S.w`, its spatial derivatives up to order `2`,
and its time derivative on `[0, T₁]`. -/
@[expose] noncomputable def decayBound (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) : ℝ :=
  ‖valueL S.v‖ + (‖spatialFDerivL S.v‖ + c * ‖valueL S.v‖) +
    (‖spatialSecondFDerivL S.v‖ + 2 * c * ‖spatialFDerivL S.v‖ + (2 * c + c ^ 2) * ‖valueL S.v‖) +
    ‖timeDerivL S.v‖

/-- Nonnegativity of `S.decayBound`. -/
theorem decayBound_nonneg (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    0 ≤ S.decayBound := by
  have hc := S.hc.le; dsimp only [decayBound]; positivity

end Operations

end ClassicalExpDecaySolution

private lemma contDiff_two_exp_mul_slice {α : ℝ≥0} {T₁ c : ℝ} {hT₁ : 0 < T₁}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hT₁)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    ContDiff ℝ 2 (fun x ↦ Real.exp (-c * japaneseBracket (x - x₀)) *
      v (slabMk x (Set.projIcc 0 T₁ hT₁.le t))) := by
  have hslice : (fun x ↦ Real.exp (-c * japaneseBracket (x - x₀)) *
      v (slabMk x (Set.projIcc 0 T₁ hT₁.le t))) =
      fun x ↦ Real.exp (-c * japaneseBracket (x - x₀)) * v (slabMk x ⟨t, ht⟩) := by
    ext x; simp [Set.projIcc_of_mem hT₁.le ht]
  rw [hslice]
  exact ((Real.contDiff_exp.comp (contDiff_neg_mul_japaneseBracket_sub c x₀)).of_le (by simp)).mul
    (v.contDiff_spatialSlice ⟨t, ht⟩)

private lemma continuous_exp_mul_slab {α : ℝ≥0} {T₁ c : ℝ} {hT₁ : 0 < T₁}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hT₁) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-c * japaneseBracket (p.2 - x₀)) *
        v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1))) :=
  (Real.continuous_exp.comp ((contDiff_neg_mul_japaneseBracket_sub c x₀).continuous.comp
    continuous_snd)).mul ((valueL v).continuous.comp (ParabolicSpaceTime.continuous_slabMk.comp
      (continuous_snd.prodMk ((continuous_projIcc (h := hT₁.le)).comp continuous_fst))))

private lemma fderiv_exp_mul_slice {α : ℝ≥0} {T₁ c : ℝ} {hT₁ : 0 < T₁}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hT₁)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ Real.exp (-c * japaneseBracket (y - x₀)) *
        v (slabMk y (Set.projIcc 0 T₁ hT₁.le t))) x =
      Real.exp (-c * japaneseBracket (x - x₀)) •
        (spatialFDerivL v (slabMk x ⟨t, ht⟩) +
          (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) x).smulRight
            (v (slabMk x ⟨t, ht⟩))) := by
  have hslice : (fun y ↦ Real.exp (-c * japaneseBracket (y - x₀)) *
      v (slabMk y (Set.projIcc 0 T₁ hT₁.le t))) =
      fun y ↦ Real.exp (-c * japaneseBracket (y - x₀)) * v (slabMk y ⟨t, ht⟩) := by
    ext y; simp [Set.projIcc_of_mem hT₁.le ht]
  rw [hslice]
  simpa only [smul_eq_mul] using (ParabolicC2HolderSpace.hasFDerivAt_exp_smul
    ((contDiff_neg_mul_japaneseBracket_sub c x₀).differentiable (by simp) x) v ⟨t, ht⟩).fderiv

private lemma norm_fderiv_neg_mul_japaneseBracket_sub_le {c : ℝ} (hc : 0 < c)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) x‖ ≤ c := by
  rw [fderiv_neg_mul_japaneseBracket_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (norm_fderiv_japaneseBracket_le (x - x₀)) hc.le).trans_eq
    (mul_one c)

private lemma norm_fderiv_fderiv_neg_mul_japaneseBracket_sub_le {c : ℝ} (hc : 0 < c)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀))) x‖ ≤ 2 * c := by
  rw [fderiv_fderiv_neg_mul_japaneseBracket_sub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_japaneseBracket_le (x - x₀)) hc.le).trans_eq
    (mul_comm c 2)

private lemma norm_fderiv_gradient_eq_norm_fderiv_fderiv {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 2 w) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient w) x‖ = ‖fderiv ℝ (fderiv ℝ w) x‖ := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  have hfd : fderiv ℝ (gradient w) x = e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ w) x) :=
    (e.toContinuousLinearMap.hasFDerivAt.comp x
      (((hw.fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero x).hasFDerivAt)).fderiv
  rw [hfd]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
    change ‖e ((fderiv ℝ (fderiv ℝ w) x) h)‖ ≤ ‖fderiv ℝ (fderiv ℝ w) x‖ * ‖h‖
    rw [e.norm_map]; exact ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ w) x) h
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
    have hle := ContinuousLinearMap.le_opNorm
      (e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ w) x)) h
    change ‖e ((fderiv ℝ (fderiv ℝ w) x) h)‖ ≤ _ at hle; rwa [e.norm_map] at hle

private lemma hess_exp_mul_algebra_bound {c C₀ C₁ C₂₀ nh nk d2 l1h l1k d1h d1k l2 V : ℝ}
    (hc : 0 ≤ c) (hnh : 0 ≤ nh) (hnk : 0 ≤ nk)
    (hd2 : |d2| ≤ C₂₀ * nh * nk) (hl1h : |l1h| ≤ c * nh) (hl1k : |l1k| ≤ c * nk)
    (hd1h : |d1h| ≤ C₁ * nh) (hd1k : |d1k| ≤ C₁ * nk)
    (hl2 : |l2| ≤ 2 * c * nh * nk) (hV : |V| ≤ C₀) :
    |d2 + l1h * d1k + l1k * d1h + (l2 + l1h * l1k) * V| ≤
      (C₂₀ + 2 * c * C₁ + (2 * c + c ^ 2) * C₀) * nh * nk := by
  have h2 : |l1h * d1k| ≤ c * C₁ * nh * nk := by
    rw [abs_mul]; exact (mul_le_mul hl1h hd1k (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |l1k * d1h| ≤ c * C₁ * nh * nk := by
    rw [abs_mul]; exact (mul_le_mul hl1k hd1h (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h4 : |(l2 + l1h * l1k) * V| ≤ (2 * c + c ^ 2) * C₀ * nh * nk := by
    rw [abs_mul]
    have hmul : |l1h * l1k| ≤ c ^ 2 * nh * nk := by
      rw [abs_mul]; exact (mul_le_mul hl1h hl1k (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum : |l2 + l1h * l1k| ≤ (2 * c + c ^ 2) * nh * nk :=
      (abs_add_le _ _).trans ((add_le_add hl2 hmul).trans_eq (by ring))
    exact (mul_le_mul hsum hV (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [abs_add_le (d2 + l1h * d1k + l1k * d1h) ((l2 + l1h * l1k) * V),
    abs_add_le (d2 + l1h * d1k) (l1k * d1h), abs_add_le d2 (l1h * d1k)]

private lemma classicalExpDecay_hess_bound {α : ℝ≥0} {T₁ c : ℝ} (hT₁ : 0 < T₁) (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hT₁)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (fun z ↦ Real.exp (-c * japaneseBracket (z - x₀)) *
        v (slabMk z ⟨t, ht⟩))) x‖ ≤
      (‖spatialSecondFDerivL v‖ + 2 * c * ‖spatialFDerivL v‖ +
        (2 * c + c ^ 2) * ‖valueL v‖) * Real.exp (-c * japaneseBracket (x - x₀)) := by
  have hℓ_cd := contDiff_neg_mul_japaneseBracket_sub c x₀
  have hw_cd : ContDiff ℝ 2 (fun z ↦ Real.exp (-c * japaneseBracket (z - x₀)) *
      v (slabMk z ⟨t, ht⟩)) :=
    ((Real.contDiff_exp.comp hℓ_cd).of_le (by simp)).mul (v.contDiff_spatialSlice ⟨t, ht⟩)
  rw [norm_fderiv_gradient_eq_norm_fderiv_fderiv hw_cd x]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  have hff := ParabolicC2HolderSpace.fderiv_fderiv_exp_smul_apply
    (hℓ_cd.of_le (by simp)) v ⟨t, ht⟩ x h k
  simp only [smul_eq_mul] at hff
  rw [Real.norm_eq_abs, hff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hd1 := norm_fderiv_neg_mul_japaneseBracket_sub_le hc x₀ x
  have hd2 := norm_fderiv_fderiv_neg_mul_japaneseBracket_sub_le hc x₀ x
  have hp_v : |v (slabMk x ⟨t, ht⟩)| ≤ ‖valueL v‖ := by
    simpa only [Real.norm_eq_abs] using (valueL v).norm_coe_le_norm _
  have hp_1 := (spatialFDerivL v).norm_coe_le_norm (slabMk x ⟨t, ht⟩)
  have hp_2 := (spatialSecondFDerivL v).norm_apply_le (slabMk x ⟨t, ht⟩)
  have op1 : ∀ {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {C : ℝ}, ‖L‖ ≤ C →
      ∀ u, |L u| ≤ C * ‖u‖ := fun {L} _ hL u ↦ by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm L u).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg u))
  have op2 : ∀ {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {C : ℝ},
      ‖B‖ ≤ C → |B h k| ≤ C * ‖h‖ * ‖k‖ := fun {B} _ hB ↦ by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm (B h) k).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm B h).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg h)))
      (norm_nonneg k))
  have hcore := hess_exp_mul_algebra_bound hc.le (norm_nonneg h) (norm_nonneg k)
    (op2 hp_2) (op1 hd1 h) (op1 hd1 k) (op1 hp_1 h) (op1 hp_1 k) (op2 hd2) hp_v
  exact (mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le).trans_eq (by ring)

private lemma classicalExpDecay_grad_joint_cont {α : ℝ≥0} {T₁ c : ℝ} (hT₁ : 0 < T₁)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hT₁) :
    let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -c * japaneseBracket (z - x₀)
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (ℓ p.2) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (spatialFDerivL v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1)) +
          (fderiv ℝ ℓ p.2).smulRight (v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1)))))) := by
  intro ℓ
  have hℓ_cd := contDiff_neg_mul_japaneseBracket_sub c x₀
  have hslab : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1)) :=
    ParabolicSpaceTime.continuous_slabMk.comp
      (continuous_snd.prodMk ((continuous_projIcc (h := hT₁.le)).comp continuous_fst))
  have h1 := (spatialFDerivL v).continuous.comp hslab
  have h2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (fderiv ℝ ℓ p.2).smulRight (v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1)))) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (fderiv ℝ ℓ p.2).smulRight (v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1)))) =
        fun p ↦ v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1)) • fderiv ℝ ℓ p.2 := by
      ext p h; simp [smul_eq_mul, mul_comm]
    rw [heq]
    exact ((valueL v).continuous.comp hslab).smul
      ((hℓ_cd.continuous_fderiv (by simp)).comp continuous_snd)
  exact (Real.continuous_exp.comp (hℓ_cd.continuous.comp continuous_snd)).smul
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp (h1.add h2))

private lemma classicalExpDecay_grad_L2_cont {T₁ c M : ℝ} (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {G_joint : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw_contDiff : ∀ t ∈ Set.Icc 0 T₁, ContDiff ℝ 2 (w t))
    (hw_grad_bound : ∀ t ∈ Set.Icc 0 T₁, ∀ x,
      ‖gradient (w t) x‖ ≤ M * Real.exp (-c * japaneseBracket (x - x₀)))
    (hG_cont : Continuous G_joint)
    (hG_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Icc 0 T₁ →
      gradient (w p.1) p.2 = G_joint p) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T₁) :
    Tendsto (fun t ↦ eLpNorm (gradient (w t) - gradient (w t₀)) 2 volume) (𝓝 t₀) (𝓝 0) := by
  let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -c * japaneseBracket (z - x₀)
  have ht₀_cc : t₀ ∈ Set.Icc 0 T₁ := ⟨ht₀.1.le, ht₀.2.le⟩
  refine tendsto_eLpNorm_two_zero_of_dominated
    (bound := fun x ↦ (2 * M) ^ 2 * Real.exp (-(2 * c) * japaneseBracket (x - x₀)))
    (Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦
      ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          ((hw_contDiff t ht).continuous_fderiv (by simp))).sub
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          ((hw_contDiff t₀ ht₀_cc).continuous_fderiv (by simp)))).aestronglyMeasurable))
    (by
      simpa [Real.rpow_zero] using
        (integrable_japaneseBracket_rpow_mul_exp_neg (d := d) 0 (2 * c)
          (by positivity) x₀).const_mul ((2 * M) ^ 2))
    (Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦
      Eventually.of_forall fun x ↦ by
        rw [Pi.sub_apply]
        have hnb : ‖gradient (w t) x - gradient (w t₀) x‖ ≤ (2 * M) * Real.exp (ℓ x) := by
          calc ‖gradient (w t) x - gradient (w t₀) x‖
              ≤ ‖gradient (w t) x‖ + ‖gradient (w t₀) x‖ := norm_sub_le _ _
            _ ≤ M * Real.exp (ℓ x) + M * Real.exp (ℓ x) :=
              add_le_add (hw_grad_bound t ht x) (hw_grad_bound t₀ ht₀_cc x)
            _ = (2 * M) * Real.exp (ℓ x) := by ring
        calc ‖gradient (w t) x - gradient (w t₀) x‖ ^ 2 ≤ ((2 * M) * Real.exp (ℓ x)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnb 2
          _ = (2 * M) ^ 2 * Real.exp (-(2 * c) * japaneseBracket (x - x₀)) := by
              rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; simp only [ℓ]; ring)
    (Eventually.of_forall fun x ↦ by
      have hct : Continuous (fun s ↦ G_joint (s, x)) :=
        hG_cont.comp (continuous_id.prodMk continuous_const)
      have htend : Tendsto (fun t ↦ gradient (w t) x) (𝓝 t₀) (𝓝 (gradient (w t₀) x)) := by
        rw [hG_eq (t₀, x) ht₀_cc]
        exact (hct.continuousAt (x := t₀)).tendsto.congr'
          (Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ (hG_eq (t, x) ht).symm)
      have hsub := htend.sub (tendsto_const_nhds (x := gradient (w t₀) x))
      simpa only [Pi.sub_apply, sub_self] using hsub)

private lemma tendsto_L2_Icc_of_exp_bound {T₁ c M : ℝ} (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_contDiff : ∀ t ∈ Set.Icc 0 T₁, ContDiff ℝ 2 (w t))
    (hw_val : ∀ t ∈ Set.Icc 0 T₁, ∀ x, |w t x| ≤ M * Real.exp (-c * japaneseBracket (x - x₀)))
    (hw_joint : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T₁) :
    Tendsto (fun t ↦ eLpNorm (w t - w t₀) 2 volume) (𝓝[Set.Icc 0 T₁] t₀) (𝓝 0) := by
  refine tendsto_eLpNorm_two_zero_of_dominated
    (bound := fun x ↦ (2 * M) ^ 2 * Real.exp (-(2 * c) * japaneseBracket (x - x₀)))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      ((hw_contDiff t ht).continuous.sub (hw_contDiff t₀ ht₀).continuous).aestronglyMeasurable)
    (by simpa [Real.rpow_zero] using (integrable_japaneseBracket_rpow_mul_exp_neg
      (d := d) 0 (2 * c) (by positivity) x₀).const_mul ((2 * M) ^ 2))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ Eventually.of_forall fun x ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have habs : |w t x - w t₀ x| ≤ 2 * M * Real.exp (-c * japaneseBracket (x - x₀)) :=
        ((abs_sub _ _).trans (add_le_add (hw_val t ht x) (hw_val t₀ ht₀ x))).trans_eq (by ring)
      calc |w t x - w t₀ x| ^ 2 ≤ (2 * M * Real.exp (-c * japaneseBracket (x - x₀))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (2 * M) ^ 2 * Real.exp (-(2 * c) * japaneseBracket (x - x₀)) := by
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
    (Eventually.of_forall fun x ↦ by
      have hct : Continuous (fun s ↦ w s x) :=
        hw_joint.comp (continuous_id.prodMk continuous_const)
      simpa only [Pi.sub_apply, sub_self] using (hct.continuousAt (x := t₀) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Icc 0 T₁))).sub (tendsto_const_nhds (x := w t₀ x)))

private lemma tendsto_weightedL1_Icc_of_exp_bound {T₁ c M γ : ℝ} (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_contDiff : ∀ t ∈ Set.Icc 0 T₁, ContDiff ℝ 2 (w t))
    (hw_val : ∀ t ∈ Set.Icc 0 T₁, ∀ x, |w t x| ≤ M * Real.exp (-c * japaneseBracket (x - x₀)))
    (hw_joint : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T₁) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ japaneseBracket x ^ γ * (w t - w t₀) x) 1 volume)
      (𝓝[Set.Icc 0 T₁] t₀) (𝓝 0) := by
  refine tendsto_eLpNorm_one_zero_of_dominated
    (bound := fun x ↦ (2 * M) * (japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket (x - x₀))))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      ((continuous_japaneseBracket_rpow γ).mul
        ((hw_contDiff t ht).continuous.sub (hw_contDiff t₀ ht₀).continuous)).aestronglyMeasurable)
    ((integrable_japaneseBracket_rpow_mul_exp_neg γ c hc x₀).const_mul (2 * M))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ Eventually.of_forall fun x ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)]
      have habs : |w t x - w t₀ x| ≤ 2 * M * Real.exp (-c * japaneseBracket (x - x₀)) :=
        ((abs_sub _ _).trans (add_le_add (hw_val t ht x) (hw_val t₀ ht₀ x))).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left habs
        (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)).trans_eq (by ring))
    (Eventually.of_forall fun x ↦ by
      have hct : Continuous (fun s ↦ w s x) :=
        hw_joint.comp (continuous_id.prodMk continuous_const)
      simpa only [Pi.sub_apply, sub_self, mul_zero] using
        (tendsto_const_nhds (x := japaneseBracket x ^ γ)).mul
          ((hct.continuousAt (x := t₀) |>.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Icc 0 T₁))).sub (tendsto_const_nhds (x := w t₀ x))))

namespace ClassicalExpDecaySolution

section StandaloneProperties

variable {α : ℝ≥0} {hα : α ≤ 1}
  {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : EuclideanSpace ℝ (Fin d) → ℝ} {T₁ : ℝ} {hT₁ : 0 < T₁}
  {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
  {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}

private lemma grad_eq_joint (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (hp : p.1 ∈ Set.Icc 0 T₁) :
    gradient (S.w p.1) p.2 =
      Real.exp (-c * japaneseBracket (p.2 - x₀)) •
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (spatialFDerivL S.v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1)) +
            (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) p.2).smulRight
              (S.v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1))))) := by
  rw [gradient, show S.w p.1 = fun y ↦ Real.exp (-c * japaneseBracket (y - x₀)) *
      S.v (slabMk y (Set.projIcc 0 T₁ hT₁.le p.1)) from rfl,
    fderiv_exp_mul_slice x₀ S.v hp p.2, map_smul, Set.projIcc_of_mem hT₁.le hp]

/-- Spatial $C^2$ regularity of `S.w t` for every `t ∈ [0, T₁]`. -/
theorem contDiff_two (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Icc 0 T₁, ContDiff ℝ 2 (S.w t) := fun _ ht ↦
  contDiff_two_exp_mul_slice x₀ S.v ht

/-- Joint space-time continuity of `S.w` on `ℝ × ℝᵈ`. -/
theorem continuous (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ S.w p.1 p.2) :=
  continuous_exp_mul_slab x₀ S.v

/-- Time derivative of `s ↦ S.w s x` within `[0, T₁]` given by the weighted `timeDerivL S.v`. -/
theorem hasDerivWithinAt_time (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ x, ∀ t (ht : t ∈ Set.Icc 0 T₁),
      HasDerivWithinAt (fun s ↦ S.w s x)
        (Real.exp (-c * japaneseBracket (x - x₀)) * timeDerivL S.v (slabMk x ⟨t, ht⟩))
        (Set.Icc 0 T₁) t := fun x t ht ↦ by
  simpa only [w, ParabolicC2HolderSpace.timeExtension_def, smul_eq_mul] using
    ParabolicC2HolderSpace.hasDerivWithinAt_exp_smul
      (ℓ := fun z ↦ -c * japaneseBracket (z - x₀)) S.v x ⟨t, ht⟩

/-- Pointwise exponential decay bound on `|S.w t x|` for `t ∈ [0, T₁]`. -/
theorem abs_w_le (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x, |S.w t x| ≤ S.decayBound * Real.exp (-c * japaneseBracket (x - x₀)) :=
  fun t ht x ↦ by
  simp only [w, Set.projIcc_of_mem hT₁.le ht]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h0 : |S.v (slabMk x ⟨t, ht⟩)| ≤ ‖valueL S.v‖ := by
    simpa only [Real.norm_eq_abs] using (valueL S.v).norm_coe_le_norm _
  have hc := S.hc.le; dsimp only [decayBound]
  nlinarith [norm_nonneg (valueL S.v), norm_nonneg (spatialFDerivL S.v),
    norm_nonneg (spatialSecondFDerivL S.v), norm_nonneg (timeDerivL S.v)]

/-- Pointwise exponential decay bound on `‖gradient (S.w t) x‖` for `t ∈ [0, T₁]`. -/
theorem norm_gradient_le (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x,
      ‖gradient (S.w t) x‖ ≤ S.decayBound * Real.exp (-c * japaneseBracket (x - x₀)) :=
  fun t ht x ↦ by
  rw [gradient, LinearIsometryEquiv.norm_map,
    show S.w t = fun y ↦ Real.exp (-c * japaneseBracket (y - x₀)) *
      S.v (slabMk y (Set.projIcc 0 T₁ hT₁.le t)) from rfl,
    fderiv_exp_mul_slice x₀ S.v ht x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hsm : ‖(fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) x).smulRight
      (S.v (slabMk x ⟨t, ht⟩))‖ ≤ c * ‖valueL S.v‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (norm_fderiv_neg_mul_japaneseBracket_sub_le S.hc x₀ x)
      ((valueL S.v).norm_coe_le_norm _) (norm_nonneg _) S.hc.le
  have hsum : ‖spatialFDerivL S.v (slabMk x ⟨t, ht⟩) +
      (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) x).smulRight
        (S.v (slabMk x ⟨t, ht⟩))‖ ≤ ‖spatialFDerivL S.v‖ + c * ‖valueL S.v‖ :=
    (norm_add_le _ _).trans (add_le_add ((spatialFDerivL S.v).norm_coe_le_norm _) hsm)
  have hc := S.hc.le; dsimp only [decayBound]
  nlinarith [norm_nonneg (valueL S.v), norm_nonneg (spatialFDerivL S.v),
    norm_nonneg (spatialSecondFDerivL S.v), norm_nonneg (timeDerivL S.v)]

/-- Pointwise exponential decay bound on the spatial Hessian norm of `S.w t` on `[0, T₁]`. -/
theorem norm_hessian_le (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x,
      ‖fderiv ℝ (gradient (S.w t)) x‖ ≤ S.decayBound * Real.exp (-c * japaneseBracket (x - x₀)) :=
  fun t ht x ↦ by
  rw [show S.w t = fun z ↦ Real.exp (-c * japaneseBracket (z - x₀)) * S.v (slabMk z ⟨t, ht⟩) from
    funext fun z ↦ by simp [w, Set.projIcc_of_mem hT₁.le ht]]
  refine (classicalExpDecay_hess_bound hT₁ S.hc x₀ S.v ht x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hc := S.hc.le; dsimp only [decayBound]
  nlinarith [norm_nonneg (valueL S.v), norm_nonneg (spatialFDerivL S.v),
    norm_nonneg (timeDerivL S.v)]

/-- Pointwise exponential decay bound on `derivWithin (fun s ↦ S.w s x) (Set.Icc 0 T₁) t`. -/
theorem abs_derivWithin_le (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x,
      |derivWithin (fun s ↦ S.w s x) (Set.Icc 0 T₁) t| ≤
        S.decayBound * Real.exp (-c * japaneseBracket (x - x₀)) := fun t ht x ↦ by
  rw [(S.hasDerivWithinAt_time x t ht).derivWithin (uniqueDiffOn_Icc hT₁ t ht),
    abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h0 : |timeDerivL S.v (slabMk x ⟨t, ht⟩)| ≤ ‖timeDerivL S.v‖ := by
    simpa only [Real.norm_eq_abs] using (timeDerivL S.v).norm_apply_le _
  have hc := S.hc.le; dsimp only [decayBound]
  nlinarith [norm_nonneg (valueL S.v), norm_nonneg (spatialFDerivL S.v),
    norm_nonneg (spatialSecondFDerivL S.v)]

/-- Pointwise exponential decay bound on the interior time derivative `deriv` on `(0, T₁)`. -/
theorem abs_deriv_le (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Ioo 0 T₁, ∀ x,
      |deriv (fun s ↦ S.w s x) t| ≤ S.decayBound * Real.exp (-c * japaneseBracket (x - x₀)) :=
  fun t ht x ↦ by
  have ht_cc : t ∈ Set.Icc 0 T₁ := ⟨ht.1.le, ht.2.le⟩
  have hda := (S.hasDerivWithinAt_time x t ht_cc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [hda.deriv, ← (S.hasDerivWithinAt_time x t ht_cc).derivWithin (uniqueDiffOn_Icc hT₁ t ht_cc)]
  exact S.abs_derivWithin_le t ht_cc x

/-- Whole-space Sobolev $H^1(\mathbb{R}^d)$ membership of `S.w t` for every `t ∈ [0, T₁]`. -/
theorem memWholeSpaceSobolevH1 (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Icc 0 T₁, MemWholeSpaceSobolevH1 (S.w t) := fun t ht ↦ by
  have hcd1 : ContDiff ℝ 1 (S.w t) := (S.contDiff_two t ht).of_le one_le_two
  have hexp_L2 := memLp_two_exp_neg_japaneseBracket c S.hc x₀
  have hw_L2 : MemLp (S.w t) 2 volume :=
    (hexp_L2.const_mul S.decayBound).mono' hcd1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact S.abs_w_le t ht x)
  have hgrad_L2 : MemLp (gradient (S.w t)) 2 volume :=
    (hexp_L2.const_mul S.decayBound).mono'
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hcd1.continuous_fderiv one_ne_zero)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ S.norm_gradient_le t ht x)
  exact ⟨hw_L2, gradient (S.w t),
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hcd1.contDiffOn, hgrad_L2⟩

/-- Almost-everywhere agreement of the weak and classical gradients of `S.w t` on `[0, T₁]`. -/
theorem wholeSpaceWeakGradient_ae_eq (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Icc 0 T₁, wholeSpaceWeakGradient (S.w t) =ᵐ[volume] gradient (S.w t) :=
  fun t ht ↦ wholeSpaceWeakGradient_of_contDiff_ae ((S.contDiff_two t ht).of_le one_le_two)

/-- Weighted space `MemWeightedSpaceL γ` membership of `S.w t` for all `γ ≥ 0` and
`t ∈ [0, T₁]`. -/
theorem memWeightedSpaceL (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ γ : ℝ, 0 ≤ γ → ∀ t ∈ Set.Icc 0 T₁, MemWeightedSpaceL γ (S.w t) := by
  intro γ _ t ht
  refine ⟨?_, (S.memWholeSpaceSobolevH1 t ht).1⟩
  have hcont : Continuous (fun x ↦ japaneseBracket x ^ γ * S.w t x) :=
    (continuous_japaneseBracket_rpow γ).mul (S.contDiff_two t ht).continuous
  refine ((integrable_japaneseBracket_rpow_mul_exp_neg γ c S.hc x₀).const_mul
    S.decayBound).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)]
  calc japaneseBracket x ^ γ * |S.w t x|
      ≤ japaneseBracket x ^ γ * (S.decayBound * Real.exp (-c * japaneseBracket (x - x₀))) :=
        mul_le_mul_of_nonneg_left (S.abs_w_le t ht x)
          (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)
    _ = S.decayBound * (japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket (x - x₀))) := by
        ring

/-- Continuity of `t ↦ S.w t` in `H¹(ℝᵈ)` at every interior time `t₀ ∈ (0, T₁)`. -/
theorem tendsto_H1 (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm (S.w t - S.w t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (S.w t) - wholeSpaceWeakGradient (S.w t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0) := by
  intro t₀ ht₀
  have ht₀_cc : t₀ ∈ Set.Icc 0 T₁ := ⟨ht₀.1.le, ht₀.2.le⟩
  have hnhds : 𝓝[Set.Icc 0 T₁] t₀ = 𝓝 t₀ := nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht₀.1 ht₀.2)
  have hval : Tendsto (fun t ↦ eLpNorm (S.w t - S.w t₀) 2 volume) (𝓝 t₀) (𝓝 0) := by
    rw [← hnhds]
    exact tendsto_L2_Icc_of_exp_bound S.hc x₀ S.contDiff_two S.abs_w_le S.continuous ht₀_cc
  have hgrad_raw : Tendsto (fun t ↦ eLpNorm (gradient (S.w t) - gradient (S.w t₀)) 2 volume)
      (𝓝 t₀) (𝓝 0) :=
    classicalExpDecay_grad_L2_cont S.hc x₀ S.contDiff_two S.norm_gradient_le
      (classicalExpDecay_grad_joint_cont hT₁ x₀ S.v) S.grad_eq_joint ht₀
  have hgrad : Tendsto (fun t ↦ eLpNorm (wholeSpaceWeakGradient (S.w t) -
      wholeSpaceWeakGradient (S.w t₀)) 2 volume) (𝓝 t₀) (𝓝 0) := by
    refine hgrad_raw.congr' (Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ ?_)
    refine eLpNorm_congr_ae (EventuallyEq.symm ?_)
    filter_upwards [S.wholeSpaceWeakGradient_ae_eq t ht,
      S.wholeSpaceWeakGradient_ae_eq t₀ ht₀_cc] with x h1 h2
    simp only [Pi.sub_apply, h1, h2]
  simpa only [add_zero] using hval.add hgrad

/-- Right-continuous `L²(ℝᵈ)` trace `S.w t → g` as `t → 0⁺`. -/
theorem tendsto_zero_L2 (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    Tendsto (fun t ↦ eLpNorm (S.w t - g) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  have h0eq : (fun t ↦ eLpNorm (S.w t - g) 2 volume) =
      fun t ↦ eLpNorm (S.w t - S.w 0) 2 volume :=
    funext fun t ↦ by congr 2; exact (funext S.w_zero).symm
  rw [h0eq]
  exact (tendsto_L2_Icc_of_exp_bound S.hc x₀ S.contDiff_two S.abs_w_le S.continuous
    (left_mem_Icc.mpr hT₁.le)).mono_left (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
      ⟨Set.Iio T₁, isOpen_Iio, hT₁, fun t ⟨ht_lt, ht_gt⟩ ↦ ⟨le_of_lt ht_gt, le_of_lt ht_lt⟩⟩))

/-- Continuity of `t ↦ S.w t` in the weighted `L_γ` norm on `[0, T₁]` for all `γ ≥ 0`. -/
theorem tendsto_weightedSpaceL (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ γ : ℝ, 0 ≤ γ → ∀ t₀ ∈ Set.Icc 0 T₁,
      Tendsto (fun t ↦ weightedSpaceLENorm γ (S.w t - S.w t₀)) (𝓝[Set.Icc 0 T₁] t₀) (𝓝 0) :=
  fun γ _ t₀ ht₀ ↦ by
  simpa only [weightedSpaceLENorm_apply, add_zero] using
    (tendsto_weightedL1_Icc_of_exp_bound (γ := γ) S.hc x₀ S.contDiff_two S.abs_w_le S.continuous
      ht₀).add (tendsto_L2_Icc_of_exp_bound S.hc x₀ S.contDiff_two S.abs_w_le S.continuous ht₀)

/-- Weak-solution compatibility: `S.w` is a weak divergence-form parabolic solution on
`(0, T₁) × ℝᵈ` whenever `A` is jointly continuous and spatially `C¹` on `(0, T₁) × ℝᵈ`. -/
theorem isWeakParabolicDivSolutionOn (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)
      (Set.Ioo 0 T₁ ×ˢ Set.univ))
    (hA_c1 : ∀ t ∈ Set.Ioo 0 T₁, ∀ i j, ContDiff ℝ 1 (fun z ↦ A t z i j)) :
    IsWeakParabolicDivSolutionOn T₁ A S.w :=
  S.hw_classical.isWeakParabolicDivSolutionOn
    (fun t ht ↦ S.memWholeSpaceSobolevH1 t ⟨ht.1.le, ht.2.le⟩) hA_cont hA_c1

/-- Maximum-principle nonnegativity preservation: `0 ≤ g` implies `0 ≤ S.v` and `0 ≤ S.w`. -/
theorem nonneg_of_init_nonneg (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    (hg_nn : ∀ x, 0 ≤ g x) :
    (∀ p, 0 ≤ S.v p) ∧ (∀ t x, 0 ≤ S.w t x) := by
  let dℓ := japaneseBracketWeightFirstDeriv hα x₀ c
  let d2ℓ := japaneseBracketWeightSecondDeriv hα x₀ c
  let b_w := euclideanWeightedFirstOrderCoeff a b dℓ
  let c_w := euclideanWeightedZerothOrderCoeff a b 0 dℓ d2ℓ
  have hv_nn : ∀ p, 0 ≤ S.v p := fun p ↦ by
    have hmax :=
      ParabolicC2HolderSpace.le_exp_mul_mul_add_mul_of_euclideanParabolicOperatorL_le
        (hα := hα) (a := a) (b := b_w) (c := c_w) S.ha_nonneg
        (γ := ‖c_w‖) (fun q ↦ (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using c_w.norm_apply_le q))
        (norm_nonneg c_w) (M := 0) (K := 0) le_rfl le_rfl (-S.v)
        (fun q ↦ by rw [map_neg, HolderSpace.neg_apply, S.hv_pde q, neg_zero])
        (fun x ↦ by
          rw [ParabolicC2HolderSpace.neg_apply, neg_nonpos]
          have h0 := S.hw_zero x
          have hpos : 0 < Real.exp (-c * japaneseBracket (x - x₀)) := Real.exp_pos _
          nlinarith [hg_nn x])
        p
    rw [ParabolicC2HolderSpace.neg_apply, mul_zero, add_zero, mul_zero, neg_nonpos] at hmax
    exact hmax
  exact ⟨hv_nn, fun t x ↦ mul_nonneg (Real.exp_pos _).le (hv_nn _)⟩

end StandaloneProperties

end ClassicalExpDecaySolution

/-- Construct a `ClassicalExpDecaySolution` on `[0, T₁]` for any Hölder exponent `α ∈ (0, 1)`
from uniformly parabolic `α`-Hölder slab coefficients `(a, b)` representing a time-dependent
divergence-form diffusion matrix `A(t, x)` and its divergence drift
`b_j(x, t) = ∑_i ∂ᵢ A_{ij}(t, x)`. -/
theorem exists_classicalExpDecaySolution_of_coeffs
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T₁ lam Lam : ℝ} (hT₁ : 0 < T₁) (hlam : 0 < lam)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (ha_parab : ParabolicC2HolderSpace.IsUniformlyParabolic a lam Lam)
    (ha_apply : ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
      a i j p = A (slabTime p : ℝ) (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space i j)
    (hb_apply : ∀ j (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
      b j p = ∑ i : Fin d, fderiv ℝ (fun w ↦ A (slabTime p : ℝ) w i j)
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space (EuclideanSpace.single i 1))
    (hA_c1 : ∀ t ∈ Set.Ioo 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A t w i j))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (x₀ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    Nonempty (ClassicalExpDecaySolution hα1.le A g hT₁ a b x₀ c) := by
  let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -c * japaneseBracket (z - x₀)
  have hℓ_cd := contDiff_neg_mul_japaneseBracket_sub c x₀
  let dℓ := japaneseBracketWeightFirstDeriv hα1.le x₀ c
  let d2ℓ := japaneseBracketWeightSecondDeriv hα1.le x₀ c
  have hdℓ_eq : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x := fun i x ↦
    (japaneseBracketWeightFirstDeriv_apply hα1.le x₀ c i x).symm
  have hd2ℓ_eq : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2ℓ i j x := fun i j x ↦
    (japaneseBracketWeightSecondDeriv_apply hα1.le x₀ c i j x).symm
  have hgw_cd : ContDiff ℝ ∞ (fun x ↦ Real.exp (-ℓ x) * g x) :=
    (Real.contDiff_exp.comp hℓ_cd.neg).mul hg
  let g_w := ckHolderSpaceTwoOfCompactSupport hα1.le
    (fun x ↦ Real.exp (-ℓ x) * g x) hgw_cd hgc.mul_left
  obtain ⟨_, _, _, hex⟩ :=
    ParabolicC2HolderSpace.existsUnique_exp_mul_eq_of_euclideanParabolicOperatorL
      (ht := hT₁) hα0 hα1 a b 0 hlam ha_parab.lower_bound (hℓ_cd.of_le (by simp))
      dℓ d2ℓ hdℓ_eq hd2ℓ_eq
  obtain ⟨⟨v, ⟨hv_eq, hv_init⟩, _⟩, _⟩ := hex (fun _ _ ↦ 0) g 0 g_w
    (fun _ _ ↦ by simp) (fun x ↦ ckHolderSpaceTwoOfCompactSupport_apply hα1.le _ _ _ x)
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    Real.exp (ℓ x) * v (slabMk x (Set.projIcc 0 T₁ hT₁.le t))
  have hw_u : ∀ x (t : Set.Icc (0 : ℝ) T₁), w t x = Real.exp (ℓ x) * v (slabMk x t) := fun x t ↦ by
    simp [w, Set.projIcc_of_mem hT₁.le t.property]
  have hv_pde : ∀ p, euclideanParabolicOperatorL hα1.le a
      (euclideanWeightedFirstOrderCoeff a b dℓ)
      (euclideanWeightedZerothOrderCoeff a b 0 dℓ d2ℓ) v p = 0 := by
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p :=
      ⟨_, _, ParabolicSpaceTime.slabMk_space_slabTime p⟩
    have hconj := ParabolicC2HolderSpace.exp_mul_euclideanParabolicOperatorL_eq
      (a := a) (b := b) (c := 0) (dℓ := dℓ) (d2ℓ := d2ℓ) hα1.le (hℓ_cd.of_le (by simp))
      hdℓ_eq hd2ℓ_eq v (u := fun z s ↦ w s z) (fun z s ↦ hw_u z s) x t
    exact (mul_eq_zero.mp (by rw [hconj]; exact hv_eq x t)).resolve_left (Real.exp_pos _).ne'
  have hw_zero : ∀ x, Real.exp (-c * japaneseBracket (x - x₀)) *
      v (slabMk x ⟨0, left_mem_Icc.mpr hT₁.le⟩) = g x := fun x ↦ by
    simpa only [ℓ, Set.projIcc_left] using hv_init x
  have hw_hasDerivWithin : ∀ x, ∀ t (ht : t ∈ Set.Icc 0 T₁),
      HasDerivWithinAt (fun s ↦ w s x)
        (Real.exp (ℓ x) * timeDerivL v (slabMk x ⟨t, ht⟩)) (Set.Icc 0 T₁) t := fun x t ht ↦ by
    simpa only [w, ParabolicC2HolderSpace.timeExtension_def, smul_eq_mul] using
      ParabolicC2HolderSpace.hasDerivWithinAt_exp_smul (ℓ := ℓ) v x ⟨t, ht⟩
  have hw_hasDerivAt : ∀ x, ∀ t (ht : t ∈ Set.Ioo 0 T₁),
      HasDerivAt (fun s ↦ w s x) (Real.exp (ℓ x) * timeDerivL v (slabMk x ⟨t, ⟨ht.1.le, ht.2.le⟩⟩))
        t := fun x t ht ↦
    (hw_hasDerivWithin x t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hw_classical : IsClassicalParabolicDivSolutionOn T₁ A w := by
    refine ⟨fun t ht ↦ contDiff_two_exp_mul_slice x₀ v ⟨ht.1.le, ht.2.le⟩,
      fun t ht x ↦ (hw_hasDerivAt x t ht).differentiableAt,
      (continuous_exp_mul_slab x₀ v).continuousOn, ?_, ?_, ?_⟩
    · have hcont_td : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (ℓ p.2) * timeDerivL v (slabMk p.2 (Set.projIcc 0 T₁ hT₁.le p.1))) :=
        (Real.continuous_exp.comp (hℓ_cd.continuous.comp continuous_snd)).mul
          ((timeDerivL v).continuous.comp (ParabolicSpaceTime.continuous_slabMk.comp
            (continuous_snd.prodMk ((continuous_projIcc (h := hT₁.le)).comp continuous_fst))))
      exact hcont_td.continuousOn.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
        dsimp only
        rw [(hw_hasDerivAt x t ht).deriv, Set.projIcc_of_mem hT₁.le ⟨ht.1.le, ht.2.le⟩]
    · intro i
      exact ((EuclideanSpace.proj i).continuous.comp
        (classicalExpDecay_grad_joint_cont hT₁ (c := c) x₀ v)).continuousOn.congr
        fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
          change gradient (w t) x i = _
          rw [gradient, fderiv_exp_mul_slice x₀ v ⟨ht.1.le, ht.2.le⟩ x, map_smul,
            Function.comp_apply, Set.projIcc_of_mem hT₁.le ⟨ht.1.le, ht.2.le⟩]
          rfl
    · intro t ht x
      have ht_cc : t ∈ Set.Icc 0 T₁ := ⟨ht.1.le, ht.2.le⟩
      have hdiv := pointwiseDiv_toEuclideanLin_gradient_eq (M := fun z ↦ A t z)
        (w := w t) (hA_c1 t ht) (contDiff_two_exp_mul_slice x₀ v ht_cc) x
      have hpde := hv_eq x ⟨t, ht_cc⟩
      have hdt : derivWithin (fun s ↦ w s x) (Set.Icc 0 T₁) t = deriv (fun s ↦ w s x) t := by
        rw [(hw_hasDerivWithin x t ht_cc).derivWithin (uniqueDiffOn_Icc hT₁ t ht_cc),
          (hw_hasDerivAt x t ht).deriv]
      dsimp only at hpde
      rw [show (fun s ↦ Real.exp (ℓ x) * v (slabMk x (Set.projIcc 0 T₁ hT₁.le s))) =
          fun s ↦ w s x from rfl, hdt] at hpde
      rw [show (fun z ↦ Real.exp (ℓ z) * v (slabMk z (Set.projIcc 0 T₁ hT₁.le t))) = w t from rfl]
        at hpde
      have ha_t : ∀ i j, a i j (slabMk x ⟨t, ht_cc⟩) = A t x i j := fun i j ↦ by
        simpa using ha_apply i j (slabMk x ⟨t, ht_cc⟩)
      have hb_t : ∀ j, b j (slabMk x ⟨t, ht_cc⟩) =
          ∑ i : Fin d, fderiv ℝ (fun z ↦ A t z i j) x (EuclideanSpace.single i 1) := fun j ↦ by
        simpa using hb_apply j (slabMk x ⟨t, ht_cc⟩)
      simp_rw [ha_t, hb_t] at hpde
      simp only [HolderSpace.zero_apply, zero_mul, add_zero] at hpde
      rw [hdiv]; linarith
  exact ⟨⟨v, hc, fun q ξ ↦ ha_parab.nonneg_quadraticForm q ξ, hw_zero, hv_pde, hw_classical⟩⟩

private lemma memWholeSpaceSobolevH1_finset_sum {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ k ∈ s, MemWholeSpaceSobolevH1 (f k)) :
    MemWholeSpaceSobolevH1 (fun x ↦ ∑ k ∈ s, γ k * f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => convert memWholeSpaceSobolevH1_zero (d := d) using 1; ext x; simp
  | insert a s' ha ih =>
    have heq : (fun x ↦ ∑ k ∈ insert a s', γ k * f k x) =
        (γ a • f a) + fun x ↦ ∑ k ∈ s', γ k * f k x := by ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact ((hf a (Finset.mem_insert_self _ _)).smul (γ a)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma eLpNorm_two_sub_finset_sum_le {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (γ : ι → ℝ)
    (f₀ : EuclideanSpace ℝ (Fin d) → E) (f_k : ι → EuclideanSpace ℝ (Fin d) → E) :
    eLpNorm (fun x ↦ f₀ x - ∑ k ∈ s, γ k • f_k k x) 2 volume ≤
      eLpNorm f₀ 2 volume + ∑ k ∈ s, ENNReal.ofReal |γ k| * eLpNorm (f_k k) 2 volume := by
  have htri : eLpNorm (fun x ↦ f₀ x - ∑ k ∈ s, γ k • f_k k x) 2 volume ≤
      eLpNorm f₀ 2 volume + eLpNorm (fun x ↦ ∑ k ∈ s, γ k • f_k k x) 2 volume := by
    have heq : (fun x ↦ f₀ x - ∑ k ∈ s, γ k • f_k k x) =
        f₀ + -(fun x ↦ ∑ k ∈ s, γ k • f_k k x) := by ext x; simp [sub_eq_add_neg]
    rw [heq]
    simpa only [eLpNorm_neg] using eLpNorm_add_le (f := f₀)
      (g := -(fun x ↦ ∑ k ∈ s, γ k • f_k k x)) (p := 2) (μ := volume) one_le_two
  refine htri.trans (add_le_add le_rfl ?_)
  clear htri; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    have heq : (fun x ↦ ∑ k ∈ insert a s', γ k • f_k k x) =
        (γ a • f_k a) + fun x ↦ ∑ k ∈ s', γ k • f_k k x := by ext x; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    refine (eLpNorm_add_le (p := 2) (μ := volume) one_le_two).trans (add_le_add ?_ ih)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

private lemma weakParabolic_zero_of_zero_init
    {T₁ Lam L_t : ℝ} (hT₁ : 0 < T₁) (hLam : 0 ≤ Lam) (hLt : 0 ≤ L_t)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_nonneg : ∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, 0 ≤ inner ℝ ξ ((A t v).toEuclideanLin ξ))
    (hA_bdd : ∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, ‖(A t v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)
      (Set.Ioo 0 T₁ ×ˢ Set.univ))
    (hA_lip : ∀ t₁ ∈ Set.Ioo 0 T₁, ∀ t₂ ∈ Set.Ioo 0 T₁, ∀ v ξ,
      ‖(A t₁ v - A t₂ v).toEuclideanLin ξ‖ ≤ L_t * |t₁ - t₂| * ‖ξ‖)
    {z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hz_weak : IsWeakParabolicDivSolutionOn T₁ A z)
    (hz_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm (z t - z t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0))
    (hz_zero : Tendsto (fun t ↦ eLpNorm (z t) 2 volume) (𝓝[>] 0) (𝓝 0))
    (hz_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ z p.1 p.2)
      (Set.Icc 0 T₁ ×ˢ Set.univ)) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x, z t x = 0 := by
  have hA_cont' : ∀ t ∈ Set.Ioo 0 T₁, ∀ i j, Continuous (fun v ↦ A t v i j) := fun t ht i j ↦
    continuousOn_univ.mp ((hA_cont i j).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨ht, trivial⟩)
  have hzero_oo : ∀ t ∈ Set.Ioo 0 T₁, ∀ x, z t x = 0 := fun t ht ↦ by
    have hle := eLpNorm_two_le_of_isWeakParabolicDivSolutionOn hT₁ hLam hLt hA_nonneg hA_bdd
      hA_cont' hA_lip hz_weak MemLp.zero hz_cont (by simpa only [sub_zero] using hz_zero) t ht
    rw [eLpNorm_zero, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at hle
    have hcont_t : Continuous (z t) :=
      continuousOn_univ.mp (hz_joint.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x _ ↦ ⟨⟨ht.1.le, ht.2.le⟩, trivial⟩)
    exact congrFun (Measure.eq_of_ae_eq hle hcont_t continuous_const)
  intro t ht x
  have hct : ContinuousOn (fun s ↦ z s x) (Set.Icc 0 T₁) :=
    hz_joint.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, trivial⟩
  have ht_cl : t ∈ closure (Set.Ioo 0 T₁) := by rwa [closure_Ioo hT₁.ne]
  by_contra hne
  rcases Metric.continuousWithinAt_iff.mp (hct t ht) |z t x| (abs_pos.mpr hne) with ⟨δ, hδ, hδ_lt⟩
  obtain ⟨s, hs_oo, hs_dist⟩ := Metric.mem_closure_iff.mp ht_cl δ hδ
  have hlt := hδ_lt (Set.Ioo_subset_Icc_self hs_oo) (by rwa [dist_comm])
  rw [hzero_oo s hs_oo x, Real.dist_eq, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

private lemma gradient_sub_finset_sum {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f_k : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ContDiff ℝ 2 f₀) (hfk : ∀ k ∈ s, ContDiff ℝ 2 (f_k k))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun w ↦ f₀ w - ∑ k ∈ s, γ k * f_k k w) x =
      gradient f₀ x - ∑ k ∈ s, γ k • gradient (f_k k) x := by
  have hS := (hf₀.differentiable (by simp) x).hasFDerivAt
  have hK : ∀ k ∈ s, HasFDerivAt (fun v ↦ γ k * f_k k v) (γ k • fderiv ℝ (f_k k) x) x :=
    fun k hk ↦ ((hfk k hk).differentiable (by simp) x).hasFDerivAt.const_mul (γ k)
  have hfd : fderiv ℝ (fun w ↦ f₀ w - ∑ k ∈ s, γ k * f_k k w) x =
      fderiv ℝ f₀ x - ∑ k ∈ s, γ k • fderiv ℝ (f_k k) x :=
    (hS.fun_sub (HasFDerivAt.fun_sum hK)).fderiv
  simp only [gradient, hfd, map_sub, map_sum, map_smul]

private lemma isClassicalParabolicDivSolutionOn_sub_finset_sum {ι : Type*}
    {T₁ : ℝ} {M : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM_c1 : ∀ t ∈ Set.Ioo 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ M t w i j))
    (s : Finset ι) (γ : ι → ℝ)
    {w₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {w_k : ι → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₀ : IsClassicalParabolicDivSolutionOn T₁ M w₀)
    (hwk : ∀ k ∈ s, IsClassicalParabolicDivSolutionOn T₁ M (w_k k)) :
    IsClassicalParabolicDivSolutionOn T₁ M (fun t x ↦ w₀ t x - ∑ k ∈ s, γ k * w_k k t x) := by
  let z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ w₀ t x - ∑ k ∈ s, γ k * w_k k t x
  refine ⟨fun t ht ↦ (hw₀.1 t ht).sub
      (ContDiff.sum fun k hk ↦ contDiff_const.mul ((hwk k hk).1 t ht)),
    fun t ht x ↦ (hw₀.2.1 t ht x).sub
      (DifferentiableAt.fun_sum fun k hk ↦ ((hwk k hk).2.1 t ht x).const_mul (γ k)),
    hw₀.2.2.1.sub (continuousOn_finsetSum s fun k hk ↦ continuousOn_const.mul (hwk k hk).2.2.1),
    ?_, ?_, ?_⟩
  · have hsum_cont : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∑ k ∈ s, γ k * deriv (fun r ↦ w_k k r p.2) p.1)
        (Set.Ioo 0 T₁ ×ˢ Set.univ) :=
      continuousOn_finsetSum s fun k hk ↦ continuousOn_const.mul (hwk k hk).2.2.2.1
    refine (hw₀.2.2.2.1.sub hsum_cont).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_
    exact ((hw₀.2.1 t ht x).hasDerivAt.fun_sub (HasDerivAt.fun_sum fun k hk ↦
      ((hwk k hk).2.1 t ht x).hasDerivAt.const_mul (γ k))).deriv
  · intro i
    have hsum_cont : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∑ k ∈ s, γ k * gradient (w_k k p.1) p.2 i)
        (Set.Ioo 0 T₁ ×ˢ Set.univ) :=
      continuousOn_finsetSum s fun k hk ↦ continuousOn_const.mul ((hwk k hk).2.2.2.2.1 i)
    refine ((hw₀.2.2.2.2.1 i).sub hsum_cont).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_
    dsimp only; rw [gradient_sub_finset_sum s γ (hw₀.1 t ht) (fun k hk ↦ (hwk k hk).1 t ht) x]
    simp [PiLp.sub_apply, Finset.sum_apply, smul_eq_mul]
  · intro t ht x
    have hdk : ∀ k ∈ s, HasDerivAt (fun r ↦ γ k * w_k k r x)
        (γ k * deriv (fun r ↦ w_k k r x) t) t := fun k hk ↦
      ((hwk k hk).2.1 t ht x).hasDerivAt.const_mul (γ k)
    rw [((hw₀.2.1 t ht x).hasDerivAt.fun_sub (HasDerivAt.fun_sum hdk)).deriv,
      hw₀.2.2.2.2.2 t ht x, Finset.sum_congr rfl fun k hk ↦ by rw [(hwk k hk).2.2.2.2.2 t ht x]]
    have hF_z : (fun w ↦ (M t w).toEuclideanLin (gradient (z t) w)) =
        fun w ↦ (M t w).toEuclideanLin (gradient (w₀ t) w) -
          ∑ k ∈ s, γ k • (M t w).toEuclideanLin (gradient (w_k k t) w) := by
      ext w i
      rw [gradient_sub_finset_sum s γ (hw₀.1 t ht) (fun k hk ↦ (hwk k hk).1 t ht) w,
        map_sub, map_sum]; simp [map_smul]
    have hcd_F : ∀ (w_f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 w_f →
        DifferentiableAt ℝ (fun w ↦ (M t w).toEuclideanLin (gradient w_f w)) x := by
      intro w_f hwf
      have hmat : (fun w ↦ (M t w).toEuclideanLin (gradient w_f w)) = fun w ↦ ∑ i : Fin d,
          (∑ j : Fin d, M t w i j * fderiv ℝ w_f w (EuclideanSpace.single j 1)) •
            EuclideanSpace.single i 1 := by
        ext w i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.single_apply, gradient_apply_eq_fderiv_single]
      rw [hmat]
      exact DifferentiableAt.fun_sum fun i _ ↦ (DifferentiableAt.fun_sum fun j _ ↦
        ((hM_c1 t ht i j).differentiable one_ne_zero x).mul
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp x
            ((hwf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x))).smul
        (differentiableAt_const _)
    have hfdF : fderiv ℝ (fun w ↦ (M t w).toEuclideanLin (gradient (w₀ t) w) -
          ∑ k ∈ s, γ k • (M t w).toEuclideanLin (gradient (w_k k t) w)) x =
        fderiv ℝ (fun w ↦ (M t w).toEuclideanLin (gradient (w₀ t) w)) x -
          ∑ k ∈ s, γ k • fderiv ℝ (fun w ↦ (M t w).toEuclideanLin (gradient (w_k k t) w)) x :=
      ((hcd_F (w₀ t) (hw₀.1 t ht)).hasFDerivAt.fun_sub (HasFDerivAt.fun_sum fun k hk ↦
        (hcd_F (w_k k t) ((hwk k hk).1 t ht)).hasFDerivAt.const_smul (γ k))).fderiv
    have hcoe : (↑(fderiv ℝ (fun w ↦ (M t w).toEuclideanLin (gradient (w₀ t) w)) x -
          ∑ k ∈ s, γ k • fderiv ℝ (fun w ↦ (M t w).toEuclideanLin (gradient (w_k k t) w)) x) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        ↑(fderiv ℝ (fun w ↦ (M t w).toEuclideanLin (gradient (w₀ t) w)) x) -
          ∑ k ∈ s, γ k • (↑(fderiv ℝ (fun w ↦ (M t w).toEuclideanLin (gradient (w_k k t) w)) x) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by ext v; simp
    change pointwiseDiv (fun w ↦ (M t w).toEuclideanLin (gradient (w₀ t) w)) x -
        ∑ k ∈ s, γ k * pointwiseDiv (fun w ↦ (M t w).toEuclideanLin (gradient (w_k k t) w)) x =
      pointwiseDiv (fun w ↦ (M t w).toEuclideanLin (gradient (z t) w)) x
    rw [hF_z]
    simp only [pointwiseDiv_apply, hfdF, hcoe, map_sub, map_sum, map_smul, smul_eq_mul]

section ContractionAndLinearity

variable {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {T₁ Lam L_t : ℝ} {hT₁ : 0 < T₁} (hLam : 0 ≤ Lam) (hLt : 0 ≤ L_t)
  (hA_nonneg : ∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, 0 ≤ inner ℝ ξ ((A t v).toEuclideanLin ξ))
  (hA_bdd : ∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, ‖(A t v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
  (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)
    (Set.Ioo 0 T₁ ×ˢ Set.univ))
  (hA_c1 : ∀ t ∈ Set.Ioo 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A t w i j))
  (hA_lip : ∀ t₁ ∈ Set.Ioo 0 T₁, ∀ t₂ ∈ Set.Ioo 0 T₁, ∀ v ξ,
    ‖(A t₁ v - A t₂ v).toEuclideanLin ξ‖ ≤ L_t * |t₁ - t₂| * ‖ξ‖)

include hLam hLt hA_nonneg hA_bdd hA_cont hA_c1 hA_lip

/-- **$L^2$ contraction** between any weak divergence-form parabolic solution `u` in
`C((0, T₁); H¹(ℝᵈ))` with `L²` trace `u₀` at `0⁺` and any `ClassicalExpDecaySolution` `S`
for the same time-dependent diffusion matrix `A` on `(0, T₁)`. -/
theorem ClassicalExpDecaySolution.eLpNorm_two_sub_le
    {α : ℝ≥0} {hα : α ≤ 1} {u₀ g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_weak : IsWeakParabolicDivSolutionOn T₁ A u) (hu₀ : MemLp u₀ 2 volume)
    (hu_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm (u t - u t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (u t) - wholeSpaceWeakGradient (u t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0))
    (hu_zero : Tendsto (fun t ↦ eLpNorm (u t - u₀) 2 volume) (𝓝[>] 0) (𝓝 0))
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c) :
    ∀ t ∈ Set.Ioo 0 T₁, eLpNorm (u t - S.w t) 2 volume ≤ eLpNorm (u₀ - g) 2 volume := by
  have hg_L2 : MemLp g 2 volume := by
    have h0 := (S.memWholeSpaceSobolevH1 0 (left_mem_Icc.mpr hT₁.le)).1
    rwa [show S.w 0 = g from funext S.w_zero] at h0
  have hA_cont' : ∀ t ∈ Set.Ioo 0 T₁, ∀ i j, Continuous (fun v ↦ A t v i j) := fun t ht i j ↦
    continuousOn_univ.mp ((hA_cont i j).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨ht, trivial⟩)
  have hdiff_weak : IsWeakParabolicDivSolutionOn T₁ A (fun t ↦ u t - S.w t) :=
    hu_weak.sub hA_cont' hA_bdd (S.isWeakParabolicDivSolutionOn hA_cont hA_c1)
  have hsub_le : ∀ {E : Type} [NormedAddCommGroup E] (f₁ f₂ : EuclideanSpace ℝ (Fin d) → E),
      eLpNorm (f₁ - f₂) 2 volume ≤ eLpNorm f₁ 2 volume + eLpNorm f₂ 2 volume := fun f₁ f₂ ↦ by
    rw [sub_eq_add_neg]; simpa only [eLpNorm_neg] using
      eLpNorm_add_le (f := f₁) (g := -f₂) (p := 2) (μ := volume) one_le_two
  have hdiff_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm ((u t - S.w t) - (u t₀ - S.w t₀)) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (u t - S.w t) -
            wholeSpaceWeakGradient (u t₀ - S.w t₀)) 2 volume) (𝓝 t₀) (𝓝 0) := by
    intro t₀ ht₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (hu_cont t₀ ht₀).add (S.tendsto_H1 t₀ ht₀))
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    have hval_le : eLpNorm ((u t - S.w t) - (u t₀ - S.w t₀)) 2 volume ≤
        eLpNorm (u t - u t₀) 2 volume + eLpNorm (S.w t - S.w t₀) 2 volume := by
      rw [show (u t - S.w t) - (u t₀ - S.w t₀) = (u t - u t₀) - (S.w t - S.w t₀) by
        ext v; simp; ring]
      exact hsub_le (u t - u t₀) (S.w t - S.w t₀)
    have hgrad_le : eLpNorm (wholeSpaceWeakGradient (u t - S.w t) -
        wholeSpaceWeakGradient (u t₀ - S.w t₀)) 2 volume ≤
        eLpNorm (wholeSpaceWeakGradient (u t) - wholeSpaceWeakGradient (u t₀)) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (S.w t) - wholeSpaceWeakGradient (S.w t₀)) 2 volume := by
      have hcongr : wholeSpaceWeakGradient (u t - S.w t) - wholeSpaceWeakGradient (u t₀ - S.w t₀)
          =ᵐ[volume] (wholeSpaceWeakGradient (u t) - wholeSpaceWeakGradient (u t₀)) -
            (wholeSpaceWeakGradient (S.w t) - wholeSpaceWeakGradient (S.w t₀)) := by
        filter_upwards [wholeSpaceWeakGradient_sub_ae (hu_weak.1 t ht)
            (S.memWholeSpaceSobolevH1 t ⟨ht.1.le, ht.2.le⟩),
          wholeSpaceWeakGradient_sub_ae (hu_weak.1 t₀ ht₀)
            (S.memWholeSpaceSobolevH1 t₀ ⟨ht₀.1.le, ht₀.2.le⟩)] with v hv1 hv0
        simp only [Pi.sub_apply] at hv1 hv0 ⊢; rw [hv1, hv0]; abel
      rw [eLpNorm_congr_ae hcongr]
      exact hsub_le _ _
    exact (add_le_add hval_le hgrad_le).trans_eq (by ac_rfl)
  have hdiff_zero : Tendsto (fun t ↦ eLpNorm ((u t - S.w t) - (u₀ - g)) 2 volume)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hu_zero.add S.tendsto_zero_L2)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦ by
        rw [show (u t - S.w t) - (u₀ - g) = (u t - u₀) - (S.w t - g) by ext v; simp; ring]
        exact hsub_le (u t - u₀) (S.w t - g))
  exact eLpNorm_two_le_of_isWeakParabolicDivSolutionOn hT₁ hLam hLt hA_nonneg hA_bdd hA_cont'
    hA_lip hdiff_weak (hu₀.sub hg_L2) hdiff_cont hdiff_zero

/-- **Linearity and uniqueness of classical exponentially-decaying solutions**: any finite linear
combination $\sum_{k \in s} \gamma_k S_k.w$ agrees pointwise on $[0, T_1] \times \mathbb{R}^d$ with
any `ClassicalExpDecaySolution` $S$ whose initial data is $\sum_{k \in s} \gamma_k g_k$
(regardless of differing weight centers $x_k$, decay rates $c_k$, and Hölder exponents
$\alpha_k \le 1$). -/
theorem ClassicalExpDecaySolution.eq_linear_sum
    {α : ℝ≥0} {hα : α ≤ 1} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    {ι : Type*} (s : Finset ι) (γ : ι → ℝ) {α_k : ι → ℝ≥0} {hα_k : ∀ k, α_k k ≤ 1}
    (g_k : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (a_k : ∀ k, Fin d → Fin d → HolderSpace (α_k k) (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (b_k : ∀ k, Fin d → HolderSpace (α_k k) (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (x_k : ι → EuclideanSpace ℝ (Fin d)) (c_k : ι → ℝ)
    (S_k : ∀ k, ClassicalExpDecaySolution (hα_k k) A (g_k k) hT₁ (a_k k) (b_k k) (x_k k) (c_k k))
    (hinit_eq : ∀ x, g x = ∑ k ∈ s, γ k * g_k k x) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x, S.w t x = ∑ k ∈ s, γ k * (S_k k).w t x := by
  let z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ S.w t x - ∑ k ∈ s, γ k * (S_k k).w t x
  have hz_cd : ∀ t ∈ Set.Icc 0 T₁, ContDiff ℝ 2 (z t) := fun t ht ↦
    (S.contDiff_two t ht).sub
      (ContDiff.sum fun k _ ↦ contDiff_const.mul ((S_k k).contDiff_two t ht))
  have hz_joint : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ z p.1 p.2) :=
    S.continuous.sub (continuous_finsetSum s fun k _ ↦ continuous_const.mul (S_k k).continuous)
  have hz_H1 : ∀ t ∈ Set.Icc 0 T₁, MemWholeSpaceSobolevH1 (z t) := fun t ht ↦
    (S.memWholeSpaceSobolevH1 t ht).sub
      (memWholeSpaceSobolevH1_finset_sum s γ (fun k ↦ (S_k k).w t)
        fun k _ ↦ (S_k k).memWholeSpaceSobolevH1 t ht)
  have hz_weak : IsWeakParabolicDivSolutionOn T₁ A z :=
    (isClassicalParabolicDivSolutionOn_sub_finset_sum hA_c1 s γ S.hw_classical
      fun k _ ↦ (S_k k).hw_classical).isWeakParabolicDivSolutionOn
      (fun t ht ↦ hz_H1 t ⟨ht.1.le, ht.2.le⟩) hA_cont hA_c1
  have hz_cont_H1 : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm (z t - z t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0) := by
    intro t₀ ht₀
    have h2 := tendsto_finsetSum s fun k _ ↦ by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |γ k|)
        ((S_k k).tendsto_H1 t₀ ht₀) (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at h
    rw [Finset.sum_const_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (S.tendsto_H1 t₀ ht₀).add h2)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    have hval_le : eLpNorm (z t - z t₀) 2 volume ≤
        eLpNorm (S.w t - S.w t₀) 2 volume +
          ∑ k ∈ s, ENNReal.ofReal |γ k| * eLpNorm ((S_k k).w t - (S_k k).w t₀) 2 volume := by
      rw [show z t - z t₀ = fun x ↦ (S.w t - S.w t₀) x -
          ∑ k ∈ s, γ k • ((S_k k).w t - (S_k k).w t₀) x by
        ext x; simp [z, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]; ring]
      exact eLpNorm_two_sub_finset_sum_le s γ _ _
    have hgrad_le :
        eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2 volume ≤
        eLpNorm (wholeSpaceWeakGradient (S.w t) - wholeSpaceWeakGradient (S.w t₀)) 2 volume +
          ∑ k ∈ s, ENNReal.ofReal |γ k| *
            eLpNorm (wholeSpaceWeakGradient ((S_k k).w t) -
              wholeSpaceWeakGradient ((S_k k).w t₀)) 2 volume := by
      have hK_g1 : ∀ᵐ x ∂volume, ∀ k ∈ s,
          wholeSpaceWeakGradient ((S_k k).w t) x = gradient ((S_k k).w t) x :=
        (ae_ball_iff s.countable_toSet).mpr
          fun k _ ↦ (S_k k).wholeSpaceWeakGradient_ae_eq t ⟨ht.1.le, ht.2.le⟩
      have hK_g0 : ∀ᵐ x ∂volume, ∀ k ∈ s,
          wholeSpaceWeakGradient ((S_k k).w t₀) x = gradient ((S_k k).w t₀) x :=
        (ae_ball_iff s.countable_toSet).mpr
          fun k _ ↦ (S_k k).wholeSpaceWeakGradient_ae_eq t₀ ⟨ht₀.1.le, ht₀.2.le⟩
      have hcongr : wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀) =ᵐ[volume]
          fun x ↦ (wholeSpaceWeakGradient (S.w t) - wholeSpaceWeakGradient (S.w t₀)) x -
            ∑ k ∈ s, γ k • (wholeSpaceWeakGradient ((S_k k).w t) -
              wholeSpaceWeakGradient ((S_k k).w t₀)) x := by
        filter_upwards [wholeSpaceWeakGradient_of_contDiff_ae ((hz_cd t ⟨ht.1.le, ht.2.le⟩).of_le
            one_le_two),
          wholeSpaceWeakGradient_of_contDiff_ae ((hz_cd t₀ ⟨ht₀.1.le, ht₀.2.le⟩).of_le one_le_two),
          S.wholeSpaceWeakGradient_ae_eq t ⟨ht.1.le, ht.2.le⟩,
          S.wholeSpaceWeakGradient_ae_eq t₀ ⟨ht₀.1.le, ht₀.2.le⟩, hK_g1, hK_g0]
          with x hx1 hx0 hS1 hS0 hK1 hK0
        simp only [Pi.sub_apply]
        rw [hx1, hx0, hS1, hS0,
          gradient_sub_finset_sum s γ (S.contDiff_two t ⟨ht.1.le, ht.2.le⟩)
            (fun k _ ↦ (S_k k).contDiff_two t ⟨ht.1.le, ht.2.le⟩) x,
          gradient_sub_finset_sum s γ (S.contDiff_two t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
            (fun k _ ↦ (S_k k).contDiff_two t₀ ⟨ht₀.1.le, ht₀.2.le⟩) x]
        have hsum_eq : ∑ k ∈ s, γ k • (wholeSpaceWeakGradient ((S_k k).w t) x -
              wholeSpaceWeakGradient ((S_k k).w t₀) x) =
            (∑ k ∈ s, γ k • gradient ((S_k k).w t) x) -
              ∑ k ∈ s, γ k • gradient ((S_k k).w t₀) x := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [hK1 k hk, hK0 k hk, smul_sub]
        rw [hsum_eq]; abel
      rw [eLpNorm_congr_ae hcongr]
      exact eLpNorm_two_sub_finset_sum_le s γ _ _
    exact (add_le_add hval_le hgrad_le).trans_eq
      (by simp_rw [mul_add, Finset.sum_add_distrib]; ac_rfl)
  have hz_zero : Tendsto (fun t ↦ eLpNorm (z t) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    have h2 := tendsto_finsetSum s fun k _ ↦ by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |γ k|)
        ((S_k k).tendsto_zero_L2) (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at h
    rw [Finset.sum_const_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using S.tendsto_zero_L2.add h2)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦ ?_)
    rw [show z t = fun x ↦ (S.w t - g) x - ∑ k ∈ s, γ k • ((S_k k).w t - g_k k) x by
      ext x; simp only [z, Pi.sub_apply, smul_eq_mul, hinit_eq x, mul_sub,
        Finset.sum_sub_distrib]; ring]
    exact eLpNorm_two_sub_finset_sum_le s γ _ _
  have hz_eq0 := weakParabolic_zero_of_zero_init hT₁ hLam hLt hA_nonneg hA_bdd hA_cont hA_lip
    hz_weak hz_cont_H1 hz_zero hz_joint.continuousOn
  intro t ht x; exact sub_eq_zero.mp (hz_eq0 t ht x)

/-- **Uniqueness / weight independence**: any two `ClassicalExpDecaySolution`s with the same
initial data $g$ agree pointwise on $[0, T_1] \times \mathbb{R}^d$, even with different centers
$x_1, x_2$, decay rates $c_1, c_2$, and Hölder exponents $\alpha_1, \alpha_2 \le 1$. -/
theorem ClassicalExpDecaySolution.eq_of_eq_init
    {α₁ α₂ : ℝ≥0} {hα₁ : α₁ ≤ 1} {hα₂ : α₂ ≤ 1} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {a₁ : Fin d → Fin d → HolderSpace α₁ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {a₂ : Fin d → Fin d → HolderSpace α₂ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b₁ : Fin d → HolderSpace α₁ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b₂ : Fin d → HolderSpace α₂ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ}
    (S₁ : ClassicalExpDecaySolution hα₁ A g₁ hT₁ a₁ b₁ x₁ c₁)
    (S₂ : ClassicalExpDecaySolution hα₂ A g₂ hT₁ a₂ b₂ x₂ c₂) (hg : ∀ x, g₁ x = g₂ x) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x, S₁.w t x = S₂.w t x := by
  have h := S₁.eq_linear_sum hLam hLt hA_nonneg hA_bdd hA_cont hA_c1 hA_lip
    ({()} : Finset Unit) (fun _ ↦ 1) (α_k := fun _ ↦ α₂) (hα_k := fun _ ↦ hα₂)
    (fun _ ↦ g₂) (fun _ ↦ a₂) (fun _ ↦ b₂) (fun _ ↦ x₂) (fun _ ↦ c₂) (fun _ ↦ S₂)
    (fun x ↦ by simp [hg x])
  intro t ht x; simpa using h t ht x

/-- **Two-term linearity**: if $g = \gamma_1 g_1 + \gamma_2 g_2$ pointwise, then
$S.w = \gamma_1 S_1.w + \gamma_2 S_2.w$ pointwise on $[0, T_1] \times \mathbb{R}^d$. -/
theorem ClassicalExpDecaySolution.eq_linear_comb
    {α α₁ α₂ : ℝ≥0} {hα : α ≤ 1} {hα₁ : α₁ ≤ 1} {hα₂ : α₂ ≤ 1}
    {g g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {a₁ : Fin d → Fin d → HolderSpace α₁ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {a₂ : Fin d → Fin d → HolderSpace α₂ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b₁ : Fin d → HolderSpace α₁ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b₂ : Fin d → HolderSpace α₂ (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ x₁ x₂ : EuclideanSpace ℝ (Fin d)} {c c₁ c₂ : ℝ}
    (S : ClassicalExpDecaySolution hα A g hT₁ a b x₀ c)
    (S₁ : ClassicalExpDecaySolution hα₁ A g₁ hT₁ a₁ b₁ x₁ c₁)
    (S₂ : ClassicalExpDecaySolution hα₂ A g₂ hT₁ a₂ b₂ x₂ c₂)
    (γ₁ γ₂ : ℝ) (hg : ∀ x, g x = γ₁ * g₁ x + γ₂ * g₂ x) :
    ∀ t ∈ Set.Icc 0 T₁, ∀ x, S.w t x = γ₁ * S₁.w t x + γ₂ * S₂.w t x := by
  let α_k : Bool → ℝ≥0 := fun k ↦ cond k α₁ α₂
  let hα_k : ∀ k, α_k k ≤ 1 := fun k ↦ match k with | true => hα₁ | false => hα₂
  let a_k : ∀ k, Fin d → Fin d →
      HolderSpace (α_k k) (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ :=
    fun k ↦ match k with | true => a₁ | false => a₂
  let b_k : ∀ k, Fin d → HolderSpace (α_k k) (slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ :=
    fun k ↦ match k with | true => b₁ | false => b₂
  let S_k : ∀ k, ClassicalExpDecaySolution (hα_k k) A (cond k g₁ g₂) hT₁ (a_k k) (b_k k)
      (cond k x₁ x₂) (cond k c₁ c₂) := fun k ↦ match k with | true => S₁ | false => S₂
  have h := S.eq_linear_sum hLam hLt hA_nonneg hA_bdd hA_cont hA_c1 hA_lip
    (Finset.univ : Finset Bool) (fun k ↦ cond k γ₁ γ₂) (α_k := α_k) (hα_k := hα_k)
    (fun k ↦ cond k g₁ g₂) a_k b_k (fun k ↦ cond k x₁ x₂) (fun k ↦ cond k c₁ c₂) S_k
    (fun x ↦ by simp [hg x])
  intro t ht x; simpa [S_k] using h t ht x

end ContractionAndLinearity

end ClassicalExpDecay

end PaperLib.Analysis.ParabolicCauchyRegularity
