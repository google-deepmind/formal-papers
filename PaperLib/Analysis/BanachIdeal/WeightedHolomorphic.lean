/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Weighted Banach Spaces of Holomorphic Functions and Linearization

Weighted Banach spaces $\mathcal{H}_v(U, F)$ of holomorphic mappings on an open subset $U$ of a
complex normed space $E$ with values in a complex normed space $F$, together with their geometric
predual $\mathcal{G}_v(U) \subseteq \mathcal{H}_v(U)^*$ and canonical linearization
$T_f \in \mathcal{L}(\mathcal{G}_v(U), F)$ (`BieSum-93`; `BonDomLin-01`; `GupBaw-16`).

## Main declarations

* `WeightedHolomorphicFunctions.HolomorphicWeight`: strictly positive continuous weight
  $v : U \to (0, \infty)$ on an open set $U \subseteq E$.
* `WeightedHolomorphicFunctions.WeightedHolomorphic`: the space $\mathcal{H}_v(U, F)$ of
  holomorphic maps $f : U \to F$ with finite weighted supremum norm
  $\|f\|_v = \sup_{x \in U} v(x) \|f(x)\|$, complete whenever $F$ is complete.
* `WeightedHolomorphicFunctions.postcomp`, `WeightedHolomorphicFunctions.smulLeft`,
  `WeightedHolomorphicFunctions.compHolomorphic`: postcomposition with bounded linear operators,
  rank-one scalar products $h \cdot y$, and weighted holomorphic pullback.
* `WeightedHolomorphicFunctions.evalFunctional`, `WeightedHolomorphicFunctions.geometricPredual`,
  `WeightedHolomorphicFunctions.canonicalMap`: point evaluation functionals
  $\delta_x \in \mathcal{H}_v(U)^*$, the closed subspace
  $\mathcal{G}_v(U) = \overline{\mathrm{span}_{\mathbb{C}}\{\delta_x : x \in U\}}$, and the
  universal map $\Delta_v \in \mathcal{H}_v(U, \mathcal{G}_v(U))$ with $\|\Delta_v\|_v \le 1$.
* `WeightedHolomorphicFunctions.predualDualEquiv`: the isometric isomorphism
  $J_v : \mathcal{H}_v(U) \simeq_{\mathrm{li}} \mathcal{G}_v(U)^*$, together with norm attainment
  $g_x(x) = \|\delta_x\|$ (`WeightedHolomorphicFunctions.exists_norm_attaining_evalFunctional`).
* `WeightedHolomorphicFunctions.linearization`,
  `WeightedHolomorphicFunctions.linearizationEquiv`: unique continuous linear operator
  $T_f \in \mathcal{L}(\mathcal{G}_v(U), F)$ satisfying $T_f \circ \Delta_v = f$ and
  $\|T_f\| = \|f\|_v$.

## References

* K. D. Bierstedt and W. H. Summers, *Biduals of weighted Banach spaces of analytic functions*,
  J. Austral. Math. Soc. Ser. A **54** (1993), 70–79.
* J. Bonet, P. Domański, and M. Lindström, *Weakly compact composition operators on weighted
  vector-valued Banach spaces of analytic mappings*, Ann. Acad. Sci. Fenn. Math. **26** (2001),
  233–248.
* M. Gupta and D. Baweja, *Weighted spaces of holomorphic functions on Banach spaces and the
  approximation property*, Extracta Math. **31** (2016), 123–144.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, A. Keten Çopur, *On p-summability in weighted Banach
  spaces of holomorphic functions*, arXiv:2501.15863 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set TopologicalSpace Topology

namespace WeightedHolomorphicFunctions

/-! ### 1. Positive continuous weights on open subsets -/

section Weight

variable {E : Type*} [TopologicalSpace E]

/-- A strictly positive continuous weight $v : U \to (0, \infty)$ on an open set $U$. -/
structure HolomorphicWeight (U : Opens E) where
  /-- Underlying real-valued weight function on `U`. -/
  toFun : U → ℝ
  /-- Continuity of the weight function on `U`. -/
  continuous_toFun : Continuous toFun
  /-- Strict positivity of the weight at every point of `U`. -/
  pos' : ∀ x : U, 0 < toFun x

/-- Function coercion from a `HolomorphicWeight U` to `U → ℝ`. -/
instance (U : Opens E) : CoeFun (HolomorphicWeight U) (fun _ ↦ U → ℝ) where
  coe v := v.toFun

@[ext]
theorem HolomorphicWeight.ext {U : Opens E} {v₁ v₂ : HolomorphicWeight U}
    (h : ∀ x : U, v₁ x = v₂ x) : v₁ = v₂ := by
  cases v₁; cases v₂; congr; exact funext h

/-- Strict positivity `0 < v x` at every point `x : U`. -/
theorem HolomorphicWeight.pos {U : Opens E} (v : HolomorphicWeight U) (x : U) : 0 < v x :=
  v.pos' x

/-- Nonvanishing `v x ≠ 0` at every point `x : U`. -/
theorem HolomorphicWeight.ne_zero {U : Opens E} (v : HolomorphicWeight U) (x : U) : v x ≠ 0 :=
  (v.pos x).ne'

/-- Continuity of `v` as a function `U → ℝ`. -/
theorem HolomorphicWeight.continuous {U : Opens E} (v : HolomorphicWeight U) : Continuous v :=
  v.continuous_toFun

/-- The constant weight $v(x) = 1$ on $U$. -/
def HolomorphicWeight.one (U : Opens E) : HolomorphicWeight U where
  toFun _ := 1
  continuous_toFun := continuous_const
  pos' _ := zero_lt_one

@[simp]
theorem HolomorphicWeight.one_apply (U : Opens E) (x : U) : HolomorphicWeight.one U x = 1 := by
  simp [HolomorphicWeight.one]

end Weight

/-! ### 2. Weighted Banach spaces of holomorphic mappings $\mathcal{H}_v(U, F)$ -/

section WeightedSpace

variable {E G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The space $\mathcal{H}_v(U, F)$ of holomorphic maps $f : U \to F$ with finite weighted
supremum norm $\|f\|_v = \sup_{x \in U} v(x) \|f(x)\|$. -/
structure WeightedHolomorphic {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  /-- Underlying map `U → F`. -/
  toFun : U → F
  /-- The extension by zero to `E` is complex Fréchet differentiable on `U`. -/
  differentiableOn_extend' :
    DifferentiableOn ℂ (Function.extend Subtype.val toFun (fun _ ↦ 0)) U
  /-- The weighted pointwise norms `v x * ‖toFun x‖` are bounded above on `U`. -/
  bddAbove_weighted' : BddAbove (Set.range fun x : U ↦ v x * ‖toFun x‖)

/-- Function coercion from `WeightedHolomorphic v F` to `U → F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    CoeFun (WeightedHolomorphic v F) (fun _ ↦ U → F) where
  coe f := f.toFun

@[ext]
theorem WeightedHolomorphic.ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    {f₁ f₂ : WeightedHolomorphic v F} (h : ∀ x : U, f₁ x = f₂ x) : f₁ = f₂ := by
  cases f₁; cases f₂; congr; exact funext h

/-- Canonical extension by zero of `f : WeightedHolomorphic v F` to the ambient space `E`. -/
def WeightedHolomorphic.extend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : E → F :=
  Function.extend Subtype.val f (fun _ ↦ 0)

@[simp]
theorem WeightedHolomorphic.extend_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) (x : U) : f.extend x = f x :=
  Subtype.val_injective.extend_apply _ _ _

@[simp]
theorem WeightedHolomorphic.extend_apply_of_notMem {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) {z : E} (hz : z ∉ U) : f.extend z = 0 := by
  rw [WeightedHolomorphic.extend, Function.extend_apply']
  rintro ⟨w, rfl⟩
  exact hz w.property

/-- The zero extension of a weighted holomorphic map is holomorphic on `U`. -/
theorem WeightedHolomorphic.differentiableOn_extend {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : DifferentiableOn ℂ f.extend U :=
  f.differentiableOn_extend'

/-- Boundedness of the weighted pointwise norms `v x * ‖f x‖`. -/
theorem WeightedHolomorphic.bddAbove_weighted {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : BddAbove (Set.range fun x : U ↦ v x * ‖f x‖) :=
  f.bddAbove_weighted'

/-- Construct an element of $\mathcal{H}_v(U, F)$ from an ambient map holomorphic on `U` with a
uniform weighted bound `v x * ‖g x‖ ≤ C`. -/
def WeightedHolomorphic.of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (v : HolomorphicWeight U) (g : E → F)
    (hg : DifferentiableOn ℂ g U) (C : ℝ) (hC : ∀ x : U, v x * ‖g x‖ ≤ C) :
    WeightedHolomorphic v F where
  toFun x := g x
  differentiableOn_extend' :=
    DifferentiableOn.congr hg fun z hz ↦
      Subtype.val_injective.extend_apply (fun x : U ↦ g x) (fun _ ↦ 0) ⟨z, hz⟩
  bddAbove_weighted' := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

@[simp]
theorem WeightedHolomorphic.of_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (v : HolomorphicWeight U) (g : E → F)
    (hg : DifferentiableOn ℂ g U) (C : ℝ) (hC : ∀ x : U, v x * ‖g x‖ ≤ C) (x : U) :
    WeightedHolomorphic.of v g hg C hC x = g x := by
  simp [WeightedHolomorphic.of]

/-- Pointwise zero element of `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : Zero (WeightedHolomorphic v F) where
  zero :=
    { toFun := 0
      differentiableOn_extend' := by
        refine DifferentiableOn.congr (differentiableOn_const (0 : F) (s := (U : Set E)))
          fun z hz ↦ ?_
        exact Subtype.val_injective.extend_apply (0 : U → F) (fun _ ↦ 0) ⟨z, hz⟩
      bddAbove_weighted' := ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩ }

/-- Pointwise addition on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : Add (WeightedHolomorphic v F) where
  add f₁ f₂ :=
    { toFun := f₁ + f₂
      differentiableOn_extend' := by
        refine DifferentiableOn.congr (f₁.differentiableOn_extend.add f₂.differentiableOn_extend)
          fun z hz ↦ ?_
        have h1 := Subtype.val_injective.extend_apply (f₁ + f₂ : U → F) (fun _ ↦ 0) ⟨z, hz⟩
        rw [h1, Pi.add_apply, Pi.add_apply, f₁.extend_apply ⟨z, hz⟩, f₂.extend_apply ⟨z, hz⟩]
      bddAbove_weighted' := by
        obtain ⟨C₁, hC₁⟩ := f₁.bddAbove_weighted
        obtain ⟨C₂, hC₂⟩ := f₂.bddAbove_weighted
        refine ⟨C₁ + C₂, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc v x * ‖f₁ x + f₂ x‖
            ≤ v x * (‖f₁ x‖ + ‖f₂ x‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (v.pos x).le
          _ = v x * ‖f₁ x‖ + v x * ‖f₂ x‖ := mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ ⟨x, rfl⟩) (hC₂ ⟨x, rfl⟩) }

/-- Pointwise negation on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : Neg (WeightedHolomorphic v F) where
  neg f :=
    { toFun := -f
      differentiableOn_extend' := by
        refine DifferentiableOn.congr f.differentiableOn_extend.neg fun z hz ↦ ?_
        have h1 := Subtype.val_injective.extend_apply (-f : U → F) (fun _ ↦ 0) ⟨z, hz⟩
        rw [h1, Pi.neg_apply, Pi.neg_apply, f.extend_apply ⟨z, hz⟩]
      bddAbove_weighted' := by
        simpa only [Pi.neg_apply, norm_neg] using f.bddAbove_weighted }

/-- Pointwise subtraction on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : Sub (WeightedHolomorphic v F) where
  sub f₁ f₂ :=
    { toFun := f₁ - f₂
      differentiableOn_extend' := by
        refine DifferentiableOn.congr (f₁.differentiableOn_extend.sub f₂.differentiableOn_extend)
          fun z hz ↦ ?_
        have h1 := Subtype.val_injective.extend_apply (f₁ - f₂ : U → F) (fun _ ↦ 0) ⟨z, hz⟩
        rw [h1, Pi.sub_apply, Pi.sub_apply, f₁.extend_apply ⟨z, hz⟩, f₂.extend_apply ⟨z, hz⟩]
      bddAbove_weighted' := by
        obtain ⟨C₁, hC₁⟩ := f₁.bddAbove_weighted
        obtain ⟨C₂, hC₂⟩ := f₂.bddAbove_weighted
        refine ⟨C₁ + C₂, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc v x * ‖f₁ x - f₂ x‖
            ≤ v x * (‖f₁ x‖ + ‖f₂ x‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (v.pos x).le
          _ = v x * ‖f₁ x‖ + v x * ‖f₂ x‖ := mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ ⟨x, rfl⟩) (hC₂ ⟨x, rfl⟩) }

/-- Pointwise complex scalar multiplication on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : SMul ℂ (WeightedHolomorphic v F) where
  smul c f :=
    { toFun := c • f
      differentiableOn_extend' := by
        refine DifferentiableOn.congr (f.differentiableOn_extend.const_smul c) fun z hz ↦ ?_
        have h1 := Subtype.val_injective.extend_apply (c • f : U → F) (fun _ ↦ 0) ⟨z, hz⟩
        rw [h1, Pi.smul_apply, Pi.smul_apply, f.extend_apply ⟨z, hz⟩]
      bddAbove_weighted' := by
        obtain ⟨C, hC⟩ := f.bddAbove_weighted
        refine ⟨‖c‖ * C, ?_⟩
        rintro _ ⟨x, rfl⟩
        simp only [Pi.smul_apply, norm_smul]
        calc v x * (‖c‖ * ‖f x‖)
            = ‖c‖ * (v x * ‖f x‖) := by ring
          _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC ⟨x, rfl⟩) (_root_.norm_nonneg c) }

@[simp]
theorem WeightedHolomorphic.zero_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (v : HolomorphicWeight U) (x : U) :
    (0 : WeightedHolomorphic v F) x = 0 :=
  rfl

@[simp]
theorem WeightedHolomorphic.add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (f₁ f₂ : WeightedHolomorphic v F) (x : U) : (f₁ + f₂) x = f₁ x + f₂ x :=
  rfl

@[simp]
theorem WeightedHolomorphic.neg_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) (x : U) : (-f) x = -f x :=
  rfl

@[simp]
theorem WeightedHolomorphic.sub_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (f₁ f₂ : WeightedHolomorphic v F) (x : U) : (f₁ - f₂) x = f₁ x - f₂ x :=
  rfl

@[simp]
theorem WeightedHolomorphic.smul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (c : ℂ) (f : WeightedHolomorphic v F) (x : U) : (c • f) x = c • f x :=
  rfl

/-- Additive commutative group structure on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : AddCommGroup (WeightedHolomorphic v F) where
  add_assoc _ _ _ := WeightedHolomorphic.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := WeightedHolomorphic.ext fun _ ↦ zero_add _
  add_zero _ := WeightedHolomorphic.ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := WeightedHolomorphic.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := WeightedHolomorphic.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := WeightedHolomorphic.ext fun _ ↦ sub_eq_add_neg _ _

/-- Complex vector space structure on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : Module ℂ (WeightedHolomorphic v F) where
  one_smul _ := WeightedHolomorphic.ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := WeightedHolomorphic.ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := WeightedHolomorphic.ext fun _ ↦ smul_zero _
  smul_add _ _ _ := WeightedHolomorphic.ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := WeightedHolomorphic.ext fun _ ↦ add_smul _ _ _
  zero_smul _ := WeightedHolomorphic.ext fun _ ↦ zero_smul _ _

/-- The weighted supremum norm $\|f\|_v = \sup_{x \in U} v(x) \|f(x)\|$ on $\mathcal{H}_v(U, F)$. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : Norm (WeightedHolomorphic v F) where
  norm f := ⨆ x : U, v x * ‖f x‖

/-- Unfolding of the weighted supremum norm as an indexed supremum over `U`. -/
theorem WeightedHolomorphic.norm_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : ‖f‖ = ⨆ x : U, v x * ‖f x‖ :=
  rfl

/-- Pointwise weighted norm bound `v x * ‖f x‖ ≤ ‖f‖`. -/
theorem WeightedHolomorphic.weighted_norm_apply_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) (x : U) : v x * ‖f x‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_weighted x

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C`. -/
theorem WeightedHolomorphic.norm_le_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    {f : WeightedHolomorphic v F} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x : U, v x * ‖f x‖ ≤ C := by
  refine ⟨fun h x ↦ (f.weighted_norm_apply_le x).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [WeightedHolomorphic.norm_def, hC]
  · exact ciSup_le h

/-- Nonnegativity of the weighted supremum norm. -/
theorem WeightedHolomorphic.norm_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : 0 ≤ ‖f‖ := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨x⟩⟩
  · simp [WeightedHolomorphic.norm_def]
  · exact (mul_nonneg (v.pos x).le (_root_.norm_nonneg (f x))).trans (f.weighted_norm_apply_le x)

private lemma continuous_toFun_weightedHolomorphic {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : Continuous f := by
  have heq : (f : U → F) = (U : Set E).domRestrict f.extend :=
    funext fun x ↦ (f.extend_apply x).symm
  rw [heq]
  exact f.differentiableOn_extend.continuousOn.domRestrict

/-- Isometric linear embedding of $\mathcal{H}_v(U, F)$ into $C_b(U, F)$ sending
$f \mapsto (x \mapsto v(x) f(x))$. -/
def WeightedHolomorphic.toBoundedContinuousFunction {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : U →ᵇ F :=
  .ofNormedAddCommGroup (fun x : U ↦ (v x : ℂ) • f x)
    ((Complex.continuous_ofReal.comp v.continuous).smul (continuous_toFun_weightedHolomorphic f))
    ‖f‖ fun x ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (v.pos x).le]
      exact f.weighted_norm_apply_le x

@[simp]
theorem WeightedHolomorphic.toBoundedContinuousFunction_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E}
    {v : HolomorphicWeight U} (f : WeightedHolomorphic v F) (x : U) :
    f.toBoundedContinuousFunction x = (v x : ℂ) • f x := by
  simp [WeightedHolomorphic.toBoundedContinuousFunction]

/-- Norm preservation `‖f.toBoundedContinuousFunction‖ = ‖f‖`. -/
@[simp]
theorem WeightedHolomorphic.norm_toBoundedContinuousFunction {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E}
    {v : HolomorphicWeight U} (f : WeightedHolomorphic v F) :
    ‖f.toBoundedContinuousFunction‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [WeightedHolomorphic.toBoundedContinuousFunction]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ f.norm_nonneg _
  · rw [WeightedHolomorphic.norm_le_iff (_root_.norm_nonneg f.toBoundedContinuousFunction)]
    intro x
    have h1 := BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
    simpa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (v.pos x).le] using h1

/-- Normed additive commutative group structure on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    NormedAddCommGroup (WeightedHolomorphic v F) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg x := x.norm_nonneg
      norm_eq_zero_iff {x} := by
        rw [← WeightedHolomorphic.norm_toBoundedContinuousFunction, norm_eq_zero]
        refine ⟨fun h ↦ WeightedHolomorphic.ext fun z ↦ ?_, fun h ↦ ?_⟩
        · have hz := DFunLike.congr_fun h z
          rw [WeightedHolomorphic.toBoundedContinuousFunction_apply,
            FunLike.coe_zero, Pi.zero_apply, ← smul_zero (v z : ℂ)] at hz
          exact smul_right_injective F (Complex.ofReal_ne_zero.mpr (v.ne_zero z)) hz
        · rw [h]
          exact BoundedContinuousFunction.ext fun _ ↦ by simp
      norm_smul (c : ℂ) f := by
        rw [← WeightedHolomorphic.norm_toBoundedContinuousFunction (c • f),
          ← WeightedHolomorphic.norm_toBoundedContinuousFunction f]
        have h1 : (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction :=
          BoundedContinuousFunction.ext fun x ↦ by
            rw [WeightedHolomorphic.toBoundedContinuousFunction_apply,
              WeightedHolomorphic.smul_apply, FunLike.coe_smul, Pi.smul_apply,
              WeightedHolomorphic.toBoundedContinuousFunction_apply, smul_smul, smul_smul, mul_comm]
        rw [h1]
        exact norm_smul c f.toBoundedContinuousFunction
      norm_triangle x y := by
        simp only [← WeightedHolomorphic.norm_toBoundedContinuousFunction]
        have hadd : (x + y).toBoundedContinuousFunction =
            x.toBoundedContinuousFunction + y.toBoundedContinuousFunction :=
          BoundedContinuousFunction.ext fun _ ↦ by simp [smul_add]
        rw [hadd]
        exact norm_add_le _ _ }

/-- Complex normed space structure on `WeightedHolomorphic v F`. -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    NormedSpace ℂ (WeightedHolomorphic v F) where
  toModule := inferInstance
  norm_smul_le c f := by
    rw [← WeightedHolomorphic.norm_toBoundedContinuousFunction (c • f),
      ← WeightedHolomorphic.norm_toBoundedContinuousFunction f]
    have h1 : (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction :=
      BoundedContinuousFunction.ext fun x ↦ by
        rw [WeightedHolomorphic.toBoundedContinuousFunction_apply, WeightedHolomorphic.smul_apply,
          FunLike.coe_smul, Pi.smul_apply,
          WeightedHolomorphic.toBoundedContinuousFunction_apply, smul_smul, smul_smul, mul_comm]
    rw [h1]
    exact norm_smul_le c f.toBoundedContinuousFunction

/-- The isometric linear embedding $\mathcal{H}_v(U, F) \to_{\mathrm{li}} C_b(U, F)$. -/
def WeightedHolomorphic.toBoundedContinuousFunctionLI {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    WeightedHolomorphic v F →ₗᵢ[ℂ] (U →ᵇ F) where
  toFun := WeightedHolomorphic.toBoundedContinuousFunction
  map_add' _ _ := BoundedContinuousFunction.ext fun _ ↦ by simp [smul_add]
  map_smul' c f := BoundedContinuousFunction.ext fun x ↦ by
    rw [WeightedHolomorphic.toBoundedContinuousFunction_apply,
      WeightedHolomorphic.smul_apply, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
      WeightedHolomorphic.toBoundedContinuousFunction_apply, smul_smul, smul_smul, mul_comm]
  norm_map' := WeightedHolomorphic.norm_toBoundedContinuousFunction

/-- When $F$ is a complex Banach space, $\mathcal{H}_v(U, F)$ is complete (a Banach space). -/
instance {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    CompleteSpace (WeightedHolomorphic v F) := by
  have hisom := (WeightedHolomorphic.toBoundedContinuousFunctionLI v F).isometry
  rw [completeSpace_iff_isComplete_range hisom.isUniformInducing]
  refine IsClosed.isComplete (isClosed_of_closure_subset fun ψ hψ ↦ ?_)
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hψ
  choose f hf using hu_mem
  let g : U → F := fun x ↦ ((v x)⁻¹ : ℂ) • ψ x
  let gExt : E → F := Function.extend Subtype.val g (fun _ ↦ 0)
  have hdiff : DifferentiableOn ℂ gExt U := by
    intro a ha
    have hv_cont : ContinuousAt (fun z : U ↦ v z) ⟨a, ha⟩ := v.continuous.continuousAt
    have hv_pos : 0 < v ⟨a, ha⟩ := v.pos ⟨a, ha⟩
    have hev : ∀ᶠ z : U in 𝓝 ⟨a, ha⟩, v ⟨a, ha⟩ / 2 < v z :=
      hv_cont.eventually (Ioi_mem_nhds (half_lt_self hv_pos))
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem hev (U.isOpen.mem_nhds ha))
    let B : Set E := Metric.ball a r
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_sub_U : B ⊆ U := fun z hz ↦ (hr_sub hz).2
    have hB_v : ∀ z (hz : z ∈ B), v ⟨a, ha⟩ / 2 < v ⟨z, hB_sub_U hz⟩ :=
      fun z hz ↦ (hr_sub hz).1 ⟨z, hB_sub_U hz⟩ rfl
    have hB_diff : DifferentiableOn ℂ gExt B := by
      refine TendstoUniformlyOn.differentiableOn (l := atTop)
        (F := fun n ↦ (f n).extend) ?_
        (Eventually.of_forall fun n ↦ (f n).differentiableOn_extend.mono hB_sub_U) hB_open
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hc0 : 0 < v ⟨a, ha⟩ / 2 := half_pos hv_pos
      have hε' : 0 < ε * (v ⟨a, ha⟩ / 2) := mul_pos hε hc0
      have hu_ev : ∀ᶠ n in atTop, dist (u n) ψ < ε * (v ⟨a, ha⟩ / 2) :=
        eventually_atTop.2 (Metric.tendsto_atTop.mp hu_tendsto (ε * (v ⟨a, ha⟩ / 2)) hε')
      filter_upwards [hu_ev] with n hn z hz
      have hzU : z ∈ U := hB_sub_U hz
      let x : U := ⟨z, hzU⟩
      have hg_eq : gExt z = g x := Subtype.val_injective.extend_apply g (fun _ ↦ 0) x
      have hf_eq : (f n).extend z = f n x := (f n).extend_apply x
      rw [hg_eq, hf_eq, dist_eq_norm]
      have hdiff_val : g x - f n x = ((v x)⁻¹ : ℂ) • (ψ x - u n x) := by
        have hux : u n x = (v x : ℂ) • f n x := by
          rw [← hf n]
          exact WeightedHolomorphic.toBoundedContinuousFunction_apply (f n) x
        have hvne : (v x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (v.ne_zero x)
        simp only [g, hux, smul_sub, smul_smul, inv_mul_cancel₀ hvne, one_smul]
      rw [hdiff_val, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (v.pos x).le]
      have h1 : ‖ψ x - u n x‖ ≤ dist (u n) ψ := by
        rw [← dist_eq_norm, dist_comm]
        exact BoundedContinuousFunction.dist_coe_le_dist x
      have h3 : (v x)⁻¹ < (v ⟨a, ha⟩ / 2)⁻¹ :=
        inv_strictAnti₀ hc0 (hB_v z hz)
      calc (v x)⁻¹ * ‖ψ x - u n x‖
          ≤ (v x)⁻¹ * (ε * (v ⟨a, ha⟩ / 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans hn.le) (inv_nonneg.2 (v.pos x).le)
        _ < (v ⟨a, ha⟩ / 2)⁻¹ * (ε * (v ⟨a, ha⟩ / 2)) :=
            mul_lt_mul_of_pos_right h3 hε'
        _ = ε := by field_simp [hc0.ne']
    exact (hB_diff.differentiableAt (Metric.ball_mem_nhds a hr_pos)).differentiableWithinAt
  have hbdd : BddAbove (Set.range fun x : U ↦ v x * ‖g x‖) := by
    refine ⟨‖ψ‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hvne : (v x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (v.ne_zero x)
    have hgx : (v x : ℂ) • g x = ψ x := by
      simp only [g, smul_smul, mul_inv_cancel₀ hvne, one_smul]
    calc v x * ‖g x‖
        = ‖(v x : ℂ) • g x‖ := by
          simp [norm_smul, Real.norm_of_nonneg (v.pos x).le]
      _ = ‖ψ x‖ := congrArg norm hgx
      _ ≤ ‖ψ‖ := BoundedContinuousFunction.norm_coe_le_norm ψ x
  refine ⟨⟨g, hdiff, hbdd⟩, BoundedContinuousFunction.ext fun x ↦ ?_⟩
  have hvne : (v x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (v.ne_zero x)
  rw [WeightedHolomorphic.toBoundedContinuousFunctionLI, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WeightedHolomorphic.toBoundedContinuousFunction_apply]
  change (v x : ℂ) • (((v x)⁻¹ : ℂ) • ψ x) = ψ x
  rw [smul_smul, mul_inv_cancel₀ hvne, one_smul]

/-! ### 3. Postcomposition, rank-one scalar products, and holomorphic pullback -/

/-- Postcomposition of weighted holomorphic mappings by a continuous linear operator
`T : G →L[ℂ] F`. -/
def postcomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} (T : G →L[ℂ] F) :
    WeightedHolomorphic v G →L[ℂ] WeightedHolomorphic v F :=
  LinearMap.mkContinuous
    { toFun f :=
        WeightedHolomorphic.of v (T ∘ f.extend)
          (T.differentiable.comp_differentiableOn f.differentiableOn_extend)
          (‖T‖ * ‖f‖) fun x ↦ by
            rw [Function.comp_apply, f.extend_apply]
            calc v x * ‖T (f x)‖
                ≤ v x * (‖T‖ * ‖f x‖) :=
                  mul_le_mul_of_nonneg_left (T.le_opNorm _) (v.pos x).le
              _ = ‖T‖ * (v x * ‖f x‖) := by ring
              _ ≤ ‖T‖ * ‖f‖ :=
                  mul_le_mul_of_nonneg_left (f.weighted_norm_apply_le x) (_root_.norm_nonneg T)
      map_add' _ _ := WeightedHolomorphic.ext fun _ ↦ by simp
      map_smul' _ _ := WeightedHolomorphic.ext fun _ ↦ by simp }
    ‖T‖ fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        WeightedHolomorphic.norm_le_iff (mul_nonneg (_root_.norm_nonneg T) f.norm_nonneg)]
      intro x
      simp only [WeightedHolomorphic.of_apply, Function.comp_apply,
        WeightedHolomorphic.extend_apply]
      calc v x * ‖T (f x)‖
          ≤ v x * (‖T‖ * ‖f x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (v.pos x).le
        _ = ‖T‖ * (v x * ‖f x‖) := by ring
        _ ≤ ‖T‖ * ‖f‖ :=
            mul_le_mul_of_nonneg_left (f.weighted_norm_apply_le x) (_root_.norm_nonneg T)

@[simp]
theorem postcomp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} (T : G →L[ℂ] F)
    (f : WeightedHolomorphic v G) (x : U) : postcomp T f x = T (f x) := by
  simp [postcomp]

/-- Operator norm bound `‖postcomp T‖ ≤ ‖T‖`. -/
theorem norm_postcomp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (v : HolomorphicWeight U) (T : G →L[ℂ] F) :
    ‖postcomp (v := v) T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (_root_.norm_nonneg T) _

/-- Pointwise operator norm bound `‖postcomp T f‖ ≤ ‖T‖ * ‖f‖`. -/
theorem norm_postcomp_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} (T : G →L[ℂ] F)
    (f : WeightedHolomorphic v G) : ‖postcomp T f‖ ≤ ‖T‖ * ‖f‖ :=
  ((postcomp T).le_opNorm f).trans (mul_le_mul_of_nonneg_right (norm_postcomp_le v T) f.norm_nonneg)

@[simp]
theorem postcomp_id {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (v : HolomorphicWeight U) :
    postcomp (v := v) (ContinuousLinearMap.id ℂ F) =
      ContinuousLinearMap.id ℂ (WeightedHolomorphic v F) := by
  ext f x; simp

@[simp]
theorem postcomp_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} (S : F →L[ℂ] H) (T : G →L[ℂ] F) :
    postcomp (v := v) (S.comp T) = (postcomp S).comp (postcomp T) := by
  ext f x; simp

/-- Rank-one weighted holomorphic mapping `(h · y)(x) = h(x) • y`. -/
def smulLeft {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} (h : WeightedHolomorphic v ℂ) (y : F) :
    WeightedHolomorphic v F :=
  postcomp (ContinuousLinearMap.toSpanSingleton ℂ y) h

@[simp]
theorem smulLeft_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} (h : WeightedHolomorphic v ℂ)
    (y : F) (x : U) : smulLeft h y x = h x • y := by
  simp [smulLeft]

/-- Norm identity `‖h · y‖_v = ‖h‖_v ‖y‖` for rank-one weighted holomorphic mappings. -/
@[simp]
theorem norm_smulLeft {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {v : HolomorphicWeight U} (h : WeightedHolomorphic v ℂ)
    (y : F) : ‖smulLeft h y‖ = ‖h‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · rw [WeightedHolomorphic.norm_le_iff (mul_nonneg h.norm_nonneg (_root_.norm_nonneg y))]
    intro x
    rw [smulLeft_apply, norm_smul]
    calc v x * (‖h x‖ * ‖y‖)
        = (v x * ‖h x‖) * ‖y‖ := by ring
      _ ≤ ‖h‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_right (h.weighted_norm_apply_le x) (_root_.norm_nonneg y)
  · by_cases hy : ‖y‖ = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (_root_.norm_nonneg y) (Ne.symm hy)
      have hh_le : ‖h‖ ≤ ‖smulLeft h y‖ / ‖y‖ := by
        rw [WeightedHolomorphic.norm_le_iff (div_nonneg (smulLeft h y).norm_nonneg hy_pos.le)]
        intro x
        rw [le_div_iff₀ hy_pos, mul_assoc, ← norm_smul, ← smulLeft_apply h y x]
        exact (smulLeft h y).weighted_norm_apply_le x
      rwa [le_div_iff₀ hy_pos] at hh_le

/-- Weighted holomorphic pullback along `h : V → U` when `w x / v (h x) ≤ C`. -/
def compHolomorphic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Opens H} {U : Opens E} (w : HolomorphicWeight V)
    (v : HolomorphicWeight U) (h : H → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x : V, w x / v ⟨h x.val, hUV x.property⟩ ≤ C) :
    WeightedHolomorphic v F →L[ℂ] WeightedHolomorphic w F :=
  LinearMap.mkContinuous
    { toFun f :=
        WeightedHolomorphic.of w (f.extend ∘ h) (f.differentiableOn_extend.comp hh hUV)
          (C * ‖f‖) fun x ↦ by
            rw [Function.comp_apply, f.extend_apply ⟨h x.val, hUV x.property⟩]
            have hvpos := v.pos ⟨h x.val, hUV x.property⟩
            calc w x * ‖f ⟨h x.val, hUV x.property⟩‖
                = (w x / v ⟨h x.val, hUV x.property⟩) * (v ⟨h x.val, hUV x.property⟩ * ‖f ⟨h x.val,
                  hUV x.property⟩‖) := by
                  field_simp [hvpos.ne']
              _ ≤ C * ‖f‖ :=
                  mul_le_mul (hC x) (f.weighted_norm_apply_le _)
                    (mul_nonneg hvpos.le (_root_.norm_nonneg _)) hC0
      map_add' _ _ := WeightedHolomorphic.ext fun x ↦ by
        simp [WeightedHolomorphic.extend_apply _ ⟨h x.val, hUV x.property⟩]
      map_smul' _ _ := WeightedHolomorphic.ext fun x ↦ by
        simp [WeightedHolomorphic.extend_apply _ ⟨h x.val, hUV x.property⟩] }
    C fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        WeightedHolomorphic.norm_le_iff (mul_nonneg hC0 f.norm_nonneg)]
      intro x
      simp only [WeightedHolomorphic.of_apply, Function.comp_apply,
        WeightedHolomorphic.extend_apply _ ⟨h x.val, hUV x.property⟩]
      have hvpos := v.pos ⟨h x.val, hUV x.property⟩
      calc w x * ‖f ⟨h x.val, hUV x.property⟩‖
          = (w x / v ⟨h x.val, hUV x.property⟩) * (v ⟨h x.val, hUV x.property⟩ * ‖f ⟨h x.val,
            hUV x.property⟩‖) := by
            field_simp [hvpos.ne']
        _ ≤ C * ‖f‖ :=
            mul_le_mul (hC x) (f.weighted_norm_apply_le _)
              (mul_nonneg hvpos.le (_root_.norm_nonneg _)) hC0

@[simp]
theorem compHolomorphic_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Opens H} {U : Opens E} (w : HolomorphicWeight V)
    (v : HolomorphicWeight U) (h : H → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x : V, w x / v ⟨h x.val, hUV x.property⟩ ≤ C) (f : WeightedHolomorphic v F) (x : V) :
    compHolomorphic w v h hh hUV C hC0 hC f x = f ⟨h x.val, hUV x.property⟩ := by
  simp [compHolomorphic, f.extend_apply ⟨h x.val, hUV x.property⟩]

/-- Operator norm bound for `compHolomorphic`. -/
theorem norm_compHolomorphic_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Opens H} {U : Opens E} (w : HolomorphicWeight V)
    (v : HolomorphicWeight U) (h : H → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x : V, w x / v ⟨h x.val, hUV x.property⟩ ≤ C) :
    ‖compHolomorphic (F := F) w v h hh hUV C hC0 hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 _

/-! ### 4. Geometric predual $\mathcal{G}_v(U)$ and universal map $\Delta_v$ -/

section PredualAndCanonicalMap

variable {U : Opens E}

/-- Point evaluation functional $\delta_x(g) = g(x)$ on $\mathcal{H}_v(U)$. -/
def evalFunctional (v : HolomorphicWeight U) (x : U) :
    StrongDual ℂ (WeightedHolomorphic v ℂ) :=
  LinearMap.mkContinuous
    { toFun g := g x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (v x)⁻¹ fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hvpos := v.pos x
      calc ‖g x‖ = (v x)⁻¹ * (v x * ‖g x‖) := by field_simp [hvpos.ne']
        _ ≤ (v x)⁻¹ * ‖g‖ :=
            mul_le_mul_of_nonneg_left (g.weighted_norm_apply_le x) (inv_nonneg.2 hvpos.le)

@[simp]
theorem evalFunctional_apply (v : HolomorphicWeight U) (x : U) (g : WeightedHolomorphic v ℂ) :
    evalFunctional v x g = g x := by
  simp [evalFunctional]

/-- Norm bound `‖δ_x‖ ≤ v(x)⁻¹`. -/
theorem norm_evalFunctional_le_inv (v : HolomorphicWeight U) (x : U) :
    ‖evalFunctional v x‖ ≤ (v x)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 (v.pos x).le) _

/-- Weighted norm bound `v(x) ‖δ_x‖ ≤ 1`. -/
theorem mul_norm_evalFunctional_le (v : HolomorphicWeight U) (x : U) :
    v x * ‖evalFunctional v x‖ ≤ 1 := by
  have hvpos := v.pos x
  calc v x * ‖evalFunctional v x‖
      ≤ v x * (v x)⁻¹ := mul_le_mul_of_nonneg_left (norm_evalFunctional_le_inv v x) hvpos.le
    _ = 1 := mul_inv_cancel₀ hvpos.ne'

/-- The geometric predual $\mathcal{G}_v(U) =
\overline{\mathrm{span}_{\mathbb{C}}\{\delta_x : x \in U\}} \subseteq \mathcal{H}_v(U)^*$. -/
def geometricPredual (v : HolomorphicWeight U) :
    Submodule ℂ (StrongDual ℂ (WeightedHolomorphic v ℂ)) :=
  (Submodule.span ℂ (Set.range (evalFunctional v))).topologicalClosure

/-- Unfolding characterization of membership in `geometricPredual v`. -/
theorem mem_geometricPredual_iff (v : HolomorphicWeight U)
    (γ : StrongDual ℂ (WeightedHolomorphic v ℂ)) :
    γ ∈ geometricPredual v ↔
      γ ∈ (Submodule.span ℂ (Set.range (evalFunctional v))).topologicalClosure :=
  Iff.rfl

/-- `geometricPredual v` is closed in $\mathcal{H}_v(U)^*$. -/
theorem isClosed_geometricPredual (v : HolomorphicWeight U) :
    IsClosed (geometricPredual v : Set (StrongDual ℂ (WeightedHolomorphic v ℂ))) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of the geometric predual $\mathcal{G}_v(U)$ as a closed subspace of
$\mathcal{H}_v(U)^*$. -/
instance instCompleteSpaceGeometricPredual (v : HolomorphicWeight U) :
    CompleteSpace (geometricPredual v) :=
  (isClosed_geometricPredual v).completeSpace_coe

/-- Every point evaluation functional $\delta_x$ lies in $\mathcal{G}_v(U)$. -/
theorem evalFunctional_mem_geometricPredual (v : HolomorphicWeight U) (x : U) :
    evalFunctional v x ∈ geometricPredual v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)

private def canonicalMapFun (v : HolomorphicWeight U) (x : U) : geometricPredual v :=
  ⟨evalFunctional v x, evalFunctional_mem_geometricPredual v x⟩

private lemma dense_span_canonicalMapFun (v : HolomorphicWeight U) :
    Dense (Submodule.span ℂ (Set.range (canonicalMapFun v)) : Set (geometricPredual v)) := by
  have himg : Subtype.val ''
      (Submodule.span ℂ (Set.range (canonicalMapFun v)) : Set (geometricPredual v)) =
      (Submodule.span ℂ (Set.range (evalFunctional v)) :
        Set (StrongDual ℂ (WeightedHolomorphic v ℂ))) := by
    rw [← Submodule.coe_subtype, ← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [dense_iff_closure_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himg,
    ← Submodule.topologicalClosure_coe]
  ext ⟨γ, hγ⟩
  exact ⟨fun _ ↦ trivial, fun _ ↦ hγ⟩

private def evalDerivLinear (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) (w : E) :
    WeightedHolomorphic v ℂ →ₗ[ℂ] ℂ where
  toFun g := fderiv ℂ g.extend c w
  map_add' g₁ g₂ := by
    have heq : (g₁ + g₂).extend =ᶠ[𝓝 c] g₁.extend + g₂.extend := by
      filter_upwards [U.isOpen.mem_nhds hc] with z hz
      simp [WeightedHolomorphic.extend_apply _ ⟨z, hz⟩]
    have hd₁ : DifferentiableAt ℂ g₁.extend c :=
      g₁.differentiableOn_extend.differentiableAt (U.isOpen.mem_nhds hc)
    have hd₂ : DifferentiableAt ℂ g₂.extend c :=
      g₂.differentiableOn_extend.differentiableAt (U.isOpen.mem_nhds hc)
    rw [heq.fderiv_eq, fderiv_add hd₁ hd₂, add_apply]
  map_smul' a g := by
    have heq : (a • g).extend =ᶠ[𝓝 c] a • g.extend := by
      filter_upwards [U.isOpen.mem_nhds hc] with z hz
      simp [WeightedHolomorphic.extend_apply _ ⟨z, hz⟩]
    have hd : DifferentiableAt ℂ g.extend c :=
      g.differentiableOn_extend.differentiableAt (U.isOpen.mem_nhds hc)
    rw [heq.fderiv_eq, fderiv_const_smul hd, smul_apply, RingHom.id_apply]

omit [NormedSpace ℂ E] in
private lemma exists_ball_weight_lower_bound (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ hU : Metric.ball c r ⊆ U,
      ∀ z (hz : z ∈ Metric.ball c r), v ⟨c, hc⟩ / 2 ≤ v ⟨z, hU hz⟩ := by
  have hv_cont : ContinuousAt (fun z : U ↦ v z) ⟨c, hc⟩ := v.continuous.continuousAt
  have hv_pos : 0 < v ⟨c, hc⟩ := v.pos ⟨c, hc⟩
  have hev : ∀ᶠ z : U in 𝓝 ⟨c, hc⟩, v ⟨c, hc⟩ / 2 < v z :=
    hv_cont.eventually (Ioi_mem_nhds (half_lt_self hv_pos))
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hev (U.isOpen.mem_nhds hc))
  refine ⟨r, hr_pos, fun z hz ↦ (hr_sub hz).2, fun z hz ↦ ?_⟩
  exact ((hr_sub hz).1 ⟨z, (hr_sub hz).2⟩ rfl).le

private def localRadius (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) : ℝ :=
  (exists_ball_weight_lower_bound v c hc).choose

omit [NormedSpace ℂ E] in
private lemma localRadius_pos (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) :
    0 < localRadius v c hc :=
  (exists_ball_weight_lower_bound v c hc).choose_spec.1

omit [NormedSpace ℂ E] in
private lemma ball_localRadius_subset (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) :
    Metric.ball c (localRadius v c hc) ⊆ U :=
  (exists_ball_weight_lower_bound v c hc).choose_spec.2.1

omit [NormedSpace ℂ E] in
private lemma weight_ge_on_ball_localRadius (v : HolomorphicWeight U) (c : E) (hc : c ∈ U)
    {z : E} (hz : z ∈ Metric.ball c (localRadius v c hc)) :
    v ⟨c, hc⟩ / 2 ≤ v ⟨z, ball_localRadius_subset v c hc hz⟩ :=
  (exists_ball_weight_lower_bound v c hc).choose_spec.2.2 z hz

private lemma norm_extend_apply_le_on_ball (v : HolomorphicWeight U) (c : E) (hc : c ∈ U)
    (g : WeightedHolomorphic v ℂ) {z : E} (hz : z ∈ Metric.ball c (localRadius v c hc)) :
    ‖g.extend z‖ ≤ (2 / v ⟨c, hc⟩) * ‖g‖ := by
  have hzU := ball_localRadius_subset v c hc hz
  have hvpos : 0 < v ⟨c, hc⟩ := v.pos ⟨c, hc⟩
  rw [g.extend_apply ⟨z, hzU⟩]
  have h1 : (v ⟨c, hc⟩ / 2) * ‖g ⟨z, hzU⟩‖ ≤ v ⟨z, hzU⟩ * ‖g ⟨z, hzU⟩‖ :=
    mul_le_mul_of_nonneg_right (weight_ge_on_ball_localRadius v c hc hz) (_root_.norm_nonneg _)
  have h2 := h1.trans (g.weighted_norm_apply_le ⟨z, hzU⟩)
  calc ‖g ⟨z, hzU⟩‖
      = (2 / v ⟨c, hc⟩) * ((v ⟨c, hc⟩ / 2) * ‖g ⟨z, hzU⟩‖) := by field_simp [hvpos.ne']
    _ ≤ (2 / v ⟨c, hc⟩) * ‖g‖ := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma evalDerivLinear_bound (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) (w : E)
    (g : WeightedHolomorphic v ℂ) :
    ‖evalDerivLinear v c hc w g‖ ≤
      (4 / (v ⟨c, hc⟩ * localRadius v c hc) * ‖w‖) * ‖g‖ := by
  set R := localRadius v c hc
  set M := (2 / v ⟨c, hc⟩) * ‖g‖
  have hR : 0 < R := localRadius_pos v c hc
  have hcU : Metric.ball c R ⊆ U := ball_localRadius_subset v c hc
  have hmaps : Set.MapsTo g.extend (Metric.ball c R) (Metric.closedBall (g.extend c) (2 * M)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    calc ‖g.extend z - g.extend c‖
        ≤ ‖g.extend z‖ + ‖g.extend c‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (norm_extend_apply_le_on_ball v c hc g hz)
          (norm_extend_apply_le_on_ball v c hc g (Metric.mem_ball_self hR))
      _ = 2 * M := by ring
  have hfderiv := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (g.differentiableOn_extend.mono hcU) hmaps hR
  change ‖fderiv ℂ g.extend c w‖ ≤ (4 / (v ⟨c, hc⟩ * R) * ‖w‖) * ‖g‖
  have hvne : v ⟨c, hc⟩ ≠ 0 := (v.pos ⟨c, hc⟩).ne'
  have hRne : R ≠ 0 := hR.ne'
  calc ‖fderiv ℂ g.extend c w‖
      ≤ ‖fderiv ℂ g.extend c‖ * ‖w‖ := (fderiv ℂ g.extend c).le_opNorm w
    _ ≤ (2 * M / R) * ‖w‖ := mul_le_mul_of_nonneg_right hfderiv (_root_.norm_nonneg w)
    _ = (4 / (v ⟨c, hc⟩ * R) * ‖w‖) * ‖g‖ := by
        dsimp only [M]; field_simp [hvne, hRne]; ring

private def evalDerivAt (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) :
    E →L[ℂ] StrongDual ℂ (WeightedHolomorphic v ℂ) :=
  let K := 4 / (v ⟨c, hc⟩ * localRadius v c hc)
  have hK : 0 ≤ K := by
    have := v.pos ⟨c, hc⟩
    have := localRadius_pos v c hc
    positivity
  let derivCLM (w : E) : StrongDual ℂ (WeightedHolomorphic v ℂ) :=
    (evalDerivLinear v c hc w).mkContinuous (K * ‖w‖) (evalDerivLinear_bound v c hc w)
  LinearMap.mkContinuous
    { toFun := derivCLM
      map_add' w₁ w₂ := by ext g; simp [derivCLM, evalDerivLinear]
      map_smul' a w := by ext g; simp [derivCLM, evalDerivLinear] }
    K fun w ↦
      LinearMap.mkContinuous_norm_le (evalDerivLinear v c hc w)
        (mul_nonneg hK (_root_.norm_nonneg w)) (evalDerivLinear_bound v c hc w)

private lemma evalDerivAt_apply (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) (w : E)
    (g : WeightedHolomorphic v ℂ) : evalDerivAt v c hc w g = fderiv ℂ g.extend c w :=
  rfl

private lemma hasFDerivAt_evalAmbient (v : HolomorphicWeight U) (c : E) (hc : c ∈ U) :
    HasFDerivAt (Function.extend Subtype.val (evalFunctional v) (fun _ ↦ 0))
      (evalDerivAt v c hc) c := by
  let evalAmb : E → StrongDual ℂ (WeightedHolomorphic v ℂ) :=
    Function.extend Subtype.val (evalFunctional v) (fun _ ↦ 0)
  set R₀ := localRadius v c hc
  have hR₀ : 0 < R₀ := localRadius_pos v c hc
  have hcU₀ : Metric.ball c R₀ ⊆ U := ball_localRadius_subset v c hc
  have hvpos : 0 < v ⟨c, hc⟩ := v.pos ⟨c, hc⟩
  let C₀ : ℝ := 8 / (v ⟨c, hc⟩ * R₀ ^ 2)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbound : ∀ w ∈ Metric.ball c R₀,
      ‖evalAmb w - evalAmb c - evalDerivAt v c hc (w - c)‖ ≤ C₀ * ‖w - c‖ ^ 2 := by
    intro w hw
    have hwU : w ∈ U := hcU₀ hw
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    set M := (2 / v ⟨c, hc⟩) * ‖g‖
    let h : E → ℂ := fun z ↦ g.extend z - fderiv ℂ g.extend c (z - c)
    have hh_diff : DifferentiableOn ℂ h (Metric.ball c R₀) :=
      (g.differentiableOn_extend.mono hcU₀).sub
        ((fderiv ℂ g.extend c).differentiable.comp
          (differentiable_id.sub_const c)).differentiableOn
    have hhc : h c = g.extend c := by simp [h]
    have hh_maps : Set.MapsTo h (Metric.ball c R₀) (Metric.closedBall (h c) (4 * M)) := by
      intro z hz
      rw [mem_closedBall, hhc, dist_eq_norm]
      have hmaps_g : Set.MapsTo g.extend (Metric.ball c R₀)
          (Metric.closedBall (g.extend c) (2 * M)) := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm]
        calc ‖g.extend u - g.extend c‖ ≤ ‖g.extend u‖ + ‖g.extend c‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (norm_extend_apply_le_on_ball v c hc g hu)
              (norm_extend_apply_le_on_ball v c hc g (Metric.mem_ball_self hR₀))
          _ = 2 * M := by ring
      have hfd_le : ‖fderiv ℂ g.extend c‖ ≤ 2 * M / R₀ :=
        Complex.norm_fderiv_le_div_of_mapsTo_ball (g.differentiableOn_extend.mono hcU₀)
          hmaps_g hR₀
      calc ‖h z - g.extend c‖
          = ‖(g.extend z - g.extend c) - fderiv ℂ g.extend c (z - c)‖ := by
            dsimp only [h]; ring_nf
        _ ≤ ‖g.extend z‖ + ‖g.extend c‖ + ‖fderiv ℂ g.extend c‖ * ‖z - c‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _)
              ((fderiv ℂ g.extend c).le_opNorm _))
        _ ≤ M + M + (2 * M / R₀) * R₀ := by
            gcongr
            · exact norm_extend_apply_le_on_ball v c hc g hz
            · exact norm_extend_apply_le_on_ball v c hc g (Metric.mem_ball_self hR₀)
            · exact (mem_ball_iff_norm.1 hz).le
        _ = 4 * M := by field_simp [hR₀.ne']; ring
    have hh_littleO : (fun z ↦ h z - h c) =o[𝓝 c] (fun z ↦ ‖z - c‖ ^ 1) := by
      have hfd : HasFDerivAt g.extend (fderiv ℂ g.extend c) c :=
        (g.differentiableOn_extend.differentiableAt (U.isOpen.mem_nhds hc)).hasFDerivAt
      have hsub : (fun z ↦ h z - h c) =
          (fun z ↦ g.extend z - g.extend c - fderiv ℂ g.extend c (z - c)) := by
        funext z; simp only [h, hhc]; ring
      rw [hsub]
      simpa only [pow_one] using hfd.isLittleO.norm_right
    have hsch := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1)
      hh_diff hh_maps hh_littleO hw
    have hw_ev : evalAmb w = evalFunctional v ⟨w, hwU⟩ :=
      Subtype.val_injective.extend_apply (evalFunctional v) (fun _ ↦ 0) ⟨w, hwU⟩
    have hc_ev : evalAmb c = evalFunctional v ⟨c, hc⟩ :=
      Subtype.val_injective.extend_apply (evalFunctional v) (fun _ ↦ 0) ⟨c, hc⟩
    have heval_eq : (evalAmb w - evalAmb c - evalDerivAt v c hc (w - c)) g = h w - h c := by
      rw [sub_apply, sub_apply, hw_ev, hc_ev,
        evalFunctional_apply, evalFunctional_apply, evalDerivAt_apply,
        ← g.extend_apply ⟨w, hwU⟩, ← g.extend_apply ⟨c, hc⟩]
      dsimp only [h]
      simp only [sub_self, map_zero, sub_zero]
      ring
    rw [heval_eq, ← dist_eq_norm]
    refine hsch.trans ?_
    rw [dist_eq_norm, div_pow]
    apply le_of_eq
    dsimp only [C₀, M]
    field_simp [hvpos.ne', hR₀.ne']
    ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun w ↦ evalAmb (c + w) - evalAmb c - evalDerivAt v c hc w) =O[𝓝 0]
      (fun w ↦ ‖w‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.2 ⟨C₀, ?_⟩
    filter_upwards [Metric.ball_mem_nhds 0 hR₀] with w hw
    have hcw : c + w ∈ Metric.ball c R₀ := by simpa [mem_ball, dist_eq_norm] using hw
    simpa [Real.norm_of_nonneg (sq_nonneg ‖w‖)] using hbound (c + w) hcw
  have hpow : (fun w : E ↦ ‖w‖ ^ 2) =o[𝓝 0] (fun w : E ↦ w) := by
    have h1 : (fun w : E ↦ ‖w‖) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_id_one (E'' := E)).norm_left
    have h2 : (fun w : E ↦ ‖w‖) =O[𝓝 0] (fun w : E ↦ ‖w‖) :=
      Asymptotics.isBigO_refl _ _
    have h3 : (fun w : E ↦ ‖w‖ ^ 2) =o[𝓝 0] (fun w : E ↦ ‖w‖) := by
      simpa only [pow_two, mul_one] using h2.mul_isLittleO h1
    exact Asymptotics.isLittleO_norm_right.1 h3
  exact hbig.trans_isLittleO hpow

private lemma evalDerivAt_mem_geometricPredual (v : HolomorphicWeight U) (c : E) (hc : c ∈ U)
    (w : E) : evalDerivAt v c hc w ∈ geometricPredual v := by
  let evalAmb : E → StrongDual ℂ (WeightedHolomorphic v ℂ) :=
    Function.extend Subtype.val (evalFunctional v) (fun _ ↦ 0)
  have hline : HasDerivAt (fun t : ℂ ↦ c + t • w) w (0 : ℂ) := by
    simpa only [zero_smul, add_zero, one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add c
  have hF : HasFDerivAt evalAmb (evalDerivAt v c hc) ((fun t : ℂ ↦ c + t • w) (0 : ℂ)) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_evalAmbient v c hc
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℂ) hF hline
  have hslope : Tendsto (slope (fun t : ℂ ↦ evalAmb (c + t • w)) 0) (𝓝[≠] (0 : ℂ))
      (𝓝 (evalDerivAt v c hc w)) :=
    hasDerivAt_iff_tendsto_slope.1 hcomp
  have hct : ContinuousAt (fun t : ℂ ↦ c + t • w) (0 : ℂ) := by fun_prop
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℂ), c + t • w ∈ U :=
    nhdsWithin_le_nhds (hct (by simpa only [zero_smul, add_zero] using U.isOpen.mem_nhds hc))
  refine (isClosed_geometricPredual v).mem_of_tendsto hslope ?_
  filter_upwards [hmem] with t ht
  rw [slope_def_module, sub_zero, zero_smul, add_zero]
  have hft : evalAmb (c + t • w) ∈ geometricPredual v := by
    change Function.extend Subtype.val (evalFunctional v) (fun _ ↦ 0) (c + t • w) ∈ _
    rw [Subtype.val_injective.extend_apply (evalFunctional v) (fun _ ↦ 0) ⟨c + t • w, ht⟩]
    exact evalFunctional_mem_geometricPredual v ⟨c + t • w, ht⟩
  have hf0 : evalAmb c ∈ geometricPredual v := by
    change Function.extend Subtype.val (evalFunctional v) (fun _ ↦ 0) c ∈ _
    rw [Subtype.val_injective.extend_apply (evalFunctional v) (fun _ ↦ 0) ⟨c, hc⟩]
    exact evalFunctional_mem_geometricPredual v ⟨c, hc⟩
  exact (geometricPredual v).smul_mem t⁻¹ ((geometricPredual v).sub_mem hft hf0)

private lemma differentiableOn_canonicalAmbient (v : HolomorphicWeight U) :
    DifferentiableOn ℂ (Function.extend Subtype.val (canonicalMapFun v) (fun _ ↦ 0)) U := by
  intro c hc
  let canAmb : E → geometricPredual v :=
    Function.extend Subtype.val (canonicalMapFun v) (fun _ ↦ 0)
  let evalAmb : E → StrongDual ℂ (WeightedHolomorphic v ℂ) :=
    Function.extend Subtype.val (evalFunctional v) (fun _ ↦ 0)
  let D : E →L[ℂ] geometricPredual v :=
    (evalDerivAt v c hc).codRestrict (geometricPredual v) (evalDerivAt_mem_geometricPredual v c hc)
  refine DifferentiableAt.differentiableWithinAt ⟨D, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hval (x : E) : (canAmb x : StrongDual ℂ (WeightedHolomorphic v ℂ)) = evalAmb x := by
    by_cases hx : x ∈ U
    · simp only [canAmb, evalAmb]
      rw [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩,
        Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]
      rfl
    · have hn : ¬ ∃ y : U, (y : E) = x := fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)
      simp only [canAmb, evalAmb]
      rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
      rfl
  have hsub : ∀ w : E, ‖canAmb (c + w) - canAmb c - D w‖ =
      ‖evalAmb (c + w) - evalAmb c - evalDerivAt v c hc w‖ := fun w ↦ by
    have hD : ((D w : geometricPredual v) : StrongDual ℂ (WeightedHolomorphic v ℂ)) =
        evalDerivAt v c hc w := rfl
    have hcoe : ((canAmb (c + w) - canAmb c - D w : geometricPredual v) :
        StrongDual ℂ (WeightedHolomorphic v ℂ)) =
        evalAmb (c + w) - evalAmb c - evalDerivAt v c hc w := by
      rw [Submodule.coe_sub, Submodule.coe_sub, hval, hval, hD]
    exact congrArg norm hcoe
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hasFDerivAt_evalAmbient v c hc)).norm_left
  rw [← Asymptotics.isLittleO_norm_left, funext hsub]
  exact ho

/-- The universal weighted holomorphic map $\Delta_v : U \to \mathcal{G}_v(U)$ defined by
$\Delta_v(x) = \delta_x$. -/
def canonicalMap (v : HolomorphicWeight U) : WeightedHolomorphic v (geometricPredual v) :=
  WeightedHolomorphic.of v (Function.extend Subtype.val (canonicalMapFun v) (fun _ ↦ 0))
    (differentiableOn_canonicalAmbient v) 1 fun x ↦ by
      rw [Subtype.val_injective.extend_apply (canonicalMapFun v) (fun _ ↦ 0) x]
      exact mul_norm_evalFunctional_le v x

@[simp]
theorem canonicalMap_apply_coe (v : HolomorphicWeight U) (x : U) :
    ((canonicalMap v x : geometricPredual v) : StrongDual ℂ (WeightedHolomorphic v ℂ)) =
      evalFunctional v x := by
  simp [canonicalMap, canonicalMapFun]

/-- The weighted norm of $\Delta_v$ is at most $1$: $\|\Delta_v\|_v \le 1$. -/
theorem norm_canonicalMap_le (v : HolomorphicWeight U) : ‖canonicalMap v‖ ≤ 1 := by
  rw [WeightedHolomorphic.norm_le_iff zero_le_one]
  intro x
  change v x * ‖((canonicalMap v x : geometricPredual v) :
    StrongDual ℂ (WeightedHolomorphic v ℂ))‖ ≤ 1
  rw [canonicalMap_apply_coe]
  exact mul_norm_evalFunctional_le v x

/-- The span of $\Delta_v(U)$ is dense in $\mathcal{G}_v(U)$. -/
theorem dense_span_range_canonicalMap (v : HolomorphicWeight U) :
    Dense (Submodule.span ℂ (Set.range (canonicalMap v)) : Set (geometricPredual v)) := by
  have heq : (fun x : U ↦ canonicalMap v x) = canonicalMapFun v := by
    funext x
    exact Subtype.ext (canonicalMap_apply_coe v x)
  simpa only [heq] using dense_span_canonicalMapFun v

/-- Density of `Finsupp.linearCombination ℂ (canonicalMap v)` in $\mathcal{G}_v(U)$. -/
theorem denseRange_linearCombination_canonicalMap (v : HolomorphicWeight U) :
    DenseRange (Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x)) := by
  rw [DenseRange]
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x)) :
    Set (geometricPredual v))
  rw [Finsupp.range_linearCombination]
  exact dense_span_range_canonicalMap v

/-- Two continuous linear maps out of $\mathcal{G}_v(U)$ agree if they coincide on all point
evaluations $\Delta_v(x)$. -/
theorem continuousLinearMap_ext_canonicalMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {v : HolomorphicWeight U}
    {S T : geometricPredual v →L[ℂ] F}
    (h : ∀ x : U, S (canonicalMap v x) = T (canonicalMap v x)) : S = T := by
  refine ContinuousLinearMap.ext fun γ ↦ ?_
  have hsub : (Submodule.span ℂ (Set.range (canonicalMap v)) : Set (geometricPredual v)) ⊆
      {y : geometricPredual v | S y = T y} := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦ S y = T y) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, rfl⟩; exact h x
    · simp
    · intro u w _ _ hu hw; simp [hu, hw]
    · intro a u _ hu; simp [hu]
  have hcl := closure_minimal hsub (isClosed_eq S.continuous T.continuous)
  rw [(dense_span_range_canonicalMap v).closure_eq] at hcl
  exact hcl (Set.mem_univ γ)

end PredualAndCanonicalMap

/-! ### 5. Isometric isomorphism $J_v : \mathcal{H}_v(U) \simeq_{\mathrm{li}} \mathcal{G}_v(U)^*$
and linearization $T_f$ -/

section LinearizationTheorem

variable {U : Opens E}

private def predualDualCLM (v : HolomorphicWeight U) (g : WeightedHolomorphic v ℂ) :
    StrongDual ℂ (geometricPredual v) :=
  LinearMap.mkContinuous
    { toFun γ := γ.val g
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    ‖g‖ fun γ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm ‖g‖]
      exact γ.val.le_opNorm g

private lemma norm_predualDualCLM_le (v : HolomorphicWeight U) (g : WeightedHolomorphic v ℂ) :
    ‖predualDualCLM v g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ g.norm_nonneg fun γ ↦ by
    change ‖γ.val g‖ ≤ ‖g‖ * ‖γ‖
    rw [mul_comm ‖g‖]
    exact γ.val.le_opNorm g

private lemma norm_predualDualCLM_eq (v : HolomorphicWeight U) (g : WeightedHolomorphic v ℂ) :
    ‖predualDualCLM v g‖ = ‖g‖ := by
  refine le_antisymm (norm_predualDualCLM_le v g) ?_
  rw [WeightedHolomorphic.norm_le_iff (_root_.norm_nonneg (predualDualCLM v g))]
  intro x
  have hev : g x = predualDualCLM v g (canonicalMap v x) := by
    simp [predualDualCLM]
  calc v x * ‖g x‖
      = v x * ‖predualDualCLM v g (canonicalMap v x)‖ := congrArg (fun t ↦ v x * ‖t‖) hev
    _ ≤ v x * (‖predualDualCLM v g‖ * ‖canonicalMap v x‖) :=
        mul_le_mul_of_nonneg_left ((predualDualCLM v g).le_opNorm _) (v.pos x).le
    _ = ‖predualDualCLM v g‖ * (v x * ‖canonicalMap v x‖) := by ring
    _ ≤ ‖predualDualCLM v g‖ * 1 :=
        mul_le_mul_of_nonneg_left ((canonicalMap v).weighted_norm_apply_le x |>.trans
          (norm_canonicalMap_le v)) (_root_.norm_nonneg _)
    _ = ‖predualDualCLM v g‖ := mul_one _

/-- The canonical evaluation linear isometry
$J_v : \mathcal{H}_v(U) \to_{\mathrm{li}} \mathcal{G}_v(U)^*$ given by $J_v(g)(\phi) = \phi(g)$. -/
def predualDualLinearIsometry (v : HolomorphicWeight U) :
    WeightedHolomorphic v ℂ →ₗᵢ[ℂ] StrongDual ℂ (geometricPredual v) where
  toFun := predualDualCLM v
  map_add' _ _ := by ext γ; simp [predualDualCLM]
  map_smul' _ _ := by ext γ; simp [predualDualCLM]
  norm_map' := norm_predualDualCLM_eq v

/-- The isometric isomorphism $J_v : \mathcal{H}_v(U) \simeq_{\mathrm{li}} \mathcal{G}_v(U)^*$. -/
def predualDualEquiv (v : HolomorphicWeight U) :
    WeightedHolomorphic v ℂ ≃ₗᵢ[ℂ] StrongDual ℂ (geometricPredual v) :=
  LinearIsometryEquiv.ofSurjective (predualDualLinearIsometry v) fun φ ↦ by
    refine ⟨postcomp φ (canonicalMap v), continuousLinearMap_ext_canonicalMap fun x ↦ ?_⟩
    change predualDualCLM v (postcomp φ (canonicalMap v)) (canonicalMap v x) =
      φ (canonicalMap v x)
    simp [predualDualCLM]

@[simp]
theorem predualDualEquiv_apply (v : HolomorphicWeight U) (g : WeightedHolomorphic v ℂ)
    (γ : geometricPredual v) : predualDualEquiv v g γ = γ.val g := by
  simp [predualDualEquiv, predualDualLinearIsometry, predualDualCLM]

@[simp]
theorem predualDualEquiv_symm_eq_postcomp (v : HolomorphicWeight U)
    (φ : StrongDual ℂ (geometricPredual v)) :
    (predualDualEquiv v).symm φ = postcomp φ (canonicalMap v) := by
  have h1 : predualDualEquiv v (postcomp φ (canonicalMap v)) = φ := by
    refine continuousLinearMap_ext_canonicalMap fun x ↦ ?_
    simp
  exact (LinearIsometryEquiv.symm_apply_eq (predualDualEquiv v)).2 h1.symm

theorem predualDualEquiv_symm_apply (v : HolomorphicWeight U)
    (φ : StrongDual ℂ (geometricPredual v)) (x : U) :
    (predualDualEquiv v).symm φ x = φ (canonicalMap v x) := by
  rw [predualDualEquiv_symm_eq_postcomp, postcomp_apply]

/-- Norm characterization `‖δ_x‖ = sup_{g ∈ B_{H_v(U)}} ‖g(x)‖` and existence of a norm-attaining
function $g_x \in B_{\mathcal{H}_v(U)}$ with $g_x(x) = \|\delta_x\|$. -/
theorem exists_norm_attaining_evalFunctional (v : HolomorphicWeight U) (x : U) :
    ∃ g ∈ Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1,
      g x = (‖evalFunctional v x‖ : ℂ) := by
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' (𝕜 := ℂ) (canonicalMap v x)
  have hnorm_eq : ‖canonicalMap v x‖ = ‖evalFunctional v x‖ := by
    change ‖((canonicalMap v x : geometricPredual v) :
      StrongDual ℂ (WeightedHolomorphic v ℂ))‖ = ‖evalFunctional v x‖
    rw [canonicalMap_apply_coe]
  let g : WeightedHolomorphic v ℂ := (predualDualEquiv v).symm φ
  refine ⟨g, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact hφ_norm
  · rw [predualDualEquiv_symm_apply, hφ_val, hnorm_eq]
    rfl

/-- Formula `‖δ_x‖ = ⨆ g : closedBall (0 : WeightedHolomorphic v ℂ) 1, ‖g.1 x‖`. -/
theorem norm_evalFunctional_eq_iSup (v : HolomorphicWeight U) (x : U) :
    ‖evalFunctional v x‖ =
      ⨆ g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1, ‖g.val x‖ := by
  have hbdd : BddAbove (Set.range fun g : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1 ↦
      ‖g.val x‖) := by
    refine ⟨‖evalFunctional v x‖, ?_⟩
    rintro _ ⟨g, rfl⟩
    calc ‖g.val x‖ = ‖evalFunctional v x g.val‖ := rfl
      _ ≤ ‖evalFunctional v x‖ * ‖g.val‖ := (evalFunctional v x).le_opNorm g.val
      _ ≤ ‖evalFunctional v x‖ * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 g.property) (_root_.norm_nonneg _)
      _ = ‖evalFunctional v x‖ := mul_one _
  have : Nonempty (Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg_mem, hg_val⟩ := exists_norm_attaining_evalFunctional v x
    calc ‖evalFunctional v x‖
        = ‖(‖evalFunctional v x‖ : ℂ)‖ := by simp
      _ = ‖g x‖ := congrArg norm hg_val.symm
      _ ≤ ⨆ g' : Metric.closedBall (0 : WeightedHolomorphic v ℂ) 1, ‖g'.val x‖ :=
          le_ciSup hbdd ⟨g, hg_mem⟩
  · exact ciSup_le fun g ↦ by
      calc ‖g.val x‖ = ‖evalFunctional v x g.val‖ := rfl
        _ ≤ ‖evalFunctional v x‖ * ‖g.val‖ := (evalFunctional v x).le_opNorm g.val
        _ ≤ ‖evalFunctional v x‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 g.property) (_root_.norm_nonneg _)
        _ = ‖evalFunctional v x‖ := mul_one _

private lemma finsupp_eval_linearCombination {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) (yStar : StrongDual ℂ F) (c : U →₀ ℂ) :
    (Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c :
        StrongDual ℂ (WeightedHolomorphic v ℂ)) (postcomp yStar f) =
      yStar (Finsupp.linearCombination ℂ (fun x : U ↦ f x) c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b c _ _ ih =>
    simp only [map_add, map_smul, Finsupp.linearCombination_single, Submodule.coe_add,
      Submodule.coe_smul, add_apply, smul_apply,
      smul_eq_mul, canonicalMap_apply_coe, evalFunctional_apply, postcomp_apply, ih]

private lemma linearization_finsupp_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) (c : U →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun x : U ↦ f x) c‖ ≤
      ‖f‖ * ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ := by
  set w : F := Finsupp.linearCombination ℂ (fun x : U ↦ f x) c
  by_cases hw : w = 0
  · simp only [hw, norm_zero]
    positivity
  · obtain ⟨yStar, hyStar_norm, hyStar_val⟩ := exists_dual_vector ℂ w (norm_ne_zero_iff.2 hw)
    let g : WeightedHolomorphic v ℂ := postcomp yStar f
    have hg_norm : ‖g‖ ≤ ‖f‖ := by
      refine (norm_postcomp_apply_le yStar f).trans ?_
      rw [hyStar_norm, one_mul]
    have heval := finsupp_eval_linearCombination f yStar c
    have hnorm_w : ‖yStar w‖ = ‖w‖ := by
      rw [hyStar_val]; simp
    calc ‖w‖ = ‖yStar w‖ := hnorm_w.symm
      _ = ‖(Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c :
            StrongDual ℂ (WeightedHolomorphic v ℂ)) g‖ := congrArg norm heval.symm
      _ ≤ ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ g
      _ ≤ ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ * ‖f‖ := by gcongr
      _ = ‖f‖ * ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ := mul_comm _ _

/-- Canonical linearization $T_f \in \mathcal{L}(\mathcal{G}_v(U), F)$ of a weighted holomorphic
mapping $f \in \mathcal{H}_v(U, F)$ into a complex Banach space. -/
def linearization {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {v : HolomorphicWeight U} (f : WeightedHolomorphic v F) :
    geometricPredual v →L[ℂ] F :=
  (Finsupp.linearCombination ℂ (fun x : U ↦ f x)).extendOfNorm
    (Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x))

/-- Factorization identity $T_f(\Delta_v(x)) = f(x)$. -/
@[simp]
theorem linearization_apply_canonicalMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) (x : U) :
    linearization f (canonicalMap v x) = f x := by
  have heq := LinearMap.extendOfNorm_eq (denseRange_linearCombination_canonicalMap v)
    ⟨‖f‖, linearization_finsupp_bound f⟩ (Finsupp.single x (1 : ℂ))
  have hL : (Finsupp.linearCombination ℂ (fun y : U ↦ f y)) (Finsupp.single x (1 : ℂ)) = f x := by
    simp
  have hR : (Finsupp.linearCombination ℂ (fun y : U ↦ canonicalMap v y))
      (Finsupp.single x (1 : ℂ)) = canonicalMap v x := by
    simp
  rw [hL, hR] at heq
  exact heq

/-- Factorization identity $T_f \circ \Delta_v = f$ in $\mathcal{H}_v(U, F)$. -/
@[simp]
theorem postcomp_linearization_canonicalMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) :
    postcomp (linearization f) (canonicalMap v) = f :=
  WeightedHolomorphic.ext fun x ↦ by rw [postcomp_apply, linearization_apply_canonicalMap f x]

/-- Uniqueness of the linearization $T_f$. -/
theorem eq_linearization_of_comp_canonicalMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) {T : geometricPredual v →L[ℂ] F}
    (hT : ∀ x : U, T (canonicalMap v x) = f x) :
    T = linearization f :=
  continuousLinearMap_ext_canonicalMap fun x ↦
    (hT x).trans (linearization_apply_canonicalMap f x).symm

/-- Isometric norm equality $\|T_f\| = \|f\|_v$. -/
@[simp]
theorem norm_linearization {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : ‖linearization f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.opNorm_extendOfNorm_le (denseRange_linearCombination_canonicalMap v)
      f.norm_nonneg (linearization_finsupp_bound f)
  · rw [WeightedHolomorphic.norm_le_iff (_root_.norm_nonneg (linearization f))]
    intro x
    calc v x * ‖f x‖
        = v x * ‖linearization f (canonicalMap v x)‖ := by
          rw [linearization_apply_canonicalMap f x]
      _ ≤ v x * (‖linearization f‖ * ‖canonicalMap v x‖) :=
          mul_le_mul_of_nonneg_left ((linearization f).le_opNorm _) (v.pos x).le
      _ = ‖linearization f‖ * (v x * ‖canonicalMap v x‖) := by ring
      _ ≤ ‖linearization f‖ * 1 :=
          mul_le_mul_of_nonneg_left ((canonicalMap v).weighted_norm_apply_le x |>.trans
            (norm_canonicalMap_le v)) (_root_.norm_nonneg _)
      _ = ‖linearization f‖ := mul_one _

@[simp]
theorem linearization_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (v : HolomorphicWeight U) :
    linearization (0 : WeightedHolomorphic v F) = 0 :=
  (eq_linearization_of_comp_canonicalMap (0 : WeightedHolomorphic v F) fun _ ↦ by simp).symm

@[simp]
theorem linearization_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (f₁ f₂ : WeightedHolomorphic v F) :
    linearization (f₁ + f₂) = linearization f₁ + linearization f₂ :=
  (eq_linearization_of_comp_canonicalMap (f₁ + f₂) fun x ↦ by simp).symm

@[simp]
theorem linearization_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (f₁ f₂ : WeightedHolomorphic v F) :
    linearization (f₁ - f₂) = linearization f₁ - linearization f₂ :=
  (eq_linearization_of_comp_canonicalMap (f₁ - f₂) fun x ↦ by simp).symm

@[simp]
theorem linearization_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U} (c : ℂ)
    (f : WeightedHolomorphic v F) :
    linearization (c • f) = c • linearization f :=
  (eq_linearization_of_comp_canonicalMap (c • f) fun x ↦ by simp).symm

/-- Naturality of linearization under postcomposition: $T_{S \circ f} = S \circ T_f$. -/
theorem linearization_postcomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [CompleteSpace G] {v : HolomorphicWeight U}
    (S : F →L[ℂ] G) (f : WeightedHolomorphic v F) :
    linearization (postcomp S f) = S.comp (linearization f) :=
  (eq_linearization_of_comp_canonicalMap (postcomp S f) fun x ↦ by simp).symm

private def linearizationLI (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    WeightedHolomorphic v F →ₗᵢ[ℂ] (geometricPredual v →L[ℂ] F) where
  toFun := linearization
  map_add' := linearization_add
  map_smul' := linearization_smul
  norm_map' := norm_linearization

/-- Isometric isomorphism
$\mathcal{H}_v(U, F) \simeq_{\mathrm{li}} \mathcal{L}(\mathcal{G}_v(U), F)$. -/
def linearizationEquiv (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    WeightedHolomorphic v F ≃ₗᵢ[ℂ] (geometricPredual v →L[ℂ] F) :=
  LinearIsometryEquiv.ofSurjective (linearizationLI v F) fun T ↦
    ⟨postcomp T (canonicalMap v),
      (eq_linearization_of_comp_canonicalMap (postcomp T (canonicalMap v)) fun x ↦ by simp).symm⟩

@[simp]
theorem linearizationEquiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (f : WeightedHolomorphic v F) : linearizationEquiv v F f = linearization f := by
  simp [linearizationEquiv, linearizationLI]

@[simp]
theorem linearizationEquiv_symm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : HolomorphicWeight U}
    (T : geometricPredual v →L[ℂ] F) :
    (linearizationEquiv v F).symm T = postcomp T (canonicalMap v) := by
  have h1 : linearizationEquiv v F (postcomp T (canonicalMap v)) = T := by
    rw [linearizationEquiv_apply]
    exact (eq_linearization_of_comp_canonicalMap (postcomp T (canonicalMap v)) fun x ↦ by
      simp).symm
  exact (LinearIsometryEquiv.symm_apply_eq (linearizationEquiv v F)).2 h1.symm

end LinearizationTheorem

end WeightedSpace

end WeightedHolomorphicFunctions

end
