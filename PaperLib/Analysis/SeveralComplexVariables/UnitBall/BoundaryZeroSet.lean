/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary Zero Sets, Peak-Interpolation Sets, and Complex Tangentiality on the Unit Ball

This module develops the boundary function theory of the ball algebra $A(B_E(0, 1))$ on a complex
normed space (and in particular the Euclidean unit ball $\mathbb{B}_n \subseteq \mathbb{C}^n$):

1. **Ball algebra, $(Z)$-sets, and $(PI)$-sets**:
   `Complex.IsBallAlgebra` ($f \in C(\overline{B}_E(0, 1)) \cap \mathrm{Hol}(B_E(0, 1))$),
   `Complex.IsBallZeroSet` (zero sets on the unit sphere for $A(B_E(0, 1))$), and
   `Complex.IsBallPeakInterpolationSet` (peak-interpolation sets on the unit sphere), with
   equational/characterization APIs, unitary invariance, `(PI) → (Z)`
   (`Complex.IsBallPeakInterpolationSet.isBallZeroSet`), Tietze-based heredity for compact subsets
   of $(PI)$-sets (`Complex.IsBallPeakInterpolationSet.subset`), boundary zero sets of zero-free
   polynomials (`Complex.isBallZeroSet_sphere_inter_mvPolynomial`), and nontrivial positive and
   negative witnesses on `EuclideanSpace ℂ (Fin 2)`.
2. **Real-analytic boundary-zero complex tangentiality (standard Lean axioms)**:
   `Complex.inner_deriv_eq_zero_of_analyticAt_zeroSet` and
   `Complex.inner_fderiv_eq_zero_of_analyticOnNhd_zeroSet`, together with their multivariate
   polynomial specializations `Complex.inner_deriv_eq_zero_of_analyticAt_mvPolynomial` and
   `Complex.inner_fderiv_eq_zero_of_analyticOnNhd_mvPolynomial`. Every real-analytic curve or map
   into the boundary zero set of a function analytic on the boundary and zero-free on the open
   unit ball is complex tangential, proved directly under standard Lean axioms via power-series
   complexification
   and the one-dimensional identity theorem.

## Main declarations

* `Complex.IsBallAlgebra`, `Complex.isBallAlgebra_def`, `Complex.isBallAlgebra_iff`,
  `Complex.isBallAlgebra_mvPolynomial`: ball algebra predicate and closure properties.
* `Complex.IsBallZeroSet`, `Complex.isBallZeroSet_def`, `Complex.isBallZeroSet_iff`,
  `Complex.IsBallZeroSet.union`, `Complex.isBallZeroSet_of_finite`,
  `Complex.isBallZeroSet_sphere_inter`, `Complex.isBallZeroSet_sphere_inter_mvPolynomial`:
  zero sets for the ball algebra on the unit sphere and their union/finite closure.
* `Complex.exists_norm_lt_iff_lt_sSup`, `Complex.IsBallPeakInterpolationSet`,
  `Complex.isBallPeakInterpolationSet_def`, `Complex.isBallPeakInterpolationSet_iff`,
  `Complex.isBallPeakInterpolationSet_iff_sSup`, `Complex.isBallPeakInterpolationSet_empty`,
  `Complex.IsBallPeakInterpolationSet.exists_peakFunction`,
  `Complex.IsBallPeakInterpolationSet.isBallZeroSet`,
  `Complex.IsBallPeakInterpolationSet.subset`: peak-interpolation sets, `(PI) → (Z)`, and
  hereditary closure under compact subsets.
* `Complex.isBallPeakInterpolationSet_singleton`, `Complex.isBallZeroSet_singleton`,
  `Complex.not_isBallZeroSet_sphere`, `Complex.not_isBallPeakInterpolationSet_sphere`,
  `Complex.exists_isBallAlgebra_witness_fin_two`,
  `Complex.exists_isBallZeroSet_and_not_isBallZeroSet_fin_two`,
  `Complex.exists_zeroFree_mvPolynomial_and_curve_fin_two`: positive, negative, and active
  model-polynomial witnesses.
* `Complex.inner_deriv_eq_zero_of_analyticAt_zeroSet`,
  `Complex.inner_fderiv_eq_zero_of_analyticOnNhd_zeroSet`,
  `Complex.inner_deriv_eq_zero_of_analyticAt_mvPolynomial`,
  `Complex.inner_fderiv_eq_zero_of_analyticOnNhd_mvPolynomial`: real-analytic boundary-zero
  complex tangentiality.

## References

* Dimitrios Vavitsas, Konstantinos Zarvalis, *Non-cyclicity and polynomials in Dirichlet-type
  spaces of the unit ball*, arXiv:2405.03020 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Ball Algebra $A(B_E(0, 1))$ -/

section BallAlgebra

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- A function `f : E → ℂ` belongs to the ball algebra $A(B_E(0, 1))$ if it is continuous on the
closed unit ball `Metric.closedBall 0 1` and complex differentiable on the open unit ball
`Metric.ball 0 1`. -/
@[expose] def IsBallAlgebra (f : E → ℂ) : Prop :=
  ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1)

/-- Definitional unfolding of `Complex.IsBallAlgebra`. -/
theorem isBallAlgebra_def (f : E → ℂ) :
    IsBallAlgebra f = (ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1)) :=
  rfl

/-- Characterization of `Complex.IsBallAlgebra`. -/
@[simp, grind =]
theorem isBallAlgebra_iff {f : E → ℂ} :
    IsBallAlgebra f ↔ ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) :=
  Iff.rfl

/-- Continuity on the closed unit ball for a function in `Complex.IsBallAlgebra`. -/
theorem IsBallAlgebra.continuousOn {f : E → ℂ} (hf : IsBallAlgebra f) :
    ContinuousOn f (closedBall 0 1) :=
  hf.1

/-- Complex differentiability on the open unit ball for a function in `Complex.IsBallAlgebra`. -/
theorem IsBallAlgebra.differentiableOn {f : E → ℂ} (hf : IsBallAlgebra f) :
    DifferentiableOn ℂ f (ball 0 1) :=
  hf.2

/-- A function in `Complex.IsBallAlgebra` satisfies `DiffContOnCl ℂ f (ball 0 1)`. -/
theorem IsBallAlgebra.diffContOnCl {f : E → ℂ} (hf : IsBallAlgebra f) :
    DiffContOnCl ℂ f (ball 0 1) :=
  ⟨hf.2, hf.1.mono closure_ball_subset_closedBall⟩

/-- Constant functions belong to `Complex.IsBallAlgebra`. -/
theorem isBallAlgebra_const (c : ℂ) : IsBallAlgebra (fun _ : E ↦ c) :=
  ⟨continuousOn_const, differentiableOn_const c⟩

/-- The zero function belongs to `Complex.IsBallAlgebra`. -/
theorem isBallAlgebra_zero : IsBallAlgebra (fun _ : E ↦ (0 : ℂ)) :=
  isBallAlgebra_const 0

/-- The constant-one function belongs to `Complex.IsBallAlgebra`. -/
theorem isBallAlgebra_one : IsBallAlgebra (fun _ : E ↦ (1 : ℂ)) :=
  isBallAlgebra_const 1

/-- Sum closure for `Complex.IsBallAlgebra`. -/
theorem IsBallAlgebra.add {f g : E → ℂ} (hf : IsBallAlgebra f) (hg : IsBallAlgebra g) :
    IsBallAlgebra (fun z ↦ f z + g z) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Difference closure for `Complex.IsBallAlgebra`. -/
theorem IsBallAlgebra.sub {f g : E → ℂ} (hf : IsBallAlgebra f) (hg : IsBallAlgebra g) :
    IsBallAlgebra (fun z ↦ f z - g z) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Negation closure for `Complex.IsBallAlgebra`. -/
theorem IsBallAlgebra.neg {f : E → ℂ} (hf : IsBallAlgebra f) :
    IsBallAlgebra (fun z ↦ -f z) :=
  ⟨hf.1.neg, hf.2.neg⟩

/-- Product closure for `Complex.IsBallAlgebra`. -/
theorem IsBallAlgebra.mul {f g : E → ℂ} (hf : IsBallAlgebra f) (hg : IsBallAlgebra g) :
    IsBallAlgebra (fun z ↦ f z * g z) :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

/-- Complex scalar multiplication closure for `Complex.IsBallAlgebra`. -/
theorem IsBallAlgebra.smul (c : ℂ) {f : E → ℂ} (hf : IsBallAlgebra f) :
    IsBallAlgebra (fun z ↦ c * f z) :=
  (isBallAlgebra_const c).mul hf

/-- Complex linear isometries preserve `Complex.IsBallAlgebra` under precomposition. -/
theorem IsBallAlgebra.comp_linearIsometryEquiv {f : E' → ℂ} (hf : IsBallAlgebra f)
    (U : E ≃ₗᵢ[ℂ] E') : IsBallAlgebra (f ∘ U) := by
  refine ⟨hf.1.comp U.continuous.continuousOn fun z hz ↦ ?_,
    hf.2.comp U.toContinuousLinearEquiv.differentiable.differentiableOn fun z hz ↦ ?_⟩
  · simpa [mem_closedBall_zero_iff] using hz
  · simpa [mem_ball_zero_iff] using hz

/-- On any complex inner product space, `z ↦ ⟪a, z⟫_ℂ` belongs to `Complex.IsBallAlgebra`. -/
theorem isBallAlgebra_inner_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : H) : IsBallAlgebra (fun z : H ↦ inner ℂ a z) :=
  ⟨(innerSL ℂ a).continuous.continuousOn, (innerSL ℂ a).differentiable.differentiableOn⟩

/-- Every multivariate complex polynomial defines an element of `Complex.IsBallAlgebra` on
`EuclideanSpace ℂ ι`. -/
theorem isBallAlgebra_mvPolynomial {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) :
    IsBallAlgebra (fun z : EuclideanSpace ℂ ι ↦ MvPolynomial.eval z.ofLp p) := by
  have hdiff : Differentiable ℂ (fun z : EuclideanSpace ℂ ι ↦ MvPolynomial.eval z.ofLp p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.eval_C] using differentiable_const c
    | add p q hp hq => simpa only [map_add] using Differentiable.fun_add hp hq
    | mul_X p i hp =>
      have hcoord : Differentiable ℂ (fun z : EuclideanSpace ℂ ι ↦ z.ofLp i) :=
        ((ContinuousLinearMap.proj i).comp
          (EuclideanSpace.equiv ι ℂ).toContinuousLinearMap).differentiable
      simpa only [map_mul, MvPolynomial.eval_X] using Differentiable.fun_mul hp hcoord
  exact ⟨hdiff.continuous.continuousOn, hdiff.differentiableOn⟩

end BallAlgebra

/-! ### `(Z)`-Sets and `(PI)`-Sets for $A(B_E(0, 1))$ -/

section ZeroAndPeakInterpolationSets

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- A subset `K ⊆ E` is a `(Z)`-set (zero set) for $A(B_E(0, 1))$ if it is compact, contained in
the unit sphere `Metric.sphere 0 1`, and equals `{z ∈ Metric.closedBall 0 1 | f z = 0}` for some
`f` satisfying `Complex.IsBallAlgebra f`. -/
@[expose] def IsBallZeroSet (K : Set E) : Prop :=
  IsCompact K ∧ K ⊆ sphere 0 1 ∧
    ∃ f : E → ℂ, IsBallAlgebra f ∧
      (∀ ζ ∈ K, f ζ = 0) ∧ ∀ z ∈ closedBall 0 1 \ K, f z ≠ 0

/-- Definitional unfolding of `Complex.IsBallZeroSet`. -/
theorem isBallZeroSet_def (K : Set E) :
    IsBallZeroSet K = (IsCompact K ∧ K ⊆ sphere 0 1 ∧
      ∃ f : E → ℂ, IsBallAlgebra f ∧
        (∀ ζ ∈ K, f ζ = 0) ∧ ∀ z ∈ closedBall 0 1 \ K, f z ≠ 0) :=
  rfl

/-- Characterization of `Complex.IsBallZeroSet`. -/
@[simp, grind =]
theorem isBallZeroSet_iff {K : Set E} :
    IsBallZeroSet K ↔ IsCompact K ∧ K ⊆ sphere 0 1 ∧
      ∃ f : E → ℂ, IsBallAlgebra f ∧
        (∀ ζ ∈ K, f ζ = 0) ∧ ∀ z ∈ closedBall 0 1 \ K, f z ≠ 0 :=
  Iff.rfl

/-- Every `(Z)`-set is compact. -/
theorem IsBallZeroSet.isCompact {K : Set E} (hK : IsBallZeroSet K) : IsCompact K :=
  hK.1

/-- Every `(Z)`-set lies in the unit sphere `Metric.sphere 0 1`. -/
theorem IsBallZeroSet.subset_sphere {K : Set E} (hK : IsBallZeroSet K) : K ⊆ sphere 0 1 :=
  hK.2.1

/-- Every `(Z)`-set is closed. -/
theorem IsBallZeroSet.isClosed {K : Set E} (hK : IsBallZeroSet K) : IsClosed K :=
  hK.1.isClosed

/-- The empty set is a `(Z)`-set for $A(B_E(0, 1))$. -/
theorem isBallZeroSet_empty : IsBallZeroSet (∅ : Set E) :=
  ⟨isCompact_empty, empty_subset _, fun _ ↦ 1, isBallAlgebra_one,
    fun _ h ↦ h.elim, fun _ _ ↦ one_ne_zero⟩

/-- Finite union of `(Z)`-sets for $A(B_E(0, 1))$ is a `(Z)`-set. -/
theorem IsBallZeroSet.union {K₁ K₂ : Set E} (hK₁ : IsBallZeroSet K₁) (hK₂ : IsBallZeroSet K₂) :
    IsBallZeroSet (K₁ ∪ K₂) := by
  rcases hK₁ with ⟨hK₁c, hK₁s, f₁, hf₁, hf₁z, hf₁nz⟩
  rcases hK₂ with ⟨hK₂c, hK₂s, f₂, hf₂, hf₂z, hf₂nz⟩
  refine ⟨hK₁c.union hK₂c, union_subset hK₁s hK₂s, fun z ↦ f₁ z * f₂ z, hf₁.mul hf₂,
    fun ζ hζ ↦ ?_, fun z hz ↦ ?_⟩
  · rcases hζ with hζ₁ | hζ₂
    · simp [hf₁z ζ hζ₁]
    · simp [hf₂z ζ hζ₂]
  · refine mul_ne_zero (hf₁nz z ⟨hz.1, fun h ↦ hz.2 (Or.inl h)⟩)
      (hf₂nz z ⟨hz.1, fun h ↦ hz.2 (Or.inr h)⟩)

/-- Complex linear isometries preserve `(Z)`-sets. -/
theorem IsBallZeroSet.comp_linearIsometryEquiv {K : Set E'} (hK : IsBallZeroSet K)
    (U : E ≃ₗᵢ[ℂ] E') : IsBallZeroSet (U ⁻¹' K) := by
  rcases hK with ⟨hKc, hKs, f, hf, hfz, hfnz⟩
  refine ⟨U.toHomeomorph.isClosedEmbedding.isCompact_preimage hKc, ?_, f ∘ U,
    hf.comp_linearIsometryEquiv U, fun ζ hζ ↦ hfz (U ζ) hζ, fun z hz ↦ hfnz (U z) ⟨?_, hz.2⟩⟩
  · intro z hz
    simpa [mem_sphere_zero_iff_norm] using hKs hz
  · simpa [mem_closedBall_zero_iff] using hz.1

/-- The boundary zero locus `Metric.sphere 0 1 ∩ {z | f z = 0}` of a function `f` in
`Complex.IsBallAlgebra` that is zero-free on the open unit ball is a `(Z)`-set whenever the unit
sphere is compact. -/
theorem isBallZeroSet_sphere_inter [ProperSpace E] {f : E → ℂ} (hf : IsBallAlgebra f)
    (hne : ∀ z ∈ ball (0 : E) 1, f z ≠ 0) :
    IsBallZeroSet (sphere (0 : E) 1 ∩ {z | f z = 0}) := by
  have hcl : IsClosed (sphere (0 : E) 1 ∩ {z | f z = 0}) :=
    (hf.continuousOn.mono sphere_subset_closedBall).preimage_isClosed_of_isClosed isClosed_sphere
      isClosed_singleton
  refine ⟨(isCompact_sphere (0 : E) 1).of_isClosed_subset hcl inter_subset_left,
    inter_subset_left, f, hf, fun _ hζ ↦ hζ.2, fun z hz ↦ ?_⟩
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz.1) with hlt | heq
  · exact hne z (mem_ball_zero_iff.mpr hlt)
  · intro hfz
    exact hz.2 ⟨mem_sphere_zero_iff_norm.mpr heq, hfz⟩

/-- The boundary zero locus `Metric.sphere 0 1 ∩ {z | MvPolynomial.eval z.ofLp p = 0}` of a
multivariate complex polynomial `p` that is zero-free on the open unit ball of
`EuclideanSpace ℂ ι` is a `(Z)`-set. -/
theorem isBallZeroSet_sphere_inter_mvPolynomial {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ)
    (hp : ∀ z ∈ ball (0 : EuclideanSpace ℂ ι) 1, MvPolynomial.eval z.ofLp p ≠ 0) :
    IsBallZeroSet (sphere (0 : EuclideanSpace ℂ ι) 1 ∩ {z | MvPolynomial.eval z.ofLp p = 0}) :=
  isBallZeroSet_sphere_inter (isBallAlgebra_mvPolynomial p) hp

end ZeroAndPeakInterpolationSets

section SupNormEquivalence

/-- For a continuous function `g : E → ℂ` on a nonempty compact set `K`, `r` is strictly bounded
by `‖g ζ‖` for some `ζ ∈ K` if and only if `r < sSup ((fun ζ ↦ ‖g ζ‖) '' K)`. -/
theorem exists_norm_lt_iff_lt_sSup {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hK : IsCompact K) {g : E → ℂ} (hg : ContinuousOn g K) (hne : K.Nonempty) (r : ℝ) :
    (∃ ζ ∈ K, r < ‖g ζ‖) ↔ r < sSup ((fun ζ ↦ ‖g ζ‖) '' K) := by
  have him : IsCompact ((fun ζ ↦ ‖g ζ‖) '' K) := hK.image_of_continuousOn hg.norm
  constructor
  · rintro ⟨ζ, hζK, hr⟩
    exact hr.trans_le (le_csSup him.bddAbove (mem_image_of_mem _ hζK))
  · intro hr
    obtain ⟨ζ, hζK, hζ_eq⟩ := him.sSup_mem (hne.image _)
    rw [← hζ_eq] at hr
    exact ⟨ζ, hζK, hr⟩

end SupNormEquivalence

section ZeroAndPeakInterpolationSets

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- A subset `K ⊆ E` is a `(PI)`-set (peak-interpolation set) for $A(B_E(0, 1))$ if it is compact,
contained in `Metric.sphere 0 1`, and every continuous `g` on `K` not identically zero admits an
extension `f` in `Complex.IsBallAlgebra` agreeing with `g` on `K` and satisfying
`‖f z‖ < max_{ζ ∈ K} ‖g ζ‖` on `Metric.closedBall 0 1 \ K`. -/
@[expose] def IsBallPeakInterpolationSet (K : Set E) : Prop :=
  IsCompact K ∧ K ⊆ sphere 0 1 ∧
    ∀ g : E → ℂ, ContinuousOn g K → (∃ ζ ∈ K, g ζ ≠ 0) →
      ∃ f : E → ℂ, IsBallAlgebra f ∧ EqOn f g K ∧
        ∀ z ∈ closedBall 0 1 \ K, ∃ ζ ∈ K, ‖f z‖ < ‖g ζ‖

/-- Definitional unfolding of `Complex.IsBallPeakInterpolationSet`. -/
theorem isBallPeakInterpolationSet_def (K : Set E) :
    IsBallPeakInterpolationSet K = (IsCompact K ∧ K ⊆ sphere 0 1 ∧
      ∀ g : E → ℂ, ContinuousOn g K → (∃ ζ ∈ K, g ζ ≠ 0) →
        ∃ f : E → ℂ, IsBallAlgebra f ∧ EqOn f g K ∧
          ∀ z ∈ closedBall 0 1 \ K, ∃ ζ ∈ K, ‖f z‖ < ‖g ζ‖) :=
  rfl

/-- Characterization of `Complex.IsBallPeakInterpolationSet`. -/
@[simp, grind =]
theorem isBallPeakInterpolationSet_iff {K : Set E} :
    IsBallPeakInterpolationSet K ↔ IsCompact K ∧ K ⊆ sphere 0 1 ∧
      ∀ g : E → ℂ, ContinuousOn g K → (∃ ζ ∈ K, g ζ ≠ 0) →
        ∃ f : E → ℂ, IsBallAlgebra f ∧ EqOn f g K ∧
          ∀ z ∈ closedBall 0 1 \ K, ∃ ζ ∈ K, ‖f z‖ < ‖g ζ‖ :=
  Iff.rfl

/-- Supremum formulation of `Complex.IsBallPeakInterpolationSet` matching
`‖f z‖ < sSup ((fun ζ ↦ ‖g ζ‖) '' K)` on `Metric.closedBall 0 1 \ K`. -/
theorem isBallPeakInterpolationSet_iff_sSup {K : Set E} :
    IsBallPeakInterpolationSet K ↔ IsCompact K ∧ K ⊆ sphere 0 1 ∧
      ∀ g : E → ℂ, ContinuousOn g K → (∃ ζ ∈ K, g ζ ≠ 0) →
        ∃ f : E → ℂ, IsBallAlgebra f ∧ EqOn f g K ∧
          ∀ z ∈ closedBall 0 1 \ K, ‖f z‖ < sSup ((fun ζ ↦ ‖g ζ‖) '' K) := by
  refine and_congr_right fun hK ↦ and_congr_right fun _ ↦ forall₃_congr fun g hg hgn ↦
    exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun z _ ↦ exists_norm_lt_iff_lt_sSup hK hg ⟨hgn.choose, hgn.choose_spec.1⟩ _

/-- Every `(PI)`-set is compact. -/
theorem IsBallPeakInterpolationSet.isCompact {K : Set E}
    (hK : IsBallPeakInterpolationSet K) : IsCompact K :=
  hK.1

/-- Every `(PI)`-set lies in the unit sphere `Metric.sphere 0 1`. -/
theorem IsBallPeakInterpolationSet.subset_sphere {K : Set E}
    (hK : IsBallPeakInterpolationSet K) : K ⊆ sphere 0 1 :=
  hK.2.1

/-- The empty set is vacuously a `(PI)`-set for $A(B_E(0, 1))$. -/
theorem isBallPeakInterpolationSet_empty : IsBallPeakInterpolationSet (∅ : Set E) :=
  ⟨isCompact_empty, empty_subset _, fun _ _ ⟨_, h, _⟩ ↦ False.elim h⟩

/-- Every nonempty `(PI)`-set admits a peak function in `Complex.IsBallAlgebra` equal to `1` on
`K` and strictly less than `1` in modulus on `Metric.closedBall 0 1 \ K`. -/
theorem IsBallPeakInterpolationSet.exists_peakFunction {K : Set E}
    (hK : IsBallPeakInterpolationSet K) (hne : K.Nonempty) :
    ∃ h : E → ℂ, IsBallAlgebra h ∧ (∀ ζ ∈ K, h ζ = 1) ∧
      ∀ z ∈ closedBall 0 1 \ K, ‖h z‖ < 1 := by
  obtain ⟨ζ₀, hζ₀⟩ := hne
  obtain ⟨h, hh_alg, hh_eq, hh_lt⟩ :=
    hK.2.2 (fun _ ↦ 1) continuousOn_const ⟨ζ₀, hζ₀, one_ne_zero⟩
  refine ⟨h, hh_alg, fun ζ hζ ↦ hh_eq hζ, fun z hz ↦ ?_⟩
  obtain ⟨ζ, _, hlt⟩ := hh_lt z hz
  simpa only [norm_one] using hlt

/-- Every `(PI)`-set for $A(B_E(0, 1))$ is a `(Z)`-set. -/
theorem IsBallPeakInterpolationSet.isBallZeroSet {K : Set E}
    (hK : IsBallPeakInterpolationSet K) : IsBallZeroSet K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact isBallZeroSet_empty
  · obtain ⟨h, hh_alg, hh_one, hh_lt⟩ := hK.exists_peakFunction hne
    refine ⟨hK.1, hK.2.1, fun z ↦ 1 - h z, isBallAlgebra_one.sub hh_alg,
      fun ζ hζ ↦ by simp [hh_one ζ hζ], fun z hz hzero ↦ ?_⟩
    have hhz : h z = 1 := (sub_eq_zero.mp hzero).symm
    have hlt := hh_lt z hz
    rw [hhz, norm_one] at hlt
    exact lt_irrefl _ hlt

/-- **Hereditary property of `(PI)`-sets**: every compact subset of a `(PI)`-set is a `(PI)`-set,
proved via Tietze extension and radial retraction combined with `1 / (1 + infDist · F)`. -/
theorem IsBallPeakInterpolationSet.subset {K F : Set E} (hK : IsBallPeakInterpolationSet K)
    (hFK : F ⊆ K) (hFc : IsCompact F) : IsBallPeakInterpolationSet F := by
  refine ⟨hFc, hFK.trans hK.2.1, fun g hg ⟨ζ₀, hζ₀F, hζ₀g⟩ ↦ ?_⟩
  obtain ⟨ζmax, hζmaxF, hmax⟩ := hFc.exists_isMaxOn ⟨ζ₀, hζ₀F⟩ hg.norm
  let M : ℝ := ‖g ζmax‖
  have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hζ₀g) (hmax hζ₀F)
  have hF_closed : IsClosed F := hFc.isClosed
  let gSub : C(F, ℂ) := ⟨fun ζ ↦ g ζ.val, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨G₁, hG₁_ext⟩ := gSub.exists_restrict_eq hF_closed
  have hG₁_eq : ∀ ζ ∈ F, G₁ ζ = g ζ := fun ζ hζ ↦
    congrArg (fun φ : C(F, ℂ) ↦ φ ⟨ζ, hζ⟩) hG₁_ext
  let retract : ℂ → ℂ := fun w ↦ ((M / max M ‖w‖ : ℝ) : ℂ) * w
  have hretract_cont : Continuous retract := by
    have hden : ∀ w : ℂ, max M ‖w‖ ≠ 0 := fun w ↦ (lt_of_lt_of_le hM_pos (le_max_left _ _)).ne'
    exact (Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.max continuous_norm) hden)).mul continuous_id
  have hretract_norm : ∀ w : ℂ, ‖retract w‖ ≤ M := fun w ↦ by
    have hmax_pos : 0 < max M ‖w‖ := lt_of_lt_of_le hM_pos (le_max_left _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM_pos.le hmax_pos.le)]
    calc (M / max M ‖w‖) * ‖w‖
        ≤ (M / max M ‖w‖) * max M ‖w‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hM_pos.le hmax_pos.le)
      _ = M := div_mul_cancel₀ _ hmax_pos.ne'
  have hretract_eq : ∀ {w : ℂ}, ‖w‖ ≤ M → retract w = w := fun {w} hw ↦ by
    simp only [retract, max_eq_left hw, div_self hM_pos.ne', Complex.ofReal_one, one_mul]
  let ψ : E → ℝ := fun z ↦ 1 / (1 + infDist z F)
  have hψ_cont : Continuous ψ :=
    continuous_const.div (continuous_const.add (continuous_infDist_pt F))
      fun z ↦ by linarith [infDist_nonneg (x := z) (s := F)]
  have hψ_nonneg : ∀ z : E, 0 ≤ ψ z := fun z ↦
    div_nonneg zero_le_one (by linarith [infDist_nonneg (x := z) (s := F)])
  let G : E → ℂ := fun z ↦ (ψ z : ℂ) * retract (G₁ z)
  have hG_cont : Continuous G := (Complex.continuous_ofReal.comp hψ_cont).mul
    (hretract_cont.comp G₁.continuous)
  have hG_eq : ∀ ζ ∈ F, G ζ = g ζ := fun ζ hζ ↦ by
    have hψ1 : ψ ζ = 1 := by simp [ψ, infDist_zero_of_mem hζ]
    rw [show G ζ = (ψ ζ : ℂ) * retract (G₁ ζ) from rfl, hψ1, Complex.ofReal_one, one_mul,
      hG₁_eq ζ hζ, hretract_eq (hmax hζ)]
  have hG_lt_of_notMem : ∀ z : E, z ∉ F → ‖G z‖ < M := fun z hzF ↦ by
    have hpos : 0 < infDist z F := (hF_closed.notMem_iff_infDist_pos ⟨ζ₀, hζ₀F⟩).mp hzF
    have hψ_lt : ψ z < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [show G z = (ψ z : ℂ) * retract (G₁ z) from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hψ_nonneg z)]
    calc ψ z * ‖retract (G₁ z)‖
        ≤ ψ z * M := mul_le_mul_of_nonneg_left (hretract_norm (G₁ z)) (hψ_nonneg z)
      _ < 1 * M := mul_lt_mul_of_pos_right hψ_lt hM_pos
      _ = M := one_mul M
  obtain ⟨f, hf_alg, hf_eq, hf_lt⟩ := hK.2.2 G hG_cont.continuousOn
    ⟨ζ₀, hFK hζ₀F, by rw [hG_eq ζ₀ hζ₀F]; exact hζ₀g⟩
  refine ⟨f, hf_alg, fun ζ hζ ↦ (hf_eq (hFK hζ)).trans (hG_eq ζ hζ), fun z hz ↦ ⟨ζmax, hζmaxF, ?_⟩⟩
  by_cases hzK : z ∈ K
  · rw [hf_eq hzK]
    exact hG_lt_of_notMem z hz.2
  · obtain ⟨ζ, hζK, hlt⟩ := hf_lt z ⟨hz.1, hzK⟩
    by_cases hζF : ζ ∈ F
    · refine hlt.trans_le ?_
      rw [hG_eq ζ hζF]
      exact hmax hζF
    · exact hlt.trans (hG_lt_of_notMem ζ hζF)

/-- Complex linear isometries preserve `(PI)`-sets. -/
theorem IsBallPeakInterpolationSet.comp_linearIsometryEquiv {K : Set E'}
    (hK : IsBallPeakInterpolationSet K) (U : E ≃ₗᵢ[ℂ] E') :
    IsBallPeakInterpolationSet (U ⁻¹' K) := by
  rcases hK with ⟨hKc, hKs, hpi⟩
  refine ⟨U.toHomeomorph.isClosedEmbedding.isCompact_preimage hKc, ?_,
    fun g hg ⟨ζ₀, hζ₀, hgnz⟩ ↦ ?_⟩
  · intro z hz
    simpa [mem_sphere_zero_iff_norm] using hKs hz
  · have hg' : ContinuousOn (g ∘ U.symm) K :=
      hg.comp U.symm.continuous.continuousOn fun w hw ↦ by simpa using hw
    obtain ⟨f, hf_alg, hf_eq, hf_lt⟩ :=
      hpi (g ∘ U.symm) hg' ⟨U ζ₀, hζ₀, by simpa using hgnz⟩
    refine ⟨f ∘ U, hf_alg.comp_linearIsometryEquiv U,
      fun ζ hζ ↦ by simpa using hf_eq hζ, fun z hz ↦ ?_⟩
    obtain ⟨w, hwK, hlt⟩ := hf_lt (U z) ⟨by simpa [mem_closedBall_zero_iff] using hz.1, hz.2⟩
    refine ⟨U.symm w, by simpa using hwK, by simpa using hlt⟩

end ZeroAndPeakInterpolationSets

/-! ### Positive and Negative Witnesses -/

section Witnesses

private lemma norm_one_add_lt_two_of_inner_ne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e z : H} (he : ‖e‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ e) :
    ‖(1 : ℂ) + inner ℂ e z‖ < 2 := by
  have hle : ‖(1 : ℂ) + inner ℂ e z‖ ≤ 2 := by
    calc ‖(1 : ℂ) + inner ℂ e z‖
        ≤ ‖(1 : ℂ)‖ + ‖inner ℂ e z‖ := norm_add_le _ _
      _ ≤ 1 + ‖e‖ * ‖z‖ := by rw [norm_one]; gcongr; exact norm_inner_le_norm e z
      _ ≤ 2 := by rw [he, one_mul]; linarith
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hinner_le : ‖inner ℂ e z‖ ≤ 1 := by
    calc ‖inner ℂ e z‖ ≤ ‖e‖ * ‖z‖ := norm_inner_le_norm e z
      _ ≤ 1 := by rw [he, one_mul]; exact hz
  have hsq_add : ‖(1 : ℂ) + inner ℂ e z‖ ^ 2 =
      1 + 2 * (inner ℂ e z).re + ‖inner ℂ e z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hre : 1 ≤ (inner ℂ e z).re := by
    have h4 : (4 : ℝ) = 1 + 2 * (inner ℂ e z).re + ‖inner ℂ e z‖ ^ 2 := by
      calc (4 : ℝ) = ‖(1 : ℂ) + inner ℂ e z‖ ^ 2 := by rw [heq]; norm_num
        _ = 1 + 2 * (inner ℂ e z).re + ‖inner ℂ e z‖ ^ 2 := hsq_add
    nlinarith [sq_le_one_iff₀ (norm_nonneg (inner ℂ e z)) |>.mpr hinner_le]
  have hnorm_sub : ‖z - e‖ ^ 2 ≤ 0 := by
    have hre_comm : (inner ℂ z e).re = (inner ℂ e z).re := by
      rw [← inner_conj_symm e z, Complex.conj_re]
    have hself : ∀ x : H, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x ↦ by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
    calc ‖z - e‖ ^ 2
        = (inner ℂ (z - e) (z - e)).re := (hself (z - e)).symm
      _ = (inner ℂ z z).re - (inner ℂ z e).re - (inner ℂ e z).re + (inner ℂ e e).re := by
          simp only [inner_sub_left, inner_sub_right, Complex.sub_re]
          ring
      _ = ‖z‖ ^ 2 - 2 * (inner ℂ e z).re + ‖e‖ ^ 2 := by
          rw [hself z, hself e, hre_comm]
          ring
      _ ≤ 1 - 2 * 1 + 1 := by
          nlinarith [sq_le_one_iff₀ (norm_nonneg z) |>.mpr hz, he]
      _ = 0 := by norm_num
  have h0 : ‖z - e‖ = 0 := by nlinarith [norm_nonneg (z - e)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Every singleton `{e}` on the unit sphere of a complex inner product space is a `(PI)`-set
for $A(B_H(0, 1))$. -/
theorem isBallPeakInterpolationSet_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e : H} (he : ‖e‖ = 1) :
    IsBallPeakInterpolationSet ({e} : Set H) := by
  refine ⟨isCompact_singleton, singleton_subset_iff.mpr (mem_sphere_zero_iff_norm.mpr he),
    fun g _ ⟨ζ, hζ, hgz⟩ ↦ ?_⟩
  rw [mem_singleton_iff] at hζ
  rw [hζ] at hgz
  refine ⟨fun z ↦ (g e / 2) * (1 + inner ℂ e z),
    ((isBallAlgebra_const 1).add (isBallAlgebra_inner_left e)).smul (g e / 2),
    fun w hw ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_singleton_iff] at hw
    rw [hw]
    dsimp only
    have hee : inner ℂ e e = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, he]; norm_num
    rw [hee]; ring
  · refine ⟨e, mem_singleton e, ?_⟩
    have hge_pos : 0 < ‖g e‖ := norm_pos_iff.mpr hgz
    have hlt := norm_one_add_lt_two_of_inner_ne he (mem_closedBall_zero_iff.mp hz.1) hz.2
    calc ‖g e / 2 * (1 + inner ℂ e z)‖
        = (‖g e‖ / 2) * ‖(1 : ℂ) + inner ℂ e z‖ := by
          rw [norm_mul, norm_div, Complex.norm_ofNat]
      _ < (‖g e‖ / 2) * 2 := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ‖g e‖ := div_mul_cancel₀ _ two_ne_zero

/-- Every singleton `{e}` on the unit sphere of a complex inner product space is a `(Z)`-set
for $A(B_H(0, 1))$. -/
theorem isBallZeroSet_singleton {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ‖e‖ = 1) : IsBallZeroSet ({e} : Set H) :=
  (isBallPeakInterpolationSet_singleton he).isBallZeroSet

/-- Every finite subset of the unit sphere of a complex inner product space is a `(Z)`-set for
$A(B_H(0, 1))$. -/
theorem isBallZeroSet_of_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Set H} (hKf : K.Finite) (hKs : K ⊆ sphere 0 1) : IsBallZeroSet K := by
  classical
  lift K to Finset H using hKf
  induction K using Finset.induction_on with
  | empty => simpa only [Finset.coe_empty] using isBallZeroSet_empty
  | insert a s _ ih =>
    rw [Finset.coe_insert, insert_eq]
    have ha : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hKs (by simp))
    exact (isBallZeroSet_singleton ha).union
      (ih fun x hx ↦ hKs (by simpa only [Finset.mem_coe, Finset.mem_insert] using Or.inr hx))

/-- The entire unit sphere `Metric.sphere 0 1` of a nontrivial complex normed space is never a
`(Z)`-set for $A(B_E(0, 1))$. -/
theorem not_isBallZeroSet_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : ¬ IsBallZeroSet (sphere (0 : E) 1) := by
  rintro ⟨_, _, f, hf_alg, hf_zero, hf_ne⟩
  have heq : EqOn f 0 (ball (0 : E) 1) :=
    eqOn_of_eqOn_frontier isBounded_ball hf_alg.diffContOnCl (diffContOnCl_const) fun z hz ↦
      hf_zero z (frontier_ball_subset_sphere hz)
  have h0_mem : (0 : E) ∈ closedBall (0 : E) 1 \ sphere (0 : E) 1 := by simp
  exact hf_ne 0 h0_mem (heq (mem_ball_self zero_lt_one))

/-- The entire unit sphere `Metric.sphere 0 1` of a nontrivial complex normed space is never a
`(PI)`-set for $A(B_E(0, 1))$. -/
theorem not_isBallPeakInterpolationSet_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : ¬ IsBallPeakInterpolationSet (sphere (0 : E) 1) := fun hpi ↦
  not_isBallZeroSet_sphere hpi.isBallZeroSet

private lemma not_differentiableOn_conj_coord_euclidean_two :
    ¬ DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ star (z.ofLp 0)) (ball 0 1) := by
  intro hdiff
  let ι : ℂ → EuclideanSpace ℂ (Fin 2) := fun w ↦ EuclideanSpace.single 0 w
  have hι_diff : Differentiable ℂ ι := fun w ↦ by
    have heq : ι = fun t : ℂ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      ext t j; fin_cases j <;> simp [ι]
    rw [heq]
    exact differentiableAt_id.smul_const _
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ star w) 0 := by
    have h0 : ι 0 ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by simp [ι]
    have hcomp' := (hdiff.differentiableAt (isOpen_ball.mem_nhds h0)).comp 0 (hι_diff 0)
    simpa [Function.comp_def, ι] using hcomp'
  have huniq := (hcomp.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have h1 : fderiv ℂ (fun w : ℂ ↦ star w) 0 1 = 1 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) huniq
  have hI : fderiv ℂ (fun w : ℂ ↦ star w) 0 Complex.I = -Complex.I := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) huniq
  have hlin : fderiv ℂ (fun w : ℂ ↦ star w) 0 Complex.I = Complex.I := by
    rw [← mul_one Complex.I, ← smul_eq_mul, map_smul, h1, smul_eq_mul, mul_one]
  exact Complex.I_ne_zero (by linear_combination (hlin.symm.trans hI) / 2)

/-- Non-vacuity and separation witness for `Complex.IsBallAlgebra` on `EuclideanSpace ℂ (Fin 2)`:
`z ↦ 1 - z₀` belongs to `IsBallAlgebra`, whereas `z ↦ star z₀` is continuous on the closed unit
ball yet fails `IsBallAlgebra`. -/
theorem exists_isBallAlgebra_witness_fin_two :
    ∃ (f g : EuclideanSpace ℂ (Fin 2) → ℂ),
      IsBallAlgebra f ∧ ContinuousOn g (closedBall 0 1) ∧ ¬ IsBallAlgebra g := by
  refine ⟨fun z ↦ 1 - z.ofLp 0, fun z ↦ star (z.ofLp 0), ?_, ?_, ?_⟩
  · have h : IsBallAlgebra (fun z : EuclideanSpace ℂ (Fin 2) ↦
        MvPolynomial.eval z.ofLp (1 - MvPolynomial.X 0)) :=
      isBallAlgebra_mvPolynomial (1 - MvPolynomial.X (0 : Fin 2))
    simpa only [map_sub, map_one, MvPolynomial.eval_X] using h
  · exact (continuous_star.comp ((continuous_apply 0).comp
      (EuclideanSpace.equiv (Fin 2) ℂ).continuous)).continuousOn
  · exact fun hg ↦ not_differentiableOn_conj_coord_euclidean_two hg.2

/-- Non-vacuity and separation witness for `(PI)`-sets and `(Z)`-sets on `EuclideanSpace ℂ (Fin 2)`:
`{e₀}` is both a `(PI)`-set and a `(Z)`-set, while `Metric.sphere 0 1` is neither. -/
theorem exists_isBallZeroSet_and_not_isBallZeroSet_fin_two :
    ∃ (K L : Set (EuclideanSpace ℂ (Fin 2))),
      IsBallPeakInterpolationSet K ∧ IsBallZeroSet K ∧
      ¬ IsBallPeakInterpolationSet L ∧ ¬ IsBallZeroSet L := by
  have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by
    simp [PiLp.norm_single]
  exact ⟨{EuclideanSpace.single 0 1}, sphere 0 1,
    isBallPeakInterpolationSet_singleton he, isBallZeroSet_singleton he,
    not_isBallPeakInterpolationSet_sphere, not_isBallZeroSet_sphere⟩

end Witnesses

/-! ### Real-Analytic Boundary-Zero Complex Tangentiality -/

section ComplexTangentiality

private lemma exists_complexification_of_analyticAt_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ → E} {t₀ : ℝ} (hγ : AnalyticAt ℝ γ t₀) :
    ∃ δ > (0 : ℝ), ∃ Γ : ℂ → E,
      AnalyticOnNhd ℂ Γ (ball (t₀ : ℂ) δ) ∧
      ∀ t ∈ ball t₀ δ, Γ (t : ℂ) = γ t := by
  obtain ⟨p, r, hp⟩ := hγ
  let q : FormalMultilinearSeries ℂ ℂ E :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)
  have hnorm : ∀ n, ‖q n‖ ≤ ‖p n‖ := fun n ↦ by
    simp only [q, ContinuousMultilinearMap.norm_mkPiRing,
      FormalMultilinearSeries.norm_apply_eq_norm_coef, le_refl]
  have hrad : p.radius ≤ q.radius := FormalMultilinearSeries.radius_le_of_le hnorm
  have hq_pos : 0 < q.radius := hp.r_pos.trans_le (hp.r_le.trans hrad)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hp.r_pos hq_pos)
  let Γ : ℂ → E := fun w ↦ q.sum (w - (t₀ : ℂ))
  have hΓ_fps : HasFPowerSeriesOnBall Γ q (t₀ : ℂ) q.radius := by
    simpa only [zero_add] using (q.hasFPowerSeriesOnBall hq_pos).comp_sub (t₀ : ℂ)
  refine ⟨δ, NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hδ_pos), Γ,
    hΓ_fps.analyticOnNhd.mono ?_, fun t ht ↦ ?_⟩
  · rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball (hδ_lt.le.trans (min_le_right _ _))
  · rw [← Metric.eball_coe, Metric.mem_eball, eDist_eq_eNorm_sub] at ht
    have htr : t - t₀ ∈ eball (0 : ℝ) r :=
      mem_eball_zero_iff.mpr (ht.trans (hδ_lt.trans_le (min_le_left _ _)))
    have htq : ((t : ℂ) - (t₀ : ℂ)) ∈ eball (0 : ℂ) q.radius := by
      have hsub : ((t : ℂ) - (t₀ : ℂ)) = (((t - t₀ : ℝ) : ℂ)) := by push_cast; rfl
      rw [mem_eball_zero_iff, hsub, ← ofReal_norm, Complex.norm_real, ofReal_norm]
      exact ht.trans (hδ_lt.trans_le (min_le_right _ _))
    have hsum1 : HasSum (fun n ↦ p n fun _ ↦ t - t₀) (γ t) := by
      simpa only [add_sub_cancel] using hp.hasSum htr
    have hsum2 : HasSum (fun n ↦ q n fun _ ↦ (t : ℂ) - (t₀ : ℂ)) (Γ (t : ℂ)) :=
      q.hasSum htq
    have hterm : ∀ n, q n (fun _ ↦ (t : ℂ) - (t₀ : ℂ)) = p n fun _ ↦ t - t₀ := fun n ↦ by
      simp only [q, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.coe_smul]
    exact hsum2.unique (hsum1.congr_fun fun n ↦ hterm n)

private lemma hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {α : ℝ → E} {v : E} {s₀ : ℝ} (hα : HasDerivAt α v s₀) :
    HasDerivAt (fun s : ℝ ↦ ‖α s‖ ^ 2) (2 * (inner ℂ (α s₀) v).re) s₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ inner ℂ (α s) (α s))
      (inner ℂ (α s₀) v + inner ℂ v (α s₀)) s₀ := hα.inner ℂ hα
  have h2 : HasDerivAt (fun s : ℝ ↦ (inner ℂ (α s) (α s)).re)
      ((inner ℂ (α s₀) v + inner ℂ v (α s₀)).re) s₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ h1
  have heq : (fun s : ℝ ↦ (inner ℂ (α s) (α s)).re) = fun s : ℝ ↦ ‖α s‖ ^ 2 := by
    ext s; exact inner_self_eq_norm_sq (𝕜 := ℂ) (α s)
  have hval : (inner ℂ (α s₀) v + inner ℂ v (α s₀)).re = 2 * (inner ℂ (α s₀) v).re := by
    rw [Complex.add_re, ← inner_conj_symm (α s₀) v, Complex.conj_re]; ring
  rwa [heq, hval] at h2

private lemma exists_lt_one_of_hasDerivAt_ne_zero {g : ℝ → ℝ} {d δ : ℝ} (hδ : 0 < δ)
    (hg0 : g 0 = 1) (hd : HasDerivAt g d 0) (hne : d ≠ 0) :
    ∃ s ∈ ball (0 : ℝ) δ, g s < 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htend := hd.tendsto_slope_zero_right
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, (0 : ℝ) < s ∧ s < δ ∧ (s⁻¹ • (g s - g 0)) < 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ, htend.eventually (Iio_mem_nhds hlt)] with s hs hslope
      exact ⟨hs.1, hs.2, by simpa only [zero_add] using hslope⟩
    obtain ⟨s, hs0, hsδ, hslope⟩ := hev.exists
    rw [smul_eq_mul, hg0] at hslope
    have hgs : g s - 1 < 0 := by nlinarith [inv_pos.mpr hs0]
    exact ⟨s, mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_pos hs0]; exact hsδ),
      by linarith⟩
  · have htend := hd.tendsto_slope_zero_left
    have hev : ∀ᶠ s : ℝ in 𝓝[<] 0, -δ < s ∧ s < 0 ∧ 0 < (s⁻¹ • (g s - g 0)) := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ),
        htend.eventually (Ioi_mem_nhds hgt)] with s hs hslope
      exact ⟨hs.1, hs.2, by simpa only [zero_add] using hslope⟩
    obtain ⟨s, hsδ, hs0, hslope⟩ := hev.exists
    rw [smul_eq_mul, hg0] at hslope
    have hgs : g s - 1 < 0 := by nlinarith [inv_neg_iff.mpr hs0]
    exact ⟨s, mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_neg hs0]; linarith),
      by linarith⟩

/-- **Real-analytic boundary-zero complex tangentiality (curves).**
If `γ : ℝ → E` is real-analytic at `t₀`, stays on `Metric.sphere 0 1` near `t₀`, and `f : E → ℂ`
is complex-analytic at `γ t₀`, zero-free on `Metric.ball 0 1`, and vanishes along `γ` near `t₀`,
then `γ` is complex tangential at `t₀`: `⟪γ t₀, deriv γ t₀⟫_ℂ = 0`. -/
theorem inner_deriv_eq_zero_of_analyticAt_zeroSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {γ : ℝ → E} {t₀ : ℝ} {f : E → ℂ}
    (hγ : AnalyticAt ℝ γ t₀)
    (hγ_sphere : ∀ᶠ t in 𝓝 t₀, γ t ∈ sphere (0 : E) 1)
    (hf : AnalyticAt ℂ f (γ t₀))
    (hf_ball : ∀ z ∈ ball (0 : E) 1, f z ≠ 0)
    (hf_van : ∀ᶠ t in 𝓝 t₀, f (γ t) = 0) :
    inner ℂ (γ t₀) (deriv γ t₀) = 0 := by
  have hre : (inner ℂ (γ t₀) (deriv γ t₀)).re = 0 := by
    have hnorm_deriv := hasDerivAt_norm_sq_complex hγ.differentiableAt.hasDerivAt
    have hconst : (fun t : ℝ ↦ ‖γ t‖ ^ 2) =ᶠ[𝓝 t₀] fun _ ↦ (1 : ℝ) :=
      hγ_sphere.mono fun t ht ↦ by simp [mem_sphere_zero_iff_norm.mp ht]
    have h0 : deriv (fun t : ℝ ↦ ‖γ t‖ ^ 2) t₀ = 0 := by
      rw [hconst.deriv_eq, deriv_const]
    rw [hnorm_deriv.deriv] at h0
    linarith
  obtain ⟨δ₀, hδ₀, Γ, hΓ_ana, hΓ_real⟩ := exists_complexification_of_analyticAt_real hγ
  have hΓ_t₀ : Γ (t₀ : ℂ) = γ t₀ := hΓ_real t₀ (mem_ball_self hδ₀)
  have hfΓ_ana : AnalyticAt ℂ (f ∘ Γ) (t₀ : ℂ) :=
    hf.comp_of_eq (hΓ_ana (t₀ : ℂ) (mem_ball_self hδ₀)) hΓ_t₀
  obtain ⟨r₁, hr₁, hfΓ_ball⟩ := Metric.eventually_nhds_iff.mp hfΓ_ana.eventually_analyticAt
  obtain ⟨r₂, hr₂, _⟩ := Metric.eventually_nhds_iff.mp hf_van
  let δ : ℝ := min δ₀ (min r₁ r₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hr₁ hr₂)
  have hfΓ_on : AnalyticOnNhd ℂ (f ∘ Γ) (ball (t₀ : ℂ) δ) := fun w hw ↦
    hfΓ_ball (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hfreq : ∃ᶠ w in 𝓝[≠] (t₀ : ℂ), (f ∘ Γ) w = 0 := by
    have hT : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.tendsto t₀).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht ↦ by
            simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj] using ht⟩
    refine hT.frequently ?_
    have hev_t : ∀ᶠ t : ℝ in 𝓝 t₀, (f ∘ Γ) (t : ℂ) = 0 := by
      filter_upwards [ball_mem_nhds t₀ hδ, hf_van] with t ht hft
      rw [Function.comp_apply, hΓ_real t (ball_subset_ball (min_le_left _ _) ht), hft]
    exact (hev_t.filter_mono nhdsWithin_le_nhds).frequently
  have hfΓ_zero : ∀ w ∈ ball (t₀ : ℂ) δ, f (Γ w) = 0 :=
    hfΓ_on.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (t₀ : ℂ) δ).isPreconnected (mem_ball_self hδ) hfreq
  have him : (inner ℂ (γ t₀) (deriv γ t₀)).im = 0 := by
    by_contra him_ne
    have hΓ_diff : HasDerivAt Γ (deriv γ t₀) (t₀ : ℂ) := by
      have hΓ_d := (hΓ_ana (t₀ : ℂ) (mem_ball_self hδ₀)).differentiableAt.hasDerivAt
      have hreal_d : HasDerivAt (fun t : ℝ ↦ Γ (t : ℂ)) (deriv Γ (t₀ : ℂ)) t₀ := by
        have hcomp := hΓ_d.scomp t₀ (Complex.ofRealCLM.hasDerivAt)
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]
          using hcomp
      have hev_eq : (fun t : ℝ ↦ Γ (t : ℂ)) =ᶠ[𝓝 t₀] γ :=
        Filter.Eventually.mono (ball_mem_nhds t₀ hδ₀) fun t ht ↦ hΓ_real t ht
      have hγ_d := hreal_d.congr_of_eventuallyEq hev_eq.symm
      rw [hγ_d.deriv]
      exact hΓ_d
    let u : ℝ → ℂ := fun s ↦ (t₀ : ℂ) + Complex.I * (s : ℂ)
    have hu : HasDerivAt u Complex.I 0 := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
      simpa only [u, mul_one] using (hid.const_mul Complex.I).const_add (t₀ : ℂ)
    have hΓu : HasDerivAt (fun s : ℝ ↦ Γ (u s)) (Complex.I • deriv γ t₀) 0 :=
      hΓ_diff.scomp_of_eq 0 hu (by simp [u])
    have hg_deriv : HasDerivAt (fun s : ℝ ↦ ‖Γ (u s)‖ ^ 2)
        (-2 * (inner ℂ (γ t₀) (deriv γ t₀)).im) 0 := by
      have hnorm := hasDerivAt_norm_sq_complex hΓu
      have hu0 : Γ (u 0) = γ t₀ := by simp [u, hΓ_t₀]
      have him_eq : 2 * (inner ℂ (Γ (u 0)) (Complex.I • deriv γ t₀)).re =
          -2 * (inner ℂ (γ t₀) (deriv γ t₀)).im := by
        rw [hu0, inner_smul_right, Complex.I_mul_re]; ring
      rwa [him_eq] at hnorm
    have hg0 : ‖Γ (u 0)‖ ^ 2 = 1 := by
      have hγ0 : γ t₀ ∈ sphere (0 : E) 1 := hγ_sphere.self_of_nhds
      simp [u, hΓ_t₀, mem_sphere_zero_iff_norm.mp hγ0]
    obtain ⟨s, hs, hgs⟩ := exists_lt_one_of_hasDerivAt_ne_zero hδ hg0 hg_deriv (by
      intro h0; apply him_ne; linarith)
    have hus : u s ∈ ball (t₀ : ℂ) δ := by
      rw [mem_ball, dist_eq_norm]
      simpa [u, mem_ball_zero_iff, Complex.norm_real] using hs
    have hz_ball : Γ (u s) ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg (Γ (u s))]
    exact hf_ball (Γ (u s)) hz_ball (hfΓ_zero (u s) hus)
  exact Complex.ext hre him

/-- **Real-analytic boundary-zero complex tangentiality (maps).**
If `Ω ⊆ F` is open, `Φ : F → E` is real-analytic on `Ω` with values in `Metric.sphere 0 1`, and
`f : E → ℂ` is complex-analytic at every `Φ x` (`x ∈ Ω`), zero-free on `Metric.ball 0 1`, and
vanishes on `Φ '' Ω`, then `⟪Φ x, fderiv ℝ Φ x h⟫_ℂ = 0` for all `x ∈ Ω` and `h : F`. -/
theorem inner_fderiv_eq_zero_of_analyticOnNhd_zeroSet
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E} (hΦ : AnalyticOnNhd ℝ Φ Ω)
    (hΦ_sphere : MapsTo Φ Ω (sphere (0 : E) 1))
    {f : E → ℂ} (hf : ∀ x ∈ Ω, AnalyticAt ℂ f (Φ x))
    (hf_ball : ∀ z ∈ ball (0 : E) 1, f z ≠ 0)
    (hf_van : ∀ x ∈ Ω, f (Φ x) = 0) :
    ∀ x ∈ Ω, ∀ h : F, inner ℂ (Φ x) (fderiv ℝ Φ x h) = 0 := by
  intro x hx h
  let γ : ℝ → E := fun t ↦ Φ (x + t • h)
  let l : ℝ → F := fun t ↦ x + t • h
  have hl_ana : AnalyticAt ℝ l 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγ_ana : AnalyticAt ℝ γ 0 := (hΦ x hx).comp_of_eq hl_ana (by simp)
  have hl_nhds : ∀ᶠ t : ℝ in 𝓝 0, l t ∈ Ω :=
    hl_ana.continuousAt.tendsto.eventually
      (by rw [show l 0 = x by simp [l]]; exact hΩ.mem_nhds hx)
  have hγ_sphere : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ sphere (0 : E) 1 :=
    hl_nhds.mono fun t ht ↦ hΦ_sphere ht
  have hγ_van : ∀ᶠ t : ℝ in 𝓝 0, f (γ t) = 0 :=
    hl_nhds.mono fun t ht ↦ hf_van (l t) ht
  have hl_deriv : HasDerivAt l h 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have hγ_deriv : HasDerivAt γ (fderiv ℝ Φ x h) 0 := by
    have hΦ_d := (hΦ x hx).differentiableAt.hasFDerivAt
    simpa [γ, l, Function.comp_def] using hΦ_d.comp_hasDerivAt_of_eq 0 hl_deriv (by simp [l])
  have hres := inner_deriv_eq_zero_of_analyticAt_zeroSet hγ_ana hγ_sphere
    (by simpa [γ] using hf x hx) hf_ball hγ_van
  simpa [γ, hγ_deriv.deriv] using hres

private lemma analyticAt_mvPolynomial_eval {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ)
    (z : EuclideanSpace ℂ ι) :
    AnalyticAt ℂ (fun w : EuclideanSpace ℂ ι ↦ MvPolynomial.eval w.ofLp p) z := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add p q hp hq => simpa only [map_add] using AnalyticAt.fun_add hp hq
  | mul_X p i hp =>
    have hcoord : AnalyticAt ℂ (fun w : EuclideanSpace ℂ ι ↦ w.ofLp i) z :=
      ((ContinuousLinearMap.proj i).comp
        (EuclideanSpace.equiv ι ℂ).toContinuousLinearMap).analyticAt z
    simpa only [map_mul, MvPolynomial.eval_X] using AnalyticAt.fun_mul hp hcoord

/-- Specialization of `Complex.inner_deriv_eq_zero_of_analyticAt_zeroSet` to a multivariate
complex polynomial `p : MvPolynomial ι ℂ` zero-free on the open unit ball of
`EuclideanSpace ℂ ι`. -/
theorem inner_deriv_eq_zero_of_analyticAt_mvPolynomial {ι : Type*} [Fintype ι]
    {γ : ℝ → EuclideanSpace ℂ ι} {t₀ : ℝ} {p : MvPolynomial ι ℂ}
    (hγ : AnalyticAt ℝ γ t₀)
    (hγ_sphere : ∀ᶠ t in 𝓝 t₀, γ t ∈ sphere (0 : EuclideanSpace ℂ ι) 1)
    (hp_ball : ∀ z ∈ ball (0 : EuclideanSpace ℂ ι) 1, MvPolynomial.eval z.ofLp p ≠ 0)
    (hp_van : ∀ᶠ t in 𝓝 t₀, MvPolynomial.eval (γ t).ofLp p = 0) :
    inner ℂ (γ t₀) (deriv γ t₀) = 0 :=
  inner_deriv_eq_zero_of_analyticAt_zeroSet hγ hγ_sphere
    (analyticAt_mvPolynomial_eval p (γ t₀)) hp_ball hp_van

/-- Specialization of `Complex.inner_fderiv_eq_zero_of_analyticOnNhd_zeroSet` to a multivariate
complex polynomial `p : MvPolynomial ι ℂ` zero-free on the open unit ball of
`EuclideanSpace ℂ ι`. -/
theorem inner_fderiv_eq_zero_of_analyticOnNhd_mvPolynomial {F ι : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fintype ι] {Ω : Set F} (hΩ : IsOpen Ω)
    {Φ : F → EuclideanSpace ℂ ι} (hΦ : AnalyticOnNhd ℝ Φ Ω)
    (hΦ_sphere : MapsTo Φ Ω (sphere (0 : EuclideanSpace ℂ ι) 1))
    {p : MvPolynomial ι ℂ}
    (hp_ball : ∀ z ∈ ball (0 : EuclideanSpace ℂ ι) 1, MvPolynomial.eval z.ofLp p ≠ 0)
    (hp_van : ∀ x ∈ Ω, MvPolynomial.eval (Φ x).ofLp p = 0) :
    ∀ x ∈ Ω, ∀ h : F, inner ℂ (Φ x) (fderiv ℝ Φ x h) = 0 :=
  inner_fderiv_eq_zero_of_analyticOnNhd_zeroSet hΩ hΦ hΦ_sphere
    (fun x _ ↦ analyticAt_mvPolynomial_eval p (Φ x)) hp_ball hp_van

end ComplexTangentiality

/-! ### Active Model-Polynomial Witness in $\mathbb{C}^2$ -/

section ModelPolynomialWitness

/-- Active non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the model polynomial
$\pi_2(z_0, z_1) = 1 - 2 z_0 z_1$ is zero-free on the open unit ball, its boundary zero set is
a `(Z)`-set, and the real-analytic curve $t \mapsto \frac{1}{\sqrt{2}}
\left(\frac{1 + i t}{1 - i t}, \frac{1 - i t}{1 + i t}\right)$ lies in its boundary zero locus
and satisfies `⟪γ t, deriv γ t⟫_ℂ = 0` at every `t : ℝ`. -/
theorem exists_zeroFree_mvPolynomial_and_curve_fin_two :
    ∃ (p : MvPolynomial (Fin 2) ℂ) (γ : ℝ → EuclideanSpace ℂ (Fin 2)),
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1, MvPolynomial.eval z.ofLp p ≠ 0) ∧
      IsBallZeroSet (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∩
        {z | MvPolynomial.eval z.ofLp p = 0}) ∧
      (∀ t : ℝ, AnalyticAt ℝ γ t ∧ γ t ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
        MvPolynomial.eval (γ t).ofLp p = 0 ∧ inner ℂ (γ t) (deriv γ t) = 0) := by
  let p : MvPolynomial (Fin 2) ℂ := 1 - 2 * MvPolynomial.X 0 * MvPolynomial.X 1
  let c : ℝ → ℂ := fun t ↦ (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))
  let d : ℝ → ℂ := fun t ↦ (1 - Complex.I * (t : ℂ)) / (1 + Complex.I * (t : ℂ))
  let γ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦
    ((Real.sqrt 2)⁻¹ : ℂ) • (c t • EuclideanSpace.single 0 1 + d t • EuclideanSpace.single 1 1)
  have hden_ne : ∀ t : ℝ, (1 - Complex.I * (t : ℂ) ≠ 0) ∧ (1 + Complex.I * (t : ℂ) ≠ 0) :=
    fun t ↦ by
      have hre1 : (1 - Complex.I * (t : ℂ)).re = 1 := by simp
      have hre2 : (1 + Complex.I * (t : ℂ)).re = 1 := by simp
      exact ⟨fun h ↦ by simp [h] at hre1, fun h ↦ by simp [h] at hre2⟩
  have hnorm_cd : ∀ t : ℝ, ‖c t‖ = 1 ∧ ‖d t‖ = 1 := fun t ↦ by
    have hsq1 : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ = ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ := by
      rw [← Complex.norm_conj (1 + Complex.I * (t : ℂ))]
      congr 1
      apply Complex.ext <;> simp
    refine ⟨?_, ?_⟩
    · simp only [c, norm_div, hsq1, div_self (norm_ne_zero_iff.mpr (hden_ne t).1)]
    · dsimp only [d]; rw [norm_div, hsq1, div_self (norm_ne_zero_iff.mpr (hden_ne t).1)]
  have hcd_mul : ∀ t : ℝ, c t * d t = 1 := fun t ↦ by
    dsimp [c, d]
    field_simp [(hden_ne t).1, (hden_ne t).2]
  have hp_ball : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      MvPolynomial.eval z.ofLp p ≠ 0 := by
    intro z hz hzero
    have hz_sq : ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 < 1 := by
      have h1 : ‖z‖ ^ 2 < 1 := by
        rw [mem_ball_zero_iff] at hz
        nlinarith [norm_nonneg z]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using h1
    have hmul : 2 * ‖z.ofLp 0‖ * ‖z.ofLp 1‖ ≤ ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 :=
      two_mul_le_add_sq ‖z.ofLp 0‖ ‖z.ofLp 1‖
    have hev : 1 - 2 * z.ofLp 0 * z.ofLp 1 = 0 := by
      simpa [p, mul_assoc] using hzero
    have hnorm1 : ‖2 * z.ofLp 0 * z.ofLp 1‖ = 1 := by
      have : (2 : ℂ) * z.ofLp 0 * z.ofLp 1 = 1 := (sub_eq_zero.mp hev).symm
      rw [this, norm_one]
    have hnorm2 : ‖2 * z.ofLp 0 * z.ofLp 1‖ = 2 * ‖z.ofLp 0‖ * ‖z.ofLp 1‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  refine ⟨p, γ, hp_ball, isBallZeroSet_sphere_inter_mvPolynomial p hp_ball, fun t₀ ↦ ?_⟩
  have hc_ana : AnalyticAt ℝ c t₀ := by
    have hofReal : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ)) t₀ := Complex.ofRealCLM.analyticAt t₀
    exact (analyticAt_const.add (analyticAt_const.mul hofReal)).div
      (analyticAt_const.sub (analyticAt_const.mul hofReal)) (hden_ne t₀).1
  have hd_ana : AnalyticAt ℝ d t₀ := by
    have hofReal : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ)) t₀ := Complex.ofRealCLM.analyticAt t₀
    exact (analyticAt_const.sub (analyticAt_const.mul hofReal)).div
      (analyticAt_const.add (analyticAt_const.mul hofReal)) (hden_ne t₀).2
  have hγ_ana : AnalyticAt ℝ γ t₀ := by
    have hs1 : AnalyticAt ℝ (fun t : ℝ ↦ c t • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) t₀ :=
      (hc_ana.restrictScalars (𝕜 := ℝ)).smul analyticAt_const
    have hs2 : AnalyticAt ℝ (fun t : ℝ ↦ d t • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) t₀ :=
      (hd_ana.restrictScalars (𝕜 := ℝ)).smul analyticAt_const
    have hsum : AnalyticAt ℝ (fun t : ℝ ↦
        c t • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          d t • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) t₀ :=
      AnalyticAt.fun_add hs1 hs2
    exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ ((Real.sqrt 2)⁻¹ : ℂ)) t₀).fun_smul hsum
  have hγ_sphere : ∀ t : ℝ, γ t ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      have h0 : (γ t).ofLp 0 = ((Real.sqrt 2)⁻¹ : ℂ) * c t := by simp [γ]
      have h1 : (γ t).ofLp 1 = ((Real.sqrt 2)⁻¹ : ℂ) * d t := by simp [γ]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1, norm_mul, norm_mul,
        (hnorm_cd t).1, (hnorm_cd t).2, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (γ t)]
  have hγ_van : ∀ t : ℝ, MvPolynomial.eval (γ t).ofLp p = 0 := fun t ↦ by
    have h0 : (γ t).ofLp 0 = ((Real.sqrt 2)⁻¹ : ℂ) * c t := by simp [γ]
    have h1 : (γ t).ofLp 1 = ((Real.sqrt 2)⁻¹ : ℂ) * d t := by simp [γ]
    simp only [p, map_sub, map_one, map_mul, MvPolynomial.eval_ofNat, MvPolynomial.eval_X, h0, h1]
    have hrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    calc (1 : ℂ) - 2 * (((Real.sqrt 2)⁻¹ : ℂ) * c t) * (((Real.sqrt 2)⁻¹ : ℂ) * d t)
        = 1 - 2 * (((Real.sqrt 2 : ℂ) ^ 2)⁻¹) * (c t * d t) := by ring
      _ = 1 - 2 * (2⁻¹ : ℂ) * 1 := by rw [hrt, hcd_mul t]
      _ = 0 := by norm_num
  exact ⟨hγ_ana, hγ_sphere t₀, hγ_van t₀,
    inner_deriv_eq_zero_of_analyticAt_mvPolynomial hγ_ana
      (Eventually.of_forall hγ_sphere) hp_ball (Eventually.of_forall hγ_van)⟩

end ModelPolynomialWitness

end Complex
