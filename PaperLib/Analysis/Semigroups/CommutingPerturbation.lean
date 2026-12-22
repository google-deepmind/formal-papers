module

public import PaperLib.Analysis.OperatorSemigroup.SunDual
public import PaperLib.Analysis.Semigroups.Constructions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.ExponentialShift

import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Hilbert-Space Adjoints, $L^2$-Product Semigroups, and Commuting Bounded Perturbations

This module develops Hilbert-space adjoint $C_0$-semigroups (`hilbertAdjoint`), $L^2$-product
$C_0$-semigroups on `WithLp 2 (X × Y)` (`prodL2`), commuting bounded perturbations (`CommutesWith`,
`commPerturb`), $2 \times 2$ scalar block coupling (`scalarMatrixProdL2`), and explicit commuting
and non-commuting witnesses on `WithLp 2 (ℝ × ℝ)`.

## Main declarations

* `StronglyContinuousSemigroup.hilbertAdjoint`, `ContractionSemigroup.hilbertAdjoint`,
  `mem_hilbertAdjoint_domain_iff`, `hilbertAdjoint_generator_inner`,
  `hilbertAdjoint_generator_eq_of_forall_inner`: Hilbert-space adjoint semigroups and generators.
* `StronglyContinuousSemigroup.prodL2`, `ContractionSemigroup.prodL2`, `prodL2_hilbertAdjoint`,
  `prodL2_domain`, `prodL2_generator_apply`: $L^2$-product semigroups on `WithLp 2 (X × Y)`.
* `StronglyContinuousSemigroup.CommutesWith`, `StronglyContinuousSemigroup.commPerturb`,
  `HasGrowthBound.commPerturb`, `commPerturb_generator`, `eq_commPerturb_of_generator_eq`,
  `commPerturb_hilbertAdjoint`: commuting bounded perturbations.
* `scalarMatrixProdL2`, `adjoint_scalarMatrixProdL2`, `prodL2_commutesWith_scalarMatrixProdL2`,
  `commPerturb_prodL2_scalarMatrix_hilbertAdjoint`: $2 \times 2$ scalar block perturbations.
* `exists_commPerturb_witness_withLp`, `exists_noncommuting_exp_ne_comp_withLp`: commuting and
  non-commuting operator witnesses on `WithLp 2 (ℝ × ℝ)`.

## References

* Amritam Das, Sachin Shivakumar, Siep Weiland, Matthew Peet, *Representation and Stability
  Analysis of PDE-ODE Coupled Systems*, arXiv:1812.07186 (2018) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open scoped Topology NNReal RealInnerProductSpace
open Filter

namespace TauCeti.Semigroups

/-! ### 1. Hilbert-space adjoint $C_0$-semigroup -/

section HilbertAdjoint

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem surjective_inclusionInDoubleDual_of_innerProductSpace :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := fun Ψ ↦ by
  refine ⟨(InnerProductSpace.toDual ℝ X).symm
    (Ψ.comp (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  ext φ; obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ X).surjective φ
  change (InnerProductSpace.toDual ℝ X y) _ = _
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
    ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl

namespace StronglyContinuousSemigroup

/-- The **Hilbert-space adjoint $C_0$-semigroup** `S†` on a real Hilbert space `X`, transporting
Phillips' `S.dualSemigroup` along `(InnerProductSpace.toDual ℝ X).symm`. -/
def hilbertAdjoint (S : StronglyContinuousSemigroup X) : StronglyContinuousSemigroup X :=
  (S.dualSemigroup surjective_inclusionInDoubleDual_of_innerProductSpace).similar
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv

@[simp, grind =]
theorem hilbertAdjoint_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    S.hilbertAdjoint t = ContinuousLinearMap.adjoint (S t) := by
  ext y
  have hpre := LinearMap.congr_fun (ContinuousLinearMap.precomp_comp_toDual (S t)) y
  have hsim : S.hilbertAdjoint t y = (InnerProductSpace.toDual ℝ X).symm
      (ContinuousLinearMap.precomp ℝ (S t) (InnerProductSpace.toDual ℝ X y)) := by
    rw [hilbertAdjoint, similar_apply_apply, dualSemigroup_apply, adjointOp_def]; rfl
  rw [hsim]; exact (InnerProductSpace.toDual ℝ X).injective (by simpa using hpre)

theorem hilbertAdjoint_def (S : StronglyContinuousSemigroup X) :
    ⇑S.hilbertAdjoint = fun t ↦ ContinuousLinearMap.adjoint (S t) := funext S.hilbertAdjoint_apply

theorem hilbertAdjoint_apply_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) (x : X) :
    S.hilbertAdjoint t x = ContinuousLinearMap.adjoint (S t) x := by rw [S.hilbertAdjoint_apply t]

@[simp]
theorem hilbertAdjoint_realOperator (S : StronglyContinuousSemigroup X) (t : ℝ) :
    S.hilbertAdjoint.realOperator t = ContinuousLinearMap.adjoint (S.realOperator t) := by
  rw [realOperator_def, realOperator_def, S.hilbertAdjoint_apply]

/-- Left inner-product characterization of `S.hilbertAdjoint t`. -/
theorem inner_hilbertAdjoint_left (S : StronglyContinuousSemigroup X) (t : ℝ≥0) (x y : X) :
    ⟪S.hilbertAdjoint t x, y⟫ = ⟪x, S t y⟫ := by
  rw [S.hilbertAdjoint_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Right inner-product characterization of `S.hilbertAdjoint t`. -/
theorem inner_hilbertAdjoint_right (S : StronglyContinuousSemigroup X) (t : ℝ≥0) (x y : X) :
    ⟪x, S.hilbertAdjoint t y⟫ = ⟪S t x, y⟫ := by
  rw [S.hilbertAdjoint_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Involution: taking the Hilbert-space adjoint twice recovers `S`. -/
@[simp]
theorem hilbertAdjoint_hilbertAdjoint (S : StronglyContinuousSemigroup X) :
    S.hilbertAdjoint.hilbertAdjoint = S := by
  ext t x; rw [hilbertAdjoint_apply, hilbertAdjoint_apply, ContinuousLinearMap.adjoint_adjoint]

/-- Operator-norm isometry `‖S.hilbertAdjoint t‖ = ‖S t‖`. -/
theorem norm_hilbertAdjoint_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    ‖S.hilbertAdjoint t‖ = ‖S t‖ := by rw [S.hilbertAdjoint_apply, LinearIsometryEquiv.norm_map]

/-- The Hilbert-space adjoint of `ofBounded B` is `ofBounded (ContinuousLinearMap.adjoint B)`. -/
@[simp]
theorem hilbertAdjoint_ofBounded (B : X →L[ℝ] X) :
    (ofBounded B).hilbertAdjoint = ofBounded (ContinuousLinearMap.adjoint B) := by
  ext t x
  have hstar : ContinuousLinearMap.adjoint (NormedSpace.exp ((t : ℝ) • B)) =
      NormedSpace.exp ((t : ℝ) • ContinuousLinearMap.adjoint B) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      NormedSpace.star_exp, star_smul, star_trivial]
  rw [hilbertAdjoint_apply, ofBounded_apply, ofBounded_apply, hstar]

/-- The Hilbert-space adjoint commutes with exponential shifts. -/
@[simp]
theorem hilbertAdjoint_expShift (S : StronglyContinuousSemigroup X) (a : ℝ) :
    (S.expShift a).hilbertAdjoint = S.hilbertAdjoint.expShift a := by ext t x; simp [map_smul]

/-- Any exponential growth bound `(ω, M)` of `S` transfers unchanged to `S.hilbertAdjoint`. -/
theorem HasGrowthBound.hilbertAdjoint {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) : S.hilbertAdjoint.HasGrowthBound ω M :=
  hasGrowthBound_of_bound hb.one_le fun t ht ↦ by
    rw [S.hilbertAdjoint_realOperator t, LinearIsometryEquiv.norm_map]; exact hb.bound t ht

/-- **Hilbert-space adjoint generator domain characterization.** `y ∈ S.hilbertAdjoint.domain` iff
there exists `z : X` with `⟪S.generator ⟨x, hx⟩, y⟫ = ⟪x, z⟫` for every `x ∈ S.domain`. -/
theorem mem_hilbertAdjoint_domain_iff (S : StronglyContinuousSemigroup X) (y : X) :
    y ∈ S.hilbertAdjoint.domain ↔
      ∃ z : X, ∀ (x : X) (hx : x ∈ S.domain),
        ⟪S.generator ⟨x, S.generator_domain.symm ▸ hx⟩, y⟫ = ⟪x, z⟫ := by
  let hrefl := surjective_inclusionInDoubleDual_of_innerProductSpace (X := X)
  have hdom : (S.dualSemigroup hrefl).domain = S.dualDomain := by
    rw [← (S.dualSemigroup hrefl).generator_domain,
      S.dualSemigroup_generator_eq_dualGenerator hrefl, S.dualGenerator_domain]
  rw [hilbertAdjoint, mem_similar_domain_iff, hdom, mem_dualDomain_iff]
  change (∃ ψ : StrongDual ℝ X, ∀ x : S.domain,
      (InnerProductSpace.toDual ℝ X y) (S.generator ⟨x, S.generator_domain.symm ▸ x.property⟩) =
          ψ x) ↔ _
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(InnerProductSpace.toDual ℝ X).symm ψ, fun x hx ↦ ?_⟩,
    fun ⟨z, hz⟩ ↦ ⟨InnerProductSpace.toDual ℝ X z, fun x ↦ ?_⟩⟩
  · rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, hψ ⟨x, hx⟩,
      real_inner_comm, InnerProductSpace.toDual_symm_apply]
  · rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, hz x.val x.property,
      real_inner_comm, InnerProductSpace.toDual_apply_apply]

/-- **Hilbert-space adjoint generator pairing.** For `x ∈ S.domain` and
`y ∈ S.hilbertAdjoint.domain`,
`⟪S.generator ⟨x, hx⟩, y⟫ = ⟪x, S.hilbertAdjoint.generator ⟨y, hy⟩⟫`. -/
theorem hilbertAdjoint_generator_inner (S : StronglyContinuousSemigroup X) {x y : X}
    (hx : x ∈ S.domain) (hy : y ∈ S.hilbertAdjoint.domain) :
    ⟪S.generator ⟨x, S.generator_domain.symm ▸ hx⟩, y⟫ =
      ⟪x, S.hilbertAdjoint.generator ⟨y, S.hilbertAdjoint.generator_domain.symm ▸ hy⟩⟫ := by
  let hrefl := surjective_inclusionInDoubleDual_of_innerProductSpace (X := X)
  let e : StrongDual ℝ X ≃L[ℝ] X := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv
  have hy_dual : e.symm y ∈ (S.dualSemigroup hrefl).domain :=
    ((S.dualSemigroup hrefl).mem_similar_domain_iff e y).mp hy
  have hgen := (S.dualSemigroup hrefl).similar_generator_apply e hy
  have hgen_eq := S.dualSemigroup_generator_eq_dualGenerator hrefl
  have hy_dgen : e.symm y ∈ S.dualGenerator.domain := by
    rw [← hgen_eq, (S.dualSemigroup hrefl).generator_domain]; exact hy_dual
  have hval : (S.dualSemigroup hrefl).generator
        ⟨e.symm y, (S.dualSemigroup hrefl).generator_domain.symm ▸ hy_dual⟩ =
      S.dualGenerator ⟨e.symm y, hy_dgen⟩ := LinearPMap.congr_fun hgen_eq _ hy_dgen
  change ⟪S.generator ⟨x, S.generator_domain.symm ▸ hx⟩, y⟫ =
    ⟪x, ((S.dualSemigroup hrefl).similar e).generator
      ⟨y, ((S.dualSemigroup hrefl).similar e).generator_domain.symm ▸ hy⟩⟫
  rw [hgen, hval]
  change ⟪S.generator ⟨x, S.generator_domain.symm ▸ hx⟩, y⟫ =
    ⟪x, (InnerProductSpace.toDual ℝ X).symm (S.dualGenerator ⟨e.symm y, hy_dgen⟩)⟫
  rw [← real_inner_comm x, InnerProductSpace.toDual_symm_apply,
    S.dualGenerator_apply_apply ⟨e.symm y, hy_dgen⟩ ⟨x, hx⟩]
  change ⟪S.generator ⟨x, S.generator_domain.symm ▸ hx⟩, y⟫ =
    (InnerProductSpace.toDual ℝ X y) (S.generator ⟨x, S.generator_domain.symm ▸ hx⟩)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- **Uniqueness eliminator for the Hilbert-space adjoint generator.** If
`y ∈ S.hilbertAdjoint.domain` and `⟪S.generator ⟨x, hx⟩, y⟫ = ⟪x, z⟫` for all `x ∈ S.domain`,
then `S.hilbertAdjoint.generator ⟨y, hy⟩ = z`. -/
theorem hilbertAdjoint_generator_eq_of_forall_inner (S : StronglyContinuousSemigroup X) {y z : X}
    (hy : y ∈ S.hilbertAdjoint.domain)
    (h : ∀ (x : X) (hx : x ∈ S.domain),
      ⟪S.generator ⟨x, S.generator_domain.symm ▸ hx⟩, y⟫ = ⟪x, z⟫) :
    S.hilbertAdjoint.generator ⟨y, S.hilbertAdjoint.generator_domain.symm ▸ hy⟩ = z := by
  apply (InnerProductSpace.toDual ℝ X).injective
  refine ContinuousLinearMap.ext_on (R₁ := ℝ) (s := (S.domain : Set X))
    (by rw [Submodule.span_eq]; exact S.dense_domain) fun x hx ↦ ?_
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_comm x, real_inner_comm x, ← S.hilbertAdjoint_generator_inner hx hy, h x hx]

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- The **Hilbert-space adjoint contraction semigroup** `S†` on a real Hilbert space `X`. -/
def hilbertAdjoint (S : ContractionSemigroup X) : ContractionSemigroup X where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.hilbertAdjoint
  contracting t := by
    change ‖S.toStronglyContinuousSemigroup.hilbertAdjoint t‖ ≤ 1
    rw [StronglyContinuousSemigroup.norm_hilbertAdjoint_apply]; exact S.contracting t

theorem hilbertAdjoint_def (S : ContractionSemigroup X) :
    ⇑S.hilbertAdjoint = fun t ↦ ContinuousLinearMap.adjoint (S t) := by
  funext t; change S.toStronglyContinuousSemigroup.hilbertAdjoint t = _
  rw [StronglyContinuousSemigroup.hilbertAdjoint_apply, toStronglyContinuousSemigroup_apply]

@[simp]
theorem hilbertAdjoint_toStronglyContinuousSemigroup (S : ContractionSemigroup X) :
    S.hilbertAdjoint.toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.hilbertAdjoint := by rw [hilbertAdjoint]

@[simp, grind =]
theorem hilbertAdjoint_apply (S : ContractionSemigroup X) (t : ℝ≥0) :
    S.hilbertAdjoint t = ContinuousLinearMap.adjoint (S t) := by
  rw [← toStronglyContinuousSemigroup_apply, hilbertAdjoint_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.hilbertAdjoint_apply, toStronglyContinuousSemigroup_apply]

end ContractionSemigroup
end HilbertAdjoint

/-! ### 2. $L^2$-product $C_0$-semigroup on `WithLp 2 (X × Y)` -/

section ProdL2

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace StronglyContinuousSemigroup

/-- The **$L^2$-product $C_0$-semigroup** `S.prodL2 T` on `WithLp 2 (X × Y)`, transporting
`S.prod T` along `(WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm`. -/
def prodL2 (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y) :
    StronglyContinuousSemigroup (WithLp 2 (X × Y)) :=
  (S.prod T).similar (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm

theorem prodL2_def (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y) :
    S.prodL2 T = (S.prod T).similar (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm := by
  rw [prodL2]

theorem prodL2_apply_apply (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (t : ℝ≥0) (p : WithLp 2 (X × Y)) :
    (S.prodL2 T) t p = WithLp.toLp 2 (S t p.fst, T t p.snd) := by
  rw [prodL2_def, similar_apply_apply, ContinuousLinearEquiv.symm_symm,
    WithLp.prodContinuousLinearEquiv_apply, prod_apply_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply]; rfl

@[simp, grind =]
theorem prodL2_apply_fst (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    (t : ℝ≥0) (p : WithLp 2 (X × Y)) : ((S.prodL2 T) t p).fst = S t p.fst := by
  rw [S.prodL2_apply_apply T t p, WithLp.toLp_fst]

@[simp, grind =]
theorem prodL2_apply_snd (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    (t : ℝ≥0) (p : WithLp 2 (X × Y)) : ((S.prodL2 T) t p).snd = T t p.snd := by
  rw [S.prodL2_apply_apply T t p, WithLp.toLp_snd]

/-- Real-time operator of `S.prodL2 T` at any `t : ℝ`. -/
theorem prodL2_realOperator (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (t : ℝ) :
    (S.prodL2 T).realOperator t =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm : X × Y →L[ℝ] WithLp 2 (X × Y)).comp
        (((S.realOperator t).prodMap (T.realOperator t)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ X Y : WithLp 2 (X × Y) →L[ℝ] X × Y)) := by
  rw [prodL2_def, similar_realOperator, prod_realOperator, ContinuousLinearEquiv.symm_symm]

@[simp]
theorem prodL2_realOperator_fst (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (t : ℝ) (p : WithLp 2 (X × Y)) :
    ((S.prodL2 T).realOperator t p).fst = S.realOperator t p.fst := by
  rw [realOperator_def, realOperator_def, prodL2_apply_fst]

@[simp]
theorem prodL2_realOperator_snd (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (t : ℝ) (p : WithLp 2 (X × Y)) :
    ((S.prodL2 T).realOperator t p).snd = T.realOperator t p.snd := by
  rw [realOperator_def, realOperator_def, prodL2_apply_snd]

/-- Exact $L^2$ operator-norm bound `‖(S.prodL2 T) t‖ ≤ max ‖S t‖ ‖T t‖`. -/
theorem norm_prodL2_le (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    (t : ℝ≥0) : ‖(S.prodL2 T) t‖ ≤ max ‖S t‖ ‖T t‖ := by
  set C : ℝ := max ‖S t‖ ‖T t‖; have hC : 0 ≤ C := le_max_of_le_left (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun p ↦ ?_
  have h1 : ‖S t p.fst‖ ^ 2 ≤ C ^ 2 * ‖p.fst‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (((S t).le_opNorm p.fst).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
  have h2 : ‖T t p.snd‖ ^ 2 ≤ C ^ 2 * ‖p.snd‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (((T t).le_opNorm p.snd).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
  have hsq : ‖(S.prodL2 T) t p‖ ^ 2 ≤ (C * ‖p‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, prodL2_apply_fst, prodL2_apply_snd, mul_pow,
      WithLp.prod_norm_sq_eq_of_L2, mul_add]; exact add_le_add h1 h2
  nlinarith [norm_nonneg ((S.prodL2 T) t p), mul_nonneg hC (norm_nonneg p)]

/-- Exponential growth bound of `S.prodL2 T`: `(max ω₁ ω₂, max M₁ M₂)`. -/
theorem HasGrowthBound.prodL2 {S : StronglyContinuousSemigroup X}
    {T : StronglyContinuousSemigroup Y} {ω₁ M₁ ω₂ M₂ : ℝ}
    (hS : S.HasGrowthBound ω₁ M₁) (hT : T.HasGrowthBound ω₂ M₂) :
    (S.prodL2 T).HasGrowthBound (max ω₁ ω₂) (max M₁ M₂) :=
  hasGrowthBound_of_bound (hS.one_le.trans (le_max_left M₁ M₂)) fun t ht ↦ by
    rw [realOperator_def]
    exact (S.norm_prodL2_le T t.toNNReal).trans (max_le
      (S.realOperator_def t ▸ (hS.mono (le_max_left ω₁ ω₂) (le_max_left M₁ M₂)).bound t ht)
      (T.realOperator_def t ▸ (hT.mono (le_max_right ω₁ ω₂) (le_max_right M₁ M₂)).bound t ht))

@[simp]
theorem mem_prodL2_domain_iff (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (p : WithLp 2 (X × Y)) :
    p ∈ (S.prodL2 T).domain ↔ p.fst ∈ S.domain ∧ p.snd ∈ T.domain := by
  rw [prodL2_def, mem_similar_domain_iff, ContinuousLinearEquiv.symm_symm,
    WithLp.prodContinuousLinearEquiv_apply, mem_prod_domain_iff]; rfl

/-- The generator domain of `S.prodL2 T` is `(S.domain.prod T.domain)` pulled back to `WithLp 2`. -/
theorem prodL2_domain (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y) :
    (S.prodL2 T).domain =
      (S.domain.prod T.domain).comap (WithLp.linearEquiv 2 ℝ (X × Y)).toLinearMap := by
  ext p; simp [Submodule.mem_prod]

/-- The generator of `S.prodL2 T` acts coordinatewise by `(S.generator, T.generator)`. -/
@[simp]
theorem prodL2_generator_apply (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (p : (S.prodL2 T).generator.domain) :
    (S.prodL2 T).generator p = WithLp.toLp 2
      (S.generator ⟨(p : WithLp 2 (X × Y)).fst, S.generator_domain.symm ▸
        ((S.mem_prodL2_domain_iff T p).mp ((S.prodL2 T).generator_domain ▸ p.property)).1⟩,
      T.generator ⟨(p : WithLp 2 (X × Y)).snd, T.generator_domain.symm ▸
        ((S.mem_prodL2_domain_iff T p).mp ((S.prodL2 T).generator_domain ▸ p.property)).2⟩) := by
  have hp : (p : WithLp 2 (X × Y)) ∈ (S.prodL2 T).domain :=
      (S.prodL2 T).generator_domain ▸ p.property
  have hsim := (S.prod T).similar_generator_apply
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm hp
  have hgen : (S.prodL2 T).generator p =
      ((S.prod T).similar (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm).generator
        ⟨(p : WithLp 2 (X × Y)), by rw [generator_domain]; exact hp⟩ := rfl
  rw [hgen, hsim]
  simp only [ContinuousLinearEquiv.symm_symm, WithLp.prodContinuousLinearEquiv_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply, prod_generator_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd]

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- Direct $L^2$-product of contraction semigroups on `WithLp 2 (X × Y)`. -/
def prodL2 (S : ContractionSemigroup X) (T : ContractionSemigroup Y) :
    ContractionSemigroup (WithLp 2 (X × Y)) where
  toStronglyContinuousSemigroup :=
    S.toStronglyContinuousSemigroup.prodL2 T.toStronglyContinuousSemigroup
  contracting t :=
    (S.toStronglyContinuousSemigroup.norm_prodL2_le T.toStronglyContinuousSemigroup t).trans
      (max_le (S.contracting t) (T.contracting t))

@[simp]
theorem prodL2_toStronglyContinuousSemigroup (S : ContractionSemigroup X)
    (T : ContractionSemigroup Y) :
    (S.prodL2 T).toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.prodL2 T.toStronglyContinuousSemigroup := by rw [prodL2]

@[simp, grind =]
theorem prodL2_apply (S : ContractionSemigroup X) (T : ContractionSemigroup Y) (t : ℝ≥0) :
    (S.prodL2 T) t =
      (S.toStronglyContinuousSemigroup.prodL2 T.toStronglyContinuousSemigroup) t := by
  rw [← toStronglyContinuousSemigroup_apply, prodL2_toStronglyContinuousSemigroup]

end ContractionSemigroup
end ProdL2

section ProdL2Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The Hilbert-space adjoint of `S.prodL2 T` is `S.hilbertAdjoint.prodL2 T.hilbertAdjoint`. -/
@[simp]
theorem StronglyContinuousSemigroup.prodL2_hilbertAdjoint
    (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y) :
    (S.prodL2 T).hilbertAdjoint = S.hilbertAdjoint.prodL2 T.hilbertAdjoint := by
  ext t p; refine ext_inner_right ℝ fun q ↦ ?_
  rw [hilbertAdjoint_apply, ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp [ContinuousLinearMap.adjoint_inner_left]

end ProdL2Hilbert

/-! ### 3. Commuting bounded perturbations -/

section CommutesWith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- A bounded operator `B : X →L[ℝ] X` **commutes with** `S` when `B ∘L S t = S t ∘L B` for all
`t : ℝ≥0`. -/
def CommutesWith (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) : Prop :=
  ∀ t : ℝ≥0, B ∘L S t = S t ∘L B

theorem commutesWith_def (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) :
    S.CommutesWith B = ∀ t : ℝ≥0, B ∘L S t = S t ∘L B := by rw [CommutesWith]

@[simp, grind =]
theorem commutesWith_iff (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) :
    S.CommutesWith B ↔ ∀ t : ℝ≥0, B ∘L S t = S t ∘L B := Iff.rfl

theorem CommutesWith.comp {S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hB : S.CommutesWith B) (t : ℝ≥0) : B ∘L S t = S t ∘L B := hB t

theorem CommutesWith.apply {S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hB : S.CommutesWith B) (t : ℝ≥0) (x : X) : B (S t x) = S t (B x) :=
  DFunLike.congr_fun (hB t) x

theorem CommutesWith.realOperator {S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hB : S.CommutesWith B) (t : ℝ) : B ∘L S.realOperator t = S.realOperator t ∘L B := by
  rw [realOperator_def]; exact hB t.toNNReal

theorem CommutesWith.neg {S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hB : S.CommutesWith B) : S.CommutesWith (-B) := fun t ↦ by ext x; simp [hB.apply t x]

theorem CommutesWith.smul {S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hB : S.CommutesWith B) (r : ℝ) : S.CommutesWith (r • B) := fun t ↦ by
  ext x; simp [hB.apply t x]

/-- If `B` commutes with `S` on a real normed space, `exp (r • B)` commutes with `S t`. -/
theorem CommutesWith.comp_exp {S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hB : S.CommutesWith B) (t : ℝ≥0) (r : ℝ) :
    NormedSpace.exp (r • B) ∘L S t = S t ∘L NormedSpace.exp (r • B) := by
  have hcomm : Commute (r • B) (S t) := (hB.smul r) t
  exact hcomm.exp_left

/-- If `B` commutes with `S` on a real Banach space, `(ofBounded B) s` commutes with `S t`. -/
theorem CommutesWith.comp_ofBounded [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hB : S.CommutesWith B) (s t : ℝ≥0) :
    (ofBounded B) s ∘L S t = S t ∘L (ofBounded B) s := by
  rw [ofBounded_apply]; exact hB.comp_exp t (s : ℝ)

/-- If `B` commutes with `S` on a real Hilbert space, `B†` commutes with `S.hilbertAdjoint`. -/
theorem CommutesWith.hilbertAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : StronglyContinuousSemigroup H} {B : H →L[ℝ] H}
    (hB : S.CommutesWith B) :
    S.hilbertAdjoint.CommutesWith (ContinuousLinearMap.adjoint B) := fun t ↦ by
  rw [S.hilbertAdjoint_apply t, ← ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.adjoint_comp, hB t]

end StronglyContinuousSemigroup
end CommutesWith

section CommPerturb

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

/-- **Commuting bounded perturbation semigroup.** For `S` on a real Banach space `X` and
`B : X →L[ℝ] X` commuting with `S`, defines `t ↦ S t ∘L (ofBounded B) t`. -/
def commPerturb (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) : StronglyContinuousSemigroup X where
  toFun t := (S t).comp ((ofBounded B) t)
  map_zero' := by simp
  map_add' s t := by
    rw [S.map_add, (ofBounded B).map_add, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (S t), ← hB.comp_ofBounded s t,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  continuousAt_zero' x := by
    have h := S.tendsto_realOperator_apply (f := fun t : ℝ≥0 ↦ (t : ℝ))
      (g := fun t : ℝ≥0 ↦ (ofBounded B) t x)
      NNReal.continuous_coe.continuousAt.tendsto ((ofBounded B).continuousAt_zero x).tendsto
    simpa only [ContinuousAt, S.realOperator_coe, NNReal.coe_zero, S.realOperator_zero_apply,
      S.map_zero_apply, (ofBounded B).map_zero_apply, ContinuousLinearMap.comp_apply] using h

theorem commPerturb_def (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) :
    ⇑(S.commPerturb B hB) = fun t ↦ S t ∘L (ofBounded B) t := by rw [commPerturb]; rfl

@[simp, grind =]
theorem commPerturb_apply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) (t : ℝ≥0) :
    (S.commPerturb B hB) t = S t ∘L (ofBounded B) t := by rw [commPerturb]; rfl

/-- Commuted operator formula `(S.commPerturb B hB) t = (ofBounded B) t ∘L S t`. -/
theorem commPerturb_apply_comm (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) (t : ℝ≥0) :
    (S.commPerturb B hB) t = (ofBounded B) t ∘L S t := by
  rw [commPerturb_apply, hB.comp_ofBounded t t]

/-- Real-time operator of `S.commPerturb B hB` at `0 ≤ t`. -/
theorem commPerturb_realOperator_of_nonneg (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) {t : ℝ} (ht : 0 ≤ t) :
    (S.commPerturb B hB).realOperator t = S.realOperator t ∘L NormedSpace.exp (t • B) := by
  rw [realOperator_def, commPerturb_apply, ← realOperator_def, ← realOperator_def,
    ofBounded_realOperator_of_nonneg B ht]

/-- **Improved growth bound under commuting bounded perturbation.** If `S` has growth bound
`(ω, M)` and `B` commutes with `S`, then `S.commPerturb B hB` has growth bound `(ω + ‖B‖, M)`. -/
theorem HasGrowthBound.commPerturb {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {B : X →L[ℝ] X} (hB : S.CommutesWith B) :
    (S.commPerturb B hB).HasGrowthBound (ω + ‖B‖) M := by
  refine hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_
  have hB_bound := (ofBounded_hasGrowthBound B).bound t ht
  rw [one_mul, ofBounded_realOperator_of_nonneg B ht] at hB_bound
  rw [S.commPerturb_realOperator_of_nonneg B hB ht]
  calc ‖S.realOperator t ∘L NormedSpace.exp (t • B)‖
      ≤ ‖S.realOperator t‖ * ‖NormedSpace.exp (t • B)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M * Real.exp (ω * t)) * Real.exp (‖B‖ * t) :=
        mul_le_mul (hb.bound t ht) hB_bound (norm_nonneg _)
          (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _))
    _ = M * Real.exp ((ω + ‖B‖) * t) := by rw [mul_assoc, ← Real.exp_add, add_mul]

private theorem tendsto_commPerturb_exp_term (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (x : X) :
    Tendsto (fun t : ℝ ↦ S.realOperator t ((1 / t) • ((ofBounded B).realOperator t x - x)))
      (𝓝[>] 0) (𝓝 (B x)) := by
  have hB_quot : Tendsto (fun t : ℝ ↦ (1 / t) • ((ofBounded B).realOperator t x - x))
      (𝓝[>] 0) (𝓝 (B x)) := by
    have h := (ofBounded B).generator_tendsto ⟨x, mem_ofBounded_domain B x⟩
    have hval : (ofBounded B).generator
        ⟨x, (ofBounded B).generator_domain.symm ▸ mem_ofBounded_domain B x⟩ = B x :=
      (LinearPMap.congr_fun (ofBounded_generator B) _
        (by rw [LinearMap.toPMap_domain]; exact Submodule.mem_top)).trans rfl
    rwa [hval] at h
  simpa only [id_eq, S.realOperator_zero_apply] using
    S.tendsto_realOperator_apply (tendsto_id.mono_left nhdsWithin_le_nhds) hB_quot

private theorem commPerturb_genQuot_eq (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) (t : ℝ) (x : X) :
    (1 / t) • ((S.commPerturb B hB).realOperator t x - x) =
      S.realOperator t ((1 / t) • ((ofBounded B).realOperator t x - x)) +
        (1 / t) • (S.realOperator t x - x) := by
  rw [realOperator_def, commPerturb_apply, ← realOperator_def, ← realOperator_def,
    ContinuousLinearMap.comp_apply, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

theorem mem_commPerturb_domain_iff (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) (x : X) : x ∈ (S.commPerturb B hB).domain ↔ x ∈ S.domain := by
  rw [mem_domain_iff_tendsto, mem_domain_iff_tendsto]
  have hB_term := tendsto_commPerturb_exp_term S B x
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y - B x, (hy.sub hB_term).congr' (Eventually.of_forall fun t ↦ ?_)⟩,
    fun ⟨y, hy⟩ ↦ ⟨B x + y, (hB_term.add hy).congr' (Eventually.of_forall fun t ↦ ?_)⟩⟩
  · dsimp only; rw [commPerturb_genQuot_eq S B hB t x, add_sub_cancel_left]
  · dsimp only; rw [commPerturb_genQuot_eq S B hB t x]

/-- The generator domain of `S.commPerturb B hB` equals `S.domain`. -/
@[simp]
theorem commPerturb_domain (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) : (S.commPerturb B hB).domain = S.domain :=
  Submodule.ext (S.mem_commPerturb_domain_iff B hB)

/-- Pointwise generator formula:
`(S.commPerturb B hB).generator ⟨x, _⟩ = S.generator ⟨x, _⟩ + B x`. -/
theorem commPerturb_generator_apply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) {x : X} (hx : x ∈ S.domain) :
    (S.commPerturb B hB).generator
        ⟨x, (S.commPerturb B hB).generator_domain.symm ▸
          (S.mem_commPerturb_domain_iff B hB x).mpr hx⟩ =
      S.generator ⟨x, S.generator_domain.symm ▸ hx⟩ + B x := by
  have hxP : x ∈ (S.commPerturb B hB).domain := (S.mem_commPerturb_domain_iff B hB x).mpr hx
  refine (S.commPerturb B hB).generator_eq_of_tendsto hxP ?_
  have hsum := (S.generator_tendsto ⟨x, hx⟩).add (tendsto_commPerturb_exp_term S B x)
  exact hsum.congr' (Eventually.of_forall fun t ↦ by
    dsimp only; rw [commPerturb_genQuot_eq S B hB t x, add_comm])

/-- **Exact generator of a commuting bounded perturbation.** The infinitesimal generator of
`S.commPerturb B hB` is `(B : X →ₗ[ℝ] X) +ᵥ S.generator`. -/
@[simp]
theorem commPerturb_generator (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hB : S.CommutesWith B) :
    (S.commPerturb B hB).generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · rw [(S.commPerturb B hB).generator_domain, LinearPMap.vadd_domain, S.generator_domain,
      S.commPerturb_domain B hB]
  · have hxS : x ∈ S.domain := by simpa [LinearPMap.vadd_domain, S.generator_domain] using hx₂
    change (S.commPerturb B hB).generator ⟨x, hx₁⟩ = ((B : X →ₗ[ℝ] X) +ᵥ S.generator) ⟨x, hx₂⟩
    rw [LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe, add_comm]
    exact S.commPerturb_generator_apply B hB hxS

/-- **Uniqueness of the commuting bounded perturbation semigroup.** Any $C_0$-semigroup `T` on a
real Banach space `X` whose generator is `(B : X →ₗ[ℝ] X) +ᵥ S.generator` with
`S.CommutesWith B` equals `S.commPerturb B hB`. -/
theorem eq_commPerturb_of_generator_eq {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hB : S.CommutesWith B) (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) :
    T = S.commPerturb B hB :=
  eq_of_generator_eq (hgen.trans (S.commPerturb_generator B hB).symm)

/-- **Adjoint compatibility of commuting bounded perturbations.** On a real Hilbert space `H`,
`(S.commPerturb B hB).hilbertAdjoint = S.hilbertAdjoint.commPerturb B† hB.hilbertAdjoint`. -/
theorem commPerturb_hilbertAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (hB : S.CommutesWith B) :
    (S.commPerturb B hB).hilbertAdjoint =
      S.hilbertAdjoint.commPerturb (ContinuousLinearMap.adjoint B) hB.hilbertAdjoint := by
  ext t x
  rw [hilbertAdjoint_apply, commPerturb_apply_comm, commPerturb_apply,
    ContinuousLinearMap.adjoint_comp, ← S.hilbertAdjoint_apply t,
    ← (ofBounded B).hilbertAdjoint_apply t, hilbertAdjoint_ofBounded]

end StronglyContinuousSemigroup
end CommPerturb

/-! ### 4. Scalar $2 \times 2$ block operators on `WithLp 2 (X × X)` -/

section ScalarMatrixProdL2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bounded $2 \times 2$ scalar block operator on `WithLp 2 (X × X)` sending
`(x₁, x₂) ↦ (a₁₁ • x₁ + a₁₂ • x₂, a₂₁ • x₁ + a₂₂ • x₂)`. -/
def scalarMatrixProdL2 (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : WithLp 2 (X × X) →L[ℝ] WithLp 2 (X × X) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm : X × X →L[ℝ] WithLp 2 (X × X)).comp
    ((a₁₁ • WithLp.fstL 2 ℝ X X + a₁₂ • WithLp.sndL 2 ℝ X X).prod
      (a₂₁ • WithLp.fstL 2 ℝ X X + a₂₂ • WithLp.sndL 2 ℝ X X))

theorem scalarMatrixProdL2_apply (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : WithLp 2 (X × X)) :
    scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂ p =
      WithLp.toLp 2 (a₁₁ • p.fst + a₁₂ • p.snd, a₂₁ • p.fst + a₂₂ • p.snd) := by
  simp [scalarMatrixProdL2]

@[simp, grind =]
theorem scalarMatrixProdL2_apply_fst (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : WithLp 2 (X × X)) :
    (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂ p).fst = a₁₁ • p.fst + a₁₂ • p.snd := by
  rw [scalarMatrixProdL2_apply, WithLp.toLp_fst]

@[simp, grind =]
theorem scalarMatrixProdL2_apply_snd (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : WithLp 2 (X × X)) :
    (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂ p).snd = a₂₁ • p.fst + a₂₂ • p.snd := by
  rw [scalarMatrixProdL2_apply, WithLp.toLp_snd]

/-- The Hilbert-space adjoint of `scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂` is its transpose
`scalarMatrixProdL2 a₁₁ a₂₁ a₁₂ a₂₂`. -/
@[simp]
theorem adjoint_scalarMatrixProdL2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    ContinuousLinearMap.adjoint (scalarMatrixProdL2 (X := H) a₁₁ a₁₂ a₂₁ a₂₂) =
      scalarMatrixProdL2 a₁₁ a₂₁ a₁₂ a₂₂ := by
  ext p; refine ext_inner_right ℝ fun q ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, scalarMatrixProdL2_apply_fst,
    scalarMatrixProdL2_apply_snd, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Any diagonal $L^2$-product semigroup `S.prodL2 S` commutes automatically with every $2 \times 2$
scalar block operator `scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂`. -/
theorem StronglyContinuousSemigroup.prodL2_commutesWith_scalarMatrixProdL2
    (S : StronglyContinuousSemigroup X) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    (S.prodL2 S).CommutesWith (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂) := fun t ↦ by
  ext p : 1; apply (WithLp.equiv 2 (X × X)).injective; refine Prod.ext ?_ ?_
  · change (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂ ((S.prodL2 S) t p)).fst =
      ((S.prodL2 S) t (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂ p)).fst; simp [map_smul]
  · change (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂ ((S.prodL2 S) t p)).snd =
      ((S.prodL2 S) t (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂ p)).snd; simp [map_smul]

/-- Adjoint of the $2 \times 2$ scalar block perturbation of `S.prodL2 S` on a real Hilbert
space. -/
theorem StronglyContinuousSemigroup.commPerturb_prodL2_scalarMatrix_hilbertAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    ((S.prodL2 S).commPerturb (scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂)
      (S.prodL2_commutesWith_scalarMatrixProdL2 a₁₁ a₁₂ a₂₁ a₂₂)).hilbertAdjoint =
      (S.hilbertAdjoint.prodL2 S.hilbertAdjoint).commPerturb
        (scalarMatrixProdL2 a₁₁ a₂₁ a₁₂ a₂₂)
        (S.hilbertAdjoint.prodL2_commutesWith_scalarMatrixProdL2 a₁₁ a₂₁ a₁₂ a₂₂) := by
  ext t p
  rw [commPerturb_hilbertAdjoint, commPerturb_apply, commPerturb_apply, prodL2_hilbertAdjoint,
    adjoint_scalarMatrixProdL2]

end ScalarMatrixProdL2

/-! ### 5. Nontrivial commuting and non-commuting witnesses -/

section Witnesses

private theorem exp_smul_of_sq_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E} (hB : B * B = 0) (t : ℝ) :
    NormedSpace.exp (t • B) = 1 + t • B := by
  have hpow : ∀ n : ℕ, 2 ≤ n → (t • B) ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, smul_mul_smul_comm, hB, smul_zero, zero_mul]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
    rw [hpow n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn)), smul_zero]]
  simp [Finset.sum_range_succ, pow_zero, pow_one]

private theorem exp_smul_of_isIdempotentElem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : P * P = P) (t : ℝ) :
    NormedSpace.exp (t • P) = 1 + (Real.exp t - 1) • P := by
  have hPpow : ∀ n : ℕ, P ^ (n + 1) = P := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ, ih, hP]
  have hsum_scalar : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n)) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t)
  have hsum_tail : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℝ)⁻¹ * t ^ (n + 1)))
      (Real.exp t - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hsum_scalar
  have hsum_op_tail : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℝ)⁻¹ • (t • P) ^ (n + 1)))
      (NormedSpace.exp (t • P) - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • P))
  exact eq_add_of_sub_eq' <| hsum_op_tail.unique <|
    (hsum_tail.smul_const P).congr_fun fun n ↦ by rw [smul_pow, hPpow n, smul_smul]

private theorem withLp_clm_ext {A B : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)}
    (h₁ : ∀ p, (A p).fst = (B p).fst) (h₂ : ∀ p, (A p).snd = (B p).snd) : A = B := by
  ext p : 1; exact (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext (h₁ p) (h₂ p))

/-- **Nontrivial commuting perturbation witness on `WithLp 2 (ℝ × ℝ)`.** Taking
`S = ofBounded (id ℝ ℝ)` and `B = scalarMatrixProdL2 0 1 0 0`, `(S.prodL2 S).CommutesWith B`
holds, `T = (S.prodL2 S).commPerturb B hB` differs from `S.prodL2 S` and from `T.hilbertAdjoint`,
and `T 1 (0, 1) = (e, e)` while `T.hilbertAdjoint 1 (1, 0) = (e, e)`. -/
theorem exists_commPerturb_witness_withLp :
    let S := StronglyContinuousSemigroup.ofBounded (ContinuousLinearMap.id ℝ ℝ)
    let B : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := scalarMatrixProdL2 0 1 0 0
    let hB := S.prodL2_commutesWith_scalarMatrixProdL2 0 1 0 0
    let T := (S.prodL2 S).commPerturb B hB
    B ≠ 0 ∧ T ≠ S.prodL2 S ∧ T.hilbertAdjoint ≠ T ∧
      T 1 (WithLp.toLp 2 (0, 1)) = WithLp.toLp 2 (Real.exp 1, Real.exp 1) ∧
      T.hilbertAdjoint 1 (WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (Real.exp 1, Real.exp 1) := by
  intro S B hB T
  have hBsq : B * B = 0 := withLp_clm_ext (fun _ ↦ by simp [B, ContinuousLinearMap.mul_def])
    (fun _ ↦ by simp [B, ContinuousLinearMap.mul_def])
  have hBstar_sq : ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint B = 0 := by
    rw [adjoint_scalarMatrixProdL2]
    exact withLp_clm_ext (fun _ ↦ by simp [ContinuousLinearMap.mul_def])
      (fun _ ↦ by simp [ContinuousLinearMap.mul_def])
  have hS1 (x : ℝ) : S 1 x = Real.exp 1 * x := by
    have hid : (ContinuousLinearMap.id ℝ ℝ) * (ContinuousLinearMap.id ℝ ℝ) =
        ContinuousLinearMap.id ℝ ℝ := by simp [ContinuousLinearMap.mul_def]
    simpa [S, StronglyContinuousSemigroup.ofBounded_apply, sub_mul] using
      congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f x) (exp_smul_of_isIdempotentElem hid 1)
  have hSadj1 (x : ℝ) : ContinuousLinearMap.adjoint (S 1) x = Real.exp 1 * x := by
    rw [← S.hilbertAdjoint_apply 1]
    change (StronglyContinuousSemigroup.ofBounded (ContinuousLinearMap.id ℝ ℝ)).hilbertAdjoint
      1 x = Real.exp 1 * x
    rw [StronglyContinuousSemigroup.hilbertAdjoint_ofBounded, ContinuousLinearMap.adjoint_id]
    exact hS1 x
  have hexpB : (StronglyContinuousSemigroup.ofBounded B) 1 = 1 + (1 : ℝ) • B := by
    rw [StronglyContinuousSemigroup.ofBounded_apply, NNReal.coe_one, exp_smul_of_sq_eq_zero hBsq 1]
  have hexpBstar : (StronglyContinuousSemigroup.ofBounded (ContinuousLinearMap.adjoint B)) 1 =
      1 + (1 : ℝ) • ContinuousLinearMap.adjoint B := by
    rw [StronglyContinuousSemigroup.ofBounded_apply, NNReal.coe_one,
      exp_smul_of_sq_eq_zero hBstar_sq 1]
  have hT1 : T 1 (WithLp.toLp 2 (0, 1)) = WithLp.toLp 2 (Real.exp 1, Real.exp 1) :=
    (WithLp.equiv 2 (ℝ × ℝ)).injective <| Prod.ext
      (show (T 1 (WithLp.toLp 2 (0, 1))).fst = Real.exp 1 by simp [T, hexpB, B, hS1])
      (show (T 1 (WithLp.toLp 2 (0, 1))).snd = Real.exp 1 by simp [T, hexpB, B, hS1])
  have hTadj1 :
      T.hilbertAdjoint 1 (WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (Real.exp 1, Real.exp 1) := by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective; refine Prod.ext ?_ ?_
    · change (T.hilbertAdjoint 1 (WithLp.toLp 2 (1, 0))).fst = Real.exp 1
      rw [StronglyContinuousSemigroup.commPerturb_hilbertAdjoint,
        StronglyContinuousSemigroup.commPerturb_apply, ContinuousLinearMap.comp_apply, hexpBstar,
        StronglyContinuousSemigroup.prodL2_hilbertAdjoint,
        StronglyContinuousSemigroup.prodL2_apply_fst]; simp [B, hSadj1]
    · change (T.hilbertAdjoint 1 (WithLp.toLp 2 (1, 0))).snd = Real.exp 1
      rw [StronglyContinuousSemigroup.commPerturb_hilbertAdjoint,
        StronglyContinuousSemigroup.commPerturb_apply, ContinuousLinearMap.comp_apply, hexpBstar,
        StronglyContinuousSemigroup.prodL2_hilbertAdjoint,
        StronglyContinuousSemigroup.prodL2_apply_snd]; simp [B, hSadj1]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, hT1, hTadj1⟩
  · have h1 := congrArg (fun f : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) ↦
      (f (WithLp.toLp 2 (0, 1))).fst) h0; simp [B] at h1
  · have h1 := congrArg (fun U : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)) ↦
      (U 1 (WithLp.toLp 2 (0, 1))).fst) h0
    rw [hT1, WithLp.toLp_fst, StronglyContinuousSemigroup.prodL2_apply_fst,
      WithLp.toLp_fst, map_zero] at h1; exact (Real.exp_pos 1).ne' h1
  · have h1 := congrArg (fun U : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)) ↦
      (U 1 (WithLp.toLp 2 (1, 0))).snd) h0
    rw [hTadj1, WithLp.toLp_snd] at h1
    have h2 : (T 1 (WithLp.toLp 2 (1, 0))).snd = 0 := by simp [T, hexpB, B]
    rw [h2] at h1; exact (Real.exp_pos 1).ne' h1

/-- **Sharpness witness for the commutation hypothesis on `WithLp 2 (ℝ × ℝ)`.** For the
non-commuting operators `A = scalarMatrixProdL2 1 0 0 0` and `B = scalarMatrixProdL2 0 1 0 0`,
`(ofBounded A).CommutesWith B` fails and `exp (1 • (A + B)) ≠ exp (1 • A) ∘L exp (1 • B)`. -/
theorem exists_noncommuting_exp_ne_comp_withLp :
    let A : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := scalarMatrixProdL2 1 0 0 0
    let B : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := scalarMatrixProdL2 0 1 0 0
    ¬ (StronglyContinuousSemigroup.ofBounded A).CommutesWith B ∧
      NormedSpace.exp ((1 : ℝ) • (A + B)) ≠
        NormedSpace.exp ((1 : ℝ) • A) ∘L NormedSpace.exp ((1 : ℝ) • B) := by
  intro A B
  have hAsq : A * A = A := withLp_clm_ext (fun _ ↦ by simp [A, ContinuousLinearMap.mul_def])
    (fun _ ↦ by simp [A, ContinuousLinearMap.mul_def])
  have hBsq : B * B = 0 := withLp_clm_ext (fun _ ↦ by simp [B, ContinuousLinearMap.mul_def])
    (fun _ ↦ by simp [B, ContinuousLinearMap.mul_def])
  have hABsq : (A + B) * (A + B) = A + B := withLp_clm_ext
    (fun _ ↦ by simp [A, B, ContinuousLinearMap.mul_def])
    (fun _ ↦ by simp [A, B, ContinuousLinearMap.mul_def])
  have hAexp := exp_smul_of_isIdempotentElem hAsq 1
  have hBexp := exp_smul_of_sq_eq_zero hBsq 1
  have hABexp := exp_smul_of_isIdempotentElem hABsq 1
  refine ⟨fun hcomm ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := congrArg (fun f : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) ↦
      (f (WithLp.toLp 2 (0, 1))).fst) (hcomm 1)
    simp only [ContinuousLinearMap.comp_apply, StronglyContinuousSemigroup.ofBounded_apply,
      NNReal.coe_one, hAexp] at h1
    have hlt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    simp [A, B] at h1; linarith
  · have h1 := congrArg (fun f : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) ↦
      (f (WithLp.toLp 2 (0, 1))).fst) heq
    rw [hABexp, hAexp, hBexp] at h1; simp [A, B] at h1

end Witnesses
end TauCeti.Semigroups
end
