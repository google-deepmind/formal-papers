/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Spectral

import PaperLib.Analysis.UnboundedOperator.Multiplication
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Inverse Cayley Transform and Self-Adjoint Extensions of Symmetric Operators

This module constructs the inverse Cayley transform `LinearPMap.ofCayley` reconstructing an
unbounded partial linear map `i (1 + U) (1 - U)⁻¹` from `U : H →L[ℂ] H` with `ker(1 - U) = ⊥`,
proves its symmetry, self-adjointness, injectivity, extension criterion, and round-trip identity
with `LinearPMap.cayley`, and shows via rank-one unitary twists that any densely defined operator
admitting a self-adjoint extension and having `K_+(T) ≠ ⊥` admits infinitely many self-adjoint
extensions.

## Main declarations

* `LinearPMap.cayleyGraph`, `LinearPMap.ofCayley`, `LinearPMap.mem_ofCayley_domain_iff`,
  `LinearPMap.ofCayley_apply_sub`, `LinearPMap.ofCayley_add_I_smul_sub`,
  `LinearPMap.ofCayley_sub_I_smul_sub`: inverse Cayley graph, partial linear map, and shift API.
* `LinearPMap.isFormalAdjoint_ofCayley`, `LinearPMap.dense_ofCayley_domain`,
  `LinearPMap.isSelfAdjoint_ofCayley`, `LinearPMap.isSelfAdjoint_ofCayley_of_mem_unitary`,
  `LinearPMap.ofCayley_eq_iff`, `LinearPMap.ofCayley_injective`, `LinearPMap.le_ofCayley_iff`,
  `LinearPMap.isometry_cayley`, `LinearPMap.ofCayley_cayley_of_mem_resolventSet`,
  `LinearPMap.ofCayley_cayley`: symmetry, self-adjointness, injectivity, and Cayley round-trip.
* `LinearPMap.infinite_selfAdjointExtensions_of_deficiencyPlus_ne_bot`,
  `LinearPMap.infinite_selfAdjointExtensions_of_deficiencyIndexPlus_pos`,
  `LinearPMap.not_hasUniqueSelfAdjointExtension_of_deficiencyPlus_ne_bot`,
  `LinearPMap.not_hasUniqueSelfAdjointExtension_of_deficiencyIndexPlus_pos`,
  `LinearPMap.not_isEssentiallySelfAdjoint_of_deficiencyPlus_ne_bot`,
  `LinearPMap.not_isEssentiallySelfAdjoint_of_deficiencyIndexPlus_pos`,
  `LinearPMap.exists_infinite_selfAdjointExtensions_l2`: infinitely many self-adjoint extensions
  from nontrivial positive deficiency subspace, non-uniqueness, and witness on `ℓ²(ℕ)`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I–II*, Academic Press (1975–80).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Ch. 13.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Section 8.2.
* Kejun Liu, *Metric completion of the Bender--Brody--Müller Hamiltonian: dilation spectrum and
  missing eigenstates*, arXiv:2607.19067 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex
open scoped InnerProductSpace LinearPMap ComplexConjugate

namespace LinearPMap

/-! ### Inverse Cayley transform -/

section InverseCayleyAlgebraic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inverse Cayley graph `{(x - U x, i (x + U x)) | x : H}` of `U : H →L[ℂ] H`. -/
def cayleyGraph (U : H →L[ℂ] H) : Submodule ℂ (H × H) :=
  LinearMap.range ((LinearMap.id - U.toLinearMap).prod (I • (LinearMap.id + U.toLinearMap)))

/-- Definitional expansion of `LinearPMap.cayleyGraph`. -/
theorem cayleyGraph_def (U : H →L[ℂ] H) :
    cayleyGraph U = LinearMap.range ((LinearMap.id - U.toLinearMap).prod
      (I • (LinearMap.id + U.toLinearMap))) := by rfl

@[simp, grind =]
theorem mem_cayleyGraph_iff (U : H →L[ℂ] H) (p : H × H) :
    p ∈ cayleyGraph U ↔ ∃ x : H, (x - U x, I • (x + U x)) = p := by rfl

private lemma cayleyGraph_singleValued {U : H →L[ℂ] H} (h1 : ∀ x : H, U x = x → x = 0) :
    ∀ (p : H × H) (_hp : p ∈ cayleyGraph U) (_hp' : p.1 = 0), p.2 = 0 := by
  rintro ⟨a, b⟩ hp (rfl : a = 0)
  obtain ⟨x, hx⟩ := (mem_cayleyGraph_iff U (0, b)).mp hp
  have hx0 : x = 0 := h1 x (sub_eq_zero.mp (congrArg Prod.fst hx)).symm
  have hx2 : I • (x + U x) = b := congrArg Prod.snd hx
  rw [← hx2, hx0, U.map_zero, add_zero, smul_zero]

/-- The **inverse Cayley transform** `i (1 + U) (1 - U)⁻¹` of a continuous linear operator
`U : H →L[ℂ] H` for which `1` is not an eigenvalue (`∀ x, U x = x → x = 0`). -/
def ofCayley (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) : H →ₗ.[ℂ] H where
  domain := (cayleyGraph U).map (LinearMap.fst ℂ H H)
  toFun := (cayleyGraph U).toLinearPMapAux (cayleyGraph_singleValued h1)

/-- `LinearPMap.ofCayley` agrees with `(cayleyGraph U).toLinearPMap`. -/
theorem ofCayley_def (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) :
    ofCayley U h1 = (cayleyGraph U).toLinearPMap :=
  LinearPMap.ext rfl fun x _ hx' ↦
    ((cayleyGraph U).toLinearPMap_apply_aux (cayleyGraph_singleValued h1) ⟨x, hx'⟩).symm

/-- The graph of `LinearPMap.ofCayley U h1` is `LinearPMap.cayleyGraph U`. -/
@[simp]
theorem graph_ofCayley (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) :
    (ofCayley U h1).graph = cayleyGraph U := by
  rw [ofCayley_def, Submodule.toLinearPMap_graph_eq _ (cayleyGraph_singleValued h1)]

@[simp, grind =]
theorem mem_ofCayley_domain_iff (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) (y : H) :
    y ∈ (ofCayley U h1).domain ↔ ∃ x : H, x - U x = y := by
  change y ∈ (cayleyGraph U).map (LinearMap.fst ℂ H H) ↔ _
  simp only [Submodule.mem_map, mem_cayleyGraph_iff, LinearMap.fst_apply, Prod.exists]
  exact ⟨fun ⟨a, _, ⟨x, hx⟩, hay⟩ ↦ ⟨x, (congrArg Prod.fst hx).trans hay⟩,
    fun ⟨x, hx⟩ ↦ ⟨x - U x, I • (x + U x), ⟨x, rfl⟩, hx⟩⟩

/-- Every vector of the form `x - U x` belongs to `(ofCayley U h1).domain`. -/
theorem sub_mem_ofCayley_domain (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) (x : H) :
    x - U x ∈ (ofCayley U h1).domain := (mem_ofCayley_domain_iff U h1 _).mpr ⟨x, rfl⟩

@[simp]
theorem ofCayley_apply_sub (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) (x : H)
    (hx : x - U x ∈ (ofCayley U h1).domain := sub_mem_ofCayley_domain U h1 x) :
    ofCayley U h1 ⟨x - U x, hx⟩ = I • (x + U x) := by
  have hmem1 := (ofCayley U h1).mem_graph ⟨x - U x, hx⟩
  have hmem2 : (x - U x, I • (x + U x)) ∈ (ofCayley U h1).graph := by
    rw [graph_ofCayley, mem_cayleyGraph_iff]; exact ⟨x, rfl⟩
  exact sub_eq_zero.mp ((ofCayley U h1).graph_fst_eq_zero_snd
    ((ofCayley U h1).graph.sub_mem hmem1 hmem2) (sub_self _))

/-- Evaluating `(ofCayley U h1 + i I)` on `x - U x` yields `2 i x`. -/
theorem ofCayley_add_I_smul_sub (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) (x : H)
    (hx : x - U x ∈ (ofCayley U h1).domain := sub_mem_ofCayley_domain U h1 x) :
    ofCayley U h1 ⟨x - U x, hx⟩ + I • (x - U x) = (2 * I) • x := by
  rw [ofCayley_apply_sub]; module

/-- Evaluating `(ofCayley U h1 - i I)` on `x - U x` yields `2 i U x`. -/
theorem ofCayley_sub_I_smul_sub (U : H →L[ℂ] H) (h1 : ∀ x : H, U x = x → x = 0) (x : H)
    (hx : x - U x ∈ (ofCayley U h1).domain := sub_mem_ofCayley_domain U h1 x) :
    ofCayley U h1 ⟨x - U x, hx⟩ - I • (x - U x) = (2 * I) • U x := by
  rw [ofCayley_apply_sub]; module

/-- If `U` is isometric, then `ofCayley U h1` is symmetric (`IsFormalAdjoint`). -/
theorem isFormalAdjoint_ofCayley {U : H →L[ℂ] H} (h1 : ∀ x : H, U x = x → x = 0)
    (hiso : Isometry U) : (ofCayley U h1).IsFormalAdjoint (ofCayley U h1) := by
  let Uli : H →ₗᵢ[ℂ] H :=
    { toLinearMap := U.toLinearMap
      norm_map' := fun x ↦ by
        change ‖U x‖ = ‖x‖; simpa only [dist_zero_right, U.map_zero] using hiso.dist_eq x 0 }
  have hinner : ∀ x y : H, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := Uli.inner_map_map
  intro a b
  obtain ⟨x, hx⟩ := (mem_ofCayley_domain_iff U h1 (a : H)).mp a.property
  obtain ⟨y, hy⟩ := (mem_ofCayley_domain_iff U h1 (b : H)).mp b.property
  have ha : a = ⟨x - U x, sub_mem_ofCayley_domain U h1 x⟩ := Subtype.ext hx.symm
  have hb : b = ⟨y - U y, sub_mem_ofCayley_domain U h1 y⟩ := Subtype.ext hy.symm
  rw [ha, hb, ofCayley_apply_sub, ofCayley_apply_sub]
  change ⟪I • (x + U x), y - U y⟫_ℂ = ⟪x - U x, I • (y + U y)⟫_ℂ
  simp only [inner_smul_left, inner_smul_right, Complex.conj_I, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hinner]
  ring

/-- The inverse Cayley transform is injective: `ofCayley U₁ h₁ = ofCayley U₂ h₂` iff `U₁ = U₂`. -/
@[simp]
theorem ofCayley_eq_iff {U₁ U₂ : H →L[ℂ] H} (h₁ : ∀ x : H, U₁ x = x → x = 0)
    (h₂ : ∀ x : H, U₂ x = x → x = 0) : ofCayley U₁ h₁ = ofCayley U₂ h₂ ↔ U₁ = U₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact eq_of_eq_graph (by simp)⟩
  have hgr : cayleyGraph U₁ = cayleyGraph U₂ := by
    rw [← graph_ofCayley U₁ h₁, ← graph_ofCayley U₂ h₂, h]
  ext x
  obtain ⟨x', hx'⟩ := (mem_cayleyGraph_iff U₂ _).mp
    (hgr ▸ (mem_cayleyGraph_iff U₁ _).mpr ⟨x, rfl⟩)
  have hsub : x' - U₂ x' = x - U₁ x := congrArg Prod.fst hx'
  have hadd : x' + U₂ x' = x + U₁ x :=
    smul_right_injective H Complex.I_ne_zero (congrArg Prod.snd hx')
  have hx_eq : x' = x := smul_right_injective H (two_ne_zero : (2 : ℂ) ≠ 0) (by
    calc (2 : ℂ) • x' = (x' - U₂ x') + (x' + U₂ x') := by module
      _ = (x - U₁ x) + (x + U₁ x) := by rw [hsub, hadd]
      _ = (2 : ℂ) • x := by module)
  rw [hx_eq] at hadd; exact add_left_cancel hadd.symm

/-- Injectivity of `LinearPMap.ofCayley`. -/
theorem ofCayley_injective {U₁ U₂ : H →L[ℂ] H} {h₁ : ∀ x : H, U₁ x = x → x = 0}
    {h₂ : ∀ x : H, U₂ x = x → x = 0} (h : ofCayley U₁ h₁ = ofCayley U₂ h₂) : U₁ = U₂ :=
  (ofCayley_eq_iff h₁ h₂).mp h

/-- **Cayley extension criterion.** A partial linear map `T` is extended by `ofCayley U h1` iff
`U (-i y - T y) = i y - T y` for every `y ∈ dom(T)`. -/
theorem le_ofCayley_iff {T : H →ₗ.[ℂ] H} {U : H →L[ℂ] H} (h1 : ∀ x : H, U x = x → x = 0) :
    T ≤ ofCayley U h1 ↔ ∀ y : T.domain, U (-I • (y : H) - T y) = I • (y : H) - T y := by
  constructor
  · intro hle y
    obtain ⟨x, hx⟩ := (mem_cayleyGraph_iff U _).mp
      (graph_ofCayley U h1 ▸ T.le_graph_iff.mpr hle (T.mem_graph y))
    have hy1 : (y : H) = x - U x := (congrArg Prod.fst hx).symm
    have hy2 : T y = I • (x + U x) := (congrArg Prod.snd hx).symm
    have harg : -I • (y : H) - T y = (-(2 * I)) • x := by rw [hy1, hy2]; module
    have hrhs : I • (y : H) - T y = (-(2 * I)) • U x := by rw [hy1, hy2]; module
    rw [harg, U.map_smul, hrhs]
  · intro hU; rw [← T.le_graph_iff, graph_ofCayley]
    rintro ⟨p₁, p₂⟩ hp; obtain ⟨y, rfl, rfl⟩ := T.mem_graph_iff.mp hp
    refine (mem_cayleyGraph_iff U _).mpr ⟨(I / 2) • (-I • (y : H) - T y), ?_⟩
    rw [U.map_smul, hU y, Prod.mk.injEq]
    constructor <;> match_scalars <;> first | ring1 | linear_combination -I_sq

/-- Round-trip recovery of any partial linear map `A` with `-i ∈ A.continuousResolventSet` from
its Cayley transform `A.cayley`. -/
theorem ofCayley_cayley_of_mem_resolventSet {A : H →ₗ.[ℂ] H} (hm : -I ∈ A.continuousResolventSet)
    (h1 : ∀ x : H, A.cayley x = x → x = 0 := fun _ ↦ (cayley_apply_eq_self_iff hm).mp) :
    ofCayley A.cayley h1 = A := by
  apply eq_of_eq_graph; ext p
  rw [graph_ofCayley, mem_cayleyGraph_iff, mem_graph_iff_exists_cayley hm]

end InverseCayleyAlgebraic

section InverseCayleyHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma two_mul_I_ne_zero : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero

private lemma dense_domain_of_surjective_add_I (B : H →ₗ.[ℂ] H) (hsym : B.IsFormalAdjoint B)
    (hplus : ∀ φ : H, ∃ ψ : B.domain, B ψ + Complex.I • (ψ : H) = φ) :
    Dense (B.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨ψ, hψ⟩ := hplus w
  have him := congrArg RCLike.im (Submodule.inner_right_of_mem_orthogonal ψ.property hw)
  rw [← hψ, inner_add_right, inner_smul_right, _root_.map_add, hsym.im_inner_self_apply ψ,
    zero_add, _root_.map_zero] at him
  have hre : RCLike.re (inner ℂ (ψ : H) (ψ : H)) = 0 := by
    simpa [RCLike.im_eq_complex_im, RCLike.re_eq_complex_re, Complex.mul_im] using him
  rw [inner_self_eq_norm_sq] at hre
  have hψ0 : ψ = 0 := Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hre))
  simpa [hψ0] using hψ.symm

/-- If `U` is isometric on a Hilbert space and `ker(1 - U) = ⊥`, then `ofCayley U h1` is densely
defined. -/
theorem dense_ofCayley_domain {U : H →L[ℂ] H} (h1 : ∀ x : H, U x = x → x = 0)
    (hiso : Isometry U) : Dense ((ofCayley U h1).domain : Set H) := by
  refine dense_domain_of_surjective_add_I (ofCayley U h1) (isFormalAdjoint_ofCayley h1 hiso)
    fun φ ↦ ⟨⟨(2 * I)⁻¹ • φ - U ((2 * I)⁻¹ • φ), sub_mem_ofCayley_domain U h1 _⟩, ?_⟩
  rw [ofCayley_add_I_smul_sub, smul_smul, mul_inv_cancel₀ two_mul_I_ne_zero, one_smul]

/-- **Self-adjointness of the inverse Cayley transform.** If `U : H →L[ℂ] H` is a surjective
isometry on a complex Hilbert space and `ker(1 - U) = ⊥`, then `ofCayley U h1` is self-adjoint. -/
theorem isSelfAdjoint_ofCayley {U : H →L[ℂ] H} (h1 : ∀ x : H, U x = x → x = 0)
    (hiso : Isometry U) (hsurj : Function.Surjective U) : IsSelfAdjoint (ofCayley U h1) := by
  refine isSelfAdjoint_of_surjective_addSub (ofCayley U h1) (isFormalAdjoint_ofCayley h1 hiso)
    (fun φ ↦ ⟨⟨(2 * I)⁻¹ • φ - U ((2 * I)⁻¹ • φ), sub_mem_ofCayley_domain U h1 _⟩, ?_⟩)
    (fun φ ↦ ?_)
  · rw [ofCayley_add_I_smul_sub, smul_smul, mul_inv_cancel₀ two_mul_I_ne_zero, one_smul]
  · obtain ⟨x, hx⟩ := hsurj ((2 * I)⁻¹ • φ)
    exact ⟨⟨x - U x, sub_mem_ofCayley_domain U h1 x⟩, by
      rw [ofCayley_sub_I_smul_sub, hx, smul_smul, mul_inv_cancel₀ two_mul_I_ne_zero, one_smul]⟩

/-- If `U ∈ unitary (H →L[ℂ] H)` and `ker(1 - U) = ⊥`, then `ofCayley U h1` is self-adjoint. -/
theorem isSelfAdjoint_ofCayley_of_mem_unitary {U : H →L[ℂ] H} (h1 : ∀ x : H, U x = x → x = 0)
    (hU : U ∈ unitary (H →L[ℂ] H)) : IsSelfAdjoint (ofCayley U h1) :=
  let e : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨U, hU⟩
  isSelfAdjoint_ofCayley h1 (AddMonoidHomClass.isometry_of_norm U e.norm_map)
    (fun y ↦ ⟨e.symm y, e.apply_symm_apply y⟩)

/-- The Cayley transform of a self-adjoint operator on a complex Hilbert space is an isometry. -/
theorem isometry_cayley {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) : Isometry A.cayley :=
  AddMonoidHomClass.isometry_of_norm A.cayley hA.norm_cayley_apply

/-- **Cayley round-trip identity.** Every self-adjoint partial linear map `A` on a complex Hilbert
space is recovered from its Cayley transform via `ofCayley A.cayley _ = A`. -/
@[simp]
theorem ofCayley_cayley {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (h1 : ∀ x : H, A.cayley x = x → x = 0 :=
      fun _ ↦ (cayley_apply_eq_self_iff hA.neg_I_mem_continuousResolventSet).mp) :
    ofCayley A.cayley h1 = A :=
  ofCayley_cayley_of_mem_resolventSet hA.neg_I_mem_continuousResolventSet h1

end InverseCayleyHilbert

/-! ### Rank-one unitary twists and infinitely many self-adjoint extensions -/

section RankOneUnitaryTwist

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def rankOneUnitary (u : H) (ζ : ℂ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H + ((ζ - 1) • innerSL ℂ u).smulRight u

private lemma rankOneUnitary_apply (u : H) (ζ : ℂ) (x : H) :
    rankOneUnitary u ζ x = x + ((ζ - 1) * ⟪u, x⟫_ℂ) • u := by
  simp [rankOneUnitary, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private lemma inner_self_one {u : H} (hu : ‖u‖ = 1) : ⟪u, u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]; simp

private lemma conj_mul_self_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : conj ζ * ζ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, ofReal_one]

private lemma rankOneUnitary_comp_conj {u : H} (hu : ‖u‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : H) :
    rankOneUnitary u (conj ζ) (rankOneUnitary u ζ x) = x := by
  rw [rankOneUnitary_apply, rankOneUnitary_apply, inner_add_right, inner_smul_right,
    inner_self_one hu, mul_one, add_assoc, ← add_smul]
  have hc : (ζ - 1) * ⟪u, x⟫_ℂ + (conj ζ - 1) * (⟪u, x⟫_ℂ + (ζ - 1) * ⟪u, x⟫_ℂ) = 0 := by
    linear_combination ⟪u, x⟫_ℂ * conj_mul_self_one hζ
  rw [hc, zero_smul, add_zero]

private lemma rankOneUnitary_surjective {u : H} (hu : ‖u‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Function.Surjective (rankOneUnitary u ζ) := fun y ↦ by
  have hζ' : ‖conj ζ‖ = 1 := by rw [Complex.norm_conj, hζ]
  exact ⟨rankOneUnitary u (conj ζ) y, by
    simpa only [Complex.conj_conj] using rankOneUnitary_comp_conj hu hζ' y⟩

private lemma rankOneUnitary_isometry {u : H} (hu : ‖u‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Isometry (rankOneUnitary u ζ) := by
  refine AddMonoidHomClass.isometry_of_norm (rankOneUnitary u ζ) fun x ↦ ?_
  have hinner : ⟪rankOneUnitary u ζ x, rankOneUnitary u ζ x⟫_ℂ = ⟪x, x⟫_ℂ := by
    simp only [rankOneUnitary_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_self_one hu, ← inner_conj_symm x u, _root_.map_mul, _root_.map_sub,
      _root_.map_one]
    linear_combination (conj ⟪u, x⟫_ℂ * ⟪u, x⟫_ℂ) * conj_mul_self_one hζ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner)

private def cayleyTwist (A₀ : H →ₗ.[ℂ] H) (u : H) (ζ : ℂ) : H →L[ℂ] H :=
  A₀.cayley.comp (rankOneUnitary u ζ)

private lemma cayleyTwist_apply (A₀ : H →ₗ.[ℂ] H) (u : H) (ζ : ℂ) (x : H) :
    cayleyTwist A₀ u ζ x = A₀.cayley x + ((ζ - 1) * ⟪u, x⟫_ℂ) • A₀.cayley u := by
  simp [cayleyTwist, rankOneUnitary_apply]

variable [CompleteSpace H]

private lemma cayleyTwist_injective {A₀ : H →ₗ.[ℂ] H} (hA₀ : IsSelfAdjoint A₀)
    {u : H} (hu : ‖u‖ = 1) : Function.Injective (cayleyTwist A₀ u) := fun ζ₁ ζ₂ hEq ↦ by
  have eval_u := congrArg (fun L : H →L[ℂ] H ↦ L u) hEq
  simp only [cayleyTwist_apply, inner_self_one hu, mul_one] at eval_u
  have hdiff : (ζ₁ - ζ₂) • A₀.cayley u = 0 := by
    rw [← sub_eq_zero] at eval_u; rw [← eval_u]; module
  have hcu : A₀.cayley u ≠ 0 := fun h0 ↦ by
    have h1 := hA₀.norm_cayley_apply u; rw [h0, norm_zero, hu] at h1; norm_num at h1
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hcu)

private lemma cayleyTwist_bad_subsingleton {A₀ : H →ₗ.[ℂ] H} (hA₀ : IsSelfAdjoint A₀) (u : H)
    {ζ₁ ζ₂ : ℂ} {x₁ x₂ : H} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hfix₁ : cayleyTwist A₀ u ζ₁ x₁ = x₁) (hfix₂ : cayleyTwist A₀ u ζ₂ x₂ = x₂) : ζ₁ = ζ₂ := by
  have hm : -I ∈ A₀.continuousResolventSet := hA₀.neg_I_mem_continuousResolventSet
  let c₁ : ℂ := (ζ₁ - 1) * ⟪u, x₁⟫_ℂ
  let c₂ : ℂ := (ζ₂ - 1) * ⟪u, x₂⟫_ℂ
  have hrel₁ : x₁ - A₀.cayley x₁ = c₁ • A₀.cayley u :=
    (eq_sub_iff_add_eq'.mpr ((cayleyTwist_apply A₀ u ζ₁ x₁).symm.trans hfix₁)).symm
  have hrel₂ : x₂ - A₀.cayley x₂ = c₂ • A₀.cayley u :=
    (eq_sub_iff_add_eq'.mpr ((cayleyTwist_apply A₀ u ζ₂ x₂).symm.trans hfix₂)).symm
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hx₁ ((cayley_apply_eq_self_iff hm).mp
    (sub_eq_zero.mp (by rw [h0, zero_smul] at hrel₁; exact hrel₁)).symm)
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ hx₂ ((cayley_apply_eq_self_iff hm).mp
    (sub_eq_zero.mp (by rw [h0, zero_smul] at hrel₂; exact hrel₂)).symm)
  let w₁ : H := c₁⁻¹ • x₁
  let w₂ : H := c₂⁻¹ • x₂
  have hw₁ : w₁ - A₀.cayley w₁ = A₀.cayley u := by
    calc w₁ - A₀.cayley w₁ = c₁⁻¹ • (x₁ - A₀.cayley x₁) := by
          simp only [w₁, A₀.cayley.map_smul, smul_sub]
      _ = A₀.cayley u := by rw [hrel₁, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
  have hw₂ : w₂ - A₀.cayley w₂ = A₀.cayley u := by
    calc w₂ - A₀.cayley w₂ = c₂⁻¹ • (x₂ - A₀.cayley x₂) := by
          simp only [w₂, A₀.cayley.map_smul, smul_sub]
      _ = A₀.cayley u := by rw [hrel₂, smul_smul, inv_mul_cancel₀ hc₂, one_smul]
  have hw_eq : w₁ = w₂ := by
    have hd : (w₁ - w₂) - A₀.cayley (w₁ - w₂) = 0 := by
      rw [A₀.cayley.map_sub, sub_sub_sub_comm, hw₁, hw₂, sub_self]
    exact sub_eq_zero.mp ((cayley_apply_eq_self_iff hm).mp (sub_eq_zero.mp hd).symm)
  have hprod₁ : (ζ₁ - 1) * ⟪u, w₁⟫_ℂ = 1 := by
    simp only [w₁, inner_smul_right]
    exact (by ring : (ζ₁ - 1) * (c₁⁻¹ * ⟪u, x₁⟫_ℂ) = c₁⁻¹ * c₁).trans (inv_mul_cancel₀ hc₁)
  have hprod₂ : (ζ₂ - 1) * ⟪u, w₁⟫_ℂ = 1 := by
    rw [hw_eq]; simp only [w₂, inner_smul_right]
    exact (by ring : (ζ₂ - 1) * (c₂⁻¹ * ⟪u, x₂⟫_ℂ) = c₂⁻¹ * c₂).trans (inv_mul_cancel₀ hc₂)
  exact sub_left_injective (mul_right_cancel₀
    (right_ne_zero_of_mul (hprod₁.trans_ne one_ne_zero)) (hprod₁.trans hprod₂.symm))

private def unitCircleSeq (n : ℕ) : ℂ := ((n : ℂ) + I) / ((n : ℂ) - I)

private lemma natCast_sub_I_ne_zero (n : ℕ) : (n : ℂ) - I ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h; simp at him

private lemma norm_unitCircleSeq (n : ℕ) : ‖unitCircleSeq n‖ = 1 := by
  have hconj : conj ((n : ℂ) - I) = (n : ℂ) + I := by
    rw [_root_.map_sub, Complex.conj_natCast, Complex.conj_I, sub_neg_eq_add]
  rw [unitCircleSeq, norm_div, ← hconj, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr (natCast_sub_I_ne_zero n))

private lemma unitCircleSeq_injective : Function.Injective unitCircleSeq := fun m n h ↦ by
  rw [unitCircleSeq, unitCircleSeq,
    div_eq_div_iff (natCast_sub_I_ne_zero m) (natCast_sub_I_ne_zero n)] at h
  have hdiff : (-(2 * I)) * ((m : ℂ) - (n : ℂ)) = 0 := by linear_combination h
  exact Nat.cast_injective (sub_eq_zero.mp
    ((mul_eq_zero.mp hdiff).resolve_left (neg_ne_zero.mpr two_mul_I_ne_zero)))

/-- **Infinitely many self-adjoint extensions from nontrivial positive deficiency.** If a densely
defined partial linear map `T` on a complex Hilbert space admits at least one self-adjoint
extension `A₀` and satisfies `K_+(T) ≠ ⊥`, then `T` admits infinitely many distinct self-adjoint
extensions. -/
theorem infinite_selfAdjointExtensions_of_deficiencyPlus_ne_bot {T A₀ : H →ₗ.[ℂ] H}
    (_hd : Dense (T.domain : Set H)) (hTA₀ : T ≤ A₀) (hA₀ : IsSelfAdjoint A₀)
    (hdef : T.deficiencyPlus ≠ ⊥) :
    {A : H →ₗ.[ℂ] H | T ≤ A ∧ IsSelfAdjoint A}.Infinite := by
  have ⟨u₀, hu₀_mem, hu₀_ne⟩ : ∃ u₀ ∈ T.deficiencyPlus, u₀ ≠ 0 := by
    by_contra! h; exact hdef (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot ℂ).mpr (h x hx))
  let u : H := (‖u₀‖ : ℂ)⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hu_orth : ∀ y : T.domain, ⟪u, -I • (y : H) - T y⟫_ℂ = 0 := fun y ↦ by
    have hmem : u ∈ (T.smulSub (-I)).rangeᗮ :=
      deficiencyPlus_eq_range_orthogonal T ▸ T.deficiencyPlus.smul_mem _ hu₀_mem
    simpa only [neg_smul] using (Submodule.mem_orthogonal' _ u).mp hmem _
      (LinearMap.mem_range.mpr ⟨y, T.smulSub_apply (-I) y⟩)
  let S : Set ℂ := Set.range unitCircleSeq
  let Good : Set ℂ := {ζ : ℂ | ‖ζ‖ = 1 ∧ ∀ x : H, cayleyTwist A₀ u ζ x = x → x = 0}
  have hbad_sub : (S \ Good).Subsingleton := by
    rintro ζ₁ ⟨⟨n₁, rfl⟩, hnot₁⟩ ζ₂ ⟨⟨n₂, rfl⟩, hnot₂⟩
    dsimp only [Good] at hnot₁ hnot₂
    simp only [Set.mem_ofPred_eq, norm_unitCircleSeq, true_and, not_forall] at hnot₁ hnot₂
    obtain ⟨x₁, hfix₁, hx₁⟩ := hnot₁; obtain ⟨x₂, hfix₂, hx₂⟩ := hnot₂
    exact cayleyTwist_bad_subsingleton hA₀ u hx₁ hx₂ hfix₁ hfix₂
  have hGood_inf : Good.Infinite :=
    ((Set.infinite_range_of_injective unitCircleSeq_injective).sdiff hbad_sub.finite).mono
      fun ζ (hζ : ζ ∈ S \ (S \ Good)) ↦ by_contra fun hng ↦ hζ.2 ⟨hζ.1, hng⟩
  have _ : Infinite Good := Good.infinite_coe_iff.mpr hGood_inf
  let extOf : Good → H →ₗ.[ℂ] H := fun g ↦ ofCayley (cayleyTwist A₀ u g.val) g.property.2
  have hext_inj : Function.Injective extOf := fun g₁ g₂ hEq ↦
    Subtype.ext (cayleyTwist_injective hA₀ hu_norm (ofCayley_injective hEq))
  refine (Set.infinite_range_of_injective hext_inj).mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨(le_ofCayley_iff g.property.2).mpr fun y ↦ ?_, isSelfAdjoint_ofCayley g.property.2
    ((isometry_cayley hA₀).comp (rankOneUnitary_isometry hu_norm g.property.1))
    (hA₀.cayley_surjective.comp (rankOneUnitary_surjective hu_norm g.property.1))⟩
  have hyA₀ : T y = A₀ ⟨(y : H), hTA₀.1 y.property⟩ := hTA₀.2 rfl
  rw [cayleyTwist_apply, hu_orth y, mul_zero, zero_smul, add_zero, hyA₀]
  exact cayley_neg_I_smul_sub_apply hA₀.neg_I_mem_continuousResolventSet
    ⟨(y : H), hTA₀.1 y.property⟩

/-- If a densely defined operator `T` admits a self-adjoint extension `A₀` and satisfies
`0 < T.deficiencyIndexPlus`, then `T` admits infinitely many self-adjoint extensions. -/
theorem infinite_selfAdjointExtensions_of_deficiencyIndexPlus_pos {T A₀ : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hTA₀ : T ≤ A₀) (hA₀ : IsSelfAdjoint A₀)
    (hpos : 0 < T.deficiencyIndexPlus) :
    {A : H →ₗ.[ℂ] H | T ≤ A ∧ IsSelfAdjoint A}.Infinite :=
  infinite_selfAdjointExtensions_of_deficiencyPlus_ne_bot hd hTA₀ hA₀
    (mt (deficiencyIndexPlus_eq_zero_iff T).mpr hpos.ne')

/-- Any densely defined operator `T` with `K_+(T) ≠ ⊥` fails to have a unique self-adjoint
extension. -/
theorem not_hasUniqueSelfAdjointExtension_of_deficiencyPlus_ne_bot {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hdef : T.deficiencyPlus ≠ ⊥) :
    ¬ T.HasUniqueSelfAdjointExtension := by
  rintro ⟨A₀, ⟨hTA₀, hA₀⟩, huniq⟩
  exact infinite_selfAdjointExtensions_of_deficiencyPlus_ne_bot hd hTA₀ hA₀ hdef
    ((Set.finite_singleton A₀).subset fun A hA ↦ huniq A hA)

/-- Any densely defined operator `T` with `0 < T.deficiencyIndexPlus` fails to have a unique
self-adjoint extension. -/
theorem not_hasUniqueSelfAdjointExtension_of_deficiencyIndexPlus_pos {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hpos : 0 < T.deficiencyIndexPlus) :
    ¬ T.HasUniqueSelfAdjointExtension :=
  not_hasUniqueSelfAdjointExtension_of_deficiencyPlus_ne_bot hd
    (mt (deficiencyIndexPlus_eq_zero_iff T).mpr hpos.ne')

/-- Any partial linear map `T` with `K_+(T) ≠ ⊥` is not essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_of_deficiencyPlus_ne_bot {T : H →ₗ.[ℂ] H}
    (hdef : T.deficiencyPlus ≠ ⊥) : ¬ T.IsEssentiallySelfAdjoint := fun hT ↦
  not_hasUniqueSelfAdjointExtension_of_deficiencyPlus_ne_bot hT.dense_domain hdef
    hT.hasUniqueSelfAdjointExtension

/-- Any partial linear map `T` with `0 < T.deficiencyIndexPlus` is not essentially
self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_of_deficiencyIndexPlus_pos {T : H →ₗ.[ℂ] H}
    (hpos : 0 < T.deficiencyIndexPlus) : ¬ T.IsEssentiallySelfAdjoint := fun hT ↦
  not_hasUniqueSelfAdjointExtension_of_deficiencyIndexPlus_pos hT.dense_domain hpos
    hT.hasUniqueSelfAdjointExtension

end RankOneUnitaryTwist

/-! ### Non-vacuity witness on `ℓ²(ℕ)` -/

section L2Witness

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def witnessA₀ : SeqHilbert →ₗ.[ℂ] SeqHilbert :=
  MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ))

private lemma witnessA₀_isSelfAdjoint : IsSelfAdjoint witnessA₀ :=
  MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ (n + 1 : ℝ))

private lemma witnessA₀_surjective (v : SeqHilbert) :
    ∃ x : witnessA₀.domain, witnessA₀ x = v := by
  have hx_mem : Memℓp (fun n : ℕ ↦ v n / ((n + 1 : ℝ) : ℂ)) 2 :=
    Memℓp.mono' (g := ⇑v) v.memℓp fun n ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (norm_nonneg _) (by linarith)
  let x : SeqHilbert := ⟨fun n ↦ v n / ((n + 1 : ℝ) : ℂ), hx_mem⟩
  have hne : ∀ n : ℕ, ((n + 1 : ℝ) : ℂ) ≠ 0 := fun _ ↦ ofReal_ne_zero.mpr (by positivity)
  have hx_dom : x ∈ witnessA₀.domain := by
    rw [witnessA₀, MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff,
      show (fun i : ℕ ↦ ((i + 1 : ℝ) : ℂ) * x i) = ⇑v from
        funext fun n ↦ mul_div_cancel₀ (v n) (hne n)]
    exact v.memℓp
  exact ⟨⟨x, hx_dom⟩, lp.ext <| funext fun n ↦
    (MeasureTheory.lpDiagonalOp_apply _ ⟨x, hx_dom⟩ n).trans (mul_div_cancel₀ (v n) (hne n))⟩

private def harmonicVec : SeqHilbert :=
  ⟨fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℝ) : ℂ), by
    change Memℓp (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℝ) : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (((summable_nat_add_iff 1).mpr h1).congr fun n ↦ by push_cast; rfl).congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        div_pow, one_pow]⟩

private def witnessT : SeqHilbert →ₗ.[ℂ] SeqHilbert :=
  witnessA₀.domRestrict
    ((LinearMap.ker ((innerSL ℂ harmonicVec).toLinearMap.comp witnessA₀.toFun)).map
      witnessA₀.domain.subtype)

private lemma mem_witnessT_domain_iff (x : SeqHilbert) :
    x ∈ witnessT.domain ↔
      ∃ hx : x ∈ witnessA₀.domain, ⟪harmonicVec, witnessA₀ ⟨x, hx⟩⟫_ℂ = 0 := by
  simp only [witnessT, domRestrict_domain, Submodule.mem_inf, Submodule.mem_map,
    LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    Submodule.subtype_apply]
  refine ⟨fun ⟨⟨y, hyk, hyx⟩, _⟩ ↦ ?_, fun ⟨hx, hx0⟩ ↦ ⟨⟨⟨x, hx⟩, hx0, rfl⟩, hx⟩⟩
  subst hyx; exact ⟨y.property, hyk⟩

private lemma witnessT_dense : Dense (witnessT.domain : Set SeqHilbert) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, hz⟩ := witnessA₀_surjective y
  let W := Submodule.span ℂ ({harmonicVec} : Set SeqHilbert)
  have _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  let _ : CompleteSpace W := (Submodule.isClosed_of_finiteDimensional W).completeSpace_coe
  let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hzw : (z : SeqHilbert) ∈ Wᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    obtain ⟨x, hx⟩ := witnessA₀_surjective v
    have hv0 : ⟪harmonicVec, witnessA₀ x⟫_ℂ = 0 :=
      hx ▸ (Submodule.mem_orthogonal W v).mp hv harmonicVec (Submodule.subset_span rfl)
    have hyx : ⟪y, (x : SeqHilbert)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ y).mp hy (x : SeqHilbert)
        ((mem_witnessT_domain_iff _).mpr ⟨x.property, hv0⟩)
    rw [← hx, witnessA₀_isSelfAdjoint.isFormalAdjoint x z, hz, ← inner_conj_symm, hyx,
      _root_.map_zero]
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hzw
  obtain ⟨a, ha⟩ := hzw
  have ha0 : a = 0 := by_contra fun hne ↦ by
    have hmem := (MeasureTheory.mem_lpDiagonalOpDomain_iff_summable _ _).mp
      (MeasureTheory.lpDiagonalOp_domain _ ▸ (ha ▸ z.property : a • harmonicVec ∈ witnessA₀.domain))
    have hconst : (fun n : ℕ ↦ ‖((n + 1 : ℝ) : ℂ)‖ ^ 2 * ‖(a • harmonicVec) n‖ ^ 2) =
        fun _ ↦ ‖a‖ ^ 2 := funext fun n ↦ by
      have hn : ((n + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
      change ‖((n + 1 : ℝ) : ℂ)‖ ^ 2 * ‖a * ((1 : ℂ) / ((n + 1 : ℝ) : ℂ))‖ ^ 2 = ‖a‖ ^ 2
      rw [← mul_pow, ← norm_mul]; congr 2; field_simp [hn]
    rw [hconst] at hmem
    exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (tendsto_nhds_unique tendsto_const_nhds hmem.tendsto_atTop_zero)))
  have hz0 : z = 0 := Subtype.ext (show (z : SeqHilbert) = 0 by rw [← ha, ha0, zero_smul])
  rw [← hz, hz0, map_zero]

private lemma witnessT_deficiencyPlus_ne_bot : witnessT.deficiencyPlus ≠ ⊥ := by
  have hden_ne : ∀ n : ℕ, ((n + 1 : ℝ) : ℂ) - I ≠ 0 := fun n h ↦ by
    have him := congrArg Complex.im h; simp at him
  have hu_lp : Memℓp (fun n : ℕ ↦ (1 : ℂ) / (((n + 1 : ℝ) : ℂ) - I)) 2 :=
    Memℓp.mono' (g := ⇑harmonicVec) harmonicVec.memℓp fun n ↦ by
      change ‖(1 : ℂ) / (((n + 1 : ℝ) : ℂ) - I)‖ ≤ ‖(1 : ℂ) / ((n + 1 : ℝ) : ℂ)‖
      rw [norm_div, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have h1 : (n : ℝ) + 1 ≤ |(((n + 1 : ℝ) : ℂ) - I).re| := by
        simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      exact one_div_le_one_div_of_le (by positivity) (h1.trans (Complex.abs_re_le_norm _))
  let uPlus : SeqHilbert := ⟨fun n ↦ (1 : ℂ) / (((n + 1 : ℝ) : ℂ) - I), hu_lp⟩
  have hu_def : uPlus ∈ witnessT.deficiencyPlus := by
    rw [deficiencyPlus_eq_range_orthogonal witnessT, Submodule.mem_orthogonal']
    intro y hy; obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    obtain ⟨hxA₀, hx0⟩ := (mem_witnessT_domain_iff (x : SeqHilbert)).mp x.property
    have hTx : witnessT x = witnessA₀ ⟨(x : SeqHilbert), hxA₀⟩ := witnessA₀.domRestrict_apply rfl
    rw [smulSub_apply, hTx]
    have htsum : ⟪uPlus, (-I) • (x : SeqHilbert) - witnessA₀ ⟨(x : SeqHilbert), hxA₀⟩⟫_ℂ =
        -⟪harmonicVec, witnessA₀ ⟨(x : SeqHilbert), hxA₀⟩⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      have hn1 : ((n + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
      have hn2 : ((n + 1 : ℝ) : ℂ) + I ≠ 0 := fun h ↦ by
        have him := congrArg Complex.im h; simp at him
      have hcu : (starRingEnd ℂ) (uPlus n) = (1 : ℂ) / (((n + 1 : ℝ) : ℂ) + I) := by
        change (starRingEnd ℂ) ((1 : ℂ) / (((n + 1 : ℝ) : ℂ) - I)) = _
        rw [_root_.map_div₀, _root_.map_one, _root_.map_sub, Complex.conj_ofReal,
          Complex.conj_I, sub_neg_eq_add]
      have hch : (starRingEnd ℂ) (harmonicVec n) = (1 : ℂ) / ((n + 1 : ℝ) : ℂ) := by
        change (starRingEnd ℂ) ((1 : ℂ) / ((n + 1 : ℝ) : ℂ)) = _
        rw [_root_.map_div₀, _root_.map_one, Complex.conj_ofReal]
      have hAp : witnessA₀ ⟨(x : SeqHilbert), hxA₀⟩ n = ((n + 1 : ℝ) : ℂ) * (x : SeqHilbert) n :=
        MeasureTheory.lpDiagonalOp_apply _ _ n
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        RCLike.inner_apply, hAp, hcu, hch]
      field_simp [hn1, hn2]; ring
    rw [htsum, hx0, neg_zero]
  intro hbot; rw [hbot, Submodule.mem_bot] at hu_def
  exact one_div_ne_zero (hden_ne 0) (congrArg (fun f : SeqHilbert ↦ f 0) hu_def)

/-- **Non-vacuity witness on `ℓ²(ℕ)`.** There exists a densely defined symmetric unbounded
operator `T` on `ℓ²(ℕ)` admitting an explicit self-adjoint extension `A₀`, having nontrivial
positive deficiency subspace `K_+(T) ≠ ⊥`, and therefore possessing infinitely many distinct
self-adjoint extensions. -/
theorem exists_infinite_selfAdjointExtensions_l2 :
    ∃ T A₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      Dense (T.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      T.IsFormalAdjoint T ∧
      T ≤ A₀ ∧
      IsSelfAdjoint A₀ ∧
      T.deficiencyPlus ≠ ⊥ ∧
      {A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 | T ≤ A ∧ IsSelfAdjoint A}.Infinite ∧
      ¬ T.HasUniqueSelfAdjointExtension := by
  have hle : witnessT ≤ witnessA₀ := witnessA₀.domRestrict_le
  exact ⟨witnessT, witnessA₀, witnessT_dense,
    witnessA₀_isSelfAdjoint.isFormalAdjoint.mono hle hle, hle, witnessA₀_isSelfAdjoint,
    witnessT_deficiencyPlus_ne_bot,
    infinite_selfAdjointExtensions_of_deficiencyPlus_ne_bot witnessT_dense hle
      witnessA₀_isSelfAdjoint witnessT_deficiencyPlus_ne_bot,
    not_hasUniqueSelfAdjointExtension_of_deficiencyPlus_ne_bot witnessT_dense
      witnessT_deficiencyPlus_ne_bot⟩

end L2Witness

end LinearPMap

end
