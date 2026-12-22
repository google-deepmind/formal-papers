/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Sandpile Groups, Extended Sandpile Groups, and Discrete Harmonic Functions

For a finite multigraph `G : Graph α β` with a distinguished sink vertex `s : V(G)`, this module
partitions the non-sink vertices `NonSink G s` into boundary vertices `Boundary G s` (adjacent to
`s`) and interior vertices `Interior G s` (non-adjacent to `s`), introduces the reduced Laplacian
operator `Δ = A - D` over arbitrary additive abelian groups `A`, and establishes the exact
sequences and canonical isomorphisms linking the sandpile group `G(Γ)`, extended sandpile group
`G̃(Γ)`, discrete harmonic functions `ℋ_A(Γ)`, and strictly harmonic functions `ker(Δ ⊗ A)`.

## Main declarations

- `Sandpile.NonSink`, `Sandpile.IsBoundary`, `Sandpile.IsInterior`, `Sandpile.Boundary`,
  `Sandpile.Interior`, `Sandpile.splitLinearEquiv`, `Sandpile.extendBoundaryByZero`: vertex
  partition, coordinate splitting, and zero-extension from the boundary.
- `Sandpile.reducedLaplacianMatrix`, `Sandpile.reducedLaplacianHom`, `Sandpile.reducedLaplacianR`,
  `Sandpile.reducedLaplacianREquiv`, `Sandpile.interiorLaplacianHom`,
  `Sandpile.interiorLaplacianR`: reduced and interior Laplacian matrices and operators, symmetry,
  Kirchhoff determinant identity, and real invertibility.
- `Sandpile.Harmonic`, `Sandpile.HarmonicR`, `Sandpile.harmonicREquivBoundary`,
  `Sandpile.finrank_harmonicR`, `Sandpile.StrictlyHarmonic`,
  `Sandpile.strictlyHarmonic_le_harmonic`, `Sandpile.strictlyHarmonicIncl`: harmonic and strictly
  harmonic submodules and `dim_ℝ ℋ_ℝ(Γ) = |∂Γ|`.
- `Sandpile.SandpileGroup`, `Sandpile.natCard_sandpileGroup_eq_spanningTreeCount`,
  `Sandpile.finite_sandpileGroup`, `Sandpile.ExtendedDomain`, `Sandpile.intToExtendedDomain`,
  `Sandpile.extendedLaplacianHom`, `Sandpile.ExtendedSandpileGroup`,
  `Sandpile.sandpileToExtended`, `Sandpile.extendedFracPart`,
  `Sandpile.exact_sandpileToExtended_extendedFracPart`: sandpile and extended sandpile groups and
  the short exact sequence `0 → G(Γ) → G̃(Γ) → (ℝ/ℤ)^{∂Γ} → 0`.
- `Sandpile.extendedSandpileEquivHarmonicCircle`, `Sandpile.harmonicCircleEquivExtendedSandpile`,
  `Sandpile.sandpileGroupEquivStrictlyHarmonicCircle`: canonical isomorphisms
  `ℋ_{ℝ/ℤ}(Γ) ≃ₗ[ℤ] G̃(Γ)` and `G(Γ) ≃ₗ[ℤ] ker(Δ ⊗ ℝ/ℤ)` and their compatibility square.
- `Sandpile.CokerInterior`, `Sandpile.harmonicZToR`, `Sandpile.harmonicRToCircle`,
  `Sandpile.harmonicCircleToCokerInterior`, `Sandpile.connectedExtendedSubgroup`,
  `Sandpile.harmonicRQuotZEquivConnected`,
  `Sandpile.harmonicCircleQuotConnectedEquivCokerInterior`, `Sandpile.harmonicZToBoundary`,
  `Sandpile.boundaryToSandpile`, `Sandpile.sandpileToCokerInterior`,
  `Sandpile.boundaryGeneratedSubgroup`, `Sandpile.sandpileQuotBoundaryEquivCokerInterior`,
  `Sandpile.mem_boundaryGeneratedSubgroup_iff_mem_connectedExtendedSubgroup`,
  `Sandpile.harmonicRQuotZEquivHarmonicCircleOfBoundaryGenerated`,
  `Sandpile.harmonicRQuotZEquivExtendedSandpileOfBoundaryGenerated`: four-term exact sequences,
  `G₀(Γ) = G̃₀(Γ) ∩ G(Γ)`, and torus identification under boundary generation.
- `Sandpile.finite_cokerInterior`, `Sandpile.continuous_harmonicRToCircle`,
  `Sandpile.isConnected_connectedExtendedSubgroup`, `Sandpile.isOpen_connectedExtendedSubgroup`,
  `Sandpile.isClosed_connectedExtendedSubgroup`,
  `Sandpile.connectedExtendedSubgroup_eq_connectedComponent_zero`,
  `Sandpile.discreteTopology_quot_connectedExtendedSubgroup`: finiteness of `Coker(Δ°)` and the
  clopen identity-component characterization of `G̃₀(Γ)` in `ℋ_{ℝ/ℤ}(Γ)`.

## References

* Mikhail Shkolnikov, *Algebraic Limits of Sandpiles*, arXiv:2506.09912 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped Graph

universe u v

namespace Sandpile

private lemma exists_int_of_coe_addCircle_eq_zero {r : ℝ} (hr : (r : AddCircle (1 : ℝ)) = 0) :
    ∃ n : ℤ, (n : ℝ) = r := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hr
  exact ⟨n, by simpa only [zsmul_one] using hn⟩

/-! ### 1. Vertex Partition and Coordinate Splitting -/

section Partition

variable {α : Type u} {β : Type v}

/-- The subtype of non-sink vertices of a multigraph `G` with distinguished sink `s : V(G)`. -/
abbrev NonSink (G : Graph α β) (s : V(G)) : Type u := {x : V(G) // x ≠ s}

/-- A non-sink vertex `v` is a boundary vertex if it is adjacent to the sink `s` in `G`. -/
def IsBoundary (G : Graph α β) (s : V(G)) (v : NonSink G s) : Prop := G.Adj v.val.val s.val

/-- A non-sink vertex `v` is an interior vertex if it is not adjacent to the sink `s` in `G`. -/
def IsInterior (G : Graph α β) (s : V(G)) (v : NonSink G s) : Prop := ¬ G.Adj v.val.val s.val

@[simp, grind =]
theorem isBoundary_iff (G : Graph α β) (s : V(G)) (v : NonSink G s) :
    IsBoundary G s v ↔ G.Adj v.val.val s.val := Iff.rfl

@[simp, grind =]
theorem isInterior_iff (G : Graph α β) (s : V(G)) (v : NonSink G s) :
    IsInterior G s v ↔ ¬ G.Adj v.val.val s.val := Iff.rfl

theorem isInterior_iff_not_isBoundary (G : Graph α β) (s : V(G)) (v : NonSink G s) :
    IsInterior G s v ↔ ¬ IsBoundary G s v := Iff.rfl

theorem isBoundary_or_isInterior (G : Graph α β) (s : V(G)) (v : NonSink G s) :
    IsBoundary G s v ∨ IsInterior G s v := em (IsBoundary G s v)

/-- The subtype of boundary vertices (non-sink vertices adjacent to the sink `s`). -/
abbrev Boundary (G : Graph α β) (s : V(G)) : Type u := {v : NonSink G s // IsBoundary G s v}

/-- The subtype of interior vertices (non-sink vertices not adjacent to the sink `s`). -/
abbrev Interior (G : Graph α β) (s : V(G)) : Type u := {v : NonSink G s // IsInterior G s v}

/-- Linear equivalence splitting functions on `NonSink G s` into interior and boundary parts. -/
noncomputable def splitLinearEquiv (G : Graph α β) (s : V(G)) (R : Type*) [Semiring R]
    (M : Type*) [AddCommMonoid M] [Module R M] :
    (NonSink G s → M) ≃ₗ[R] (Interior G s → M) × (Boundary G s → M) where
  toFun f := (fun v ↦ f v.val, fun v ↦ f v.val)
  invFun p v :=
    @dite M (IsBoundary G s v) (Classical.propDecidable _)
      (fun hv ↦ p.2 ⟨v, hv⟩) (fun hv ↦ p.1 ⟨v, hv⟩)
  left_inv f := funext fun v ↦ by
    by_cases hv : IsBoundary G s v <;> simp only [hv, ↓reduceDIte]
  right_inv p := Prod.ext
    (funext fun v ↦ by have hv : ¬ IsBoundary G s v.val := v.property; simp only [hv, ↓reduceDIte])
    (funext fun v ↦ by simp only [v.property, ↓reduceDIte])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem splitLinearEquiv_apply_fst (G : Graph α β) (s : V(G)) (R : Type*) [Semiring R]
    (M : Type*) [AddCommMonoid M] [Module R M] (f : NonSink G s → M) (v : Interior G s) :
    (splitLinearEquiv G s R M f).1 v = f v.val := rfl

@[simp, grind =]
theorem splitLinearEquiv_apply_snd (G : Graph α β) (s : V(G)) (R : Type*) [Semiring R]
    (M : Type*) [AddCommMonoid M] [Module R M] (f : NonSink G s → M) (v : Boundary G s) :
    (splitLinearEquiv G s R M f).2 v = f v.val := rfl

@[simp, grind =]
theorem splitLinearEquiv_symm_apply_interior (G : Graph α β) (s : V(G)) (R : Type*) [Semiring R]
    (M : Type*) [AddCommMonoid M] [Module R M] (p : (Interior G s → M) × (Boundary G s → M))
    (v : Interior G s) :
    (splitLinearEquiv G s R M).symm p v.val = p.1 v := by
  have hv : ¬ IsBoundary G s v.val := v.property
  simp only [splitLinearEquiv, LinearEquiv.coe_symm_mk, hv, ↓reduceDIte]

@[simp, grind =]
theorem splitLinearEquiv_symm_apply_boundary (G : Graph α β) (s : V(G)) (R : Type*) [Semiring R]
    (M : Type*) [AddCommMonoid M] [Module R M] (p : (Interior G s → M) × (Boundary G s → M))
    (v : Boundary G s) :
    (splitLinearEquiv G s R M).symm p v.val = p.2 v := by
  simp only [splitLinearEquiv, LinearEquiv.coe_symm_mk, v.property, ↓reduceDIte]

/-- Zero-extension of boundary integer configurations `ℤ^{∂Γ} →ₗ[ℤ] ℤ^Γ`. -/
noncomputable def extendBoundaryByZero (G : Graph α β) (s : V(G)) :
    (Boundary G s → ℤ) →ₗ[ℤ] (NonSink G s → ℤ) :=
  (splitLinearEquiv G s ℤ ℤ).symm.toLinearMap.comp
    (LinearMap.inr ℤ (Interior G s → ℤ) (Boundary G s → ℤ))

@[simp, grind =]
theorem extendBoundaryByZero_apply_boundary (G : Graph α β) (s : V(G)) (b : Boundary G s → ℤ)
    (v : Boundary G s) : extendBoundaryByZero G s b v.val = b v :=
  splitLinearEquiv_symm_apply_boundary G s ℤ ℤ (0, b) v

@[simp, grind =]
theorem extendBoundaryByZero_apply_interior (G : Graph α β) (s : V(G)) (b : Boundary G s → ℤ)
    (v : Interior G s) : extendBoundaryByZero G s b v.val = 0 :=
  splitLinearEquiv_symm_apply_interior G s ℤ ℤ (0, b) v

end Partition

/-! ### 2. Reduced Laplacian Matrix and Operators -/

section LaplacianMatrix

variable {α : Type u} {β : Type v}

/-- The reduced Laplacian matrix `Δ = A - D` indexed by `NonSink G s`, defined as the negation of
the unweighted Kirchhoff reduced Laplacian `G.reducedLaplacian (fun _ ↦ 1) s`. -/
noncomputable def reducedLaplacianMatrix (G : Graph α β) (s : V(G)) :
    Matrix (NonSink G s) (NonSink G s) ℤ :=
  - G.reducedLaplacian (fun _ ↦ (1 : ℤ)) s

theorem reducedLaplacianMatrix_def (G : Graph α β) (s : V(G)) :
    reducedLaplacianMatrix G s = - G.reducedLaplacian (fun _ ↦ (1 : ℤ)) s := rfl

@[simp, grind =]
theorem reducedLaplacianMatrix_apply (G : Graph α β) (s : V(G)) (v w : NonSink G s) :
    reducedLaplacianMatrix G s v w = - G.weightedLaplacian (fun _ ↦ (1 : ℤ)) v.val w.val := rfl

/-- The reduced Laplacian matrix `Δ = A - D` is symmetric. -/
theorem reducedLaplacianMatrix_isSymm (G : Graph α β) (s : V(G)) :
    (reducedLaplacianMatrix G s).IsSymm := by
  ext v w
  exact congrArg Neg.neg (G.weightedLaplacian_symm (fun _ ↦ (1 : ℤ)) w.val v.val)

/-- Diagonal entries of `reducedLaplacianMatrix` equal the negated non-loop degree. -/
theorem reducedLaplacianMatrix_apply_self (G : Graph α β) (s : V(G)) (v : NonSink G s) :
    reducedLaplacianMatrix G s v v =
      -(∑ᶠ e ∈ E(G), @ite ℤ (G.IsNonloopAt e v.val.val) (Classical.propDecidable _) 1 0) := by
  simp [reducedLaplacianMatrix_apply, Graph.weightedLaplacian_apply_self]

/-- On a loopless multigraph, diagonal entries of `reducedLaplacianMatrix` equal the negated
incident-edge count. -/
theorem reducedLaplacianMatrix_apply_self_of_loopless (G : Graph α β) [G.Loopless] (s : V(G))
    (v : NonSink G s) :
    reducedLaplacianMatrix G s v v =
      -(∑ᶠ e ∈ E(G), @ite ℤ (G.Inc e v.val.val) (Classical.propDecidable _) 1 0) := by
  classical
  rw [reducedLaplacianMatrix_apply_self]
  refine congrArg Neg.neg (finsum_congr fun e ↦ finsum_congr fun _ ↦ ?_)
  exact if_congr ⟨fun h ↦ h.inc, fun h ↦ h.isNonloopAt⟩ rfl rfl

/-- Off-diagonal entries of `reducedLaplacianMatrix` equal the edge multiplicity between `v` and
`w`. -/
theorem reducedLaplacianMatrix_apply_of_ne (G : Graph α β) (s : V(G)) {v w : NonSink G s}
    (hvw : v ≠ w) :
    reducedLaplacianMatrix G s v w =
      ∑ᶠ e ∈ E(G), @ite ℤ (G.IsLink e v.val.val w.val.val) (Classical.propDecidable _) 1 0 := by
  have hne : v.val ≠ w.val := fun h ↦ hvw (Subtype.ext h)
  simp [reducedLaplacianMatrix_apply, Graph.weightedLaplacian_apply_of_ne G _ hne]

/-- By Kirchhoff's matrix--tree theorem, `|det Δ|` equals the number of spanning trees of `G`. -/
theorem reducedLaplacianMatrix_det_natAbs_eq_spanningTreeCount [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (s : V(G)) :
    (reducedLaplacianMatrix G s).det.natAbs = G.spanningTreeCount := by
  rw [reducedLaplacianMatrix_def, Matrix.det_neg, G.det_reducedLaplacian_one (R := ℤ) s,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast]

/-- On a finite connected multigraph, the reduced Laplacian determinant is nonzero. -/
theorem reducedLaplacianMatrix_det_ne_zero [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] (s : V(G)) (hG : G.Connected) :
    (reducedLaplacianMatrix G s).det ≠ 0 := fun h0 ↦ by
  have hcard := reducedLaplacianMatrix_det_natAbs_eq_spanningTreeCount G s
  rw [h0, Int.natAbs_zero] at hcard
  exact hG.spanningTreeCount_pos.ne hcard

end LaplacianMatrix

section LaplacianOperators

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G))

/-- The reduced Laplacian operator `Δ ⊗ A : A^Γ →ₗ[ℤ] A^Γ` for any additive abelian group `A`. -/
noncomputable def reducedLaplacianHom (A : Type*) [AddCommGroup A] :
    (NonSink G s → A) →ₗ[ℤ] (NonSink G s → A) where
  toFun f v := ∑ w : NonSink G s, reducedLaplacianMatrix G s v w • f w
  map_add' f g := funext fun v ↦ by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c f := funext fun v ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ smul_comm (reducedLaplacianMatrix G s v w) c (f w)

@[simp, grind =]
theorem reducedLaplacianHom_apply (A : Type*) [AddCommGroup A] (f : NonSink G s → A)
    (v : NonSink G s) :
    reducedLaplacianHom G s A f v = ∑ w : NonSink G s, reducedLaplacianMatrix G s v w • f w := rfl

/-- Over `ℤ`, `reducedLaplacianHom` agrees with matrix-vector multiplication by
`reducedLaplacianMatrix`. -/
theorem reducedLaplacianHom_int_eq_mulVecLin :
    reducedLaplacianHom G s ℤ = (reducedLaplacianMatrix G s).mulVecLin := by
  ext f v; simp [Matrix.mulVec, dotProduct]

/-- Naturality of `reducedLaplacianHom` with respect to additive group homomorphisms. -/
theorem map_reducedLaplacianHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (f : NonSink G s → A) (v : NonSink G s) :
    φ (reducedLaplacianHom G s A f v) = reducedLaplacianHom G s B (φ ∘ f) v := by
  simp only [reducedLaplacianHom_apply, map_sum, map_zsmul, Function.comp_apply]

/-- On a finite connected multigraph, `Δ : ℤ^Γ →ₗ[ℤ] ℤ^Γ` is injective. -/
theorem reducedLaplacianHom_int_injective [Finite E(G)] (hG : G.Connected) :
    Function.Injective (reducedLaplacianHom G s ℤ) := by
  rw [reducedLaplacianHom_int_eq_mulVecLin]
  intro f g hfg
  change reducedLaplacianMatrix G s *ᵥ f = reducedLaplacianMatrix G s *ᵥ g at hfg
  have hmul : (reducedLaplacianMatrix G s).det • (f - g) = 0 := by
    rw [← Matrix.one_mulVec (f - g), ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero.mpr hfg, Matrix.mulVec_zero]
  exact sub_eq_zero.mp <| funext fun v ↦ by
    have hv := congrFun hmul v
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hv
    exact hv.resolve_left (reducedLaplacianMatrix_det_ne_zero G s hG)

/-- The real reduced Laplacian operator `Δ ⊗ ℝ : ℝ^Γ →ₗ[ℝ] ℝ^Γ`. -/
noncomputable def reducedLaplacianR : (NonSink G s → ℝ) →ₗ[ℝ] (NonSink G s → ℝ) :=
  ((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ)).mulVecLin

theorem reducedLaplacianR_def :
    reducedLaplacianR G s = ((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ)).mulVecLin := rfl

@[simp, grind =]
theorem reducedLaplacianR_apply (f : NonSink G s → ℝ) (v : NonSink G s) :
    reducedLaplacianR G s f v = ∑ w : NonSink G s, (reducedLaplacianMatrix G s v w : ℝ) * f w := by
  simp [reducedLaplacianR, Matrix.mulVec, dotProduct]

/-- `reducedLaplacianR` agrees pointwise with `reducedLaplacianHom G s ℝ`. -/
theorem reducedLaplacianR_eq_hom (f : NonSink G s → ℝ) :
    reducedLaplacianR G s f = reducedLaplacianHom G s ℝ f := by
  ext v; simp [zsmul_eq_mul]

/-- The real reduced Laplacian matrix has nonzero determinant when `G` is connected. -/
theorem reducedLaplacianR_det_ne_zero [Finite E(G)] (hG : G.Connected) :
    ((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  have hmap : ((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ)).det =
      ((reducedLaplacianMatrix G s).det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) (reducedLaplacianMatrix G s)).symm
  rw [hmap]
  exact Int.cast_ne_zero.mpr (reducedLaplacianMatrix_det_ne_zero G s hG)

/-- On a finite connected multigraph, `Δ ⊗ ℝ : ℝ^Γ ≃ₗ[ℝ] ℝ^Γ` is an `ℝ`-linear equivalence. -/
noncomputable def reducedLaplacianREquiv [Finite E(G)] (hG : G.Connected) :
    (NonSink G s → ℝ) ≃ₗ[ℝ] (NonSink G s → ℝ) :=
  let M : Matrix (NonSink G s) (NonSink G s) ℝ :=
    (reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (reducedLaplacianR_det_ne_zero G s hG)
  LinearEquiv.ofLinearMap M.mulVecLin M⁻¹.mulVecLin
    (LinearMap.ext fun f ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu])
    (LinearMap.ext fun f ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu])

@[simp, grind =]
theorem reducedLaplacianREquiv_apply [Finite E(G)] (hG : G.Connected) (f : NonSink G s → ℝ) :
    reducedLaplacianREquiv G s hG f = reducedLaplacianR G s f := rfl

@[simp, grind =]
theorem reducedLaplacianREquiv_symm_apply [Finite E(G)] (hG : G.Connected) (f : NonSink G s → ℝ) :
    (reducedLaplacianREquiv G s hG).symm f =
      ((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ f := rfl

/-- On a finite connected multigraph, `Δ ⊗ ℝ` is bijective. -/
theorem reducedLaplacianR_bijective [Finite E(G)] (hG : G.Connected) :
    Function.Bijective (reducedLaplacianR G s) :=
  (reducedLaplacianREquiv G s hG).bijective

/-- The interior Laplacian operator `Δ° ⊗ A : A^Γ →ₗ[ℤ] A^{Γ°}`. -/
noncomputable def interiorLaplacianHom (A : Type*) [AddCommGroup A] :
    (NonSink G s → A) →ₗ[ℤ] (Interior G s → A) where
  toFun f v := reducedLaplacianHom G s A f v.val
  map_add' f g := funext fun v ↦ congrFun (map_add (reducedLaplacianHom G s A) f g) v.val
  map_smul' c f := funext fun v ↦ congrFun (map_smul (reducedLaplacianHom G s A) c f) v.val

@[simp, grind =]
theorem interiorLaplacianHom_apply (A : Type*) [AddCommGroup A] (f : NonSink G s → A)
    (v : Interior G s) : interiorLaplacianHom G s A f v = reducedLaplacianHom G s A f v.val := rfl

/-- Naturality of `interiorLaplacianHom` with respect to additive group homomorphisms. -/
theorem map_interiorLaplacianHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (f : NonSink G s → A) (v : Interior G s) :
    φ (interiorLaplacianHom G s A f v) = interiorLaplacianHom G s B (φ ∘ f) v :=
  map_reducedLaplacianHom G s φ f v.val

/-- The real interior Laplacian operator `Δ° ⊗ ℝ : ℝ^Γ →ₗ[ℝ] ℝ^{Γ°}`. -/
noncomputable def interiorLaplacianR : (NonSink G s → ℝ) →ₗ[ℝ] (Interior G s → ℝ) where
  toFun f v := reducedLaplacianR G s f v.val
  map_add' f g := funext fun v ↦ congrFun (map_add (reducedLaplacianR G s) f g) v.val
  map_smul' c f := funext fun v ↦ congrFun (map_smul (reducedLaplacianR G s) c f) v.val

@[simp, grind =]
theorem interiorLaplacianR_apply (f : NonSink G s → ℝ) (v : Interior G s) :
    interiorLaplacianR G s f v = reducedLaplacianR G s f v.val := rfl

theorem interiorLaplacianR_eq_hom (f : NonSink G s → ℝ) :
    interiorLaplacianR G s f = interiorLaplacianHom G s ℝ f :=
  funext fun v ↦ congrFun (reducedLaplacianR_eq_hom G s f) v.val

/-- The `ℤ`-submodule `ℋ_A(Γ) = ker(Δ° ⊗ A)` of `A`-valued discrete harmonic functions. -/
noncomputable def Harmonic (A : Type*) [AddCommGroup A] : Submodule ℤ (NonSink G s → A) :=
  LinearMap.ker (interiorLaplacianHom G s A)

theorem harmonic_def (A : Type*) [AddCommGroup A] :
    Harmonic G s A = LinearMap.ker (interiorLaplacianHom G s A) := rfl

@[simp, grind =]
theorem mem_harmonic_iff {A : Type*} [AddCommGroup A] {f : NonSink G s → A} :
    f ∈ Harmonic G s A ↔ ∀ v : Interior G s, reducedLaplacianHom G s A f v.val = 0 := by
  simp [Harmonic, funext_iff]

/-- The `ℝ`-subspace `ℋ_ℝ(Γ) = ker(Δ° ⊗ ℝ)` of real-valued discrete harmonic functions. -/
noncomputable def HarmonicR : Submodule ℝ (NonSink G s → ℝ) :=
  LinearMap.ker (interiorLaplacianR G s)

theorem harmonicR_def : HarmonicR G s = LinearMap.ker (interiorLaplacianR G s) := rfl

@[simp, grind =]
theorem mem_harmonicR_iff {f : NonSink G s → ℝ} :
    f ∈ HarmonicR G s ↔ ∀ v : Interior G s, reducedLaplacianR G s f v.val = 0 := by
  simp [HarmonicR, funext_iff]

theorem mem_harmonicR_iff_mem_harmonic {f : NonSink G s → ℝ} :
    f ∈ HarmonicR G s ↔ f ∈ Harmonic G s ℝ := by
  simp only [mem_harmonicR_iff, mem_harmonic_iff, reducedLaplacianR_eq_hom]

/-- On a finite connected multigraph, boundary Laplacian values give `ℋ_ℝ(Γ) ≃ₗ[ℝ] ℝ^{∂Γ}`. -/
noncomputable def harmonicREquivBoundary [Finite E(G)] (hG : G.Connected) :
    HarmonicR G s ≃ₗ[ℝ] (Boundary G s → ℝ) where
  toFun h v := reducedLaplacianR G s h.val v.val
  invFun b :=
    ⟨(reducedLaplacianREquiv G s hG).symm ((splitLinearEquiv G s ℝ ℝ).symm (0, b)),
      (mem_harmonicR_iff G s).mpr fun v ↦ by
        have happly : reducedLaplacianR G s
            ((reducedLaplacianREquiv G s hG).symm ((splitLinearEquiv G s ℝ ℝ).symm (0, b))) =
            (splitLinearEquiv G s ℝ ℝ).symm (0, b) :=
          (reducedLaplacianREquiv G s hG).apply_symm_apply _
        rw [happly, splitLinearEquiv_symm_apply_interior]; rfl⟩
  left_inv h := Subtype.ext <| by
    have hsplit : (splitLinearEquiv G s ℝ ℝ).symm (0, fun v : Boundary G s ↦
        reducedLaplacianR G s h.val v.val) = reducedLaplacianR G s h.val := funext fun v ↦ by
      rcases isBoundary_or_isInterior G s v with hv | hv
      · exact splitLinearEquiv_symm_apply_boundary G s ℝ ℝ _ ⟨v, hv⟩
      · rw [splitLinearEquiv_symm_apply_interior G s ℝ ℝ _ ⟨v, hv⟩]
        exact ((mem_harmonicR_iff G s).mp h.property ⟨v, hv⟩).symm
    change (reducedLaplacianREquiv G s hG).symm _ = h.val
    rw [hsplit]
    exact (reducedLaplacianREquiv G s hG).symm_apply_apply h.val
  right_inv b := funext fun v ↦ by
    have happly : reducedLaplacianR G s
        ((reducedLaplacianREquiv G s hG).symm ((splitLinearEquiv G s ℝ ℝ).symm (0, b))) =
        (splitLinearEquiv G s ℝ ℝ).symm (0, b) :=
      (reducedLaplacianREquiv G s hG).apply_symm_apply _
    change reducedLaplacianR G s _ v.val = b v
    rw [happly, splitLinearEquiv_symm_apply_boundary]
  map_add' h₁ h₂ := funext fun v ↦ congrFun (map_add (reducedLaplacianR G s) h₁.val h₂.val) v.val
  map_smul' c h := funext fun v ↦ congrFun (map_smul (reducedLaplacianR G s) c h.val) v.val

@[simp, grind =]
theorem harmonicREquivBoundary_apply [Finite E(G)] (hG : G.Connected) (h : HarmonicR G s)
    (v : Boundary G s) : harmonicREquivBoundary G s hG h v =
        reducedLaplacianR G s h.val v.val := rfl

/-- On a finite connected multigraph, `dim_ℝ ℋ_ℝ(Γ) = |∂Γ|`. -/
theorem finrank_harmonicR [Finite E(G)] (hG : G.Connected) [Fintype (Boundary G s)] :
    Module.finrank ℝ (HarmonicR G s) = Fintype.card (Boundary G s) := by
  rw [(harmonicREquivBoundary G s hG).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Cardinality-polymorphic form of `dim_ℝ ℋ_ℝ(Γ) = |∂Γ|`. -/
theorem finrank_harmonicR_eq_natCard [Finite E(G)] (hG : G.Connected) :
    Module.finrank ℝ (HarmonicR G s) = Nat.card (Boundary G s) := by
  have : Finite (Boundary G s) := Subtype.finite
  let _ : Fintype (Boundary G s) := Fintype.ofFinite _
  rw [finrank_harmonicR G s hG, Nat.card_eq_fintype_card]

/-- The `ℤ`-submodule `ker(Δ ⊗ A)` of `A`-valued strictly harmonic functions. -/
noncomputable def StrictlyHarmonic (A : Type*) [AddCommGroup A] : Submodule ℤ (NonSink G s → A) :=
  LinearMap.ker (reducedLaplacianHom G s A)

theorem strictlyHarmonic_def (A : Type*) [AddCommGroup A] :
    StrictlyHarmonic G s A = LinearMap.ker (reducedLaplacianHom G s A) := rfl

@[simp, grind =]
theorem mem_strictlyHarmonic_iff {A : Type*} [AddCommGroup A] {f : NonSink G s → A} :
    f ∈ StrictlyHarmonic G s A ↔ ∀ v : NonSink G s, reducedLaplacianHom G s A f v = 0 := by
  simp [StrictlyHarmonic, funext_iff]

/-- Every strictly harmonic function is harmonic. -/
theorem strictlyHarmonic_le_harmonic (A : Type*) [AddCommGroup A] :
    StrictlyHarmonic G s A ≤ Harmonic G s A := fun _ hf ↦
  (mem_harmonic_iff G s).mpr fun v ↦ (mem_strictlyHarmonic_iff G s).mp hf v.val

/-- Canonical inclusion of strictly harmonic functions into harmonic functions. -/
noncomputable def strictlyHarmonicIncl (A : Type*) [AddCommGroup A] :
    StrictlyHarmonic G s A →ₗ[ℤ] Harmonic G s A :=
  Submodule.inclusion (strictlyHarmonic_le_harmonic G s A)

@[simp, grind =]
theorem strictlyHarmonicIncl_apply (A : Type*) [AddCommGroup A] (h : StrictlyHarmonic G s A) :
    (strictlyHarmonicIncl G s A h).val = h.val := rfl

theorem strictlyHarmonicIncl_injective (A : Type*) [AddCommGroup A] :
    Function.Injective (strictlyHarmonicIncl G s A) := Submodule.inclusion_injective _

end LaplacianOperators

/-! ### 3. Sandpile Group and Extended Sandpile Group -/

section SandpileGroups

variable {α : Type u} {β : Type v}

/-- The sandpile group `G(Γ) = ℤ^Γ / Δ(ℤ^Γ)` of a multigraph `G` with sink `s`. -/
abbrev SandpileGroup [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G)) : Type u :=
  (NonSink G s → ℤ) ⧸ LinearMap.range (reducedLaplacianHom G s ℤ)

/-- The cardinality of the sandpile group `G(Γ)` equals the spanning-tree count of `G`. -/
theorem natCard_sandpileGroup_eq_spanningTreeCount [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] (s : V(G)) (hG : G.Connected) :
    Nat.card (SandpileGroup G s) = G.spanningTreeCount := by
  let _ := hG
  let b := Pi.basisFun ℤ (NonSink G s)
  have hidx := LinearMap.index_range_eq_natAbs_det_toMatrix b b (reducedLaplacianHom G s ℤ)
  have hmat : LinearMap.toMatrix b b (reducedLaplacianHom G s ℤ) = reducedLaplacianMatrix G s := by
    ext v w
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      reducedLaplacianHom_int_eq_mulVecLin, Matrix.mulVecLin_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [hmat, reducedLaplacianMatrix_det_natAbs_eq_spanningTreeCount, AddSubgroup.index_eq_card]
    at hidx
  exact hidx

/-- The sandpile group of a finite connected multigraph is finite. -/
theorem finite_sandpileGroup [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (s : V(G)) (hG : G.Connected) : Finite (SandpileGroup G s) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_sandpileGroup_eq_spanningTreeCount G s hG]; exact hG.spanningTreeCount_pos.ne'

/-- The ambient domain `ℤ^{Γ°} ⊕ ℝ^{∂Γ}` of the extended sandpile group. -/
abbrev ExtendedDomain (G : Graph α β) (s : V(G)) : Type u :=
  (Interior G s → ℤ) × (Boundary G s → ℝ)

/-- The canonical embedding `ℤ^Γ →ₗ[ℤ] ℤ^{Γ°} ⊕ ℝ^{∂Γ}`. -/
def intToExtendedDomain (G : Graph α β) (s : V(G)) :
    (NonSink G s → ℤ) →ₗ[ℤ] ExtendedDomain G s where
  toFun f := (fun v ↦ f v.val, fun v ↦ (f v.val : ℝ))
  map_add' _ _ := Prod.ext rfl (funext fun _ ↦ by simp)
  map_smul' _ _ := Prod.ext rfl (funext fun _ ↦ by simp [zsmul_eq_mul])

@[simp, grind =]
theorem intToExtendedDomain_apply_fst (G : Graph α β) (s : V(G)) (f : NonSink G s → ℤ)
    (v : Interior G s) : (intToExtendedDomain G s f).1 v = f v.val := rfl

@[simp, grind =]
theorem intToExtendedDomain_apply_snd (G : Graph α β) (s : V(G)) (f : NonSink G s → ℤ)
    (v : Boundary G s) : (intToExtendedDomain G s f).2 v = (f v.val : ℝ) := rfl

theorem intToExtendedDomain_injective (G : Graph α β) (s : V(G)) :
    Function.Injective (intToExtendedDomain G s) := fun _ _ hfg ↦ funext fun v ↦ by
  rcases isBoundary_or_isInterior G s v with hv | hv
  · exact Int.cast_injective (congrFun (congrArg Prod.snd hfg) ⟨v, hv⟩)
  · exact congrFun (congrArg Prod.fst hfg) ⟨v, hv⟩

/-- Canonical `ℤ`-linear embedding `ℤ^{Γ°} ⊕ ℝ^{∂Γ} →ₗ[ℤ] ℝ^Γ`. -/
noncomputable def extendedDomainToReal (G : Graph α β) (s : V(G)) :
    ExtendedDomain G s →ₗ[ℤ] (NonSink G s → ℝ) where
  toFun p := (splitLinearEquiv G s ℤ ℝ).symm (fun v ↦ (p.1 v : ℝ), p.2)
  map_add' p q := funext fun v ↦ by
    rcases isBoundary_or_isInterior G s v with hv | hv
    · let vb : Boundary G s := ⟨v, hv⟩
      change (splitLinearEquiv G s ℤ ℝ).symm _ vb.val =
        (splitLinearEquiv G s ℤ ℝ).symm _ vb.val + (splitLinearEquiv G s ℤ ℝ).symm _ vb.val
      rw [splitLinearEquiv_symm_apply_boundary, splitLinearEquiv_symm_apply_boundary,
        splitLinearEquiv_symm_apply_boundary]; rfl
    · let vi : Interior G s := ⟨v, hv⟩
      change (splitLinearEquiv G s ℤ ℝ).symm _ vi.val =
        (splitLinearEquiv G s ℤ ℝ).symm _ vi.val + (splitLinearEquiv G s ℤ ℝ).symm _ vi.val
      rw [splitLinearEquiv_symm_apply_interior, splitLinearEquiv_symm_apply_interior,
        splitLinearEquiv_symm_apply_interior]
      exact Int.cast_add (p.1 vi) (q.1 vi)
  map_smul' c p := funext fun v ↦ by
    rcases isBoundary_or_isInterior G s v with hv | hv
    · let vb : Boundary G s := ⟨v, hv⟩
      change (splitLinearEquiv G s ℤ ℝ).symm _ vb.val =
        c • (splitLinearEquiv G s ℤ ℝ).symm _ vb.val
      rw [splitLinearEquiv_symm_apply_boundary, splitLinearEquiv_symm_apply_boundary]; rfl
    · let vi : Interior G s := ⟨v, hv⟩
      change (splitLinearEquiv G s ℤ ℝ).symm _ vi.val =
        c • (splitLinearEquiv G s ℤ ℝ).symm _ vi.val
      rw [splitLinearEquiv_symm_apply_interior, splitLinearEquiv_symm_apply_interior]
      simp [zsmul_eq_mul]

@[simp, grind =]
theorem extendedDomainToReal_apply_interior (G : Graph α β) (s : V(G)) (p : ExtendedDomain G s)
    (v : Interior G s) : extendedDomainToReal G s p v.val = (p.1 v : ℝ) :=
  splitLinearEquiv_symm_apply_interior G s ℤ ℝ _ v

@[simp, grind =]
theorem extendedDomainToReal_apply_boundary (G : Graph α β) (s : V(G)) (p : ExtendedDomain G s)
    (v : Boundary G s) : extendedDomainToReal G s p v.val = p.2 v :=
  splitLinearEquiv_symm_apply_boundary G s ℤ ℝ _ v

theorem extendedDomainToReal_intToExtendedDomain (G : Graph α β) (s : V(G))
    (f : NonSink G s → ℤ) :
    extendedDomainToReal G s (intToExtendedDomain G s f) = fun v ↦ (f v : ℝ) := funext fun v ↦ by
  rcases isBoundary_or_isInterior G s v with hv | hv
  · exact extendedDomainToReal_apply_boundary G s (intToExtendedDomain G s f) ⟨v, hv⟩
  · exact extendedDomainToReal_apply_interior G s (intToExtendedDomain G s f) ⟨v, hv⟩

theorem extendedDomainToReal_injective (G : Graph α β) (s : V(G)) :
    Function.Injective (extendedDomainToReal G s) := fun p q hpq ↦
  Prod.ext
    (funext fun v ↦ Int.cast_injective <| by
      have hv := congrFun hpq v.val
      rwa [extendedDomainToReal_apply_interior, extendedDomainToReal_apply_interior] at hv)
    (funext fun v ↦ by
      have hv := congrFun hpq v.val
      rwa [extendedDomainToReal_apply_boundary, extendedDomainToReal_apply_boundary] at hv)

variable [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G))

/-- The extended Laplacian map `Δ̃ : ℤ^Γ →ₗ[ℤ] ℤ^{Γ°} ⊕ ℝ^{∂Γ}`. -/
noncomputable def extendedLaplacianHom : (NonSink G s → ℤ) →ₗ[ℤ] ExtendedDomain G s :=
  (intToExtendedDomain G s).comp (reducedLaplacianHom G s ℤ)

@[simp, grind =]
theorem extendedLaplacianHom_apply (f : NonSink G s → ℤ) :
    extendedLaplacianHom G s f = intToExtendedDomain G s (reducedLaplacianHom G s ℤ f) := rfl

theorem extendedLaplacianHom_injective [Finite E(G)] (hG : G.Connected) :
    Function.Injective (extendedLaplacianHom G s) :=
  (intToExtendedDomain_injective G s).comp (reducedLaplacianHom_int_injective G s hG)

/-- The extended sandpile group `G̃(Γ) = (ℤ^{Γ°} ⊕ ℝ^{∂Γ}) / Δ̃(ℤ^Γ)`. -/
abbrev ExtendedSandpileGroup : Type u :=
  ExtendedDomain G s ⧸ LinearMap.range (extendedLaplacianHom G s)

/-- The canonical inclusion `G(Γ) →ₗ[ℤ] G̃(Γ)` induced by `intToExtendedDomain`. -/
noncomputable def sandpileToExtended : SandpileGroup G s →ₗ[ℤ] ExtendedSandpileGroup G s :=
  Submodule.mapQ _ _ (intToExtendedDomain G s) fun _ ⟨u, hu⟩ ↦ ⟨u, by simp [hu]⟩

@[simp, grind =]
theorem sandpileToExtended_mk (f : NonSink G s → ℤ) :
    sandpileToExtended G s (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (intToExtendedDomain G s f) := rfl

theorem sandpileToExtended_injective : Function.Injective (sandpileToExtended G s) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [LinearMap.mem_ker, sandpileToExtended_mk, Submodule.Quotient.mk_eq_zero] at hx
    rcases hx with ⟨u, hu⟩
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨u, intToExtendedDomain_injective G s hu⟩

/-- The boundary fractional-part homomorphism `G̃(Γ) →ₗ[ℤ] (ℝ/ℤ)^{∂Γ}`. -/
noncomputable def extendedFracPart :
    ExtendedSandpileGroup G s →ₗ[ℤ] (Boundary G s → AddCircle (1 : ℝ)) :=
  let φ : ExtendedDomain G s →ₗ[ℤ] (Boundary G s → AddCircle (1 : ℝ)) :=
    { toFun := fun p v ↦ (p.2 v : AddCircle (1 : ℝ))
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  Submodule.liftQ _ φ fun _ ⟨u, hu⟩ ↦ by
    rw [LinearMap.mem_ker]; ext v; rw [← hu]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨reducedLaplacianHom G s ℤ u v.val, by simp⟩

@[simp, grind =]
theorem extendedFracPart_mk (p : ExtendedDomain G s) (v : Boundary G s) :
    extendedFracPart G s (Submodule.Quotient.mk p) v = (p.2 v : AddCircle (1 : ℝ)) := rfl

theorem extendedFracPart_surjective : Function.Surjective (extendedFracPart G s) := fun g ↦ by
  choose b hb using fun v : Boundary G s ↦ QuotientAddGroup.mk_surjective (g v)
  exact ⟨Submodule.Quotient.mk (0, b), funext hb⟩

/-- Exactness of `0 → G(Γ) → G̃(Γ) → (ℝ/ℤ)^{∂Γ} → 0` at `G̃(Γ)`. -/
theorem exact_sandpileToExtended_extendedFracPart :
    Function.Exact (sandpileToExtended G s) (extendedFracPart G s) := fun x ↦ by
  induction x using Submodule.Quotient.induction_on with
  | H p =>
    refine ⟨fun hx ↦ ?_, ?_⟩
    · choose c hc using fun v : Boundary G s ↦
        exists_int_of_coe_addCircle_eq_zero (congrFun hx v)
      refine ⟨Submodule.Quotient.mk ((splitLinearEquiv G s ℤ ℤ).symm (p.1, c)), ?_⟩
      rw [sandpileToExtended_mk]
      congr 1
      refine Prod.ext (funext fun v ↦ splitLinearEquiv_symm_apply_interior G s ℤ ℤ (p.1, c) v)
        (funext fun v ↦ ?_)
      change ((splitLinearEquiv G s ℤ ℤ).symm (p.1, c) v.val : ℝ) = p.2 v
      rw [splitLinearEquiv_symm_apply_boundary, hc v]
    · rintro ⟨y, hy⟩; rw [← hy]
      induction y using Submodule.Quotient.induction_on with
      | H f =>
        ext v
        rw [sandpileToExtended_mk, extendedFracPart_mk, intToExtendedDomain_apply_snd]
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨f v.val, by simp⟩

end SandpileGroups

/-! ### 4. Canonical Isomorphisms with Circle-Valued Harmonic Functions -/

section HarmonicIsomorphisms

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G))

/-- Casting integers to reals intertwines `Δ ⊗ ℤ` and `Δ ⊗ ℝ`. -/
theorem reducedLaplacianR_intCast (f : NonSink G s → ℤ) :
    reducedLaplacianR G s (fun v ↦ (f v : ℝ)) = fun v ↦ (reducedLaplacianHom G s ℤ f v : ℝ) := by
  ext v; rw [reducedLaplacianR_eq_hom]
  exact (map_reducedLaplacianHom G s (Int.castAddHom ℝ) f v).symm

/-- Reducing reals modulo `ℤ` intertwines `Δ ⊗ ℝ` and `Δ ⊗ ℝ/ℤ`. -/
theorem coe_addCircle_reducedLaplacianR (y : NonSink G s → ℝ) (v : NonSink G s) :
    (reducedLaplacianR G s y v : AddCircle (1 : ℝ)) =
      reducedLaplacianHom G s (AddCircle (1 : ℝ)) (fun w ↦ (y w : AddCircle (1 : ℝ))) v := by
  rw [reducedLaplacianR_eq_hom]
  exact map_reducedLaplacianHom G s (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) y v

/-- Explicit `ℤ`-linear map `G̃(Γ) →ₗ[ℤ] ℋ_{ℝ/ℤ}(Γ)` sending `[p]` to `(Δ ⊗ ℝ)⁻¹(p) mod ℤ`. -/
noncomputable def extendedSandpileToHarmonicCircle [Finite E(G)] (hG : G.Connected) :
    ExtendedSandpileGroup G s →ₗ[ℤ] Harmonic G s (AddCircle (1 : ℝ)) :=
  let φ : ExtendedDomain G s →ₗ[ℤ] Harmonic G s (AddCircle (1 : ℝ)) :=
    { toFun := fun p ↦
        ⟨fun v ↦ ((reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s p) v :
            AddCircle (1 : ℝ)), (mem_harmonic_iff G s).mpr fun v ↦ by
          rw [← coe_addCircle_reducedLaplacianR]
          have happly : reducedLaplacianR G s
              ((reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s p)) =
              extendedDomainToReal G s p := (reducedLaplacianREquiv G s hG).apply_symm_apply _
          rw [happly, extendedDomainToReal_apply_interior]
          exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨p.1 v, by simp⟩⟩
      map_add' := fun p q ↦ Subtype.ext <| funext fun v ↦ by
        change (((reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s (p + q)) v : ℝ) :
          AddCircle (1 : ℝ)) = _
        rw [map_add, map_add, Pi.add_apply, AddCircle.coe_add]; rfl
      map_smul' := fun c p ↦ Subtype.ext <| funext fun v ↦ by
        change (((reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s (c • p)) v : ℝ) :
          AddCircle (1 : ℝ)) = _
        rw [map_zsmul, map_zsmul, Pi.smul_apply, AddCircle.coe_zsmul]; rfl }
  Submodule.liftQ _ φ fun q ⟨f, hf⟩ ↦ by
    rw [LinearMap.mem_ker]; apply Subtype.ext; ext v
    change (((reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s q) v : ℝ) :
      AddCircle (1 : ℝ)) = 0
    rw [← hf, extendedLaplacianHom_apply, extendedDomainToReal_intToExtendedDomain,
      ← reducedLaplacianR_intCast G s f]
    change (((reducedLaplacianREquiv G s hG).symm
      (reducedLaplacianREquiv G s hG (fun w ↦ (f w : ℝ))) v : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [(reducedLaplacianREquiv G s hG).symm_apply_apply]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨f v, by simp⟩

@[simp, grind =]
theorem extendedSandpileToHarmonicCircle_mk [Finite E(G)] (hG : G.Connected)
    (p : ExtendedDomain G s) (v : NonSink G s) :
    (extendedSandpileToHarmonicCircle G s hG (Submodule.Quotient.mk p)).val v =
      ((reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s p) v : AddCircle (1 : ℝ)) :=
  rfl

theorem extendedSandpileToHarmonicCircle_bijective [Finite E(G)] (hG : G.Connected) :
    Function.Bijective (extendedSandpileToHarmonicCircle G s hG) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H p =>
      rw [LinearMap.mem_ker] at hx
      set y := (reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s p)
      choose f hf using fun v : NonSink G s ↦
        exists_int_of_coe_addCircle_eq_zero (congrFun (congrArg Subtype.val hx) v)
      have hp : extendedDomainToReal G s p =
          extendedDomainToReal G s (extendedLaplacianHom G s f) := by
        have happly : reducedLaplacianR G s y = extendedDomainToReal G s p :=
          (reducedLaplacianREquiv G s hG).apply_symm_apply _
        rw [← happly, show y = fun v ↦ (f v : ℝ) from funext fun v ↦ (hf v).symm,
          reducedLaplacianR_intCast, extendedLaplacianHom_apply,
          extendedDomainToReal_intToExtendedDomain]
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨f, (extendedDomainToReal_injective G s hp).symm⟩
  · intro h
    choose y hy using fun v : NonSink G s ↦ QuotientAddGroup.mk_surjective (h.val v)
    have hint : ∀ v : Interior G s, ∃ n : ℤ, (n : ℝ) = reducedLaplacianR G s y v.val := fun v ↦
      exists_int_of_coe_addCircle_eq_zero (r := reducedLaplacianR G s y v.val) (by
        rw [coe_addCircle_reducedLaplacianR, show (fun w ↦ (y w : AddCircle (1 : ℝ))) = h.val from
          funext hy]
        exact (mem_harmonic_iff G s).mp h.property v)
    choose a ha using hint
    let p : ExtendedDomain G s := (a, fun v : Boundary G s ↦ reducedLaplacianR G s y v.val)
    have hreal : extendedDomainToReal G s p = reducedLaplacianR G s y := funext fun v ↦ by
      rcases isBoundary_or_isInterior G s v with hv | hv
      · exact extendedDomainToReal_apply_boundary G s p ⟨v, hv⟩
      · rw [extendedDomainToReal_apply_interior G s p ⟨v, hv⟩, ha ⟨v, hv⟩]
    refine ⟨Submodule.Quotient.mk p, Subtype.ext <| funext fun v ↦ ?_⟩
    rw [extendedSandpileToHarmonicCircle_mk, hreal]
    change (((reducedLaplacianREquiv G s hG).symm (reducedLaplacianREquiv G s hG y) v : ℝ) :
      AddCircle (1 : ℝ)) = h.val v
    rw [(reducedLaplacianREquiv G s hG).symm_apply_apply, hy v]

/-- Canonical `ℤ`-linear equivalence `G̃(Γ) ≃ₗ[ℤ] ℋ_{ℝ/ℤ}(Γ)`. -/
noncomputable def extendedSandpileEquivHarmonicCircle [Finite E(G)] (hG : G.Connected) :
    ExtendedSandpileGroup G s ≃ₗ[ℤ] Harmonic G s (AddCircle (1 : ℝ)) :=
  LinearEquiv.ofBijective (extendedSandpileToHarmonicCircle G s hG)
    (extendedSandpileToHarmonicCircle_bijective G s hG)

/-- Canonical `ℤ`-linear equivalence `ℋ_{ℝ/ℤ}(Γ) ≃ₗ[ℤ] G̃(Γ)`. -/
noncomputable def harmonicCircleEquivExtendedSandpile [Finite E(G)] (hG : G.Connected) :
    Harmonic G s (AddCircle (1 : ℝ)) ≃ₗ[ℤ] ExtendedSandpileGroup G s :=
  (extendedSandpileEquivHarmonicCircle G s hG).symm

@[simp, grind =]
theorem harmonicCircleEquivExtendedSandpile_symm_apply_mk [Finite E(G)] (hG : G.Connected)
    (p : ExtendedDomain G s) (v : NonSink G s) :
    ((harmonicCircleEquivExtendedSandpile G s hG).symm (Submodule.Quotient.mk p)).val v =
      ((reducedLaplacianREquiv G s hG).symm (extendedDomainToReal G s p) v : AddCircle (1 : ℝ)) :=
  rfl

/-- Forward evaluation of `harmonicCircleEquivExtendedSandpile` from any real lift `y` of `h`. -/
theorem harmonicCircleEquivExtendedSandpile_apply_of_lift [Finite E(G)] (hG : G.Connected)
    (h : Harmonic G s (AddCircle (1 : ℝ))) (y : NonSink G s → ℝ)
    (hy : ∀ v, (y v : AddCircle (1 : ℝ)) = h.val v) (a : Interior G s → ℤ)
    (ha : ∀ v, (a v : ℝ) = reducedLaplacianR G s y v.val) :
    harmonicCircleEquivExtendedSandpile G s hG h =
      Submodule.Quotient.mk (a, fun v : Boundary G s ↦ reducedLaplacianR G s y v.val) := by
  apply (harmonicCircleEquivExtendedSandpile G s hG).symm.injective
  rw [(harmonicCircleEquivExtendedSandpile G s hG).symm_apply_apply]
  apply Subtype.ext; ext v
  rw [harmonicCircleEquivExtendedSandpile_symm_apply_mk]
  have hreal : extendedDomainToReal G s (a, fun w : Boundary G s ↦ reducedLaplacianR G s y w.val) =
      reducedLaplacianR G s y := funext fun w ↦ by
    rcases isBoundary_or_isInterior G s w with hw | hw
    · exact extendedDomainToReal_apply_boundary G s _ ⟨w, hw⟩
    · rw [extendedDomainToReal_apply_interior G s _ ⟨w, hw⟩, ha ⟨w, hw⟩]
  rw [hreal]
  change h.val v = (((reducedLaplacianREquiv G s hG).symm (reducedLaplacianREquiv G s hG y) v : ℝ) :
    AddCircle (1 : ℝ))
  rw [(reducedLaplacianREquiv G s hG).symm_apply_apply, hy v]

/-- Explicit `ℤ`-linear map `G(Γ) →ₗ[ℤ] ker(Δ ⊗ ℝ/ℤ)` sending `[f]` to `(Δ ⊗ ℝ)⁻¹(f) mod ℤ`. -/
noncomputable def sandpileToStrictlyHarmonicCircle [Finite E(G)] (hG : G.Connected) :
    SandpileGroup G s →ₗ[ℤ] StrictlyHarmonic G s (AddCircle (1 : ℝ)) :=
  let φ : (NonSink G s → ℤ) →ₗ[ℤ] StrictlyHarmonic G s (AddCircle (1 : ℝ)) :=
    { toFun := fun f ↦
        ⟨fun v ↦ ((reducedLaplacianREquiv G s hG).symm (fun w ↦ (f w : ℝ)) v :
            AddCircle (1 : ℝ)), (mem_strictlyHarmonic_iff G s).mpr fun v ↦ by
          rw [← coe_addCircle_reducedLaplacianR]
          have happly : reducedLaplacianR G s
              ((reducedLaplacianREquiv G s hG).symm (fun w ↦ (f w : ℝ))) = fun w ↦ (f w : ℝ) :=
            (reducedLaplacianREquiv G s hG).apply_symm_apply _
          rw [happly]
          exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨f v, by simp⟩⟩
      map_add' := fun f g ↦ Subtype.ext <| funext fun v ↦ by
        have h : (fun w ↦ ((f w + g w : ℤ) : ℝ)) =
            (fun w ↦ (f w : ℝ)) + (fun w ↦ (g w : ℝ)) := funext fun _ ↦ by simp
        change (((reducedLaplacianREquiv G s hG).symm (fun w ↦ ((f w + g w : ℤ) : ℝ)) v : ℝ) :
          AddCircle (1 : ℝ)) = _
        rw [h, map_add, Pi.add_apply, AddCircle.coe_add]; rfl
      map_smul' := fun c f ↦ Subtype.ext <| funext fun v ↦ by
        have h : (fun w ↦ ((c • f w : ℤ) : ℝ)) = c • (fun w ↦ (f w : ℝ)) :=
          funext fun _ ↦ by simp [zsmul_eq_mul]
        change (((reducedLaplacianREquiv G s hG).symm (fun w ↦ ((c • f w : ℤ) : ℝ)) v : ℝ) :
          AddCircle (1 : ℝ)) = _
        rw [h, map_zsmul, Pi.smul_apply, AddCircle.coe_zsmul]; rfl }
  Submodule.liftQ _ φ fun g ⟨u, hu⟩ ↦ by
    rw [LinearMap.mem_ker]; apply Subtype.ext; ext v
    change (((reducedLaplacianREquiv G s hG).symm (fun w ↦ (g w : ℝ)) v : ℝ) :
      AddCircle (1 : ℝ)) = 0
    rw [← hu, ← reducedLaplacianR_intCast G s u]
    change (((reducedLaplacianREquiv G s hG).symm
      (reducedLaplacianREquiv G s hG (fun w ↦ (u w : ℝ))) v : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [(reducedLaplacianREquiv G s hG).symm_apply_apply]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨u v, by simp⟩

@[simp, grind =]
theorem sandpileToStrictlyHarmonicCircle_mk [Finite E(G)] (hG : G.Connected)
    (f : NonSink G s → ℤ) (v : NonSink G s) :
    (sandpileToStrictlyHarmonicCircle G s hG (Submodule.Quotient.mk f)).val v =
      ((reducedLaplacianREquiv G s hG).symm (fun w ↦ (f w : ℝ)) v : AddCircle (1 : ℝ)) := rfl

theorem sandpileToStrictlyHarmonicCircle_bijective [Finite E(G)] (hG : G.Connected) :
    Function.Bijective (sandpileToStrictlyHarmonicCircle G s hG) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      rw [LinearMap.mem_ker] at hx
      set y := (reducedLaplacianREquiv G s hG).symm (fun w ↦ (f w : ℝ))
      choose u hu using fun v : NonSink G s ↦
        exists_int_of_coe_addCircle_eq_zero (congrFun (congrArg Subtype.val hx) v)
      have hf : f = reducedLaplacianHom G s ℤ u := funext fun v ↦ Int.cast_injective <| by
        have happly : reducedLaplacianR G s y = fun w ↦ (f w : ℝ) :=
          (reducedLaplacianREquiv G s hG).apply_symm_apply _
        have hv := congrFun happly v
        rw [show y = fun w ↦ (u w : ℝ) from funext fun w ↦ (hu w).symm,
          reducedLaplacianR_intCast] at hv
        exact hv.symm
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨u, hf.symm⟩
  · intro h
    choose y hy using fun v : NonSink G s ↦ QuotientAddGroup.mk_surjective (h.val v)
    have hint : ∀ v : NonSink G s, ∃ n : ℤ, (n : ℝ) = reducedLaplacianR G s y v := fun v ↦
      exists_int_of_coe_addCircle_eq_zero (r := reducedLaplacianR G s y v) (by
        rw [coe_addCircle_reducedLaplacianR, show (fun w ↦ (y w : AddCircle (1 : ℝ))) = h.val from
          funext hy]
        exact (mem_strictlyHarmonic_iff G s).mp h.property v)
    choose f hf using hint
    refine ⟨Submodule.Quotient.mk f, Subtype.ext <| funext fun v ↦ ?_⟩
    rw [sandpileToStrictlyHarmonicCircle_mk, show (fun w ↦ (f w : ℝ)) = reducedLaplacianR G s y from
      funext hf]
    change (((reducedLaplacianREquiv G s hG).symm (reducedLaplacianREquiv G s hG y) v : ℝ) :
      AddCircle (1 : ℝ)) = h.val v
    rw [(reducedLaplacianREquiv G s hG).symm_apply_apply, hy v]

/-- Canonical `ℤ`-linear equivalence `G(Γ) ≃ₗ[ℤ] ker(Δ ⊗ ℝ/ℤ)`. -/
noncomputable def sandpileGroupEquivStrictlyHarmonicCircle [Finite E(G)] (hG : G.Connected) :
    SandpileGroup G s ≃ₗ[ℤ] StrictlyHarmonic G s (AddCircle (1 : ℝ)) :=
  LinearEquiv.ofBijective (sandpileToStrictlyHarmonicCircle G s hG)
    (sandpileToStrictlyHarmonicCircle_bijective G s hG)

@[simp, grind =]
theorem sandpileGroupEquivStrictlyHarmonicCircle_apply_mk [Finite E(G)] (hG : G.Connected)
    (f : NonSink G s → ℤ) (v : NonSink G s) :
    (sandpileGroupEquivStrictlyHarmonicCircle G s hG (Submodule.Quotient.mk f)).val v =
      ((reducedLaplacianREquiv G s hG).symm (fun w ↦ (f w : ℝ)) v : AddCircle (1 : ℝ)) := rfl

/-- Compatibility square between `G(Γ) ≃ₗ[ℤ] ker(Δ ⊗ ℝ/ℤ)` and `G̃(Γ) ≃ₗ[ℤ] ℋ_{ℝ/ℤ}(Γ)`. -/
theorem strictlyHarmonicIncl_sandpileGroupEquivStrictlyHarmonicCircle [Finite E(G)]
    (hG : G.Connected) (x : SandpileGroup G s) :
    strictlyHarmonicIncl G s (AddCircle (1 : ℝ))
        (sandpileGroupEquivStrictlyHarmonicCircle G s hG x) =
      (harmonicCircleEquivExtendedSandpile G s hG).symm (sandpileToExtended G s x) := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    apply Subtype.ext; ext v
    rw [strictlyHarmonicIncl_apply, sandpileGroupEquivStrictlyHarmonicCircle_apply_mk,
      sandpileToExtended_mk, harmonicCircleEquivExtendedSandpile_symm_apply_mk,
      extendedDomainToReal_intToExtendedDomain]

end HarmonicIsomorphisms

/-! ### 5. Exact Sequences for Harmonic Functions and Boundary Generation -/

section ExactSequences

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G))

/-- The interior Laplacian cokernel `Coker(Δ°) = ℤ^{Γ°} / Δ°(ℤ^Γ)`. -/
abbrev CokerInterior : Type u :=
  (Interior G s → ℤ) ⧸ LinearMap.range (interiorLaplacianHom G s ℤ)

/-- Canonical inclusion `ℋ_ℤ(Γ) →ₗ[ℤ] ℋ_ℝ(Γ)` induced by `ℤ → ℝ`. -/
noncomputable def harmonicZToR : Harmonic G s ℤ →ₗ[ℤ] Harmonic G s ℝ where
  toFun h :=
    ⟨fun v ↦ (h.val v : ℝ), (mem_harmonic_iff G s).mpr fun v ↦ by
      rw [← reducedLaplacianR_eq_hom, reducedLaplacianR_intCast]
      dsimp only
      rw [(mem_harmonic_iff G s).mp h.property v, Int.cast_zero]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by simp
  map_smul' c h := Subtype.ext <| funext fun v ↦ by
    change (((c • h.val) v : ℤ) : ℝ) = c • (h.val v : ℝ)
    simp [zsmul_eq_mul]

@[simp, grind =]
theorem harmonicZToR_apply (h : Harmonic G s ℤ) (v : NonSink G s) :
    (harmonicZToR G s h).val v = (h.val v : ℝ) := rfl

theorem harmonicZToR_injective : Function.Injective (harmonicZToR G s) := fun _ _ hh ↦
  Subtype.ext <| funext fun v ↦ Int.cast_injective (congrFun (congrArg Subtype.val hh) v)

/-- Canonical reduction `ℋ_ℝ(Γ) →ₗ[ℤ] ℋ_{ℝ/ℤ}(Γ)` induced by `ℝ → ℝ/ℤ`. -/
noncomputable def harmonicRToCircle : Harmonic G s ℝ →ₗ[ℤ] Harmonic G s (AddCircle (1 : ℝ)) where
  toFun h :=
    ⟨fun v ↦ (h.val v : AddCircle (1 : ℝ)), (mem_harmonic_iff G s).mpr fun v ↦ by
      rw [← coe_addCircle_reducedLaplacianR, reducedLaplacianR_eq_hom,
        (mem_harmonic_iff G s).mp h.property v, AddCircle.coe_zero]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ rfl

@[simp, grind =]
theorem harmonicRToCircle_apply (h : Harmonic G s ℝ) (v : NonSink G s) :
    (harmonicRToCircle G s h).val v = (h.val v : AddCircle (1 : ℝ)) := rfl

/-- Exactness of `0 → ℋ_ℤ(Γ) → ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ)` at `ℋ_ℝ(Γ)`. -/
theorem exact_harmonicZToR_harmonicRToCircle :
    Function.Exact (harmonicZToR G s) (harmonicRToCircle G s) := fun h ↦ by
  refine ⟨fun hh ↦ ?_, ?_⟩
  · choose f hf using fun v : NonSink G s ↦
      exists_int_of_coe_addCircle_eq_zero (congrFun (congrArg Subtype.val hh) v)
    have hfH : f ∈ Harmonic G s ℤ := (mem_harmonic_iff G s).mpr fun v ↦
      Int.cast_injective (α := ℝ) <| by
        rw [Int.cast_zero, ← congrFun (reducedLaplacianR_intCast G s f) v.val,
          show (fun w ↦ (f w : ℝ)) = h.val from funext hf, reducedLaplacianR_eq_hom]
        exact (mem_harmonic_iff G s).mp h.property v
    exact ⟨⟨f, hfH⟩, Subtype.ext <| funext hf⟩
  · rintro ⟨f, rfl⟩
    apply Subtype.ext; ext v
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨f.val v, by simp⟩

/-- Every circle-valued harmonic function admits a real lift whose interior Laplacian is integral.
-/
theorem exists_lift_interiorLaplacian (h : Harmonic G s (AddCircle (1 : ℝ))) :
    ∃ y : NonSink G s → ℝ, (∀ v, (y v : AddCircle (1 : ℝ)) = h.val v) ∧
      ∀ v : Interior G s, ∃ n : ℤ, (n : ℝ) = interiorLaplacianHom G s ℝ y v := by
  choose y hy using fun v : NonSink G s ↦ QuotientAddGroup.mk_surjective (h.val v)
  refine ⟨y, hy, fun v ↦ exists_int_of_coe_addCircle_eq_zero ?_⟩
  rw [interiorLaplacianHom_apply, ← reducedLaplacianR_eq_hom, coe_addCircle_reducedLaplacianR,
    show (fun w ↦ (y w : AddCircle (1 : ℝ))) = h.val from funext hy]
  exact (mem_harmonic_iff G s).mp h.property v

private lemma cokerInterior_mk_eq_of_lift {y₁ y₂ : NonSink G s → ℝ} {a₁ a₂ : Interior G s → ℤ}
    (hdiff : ∀ v, (y₁ v : AddCircle (1 : ℝ)) = (y₂ v : AddCircle (1 : ℝ)))
    (ha₁ : ∀ v, (a₁ v : ℝ) = interiorLaplacianHom G s ℝ y₁ v)
    (ha₂ : ∀ v, (a₂ v : ℝ) = interiorLaplacianHom G s ℝ y₂ v) :
    (Submodule.Quotient.mk a₁ : CokerInterior G s) = Submodule.Quotient.mk a₂ := by
  have hint : ∀ v : NonSink G s, ∃ n : ℤ, (n : ℝ) = y₁ v - y₂ v := fun v ↦
    exists_int_of_coe_addCircle_eq_zero (r := y₁ v - y₂ v) (by
      rw [AddCircle.coe_sub, hdiff v, sub_self])
  choose f hf using hint
  rw [Submodule.Quotient.eq]
  refine ⟨f, funext fun v ↦ Int.cast_injective (α := ℝ) ?_⟩
  rw [interiorLaplacianHom_apply, ← congrFun (reducedLaplacianR_intCast G s f) v.val,
    show (fun w ↦ (f w : ℝ)) = y₁ - y₂ from funext hf, reducedLaplacianR_eq_hom,
    map_sub, Pi.sub_apply, ← interiorLaplacianHom_apply G s ℝ y₁ v,
    ← interiorLaplacianHom_apply G s ℝ y₂ v, ← ha₁ v, ← ha₂ v, Pi.sub_apply, Int.cast_sub]

/-- Connecting homomorphism `ℋ_{ℝ/ℤ}(Γ) →ₗ[ℤ] Coker(Δ°)` sending `h` to `[Δ° h̃]`. -/
noncomputable def harmonicCircleToCokerInterior :
    Harmonic G s (AddCircle (1 : ℝ)) →ₗ[ℤ] CokerInterior G s where
  toFun h :=
    let hy := exists_lift_interiorLaplacian G s h
    Submodule.Quotient.mk fun v ↦ (hy.choose_spec.2 v).choose
  map_add' h₁ h₂ := by
    let hy₁ := exists_lift_interiorLaplacian G s h₁
    let hy₂ := exists_lift_interiorLaplacian G s h₂
    let hy₁₂ := exists_lift_interiorLaplacian G s (h₁ + h₂)
    change (Submodule.Quotient.mk _ : CokerInterior G s) =
      Submodule.Quotient.mk ((fun v ↦ (hy₁.choose_spec.2 v).choose) +
        (fun v ↦ (hy₂.choose_spec.2 v).choose))
    refine cokerInterior_mk_eq_of_lift G s (y₁ := hy₁₂.choose) (y₂ := hy₁.choose + hy₂.choose)
      (fun v ↦ by
        rw [hy₁₂.choose_spec.1 v, Pi.add_apply, AddCircle.coe_add, hy₁.choose_spec.1 v,
          hy₂.choose_spec.1 v]; rfl)
      (fun v ↦ (hy₁₂.choose_spec.2 v).choose_spec)
      (fun v ↦ by
        simp only [Pi.add_apply, Int.cast_add, map_add, (hy₁.choose_spec.2 v).choose_spec,
          (hy₂.choose_spec.2 v).choose_spec])
  map_smul' c h := by
    let hy := exists_lift_interiorLaplacian G s h
    let hyc := exists_lift_interiorLaplacian G s (c • h)
    change (Submodule.Quotient.mk _ : CokerInterior G s) =
      Submodule.Quotient.mk (c • fun v ↦ (hy.choose_spec.2 v).choose)
    refine cokerInterior_mk_eq_of_lift G s (y₁ := hyc.choose) (y₂ := c • hy.choose)
      (fun v ↦ by
        rw [hyc.choose_spec.1 v, Pi.smul_apply, AddCircle.coe_zsmul, hy.choose_spec.1 v]; rfl)
      (fun v ↦ (hyc.choose_spec.2 v).choose_spec)
      (fun v ↦ by
        have hv := (hy.choose_spec.2 v).choose_spec
        rw [map_zsmul, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
          Int.cast_id, hv])

/-- Explicit evaluation of `harmonicCircleToCokerInterior` from any real lift `y` of `h`. -/
theorem harmonicCircleToCokerInterior_apply_of_lift (h : Harmonic G s (AddCircle (1 : ℝ)))
    (y : NonSink G s → ℝ) (hy : ∀ v, (y v : AddCircle (1 : ℝ)) = h.val v) (a : Interior G s → ℤ)
    (ha : ∀ v, (a v : ℝ) = interiorLaplacianHom G s ℝ y v) :
    harmonicCircleToCokerInterior G s h = Submodule.Quotient.mk a := by
  let h0 := exists_lift_interiorLaplacian G s h
  exact cokerInterior_mk_eq_of_lift G s (y₁ := h0.choose) (y₂ := y)
    (fun v ↦ (h0.choose_spec.1 v).trans (hy v).symm)
    (fun v ↦ (h0.choose_spec.2 v).choose_spec) ha

/-- Exactness of `ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ) → Coker(Δ°)` at `ℋ_{ℝ/ℤ}(Γ)`. -/
theorem exact_harmonicRToCircle_harmonicCircleToCokerInterior :
    Function.Exact (harmonicRToCircle G s) (harmonicCircleToCokerInterior G s) := fun h ↦ by
  refine ⟨fun hh ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hint⟩ := exists_lift_interiorLaplacian G s h
    choose a ha using hint
    rw [harmonicCircleToCokerInterior_apply_of_lift G s h y hy a ha,
      Submodule.Quotient.mk_eq_zero] at hh
    rcases hh with ⟨f, hf⟩
    let y' : NonSink G s → ℝ := y - fun v ↦ (f v : ℝ)
    have hy'H : y' ∈ Harmonic G s ℝ := (mem_harmonic_iff G s).mpr fun v ↦ by
      simp only [y', map_sub, Pi.sub_apply]
      rw [← congrFun (reducedLaplacianR_eq_hom G s (fun w ↦ (f w : ℝ))) v.val,
        reducedLaplacianR_intCast]
      dsimp only
      rw [← interiorLaplacianHom_apply G s ℤ f v, hf,
        ← interiorLaplacianHom_apply G s ℝ y v, ← ha v, sub_self]
    refine ⟨⟨y', hy'H⟩, Subtype.ext <| funext fun v ↦ ?_⟩
    rw [harmonicRToCircle_apply]
    simp only [y', Pi.sub_apply, AddCircle.coe_sub, hy v]
    rw [(AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨f v, by simp⟩, sub_zero]
  · rintro ⟨f, rfl⟩
    rw [harmonicCircleToCokerInterior_apply_of_lift G s _ f.val (fun _ ↦ rfl) 0 fun v ↦ by
      simp [(mem_harmonic_iff G s).mp f.property v]]
    exact Submodule.Quotient.mk_zero _

/-- On a finite connected multigraph, `ℋ_{ℝ/ℤ}(Γ) →ₗ[ℤ] Coker(Δ°)` is surjective. -/
theorem harmonicCircleToCokerInterior_surjective [Finite E(G)] (hG : G.Connected) :
    Function.Surjective (harmonicCircleToCokerInterior G s) := fun q ↦ by
  induction q using Submodule.Quotient.induction_on with
  | H a =>
    let x : NonSink G s → ℝ := extendedDomainToReal G s (a, 0)
    let y : NonSink G s → ℝ := (reducedLaplacianREquiv G s hG).symm x
    have hyx : reducedLaplacianR G s y = x := (reducedLaplacianREquiv G s hG).apply_symm_apply x
    have hH : (fun v ↦ (y v : AddCircle (1 : ℝ))) ∈ Harmonic G s (AddCircle (1 : ℝ)) :=
      (mem_harmonic_iff G s).mpr fun v ↦ by
        rw [← coe_addCircle_reducedLaplacianR, hyx]
        simp only [x, extendedDomainToReal_apply_interior]
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨a v, by simp⟩
    refine ⟨⟨fun v ↦ (y v : AddCircle (1 : ℝ)), hH⟩, ?_⟩
    exact harmonicCircleToCokerInterior_apply_of_lift G s _ y (fun _ ↦ rfl) a fun v ↦ by
      rw [interiorLaplacianHom_apply, ← reducedLaplacianR_eq_hom, hyx]
      exact (extendedDomainToReal_apply_interior G s (a, 0) v).symm

/-- The connected identity subgroup `G̃₀(Γ) = im(ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ))` inside `ℋ_{ℝ/ℤ}(Γ)`. -/
noncomputable def connectedExtendedSubgroup : Submodule ℤ (Harmonic G s (AddCircle (1 : ℝ))) :=
  LinearMap.range (harmonicRToCircle G s)

theorem connectedExtendedSubgroup_def :
    connectedExtendedSubgroup G s = LinearMap.range (harmonicRToCircle G s) := rfl

/-- Canonical isomorphism `ℋ_ℝ(Γ) / ℋ_ℤ(Γ) ≃ₗ[ℤ] G̃₀(Γ)`. -/
noncomputable def harmonicRQuotZEquivConnected :
    (Harmonic G s ℝ ⧸ LinearMap.range (harmonicZToR G s)) ≃ₗ[ℤ] connectedExtendedSubgroup G s :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp
    (exact_harmonicZToR_harmonicRToCircle G s)).symm).trans
      (harmonicRToCircle G s).quotKerEquivRange

/-- Canonical isomorphism `ℋ_{ℝ/ℤ}(Γ) / G̃₀(Γ) ≃ₗ[ℤ] Coker(Δ°)` on a finite connected graph. -/
noncomputable def harmonicCircleQuotConnectedEquivCokerInterior [Finite E(G)] (hG : G.Connected) :
    (Harmonic G s (AddCircle (1 : ℝ)) ⧸ connectedExtendedSubgroup G s) ≃ₗ[ℤ] CokerInterior G s :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp
    (exact_harmonicRToCircle_harmonicCircleToCokerInterior G s)).symm).trans
      ((harmonicCircleToCokerInterior G s).quotKerEquivOfSurjective
        (harmonicCircleToCokerInterior_surjective G s hG))

/-- Boundary Laplacian restriction `ℋ_ℤ(Γ) →ₗ[ℤ] ℤ^{∂Γ}` sending `h` to `(Δ h)|_{∂Γ}`. -/
noncomputable def harmonicZToBoundary : Harmonic G s ℤ →ₗ[ℤ] (Boundary G s → ℤ) where
  toFun h v := reducedLaplacianHom G s ℤ h.val v.val
  map_add' h₁ h₂ :=
      funext fun v ↦ congrFun (map_add (reducedLaplacianHom G s ℤ) h₁.val h₂.val) v.val
  map_smul' c h := funext fun v ↦ congrFun (map_smul (reducedLaplacianHom G s ℤ) c h.val) v.val

@[simp, grind =]
theorem harmonicZToBoundary_apply (h : Harmonic G s ℤ) (v : Boundary G s) :
    harmonicZToBoundary G s h v = reducedLaplacianHom G s ℤ h.val v.val := rfl

theorem harmonicZToBoundary_injective [Finite E(G)] (hG : G.Connected) :
    Function.Injective (harmonicZToBoundary G s) := fun h₁ h₂ hh ↦ Subtype.ext <|
  reducedLaplacianHom_int_injective G s hG <| funext fun v ↦ by
    rcases isBoundary_or_isInterior G s v with hv | hv
    · exact congrFun hh ⟨v, hv⟩
    · rw [(mem_harmonic_iff G s).mp h₁.property ⟨v, hv⟩,
        (mem_harmonic_iff G s).mp h₂.property ⟨v, hv⟩]

/-- The boundary sand-addition homomorphism `ℤ^{∂Γ} →ₗ[ℤ] G(Γ)`. -/
noncomputable def boundaryToSandpile : (Boundary G s → ℤ) →ₗ[ℤ] SandpileGroup G s :=
  (Submodule.mkQ _).comp (extendBoundaryByZero G s)

@[simp, grind =]
theorem boundaryToSandpile_apply (b : Boundary G s → ℤ) :
    boundaryToSandpile G s b = Submodule.Quotient.mk (extendBoundaryByZero G s b) := rfl

/-- Exactness of `0 → ℋ_ℤ(Γ) → ℤ^{∂Γ} → G(Γ)` at `ℤ^{∂Γ}`. -/
theorem exact_harmonicZToBoundary_boundaryToSandpile :
    Function.Exact (harmonicZToBoundary G s) (boundaryToSandpile G s) := fun b ↦ by
  rw [boundaryToSandpile_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    have hH : h ∈ Harmonic G s ℤ := (mem_harmonic_iff G s).mpr fun v ↦ by
      rw [hh, extendBoundaryByZero_apply_interior]
    exact ⟨⟨h, hH⟩, funext fun v ↦ by
      rw [harmonicZToBoundary_apply, hh, extendBoundaryByZero_apply_boundary]⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h.val, funext fun v ↦ ?_⟩
    rcases isBoundary_or_isInterior G s v with hv | hv
    · rw [extendBoundaryByZero_apply_boundary G s _ ⟨v, hv⟩, harmonicZToBoundary_apply]
    · rw [extendBoundaryByZero_apply_interior G s _ ⟨v, hv⟩,
        (mem_harmonic_iff G s).mp h.property ⟨v, hv⟩]

/-- The interior restriction homomorphism `G(Γ) →ₗ[ℤ] Coker(Δ°)` sending `[f]` to `[f|_{Γ°}]`. -/
noncomputable def sandpileToCokerInterior : SandpileGroup G s →ₗ[ℤ] CokerInterior G s :=
  let res : (NonSink G s → ℤ) →ₗ[ℤ] (Interior G s → ℤ) :=
    { toFun := fun f v ↦ f v.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Submodule.liftQ _ ((Submodule.mkQ _).comp res) fun g ⟨u, hu⟩ ↦ by
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (fun v : Interior G s ↦ g v.val) : CokerInterior G s) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨u, funext fun v ↦ congrFun hu v.val⟩

@[simp, grind =]
theorem sandpileToCokerInterior_mk (f : NonSink G s → ℤ) :
    sandpileToCokerInterior G s (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (fun v : Interior G s ↦ f v.val) := rfl

theorem sandpileToCokerInterior_surjective : Function.Surjective (sandpileToCokerInterior G s) :=
    fun q ↦ by
  induction q using Submodule.Quotient.induction_on with
  | H a =>
    refine ⟨Submodule.Quotient.mk ((splitLinearEquiv G s ℤ ℤ).symm (a, 0)), ?_⟩
    rw [sandpileToCokerInterior_mk]
    congr 1
    exact funext fun v ↦ splitLinearEquiv_symm_apply_interior G s ℤ ℤ (a, 0) v

/-- The interior Laplacian cokernel `Coker(Δ°)` of a finite connected multigraph is finite. -/
theorem finite_cokerInterior [Finite E(G)] (hG : G.Connected) : Finite (CokerInterior G s) := by
  have := finite_sandpileGroup G s hG
  exact Finite.of_surjective (sandpileToCokerInterior G s) (sandpileToCokerInterior_surjective G s)

/-- Exactness of `ℤ^{∂Γ} → G(Γ) → Coker(Δ°) → 0` at `G(Γ)`. -/
theorem exact_boundaryToSandpile_sandpileToCokerInterior :
    Function.Exact (boundaryToSandpile G s) (sandpileToCokerInterior G s) := fun x ↦ by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [sandpileToCokerInterior_mk, Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨u, hu⟩
      let g : NonSink G s → ℤ := f - reducedLaplacianHom G s ℤ u
      let b : Boundary G s → ℤ := fun v ↦ g v.val
      refine ⟨b, ?_⟩
      rw [boundaryToSandpile_apply, Submodule.Quotient.eq]
      have hgb : extendBoundaryByZero G s b = g := funext fun v ↦ by
        rcases isBoundary_or_isInterior G s v with hv | hv
        · exact extendBoundaryByZero_apply_boundary G s b ⟨v, hv⟩
        · rw [extendBoundaryByZero_apply_interior G s b ⟨v, hv⟩]
          have huv := congrFun hu ⟨v, hv⟩
          change 0 = f v - reducedLaplacianHom G s ℤ u v
          rw [← interiorLaplacianHom_apply G s ℤ u ⟨v, hv⟩, huv, sub_self]
      rw [hgb]
      exact ⟨-u, by simp [g]⟩
    · rintro ⟨b, hb⟩
      rw [← hb, boundaryToSandpile_apply, sandpileToCokerInterior_mk, Submodule.Quotient.mk_eq_zero]
      exact ⟨0, funext fun v ↦ by simp⟩

/-- The boundary-generated subgroup `G₀(Γ) = im(ℤ^{∂Γ} → G(Γ))` of `G(Γ)`. -/
noncomputable def boundaryGeneratedSubgroup : Submodule ℤ (SandpileGroup G s) :=
  LinearMap.range (boundaryToSandpile G s)

theorem boundaryGeneratedSubgroup_def :
    boundaryGeneratedSubgroup G s = LinearMap.range (boundaryToSandpile G s) := rfl

/-- Canonical isomorphism `G(Γ) / G₀(Γ) ≃ₗ[ℤ] Coker(Δ°)`. -/
noncomputable def sandpileQuotBoundaryEquivCokerInterior :
    (SandpileGroup G s ⧸ boundaryGeneratedSubgroup G s) ≃ₗ[ℤ] CokerInterior G s :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp
    (exact_boundaryToSandpile_sandpileToCokerInterior G s)).symm).trans
      ((sandpileToCokerInterior G s).quotKerEquivOfSurjective
        (sandpileToCokerInterior_surjective G s))

/-- Compatibility triangle linking the maps to `Coker(Δ°)` from `G(Γ)` and `ℋ_{ℝ/ℤ}(Γ)`. -/
theorem harmonicCircleToCokerInterior_strictlyHarmonic [Finite E(G)] (hG : G.Connected)
    (x : SandpileGroup G s) :
    harmonicCircleToCokerInterior G s
        (strictlyHarmonicIncl G s (AddCircle (1 : ℝ))
          (sandpileGroupEquivStrictlyHarmonicCircle G s hG x)) =
      sandpileToCokerInterior G s x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    let y := (reducedLaplacianREquiv G s hG).symm (fun w ↦ (f w : ℝ))
    have hy : reducedLaplacianR G s y = fun w ↦ (f w : ℝ) :=
      (reducedLaplacianREquiv G s hG).apply_symm_apply _
    rw [sandpileToCokerInterior_mk]
    exact harmonicCircleToCokerInterior_apply_of_lift G s _ y (fun _ ↦ rfl) (fun v ↦ f v.val)
      fun v ↦ by rw [interiorLaplacianHom_apply, ← reducedLaplacianR_eq_hom, hy]

/-- Under `G(Γ) ↪ ℋ_{ℝ/ℤ}(Γ)`, the boundary-generated subgroup satisfies
`G₀(Γ) = G̃₀(Γ) ∩ G(Γ)`. -/
theorem mem_boundaryGeneratedSubgroup_iff_mem_connectedExtendedSubgroup [Finite E(G)]
    (hG : G.Connected) (x : SandpileGroup G s) :
    x ∈ boundaryGeneratedSubgroup G s ↔
      strictlyHarmonicIncl G s (AddCircle (1 : ℝ))
        (sandpileGroupEquivStrictlyHarmonicCircle G s hG x) ∈ connectedExtendedSubgroup G s := by
  rw [boundaryGeneratedSubgroup_def, connectedExtendedSubgroup_def,
    ← LinearMap.exact_iff.mp (exact_boundaryToSandpile_sandpileToCokerInterior G s),
    ← LinearMap.exact_iff.mp (exact_harmonicRToCircle_harmonicCircleToCokerInterior G s),
    LinearMap.mem_ker, LinearMap.mem_ker, harmonicCircleToCokerInterior_strictlyHarmonic G s hG x]

/-- When `G(Γ)` is generated at the boundary, `G̃₀(Γ)` equals all of `ℋ_{ℝ/ℤ}(Γ)`. -/
theorem connectedExtendedSubgroup_eq_top_of_boundaryGenerated
    (hsurj : Function.Surjective (boundaryToSandpile G s)) :
    connectedExtendedSubgroup G s = ⊤ := by
  have hzero : ∀ q : CokerInterior G s, q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := sandpileToCokerInterior_surjective G s q
    obtain ⟨b, rfl⟩ := hsurj x
    exact (exact_boundaryToSandpile_sandpileToCokerInterior G s _).mpr ⟨b, rfl⟩
  rw [connectedExtendedSubgroup_def,
    ← LinearMap.exact_iff.mp (exact_harmonicRToCircle_harmonicCircleToCokerInterior G s),
    Submodule.eq_top_iff']
  intro h
  exact hzero (harmonicCircleToCokerInterior G s h)

/-- If `G(Γ)` is generated by adding sand at the boundary, then
`ℋ_ℝ(Γ) / ℋ_ℤ(Γ) ≃ₗ[ℤ] ℋ_{ℝ/ℤ}(Γ)`. -/
noncomputable def harmonicRQuotZEquivHarmonicCircleOfBoundaryGenerated
    (hsurj : Function.Surjective (boundaryToSandpile G s)) :
    (Harmonic G s ℝ ⧸ LinearMap.range (harmonicZToR G s)) ≃ₗ[ℤ]
      Harmonic G s (AddCircle (1 : ℝ)) :=
  (harmonicRQuotZEquivConnected G s).trans
    (LinearEquiv.ofTop (connectedExtendedSubgroup G s)
      (connectedExtendedSubgroup_eq_top_of_boundaryGenerated G s hsurj))

/-- If `G` is finite and connected and `G(Γ)` is generated by adding sand at the boundary, then
`ℋ_ℝ(Γ) / ℋ_ℤ(Γ) ≃ₗ[ℤ] G̃(Γ)`. -/
noncomputable def harmonicRQuotZEquivExtendedSandpileOfBoundaryGenerated [Finite E(G)]
    (hG : G.Connected) (hsurj : Function.Surjective (boundaryToSandpile G s)) :
    (Harmonic G s ℝ ⧸ LinearMap.range (harmonicZToR G s)) ≃ₗ[ℤ] ExtendedSandpileGroup G s :=
  (harmonicRQuotZEquivHarmonicCircleOfBoundaryGenerated G s hsurj).trans
    (harmonicCircleEquivExtendedSandpile G s hG)

end ExactSequences

/-! ### 6. Topological Identity Component of `ℋ_{ℝ/ℤ}(Γ)` -/

section ConnectedComponentTopology

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G))

/-- The reduction homomorphism `ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ)` is continuous. -/
theorem continuous_harmonicRToCircle : Continuous (harmonicRToCircle G s) :=
  continuous_induced_rng.mpr <|
    continuous_pi fun v ↦
      QuotientAddGroup.continuous_mk.comp ((continuous_apply v).comp continuous_subtypeVal)

/-- The subgroup `G̃₀(Γ) = im(ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ))` is connected. -/
theorem isConnected_connectedExtendedSubgroup :
    IsConnected (connectedExtendedSubgroup G s : Set (Harmonic G s (AddCircle (1 : ℝ)))) := by
  refine ⟨⟨0, (connectedExtendedSubgroup G s).zero_mem⟩, isPreconnected_of_forall 0 fun y hy ↦ ?_⟩
  rcases hy with ⟨h, rfl⟩
  let γ : ℝ → Harmonic G s (AddCircle (1 : ℝ)) := fun t ↦
    harmonicRToCircle G s
      ⟨t • h.val, (mem_harmonicR_iff_mem_harmonic G s).mp
        ((HarmonicR G s).smul_mem t ((mem_harmonicR_iff_mem_harmonic G s).mpr h.property))⟩
  have hγ : Continuous γ :=
    (continuous_harmonicRToCircle G s).comp <|
      Continuous.subtype_mk (continuous_pi fun v ↦ continuous_id.mul continuous_const) _
  refine ⟨Set.range γ, ?_, ⟨0, ?_⟩, ⟨1, ?_⟩, isPreconnected_range hγ⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · apply Subtype.ext; ext v
    simp [γ]
  · apply Subtype.ext; ext v
    simp [γ]

/-- The subgroup `G̃₀(Γ) = im(ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ))` is open in `ℋ_{ℝ/ℤ}(Γ)`. -/
theorem isOpen_connectedExtendedSubgroup :
    IsOpen (connectedExtendedSubgroup G s : Set (Harmonic G s (AddCircle (1 : ℝ)))) := by
  let M : ℝ :=
    1 + ∑ v : NonSink G s, ∑ w : NonSink G s, |(reducedLaplacianMatrix G s v w : ℝ)|
  have hM_ge : 1 ≤ M := by
    have hsum :
        0 ≤ ∑ v : NonSink G s, ∑ w : NonSink G s, |(reducedLaplacianMatrix G s v w : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let ε : ℝ := 1 / (2 * M)
  have hε : 0 < ε := one_div_pos.mpr (by linarith)
  have hMε : M * ε = 1 / 2 := by
    dsimp only [ε]
    field_simp [hM_pos.ne']
  let V : Set (AddCircle (1 : ℝ)) := QuotientAddGroup.mk '' Set.Ioo (-ε) ε
  have hV : IsOpen V := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  let U : Set (Harmonic G s (AddCircle (1 : ℝ))) :=
    Subtype.val ⁻¹' Set.pi Set.univ fun _ : NonSink G s ↦ V
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ hV).preimage continuous_subtypeVal
  have h0U : (0 : Harmonic G s (AddCircle (1 : ℝ))) ∈ U :=
    fun _ _ ↦ ⟨0, ⟨neg_lt_zero.mpr hε, hε⟩, rfl⟩
  have hU_sub : U ⊆ (connectedExtendedSubgroup G s : Set (Harmonic G s (AddCircle (1 : ℝ)))) := by
    intro h hh
    choose y hy_mem hy_coe using fun v : NonSink G s ↦ hh v (Set.mem_univ v)
    have hyH : y ∈ Harmonic G s ℝ := (mem_harmonic_iff G s).mpr fun v ↦ by
      rw [← reducedLaplacianR_eq_hom]
      have hcoe0 : (reducedLaplacianR G s y v.val : AddCircle (1 : ℝ)) = 0 := by
        rw [coe_addCircle_reducedLaplacianR,
          show (fun w ↦ (y w : AddCircle (1 : ℝ))) = h.val from funext hy_coe]
        exact (mem_harmonic_iff G s).mp h.property v
      obtain ⟨k, hk⟩ := exists_int_of_coe_addCircle_eq_zero hcoe0
      have hrow_lt : ∑ w : NonSink G s, |(reducedLaplacianMatrix G s v.val w : ℝ)| < M := by
        have hle : ∑ w : NonSink G s, |(reducedLaplacianMatrix G s v.val w : ℝ)| ≤
            ∑ u : NonSink G s, ∑ w : NonSink G s, |(reducedLaplacianMatrix G s u w : ℝ)| :=
          Finset.single_le_sum
            (f := fun u : NonSink G s ↦ ∑ w : NonSink G s, |(reducedLaplacianMatrix G s u w : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v.val)
        dsimp only [M]
        linarith
      have habs : |reducedLaplacianR G s y v.val| < 1 := by
        rw [reducedLaplacianR_apply]
        calc |∑ w : NonSink G s, (reducedLaplacianMatrix G s v.val w : ℝ) * y w|
            ≤ ∑ w : NonSink G s, |(reducedLaplacianMatrix G s v.val w : ℝ) * y w| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ w : NonSink G s, |(reducedLaplacianMatrix G s v.val w : ℝ)| * |y w| := by
              simp only [abs_mul]
          _ ≤ ∑ w : NonSink G s, |(reducedLaplacianMatrix G s v.val w : ℝ)| * ε :=
              Finset.sum_le_sum fun w _ ↦
                mul_le_mul_of_nonneg_left (le_of_lt (abs_lt.mpr (hy_mem w))) (abs_nonneg _)
          _ = (∑ w : NonSink G s, |(reducedLaplacianMatrix G s v.val w : ℝ)|) * ε :=
              (Finset.sum_mul _ _ _).symm
          _ < M * ε := mul_lt_mul_of_pos_right hrow_lt hε
          _ = 1 / 2 := hMε
          _ < 1 := by norm_num
      rw [← hk] at habs
      have hk_bounds := abs_lt.mp habs
      have hk_gt : (-1 : ℤ) < k := by exact_mod_cast hk_bounds.1
      have hk_lt : k < (1 : ℤ) := by exact_mod_cast hk_bounds.2
      have hk0 : k = 0 := by omega
      rw [← hk, hk0, Int.cast_zero]
    exact ⟨⟨y, hyH⟩, Subtype.ext <| funext hy_coe⟩
  exact (connectedExtendedSubgroup G s).toAddSubgroup.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hU_open.mem_nhds h0U) hU_sub)

/-- The subgroup `G̃₀(Γ) = im(ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ))` is closed in `ℋ_{ℝ/ℤ}(Γ)`. -/
theorem isClosed_connectedExtendedSubgroup :
    IsClosed (connectedExtendedSubgroup G s : Set (Harmonic G s (AddCircle (1 : ℝ)))) :=
  (connectedExtendedSubgroup G s).toAddSubgroup.isClosed_of_isOpen
    (isOpen_connectedExtendedSubgroup G s)

/-- The subgroup `G̃₀(Γ) = im(ℋ_ℝ(Γ) → ℋ_{ℝ/ℤ}(Γ))` equals the connected component of `0` in
`ℋ_{ℝ/ℤ}(Γ)`. -/
theorem connectedExtendedSubgroup_eq_connectedComponent_zero :
    (connectedExtendedSubgroup G s : Set (Harmonic G s (AddCircle (1 : ℝ)))) =
      connectedComponent (0 : Harmonic G s (AddCircle (1 : ℝ))) :=
  Set.Subset.antisymm
    ((isConnected_connectedExtendedSubgroup G s).isPreconnected.subset_connectedComponent
      (connectedExtendedSubgroup G s).zero_mem)
    (IsClopen.connectedComponent_subset
      ⟨isClosed_connectedExtendedSubgroup G s, isOpen_connectedExtendedSubgroup G s⟩
      (connectedExtendedSubgroup G s).zero_mem)

/-- The quotient `ℋ_{ℝ/ℤ}(Γ) / G̃₀(Γ)` carries the discrete topology. -/
theorem discreteTopology_quot_connectedExtendedSubgroup :
    DiscreteTopology
      (Harmonic G s (AddCircle (1 : ℝ)) ⧸ (connectedExtendedSubgroup G s).toAddSubgroup) :=
  QuotientAddGroup.discreteTopology (isOpen_connectedExtendedSubgroup G s)

end ConnectedComponentTopology

end Sandpile
