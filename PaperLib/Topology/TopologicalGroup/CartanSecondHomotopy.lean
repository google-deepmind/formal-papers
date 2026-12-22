/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Geometry.Manifold.Algebra.LieGroup

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Quotient
import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
import TauCeti.Geometry.Lie.Subgroup.Weyl.Density
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Homotopy.GenLoop.Homotopic
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.HomotopyGroup.TopologicalVectorSpace

/-!
# Cartan's Vanishing Theorem for the Second Homotopy Group of Compact Lie Groups

This module proves É. Cartan's theorem that the second homotopy group `π_ 2 K (1 : K)` of every
compact connected Hausdorff finite-dimensional smooth real Lie group `K` is trivial, purely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and establishes the
unconditional reduction from any real Lie group whose identity component splits homeomorphically as
`K × ℝ^m`.

## Main results

* `PaperLib.TopologicalGroup.subsingleton_secondHomotopyGroup_of_compactSpace`: for every compact
  connected Hausdorff finite-dimensional smooth real Lie group `K`, `Subsingleton (π_ 2 K (1 : K))`
  (standard Lean axioms).
* `PaperLib.TopologicalGroup.subsingleton_secondHomotopyGroup_of_homeomorph_compact_prod_euclidean`:
  if a topological group `G` has its identity component homeomorphic to `K × ℝ^m` for a compact
  connected finite-dimensional real Lie group `K`, then `Subsingleton (π_ 2 G (1 : G))`
  (standard Lean axioms).

## References

* É. Cartan, *La topologie des espaces représentatifs des groupes de Lie*, Actualités Sci. Ind.
  358, Hermann, Paris, 1936 (Zbl 0014.20503).
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, New York, 1985, Chapter V, §7 (DOI: `10.1007/978-3-662-12918-0`).
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, Remark 11.1.17 (DOI: `10.1007/978-0-387-84794-8`).
-/

public section

open Filter Function Manifold Module Set Topology Topology.Homotopy
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology Topology.Homotopy

universe u

namespace PaperLib.TopologicalGroup

/-! ### 1. Orthogonal decomposition of `𝔱⊥` into two-dimensional `T`-invariant planes -/

section TorusPlanes

/-- Wrapper equipping a real vector space with the inner product induced by a symmetric
positive-definite bilinear form, without conflicting with any ambient normed-space instance. -/
private structure WithBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) where
  val : V

private instance {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) :
    AddCommGroup (WithBilin B) :=
  Equiv.addCommGroup ⟨WithBilin.val, WithBilin.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) :
    Module ℝ (WithBilin B) :=
  AddEquiv.module ℝ ⟨⟨WithBilin.val, WithBilin.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def withBilinEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : WithBilin B ≃ₗ[ℝ] V :=
  { toFun := WithBilin.val, invFun := WithBilin.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[instance_reducible]
private noncomputable def withBilinInnerProductCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm) (hPos : ∀ x, x ≠ 0 → 0 < B x x) :
    InnerProductSpace.Core ℝ (WithBilin B) where
  inner x y := B x.val y.val
  conj_inner_symm x y := by simpa using hSymm.eq y.val x.val
  re_inner_nonneg x := by
    by_cases hx : x.val = 0 <;> [simp [hx]; exact (hPos x.val hx).le]
  definite x hx := by
    cases x with | mk v =>
      change WithBilin.mk v = WithBilin.mk 0
      congr 1; by_contra hv; exact (hPos v hv).ne' hx
  add_left x y z := B.add_left x.val y.val z.val
  smul_left x y r := B.smul_left r x.val y.val

private theorem isOrthogonal_det_eq_one_of_connected {T V : Type*} [Group T] [TopologicalSpace T]
    [ConnectedSpace T] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : T →* V →ₗ[ℝ] V) (hcont : ∀ v, Continuous fun t ↦ ρ t v)
    (horth : ∀ t x y, ⟪ρ t x, ρ t y⟫ = ⟪x, y⟫) (t : T) :
    LinearMap.det (ρ t) = 1 := by
  let e := stdOrthonormalBasis ℝ V
  have hsq : ∀ s : T, (LinearMap.det (ρ s)) ^ 2 = 1 := fun s ↦ by
    let M := LinearMap.toMatrix e.toBasis e.toBasis (ρ s)
    have hMM : Mᵀ * M = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
      have hsum : ∑ k, ⟪e k, ρ s (e i)⟫ * ⟪e k, ρ s (e j)⟫ = ⟪ρ s (e i), ρ s (e j)⟫ := by
        simpa [real_inner_comm] using (e.sum_inner_mul_inner (ρ s (e i)) (ρ s (e j)))
      rw [hsum, horth s (e i) (e j)]; exact orthonormal_iff_ite.mp e.orthonormal i j
    have hdet := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    rw [← LinearMap.det_toMatrix e.toBasis (ρ s), pow_two]; exact hdet
  have hdet_cont : Continuous fun s : T ↦ LinearMap.det (ρ s) := by
    rw [show (fun s : T ↦ LinearMap.det (ρ s)) = fun s ↦
      (LinearMap.toMatrix e.toBasis e.toBasis (ρ s)).det from
      funext fun s ↦ (LinearMap.det_toMatrix e.toBasis (ρ s)).symm]
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
    exact continuous_const.inner (hcont (e j))
  have hopen1 : IsOpen { s : T | LinearMap.det (ρ s) = 1 } := by
    rw [show { s : T | LinearMap.det (ρ s) = 1 } = (fun s ↦ LinearMap.det (ρ s)) ⁻¹' Set.Ioi 0 by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      rcases sq_eq_one_iff.mp (hsq s) with h | h <;> [simp [h]; (rw [h]; norm_num)]]
    exact isOpen_Ioi.preimage hdet_cont
  have htop : { s : T | LinearMap.det (ρ s) = 1 } = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_singleton.preimage hdet_cont, hopen1⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨1, by simp⟩)
  exact Set.eq_univ_iff_forall.mp htop t

private theorem eq_id_of_finrank_two_of_det_one_of_fixed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : finrank ℝ V = 2)
    (A : V →ₗ[ℝ] V) (horth : ∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫) (hdet : LinearMap.det A = 1)
    {v₁ : V} (hv₁ : v₁ ≠ 0) (hfix : A v₁ = v₁) : A = LinearMap.id := by
  let L₁ : Submodule ℝ V := Submodule.span ℝ {v₁}
  have hdim_perp : finrank ℝ L₁ᗮ = 1 := by
    have hsum := L₁.finrank_add_finrank_orthogonal
    have h1 : finrank ℝ L₁ = 1 := finrank_span_singleton (K := ℝ) hv₁; omega
  have : Nontrivial L₁ᗮ := Module.finrank_pos_iff (R := ℝ).mp (by omega)
  obtain ⟨u₂, hu₂⟩ := exists_ne (0 : L₁ᗮ)
  let v₂ : V := u₂.val
  have hv₂ : v₂ ≠ 0 := fun h ↦ hu₂ (Subtype.ext h)
  have hperp : ⟪v₁, v₂⟫ = 0 := u₂.property v₁ (Submodule.subset_span (Set.mem_singleton v₁))
  have hlin : LinearIndependent ℝ ![v₁, v₂] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h0 : c 0 = 0 := by
      have hi := congrArg (fun w ↦ ⟪v₁, w⟫) hsum
      simp only [inner_add_right, inner_smul_right, hperp, mul_zero, add_zero,
        inner_zero_right] at hi
      exact (mul_eq_zero.mp hi).resolve_right (inner_self_ne_zero.mpr hv₁)
    have h1 : c 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv₂
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hdim])
  have hb0 : b 0 = v₁ := by simp [b]
  have hb1 : b 1 = v₂ := by simp [b]
  have hAv₂_mem : A v₂ ∈ L₁ᗮ := (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_left, ← hfix, horth]; simp [hperp]
  have hspan2 : Submodule.span ℝ {u₂} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu₂).trans hdim_perp.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (by rw [hspan2]; exact Submodule.mem_top : (⟨A v₂, hAv₂_mem⟩ : L₁ᗮ) ∈ _)
  have hAv₂ : A v₂ = c • v₂ := congrArg Subtype.val hc.symm
  have hM : LinearMap.toMatrix b b A = !![(1 : ℝ), 0; 0, c] := by
    ext i j; fin_cases j
    · change LinearMap.toMatrix b b A i 0 = !![(1 : ℝ), 0; 0, c] i 0
      rw [LinearMap.toMatrix_apply, hb0, hfix, ← hb0, b.repr_self]
      fin_cases i <;> simp
    · change LinearMap.toMatrix b b A i 1 = !![(1 : ℝ), 0; 0, c] i 1
      rw [LinearMap.toMatrix_apply, hb1, hAv₂, ← hb1, map_smul, b.repr_self]
      fin_cases i <;> simp
  have hc1 : c = 1 := by
    have h1 := LinearMap.det_toMatrix b A
    rw [hM, Matrix.det_fin_two_of, hdet] at h1; linarith
  apply b.ext; intro i; fin_cases i
  · simp [hb0, hfix]
  · simp [hb1, hAv₂, hc1]

private theorem exists_two_dim_invariant_planes {T V : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [ConnectedSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : T →* V →ₗ[ℝ] V) (hcont : ∀ v, Continuous fun t ↦ ρ t v)
    (horth : ∀ t x y, ⟪ρ t x, ρ t y⟫ = ⟪x, y⟫)
    (t₀ : T) (ht₀ : (Subgroup.zpowers t₀).topologicalClosure = ⊤)
    (hnofix : ∀ v : V, (∀ t : T, ρ t v = v) → v = 0) :
    ∀ (n : ℕ) (W : Submodule ℝ V), finrank ℝ W = n →
      (∀ t : T, ∀ w ∈ W, ρ t w ∈ W) →
      ∃ (m : ℕ) (P : Fin m → Submodule ℝ V),
        (∀ j, P j ≤ W) ∧
        (∀ j, finrank ℝ (P j) = 2) ∧
        (∀ j t, ∀ v ∈ P j, ρ t v ∈ P j) ∧
        (∀ w ∈ W, (∀ j, ∀ v ∈ P j, ⟪w, v⟫ = 0) → w = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hdimW hW_inv
    by_cases h0 : n = 0
    · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun w hw _ ↦ ?_⟩
      exact (Submodule.mem_bot ℝ).mp ((Submodule.finrank_eq_zero.mp (hdimW.trans h0)) ▸ hw)
    · have : Nontrivial W := Module.finrank_pos_iff (R := ℝ).mp (by omega)
      let R : W →ₗ[ℝ] W :=
        { toFun := fun w ↦ ⟨ρ t₀ w.val, hW_inv t₀ w.val w.property⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (ρ t₀) a.val b.val)
          map_smul' := fun r a ↦ Subtype.ext (map_smul (ρ t₀) r a.val) }
      let Rinv : W →ₗ[ℝ] W :=
        { toFun := fun w ↦ ⟨ρ t₀⁻¹ w.val, hW_inv t₀⁻¹ w.val w.property⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (ρ t₀⁻¹) a.val b.val)
          map_smul' := fun r a ↦ Subtype.ext (map_smul (ρ t₀⁻¹) r a.val) }
      have hRRinv : ∀ w : W, R (Rinv w) = w := fun w ↦ Subtype.ext (by
        change ρ t₀ (ρ t₀⁻¹ w.val) = w.val
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      have hRinvR : ∀ w : W, Rinv (R w) = w := fun w ↦ Subtype.ext (by
        change ρ t₀⁻¹ (ρ t₀ w.val) = w.val
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
      have hRadj : ∀ x y : W, ⟪R x, y⟫ = ⟪x, Rinv y⟫ := fun x y ↦ by
        change ⟪ρ t₀ x.val, y.val⟫ = ⟪x.val, ρ t₀⁻¹ y.val⟫
        rw [← horth t₀⁻¹ (ρ t₀ x.val) y.val]
        have h1 : ρ t₀⁻¹ (ρ t₀ x.val) = x.val := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
        rw [h1]
      have hS_symm : (R + Rinv).IsSymmetric := fun x y ↦ by
        simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
        have h1 : ⟪Rinv x, y⟫ = ⟪x, R y⟫ := by
          rw [real_inner_comm, ← hRadj y x, real_inner_comm]
        rw [hRadj x y, h1, add_comm]
      let bS := hS_symm.eigenvectorBasis (rfl : finrank ℝ W = finrank ℝ W)
      let i₀ : Fin (finrank ℝ W) := ⟨0, by omega⟩
      let v₀ : W := bS i₀
      have hv₀ : v₀ ≠ 0 := bS.toBasis.ne_zero i₀
      let lam : ℝ := hS_symm.eigenvalues rfl i₀
      have hSv₀ : R v₀ + Rinv v₀ = lam • v₀ := by
        simpa [v₀, lam] using hS_symm.apply_eigenvectorBasis rfl i₀
      let U : Submodule ℝ V := Submodule.span ℝ {v₀.val, (R v₀).val}
      have hUW : U ≤ W := Submodule.span_le.mpr (by
        intro x hx; rcases hx with rfl | rfl; exacts [v₀.property, (R v₀).property])
      have hU_t₀ : ∀ u ∈ U, ρ t₀ u ∈ U := fun u hu ↦
        Submodule.span_induction (fun x hx ↦ by
          rcases hx with rfl | rfl
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          · have hR2 : ρ t₀ (R v₀).val = lam • (R v₀).val - v₀.val := by
              have h1 := congrArg (fun z : W ↦ (R z).val) hSv₀
              simp only [map_add, map_smul, hRRinv] at h1; exact eq_sub_of_add_eq h1
            rw [hR2]
            exact U.sub_mem (U.smul_mem lam (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
              (Submodule.subset_span (Set.mem_insert _ _)))
          (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact U.add_mem ha hb)
          (fun r _ _ ha ↦ by rw [map_smul]; exact U.smul_mem r ha) hu
      have hU_t₀inv : ∀ u ∈ U, ρ t₀⁻¹ u ∈ U := fun u hu ↦
        Submodule.span_induction (fun x hx ↦ by
          rcases hx with rfl | rfl
          · have hRi : ρ t₀⁻¹ v₀.val = lam • v₀.val - (R v₀).val :=
              eq_sub_of_add_eq' (congrArg Subtype.val hSv₀)
            rw [hRi]
            exact U.sub_mem (U.smul_mem lam (Submodule.subset_span (Set.mem_insert _ _)))
              (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
          · have hRi2 : ρ t₀⁻¹ (R v₀).val = v₀.val := congrArg Subtype.val (hRinvR v₀)
            rw [hRi2]
            exact Submodule.subset_span (Set.mem_insert _ _))
          (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact U.add_mem ha hb)
          (fun r _ _ ha ↦ by rw [map_smul]; exact U.smul_mem r ha) hu
      have hU_inv : ∀ t : T, ∀ u ∈ U, ρ t u ∈ U := fun t u hu ↦ by
        have hzpow : (Subgroup.zpowers t₀ : Set T) ⊆ { s : T | ρ s u ∈ U } := by
          rintro s ⟨k, rfl⟩
          change ρ (t₀ ^ k) u ∈ U
          induction k with
          | zero => simp [hu]
          | succ k ihk =>
            rw [add_comm, zpow_add, zpow_one, map_mul, mul_apply_eq_comp]; exact hU_t₀ _ ihk
          | pred k ihk =>
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, map_mul, mul_apply_eq_comp]
            exact hU_t₀inv _ ihk
        have hsub := closure_minimal hzpow (U.isClosed_of_finiteDimensional.preimage (hcont u))
        exact hsub
          (show t ∈ ((Subgroup.zpowers t₀).topologicalClosure : Set T) by rw [ht₀]; trivial)
      have hU_ne : finrank ℝ U ≠ 0 := fun h0U ↦
        hv₀ (Subtype.ext ((Submodule.mem_bot ℝ).mp
          ((Submodule.finrank_eq_zero.mp h0U) ▸ Submodule.subset_span (Set.mem_insert _ _))))
      have hU_le2 : finrank ℝ U ≤ 2 := by
        have hset : ({v₀.val, (R v₀).val} : Set V) = Set.range ![v₀.val, (R v₀).val] := by
          ext x; simp; tauto
        have hrange : U = LinearMap.range (Fintype.linearCombination ℝ ![v₀.val, (R v₀).val]) := by
          rw [Fintype.range_linearCombination, ← hset]
        rw [hrange]; exact (LinearMap.finrank_range_le _).trans (by simp)
      have hU_ne1 : finrank ℝ U ≠ 1 := fun h1U ↦ by
        let ρU : T →* U →ₗ[ℝ] U :=
          { toFun := fun t ↦
              { toFun := fun x ↦ ⟨ρ t x.val, hU_inv t x.val x.property⟩
                map_add' := fun a b ↦ Subtype.ext (map_add (ρ t) a.val b.val)
                map_smul' := fun r a ↦ Subtype.ext (map_smul (ρ t) r a.val) }
            map_one' := LinearMap.ext fun x ↦ Subtype.ext (by simp)
            map_mul' := fun s t ↦ LinearMap.ext fun x ↦ Subtype.ext (by simp) }
        have hdet1 := isOrthogonal_det_eq_one_of_connected ρU
          (fun x ↦ (hcont x.val).subtype_mk _) (fun t x y ↦ horth t x.val y.val)
        have hfix : ∀ t : T, ρ t v₀.val = v₀.val := fun t ↦ by
          let u₀ : U := ⟨v₀.val, Submodule.subset_span (Set.mem_insert _ _)⟩
          have hu₀ : u₀ ≠ 0 := fun h ↦ hv₀ (Subtype.ext (congrArg (Subtype.val : U → V) h))
          have htop : Submodule.span ℝ {u₀} = ⊤ :=
            Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu₀).trans h1U.symm)
          obtain ⟨c, hc⟩ :=
            Submodule.mem_span_singleton.mp (by rw [htop]; exact Submodule.mem_top : ρU t u₀ ∈ _)
          have hlin1 : LinearIndependent ℝ (fun _ : Fin 1 ↦ u₀) :=
            Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
              rw [Fin.sum_univ_one] at hg
              rw [Fin.eq_zero i]
              exact (smul_eq_zero.mp hg).resolve_right hu₀
          let b1 : Module.Basis (Fin 1) ℝ U :=
            basisOfLinearIndependentOfCardEqFinrank hlin1 (by simp [h1U])
          have hb10 : b1 0 = u₀ := by simp [b1]
          have hM1 : LinearMap.toMatrix b1 b1 (ρU t) = Matrix.of fun _ _ ↦ c := by
            ext i j; fin_cases i; fin_cases j
            change LinearMap.toMatrix b1 b1 (ρU t) 0 0 = c
            rw [LinearMap.toMatrix_apply, hb10, ← hc, ← hb10, map_smul, b1.repr_self]; simp
          have hc1 : c = 1 := by
            have h1 := LinearMap.det_toMatrix b1 (ρU t)
            rw [hM1, Matrix.det_fin_one, hdet1 t] at h1; simpa using h1
          exact congrArg Subtype.val (show ρU t u₀ = u₀ by rw [← hc, hc1, one_smul])
        exact hv₀ (Subtype.ext (hnofix v₀.val hfix))
      have hU_dim2 : finrank ℝ U = 2 := by omega
      let W' : Submodule ℝ V := W ⊓ Uᗮ
      have hW'_inv : ∀ t : T, ∀ w ∈ W', ρ t w ∈ W' := fun t w ⟨hwW, hwU⟩ ↦ by
        refine ⟨hW_inv t w hwW, (Submodule.mem_orthogonal U _).mpr fun u hu ↦ ?_⟩
        have h1 := hwU (ρ t⁻¹ u) (hU_inv t⁻¹ u hu)
        rw [← horth t (ρ t⁻¹ u) w] at h1
        have h2 : ρ t (ρ t⁻¹ u) = u := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
        rwa [h2] at h1
      have hsup : U ⊔ W' = W := le_antisymm (sup_le hUW inf_le_left) fun w hw ↦ by
        obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) w
        exact Submodule.add_mem_sup hu
          ⟨by simpa [add_sub_cancel_left] using W.sub_mem hw (hUW hu), hz⟩
      have hinf : U ⊓ W' = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, _, hxUp⟩ ↦
        (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (hxUp x hxU))
      have hdimW' : finrank ℝ W' = n - 2 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W'
        rw [hsup, hinf, finrank_bot, add_zero, hdimW, hU_dim2] at h1; omega
      obtain ⟨m', P', hP'le, hP'dim, hP'inv, hP'orth⟩ := ih (n - 2) (by omega) W' hdimW' hW'_inv
      refine ⟨m' + 1, Fin.cons U P',
        fun j ↦ Fin.cases hUW (fun i ↦ (hP'le i).trans inf_le_left) j,
        fun j ↦ Fin.cases hU_dim2 hP'dim j,
        fun j ↦ Fin.cases hU_inv hP'inv j, fun w hw horth_all ↦ ?_⟩
      have hwU : w ∈ Uᗮ := (Submodule.mem_orthogonal U w).mpr fun u hu ↦ by
        simpa [real_inner_comm] using horth_all 0 u hu
      exact hP'orth w ⟨hw, hwU⟩ fun i v hv ↦ horth_all i.succ v hv

end TorusPlanes

/-! ### 2. Regular locus, openness of conjugation, and the Weyl covering map -/

/-- Conjugation map `(K ⧸ T) × T → K`, `(g T, t) ↦ g * t * g⁻¹`, for a commutative subgroup `T`. -/
private def conjQuotMap {K : Type u} [Group K] (T : Subgroup K) [IsMulCommutative T] :
    (K ⧸ T) × T → K :=
  fun p ↦ Quotient.liftOn' p.1 (fun g : K ↦ g * (p.2 : K) * g⁻¹) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ T := QuotientGroup.leftRel_apply.mp hrel
    have hcomm : (g₁⁻¹ * g₂) * (p.2 : K) = (p.2 : K) * (g₁⁻¹ * g₂) :=
      congrArg Subtype.val (mul_comm' (⟨g₁⁻¹ * g₂, hmem⟩ : T) p.2)
    calc g₁ * (p.2 : K) * g₁⁻¹
        = g₁ * ((g₁⁻¹ * g₂) * (p.2 : K) * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by rw [hcomm]; group
      _ = g₂ * (p.2 : K) * g₂⁻¹ := by group

@[simp]
private theorem conjQuotMap_mk {K : Type u} [Group K] (T : Subgroup K) [IsMulCommutative T]
    (g : K) (t : T) : conjQuotMap (K := K) T (QuotientGroup.mk g, t) = g * (t : K) * g⁻¹ := rfl

private theorem continuous_conjQuotMap {K : Type u} [TopologicalSpace K] [Group K]
    [IsTopologicalGroup K] (T : Subgroup K) [IsMulCommutative T] :
    Continuous (conjQuotMap (K := K) T) := by
  have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : K → K ⧸ T) (id : T → T)) :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := T)).prodMap IsOpenQuotientMap.id).isQuotientMap
  rw [hq.continuous_iff]
  exact ((continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)).mul continuous_fst.inv)

section WeylCovering

variable {d : ℕ} {K : Type u} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin d)) K]
  [Group K] [IsTopologicalGroup K] [LieGroup (𝓡 d) ∞ K] [T2Space K]
  [CompactSpace K] [ConnectedSpace K]

private local instance : BoundarylessManifold (𝓡 d) K := ContMDiffMul.boundarylessManifold
private local instance : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) K) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- Regular elements of a maximal torus `T`: those `t ∈ T` with `ker (Ad t - id) = Lie(T)`. -/
private def regularTorusSet (T : Subgroup K) : Set T :=
  { t : T | ∀ X : LeftInvariantDerivation (𝓡 d) K,
      TauCeti.Lie.Ad (I := 𝓡 d) (t : K) X = X →
      X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T }

/-- The open regular locus `K_reg = Φ((K ⧸ T) × T_reg)` in `K`. -/
private def regularGroupSet (T : Subgroup K) [IsMulCommutative T] : Set K :=
  conjQuotMap (K := K) T '' (Set.univ ×ˢ regularTorusSet (d := d) T)

omit [IsTopologicalGroup K] [ConnectedSpace K] in
private theorem exists_Ad_invariant_compl (T : Subgroup K) [IsMulCommutative T] :
    ∃ 𝔮 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) K),
      IsCompl (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule 𝔮 ∧
      ∀ (t : T), ∀ X ∈ 𝔮, TauCeti.Lie.Ad (I := 𝓡 d) (t : K) X ∈ 𝔮 := by
  obtain ⟨B, hSymm, hPos, hAd⟩ :=
    TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant (I := 𝓡 d) (G := K)
  let core := withBilinInnerProductCore B hSymm hPos
  let _ : NormedAddCommGroup (WithBilin B) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (WithBilin B) := InnerProductSpace.ofCore core.toCore
  let e := withBilinEquiv B
  let 𝔱 := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule
  let 𝔱' : Submodule ℝ (WithBilin B) := 𝔱.comap e.toLinearMap
  have : FiniteDimensional ℝ (WithBilin B) := e.symm.finiteDimensional
  let 𝔮 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) K) := 𝔱'ᗮ.map e.toLinearMap
  have hcompl : IsCompl 𝔱 𝔮 := by
    have hmap := (Submodule.isCompl_orthogonal (K := 𝔱')).map (Submodule.orderIsoMapComap e)
    have ht_eq : 𝔱'.map e.toLinearMap = 𝔱 := by
      ext x
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨e.symm x, by simpa [𝔱'] using hx, by simp⟩⟩
    simpa [ht_eq, 𝔮] using hmap
  refine ⟨𝔮, hcompl, fun t X hX ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hX
  refine Submodule.mem_map.mpr ⟨e.symm (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e x)), ?_, by simp⟩
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hfix : TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ (e y) = e y :=
    TauCeti.Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (T.inv_mem t.property) hy
  change B (e y) (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e x)) = 0
  have hinv : B (TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ (e y))
      (TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e x))) =
      B (e y) (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e x)) := by
    simpa [ContRepresentation.toRepresentation_apply,
      TauCeti.Lie.continuousAdjointRepresentation_apply] using
      hAd.apply (t : K)⁻¹ (e y) (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e x))
  rw [hfix, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at hinv
  have hinv' : B (e y) (e x) = B (e y) (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e x)) := by
    simpa using hinv
  rw [← hinv']; exact hx y hy

omit [IsTopologicalGroup K] [ConnectedSpace K] in
private theorem mem_regularTorusSet_iff_weylDensity_ne_zero (T : Subgroup K) [IsMulCommutative T]
    (t : T) :
    t ∈ regularTorusSet (d := d) T ↔ TauCeti.Lie.weylDensity (I := 𝓡 d) T t ≠ 0 := by
  let 𝔱 := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule
  obtain ⟨𝔮, hcompl, h𝔮_inv⟩ := exists_Ad_invariant_compl (d := d) T
  let A : 𝔮 →ₗ[ℝ] 𝔮 :=
    𝔮.projectionOnto 𝔱 hcompl.symm ∘ₗ
      ((TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹).toLinearEquiv.toLinearMap - LinearMap.id) ∘ₗ
        𝔮.subtype
  have hA_apply : ∀ z : 𝔮,
      (A z : LeftInvariantDerivation (𝓡 d) K) =
        TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ z.val - z.val := fun z ↦ by
    have hmem : TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ z.val - z.val ∈ 𝔮 :=
      𝔮.sub_mem (h𝔮_inv t⁻¹ z.val z.property) z.property
    have hproj := Submodule.projectionOnto_apply_left hcompl.symm
      (⟨TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ z.val - z.val, hmem⟩ : 𝔮)
    simpa [A] using congrArg Subtype.val hproj
  rw [TauCeti.Lie.weylDensity_eq_abs_det_compression T hcompl t, ne_eq, abs_eq_zero,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, Submodule.eq_bot_iff]
  constructor
  · intro hreg z hz
    have h0 : TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ z.val - z.val = 0 := by
      rw [← hA_apply z, LinearMap.mem_ker.mp hz]; rfl
    have hfix : TauCeti.Lie.Ad (I := 𝓡 d) (t : K) z.val = z.val := by
      have h1 := congrArg (TauCeti.Lie.Ad (I := 𝓡 d) (t : K)) (sub_eq_zero.mp h0)
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h1
      simpa using h1.symm
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp (hcompl.inf_eq_bot ▸ ⟨hreg z.val hfix, z.property⟩))
  · intro hker X hX
    have hX_sup : X ∈ 𝔱 ⊔ 𝔮 := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hX_sup
    have hfixZ : TauCeti.Lie.Ad (I := 𝓡 d) (t : K) Z = Z := by
      rw [map_add, TauCeti.Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup t.property hY] at hX
      exact add_left_cancel hX
    have hfixZinv : TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹ Z = Z := by
      have h1 := congrArg (TauCeti.Lie.Ad (I := 𝓡 d) (t : K)⁻¹) hfixZ
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h1
      simpa using h1.symm
    have hZ0 : Z = 0 := congrArg Subtype.val (hker ⟨Z, hZ⟩ (by
      rw [LinearMap.mem_ker]; apply Subtype.ext; rw [hA_apply, hfixZinv, sub_self]; rfl))
    exact show Y + Z ∈ 𝔱 by simpa [hZ0] using hY

omit [IsTopologicalGroup K] [ConnectedSpace K] in
private theorem isOpen_regularTorusSet (T : Subgroup K) [IsMulCommutative T] :
    IsOpen (regularTorusSet (d := d) T) := by
  have heq : regularTorusSet (d := d) T =
      (TauCeti.Lie.weylDensity (I := 𝓡 d) T) ⁻¹' { r : ℝ | r ≠ 0 } :=
    Set.ext (mem_regularTorusSet_iff_weylDensity_ne_zero (d := d) T)
  rw [heq]; exact isOpen_ne.preimage (TauCeti.Lie.continuous_weylDensity (I := 𝓡 d) T)

omit [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [ConnectedSpace K] in
private theorem hasFDerivAt_extChartAt_mul_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a b : V → K} {La Lb : V →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (ha : ContMDiffAt 𝓘(ℝ, V) (𝓡 d) ∞ a 0) (hb : ContMDiffAt 𝓘(ℝ, V) (𝓡 d) ∞ b 0)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hLa : HasFDerivAt (fun v ↦ extChartAt (𝓡 d) (1 : K) (a v)) La 0)
    (hLb : HasFDerivAt (fun v ↦ extChartAt (𝓡 d) (1 : K) (b v)) Lb 0) :
    HasFDerivAt (fun v ↦ extChartAt (𝓡 d) (1 : K) (a v * b v)) (La + Lb) 0 := by
  have : IsManifold (𝓡 d) 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have : LieGroup (𝓡 d) 1 K := LieGroup.of_le (m := 1) (n := ∞) (by simp)
  have hda := (ha.mdifferentiableAt (by simp)).hasMFDerivAt
  have hdb := (hb.mdifferentiableAt (by simp)).hasMFDerivAt
  have hmul : MDifferentiableAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) (fun p : K × K ↦ p.1 * p.2) (a 0, b 0) :=
    (contMDiff_mul (G := K) (𝓡 d) ∞).contMDiffAt.mdifferentiableAt (by simp)
  have hsrc : a 0 * b 0 ∈ (chartAt (EuclideanSpace ℝ (Fin d)) (1 : K)).source := by
    rw [ha0, hb0, mul_one]; exact mem_chart_source _ _
  have hcomp := (mdifferentiableAt_extChartAt (I := 𝓡 d) (x := (1 : K)) hsrc).hasMFDerivAt.comp 0
    (hmul.hasMFDerivAt.comp 0 (hda.prodMk hdb))
  have hFD : HasFDerivAt (𝕜 := ℝ) (E := V) (F := EuclideanSpace ℝ (Fin d))
      (fun v ↦ extChartAt (𝓡 d) (1 : K) (a v * b v)) _ 0 := hcomp.hasFDerivAt
  have hFDa : HasFDerivAt (𝕜 := ℝ) (E := V) (F := EuclideanSpace ℝ (Fin d))
      (fun v ↦ extChartAt (𝓡 d) (1 : K) (a v)) _ 0 :=
    ((mdifferentiableAt_extChartAt (I := 𝓡 d) (x := (1 : K))
      (by rw [ha0]; exact mem_chart_source _ _)).hasMFDerivAt.comp 0 hda).hasFDerivAt
  have hFDb : HasFDerivAt (𝕜 := ℝ) (E := V) (F := EuclideanSpace ℝ (Fin d))
      (fun v ↦ extChartAt (𝓡 d) (1 : K) (b v)) _ 0 :=
    ((mdifferentiableAt_extChartAt (I := 𝓡 d) (x := (1 : K))
      (by rw [hb0]; exact mem_chart_source _ _)).hasMFDerivAt.comp 0 hdb).hasFDerivAt
  have hEq_a := hFDa.unique hLa
  have hEq_b := hFDb.unique hLb
  refine hFD.congr_fderiv ?_
  apply DFunLike.coe_injective
  funext (v : V)
  have hLa_v : La v = (show EuclideanSpace ℝ (Fin d) from mfderiv 𝓘(ℝ, V) (𝓡 d) a 0 v) := by
    have hv := DFunLike.congr_fun hEq_a.symm v
    change La v = mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (extChartAt (𝓡 d) (1 : K)) (a 0)
      (mfderiv 𝓘(ℝ, V) (𝓡 d) a 0 v) at hv
    rw [ha0, mfderiv_extChartAt_self] at hv; exact hv
  have hLb_v : Lb v = (show EuclideanSpace ℝ (Fin d) from mfderiv 𝓘(ℝ, V) (𝓡 d) b 0 v) := by
    have hv := DFunLike.congr_fun hEq_b.symm v
    change Lb v = mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (extChartAt (𝓡 d) (1 : K)) (b 0)
      (mfderiv 𝓘(ℝ, V) (𝓡 d) b 0 v) at hv
    rw [hb0, mfderiv_extChartAt_self] at hv; exact hv
  change mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (extChartAt (𝓡 d) (1 : K)) (a 0 * b 0)
    (mfderiv ((𝓡 d).prod (𝓡 d)) (𝓡 d) (fun p : K × K ↦ p.1 * p.2) (a 0, b 0)
      (mfderiv 𝓘(ℝ, V) (𝓡 d) a 0 v, mfderiv 𝓘(ℝ, V) (𝓡 d) b 0 v)) = La v + Lb v
  rw [ha0, hb0, mul_one, mfderiv_extChartAt_self]
  change (show EuclideanSpace ℝ (Fin d) from
    mfderiv ((𝓡 d).prod (𝓡 d)) (𝓡 d) (fun p : K × K ↦ p.1 * p.2) (1, 1)
      (mfderiv 𝓘(ℝ, V) (𝓡 d) a 0 v, mfderiv 𝓘(ℝ, V) (𝓡 d) b 0 v)) = La v + Lb v
  rw [hLa_v, hLb_v]
  exact mfderiv_mul_apply_one (I := 𝓡 d) (G := K)
    (mfderiv 𝓘(ℝ, V) (𝓡 d) a 0 v) (mfderiv 𝓘(ℝ, V) (𝓡 d) b 0 v)

omit [ConnectedSpace K] in
private theorem isOpenMap_conjQuotMap_regular (T : Subgroup K) [IsMulCommutative T]
    (hT_closed : IsClosed (T : Set K)) :
    IsOpenMap (fun p : (K ⧸ T) × regularTorusSet (d := d) T ↦
      conjQuotMap (K := K) T (p.1, p.2.val)) := by
  let 𝔱 := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule
  obtain ⟨𝔮, hcompl, h𝔮_inv⟩ := exists_Ad_invariant_compl (d := d) T
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨u₀, ⟨t₀, ht₀⟩⟩, hmemU, rfl⟩
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective u₀
  let L_Ad : 𝔮 × 𝔱 →L[ℝ] LeftInvariantDerivation (𝓡 d) K :=
    LinearMap.toContinuousLinearMap
      ((TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K)⁻¹).toLinearEquiv.toLinearMap ∘ₗ
        𝔮.subtype ∘ₗ LinearMap.fst ℝ 𝔮 𝔱)
  let L_t : 𝔮 × 𝔱 →L[ℝ] LeftInvariantDerivation (𝓡 d) K :=
    LinearMap.toContinuousLinearMap (𝔱.subtype ∘ₗ LinearMap.snd ℝ 𝔮 𝔱)
  let L_neg : 𝔮 × 𝔱 →L[ℝ] LeftInvariantDerivation (𝓡 d) K :=
    LinearMap.toContinuousLinearMap (-(𝔮.subtype ∘ₗ LinearMap.fst ℝ 𝔮 𝔱))
  let η : 𝔮 × 𝔱 → K := fun z ↦
    lieExp (I := 𝓡 d) (L_Ad z) * lieExp (I := 𝓡 d) (L_t z) * lieExp (I := 𝓡 d) (L_neg z)
  have hexp := contMDiff_lieExp (I := 𝓡 d) (G := K)
  have hf1 : ContMDiff 𝓘(ℝ, 𝔮 × 𝔱) (𝓡 d) ∞ (fun z ↦ lieExp (I := 𝓡 d) (L_Ad z)) :=
    hexp.comp L_Ad.contDiff.contMDiff
  have hf2 : ContMDiff 𝓘(ℝ, 𝔮 × 𝔱) (𝓡 d) ∞ (fun z ↦ lieExp (I := 𝓡 d) (L_t z)) :=
    hexp.comp L_t.contDiff.contMDiff
  have hf3 : ContMDiff 𝓘(ℝ, 𝔮 × 𝔱) (𝓡 d) ∞ (fun z ↦ lieExp (I := 𝓡 d) (L_neg z)) :=
    hexp.comp L_neg.contDiff.contMDiff
  have hη_smooth : ContMDiff 𝓘(ℝ, 𝔮 × 𝔱) (𝓡 d) ∞ η := (hf1.mul hf2).mul hf3
  have hη0 : η 0 = 1 := by simp [η]
  let eG := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓡 d)
    (G := K)).toContinuousLinearEquiv
  have hDexp := hasFDerivAt_extChartAt_lieExp_zero (I := 𝓡 d) (G := K)
  have hD1 : HasFDerivAt ((fun X ↦ extChartAt (𝓡 d) (1 : K) (lieExp (I := 𝓡 d) X)) ∘ L_Ad)
      (eG.toContinuousLinearMap.comp L_Ad) 0 :=
    HasFDerivAt.comp (0 : 𝔮 × 𝔱) (by simpa [map_zero] using hDexp) L_Ad.hasFDerivAt
  have hD2 : HasFDerivAt ((fun X ↦ extChartAt (𝓡 d) (1 : K) (lieExp (I := 𝓡 d) X)) ∘ L_t)
      (eG.toContinuousLinearMap.comp L_t) 0 :=
    HasFDerivAt.comp (0 : 𝔮 × 𝔱) (by simpa [map_zero] using hDexp) L_t.hasFDerivAt
  have hD3 : HasFDerivAt ((fun X ↦ extChartAt (𝓡 d) (1 : K) (lieExp (I := 𝓡 d) X)) ∘ L_neg)
      (eG.toContinuousLinearMap.comp L_neg) 0 :=
    HasFDerivAt.comp (0 : 𝔮 × 𝔱) (by simpa [map_zero] using hDexp) L_neg.hasFDerivAt
  have hD12 := hasFDerivAt_extChartAt_mul_one (d := d) (K := K)
    hf1.contMDiffAt hf2.contMDiffAt (by simp [L_Ad]) (by simp [L_t]) hD1 hD2
  have hDη := hasFDerivAt_extChartAt_mul_one (d := d) (K := K)
    (hf1.mul hf2).contMDiffAt hf3.contMDiffAt (by simp [L_Ad, L_t]) (by simp [L_neg]) hD12 hD3
  let L_clm : 𝔮 × 𝔱 →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (eG.toContinuousLinearMap.comp L_Ad + eG.toContinuousLinearMap.comp L_t) +
      eG.toContinuousLinearMap.comp L_neg
  have hL_inj : Function.Injective L_clm.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨X, Y⟩ hXY
    have hsum : TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K)⁻¹ X.val - X.val + Y.val = 0 := by
      have h1 : eG (TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K)⁻¹ X.val + Y.val + -X.val) = 0 := by
        simpa [L_clm, L_Ad, L_t, L_neg, map_add] using LinearMap.mem_ker.mp hXY
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        eG.injective (h1.trans (map_zero eG).symm)
    have hnegY : TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K)⁻¹ X.val - X.val = -Y.val :=
      eq_neg_of_add_eq_zero_left hsum
    have h0 : TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K)⁻¹ X.val - X.val = 0 :=
      (Submodule.mem_bot ℝ).mp (hcompl.inf_eq_bot ▸
        ⟨hnegY ▸ 𝔱.neg_mem Y.property, 𝔮.sub_mem (h𝔮_inv t₀⁻¹ X.val X.property) X.property⟩)
    have hY0 : Y.val = 0 := neg_eq_zero.mp (h0 ▸ hnegY).symm
    have hfix : TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K) X.val = X.val := by
      have h1 := congrArg (TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K)) (sub_eq_zero.mp h0)
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h1
      simpa using h1.symm
    have hX0 : X.val = 0 :=
        (Submodule.mem_bot ℝ).mp (hcompl.inf_eq_bot ▸ ⟨ht₀ X.val hfix, X.property⟩)
    exact Prod.ext (Subtype.ext hX0) (Subtype.ext hY0)
  have hdim_eq : finrank ℝ (𝔮 × 𝔱) = finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_prod, add_comm, Submodule.finrank_add_eq_of_isCompl hcompl]
    exact eG.toLinearEquiv.finrank_eq
  let L_equiv : (𝔮 × 𝔱) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofBijective L_clm.toLinearMap
      ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
        hL_inj⟩).toContinuousLinearEquiv
  let F : 𝔮 × 𝔱 → EuclideanSpace ℝ (Fin d) := fun z ↦ extChartAt (𝓡 d) (1 : K) (η z)
  have hF_smooth : ContDiffAt ℝ ∞ F 0 := by
    have hcoord := (contMDiffAt_iff_target_of_mem_source (f := η) (y := (1 : K))
      (by rw [hη0]; exact mem_chart_source _ _)).mp hη_smooth.contMDiffAt
    rw [contMDiffAt_iff_contDiffAt] at hcoord; exact hcoord.2
  have hF_strict : HasStrictFDerivAt F (L_equiv : 𝔮 × 𝔱 →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
    hF_smooth.hasStrictFDerivAt (hDη.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)) (by simp)
  have hF_map_nhds : Filter.map F (𝓝 (0 : 𝔮 × 𝔱)) = 𝓝 (extChartAt (𝓡 d) (1 : K) 1) := by
    simpa [F, hη0] using hF_strict.map_nhds_eq_of_equiv
  let φ_base : 𝔮 × 𝔱 → (K ⧸ T) × T := fun z ↦
    (QuotientGroup.mk (g₀ * lieExp (I := 𝓡 d) z.1.val),
      t₀ * ⟨lieExp (I := 𝓡 d) z.2.val,
        TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT_closed z.2.property⟩)
  have hφ_cont : Continuous φ_base := Continuous.prodMk
    (QuotientGroup.continuous_mk.comp (continuous_const.mul
      (hexp.continuous.comp (continuous_subtypeVal.comp continuous_fst))))
    (continuous_const.mul (Continuous.subtype_mk
      (hexp.continuous.comp (continuous_subtypeVal.comp continuous_snd)) _))
  let V : Set (𝔮 × 𝔱) := φ_base ⁻¹'
    (Prod.map id (Subtype.val : regularTorusSet (d := d) T → T) '' U)
  have hV_nhds : V ∈ 𝓝 (0 : 𝔮 × 𝔱) := by
    have hU_open := (IsOpenEmbedding.id.prodMap
      (isOpen_regularTorusSet (d := d) T).isOpenEmbedding_subtypeVal).isOpenMap U hU
    exact (hU_open.preimage hφ_cont).mem_nhds ⟨(QuotientGroup.mk g₀, ⟨t₀, ht₀⟩), hmemU, by
      ext <;> simp [φ_base]⟩
  have hV_src : V ∩ η ⁻¹' (chartAt (EuclideanSpace ℝ (Fin d)) (1 : K)).source ∈ 𝓝 (0 : 𝔮 × 𝔱) :=
    Filter.inter_mem hV_nhds (hη_smooth.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin d)) (1 : K)).open_source.mem_nhds
        (by rw [hη0]; exact mem_chart_source _ _)))
  have hη_img : η '' V ∈ 𝓝 (1 : K) := by
    have hF_img : F '' (V ∩ η ⁻¹' (chartAt (EuclideanSpace ℝ (Fin d)) (1 : K)).source) ∈
        𝓝 (extChartAt (𝓡 d) (1 : K) 1) := hF_map_nhds ▸ Filter.image_mem_map hV_src
    have hpre := (continuousAt_extChartAt (1 : K)).preimage_mem_nhds hF_img
    have hsrc := (chartAt (EuclideanSpace ℝ (Fin d)) (1 : K)).open_source.mem_nhds
      (mem_chart_source _ _)
    filter_upwards [Filter.inter_mem hpre hsrc] with k ⟨⟨z, ⟨hzV, hzsrc⟩, hzF⟩, hksrc⟩
    exact ⟨z, hzV, (extChartAt (𝓡 d) (1 : K)).injOn (by simpa [extChartAt_source] using hzsrc)
      (by simpa [extChartAt_source] using hksrc) hzF⟩
  let τ : K ≃ₜ K := (Homeomorph.mulRight g₀⁻¹).trans (Homeomorph.mulLeft (g₀ * (t₀ : K)))
  have hτ_mem : τ '' (η '' V) ∈ 𝓝 (g₀ * (t₀ : K) * g₀⁻¹) := by
    have h1 := τ.map_nhds_eq 1
    rw [show τ 1 = g₀ * (t₀ : K) * g₀⁻¹ by simp [τ, mul_assoc]] at h1
    exact h1 ▸ Filter.image_mem_map hη_img
  refine Filter.mem_of_superset hτ_mem ?_
  rintro _ ⟨_, ⟨z, ⟨⟨u, ⟨t, ht⟩⟩, hzU, hzeq⟩, rfl⟩, rfl⟩
  have hu_eq : u = (φ_base z).1 := congrArg Prod.fst hzeq
  have ht_eq : t = (φ_base z).2 := congrArg Prod.snd hzeq
  refine ⟨(u, ⟨t, ht⟩), hzU, ?_⟩
  dsimp only; rw [hu_eq, ht_eq]
  simp only [conjQuotMap_mk, φ_base, τ, Homeomorph.trans_apply, Homeomorph.coe_mulRight,
    Homeomorph.coe_mulLeft, Subgroup.coe_mul, η, L_Ad, L_t, L_neg,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.neg_apply, Submodule.coe_subtype]
  change g₀ * lieExp (I := 𝓡 d) z.1.val * ((t₀ : K) * lieExp (I := 𝓡 d) z.2.val) *
      (g₀ * lieExp (I := 𝓡 d) z.1.val)⁻¹ =
    g₀ * (t₀ : K) * (lieExp (I := 𝓡 d) (TauCeti.Lie.Ad (I := 𝓡 d) (t₀ : K)⁻¹ z.1.val) *
      lieExp (I := 𝓡 d) z.2.val * lieExp (I := 𝓡 d) (-z.1.val) * g₀⁻¹)
  rw [← TauCeti.Lie.conj_lieExp (I := 𝓡 d) (t₀ : K)⁻¹ z.1.val, inv_inv, lieExp_neg]
  group

/-- Restricted conjugation map `(K ⧸ T) × T_reg → K_reg`. -/
private def conjQuotMapReg (T : Subgroup K) [IsMulCommutative T] :
    (K ⧸ T) × regularTorusSet (d := d) T → regularGroupSet (d := d) T :=
  fun p ↦ ⟨conjQuotMap (K := K) T (p.1, p.2.val), ⟨(p.1, p.2.val), ⟨trivial, p.2.property⟩, rfl⟩⟩

omit [ConnectedSpace K] in
private theorem isCoveringMap_conjQuotMapReg (T : Subgroup K) [IsMulCommutative T]
    (hT : TauCeti.Lie.IsMaximalTorus T) :
    IsCoveringMap (conjQuotMapReg (d := d) T) := by
  let W := T.normalizerQuotient
  let E := (K ⧸ T) × regularTorusSet (d := d) T
  have : IsClosed (T : Set K) := hT.isTorus.isClosed
  have : T2Space (K ⧸ T) := inferInstance
  let actQ : Subgroup.normalizer (T : Set K) → (K ⧸ T) → (K ⧸ T) := fun n u ↦
    Quotient.liftOn' u (fun g : K ↦ QuotientGroup.mk (g * (n : K)⁻¹)) fun g₁ g₂ hrel ↦ by
      apply QuotientGroup.eq.mpr
      rw [show (g₁ * (n : K)⁻¹)⁻¹ * (g₂ * (n : K)⁻¹) = (n : K) * (g₁⁻¹ * g₂) * (n : K)⁻¹ by group]
      exact (n.property (g₁⁻¹ * g₂)).mp (QuotientGroup.leftRel_apply.mp hrel)
  let actT : Subgroup.normalizer (T : Set K) → regularTorusSet (d := d) T →
      regularTorusSet (d := d) T := fun n t ↦
    ⟨⟨(n : K) * (t.val : K) * (n : K)⁻¹, (n.property (t.val : K)).mp t.val.property⟩, fun X hX ↦ by
      have hX' : TauCeti.Lie.Ad (I := 𝓡 d) (t.val : K) (TauCeti.Lie.Ad (I := 𝓡 d) (n : K)⁻¹ X) =
          TauCeti.Lie.Ad (I := 𝓡 d) (n : K)⁻¹ X := by
        have h1 := congrArg (TauCeti.Lie.Ad (I := 𝓡 d) (n : K)⁻¹) hX
        rwa [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel_left,
          map_mul, mul_apply_eq_comp] at h1
      have hmem :=
        TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (I := 𝓡 d) n.property (t.property _ hX')
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at hmem; simpa using hmem⟩
  let act : W → E → E := fun w p ↦
    Quotient.liftOn' w (fun n ↦ (actQ n p.1, actT n p.2)) fun n₁ n₂ hrel ↦ by
      have hs : (n₁ : K)⁻¹ * (n₂ : K) ∈ T := by
        simpa [Subgroup.mem_subgroupOf] using (QuotientGroup.leftRel_apply
          (s := T.subgroupOf (Subgroup.normalizer (T : Set K)))).mp hrel
      ext1
      · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.1
        rw [← hg]; apply QuotientGroup.eq.mpr
        rw [show (g * (n₁ : K)⁻¹)⁻¹ * (g * (n₂ : K)⁻¹) =
          (n₂ : K) * ((n₁ : K)⁻¹ * (n₂ : K))⁻¹ * (n₂ : K)⁻¹ by group]
        exact (n₂.property _).mp (T.inv_mem hs)
      · apply Subtype.ext; apply Subtype.ext
        have hcomm : ((n₁ : K)⁻¹ * (n₂ : K)) * (p.2.val : K) =
            (p.2.val : K) * ((n₁ : K)⁻¹ * (n₂ : K)) :=
          congrArg Subtype.val (mul_comm' (⟨_, hs⟩ : T) p.2.val)
        calc (n₁ : K) * (p.2.val : K) * (n₁ : K)⁻¹
            = (n₁ : K) * (((n₁ : K)⁻¹ * (n₂ : K)) * (p.2.val : K) *
                ((n₁ : K)⁻¹ * (n₂ : K))⁻¹) * (n₁ : K)⁻¹ := by rw [hcomm]; group
          _ = (n₂ : K) * (p.2.val : K) * (n₂ : K)⁻¹ := by group
  let _ : MulAction W E :=
    { smul := act
      one_smul := fun ⟨u, t⟩ ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
        ext1
        · change QuotientGroup.mk (g * (1 : K)⁻¹) = QuotientGroup.mk g; simp
        · exact Subtype.ext (Subtype.ext (by change (1 : K) * (t.val : K) * (1 : K)⁻¹ = _; simp))
      mul_smul := fun w₁ w₂ ⟨u, t⟩ ↦ by
        obtain ⟨n₁, rfl⟩ := T.normalizerQuotientMk_surjective w₁
        obtain ⟨n₂, rfl⟩ := T.normalizerQuotientMk_surjective w₂
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
        ext1
        · change QuotientGroup.mk (g * ((n₁ : K) * (n₂ : K))⁻¹) =
            QuotientGroup.mk (g * (n₂ : K)⁻¹ * (n₁ : K)⁻¹)
          rw [mul_inv_rev, mul_assoc]
        · exact Subtype.ext (Subtype.ext (by
            change ((n₁ : K) * (n₂ : K)) * (t.val : K) * ((n₁ : K) * (n₂ : K))⁻¹ =
              (n₁ : K) * ((n₂ : K) * (t.val : K) * (n₂ : K)⁻¹) * (n₁ : K)⁻¹; group)) }
  have hcont_smul : ContinuousConstSMul W E := ⟨fun w ↦ by
    obtain ⟨n, rfl⟩ := T.normalizerQuotientMk_surjective w
    refine Continuous.prodMk (Continuous.comp (g := actQ n) ?_ continuous_fst)
      (Continuous.subtype_mk (Continuous.subtype_mk ((continuous_const.mul
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))).mul
        continuous_const) _) _)
    rw [(QuotientGroup.isOpenQuotientMap_mk (N := T)).isQuotientMap.continuous_iff]
    exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)⟩
  have hquot : IsQuotientMap (conjQuotMapReg (d := d) T) := by
    have hcont : Continuous (conjQuotMapReg (d := d) T) := Continuous.subtype_mk
      ((continuous_conjQuotMap (K := K) T).comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))) _
    have hopen : IsOpenMap (conjQuotMapReg (d := d) T) := fun U hU ↦ by
      rw [isOpen_induced_iff]
      refine ⟨(fun p : E ↦ conjQuotMap (K := K) T (p.1, p.2.val)) '' U,
        isOpenMap_conjQuotMap_regular (d := d) T hT.isTorus.isClosed U hU, ?_⟩
      ext ⟨k, hk⟩
      exact ⟨fun ⟨p, hpU, hpk⟩ ↦ ⟨p, hpU, Subtype.ext hpk⟩,
        fun ⟨p, hpU, hpk⟩ ↦ ⟨p, hpU, congrArg Subtype.val hpk⟩⟩
    exact hopen.isQuotientMap hcont fun ⟨_, ⟨⟨u, t⟩, ⟨_, ht⟩, rfl⟩⟩ ↦ ⟨(u, ⟨t, ht⟩), rfl⟩
  have hconj_T : ∀ {a : K} {t₁ t₂ : T}, t₁ ∈ regularTorusSet (d := d) T →
      a * (t₂ : K) * a⁻¹ = (t₁ : K) → ∀ x ∈ T, a * x * a⁻¹ ∈ T := by
    intro a t₁ t₂ ht₁ ha x hx
    have hx' : x ∈ lieExp (I := 𝓡 d) ''
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T : Set _) := by
      rwa [hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓡 d)]
    obtain ⟨X, hX, rfl⟩ := hx'
    rw [TauCeti.Lie.conj_lieExp (I := 𝓡 d) a X]
    refine TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT.isTorus.isClosed (ht₁ _ ?_)
    have hfix2 := TauCeti.Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup t₂.property hX
    calc TauCeti.Lie.Ad (I := 𝓡 d) (t₁ : K) (TauCeti.Lie.Ad (I := 𝓡 d) a X)
        = TauCeti.Lie.Ad (I := 𝓡 d) (a * (t₂ : K) * a⁻¹ * a) X := by
            rw [← ha, ← mul_apply_eq_comp, ← map_mul]
      _ = TauCeti.Lie.Ad (I := 𝓡 d) (a * (t₂ : K)) X := by simp [mul_assoc]
      _ = TauCeti.Lie.Ad (I := 𝓡 d) a (TauCeti.Lie.Ad (I := 𝓡 d) (t₂ : K) X) := by
            rw [map_mul, mul_apply_eq_comp]
      _ = TauCeti.Lie.Ad (I := 𝓡 d) a X := by rw [hfix2]
  have horbit : ∀ {e₁ e₂ : E},
      conjQuotMapReg (d := d) T e₁ = conjQuotMapReg (d := d) T e₂ ↔
        e₁ ∈ MulAction.orbit W e₂ := by
    rintro ⟨u₁, ⟨t₁, ht₁⟩⟩ ⟨u₂, ⟨t₂, ht₂⟩⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective u₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective u₂
    constructor
    · intro heq
      have hconj : g₁ * (t₁ : K) * g₁⁻¹ = g₂ * (t₂ : K) * g₂⁻¹ := congrArg Subtype.val heq
      let a : K := g₁⁻¹ * g₂
      have ha : a * (t₂ : K) * a⁻¹ = (t₁ : K) := by
        simpa [a, mul_assoc] using (congrArg (fun x ↦ g₁⁻¹ * x * g₁) hconj).symm
      have ha_inv : a⁻¹ * (t₁ : K) * (a⁻¹)⁻¹ = (t₂ : K) := by rw [inv_inv, ← ha]; group
      have ha_norm : a ∈ Subgroup.normalizer (T : Set K) := fun x ↦
        ⟨hconj_T ht₁ ha x, fun hx ↦ by
          simpa [mul_assoc] using hconj_T ht₂ ha_inv (a * x * a⁻¹) hx⟩
      refine ⟨T.normalizerQuotientMk ⟨a, ha_norm⟩, ?_⟩
      ext1
      · change QuotientGroup.mk (g₂ * a⁻¹) = QuotientGroup.mk g₁
        rw [show g₂ * a⁻¹ = g₁ by simp [a]]
      · apply Subtype.ext; apply Subtype.ext; exact ha
    · rintro ⟨w, hw⟩
      obtain ⟨n, rfl⟩ := T.normalizerQuotientMk_surjective w
      have hrel : g₁⁻¹ * (g₂ * (n : K)⁻¹) ∈ T :=
        QuotientGroup.eq.mp (congrArg Prod.fst hw).symm
      have h2 : (t₁ : K) = (n : K) * (t₂ : K) * (n : K)⁻¹ :=
        (congrArg (fun e : E ↦ (e.2.val : K)) hw).symm
      have hcomm : (g₁⁻¹ * (g₂ * (n : K)⁻¹)) * (t₁ : K) =
          (t₁ : K) * (g₁⁻¹ * (g₂ * (n : K)⁻¹)) :=
        congrArg Subtype.val (mul_comm' (⟨_, hrel⟩ : T) t₁)
      apply Subtype.ext
      change g₁ * (t₁ : K) * g₁⁻¹ = g₂ * (t₂ : K) * g₂⁻¹
      calc g₁ * (t₁ : K) * g₁⁻¹
          = g₁ * ((g₁⁻¹ * (g₂ * (n : K)⁻¹)) * (t₁ : K) *
              (g₁⁻¹ * (g₂ * (n : K)⁻¹))⁻¹) * g₁⁻¹ := by rw [hcomm]; group
        _ = (g₂ * (n : K)⁻¹) * ((n : K) * (t₂ : K) * (n : K)⁻¹) * (g₂ * (n : K)⁻¹)⁻¹ := by
            rw [← h2]; group
        _ = g₂ * (t₂ : K) * g₂⁻¹ := by group
  have hfree : ∀ (w : W) (e : E), w • e = e → w = 1 := fun w ⟨u, t⟩ hw ↦ by
    obtain ⟨n, rfl⟩ := T.normalizerQuotientMk_surjective w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    have h1 : QuotientGroup.mk (g * (n : K)⁻¹) = QuotientGroup.mk g := congrArg Prod.fst hw
    have hrel : (g * (n : K)⁻¹)⁻¹ * g ∈ T := QuotientGroup.eq.mp h1
    exact (T.normalizerQuotientMk_eq_one_iff n).mpr (by simpa [mul_assoc] using hrel)
  have hfinW : Finite W := hT.finite_normalizerQuotient (𝓡 d)
  have hdisj : ∀ e : E, ∃ U ∈ 𝓝 e, ∀ w : W, ((w • ·) '' U ∩ U).Nonempty → w = 1 := fun e ↦ by
    have hsep : ∀ w : W, w ≠ 1 → ∃ U : Set E, IsOpen U ∧ e ∈ U ∧ Disjoint ((w • ·) '' U) U :=
      fun w hw ↦ by
        obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hdisj⟩ := t2_separation (fun h ↦ hw (hfree w e h))
        refine ⟨V₂ ∩ (w • ·) ⁻¹' V₁, hV₂.inter (hV₁.preimage (continuous_const_smul w)),
          ⟨h2, h1⟩, Set.disjoint_left.mpr ?_⟩
        rintro x ⟨y, hyU, rfl⟩ hxU; exact Set.disjoint_left.mp hdisj hyU.2 hxU.1
    choose Uf hUf_open hUf_mem hUf_disj using hsep
    let U : Set E := ⋂ (w : W) (hw : w ≠ 1), Uf w hw
    refine ⟨U, (isOpen_iInter_of_finite fun w ↦
      isOpen_iInter_of_finite fun hw ↦ hUf_open w hw).mem_nhds
      (Set.mem_iInter.mpr fun w ↦ Set.mem_iInter.mpr fun hw ↦ hUf_mem w hw), fun w hne ↦ ?_⟩
    by_contra hw
    obtain ⟨x, ⟨y, hyU, rfl⟩, hxU⟩ := hne
    exact Set.disjoint_left.mp (hUf_disj w hw)
      ⟨y, (Set.mem_iInter.mp (Set.mem_iInter.mp hyU w) hw), rfl⟩
      (Set.mem_iInter.mp (Set.mem_iInter.mp hxU w) hw)
  exact ({ toIsQuotientMap := hquot
           continuous_const_smul := hcont_smul.continuous_const_smul
           apply_eq_iff_mem_orbit := horbit
           disjoint := hdisj } : IsQuotientCoveringMap (conjQuotMapReg (d := d) T) W).isCoveringMap

end WeylCovering

/-! ### 3. Codimension `≥ 3` singular locus and Sard avoidance -/

section SingularLocusSard

variable {d : ℕ} {K : Type u} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin d)) K]
  [Group K] [IsTopologicalGroup K] [LieGroup (𝓡 d) ∞ K] [T2Space K]
  [CompactSpace K] [ConnectedSpace K]

private local instance : BoundarylessManifold (𝓡 d) K := ContMDiffMul.boundarylessManifold
private local instance : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) K) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

private theorem exists_singular_cover_subgroups (T : Subgroup K) [IsMulCommutative T]
    (hT : TauCeti.Lie.IsMaximalTorus T) :
    ∃ (m : ℕ) (H Z : Fin m → Subgroup K),
      (∀ j, IsClosed (H j : Set K)) ∧
      (∀ j, IsClosed (Z j : Set K)) ∧
      (∀ j, Z j = Subgroup.centralizer (H j : Set K)) ∧
      (∀ j, finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)) + 3 ≤
        finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (Z j))) ∧
      ((regularGroupSet (d := d) T)ᶜ ⊆
        ⋃ j : Fin m, { k : K | ∃ g : K, ∃ h ∈ H j, k = g * h * g⁻¹ }) := by
  obtain ⟨B, hSymm, hPos, hAd⟩ :=
    TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant (I := 𝓡 d) (G := K)
  let core := withBilinInnerProductCore B hSymm hPos
  let _ : NormedAddCommGroup (WithBilin B) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (WithBilin B) := InnerProductSpace.ofCore core.toCore
  let e := withBilinEquiv B
  have : FiniteDimensional ℝ (WithBilin B) := e.symm.finiteDimensional
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isTorus.isConnected
  let 𝔱 := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule
  let 𝔱' : Submodule ℝ (WithBilin B) := 𝔱.comap e.toLinearMap
  let 𝔮' : Submodule ℝ (WithBilin B) := 𝔱'ᗮ
  let ρ : T →* WithBilin B →ₗ[ℝ] WithBilin B :=
    { toFun := fun t ↦ e.symm.toLinearMap ∘ₗ
        (TauCeti.Lie.Ad (I := 𝓡 d) (t : K)).toLinearEquiv.toLinearMap ∘ₗ e.toLinearMap
      map_one' := LinearMap.ext fun _ ↦ by simp [e, withBilinEquiv]
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [e, withBilinEquiv] }
  have hρ_cont : ∀ v : WithBilin B, Continuous fun t : T ↦ ρ t v := fun v ↦
    e.symm.toLinearMap.continuous_of_finiteDimensional.comp
      ((TauCeti.Lie.contMDiff_Ad_apply (I := 𝓡 d) (G := K)).continuous.comp
        (continuous_subtypeVal.prodMk continuous_const))
  have hρ_orth : ∀ (t : T) (x y : WithBilin B), ⟪ρ t x, ρ t y⟫ = ⟪x, y⟫ := fun t x y ↦ by
    change B (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e x))
        (TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e y)) = B (e x) (e y)
    simpa [ContRepresentation.toRepresentation_apply,
      TauCeti.Lie.continuousAdjointRepresentation_apply] using hAd.apply (t : K) (e x) (e y)
  have h𝔮'_inv : ∀ (t : T), ∀ w ∈ 𝔮', ρ t w ∈ 𝔮' := fun t w hw ↦
    (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ by
      have hfix : ρ t⁻¹ u = u := e.injective
        (TauCeti.Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (T.inv_mem t.property) hu)
      rw [← hρ_orth t⁻¹ u (ρ t w), hfix]
      have hcancel : ρ t⁻¹ (ρ t w) = w := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hcancel]; exact hw u hu
  have hnofix_𝔮' : ∀ v : WithBilin B, v ∈ 𝔮' → (∀ t : T, ρ t v = v) → v = 0 := fun v hv hfix ↦ by
    have hv_cent : e v ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d)
        (Subgroup.centralizer (T : Set K)) :=
      TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_forall fun s ↦ by
        rw [Subgroup.mem_centralizer_iff]; intro t ht
        have hconj := TauCeti.Lie.conj_lieExp (I := 𝓡 d) t (s • e v)
        have hAd_v : TauCeti.Lie.Ad (I := 𝓡 d) t (e v) = e v := congrArg e (hfix ⟨t, ht⟩)
        rw [map_smul, hAd_v] at hconj
        exact eq_mul_of_mul_inv_eq hconj
    rw [hT.lieSubalgebraOfSubgroup_centralizer (I := 𝓡 d)] at hv_cent
    exact inner_self_eq_zero.mp (hv v hv_cent)
  let ρq : T →* 𝔮' →ₗ[ℝ] 𝔮' :=
    { toFun := fun t ↦
        { toFun := fun w ↦ ⟨ρ t w.val, h𝔮'_inv t w.val w.property⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (ρ t) a.val b.val)
          map_smul' := fun r a ↦ Subtype.ext (map_smul (ρ t) r a.val) }
      map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) }
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hT.isTorus.exists_closedZpowers_eq (I := 𝓡 d)
  let t₀' : T := ⟨t₀, ht₀_mem⟩
  have ht₀' : (Subgroup.zpowers t₀').topologicalClosure = ⊤ := by
    ext ⟨x, hx⟩; simp only [Subgroup.mem_top, iff_true]
    change (⟨x, hx⟩ : T) ∈ closure (Subgroup.zpowers t₀' : Set T)
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have himg : (Subtype.val : T → K) '' (Subgroup.zpowers t₀' : Set T) =
        (Subgroup.zpowers t₀ : Set K) := by
      ext y; constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (T.coe_zpow t₀' k).symm⟩
      · rintro ⟨k, rfl⟩; exact ⟨t₀' ^ k, ⟨k, rfl⟩, T.coe_zpow t₀' k⟩
    change x ∈ closure ((Subtype.val : T → K) '' (Subgroup.zpowers t₀' : Set T))
    rw [himg]; have hx' : x ∈ TauCeti.closedZpowers t₀ := by rw [ht₀_eq]; exact hx
    rwa [TauCeti.closedZpowers_def] at hx'
  obtain ⟨m, Pq, _, hPq_dim, hPq_inv, hPq_orth⟩ :=
    exists_two_dim_invariant_planes ρq (fun w ↦ (hρ_cont w.val).subtype_mk _)
      (fun t x y ↦ hρ_orth t x.val y.val) t₀' ht₀'
      (fun w hw ↦ Subtype.ext (hnofix_𝔮' w.val w.property fun t ↦ congrArg Subtype.val (hw t)))
      (finrank ℝ (⊤ : Submodule ℝ 𝔮')) ⊤ rfl (fun _ _ _ ↦ trivial)
  let P : Fin m → Submodule ℝ (WithBilin B) := fun j ↦ (Pq j).map 𝔮'.subtype
  let V : Fin m → Submodule ℝ (LeftInvariantDerivation (𝓡 d) K) := fun j ↦ (P j).map e.toLinearMap
  have hP_le : ∀ j, P j ≤ 𝔮' := fun j ↦ Submodule.map_subtype_le _ _
  have hV_dim : ∀ j, finrank ℝ (V j) = 2 := fun j ↦ by
    have h1 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective 𝔮'.subtype Subtype.val_injective (Pq j)).symm
    have h2 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective e.toLinearMap e.injective (P j)).symm
    rw [h2, h1, hPq_dim j]
  let H : Fin m → Subgroup K := fun j ↦
    { carrier := { k : K | k ∈ T ∧ ∀ X ∈ V j, TauCeti.Lie.Ad (I := 𝓡 d) k X = X }
      mul_mem' := fun ⟨haT, ha⟩ ⟨hbT, hb⟩ ↦ ⟨T.mul_mem haT hbT, fun X hX ↦ by
        rw [map_mul, mul_apply_eq_comp, hb X hX, ha X hX]⟩
      one_mem' := ⟨T.one_mem, fun _ _ ↦ by simp⟩
      inv_mem' := fun {a} ⟨haT, ha⟩ ↦ ⟨T.inv_mem haT, fun X hX ↦ by
        have h1 := congrArg (TauCeti.Lie.Ad (I := 𝓡 d) a⁻¹) (ha X hX)
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h1
        simpa using h1.symm⟩ }
  let Z : Fin m → Subgroup K := fun j ↦ Subgroup.centralizer (H j : Set K)
  have hH_closed : ∀ j, IsClosed (H j : Set K) := fun j ↦ by
    have heq : (H j : Set K) =
        (T : Set K) ∩ ⋂ X : V j, { k : K | TauCeti.Lie.Ad (I := 𝓡 d) k X.val = X.val } := by
      ext k; simp [H]
    rw [heq]
    refine hT.isTorus.isClosed.inter (isClosed_iInter fun X ↦ isClosed_eq ?_ continuous_const)
    exact (TauCeti.Lie.contMDiff_Ad_apply (I := 𝓡 d) (G := K)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hZ_closed : ∀ j, IsClosed (Z j : Set K) := fun j ↦ Set.isClosed_centralizer _
  have hdim_gap : ∀ j,
      finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)) + 3 ≤
        finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (Z j)) := fun j ↦ by
    have hLieH_le_LieT : (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)).toSubmodule ≤ 𝔱 :=
      TauCeti.Lie.lieSubalgebraOfSubgroup_mono (fun _ hk ↦ hk.1)
    have hLieH_lt : finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)) <
        finrank ℝ 𝔱 := by
      by_contra hge
      have heq_sub := Submodule.eq_of_le_of_finrank_eq hLieH_le_LieT
        (le_antisymm (Submodule.finrank_mono hLieH_le_LieT) (not_lt.mp hge))
      have hT_le_H : T ≤ H j := fun t ht ↦ by
        have ht' : t ∈ lieExp (I := 𝓡 d) ''
            (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T : Set _) := by
          rwa [hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓡 d)]
        obtain ⟨X, hX, rfl⟩ := ht'
        have hXH : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j) :=
          show X ∈ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)).toSubmodule by
            rw [heq_sub]; exact hX
        exact TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup (hH_closed j) hXH
      have : Nontrivial (V j) := Module.finrank_pos_iff (R := ℝ).mp (by rw [hV_dim j]; omega)
      obtain ⟨v, hv⟩ := exists_ne (0 : V j)
      obtain ⟨w, hwP, hwv⟩ := Submodule.mem_map.mp v.property
      have hw0 : w = 0 := hnofix_𝔮' w (hP_le j hwP) fun t ↦ e.injective (by
        change TauCeti.Lie.Ad (I := 𝓡 d) (t : K) (e.toLinearMap w) = e.toLinearMap w
        rw [hwv]; exact (hT_le_H t.property).2 v.val v.property)
      exact hv (Subtype.ext (by rw [← hwv, hw0, map_zero]; rfl))
    have hLieT_le_LieZ :
        𝔱 ≤ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (Z j)).toSubmodule :=
      TauCeti.Lie.lieSubalgebraOfSubgroup_mono fun t ht ↦ Subgroup.mem_centralizer_iff.mpr
        fun h hh ↦ congrArg Subtype.val (mul_comm' (⟨h, hh.1⟩ : T) ⟨t, ht⟩)
    have hVj_le_LieZ :
        V j ≤ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (Z j)).toSubmodule := fun X hX ↦
      TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_forall fun s ↦ by
        rw [Subgroup.mem_centralizer_iff]; intro h hh
        have hconj := TauCeti.Lie.conj_lieExp (I := 𝓡 d) h (s • X)
        rw [map_smul, hh.2 X hX] at hconj; exact eq_mul_of_mul_inv_eq hconj
    have hdisj_tV : 𝔱 ⊓ V j = ⊥ := eq_bot_iff.mpr fun X ⟨hXt, hXV⟩ ↦ by
      obtain ⟨w, hwP, rfl⟩ := Submodule.mem_map.mp hXV
      have hw0 : w = 0 := inner_self_eq_zero.mp (hP_le j hwP w hXt)
      simp [hw0]
    have hdim_sup : finrank ℝ ↥(𝔱 ⊔ V j) = finrank ℝ 𝔱 + 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (V j)
      rwa [hdisj_tV, finrank_bot, add_zero, hV_dim j] at h1
    have hle_Z := Submodule.finrank_mono (sup_le hLieT_le_LieZ hVj_le_LieZ)
    rw [hdim_sup] at hle_Z
    exact le_trans (by omega) hle_Z
  refine ⟨m, H, Z, hH_closed, hZ_closed, fun _ ↦ rfl, hdim_gap, fun k hk ↦ ?_⟩
  have hcov : k ∈ ⋃ g : K, (T.map (MulAut.conj g).toMonoidHom : Set K) := by
    rw [hT.iUnion_map_conj_eq_univ (𝓡 d)]; trivial
  obtain ⟨g, ⟨t, htT, rfl⟩⟩ := Set.mem_iUnion.mp hcov
  have ht_not_reg : (⟨t, htT⟩ : T) ∉ regularTorusSet (d := d) T := fun hreg ↦
    hk ⟨(QuotientGroup.mk g, ⟨t, htT⟩), ⟨trivial, hreg⟩, rfl⟩
  simp only [regularTorusSet, Set.mem_ofPred_eq, not_forall] at ht_not_reg
  obtain ⟨X, hX_fix, hX_not_t⟩ := ht_not_reg
  obtain ⟨y, hy_t', z, hz_q', hxyz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := 𝔱') (e.symm X)
  have hz_ne : z ≠ 0 := fun hz0 ↦ hX_not_t (by
    have hx_t' : e.symm X ∈ 𝔱' := by rwa [hxyz, hz0, add_zero]
    have hx_t : e (e.symm X) ∈ 𝔱 := hx_t'
    rw [e.apply_symm_apply] at hx_t; exact hx_t)
  have hz_fix : ρ ⟨t, htT⟩ z = z := by
    have hx_fix : ρ ⟨t, htT⟩ (e.symm X) = e.symm X := e.injective (by simpa [ρ] using hX_fix)
    have hy_fix : ρ ⟨t, htT⟩ y = y := e.injective
      (TauCeti.Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup htT hy_t')
    rw [hxyz, map_add, hy_fix] at hx_fix; exact add_left_cancel hx_fix
  have hex_j : ∃ j : Fin m, ∃ v ∈ Pq j, ⟪(⟨z, hz_q'⟩ : 𝔮'), v⟫ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hz_ne (congrArg Subtype.val (hPq_orth ⟨z, hz_q'⟩ trivial hall))
  obtain ⟨j, v, hv_mem, hinner_ne⟩ := hex_j
  obtain ⟨u, hu_mem, w, hw_perp, huw⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := Pq j) (⟨z, hz_q'⟩ : 𝔮')
  have hu_ne : u ≠ 0 := fun hu0 ↦ hinner_ne (by
    rw [huw, hu0, zero_add, real_inner_comm]; exact hw_perp v hv_mem)
  have hu_fix : ρq ⟨t, htT⟩ u = u := by
    have hdiff : ρq ⟨t, htT⟩ u - u = w - ρq ⟨t, htT⟩ w := by
      have h1 := congrArg (ρq ⟨t, htT⟩) huw
      rw [map_add, show ρq ⟨t, htT⟩ ⟨z, hz_q'⟩ = ⟨z, hz_q'⟩ from Subtype.ext hz_fix, huw] at h1
      exact sub_eq_sub_iff_add_eq_add.mpr (by abel_nf at h1 ⊢; exact h1.symm)
    have hrhs : w - ρq ⟨t, htT⟩ w ∈ (Pq j)ᗮ :=
      (Pq j)ᗮ.sub_mem hw_perp ((Submodule.mem_orthogonal _ _).mpr fun a ha ↦ by
        have h1 : ⟪(ρq ⟨t, htT⟩⁻¹ a).val, w.val⟫ = 0 :=
          hw_perp (ρq ⟨t, htT⟩⁻¹ a) (hPq_inv j ⟨t, htT⟩⁻¹ a ha)
        rw [← hρ_orth ⟨t, htT⟩ (ρq ⟨t, htT⟩⁻¹ a).val w.val] at h1
        have hcancel : ρ ⟨t, htT⟩ (ρq ⟨t, htT⟩⁻¹ a).val = a.val := by
          change ρ ⟨t, htT⟩ (ρ ⟨t, htT⟩⁻¹ a.val) = a.val
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [hcancel] at h1; exact h1)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((hdiff ▸ hrhs) _ ((Pq j).sub_mem (hPq_inv j ⟨t, htT⟩ u hu_mem) hu_mem)))
  let ρj : T →* Pq j →ₗ[ℝ] Pq j :=
    { toFun := fun s ↦
        { toFun := fun a ↦ ⟨ρq s a.val, hPq_inv j s a.val a.property⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (ρq s) a.val b.val)
          map_smul' := fun r a ↦ Subtype.ext (map_smul (ρq s) r a.val) }
      map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) }
  have hid : ρj ⟨t, htT⟩ = LinearMap.id :=
    eq_id_of_finrank_two_of_det_one_of_fixed (hPq_dim j) (ρj ⟨t, htT⟩)
      (fun a b ↦ hρ_orth ⟨t, htT⟩ a.val.val b.val.val)
      (isOrthogonal_det_eq_one_of_connected ρj
        (fun a ↦ ((hρ_cont a.val.val).subtype_mk _).subtype_mk _)
        (fun s a b ↦ hρ_orth s a.val.val b.val.val) ⟨t, htT⟩)
      (v₁ := ⟨u, hu_mem⟩) (fun h ↦ hu_ne (congrArg Subtype.val h)) (Subtype.ext hu_fix)
  refine Set.mem_iUnion.mpr ⟨j, ⟨g, t, ⟨htT, fun Y hY ↦ ?_⟩, rfl⟩⟩
  obtain ⟨w', hw'P, rfl⟩ := Submodule.mem_map.mp hY
  obtain ⟨a, haPq, rfl⟩ := Submodule.mem_map.mp hw'P
  simpa [ρj, ρq, ρ] using congrArg (fun b : Pq j ↦ e b.val.val) (DFunLike.congr_fun hid ⟨a, haPq⟩)

private theorem exists_leftMul_mem_regularGroupSet (T : Subgroup K) [IsMulCommutative T]
    (hT : TauCeti.Lie.IsMaximalTorus T) {g : (Fin 2 → ℝ) → K}
    (hg : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓡 d) ∞ g) :
    ∃ k : K, ∀ x : Fin 2 → ℝ, k * g x ∈ regularGroupSet (d := d) T := by
  obtain ⟨m, H, Z, hH_closed, hZ_closed, hZ_eq, hdim_gap, hcover⟩ :=
    exists_singular_cover_subgroups (d := d) T hT
  have hnull_j : ∀ j : Fin m,
      TauCeti.IsNullSet (𝓡 d) { k : K | ∃ x : Fin 2 → ℝ, ∃ y : K, ∃ h ∈ H j,
        k = y * h * y⁻¹ * (g x)⁻¹ } := fun j ↦ by
    let dH := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓡 d) (hH_closed j)
    let _ : ChartedSpace (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)).toSubmodule
        (H j) := dH.chartedSpace
    let _ : LieGroup 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)).toSubmodule)
        ∞ (H j) := dH.lieGroup
    let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 d) (hZ_closed j)
    have _ := Subgroup.isManifold_quotientOfIsClosed (I := 𝓡 d) (hZ_closed j)
    have hsubm := Subgroup.isSubmersion_quotientMk (I := 𝓡 d) (hZ_closed j)
    let IH := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)).toSubmodule)
    let IQ := 𝓘(ℝ, Subgroup.QuotientModelSpace (𝓡 d) (Z j))
    let I2 := 𝓘(ℝ, Fin 2 → ℝ)
    let Ψ : (K ⧸ Z j) × H j → K := fun p ↦
      Quotient.liftOn' p.1 (fun y : K ↦ y * (p.2 : K) * y⁻¹) fun y₁ y₂ hrel ↦ by
        have hmem : y₁⁻¹ * y₂ ∈ Z j := QuotientGroup.leftRel_apply.mp hrel
        rw [hZ_eq j] at hmem
        have hcomm := Subgroup.mem_centralizer_iff.mp hmem (p.2 : K) p.2.property
        calc y₁ * (p.2 : K) * y₁⁻¹
            = y₁ * ((y₁⁻¹ * y₂) * (p.2 : K) * (y₁⁻¹ * y₂)⁻¹) * y₁⁻¹ := by rw [← hcomm]; group
          _ = y₂ * (p.2 : K) * y₂⁻¹ := by group
    have hΨ_smooth : ContMDiff (IQ.prod IH) (𝓡 d) ∞ Ψ := fun ⟨q₀, h₀⟩ ↦ by
      obtain ⟨y₀, hy₀⟩ := QuotientGroup.mk_surjective q₀
      obtain ⟨U, hU_open, hq₀U, s, hs_smooth, hs_sec⟩ :=
        hsubm.exists_contMDiffOn_section_of_surjective QuotientGroup.mk_surjective y₀
      rw [hy₀] at hq₀U
      have hsAt := (hs_smooth.contMDiffAt (hU_open.mem_nhds hq₀U)).comp (q₀, h₀)
        (contMDiffAt_fst (I := IQ) (J := IH))
      have hhAt := dH.contMDiff_subtypeVal.contMDiffAt.comp (q₀, h₀)
        (contMDiffAt_snd (I := IQ) (J := IH))
      refine ((hsAt.mul hhAt).mul hsAt.inv).congr_of_eventuallyEq ?_
      filter_upwards [(hU_open.preimage continuous_fst).mem_nhds hq₀U] with p hpU
      dsimp only [Ψ]; rw [← hs_sec p.1 hpU]; rfl
    let Θ : ((K ⧸ Z j) × H j) × (Fin 2 → ℝ) → K := fun p ↦ Ψ p.1 * (g p.2)⁻¹
    have hΘ_smooth : ContMDiff ((IQ.prod IH).prod I2) (𝓡 d) ∞ Θ :=
      (hΨ_smooth.comp contMDiff_fst).mul (hg.comp contMDiff_snd).inv
    have hdim_Q := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup
      (𝓡 d) (Z j) (hZ_closed j)
    have hdim_lt :
        finrank ℝ ((Subgroup.QuotientModelSpace (𝓡 d) (Z j) ×
          (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)).toSubmodule) × (Fin 2 → ℝ)) <
          finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      have hdim_R2 : finrank ℝ (Fin 2 → ℝ) = 2 := by simp
      rw [finrank_prod, finrank_prod, hdim_R2]
      have hgap : finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (H j)).toSubmodule + 3 ≤
          finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (Z j)).toSubmodule := hdim_gap j
      change finrank ℝ (Subgroup.QuotientModelSpace (𝓡 d) (Z j)) +
          finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (Z j)).toSubmodule =
          finrank ℝ (EuclideanSpace ℝ (Fin d)) at hdim_Q
      omega
    have : CompactSpace (K ⧸ Z j) := Quotient.compactSpace
    have : CompactSpace (H j) := isCompact_iff_compactSpace.mp (hH_closed j).isCompact
    have : SigmaCompactSpace (((K ⧸ Z j) × H j) × (Fin 2 → ℝ)) := inferInstance
    have : LindelofSpace (((K ⧸ Z j) × H j) × (Fin 2 → ℝ)) := inferInstance
    have hrange_null : TauCeti.IsNullSet (𝓡 d) (Set.range Θ) :=
      (hΘ_smooth.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank hdim_lt
    exact hrange_null.mono fun k ⟨x, y, h, hh, hk⟩ ↦ ⟨((QuotientGroup.mk y, ⟨h, hh⟩), x), hk.symm⟩
  obtain ⟨k, hk⟩ := (TauCeti.IsNullSet.iUnion hnull_j).dense_compl.nonempty
  refine ⟨k, fun x ↦ ?_⟩
  by_contra hnot
  obtain ⟨j, y, h, hh, hEq⟩ := Set.mem_iUnion.mp (hcover hnot)
  exact hk (Set.mem_iUnion.mpr ⟨j, ⟨x, y, h, hh, by
    calc k = (k * g x) * (g x)⁻¹ := by group
      _ = y * h * y⁻¹ * (g x)⁻¹ := by rw [hEq]⟩⟩)

end SingularLocusSard

/-! ### 4. Smooth approximation, covering lift, and triviality of `π_ 2 K 1` -/

section HomotopyVanishing

variable {d : ℕ} {K : Type u} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin d)) K]
  [Group K] [IsTopologicalGroup K] [LieGroup (𝓡 d) ∞ K] [T2Space K]
  [CompactSpace K] [ConnectedSpace K]

private local instance : BoundarylessManifold (𝓡 d) K := ContMDiffMul.boundarylessManifold

/-- Piecewise-linear ramp `unitInterval → unitInterval` equal to `0` on `[0, 1/3]` and `1` on
`[2/3, 1]`. -/
private noncomputable def collarRamp : C(unitInterval, unitInterval) :=
  ⟨fun t ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1),
    continuous_projIcc.comp ((continuous_const.mul continuous_subtypeVal).sub continuous_const)⟩

private theorem collarRamp_eq_zero_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 3) :
    collarRamp t = 0 := Set.projIcc_of_le_left zero_le_one (by linarith)

private theorem collarRamp_eq_one_of_ge {t : unitInterval} (ht : (2 / 3 : ℝ) ≤ (t : ℝ)) :
    collarRamp t = 1 := Set.projIcc_of_right_le zero_le_one (by linarith)

omit [IsTopologicalGroup K] [ConnectedSpace K] in
private theorem exists_smooth_homotopic_genLoop (p : Ω^ (Fin 2) K (1 : K)) :
    ∃ (g : C(Fin 2 → ℝ, K)) (q : Ω^ (Fin 2) K (1 : K)),
      ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓡 d) ∞ g ∧
      (∀ z : Fin 2 → unitInterval, q z = g fun i ↦ (z i : ℝ)) ∧
      GenLoop.Homotopic p q := by
  let p₁ : Ω^ (Fin 2) K (1 : K) :=
    ⟨⟨fun z ↦ p fun i ↦ collarRamp (z i),
        p.val.continuous.comp
          (continuous_pi fun i ↦ collarRamp.continuous.comp (continuous_apply i))⟩,
      fun z ⟨i, hi⟩ ↦ GenLoop.boundary p _ ⟨i, by
        rcases hi with h0 | h1
        · exact Or.inl (collarRamp_eq_zero_of_le (by simp [h0]))
        · exact Or.inr (collarRamp_eq_one_of_ge (by simp [h1]; norm_num))⟩⟩
  have hp_p₁ : GenLoop.Homotopic p p₁ :=
    GenLoop.homotopic_of_forall_apply_eq_comp (fun _ ↦ collarRamp)
      (fun _ ↦ collarRamp_eq_zero_of_le (by norm_num))
      (fun _ ↦ collarRamp_eq_one_of_ge (by norm_num)) (fun _ ↦ rfl)
  let clamp : C(Fin 2 → ℝ, Fin 2 → unitInterval) :=
    ⟨fun x i ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x i),
      continuous_pi fun i ↦ continuous_projIcc.comp (continuous_apply i)⟩
  let f : C(Fin 2 → ℝ, K) := p₁.val.comp clamp
  let S : Set (Fin 2 → ℝ) := { x : Fin 2 → ℝ | ∃ i : Fin 2, x i ≤ 0 ∨ 1 ≤ x i }
  let U : Set (Fin 2 → ℝ) := { x : Fin 2 → ℝ | ∃ i : Fin 2, x i < 1 / 3 ∨ 2 / 3 < x i }
  have hS_closed : IsClosed S := by
    have heq : S = ⋃ i : Fin 2, ((fun x : Fin 2 → ℝ ↦ x i) ⁻¹' Set.Iic 0 ∪
        (fun x : Fin 2 → ℝ ↦ x i) ⁻¹' Set.Ici 1) := by ext x; simp [S]
    rw [heq]
    exact isClosed_iUnion_of_finite fun i ↦
      (isClosed_Iic.preimage (continuous_apply i)).union
        (isClosed_Ici.preimage (continuous_apply i))
  have hU_open : IsOpen U := by
    have heq : U = ⋃ i : Fin 2, ((fun x : Fin 2 → ℝ ↦ x i) ⁻¹' Set.Iio (1 / 3) ∪
        (fun x : Fin 2 → ℝ ↦ x i) ⁻¹' Set.Ioi (2 / 3)) := by ext x; simp [U]
    rw [heq]
    exact isOpen_iUnion fun i ↦
      (isOpen_Iio.preimage (continuous_apply i)).union (isOpen_Ioi.preimage (continuous_apply i))
  have hSU : S ⊆ U := fun _ ⟨i, hi⟩ ↦
    hi.elim (fun h ↦ ⟨i, Or.inl (by linarith)⟩) (fun h ↦ ⟨i, Or.inr (by linarith)⟩)
  have hf_on_U : ∀ x ∈ U, f x = 1 := fun x ⟨i, hi⟩ ↦ by
    change p (fun j ↦ collarRamp (Set.projIcc 0 1 zero_le_one (x j))) = 1
    apply GenLoop.boundary p
    rcases hi with h | h
    · exact ⟨i, Or.inl (collarRamp_eq_zero_of_le
        (max_le (by norm_num) ((min_le_right _ _).trans h.le)))⟩
    · exact ⟨i, Or.inr (collarRamp_eq_one_of_ge
        (le_max_of_le_right (le_min (by norm_num) h.le)))⟩
  obtain ⟨g, hg_smooth, ⟨H⟩⟩ :=
    f.exists_contMDiff_homotopicRel (I := 𝓘(ℝ, Fin 2 → ℝ)) (J := 𝓡 d) ⊤ hS_closed
      (hU_open.mem_nhdsSet.mpr hSU) (contMDiffOn_const.congr hf_on_U)
  let ι : C(Fin 2 → unitInterval, Fin 2 → ℝ) :=
    ⟨fun z i ↦ (z i : ℝ), continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i)⟩
  have hclamp_ι : ∀ z : Fin 2 → unitInterval, clamp (ι z) = z := fun z ↦
    funext fun i ↦ Set.projIcc_of_mem zero_le_one (z i).property
  have hι_bd : ∀ z ∈ Cube.boundary (Fin 2), ι z ∈ S := fun z ⟨i, hi⟩ ↦
    hi.elim (fun h0 ↦ ⟨i, Or.inl (by simp [ι, h0])⟩) (fun h1 ↦ ⟨i, Or.inr (by simp [ι, h1])⟩)
  let q : Ω^ (Fin 2) K (1 : K) :=
    ⟨g.comp ι, fun z hz ↦ by
      have h1 := (H.eq_fst 1 (hι_bd z hz)).symm.trans (H.apply_one (ι z))
      have h2 : f (ι z) = 1 := by
        change p₁ (clamp (ι z)) = 1; rw [hclamp_ι z]; exact GenLoop.boundary p₁ z hz
      exact h1.symm.trans h2⟩
  have hp₁_q : GenLoop.Homotopic p₁ q :=
    GenLoop.homotopic_of_continuousMap
      ⟨fun w : unitInterval × (Fin 2 → unitInterval) ↦ H (w.1, ι w.2),
        H.continuous.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd))⟩
      (fun z ↦ by
        change H (0, ι z) = p₁ z; rw [H.apply_zero]
        change p₁ (clamp (ι z)) = p₁ z; rw [hclamp_ι z])
      (fun z ↦ H.apply_one (ι z))
      (fun t z hz ↦ by
        change H (t, ι z) = 1; rw [H.eq_fst t (hι_bd z hz)]
        change p₁ (clamp (ι z)) = 1; rw [hclamp_ι z]; exact GenLoop.boundary p₁ z hz)
  exact ⟨g, q, hg_smooth, fun _ ↦ rfl, hp_p₁.trans hp₁_q⟩

private theorem isConnected_cube_boundary_fin_two :
    IsConnected (Cube.boundary (Fin 2)) := by
  let L₀ : Set (Fin 2 → unitInterval) := { z | z 0 = 0 }
  let L₁ : Set (Fin 2 → unitInterval) := { z | z 0 = 1 }
  let B₀ : Set (Fin 2 → unitInterval) := { z | z 1 = 0 }
  let B₁ : Set (Fin 2 → unitInterval) := { z | z 1 = 1 }
  have hL : ∀ c : unitInterval, IsConnected { z : Fin 2 → unitInterval | z 0 = c } := fun c ↦ by
    rw [show { z : Fin 2 → unitInterval | z 0 = c } = Set.range (fun t : unitInterval ↦ ![c, t]) by
      ext z; exact ⟨fun h ↦ ⟨z 1, funext fun i ↦ by fin_cases i <;> [exact h.symm; rfl]⟩,
        fun ⟨t, ht⟩ ↦ by rw [← ht]; rfl⟩]
    exact isConnected_range (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_const; exact continuous_id])
  have hB : ∀ c : unitInterval, IsConnected { z : Fin 2 → unitInterval | z 1 = c } := fun c ↦ by
    rw [show { z : Fin 2 → unitInterval | z 1 = c } = Set.range (fun t : unitInterval ↦ ![t, c]) by
      ext z; exact ⟨fun h ↦ ⟨z 0, funext fun i ↦ by fin_cases i <;> [rfl; exact h.symm]⟩,
        fun ⟨t, ht⟩ ↦ by rw [← ht]; rfl⟩]
    exact isConnected_range (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_id; exact continuous_const])
  have h1 := (hL 0).union ⟨![0, 0], rfl, rfl⟩ (hB 0)
  have h2 := h1.union ⟨![1, 0], Or.inr rfl, rfl⟩ (hL 1)
  have h3 := h2.union ⟨![0, 1], Or.inl (Or.inl rfl), rfl⟩ (hB 1)
  have heq_bd : Cube.boundary (Fin 2) = ((L₀ ∪ B₀) ∪ L₁) ∪ B₁ := by
    ext z; simp only [Cube.boundary, Set.mem_ofPred_eq, Set.mem_union, L₀, L₁, B₀, B₁,
      Fin.exists_fin_two]; tauto
  rwa [heq_bd]

end HomotopyVanishing

private theorem subsingleton_secondHomotopyGroup_of_torus {d : ℕ} {K : Type u}
    [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin d)) K]
    [Group K] [LieGroup (𝓡 d) ∞ K] [T2Space K]
    (T : Subgroup K) (hT : TauCeti.Lie.IsTorus T) (t₀ : T) :
    Subsingleton (π_ 2 T t₀) := by
  obtain ⟨e⟩ := hT.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
  let r := finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T)
  have hpi : Subsingleton (HomotopyGroup (Fin 2) (Fin r → Circle) (e t₀)) :=
    (HomotopyGroup.piEquiv (N := Fin 2) (fun i ↦ e t₀ i)).subsingleton_congr.mpr inferInstance
  exact (HomotopyGroup.homeomorphEquiv (N := Fin 2) e.toHomeomorph t₀).subsingleton_congr.mpr hpi

private theorem subsingleton_secondHomotopyGroup_compact_aux {d : ℕ} {K : Type u}
    [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin d)) K]
    [Group K] [IsTopologicalGroup K] [LieGroup (𝓡 d) ∞ K] [T2Space K]
    [CompactSpace K] [ConnectedSpace K] :
    Subsingleton (π_ 2 K (1 : K)) := by
  obtain ⟨T, hT⟩ := TauCeti.Lie.exists_isMaximalTorus (I := 𝓡 d) (G := K)
  have : IsMulCommutative T := hT.isTorus.isMulCommutative
  have hcov := isCoveringMap_conjQuotMapReg (d := d) T hT
  refine ⟨fun a b ↦ ?_⟩
  suffices htriv : ∀ x : π_ 2 K (1 : K), x = ⟦GenLoop.const⟧ by rw [htriv a, htriv b]
  intro x
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨g, q, hg_smooth, hq_eq, hpq⟩ := exists_smooth_homotopic_genLoop (d := d) p
  obtain ⟨k, hk_reg⟩ := exists_leftMul_mem_regularGroupSet (d := d) T hT hg_smooth
  let h : C(Fin 2 → unitInterval, regularGroupSet (d := d) T) :=
    ⟨fun z ↦ ⟨k * g fun i ↦ (z i : ℝ), hk_reg _⟩,
      Continuous.subtype_mk
        (continuous_const.mul (g.continuous.comp (continuous_pi fun i ↦
          continuous_subtypeVal.comp (continuous_apply i)))) _⟩
  let z₀ : Fin 2 → unitInterval := fun _ ↦ 0
  have hz₀_bd : z₀ ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  have hh_z₀ : (h z₀ : K) = k := by
    change k * g (fun i ↦ (z₀ i : ℝ)) = k
    rw [← hq_eq z₀, GenLoop.boundary q z₀ hz₀_bd, mul_one]
  have hk_in : k ∈ regularGroupSet (d := d) T := by simpa [hh_z₀] using (h z₀).property
  obtain ⟨⟨u₀, t₀⟩, ⟨-, ht₀⟩, huv₀_val⟩ := id hk_in
  let v₀ : regularTorusSet (d := d) T := ⟨t₀, ht₀⟩
  have huv₀ : conjQuotMapReg (d := d) T (u₀, v₀) = ⟨k, hk_in⟩ := Subtype.ext huv₀_val
  let eI : (Fin 2 → unitInterval) ≃ₜ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
    { toFun := fun z ↦ ⟨fun i ↦ (z i : ℝ), fun i _ ↦ (z i).property⟩
      invFun := fun z i ↦ ⟨z.val i, z.property i trivial⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i)) _
      continuous_invFun := continuous_pi fun i ↦
        Continuous.subtype_mk ((continuous_apply i).comp continuous_subtypeVal) _ }
  have hconv : Convex ℝ (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) :=
    convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have : ContractibleSpace (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) :=
    hconv.contractibleSpace ⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩
  have : ContractibleSpace (Fin 2 → unitInterval) := eI.contractibleSpace
  have : LocallyPathConnectedSpace unitInterval :=
    Convex.locallyPathConnectedSpace ℝ (convex_Icc (0 : ℝ) 1)
  have : SimplyConnectedSpace (Fin 2 → unitInterval) := inferInstance
  have : LocallyPathConnectedSpace (Fin 2 → unitInterval) := inferInstance
  obtain ⟨lift, ⟨hlift_z₀, hlift_comp⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts h z₀ (u₀, v₀) (huv₀.trans (Subtype.ext hh_z₀.symm))
  let u : C(Fin 2 → unitInterval, K ⧸ T) := ContinuousMap.fst.comp lift
  let v : C(Fin 2 → unitInterval, T) :=
    ⟨fun z ↦ (lift z).2.val, continuous_subtypeVal.comp (continuous_snd.comp lift.continuous)⟩
  have hcomp_val : ∀ z : Fin 2 → unitInterval, conjQuotMap (K := K) T (u z, v z) = k * q z :=
    fun z ↦ by
      have h1 := congrArg Subtype.val (congrFun hlift_comp z)
      simpa [u, v, conjQuotMapReg, h, hq_eq z] using h1
  have hbd_const : ∀ z ∈ Cube.boundary (Fin 2), lift z = (u₀, v₀) := by
    have : DiscreteTopology (conjQuotMapReg (d := d) T ⁻¹' {⟨k, hk_in⟩}) :=
      (hcov ⟨k, hk_in⟩).discreteTopology_fiber
    let lift_bd : Cube.boundary (Fin 2) → (conjQuotMapReg (d := d) T ⁻¹' {⟨k, hk_in⟩}) :=
      fun z ↦ ⟨lift z.val, Subtype.ext (by
        change conjQuotMap (K := K) T (u z.val, v z.val) = k
        rw [hcomp_val z.val, GenLoop.boundary q z.val z.property, mul_one])⟩
    have : PreconnectedSpace (Cube.boundary (Fin 2)) :=
      isPreconnected_iff_preconnectedSpace.mp isConnected_cube_boundary_fin_two.isPreconnected
    have hlc : IsLocallyConstant lift_bd :=
      (IsLocallyConstant.iff_continuous lift_bd).mpr
        (Continuous.subtype_mk (lift.continuous.comp continuous_subtypeVal) _)
    intro z hz
    exact (congrArg Subtype.val
      (hlc.apply_eq_of_isPreconnected isPreconnected_univ
        (mem_univ (⟨z, hz⟩ : Cube.boundary (Fin 2))) (mem_univ ⟨z₀, hz₀_bd⟩))).trans hlift_z₀
  have hu_bd : ∀ z ∈ Cube.boundary (Fin 2), u z = u₀ := fun z hz ↦
    congrArg Prod.fst (hbd_const z hz)
  let vLoop : Ω^ (Fin 2) T v₀.val :=
    ⟨v, fun z hz ↦ by change (lift z).2.val = v₀.val; rw [hbd_const z hz]⟩
  have hT_sub : Subsingleton (π_ 2 T v₀.val) :=
    subsingleton_secondHomotopyGroup_of_torus (d := d) T hT.isTorus v₀.val
  obtain ⟨Hv⟩ := Quotient.exact (hT_sub.elim (⟦vLoop⟧ : π_ 2 T v₀.val) ⟦GenLoop.const⟧)
  have hT_path : PathConnectedSpace T := by
    obtain ⟨eT⟩ := hT.isTorus.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
    exact eT.symm.surjective.pathConnectedSpace eT.symm.continuous
  let α : Path v₀.val (1 : T) := PathConnectedSpace.somePath v₀.val 1
  have hΦ0 : conjQuotMap (K := K) T (u₀, v₀.val) = k := congrArg Subtype.val huv₀
  let q₁ : Ω^ (Fin 2) K (1 : K) :=
    ⟨⟨fun z ↦ k⁻¹ * conjQuotMap (K := K) T (u z, v₀.val),
        continuous_const.mul ((continuous_conjQuotMap (K := K) T).comp
          (u.continuous.prodMk continuous_const))⟩,
      fun z hz ↦ by
        change k⁻¹ * conjQuotMap (K := K) T (u z, v₀.val) = 1
        rw [hu_bd z hz, hΦ0, inv_mul_cancel]⟩
  have hq_q₁ : GenLoop.Homotopic q q₁ :=
    GenLoop.homotopic_of_continuousMap
      ⟨fun w : unitInterval × (Fin 2 → unitInterval) ↦ k⁻¹ * conjQuotMap (K := K) T (u w.2, Hv w),
        continuous_const.mul ((continuous_conjQuotMap (K := K) T).comp
          ((u.continuous.comp continuous_snd).prodMk Hv.continuous))⟩
      (fun z ↦ by
        change k⁻¹ * conjQuotMap (K := K) T (u z, Hv (0, z)) = q z
        rw [Hv.apply_zero]; change k⁻¹ * conjQuotMap (K := K) T (u z, v z) = q z
        rw [hcomp_val z, inv_mul_cancel_left])
      (fun z ↦ by
        change k⁻¹ * conjQuotMap (K := K) T (u z, Hv (1, z)) = _
        rw [Hv.apply_one]; rfl)
      (fun s z hz ↦ by
        change k⁻¹ * conjQuotMap (K := K) T (u z, Hv (s, z)) = 1
        rw [hu_bd z hz, (Hv.eq_fst s hz).trans (GenLoop.boundary vLoop z hz), hΦ0, inv_mul_cancel])
  have hq₁_const : GenLoop.Homotopic q₁ GenLoop.const :=
    GenLoop.homotopic_of_continuousMap
      ⟨fun w : unitInterval × (Fin 2 → unitInterval) ↦
          (conjQuotMap (K := K) T (u₀, α w.1))⁻¹ * conjQuotMap (K := K) T (u w.2, α w.1),
        (((continuous_conjQuotMap (K := K) T).comp
          (continuous_const.prodMk (α.continuous.comp continuous_fst))).inv).mul
          ((continuous_conjQuotMap (K := K) T).comp
            ((u.continuous.comp continuous_snd).prodMk (α.continuous.comp continuous_fst)))⟩
      (fun z ↦ by
        change (conjQuotMap (K := K) T (u₀, α 0))⁻¹ * conjQuotMap (K := K) T (u z, α 0) = _
        rw [α.source, hΦ0]; rfl)
      (fun z ↦ by
        have hΦ1 : ∀ w : K ⧸ T, conjQuotMap (K := K) T (w, (1 : T)) = 1 := fun w ↦ by
          obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective w; simp
        change (conjQuotMap (K := K) T (u₀, α 1))⁻¹ * conjQuotMap (K := K) T (u z, α 1) = 1
        rw [α.target, hΦ1 u₀, hΦ1 (u z), inv_one, mul_one])
      (fun s z hz ↦ by
        change (conjQuotMap (K := K) T (u₀, α s))⁻¹ * conjQuotMap (K := K) T (u z, α s) = 1
        rw [hu_bd z hz, inv_mul_cancel])
  exact Quotient.sound (hpq.trans (hq_q₁.trans hq₁_const))

/-! ### 5. Public theorems -/

/-- **É. Cartan's Vanishing Theorem for Compact Connected Lie Groups**
(É. Cartan 1936, *La topologie des espaces représentatifs des groupes de Lie*, Actualités Sci.
Ind. 358, Hermann, Paris; Bröcker–tom Dieck 1985, *Representations of Compact Lie Groups*,
GTM 98, Chapter V, §7): every compact connected Hausdorff finite-dimensional smooth real Lie
group `K` has trivial second homotopy group `π_ 2 K (1 : K)`. Proved unconditionally under
standard Lean axioms. -/
theorem subsingleton_secondHomotopyGroup_of_compactSpace (K : Type u) [Group K]
    [TopologicalSpace K]
    (hK : T2Space K ∧ ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) K),
      let _ := cs; LieGroup (𝓡 d) ∞ K)
    [CompactSpace K] [ConnectedSpace K] :
    Subsingleton (π_ 2 K (1 : K)) := by
  obtain ⟨hT2, d, cs, hLie⟩ := hK
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) K := cs; have _ : LieGroup (𝓡 d) ∞ K := hLie
  have _ : IsTopologicalGroup K :=
    { continuous_mul := (contMDiff_mul (𝓡 d) ∞).continuous
      continuous_inv := (contMDiff_inv (𝓡 d) ∞).continuous }
  exact subsingleton_secondHomotopyGroup_compact_aux (d := d) (K := K)

/-- **Unconditional Reduction of `π_ 2 G` to a Compact Factor of `G°`**: if `G` is a topological
group whose identity component `Subgroup.connectedComponentOfOne G` is homeomorphic to `K × ℝ^m`
for a compact connected finite-dimensional real Lie group `K`, then `π_ 2 G (1 : G)` is trivial.
Proved unconditionally under standard Lean axioms. -/
theorem subsingleton_secondHomotopyGroup_of_homeomorph_compact_prod_euclidean
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Type u) [Group K] [TopologicalSpace K]
    (hK : T2Space K ∧ ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) K),
      let _ := cs; LieGroup (𝓡 d) ∞ K)
    [CompactSpace K] [ConnectedSpace K] (m : ℕ)
    (e : K × EuclideanSpace ℝ (Fin m) ≃ₜ Subgroup.connectedComponentOfOne G) :
    Subsingleton (π_ 2 G (1 : G)) := by
  have _ : IsTopologicalGroup K := by
    obtain ⟨_, d, cs, hLie⟩ := hK
    let _ := cs; have _ : LieGroup (𝓡 d) ∞ K := hLie
    exact { continuous_mul := (contMDiff_mul (𝓡 d) ∞).continuous
            continuous_inv := (contMDiff_inv (𝓡 d) ∞).continuous }
  let p₀ := e.symm 1
  have : Subsingleton (π_ 2 K p₀.1) :=
    (HomotopyGroup.homeomorphEquivOfEq (N := Fin 2) (Homeomorph.mulLeft p₀.1)
      (by simp)).subsingleton_congr.mp (subsingleton_secondHomotopyGroup_of_compactSpace K hK)
  have : Subsingleton (π_ 2 (EuclideanSpace ℝ (Fin m)) p₀.2) :=
    HomotopyGroup.subsingleton_of_topologicalVectorSpace
  have hprod_sub : Subsingleton (π_ 2 (K × EuclideanSpace ℝ (Fin m)) p₀) :=
    (HomotopyGroup.prodEquiv (N := Fin 2) p₀.1 p₀.2).subsingleton_congr.mpr inferInstance
  have hG0_sub : Subsingleton (π_ 2 (Subgroup.connectedComponentOfOne G) 1) :=
    (HomotopyGroup.homeomorphEquivOfEq (N := Fin 2) e (e.apply_symm_apply 1)).subsingleton_congr.mp
      hprod_sub
  refine ⟨fun a b ↦ ?_⟩
  suffices htriv : ∀ x : π_ 2 G (1 : G), x = ⟦GenLoop.const⟧ by rw [htriv a, htriv b]
  rintro ⟨p⟩
  have hp_mem : ∀ z : Fin 2 → unitInterval, p z ∈ Subgroup.connectedComponentOfOne G := fun z ↦
    (isPreconnected_range p.val.continuous).subset_connectedComponent
      ⟨fun _ ↦ 0, GenLoop.boundary p (fun _ ↦ 0) ⟨0, Or.inl rfl⟩⟩ ⟨z, rfl⟩
  let p₀_loop : Ω^ (Fin 2) (Subgroup.connectedComponentOfOne G) 1 :=
    ⟨⟨fun z ↦ ⟨p z, hp_mem z⟩, p.val.continuous.subtype_mk hp_mem⟩,
      fun z hz ↦ Subtype.ext (GenLoop.boundary p z hz)⟩
  obtain ⟨H⟩ := Quotient.exact (hG0_sub.elim
    (⟦p₀_loop⟧ : π_ 2 (Subgroup.connectedComponentOfOne G) 1) ⟦GenLoop.const⟧)
  exact Quotient.sound (GenLoop.homotopic_of_continuousMap
    ⟨fun w ↦ (H w : G), continuous_subtypeVal.comp H.continuous⟩
    (fun z ↦ congrArg Subtype.val (H.apply_zero z))
    (fun z ↦ congrArg Subtype.val (H.apply_one z))
    (fun s z hz ↦ congrArg Subtype.val ((H.eq_fst s hz).trans (GenLoop.boundary p₀_loop z hz))))

end PaperLib.TopologicalGroup
