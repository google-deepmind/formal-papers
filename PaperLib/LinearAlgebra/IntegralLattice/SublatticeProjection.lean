/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PaperLib.LinearAlgebra.Submodule.Saturation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.OrzechProperty
import PaperLib.NumberTheory.GeometryOfNumbers.OrthogonalityDefect
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Primitive Short Vectors, Sublattice Covolume, and Orthogonal Lattice Projections

Coordinate-free Geometry of Numbers results for discrete `ℤ`-sublattices in finite-dimensional real
inner product spaces `E`, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ZLattice.sublatticeCovolume`: sublattice covolume of a discrete `ℤ`-submodule `Λ ≤ E`
  inside `Submodule.span ℝ (Λ : Set E)`.
* `PaperLib.ZLattice.orthProjSubmodule`: orthogonal projection of `Λ₀` onto `(span ℝ Λ₁)ᗮ`.

## Main results

* `PaperLib.ZLattice.det_gram_le_prod_norm_sq` and `PaperLib.ZLattice.det_gram_sumElim_eq_mul`:
  Hadamard's determinant inequality and orthogonal-block Gram determinant factorization.
* `PaperLib.ZLattice.exists_primitive_short_vector`: Minkowski's first theorem with primitive
  vector extraction in any finite-dimensional real inner product space `E`.
* `PaperLib.ZLattice.discreteTopology_orthProjSubmodule`, `finrank_orthProjSubmodule`,
  `sublatticeCovolume_orthProjSubmodule`, and `exists_orth_proj_lattice`: discreteness, rank,
  quotient covolume, and isometric Euclidean projection onto `(span ℝ Λ₁)ᗮ` modulo saturated `Λ₁`.
-/

public section

open BigOperators MeasureTheory Metric Set
open scoped Matrix

namespace PaperLib.ZLattice

open _root_.ZLattice

section GramFactorization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hadamard's inequality** for the Gram determinant of any finite family `v : ι → E` in a
real inner product space: `det(gram ℝ v) ≤ ∏ i, ‖v i‖ ^ 2`. -/
theorem det_gram_le_prod_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E) :
    (Matrix.gram ℝ v).det ≤ ∏ i : ι, ‖v i‖ ^ 2 := by
  let e := Fintype.equivFin ι
  have hreindex : Matrix.gram ℝ v = (Matrix.gram ℝ (v ∘ e.symm)).submatrix e e := by
    ext i j; simp [Matrix.gram_apply]
  rw [hreindex, Matrix.det_submatrix_equiv_self e,
    ← _root_.ZLattice.prod_gsoVec_norm_sq_eq_det_gram (v ∘ e.symm)]
  calc
    ∏ i : Fin (Fintype.card ι), ‖_root_.ZLattice.gsoVec (v ∘ e.symm) i‖ ^ 2
        ≤ ∏ i : Fin (Fintype.card ι), ‖v (e.symm i)‖ ^ 2 := by
          gcongr with i
          exact le_of_sq_le_sq
            (_root_.ZLattice.gsoVec_norm_sq_le_norm_sq (v ∘ e.symm) i) (norm_nonneg _)
    _ = ∏ i : ι, ‖v i‖ ^ 2 :=
          Fintype.prod_equiv e.symm _ (fun i ↦ ‖v i‖ ^ 2) (fun _ ↦ rfl)

private theorem det_gram_eq_det_toMatrix_sq {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ H) (u : ι → H) :
    (Matrix.gram ℝ u).det = (e.toBasis.toMatrix u).det ^ 2 := by
  have hgram : Matrix.gram ℝ u = (e.toBasis.toMatrix u)ᵀ * e.toBasis.toMatrix u := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    symm
    calc
      ∑ k : ι, inner ℝ (e k) (u i) * inner ℝ (e k) (u j)
          = ∑ k : ι, inner ℝ (u i) (e k) * inner ℝ (e k) (u j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [real_inner_comm]
      _ = inner ℝ (u i) (u j) := e.sum_inner_mul_inner (u i) (u j)
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, sq]

/-- **Orthogonal-block Gram determinant factorization** for a linearly independent split family
`Sum.elim v₁ v₂` in a finite-dimensional real inner product space: projecting `v₂` orthogonally onto
`(span ℝ (Set.range v₁))ᗮ` factors `det(gram ℝ (Sum.elim v₁ v₂))` as
`det(gram ℝ v₁) * det(gram ℝ (fun j ↦ v₂ j - W₁.starProjection (v₂ j)))`. -/
theorem det_gram_sumElim_eq_mul [FiniteDimensional ℝ E]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (v₁ : ι₁ → E) (v₂ : ι₂ → E) (hli : LinearIndependent ℝ (Sum.elim v₁ v₂)) :
    let W₁ := Submodule.span ℝ (Set.range v₁)
    (Matrix.gram ℝ (Sum.elim v₁ v₂)).det =
      (Matrix.gram ℝ v₁).det *
        (Matrix.gram ℝ (fun j ↦ v₂ j - W₁.starProjection (v₂ j))).det := by
  intro W₁
  let W := Submodule.span ℝ (Set.range (Sum.elim v₁ v₂))
  let W₂ : Submodule ℝ E := W ⊓ W₁ᗮ
  have hli1 : LinearIndependent ℝ v₁ := hli.comp Sum.inl Sum.inl_injective
  have hdim1 : Module.finrank ℝ W₁ = Fintype.card ι₁ := by rw [finrank_span_eq_card hli1]
  have hdimW : Module.finrank ℝ W = Fintype.card ι₁ + Fintype.card ι₂ := by
    rw [finrank_span_eq_card hli, Fintype.card_sum]
  have hW₁_le : W₁ ≤ W :=
    Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨Sum.inl i, rfl⟩)
  have hW_eq : W₁ ⊔ W₂ = W := by
    refine le_antisymm (sup_le hW₁_le inf_le_left) fun x hx ↦ ?_
    have hproj : W₁.starProjection x ∈ W₁ := Submodule.starProjection_apply_mem W₁ x
    have horth : x - W₁.starProjection x ∈ W₁ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hmemW : x - W₁.starProjection x ∈ W := W.sub_mem hx (hW₁_le hproj)
    have hsum : x = W₁.starProjection x + (x - W₁.starProjection x) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hproj ⟨hmemW, horth⟩
  have hdisj : Disjoint W₁ W₂ := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx1 hx2.2)
  have hdim2 : Module.finrank ℝ W₂ = Fintype.card ι₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hW_eq, hdisj.eq_bot, finrank_bot, add_zero, hdim1, hdimW] at h
    omega
  let e₁ : OrthonormalBasis ι₁ ℝ W₁ :=
    (stdOrthonormalBasis ℝ W₁).reindex (Fintype.equivOfCardEq (by simp [hdim1]))
  let e₂ : OrthonormalBasis ι₂ ℝ W₂ :=
    (stdOrthonormalBasis ℝ W₂).reindex (Fintype.equivOfCardEq (by simp [hdim2]))
  let emb1 : W₁ →ₗ[ℝ] W := Submodule.inclusion hW₁_le
  let emb2 : W₂ →ₗ[ℝ] W := Submodule.inclusion inf_le_left
  have hortho : Orthonormal ℝ (Sum.elim (fun i ↦ emb1 (e₁ i)) (fun j ↦ emb2 (e₂ j))) := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · change inner ℝ (e₁ i : E) (e₁ i' : E) = _
      simpa using (orthonormal_iff_ite.mp e₁.orthonormal) i i'
    · change inner ℝ (e₁ i : E) (e₂ j' : E) = _
      simp only [Sum.inl_ne_inr, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (e₁ i).property (e₂ j').property.2
    · change inner ℝ (e₂ j : E) (e₁ i' : E) = _
      simp only [Sum.inr_ne_inl, ↓reduceIte]
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (e₁ i').property (e₂ j).property.2
    · change inner ℝ (e₂ j : E) (e₂ j' : E) = _
      simpa using (orthonormal_iff_ite.mp e₂.orthonormal) j j'
  let e : OrthonormalBasis (ι₁ ⊕ ι₂) ℝ W :=
    OrthonormalBasis.mkOfOrthogonalEqBot hortho (by
      rw [Submodule.orthogonal_eq_bot_iff]
      refine le_antisymm le_top ?_
      rintro ⟨x, hx⟩ _
      rw [← hW_eq, Submodule.mem_sup] at hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hx
      have hy₁' : (⟨y₁, hW₁_le hy₁⟩ : W) ∈ Submodule.span ℝ (Set.range (Sum.elim
          (fun i ↦ emb1 (e₁ i)) (fun j ↦ emb2 (e₂ j)))) := by
        have hrepr := (e₁.toBasis.sum_repr ⟨y₁, hy₁⟩).symm
        have hmap := congrArg emb1 hrepr
        rw [map_sum] at hmap
        change emb1 ⟨y₁, hy₁⟩ ∈ _
        rw [hmap]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have hy₂' : (⟨y₂, hy₂.1⟩ : W) ∈ Submodule.span ℝ (Set.range (Sum.elim
          (fun i ↦ emb1 (e₁ i)) (fun j ↦ emb2 (e₂ j)))) := by
        have hrepr := (e₂.toBasis.sum_repr ⟨y₂, hy₂⟩).symm
        have hmap := congrArg emb2 hrepr
        rw [map_sum] at hmap
        change emb2 ⟨y₂, hy₂⟩ ∈ _
        rw [hmap]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      exact Submodule.add_mem _ hy₁' hy₂')
  let u : ι₁ ⊕ ι₂ → W := Sum.elim
    (fun i ↦ ⟨v₁ i, Submodule.subset_span ⟨Sum.inl i, rfl⟩⟩)
    (fun j ↦ ⟨v₂ j, Submodule.subset_span ⟨Sum.inr j, rfl⟩⟩)
  let u₁ : ι₁ → W₁ := fun i ↦ ⟨v₁ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let u₂ : ι₂ → W₂ := fun j ↦ ⟨v₂ j - W₁.starProjection (v₂ j),
    ⟨W.sub_mem (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      (hW₁_le (Submodule.starProjection_apply_mem W₁ (v₂ j))),
      Submodule.sub_starProjection_mem_orthogonal (v₂ j)⟩⟩
  have hgramW : Matrix.gram ℝ (Sum.elim v₁ v₂) = Matrix.gram ℝ u := by
    ext (i | j) (i' | j') <;> rfl
  have hgram1 : Matrix.gram ℝ v₁ = Matrix.gram ℝ u₁ := by ext i j; rfl
  have hgram2 : Matrix.gram ℝ (fun j ↦ v₂ j - W₁.starProjection (v₂ j)) = Matrix.gram ℝ u₂ := by
    ext i j; rfl
  rw [hgramW, hgram1, hgram2, det_gram_eq_det_toMatrix_sq e u, det_gram_eq_det_toMatrix_sq e₁ u₁,
    det_gram_eq_det_toMatrix_sq e₂ u₂]
  have hmat : e.toBasis.toMatrix u =
      Matrix.fromBlocks (e₁.toBasis.toMatrix u₁)
        (Matrix.of fun i j ↦ inner ℝ (e₁ i : E) (v₂ j)) 0 (e₂.toBasis.toMatrix u₂) := by
    ext (i | j) (i' | j')
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₁₁,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inl]
      rfl
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₁₂,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inl, Matrix.of_apply]
      rfl
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inr]
      change inner ℝ (e₂ j : E) (v₁ i') = 0
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self i') : v₁ i' ∈ W₁) (e₂ j).property.2
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₂₂,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inr]
      change inner ℝ (e₂ j : E) (v₂ j') =
        inner ℝ (e₂ j : E) (v₂ j' - W₁.starProjection (v₂ j'))
      rw [inner_sub_right]
      have h0 : inner ℝ (e₂ j : E) (W₁.starProjection (v₂ j') : E) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.starProjection_apply_mem W₁ _) (e₂ j).property.2
      rw [h0, sub_zero]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, mul_pow]

end GramFactorization

section PrimitiveShortVector

/-- **Minkowski's first theorem with primitive extraction**: in any finite-dimensional real inner
product space `E` with `0 < finrank ℝ E`, every full discrete `ℤ`-lattice `L` contains a primitive
nonzero vector `v ∈ L` with `‖v‖ ≤ √(finrank ℝ E) * covolume(L) ^ (1 / finrank ℝ E)`. -/
theorem exists_primitive_short_vector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hE : 0 < Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧
      (∀ x ∈ L, ∀ c : ℤ, c • x = v → IsUnit c) ∧
      ‖v‖ ≤ Real.sqrt (Module.finrank ℝ E : ℝ) *
        (_root_.ZLattice.covolume L volume) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  classical
  let d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := _root_.ZLattice.mapLinearIsometryEquiv e L
  obtain ⟨w', hw'_mem, hw'_ne, hw'_norm⟩ :=
    _root_.ZLattice.exists_nonzero_mem_norm_le_sqrt_mul_covolume L' hE
  rw [_root_.ZLattice.covolume_mapLinearIsometryEquiv] at hw'_norm
  let w : E := e.symm w'
  have hw_mem : w ∈ L := (_root_.ZLattice.mem_mapLinearIsometryEquiv e L).mp hw'_mem
  have hw_ne : w ≠ 0 := fun h0 ↦ hw'_ne (by simpa [w] using congrArg e h0)
  have hw_norm :
      ‖w‖ ≤ Real.sqrt (d : ℝ) * (_root_.ZLattice.covolume L volume) ^ (1 / (d : ℝ)) := by
    simpa [w] using hw'_norm
  let bL0 := Module.Free.chooseBasis ℤ L
  have hbL_card : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Fintype.card (Fin d) := by
    rw [← Module.finrank_eq_card_basis bL0, _root_.ZLattice.rank ℝ L, Fintype.card_fin]
  let bL : Module.Basis (Fin d) ℤ L := bL0.reindex (Fintype.equivOfCardEq hbL_card)
  let r : Fin d → ℤ := fun i ↦ bL.repr ⟨w, hw_mem⟩ i
  let g : ℕ := Finset.univ.gcd (fun i : Fin d ↦ (r i).natAbs)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := Nat.eq_zero_of_not_pos h0
    apply hw_ne
    have hall : ∀ i : Fin d, r i = 0 := fun i ↦ by
      have hdvd : g ∣ (r i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      rw [hg0, zero_dvd_iff] at hdvd
      exact Int.natAbs_eq_zero.mp hdvd
    have h0' : (⟨w, hw_mem⟩ : L) = 0 := by
      rw [← bL.sum_repr ⟨w, hw_mem⟩]
      exact Finset.sum_eq_zero fun i _ ↦ by change r i • bL i = 0; rw [hall i, zero_smul]
    exact congrArg Subtype.val h0'
  let vL : L := ∑ i : Fin d, (r i / (g : ℤ)) • bL i
  have hgv : (g : ℤ) • vL = ⟨w, hw_mem⟩ := by
    rw [Finset.smul_sum]
    conv_rhs => rw [← bL.sum_repr ⟨w, hw_mem⟩]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    exact Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  have hv_ne : (vL : E) ≠ 0 := fun h0 ↦ hw_ne (by
    have h1 : vL = 0 := Subtype.ext h0
    have h2 := congrArg Subtype.val hgv
    rw [h1, smul_zero] at h2
    exact h2.symm)
  have hv_prim : ∀ x ∈ L, ∀ c : ℤ, c • x = (vL : E) → IsUnit c := by
    intro x hx c hcx
    have hcx' : c • (⟨x, hx⟩ : L) = vL := Subtype.ext hcx
    have hrepr : ∀ i : Fin d, c * bL.repr ⟨x, hx⟩ i = r i / (g : ℤ) := fun i ↦ by
      have h1 := congrArg (fun z : L ↦ bL.repr z i) hcx'
      rw [map_zsmul, smul_apply, zsmul_eq_mul] at h1
      simpa [vL, Finsupp.single_apply] using h1
    have hc_dvd : c.natAbs * g ∣ g := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      have hdvd_g : (g : ℤ) ∣ r i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
      have heq : (c * (g : ℤ)) * bL.repr ⟨x, hx⟩ i = r i := by
        calc (c * (g : ℤ)) * bL.repr ⟨x, hx⟩ i
            = (g : ℤ) * (c * bL.repr ⟨x, hx⟩ i) := by ring
          _ = (g : ℤ) * (r i / (g : ℤ)) := by rw [hrepr i]
          _ = r i := Int.mul_ediv_cancel' hdvd_g
      have hnat : (c.natAbs * g) * (bL.repr ⟨x, hx⟩ i).natAbs = (r i).natAbs := by
        rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, ← Int.natAbs_mul, heq]
      exact ⟨(bL.repr ⟨x, hx⟩ i).natAbs, hnat.symm⟩
    have hc_nat : c.natAbs = 1 := by
      rcases hc_dvd with ⟨q, hq⟩
      have h1 : c.natAbs * q = 1 :=
        Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
      exact Nat.eq_one_of_mul_eq_one_right h1
    exact Int.isUnit_iff_natAbs_eq.mpr hc_nat
  have hv_norm :
      ‖(vL : E)‖ ≤ Real.sqrt (d : ℝ) * (_root_.ZLattice.covolume L volume) ^ (1 / (d : ℝ)) := by
    have hgw : (g : ℝ) * ‖(vL : E)‖ = ‖w‖ := by
      have hval : ((g : ℤ) • (vL : E)) = w := congrArg Subtype.val hgv
      rw [← hval, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg g)]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hv_le_w : ‖(vL : E)‖ ≤ ‖w‖ := by nlinarith [norm_nonneg (vL : E)]
    exact hv_le_w.trans hw_norm
  exact ⟨vL.val, vL.property, hv_ne, hv_prim, hv_norm⟩

end PrimitiveShortVector

section SublatticeCovolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Covolume of a discrete `ℤ`-submodule `Λ ≤ E` inside its real span
`Submodule.span ℝ (Λ : Set E)`, defined as the square root of the Gram determinant of a
`ℤ`-basis. -/
noncomputable def sublatticeCovolume (Λ : Submodule ℤ E) [DiscreteTopology Λ] : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun i ↦ (Module.Free.chooseBasis ℤ Λ i : E))).det

omit [FiniteDimensional ℝ E] in
private theorem discreteTopology_comap_span (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    DiscreteTopology (Λ.comap ((Submodule.span ℝ (Λ : Set E)).subtype.restrictScalars ℤ)) := by
  let f : (Λ.comap ((Submodule.span ℝ (Λ : Set E)).subtype.restrictScalars ℤ)) → Λ :=
    fun x ↦ ⟨x.val.val, x.property⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
  have hf_inj : Function.Injective f := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : Λ → E) hxy))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

omit [FiniteDimensional ℝ E] in
private theorem isZLattice_comap_span (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    let W := Submodule.span ℝ (Λ : Set E)
    have : DiscreteTopology (Λ.comap (W.subtype.restrictScalars ℤ)) :=
      discreteTopology_comap_span Λ
    IsZLattice ℝ (Λ.comap (W.subtype.restrictScalars ℤ)) := by
  intro W
  have : DiscreteTopology (Λ.comap (W.subtype.restrictScalars ℤ)) :=
    discreteTopology_comap_span Λ
  refine ⟨eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_⟩
  refine Submodule.span_induction
    (p := fun y (hy : y ∈ W) ↦ (⟨y, hy⟩ : W) ∈
      Submodule.span ℝ ((Λ.comap (W.subtype.restrictScalars ℤ) : Submodule ℤ W) : Set W))
    (fun y hy ↦ Submodule.subset_span hy)
    (Submodule.zero_mem _)
    (fun y₁ y₂ hy₁ hy₂ ih₁ ih₂ ↦ Submodule.add_mem _ ih₁ ih₂)
    (fun c y hy ih ↦ Submodule.smul_mem _ c ih) hx

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private def equivComapSub (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (hW : ∀ x ∈ Λ, x ∈ W) : Λ ≃ₗ[ℤ] Λ.comap (W.subtype.restrictScalars ℤ) :=
  { toFun := fun x ↦ ⟨⟨x.val, hW x.val x.property⟩, x.property⟩
    invFun := fun x ↦ ⟨x.val.val, x.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- The `ℤ`-rank of a discrete `ℤ`-submodule `Λ ≤ E` equals the `ℝ`-dimension of its real span. -/
theorem finrank_eq_finrank_span (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    Module.finrank ℤ Λ = Module.finrank ℝ (Submodule.span ℝ (Λ : Set E)) := by
  let W := Submodule.span ℝ (Λ : Set E)
  let Λ' : Submodule ℤ W := Λ.comap (W.subtype.restrictScalars ℤ)
  have : DiscreteTopology Λ' := discreteTopology_comap_span Λ
  have : IsZLattice ℝ Λ' := isZLattice_comap_span Λ
  let e : Λ ≃ₗ[ℤ] Λ' := equivComapSub Λ W fun _ hx ↦ Submodule.subset_span hx
  rw [e.finrank_eq, _root_.ZLattice.rank ℝ Λ']

/-- A `ℤ`-basis of a discrete submodule `Λ ≤ E` maps into an `ℝ`-linearly independent family
in `E` spanning `Submodule.span ℝ (Λ : Set E)`. -/
theorem linearIndependent_basis_coe (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ Λ) :
    LinearIndependent ℝ (fun i : ι ↦ (b i : E)) := by
  classical
  let _ := Fintype.ofFinite ι
  let W := Submodule.span ℝ (Λ : Set E)
  let Λ' : Submodule ℤ W := Λ.comap (W.subtype.restrictScalars ℤ)
  have : DiscreteTopology Λ' := discreteTopology_comap_span Λ
  have : IsZLattice ℝ Λ' := isZLattice_comap_span Λ
  let e : Λ ≃ₗ[ℤ] Λ' := equivComapSub Λ W fun _ hx ↦ Submodule.subset_span hx
  let b' : Module.Basis ι ℤ Λ' := b.map e
  have hR : LinearIndependent ℝ (fun i : ι ↦ ((b' i : W) : W)) := by
    have hfn : (fun i : ι ↦ ((b' i : W) : W)) = ⇑(b'.ofZLatticeBasis ℝ Λ') :=
      funext fun i ↦ (b'.ofZLatticeBasis_apply ℝ Λ' i).symm
    rw [hfn]
    exact (b'.ofZLatticeBasis ℝ Λ').linearIndependent
  exact LinearIndependent.map' hR W.subtype W.ker_subtype

private noncomputable def spanIso {Λ : Submodule ℤ E} [DiscreteTopology Λ] :
    Submodule.span ℝ (Λ : Set E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ)) :=
  ((stdOrthonormalBasis ℝ (Submodule.span ℝ (Λ : Set E))).reindex
    (finCongr (finrank_eq_finrank_span Λ).symm)).repr

/-- For any `ℤ`-basis `b` of a discrete submodule `Λ ≤ E`,
`sublatticeCovolume Λ ^ 2 = (Matrix.gram ℝ (fun i ↦ (b i : E))).det`. -/
theorem sublatticeCovolume_sq_eq_det_gram (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ Λ) :
    sublatticeCovolume Λ ^ 2 = (Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
  let W := Submodule.span ℝ (Λ : Set E)
  let Λ' : Submodule ℤ W := Λ.comap (W.subtype.restrictScalars ℤ)
  have : DiscreteTopology Λ' := discreteTopology_comap_span Λ
  have : IsZLattice ℝ Λ' := isZLattice_comap_span Λ
  let eW : Λ ≃ₗ[ℤ] Λ' := equivComapSub Λ W fun _ hx ↦ Submodule.subset_span hx
  let iso : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ)) := spanIso
  let mapW : Λ →ₗ[ℤ] W :=
    { toFun := fun x ↦ ⟨x.val, Submodule.subset_span x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let mapIso : Λ →ₗ[ℤ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ)) :=
    (iso.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp mapW
  have hmap_inj : Function.Injective mapIso := fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : W → E) (iso.injective hxy))
  let L_real : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ))) :=
    LinearMap.range mapIso
  let b0 := Module.Free.chooseBasis ℤ Λ
  let b0R : Module.Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℝ
      (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ))) :=
    ((b0.map eW).ofZLatticeBasis ℝ Λ').map iso.toLinearEquiv
  have hb0R_apply : ∀ i, b0R i = mapIso (b0 i) := fun i ↦ by
    simp [b0R, mapIso, mapW, eW, equivComapSub, Module.Basis.ofZLatticeBasis_apply]
  have hL_eq0 : L_real = Submodule.span ℤ (Set.range b0R) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [← b0.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_zsmul, ← hb0R_apply i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hz
      refine Submodule.span_induction
        (fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨b0 i, (hb0R_apply i).symm⟩) ⟨0, map_zero _⟩
        (fun _ _ _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩)
        (fun a _ _ ⟨x, hx⟩ ↦ ⟨a • x, by rw [map_zsmul, hx]⟩) hz
  have : DiscreteTopology L_real := hL_eq0 ▸ inferInstance
  have : IsZLattice ℝ L_real := ⟨by rw [hL_eq0]; exact ZSpan.span_top _⟩
  let eL : Λ ≃ₗ[ℤ] L_real := LinearEquiv.ofInjective mapIso hmap_inj
  have h0 : _root_.ZLattice.covolume L_real volume ^ 2 =
      (Matrix.gram ℝ (fun i ↦ (b0 i : E))).det := by
    rw [_root_.ZLattice.covolume_sq_eq_det_gram L_real (b0.map eL)]
    congr 1; ext i j
    change inner ℝ (iso ⟨(b0 i : E), _⟩) (iso ⟨(b0 j : E), _⟩) = inner ℝ (b0 i : E) (b0 j : E)
    exact iso.inner_map_map _ _
  have hb : _root_.ZLattice.covolume L_real volume ^ 2 =
      (Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
    rw [_root_.ZLattice.covolume_sq_eq_det_gram L_real (b.map eL)]
    congr 1; ext i j
    change inner ℝ (iso ⟨(b i : E), _⟩) (iso ⟨(b j : E), _⟩) = inner ℝ (b i : E) (b j : E)
    exact iso.inner_map_map _ _
  have hdet0 : 0 ≤ (Matrix.gram ℝ (fun i ↦ (b0 i : E))).det := by
    rw [← h0]; exact sq_nonneg _
  rw [sublatticeCovolume, Real.sq_sqrt hdet0, ← h0, hb]

/-- Every discrete `ℤ`-submodule `Λ ≤ E` has strictly positive `sublatticeCovolume Λ`. -/
theorem sublatticeCovolume_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    0 < sublatticeCovolume Λ := by
  let b := Module.Free.chooseBasis ℤ Λ
  have hli : LinearIndependent ℝ (fun i ↦ (b i : E)) := linearIndependent_basis_coe Λ b
  have hne : (Matrix.gram ℝ (fun i ↦ (b i : E))).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  have hsq : sublatticeCovolume Λ ^ 2 = (Matrix.gram ℝ (fun i ↦ (b i : E))).det :=
    sublatticeCovolume_sq_eq_det_gram Λ b
  have hpos : 0 < (Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
    rw [← hsq] at hne ⊢
    exact lt_of_le_of_ne (sq_nonneg _) hne.symm
  exact Real.sqrt_pos.mpr hpos

/-- The zero sublattice `⊥` has `sublatticeCovolume ⊥ = 1`. -/
@[simp]
theorem sublatticeCovolume_bot :
    sublatticeCovolume (⊥ : Submodule ℤ E) = 1 := by
  let b : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℤ E) := Module.Basis.empty _
  have hsq : sublatticeCovolume (⊥ : Submodule ℤ E) ^ 2 = 1 := by
    rw [sublatticeCovolume_sq_eq_det_gram (⊥ : Submodule ℤ E) b]
    simp
  nlinarith [sublatticeCovolume_pos (⊥ : Submodule ℤ E)]

/-- When `Λ` is a full discrete `ℤ`-lattice in `E`, `sublatticeCovolume Λ` coincides with
`ZLattice.covolume Λ volume`. -/
theorem sublatticeCovolume_eq_covolume [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    sublatticeCovolume Λ = _root_.ZLattice.covolume Λ volume := by
  let b0 := Module.Free.chooseBasis ℤ Λ
  have hb_card : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) =
      Fintype.card (Fin (Module.finrank ℝ E)) := by
    rw [← Module.finrank_eq_card_basis b0, _root_.ZLattice.rank ℝ Λ, Fintype.card_fin]
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ :=
    b0.reindex (Fintype.equivOfCardEq hb_card)
  have hsq : sublatticeCovolume Λ ^ 2 = _root_.ZLattice.covolume Λ volume ^ 2 := by
    rw [sublatticeCovolume_sq_eq_det_gram Λ b, _root_.ZLattice.covolume_sq_eq_det_gram Λ b]
  nlinarith [sublatticeCovolume_pos Λ, _root_.ZLattice.covolume_pos Λ volume]

/-- If `Λ₁ ≤ Λ₂` have the same `ℤ`-rank inside `E`, then
`sublatticeCovolume Λ₁ = [Λ₂ : Λ₁] * sublatticeCovolume Λ₂`. -/
theorem sublatticeCovolume_eq_relIndex_mul {Λ₁ Λ₂ : Submodule ℤ E}
    [DiscreteTopology Λ₁] [DiscreteTopology Λ₂]
    (hle : Λ₁ ≤ Λ₂) (hrk : Module.finrank ℤ Λ₁ = Module.finrank ℤ Λ₂) :
    sublatticeCovolume Λ₁ = (Λ₁.toAddSubgroup.relIndex Λ₂.toAddSubgroup : ℝ) *
      sublatticeCovolume Λ₂ := by
  let W := Submodule.span ℝ (Λ₂ : Set E)
  have hspan : Submodule.span ℝ (Λ₁ : Set E) = W := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hle) ?_
    rw [← finrank_eq_finrank_span Λ₁, ← finrank_eq_finrank_span Λ₂, hrk]
  let Λ₂' : Submodule ℤ W := Λ₂.comap (W.subtype.restrictScalars ℤ)
  let Λ₁' : Submodule ℤ W := Λ₁.comap (W.subtype.restrictScalars ℤ)
  have hle' : Λ₁' ≤ Λ₂' := fun _ hx ↦ hle hx
  have : DiscreteTopology Λ₂' := discreteTopology_comap_span Λ₂
  have : IsZLattice ℝ Λ₂' := isZLattice_comap_span Λ₂
  have : DiscreteTopology Λ₁' :=
    DiscreteTopology.of_continuous_injective
      (continuous_inclusion hle') (Set.inclusion_injective hle')
  have : IsZLattice ℝ Λ₁' := by
    refine ⟨eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_⟩
    rw [← hspan] at hx
    refine Submodule.span_induction
      (p := fun y (hy : y ∈ Submodule.span ℝ (Λ₁ : Set E)) ↦
        (⟨y, hspan ▸ hy⟩ : W) ∈ Submodule.span ℝ ((Λ₁' : Submodule ℤ W) : Set W))
      (fun y hy ↦ Submodule.subset_span hy)
      (Submodule.zero_mem _)
      (fun y₁ y₂ hy₁ hy₂ ih₁ ih₂ ↦ Submodule.add_mem _ ih₁ ih₂)
      (fun c y hy ih ↦ Submodule.smul_mem _ c ih) hx
  let iso : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂)) := spanIso
  let mapW : Λ₂ →ₗ[ℤ] W :=
    { toFun := fun x ↦ ⟨x.val, Submodule.subset_span x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let mapIso : Λ₂ →ₗ[ℤ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂)) :=
    (iso.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp mapW
  have hmap_inj : Function.Injective mapIso := fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : W → E) (iso.injective hxy))
  let mapIso1 : Λ₁ →ₗ[ℤ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂)) :=
    mapIso.comp (Submodule.inclusion hle)
  have hmap1_inj : Function.Injective mapIso1 :=
    hmap_inj.comp (Submodule.inclusion_injective hle)
  let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂))) := LinearMap.range mapIso
  let L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂))) := LinearMap.range mapIso1
  let eW2 : Λ₂ ≃ₗ[ℤ] Λ₂' := equivComapSub Λ₂ W fun _ hx ↦ Submodule.subset_span hx
  let eW1 : Λ₁ ≃ₗ[ℤ] Λ₁' := equivComapSub Λ₁ W fun _ hx ↦ Submodule.subset_span (hle hx)
  let b₂ := Module.Free.chooseBasis ℤ Λ₂
  let b₁ := Module.Free.chooseBasis ℤ Λ₁
  let b₂R : Module.Basis (Module.Free.ChooseBasisIndex ℤ Λ₂) ℝ
      (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂))) :=
    ((b₂.map eW2).ofZLatticeBasis ℝ Λ₂').map iso.toLinearEquiv
  let b₁R : Module.Basis (Module.Free.ChooseBasisIndex ℤ Λ₁) ℝ
      (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂))) :=
    ((b₁.map eW1).ofZLatticeBasis ℝ Λ₁').map iso.toLinearEquiv
  have hb₂R : ∀ i, b₂R i = mapIso (b₂ i) := fun i ↦ by
    simp [b₂R, mapIso, mapW, eW2, equivComapSub, Module.Basis.ofZLatticeBasis_apply]
  have hb₁R : ∀ i, b₁R i = mapIso1 (b₁ i) := fun i ↦ by
    simp [b₁R, mapIso1, mapIso, mapW, eW1, equivComapSub, Module.Basis.ofZLatticeBasis_apply]
  have hspan2 : L₂ = Submodule.span ℤ (Set.range b₂R) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [← b₂.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_zsmul, ← hb₂R i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hz
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨b₂ i, (hb₂R i).symm⟩) ⟨0, map_zero _⟩
        (fun _ _ _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩)
        (fun a _ _ ⟨x, hx⟩ ↦ ⟨a • x, by rw [map_zsmul, hx]⟩) hz
  have hspan1 : L₁ = Submodule.span ℤ (Set.range b₁R) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [← b₁.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_zsmul, ← hb₁R i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hz
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨b₁ i, (hb₁R i).symm⟩) ⟨0, map_zero _⟩
        (fun _ _ _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩)
        (fun a _ _ ⟨x, hx⟩ ↦ ⟨a • x, by rw [map_zsmul, hx]⟩) hz
  have : DiscreteTopology L₂ := hspan2 ▸ inferInstance
  have : IsZLattice ℝ L₂ := ⟨by rw [hspan2]; exact ZSpan.span_top _⟩
  have : DiscreteTopology L₁ := hspan1 ▸ inferInstance
  have : IsZLattice ℝ L₁ := ⟨by rw [hspan1]; exact ZSpan.span_top _⟩
  have hL : L₁ ≤ L₂ := by
    rintro z ⟨x, rfl⟩
    exact ⟨⟨x.val, hle x.property⟩, rfl⟩
  have hdiv := _root_.ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ hL
  let e2 : Λ₂ ≃ₗ[ℤ] L₂ := LinearEquiv.ofInjective mapIso hmap_inj
  let e1 : Λ₁ ≃ₗ[ℤ] L₁ := LinearEquiv.ofInjective mapIso1 hmap1_inj
  have hcov2 : _root_.ZLattice.covolume L₂ volume = sublatticeCovolume Λ₂ := by
    have hsq : _root_.ZLattice.covolume L₂ volume ^ 2 = sublatticeCovolume Λ₂ ^ 2 := by
      rw [_root_.ZLattice.covolume_sq_eq_det_gram L₂ (b₂.map e2),
        sublatticeCovolume_sq_eq_det_gram Λ₂ b₂]
      congr 1; ext i j
      change inner ℝ (iso ⟨(b₂ i : E), _⟩) (iso ⟨(b₂ j : E), _⟩) = inner ℝ (b₂ i : E) (b₂ j : E)
      exact iso.inner_map_map _ _
    nlinarith [_root_.ZLattice.covolume_pos L₂ volume, sublatticeCovolume_pos Λ₂]
  have hcov1 : _root_.ZLattice.covolume L₁ volume = sublatticeCovolume Λ₁ := by
    have hsq : _root_.ZLattice.covolume L₁ volume ^ 2 = sublatticeCovolume Λ₁ ^ 2 := by
      rw [_root_.ZLattice.covolume_sq_eq_det_gram L₁ (b₁.map e1),
        sublatticeCovolume_sq_eq_det_gram Λ₁ b₁]
      congr 1; ext i j
      change inner ℝ (iso ⟨(b₁ i : E), _⟩) (iso ⟨(b₁ j : E), _⟩) = inner ℝ (b₁ i : E) (b₁ j : E)
      exact iso.inner_map_map _ _
    nlinarith [_root_.ZLattice.covolume_pos L₁ volume, sublatticeCovolume_pos Λ₁]
  have hidx : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup =
      Λ₁.toAddSubgroup.relIndex Λ₂.toAddSubgroup := by
    let φ : Λ₂.toAddSubgroup ≃+ L₂.toAddSubgroup := e2.toAddEquiv
    have hcomap : L₁.toAddSubgroup.addSubgroupOf L₂.toAddSubgroup =
        (Λ₁.toAddSubgroup.addSubgroupOf Λ₂.toAddSubgroup).map φ.toAddMonoidHom := by
      ext y
      simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map,
        AddEquiv.coe_toAddMonoidHom]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨⟨x.val, hle x.property⟩, x.property, Subtype.ext hx⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x.val, hx⟩, rfl⟩
    rw [AddSubgroup.relIndex, AddSubgroup.relIndex, hcomap, AddSubgroup.index_map_of_bijective
      φ.bijective]
  rw [hcov1, hcov2, hidx] at hdiv
  exact (div_eq_iff (sublatticeCovolume_pos Λ₂).ne').mp hdiv

/-- A saturated sublattice `Λ₁ ≤ Λ₂` of the same `ℤ`-rank inside a discrete `ℤ`-submodule `Λ₂`
equals `Λ₂`. -/
theorem eq_of_le_of_finrank_eq_of_isSaturated {Λ₁ Λ₂ : Submodule ℤ E}
    [DiscreteTopology Λ₂] (hle : Λ₁ ≤ Λ₂)
    (hrk : Module.finrank ℤ Λ₁ = Module.finrank ℤ Λ₂)
    (hsat : (Λ₁.comap Λ₂.subtype).IsSaturated) : Λ₁ = Λ₂ := by
  have : DiscreteTopology Λ₁ :=
    DiscreteTopology.of_continuous_injective
      (continuous_inclusion hle) (Set.inclusion_injective hle)
  let Λ₁' := Λ₁.comap Λ₂.subtype
  have htf : Module.IsTorsionFree ℤ (Λ₂ ⧸ Λ₁') :=
    (Submodule.isSaturated_iff_isTorsionFree_quotient).mp hsat
  have : Module.Free ℤ (Λ₂ ⧸ Λ₁') := Module.free_of_finite_type_torsion_free'
  have hadd := Submodule.finrank_quotient_add_finrank Λ₁'
  have hΛ₁'_rk : Module.finrank ℤ Λ₁' = Module.finrank ℤ Λ₁ := by
    let e : Λ₁' ≃ₗ[ℤ] Λ₁ :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hle x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  have hq0 : Module.finrank ℤ (Λ₂ ⧸ Λ₁') = 0 := by omega
  have hsub : Subsingleton (Λ₂ ⧸ Λ₁') := Module.finrank_zero_iff.mp hq0
  refine le_antisymm hle fun x hx ↦ ?_
  have hq : Submodule.Quotient.mk (p := Λ₁') ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero Λ₁').mp hq

end SublatticeCovolume

section OrthProjLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma linearIndependent_real_of_discrete {Λ₀ : Submodule ℤ E} [DiscreteTopology Λ₀]
    {ι : Type*} [Finite ι] (f : ι → Λ₀) (hf : LinearIndependent ℤ f) :
    LinearIndependent ℝ (fun i : ι ↦ (f i : E)) := by
  let N : Submodule ℤ E := Submodule.span ℤ (Set.range fun i ↦ (f i : E))
  have hN_le : N ≤ Λ₀ := Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (f i).property
  have : DiscreteTopology N :=
    DiscreteTopology.of_continuous_injective
      (continuous_inclusion hN_le) (Set.inclusion_injective hN_le)
  have hf' : LinearIndependent ℤ
      (fun i : ι ↦ (⟨(f i : E), Submodule.subset_span ⟨i, rfl⟩⟩ : N)) :=
    LinearIndependent.of_comp (Submodule.inclusion hN_le) hf
  have hf_sp : ⊤ ≤ Submodule.span ℤ
      (Set.range fun i : ι ↦ (⟨(f i : E), Submodule.subset_span ⟨i, rfl⟩⟩ : N)) := by
    intro ⟨y, hy⟩ _
    refine Submodule.span_induction
      (p := fun z (hz : z ∈ N) ↦
        (⟨z, hz⟩ : N) ∈ Submodule.span ℤ
          (Set.range fun i : ι ↦ (⟨(f i : E), Submodule.subset_span ⟨i, rfl⟩⟩ : N)))
      (fun z ⟨i, hi⟩ ↦ Submodule.subset_span ⟨i, Subtype.ext hi⟩)
      (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ Submodule.smul_mem _ c h1) hy
  have hcoe : (fun i : ι ↦ ((Module.Basis.mk hf' hf_sp i : N) : E)) = fun i ↦ (f i : E) :=
    funext fun i ↦ congrArg Subtype.val (congrFun (Module.Basis.coe_mk hf' hf_sp) i)
  exact hcoe ▸ linearIndependent_basis_coe N (Module.Basis.mk hf' hf_sp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma isTorsionFree_quot_of_sat {Λ₁ Λ₀ : Submodule ℤ E}
    (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated) :
    Module.IsTorsionFree ℤ (Λ₀ ⧸ Λ₁.comap Λ₀.subtype) :=
  (Submodule.isSaturated_iff_isTorsionFree_quotient).mp hsat

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma sub_mem_of_mkQ_eq {Λ₁ Λ₀ : Submodule ℤ E}
    {Λ₁' : Submodule ℤ Λ₀} (hΛ : Λ₁' = Λ₁.comap Λ₀.subtype)
    {x y : Λ₀} (h : Submodule.mkQ Λ₁' y = Submodule.mkQ Λ₁' x) :
    (x - y).val ∈ Λ₁ := by
  subst hΛ
  change x - y ∈ Λ₁.comap Λ₀.subtype
  rw [← Submodule.Quotient.mk_eq_zero]
  change Submodule.mkQ (Λ₁.comap Λ₀.subtype) (x - y) = 0
  rw [map_sub, h, sub_self]

private theorem finrank_quot_of_sat {Λ₁ Λ₀ : Submodule ℤ E} [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated) :
    let Λ₁' : Submodule ℤ Λ₀ := Λ₁.comap Λ₀.subtype
    Module.finrank ℤ Λ₁ + Module.finrank ℤ (Λ₀ ⧸ Λ₁') = Module.finrank ℤ Λ₀ := by
  intro Λ₁'
  have htf : Module.IsTorsionFree ℤ (Λ₀ ⧸ Λ₁') := isTorsionFree_quot_of_sat hsat
  have : Module.Free ℤ (Λ₀ ⧸ Λ₁') := Module.free_of_finite_type_torsion_free'
  have hadd := Submodule.finrank_quotient_add_finrank Λ₁'
  have hΛ₁'_rk : Module.finrank ℤ Λ₁' = Module.finrank ℤ Λ₁ := by
    let e : Λ₁' ≃ₗ[ℤ] Λ₁ :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hle x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  omega

/-- Orthogonal projection of a `ℤ`-submodule `Λ₀ ≤ E` onto `(Submodule.span ℝ (Λ₁ : Set E))ᗮ`. -/
noncomputable def orthProjSubmodule (Λ₁ Λ₀ : Submodule ℤ E) : Submodule ℤ E :=
  let W₁ := Submodule.span ℝ (Λ₁ : Set E)
  let _ : W₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W₁
  Λ₀.map ((W₁ᗮ).starProjection.toLinearMap.restrictScalars ℤ)

/-- Membership in `orthProjSubmodule Λ₁ Λ₀` via orthogonal projection residuals. -/
theorem mem_orthProjSubmodule_iff {Λ₁ Λ₀ : Submodule ℤ E} {y : E} :
    y ∈ orthProjSubmodule Λ₁ Λ₀ ↔
      ∃ x ∈ Λ₀, x - (Submodule.span ℝ (Λ₁ : Set E)).starProjection x = y := by
  let W₁ := Submodule.span ℝ (Λ₁ : Set E)
  let _ : W₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W₁
  simp only [orthProjSubmodule, Submodule.mem_map, LinearMap.coe_restrictScalars,
    ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal,
    sub_apply, ContinuousLinearMap.id_apply]

/-- Orthogonal projection of a discrete `ℤ`-lattice `Λ₀` modulo a saturated sublattice
`Λ₁ ≤ Λ₀` onto `(Submodule.span ℝ (Λ₁ : Set E))ᗮ` produces an `ℝ`-linearly independent quotient
lift whose image generates `orthProjSubmodule Λ₁ Λ₀` and factors the covolume. -/
private theorem exists_orth_proj_basis_data {Λ₁ Λ₀ : Submodule ℤ E}
    [DiscreteTopology Λ₁] [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    let W₁ := Submodule.span ℝ (Λ₁ : Set E)
    ∃ (b₂ : Fin r' → Λ₀),
      LinearIndependent ℝ (fun j : Fin r' ↦ (b₂ j : E) - W₁.starProjection (b₂ j : E)) ∧
      orthProjSubmodule Λ₁ Λ₀ =
        Submodule.span ℤ (Set.range fun j : Fin r' ↦
          (b₂ j : E) - W₁.starProjection (b₂ j : E)) ∧
      (∀ x : Λ₀, (x : E) - W₁.starProjection (x : E) = 0 ↔ (x : E) ∈ Λ₁) ∧
      (Matrix.gram ℝ (fun j : Fin r' ↦
        (b₂ j : E) - W₁.starProjection (b₂ j : E))).det *
        sublatticeCovolume Λ₁ ^ 2 = sublatticeCovolume Λ₀ ^ 2 := by
  classical
  intro r' W₁
  let _ : W₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W₁
  let Λ₁' : Submodule ℤ Λ₀ := Λ₁.comap Λ₀.subtype
  have htf : Module.IsTorsionFree ℤ (Λ₀ ⧸ Λ₁') := isTorsionFree_quot_of_sat hsat
  have : Module.Free ℤ (Λ₀ ⧸ Λ₁') := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ (Λ₀ ⧸ Λ₁')
  have hbQ_card :
      Fintype.card (Module.Free.ChooseBasisIndex ℤ (Λ₀ ⧸ Λ₁')) = Fintype.card (Fin r') := by
    have h1 := Module.finrank_eq_card_basis bQ
    have h2 : Module.finrank ℤ Λ₁ + Module.finrank ℤ (Λ₀ ⧸ Λ₁') = Module.finrank ℤ Λ₀ :=
      finrank_quot_of_sat hle hsat
    rw [Fintype.card_fin]
    omega
  let eqvQ : Fin r' ≃ Module.Free.ChooseBasisIndex ℤ (Λ₀ ⧸ Λ₁') :=
    (Fintype.equivOfCardEq hbQ_card).symm
  choose b₂ hb₂ using fun j ↦ Submodule.Quotient.mk_surjective Λ₁' (bQ (eqvQ j))
  let b₁ := Module.Free.chooseBasis ℤ Λ₁
  let f₀ : Module.Free.ChooseBasisIndex ℤ Λ₁ ⊕ Fin r' → Λ₀ :=
    Sum.elim (fun i ↦ ⟨(b₁ i).val, hle (b₁ i).property⟩) b₂
  have hf₀_li : LinearIndependent ℤ f₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hQ : ∑ j : Fin r', c (Sum.inr j) • bQ (eqvQ j) = 0 := by
      have h0 := congrArg (Submodule.mkQ Λ₁') hc
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h0
      simp only [f₀, Sum.elim_inl, Sum.elim_inr] at h0
      have h1 : ∑ i, Submodule.mkQ Λ₁' (c (Sum.inl i) • ⟨(b₁ i).val, hle (b₁ i).property⟩) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hz : Submodule.mkQ Λ₁' ⟨(b₁ i).val, hle (b₁ i).property⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero Λ₁').mpr (b₁ i).property
          rw [map_zsmul, hz, smul_zero]
      rw [h1, zero_add] at h0
      convert h0 using 2 with j
      rw [map_zsmul, Submodule.mkQ_apply, hb₂ j]
    have hc2 : ∀ j : Fin r', c (Sum.inr j) = 0 := by
      have hli := bQ.linearIndependent.comp eqvQ eqvQ.injective
      exact Fintype.linearIndependent_iff.mp hli _ hQ
    rw [Fintype.sum_sum_type] at hc
    simp only [f₀, Sum.elim_inl, Sum.elim_inr] at hc
    have h2 : ∑ j : Fin r', c (Sum.inr j) • b₂ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hc2 j, zero_smul]
    rw [h2, add_zero] at hc
    have h1 : ∑ i, c (Sum.inl i) • b₁ i = 0 := by
      apply Subtype.ext
      have h := congrArg (Subtype.val : Λ₀ → E) hc
      simp only [Submodule.coe_sum, SetLike.val_smul] at h ⊢
      exact h
    have hc1 : ∀ i, c (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp b₁.linearIndependent _ h1
    intro s
    cases s with
    | inl i => exact hc1 i
    | inr j => exact hc2 j
  have hf₀_span : Submodule.span ℤ (Set.range f₀) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let y : Λ₀ := ∑ j : Fin r', bQ.repr (Submodule.mkQ Λ₁' x) (eqvQ j) • b₂ j
    have hy_mem : y ∈ Submodule.span ℤ (Set.range f₀) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    have hdiff : (x - y).val ∈ Λ₁ := sub_mem_of_mkQ_eq rfl (by
      dsimp only [y]
      rw [map_sum]
      have hterm : ∀ j, Submodule.mkQ Λ₁' (bQ.repr (Submodule.mkQ Λ₁' x) (eqvQ j) • b₂ j) =
          bQ.repr (Submodule.mkQ Λ₁' x) (eqvQ j) • bQ (eqvQ j) := fun j ↦ by
        rw [map_zsmul]
        change _ • Submodule.Quotient.mk (b₂ j) = _
        rw [hb₂ j]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      rw [Fintype.sum_equiv eqvQ _ (fun k ↦ bQ.repr (Submodule.mkQ Λ₁' x) k • bQ k) (fun _ ↦ rfl)]
      exact bQ.sum_repr _)
    have hdiff_mem : x - y ∈ Submodule.span ℤ (Set.range f₀) := by
      have hEq : x - y = ∑ i, b₁.repr ⟨(x - y).val, hdiff⟩ i • f₀ (Sum.inl i) := by
        apply Subtype.ext
        have hsr := congrArg (Subtype.val : Λ₁ → E) (b₁.sum_repr ⟨(x - y).val, hdiff⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul] at hsr ⊢
        exact hsr.symm
      rw [hEq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    simpa using Submodule.add_mem _ hdiff_mem hy_mem
  let b₀ : Module.Basis (Module.Free.ChooseBasisIndex ℤ Λ₁ ⊕ Fin r') ℤ Λ₀ :=
    Module.Basis.mk hf₀_li (le_of_eq hf₀_span.symm)
  have hker : ∀ x : Λ₀, (x : E) - W₁.starProjection (x : E) = 0 ↔ (x : E) ∈ Λ₁ := by
    intro x
    constructor
    · intro h0
      have hmemW₁ : (x : E) ∈ W₁ := by
        have heq : (x : E) = W₁.starProjection (x : E) := sub_eq_zero.mp h0
        rw [heq]; exact Submodule.starProjection_apply_mem W₁ _
      by_contra hxnot
      have hli_ext : LinearIndependent ℤ
          (Sum.elim (fun i ↦ (⟨(b₁ i : E), hle (b₁ i).property⟩ : Λ₀)) (fun _ : Fin 1 ↦ x)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hc
        simp only [Sum.elim_inl, Sum.elim_inr] at hc
        have hmx : c (Sum.inr 0) • (x : E) ∈ Λ₁ := by
          have hval := congrArg (Subtype.val : Λ₀ → E) hc
          simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul,
            ZeroMemClass.coe_zero] at hval
          have heq : c (Sum.inr 0) • (x : E) = -∑ i, c (Sum.inl i) • (b₁ i : E) :=
            eq_neg_of_add_eq_zero_right hval
          rw [heq]
          exact Λ₁.neg_mem (Λ₁.sum_mem fun i _ ↦ Λ₁.smul_mem _ (b₁ i).property)
        have hsat_x : ∀ m : ℤ, m ≠ 0 → m • (x : E) ∈ Λ₁ → (x : E) ∈ Λ₁ := by
          intro m hm hmx'
          exact ((Submodule.isSaturated_iff_forall_ne_zero).mp hsat) hm
            (show m • x ∈ Λ₁.comap Λ₀.subtype from hmx')
        have hc_inr : c (Sum.inr 0) = 0 := by
          by_contra hne
          exact hxnot (hsat_x _ hne hmx)
        rw [hc_inr, zero_smul, add_zero] at hc
        have hc_inl : ∀ i, c (Sum.inl i) = 0 := by
          have h1 : ∑ i, c (Sum.inl i) • b₁ i = 0 := by
            apply Subtype.ext
            simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
              congrArg (Subtype.val : Λ₀ → E) hc
          exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ h1
        intro s
        cases s with
        | inl i => exact hc_inl i
        | inr j => fin_cases j; exact hc_inr
      have hli_real := linearIndependent_real_of_discrete _ hli_ext
      have hW₁_eq : W₁ = Submodule.span ℝ (Set.range fun i ↦ (b₁ i : E)) := by
        refine le_antisymm (Submodule.span_le.mpr fun y hy ↦ ?_)
            (Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ (b₁ i).property))
        have hy' : (⟨y, hy⟩ : Λ₁) = ∑ i, b₁.repr ⟨y, hy⟩ i • b₁ i :=
          (b₁.sum_repr ⟨y, hy⟩).symm
        have hy_val : y = ∑ i, (b₁.repr ⟨y, hy⟩ i : ℝ) • (b₁ i : E) := by
          have h := congrArg (Subtype.val : Λ₁ → E) hy'
          simpa only [Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] using h
        rw [hy_val]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hW₁_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hmemW₁
      rcases hmemW₁ with ⟨g, hg⟩
      have hzero : ∑ s, (Sum.elim (fun i ↦ g i) (fun _ : Fin 1 ↦ (-1 : ℝ))) s •
          ((Sum.elim (fun i ↦ (⟨(b₁ i : E), hle (b₁ i).property⟩ : Λ₀))
              (fun _ : Fin 1 ↦ x) s : Λ₀) :
            E) = 0 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_one]
        simp only [Sum.elim_inl, Sum.elim_inr, neg_one_smul]
        have hg' : ∑ i, g i • (b₁ i : E) = (x : E) := by simpa [Finsupp.sum_fintype] using hg
        rw [hg', add_neg_cancel]
      have hbad := Fintype.linearIndependent_iff.mp hli_real _ hzero (Sum.inr 0)
      norm_num at hbad
    · intro hx
      have hmem : (x : E) ∈ W₁ := Submodule.subset_span hx
      rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hW₁_eq : Submodule.span ℝ (Set.range fun i ↦ (b₁ i : E)) = W₁ := by
    refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ (b₁ i).property))
      (Submodule.span_le.mpr fun y hy ↦ ?_)
    have hy' : (⟨y, hy⟩ : Λ₁) = ∑ i, b₁.repr ⟨y, hy⟩ i • b₁ i := (b₁.sum_repr ⟨y, hy⟩).symm
    have hy_val : y = ∑ i, (b₁.repr ⟨y, hy⟩ i : ℝ) • (b₁ i : E) := by
      have h := congrArg (Subtype.val : Λ₁ → E) hy'
      simpa only [Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] using h
    rw [hy_val]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h0' : (fun s ↦ (b₀ s : E)) =
      Sum.elim (fun i ↦ (b₁ i : E)) (fun j : Fin r' ↦ (b₂ j : E)) := by
    ext s; cases s <;> simp [b₀, f₀]
  have hli_elim : LinearIndependent ℝ
      (Sum.elim (fun i ↦ (b₁ i : E)) (fun j : Fin r' ↦ (b₂ j : E))) := by
    rw [← h0']
    exact linearIndependent_basis_coe Λ₀ b₀
  have hfac := det_gram_sumElim_eq_mul (fun i ↦ (b₁ i : E)) (fun j ↦ (b₂ j : E)) hli_elim
  dsimp only at hfac
  rw [hW₁_eq] at hfac
  have hsq0 : sublatticeCovolume Λ₀ ^ 2 = (Matrix.gram ℝ (fun s ↦ (b₀ s : E))).det :=
    sublatticeCovolume_sq_eq_det_gram Λ₀ b₀
  have hsq1 : sublatticeCovolume Λ₁ ^ 2 = (Matrix.gram ℝ (fun i ↦ (b₁ i : E))).det :=
    sublatticeCovolume_sq_eq_det_gram Λ₁ b₁
  rw [h0'] at hsq0
  have hfac' :
      (Matrix.gram ℝ (fun j : Fin r' ↦ (b₂ j : E) - W₁.starProjection (b₂ j : E))).det *
        sublatticeCovolume Λ₁ ^ 2 = sublatticeCovolume Λ₀ ^ 2 := by
    rw [hsq0, hsq1, hfac, mul_comm]
  have hdet_ne :
      (Matrix.gram ℝ (fun j : Fin r' ↦ (b₂ j : E) - W₁.starProjection (b₂ j : E))).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfac'
    exact (pow_pos (sublatticeCovolume_pos Λ₀) 2).ne' hfac'.symm
  have hli_p : LinearIndependent ℝ
      (fun j : Fin r' ↦ (b₂ j : E) - W₁.starProjection (b₂ j : E)) :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdet_ne
  have hspan_proj : orthProjSubmodule Λ₁ Λ₀ =
      Submodule.span ℤ (Set.range fun j : Fin r' ↦ (b₂ j : E) - W₁.starProjection (b₂ j : E)) := by
    let p : Λ₀ →ₗ[ℤ] E :=
      { toFun := fun x ↦ (x : E) - W₁.starProjection (x : E)
        map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]; abel
        map_smul' := fun c x ↦ by
          simp only [SetLike.val_smul, RingHom.id_apply, ← Int.cast_smul_eq_zsmul ℝ,
            map_smul, smul_sub] }
    ext z
    rw [mem_orthProjSubmodule_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (⟨x, hx⟩ : Λ₀) = ∑ s, b₀.repr ⟨x, hx⟩ s • b₀ s := (b₀.sum_repr ⟨x, hx⟩).symm
      have hp : p ⟨x, hx⟩ = ∑ s, b₀.repr ⟨x, hx⟩ s • p (b₀ s) := by
        conv_lhs => rw [hx']
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ map_zsmul p _ _
      rw [Fintype.sum_sum_type] at hp
      have h1 : ∑ i, b₀.repr ⟨x, hx⟩ (Sum.inl i) • p (b₀ (Sum.inl i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hz : p (b₀ (Sum.inl i)) = 0 := (hker _).mpr (by simp [b₀, f₀])
          rw [hz, smul_zero]
      rw [h1, zero_add] at hp
      change p ⟨x, hx⟩ ∈ _
      rw [hp]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp [b₀, f₀, p]⟩)
    · intro hz
      refine Submodule.span_induction
        (fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨(b₂ j).val, (b₂ j).property, rfl⟩)
        ⟨0, Λ₀.zero_mem, by simp⟩
        (fun _ _ _ _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
          ⟨x₁ + x₂, Λ₀.add_mem hx₁ hx₂, by rw [← h₁, ← h₂, map_add]; abel⟩)
        (fun c _ _ ⟨x, hx, h⟩ ↦ ⟨c • x, Λ₀.smul_mem c hx, by
          rw [← h, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_sub]⟩) hz
  exact ⟨b₂, hli_p, hspan_proj, hker, hfac'⟩

/-- The orthogonal projection `orthProjSubmodule Λ₁ Λ₀` of a discrete `ℤ`-lattice `Λ₀` modulo a
saturated sublattice `Λ₁ ≤ Λ₀` is discrete. -/
theorem discreteTopology_orthProjSubmodule {Λ₁ Λ₀ : Submodule ℤ E} [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated) :
    DiscreteTopology (orthProjSubmodule Λ₁ Λ₀) := by
  have : DiscreteTopology Λ₁ :=
    DiscreteTopology.of_continuous_injective
      (continuous_inclusion hle) (Set.inclusion_injective hle)
  obtain ⟨b₂, hli_p, hspan_p, -, -⟩ := exists_orth_proj_basis_data hle hsat
  let W₁ := Submodule.span ℝ (Λ₁ : Set E)
  let v : Fin (Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁) → E :=
    fun j ↦ (b₂ j : E) - W₁.starProjection (b₂ j : E)
  let Wp : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  let e : Module.Basis (Fin (Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁)) ℝ Wp :=
    Module.Basis.span hli_p
  have he_coe : ∀ j, (e j : E) = v j := fun j ↦
    congrArg Subtype.val (Module.Basis.span_apply hli_p j)
  let L' : Submodule ℤ Wp := Submodule.span ℤ (Set.range e)
  have hL'_eq : L'.map (Wp.subtype.restrictScalars ℤ) = orthProjSubmodule Λ₁ Λ₀ := by
    rw [hspan_p, Submodule.map_span, ← Set.range_comp]
    congr 1; ext x
    simp [he_coe, v, W₁]
  have hmem_L' : ∀ y ∈ orthProjSubmodule Λ₁ Λ₀, ∃ w ∈ L', (w : E) = y := fun y hy ↦
    Submodule.mem_map.mp (hL'_eq.symm ▸ hy)
  let f : orthProjSubmodule Λ₁ Λ₀ → L' := fun x ↦
    ⟨(hmem_L' x.val x.property).choose, (hmem_L' x.val x.property).choose_spec.1⟩
  have hf_val : (fun x : orthProjSubmodule Λ₁ Λ₀ ↦ ((f x : Wp) : E)) = Subtype.val :=
    funext fun x ↦ (hmem_L' x.val x.property).choose_spec.2
  have hf_cont_val : Continuous (fun x : orthProjSubmodule Λ₁ Λ₀ ↦ ((f x : Wp) : E)) := by
    rw [hf_val]; exact continuous_subtypeVal
  have hf_cont : Continuous f := Continuous.subtype_mk (Continuous.subtype_mk hf_cont_val _) _
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (congrFun hf_val x ▸ congrFun hf_val y ▸ congrArg (fun z : L' ↦ ((z : Wp) : E)) hxy)
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

private noncomputable def orthProjBasis {Λ₁ Λ₀ : Submodule ℤ E}
    (b₂ : Fin (Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁) → Λ₀)
    (hli_p : LinearIndependent ℝ
      (fun j ↦ (b₂ j : E) - (Submodule.span ℝ (Λ₁ : Set E)).starProjection (b₂ j : E)))
    (hspan_p : orthProjSubmodule Λ₁ Λ₀ =
      Submodule.span ℤ (Set.range fun j ↦
        (b₂ j : E) - (Submodule.span ℝ (Λ₁ : Set E)).starProjection (b₂ j : E))) :
    Module.Basis (Fin (Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁)) ℤ (orthProjSubmodule Λ₁ Λ₀) :=
  let v : Fin (Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁) → orthProjSubmodule Λ₁ Λ₀ := fun j ↦
    ⟨(b₂ j : E) - (Submodule.span ℝ (Λ₁ : Set E)).starProjection (b₂ j : E),
      hspan_p ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  have hv_li : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : ∑ i, (c i : ℝ) •
        ((b₂ i : E) - (Submodule.span ℝ (Λ₁ : Set E)).starProjection (b₂ i : E)) = 0 := by
      have h := congrArg (Subtype.val : orthProjSubmodule Λ₁ Λ₀ → E) hc
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
        ← Int.cast_smul_eq_zsmul ℝ] using h
    exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_p _ hval j)
  have hv_sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro ⟨y, hy⟩ _
    rw [hspan_p] at hy
    refine Submodule.span_induction
      (p := fun z hz ↦ (⟨z, hspan_p ▸ hz⟩ : orthProjSubmodule Λ₁ Λ₀) ∈
        Submodule.span ℤ (Set.range v))
      (fun z ⟨j, hj⟩ ↦ Submodule.subset_span ⟨j, Subtype.ext hj⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ Submodule.smul_mem _ c h1) hy
  Module.Basis.mk hv_li hv_sp

/-- The `ℤ`-rank of `orthProjSubmodule Λ₁ Λ₀` equals `Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁`.
-/
theorem finrank_orthProjSubmodule {Λ₁ Λ₀ : Submodule ℤ E} [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated) :
    Module.finrank ℤ (orthProjSubmodule Λ₁ Λ₀) = Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁ := by
  have : DiscreteTopology Λ₁ :=
    DiscreteTopology.of_continuous_injective
      (continuous_inclusion hle) (Set.inclusion_injective hle)
  obtain ⟨b₂, hli_p, hspan_p, -, -⟩ := exists_orth_proj_basis_data hle hsat
  rw [Module.finrank_eq_card_basis (orthProjBasis b₂ hli_p hspan_p), Fintype.card_fin]

/-- Exact quotient covolume formula for the orthogonal projection sublattice:
`sublatticeCovolume (orthProjSubmodule Λ₁ Λ₀) = sublatticeCovolume Λ₀ / sublatticeCovolume Λ₁`. -/
theorem sublatticeCovolume_orthProjSubmodule {Λ₁ Λ₀ : Submodule ℤ E}
    [DiscreteTopology Λ₁] [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated)
    [DiscreteTopology (orthProjSubmodule Λ₁ Λ₀)] :
    sublatticeCovolume (orthProjSubmodule Λ₁ Λ₀) =
      sublatticeCovolume Λ₀ / sublatticeCovolume Λ₁ := by
  obtain ⟨b₂, hli_p, hspan_p, -, hfac'⟩ := exists_orth_proj_basis_data hle hsat
  let b_proj := orthProjBasis b₂ hli_p hspan_p
  have hcoe : (fun i ↦ (b_proj i : E)) = fun j ↦
      (b₂ j : E) - (Submodule.span ℝ (Λ₁ : Set E)).starProjection (b₂ j : E) := by
    ext j; simp [b_proj, orthProjBasis]
  have hsq : sublatticeCovolume (orthProjSubmodule Λ₁ Λ₀) ^ 2 * sublatticeCovolume Λ₁ ^ 2 =
      sublatticeCovolume Λ₀ ^ 2 := by
    rw [sublatticeCovolume_sq_eq_det_gram (orthProjSubmodule Λ₁ Λ₀) b_proj, hcoe]
    exact hfac'
  have hsq_div : sublatticeCovolume (orthProjSubmodule Λ₁ Λ₀) ^ 2 =
      (sublatticeCovolume Λ₀ / sublatticeCovolume Λ₁) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (sublatticeCovolume_pos Λ₁).ne')]
    exact hsq
  have hp1 := sublatticeCovolume_pos (orthProjSubmodule Λ₁ Λ₀)
  have hp0 := sublatticeCovolume_pos Λ₀
  have hp1' := sublatticeCovolume_pos Λ₁
  nlinarith [div_pos hp0 hp1']

/-- **Orthogonal projection of a discrete Euclidean `ℤ`-lattice modulo a saturated sublattice**:
given a discrete `ℤ`-submodule `Λ₀ ≤ E`, a saturated sublattice `Λ₁ ≤ Λ₀` with
`0 < r' := finrank ℤ Λ₀ - finrank ℤ Λ₁`, there exist a `ℤ`-linear projection
`proj : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r')` and an `ℝ`-basis `bPerp` of `EuclideanSpace ℝ (Fin r')`
such that `proj` vanishes precisely on `Λ₁`, preserves norms and inner products of the orthogonal
projection onto `(Submodule.span ℝ (Λ₁ : Set E))ᗮ`, has image `Submodule.span ℤ (Set.range bPerp)`,
and satisfies `ZLattice.covolume (Submodule.span ℤ (Set.range bPerp)) volume =
sublatticeCovolume Λ₀ / sublatticeCovolume Λ₁`. -/
theorem exists_orth_proj_lattice {Λ₁ Λ₀ : Submodule ℤ E}
    [DiscreteTopology Λ₁] [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated)
    (hr'_pos : 0 < Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    let W₁ := Submodule.span ℝ (Λ₁ : Set E)
    ∃ (proj : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r'))
      (bPerp : Module.Basis (Fin r') ℝ (EuclideanSpace ℝ (Fin r'))),
      (∀ x : Λ₀, proj x = 0 ↔ (x : E) ∈ Λ₁) ∧
      (∀ x : Λ₀, ‖proj x‖ = ‖(x : E) - W₁.starProjection (x : E)‖) ∧
      (∀ x y : Λ₀, inner ℝ (proj x) (proj y) =
        inner ℝ ((x : E) - W₁.starProjection (x : E))
          ((y : E) - W₁.starProjection (y : E))) ∧
      LinearMap.range proj = Submodule.span ℤ (Set.range bPerp) ∧
      _root_.ZLattice.covolume (Submodule.span ℤ (Set.range bPerp)) volume =
        sublatticeCovolume Λ₀ / sublatticeCovolume Λ₁ := by
  classical
  intro r' W₁
  let _ : W₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W₁
  obtain ⟨b₂, hli_p, hspan_p, hker, hfac'⟩ := exists_orth_proj_basis_data hle hsat
  let Wperp : Submodule ℝ E := Submodule.span ℝ (orthProjSubmodule Λ₁ Λ₀ : Set E)
  have hdiscP : DiscreteTopology (orthProjSubmodule Λ₁ Λ₀) :=
    discreteTopology_orthProjSubmodule hle hsat
  have hdimP : Module.finrank ℝ Wperp = r' := by
    rw [← finrank_eq_finrank_span (orthProjSubmodule Λ₁ Λ₀)]
    exact finrank_orthProjSubmodule hle hsat
  let isoPerp : Wperp ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r') :=
    ((stdOrthonormalBasis ℝ Wperp).reindex (finCongr hdimP)).repr
  let projW : Λ₀ →ₗ[ℤ] Wperp :=
    { toFun := fun x ↦ ⟨(x : E) - W₁.starProjection (x : E),
        Submodule.subset_span (mem_orthProjSubmodule_iff.mpr ⟨x.val, x.property, rfl⟩)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel)
      map_smul' := fun c x ↦ Subtype.ext (by
        change ((c • x).val : E) - W₁.starProjection ((c • x).val : E) = _
        simp only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_sub]
        rfl) }
  let proj : Λ₀ →ₗ[ℤ] EuclideanSpace ℝ (Fin r') :=
    (isoPerp.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp projW
  have hli_proj : LinearIndependent ℝ (fun j : Fin r' ↦ proj (b₂ j)) := by
    have hliW : LinearIndependent ℝ (fun j : Fin r' ↦ projW (b₂ j)) :=
      LinearIndependent.of_comp Wperp.subtype hli_p
    exact hliW.map' isoPerp.toLinearEquiv.toLinearMap isoPerp.toLinearEquiv.ker
  let _ : Nonempty (Fin r') := Fin.pos_iff_nonempty.mp hr'_pos
  let bPerp : Module.Basis (Fin r') ℝ (EuclideanSpace ℝ (Fin r')) :=
    basisOfLinearIndependentOfCardEqFinrank hli_proj
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hrange : LinearMap.range proj = Submodule.span ℤ (Set.range bPerp) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx_mem : (x : E) - W₁.starProjection (x : E) ∈ orthProjSubmodule Λ₁ Λ₀ :=
        mem_orthProjSubmodule_iff.mpr ⟨x.val, x.property, rfl⟩
      rw [hspan_p] at hx_mem
      have hx_span : projW x ∈ Submodule.span ℤ (Set.range fun j : Fin r' ↦ projW (b₂ j)) := by
        refine Submodule.span_induction
          (p := fun w (hw : w ∈ Submodule.span ℤ (Set.range fun j : Fin r' ↦
              (b₂ j : E) - W₁.starProjection (b₂ j : E))) ↦
            (⟨w, Submodule.subset_span (hspan_p ▸ hw)⟩ : Wperp) ∈
              Submodule.span ℤ (Set.range fun j : Fin r' ↦ projW (b₂ j)))
          (fun w ⟨j, hj⟩ ↦ Submodule.subset_span ⟨j, Subtype.ext hj⟩)
          (Submodule.zero_mem _)
          (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 ↦ Submodule.smul_mem _ c h1) hx_mem
      change (isoPerp.toLinearEquiv.toLinearMap.restrictScalars ℤ) (projW x) ∈ _
      refine Submodule.span_induction
        (fun _ ⟨j, hj⟩ ↦ Submodule.subset_span ⟨j, by
          simp only [bPerp, coe_basisOfLinearIndependentOfCardEqFinrank]
          exact congrArg (isoPerp.toLinearEquiv.toLinearMap.restrictScalars ℤ) hj⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 ↦ by rw [map_zsmul]; exact Submodule.smul_mem _ c h1) hx_span
    · intro hz
      refine Submodule.span_induction
        (fun _ ⟨j, hj⟩ ↦ ⟨b₂ j, by
          simpa [bPerp, coe_basisOfLinearIndependentOfCardEqFinrank] using hj⟩)
        ⟨0, map_zero _⟩
        (fun _ _ _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩)
        (fun c _ _ ⟨x, hx⟩ ↦ ⟨c • x, by rw [map_zsmul, hx]⟩) hz
  have hker_proj : ∀ x : Λ₀, proj x = 0 ↔ (x : E) ∈ Λ₁ := fun x ↦ by
    constructor
    · intro h0
      have hw0 : projW x = 0 := isoPerp.injective (by simpa [proj] using h0)
      exact (hker x).mp (congrArg Subtype.val hw0)
    · intro hx
      have hw0 : projW x = 0 := Subtype.ext ((hker x).mpr hx)
      change isoPerp (projW x) = 0
      rw [hw0, map_zero]
  have hnorm_proj : ∀ x : Λ₀, ‖proj x‖ = ‖(x : E) - W₁.starProjection (x : E)‖ := fun x ↦ by
    change ‖isoPerp (projW x)‖ = _
    rw [isoPerp.norm_map]; rfl
  have hinner_proj : ∀ x y : Λ₀, inner ℝ (proj x) (proj y) =
      inner ℝ ((x : E) - W₁.starProjection (x : E))
        ((y : E) - W₁.starProjection (y : E)) := fun x y ↦ by
    change inner ℝ (isoPerp (projW x)) (isoPerp (projW y)) = _
    rw [isoPerp.inner_map_map]; rfl
  have hcov : _root_.ZLattice.covolume (Submodule.span ℤ (Set.range bPerp)) volume =
      sublatticeCovolume Λ₀ / sublatticeCovolume Λ₁ := by
    have hcov_sq :
        _root_.ZLattice.covolume (Submodule.span ℤ (Set.range bPerp)) volume ^ 2 =
          (Matrix.gram ℝ (fun j : Fin r' ↦
            (b₂ j : E) - W₁.starProjection (b₂ j : E))).det := by
      rw [_root_.ZLattice.covolume_span_sq_eq_det_gram bPerp]
      congr 1; ext i j
      simp only [Matrix.gram_apply, bPerp, coe_basisOfLinearIndependentOfCardEqFinrank]
      exact hinner_proj (b₂ i) (b₂ j)
    have hsq_eq :
        _root_.ZLattice.covolume (Submodule.span ℤ (Set.range bPerp)) volume ^ 2 =
          (sublatticeCovolume Λ₀ / sublatticeCovolume Λ₁) ^ 2 := by
      rw [hcov_sq, div_pow, eq_div_iff (pow_ne_zero 2 (sublatticeCovolume_pos Λ₁).ne')]
      exact hfac'
    have hcp := _root_.ZLattice.covolume_pos (Submodule.span ℤ (Set.range bPerp)) volume
    have hp0 := sublatticeCovolume_pos Λ₀
    have hp1 := sublatticeCovolume_pos Λ₁
    nlinarith [div_pos hp0 hp1]
  exact ⟨proj, bPerp, hker_proj, hnorm_proj, hinner_proj, hrange, hcov⟩

end OrthProjLattice

end PaperLib.ZLattice

