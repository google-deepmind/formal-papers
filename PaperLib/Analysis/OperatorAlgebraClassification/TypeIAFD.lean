/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFDMatrix
public import PaperLib.Analysis.OperatorAlgebraClassification.AFDStructure
public import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Functoriality
public import
  PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.SpatialDecomposition
import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.CantorBernstein
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.ColumnPartition

/-!
# Type I Reduction, Central Exhaustion, and Finite Matrix Equivalences

This module establishes:
* `VonNeumannAlgebra.IsAFD.of_subsingleton`: every von Neumann algebra on a subsingleton Hilbert
  space is AFD.
* `VonNeumannAlgebra.IsAFD.corner_of_central`: central corners of AFD von Neumann algebras are AFD.
* `VonNeumannAlgebra.starAlgEquiv_matrixVNA_corner`: algebraic $n \times n$ matrix amplification
  $*$-isomorphism from a finite partition of unity by equivalent projections.
* `VonNeumannAlgebra.isAFD_of_forall_corner_exists_central_isAFD`: Zorn central exhaustion
  reducing `M.IsAFD` to finding nonzero AFD central corners inside every nonzero central corner.
* `VonNeumannAlgebra.exists_central_isAFD_of_abelian_proj` and
  `VonNeumannAlgebra.IsAFD.of_forall_nonzero_central_exists_abelian`: every separable Type I
  von Neumann algebra is AFD.
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix
open TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section BasicCornerAndMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every von Neumann algebra acting on a `Subsingleton` Hilbert space is AFD. -/
theorem IsAFD.of_subsingleton [Subsingleton H] (M : VonNeumannAlgebra H) : M.IsAFD := by
  have _ : Subsingleton (H →L[ℂ] H) :=
    ⟨fun A B ↦ ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
  have htop : M = ⊤ := le_antisymm le_top fun T _ ↦ by
    rw [Subsingleton.elim T 1]; exact M.one_mem
  refine ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ ?_, ?_⟩
  · refine Module.Finite.of_surjective
      (0 : ℂ →ₗ[ℂ] (⊤ : StarSubalgebra ℂ (H →L[ℂ] H)))
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  · apply SetLike.coe_injective
    rw [coe_adjoin_iUnion_starSubalgebra, htop]
    ext T
    exact ⟨fun _ ↦ mem_top, fun _ _ _ ↦ Subsingleton.elim _ _⟩

omit [CompleteSpace H] in
private lemma subsingleton_cornerSubspace_zero :
    Subsingleton (cornerSubspace (0 : H →L[ℂ] H)) :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
    rw [mem_cornerSubspace_iff, zero_apply] at hx hy
    exact hx.symm.trans hy⟩

private lemma isAFD_corner_zero (M : VonNeumannAlgebra H) :
    (cornerVonNeumannAlgebra M (M.zero_mem)
      (IsStarProjection.zero (H →L[ℂ] H))).IsAFD := by
  have _ : Subsingleton (cornerSubspace (0 : H →L[ℂ] H)) := subsingleton_cornerSubspace_zero
  exact IsAFD.of_subsingleton _

/-- Compressing a von Neumann algebra `M` by an abelian projection `q₀ ∈ M` yields an abelian
corner von Neumann algebra. -/
theorem isAbelian_cornerVonNeumannAlgebra {M : VonNeumannAlgebra H} {q₀ : M}
    (hq₀ : StarProjection.IsAbelianProjection q₀) :
    let C := cornerVonNeumannAlgebra M q₀.property (isStarProjection_coe hq₀.isStarProjection)
    C ≤ C.commutant := by
  intro C A hA
  rw [mem_commutant_iff]
  intro B hB
  apply Function.LeftInverse.injective (compressOp_liftCornerOp q₀.val)
  rw [liftCornerOp_mul, liftCornerOp_mul]
  have hliftA : q₀ * ⟨liftCornerOp q₀.val A, hA⟩ * q₀ =
      ⟨liftCornerOp q₀.val A, hA⟩ := Subtype.ext <| by
    have hm := mul_liftCornerOp_eq (isStarProjection_coe hq₀.isStarProjection) A
    change q₀.val * liftCornerOp q₀.val A * q₀.val = liftCornerOp q₀.val A
    rw [hm.1, hm.2]
  have hliftB : q₀ * ⟨liftCornerOp q₀.val B, hB⟩ * q₀ =
      ⟨liftCornerOp q₀.val B, hB⟩ := Subtype.ext <| by
    have hm := mul_liftCornerOp_eq (isStarProjection_coe hq₀.isStarProjection) B
    change q₀.val * liftCornerOp q₀.val B * q₀.val = liftCornerOp q₀.val B
    rw [hm.1, hm.2]
  have hcomm := congrArg Subtype.val
    (hq₀.corner_mul_comm ⟨liftCornerOp q₀.val B, hB⟩ ⟨liftCornerOp q₀.val A, hA⟩)
  change ((q₀ * ⟨liftCornerOp q₀.val B, hB⟩ * q₀) *
      (q₀ * ⟨liftCornerOp q₀.val A, hA⟩ * q₀) : M).val =
    ((q₀ * ⟨liftCornerOp q₀.val A, hA⟩ * q₀) *
      (q₀ * ⟨liftCornerOp q₀.val B, hB⟩ * q₀) : M).val at hcomm
  rw [hliftA, hliftB] at hcomm
  exact hcomm

private lemma compressOp_mul_of_comm {z a b : H →L[ℂ] H}
    (hz : IsStarProjection z) (hza : z * a = a * z) (hzb : z * b = b * z) :
    compressOp z (a * b) = compressOp z a * compressOp z b := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_mul, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    liftCornerOp_compressOp hz]
  calc z * (a * b) * z
      = (z * a) * (b * z) := by simp only [mul_assoc]
    _ = (z * a) * (z * b) := by rw [← hzb]
    _ = ((z * z) * a) * ((z * z) * b) := by rw [hz.isIdempotentElem.eq]
    _ = (z * (a * z)) * (z * (b * z)) := by
        rw [mul_assoc z z a, hza, mul_assoc z z b, hzb]
    _ = (z * a * z) * (z * b * z) := by simp only [mul_assoc]

private lemma compressOp_star {z a : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z (star a) = star (compressOp z a) := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_star, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    star_mul, star_mul, hz.isSelfAdjoint.star_eq, mul_assoc]

private lemma compressOp_one {z : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z 1 = 1 := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_one hz, liftCornerOp_compressOp hz, mul_one, hz.isIdempotentElem.eq]

/-- A central corner of an AFD von Neumann algebra is AFD. -/
theorem IsAFD.corner_of_central {M : VonNeumannAlgebra H} (hM : M.IsAFD) {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)).IsAFD := by
  obtain ⟨F, hF_mono, hF_fin, hF_adj⟩ := hM
  have hz' : IsStarProjection z.val := isStarProjection_coe hz.isStarProjection
  have hF_le : ∀ n, F n ≤ M.toStarSubalgebra := fun n a ha ↦ by
    rw [← hF_adj]; exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨n, ha⟩)
  have hz_comm : ∀ n, ∀ a ∈ F n, z.val * a = a * z.val := fun n a ha ↦
    congrArg Subtype.val (hz.mul_comm ⟨a, hF_le n ha⟩).symm
  let G : ℕ → StarSubalgebra ℂ (cornerSubspace z.val →L[ℂ] cornerSubspace z.val) := fun n ↦
    { carrier := compressOp z.val '' (F n : Set (H →L[ℂ] H))
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb,
          compressOp_mul_of_comm hz' (hz_comm n a ha) (hz_comm n b hb)⟩
      one_mem' := ⟨1, (F n).one_mem, compressOp_one hz'⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a + b, add_mem ha hb, ?_⟩
        ext x; simp [compressOp_apply, map_add]
      zero_mem' := ⟨0, (F n).zero_mem, by ext x; simp [compressOp_apply]⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ (H →L[ℂ] H) c, (F n).algebraMap_mem c, by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        ext x; simp [compressOp_apply, ← compressOp_one hz']⟩
      star_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨star a, star_mem ha, compressOp_star hz'⟩ }
  have hG_mono : Monotone G := by
    rintro m n hmn _ ⟨a, ha, rfl⟩
    exact ⟨a, hF_mono hmn ha, rfl⟩
  have hG_fin : ∀ n, FiniteDimensional ℂ (G n) := fun n ↦ by
    have _ : FiniteDimensional ℂ (F n) := hF_fin n
    let ψ : F n →ₗ[ℂ] G n :=
      { toFun := fun a ↦ ⟨compressOp z.val a.val, a.val, a.property, rfl⟩
        map_add' := fun a b ↦ Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
          simp [compressOp_apply, map_add]
        map_smul' := fun c a ↦ Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
          simp [compressOp_apply, map_smul] }
    exact Module.Finite.of_surjective ψ fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩
  let C := cornerVonNeumannAlgebra M z.property hz'
  refine ⟨G, hG_mono, hG_fin, SetLike.coe_injective ?_⟩
  rw [coe_adjoin_iUnion_starSubalgebra]
  apply le_antisymm
  · let U : Set (cornerSubspace z.val →L[ℂ] cornerSubspace z.val) := ⋃ n, (G n : Set _)
    have hsub : U ⊆ (C : Set (cornerSubspace z.val →L[ℂ] cornerSubspace z.val)) := by
      refine Set.iUnion_subset fun n x hx ↦ ?_
      obtain ⟨a, ha, rfl⟩ := hx
      exact compressOp_mem_cornerVonNeumannAlgebra z.property hz' (hF_le n ha)
    calc U.centralizer.centralizer
        ⊆ (C : Set (cornerSubspace z.val →L[ℂ] cornerSubspace z.val)).centralizer.centralizer :=
          Set.centralizer_subset (Set.centralizer_subset hsub)
      _ = (C : Set (cornerSubspace z.val →L[ℂ] cornerSubspace z.val)) := C.centralizer_centralizer
  · intro S hS T hT
    have hliftT_cent : liftCornerOp z.val T ∈ M.commutant := by
      have hcomm_F : liftCornerOp z.val T ∈ (⋃ n, (F n : Set (H →L[ℂ] H))).centralizer := by
        rintro a ⟨_, ⟨n, rfl⟩, ha⟩
        have hcomp_mem : compressOp z.val a ∈ G n := ⟨a, ha, rfl⟩
        have hTc : compressOp z.val a * T = T * compressOp z.val a :=
          hT (compressOp z.val a) (Set.mem_iUnion.mpr ⟨n, hcomp_mem⟩)
        have hlift := congrArg (liftCornerOp z.val) hTc
        rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hz'] at hlift
        have hm := mul_liftCornerOp_eq hz' T
        have hza := hz_comm n a ha
        have hL : z.val * a * z.val * liftCornerOp z.val T = a * liftCornerOp z.val T := by
          rw [mul_assoc (z.val * a), hm.1, hza, mul_assoc a z.val, hm.1]
        have hR : liftCornerOp z.val T * (z.val * a * z.val) = liftCornerOp z.val T * a := by
          rw [← mul_assoc, ← mul_assoc, hm.2, mul_assoc, ← hza, ← mul_assoc, hm.2]
        rwa [hL, hR] at hlift
      have hadj_F : (⋃ n, (F n : Set (H →L[ℂ] H))).centralizer = (M.commutant : Set _) := by
        rw [coe_commutant, ← hF_adj, coe_adjoin_iUnion_starSubalgebra]
        exact (⋃ n, (F n : Set (H →L[ℂ] H))).centralizer_centralizer_centralizer.symm
      rwa [← SetLike.mem_coe, ← hadj_F]
    have hcomm_lift : liftCornerOp z.val S * liftCornerOp z.val T =
        liftCornerOp z.val T * liftCornerOp z.val S :=
      mem_commutant_iff.mp hliftT_cent (liftCornerOp z.val S)
          (show liftCornerOp z.val S ∈ M from hS)
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    rw [liftCornerOp_mul, liftCornerOp_mul, hcomm_lift]

private lemma pi_star_mul_eq_ite {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {e v : Fin n → M} (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (hv_init : ∀ i, star (v i) * v i = e ⟨0, hn⟩)
    (hv_fin : ∀ i, v i * star (v i) = e i) (i j : Fin n) :
    star (v i) * v j = if i = j then e ⟨0, hn⟩ else 0 := by
  split_ifs with hij
  · subst hij; exact hv_init i
  · have hpi_i :=
      isPartialIsometry_of_isStarProjection_star_mul_self (hv_init i ▸ he_proj ⟨0, hn⟩)
    have hpi_j :=
      isPartialIsometry_of_isStarProjection_star_mul_self (hv_init j ▸ he_proj ⟨0, hn⟩)
    have hvi : e i * v i = v i := by rw [← hv_fin i, hpi_i.mul_star_mul_self]
    have hsvi : star (v i) * e i = star (v i) := by
      simpa [star_mul, (he_proj i).isSelfAdjoint.star_eq] using congrArg star hvi
    have hvj : e j * v j = v j := by rw [← hv_fin j, hpi_j.mul_star_mul_self]
    calc star (v i) * v j
        = (star (v i) * e i) * (e j * v j) := by rw [hsvi, hvj]
      _ = star (v i) * (e i * e j) * v j := by simp only [mul_assoc]
      _ = 0 := by rw [he_orth i j hij, mul_zero, zero_mul]

/-- Algebraic $n \times n$ matrix amplification $*$-isomorphism from a finite orthogonal partition
of unity by mutually equivalent projections. -/
theorem starAlgEquiv_matrixVNA_corner (M : VonNeumannAlgebra H) {n : ℕ} (hn : 0 < n)
    (e v : Fin n → M) (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0) (he_sum : ∑ i : Fin n, e i = 1)
    (hv_init : ∀ i, star (v i) * v i = e ⟨0, hn⟩) (hv_fin : ∀ i, v i * star (v i) = e i) :
    Nonempty (M ≃⋆ₐ[ℂ] matrixVNA (cornerVonNeumannAlgebra M
      (e ⟨0, hn⟩).property (isStarProjection_coe (he_proj ⟨0, hn⟩))) n) := by
  let p0 : M := e ⟨0, hn⟩
  have hp0 : IsStarProjection p0 := he_proj ⟨0, hn⟩
  have hp0' : IsStarProjection p0.val := isStarProjection_coe hp0
  let C := cornerVonNeumannAlgebra M p0.property hp0'
  have hpi : ∀ i, IsStarPartialIsometry (v i) := fun i ↦
    isPartialIsometry_of_isStarProjection_star_mul_self (hv_init i ▸ he_proj ⟨0, hn⟩)
  have hvp0 : ∀ i, v i * p0 = v i := fun i ↦ by
    change v i * e ⟨0, hn⟩ = v i
    rw [← hv_init i, ← mul_assoc, (hpi i).mul_star_mul_self]
  have hp0sv : ∀ i, p0 * star (v i) = star (v i) := fun i ↦ by
    simpa [star_mul, hp0.isSelfAdjoint.star_eq] using congrArg star (hvp0 i)
  let toFunM : M → matrixVNA C n := fun T ↦
    ⟨ContinuousLinearMap.ofPiLpEntries fun i j ↦
        compressOp p0.val ((star (v i)).val * T.val * (v j).val),
      mem_matrixVNA_iff.mpr fun i j ↦ by
        rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
        exact compressOp_mem_cornerVonNeumannAlgebra p0.property hp0'
          (M.mul_mem (M.mul_mem (star (v i)).property T.property) (v j).property)⟩
  let invFunM : matrixVNA C n → M := fun S ↦
    ⟨∑ i : Fin n, ∑ j : Fin n,
        (v i).val * liftCornerOp p0.val (S.val.piLpEntry i j) * (star (v j)).val,
      M.sum_mem fun i _ ↦ M.sum_mem fun j _ ↦
        M.mul_mem (M.mul_mem (v i).property (mem_matrixVNA_iff.mp S.property i j))
          (star (v j)).property⟩
  refine ⟨{
    toFun := toFunM
    invFun := invFunM
    left_inv := fun T ↦ Subtype.ext <| by
      dsimp only [invFunM, toFunM]
      simp only [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
      have hterm : ∀ i j : Fin n,
          (v i).val * liftCornerOp p0.val
            (compressOp p0.val ((star (v i)).val * T.val * (v j).val)) * (star (v j)).val =
          (e i).val * T.val * (e j).val := fun i j ↦ by
        rw [liftCornerOp_compressOp hp0']
        have h1 : (v i).val * p0.val = (v i).val := congrArg Subtype.val (hvp0 i)
        have h2 : p0.val * (star (v j)).val = (star (v j)).val := congrArg Subtype.val (hp0sv j)
        have hfi : (v i).val * (star (v i)).val = (e i).val := congrArg Subtype.val (hv_fin i)
        have hfj : (v j).val * (star (v j)).val = (e j).val := congrArg Subtype.val (hv_fin j)
        calc (v i).val * (p0.val * ((star (v i)).val * T.val * (v j).val) * p0.val) *
              (star (v j)).val
            = ((v i).val * p0.val) * ((star (v i)).val * T.val * (v j).val) *
                (p0.val * (star (v j)).val) := by simp only [mul_assoc]
          _ = ((v i).val * (star (v i)).val) * T.val * ((v j).val * (star (v j)).val) := by
                rw [h1, h2]; simp only [mul_assoc]
          _ = (e i).val * T.val * (e j).val := by rw [hfi, hfj]
      simp_rw [hterm]
      have hsum_coe : (∑ i : Fin n, (e i).val) = 1 := by simpa using congrArg Subtype.val he_sum
      calc ∑ i : Fin n, ∑ j : Fin n, (e i).val * T.val * (e j).val
          = (∑ i : Fin n, (e i).val) * T.val * (∑ j : Fin n, (e j).val) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.mul_sum]
        _ = T.val := by rw [hsum_coe, one_mul, mul_one]
    right_inv := fun S ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun a b ↦ by
      dsimp only [toFunM, invFunM]
      rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries,
        ← compressOp_liftCornerOp p0.val (S.val.piLpEntry a b)]
      congr 1
      have hsum_comm :
          (star (v a)).val * (∑ i : Fin n, ∑ j : Fin n,
            (v i).val * liftCornerOp p0.val (S.val.piLpEntry i j) * (star (v j)).val) *
              (v b).val =
          ∑ i : Fin n, ∑ j : Fin n,
            ((star (v a)).val * (v i).val) * liftCornerOp p0.val (S.val.piLpEntry i j) *
              ((star (v j)).val * (v b).val) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
      rw [hsum_comm]
      have hcoll : ∀ i j : Fin n,
          ((star (v a)).val * (v i).val) * liftCornerOp p0.val (S.val.piLpEntry i j) *
            ((star (v j)).val * (v b).val) =
          if i = a ∧ j = b then liftCornerOp p0.val (S.val.piLpEntry a b) else 0 := fun i j ↦ by
        have hL : (star (v a)).val * (v i).val = if a = i then p0.val else 0 := by
          have := congrArg Subtype.val (pi_star_mul_eq_ite hn he_proj he_orth hv_init hv_fin a i)
          simpa [p0, apply_ite Subtype.val] using this
        have hR : (star (v j)).val * (v b).val = if j = b then p0.val else 0 := by
          have := congrArg Subtype.val (pi_star_mul_eq_ite hn he_proj he_orth hv_init hv_fin j b)
          simpa [p0, apply_ite Subtype.val] using this
        rw [hL, hR]
        by_cases hia : i = a <;> by_cases hjb : j = b
        · subst hia hjb; simp [(mul_liftCornerOp_eq hp0' _).1, (mul_liftCornerOp_eq hp0' _).2]
        · simp [hia, hjb]
        · simp [hia, hjb, Ne.symm hia]
        · simp [hia, hjb, Ne.symm hia]
      simp_rw [hcoll]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    map_mul' := fun T₁ T₂ ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun a b ↦ by
      change (ContinuousLinearMap.ofPiLpEntries _).piLpEntry a b =
        (ContinuousLinearMap.ofPiLpEntries _ * ContinuousLinearMap.ofPiLpEntries _).piLpEntry a b
      rw [ContinuousLinearMap.piLpEntry_mul]
      simp only [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
      apply Function.LeftInverse.injective (compressOp_liftCornerOp p0.val)
      rw [liftCornerOp_compressOp hp0']
      have hsum_lift : liftCornerOp p0.val
          (∑ k : Fin n, compressOp p0.val ((star (v a)).val * T₁.val * (v k).val) *
            compressOp p0.val ((star (v k)).val * T₂.val * (v b).val)) =
          ∑ k : Fin n, (p0.val * ((star (v a)).val * T₁.val * (v k).val) * p0.val) *
            (p0.val * ((star (v k)).val * T₂.val * (v b).val) * p0.val) := by
        have hadd : ∀ s : Finset (Fin n),
            liftCornerOp p0.val
              (∑ k ∈ s, compressOp p0.val ((star (v a)).val * T₁.val * (v k).val) *
                compressOp p0.val ((star (v k)).val * T₂.val * (v b).val)) =
            ∑ k ∈ s, (p0.val * ((star (v a)).val * T₁.val * (v k).val) * p0.val) *
              (p0.val * ((star (v k)).val * T₂.val * (v b).val) * p0.val) := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk, liftCornerOp_add, ih,
              liftCornerOp_mul, liftCornerOp_compressOp hp0', liftCornerOp_compressOp hp0']
        exact hadd Finset.univ
      rw [hsum_lift]
      have hterm : ∀ k : Fin n,
          (p0.val * ((star (v a)).val * T₁.val * (v k).val) * p0.val) *
            (p0.val * ((star (v k)).val * T₂.val * (v b).val) * p0.val) =
          p0.val * (star (v a)).val * T₁.val * (e k).val * T₂.val * (v b).val * p0.val :=
        fun k ↦ by
          have h1 : (v k).val * p0.val = (v k).val := congrArg Subtype.val (hvp0 k)
          have h2 : p0.val * (star (v k)).val = (star (v k)).val := congrArg Subtype.val (hp0sv k)
          have hfk : (v k).val * (star (v k)).val = (e k).val := congrArg Subtype.val (hv_fin k)
          calc (p0.val * ((star (v a)).val * T₁.val * (v k).val) * p0.val) *
                (p0.val * ((star (v k)).val * T₂.val * (v b).val) * p0.val)
              = p0.val * (star (v a)).val * T₁.val * ((v k).val * p0.val) *
                  ((p0.val * (star (v k)).val) * T₂.val * (v b).val * p0.val) := by
                simp only [mul_assoc]
            _ = p0.val * (star (v a)).val * T₁.val * ((v k).val * (star (v k)).val) *
                  T₂.val * (v b).val * p0.val := by rw [h1, h2]; simp only [mul_assoc]
            _ = p0.val * (star (v a)).val * T₁.val * (e k).val * T₂.val * (v b).val * p0.val := by
                rw [hfk]
      simp_rw [hterm]
      have hsum_coe : (∑ k : Fin n, (e k).val) = 1 := by simpa using congrArg Subtype.val he_sum
      calc p0.val * ((star (v a)).val * (T₁ * T₂).val * (v b).val) * p0.val
          = p0.val * (star (v a)).val * T₁.val * 1 * T₂.val * (v b).val * p0.val := by
              rw [MulMemClass.coe_mul]; simp only [mul_assoc, mul_one]
        _ = p0.val * (star (v a)).val * T₁.val * (∑ k : Fin n, (e k).val) *
              T₂.val * (v b).val * p0.val := by rw [hsum_coe]
        _ = ∑ k : Fin n,
              p0.val * (star (v a)).val * T₁.val * (e k).val * T₂.val * (v b).val * p0.val := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    map_add' := fun T₁ T₂ ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
      rw [AddMemClass.coe_add, ContinuousLinearMap.piLpEntry_add]
      dsimp only [toFunM]
      simp only [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
      ext x; simp [compressOp_apply, mul_add, add_mul, map_add]
    map_smul' := fun c T ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
      change (ContinuousLinearMap.ofPiLpEntries _).piLpEntry i j =
        (c • ContinuousLinearMap.ofPiLpEntries _).piLpEntry i j
      rw [ContinuousLinearMap.piLpEntry_smul, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
        ContinuousLinearMap.piLpEntry_ofPiLpEntries]
      ext x; simp [compressOp_apply, map_smul]
    map_star' := fun T ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
      change (ContinuousLinearMap.ofPiLpEntries _).piLpEntry i j =
        (star (ContinuousLinearMap.ofPiLpEntries _)).piLpEntry i j
      rw [ContinuousLinearMap.piLpEntry_star, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
        ContinuousLinearMap.piLpEntry_ofPiLpEntries]
      have hst : (star (v i)).val * (star T).val * (v j).val =
          star ((star (v j)).val * T.val * (v i).val) := by
        simp only [StarMemClass.coe_star, star_mul, star_star, mul_assoc]
      rw [hst, compressOp_star hp0'] }⟩

end BasicCornerAndMatrix

section ZornCentralExhaustion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma central_proj_isCentral_of_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*}
    (z : ι → M) (hz : ∀ i, StarProjection.IsCentralStarProjection (z i)) :
    StarProjection.IsCentralStarProjection (projSupFamily z) := by
  refine ⟨isStarProjection_projSupFamily z, fun a ↦ Subtype.ext ?_⟩
  have hP_proj := isStarProjection_projSupFamily z
  have ha_comm : ∀ i, (z i : H →L[ℂ] H) * a.val = a.val * (z i : H →L[ℂ] H) :=
    fun i ↦ (congrArg Subtype.val ((hz i).mul_comm a)).symm
  let U : Submodule ℂ H :=
    (⨆ i, (z i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  have hinv : U ≤ U.comap a.val.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage a.val.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_ (hU_closed.preimage a.val.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change a.val ((z i : H →L[ℂ] H) y) ∈ U
    rw [← mul_apply_eq_comp, ← ha_comm i, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨a.val y, rfl⟩
  have hinv_star : U ≤ U.comap (star a).val.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage (star a).val.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_ (hU_closed.preimage (star a).val.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change (star a).val ((z i : H →L[ℂ] H) y) ∈ U
    have hsa_comm : (z i).val * (star a).val = (star a).val * (z i).val :=
      (congrArg Subtype.val ((hz i).mul_comm (star a))).symm
    rw [← mul_apply_eq_comp, ← hsa_comm, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨(star a).val y, rfl⟩
  have hP_eq : (projSupFamily z : H →L[ℂ] H) = U.starProjection := rfl
  have hPa : (projSupFamily z : H →L[ℂ] H) * a.val * (projSupFamily z : H →L[ℂ] H) =
      a.val * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : a.val (U.starProjection x) ∈ U := hinv hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have hPsa : (projSupFamily z : H →L[ℂ] H) * (star a).val * (projSupFamily z : H →L[ℂ] H) =
      (star a).val * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : (star a).val (U.starProjection x) ∈ U := hinv_star hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have haP : (projSupFamily z : H →L[ℂ] H) * a.val =
      (projSupFamily z : H →L[ℂ] H) * a.val * (projSupFamily z : H →L[ℂ] H) := by
    have hst := congrArg star hPsa
    have hPsa_eq : star (projSupFamily z : H →L[ℂ] H) = (projSupFamily z : H →L[ℂ] H) :=
      (isStarProjection_coe hP_proj).isSelfAdjoint.star_eq
    simpa [star_mul, hPsa_eq, mul_assoc] using hst.symm
  exact (haP.trans hPa).symm

private lemma isAFD_corner_of_eq {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p = q)
    (h : (cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)).IsAFD) :
    (cornerVonNeumannAlgebra M q.property (isStarProjection_coe hq)).IsAFD := by
  subst hpq; exact h

/-- **Zorn central exhaustion principle**: if every nonzero central corner of a separable von
Neumann algebra `M` contains a further nonzero AFD central corner, then `M` itself is AFD. -/
theorem isAFD_of_forall_corner_exists_central_isAFD [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hstep : ∀ z : M, z ≠ 0 → StarProjection.IsCentralStarProjection z →
      ∃ (w : M) (hw : StarProjection.IsCentralStarProjection w),
        w ≠ 0 ∧ StarProjection.ProjLe w z ∧
        (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw.isStarProjection)).IsAFD) :
    M.IsAFD := by
  classical
  let P : Set (Set M) := {S |
    (∀ z ∈ S, ∃ hz : StarProjection.IsCentralStarProjection z, z ≠ 0 ∧
      (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)).IsAFD) ∧
    S.Pairwise fun a b ↦ a * b = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h ha) hb hne) (fun h ↦ (hc hT₁).2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let supS : M := projSupFamily (fun x : S ↦ x.val)
  have hS_cent : ∀ x : S, StarProjection.IsCentralStarProjection x.val :=
    fun x ↦ (hSP.1 x.val x.property).choose
  have hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hS_cent x).isStarProjection
  have hsup_cent : StarProjection.IsCentralStarProjection supS :=
    central_proj_isCentral_of_projSupFamily (fun x : S ↦ x.val) hS_cent
  have hsup_eq_one : supS = 1 := by
    by_contra hne
    let rem : M := 1 - supS
    have hrem_cent : StarProjection.IsCentralStarProjection rem :=
      ⟨hsup_cent.isStarProjection.one_sub, fun a ↦ by
        rw [sub_mul, mul_sub, one_mul, mul_one, hsup_cent.mul_comm a]⟩
    have hrem_ne : rem ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    obtain ⟨w, hw_cent, hw_ne, hw_le, hw_afd⟩ := hstep rem hrem_ne hrem_cent
    have hw_orth : ∀ s ∈ S, w * s = 0 ∧ s * w = 0 := fun s hs ↦ by
      have hs_le : StarProjection.ProjLe s supS :=
        projLe_projSupFamily (fun x : S ↦ x.val) hS_proj ⟨s, hs⟩
      have hws : w * s = 0 := calc
        w * s = (w * rem) * s := by rw [hw_le.mul_eq]
        _ = w * ((1 - supS) * s) := mul_assoc w rem s
        _ = w * ((1 - supS) * (supS * s)) := by
            rw [hs_le.mul_eq_right (hS_proj ⟨s, hs⟩) hsup_cent.isStarProjection]
        _ = 0 := by
            rw [← mul_assoc (1 - supS), sub_mul, one_mul,
              hsup_cent.isStarProjection.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
      exact ⟨hws, (hw_cent.mul_comm s).trans hws⟩
    have hw_not_mem : w ∉ S := fun hwS ↦ hw_ne <| by
      have h1 := (hw_orth w hwS).1
      rwa [hw_cent.isStarProjection.isIdempotentElem.eq] at h1
    have hS'_mem : insert w S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro z (rfl | hz)
        · exact ⟨hw_cent, hw_ne, hw_afd⟩
        · exact hSP.1 z hz
      · intro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (hw_orth b hb).1
        · exact (hw_orth a ha).2
        · exact hSP.2 ha hb hab
    have hsub : insert w S ⊆ S := hSmax hS'_mem (Set.subset_insert w S)
    exact hw_not_mem (hsub (Set.mem_insert w S))
  have hS_cnt : S.Countable :=
    countable_orthog_projections_of_separableSpace
      (fun z hz ↦ ⟨(hSP.1 z hz).choose.isStarProjection, (hSP.1 z hz).choose_spec.1⟩) hSP.2
  have _ : Countable S := hS_cnt.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let z : ℕ → M := fun n ↦ if h : ∃ x : S, f x = n then h.choose.val else 0
  have hz_cent : ∀ n, StarProjection.IsCentralStarProjection (z n) := fun n ↦ by
    dsimp only [z]; split_ifs with h
    · exact hS_cent h.choose
    · exact ⟨IsStarProjection.zero M, fun a ↦ by simp⟩
  have hz_proj : ∀ n, IsStarProjection (z n) := fun n ↦ (hz_cent n).isStarProjection
  have hz_orth : Pairwise fun i j ↦ z i * z j = 0 := fun i j hij ↦ by
    dsimp only [z]
    split_ifs with hi hj
    · have hne : hi.choose ≠ hj.choose := fun heq ↦ hij <| by
        rw [← hi.choose_spec, ← hj.choose_spec, heq]
      exact hSP.2 hi.choose.property hj.choose.property (Subtype.coe_ne_coe.mpr hne)
    · simp
    · simp
    · simp
  have hz_afd : ∀ n,
      (cornerVonNeumannAlgebra M (z n).property (isStarProjection_coe (hz_proj n))).IsAFD :=
          fun n ↦ by
    by_cases h : ∃ x : S, f x = n
    · have hzn : h.choose.val = z n := by dsimp only [z]; split_ifs; rfl
      exact isAFD_corner_of_eq (hS_proj h.choose) (hz_proj n) hzn
        (hSP.1 h.choose.val h.choose.property).choose_spec.2
    · have hzn : (0 : M) = z n := by dsimp only [z]; split_ifs; rfl
      exact isAFD_corner_of_eq (.zero M) (hz_proj n) hzn (isAFD_corner_zero M)
  have hz_sup : projSupFamily z = 1 := by
    have h1 : StarProjection.ProjLe supS (projSupFamily z) := by
      refine projSupFamily_projLe hS_proj (isStarProjection_projSupFamily z) fun x ↦ ?_
      have hx_eq : z (f x) = x.val := by
        dsimp only [z]; split_ifs with hex
        · exact congrArg Subtype.val (hf hex.choose_spec)
        · exact absurd ⟨x, rfl⟩ hex
      rw [← hx_eq]
      exact projLe_projSupFamily z hz_proj (f x)
    have h2 : StarProjection.ProjLe (projSupFamily z) 1 := StarProjection.projLe_one_right _
    rw [hsup_eq_one] at h1
    exact (h1.antisymm (.one M) (isStarProjection_projSupFamily z) h2).symm
  exact isAFD_of_central_proj_partition z hz_proj
    (fun n ↦ mem_commutant_iff.mpr fun a ha ↦
      congrArg Subtype.val ((hz_cent n).mul_comm ⟨a, ha⟩))
    hz_orth hz_sup hz_afd

end ZornCentralExhaustion

section TypeIAFD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_mul_central {M : VonNeumannAlgebra H} {z p : M}
    (hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    IsStarProjection (z * p) :=
  ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc p z p, hz.mul_comm p, mul_assoc z p p,
      hp.isIdempotentElem.eq, ← mul_assoc, hz.isStarProjection.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, star_mul, hz.isStarProjection.isSelfAdjoint.star_eq,
      hp.isSelfAdjoint.star_eq, hz.mul_comm p]⟩

private lemma central_proj_mul_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*}
    {z : M} (hz : StarProjection.IsCentralStarProjection z) (p : ι → M)
    (hp : ∀ i, IsStarProjection (p i)) :
    z * projSupFamily p = projSupFamily (fun i ↦ z * p i) := by
  let P := projSupFamily p
  let Q := projSupFamily (fun i ↦ z * p i)
  have hP := isStarProjection_projSupFamily p
  have hQ := isStarProjection_projSupFamily (fun i ↦ z * p i)
  have hzP_proj : IsStarProjection (z * P) := isStarProjection_mul_central hz hP
  have hzp : ∀ i, IsStarProjection (z * p i) := fun i ↦ isStarProjection_mul_central hz (hp i)
  have hQ_le : StarProjection.ProjLe Q (z * P) := by
    refine projSupFamily_projLe hzp hzP_proj fun i ↦ ?_
    rw [StarProjection.projLe_iff]
    calc (z * p i) * (z * P)
        = (z * z) * (p i * P) := by rw [mul_assoc z (p i), ← mul_assoc (p i) z P,
            hz.mul_comm (p i), mul_assoc z (p i) P, ← mul_assoc]
      _ = z * p i := by rw [hz.isStarProjection.isIdempotentElem.eq,
          (projLe_projSupFamily p hp i).mul_eq]
  have hR_orth : P * (z * (1 - Q)) = 0 := by
    refine projSupFamily_mul_eq_zero hp (isStarProjection_mul_central hz hQ.one_sub) fun i ↦ ?_
    calc p i * (z * (1 - Q))
        = (z * p i) * (1 - Q) := by rw [← mul_assoc, hz.mul_comm (p i), mul_assoc]
      _ = (z * p i) - (z * p i) * Q := by rw [mul_sub, mul_one]
      _ = 0 := by rw [(projLe_projSupFamily (fun j ↦ z * p j) hzp i).mul_eq, sub_self]
  have hzP_le : StarProjection.ProjLe (z * P) Q := by
    rw [StarProjection.projLe_iff]
    have h0 : z * P * (1 - Q) = 0 := by
      rw [← hz.mul_comm P, mul_assoc]
      exact hR_orth
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  exact hzP_le.antisymm hzP_proj hQ hQ_le

private noncomputable def centralProjStarAlgHom (M : VonNeumannAlgebra H) {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    M →⋆ₐ[ℂ] cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection) where
  toFun a := ⟨compressOp z.val a.val,
    compressOp_mem_cornerVonNeumannAlgebra z.property
        (isStarProjection_coe hz.isStarProjection) a.property⟩
  map_one' := Subtype.ext (compressOp_one (isStarProjection_coe hz.isStarProjection))
  map_mul' a b := Subtype.ext
    (compressOp_mul_of_comm (isStarProjection_coe hz.isStarProjection)
      (congrArg Subtype.val (hz.mul_comm a).symm) (congrArg Subtype.val (hz.mul_comm b).symm))
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [compressOp_apply]
  map_add' a b := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [compressOp_apply, map_add]
  commutes' c := Subtype.ext <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x
    simp [compressOp_apply, ← compressOp_one (isStarProjection_coe hz.isStarProjection)]
  map_star' a := Subtype.ext (compressOp_star (isStarProjection_coe hz.isStarProjection))

private lemma centralProjStarAlgHom_projSupFamily {M : VonNeumannAlgebra H} {z : M}
    (hz : StarProjection.IsCentralStarProjection z) {ι : Type*} (q : ι → M)
    (hq : ∀ i, IsStarProjection (q i)) (hqz : ∀ i, StarProjection.ProjLe (q i) z) :
    centralProjStarAlgHom M hz (projSupFamily q) =
      projSupFamily (fun i ↦ centralProjStarAlgHom M hz (q i)) := by
  let φ := centralProjStarAlgHom M hz
  have hP := isStarProjection_projSupFamily q
  have hφq : ∀ i, IsStarProjection (φ (q i)) := fun i ↦ (hq i).map φ
  have hQ := isStarProjection_projSupFamily (fun i ↦ φ (q i))
  have hle1 :
      StarProjection.ProjLe (projSupFamily (fun i ↦ φ (q i))) (φ (projSupFamily q)) := by
    refine projSupFamily_projLe hφq (hP.map φ) fun i ↦ ?_
    rw [StarProjection.projLe_iff, ← map_mul, (projLe_projSupFamily q hq i).mul_eq]
  have hPz : StarProjection.ProjLe (projSupFamily q) z :=
    projSupFamily_projLe hq hz.isStarProjection hqz
  have hq_le_lift : ∀ i, StarProjection.ProjLe (q i)
      (⟨liftCornerOp z.val (projSupFamily (fun i ↦ φ (q i))).val,
        (projSupFamily (fun i ↦ φ (q i))).property⟩ : M) := fun i ↦ by
    have hi := projLe_projSupFamily (fun j ↦ φ (q j)) hφq i
    have hi_coe := congrArg (fun x : cornerVonNeumannAlgebra M z.property
      (isStarProjection_coe hz.isStarProjection) ↦ liftCornerOp z.val x.val) hi.mul_eq
    rw [MulMemClass.coe_mul, liftCornerOp_mul] at hi_coe
    have hqi_lift : liftCornerOp z.val (φ (q i)).val = (q i).val := by
      change liftCornerOp z.val (compressOp z.val (q i).val) = (q i).val
      rw [liftCornerOp_compressOp (isStarProjection_coe hz.isStarProjection)]
      have h1 := congrArg Subtype.val ((hqz i).mul_eq_right (hq i) hz.isStarProjection)
      have h2 := congrArg Subtype.val (hqz i).mul_eq
      change z.val * (q i).val = (q i).val at h1
      change (q i).val * z.val = (q i).val at h2
      rw [h1, h2]
    rw [hqi_lift] at hi_coe
    rw [StarProjection.projLe_iff]
    exact Subtype.ext hi_coe
  have hlift_proj : IsStarProjection
      (⟨liftCornerOp z.val (projSupFamily (fun i ↦ φ (q i))).val,
        (projSupFamily (fun i ↦ φ (q i))).property⟩ : M) :=
    ⟨Subtype.ext (by
      change liftCornerOp z.val _ * liftCornerOp z.val _ = liftCornerOp z.val _
      rw [← liftCornerOp_mul, ← MulMemClass.coe_mul, hQ.isIdempotentElem.eq]),
     Subtype.ext (by
      change star (liftCornerOp z.val _) = liftCornerOp z.val _
      rw [← liftCornerOp_star, ← StarMemClass.coe_star, hQ.isSelfAdjoint.star_eq])⟩
  have hP_le_lift := projSupFamily_projLe hq hlift_proj hq_le_lift
  have hle2 :
      StarProjection.ProjLe (φ (projSupFamily q)) (projSupFamily (fun i ↦ φ (q i))) := by
    rw [StarProjection.projLe_iff]
    have hmul := hP_le_lift.mul_eq
    have hlift_P : liftCornerOp z.val (φ (projSupFamily q)).val = (projSupFamily q).val := by
      change liftCornerOp z.val (compressOp z.val (projSupFamily q).val) = (projSupFamily q).val
      rw [liftCornerOp_compressOp (isStarProjection_coe hz.isStarProjection)]
      have h1 := congrArg Subtype.val (hPz.mul_eq_right hP hz.isStarProjection)
      have h2 := congrArg Subtype.val hPz.mul_eq
      change z.val * (projSupFamily q).val = (projSupFamily q).val at h1
      change (projSupFamily q).val * z.val = (projSupFamily q).val at h2
      rw [h1, h2]
    apply Subtype.ext
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    rw [MulMemClass.coe_mul, liftCornerOp_mul, hlift_P]
    exact congrArg Subtype.val hmul
  exact hle2.antisymm (hP.map φ) hQ hle1

private lemma starAlgHom_murrayVonNeumannEquiv {A B : Type*} [Ring A] [Ring B] [StarRing A]
    [StarRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {p q : A}
    (h : StarProjection.MurrayVonNeumannEquiv p q) :
    StarProjection.MurrayVonNeumannEquiv (φ p) (φ q) := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨φ v, by rw [← map_star, ← map_mul], by rw [← map_star, ← map_mul]⟩

private lemma starAlgHom_murrayVonNeumannSubequiv {A B : Type*} [Ring A] [Ring B] [StarRing A]
    [StarRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {p q : A}
    (h : StarProjection.MurrayVonNeumannSubequiv p q) :
    StarProjection.MurrayVonNeumannSubequiv (φ p) (φ q) := by
  obtain ⟨r, hr, hrq, hpr⟩ := h
  refine ⟨φ r, hr.map φ, ?_, starAlgHom_murrayVonNeumannEquiv φ hpr⟩
  rw [StarProjection.projLe_iff, ← map_mul, hrq.mul_eq]

lemma isAFD_of_infinite_equiv_family [SeparableSpace H] {M : VonNeumannAlgebra H}
    {q : ℕ → M} (hq : ∀ n, IsStarProjection (q n))
    (horth : ∀ i j, i ≠ j → q i * q j = 0)
    (heq : ∀ n, StarProjection.MurrayVonNeumannEquiv (q n) (q 0))
    {rem : M} (hrem : IsStarProjection rem) (hrem_orth : ∀ n, rem * q n = 0)
    (hsum_one : rem + projSupFamily q = 1)
    (hrem_sub : StarProjection.MurrayVonNeumannSubequiv rem (q 0))
    (hq0_afd : (cornerVonNeumannAlgebra M (q 0).property (isStarProjection_coe (hq 0))).IsAFD) :
    M.IsAFD := by
  let P : M := projSupFamily q
  have hP : IsStarProjection P := isStarProjection_projSupFamily q
  let qEven : ℕ → M := fun n ↦ q (2 * n)
  let qOdd : ℕ → M := fun n ↦ q (2 * n + 1)
  have hqEven : ∀ n, IsStarProjection (qEven n) := fun n ↦ hq (2 * n)
  have hqOdd : ∀ n, IsStarProjection (qOdd n) := fun n ↦ hq (2 * n + 1)
  have horthEven : ∀ i j, i ≠ j → qEven i * qEven j = 0 := fun i j hij ↦
    horth (2 * i) (2 * j) (by omega)
  have horthOdd : ∀ i j, i ≠ j → qOdd i * qOdd j = 0 := fun i j hij ↦
    horth (2 * i + 1) (2 * j + 1) (by omega)
  let PEven := projSupFamily qEven
  let POdd := projSupFamily qOdd
  have hPEven : IsStarProjection PEven := isStarProjection_projSupFamily qEven
  have hPOdd : IsStarProjection POdd := isStarProjection_projSupFamily qOdd
  have hEO_orth : PEven * POdd = 0 := by
    refine projSupFamily_mul_eq_zero hqEven hPOdd fun i ↦ ?_
    exact StarProjection.mul_eq_zero_symm_of_isStarProjection hPOdd (hqEven i)
      (projSupFamily_mul_eq_zero hqOdd (hqEven i) fun j ↦ horth (2 * j + 1) (2 * i) (by omega))
  have hPEven_le_P : StarProjection.ProjLe PEven P :=
    projSupFamily_projLe hqEven hP fun k ↦ projLe_projSupFamily q hq (2 * k)
  have hPOdd_le_P : StarProjection.ProjLe POdd P :=
    projSupFamily_projLe hqOdd hP fun k ↦ projLe_projSupFamily q hq (2 * k + 1)
  have hsum_proj : IsStarProjection (PEven + POdd) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, add_mul, mul_add, mul_add, hPEven.isIdempotentElem.eq,
        hPOdd.isIdempotentElem.eq, hEO_orth,
        StarProjection.mul_eq_zero_symm_of_isStarProjection hPEven hPOdd hEO_orth,
        add_zero, zero_add]
    · rw [IsSelfAdjoint, star_add, hPEven.isSelfAdjoint.star_eq, hPOdd.isSelfAdjoint.star_eq]
  have hP_eq_add : P = PEven + POdd := by
    have hPEven_add : StarProjection.ProjLe PEven (PEven + POdd) := by
      rw [StarProjection.projLe_iff, mul_add, hPEven.isIdempotentElem.eq, hEO_orth, add_zero]
    have hPOdd_add : StarProjection.ProjLe POdd (PEven + POdd) := by
      rw [StarProjection.projLe_iff, mul_add,
        StarProjection.mul_eq_zero_symm_of_isStarProjection hPEven hPOdd hEO_orth,
        zero_add, hPOdd.isIdempotentElem.eq]
    have hle1 : StarProjection.ProjLe P (PEven + POdd) := by
      refine projSupFamily_projLe hq hsum_proj fun n ↦ ?_
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by omega
        rw [h2k]
        exact (projLe_projSupFamily qEven hqEven k).trans hPEven_add
      · exact (projLe_projSupFamily qOdd hqOdd k).trans hPOdd_add
    have hle2 : StarProjection.ProjLe (PEven + POdd) P := by
      rw [StarProjection.projLe_iff, add_mul, hPEven_le_P.mul_eq, hPOdd_le_P.mul_eq]
    exact hle1.antisymm hP hsum_proj hle2
  have hP_sub_PEven : StarProjection.MurrayVonNeumannSubequiv P PEven :=
    (murrayVonNeumannEquiv_projSupFamily hq hqEven horth horthEven fun n ↦
      (heq n).trans (hq n) (hq 0) (hqEven n) (heq (2 * n)).symm).murrayVonNeumannSubequiv hPEven
  have hrem_sub_POdd : StarProjection.MurrayVonNeumannSubequiv rem POdd :=
    (hrem_sub.trans hrem (hq 0) ((heq 1).symm.murrayVonNeumannSubequiv (hq 1))).trans hrem
      (hqOdd 0) ((projLe_projSupFamily qOdd hqOdd 0).murrayVonNeumannSubequiv (hqOdd 0))
  have hPrem_orth : P * rem = 0 :=
    projSupFamily_mul_eq_zero hq hrem fun n ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection hrem (hq n) (hrem_orth n)
  have h1_sub_P : StarProjection.MurrayVonNeumannSubequiv 1 P := by
    have h := hP_sub_PEven.add hP hrem hPEven hPOdd hPrem_orth hEO_orth hrem_sub_POdd
    rw [add_comm P rem, hsum_one, ← hP_eq_add] at h
    exact h
  have hP_eq_1 : StarProjection.MurrayVonNeumannEquiv P 1 :=
    (murrayVonNeumannEquiv_one_of_murrayVonNeumannSubequiv hP h1_sub_P).symm
  obtain ⟨e0, proj, iso, he0, heq0, hcol⟩ :=
    exists_isColumnPartition_of_projSupFamily_equiv_one (hq 0) hq horth
      (fun n ↦ (heq n).symm) hP_eq_1
  have _ : SeparableSpace (Hlp (cornerSubspace (proj 0).val)) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨φ⟩ := starAlgEquiv_lpMatrixVNA_corner M proj iso
    hcol.isStarProjection_proj (fun _ _ hij ↦ hcol.orthog_proj hij) hcol.hasSum_proj
    hcol.star_iso_mul_self hcol.iso_mul_star_self
  have h0_eq : StarProjection.MurrayVonNeumannEquiv (q 0) (proj 0) := by
    rwa [← hcol.proj_zero] at heq0
  obtain ⟨v, hv_init, hv_fin⟩ := h0_eq
  have _ : SeparableSpace (cornerSubspace (q 0).val) := separableSpace_cornerSubspace (q 0).val
  have _ : SeparableSpace (cornerSubspace (proj 0).val) :=
      separableSpace_cornerSubspace (proj 0).val
  have hq0_proj0 : Nonempty
      (cornerVonNeumannAlgebra M (q 0).property (isStarProjection_coe (hq 0)) ≃⋆ₐ[ℂ]
        cornerVonNeumannAlgebra M (proj 0).property
          (isStarProjection_coe (hcol.isStarProjection_proj 0))) := by
    have hpi : IsStarPartialIsometry v :=
      isPartialIsometry_of_isStarProjection_star_mul_self (hv_init ▸ hq 0)
    have hvq : v * q 0 = v := by rw [← hv_init, ← mul_assoc, hpi.mul_star_mul_self]
    have hqv : q 0 * star v = star v := by
      simpa [star_mul, (hq 0).isSelfAdjoint.star_eq] using congrArg star hvq
    have hpv : proj 0 * v = v := by rw [← hv_fin, hpi.mul_star_mul_self]
    have hvp : star v * proj 0 = star v := by
      simpa [star_mul, (hcol.isStarProjection_proj 0).isSelfAdjoint.star_eq] using congrArg star hpv
    have hq0' := isStarProjection_coe (hq 0)
    have hp0' := isStarProjection_coe (hcol.isStarProjection_proj 0)
    refine ⟨{
      toFun := fun x ↦ ⟨compressOp (proj 0).val (v.val * liftCornerOp (q 0).val x.val *
          (star v).val),
        compressOp_mem_cornerVonNeumannAlgebra (proj 0).property hp0'
          (M.mul_mem (M.mul_mem v.property x.property) (star v).property)⟩
      invFun := fun y ↦ ⟨compressOp (q 0).val ((star v).val * liftCornerOp
          (proj 0).val y.val * v.val),
        compressOp_mem_cornerVonNeumannAlgebra (q 0).property hq0'
          (M.mul_mem (M.mul_mem (star v).property y.property) v.property)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        apply Function.LeftInverse.injective (compressOp_liftCornerOp (q 0).val)
        rw [liftCornerOp_compressOp hq0', liftCornerOp_compressOp hp0']
        have h1 : (star v).val * (proj 0).val = (star v).val := congrArg Subtype.val hvp
        have h2 : (proj 0).val * v.val = v.val := congrArg Subtype.val hpv
        have h3 : (star v).val * v.val = (q 0).val := congrArg Subtype.val hv_init
        have hm := mul_liftCornerOp_eq hq0' x.val
        calc (q 0).val * ((star v).val * ((proj 0).val * (v.val * liftCornerOp (q 0).val x.val *
            (star v).val) *
              (proj 0).val) * v.val) * (q 0).val
            = (q 0).val * (((star v).val * (proj 0).val) * v.val * liftCornerOp (q 0).val x.val *
                ((star v).val * ((proj 0).val * v.val))) * (q 0).val := by simp only [mul_assoc]
          _ = ((q 0).val * (q 0).val) * liftCornerOp (q 0).val x.val * ((q 0).val * (q 0).val) := by
              rw [h1, h2, h3]; simp only [mul_assoc]
          _ = liftCornerOp (q 0).val x.val := by
              rw [hq0'.isIdempotentElem.eq, hm.1, hm.2]
      right_inv := fun y ↦ Subtype.ext <| by
        apply Function.LeftInverse.injective (compressOp_liftCornerOp (proj 0).val)
        rw [liftCornerOp_compressOp hp0', liftCornerOp_compressOp hq0']
        have h1 : v.val * (q 0).val = v.val := congrArg Subtype.val hvq
        have h2 : (q 0).val * (star v).val = (star v).val := congrArg Subtype.val hqv
        have h3 : v.val * (star v).val = (proj 0).val := congrArg Subtype.val hv_fin
        have hm := mul_liftCornerOp_eq hp0' y.val
        calc (proj 0).val * (v.val * ((q 0).val * ((star v).val * liftCornerOp
            (proj 0).val y.val * v.val) *
              (q 0).val) * (star v).val) * (proj 0).val
            = (proj 0).val * ((v.val * (q 0).val) * (star v).val * liftCornerOp (proj 0).val y.val *
                (v.val * ((q 0).val * (star v).val))) * (proj 0).val := by simp only [mul_assoc]
          _ = ((proj 0).val * (proj 0).val) * liftCornerOp (proj 0).val y.val *
                ((proj 0).val * (proj 0).val) := by
              rw [h1, h2, h3]; simp only [mul_assoc]
          _ = liftCornerOp (proj 0).val y.val := by
              rw [hp0'.isIdempotentElem.eq, hm.1, hm.2]
      map_mul' := fun x₁ x₂ ↦ Subtype.ext <| by
        change compressOp (proj 0).val (v.val * liftCornerOp (q 0).val (x₁ * x₂).val *
            (star v).val) =
          compressOp (proj 0).val (v.val * liftCornerOp (q 0).val x₁.val * (star v).val) *
            compressOp (proj 0).val (v.val * liftCornerOp (q 0).val x₂.val * (star v).val)
        apply Function.LeftInverse.injective (compressOp_liftCornerOp (proj 0).val)
        rw [liftCornerOp_mul, liftCornerOp_compressOp hp0',
          liftCornerOp_compressOp hp0', liftCornerOp_compressOp hp0']
        have h1 : (star v).val * (proj 0).val = (star v).val := congrArg Subtype.val hvp
        have h3 : (star v).val * v.val = (q 0).val := congrArg Subtype.val hv_init
        have hsv : (star v).val * (proj 0).val * v.val = (q 0).val := by rw [h1, h3]
        have hm1 := mul_liftCornerOp_eq hq0' x₁.val
        calc (proj 0).val * (v.val * liftCornerOp (q 0).val (x₁ * x₂).val * (star v).val) *
            (proj 0).val
            = (proj 0).val * (v.val * (liftCornerOp (q 0).val x₁.val * (q 0).val *
                liftCornerOp (q 0).val x₂.val) * (star v).val) * (proj 0).val := by
              rw [MulMemClass.coe_mul, liftCornerOp_mul, hm1.2]
          _ = (proj 0).val * (v.val * (liftCornerOp (q 0).val x₁.val * ((star v).val *
              (proj 0).val * v.val) *
                liftCornerOp (q 0).val x₂.val) * (star v).val) * (proj 0).val := by rw [hsv]
          _ = (proj 0).val * (v.val * (liftCornerOp (q 0).val x₁.val *
                ((star v).val * ((proj 0).val * (proj 0).val) * v.val) * liftCornerOp
                    (q 0).val x₂.val) *
                (star v).val) * (proj 0).val := by rw [hp0'.isIdempotentElem.eq]
          _ = ((proj 0).val * (v.val * liftCornerOp (q 0).val x₁.val * (star v).val) *
              (proj 0).val) *
                ((proj 0).val * (v.val * liftCornerOp (q 0).val x₂.val * (star v).val) *
                    (proj 0).val) := by
              simp only [mul_assoc]
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
        ext ξ; simp [compressOp_apply, liftCornerOp_add, mul_add, add_mul, map_add]
      map_smul' := fun c x ↦ Subtype.ext <| by
        ext η
        simp [compressOp_apply, liftCornerOp_smul, map_smul]
      map_star' := fun x ↦ Subtype.ext <| by
        change compressOp (proj 0).val (v.val * liftCornerOp (q 0).val (star x).val *
            (star v).val) =
          star (compressOp (proj 0).val (v.val * liftCornerOp (q 0).val x.val * (star v).val))
        apply Function.LeftInverse.injective (compressOp_liftCornerOp (proj 0).val)
        rw [liftCornerOp_star, liftCornerOp_compressOp hp0', liftCornerOp_compressOp hp0']
        simp only [StarMemClass.coe_star, liftCornerOp_star, star_mul,
          hp0'.isSelfAdjoint.star_eq, star_star, mul_assoc] }⟩
  obtain ⟨θ⟩ := hq0_proj0
  exact ((hq0_afd.of_starAlgEquiv θ).lpMatrixVNA).of_starAlgEquiv φ.symm

private lemma isAFD_of_finite_abelian_partition [SeparableSpace H] {M : VonNeumannAlgebra H}
    {k : ℕ} (hk : 0 < k) (f : Fin k → M) (hf_proj : ∀ i, IsStarProjection (f i))
    (hf_orth : ∀ i j, i ≠ j → f i * f j = 0) (hf_sum : ∑ i : Fin k, f i = 1)
    (hf_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv (f i) (f ⟨0, hk⟩))
    (hf0_ab : StarProjection.IsAbelianProjection (f ⟨0, hk⟩)) : M.IsAFD := by
  have hv_ex : ∀ i : Fin k, ∃ v : M,
      star v * v = f ⟨0, hk⟩ ∧ v * star v = f i := fun i ↦ (hf_eq i).symm
  choose v hv_init hv_fin using hv_ex
  obtain ⟨θ⟩ := starAlgEquiv_matrixVNA_corner M hk f v hf_proj hf_orth hf_sum hv_init hv_fin
  have _ : SeparableSpace (cornerSubspace (f ⟨0, hk⟩).val) :=
    separableSpace_cornerSubspace (f ⟨0, hk⟩).val
  have hf0_afd : (cornerVonNeumannAlgebra M (f ⟨0, hk⟩).property
      (isStarProjection_coe (hf_proj ⟨0, hk⟩))).IsAFD :=
    IsAFD.of_isAbelian (isAbelian_cornerVonNeumannAlgebra hf0_ab)
  exact (hf0_afd.matrixVNA k).of_starAlgEquiv θ.symm

private lemma isAFD_corner_of_finite_abelian_cover [SeparableSpace H] {M : VonNeumannAlgebra H}
    {k : ℕ} (hk_pos : 0 < k) {q₀ c₀ rem w' : M}
    (hq₀ : StarProjection.IsAbelianProjection q₀)
    (_hc₀ : StarProjection.IsCentralStarProjection c₀)
    (hw'_cent : StarProjection.IsCentralStarProjection w') (hw'_le : StarProjection.ProjLe w' c₀)
    (hw'_rem : w' * rem = 0) (e : Fin k → M) (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv (e i) q₀)
    (hc₀_eq : rem + ∑ i : Fin k, e i = c₀) :
    (cornerVonNeumannAlgebra M w'.property
        (isStarProjection_coe hw'_cent.isStarProjection)).IsAFD := by
  have _ : SeparableSpace (cornerSubspace w'.val) := separableSpace_cornerSubspace w'.val
  let Mw' := cornerVonNeumannAlgebra M w'.property (isStarProjection_coe hw'_cent.isStarProjection)
  let φ' := centralProjStarAlgHom M hw'_cent
  let f : Fin k → Mw' := fun i ↦ φ' (e i)
  have hf_proj : ∀ i, IsStarProjection (f i) := fun i ↦ (he_proj i).map φ'
  have hf_orth : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij ↦ by
    dsimp only [f]
    rw [← map_mul, he_orth i j hij, map_zero]
  have hw'_sum : w' = ∑ i : Fin k, w' * e i := by
    calc w' = w' * c₀ := (hw'_le.mul_eq).symm
      _ = w' * (rem + ∑ i : Fin k, e i) := by rw [hc₀_eq]
      _ = w' * rem + w' * ∑ i : Fin k, e i := mul_add _ _ _
      _ = ∑ i : Fin k, w' * e i := by rw [hw'_rem, zero_add, Finset.mul_sum]
  have hf_sum : ∑ i : Fin k, f i = 1 := by
    have hw'_proj := hw'_cent.isStarProjection
    have h1 : φ' w' = 1 := Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp w'.val)
      rw [OneMemClass.coe_one, liftCornerOp_one (isStarProjection_coe hw'_proj)]
      change liftCornerOp w'.val (compressOp w'.val w'.val) = w'.val
      rw [liftCornerOp_compressOp (isStarProjection_coe hw'_proj)]
      have hww := congrArg Subtype.val hw'_proj.isIdempotentElem.eq
      change w'.val * w'.val = w'.val at hww
      rw [hww, hww]
    have h2 : ∀ i, φ' (w' * e i) = f i := fun i ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp w'.val)
      change liftCornerOp w'.val (compressOp w'.val (w'.val * (e i).val)) =
        liftCornerOp w'.val (compressOp w'.val (e i).val)
      rw [liftCornerOp_compressOp (isStarProjection_coe hw'_proj),
        liftCornerOp_compressOp (isStarProjection_coe hw'_proj)]
      have hww := congrArg Subtype.val hw'_proj.isIdempotentElem.eq
      change w'.val * w'.val = w'.val at hww
      rw [← mul_assoc w'.val w'.val, hww]
    have hsum_w : φ' w' = ∑ i : Fin k, φ' (w' * e i) := by
      calc φ' w' = φ' (∑ i : Fin k, w' * e i) := congrArg φ' hw'_sum
        _ = ∑ i : Fin k, φ' (w' * e i) := map_sum φ' _ _
    rw [← h1, hsum_w]
    exact Finset.sum_congr rfl fun i _ ↦ (h2 i).symm
  have hf_eq : ∀ i : Fin k,
      StarProjection.MurrayVonNeumannEquiv (f i) (f ⟨0, hk_pos⟩) := fun i ↦ by
    have h1 := starAlgHom_murrayVonNeumannEquiv φ' (he_eq i)
    have h0 := starAlgHom_murrayVonNeumannEquiv φ' (he_eq ⟨0, hk_pos⟩)
    exact h1.trans (hf_proj i) (hq₀.isStarProjection.map φ') (hf_proj ⟨0, hk_pos⟩) h0.symm
  have hf0_ab : StarProjection.IsAbelianProjection (f ⟨0, hk_pos⟩) := by
    have he0_ab : StarProjection.IsAbelianProjection (e ⟨0, hk_pos⟩) :=
      isAbelianProjection_of_murrayVonNeumannEquiv hq₀
        (he_proj ⟨0, hk_pos⟩) (he_eq ⟨0, hk_pos⟩)
    refine ⟨hf_proj ⟨0, hk_pos⟩, fun a b ↦ ?_⟩
    let liftA : Mw' → M := fun x ↦ ⟨liftCornerOp w'.val x.val, x.property⟩
    have ha' : a = φ' (liftA a) := Subtype.ext <| by
      change a.val = compressOp w'.val (liftCornerOp w'.val a.val)
      rw [compressOp_liftCornerOp]
    have hb' : b = φ' (liftA b) := Subtype.ext <| by
      change b.val = compressOp w'.val (liftCornerOp w'.val b.val)
      rw [compressOp_liftCornerOp]
    rw [ha', hb']
    dsimp only [f]
    simp only [← map_mul]
    exact congrArg φ' (he0_ab.corner_mul_comm (liftA a) (liftA b))
  exact isAFD_of_finite_abelian_partition hk_pos f hf_proj hf_orth hf_sum hf_eq hf0_ab

private lemma isAFD_of_finite_snoc_abstract {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]
    {M : VonNeumannAlgebra H} {Mw : VonNeumannAlgebra K} (φ : M →⋆ₐ[ℂ] Mw)
    {k : ℕ} (hk_pos : 0 < k) {q₀ c₀ rem w : M}
    (hq₀_proj : IsStarProjection q₀) (hφ_c0 : φ c₀ = 1)
    (hφ_w_mul : ∀ a : M, φ (w * a) = φ a)
    (hq0_ab_w : StarProjection.IsAbelianProjection (φ q₀))
    (hrem_proj : IsStarProjection rem)
    (hrem_eq : StarProjection.MurrayVonNeumannEquiv (w * rem) (w * q₀))
    (e : Fin k → M) (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0) (hrem_orth : ∀ i, rem * e i = 0)
    (he_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv (e i) q₀)
    (hc₀_eq : rem + ∑ i : Fin k, e i = c₀) : Mw.IsAFD := by
  let f : Fin (k + 1) → Mw := Fin.snoc (fun i ↦ φ (e i)) (φ rem)
  have hf_proj : ∀ i, IsStarProjection (f i) := Fin.lastCases
    (by simpa [f] using hrem_proj.map φ) (fun j ↦ by simpa [f] using (he_proj j).map φ)
  have hf_orth : ∀ i j, i ≠ j → f i * f j = 0 := by
    refine Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun j _ ↦ ?_)
      (fun i ↦ Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_))
    · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
      rw [← map_mul, hrem_orth j, map_zero]
    · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
      have h0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hrem_proj
        (he_proj i) (hrem_orth i)
      rw [← map_mul, h0, map_zero]
    · simp only [f, Fin.snoc_castSucc]
      rw [← map_mul, he_orth i j (fun h ↦ hij (congrArg Fin.castSucc h)), map_zero]
  have hf_sum : ∑ i : Fin (k + 1), f i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_comm, ← hφ_c0, ← hc₀_eq, map_add, map_sum]
  have hf_eq : ∀ i : Fin (k + 1),
      StarProjection.MurrayVonNeumannEquiv (f i) (f ⟨0, Nat.succ_pos k⟩) := by
    have h0_eq :
        StarProjection.MurrayVonNeumannEquiv (f ⟨0, Nat.succ_pos k⟩) (φ q₀) := by
      have hcast : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = Fin.castSucc ⟨0, hk_pos⟩ := rfl
      simp only [f, hcast, Fin.snoc_castSucc]
      exact starAlgHom_murrayVonNeumannEquiv φ (he_eq ⟨0, hk_pos⟩)
    refine Fin.lastCases ?_ (fun j ↦ ?_)
    · simp only [f, Fin.snoc_last]
      have hrem_phi : StarProjection.MurrayVonNeumannEquiv (φ rem) (φ q₀) := by
        rw [← hφ_w_mul rem, ← hφ_w_mul q₀]
        exact starAlgHom_murrayVonNeumannEquiv φ hrem_eq
      exact hrem_phi.trans (hrem_proj.map φ) (hq₀_proj.map φ)
        (hf_proj ⟨0, Nat.succ_pos k⟩) h0_eq.symm
    · simp only [f, Fin.snoc_castSucc]
      have hj := starAlgHom_murrayVonNeumannEquiv φ (he_eq j)
      exact hj.trans ((he_proj j).map φ) (hq₀_proj.map φ)
        (hf_proj ⟨0, Nat.succ_pos k⟩) h0_eq.symm
  have hf0_ab : StarProjection.IsAbelianProjection (f ⟨0, Nat.succ_pos k⟩) := by
    have h0_eq :
        StarProjection.MurrayVonNeumannEquiv (f ⟨0, Nat.succ_pos k⟩) (φ q₀) := by
      have hcast : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = Fin.castSucc ⟨0, hk_pos⟩ := rfl
      simp only [f, hcast, Fin.snoc_castSucc]
      exact starAlgHom_murrayVonNeumannEquiv φ (he_eq ⟨0, hk_pos⟩)
    exact isAbelianProjection_of_murrayVonNeumannEquiv hq0_ab_w
      (hf_proj ⟨0, Nat.succ_pos k⟩) h0_eq
  exact isAFD_of_finite_abelian_partition (Nat.succ_pos k) f hf_proj hf_orth hf_sum hf_eq hf0_ab

private lemma isAFD_corner_of_finite_abelian_cover_snoc [SeparableSpace H] {M : VonNeumannAlgebra H}
    {k : ℕ} (hk_pos : 0 < k) {q₀ c₀ rem w : M}
    (hq₀ : StarProjection.IsAbelianProjection q₀)
    (hc₀ : StarProjection.IsCentralStarProjection c₀)
    (hw_cent : StarProjection.IsCentralStarProjection w) (hw_le : StarProjection.ProjLe w c₀)
    (hrem_proj : IsStarProjection rem)
    (hrem_eq : StarProjection.MurrayVonNeumannEquiv (w * rem) (w * q₀))
    (e : Fin k → M) (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (hrem_orth : ∀ i, rem * e i = 0)
    (he_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv (e i) q₀)
    (hc₀_eq : rem + ∑ i : Fin k, e i = c₀) :
    (cornerVonNeumannAlgebra M w.property
        (isStarProjection_coe hw_cent.isStarProjection)).IsAFD := by
  have _ : SeparableSpace (cornerSubspace w.val) := separableSpace_cornerSubspace w.val
  let Mw := cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_cent.isStarProjection)
  let φ := centralProjStarAlgHom M hw_cent
  have hw_proj := hw_cent.isStarProjection
  have hφ_c0 : φ c₀ = 1 := Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
    rw [OneMemClass.coe_one, liftCornerOp_one (isStarProjection_coe hw_proj)]
    change liftCornerOp w.val (compressOp w.val c₀.val) = w.val
    rw [liftCornerOp_compressOp (isStarProjection_coe hw_proj)]
    have h1 := congrArg Subtype.val (hw_le.mul_eq_right hw_proj hc₀.isStarProjection)
    change c₀.val * w.val = w.val at h1
    rw [mul_assoc, h1]
    exact congrArg Subtype.val hw_proj.isIdempotentElem.eq
  have hφ_w_mul : ∀ a : M, φ (w * a) = φ a := fun a ↦ Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
    change liftCornerOp w.val (compressOp w.val (w.val * a.val)) =
      liftCornerOp w.val (compressOp w.val a.val)
    rw [liftCornerOp_compressOp (isStarProjection_coe hw_proj),
      liftCornerOp_compressOp (isStarProjection_coe hw_proj)]
    have hww : w.val * w.val = w.val := congrArg Subtype.val hw_proj.isIdempotentElem.eq
    rw [← mul_assoc w.val w.val, hww]
  have hq0_ab_w : StarProjection.IsAbelianProjection (φ q₀) := by
    have hq0_ab' : StarProjection.IsAbelianProjection (w * q₀) := by
      refine isAbelianProjection_of_projLe hq₀ ⟨by
          rw [IsIdempotentElem, mul_assoc, ← mul_assoc q₀ w q₀, hw_cent.mul_comm q₀,
            mul_assoc w q₀ q₀, hq₀.isStarProjection.isIdempotentElem.eq, ← mul_assoc,
            hw_proj.isIdempotentElem.eq],
        by rw [IsSelfAdjoint, star_mul, hw_proj.isSelfAdjoint.star_eq,
          hq₀.isStarProjection.isSelfAdjoint.star_eq, hw_cent.mul_comm q₀]⟩ ?_
      rw [StarProjection.projLe_iff, mul_assoc, hq₀.isStarProjection.isIdempotentElem.eq]
    rw [← hφ_w_mul q₀]
    refine ⟨hq0_ab'.isStarProjection.map φ, fun a b ↦ ?_⟩
    let liftA : Mw → M := fun x ↦ ⟨liftCornerOp w.val x.val, x.property⟩
    have ha' : a = φ (liftA a) := Subtype.ext <| by
      change a.val = compressOp w.val (liftCornerOp w.val a.val)
      rw [compressOp_liftCornerOp]
    have hb' : b = φ (liftA b) := Subtype.ext <| by
      change b.val = compressOp w.val (liftCornerOp w.val b.val)
      rw [compressOp_liftCornerOp]
    have hmul : ∀ x y : M, φ (x * y) = φ x * φ y := φ.map_mul'
    rw [ha', hb']
    simp only [← hmul]
    exact congrArg φ (hq0_ab'.corner_mul_comm (liftA a) (liftA b))
  exact isAFD_of_finite_snoc_abstract φ hk_pos hq₀.isStarProjection hφ_c0 hφ_w_mul
    hq0_ab_w hrem_proj hrem_eq e he_proj he_orth hrem_orth he_eq hc₀_eq

/-- Any nonzero abelian projection `q₀ ∈ M` on a separable Hilbert space generates a nonzero
central projection `w ≤_proj centralSupport M q₀` whose corner is AFD. -/
theorem exists_central_isAFD_of_abelian_proj [SeparableSpace H] {M : VonNeumannAlgebra H}
    {q₀ : M} (hq₀ : StarProjection.IsAbelianProjection q₀) (hq₀0 : q₀ ≠ 0) :
    ∃ (w : M) (hw : StarProjection.IsCentralStarProjection w),
      w ≠
        0 ∧ StarProjection.ProjLe w (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
        M q₀) ∧
      (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw.isStarProjection)).IsAFD := by
  classical
  let c₀ : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀
  have hc₀ : StarProjection.IsCentralStarProjection c₀ :=
    isCentralStarProjection_centralSupport M q₀
  let P : Set (Set M) := {S |
    q₀ ∈ S ∧
    (∀ e ∈ S, IsStarProjection e ∧ StarProjection.ProjLe e c₀ ∧
      StarProjection.MurrayVonNeumannEquiv e q₀) ∧
    S.Pairwise fun a b ↦ a * b = 0}
  have hP0 : {q₀} ∈ P := ⟨Set.mem_singleton q₀, by
    rintro e rfl
    exact ⟨hq₀.isStarProjection, projLe_centralSupport M hq₀.isStarProjection,
      StarProjection.murrayVonNeumannEquiv_refl hq₀.isStarProjection⟩,
    Set.pairwise_singleton _ _⟩
  obtain ⟨S, -, hSmax⟩ := zorn_subset_nonempty P (fun c hc hch hcn ↦
    ⟨⋃₀ c, ⟨let ⟨T, hT⟩ := hcn; Set.mem_sUnion_of_mem (hc hT).1 hT,
      fun e ⟨T, hTc, heT⟩ ↦ (hc hTc).2.1 e heT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2.2 (h ha) hb hne) (fun h ↦ (hc hT₁).2.2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩) {q₀} hP0
  have hSP : S ∈ P := hSmax.1
  have hS_cnt : S.Countable :=
    countable_orthog_projections_of_separableSpace (fun e he ↦
      ⟨(hSP.2.1 e he).1, fun h0 ↦ hq₀0 <| by
        obtain ⟨v, hv1, hv2⟩ := (hSP.2.1 e he).2.2
        have hv0 : v = 0 := star_mul_self_eq_zero.mp (hv1.trans h0)
        rw [← hv2, hv0, zero_mul]⟩) hSP.2.2
  have _ : Countable S := hS_cnt.to_subtype
  have hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hSP.2.1 x.val x.property).1
  let PS : M := projSupFamily (fun x : S ↦ x.val)
  have hPS_proj : IsStarProjection PS := isStarProjection_projSupFamily _
  have hPS_le : StarProjection.ProjLe PS c₀ :=
    projSupFamily_projLe hS_proj hc₀.isStarProjection fun x ↦ (hSP.2.1 x.val x.property).2.1
  let rem : M := c₀ - PS
  have hrem_proj : IsStarProjection rem :=
    hPS_le.isStarProjection_sub hPS_proj hc₀.isStarProjection
  have hrem_le : StarProjection.ProjLe rem c₀ := by
    rw [StarProjection.projLe_iff]; dsimp only [rem]
    rw [sub_mul, hc₀.isStarProjection.isIdempotentElem.eq, hPS_le.mul_eq]
  obtain ⟨z₁, hz₁, hsub1, hsub2⟩ :=
    generalized_projection_comparison M hrem_proj hq₀.isStarProjection
  let w : M := z₁ * c₀
  have hw_cent : StarProjection.IsCentralStarProjection w :=
    ⟨⟨by dsimp only [w]
         rw [IsIdempotentElem, mul_assoc z₁ c₀ (z₁ * c₀), ← mul_assoc c₀ z₁ c₀,
           hz₁.mul_comm c₀, mul_assoc z₁ c₀ c₀,
           hc₀.isStarProjection.isIdempotentElem.eq,
           ← mul_assoc z₁ z₁ c₀, hz₁.isStarProjection.isIdempotentElem.eq],
       by dsimp only [w]
          rw [IsSelfAdjoint, star_mul, hz₁.isStarProjection.isSelfAdjoint.star_eq,
            hc₀.isStarProjection.isSelfAdjoint.star_eq, hz₁.mul_comm c₀]⟩,
     fun a ↦ by
       dsimp only [w]
       rw [← mul_assoc, hz₁.mul_comm a, mul_assoc, hc₀.mul_comm a, ← mul_assoc]⟩
  have hw_le : StarProjection.ProjLe w c₀ := by
    rw [StarProjection.projLe_iff]; dsimp only [w]
    rw [mul_assoc, hc₀.isStarProjection.isIdempotentElem.eq]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hz₁c₀ : z₁ * c₀ = 0 := hw0
    have h1z₁c₀ : (1 - z₁) * c₀ = c₀ := by rw [sub_mul, one_mul, hz₁c₀, sub_zero]
    have h1z₁_q0 : (1 - z₁) * q₀ = q₀ := by
      calc (1 - z₁) * q₀ = (1 - z₁) * (c₀ * q₀) := by
            rw [mul_centralSupport_eq_self M q₀]
        _ = ((1 - z₁) * c₀) * q₀ := (mul_assoc _ _ _).symm
        _ = c₀ * q₀ := by rw [h1z₁c₀]
        _ = q₀ := mul_centralSupport_eq_self M q₀
    have h1z₁_rem : (1 - z₁) * rem = rem := by
      calc (1 - z₁) * rem = (1 - z₁) * (c₀ * rem) := by
            rw [hrem_le.mul_eq_right hrem_proj hc₀.isStarProjection]
        _ = ((1 - z₁) * c₀) * rem := (mul_assoc _ _ _).symm
        _ = c₀ * rem := by rw [h1z₁c₀]
        _ = rem := hrem_le.mul_eq_right hrem_proj hc₀.isStarProjection
    rw [h1z₁_q0, h1z₁_rem] at hsub2
    obtain ⟨r, hr, hr_le_rem, hq0_r⟩ := hsub2
    have hr_le_c₀ : StarProjection.ProjLe r c₀ := hr_le_rem.trans hrem_le
    have hr_eq : StarProjection.MurrayVonNeumannEquiv r q₀ := hq0_r.symm
    have hrem_orth : ∀ e ∈ S, rem * e = 0 := fun e heS ↦ by
      have he_proj := (hSP.2.1 e heS).1
      have he_le_c₀ := (hSP.2.1 e heS).2.1
      have he_le_PS : StarProjection.ProjLe e PS :=
        projLe_projSupFamily (fun x : S ↦ x.val) hS_proj ⟨e, heS⟩
      dsimp only [rem]
      rw [sub_mul, he_le_c₀.mul_eq_right he_proj hc₀.isStarProjection,
        he_le_PS.mul_eq_right he_proj hPS_proj, sub_self]
    have hr_orth : ∀ e ∈ S, r * e = 0 := fun e heS ↦ by
      calc r * e = (r * rem) * e := by rw [hr_le_rem.mul_eq]
        _ = r * (rem * e) := mul_assoc _ _ _
        _ = 0 := by rw [hrem_orth e heS, mul_zero]
    have hr_ne : r ≠ 0 := fun hr0 ↦ hq₀0 <| by
      obtain ⟨v, hv1, hv2⟩ := hq0_r
      have hv0 : v = 0 := star_eq_zero.mp (star_mul_self_eq_zero.mp (by
        simpa [star_star] using hv2.trans hr0))
      rw [← hv1, hv0, star_zero, zero_mul]
    have hr_not_mem : r ∉ S := fun hrS ↦ hr_ne <| by
      have h1 := hr_orth r hrS
      rwa [hr.isIdempotentElem.eq] at h1
    have hS'_mem : insert r S ∈ P := by
      refine ⟨Set.mem_insert_of_mem r hSP.1, ?_, ?_⟩
      · rintro e (rfl | heS)
        · exact ⟨hr, hr_le_c₀, hr_eq⟩
        · exact hSP.2.1 e heS
      · intro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hr_orth b hb
        · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
            hr (hSP.2.1 a ha).1 (hr_orth a ha)
        · exact hSP.2.2 ha hb hab
    exact hr_not_mem (hSmax.2 hS'_mem (Set.subset_insert r S) (Set.mem_insert r S))
  have _ : SeparableSpace (cornerSubspace w.val) := separableSpace_cornerSubspace w.val
  let Mw := cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_cent.isStarProjection)
  let φ := centralProjStarAlgHom M hw_cent
  have hw_proj : IsStarProjection w := hw_cent.isStarProjection
  have hφ_c0 : φ c₀ = 1 := Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
    rw [OneMemClass.coe_one, liftCornerOp_one (isStarProjection_coe hw_proj)]
    change liftCornerOp w.val (compressOp w.val c₀.val) = w.val
    rw [liftCornerOp_compressOp (isStarProjection_coe hw_proj)]
    have h1 := congrArg Subtype.val (hw_le.mul_eq_right hw_proj hc₀.isStarProjection)
    change c₀.val * w.val = w.val at h1
    rw [mul_assoc, h1]
    exact congrArg Subtype.val hw_proj.isIdempotentElem.eq
  have hφ_w_mul : ∀ a : M, φ (w * a) = φ a := fun a ↦ Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
    change liftCornerOp w.val (compressOp w.val (w.val * a.val)) =
      liftCornerOp w.val (compressOp w.val a.val)
    rw [liftCornerOp_compressOp (isStarProjection_coe hw_proj),
      liftCornerOp_compressOp (isStarProjection_coe hw_proj)]
    have hww : w.val * w.val = w.val := congrArg Subtype.val hw_proj.isIdempotentElem.eq
    rw [← mul_assoc w.val w.val, hww]
  have hS_w_proj : ∀ x : S, IsStarProjection (w * x.val) := fun x ↦
    ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc x.val w x.val, hw_cent.mul_comm x.val,
        mul_assoc w x.val x.val, (hS_proj x).isIdempotentElem.eq, ← mul_assoc,
        hw_proj.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul, hw_proj.isSelfAdjoint.star_eq,
        (hS_proj x).isSelfAdjoint.star_eq, hw_cent.mul_comm x.val]⟩
  have hS_w_le : ∀ x : S, StarProjection.ProjLe (w * x.val) w := fun x ↦ by
    rw [StarProjection.projLe_iff, mul_assoc, hw_cent.mul_comm x.val, ← mul_assoc,
      hw_proj.isIdempotentElem.eq]
  have hφ_PS : φ PS = projSupFamily (fun x : S ↦ φ x.val) := by
    calc φ PS = φ (w * PS) := (hφ_w_mul PS).symm
      _ = φ (projSupFamily (fun x : S ↦ w * x.val)) := by
          rw [central_proj_mul_projSupFamily hw_cent (fun x : S ↦ x.val) hS_proj]
      _ = projSupFamily (fun x : S ↦ φ (w * x.val)) :=
          centralProjStarAlgHom_projSupFamily hw_cent _ hS_w_proj hS_w_le
      _ = projSupFamily (fun x : S ↦ φ x.val) := by
          simp_rw [hφ_w_mul]
  have hφ_sum_one : φ rem + projSupFamily (fun x : S ↦ φ x.val) = 1 := by
    rw [← hφ_PS]
    exact ((φ.map_add' rem PS).symm.trans (congrArg φ (sub_add_cancel c₀ PS))).trans hφ_c0
  have hrem_orth_S : ∀ x : S, rem * x.val = 0 := fun x ↦ by
    have he_le_PS : StarProjection.ProjLe x.val PS :=
      projLe_projSupFamily (fun y : S ↦ y.val) hS_proj x
    dsimp only [rem]
    rw [sub_mul, (hSP.2.1 x.val x.property).2.1.mul_eq_right (hS_proj x) hc₀.isStarProjection,
      he_le_PS.mul_eq_right (hS_proj x) hPS_proj, sub_self]
  have hsub1_w : StarProjection.MurrayVonNeumannSubequiv (w * rem) (w * q₀) := by
    obtain ⟨r, hr, hr_le, ⟨v, hv1, hv2⟩⟩ := hsub1
    have hw_z1 : w * z₁ = w := by
      dsimp only [w]
      rw [mul_assoc, hz₁.mul_comm c₀, ← mul_assoc,
        hz₁.isStarProjection.isIdempotentElem.eq]
    refine ⟨w * r, ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc r w r, hw_cent.mul_comm r,
        mul_assoc w r r, hr.isIdempotentElem.eq, ← mul_assoc, hw_proj.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, star_mul, hw_proj.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq,
        hw_cent.mul_comm r]⟩, ?_, ⟨w * v, ?_, ?_⟩⟩
    · calc (w * r) * (w * q₀)
          = w * (r * (w * q₀)) := mul_assoc _ _ _
        _ = w * (r * ((w * z₁) * q₀)) := by rw [hw_z1]
        _ = w * (r * (w * (z₁ * q₀))) := by rw [mul_assoc w z₁ q₀]
        _ = w * ((r * w) * (z₁ * q₀)) := by rw [← mul_assoc r w (z₁ * q₀)]
        _ = w * ((w * r) * (z₁ * q₀)) := by rw [hw_cent.mul_comm r]
        _ = (w * w) * (r * (z₁ * q₀)) := by simp only [mul_assoc]
        _ = w * r := by rw [hw_proj.isIdempotentElem.eq, hr_le.mul_eq]
    · calc star (w * v) * (w * v)
          = (star v * star w) * (w * v) := by rw [star_mul]
        _ = star v * (w * w) * v := by
            rw [hw_proj.isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = w * (star v * v) := by
            rw [hw_proj.isIdempotentElem.eq, hw_cent.mul_comm (star v), mul_assoc]
        _ = z₁ * c₀ * (z₁ * rem) := by rw [hv1]
        _ = (z₁ * z₁) * c₀ * rem := by
            rw [← mul_assoc (z₁ * c₀) z₁ rem, mul_assoc z₁ c₀ z₁,
              ← hc₀.mul_comm z₁, ← mul_assoc]
        _ = w * rem := by rw [hz₁.isStarProjection.isIdempotentElem.eq]
    · calc (w * v) * star (w * v)
          = w * (v * star v * w) := by
            rw [star_mul, hw_proj.isSelfAdjoint.star_eq, mul_assoc w v, ← mul_assoc v (star v) w]
        _ = (w * w) * (v * star v) := by
            rw [hw_cent.mul_comm (v * star v), ← mul_assoc]
        _ = w * r := by rw [hw_proj.isIdempotentElem.eq, hv2]
  have hq0_ab_w : StarProjection.IsAbelianProjection (φ q₀) := by
    have hq0_ab' : StarProjection.IsAbelianProjection (w * q₀) := by
      refine isAbelianProjection_of_projLe hq₀ ⟨by
          rw [IsIdempotentElem, mul_assoc, ← mul_assoc q₀ w q₀, hw_cent.mul_comm q₀,
            mul_assoc w q₀ q₀, hq₀.isStarProjection.isIdempotentElem.eq, ← mul_assoc,
            hw_proj.isIdempotentElem.eq],
        by rw [IsSelfAdjoint, star_mul, hw_proj.isSelfAdjoint.star_eq,
          hq₀.isStarProjection.isSelfAdjoint.star_eq, hw_cent.mul_comm q₀]⟩ ?_
      rw [StarProjection.projLe_iff, mul_assoc, hq₀.isStarProjection.isIdempotentElem.eq]
    have hφ_eq : φ (w * q₀) = φ q₀ := hφ_w_mul q₀
    rw [← hφ_eq]
    refine ⟨hq0_ab'.isStarProjection.map φ, fun a b ↦ ?_⟩
    have ha' : a = φ ⟨liftCornerOp w.val a.val, a.property⟩ := Subtype.ext <| by
      change a.val = compressOp w.val (liftCornerOp w.val a.val)
      rw [compressOp_liftCornerOp]
    have hb' : b = φ ⟨liftCornerOp w.val b.val, b.property⟩ := Subtype.ext <| by
      change b.val = compressOp w.val (liftCornerOp w.val b.val)
      rw [compressOp_liftCornerOp]
    rw [ha', hb']
    simp only [← map_mul]
    exact congrArg φ (hq0_ab'.corner_mul_comm ⟨liftCornerOp w.val a.val, a.property⟩
      ⟨liftCornerOp w.val b.val, b.property⟩)
  by_cases hInf : Infinite S
  · obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
    obtain ⟨g, hg_bij⟩ :=
      Function.Embedding.schroeder_bernstein (Infinite.natEmbedding S).injective hf
    let eqv : ℕ ≃ S := Equiv.ofBijective g hg_bij
    let q : ℕ → Mw := fun n ↦ φ (eqv n).val
    have hq_proj : ∀ n, IsStarProjection (q n) := fun n ↦ (hS_proj (eqv n)).map φ
    have hq_orth : ∀ i j, i ≠ j → q i * q j = 0 := fun i j hij ↦ by
      dsimp only [q]
      rw [← map_mul, hSP.2.2 (eqv i).property (eqv j).property (fun h ↦ hij (eqv.injective
          (Subtype.ext h))),
        map_zero]
    have hq_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv (q n) (q 0) := fun n ↦ by
      dsimp only [q]
      exact (starAlgHom_murrayVonNeumannEquiv φ (hSP.2.1 (eqv n).val (eqv n).property).2.2).trans
        (hq_proj n) (hq₀.isStarProjection.map φ) (hq_proj 0)
        (starAlgHom_murrayVonNeumannEquiv φ (hSP.2.1 (eqv 0).val (eqv 0).property).2.2).symm
    have hPS_eq : projSupFamily q = projSupFamily (fun x : S ↦ φ x.val) := by
      refine (projSupFamily_projLe hq_proj (isStarProjection_projSupFamily _) fun n ↦
        projLe_projSupFamily (fun x : S ↦ φ x.val) (fun x ↦ (hS_proj x).map φ) (eqv n)).antisymm
        (isStarProjection_projSupFamily q) (isStarProjection_projSupFamily _) ?_
      refine projSupFamily_projLe (fun x ↦ (hS_proj x).map φ) (isStarProjection_projSupFamily q)
        fun x ↦ ?_
      have hx : φ x.val = q (eqv.symm x) := by simp [q]
      rw [hx]
      exact projLe_projSupFamily q hq_proj (eqv.symm x)
    have hsum_one : φ rem + projSupFamily q = 1 := by rwa [hPS_eq]
    have hrem_sub : StarProjection.MurrayVonNeumannSubequiv (φ rem) (q 0) := by
      have h1 : StarProjection.MurrayVonNeumannSubequiv (φ rem) (φ q₀) := by
        rw [← hφ_w_mul rem, ← hφ_w_mul q₀]
        exact starAlgHom_murrayVonNeumannSubequiv φ hsub1_w
      exact h1.trans (hrem_proj.map φ) (hq₀.isStarProjection.map φ)
        ((starAlgHom_murrayVonNeumannEquiv φ
          (hSP.2.1 (eqv 0).val (eqv 0).property).2.2).symm.murrayVonNeumannSubequiv (hq_proj 0))
    have hq0_ab : StarProjection.IsAbelianProjection (q 0) :=
      isAbelianProjection_of_murrayVonNeumannEquiv hq0_ab_w (hq_proj 0)
        (starAlgHom_murrayVonNeumannEquiv φ (hSP.2.1 (eqv 0).val (eqv 0).property).2.2)
    have _ : SeparableSpace (cornerSubspace (q 0).val) := separableSpace_cornerSubspace (q 0).val
    have hq0_afd : (cornerVonNeumannAlgebra Mw (q 0).property (isStarProjection_coe
        (hq_proj 0))).IsAFD :=
      IsAFD.of_isAbelian (isAbelian_cornerVonNeumannAlgebra hq0_ab)
    exact ⟨w, hw_cent, hw_ne, hw_le, isAFD_of_infinite_equiv_family hq_proj hq_orth hq_eq
      (hrem_proj.map φ) (fun n ↦ by rw [← map_mul, hrem_orth_S (eqv n), map_zero])
      hsum_one hrem_sub hq0_afd⟩
  · have _ : Finite S := not_infinite_iff_finite.mp hInf
    let _ : Fintype S := Fintype.ofFinite S
    let k : ℕ := Fintype.card S
    have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨q₀, hSP.1⟩⟩
    let eqv : Fin k ≃ S := (Fintype.equivFin S).symm
    have hPS_sum : PS = ∑ i : Fin k, (eqv i).val := by
      have hsum_proj : IsStarProjection (∑ i : Fin k, (eqv i).val) :=
        isStarProjection_finset_sum Finset.univ (fun i ↦ (eqv i).val)
          (fun i _ ↦ hS_proj (eqv i)) fun i _ j _ hij ↦
          hSP.2.2 (eqv i).property (eqv j).property (fun h ↦ hij (eqv.injective (Subtype.ext h)))
      refine (projSupFamily_projLe hS_proj hsum_proj fun x ↦ ?_).antisymm
        hPS_proj hsum_proj ?_
      · rw [StarProjection.projLe_iff, Finset.mul_sum,
          Finset.sum_eq_single (eqv.symm x)]
        · simp [(hS_proj x).isIdempotentElem.eq]
        · intro j _ hjx
          exact hSP.2.2 x.property (eqv j).property
            fun h ↦ hjx (eqv.symm_apply_eq.mpr (Subtype.ext h)).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hle_i : ∀ i : Fin k, StarProjection.ProjLe (eqv i).val PS := fun i ↦
          projLe_projSupFamily (fun x : S ↦ x.val) hS_proj (eqv i)
        rw [StarProjection.projLe_iff, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (hle_i i).mul_eq
    have hc0_eq : rem + ∑ i : Fin k, (eqv i).val = c₀ := by
      rw [← hPS_sum]; exact sub_add_cancel c₀ PS
    have he_orth : ∀ i j : Fin k, i ≠ j → (eqv i).val * (eqv j).val = 0 := fun i j hij ↦
      hSP.2.2 (eqv i).property (eqv j).property (fun h ↦ hij (eqv.injective (Subtype.ext h)))
    have he_eq : ∀ i : Fin k, StarProjection.MurrayVonNeumannEquiv (eqv i).val q₀ := fun i ↦
      (hSP.2.1 (eqv i).val (eqv i).property).2.2
    obtain ⟨s, hs_proj, hs_le, hs_eq⟩ := hsub1_w
    have hwq0_proj : IsStarProjection (w * q₀) :=
      ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc q₀ w q₀, hw_cent.mul_comm q₀,
          mul_assoc w q₀ q₀, hq₀.isStarProjection.isIdempotentElem.eq, ← mul_assoc,
          hw_proj.isIdempotentElem.eq],
       by rw [IsSelfAdjoint, star_mul, hw_proj.isSelfAdjoint.star_eq,
          hq₀.isStarProjection.isSelfAdjoint.star_eq, hw_cent.mul_comm q₀]⟩
    have hwq0_ab : StarProjection.IsAbelianProjection (w * q₀) :=
      isAbelianProjection_of_projLe hq₀ hwq0_proj <| by
        rw [StarProjection.projLe_iff, mul_assoc, hq₀.isStarProjection.isIdempotentElem.eq]
    let cs : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M s
    have hcs : StarProjection.IsCentralStarProjection cs :=
      isCentralStarProjection_centralSupport M s
    have hcs_eq : cs * (w * q₀) = s := centralSupport_mul_abelian_eq M hwq0_ab hs_proj hs_le
    by_cases hcs_ne : w * (1 - cs) ≠ 0
    · let w' : M := w * (1 - cs)
      have h1cs : StarProjection.IsCentralStarProjection (1 - cs) :=
        ⟨hcs.isStarProjection.one_sub, fun a ↦ by
          rw [sub_mul, mul_sub, one_mul, mul_one, hcs.mul_comm a]⟩
      have hw'_cent : StarProjection.IsCentralStarProjection w' :=
        ⟨⟨by rw [IsIdempotentElem]; dsimp only [w']
             rw [mul_assoc w, ← mul_assoc (1 - cs) w, ← h1cs.mul_comm w, mul_assoc w (1 - cs),
               h1cs.isStarProjection.isIdempotentElem.eq, ← mul_assoc w w,
               hw_proj.isIdempotentElem.eq],
          by rw [IsSelfAdjoint]; dsimp only [w']
             rw [star_mul, hw_proj.isSelfAdjoint.star_eq,
               h1cs.isStarProjection.isSelfAdjoint.star_eq, ← h1cs.mul_comm w]⟩,
         fun a ↦ by
           dsimp only [w']; rw [← mul_assoc, hw_cent.mul_comm a, mul_assoc, h1cs.mul_comm a,
             ← mul_assoc]⟩
      have hw'_le : StarProjection.ProjLe w' c₀ :=
        (show StarProjection.ProjLe w' w by
          rw [StarProjection.projLe_iff]; dsimp only [w']
          rw [mul_assoc, ← h1cs.mul_comm w, ← mul_assoc,
            hw_proj.isIdempotentElem.eq]).trans hw_le
      have h1cs_s : (1 - cs) * s = 0 := by
        rw [sub_mul, one_mul, mul_centralSupport_eq_self M s, sub_self]
      have h1cs_wrem : (1 - cs) * (w * rem) = 0 := by
        obtain ⟨v, hv1, hv2⟩ := hs_eq
        have hvv : ((1 - cs) * v) * star ((1 - cs) * v) = 0 := by
          rw [star_mul, h1cs.isStarProjection.isSelfAdjoint.star_eq, mul_assoc (1 - cs) v,
            ← mul_assoc v (star v) (1 - cs), h1cs.mul_comm (v * star v), ← mul_assoc,
            h1cs.isStarProjection.isIdempotentElem.eq, hv2, h1cs_s]
        have h0 : (1 - cs) * v = 0 :=
          star_eq_zero.mp (star_mul_self_eq_zero.mp (by simpa [star_star] using hvv))
        rw [← hv1, ← mul_assoc, ← h1cs.mul_comm (star v), mul_assoc, h0, mul_zero]
      have hw'_rem : w' * rem = 0 := by
        dsimp only [w']; rw [h1cs.mul_comm w, mul_assoc, h1cs_wrem]
      exact ⟨w', hw'_cent, hcs_ne, hw'_le, isAFD_corner_of_finite_abelian_cover hk_pos hq₀ hc₀
        hw'_cent hw'_le hw'_rem (fun i ↦ (eqv i).val) (fun i ↦ hS_proj (eqv i))
        he_orth he_eq hc0_eq⟩
    · push Not at hcs_ne
      have hcs_w : cs * w = w := by
        have h : w - w * cs = 0 := by simpa [mul_sub] using hcs_ne
        rw [hw_cent.mul_comm cs, ← sub_eq_zero.mp h]
      have hrem_eq_wq0 : StarProjection.MurrayVonNeumannEquiv (w * rem) (w * q₀) := by
        rwa [← (show s = w * q₀ by rw [← hcs_eq, ← mul_assoc, hcs_w])]
      exact ⟨w, hw_cent, hw_ne, hw_le,
        isAFD_corner_of_finite_abelian_cover_snoc hk_pos hq₀ hc₀ hw_cent hw_le
          hrem_proj hrem_eq_wq0 (fun i ↦ (eqv i).val) (fun i ↦ hS_proj (eqv i))
          he_orth (fun i ↦ hrem_orth_S (eqv i)) he_eq hc0_eq⟩

/-- Every separable von Neumann algebra in which every nonzero central projection dominates a
nonzero abelian projection (Type $\mathrm{I}$) is approximately finite-dimensional. -/
theorem IsAFD.of_forall_nonzero_central_exists_abelian [SeparableSpace H]
    {M : VonNeumannAlgebra H}
    (hI : ∀ (z : M), StarProjection.IsCentralStarProjection z → z ≠ 0 →
      ∃ q : M, StarProjection.IsAbelianProjection q ∧ q ≠ 0 ∧ StarProjection.ProjLe q z) :
    M.IsAFD := by
  refine isAFD_of_forall_corner_exists_central_isAFD fun z hz0 hz ↦ ?_
  obtain ⟨q₀, hq₀_ab, hq₀0, hq₀_le⟩ := hI z hz hz0
  obtain ⟨w, hw_cent, hw0, hw_le_c0, hw_afd⟩ :=
    exists_central_isAFD_of_abelian_proj hq₀_ab hq₀0
  have
    hc0_le_z : StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
    M q₀) z :=
    projLe_central_of_mul_eq_self M hz
      (hq₀_le.mul_eq_right hq₀_ab.isStarProjection hz.isStarProjection)
  exact ⟨w, hw_cent, hw0, hw_le_c0.trans hc0_le_z, hw_afd⟩

end TypeIAFD

end VonNeumannAlgebra
