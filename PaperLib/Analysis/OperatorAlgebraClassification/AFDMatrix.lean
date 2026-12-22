/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFDStructure
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Functoriality

/-!
# Matrix Amplification Stability of Approximate Finite-Dimensionality

This module proves that finite and countably infinite matrix amplifications preserve
`VonNeumannAlgebra.IsAFD`:
* `VonNeumannAlgebra.IsAFD.matrixVNA`
* `VonNeumannAlgebra.IsAFD.lpMatrixVNA`
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section MatrixAFD

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Finite $n \times n$ matrix amplification preserves `IsAFD`. -/
theorem IsAFD.matrixVNA {N : VonNeumannAlgebra K} (hN : N.IsAFD) (n : ℕ) :
    (VonNeumannAlgebra.matrixVNA N n).IsAFD := by
  obtain ⟨F, hmono, hfin, hadj⟩ := hN
  have hF_le (m : ℕ) : F m ≤ N.toStarSubalgebra := by
    intro a ha; rw [← hadj]; exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨m, ha⟩)
  let G : ℕ → StarSubalgebra ℂ (Hn K n →L[ℂ] Hn K n) := fun m ↦ (F m).piLpMatrix (Fin n)
  refine ⟨G, fun m₁ m₂ hm T hT ↦ StarSubalgebra.mem_piLpMatrix.mpr fun i j ↦
      hmono hm (StarSubalgebra.mem_piLpMatrix.mp hT i j), fun m ↦ ?_, SetLike.coe_injective ?_⟩
  · let φ : (Fin n → Fin n → F m) →ₗ[ℂ] G m :=
      { toFun := fun X ↦ ⟨ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X i j).val),
          StarSubalgebra.mem_piLpMatrix.mpr fun i j ↦ by
            rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]; exact (X i j).property⟩
        map_add' := fun X Y ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
          simp
        map_smul' := fun c X ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
          simp }
    have _ : FiniteDimensional ℂ (F m) := hfin m
    have _ : FiniteDimensional ℂ (Fin n → Fin n → F m) := inferInstance
    refine Module.Finite.of_surjective φ fun ⟨T, hT⟩ ↦
      ⟨fun i j ↦ ⟨T.piLpEntry i j, StarSubalgebra.mem_piLpMatrix.mp hT i j⟩,
        Subtype.ext (ContinuousLinearMap.ofPiLpEntries_piLpEntry T)⟩
  · let M' := adjoin (⋃ m, (G m : Set (Hn K n →L[ℂ] Hn K n)))
    change (M' : Set (Hn K n →L[ℂ] Hn K n)) =
      (VonNeumannAlgebra.matrixVNA N n : Set (Hn K n →L[ℂ] Hn K n))
    apply le_antisymm
    · dsimp only [M']; rw [coe_adjoin_iUnion_starSubalgebra]
      have hsub : (⋃ m, (G m : Set (Hn K n →L[ℂ] Hn K n))) ⊆
          (VonNeumannAlgebra.matrixVNA N n : Set (Hn K n →L[ℂ] Hn K n)) :=
        Set.iUnion_subset fun m T hT ↦
          mem_matrixVNA_iff.mpr fun i j ↦ hF_le m (StarSubalgebra.mem_piLpMatrix.mp hT i j)
      calc (⋃ m, (G m : Set (Hn K n →L[ℂ] Hn K n))).centralizer.centralizer
          ⊆ (VonNeumannAlgebra.matrixVNA N n :
              Set (Hn K n →L[ℂ] Hn K n)).centralizer.centralizer :=
            Set.centralizer_subset (Set.centralizer_subset hsub)
        _ = (VonNeumannAlgebra.matrixVNA N n : Set (Hn K n →L[ℂ] Hn K n)) :=
            (VonNeumannAlgebra.matrixVNA N n).centralizer_centralizer
    · intro A hA
      dsimp only [M']
      rw [← (adjoin (⋃ m, (G m : Set (Hn K n →L[ℂ] Hn K n)))).centralizer_centralizer]
      intro T hT
      by_cases hn0 : n = 0
      · subst hn0; ext v i; exact Fin.elim0 i
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        let i0 : Fin n := ⟨0, hn_pos⟩
        have hE_mem (p q : Fin n) (m : ℕ) (a : F m) :
            ContinuousLinearMap.ofPiLpEntries
              (fun i j : Fin n ↦ if i = p ∧ j = q then a.val else 0) ∈ G m := by
          rw [StarSubalgebra.mem_piLpMatrix]
          intro i j; rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
          split_ifs <;> [exact a.property; exact zero_mem (F m)]
        have hcommE (p q i j : Fin n) (x : K) :
            (if i = p then T.piLpEntry q j x else 0) =
              if j = q then T.piLpEntry i p x else 0 := by
          let E : Hn K n →L[ℂ] Hn K n :=
            ContinuousLinearMap.ofPiLpEntries
              (fun r s : Fin n ↦ if r = p ∧ s = q then (1 : K →L[ℂ] K) else 0)
          have hTE := hT E (subset_adjoin _ (Set.mem_iUnion.mpr ⟨0, hE_mem p q 0 1⟩))
          have h1 := congrArg (fun S : Hn K n →L[ℂ] Hn K n ↦ S (PiLp.single 2 j x) i) hTE
          have hL : (E * T) (PiLp.single 2 j x) i = if i = p then T.piLpEntry q j x else 0 := by
            rw [mul_apply_eq_comp,
              ContinuousLinearMap.ofPiLpEntries_apply
                (fun r s ↦ if r = p ∧ s = q then (1 : K →L[ℂ] K) else 0)]
            by_cases hip : i = p
            · simp only [hip, ↓reduceIte]
              rw [Finset.sum_eq_single q]
              · simp [ContinuousLinearMap.piLpEntry_apply]
              · intro k _ hkq; simp [hkq]
              · intro hq; exact (hq (Finset.mem_univ q)).elim
            · simp only [hip, ↓reduceIte]
              exact Finset.sum_eq_zero fun k _ ↦ by simp
          have hR : (T * E) (PiLp.single 2 j x) i = if j = q then T.piLpEntry i p x else 0 := by
            rw [mul_apply_eq_comp]
            have hvec : E (PiLp.single 2 j x) = if j = q then PiLp.single 2 p x else 0 := by
              ext r; rw [ContinuousLinearMap.ofPiLpEntries_apply]
              by_cases hjq : j = q
              · simp only [hjq, ↓reduceIte, PiLp.single_apply]
                rw [Finset.sum_eq_single q]
                · by_cases hrp : r = p <;> simp [hrp]
                · intro k _ hk; simp [hk]
                · intro hq; exact (hq (Finset.mem_univ q)).elim
              · simp only [hjq, ↓reduceIte, PiLp.zero_apply]
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                by_cases hkj : k = j
                · subst hkj; simp [hjq]
                · simp [hkj]
            rw [hvec]; split_ifs <;> simp [ContinuousLinearMap.piLpEntry_apply]
          rw [hL, hR] at h1; exact h1
        let t : K →L[ℂ] K := T.piLpEntry i0 i0
        have hT_eq : T = PiLp.diagStarAlgHom ℂ K (Fin n) t := by
          rw [← ContinuousLinearMap.ofPiLpEntries_piLpEntry T]; ext v i
          simp only [ContinuousLinearMap.ofPiLpEntries_apply, PiLp.diagStarAlgHom_apply]
          have hentry (j : Fin n) : T.piLpEntry i j = if i = j then t else 0 := by
            ext x
            by_cases hij : i = j
            · subst hij; simpa [t] using (hcommE i i0 i i0 x).symm
            · simpa [hij, eq_comm] using hcommE i i i j x
          simp_rw [hentry]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have ht_cent : t ∈ (⋃ m, (F m : Set (K →L[ℂ] K))).centralizer := by
          rintro a ⟨_, ⟨m, rfl⟩, ha⟩
          let E : Hn K n →L[ℂ] Hn K n :=
            ContinuousLinearMap.ofPiLpEntries
              (fun r s : Fin n ↦ if r = i0 ∧ s = i0 then a else 0)
          have hTE := hT E (subset_adjoin _ (Set.mem_iUnion.mpr ⟨m, hE_mem i0 i0 m ⟨a, ha⟩⟩))
          ext x
          have h1 := congrArg (fun S : Hn K n →L[ℂ] Hn K n ↦ S (PiLp.single 2 i0 x) i0) hTE
          have hL : (E * T) (PiLp.single 2 i0 x) i0 = a (t x) := by
            rw [mul_apply_eq_comp, hT_eq, PiLp.diagStarAlgHom_apply_single,
              ContinuousLinearMap.ofPiLpEntries_apply, Finset.sum_eq_single i0]
            · simp [t]
            · intro j _ hji0; simp [hji0]
            · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
          have hEvec : E (PiLp.single 2 i0 x) = PiLp.single 2 i0 (a x) := by
            ext r; rw [ContinuousLinearMap.ofPiLpEntries_apply, Finset.sum_eq_single i0]
            · by_cases hri : r = i0 <;> simp [hri]
            · intro j _ hji0; simp [hji0]
            · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
          have hR : (T * E) (PiLp.single 2 i0 x) i0 = t (a x) := by
            rw [mul_apply_eq_comp, hEvec, hT_eq, PiLp.diagStarAlgHom_apply_single,
              PiLp.single_apply]
            simp [t]
          rw [hL, hR] at h1
          change a (t x) = t (a x)
          exact h1
        have hTA : ∀ i j : Fin n, A.piLpEntry i j * t = t * A.piLpEntry i j := fun i j ↦ by
          have hmem := mem_matrixVNA_iff.mp hA i j
          rw [← hadj, ← SetLike.mem_coe, coe_adjoin_iUnion_starSubalgebra] at hmem
          exact (hmem t ht_cent).symm
        rw [hT_eq, ← ContinuousLinearMap.ofPiLpEntries_piLpEntry A]; ext v i
        simp only [mul_apply_eq_comp, ContinuousLinearMap.ofPiLpEntries_apply,
          PiLp.diagStarAlgHom_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ (DFunLike.congr_fun (hTA i j) (v j)).symm

/-- Countably infinite matrix amplification `lpMatrixVNA` preserves `IsAFD`. -/
theorem IsAFD.lpMatrixVNA {N : VonNeumannAlgebra K} (hN : N.IsAFD) :
    (VonNeumannAlgebra.lpMatrixVNA N).IsAFD := by
  obtain ⟨F, hmono, hfin, hadj⟩ := hN
  have hF_le (m : ℕ) : F m ≤ N.toStarSubalgebra := by
    intro a ha; rw [← hadj]; exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨m, ha⟩)
  let Pm : ℕ → Hlp K →L[ℂ] Hlp K := fun m ↦
    lpTruncIncl m ∘L (1 : Hn K m →L[ℂ] Hn K m) ∘L lpTruncProj m
  let Qm : ℕ → Hlp K →L[ℂ] Hlp K := fun m ↦ 1 - Pm m
  have hP_proj (m : ℕ) : IsStarProjection (Pm m) := by
    have hcomp : Pm m = ∑ i : Fin m, lpMatrixUnit i.val i.val := by
      ext ξ k
      simp only [Pm, ContinuousLinearMap.comp_apply, one_apply_eq_self, lpTruncIncl_apply,
        lpTruncProj_apply, FunLike.coe_sum, Finset.sum_apply, lpMatrixUnit_def,
        lpIncl_apply, lpCoord_apply, FunLike.coe_sum, lp.single_apply]
      by_cases hk : k < m
      · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hki; have hne : i.val ≠ k := fun h ↦ hki (Fin.ext h); simp [hne]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      · rw [dite_eq_right hk]
        refine (Finset.sum_eq_zero fun (i : Fin m) _ ↦ ?_).symm
        have hne : i.val ≠ k := fun h ↦ hk (h ▸ i.isLt); simp [hne]
    have hunit_mul (i j : Fin m) :
        lpMatrixUnit (K := K) i.val i.val * lpMatrixUnit j.val j.val =
          if i = j then lpMatrixUnit i.val i.val else 0 := by
      rw [lpMatrixUnit_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); simp [hij, hne]
    rw [hcomp]
    refine ⟨?_, ?_⟩
    · change (∑ i : Fin m, lpMatrixUnit (K := K) i.val i.val) *
          (∑ j : Fin m, lpMatrixUnit j.val j.val) = ∑ i : Fin m, lpMatrixUnit i.val i.val
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp [hunit_mul]
      · intro j _ hji; simp [hunit_mul, hji.symm]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · rw [IsSelfAdjoint, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ lpMatrixUnit_star i.val i.val
  have hQ_proj (m : ℕ) : IsStarProjection (Qm m) := by
    refine ⟨?_, ?_⟩
    · change (1 - Pm m) * (1 - Pm m) = 1 - Pm m
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, (hP_proj m).isIdempotentElem.eq]; abel
    · dsimp only [Qm]; rw [IsSelfAdjoint, star_sub, star_one, (hP_proj m).isSelfAdjoint.star_eq]
  have hQ_comp_incl (m : ℕ) :
      Qm m ∘L lpTruncIncl m = 0 ∧ lpTruncProj m ∘L Qm m = 0 := by
    have hPI : Pm m ∘L lpTruncIncl m = lpTruncIncl m := by
      ext v k
      simp only [Pm, ContinuousLinearMap.comp_apply, one_apply_eq_self, lpTruncIncl_apply,
        lpTruncProj_apply]
      by_cases hk : k < m <;> simp [hk]
    have hPQ : lpTruncProj m ∘L Pm m = lpTruncProj m := by ext ξ i; simp [Pm]
    have h1_incl : (1 : Hlp K →L[ℂ] Hlp K) ∘L lpTruncIncl m = lpTruncIncl m := by ext; rfl
    have hproj_1 : lpTruncProj m ∘L (1 : Hlp K →L[ℂ] Hlp K) = lpTruncProj m := by ext; rfl
    exact ⟨by dsimp only [Qm]; rw [ContinuousLinearMap.sub_comp, h1_incl, hPI, sub_self],
      by dsimp only [Qm]; rw [ContinuousLinearMap.comp_sub, hproj_1, hPQ, sub_self]⟩
  have hincl_adj (m : ℕ) :
      ContinuousLinearMap.adjoint (lpTruncIncl (K := K) m) = lpTruncProj m := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ v
    rw [PiLp.inner_apply, lpTruncIncl_def]
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, inner_sum, inner_lpIncl_right, lpTruncProj_apply]
  have hproj_adj (m : ℕ) :
      ContinuousLinearMap.adjoint (lpTruncProj (K := K) m) = lpTruncIncl m := by
    rw [← hincl_adj m, ContinuousLinearMap.adjoint_adjoint]
  let block : ∀ (m : ℕ), (Fin m → Fin m → F m) → Hlp K →L[ℂ] Hlp K := fun m X ↦
    lpTruncIncl m ∘L ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X i j).val) ∘L lpTruncProj m
  let G : ℕ → StarSubalgebra ℂ (Hlp K →L[ℂ] Hlp K) := fun m ↦
    { carrier := {T : Hlp K →L[ℂ] Hlp K | ∃ (X : Fin m → Fin m → F m) (c : ℂ),
        T = block m X + c • Qm m}
      mul_mem' := by
        rintro _ _ ⟨X₁, c₁, rfl⟩ ⟨X₂, c₂, rfl⟩
        refine ⟨fun i j ↦ ∑ k : Fin m, X₁ i k * X₂ k j, c₁ * c₂, ?_⟩
        have h1 : block m X₁ * block m X₂ =
            block m (fun i j ↦ ∑ k : Fin m, X₁ i k * X₂ k j) := by
          dsimp only [block]; rw [ContinuousLinearMap.mul_def]
          have h1_mat : (1 : Hn K m →L[ℂ] Hn K m) ∘L
              ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₂ i j).val) =
              ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₂ i j).val) := by ext; rfl
          have hmul_mat : ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₁ i j).val) *
              ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₂ i j).val) =
              ContinuousLinearMap.ofPiLpEntries
                (fun i j ↦ (∑ k : Fin m, X₁ i k * X₂ k j : F m).val) :=
            ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
              rw [ContinuousLinearMap.piLpEntry_mul, ContinuousLinearMap.piLpEntry_ofPiLpEntries]
              simp
          calc lpTruncIncl m ∘L
                (ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₁ i j).val) ∘L lpTruncProj m) ∘L
                (lpTruncIncl m ∘L
                  (ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₂ i j).val) ∘L lpTruncProj m))
              = lpTruncIncl m ∘L (ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₁ i j).val) ∘L
                  (lpTruncProj m ∘L lpTruncIncl m) ∘L
                  ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₂ i j).val)) ∘L
                  lpTruncProj m := by simp only [ContinuousLinearMap.comp_assoc]
            _ = lpTruncIncl m ∘L (ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₁ i j).val) ∘L
                  ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₂ i j).val)) ∘L
                  lpTruncProj m := by
                  rw [lpTruncProj_comp_lpTruncIncl m, h1_mat]
            _ = lpTruncIncl m ∘L ContinuousLinearMap.ofPiLpEntries (fun i j ↦
                  (∑ k : Fin m, X₁ i k * X₂ k j : F m).val) ∘L lpTruncProj m := by
                  rw [← ContinuousLinearMap.mul_def, hmul_mat]
            _ = _ := rfl
        have h2 : block m X₁ * (c₂ • Qm m) = 0 := by
          dsimp only [block]
          rw [mul_smul_comm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
            ContinuousLinearMap.comp_assoc, (hQ_comp_incl m).2, ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.comp_zero, smul_zero]
        have h3 : (c₁ • Qm m) * block m X₂ = 0 := by
          dsimp only [block]
          rw [smul_mul_assoc, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
            (hQ_comp_incl m).1, ContinuousLinearMap.zero_comp, smul_zero]
        have h4 : (c₁ • Qm m) * (c₂ • Qm m) = (c₁ * c₂) • Qm m := by
          rw [smul_mul_smul_comm, (hQ_proj m).isIdempotentElem.eq]
        rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add]
      one_mem' := ⟨fun i j ↦ if i = j then 1 else 0, 1, by
        have h1 : block m (fun i j ↦ if i = j then 1 else 0) = Pm m := by
          dsimp only [block, Pm]
          have hmat : ContinuousLinearMap.ofPiLpEntries (fun i j : Fin m ↦
              ((if i = j then (1 : F m) else 0) : F m).val) = 1 :=
            ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
              rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_one]
              split_ifs <;> rfl
          rw [hmat]
        rw [h1, one_smul]; dsimp only [Qm]; abel⟩
      add_mem' := by
        rintro _ _ ⟨X₁, c₁, rfl⟩ ⟨X₂, c₂, rfl⟩
        refine ⟨fun i j ↦ X₁ i j + X₂ i j, c₁ + c₂, ?_⟩
        have h1 : block m X₁ + block m X₂ = block m (fun i j ↦ X₁ i j + X₂ i j) := by
          dsimp only [block]
          have hmat : ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₁ i j).val) +
              ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₂ i j).val) =
              ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X₁ i j + X₂ i j).val) :=
            ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
              rw [ContinuousLinearMap.piLpEntry_add, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
                ContinuousLinearMap.piLpEntry_ofPiLpEntries,
                ContinuousLinearMap.piLpEntry_ofPiLpEntries]; rfl
          rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.add_comp, hmat]
        rw [← h1, add_smul]; abel
      zero_mem' := ⟨fun _ _ ↦ 0, 0, by
        dsimp only [block]
        rw [show ContinuousLinearMap.ofPiLpEntries
            (fun _ _ : Fin m ↦ ((0 : F m) : K →L[ℂ] K)) = 0
          from ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
            rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_zero]
            rfl]
        simp⟩
      algebraMap_mem' := fun c ↦ ⟨fun i j ↦ if i = j then algebraMap ℂ (F m) c else 0, c, by
        have hmat : ContinuousLinearMap.ofPiLpEntries (fun i j : Fin m ↦
            ((if i = j then algebraMap ℂ (F m) c else 0) : F m).val) = c • 1 :=
          ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
            rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_smul,
              ContinuousLinearMap.piLpEntry_one]
            split_ifs <;> [simp [Algebra.algebraMap_eq_smul_one]; simp]
        have h1 : block m (fun i j ↦ if i = j then algebraMap ℂ (F m) c else 0) = c • Pm m := by
          dsimp only [block, Pm]
          rw [hmat, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
        rw [h1, ← smul_add]; dsimp only [Qm]; rw [add_sub_cancel]; rfl⟩
      star_mem' := by
        rintro _ ⟨X, c, rfl⟩
        refine ⟨fun i j ↦ star (X j i), star c, ?_⟩
        rw [star_add, star_smul, (hQ_proj m).isSelfAdjoint.star_eq]; congr 1; dsimp only [block]
        have hstar_mat : star (ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (X i j).val)) =
            ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (star (X j i)).val) :=
          ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
            rw [ContinuousLinearMap.piLpEntry_star, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
              ContinuousLinearMap.piLpEntry_ofPiLpEntries]; rfl
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_comp, hproj_adj m, hincl_adj m,
          ← ContinuousLinearMap.star_eq_adjoint, hstar_mat, ContinuousLinearMap.comp_assoc] }
  have hG_mono : Monotone G := fun m₁ m₂ hm ↦ by
    rintro _ ⟨X, c, rfl⟩
    let Y : Fin m₂ → Fin m₂ → F m₂ := fun i j ↦
      if hi : i.val < m₁ then
        if hj : j.val < m₁ then
          ⟨(X ⟨i.val, hi⟩ ⟨j.val, hj⟩).val, hmono hm (X _ _).property⟩
        else 0
      else if i = j then algebraMap ℂ (F m₂) c else 0
    refine ⟨Y, c, ?_⟩
    have hPm_apply (m : ℕ) (ξ : Hlp K) (k : ℕ) : (Pm m ξ : Hlp K) k = if k < m then ξ k else 0 := by
      simp only [Pm, ContinuousLinearMap.comp_apply, one_apply_eq_self, lpTruncIncl_apply,
        lpTruncProj_apply]; split_ifs <;> rfl
    have hQm_apply (m : ℕ) (ξ : Hlp K) (k : ℕ) : (Qm m ξ : Hlp K) k = if k < m then 0 else ξ k := by
      dsimp only [Qm]; rw [sub_apply, one_apply_eq_self, FunLike.coe_sub, Pi.sub_apply, hPm_apply]
      split_ifs <;> simp
    have hblk_apply (m : ℕ) (Z : Fin m → Fin m → F m) (ξ : Hlp K) (k : ℕ) :
        (block m Z ξ : Hlp K) k =
          if hk : k < m then ∑ j : Fin m, (Z ⟨k, hk⟩ j).val (ξ j.val) else 0 := by
      simp only [block, ContinuousLinearMap.comp_apply, lpTruncIncl_apply,
        ContinuousLinearMap.ofPiLpEntries_apply, lpTruncProj_apply]
    apply ContinuousLinearMap.ext; intro ξ; ext k
    simp only [add_apply, smul_apply, hblk_apply, hQm_apply]
    by_cases hk₂ : k < m₂
    · by_cases hk₁ : k < m₁
      · simp only [dite_eq_left hk₁, dite_eq_left hk₂, ite_eq_left hk₁, ite_eq_left hk₂,
          smul_zero, add_zero]
        have hsum_eq : ∑ j : Fin m₂, (Y ⟨k, hk₂⟩ j).val (ξ j.val) =
            ∑ j : Fin m₁, (X ⟨k, hk₁⟩ j).val (ξ j.val) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (Fin.castLE hm) Finset.univ))]
          · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hm hab)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Y, hk₁]
          · intro j _ hj_not
            have hj_ge : ¬ j.val < m₁ := fun hjlt ↦
              hj_not (Finset.mem_image.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [Y, hk₁, hj_ge]
        exact hsum_eq.symm
      · simp only [dite_eq_right hk₁, dite_eq_left hk₂, ite_eq_right hk₁, ite_eq_left hk₂,
          zero_add, smul_zero, add_zero]
        rw [Finset.sum_eq_single ⟨k, hk₂⟩]
        · simp [Y, hk₁, Algebra.algebraMap_eq_smul_one]
        · intro j _ hjk; simp [Y, hk₁, hjk.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hk₁ : ¬ k < m₁ := fun h ↦ hk₂ (lt_of_lt_of_le h hm)
      simp only [dite_eq_right hk₂, dite_eq_right hk₁, ite_eq_right hk₂, ite_eq_right hk₁,
        zero_add]
  have hG_fin (m : ℕ) : FiniteDimensional ℂ (G m) := by
    let φ : (Fin m → Fin m → F m) × ℂ →ₗ[ℂ] G m :=
      { toFun := fun Xc ↦ ⟨block m Xc.1 + Xc.2 • Qm m, ⟨Xc.1, Xc.2, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext <| by
          have h1 : block m a.1 + block m b.1 = block m (a.1 + b.1) := by
            dsimp only [block]
            have hmat : ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (a.1 i j).val) +
                ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (b.1 i j).val) =
                ContinuousLinearMap.ofPiLpEntries (fun i j ↦ ((a.1 + b.1) i j).val) :=
              ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
                rw [ContinuousLinearMap.piLpEntry_add, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
                  ContinuousLinearMap.piLpEntry_ofPiLpEntries,
                  ContinuousLinearMap.piLpEntry_ofPiLpEntries]; rfl
            rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.add_comp, hmat]
          change block m (a.1 + b.1) + (a.2 + b.2) • Qm m =
            block m a.1 + a.2 • Qm m + (block m b.1 + b.2 • Qm m)
          rw [← h1, add_smul]; abel
        map_smul' := fun c a ↦ Subtype.ext <| by
          have h1 : c • block m a.1 = block m (c • a.1) := by
            dsimp only [block]
            have hmat : c • ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (a.1 i j).val) =
                ContinuousLinearMap.ofPiLpEntries (fun i j ↦ ((c • a.1) i j).val) :=
              ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
                rw [ContinuousLinearMap.piLpEntry_smul, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
                  ContinuousLinearMap.piLpEntry_ofPiLpEntries]; rfl
            rw [← hmat, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
          change block m (c • a.1) + (c * a.2) • Qm m = c • (block m a.1 + a.2 • Qm m)
          rw [smul_add, h1, smul_smul] }
    have _ : FiniteDimensional ℂ (F m) := hfin m
    have _ : FiniteDimensional ℂ ((Fin m → Fin m → F m) × ℂ) := inferInstance
    exact Module.Finite.of_surjective φ fun ⟨_, X, c, rfl⟩ ↦ ⟨⟨X, c⟩, rfl⟩
  refine ⟨G, hG_mono, hG_fin, SetLike.coe_injective ?_⟩
  let M' := adjoin (⋃ m, (G m : Set (Hlp K →L[ℂ] Hlp K)))
  change (M' : Set (Hlp K →L[ℂ] Hlp K)) =
    (VonNeumannAlgebra.lpMatrixVNA N : Set (Hlp K →L[ℂ] Hlp K))
  apply le_antisymm
  · dsimp only [M']; rw [coe_adjoin_iUnion_starSubalgebra]
    have hsub : (⋃ m, (G m : Set (Hlp K →L[ℂ] Hlp K))) ⊆
        (VonNeumannAlgebra.lpMatrixVNA N : Set (Hlp K →L[ℂ] Hlp K)) := by
      refine Set.iUnion_subset fun m ↦ ?_
      rintro _ ⟨X, c, rfl⟩; refine mem_lpMatrixVNA_iff.mpr fun i j ↦ ?_
      rw [lpEntry_add, lpEntry_smul]
      refine N.add_mem ?_ (N.smul_mem ?_ c)
      · have hblk_entry : lpEntry (block m X) i j =
            if hi : i < m then if hj : j < m then (X ⟨i, hi⟩ ⟨j, hj⟩).val else 0 else 0 := by
          ext x
          simp only [lpEntry_apply, block, ContinuousLinearMap.comp_apply, lpIncl_apply,
            lpTruncIncl_apply, ContinuousLinearMap.ofPiLpEntries_apply, lpTruncProj_apply]
          by_cases hi : i < m
          · rw [dite_eq_left hi, dite_eq_left hi]
            by_cases hj : j < m
            · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
              · simp [lp.single_apply]
              · intro k _ hkj; have hne : k.val ≠ j := fun h ↦ hkj (Fin.ext h)
                simp [lp.single_apply, hne]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · rw [dite_eq_right hj]
              exact Finset.sum_eq_zero fun k _ ↦ by
                have hne : k.val ≠ j := fun h ↦ hj (h ▸ k.isLt); simp [lp.single_apply, hne]
          · rw [dite_eq_right hi, dite_eq_right hi]; rfl
        rw [hblk_entry]
        split_ifs <;> [exact hF_le m (X _ _).property; exact N.zero_mem; exact N.zero_mem]
      · have hQ_entry : lpEntry (Qm m) i j =
            if i = j ∧ ¬ i < m then (1 : K →L[ℂ] K) else 0 := by
          ext x
          simp only [Qm, Pm, lpEntry_sub, lpEntry_one, lpEntry_apply,
            ContinuousLinearMap.comp_apply, one_apply_eq_self, lpIncl_apply,
            lpTruncIncl_apply, lpTruncProj_apply, sub_apply]
          by_cases hij : i = j
          · subst hij; by_cases hi : i < m <;> simp [hi, lp.single_apply]
          · by_cases hi : i < m <;> simp [hij, hi, lp.single_apply]
        rw [hQ_entry]; split_ifs <;> [exact N.one_mem; exact N.zero_mem]
    calc (⋃ m, (G m : Set (Hlp K →L[ℂ] Hlp K))).centralizer.centralizer
        ⊆ (VonNeumannAlgebra.lpMatrixVNA N : Set (Hlp K →L[ℂ] Hlp K)).centralizer.centralizer :=
          Set.centralizer_subset (Set.centralizer_subset hsub)
      _ = (VonNeumannAlgebra.lpMatrixVNA N : Set (Hlp K →L[ℂ] Hlp K)) :=
          (VonNeumannAlgebra.lpMatrixVNA N).centralizer_centralizer
  · intro A hA
    dsimp only [M']
    rw [← (adjoin (⋃ m, (G m : Set (Hlp K →L[ℂ] Hlp K)))).centralizer_centralizer]
    intro T hT
    have hE_mem (p q k : ℕ) (a : F k) :
        lpIncl p ∘L a.val ∘L lpCoord q ∈ G (max (max p q + 1) k) := by
      let m := max (max p q + 1) k
      have hp : p < m := lt_of_lt_of_le (Nat.lt_of_le_of_lt (le_max_left p q)
        (Nat.lt_succ_self _)) (le_max_left _ _)
      have hq : q < m := lt_of_lt_of_le (Nat.lt_of_le_of_lt (le_max_right p q)
        (Nat.lt_succ_self _)) (le_max_left _ _)
      let a' : F m := ⟨a.val, hmono (le_max_right _ _) a.property⟩
      let X : Fin m → Fin m → F m := fun i j ↦ if i.val = p ∧ j.val = q then a' else 0
      refine ⟨X, 0, ?_⟩; rw [zero_smul, add_zero]
      ext ξ i
      simp only [ContinuousLinearMap.comp_apply, lpIncl_apply, lpCoord_apply, block,
        lpTruncIncl_apply, ContinuousLinearMap.ofPiLpEntries_apply, lpTruncProj_apply]
      by_cases hi : i < m
      · rw [dite_eq_left hi]
        by_cases hip : i = p
        · subst hip
          rw [lp.single_apply, Pi.single_eq_same, Finset.sum_eq_single ⟨q, hq⟩]
          · simp [X, a']
          · intro j _ hjq; have hne : j.val ≠ q := fun h ↦ hjq (Fin.ext h); simp [X, hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [lp.single_apply, Pi.single_eq_of_ne hip]
          exact (Finset.sum_eq_zero fun j _ ↦ by simp [X, hip]).symm
      · have hne : i ≠ p := fun h ↦ hi (h ▸ hp)
        rw [dite_eq_right hi, lp.single_apply, Pi.single_eq_of_ne hne]
    have hcommE (p q i j : ℕ) :
        (if i = p then lpEntry T q j else 0) = if j = q then lpEntry T i p else 0 := by
      have hunit_mem : lpMatrixUnit (K := K) p q ∈ G (max (max p q + 1) 0) := by
        convert hE_mem p q 0 1 using 1
        ext ξ k; simp [lpMatrixUnit_def]
      have hTE := hT (lpMatrixUnit p q)
        (subset_adjoin _ (Set.mem_iUnion.mpr ⟨max (max p q + 1) 0, hunit_mem⟩))
      have h1 := congrArg (fun S : Hlp K →L[ℂ] Hlp K ↦ lpEntry S i j) hTE
      rwa [lpEntry_mul_lpMatrixUnit, lpEntry_lpMatrixUnit_mul] at h1
    let t : K →L[ℂ] K := lpEntry T 0 0
    have hT_eq : T = lp.ampliation ℕ 2 t := ext_lpEntry fun i j ↦ by
      rw [lpEntry_ampliation]
      by_cases hij : i = j
      · subst hij; simpa [t] using (hcommE i 0 i 0).symm
      · simpa [hij, eq_comm] using hcommE i i i j
    have ht_cent : t ∈ (⋃ k, (F k : Set (K →L[ℂ] K))).centralizer := by
      rintro a ⟨_, ⟨k, rfl⟩, ha⟩
      have hTE := hT (lpIncl 0 ∘L a ∘L lpCoord 0)
        (subset_adjoin _ (Set.mem_iUnion.mpr ⟨max (max 0 0 + 1) k, hE_mem 0 0 k ⟨a, ha⟩⟩))
      have h00 := congrArg (fun S : Hlp K →L[ℂ] Hlp K ↦ lpEntry S 0 0) hTE
      have hin0 (y : K) : lpCoord 0 (lpIncl (K := K) 0 y) = y := by
        simp [lpCoord_apply, lpIncl_apply, lp.single_apply]
      have hL : lpEntry ((lpIncl 0 ∘L a ∘L lpCoord 0) * T) 0 0 = a * t := by
        ext x
        change lpCoord 0 (lpIncl 0 (a (lpCoord 0 (T (lpIncl 0 x))))) = a (t x)
        rw [hin0]
        rfl
      have hR : lpEntry (T * (lpIncl 0 ∘L a ∘L lpCoord 0)) 0 0 = t * a := by
        ext x
        change lpCoord 0 (T (lpIncl 0 (a (lpCoord 0 (lpIncl 0 x))))) = t (a x)
        rw [hin0]
        rfl
      rw [hL, hR] at h00; exact h00
    have hTA : ∀ i j : ℕ, lpEntry A i j * t = t * lpEntry A i j := fun i j ↦ by
      have hmem := mem_lpMatrixVNA_iff.mp hA i j
      rw [← hadj, ← SetLike.mem_coe, coe_adjoin_iUnion_starSubalgebra] at hmem
      exact (hmem t ht_cent).symm
    have hcomm := ((commute_ampliation_iff A t).mpr fun i j ↦ hTA i j).symm
    exact hT_eq ▸ hcomm

end MatrixAFD

end VonNeumannAlgebra
