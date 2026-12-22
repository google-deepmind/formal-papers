module

public import PaperLib.Analysis.OperatorSystem.Basic

import PaperLib.Analysis.OperatorSystem.Duality

/-!
# Free Conic Duality and Helton–Klep–McCullough Containment

This module develops the coordinate duality and containment theory of abstract operator systems
on `EuclideanSpace ℂ (Fin d)`:
- **Free conic duality**: the free dual `OperatorSystemOrder.freeDual`, its level-one identification
  with `ProperCone.innerDual`, contravariance, biduality `C.freeDual.freeDual = C` proved via
  Effros–Winkler separation, interchange between `smallestOver` and `largestOver`, exact duality
  between `freeSpectrahedron` and `freeNumericalRange`, and the self-inclusion criterion
  `OperatorSystemOrder.freeDual_freeSpectrahedron_le_iff`.
- **Helton–Klep–McCullough free spectrahedron containment**: equivalence of free spectrahedron
  inclusion `freeSpectrahedron M ≤ freeSpectrahedron N`, reverse free numerical range inclusion
  `freeNumericalRange N ≤ freeNumericalRange M`, and existence of a finite Kraus congruence
  representation `N i = ∑ j, (V j)ᴴ * M i * V j`
  (`OperatorSystemOrder.freeSpectrahedron_le_iff_exists_kraus`).

## Main declarations

- `OperatorSystemOrder.freeDualSet`, `ProperCone.freeDualCone`, `OperatorSystemOrder.freeDual`,
  `OperatorSystemOrder.levelOne_freeDual`, `OperatorSystemOrder.freeDual_anti`,
  `OperatorSystemOrder.freeDual_freeDual`, `OperatorSystemOrder.freeDual_smallestOver`,
  `OperatorSystemOrder.freeDual_largestOver`, `OperatorSystemOrder.freeDual_freeNumericalRange`,
  `OperatorSystemOrder.freeDual_freeSpectrahedron`,
  `OperatorSystemOrder.freeDual_freeSpectrahedron_le_iff`:
  free conic dual of a coordinate operator system and its fundamental identities.
- `OperatorSystemOrder.freeNumericalRange_le_freeSpectrahedron_iff`,
  `OperatorSystemOrder.freeSpectrahedron_le_iff_freeNumericalRange_le`,
  `OperatorSystemOrder.freeSpectrahedron_le_iff_exists_kraus`,
  `OperatorSystemOrder.freeSpectrahedron_le_tfae`:
  Helton–Klep–McCullough free spectrahedron containment and Kraus representation.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Kronecker Matrix
  OperatorSystemOrder Topology
open OperatorSystemOrder

/-! ### Section 1: Free Conic Duality on `EuclideanSpace ℂ (Fin d)` -/

namespace OperatorSystemOrder

/-- Level-`s` carrier set of the free dual of an abstract operator system `C` on
`EuclideanSpace ℂ (Fin d)`, consisting of all `A` whose coordinate Kronecker pencil
`∑ i, B_i ⊗ₖ A_i` is positive semidefinite for every `t` and every `B ∈ C.cone t`. -/
def freeDualSet {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) (s : ℕ) :
    Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :=
  {A | ∀ (t : ℕ) (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
    B ∈ C.cone t →
      (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)).PosSemidef}

lemma freeDualSet_def {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) (s : ℕ) :
    freeDualSet C s =
      {A | ∀ (t : ℕ) (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
        B ∈ C.cone t →
          (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
            (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)).PosSemidef} := by rfl

@[simp, grind =]
lemma mem_freeDualSet_iff {d s : ℕ} {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ freeDualSet C s ↔
      ∀ (t : ℕ) (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
        B ∈ C.cone t →
          (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
            (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)).PosSemidef := .rfl

private lemma posSemidef_finsetSum {ι n : Type*} (s : Finset ι)
    {f : ι → Matrix n n ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_sum_kronecker_comm {d t s : ℕ}
    (X : Fin d → Matrix (Fin t) (Fin t) ℂ) (Y : Fin d → Matrix (Fin s) (Fin s) ℂ) :
    (∑ i : Fin d, X i ⊗ₖ Y i).PosSemidef ↔ (∑ i : Fin d, Y i ⊗ₖ X i).PosSemidef := by
  rw [← Matrix.posSemidef_submatrix_equiv (Equiv.prodComm (Fin s) (Fin t))]
  suffices h : (∑ i : Fin d, X i ⊗ₖ Y i).submatrix
      (Equiv.prodComm (Fin s) (Fin t)) (Equiv.prodComm (Fin s) (Fin t)) =
      ∑ i : Fin d, Y i ⊗ₖ X i by rw [h]
  ext ⟨p, a⟩ ⟨q, b⟩
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- `OperatorSystemOrder.freeDualSet` is invariant under `Matrix.hermCongr`. -/
theorem hermCongr_mem_freeDualSet {d s s' : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))}
    (hA : A ∈ freeDualSet C s) (W : Matrix (Fin s) (Fin s') ℂ) :
    Matrix.hermCongr W A ∈ freeDualSet C s' := by
  intro t B hB
  have h1 := (posSemidef_sum_kronecker_comm _ _).mp (hA t B hB)
  have hmem : Matrix.hermCongr W A ∈
      Matrix.freeSpectrahedralSet
        (fun i ↦ (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ)) s' :=
    hermCongr_mem_freeSpectrahedralSet (Matrix.mem_freeSpectrahedralSet_iff.mpr h1) W
  exact (posSemidef_sum_kronecker_comm _ _).mp (Matrix.mem_freeSpectrahedralSet_iff.mp hmem)

end OperatorSystemOrder

/-- Level-`s` proper convex cone of the free dual of `C` on `EuclideanSpace ℂ (Fin d)`. -/
def ProperCone.freeDualCone {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) (s : ℕ) :
    ProperCone ℝ (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) where
  carrier := OperatorSystemOrder.freeDualSet C s
  zero_mem' t B _ := by
    have hz : (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv d s 0 i : Matrix (Fin s) (Fin s) ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_zero]; simp
    rw [hz]; exact Matrix.PosSemidef.zero
  add_mem' {A₁ A₂} h₁ h₂ t B hB := by
    have hsum : (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s (A₁ + A₂) i : Matrix (Fin s) (Fin s) ℂ)) =
        (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s A₁ i : Matrix (Fin s) (Fin s) ℂ)) +
        (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s A₂ i : Matrix (Fin s) (Fin s) ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, Pi.add_apply, AddSubgroup.coe_add, Matrix.kronecker_add]
    rw [hsum]; exact (h₁ t B hB).add (h₂ t B hB)
  smul_mem' c A hA t B hB := by
    have hsmul : (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s (c • A) i : Matrix (Fin s) (Fin s) ℂ)) =
        (c : ℝ) • ∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) := by
      have hc : c • A = (c : ℝ) • A := rfl
      rw [hc, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext ⟨a, p⟩ ⟨b, q⟩
      change (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) a b *
          (((c : ℝ) • (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)) p q) =
        ((c : ℝ) • (((coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)))) (a, p) (b, q)
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul]
      ring
    rw [hsmul]; exact (hA t B hB).smul c.val_nonneg
  isClosed' := by
    have heq : OperatorSystemOrder.freeDualSet C s =
        ⋂ t : ℕ, ⋂ B : ↥(C.cone t : Set _),
          (ProperCone.freeSpectrahedralCone
            (fun i ↦ (coordHermMatrixEquiv d t B.val i : Matrix (Fin t) (Fin t) ℂ))
            (fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr
              (coordHermMatrixEquiv d t B.val i).prop) s :
            Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) := by
      ext A
      simp only [OperatorSystemOrder.mem_freeDualSet_iff, Set.mem_iInter,
        SetLike.mem_coe, ProperCone.mem_freeSpectrahedralCone_iff,
        Matrix.mem_freeSpectrahedralSet_iff]
      exact ⟨fun h t ⟨B, hB⟩ ↦
          (OperatorSystemOrder.posSemidef_sum_kronecker_comm _ _).mp (h t B hB),
        fun h t B hB ↦
          (OperatorSystemOrder.posSemidef_sum_kronecker_comm _ _).mp (h t ⟨B, hB⟩)⟩
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun B ↦
      (ProperCone.freeSpectrahedralCone _ _ s).isClosed

@[simp]
theorem ProperCone.coe_freeDualCone {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) (s : ℕ) :
    (ProperCone.freeDualCone C s :
      Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
      OperatorSystemOrder.freeDualSet C s := by rfl

@[simp, grind =]
lemma ProperCone.mem_freeDualCone_iff {d s : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ ProperCone.freeDualCone C s ↔ A ∈ OperatorSystemOrder.freeDualSet C s := .rfl

namespace OperatorSystemOrder

private lemma hermCongr_colVec_one_apply {d s : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))
    (v : Fin s → ℂ) (i : Fin d) :
    (coordHermMatrixEquiv d 1 (Matrix.hermCongr (Matrix.of fun p (_ : Fin 1) ↦ v p) A) i :
      Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      star v ⬝ᵥ ((coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) *ᵥ v) := by
  rw [coordHermMatrixEquiv_hermCongr, Matrix.coe_hermCongr_complex]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mem_freeDualSet_one_iff_innerDual {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)))
    (A : selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d)))) :
    A ∈ freeDualSet C 1 ↔
      euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv A) ∈
        ProperCone.innerDual
          (C.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap :
            Set (EuclideanSpace ℝ (Fin d))) := by
  let a := euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv A)
  rw [mem_freeDualSet_iff, ProperCone.mem_innerDual]
  refine ⟨fun h b hb ↦ ?_, fun h t B hB ↦ ?_⟩
  · have hb1 : Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm b) ∈
        C.cone 1 := (C.mem_levelOneCone_iff).mp hb
    have hpsd := h 1 _ hb1
    let eqv : Fin 1 ≃ Fin 1 × Fin 1 :=
      { toFun k := (k, 0), invFun := Prod.fst, left_inv _ := rfl,
        right_inv := fun ⟨_, q⟩ ↦ by fin_cases q; rfl }
    have hpsd1 := (Matrix.posSemidef_submatrix_equiv eqv).mpr hpsd
    have hquad := hpsd1.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℂ))
    have hval : (star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        (((∑ i : Fin d,
          (coordHermMatrixEquiv d 1
            (Matrix.hermOneContinuousLinearEquiv.symm
              ((euclideanSelfAdjointEquiv d).symm b)) i : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d 1 A i : Matrix (Fin 1) (Fin 1) ℂ)).submatrix eqv eqv) *ᵥ
            fun _ : Fin 1 ↦ (1 : ℂ))).re = inner ℝ b a := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, star_one, one_mul,
        Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, eqv,
        Equiv.coe_fn_mk, coordHermMatrixEquiv_one_apply, ContinuousLinearEquiv.apply_symm_apply,
        a, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.re_sum,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    have hre := (Complex.le_def.mp hquad).1
    rwa [Complex.zero_re, hval] at hre
  · let eqv : Fin t ≃ Fin t × Fin 1 :=
      { toFun k := (k, 0), invFun := Prod.fst, left_inv _ := rfl,
        right_inv := fun ⟨_, q⟩ ↦ by fin_cases q; rfl }
    rw [← Matrix.posSemidef_submatrix_equiv eqv]
    have hsub : (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv d 1 A i : Matrix (Fin 1) (Fin 1) ℂ)).submatrix eqv eqv =
        ∑ i : Fin d, (a.ofLp i : ℂ) •
          (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, eqv,
        Equiv.coe_fn_mk, coordHermMatrixEquiv_one_apply, a, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hB_herm : ∀ i : Fin d,
        (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ).IsHermitian :=
      fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv d t B i).prop
    have hherm : (∑ i : Fin d, (a.ofLp i : ℂ) •
        (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ)).IsHermitian := by
      rw [← Matrix.toMatrix_lmiHermCLM _ hB_herm a]
      exact (Matrix.lmiHermCLM _ hB_herm a).isHermitian_toMatrix
    refine ⟨hherm, fun v ↦ ?_⟩
    let Wv : Matrix (Fin t) (Fin 1) ℂ := Matrix.of fun p _ ↦ v p
    have hBv : Matrix.hermCongr Wv B ∈ C.cone 1 := C.hermCongr_mem hB Wv
    let bv : EuclideanSpace ℝ (Fin d) :=
      euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv (Matrix.hermCongr Wv B))
    have hbv_mem : bv ∈ C.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap := by
      change (euclideanSelfAdjointEquiv d).symm bv ∈ C.levelOneCone
      simpa [bv, C.mem_levelOneCone_iff] using hBv
    have hbv_coord (i : Fin d) :
        bv.ofLp i =
          (star v ⬝ᵥ ((coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) *ᵥ v)).re := by
      have h1 := coordHermMatrixEquiv_one_apply (Matrix.hermCongr Wv B) i 0 0
      have hre := congrArg Complex.re (h1.symm.trans (hermCongr_colVec_one_apply B v i))
      simpa [bv, Wv] using hre
    have hq_eq : star v ⬝ᵥ ((∑ i : Fin d, (a.ofLp i : ℂ) •
        (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ)) *ᵥ v) =
        ∑ i : Fin d, (a.ofLp i : ℂ) *
          (star v ⬝ᵥ ((coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) *ᵥ v)) := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    have hquad_im (i : Fin d) :
        (star v ⬝ᵥ ((coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) *ᵥ v)).im = 0 := by
      have hBi := hB_herm i
      have hst :
          star (star v ⬝ᵥ ((coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) *ᵥ v)) =
            star v ⬝ᵥ ((coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) *ᵥ v) := by
        simpa [Matrix.star_dotProduct, Matrix.star_mulVec, hBi.eq] using
          (Matrix.dotProduct_mulVec (star v)
            (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) v).symm
      exact Complex.conj_eq_iff_im.mp hst
    rw [hq_eq, Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
    refine ⟨?_, (Finset.sum_eq_zero fun i _ ↦ by simp [hquad_im i]).symm⟩
    have hre_sum : (∑ i : Fin d, ((a.ofLp i : ℂ) *
        (star v ⬝ᵥ ((coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) *ᵥ v))).re) =
        inner ℝ bv a := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_ofReal_mul, hbv_coord i, mul_comm]
    rw [hre_sum]
    exact h hbv_mem

private lemma smallestOver_le_freeDualCone {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)))
    (hDualReg : (ProperCone.innerDual
      (C.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap :
        Set (EuclideanSpace ℝ (Fin d)))).IsRegular) (s : ℕ) :
    (smallestOver _ hDualReg).cone s ≤ ProperCone.freeDualCone C s := by
  rintro A hA t B hB
  rw [mem_smallestOver_cone_iff, mem_smallestOverSet_iff] at hA
  obtain ⟨m, c, P, hc, hP, hA_eq⟩ := hA
  have hsum : (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)) =
      ∑ j : Fin m,
        (∑ i : Fin d, ((c j).ofLp i : ℂ) •
          (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ)) ⊗ₖ P j := by
    ext ⟨a, p⟩ ⟨b, q⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, hA_eq, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  refine posSemidef_finsetSum Finset.univ fun j _ ↦ ?_
  let A₁ : selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))) :=
    Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm (c j))
  have hA₁ : A₁ ∈ freeDualSet C 1 := by
    rw [mem_freeDualSet_one_iff_innerDual]
    simpa [A₁] using hc j
  have hpsd₁ := hA₁ t B hB
  let eqv : Fin t ≃ Fin t × Fin 1 :=
    { toFun k := (k, 0), invFun := Prod.fst, left_inv _ := rfl,
      right_inv := fun ⟨_, q⟩ ↦ by fin_cases q; rfl }
  have hpsd_t : (∑ i : Fin d, ((c j).ofLp i : ℂ) •
      (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ)).PosSemidef := by
    have hsub : (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv d 1 A₁ i : Matrix (Fin 1) (Fin 1) ℂ)).submatrix eqv eqv =
        ∑ i : Fin d, ((c j).ofLp i : ℂ) •
          (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, eqv,
        Equiv.coe_fn_mk, coordHermMatrixEquiv_one_apply, A₁, ContinuousLinearEquiv.apply_symm_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [← hsub, Matrix.posSemidef_submatrix_equiv]
    exact hpsd₁
  exact hpsd_t.kronecker (hP j)

private lemma freeDualCone_le_largestOver {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)))
    (hDualReg : (ProperCone.innerDual
      (C.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap :
        Set (EuclideanSpace ℝ (Fin d)))).IsRegular) (s : ℕ) :
    ProperCone.freeDualCone C s ≤ (largestOver _ hDualReg).cone s := by
  intro A hA
  rw [mem_largestOver_cone_iff]
  intro v
  let Wv : Matrix (Fin s) (Fin 1) ℂ := Matrix.of fun p _ ↦ v p
  have hAv : Matrix.hermCongr Wv A ∈ freeDualSet C 1 := hermCongr_mem_freeDualSet hA Wv
  rw [mem_freeDualSet_one_iff_innerDual] at hAv
  convert hAv using 1
  apply (WithLp.ext_iff 2).mpr; ext i
  have h1 := coordHermMatrixEquiv_one_apply (Matrix.hermCongr Wv A) i 0 0
  simpa [Wv] using (congrArg Complex.re (h1.symm.trans (hermCongr_colVec_one_apply A v i))).symm

private lemma isRegular_comap_homeomorph {E F : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    {K : ProperCone ℝ F} (hK : K.IsRegular) (e : E ≃L[ℝ] F) :
    (K.comap e.toContinuousLinearMap).IsRegular :=
  ⟨hK.isSalient.comap_of_injective e.injective, by
    rw [ProperCone.isSolid_iff]
    obtain ⟨u, hu⟩ := hK.isSolid
    refine ⟨e.symm u, ?_⟩
    have hpre : (K.comap e.toContinuousLinearMap : Set E) =
        e.toHomeomorph ⁻¹' (K : Set F) := rfl
    rw [hpre, ← Homeomorph.preimage_interior]
    simpa using hu⟩

/-- Every level cone `ProperCone.freeDualCone C s` of an abstract operator system `C` on
`EuclideanSpace ℂ (Fin d)` is regular. -/
theorem isRegular_freeDualCone {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) (s : ℕ) :
    (ProperCone.freeDualCone C s).IsRegular := by
  have hC₁ := isRegular_comap_homeomorph C.isRegular_levelOneCone (euclideanSelfAdjointEquiv d).symm
  have hDualReg := ProperCone.isRegular_innerDual_iff.mpr hC₁
  exact ⟨((largestOver _ hDualReg).isSalient s).anti (freeDualCone_le_largestOver C hDualReg s),
    ((smallestOver _ hDualReg).isSolid s).mono (smallestOver_le_freeDualCone C hDualReg s)⟩

/-- The **free conic dual** $\mathcal{C}^\vee$ of an abstract operator system `C` on
`EuclideanSpace ℂ (Fin d)`, with level-`s` proper cone `ProperCone.freeDualCone C s`. -/
def freeDual {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :
    OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) where
  cone s := ProperCone.freeDualCone C s
  isRegular' s := isRegular_freeDualCone C s
  hermCongr_mem' hA W := hermCongr_mem_freeDualSet hA W

@[simp]
theorem freeDual_cone {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) (s : ℕ) :
    (C.freeDual).cone s = ProperCone.freeDualCone C s := by rfl

@[grind =]
lemma mem_freeDual_cone_iff {d s : ℕ} {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ (C.freeDual).cone s ↔ A ∈ freeDualSet C s := .rfl

/-- At matrix level `1`, the free dual cone agrees with the Euclidean inner dual cone
`ProperCone.innerDual` of the level-one cone of `C`. -/
theorem levelOne_freeDual {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :
    (C.freeDual).levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap =
      ProperCone.innerDual
        (C.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap :
          Set (EuclideanSpace ℝ (Fin d))) := by
  ext a
  have h1 : a ∈ (C.freeDual).levelOneCone.comap
      (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ↔
      Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm a) ∈
        freeDualSet C 1 := C.freeDual.mem_levelOneCone_iff
  rw [h1, mem_freeDualSet_one_iff_innerDual]
  simp

/-- Contravariance of `OperatorSystemOrder.freeDual` with respect to operator-system inclusion. -/
theorem freeDual_anti {d : ℕ} {C D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    (h : C ≤ D) : D.freeDual ≤ C.freeDual :=
  fun _ _ hA t B hBC ↦ hA t B (h t hBC)

/-- Symmetry of the free conic pairing: `C ≤ D.freeDual` holds if and only if `D ≤ C.freeDual`. -/
theorem le_freeDual_iff_symm {d : ℕ}
    {C D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))} :
    C ≤ D.freeDual ↔ D ≤ C.freeDual :=
  ⟨fun h s _ hB t _ hA ↦ (posSemidef_sum_kronecker_comm _ _).mp (h t hA s _ hB),
   fun h s _ hA t _ hB ↦ (posSemidef_sum_kronecker_comm _ _).mp (h t hB s _ hA)⟩

/-- Canonical embedding of an operator system `C` into its free bidual `C.freeDual.freeDual`. -/
theorem le_freeDual_freeDual {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) : C ≤ C.freeDual.freeDual :=
  le_freeDual_iff_symm.mpr le_rfl

/-- **Free biduality theorem**: for every abstract operator system `C` on
`EuclideanSpace ℂ (Fin d)`, `C.freeDual.freeDual = C`. -/
@[simp]
theorem freeDual_freeDual {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) : C.freeDual.freeDual = C := by
  refine le_antisymm (fun s B hB ↦ ?_) (le_freeDual_freeDual C)
  by_contra hnot
  obtain ⟨S, hS_fs, hCS, hBS⟩ := exists_freeSpectrahedron_separating C s B hnot
  obtain ⟨r, M, hM, hReg, _, _, _, rfl⟩ := exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hS_fs
  have hM_dual : canonicalTupleGen M hM ∈ (freeSpectrahedron M hM hReg).freeDual.cone r := by
    intro t X hX
    rw [mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff] at hX
    simpa only [coordHermMatrixEquiv_canonicalTupleGen] using hX
  have hM_Cdual : canonicalTupleGen M hM ∈ C.freeDual.cone r :=
    freeDual_anti hCS r hM_dual
  have hBM := (posSemidef_sum_kronecker_comm _ _).mp (hB r (canonicalTupleGen M hM) hM_Cdual)
  apply hBS
  rw [mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff]
  simpa only [coordHermMatrixEquiv_canonicalTupleGen] using hBM

/-- Order-reversing equivalence property of `OperatorSystemOrder.freeDual`. -/
@[simp]
theorem freeDual_le_freeDual_iff {d : ℕ}
    {C D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))} :
    C.freeDual ≤ D.freeDual ↔ D ≤ C :=
  ⟨fun h ↦ by simpa using freeDual_anti h, freeDual_anti⟩

/-- `OperatorSystemOrder.freeDual` is an involution and hence injective. -/
theorem freeDual_injective (d : ℕ) :
    Function.Injective (freeDual : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) →
      OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :=
  Function.Involutive.injective freeDual_freeDual

/-- The free dual of `smallestOver C hC` is `largestOver` of `ProperCone.innerDual C`. -/
theorem freeDual_smallestOver {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) :
    (smallestOver C hC).freeDual =
      largestOver (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
        (ProperCone.isRegular_innerDual_iff.mpr hC) := by
  refine le_antisymm ?_ ?_
  · rw [le_largestOver_iff, levelOne_freeDual, levelOne_smallestOver]
  · rw [← le_freeDual_iff_symm]
    rw [smallestOver_le_iff, levelOne_freeDual, levelOne_largestOver,
      ProperCone.innerDual_innerDual]

/-- The free dual of `largestOver C hC` is `smallestOver` of `ProperCone.innerDual C`. -/
theorem freeDual_largestOver {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) :
    (largestOver C hC).freeDual =
      smallestOver (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
        (ProperCone.isRegular_innerDual_iff.mpr hC) := by
  let C' := ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))
  have hC' : C'.IsRegular := ProperCone.isRegular_innerDual_iff.mpr hC
  have h1 := congrArg freeDual (freeDual_smallestOver C' hC')
  rw [freeDual_freeDual] at h1
  have hCC : largestOver (ProperCone.innerDual (C' : Set (EuclideanSpace ℝ (Fin d))))
      (ProperCone.isRegular_innerDual_iff.mpr hC') = largestOver C hC := by
    ext s A
    simp only [mem_largestOver_cone_iff, C', ProperCone.innerDual_innerDual]
  rw [hCC] at h1
  exact h1.symm

/-- The free dual of the coordinate free numerical range `freeNumericalRange M hM hReg` equals the
coordinate free spectrahedron `freeSpectrahedron M hM hReg`. -/
theorem freeDual_freeNumericalRange {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeNumericalRange M hM hReg).freeDual = freeSpectrahedron M hM hReg := by
  refine le_antisymm (fun s A hA ↦ ?_) ?_
  · have hgen : canonicalTupleGen M hM ∈ (freeNumericalRange M hM hReg).cone r := by
      rw [mem_freeNumericalRange_cone_iff, Matrix.mem_congruenceConeSet_iff]
      refine ⟨1, fun _ ↦ 1, fun i ↦ ?_⟩
      simp [coordHermMatrixEquiv_canonicalTupleGen]
    have hpsd := (posSemidef_sum_kronecker_comm _ _).mp (hA r _ hgen)
    rw [mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff]
    simpa only [coordHermMatrixEquiv_canonicalTupleGen] using hpsd
  · rw [← le_freeDual_iff_symm, freeNumericalRange_le_iff]
    intro t B hB
    rw [mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff] at hB
    simpa only [coordHermMatrixEquiv_canonicalTupleGen] using hB

/-- The free dual of the coordinate free spectrahedron `freeSpectrahedron M hM hReg` equals the
coordinate free numerical range `freeNumericalRange M hM hReg`. -/
theorem freeDual_freeSpectrahedron {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeSpectrahedron M hM hReg).freeDual = freeNumericalRange M hM hReg := by
  rw [← freeDual_freeNumericalRange M hM hReg, freeDual_freeDual]

/-- `S(M)^∨ ≤ S(M)` holds if and only if the self-Kronecker pencil `∑ i, M i ⊗ₖ M i` is positive
semidefinite. -/
theorem freeDual_freeSpectrahedron_le_iff {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeSpectrahedron M hM hReg).freeDual ≤ freeSpectrahedron M hM hReg ↔
      (∑ i : Fin d, M i ⊗ₖ M i).PosSemidef := by
  rw [freeDual_freeSpectrahedron, freeNumericalRange_le_iff, mem_freeSpectrahedron_cone_iff,
    Matrix.mem_freeSpectrahedralSet_iff]
  simp only [coordHermMatrixEquiv_canonicalTupleGen]

/-! ### Section 2: Helton–Klep–McCullough Free Spectrahedron Containment -/

/-- A coordinate free numerical range `freeNumericalRange M` is contained in a coordinate free
spectrahedron `freeSpectrahedron N` if and only if `∑ i, M i ⊗ₖ N i` is positive semidefinite. -/
theorem freeNumericalRange_le_freeSpectrahedron_iff {d r₁ r₂ : ℕ}
    (M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hRegM : (ProperCone.spectrahedralCone M hM).IsRegular)
    (N : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hRegN : (ProperCone.spectrahedralCone N hN).IsRegular) :
    freeNumericalRange M hM hRegM ≤ freeSpectrahedron N hN hRegN ↔
      (∑ i : Fin d, M i ⊗ₖ N i).PosSemidef := by
  rw [freeNumericalRange_le_iff, mem_freeSpectrahedron_cone_iff,
    Matrix.mem_freeSpectrahedralSet_iff]
  simp only [coordHermMatrixEquiv_canonicalTupleGen]

/-- Containment of coordinate free spectrahedra `S(M) ≤ S(N)` is equivalent to reverse containment
`W(N) ≤ W(M)` of the corresponding coordinate free numerical ranges. -/
theorem freeSpectrahedron_le_iff_freeNumericalRange_le {d r₁ r₂ : ℕ}
    (M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hRegM : (ProperCone.spectrahedralCone M hM).IsRegular)
    (N : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hRegN : (ProperCone.spectrahedralCone N hN).IsRegular) :
    freeSpectrahedron M hM hRegM ≤ freeSpectrahedron N hN hRegN ↔
      freeNumericalRange N hN hRegN ≤ freeNumericalRange M hM hRegM := by
  rw [← freeDual_le_freeDual_iff, freeDual_freeSpectrahedron, freeDual_freeSpectrahedron]

/-- **Helton–Klep–McCullough free spectrahedron containment**: `S(M) ≤ S(N)` holds if and only if
there exist finitely many rectangular Kraus matrices `V j : Matrix (Fin r₁) (Fin r₂) ℂ` such that
`∑ j, (V j)ᴴ * M i * V j = N i` for every coordinate `i : Fin d`. -/
theorem freeSpectrahedron_le_iff_exists_kraus {d r₁ r₂ : ℕ}
    (M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hRegM : (ProperCone.spectrahedralCone M hM).IsRegular)
    (N : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hRegN : (ProperCone.spectrahedralCone N hN).IsRegular) :
    freeSpectrahedron M hM hRegM ≤ freeSpectrahedron N hN hRegN ↔
      ∃ (m : ℕ) (V : Fin m → Matrix (Fin r₁) (Fin r₂) ℂ),
        ∀ i : Fin d, ∑ j : Fin m, (V j)ᴴ * M i * V j = N i := by
  rw [freeSpectrahedron_le_iff_freeNumericalRange_le, freeNumericalRange_le_iff,
    mem_freeNumericalRange_cone_iff, Matrix.mem_congruenceConeSet_iff]
  simp only [coordHermMatrixEquiv_canonicalTupleGen]
  exact ⟨fun ⟨m, V, hV⟩ ↦ ⟨m, V, fun i ↦ (hV i).symm⟩,
    fun ⟨m, V, hV⟩ ↦ ⟨m, V, fun i ↦ (hV i).symm⟩⟩

/-- Three-way equivalence (`List.TFAE`) for Helton–Klep–McCullough free spectrahedron containment:
(1) `S(M) ≤ S(N)`, (2) `W(N) ≤ W(M)`, and (3) finite Kraus congruence representation of `N` from
`M`. -/
theorem freeSpectrahedron_le_tfae {d r₁ r₂ : ℕ}
    (M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hRegM : (ProperCone.spectrahedralCone M hM).IsRegular)
    (N : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hRegN : (ProperCone.spectrahedralCone N hN).IsRegular) :
    List.TFAE
      [freeSpectrahedron M hM hRegM ≤ freeSpectrahedron N hN hRegN,
       freeNumericalRange N hN hRegN ≤ freeNumericalRange M hM hRegM,
       ∃ (m : ℕ) (V : Fin m → Matrix (Fin r₁) (Fin r₂) ℂ),
         ∀ i : Fin d, ∑ j : Fin m, (V j)ᴴ * M i * V j = N i] := by
  tfae_have 1 ↔ 2 := freeSpectrahedron_le_iff_freeNumericalRange_le M hM hRegM N hN hRegN
  tfae_have 1 ↔ 3 := freeSpectrahedron_le_iff_exists_kraus M hM hRegM N hN hRegN
  tfae_finish

end OperatorSystemOrder

end
