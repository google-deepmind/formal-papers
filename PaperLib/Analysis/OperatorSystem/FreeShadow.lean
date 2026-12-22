module

public import PaperLib.Analysis.OperatorSystem.Basic

import PaperLib.Analysis.OperatorSystem.FreeDuality

/-!
# Free Spectrahedral Shadows and Free Dual Shadow Cones

This module defines coordinate free spectrahedral shadows (spectrahedrops) on
`EuclideanSpace ℂ (Fin d)`, their levelwise free dual cones, and the resulting operator system
`OperatorSystemOrder.freeDualShadow` when the closed level-one shadow cone is salient:
- **Shadow and dual-shadow sets**: `Matrix.freeSpectrahedralShadowSet` projects a coordinate free
  spectrahedron `Matrix.freeSpectrahedralSet MN s` onto its first `d` coordinates, while
  `Matrix.freeDualShadowSet` collects Hermitian tuples pairing positively with every shadow element
  across all matrix levels.
- **Closed level-one shadow and dual-shadow cones**: `ProperCone.closedShadowCone` and
  `ProperCone.freeDualShadowCone`, together with the level-one duality identification
  `OperatorSystemOrder.levelOne_freeDualShadowCone_eq_innerDual` and the PSD-block characterization
  `OperatorSystemOrder.mem_freeDualShadowSet_iff_exists_psd_block`.
- **Dual-shadow operator system**: `OperatorSystemOrder.IsFreeSpectrahedralShadow`,
  `OperatorSystemOrder.freeDualShadow`, and inclusion of every coordinate and abstract free
  spectrahedron among free spectrahedral shadows.

## Main declarations

- `Matrix.freeSpectrahedralShadowSet`, `Matrix.freeDualShadowSet`: coordinate free spectrahedral
  shadow and its levelwise free dual set.
- `ProperCone.closedShadowCone`, `ProperCone.freeDualShadowCone`: proper cones at level one and at
  general matrix levels.
- `OperatorSystemOrder.IsFreeSpectrahedralShadow`, `OperatorSystemOrder.freeDualShadow`,
  `OperatorSystemOrder.isFreeSpectrahedralShadow_freeSpectrahedron`,
  `OperatorSystemOrder.IsFreeSpectrahedron.isFreeSpectrahedralShadow`,
  `OperatorSystemOrder.levelOne_freeDualShadowCone_eq_innerDual`,
  `OperatorSystemOrder.mem_freeDualShadowSet_iff_exists_psd_block`:
  shadow operator-system predicate, dual-shadow construction, level-one inner duality, and block PSD
  characterization.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology
open OperatorSystemOrder

/-! ### Coordinate Free Spectrahedral Shadows and Free Dual Shadow Sets -/

/-- Level-`s` coordinate free spectrahedral shadow of a matrix tuple
`MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ`, obtained by projecting
`Matrix.freeSpectrahedralSet MN s` onto its first `d` coordinates via `Fin.castAdd e`. -/
def Matrix.freeSpectrahedralShadowSet {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :=
  {A | ∃ AB ∈ Matrix.freeSpectrahedralSet MN s,
    ∀ i : Fin d, coordHermMatrixEquiv d s A i =
      coordHermMatrixEquiv (d + e) s AB (Fin.castAdd e i)}

lemma Matrix.freeSpectrahedralShadowSet_def {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    Matrix.freeSpectrahedralShadowSet MN s =
      {A | ∃ AB ∈ Matrix.freeSpectrahedralSet MN s,
        ∀ i : Fin d, coordHermMatrixEquiv d s A i =
          coordHermMatrixEquiv (d + e) s AB (Fin.castAdd e i)} := by rfl

@[simp, grind =]
lemma Matrix.mem_freeSpectrahedralShadowSet_iff {d e r s : ℕ}
    {MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ Matrix.freeSpectrahedralShadowSet MN s ↔
      ∃ AB ∈ Matrix.freeSpectrahedralSet MN s,
        ∀ i : Fin d, coordHermMatrixEquiv d s A i =
          coordHermMatrixEquiv (d + e) s AB (Fin.castAdd e i) := .rfl

/-- Level-`s` free dual set of `Matrix.freeSpectrahedralShadowSet MN`, consisting of all `A`
pairing positively with every `B ∈ Matrix.freeSpectrahedralShadowSet MN t` at all levels `t`. -/
def Matrix.freeDualShadowSet {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :=
  {A | ∀ (t : ℕ) (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
    B ∈ Matrix.freeSpectrahedralShadowSet MN t →
      (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)).PosSemidef}

lemma Matrix.freeDualShadowSet_def {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    Matrix.freeDualShadowSet MN s =
      {A | ∀ (t : ℕ) (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
        B ∈ Matrix.freeSpectrahedralShadowSet MN t →
          (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
            (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)).PosSemidef} := by rfl

@[simp, grind =]
lemma Matrix.mem_freeDualShadowSet_iff {d e r s : ℕ}
    {MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ Matrix.freeDualShadowSet MN s ↔
      ∀ (t : ℕ) (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
        B ∈ Matrix.freeSpectrahedralShadowSet MN t →
          (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
            (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)).PosSemidef := .rfl

namespace OperatorSystemOrder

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

private def euclidProjCLM (d e : ℕ) :
    EuclideanSpace ℝ (Fin (d + e)) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun ab := WithLp.toLp 2 fun i ↦ ab.ofLp (Fin.castAdd e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castAdd e i))

@[simp]
private lemma euclidProjCLM_apply (d e : ℕ) (ab : EuclideanSpace ℝ (Fin (d + e))) (i : Fin d) :
    (euclidProjCLM d e ab).ofLp i = ab.ofLp (Fin.castAdd e i) := rfl

private def finAddCasesZeroCLM (d e s : ℕ) :
    (Fin d → selfAdjoint (Matrix (Fin s) (Fin s) ℂ)) →L[ℝ]
      (Fin (d + e) → selfAdjoint (Matrix (Fin s) (Fin s) ℂ)) where
  toFun F := Fin.addCases F (fun _ ↦ 0)
  map_add' F₁ F₂ := by
    ext k : 1; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  map_smul' c F := by
    ext k : 1; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  cont := continuous_pi fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [finSumFinEquiv_apply_left] using continuous_apply i
    · simpa [finSumFinEquiv_apply_right] using
        (continuous_const : Continuous fun _ :
          (Fin d → selfAdjoint (Matrix (Fin s) (Fin s) ℂ)) ↦
          (0 : selfAdjoint (Matrix (Fin s) (Fin s) ℂ)))

private def coordZeroPadCLM (d e s : ℕ) :
    selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) →L[ℝ]
      selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin (d + e)))) :=
  ((coordHermMatrixEquiv (d + e) s).symm.toContinuousLinearMap.comp
    (finAddCasesZeroCLM d e s)).comp (coordHermMatrixEquiv d s).toContinuousLinearMap

@[simp]
private lemma coordHermMatrixEquiv_coordZeroPadCLM_castAdd (d e s : ℕ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) (i : Fin d) :
    coordHermMatrixEquiv (d + e) s (coordZeroPadCLM d e s A) (Fin.castAdd e i) =
      coordHermMatrixEquiv d s A i := by
  have h : coordHermMatrixEquiv (d + e) s (coordZeroPadCLM d e s A) =
      Fin.addCases (coordHermMatrixEquiv d s A) (fun _ ↦ 0) := by
    dsimp only [coordZeroPadCLM, finAddCasesZeroCLM, ContinuousLinearMap.coe_comp,
      Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    exact (coordHermMatrixEquiv (d + e) s).apply_symm_apply _
  simp [h]

@[simp]
private lemma coordHermMatrixEquiv_coordZeroPadCLM_natAdd (d e s : ℕ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) (j : Fin e) :
    coordHermMatrixEquiv (d + e) s (coordZeroPadCLM d e s A) (Fin.natAdd d j) = 0 := by
  have h : coordHermMatrixEquiv (d + e) s (coordZeroPadCLM d e s A) =
      Fin.addCases (coordHermMatrixEquiv d s A) (fun _ ↦ 0) := by
    dsimp only [coordZeroPadCLM, finAddCasesZeroCLM, ContinuousLinearMap.coe_comp,
      Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    exact (coordHermMatrixEquiv (d + e) s).apply_symm_apply _
  simp [h]

private lemma coordZeroPadCLM_injective (d e s : ℕ) :
    Function.Injective (coordZeroPadCLM d e s) := fun A₁ A₂ h ↦ by
  apply (coordHermMatrixEquiv d s).injective; ext i : 1
  have hi := congrArg (fun X ↦ coordHermMatrixEquiv (d + e) s X (Fin.castAdd e i)) h
  simpa using hi

private lemma coordZeroPadCLM_hermCongr {d e s s' : ℕ} (W : Matrix (Fin s) (Fin s') ℂ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    coordZeroPadCLM d e s' (Matrix.hermCongr W A) =
      Matrix.hermCongr W (coordZeroPadCLM d e s A) := by
  apply (coordHermMatrixEquiv (d + e) s').injective; ext k : 1
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp [finSumFinEquiv_apply_left, coordHermMatrixEquiv_hermCongr]
  · simp [finSumFinEquiv_apply_right, coordHermMatrixEquiv_hermCongr]

private lemma mem_freeDualShadowSet_iff_zeroPad_mem {d e r s : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    A ∈ Matrix.freeDualShadowSet MN s ↔
      coordZeroPadCLM d e s A ∈ (freeNumericalRange MN hMN hRegMN).cone s := by
  rw [← freeDual_freeSpectrahedron MN hMN hRegMN, mem_freeDual_cone_iff, mem_freeDualSet_iff,
    Matrix.mem_freeDualShadowSet_iff]
  refine ⟨fun h t BC hBC ↦ ?_, fun h t B ⟨BC, hBC, hB_eq⟩ ↦ ?_⟩
  · rw [mem_freeSpectrahedron_cone_iff] at hBC
    let B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d))) :=
      (coordHermMatrixEquiv d t).symm
        (fun i ↦ coordHermMatrixEquiv (d + e) t BC (Fin.castAdd e i))
    have hB_sh : B ∈ Matrix.freeSpectrahedralShadowSet MN t :=
      ⟨BC, hBC, fun i ↦ by simp [B]⟩
    have hpsd := h t B hB_sh
    have heq : (∑ k : Fin (d + e),
          (coordHermMatrixEquiv (d + e) t BC k : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv (d + e) s (coordZeroPadCLM d e s A) k :
            Matrix (Fin s) (Fin s) ℂ)) =
        ∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) := by
      rw [Fin.sum_univ_add]
      simp [B]
    rw [heq]; exact hpsd
  · have hBC' : BC ∈ (freeSpectrahedron MN hMN hRegMN).cone t :=
      (mem_freeSpectrahedron_cone_iff).mpr hBC
    have hpsd := h t BC hBC'
    have heq : (∑ i : Fin d, (coordHermMatrixEquiv d t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)) =
        ∑ k : Fin (d + e),
          (coordHermMatrixEquiv (d + e) t BC k : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv (d + e) s (coordZeroPadCLM d e s A) k :
            Matrix (Fin s) (Fin s) ℂ) := by
      rw [Fin.sum_univ_add]
      simp [hB_eq]
    rw [heq]; exact hpsd

end OperatorSystemOrder

/-! ### Closed Level-One Shadow Cone and Free Dual Shadow Cone -/

/-- Closure of the level-one coordinate projection of `ProperCone.spectrahedralCone MN hMN` in
`EuclideanSpace ℝ (Fin d)` as a proper convex cone. -/
def ProperCone.closedShadowCone {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := closure
    ((fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
      WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)) ''
        Matrix.spectrahedralCone MN)
  zero_mem' := subset_closure ⟨0, by
    rw [← ProperCone.coe_spectrahedralCone MN hMN]
    exact (ProperCone.spectrahedralCone MN hMN).zero_mem, rfl⟩
  add_mem' {x y} hx hy := by
    have hS : ((fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
        WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)) ''
          Matrix.spectrahedralCone MN) =
        (OperatorSystemOrder.euclidProjCLM d e) ''
          (ProperCone.spectrahedralCone MN hMN : Set _) := by
      rw [ProperCone.coe_spectrahedralCone MN hMN]; rfl
    rw [hS] at hx hy ⊢
    rw [Metric.mem_closure_iff] at hx hy ⊢
    intro ε hε
    obtain ⟨x₁, ⟨ab₁, hab₁, rfl⟩, hx₁⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨y₁, ⟨ab₂, hab₂, rfl⟩, hy₁⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨OperatorSystemOrder.euclidProjCLM d e (ab₁ + ab₂),
      ⟨ab₁ + ab₂, (ProperCone.spectrahedralCone MN hMN).add_mem hab₁ hab₂, rfl⟩, ?_⟩
    rw [map_add]
    calc dist (x + y)
          (OperatorSystemOrder.euclidProjCLM d e ab₁ +
            OperatorSystemOrder.euclidProjCLM d e ab₂)
        ≤ dist x (OperatorSystemOrder.euclidProjCLM d e ab₁) +
          dist y (OperatorSystemOrder.euclidProjCLM d e ab₂) := dist_add_add_le _ _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hx₁ hy₁
      _ = ε := add_halves ε
  smul_mem' c x hx := by
    have hS : ((fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
        WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)) ''
          Matrix.spectrahedralCone MN) =
        (OperatorSystemOrder.euclidProjCLM d e) ''
          (ProperCone.spectrahedralCone MN hMN : Set _) := by
      rw [ProperCone.coe_spectrahedralCone MN hMN]; rfl
    rw [hS] at hx ⊢
    rcases eq_or_lt_of_le c.val_nonneg with hc0 | hc_pos
    · have hc0' : (c : ℝ) = 0 := hc0.symm
      change (c : ℝ) • x ∈ _
      rw [hc0', zero_smul]
      exact subset_closure
        ⟨0, (ProperCone.spectrahedralCone MN hMN).zero_mem, map_zero _⟩
    · rw [Metric.mem_closure_iff] at hx ⊢
      intro ε hε
      obtain ⟨x₁, ⟨ab₁, hab₁, rfl⟩, hx₁⟩ := hx (ε / (c : ℝ)) (div_pos hε hc_pos)
      refine ⟨OperatorSystemOrder.euclidProjCLM d e ((c : ℝ) • ab₁),
        ⟨(c : ℝ) • ab₁, (ProperCone.spectrahedralCone MN hMN).smul_mem hab₁ c.val_nonneg, rfl⟩, ?_⟩
      change dist ((c : ℝ) • x)
          (OperatorSystemOrder.euclidProjCLM d e ((c : ℝ) • ab₁)) < ε
      rw [map_smul, dist_smul₀, Real.norm_of_nonneg c.val_nonneg]
      exact (mul_lt_mul_of_pos_left hx₁ hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')
  isClosed' := isClosed_closure

@[simp]
theorem ProperCone.coe_closedShadowCone {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian) :
    (ProperCone.closedShadowCone MN hMN : Set (EuclideanSpace ℝ (Fin d))) =
      closure ((fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
        WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)) ''
          Matrix.spectrahedralCone MN) := by rfl

@[simp, grind =]
lemma ProperCone.mem_closedShadowCone_iff {d e r : ℕ}
    {MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ} {hMN : ∀ k, (MN k).IsHermitian}
    {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ ProperCone.closedShadowCone MN hMN ↔
      a ∈ closure ((fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
        WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)) ''
          Matrix.spectrahedralCone MN) := .rfl

/-- Level-`s` proper cone of the free dual of `Matrix.freeSpectrahedralShadowSet MN`. -/
def ProperCone.freeDualShadowCone {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular) (s : ℕ) :
    ProperCone ℝ (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) where
  carrier := Matrix.freeDualShadowSet MN s
  zero_mem' := by
    rw [OperatorSystemOrder.mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN, map_zero]
    exact ((OperatorSystemOrder.freeNumericalRange MN hMN hRegMN).cone s).zero_mem
  add_mem' {A₁ A₂} h₁ h₂ := by
    rw [OperatorSystemOrder.mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN] at h₁ h₂ ⊢
    rw [map_add]
    exact ((OperatorSystemOrder.freeNumericalRange MN hMN hRegMN).cone s).add_mem h₁ h₂
  smul_mem' c A hA := by
    rw [OperatorSystemOrder.mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN] at hA ⊢
    change OperatorSystemOrder.coordZeroPadCLM d e s ((c : ℝ) • A) ∈ _
    rw [map_smul]
    exact ((OperatorSystemOrder.freeNumericalRange MN hMN hRegMN).cone s).smul_mem hA c.val_nonneg
  isClosed' := by
    have heq : Matrix.freeDualShadowSet MN s =
        (OperatorSystemOrder.coordZeroPadCLM d e s) ⁻¹'
          ((OperatorSystemOrder.freeNumericalRange MN hMN hRegMN).cone s : Set _) :=
      Set.ext (OperatorSystemOrder.mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN)
    rw [heq]
    exact ((OperatorSystemOrder.freeNumericalRange MN hMN hRegMN).cone s).isClosed.preimage
      (OperatorSystemOrder.coordZeroPadCLM d e s).continuous

@[simp]
theorem ProperCone.coe_freeDualShadowCone {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular) (s : ℕ) :
    (ProperCone.freeDualShadowCone MN hMN hRegMN s :
      Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
      Matrix.freeDualShadowSet MN s := by rfl

@[simp, grind =]
lemma ProperCone.mem_freeDualShadowCone_iff {d e r s : ℕ}
    {MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ} {hMN : ∀ k, (MN k).IsHermitian}
    {hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ ProperCone.freeDualShadowCone MN hMN hRegMN s ↔ A ∈ Matrix.freeDualShadowSet MN s := .rfl

namespace OperatorSystemOrder

/-- An abstract operator system `C` on `EuclideanSpace ℂ (Fin d)` is a **free spectrahedral
shadow** if there exist an auxiliary dimension `e`, matrix size `r`, and Hermitian tuple
`MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ` with regular classical spectrahedral cone such that
every level cone `C.cone s` equals `Matrix.freeSpectrahedralShadowSet MN s`. -/
def IsFreeSpectrahedralShadow {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) : Prop :=
  ∃ (e r : ℕ) (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ)
    (hMN : ∀ k, (MN k).IsHermitian),
    (ProperCone.spectrahedralCone MN hMN).IsRegular ∧
    ∀ s : ℕ,
      (C.cone s : Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
        Matrix.freeSpectrahedralShadowSet MN s

lemma isFreeSpectrahedralShadow_def {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :
    C.IsFreeSpectrahedralShadow =
      ∃ (e r : ℕ) (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ)
        (hMN : ∀ k, (MN k).IsHermitian),
        (ProperCone.spectrahedralCone MN hMN).IsRegular ∧
        ∀ s : ℕ,
          (C.cone s : Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
            Matrix.freeSpectrahedralShadowSet MN s := by rfl

@[simp, grind =]
lemma isFreeSpectrahedralShadow_iff {d : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))} :
    C.IsFreeSpectrahedralShadow ↔
      ∃ (e r : ℕ) (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ)
        (hMN : ∀ k, (MN k).IsHermitian),
        (ProperCone.spectrahedralCone MN hMN).IsRegular ∧
        ∀ s : ℕ,
          (C.cone s : Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
            Matrix.freeSpectrahedralShadowSet MN s := .rfl

private lemma isRegular_reindexed_zero_pad {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    let eqv : Fin (d + 0) ≃ Fin d := finCongr (Nat.add_zero d)
    (ProperCone.spectrahedralCone (fun k : Fin (d + 0) ↦ M (eqv k))
      (fun k ↦ hM (eqv k))).IsRegular := by
  let eqv : Fin (d + 0) ≃ Fin d := finCongr (Nat.add_zero d)
  let eL : EuclideanSpace ℝ (Fin (d + 0)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.toContinuousLinearEquiv
      ((WithLp.linearEquiv 2 ℝ (Fin (d + 0) → ℝ)).trans
        ((LinearEquiv.funCongrLeft ℝ ℝ eqv.symm).trans
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm))
  have hSpec : ProperCone.spectrahedralCone (fun k : Fin (d + 0) ↦ M (eqv k))
      (fun k ↦ hM (eqv k)) =
      (ProperCone.spectrahedralCone M hM).comap eL.toContinuousLinearMap := by
    ext ab
    simp only [ProperCone.mem_spectrahedralCone_iff, ProperCone.mem_comap]
    suffices h : (∑ k : Fin (d + 0), (ab.ofLp k : ℂ) • M (eqv k)) =
        ∑ i : Fin d, ((eL.toContinuousLinearMap ab).ofLp i : ℂ) • M i by rw [h]
    rw [← eqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : (eL.toContinuousLinearMap ab).ofLp i = ab.ofLp (eqv.symm i) := rfl
    rw [he, Equiv.apply_symm_apply]
  dsimp only
  rw [hSpec]
  exact isRegular_comap_homeomorph hReg eL

/-- Every coordinate free spectrahedron `freeSpectrahedron M hM hReg` is a free spectrahedral
shadow (with auxiliary dimension `e = 0`). -/
theorem isFreeSpectrahedralShadow_freeSpectrahedron {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeSpectrahedron M hM hReg).IsFreeSpectrahedralShadow := by
  let eqv : Fin (d + 0) ≃ Fin d := finCongr (Nat.add_zero d)
  let MN : Fin (d + 0) → Matrix (Fin r) (Fin r) ℂ := fun k ↦ M (eqv k)
  have hMN : ∀ k, (MN k).IsHermitian := fun k ↦ hM (eqv k)
  have hcast : ∀ i : Fin d, eqv (Fin.castAdd 0 i) = i := fun _ ↦ by ext; rfl
  have hRegMN := isRegular_reindexed_zero_pad M hM hReg
  refine ⟨0, r, MN, hMN, hRegMN, fun s ↦ Set.ext fun A ↦ ?_⟩
  rw [SetLike.mem_coe, mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralShadowSet_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨AB, hAB, hEq⟩ ↦ ?_⟩
  · let AB : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin (d + 0)))) :=
      (coordHermMatrixEquiv (d + 0) s).symm
        (fun k ↦ coordHermMatrixEquiv d s A (eqv k))
    refine ⟨AB, ?_, fun i ↦ ?_⟩
    · rw [Matrix.mem_freeSpectrahedralSet_iff] at hA ⊢
      suffices h : (∑ k : Fin (d + 0),
            (coordHermMatrixEquiv (d + 0) s AB k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ MN k) =
          ∑ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ M i by
        rwa [h]
      rw [← eqv.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hAB_i : coordHermMatrixEquiv (d + 0) s AB (eqv.symm i) =
          coordHermMatrixEquiv d s A i := by
        dsimp only [AB]
        rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hAB_i]; simp [MN]
    · have hAB_i : coordHermMatrixEquiv (d + 0) s AB (Fin.castAdd 0 i) =
          coordHermMatrixEquiv d s A (eqv (Fin.castAdd 0 i)) :=
        congrFun ((coordHermMatrixEquiv (d + 0) s).apply_symm_apply _) (Fin.castAdd 0 i)
      rw [hAB_i, hcast i]
  · rw [Matrix.mem_freeSpectrahedralSet_iff] at hAB ⊢
    suffices h : (∑ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ M i) =
        ∑ k : Fin (d + 0),
          (coordHermMatrixEquiv (d + 0) s AB k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ MN k by
      rwa [h]
    rw [← eqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : eqv.symm i = Fin.castAdd 0 i := by ext; rfl
    rw [hi, ← hEq i]
    dsimp only [MN]
    rw [hcast i]

/-- Every abstract operator system satisfying `IsFreeSpectrahedron` is a free spectrahedral
shadow. -/
theorem IsFreeSpectrahedron.isFreeSpectrahedralShadow {d : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))} (hC : C.IsFreeSpectrahedron) :
    C.IsFreeSpectrahedralShadow := by
  obtain ⟨r, M, hM, hReg, _, _, _, rfl⟩ := exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hC
  exact isFreeSpectrahedralShadow_freeSpectrahedron M hM hReg

/-- At matrix level `1`, the free dual shadow cone `ProperCone.freeDualShadowCone MN hMN hRegMN 1`
identifies with the Euclidean inner dual of `ProperCone.closedShadowCone MN hMN`. -/
theorem levelOne_freeDualShadowCone_eq_innerDual {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular) :
    (ProperCone.freeDualShadowCone MN hMN hRegMN 1).comap
        (Matrix.hermOneContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap) =
      ProperCone.innerDual
        (ProperCone.closedShadowCone MN hMN : Set (EuclideanSpace ℝ (Fin d))) := by
  ext a
  change Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm a) ∈
      Matrix.freeDualShadowSet MN 1 ↔ _
  rw [mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN,
    ← freeDual_freeSpectrahedron MN hMN hRegMN]
  let a0 : EuclideanSpace ℝ (Fin (d + e)) := WithLp.toLp 2 (Fin.addCases a.ofLp (fun _ ↦ 0))
  have hzpad : coordZeroPadCLM d e 1
      (Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm a)) =
      Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv (d + e)).symm a0) := by
    apply (coordHermMatrixEquiv (d + e) 1).injective; ext k p q
    fin_cases p; fin_cases q
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · simp [finSumFinEquiv_apply_left, a0]
    · simp [finSumFinEquiv_apply_right, a0]
  rw [hzpad, ← (freeSpectrahedron MN hMN hRegMN).freeDual.mem_levelOneCone_iff]
  have ha0_mem : ((euclideanSelfAdjointEquiv (d + e)).symm a0 ∈
        (freeSpectrahedron MN hMN hRegMN).freeDual.levelOneCone) ↔
      a0 ∈ ((freeSpectrahedron MN hMN hRegMN).freeDual.levelOneCone.comap
        (euclideanSelfAdjointEquiv (d + e)).symm.toContinuousLinearMap) := .rfl
  rw [ha0_mem, levelOne_freeDual, levelOne_freeSpectrahedron, ProperCone.mem_innerDual,
    ProperCone.mem_innerDual, ProperCone.coe_closedShadowCone,
    ← ProperCone.coe_spectrahedralCone MN hMN]
  have hinner (bc : EuclideanSpace ℝ (Fin (d + e))) :
      inner ℝ bc a0 = inner ℝ (euclidProjCLM d e bc) a := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, a0]
    rw [Fin.sum_univ_add]
    simp
  refine ⟨fun h b hb ↦ ?_, fun h bc hbc ↦ ?_⟩
  · have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | 0 ≤ inner ℝ x a} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    refine closure_minimal ?_ hclosed hb
    rintro _ ⟨bc, hbc, rfl⟩
    change 0 ≤ inner ℝ (euclidProjCLM d e bc) a
    rw [← hinner bc]
    exact h hbc
  · rw [hinner bc]
    exact h (subset_closure ⟨bc, hbc, rfl⟩)

private lemma isRegular_freeDualShadowCone_of_salient {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (hSal : (ProperCone.closedShadowCone MN hMN).IsSalient) (s : ℕ) :
    (ProperCone.freeDualShadowCone MN hMN hRegMN s).IsRegular := by
  have hSal_fn (t : ℕ) : (ProperCone.freeDualShadowCone MN hMN hRegMN t).IsSalient := by
    intro A hA hnA
    rw [ProperCone.mem_freeDualShadowCone_iff,
      mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN] at hA hnA
    rw [map_neg] at hnA
    exact coordZeroPadCLM_injective d e t
      ((map_zero (coordZeroPadCLM d e t)).symm ▸
        ((freeNumericalRange MN hMN hRegMN).isSalient t) hA hnA)
  let eqv1 : EuclideanSpace ℝ (Fin d) ≃L[ℝ]
      selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))) :=
    (euclideanSelfAdjointEquiv d).symm.trans Matrix.hermOneContinuousLinearEquiv.symm
  let D₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    (ProperCone.freeDualShadowCone MN hMN hRegMN 1).comap eqv1.toContinuousLinearMap
  have hD₁_eq : D₁ = ProperCone.innerDual
      (ProperCone.closedShadowCone MN hMN : Set (EuclideanSpace ℝ (Fin d))) :=
    levelOne_freeDualShadowCone_eq_innerDual MN hMN hRegMN
  have hD₁_sol : D₁.IsSolid := by
    rw [hD₁_eq]
    exact ProperCone.isSolid_innerDual_iff_isSalient.mpr hSal
  have hD₁_reg : D₁.IsRegular :=
    ⟨(hSal_fn 1).comap_of_injective eqv1.injective, hD₁_sol⟩
  have hSml_le : (smallestOver D₁ hD₁_reg).cone s ≤
      ProperCone.freeDualShadowCone MN hMN hRegMN s := by
    intro A hA
    rw [mem_smallestOver_cone_iff, mem_smallestOverSet_iff] at hA
    obtain ⟨m, c, P, hc, hP, hA_eq⟩ := hA
    rw [ProperCone.mem_freeDualShadowCone_iff,
      mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN]
    have hsum_A : A = ∑ j : Fin m,
        (coordHermMatrixEquiv d s).symm
          (fun i ↦ ⟨((c j).ofLp i : ℂ) • P j, by
            rw [selfAdjoint.mem_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.star_eq_conjTranspose, (hP j).isHermitian.eq]⟩) := by
      apply (coordHermMatrixEquiv d s).injective; ext i p q
      simp only [hA_eq i, map_sum, Finset.sum_apply, AddSubgroup.val_finsetSum,
        ContinuousLinearEquiv.apply_symm_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsum_A, map_sum]
    refine Submodule.sum_mem
      ((freeNumericalRange MN hMN hRegMN).cone s).toSubmodule fun j _ ↦ ?_
    let c0 : EuclideanSpace ℝ (Fin (d + e)) :=
      WithLp.toLp 2 (Fin.addCases (c j).ofLp (fun _ ↦ 0))
    have hc0_mem : c0 ∈
        (freeNumericalRange MN hMN hRegMN).levelOneCone.comap
          (euclideanSelfAdjointEquiv (d + e)).symm.toContinuousLinearMap := by
      have hcj : eqv1 (c j) ∈ ProperCone.freeDualShadowCone MN hMN hRegMN 1 := hc j
      rw [ProperCone.mem_freeDualShadowCone_iff,
        mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN] at hcj
      change (euclideanSelfAdjointEquiv (d + e)).symm c0 ∈
        (freeNumericalRange MN hMN hRegMN).levelOneCone
      rw [(freeNumericalRange MN hMN hRegMN).mem_levelOneCone_iff]
      convert hcj using 1
      apply (coordHermMatrixEquiv (d + e) 1).injective; ext k p q
      fin_cases p; fin_cases q
      obtain ⟨i | l, rfl⟩ := finSumFinEquiv.surjective k
      · simp [finSumFinEquiv_apply_left, c0, eqv1]
      · simp [finSumFinEquiv_apply_right, c0, eqv1]
    let C1_MN := (freeNumericalRange MN hMN hRegMN).levelOneCone.comap
      (euclideanSelfAdjointEquiv (d + e)).symm.toContinuousLinearMap
    have hC1_reg : C1_MN.IsRegular := isRegular_comap_homeomorph
      (freeNumericalRange MN hMN hRegMN).isRegular_levelOneCone
      (euclideanSelfAdjointEquiv (d + e)).symm
    have hsml_MN : smallestOver C1_MN hC1_reg ≤ freeNumericalRange MN hMN hRegMN :=
      (smallestOver_le_iff C1_MN hC1_reg _).mpr le_rfl
    refine hsml_MN s ?_
    rw [mem_smallestOver_cone_iff, mem_smallestOverSet_iff]
    refine ⟨1, fun _ ↦ c0, fun _ ↦ P j, fun _ ↦ hc0_mem, fun _ ↦ hP j, fun k ↦ ?_⟩
    rw [Fin.sum_univ_one]
    obtain ⟨i | l, rfl⟩ := finSumFinEquiv.surjective k
    · simp [finSumFinEquiv_apply_left, c0]
    · simp [finSumFinEquiv_apply_right, c0]
  exact ⟨hSal_fn s, ((smallestOver D₁ hD₁_reg).isSolid s).mono hSml_le⟩

/-- The free dual of the coordinate free spectrahedral shadow `Matrix.freeSpectrahedralShadowSet MN`
as an `OperatorSystemOrder` on `EuclideanSpace ℂ (Fin d)` when the closed level-one shadow
`ProperCone.closedShadowCone MN hMN` is salient. -/
def freeDualShadow {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (hSal : (ProperCone.closedShadowCone MN hMN).IsSalient) :
    OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) where
  cone s := ProperCone.freeDualShadowCone MN hMN hRegMN s
  isRegular' s := isRegular_freeDualShadowCone_of_salient MN hMN hRegMN hSal s
  hermCongr_mem' {s t A} hA W := by
    rw [ProperCone.mem_freeDualShadowCone_iff,
      mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN] at hA ⊢
    rw [coordZeroPadCLM_hermCongr]
    exact (freeNumericalRange MN hMN hRegMN).hermCongr_mem hA W

@[simp]
theorem freeDualShadow_cone {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (hSal : (ProperCone.closedShadowCone MN hMN).IsSalient) (s : ℕ) :
    (freeDualShadow MN hMN hRegMN hSal).cone s =
      ProperCone.freeDualShadowCone MN hMN hRegMN s := by rfl

@[grind =]
lemma mem_freeDualShadow_cone_iff {d e r s : ℕ}
    {MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ} {hMN : ∀ k, (MN k).IsHermitian}
    {hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular}
    {hSal : (ProperCone.closedShadowCone MN hMN).IsSalient}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ (freeDualShadow MN hMN hRegMN hSal).cone s ↔ A ∈ Matrix.freeDualShadowSet MN s := .rfl

/-- Characterization of `Matrix.freeDualShadowSet MN s` by existence of a positive semidefinite
block matrix `Q` pairing against the projected and auxiliary matrix tuples. -/
theorem mem_freeDualShadowSet_iff_exists_psd_block {d e r s : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    A ∈ Matrix.freeDualShadowSet MN s ↔
      ∃ Q : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ,
        Q.PosSemidef ∧
        (∀ (i : Fin d) (p q : Fin s),
          (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) p q =
            ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * MN (Fin.castAdd e i) a b) ∧
        (∀ (α : Fin e) (p q : Fin s),
          ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * MN (Fin.natAdd d α) a b = 0) := by
  rw [mem_freeDualShadowSet_iff_zeroPad_mem MN hMN hRegMN, mem_freeNumericalRange_cone_iff,
    Matrix.mem_congruenceConeSet_iff]
  refine ⟨fun ⟨m, W, hW⟩ ↦ ?_, fun ⟨Q, hQ, hQM, hQN⟩ ↦ ?_⟩
  · let V : Fin m → Matrix (Fin 1) (Fin s × Fin r) ℂ :=
      fun l ↦ Matrix.of fun _ pa ↦ W l pa.2 pa.1
    let Q : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ := ∑ l : Fin m, (V l)ᴴ * V l
    have hQ_psd : Q.PosSemidef :=
      posSemidef_finsetSum Finset.univ fun l _ ↦ Matrix.posSemidef_conjTranspose_mul_self (V l)
    have htrace (P : Matrix (Fin r) (Fin r) ℂ) (p q : Fin s) :
        (∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * P a b) =
          (∑ l : Fin m, (W l)ᴴ * P * W l) p q := by
      simp only [Q, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, V,
        Matrix.of_apply, Fin.sum_univ_one, Finset.sum_mul]
      calc ∑ a : Fin r, ∑ b : Fin r, ∑ l : Fin m,
            star (W l a p) * W l b q * P a b
          = ∑ a : Fin r, ∑ l : Fin m, ∑ b : Fin r,
              star (W l a p) * W l b q * P a b :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ l : Fin m, ∑ a : Fin r, ∑ b : Fin r,
              star (W l a p) * W l b q * P a b := Finset.sum_comm
        _ = ∑ l : Fin m, ∑ b : Fin r, ∑ a : Fin r,
              star (W l a p) * P a b * W l b q := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    refine ⟨Q, hQ_psd, fun i p q ↦ ?_, fun α p q ↦ ?_⟩
    · have hi := congrFun (congrFun (hW (Fin.castAdd e i)) p) q
      simp only [coordHermMatrixEquiv_coordZeroPadCLM_castAdd] at hi
      rw [htrace, ← hi]
    · have hα := congrFun (congrFun (hW (Fin.natAdd d α)) p) q
      simp only [coordHermMatrixEquiv_coordZeroPadCLM_natAdd, AddSubgroup.coe_zero,
        Matrix.zero_apply] at hα
      rw [htrace, ← hα]
  · let H : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ := CFC.sqrt Q
    have hH_psd : H.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
    have hHH : Hᴴ * H = Q := by
      rw [hH_psd.isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
    let W : Fin (s * r) → Matrix (Fin r) (Fin s) ℂ :=
      fun l ↦ Matrix.of fun a p ↦ H (finProdFinEquiv.symm l) (p, a)
    have htrace (P : Matrix (Fin r) (Fin r) ℂ) (p q : Fin s) :
        (∑ l : Fin (s * r), (W l)ᴴ * P * W l) p q =
          ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * P a b := by
      rw [← hHH, ← finProdFinEquiv.sum_comp]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, W,
        Matrix.of_apply, Equiv.symm_apply_apply, Finset.sum_mul]
      calc ∑ l : Fin s × Fin r, ∑ b : Fin r, ∑ a : Fin r,
            star (H l (p, a)) * P a b * H l (q, b)
          = ∑ b : Fin r, ∑ l : Fin s × Fin r, ∑ a : Fin r,
              star (H l (p, a)) * P a b * H l (q, b) := Finset.sum_comm
        _ = ∑ b : Fin r, ∑ a : Fin r, ∑ l : Fin s × Fin r,
              star (H l (p, a)) * P a b * H l (q, b) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin r, ∑ b : Fin r, ∑ l : Fin s × Fin r,
              star (H l (p, a)) * P a b * H l (q, b) := Finset.sum_comm
        _ = ∑ a : Fin r, ∑ b : Fin r, ∑ l : Fin s × Fin r,
              star (H l (p, a)) * H l (q, b) * P a b := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              exact Finset.sum_congr rfl fun l _ ↦ by ring
    refine ⟨s * r, W, fun k ↦ Matrix.ext fun p q ↦ ?_⟩
    obtain ⟨i | α, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [finSumFinEquiv_apply_left, coordHermMatrixEquiv_coordZeroPadCLM_castAdd]
      rw [htrace, hQM i p q]
    · simp only [finSumFinEquiv_apply_right, coordHermMatrixEquiv_coordZeroPadCLM_natAdd,
        AddSubgroup.coe_zero, Matrix.zero_apply]
      rw [htrace, hQN α p q]

end OperatorSystemOrder

end
