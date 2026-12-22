/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovInfinitesimal
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.DiagramAutomorphism
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SerrePresentation
import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected

/-!
# Infinitesimal Reductions, Weyl Action, Simplicity, and `(1, w₀)` Quotient Equivalence

This module builds the master reduction layer on top of `PopovInfinitesimal`: left `G(K)`- and
right `P_J(K)^n`-invariance, datum independence, Dynkin diagram symmetry invariance, Weyl action
and lifting of `w₀`, `n ≤ 2` generic transitivity, the sharp dimension bound, simplicity of
`K ⊗[ℚ] t.lieAlgebra ht`, Serre-system isomorphism transport, the opposite unipotent radical
`𝔲_J^-`, and the universal `(1, w₀)` quotient equivalence.

## Main declarations

- **Invariance & symmetry**: `IsSurjectiveAdjoint` (`_def`), `IsSurjectiveInt` (`_def`),
  `adjointLieEquiv_{one, mul, inv_apply, apply_inv, symm}`, `isSurjectiveAdjoint_left_mul`,
  `isSurjectiveAdjoint_right_mul`, `isGenericallyTransitiveOnFlag_iff_exists_isSurjectiveInt`,
  `isGenericallyTransitiveOnFlag_iff_of_datum`, `parabolicLieSubalgebra_eq_lieSpan`,
  `map_parabolicLieSubalgebra_diagramLieEquiv`, `conj_diagramLieEquiv_mem_elementaryIntGroup`,
  `isGenericallyTransitiveOnFlag_diagramSymmetry_iff`,
  `isGenericallyTransitiveOnFlag_diagramSymmetry_compl_singleton`.
- **Weyl action, `n ≤ 2`, & dimension bound**: `weylWordPoint` (`_nil`, `_cons`),
  `longestRootPerm` (`_apply`, `_involutive`), `longestWeylPoint`,
  `adjointLieEquiv_weylElement_one_tmul`, `adjointLieEquiv_weylElement_chevalleySystem`,
  `adjointLieEquiv_longestWeylPoint_chevalleySystem`, `exists_add_adjoint_longestWeylPoint_eq`,
  `isSurjectiveAdjoint_one_longest`, `not_isSurjectiveAdjoint_one_one`,
  `isGenericallyTransitiveOnFlag_le_two`, `finrank_lieAlgebra_baseChange`,
  `finrank_parabolicLieSubalgebra`, `dim_bound_of_isGenericallyTransitiveOnFlag`.
- **Simplicity & Serre transport**: `isSimple_lieAlgebra_baseChange`, `lieEquivOfIsSerreSystem`
  (`_h`, `_e`, `_f`), `lieEquivBaseChangeOfIsSerreSystem` (`_h`, `_e`, `_f`).
- **Opposite unipotent radical & `(1, w₀)` reduction**: `negUnipotentSubmodule`,
  `projNegUnipotent`, `parabolicIntersectOpp`, `mem_parabolicIntersectOpp_iff`,
  `one_tmul_chevalleySystem_mem_negUnipotentSubmodule`, `mem_negUnipotentSubmodule_iff`,
  `projNegUnipotent_val_eq_sum`, `projNegUnipotent_eq_zero_iff`, `projNegUnipotent_apply_mem`,
  `sub_projNegUnipotent_mem_parabolic`, `isSurjectiveAdjoint_cons_one_longest_iff`.
-/

public section

open scoped TensorProduct Matrix
open TauCeti.DynkinType.ChevalleyDatum
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

namespace TauCeti.PopovProof

universe u

/-! ### Part 1: Surjective-Adjoint Predicate, Invariances, and Diagram Symmetry -/

section AdjointInvariances

variable {t : DynkinType} {ht : t.Valid}

/-- The infinitesimal surjectivity predicate on a tuple `g : Fin n → D.points K`:
`(X, Y) ↦ (fun k ↦ X + Ad(g k)(Y k))` is surjective from `𝔤_K × 𝔭_{J, K}^n` onto `𝔤_K^n`. -/
@[expose] def IsSurjectiveAdjoint (D : DynkinType.ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K]
    (J : Set (Fin t.rank)) {n : ℕ} (g : Fin n → D.points K) : Prop :=
  Function.Surjective
    (fun p : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) ↦
      fun k : Fin n ↦ p.1 + adjointLieEquiv D K (g k) (p.2 k).val)

/-- Unfolding lemma for `IsSurjectiveAdjoint`. -/
theorem isSurjectiveAdjoint_def (D : DynkinType.ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K]
    (J : Set (Fin t.rank)) {n : ℕ} (g : Fin n → D.points K) :
    IsSurjectiveAdjoint D K J g ↔
      Function.Surjective
        (fun p : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) ↦
          fun k : Fin n ↦ p.1 + adjointLieEquiv D K (g k) (p.2 k).val) :=
  Iff.rfl

/-- Datum-independent version of `IsSurjectiveAdjoint`, parameterized by elements of
`elementaryIntGroup t ht K`. -/
@[expose] def IsSurjectiveInt (t : DynkinType) (ht : t.Valid) (K : Type u)
    [Field K] [CharZero K]
    (J : Set (Fin t.rank)) {n : ℕ} (φ : Fin n → elementaryIntGroup t ht K) : Prop :=
  Function.Surjective
    (fun p : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) ↦
      fun k : Fin n ↦
        p.1 + (φ k : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)) • (p.2 k).val)

/-- Unfolding lemma for `IsSurjectiveInt`. -/
theorem isSurjectiveInt_def (t : DynkinType) (ht : t.Valid) (K : Type u)
    [Field K] [CharZero K]
    (J : Set (Fin t.rank)) {n : ℕ} (φ : Fin n → elementaryIntGroup t ht K) :
    IsSurjectiveInt t ht K J φ ↔
      Function.Surjective
        (fun p : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) ↦
          fun k : Fin n ↦
            p.1 + (φ k : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)) • (p.2 k).val) :=
  Iff.rfl

variable (D : DynkinType.ChevalleyDatum t ht) (K : Type u)
variable [Field K] [IsAlgClosed K] [CharZero K]

/-- The adjoint action of `1 : D.points K` is the identity on `K ⊗[ℚ] t.lieAlgebra ht`. -/
theorem adjointLieEquiv_one (x : K ⊗[ℚ] t.lieAlgebra ht) :
    adjointLieEquiv D K 1 x = x := by
  rw [← adjointAction_smul, map_one, one_smul]

/-- Multiplicativity of the adjoint action: `Ad(a * b)(x) = Ad(a)(Ad(b)(x))`. -/
theorem adjointLieEquiv_mul (a b : D.points K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    adjointLieEquiv D K (a * b) x = adjointLieEquiv D K a (adjointLieEquiv D K b x) := by
  rw [← adjointAction_smul, map_mul, mul_smul, adjointAction_smul, adjointAction_smul]

/-- Left cancellation `Ad(a⁻¹)(Ad(a)(x)) = x`. -/
theorem adjointLieEquiv_inv_apply (a : D.points K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    adjointLieEquiv D K a⁻¹ (adjointLieEquiv D K a x) = x := by
  rw [← adjointLieEquiv_mul, inv_mul_cancel, adjointLieEquiv_one]

/-- Right cancellation `Ad(a)(Ad(a⁻¹)(x)) = x`. -/
theorem adjointLieEquiv_apply_inv (a : D.points K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    adjointLieEquiv D K a (adjointLieEquiv D K a⁻¹ x) = x := by
  rw [← adjointLieEquiv_mul, mul_inv_cancel, adjointLieEquiv_one]

/-- The inverse Lie algebra equivalence `(Ad(a)).symm` equals `Ad(a⁻¹)`. -/
theorem adjointLieEquiv_symm (a : D.points K) :
    (adjointLieEquiv D K a).symm = adjointLieEquiv D K a⁻¹ := by
  ext x
  rw [LieEquiv.symm_apply_eq, adjointLieEquiv_apply_inv]

/-- Left `G(K)`-invariance of `IsSurjectiveAdjoint`. -/
theorem isSurjectiveAdjoint_left_mul {J : Set (Fin t.rank)} {n : ℕ}
    (a : D.points K) (g : Fin n → D.points K) :
    IsSurjectiveAdjoint D K J (fun k ↦ a * g k) ↔ IsSurjectiveAdjoint D K J g := by
  constructor
  · intro hsurj Z
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj (fun k ↦ adjointLieEquiv D K a (Z k))
    refine ⟨(adjointLieEquiv D K a⁻¹ X, Y), funext fun k ↦ ?_⟩
    have hk := congrArg (adjointLieEquiv D K a⁻¹) (congrFun hXY k)
    rw [map_add, adjointLieEquiv_mul, adjointLieEquiv_inv_apply, adjointLieEquiv_inv_apply] at hk
    exact hk
  · intro hsurj Z
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj (fun k ↦ adjointLieEquiv D K a⁻¹ (Z k))
    refine ⟨(adjointLieEquiv D K a X, Y), funext fun k ↦ ?_⟩
    have hk := congrArg (adjointLieEquiv D K a) (congrFun hXY k)
    rw [map_add, ← adjointLieEquiv_mul, adjointLieEquiv_apply_inv] at hk
    exact hk

/-- Right `P_J(K)^n`-invariance of `IsSurjectiveAdjoint`. -/
theorem isSurjectiveAdjoint_right_mul {J : Set (Fin t.rank)} {n : ℕ}
    (g p : Fin n → D.points K) (hp : ∀ k, p k ∈ D.standardParabolic K J) :
    IsSurjectiveAdjoint D K J (fun k ↦ g k * p k) ↔ IsSurjectiveAdjoint D K J g := by
  constructor
  · intro hsurj Z
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj Z
    refine ⟨(X, fun k ↦ ⟨adjointLieEquiv D K (p k) (Y k).val,
      adjointLieEquiv_mem_parabolicLieSubalgebra t ht (hp k) (Y k).property⟩), funext fun k ↦ ?_⟩
    have hk := congrFun hXY k
    dsimp only at hk ⊢
    rw [adjointLieEquiv_mul] at hk
    exact hk
  · intro hsurj Z
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj Z
    refine ⟨(X, fun k ↦ ⟨adjointLieEquiv D K (p k)⁻¹ (Y k).val,
      adjointLieEquiv_mem_parabolicLieSubalgebra t ht (inv_mem (hp k)) (Y k).property⟩),
      funext fun k ↦ ?_⟩
    have hk := congrFun hXY k
    dsimp only at hk ⊢
    rw [adjointLieEquiv_mul, adjointLieEquiv_apply_inv]
    exact hk

/-- Datum-independent infinitesimal criterion for generic `n`-transitivity. -/
theorem isGenericallyTransitiveOnFlag_iff_exists_isSurjectiveInt
    (J : Set (Fin t.rank)) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K J n ↔
      ∃ φ : Fin n → elementaryIntGroup t ht K, IsSurjectiveInt t ht K J φ := by
  rw [isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint D K J n]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun k ↦ ⟨adjointAction D K (g k), by
      rw [← range_adjointAction_eq_elementaryIntGroup D K]; exact ⟨g k, rfl⟩⟩, ?_⟩
    intro Z
    obtain ⟨p, hp⟩ := hg Z
    refine ⟨p, funext fun k ↦ ?_⟩
    simpa [adjointAction_smul] using congrFun hp k
  · rintro ⟨φ, hφ⟩
    have hex (k : Fin n) : ∃ gk : D.points K, adjointAction D K gk = (φ k).val := by
      have hmem : (φ k).val ∈ (adjointAction D K).range := by
        rw [range_adjointAction_eq_elementaryIntGroup D K]
        exact (φ k).property
      exact hmem
    choose g hg using hex
    refine ⟨g, fun Z ↦ ?_⟩
    obtain ⟨p, hp⟩ := hφ Z
    refine ⟨p, funext fun k ↦ ?_⟩
    simpa [← adjointAction_smul, hg k] using congrFun hp k

/-- Generic `n`-transitivity on `G(K) / P_J(K)` is independent of the choice of Chevalley datum
`D` for a fixed Dynkin type `t`. -/
theorem isGenericallyTransitiveOnFlag_iff_of_datum
    (D' : DynkinType.ChevalleyDatum t ht) (J : Set (Fin t.rank)) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K J n ↔ IsGenericallyTransitiveOnFlag D' K J n := by
  rw [isGenericallyTransitiveOnFlag_iff_exists_isSurjectiveInt D K J n,
    isGenericallyTransitiveOnFlag_iff_exists_isSurjectiveInt D' K J n]

omit [IsAlgClosed K] in
/-- `parabolicLieSubalgebra t ht J K` is generated as a `K`-Lie subalgebra by
`1 ⊗ₜ h_i`, `1 ⊗ₜ e_i`, and `1 ⊗ₜ f_i` (`i ∈ J`). -/
theorem parabolicLieSubalgebra_eq_lieSpan (J : Set (Fin t.rank)) :
    parabolicLieSubalgebra t ht J K =
      LieSubalgebra.lieSpan K (K ⊗[ℚ] t.lieAlgebra ht)
        (Set.range (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) ∪
          Set.range (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e i) ∪
          (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f i) '' J) := by
  let S := Set.range (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) ∪
    Set.range (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e i) ∪
    (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f i) '' J
  apply le_antisymm
  · intro x hx
    let b := (chevalleyLieBasis t ht).baseChange K
    have hrat_mem (y : t.lieAlgebra ht) (hy : y ∈ parabolicLieSubalgebraRat t ht J) :
        ((1 : K) ⊗ₜ[ℚ] y) ∈ LieSubalgebra.lieSpan K (K ⊗[ℚ] t.lieAlgebra ht) S := by
      rw [parabolicLieSubalgebraRat_eq_lieSpan] at hy
      induction hy using LieSubalgebra.lieSpan_induction with
      | mem a ha =>
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
        · exact LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩))
        · exact LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩))
        · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨i, hi, rfl⟩)
      | zero => rw [TensorProduct.tmul_zero]; exact LieSubalgebra.zero_mem _
      | add a d _ _ ha hd => rw [TensorProduct.tmul_add]; exact LieSubalgebra.add_mem _ ha hd
      | smul q a _ ha =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K q]
        exact LieSubalgebra.smul_mem _ _ ha
      | lie a d _ _ ha hd =>
        have hbr : ((1 : K) ⊗ₜ[ℚ] ⁅a, d⁆) = ⁅(1 : K) ⊗ₜ[ℚ] a, (1 : K) ⊗ₜ[ℚ] d⁆ := by
          simp [LieAlgebra.ExtendScalars.bracket_tmul]
        rw [hbr]
        exact LieSubalgebra.lie_mem _ ha hd
    rw [← b.sum_repr x]
    refine Submodule.sum_mem (LieSubalgebra.lieSpan K (K ⊗[ℚ] t.lieAlgebra ht) S).toSubmodule
      fun idx _ ↦ ?_
    cases idx with
    | inl i =>
      have hb : b (.inl i) = (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i := by
        simp [b, Module.Basis.baseChange_apply]
      rw [hb]
      exact LieSubalgebra.smul_mem _ _
        (LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩)))
    | inr γ =>
      by_cases hγ : γ ∈ parabolicRoots t ht J
      · have hb : b (.inr γ) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ := by
          simp [b, Module.Basis.baseChange_apply]
        have hrat : t.chevalleySystem ht γ ∈ parabolicLieSubalgebraRat t ht J :=
          chevalleySystem_mem_parabolicLieSubalgebraRat t ht hγ
        rw [hb]
        exact LieSubalgebra.smul_mem _ _ (hrat_mem _ hrat)
      · rw [(mem_parabolicLieSubalgebra_iff t ht J K x).mp hx γ hγ, zero_smul]
        exact LieSubalgebra.zero_mem _
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact one_tmul_h_mem_parabolicLieSubalgebra t ht J K i
    · dsimp only
      rw [← t.chevalleySystem_simpleIndex ht i]
      exact one_tmul_chevalleySystem_mem_parabolicLieSubalgebra t ht K
        (mem_parabolicRoots_of_isPos t ht (RootPairing.Base.isPos_of_mem_support
          (DynkinType.simpleIndex_mem_support i)))
    · dsimp only
      rw [← t.chevalleySystem_reflectionPerm_simpleIndex ht i, ← DynkinType.negSimpleIndex_def]
      exact one_tmul_chevalleySystem_mem_parabolicLieSubalgebra t ht K
        (negSimpleIndex_mem_parabolicRoots t ht hi)

omit [IsAlgClosed K] in
/-- Base change of a diagram automorphism maps `𝔭_{J, K}` onto `𝔭_{σ '' J, K}`. -/
theorem map_parabolicLieSubalgebra_diagramLieEquiv
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) (J : Set (Fin t.rank)) :
    (parabolicLieSubalgebra t ht J K).map
        (LieEquiv.baseChange K (t.diagramLieEquiv ht hσ)).toLieHom =
      parabolicLieSubalgebra t ht (σ '' J) K := by
  let eK := LieEquiv.baseChange K (t.diagramLieEquiv ht hσ)
  rw [parabolicLieSubalgebra_eq_lieSpan K J, parabolicLieSubalgebra_eq_lieSpan K (σ '' J),
    LieSubalgebra.map_lieSpan]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_union, Set.mem_range, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨_, ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
    · refine Or.inl (Or.inl ⟨σ i, ?_⟩)
      simp [LieEquiv.baseChange_tmul]
    · refine Or.inl (Or.inr ⟨σ i, ?_⟩)
      simp [LieEquiv.baseChange_tmul]
    · refine Or.inr ⟨σ i, ⟨i, hi, rfl⟩, ?_⟩
      simp [LieEquiv.baseChange_tmul]
  · rintro ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, ⟨i, hi, rfl⟩, rfl⟩)
    · refine ⟨(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h (σ.symm j), Or.inl (Or.inl ⟨σ.symm j, rfl⟩), ?_⟩
      simp [LieEquiv.baseChange_tmul]
    · refine ⟨(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e (σ.symm j), Or.inl (Or.inr ⟨σ.symm j, rfl⟩), ?_⟩
      simp [LieEquiv.baseChange_tmul]
    · refine ⟨(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f i, Or.inr ⟨i, hi, rfl⟩, ?_⟩
      simp [LieEquiv.baseChange_tmul]

/-- Conjugating by a base-changed diagram automorphism preserves `elementaryIntGroup t ht K`. -/
theorem conj_diagramLieEquiv_mem_elementaryIntGroup
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
    {g : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)}
    (hg : g ∈ elementaryIntGroup t ht K) :
    let eK := LieEquiv.baseChange K (t.diagramLieEquiv ht hσ)
    let eGL := LinearMap.GeneralLinearGroup.ofLinearEquiv eK.toLinearEquiv
    eGL * g * eGL⁻¹ ∈ elementaryIntGroup t ht K := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  let eK := LieEquiv.baseChange K (t.diagramLieEquiv ht hσ)
  let eGL := LinearMap.GeneralLinearGroup.ofLinearEquiv eK.toLinearEquiv
  let conjHom : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht) →*
      LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht) :=
    MulAut.conj eGL
  let Dsc := t.scChevalleyDatum ht
  change conjHom g ∈ elementaryIntGroup t ht K
  rw [← range_adjointAction_eq_elementaryIntGroup Dsc K] at hg
  obtain ⟨pt, rfl⟩ := hg
  have hmem : pt ∈ Subgroup.closure (⋃ i : Fin t.rank,
      Set.range (Dsc.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
        Set.range (Dsc.rootSubgroupPoints (t.negSimpleIndex ht i) K)) := by
    rw [← Dsc.points_eq_closure_simpleRootSubgroup K]
    trivial
  have hle : (Subgroup.closure (⋃ i : Fin t.rank,
      Set.range (Dsc.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
        Set.range (Dsc.rootSubgroupPoints (t.negSimpleIndex ht i) K))).map
        (conjHom.comp (adjointAction Dsc K)) ≤ elementaryIntGroup t ht K := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    have hconj_root (γ δ : Fin t.numRoots) (u : K)
        (himg : eK ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
          (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) :
        conjHom (adjointAction Dsc K (Dsc.rootSubgroupPoints γ K (Multiplicative.ofAdd u))) ∈
          elementaryIntGroup t ht K := by
      have hEq : conjHom (adjointAction Dsc K
            (Dsc.rootSubgroupPoints γ K (Multiplicative.ofAdd u))) =
          LinearMap.GeneralLinearGroup.ofLinearEquiv
            (TauCeti.expAd (u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ))
              (isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K δ u).exists_pow_apply_eq_zero
              ).toLinearEquiv := by
        rw [adjointAction_rootSubgroupPoints]
        apply Units.ext; apply LinearMap.ext; intro y
        have h1 : eK.toLieHom (u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)) =
            u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) := by
          change eK (u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)) = _
          rw [map_smul, himg]
        have hnilδ :=
          (isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K δ u).exists_pow_apply_eq_zero
        have hnil1 : ∀ z, ∃ k,
            ((LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht)
              (eK.toLieHom (u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)))) ^ k) z = 0 := by
          rw [h1]; exact hnilδ
        have hmap := eK.toLieHom.map_expAd
          (isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K γ u).exists_pow_apply_eq_zero
          hnil1 (eK.symm y)
        change eK.toLieHom (TauCeti.expAd (K := K) _ _ (eK.symm y)) =
          TauCeti.expAd (K := K) _ hnilδ y
        rw [hmap]
        have heq_y : eK.toLieHom (eK.symm y) = y := eK.apply_symm_apply y
        rw [heq_y]
        have hexp_eq : ∀ {x₁ x₂ : K ⊗[ℚ] t.lieAlgebra ht} (hx₁ hx₂),
            x₁ = x₂ → TauCeti.expAd (K := K) x₁ hx₁ y = TauCeti.expAd (K := K) x₂ hx₂ y := by
          rintro _ _ _ _ rfl; rfl
        exact hexp_eq hnil1 hnilδ h1
      rw [hEq]
      exact ofLinearEquiv_expAd_chevalleySystem_mem_elementaryIntGroup K δ u
    rintro _ ⟨_, hgen, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_range] at hgen
    rcases hgen with ⟨i, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
    · refine hconj_root (t.simpleIndex ht i) (t.simpleIndex ht (σ i)) (Multiplicative.toAdd u) ?_
      rw [t.chevalleySystem_simpleIndex ht i, t.chevalleySystem_simpleIndex ht (σ i)]
      simp [eK, LieEquiv.baseChange_tmul]
    · refine hconj_root (t.negSimpleIndex ht i) (t.negSimpleIndex ht (σ i))
        (Multiplicative.toAdd u) ?_
      rw [DynkinType.negSimpleIndex_def, DynkinType.negSimpleIndex_def,
        t.chevalleySystem_reflectionPerm_simpleIndex ht i,
        t.chevalleySystem_reflectionPerm_simpleIndex ht (σ i)]
      simp [eK, LieEquiv.baseChange_tmul]
  exact hle ⟨pt, hmem, rfl⟩

/-- **Diagram symmetry invariance**: any symmetry `σ ∈ t.diagramSymmetry` preserves generic
`n`-transitivity on `G(K) / P_J(K)`. -/
theorem isGenericallyTransitiveOnFlag_diagramSymmetry_iff
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
    (J : Set (Fin t.rank)) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K (σ '' J) n ↔ IsGenericallyTransitiveOnFlag D K J n := by
  have himp (τ : Equiv.Perm (Fin t.rank)) (hτ : τ ∈ t.diagramSymmetry) (J' : Set (Fin t.rank)) :
      IsGenericallyTransitiveOnFlag D K J' n → IsGenericallyTransitiveOnFlag D K (τ '' J') n := by
    rw [isGenericallyTransitiveOnFlag_iff_exists_isSurjectiveInt D K J' n,
      isGenericallyTransitiveOnFlag_iff_exists_isSurjectiveInt D K (τ '' J') n]
    rintro ⟨φ, hφ⟩
    let eK := LieEquiv.baseChange K (t.diagramLieEquiv ht hτ)
    let eGL := LinearMap.GeneralLinearGroup.ofLinearEquiv eK.toLinearEquiv
    refine ⟨fun k ↦ ⟨eGL * (φ k).val * eGL⁻¹,
      conj_diagramLieEquiv_mem_elementaryIntGroup K hτ (φ k).property⟩, fun Z ↦ ?_⟩
    obtain ⟨⟨X, Y⟩, hXY⟩ := hφ (fun k ↦ eK.symm (Z k))
    have hYmem (k : Fin n) : eK (Y k).val ∈ parabolicLieSubalgebra t ht (τ '' J') K := by
      rw [← map_parabolicLieSubalgebra_diagramLieEquiv K hτ J']
      exact ⟨(Y k).val, (Y k).property, rfl⟩
    refine ⟨(eK X, fun k ↦ ⟨eK (Y k).val, hYmem k⟩), funext fun k ↦ ?_⟩
    have hk := congrArg eK (congrFun hXY k)
    rw [map_add, LieEquiv.apply_symm_apply] at hk
    have hsmul : (eGL * (φ k).val * eGL⁻¹) • eK (Y k).val = eK ((φ k).val • (Y k).val) := by
      change eK ((φ k).val • (eK.symm (eK (Y k).val))) = _
      rw [LieEquiv.symm_apply_apply]
    dsimp only
    rw [hsmul]
    exact hk
  refine ⟨fun h ↦ ?_, himp σ hσ J⟩
  have h1 := himp σ.symm (t.diagramSymmetry.inv_mem hσ) (σ '' J) h
  have hset : σ.symm '' (σ '' J) = J := by
    ext i
    simp
  rwa [hset] at h1

/-- Diagram symmetry invariance for maximal parabolics `{i}ᶜ`. -/
theorem isGenericallyTransitiveOnFlag_diagramSymmetry_compl_singleton
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) (i : Fin t.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({σ i}ᶜ) n ↔ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n := by
  have hset : σ '' ({i}ᶜ : Set (Fin t.rank)) = ({σ i}ᶜ : Set (Fin t.rank)) := by
    ext j
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩ h; exact hk (σ.injective h)
    · intro hj; exact ⟨σ.symm j, fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply]),
        Equiv.apply_symm_apply σ j⟩
  rw [← hset]
  exact isGenericallyTransitiveOnFlag_diagramSymmetry_iff D K hσ ({i}ᶜ) n

end AdjointInvariances

/-! ### Part 2: Weyl Action on Root Vectors, Longest Element `w₀`, `n ≤ 2`, and Dimension Bound -/

section WeylAndDimBound

variable {t : DynkinType} {ht : t.Valid} (D : DynkinType.ChevalleyDatum t ht)
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] in
private theorem ad_pow_one_tmul (x y : t.lieAlgebra ht) (k : ℕ) :
    ((LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht) ((1 : K) ⊗ₜ[ℚ] x)) ^ k) ((1 : K) ⊗ₜ[ℚ] y) =
      (1 : K) ⊗ₜ[ℚ] (((LieAlgebra.ad ℚ (t.lieAlgebra ht) x) ^ k) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    simp [LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul]

omit [IsAlgClosed K] in
private lemma rat_smul_eq_algebraMap_smul {M : Type*} [AddCommGroup M] [Module K M]
    (hM : Module ℚ M) (q : ℚ) (v : M) :
    @HSMul.hSMul ℚ M M (@instHSMul ℚ M hM.toDistribMulAction.toSMul) q v =
      (algebraMap ℚ K q) • v := by
  have hdK : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  apply smul_right_injective M hdK
  have hl : (q.den : K) •
      (@HSMul.hSMul ℚ M M (@instHSMul ℚ M hM.toDistribMulAction.toSMul) q v) =
      q.num • v := by
    rw [Nat.cast_smul_eq_nsmul K q.den, ← @Nat.cast_smul_eq_nsmul ℚ M _ _ hM q.den,
      @smul_smul ℚ M _ hM.toMulAction, Rat.den_mul_eq_num,
      @Int.cast_smul_eq_zsmul ℚ M _ _ hM]
  have hr : (q.den : K) • ((algebraMap ℚ K q) • v) = q.num • v := by
    rw [smul_smul, ← map_natCast (algebraMap ℚ K) q.den, ← map_mul, Rat.den_mul_eq_num,
      map_intCast, Int.cast_smul_eq_zsmul K]
  exact hl.trans hr.symm

omit [IsAlgClosed K] in
private theorem expAd_one_tmul [hRL : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht)]
    (x y : t.lieAlgebra ht)
    (hx : ∀ w, ∃ k, ((LieAlgebra.ad ℚ (t.lieAlgebra ht) x) ^ k) w = 0)
    (hxK : ∀ w, ∃ k,
      ((LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht) ((1 : K) ⊗ₜ[ℚ] x)) ^ k) w = 0) :
    TauCeti.expAd (K := K) ((1 : K) ⊗ₜ[ℚ] x) hxK ((1 : K) ⊗ₜ[ℚ] y) =
      (1 : K) ⊗ₜ[ℚ] TauCeti.expAd (K := ℚ) x hx y := by
  obtain ⟨k, hk⟩ := hx y
  have hkK : ((LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht) ((1 : K) ⊗ₜ[ℚ] x)) ^ k)
      ((1 : K) ⊗ₜ[ℚ] y) = 0 := by
    rw [ad_pow_one_tmul, hk, TensorProduct.tmul_zero]
  rw [TauCeti.expAd_apply_eq_sum _ hkK, TauCeti.expAd_apply_eq_sum _ hk, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ad_pow_one_tmul, TensorProduct.tmul_smul,
    rat_smul_eq_algebraMap_smul K hRL.toModule,
    ← algebraMap_smul (R := ℚ) (A := K) ((j.factorial : ℚ)⁻¹)]

private theorem adjointLieEquiv_rootSubgroupPoints_one_tmul_one
    (α : Fin t.numRoots) (z : t.lieAlgebra ht) :
    adjointLieEquiv D K (D.rootSubgroupPoints α K (Multiplicative.ofAdd (1 : K)))
        ((1 : K) ⊗ₜ[ℚ] z) =
      (1 : K) ⊗ₜ[ℚ] TauCeti.expAd (K := ℚ) (t.chevalleySystem ht α)
        (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero z := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  have hstep :
      adjointLieEquiv D K (D.rootSubgroupPoints α K (Multiplicative.ofAdd (1 : K)))
          ((1 : K) ⊗ₜ[ℚ] z) =
        TauCeti.expAd (K := K) ((1 : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht α))
          (isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K α 1).exists_pow_apply_eq_zero
          ((1 : K) ⊗ₜ[ℚ] z) := by
    rw [← adjointAction_smul, adjointAction_rootSubgroupPoints]
    rfl
  rw [hstep]
  have h1eq : (1 : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht α) =
      (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht α := one_smul K _
  have hn : IsNilpotent (LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht)
      ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht α)) := by
    rw [← h1eq]
    exact isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K α 1
  have hexp_eq : ∀ {x₁ x₂ : K ⊗[ℚ] t.lieAlgebra ht} (hx₁ hx₂),
      x₁ = x₂ → TauCeti.expAd (K := K) x₁ hx₁ ((1 : K) ⊗ₜ[ℚ] z) =
        TauCeti.expAd (K := K) x₂ hx₂ ((1 : K) ⊗ₜ[ℚ] z) := by
    rintro _ _ _ _ rfl; rfl
  rw [hexp_eq _ hn.exists_pow_apply_eq_zero h1eq]
  exact expAd_one_tmul K (t.chevalleySystem ht α) z
    (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
    hn.exists_pow_apply_eq_zero

private theorem adjointLieEquiv_rootSubgroupPoints_one_tmul_neg_one
    (β : Fin t.numRoots) (z : t.lieAlgebra ht) :
    adjointLieEquiv D K (D.rootSubgroupPoints β K (Multiplicative.ofAdd (-1 : K)))
        ((1 : K) ⊗ₜ[ℚ] z) =
      (1 : K) ⊗ₜ[ℚ] TauCeti.expAd (K := ℚ) (-t.chevalleySystem ht β)
        (fun w ↦ ((t.isNilpotent_ad_chevalleySystem ht β).exists_pow_apply_eq_zero w).imp
          fun _ ↦ TauCeti.ad_neg_pow_apply_eq_zero_iff.mpr) z := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  have hstep :
      adjointLieEquiv D K (D.rootSubgroupPoints β K (Multiplicative.ofAdd (-1 : K)))
          ((1 : K) ⊗ₜ[ℚ] z) =
        TauCeti.expAd (K := K) ((-1 : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β))
          (isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K β (-1)).exists_pow_apply_eq_zero
          ((1 : K) ⊗ₜ[ℚ] z) := by
    rw [← adjointAction_smul, adjointAction_rootSubgroupPoints]
    rfl
  rw [hstep]
  have hneq : (-1 : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β) =
      (1 : K) ⊗ₜ[ℚ] (-t.chevalleySystem ht β) := by
    rw [neg_smul, one_smul, TensorProduct.tmul_neg]
  have hn : IsNilpotent (LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht)
      ((1 : K) ⊗ₜ[ℚ] (-t.chevalleySystem ht β))) := by
    rw [← hneq]
    exact isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K β (-1)
  have hexp_eq : ∀ {x₁ x₂ : K ⊗[ℚ] t.lieAlgebra ht} (hx₁ hx₂),
      x₁ = x₂ → TauCeti.expAd (K := K) x₁ hx₁ ((1 : K) ⊗ₜ[ℚ] z) =
        TauCeti.expAd (K := K) x₂ hx₂ ((1 : K) ⊗ₜ[ℚ] z) := by
    rintro _ _ _ _ rfl; rfl
  rw [hexp_eq _ hn.exists_pow_apply_eq_zero hneq]
  exact expAd_one_tmul K (-t.chevalleySystem ht β) z
    (fun w ↦ ((t.isNilpotent_ad_chevalleySystem ht β).exists_pow_apply_eq_zero w).imp
      fun _ ↦ TauCeti.ad_neg_pow_apply_eq_zero_iff.mpr)
    hn.exists_pow_apply_eq_zero

/-- The adjoint action of the Weyl element `D.weylElement α K 1` on `1 ⊗ₜ y` agrees with the
rational Lie algebra Weyl automorphism `TauCeti.weylAut`. -/
theorem adjointLieEquiv_weylElement_one_tmul (α : Fin t.numRoots) (y : t.lieAlgebra ht) :
    adjointLieEquiv D K (D.weylElement α K 1) ((1 : K) ⊗ₜ[ℚ] y) =
      (1 : K) ⊗ₜ[ℚ] TauCeti.weylAut (t.isSl2Triple_chevalleySystem ht α)
        (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
        (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero y := by
  let β := (t.simplyConnectedRootDatum ht).reflectionPerm α α
  have h1 : D.weylElement α K 1 =
      D.rootSubgroupPoints α K (Multiplicative.ofAdd (1 : K)) *
        D.rootSubgroupPoints β K (Multiplicative.ofAdd (-1 : K)) *
        D.rootSubgroupPoints α K (Multiplicative.ofAdd (1 : K)) := by
    rw [D.weylElement_def]
    simp only [Units.val_one, inv_one, β]
  rw [h1, adjointLieEquiv_mul, adjointLieEquiv_mul]
  have hstep1 := adjointLieEquiv_rootSubgroupPoints_one_tmul_one D K α y
  have hstep2 := adjointLieEquiv_rootSubgroupPoints_one_tmul_neg_one D K β
    (TauCeti.expAd (K := ℚ) (t.chevalleySystem ht α)
      (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero y)
  have hstep3 := adjointLieEquiv_rootSubgroupPoints_one_tmul_one D K α
    (TauCeti.expAd (K := ℚ) (-t.chevalleySystem ht β)
      (fun w ↦ ((t.isNilpotent_ad_chevalleySystem ht β).exists_pow_apply_eq_zero w).imp
        fun _ ↦ TauCeti.ad_neg_pow_apply_eq_zero_iff.mpr)
      (TauCeti.expAd (K := ℚ) (t.chevalleySystem ht α)
        (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero y))
  have hmid := (congrArg (adjointLieEquiv D K _) hstep1).trans hstep2
  have hfull := (congrArg (adjointLieEquiv D K _) hmid).trans hstep3
  exact hfull.trans (congrArg ((1 : K) ⊗ₜ[ℚ] ·)
    (TauCeti.weylAut_apply
      (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
      (t.isNilpotent_ad_chevalleySystem ht β).exists_pow_apply_eq_zero
      (t.isSl2Triple_chevalleySystem ht α) y).symm)

/-- The adjoint action of `D.weylElement α K 1` maps `1 ⊗ₜ e_γ` to
`(t.chevalleyWeylSign ht α γ) • (1 ⊗ₜ e_{s_α γ})`. -/
theorem adjointLieEquiv_weylElement_chevalleySystem (α γ : Fin t.numRoots) :
    adjointLieEquiv D K (D.weylElement α K 1) ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
      ((t.chevalleyWeylSign ht α γ : ℤ) : K) •
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm α γ)) := by
  rw [adjointLieEquiv_weylElement_one_tmul, t.weylAut_chevalleySystem ht α γ,
    ← Int.cast_smul_eq_zsmul ℚ, TensorProduct.tmul_smul]
  simp [TensorProduct.smul_tmul', Algebra.smul_def]

omit [IsAlgClosed K] [CharZero K] in
/-- Product of simple Weyl elements along a list of Bourbaki simple-root indices. -/
noncomputable def weylWordPoint (l : List (Fin t.rank)) : D.points K :=
  (l.map fun i ↦ D.weylElement (t.simpleIndex ht i) K 1).prod

omit [IsAlgClosed K] [CharZero K] in
/-- The empty word yields the identity element `1 : D.points K`. -/
theorem weylWordPoint_nil : weylWordPoint D K ([] : List (Fin t.rank)) = 1 := by
  simp [weylWordPoint]

omit [IsAlgClosed K] [CharZero K] in
/-- Prepending a simple-root index multiplies on the left by its simple Weyl element. -/
theorem weylWordPoint_cons (i : Fin t.rank) (l : List (Fin t.rank)) :
    weylWordPoint D K (i :: l) =
      D.weylElement (t.simpleIndex ht i) K 1 * weylWordPoint D K l := by
  simp [weylWordPoint]

private theorem adjointLieEquiv_weylWordPoint_chevalleySystem
    (l : List (Fin t.rank)) (γ : Fin t.numRoots) :
    ∃ ε : ℤˣ,
      adjointLieEquiv D K (weylWordPoint D K l) ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
        ((ε : ℤ) : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.rationalRootSystem ht).weylGroupToPerm
            (TauCeti.wordProd (t.rationalRootSystem ht) (t.rationalBase ht)
              (l.map (t.simpleSupportEquiv ht))) γ)) := by
  induction l with
  | nil =>
    refine ⟨1, ?_⟩
    simp [weylWordPoint_nil, adjointLieEquiv_one]
  | cons i l ih =>
    obtain ⟨ε₁, hε₁⟩ := ih
    let w := TauCeti.wordProd (t.rationalRootSystem ht) (t.rationalBase ht)
      (l.map (t.simpleSupportEquiv ht))
    let δ := (t.rationalRootSystem ht).weylGroupToPerm w γ
    refine ⟨t.chevalleyWeylSign ht (t.simpleIndex ht i) δ * ε₁, ?_⟩
    rw [weylWordPoint_cons, adjointLieEquiv_mul, hε₁, map_smul,
      adjointLieEquiv_weylElement_chevalleySystem, smul_smul, mul_comm ((ε₁ : ℤ) : K)]
    simp only [List.map_cons, TauCeti.wordProd_cons, RootPairing.weylGroupToPerm_ofIdx_mul_apply,
      DynkinType.coe_simpleSupportEquiv, DynkinType.reflectionPerm_rationalRootSystem,
      Units.val_mul, Int.cast_mul]
    rfl

/-- The permutation of root indices induced by the longest Weyl group element `w₀`. -/
noncomputable def longestRootPerm (t : DynkinType) (ht : t.Valid) :
    Equiv.Perm (Fin t.numRoots) :=
  (t.rationalRootSystem ht).weylGroupToPerm
    (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))

/-- Evaluation of `longestRootPerm t ht` at a root index `γ` via `weylGroupToPerm`. -/
theorem longestRootPerm_apply (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    longestRootPerm t ht γ =
      (t.rationalRootSystem ht).weylGroupToPerm
        (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)) γ := by
  rfl

omit [IsAlgClosed K] [CharZero K] in
/-- A lift of the longest Weyl group element `w₀` to `D.points K`. -/
noncomputable def longestWeylPoint : D.points K :=
  weylWordPoint D K
    ((TauCeti.exists_wordProd_eq (t.rationalRootSystem ht) (t.rationalBase ht)
      (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))).choose.map
      (t.simpleSupportEquiv ht).symm)

/-- The adjoint action of `longestWeylPoint D K` maps every root vector `1 ⊗ₜ e_γ` to
`ε • (1 ⊗ₜ e_{w₀ γ})` for some sign `ε : ℤˣ`. -/
theorem adjointLieEquiv_longestWeylPoint_chevalleySystem (γ : Fin t.numRoots) :
    ∃ ε : ℤˣ,
      adjointLieEquiv D K (longestWeylPoint D K) ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
        ((ε : ℤ) : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (longestRootPerm t ht γ)) := by
  let hspec := (TauCeti.exists_wordProd_eq (t.rationalRootSystem ht) (t.rationalBase ht)
    (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))).choose_spec
  have hmap : ((TauCeti.exists_wordProd_eq (t.rationalRootSystem ht) (t.rationalBase ht)
      (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))).choose.map
      (t.simpleSupportEquiv ht).symm).map (t.simpleSupportEquiv ht) =
      (TauCeti.exists_wordProd_eq (t.rationalRootSystem ht) (t.rationalBase ht)
        (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))).choose := by
    simp
  obtain ⟨ε, hε⟩ := adjointLieEquiv_weylWordPoint_chevalleySystem D K _ γ
  refine ⟨ε, ?_⟩
  rw [longestWeylPoint, hε, hmap, hspec]
  rfl

/-- The longest Weyl element permutation `longestRootPerm t ht` is an involution. -/
theorem longestRootPerm_involutive (γ : Fin t.numRoots) :
    longestRootPerm t ht (longestRootPerm t ht γ) = γ :=
  TauCeti.weylGroupToPerm_longestElement_involutive (t.rationalRootSystem ht)
    (t.rationalBase ht) γ

/-- Every element of `𝔤_K` decomposes as `x + Ad(w₀)(y)` with `x, y ∈ 𝔭_{J, K}`. -/
theorem exists_add_adjoint_longestWeylPoint_eq (J : Set (Fin t.rank))
    (z : K ⊗[ℚ] t.lieAlgebra ht) :
    ∃ x ∈ parabolicLieSubalgebra t ht J K, ∃ y ∈ parabolicLieSubalgebra t ht J K,
      x + adjointLieEquiv D K (longestWeylPoint D K) y = z := by
  let S : Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
    (parabolicLieSubalgebra t ht J K).toSubmodule ⊔
      (parabolicLieSubalgebra t ht J K).toSubmodule.map
        (adjointLieEquiv D K (longestWeylPoint D K)).toLinearMap
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    let b := (chevalleyLieBasis t ht).baseChange K
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i | γ, rfl⟩
    · refine Submodule.mem_sup_left ?_
      simpa [b, Module.Basis.baseChange_apply] using
        one_tmul_h_mem_parabolicLieSubalgebra t ht J K i
    · by_cases hpos : (t.rationalBase ht).IsPos γ
      · refine Submodule.mem_sup_left ?_
        simpa [b, Module.Basis.baseChange_apply] using
          one_tmul_chevalleySystem_mem_parabolicLieSubalgebra t ht K
            (mem_parabolicRoots_of_isPos t ht hpos)
      · refine Submodule.mem_sup_right ?_
        let δ := longestRootPerm t ht γ
        have hγ_neg : γ ∈ TauCeti.negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
          rw [TauCeti.mem_negRoots]
          exact hpos
        have hδ_pos : (t.rationalBase ht).IsPos δ :=
          (TauCeti.mem_posRoots _ _ _).mp
            (TauCeti.mapsTo_negRoots_posRoots_longestElement
              (t.rationalRootSystem ht) (t.rationalBase ht) hγ_neg)
        obtain ⟨ε, hε⟩ := adjointLieEquiv_longestWeylPoint_chevalleySystem D K δ
        have hδγ : longestRootPerm t ht δ = γ := longestRootPerm_involutive γ
        rw [hδγ] at hε
        have hε_ne : ((ε : ℤ) : K) ≠ 0 := by
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
        refine ⟨((ε : ℤ) : K)⁻¹ • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ),
          (parabolicLieSubalgebra t ht J K).smul_mem _
            (one_tmul_chevalleySystem_mem_parabolicLieSubalgebra t ht K
              (mem_parabolicRoots_of_isPos t ht hδ_pos)), ?_⟩
        change adjointLieEquiv D K (longestWeylPoint D K) _ = b (.inr γ)
        rw [map_smul, hε, smul_smul, inv_mul_cancel₀ hε_ne, one_smul]
        simp [b, Module.Basis.baseChange_apply]
  have hz : z ∈ S := by rw [htop]; trivial
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, hxy⟩ := Submodule.mem_sup.mp hz
  exact ⟨x, hx, y, hy, hxy⟩

/-- Non-vacuity witness: for every parabolic subset `J`, the pair `(1, w₀)` satisfies
`IsSurjectiveAdjoint`. -/
theorem isSurjectiveAdjoint_one_longest (J : Set (Fin t.rank)) :
    IsSurjectiveAdjoint D K J ![1, longestWeylPoint D K] := by
  intro Z
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    exists_add_adjoint_longestWeylPoint_eq D K J (Z 1 - Z 0)
  refine ⟨(Z 0 + x, ![⟨-x, (parabolicLieSubalgebra t ht J K).neg_mem hx⟩, ⟨y, hy⟩]),
    funext fun k ↦ ?_⟩
  fin_cases k
  · simp [adjointLieEquiv_one]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    calc (Z 0 + x) + adjointLieEquiv D K (longestWeylPoint D K) y
        = Z 0 + (x + adjointLieEquiv D K (longestWeylPoint D K) y) := by abel
      _ = Z 0 + (Z 1 - Z 0) := by rw [hxy]
      _ = Z 1 := by abel

/-- Non-tautology witness: whenever some root `γ ∉ parabolicRoots t ht J`, the constant pair
`![1, 1]` fails `IsSurjectiveAdjoint`. -/
theorem not_isSurjectiveAdjoint_one_one {J : Set (Fin t.rank)} {γ : Fin t.numRoots}
    (hγ : γ ∉ parabolicRoots t ht J) :
    ¬ IsSurjectiveAdjoint D K J ![1, 1] := by
  intro hsurj
  obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj ![0, (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ]
  have h0 : X + (Y 0).val = 0 := by simpa [adjointLieEquiv_one] using congrFun hXY 0
  have h1 : X + (Y 1).val = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ := by
    simpa [adjointLieEquiv_one] using congrFun hXY 1
  have hmem : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈ parabolicLieSubalgebra t ht J K := by
    have heq : (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ = (Y 1).val - (Y 0).val := by
      rw [← h1, show (Y 0).val = -X from eq_neg_of_add_eq_zero_right h0]; abel
    rw [heq]
    exact (parabolicLieSubalgebra t ht J K).sub_mem (Y 1).property (Y 0).property
  have hrepr := (mem_parabolicLieSubalgebra_iff t ht J K _).mp hmem γ hγ
  have hb : ((chevalleyLieBasis t ht).baseChange K) (.inr γ) =
      (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ := by
    simp [Module.Basis.baseChange_apply]
  rw [← hb, ((chevalleyLieBasis t ht).baseChange K).repr_self, Finsupp.single_eq_same] at hrepr
  exact one_ne_zero hrepr

/-- **Generic `n`-transitivity for all `n ≤ 2`** on every parabolic flag variety `G / P_J`. -/
theorem isGenericallyTransitiveOnFlag_le_two
    (J : Set (Fin t.rank)) {n : ℕ} (hn : n ≤ 2) :
    IsGenericallyTransitiveOnFlag D K J n :=
  isGenericallyTransitiveOnFlag_mono_nat D hn <|
    (isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint D K J 2).mpr
      ⟨![1, longestWeylPoint D K], isSurjectiveAdjoint_one_longest D K J⟩

omit [IsAlgClosed K] in
/-- The `K`-dimension of `K ⊗[ℚ] t.lieAlgebra ht` is `t.rank + t.numRoots`. -/
theorem finrank_lieAlgebra_baseChange :
    Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) = t.rank + t.numRoots := by
  rw [Module.finrank_eq_card_basis ((chevalleyLieBasis t ht).baseChange K),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

omit [IsAlgClosed K] in
/-- The `K`-dimension of `parabolicLieSubalgebra t ht J K` equals `t.rank` plus the number of
roots in `parabolicRoots t ht J`. -/
theorem finrank_parabolicLieSubalgebra (J : Set (Fin t.rank)) :
    Module.finrank K (parabolicLieSubalgebra t ht J K) =
      t.rank + Nat.card {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J} := by
  classical
  let b := (chevalleyLieBasis t ht).baseChange K
  let v : Fin t.rank ⊕ {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J} →
      parabolicLieSubalgebra t ht J K
    | .inl i => ⟨b (.inl i), by
        simpa [b, Module.Basis.baseChange_apply] using
          one_tmul_h_mem_parabolicLieSubalgebra t ht J K i⟩
    | .inr γ => ⟨b (.inr γ.val), by
        simpa [b, Module.Basis.baseChange_apply] using
          one_tmul_chevalleySystem_mem_parabolicLieSubalgebra t ht K γ.property⟩
  let emb : Fin t.rank ⊕ {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J} →
      Fin t.rank ⊕ Fin t.numRoots
    | .inl i => .inl i
    | .inr γ => .inr γ.val
  have hv_coe : ∀ idx, (v idx).val = b (emb idx) := by
    rintro (i | γ) <;> rfl
  have hemb_inj : Function.Injective emb := by
    rintro (i | ⟨γ, hγ⟩) (j | ⟨δ, hδ⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ idx, c idx • b (emb idx) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [hv_coe] using hval
    exact Fintype.linearIndependent_iff.mp (b.linearIndependent.comp emb hemb_inj) c h0
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro ⟨x, hx⟩ _
    have hx' : x = ∑ i : Fin t.rank, b.repr x (.inl i) • b (.inl i) +
        ∑ γ : {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J},
          b.repr x (.inr γ.val) • b (.inr γ.val) := by
      conv_lhs => rw [← b.sum_repr x, Fintype.sum_sum_type]
      congr 1
      have hfilt : ∑ γ : Fin t.numRoots, b.repr x (.inr γ) • b (.inr γ) =
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ γ ∈ parabolicRoots t ht J),
            b.repr x (.inr γ) • b (.inr γ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun γ _ hγ ↦ ?_
        have hnot : γ ∉ parabolicRoots t ht J := by simpa using hγ
        rw [(mem_parabolicLieSubalgebra_iff t ht J K x).mp hx γ hnot, zero_smul]
      rw [hfilt, ← Finset.sum_coe_sort]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
    have hsub : (⟨x, hx⟩ : parabolicLieSubalgebra t ht J K) =
        ∑ i : Fin t.rank, b.repr x (.inl i) • v (.inl i) +
          ∑ γ : {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J},
            b.repr x (.inr γ.val) • v (.inr γ) := by
      apply Subtype.ext
      simpa [v] using hx'
    rw [hsub]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr γ, rfl⟩))
  let bP := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis bP, Fintype.card_sum, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- **Sharp dimension bound for generic `n`-transitivity**:
`n * #{γ ∉ parabolicRoots J} ≤ rank + numRoots`. -/
theorem dim_bound_of_isGenericallyTransitiveOnFlag
    (J : Set (Fin t.rank)) (n : ℕ)
    (hgen : IsGenericallyTransitiveOnFlag D K J n) :
    n * Nat.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J} ≤
      t.rank + t.numRoots := by
  classical
  rw [isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint D K J n] at hgen
  obtain ⟨g, hsurj⟩ := hgen
  let Φ : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) →ₗ[K]
      (Fin n → K ⊗[ℚ] t.lieAlgebra ht) :=
    { toFun := fun p k ↦ p.1 + adjointLieEquiv D K (g k) (p.2 k).val
      map_add' := fun p q ↦ funext fun k ↦ by simp [map_add]; abel
      map_smul' := fun c p ↦ funext fun k ↦ by simp [map_smul] }
  have : Module.Finite K (parabolicLieSubalgebra t ht J K) :=
    FiniteDimensional.of_injective (parabolicLieSubalgebra t ht J K).incl.toLinearMap
      Subtype.val_injective
  have hle : Module.finrank K (Fin n → K ⊗[ℚ] t.lieAlgebra ht) ≤
      Module.finrank K ((K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K)) :=
    LinearMap.finrank_le_finrank_of_surjective (f := Φ) hsurj
  rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    finrank_lieAlgebra_baseChange, finrank_parabolicLieSubalgebra,
    Nat.card_eq_fintype_card] at hle
  rw [Nat.card_eq_fintype_card]
  have hpart : Fintype.card {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J} +
      Fintype.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J} = t.numRoots := by
    have hle2 : Fintype.card {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J} ≤ t.numRoots := by
      simpa [Fintype.card_fin] using
        Fintype.card_subtype_le (fun γ : Fin t.numRoots ↦ γ ∈ parabolicRoots t ht J)
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    omega
  have hmul : n * (t.rank + t.numRoots) =
      n * (t.rank + Fintype.card {γ : Fin t.numRoots // γ ∈ parabolicRoots t ht J}) +
        n * Fintype.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J} := by
    rw [← Nat.mul_add, Nat.add_assoc, hpart]
  omega

end WeylAndDimBound

/-! ### Part 3: Simplicity and Serre Isomorphism Transport -/

section SimplicityAndSerre

variable {t : DynkinType} {ht : t.Valid}

/-- `K ⊗[ℚ] t.lieAlgebra ht` is a simple Lie algebra over any algebraically closed field `K`
of characteristic zero. -/
theorem isSimple_lieAlgebra_baseChange (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    LieAlgebra.IsSimple K (K ⊗[ℚ] t.lieAlgebra ht) := by
  let _ : (t.rootSystemBaseChange ht K).IsIrreducible :=
    (t.hasCartanType_baseChange ht K).isIrreducible ht
  have hsimple : LieAlgebra.IsSimple K (t.lieAlgebraBaseChange ht K) := by
    rw [DynkinType.lieAlgebraBaseChange_def]
    infer_instance
  let _ : LieAlgebra.IsSimple K (t.lieAlgebraBaseChange ht K) := hsimple
  let e : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ t.lieAlgebraBaseChange ht K :=
    t.lieAlgebraBaseChangeEquiv ht K
  refine ⟨fun I ↦ ?_, fun hab ↦ ?_⟩
  · let J : LieIdeal K (t.lieAlgebraBaseChange ht K) :=
      { toSubmodule := I.toSubmodule.map e.toLinearMap
        lie_mem := fun {x y} hy ↦ by
          obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨⁅e.symm x, z⁆, I.lie_mem hz, ?_⟩
          change e ⁅e.symm x, z⁆ = ⁅x, e z⁆
          rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply] }
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J with hJ | hJ
    · left
      rw [eq_bot_iff]
      intro x hx
      have hmem : e x ∈ J := ⟨x, hx, rfl⟩
      rw [hJ, LieSubmodule.mem_bot] at hmem
      have hx0 : x = 0 := e.injective (hmem.trans (map_zero e).symm)
      rw [hx0, LieSubmodule.mem_bot]
    · right
      rw [eq_top_iff]
      intro x _
      have hmem : e x ∈ J := by rw [hJ]; trivial
      obtain ⟨y, hy, hyx⟩ := hmem
      exact e.injective hyx ▸ hy
  · apply LieAlgebra.IsSimple.non_abelian (R := K) (L := t.lieAlgebraBaseChange ht K)
    refine ⟨fun x y ↦ ?_⟩
    have h0 : ⁅e.symm x, e.symm y⁆ = 0 := hab.trivial _ _
    have h1 := congrArg e h0
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply, map_zero] at h1
    exact h1

private lemma tmul_one_injective {A : Type*} [Field A] [CharZero A]
    {M : Type*} [AddCommGroup M] [Module ℚ M] :
    Function.Injective (fun x : M ↦ (1 : A) ⊗ₜ[ℚ] x) := by
  intro x y hxy
  let b := Module.Basis.ofVectorSpace ℚ A
  have hc : b.repr 1 ≠ 0 := fun h ↦
    (one_ne_zero : (1 : A) ≠ 0) (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hc
  have heq := congrArg
    ((TensorProduct.lid ℚ M).toLinearMap ∘ₗ LinearMap.rTensor M (b.coord idx)) hxy
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul] at heq
  exact smul_right_injective M hidx heq

/-- Any rational Lie algebra `L` of dimension `t.rank + t.numRoots` carrying a Serre system
`IsSerreSystem ℚ t.cartanMatrixᵀ H E F` with `E 0 ≠ 0` is canonically isomorphic to
`t.lieAlgebra ht`. -/
noncomputable def lieEquivOfIsSerreSystem {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [FiniteDimensional ℚ L] {H E F : Fin t.rank → L}
    (hS : IsSerreSystem ℚ t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank ℚ L = t.rank + t.numRoots) :
    t.lieAlgebra ht ≃ₗ⁅ℚ⁆ L := by
  let φ : t.lieAlgebra ht →ₗ⁅ℚ⁆ L :=
    (_root_.TauCeti.serreLift hS).comp (t.serreLiftEquiv ht).symm.toLieHom
  have hinj : Function.Injective φ := by
    let A := AlgebraicClosure ℚ
    have hsimpleA : LieAlgebra.IsSimple A (A ⊗[ℚ] t.lieAlgebra ht) :=
      isSimple_lieAlgebra_baseChange A
    let _ : LieAlgebra.IsSimple A (A ⊗[ℚ] t.lieAlgebra ht) := hsimpleA
    let φA : (A ⊗[ℚ] t.lieAlgebra ht) →ₗ⁅A⁆ (A ⊗[ℚ] L) := φ.baseChange A
    have hne : φA ((1 : A) ⊗ₜ[ℚ] (t.lieBasis ht).e ⟨0, t.rank_pos ht⟩) ≠ 0 := by
      rw [LieHom.baseChange_tmul]
      have hval : φ ((t.lieBasis ht).e ⟨0, t.rank_pos ht⟩) = E ⟨0, t.rank_pos ht⟩ := by
        simp [φ]
      rw [hval]
      intro h0
      exact hE0 (tmul_one_injective (A := A) (h0.trans (TensorProduct.tmul_zero L (1 : A)).symm))
    have hker_ne_top : φA.ker ≠ ⊤ := by
      intro htop
      have hmem : (1 : A) ⊗ₜ[ℚ] (t.lieBasis ht).e ⟨0, t.rank_pos ht⟩ ∈ φA.ker := by
        rw [htop]; trivial
      exact hne hmem
    have hinjA : Function.Injective φA :=
      (LieHom.ker_eq_bot φA).mp
        ((LieAlgebra.IsSimple.eq_bot_or_eq_top φA.ker).resolve_right hker_ne_top)
    intro x y hxy
    have h1 : φA ((1 : A) ⊗ₜ[ℚ] x) = φA ((1 : A) ⊗ₜ[ℚ] y) := by
      simp [φA, LieHom.baseChange_tmul, hxy]
    exact tmul_one_injective (A := A) (hinjA h1)
  have hfin : Module.finrank ℚ (t.lieAlgebra ht) = Module.finrank ℚ L := by
    rw [Module.finrank_eq_card_basis (chevalleyLieBasis t ht), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, hdim]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact LieEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- `lieEquivOfIsSerreSystem` maps the Cartan generator `(t.lieBasis ht).h i` to `H i`. -/
@[simp] theorem lieEquivOfIsSerreSystem_h {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [FiniteDimensional ℚ L] {H E F : Fin t.rank → L}
    (hS : IsSerreSystem ℚ t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank ℚ L = t.rank + t.numRoots) (i : Fin t.rank) :
    lieEquivOfIsSerreSystem hS hE0 hdim ((t.lieBasis ht).h i) = H i := by
  change _root_.TauCeti.serreLift hS ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).h i)) = H i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_h, TauCeti.serreLift_serreH]

/-- `lieEquivOfIsSerreSystem` maps the positive generator `(t.lieBasis ht).e i` to `E i`. -/
@[simp] theorem lieEquivOfIsSerreSystem_e {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [FiniteDimensional ℚ L] {H E F : Fin t.rank → L}
    (hS : IsSerreSystem ℚ t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank ℚ L = t.rank + t.numRoots) (i : Fin t.rank) :
    lieEquivOfIsSerreSystem hS hE0 hdim ((t.lieBasis ht).e i) = E i := by
  change _root_.TauCeti.serreLift hS ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).e i)) = E i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_e, TauCeti.serreLift_serreE]

/-- `lieEquivOfIsSerreSystem` maps the negative generator `(t.lieBasis ht).f i` to `F i`. -/
@[simp] theorem lieEquivOfIsSerreSystem_f {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [FiniteDimensional ℚ L] {H E F : Fin t.rank → L}
    (hS : IsSerreSystem ℚ t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank ℚ L = t.rank + t.numRoots) (i : Fin t.rank) :
    lieEquivOfIsSerreSystem hS hE0 hdim ((t.lieBasis ht).f i) = F i := by
  change _root_.TauCeti.serreLift hS ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).f i)) = F i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_f, TauCeti.serreLift_serreF]

/-- Any `K`-Lie algebra `L` of dimension `t.rank + t.numRoots` over an algebraically closed
field `K` of characteristic zero carrying a Serre system `IsSerreSystem K t.cartanMatrixᵀ H E F`
with `E 0 ≠ 0` is canonically isomorphic to `K ⊗[ℚ] t.lieAlgebra ht`. -/
noncomputable def lieEquivBaseChangeOfIsSerreSystem (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {H E F : Fin t.rank → L} (hS : IsSerreSystem K t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank K L = t.rank + t.numRoots) :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ L := by
  let hRL : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  let _ : LieAlgebra ℚ L := hRL
  let φQ : t.lieAlgebra ht →ₗ⁅ℚ⁆ L :=
    (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))).comp
      (t.serreLiftEquiv ht).symm.toLieHom
  let φ : (K ⊗[ℚ] t.lieAlgebra ht) →ₗ⁅K⁆ L :=
    { toFun := TensorProduct.lift
        { toFun := fun c ↦ c • φQ.toLinearMap
          map_add' := fun c₁ c₂ ↦ by ext x; simp [add_smul]
          map_smul' := fun q c ↦ by
            ext x
            simp only [LinearMap.smul_apply, RingHom.id_apply, Algebra.smul_def, mul_smul]
            exact (rat_smul_eq_algebraMap_smul K hRL.toModule q (c • φQ x)).symm }
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a x => simp [TensorProduct.smul_tmul', mul_smul]
        | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      map_lie' := fun {z₁ z₂} ↦ by
        induction z₁ using TensorProduct.inductionOn with
        | tmul a x =>
          induction z₂ using TensorProduct.inductionOn with
          | tmul b y =>
            simp only [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.lift.tmul,
              LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LieHom.coe_toLinearMap,
              LieHom.map_lie, smul_lie, lie_smul, mul_smul]
            exact smul_comm a b _
          | add w₁ w₂ h₁ h₂ => simp [lie_add, map_add, h₁, h₂]
        | add w₁ w₂ h₁ h₂ => simp [add_lie, map_add, h₁, h₂] }
  let _ : LieAlgebra.IsSimple K (K ⊗[ℚ] t.lieAlgebra ht) :=
    isSimple_lieAlgebra_baseChange (ht := ht) K
  have hker_ne : φ.ker ≠ ⊤ := by
    intro htop
    have hmem : (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e ⟨0, t.rank_pos ht⟩ ∈ φ.ker := by
      rw [htop]; trivial
    have hval : φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e ⟨0, t.rank_pos ht⟩) =
        E ⟨0, t.rank_pos ht⟩ := by
      simp [φ, φQ]
    exact hE0 (hval ▸ hmem)
  have hinj : Function.Injective φ :=
    (LieHom.ker_eq_bot φ).mp ((LieAlgebra.IsSimple.eq_bot_or_eq_top φ.ker).resolve_right hker_ne)
  have hfin : Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) = Module.finrank K L := by
    rw [finrank_lieAlgebra_baseChange, hdim]
  exact LieEquiv.ofBijective φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- `lieEquivBaseChangeOfIsSerreSystem` maps `1 ⊗ₜ (t.lieBasis ht).h i` to `H i`. -/
@[simp] theorem lieEquivBaseChangeOfIsSerreSystem_h (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {H E F : Fin t.rank → L} (hS : IsSerreSystem K t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank K L = t.rank + t.numRoots) (i : Fin t.rank) :
    lieEquivBaseChangeOfIsSerreSystem K hS hE0 hdim ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) = H i := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  change (1 : K) • (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))
    ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).h i))) = H i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_h, TauCeti.serreLift_serreH, one_smul]

/-- `lieEquivBaseChangeOfIsSerreSystem` maps `1 ⊗ₜ (t.lieBasis ht).e i` to `E i`. -/
@[simp] theorem lieEquivBaseChangeOfIsSerreSystem_e (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {H E F : Fin t.rank → L} (hS : IsSerreSystem K t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank K L = t.rank + t.numRoots) (i : Fin t.rank) :
    lieEquivBaseChangeOfIsSerreSystem K hS hE0 hdim ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e i) = E i := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  change (1 : K) • (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))
    ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).e i))) = E i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_e, TauCeti.serreLift_serreE, one_smul]

/-- `lieEquivBaseChangeOfIsSerreSystem` maps `1 ⊗ₜ (t.lieBasis ht).f i` to `F i`. -/
@[simp] theorem lieEquivBaseChangeOfIsSerreSystem_f (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {H E F : Fin t.rank → L} (hS : IsSerreSystem K t.cartanMatrixᵀ H E F)
    (hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0)
    (hdim : Module.finrank K L = t.rank + t.numRoots) (i : Fin t.rank) :
    lieEquivBaseChangeOfIsSerreSystem K hS hE0 hdim ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f i) = F i := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  change (1 : K) • (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))
    ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).f i))) = F i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_f, TauCeti.serreLift_serreF, one_smul]

end SimplicityAndSerre

/-! ### Part 4: Opposite Unipotent Radical and Universal `(1, w₀)` Quotient Equivalence -/

section OppositeUnipotent

/-- The opposite unipotent radical `𝔲_J^- ≤ 𝔤_K`, spanned by root vectors `1 ⊗ₜ e_γ` with
`γ ∉ parabolicRoots t ht J`. -/
noncomputable def negUnipotentSubmodule (t : DynkinType) (ht : t.Valid)
    (J : Set (Fin t.rank)) (K : Type u) [Field K] [CharZero K] :
    Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
  Submodule.span K (((chevalleyLieBasis t ht).baseChange K) ''
    {idx | match idx with | .inl _ => False | .inr γ => γ ∉ parabolicRoots t ht J})

/-- Canonical projection `𝔤_K →ₗ[K] 𝔲_J^-` along the direct sum `𝔤_K = 𝔲_J^- ⊕ 𝔭_{J, K}`. -/
noncomputable def projNegUnipotent (t : DynkinType) (ht : t.Valid)
    (J : Set (Fin t.rank)) (K : Type u) [Field K] [CharZero K] :
    (K ⊗[ℚ] t.lieAlgebra ht) →ₗ[K] negUnipotentSubmodule t ht J K :=
  let _ : DecidablePred (fun γ : Fin t.numRoots ↦ γ ∉ parabolicRoots t ht J) :=
    Classical.decPred _
  let b := (chevalleyLieBasis t ht).baseChange K
  { toFun := fun x ↦
      ⟨∑ γ ∈ Finset.univ.filter (fun γ : Fin t.numRoots ↦ γ ∉ parabolicRoots t ht J),
          b.repr x (.inr γ) • b (.inr γ),
        Submodule.sum_mem _ fun γ hγ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨.inr γ, (Finset.mem_filter.mp hγ).2, rfl⟩)⟩
    map_add' := fun x y ↦ Subtype.ext (by simp [map_add, add_smul, Finset.sum_add_distrib])
    map_smul' := fun c x ↦ Subtype.ext (by simp [map_smul, smul_smul, Finset.smul_sum]) }

/-- The intersection `𝔮_{J, K} = 𝔭_{J, K} ∩ Ad(w₀)(𝔭_{J, K})`. -/
noncomputable def parabolicIntersectOpp {t : DynkinType} {ht : t.Valid}
    (D : DynkinType.ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) :
    LieSubalgebra K (K ⊗[ℚ] t.lieAlgebra ht) :=
  parabolicLieSubalgebra t ht J K ⊓
    (parabolicLieSubalgebra t ht J K).map (adjointLieEquiv D K (longestWeylPoint D K)).toLieHom

/-- Membership in `parabolicIntersectOpp D K J`: `x ∈ 𝔭_{J, K}` and `x ∈ Ad(w₀)(𝔭_{J, K})`. -/
theorem mem_parabolicIntersectOpp_iff {t : DynkinType} {ht : t.Valid}
    (D : DynkinType.ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank))
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ parabolicIntersectOpp D K J ↔
      x ∈ parabolicLieSubalgebra t ht J K ∧
        ∃ y ∈ parabolicLieSubalgebra t ht J K,
          adjointLieEquiv D K (longestWeylPoint D K) y = x := by
  change x ∈ parabolicLieSubalgebra t ht J K ∧
    x ∈ (parabolicLieSubalgebra t ht J K).map
      (adjointLieEquiv D K (longestWeylPoint D K)).toLieHom ↔ _
  simp [LieSubalgebra.mem_map]

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [CharZero K]

/-- Any root vector `1 ⊗ₜ e_γ` with `γ ∉ parabolicRoots t ht J` lies in
`negUnipotentSubmodule t ht J K`. -/
theorem one_tmul_chevalleySystem_mem_negUnipotentSubmodule {J : Set (Fin t.rank)}
    {γ : Fin t.numRoots} (hγ : γ ∉ parabolicRoots t ht J) :
    ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈ negUnipotentSubmodule t ht J K := by
  refine Submodule.subset_span ⟨.inr γ, hγ, ?_⟩
  simp [Module.Basis.baseChange_apply]

/-- Coordinate characterization of `negUnipotentSubmodule t ht J K`: an element lies in `𝔲_J^-`
iff its Cartan and `parabolicRoots t ht J` Chevalley-basis coordinates vanish. -/
theorem mem_negUnipotentSubmodule_iff (J : Set (Fin t.rank)) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ negUnipotentSubmodule t ht J K ↔
      (∀ i : Fin t.rank, ((chevalleyLieBasis t ht).baseChange K).repr x (.inl i) = 0) ∧
        ∀ γ : Fin t.numRoots, γ ∈ parabolicRoots t ht J →
          ((chevalleyLieBasis t ht).baseChange K).repr x (.inr γ) = 0 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  constructor
  · intro hx
    refine Submodule.span_induction
      (p := fun a _ ↦ (∀ i, b.repr a (.inl i) = 0) ∧
        ∀ γ, γ ∈ parabolicRoots t ht J → b.repr a (.inr γ) = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i | δ, hidx, rfl⟩
      · exact hidx.elim
      · refine ⟨fun i ↦ ?_, fun γ hγ ↦ ?_⟩
        · rw [b.repr_self, Finsupp.single_eq_of_ne]
          exact Sum.inl_ne_inr
        · rw [b.repr_self, Finsupp.single_eq_of_ne]
          intro h
          exact hidx ((Sum.inr.inj h).symm ▸ hγ)
    · simp
    · intro a d _ _ ha hd
      exact ⟨fun i ↦ by simp [ha.1, hd.1], fun γ hγ ↦ by simp [ha.2 γ hγ, hd.2 γ hγ]⟩
    · intro r a _ ha
      exact ⟨fun i ↦ by simp [ha.1], fun γ hγ ↦ by simp [ha.2 γ hγ]⟩
  · rintro ⟨hinl, hinr⟩
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    cases idx with
    | inl i => rw [hinl i, zero_smul]; exact Submodule.zero_mem _
    | inr γ =>
      by_cases hγ : γ ∈ parabolicRoots t ht J
      · rw [hinr γ hγ, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr γ, hγ, rfl⟩)

/-- Explicit sum expansion of `(projNegUnipotent t ht J K x).1` over root indices
`γ ∉ parabolicRoots t ht J` for any `DecidablePred` instance. -/
theorem projNegUnipotent_val_eq_sum (J : Set (Fin t.rank)) (x : K ⊗[ℚ] t.lieAlgebra ht)
    [DecidablePred (fun γ : Fin t.numRoots ↦ γ ∉ parabolicRoots t ht J)] :
    (projNegUnipotent t ht J K x).val =
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin t.numRoots ↦ γ ∉ parabolicRoots t ht J),
        ((chevalleyLieBasis t ht).baseChange K).repr x (.inr γ) •
          ((chevalleyLieBasis t ht).baseChange K) (.inr γ) := by
  change (∑ γ ∈ @Finset.filter (Fin t.numRoots) (fun γ ↦ γ ∉ parabolicRoots t ht J)
      (Classical.decPred _) Finset.univ, _) = _
  congr 1
  ext γ
  simp

/-- The kernel of `projNegUnipotent t ht J K` is `parabolicLieSubalgebra t ht J K`. -/
theorem projNegUnipotent_eq_zero_iff (J : Set (Fin t.rank)) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    projNegUnipotent t ht J K x = 0 ↔ x ∈ parabolicLieSubalgebra t ht J K := by
  classical
  let b := (chevalleyLieBasis t ht).baseChange K
  rw [mem_parabolicLieSubalgebra_iff]
  constructor
  · intro h γ hγ
    have hval : (∑ δ ∈ Finset.univ.filter (fun δ : Fin t.numRoots ↦ δ ∉ parabolicRoots t ht J),
        b.repr x (.inr δ) • b (.inr δ)) = 0 := by
      rw [← projNegUnipotent_val_eq_sum]; exact congrArg Subtype.val h
    have hrepr := congrArg (b.coord (.inr γ)) hval
    rw [map_sum, map_zero] at hrepr
    have hsum : (∑ δ ∈ Finset.univ.filter (fun δ : Fin t.numRoots ↦ δ ∉ parabolicRoots t ht J),
        b.coord (.inr γ) (b.repr x (.inr δ) • b (.inr δ))) = b.repr x (.inr γ) := by
      rw [Finset.sum_eq_single γ]
      · simp [Module.Basis.coord_apply, b.repr_self]
      · intro δ _ hne
        rw [map_smul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne, smul_zero]
        intro heq; exact hne (Sum.inr.inj heq).symm
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ⟩) hnot
    rwa [hsum] at hrepr
  · intro hx
    apply Subtype.ext
    rw [projNegUnipotent_val_eq_sum]
    exact Finset.sum_eq_zero fun δ hδ ↦ by rw [hx δ (Finset.mem_filter.mp hδ).2, zero_smul]

/-- `projNegUnipotent t ht J K` restricts to the identity on `negUnipotentSubmodule t ht J K`. -/
theorem projNegUnipotent_apply_mem (J : Set (Fin t.rank))
    (u : negUnipotentSubmodule t ht J K) :
    projNegUnipotent t ht J K u.val = u := by
  classical
  let b := (chevalleyLieBasis t ht).baseChange K
  obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K J u.val).mp u.property
  apply Subtype.ext
  rw [projNegUnipotent_val_eq_sum]
  conv_rhs => rw [← b.sum_repr u.val, Fintype.sum_sum_type]
  have h0 : (∑ i : Fin t.rank, b.repr u.val (.inl i) • b (.inl i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hinl i, zero_smul]
  rw [h0, zero_add]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun γ _ hγ ↦ ?_
  have hmem : γ ∈ parabolicRoots t ht J := by simpa using hγ
  rw [hinr γ hmem, zero_smul]

/-- Subtracting `projNegUnipotent t ht J K x` from `x` lies in `parabolicLieSubalgebra t ht J K`. -/
theorem sub_projNegUnipotent_mem_parabolic (J : Set (Fin t.rank)) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x - (projNegUnipotent t ht J K x).val ∈ parabolicLieSubalgebra t ht J K := by
  rw [← projNegUnipotent_eq_zero_iff, map_sub, projNegUnipotent_apply_mem, sub_self]

/-- **Universal `(1, w₀)` Quotient Equivalence**: surjectivity of the adjoint map at
`(1, w₀, g 0, ..., g (r - 1))` is equivalent to surjectivity of
`h ↦ (fun k ↦ π_{𝔲_J^-}(Ad(g k)⁻¹ h))` from `𝔮_{J, K}` onto `(𝔲_J^-)^r`. -/
theorem isSurjectiveAdjoint_cons_one_longest_iff [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) (J : Set (Fin t.rank)) {r : ℕ}
    (g : Fin r → D.points K) :
    IsSurjectiveAdjoint D K J (Fin.cons 1 (Fin.cons (longestWeylPoint D K) g)) ↔
      Function.Surjective
        (fun h : parabolicIntersectOpp D K J ↦ fun k : Fin r ↦
          projNegUnipotent t ht J K (adjointLieEquiv D K (g k)⁻¹ h.val)) := by
  let gFull : Fin (r + 2) → D.points K := Fin.cons 1 (Fin.cons (longestWeylPoint D K) g)
  constructor
  · intro hsurj Z
    let W : Fin (r + 2) → K ⊗[ℚ] t.lieAlgebra ht :=
      Fin.cons 0 (Fin.cons 0 (fun k ↦ adjointLieEquiv D K (g k) (Z k).val))
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj W
    have h0 : X + (Y 0).val = 0 := by
      simpa [gFull, W, adjointLieEquiv_one] using congrFun hXY 0
    have h1 : X + adjointLieEquiv D K (longestWeylPoint D K) (Y 1).val = 0 := by
      simpa [gFull, W] using congrFun hXY 1
    have hX_P : X ∈ parabolicLieSubalgebra t ht J K := by
      have : X = -(Y 0).val := eq_neg_of_add_eq_zero_left h0
      rw [this]
      exact (parabolicLieSubalgebra t ht J K).neg_mem (Y 0).property
    have hX_opp : X ∈ (parabolicLieSubalgebra t ht J K).map
        (adjointLieEquiv D K (longestWeylPoint D K)).toLieHom := by
      refine ⟨-(Y 1).val, (parabolicLieSubalgebra t ht J K).neg_mem (Y 1).property, ?_⟩
      change adjointLieEquiv D K (longestWeylPoint D K) (-(Y 1).val) = X
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left h1).symm
    refine ⟨⟨X, hX_P, hX_opp⟩, funext fun k ↦ ?_⟩
    have hk : X + adjointLieEquiv D K (g k) (Y k.succ.succ).val =
        adjointLieEquiv D K (g k) (Z k).val := by
      simpa [gFull, W] using congrFun hXY k.succ.succ
    have hk' := congrArg (adjointLieEquiv D K (g k)⁻¹) hk
    rw [map_add, adjointLieEquiv_inv_apply, adjointLieEquiv_inv_apply] at hk'
    have hproj := congrArg (projNegUnipotent t ht J K) hk'
    rw [map_add, (projNegUnipotent_eq_zero_iff K J _).mpr (Y k.succ.succ).property, add_zero,
      projNegUnipotent_apply_mem] at hproj
    exact hproj
  · intro hsurj W
    obtain ⟨y0, hy0, y1, hy1, h01⟩ :=
      exists_add_adjoint_longestWeylPoint_eq D K J (W 1 - W 0)
    let X0 := W 0 + y0
    obtain ⟨h, hh⟩ := hsurj (fun k ↦ projNegUnipotent t ht J K
      (adjointLieEquiv D K (g k)⁻¹ (W k.succ.succ - X0)))
    obtain ⟨hp0, p1, hp1, hp1_eq⟩ := h.property
    have hp1_eq' : adjointLieEquiv D K (longestWeylPoint D K) p1 = h.val := hp1_eq
    have hYrest (k : Fin r) :
        adjointLieEquiv D K (g k)⁻¹ (W k.succ.succ - (X0 + h.val)) ∈
          parabolicLieSubalgebra t ht J K := by
      have hhk := congrFun hh k
      dsimp only at hhk
      rw [← projNegUnipotent_eq_zero_iff, sub_add_eq_sub_sub, map_sub, map_sub,
        ← hhk, sub_self]
    let Y : Fin (r + 2) → parabolicLieSubalgebra t ht J K :=
      Fin.cons ⟨-y0 - h.val, (parabolicLieSubalgebra t ht J K).sub_mem
          ((parabolicLieSubalgebra t ht J K).neg_mem hy0) hp0⟩
        (Fin.cons ⟨y1 - p1, (parabolicLieSubalgebra t ht J K).sub_mem hy1 hp1⟩
          (fun k ↦ ⟨_, hYrest k⟩))
    refine ⟨(X0 + h.val, Y), funext fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun k ↦ ?_) j') j
    · simp only [Y, X0, Fin.cons_zero, adjointLieEquiv_one]
      abel
    · simp only [Y, X0, Fin.cons_succ, Fin.cons_zero, map_sub, hp1_eq']
      calc (W 0 + y0 + h.val) + (adjointLieEquiv D K (longestWeylPoint D K) y1 - h.val)
          = W 0 + (y0 + adjointLieEquiv D K (longestWeylPoint D K) y1) := by abel
        _ = W 0 + (W 1 - W 0) := by rw [h01]
        _ = W 1 := by abel
    · simp only [Y, Fin.cons_succ, adjointLieEquiv_apply_inv]
      abel

end OppositeUnipotent

end TauCeti.PopovProof
