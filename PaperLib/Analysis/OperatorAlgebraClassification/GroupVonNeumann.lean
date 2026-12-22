module

public import PaperLib.Analysis.VonNeumannAlgebra.CuculescuMaximal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
public import TauCeti.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.GroupTheory.Amenable.Basic

import Mathlib.GroupTheory.FreeGroup.Center
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.VonNeumannAlgebra.Density
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.FreeGroup.Centralizer

/-!
# Injectivity, Approximate Finite-Dimensionality, and Group von Neumann Algebras

Foundations (under standard Lean axioms) for injectivity (`IsInjective`) and approximate
finite-dimensionality
(`IsAFD`) of concrete von Neumann algebras `M : VonNeumannAlgebra H`, spatial unitary invariance,
finite-dimensional and $\mathcal{B}(\ell^2(\mathbb{N}))$ base cases, discrete group von Neumann
algebras $L(G)$ with their canonical faithful tracial states, the amenability obstruction to
injectivity of $L(G)$, and the free group factor sharpness counterexample $L(\mathbb{F}_2)$.

## Main declarations

* `VonNeumannAlgebra.IsInjective`, `VonNeumannAlgebra.isInjective_def`,
  `VonNeumannAlgebra.isInjective_iff`, `VonNeumannAlgebra.isInjective_iff_nonempty_subtype`,
  `VonNeumannAlgebra.IsAFD`, `VonNeumannAlgebra.isAFD_def`, `VonNeumannAlgebra.isAFD_iff`.
* `VonNeumannAlgebra.IsInjective.mapLinearIsometryEquiv`,
  `VonNeumannAlgebra.isInjective_mapLinearIsometryEquiv_iff`,
  `VonNeumannAlgebra.IsAFD.mapLinearIsometryEquiv`,
  `VonNeumannAlgebra.isAFD_mapLinearIsometryEquiv_iff`.
* `VonNeumannAlgebra.isInjective_top`, `VonNeumannAlgebra.isInjective_bot`,
  `VonNeumannAlgebra.isAFD_of_finiteDimensional`, `VonNeumannAlgebra.isAFD_bot`,
  `VonNeumannAlgebra.isAFD_top_of_finiteDimensional`,
  `VonNeumannAlgebra.isInjective_and_isAFD_top_euclideanSpace`,
  `VonNeumannAlgebra.isInjective_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.isAFD_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.isInjective_and_isAFD_and_not_isFactor_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.isInjective_and_isAFD_top_lp_nat`.
* `VonNeumannAlgebra.lpReindexEquiv`, `VonNeumannAlgebra.leftRegularCLM`,
  `VonNeumannAlgebra.rightRegularCLM`, `VonNeumannAlgebra.groupVonNeumannAlgebra`,
  `VonNeumannAlgebra.leftRegularElem`, `VonNeumannAlgebra.groupDelta`,
  `VonNeumannAlgebra.clm_eq_of_inner_groupDelta_het`,
  `VonNeumannAlgebra.groupTrace`, `VonNeumannAlgebra.groupTrace_conj_leftRegular`,
  `VonNeumannAlgebra.isTracialState_groupTrace`, `VonNeumannAlgebra.isFaithful_groupTrace`.
* `VonNeumannAlgebra.mulUCB`, `VonNeumannAlgebra.leftRegularCLM_mul_mulUCB_mul_star`,
  `VonNeumannAlgebra.amenable_of_isInjective_groupVonNeumannAlgebra`.
* `VonNeumannAlgebra.not_isInjective_groupVonNeumannAlgebra_freeGroup`,
  `VonNeumannAlgebra.isFactor_groupVonNeumannAlgebra_of_icc`,
  `VonNeumannAlgebra.isFactor_groupVonNeumannAlgebra_freeGroup`,
  `VonNeumannAlgebra.not_finiteDimensional_groupVonNeumannAlgebra_of_infinite`,
  `VonNeumannAlgebra.freeGroupTwo_factor_sharpness`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal BoundedContinuousFunction
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Injectivity, Approximate Finite-Dimensionality, and Spatial Invariance -/

section InjectivityAndAFD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra `M : VonNeumannAlgebra H` is **injective** if there exists a
$C^*$-conditional expectation from $\mathcal{B}(H) = \top$ onto `M`. -/
def IsInjective (M : VonNeumannAlgebra H) : Prop :=
  Nonempty (CStarConditionalExpectation (inclusion (le_top : M ≤ ⊤)))

/-- Definitional unfolding of `VonNeumannAlgebra.IsInjective`. -/
theorem isInjective_def (M : VonNeumannAlgebra H) :
    M.IsInjective = Nonempty (CStarConditionalExpectation (inclusion (le_top : M ≤ ⊤))) := rfl

/-- Characterization of `VonNeumannAlgebra.IsInjective` via existence of a $C^*$-conditional
expectation from $\mathcal{B}(H) = \top$ onto `M`. -/
@[grind =] theorem isInjective_iff {M : VonNeumannAlgebra H} :
    M.IsInjective ↔ Nonempty (CStarConditionalExpectation (inclusion (le_top : M ≤ ⊤))) := Iff.rfl

/-- Injectivity of `M` is equivalent to the existence of a $C^*$-conditional expectation along
`M.toStarSubalgebra.subtype : M.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
theorem isInjective_iff_nonempty_subtype {M : VonNeumannAlgebra H} :
    M.IsInjective ↔ Nonempty (CStarConditionalExpectation M.toStarSubalgebra.subtype) := by
  refine ⟨fun ⟨E⟩ ↦ ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀
      { toFun := fun T ↦ E ⟨T, mem_top⟩
        map_add' := fun T S ↦ map_add E ⟨T, mem_top⟩ ⟨S, mem_top⟩
        map_smul' := fun c T ↦ map_smul E c ⟨T, mem_top⟩ }
      fun _ hT ↦ map_nonneg E (Subtype.coe_le_coe.mp hT)
    map_one' := E.map_one', map_mul_left' := fun b a ↦ E.map_mul_left b ⟨a, mem_top⟩
    map_mul_right' := fun a b ↦ E.map_mul_right ⟨a, mem_top⟩ b }⟩, fun ⟨E⟩ ↦ ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀
      { toFun := fun T ↦ E T.val, map_add' := fun T S ↦ map_add E T.val S.val
        map_smul' := fun c T ↦ map_smul E c T.val }
      fun _ hT ↦ map_nonneg E (Subtype.coe_le_coe.mpr hT)
    map_one' := E.map_one', map_mul_left' := fun b a ↦ E.map_mul_left b a.val
    map_mul_right' := fun a b ↦ E.map_mul_right a.val b }⟩⟩

private lemma exists_clm_expectation {M : VonNeumannAlgebra H} (hM : M.IsInjective) :
    ∃ E : (H →L[ℂ] H) →ₗ[ℂ] M,
      (∀ T, 0 ≤ T → 0 ≤ E T) ∧ E 1 = 1 ∧
      (∀ (b : M) (T : H →L[ℂ] H), E (b.val * T) = b * E T) ∧
      (∀ (T : H →L[ℂ] H) (b : M), E (T * b.val) = E T * b) := by
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  refine ⟨{ toFun := fun T ↦ ⟨(E T).val, (E T).property⟩
            map_add' := fun T S ↦ Subtype.ext (congrArg Subtype.val (map_add E T S))
            map_smul' := fun c T ↦ Subtype.ext (congrArg Subtype.val (map_smul E c T)) },
    fun T hT ↦ Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (map_nonneg E hT)),
    Subtype.ext (congrArg Subtype.val E.map_one'),
    fun b T ↦ Subtype.ext (congrArg Subtype.val (E.map_mul_left b T)),
    fun T b ↦ Subtype.ext (congrArg Subtype.val (E.map_mul_right T b))⟩

/-- A concrete von Neumann algebra `M : VonNeumannAlgebra H` is **approximately
finite-dimensional** (`IsAFD`) if it is generated as a von Neumann algebra by an increasing
sequence of finite-dimensional unital $*$-subalgebras of $\mathcal{B}(H)$. -/
def IsAFD (M : VonNeumannAlgebra H) : Prop :=
  ∃ F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H),
    Monotone F ∧ (∀ n, FiniteDimensional ℂ (F n)) ∧
      adjoin (⋃ n, (F n : Set (H →L[ℂ] H))) = M

/-- Definitional unfolding of `VonNeumannAlgebra.IsAFD`. -/
theorem isAFD_def (M : VonNeumannAlgebra H) :
    M.IsAFD = (∃ F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H),
      Monotone F ∧ (∀ n, FiniteDimensional ℂ (F n)) ∧
        adjoin (⋃ n, (F n : Set (H →L[ℂ] H))) = M) := rfl

/-- Characterization of `VonNeumannAlgebra.IsAFD` as generation by an increasing sequence of
finite-dimensional unital $*$-subalgebras of $\mathcal{B}(H)$. -/
@[grind =] theorem isAFD_iff {M : VonNeumannAlgebra H} :
    M.IsAFD ↔ ∃ F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H),
      Monotone F ∧ (∀ n, FiniteDimensional ℂ (F n)) ∧
        adjoin (⋃ n, (F n : Set (H →L[ℂ] H))) = M := Iff.rfl

end InjectivityAndAFD

section SpatialInvariance

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Spatial unitary conjugation preserves injectivity of concrete von Neumann algebras. -/
theorem IsInjective.mapLinearIsometryEquiv {M : VonNeumannAlgebra H₁} (hM : M.IsInjective)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : (VonNeumannAlgebra.mapLinearIsometryEquiv U M).IsInjective := by
  rw [isInjective_iff_nonempty_subtype] at hM ⊢
  obtain ⟨E⟩ := hM; let e := U.conjStarAlgEquiv
  have hmem (T : H₂ →L[ℂ] H₂) :
      e (E (e.symm T)).val ∈ VonNeumannAlgebra.mapLinearIsometryEquiv U M := by
    rw [mem_mapLinearIsometryEquiv, ← LinearIsometryEquiv.symm_conjStarAlgEquiv]
    change e.symm (e (E (e.symm T)).val) ∈ M
    rw [e.symm_apply_apply]; exact (E (e.symm T)).property
  have hsymm_mem {T : H₂ →L[ℂ] H₂} (hT : T ∈ VonNeumannAlgebra.mapLinearIsometryEquiv U M) :
      e.symm T ∈ M := by
    simpa only [e, ← LinearIsometryEquiv.symm_conjStarAlgEquiv] using
      mem_mapLinearIsometryEquiv.mp hT
  refine ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀
      { toFun := fun T ↦ ⟨e (E (e.symm T)).val, hmem T⟩
        map_add' := fun T S ↦ Subtype.ext <| by
          change e (E (e.symm (T + S))).val = e (E (e.symm T)).val + e (E (e.symm S)).val
          rw [map_add, map_add, AddMemClass.coe_add, map_add]
        map_smul' := fun c T ↦ Subtype.ext <| by
          change e (E (e.symm (c • T))).val = c • e (E (e.symm T)).val
          rw [map_smul, map_smul, SetLike.val_smul, map_smul] }
      fun T hT ↦ by
        rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero]
        have h1 : 0 ≤ e.symm T := map_nonneg (PositiveLinearMap.ofClass e.symm) hT
        have h2 : (0 : H₁ →L[ℂ] H₁) ≤ (E (e.symm T)).val := by
          simpa only [ZeroMemClass.coe_zero] using Subtype.coe_le_coe.mpr (map_nonneg E h1)
        exact map_nonneg (PositiveLinearMap.ofClass e) h2
    map_one' := Subtype.ext <| by change e (E (e.symm 1)).val = 1; simp
    map_mul_left' := fun b a ↦ Subtype.ext <| by
      let b' : M.toStarSubalgebra := ⟨e.symm b.val, hsymm_mem b.property⟩
      have hmul : (E (b'.val * e.symm a)).val = b'.val * (E (e.symm a)).val :=
        congrArg Subtype.val (E.map_mul_left b' (e.symm a))
      change e (E (e.symm (b.val * a))).val = b.val * e (E (e.symm a)).val
      rw [show e.symm (b.val * a) = b'.val * e.symm a by simp [b'], hmul, map_mul]; simp [b']
    map_mul_right' := fun a b ↦ Subtype.ext <| by
      let b' : M.toStarSubalgebra := ⟨e.symm b.val, hsymm_mem b.property⟩
      have hmul : (E (e.symm a * b'.val)).val = (E (e.symm a)).val * b'.val :=
        congrArg Subtype.val (E.map_mul_right (e.symm a) b')
      change e (E (e.symm (a * b.val))).val = e (E (e.symm a)).val * b.val
      rw [show e.symm (a * b.val) = e.symm a * b'.val by simp [b'], hmul, map_mul]; simp [b'] }⟩

/-- Injectivity of a concrete von Neumann algebra is invariant under spatial unitary equivalence.
-/
theorem isInjective_mapLinearIsometryEquiv_iff {M : VonNeumannAlgebra H₁} (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (VonNeumannAlgebra.mapLinearIsometryEquiv U M).IsInjective ↔ M.IsInjective :=
  ⟨fun h ↦ by simpa [← mapLinearIsometryEquiv_symm] using h.mapLinearIsometryEquiv U.symm,
    fun h ↦ h.mapLinearIsometryEquiv U⟩

/-- Spatial unitary conjugation preserves approximate finite-dimensionality. -/
theorem IsAFD.mapLinearIsometryEquiv {M : VonNeumannAlgebra H₁} (hM : M.IsAFD)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : (VonNeumannAlgebra.mapLinearIsometryEquiv U M).IsAFD := by
  obtain ⟨F, hmono, hfin, hadj⟩ := hM
  refine ⟨fun n ↦ (F n).map U.conjStarAlgEquiv.toStarAlgHom,
    fun _ _ h ↦ StarSubalgebra.map_mono (hmono h), fun n ↦ ?_, ?_⟩
  · have := hfin n
    let f : F n →ₗ[ℂ] (F n).map U.conjStarAlgEquiv.toStarAlgHom :=
      { toFun := fun x ↦ ⟨U.conjStarAlgEquiv x.val, StarSubalgebra.mem_map.mpr ⟨x.val, x.property,
          rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add U.conjStarAlgEquiv x.val y.val)
        map_smul' := fun c x ↦ Subtype.ext (map_smul U.conjStarAlgEquiv c x.val) }
    refine Module.Finite.of_surjective f fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩
  · have hunion : (⋃ n, ((F n).map U.conjStarAlgEquiv.toStarAlgHom : Set (H₂ →L[ℂ] H₂))) =
        U.conjStarAlgEquiv '' (⋃ n, (F n : Set (H₁ →L[ℂ] H₁))) := by rw [Set.image_iUnion]; rfl
    rw [hunion, ← mapLinearIsometryEquiv_adjoin, hadj]

/-- Approximate finite-dimensionality is invariant under spatial unitary equivalence. -/
theorem isAFD_mapLinearIsometryEquiv_iff {M : VonNeumannAlgebra H₁} (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (VonNeumannAlgebra.mapLinearIsometryEquiv U M).IsAFD ↔ M.IsAFD :=
  ⟨fun h ↦ by simpa [← mapLinearIsometryEquiv_symm] using h.mapLinearIsometryEquiv U.symm,
    fun h ↦ h.mapLinearIsometryEquiv U⟩

end SpatialInvariance

/-! ### Section 2: Base Cases (under standard Lean axioms) for Injectivity and AFD -/

section BaseCases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full operator algebra $\mathcal{B}(H) = \top$ is always injective. -/
theorem isInjective_top : (⊤ : VonNeumannAlgebra H).IsInjective := ⟨idExpectation ⊤⟩

/-- The scalar von Neumann algebra $\mathbb{C} \cdot 1_H = \bot$ is always injective. -/
theorem isInjective_bot : (⊥ : VonNeumannAlgebra H).IsInjective := by
  by_cases hH : Nontrivial H
  · obtain ⟨w, hw⟩ := exists_ne (0 : H)
    let v : H := (‖w‖⁻¹ : ℂ) • w
    have hv_inner : ⟪v, v⟫_ℂ = 1 := by
      have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      rw [inner_self_eq_norm_sq_to_K, hv]; simp
    let φ : (⊤ : VonNeumannAlgebra H) →ₗ[ℂ] (⊥ : VonNeumannAlgebra H) :=
      { toFun := fun T ↦ algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, T.val v⟫_ℂ
        map_add' := fun T S ↦ by
          change algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, (T.val + S.val) v⟫_ℂ = _
          rw [add_apply, inner_add_right, map_add]
        map_smul' := fun c T ↦ by
          change algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, (c • T.val) v⟫_ℂ = _
          rw [smul_apply, inner_smul_right, RingHom.id_apply,
            Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul] }
    refine ⟨{
      toPositiveLinearMap := PositiveLinearMap.mk₀ φ fun T hT ↦ by
        change 0 ≤ algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, T.val v⟫_ℂ
        rw [Algebra.algebraMap_eq_smul_one]
        exact smul_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive.mp
          (Subtype.coe_le_coe.mpr hT)).inner_nonneg_right v) zero_le_one
      map_one' := by
        change algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, v⟫_ℂ = 1; rw [hv_inner, map_one]
      map_mul_left' := fun b a ↦ by
        obtain ⟨c, hc⟩ := mem_bot.mp b.property
        have hb : b = algebraMap ℂ (⊥ : VonNeumannAlgebra H) c := Subtype.ext hc.symm
        change algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, (b.val * a.val) v⟫_ℂ =
          b * algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, a.val v⟫_ℂ
        rw [← hc, Algebra.algebraMap_eq_smul_one (A := H →L[ℂ] H), smul_mul_assoc, one_mul,
          smul_apply, inner_smul_right, map_mul, ← hb]
      map_mul_right' := fun a b ↦ by
        obtain ⟨c, hc⟩ := mem_bot.mp b.property
        have hb : b = algebraMap ℂ (⊥ : VonNeumannAlgebra H) c := Subtype.ext hc.symm
        change algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, (a.val * b.val) v⟫_ℂ =
          algebraMap ℂ (⊥ : VonNeumannAlgebra H) ⟪v, a.val v⟫_ℂ * b
        rw [← hc, Algebra.algebraMap_eq_smul_one (A := H →L[ℂ] H), mul_smul_comm, mul_one,
          smul_apply, inner_smul_right, mul_comm, map_mul, ← hb] }⟩
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    have : Subsingleton (H →L[ℂ] H) := inferInstance
    have : Subsingleton (⊥ : VonNeumannAlgebra H) := inferInstance
    exact ⟨{ toPositiveLinearMap := PositiveLinearMap.mk₀ 0 (fun _ _ ↦ le_rfl)
             map_one' := Subsingleton.elim _ _, map_mul_left' := fun _ _ ↦ Subsingleton.elim _ _
             map_mul_right' := fun _ _ ↦ Subsingleton.elim _ _ }⟩

/-- Every finite-dimensional concrete von Neumann algebra is approximately finite-dimensional. -/
theorem isAFD_of_finiteDimensional {M : VonNeumannAlgebra H} [FiniteDimensional ℂ M] : M.IsAFD :=
  ⟨fun _ ↦ M.toStarSubalgebra, monotone_const, fun _ ↦ inferInstance, by
    simp only [Set.iUnion_const, coe_toStarSubalgebra, adjoin_eq]⟩

/-- The scalar von Neumann algebra $\mathbb{C} \cdot 1_H = \bot$ is approximately
finite-dimensional. -/
theorem isAFD_bot : (⊥ : VonNeumannAlgebra H).IsAFD := by
  have : FiniteDimensional ℂ (⊥ : VonNeumannAlgebra H) :=
    Module.Finite.of_surjective (Algebra.linearMap ℂ (⊥ : VonNeumannAlgebra H))
      fun ⟨_, hx⟩ ↦ by obtain ⟨c, rfl⟩ := mem_bot.mp hx; exact ⟨c, rfl⟩
  exact isAFD_of_finiteDimensional

/-- When `H` is finite-dimensional, $\mathcal{B}(H) = \top$ is approximately finite-dimensional. -/
theorem isAFD_top_of_finiteDimensional [FiniteDimensional ℂ H] :
    (⊤ : VonNeumannAlgebra H).IsAFD := by
  have : FiniteDimensional ℂ (H →L[ℂ] H) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  have : FiniteDimensional ℂ (⊤ : VonNeumannAlgebra H) :=
    Module.Finite.of_injective (⊤ : VonNeumannAlgebra H).toStarSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  exact isAFD_of_finiteDimensional

/-- For every `n : ℕ`, the finite-dimensional matrix algebra $\mathcal{B}(\mathbb{C}^n)$ is both
injective and approximately finite-dimensional. -/
theorem isInjective_and_isAFD_top_euclideanSpace (n : ℕ) :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsInjective ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsAFD :=
  ⟨isInjective_top, isAFD_top_of_finiteDimensional⟩

/-- On `EuclideanSpace ℂ (Fin 2)`, the diagonal von Neumann algebra `diagVonNeumannAlgebra` is
injective via the diagonal pinching conditional expectation. -/
theorem isInjective_diagVonNeumannAlgebra : diagVonNeumannAlgebra.IsInjective := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have he_inner (i : Fin 2) : ⟪e i, e i⟫_ℂ = 1 := by simp [e]
  have hdiag_e (d : Fin 2 → ℂ) (i : Fin 2) : diagTwoStarAlgHom d (e i) = d i • e i := by
    ext j; by_cases hij : j = i
    · subst hij; simp [e]
    · simp [e, hij]
  let pin : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₗ[ℂ] diagVonNeumannAlgebra :=
    { toFun := fun T ↦ ⟨diagTwoStarAlgHom (fun i ↦ ⟪e i, T.val (e i)⟫_ℂ), ⟨_, rfl⟩⟩
      map_add' := fun T S ↦ Subtype.ext <| by
        change diagTwoStarAlgHom (fun i ↦ ⟪e i, (T.val + S.val) (e i)⟫_ℂ) =
          diagTwoStarAlgHom (fun i ↦ ⟪e i, T.val (e i)⟫_ℂ) +
            diagTwoStarAlgHom (fun i ↦ ⟪e i, S.val (e i)⟫_ℂ)
        rw [show (fun i ↦ ⟪e i, (T.val + S.val) (e i)⟫_ℂ) =
          (fun i ↦ ⟪e i, T.val (e i)⟫_ℂ) + (fun i ↦ ⟪e i, S.val (e i)⟫_ℂ) by
            ext i; simp [inner_add_right], map_add]
      map_smul' := fun c T ↦ Subtype.ext <| by
        change diagTwoStarAlgHom (fun i ↦ ⟪e i, (c • T.val) (e i)⟫_ℂ) =
          c • diagTwoStarAlgHom (fun i ↦ ⟪e i, T.val (e i)⟫_ℂ)
        rw [show (fun i ↦ ⟪e i, (c • T.val) (e i)⟫_ℂ) = c • (fun i ↦ ⟪e i, T.val (e i)⟫_ℂ) by
          ext i; simp [inner_smul_right], map_smul] }
  have hpin_nonneg : ∀ T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      0 ≤ T → 0 ≤ pin T := fun T hT ↦ by
    have hd : ∀ i : Fin 2, 0 ≤ ⟪e i, T.val (e i)⟫_ℂ := fun i ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr hT)).inner_nonneg_right (e i)
    have hd_conj (i : Fin 2) : (starRingEnd ℂ) ⟪e i, T.val (e i)⟫_ℂ = ⟪e i, T.val (e i)⟫_ℂ :=
      Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (hd i)).2.symm
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      change star (diagTwoStarAlgHom (fun i ↦ ⟪e i, T.val (e i)⟫_ℂ)) = _
      rw [← map_star]; congr 1; ext i; exact hd_conj i
    · change 0 ≤ ⟪diagTwoStarAlgHom (fun i ↦ ⟪e i, T.val (e i)⟫_ℂ) v, v⟫_ℂ
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [diagTwoStarAlgHom_apply, RCLike.inner_apply, map_mul, hd_conj]
      rw [show v i * (⟪e i, T.val (e i)⟫_ℂ * (starRingEnd ℂ) (v i)) =
        ⟪e i, T.val (e i)⟫_ℂ * ((starRingEnd ℂ) (v i) * v i) by ring]
      exact mul_nonneg (hd i) (by simpa only [RCLike.star_def] using star_mul_self_nonneg (v i))
  have hb_eq (b : diagVonNeumannAlgebra) : ∃ c : Fin 2 → ℂ, b.val = diagTwoStarAlgHom c := by
    obtain ⟨c, hc⟩ :=
        mem_diagVonNeumannAlgebra_iff.mp b.property; exact ⟨c, by ext v i; exact hc v i⟩
  refine ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀ pin hpin_nonneg
    map_one' := Subtype.ext <| by
      change diagTwoStarAlgHom (fun i ↦ ⟪e i, e i⟫_ℂ) = 1
      rw [show (fun i : Fin 2 ↦ ⟪e i, e i⟫_ℂ) = 1 by ext i; exact he_inner i, map_one]
    map_mul_left' := fun b a ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := hb_eq b
      change diagTwoStarAlgHom (fun i ↦ ⟪e i, (b.val * a.val) (e i)⟫_ℂ) =
        b.val * diagTwoStarAlgHom (fun i ↦ ⟪e i, a.val (e i)⟫_ℂ)
      rw [hc, ← map_mul]; congr 1; ext i
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hdiag_e, inner_smul_left]; simp
    map_mul_right' := fun a b ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := hb_eq b
      change diagTwoStarAlgHom (fun i ↦ ⟪e i, (a.val * b.val) (e i)⟫_ℂ) =
        diagTwoStarAlgHom (fun i ↦ ⟪e i, a.val (e i)⟫_ℂ) * b.val
      rw [hc, ← map_mul]; congr 1; ext i
      rw [mul_apply_eq_comp, hdiag_e, map_smul, inner_smul_right, mul_comm]; rfl }⟩

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is approximately finite-dimensional. -/
theorem isAFD_diagVonNeumannAlgebra : diagVonNeumannAlgebra.IsAFD := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] diagVonNeumannAlgebra :=
    { toFun := fun d ↦ ⟨diagTwoStarAlgHom d, ⟨d, rfl⟩⟩
      map_add' := fun d₁ d₂ ↦ Subtype.ext (map_add diagTwoStarAlgHom d₁ d₂)
      map_smul' := fun c d ↦ Subtype.ext (map_smul diagTwoStarAlgHom c d) }
  have : FiniteDimensional ℂ diagVonNeumannAlgebra :=
    Module.Finite.of_surjective f fun ⟨_, d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩
  exact isAFD_of_finiteDimensional

/-- `diagVonNeumannAlgebra` is injective and approximately finite-dimensional, yet not a factor. -/
theorem isInjective_and_isAFD_and_not_isFactor_diagVonNeumannAlgebra :
    diagVonNeumannAlgebra.IsInjective ∧ diagVonNeumannAlgebra.IsAFD ∧
      ¬ diagVonNeumannAlgebra.IsFactor :=
  ⟨isInjective_diagVonNeumannAlgebra, isAFD_diagVonNeumannAlgebra,
    not_isFactor_diagVonNeumannAlgebra⟩

private lemma clm_eq_of_apply_single {ι : Type*} [DecidableEq ι]
    {T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ i : ι, T (lp.single (E := fun _ : ι ↦ ℂ) 2 i 1) =
      S (lp.single (E := fun _ : ι ↦ ℂ) 2 i 1)) : T = S := by
  ext1 ξ
  have hT := (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map T.toLinearMap T.continuous
  have hS := (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map S.toLinearMap S.continuous
  refine (hT.congr_fun fun i ↦ ?_).unique hS
  have hsi : lp.single (E := fun _ : ι ↦ ℂ) 2 i (ξ i) =
      ξ i • lp.single (E := fun _ : ι ↦ ℂ) 2 i 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  change S (lp.single (E := fun _ : ι ↦ ℂ) 2 i (ξ i)) =
    T (lp.single (E := fun _ : ι ↦ ℂ) 2 i (ξ i))
  rw [hsi, map_smul, map_smul, h i]

/-- The type $\mathrm{I}_\infty$ factor $\mathcal{B}(\ell^2(\mathbb{N}))$ is both injective and
approximately finite-dimensional. -/
theorem isInjective_and_isAFD_top_lp_nat :
    (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).IsInjective ∧
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).IsAFD := by
  refine ⟨isInjective_top, ?_⟩
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e : ℕ → H := fun k ↦ lp.single 2 k 1
  let E : ℕ → ℕ → (H →L[ℂ] H) := fun i j ↦ InnerProductSpace.rankOne ℂ (e i) (e j)
  have he_inner (j k : ℕ) : ⟪e j, e k⟫_ℂ = if j = k then 1 else 0 := by
    rw [lp.inner_single_left]; by_cases hjk : j = k
    · subst hjk; simp [e]
    · simp [e, hjk]
  have hE_mul (i j k l : ℕ) : E i j * E k l = if j = k then E i l else 0 := by
    ext1 ξ
    simp only [E, mul_apply_eq_comp, InnerProductSpace.rankOne_apply, inner_smul_right, he_inner]
    split_ifs <;> simp
  have hE_star (i j : ℕ) : star (E i j) = E j i := by
    simp [E, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  let S : ℕ → Set (H →L[ℂ] H) := fun n ↦
    insert (1 : H →L[ℂ] H) (Set.range fun p : Fin n × Fin n ↦ E p.1.val p.2.val)
  let F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H) := fun n ↦
    { carrier := (Submodule.span ℂ (S n) : Set (H →L[ℂ] H))
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb, zero_mem' := Submodule.zero_mem _
      one_mem' := Submodule.subset_span (Set.mem_insert _ _)
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ x * b ∈ Submodule.span ℂ (S n))
          ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
          (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact SMulMemClass.smul_mem c hx) ha
        intro x hx
        refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ Submodule.span ℂ (S n))
          ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
          (fun c _ _ hy ↦ by rw [mul_smul_comm]; exact SMulMemClass.smul_mem c hy) hb
        intro y hy
        rcases hx with rfl | ⟨⟨i, j⟩, rfl⟩
        · simpa using Submodule.subset_span hy
        · rcases hy with rfl | ⟨⟨k, l⟩, rfl⟩
          · simpa using Submodule.subset_span (s := S n) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
          · rw [hE_mul]; split_ifs
            · exact Submodule.subset_span (s := S n) (Set.mem_insert_of_mem _ ⟨(i, l), rfl⟩)
            · exact zero_mem _
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact SMulMemClass.smul_mem c (Submodule.subset_span (Set.mem_insert _ _))
      star_mem' := fun {a} ha ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ star x ∈ Submodule.span ℂ (S n))
          ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [star_add]; exact add_mem h₁ h₂)
          (fun c _ _ hx ↦ by rw [star_smul]; exact SMulMemClass.smul_mem _ hx) ha
        rintro x (rfl | ⟨⟨i, j⟩, rfl⟩)
        · simpa using Submodule.subset_span (Set.mem_insert _ _)
        · rw [hE_star]
          exact Submodule.subset_span (s := S n) (Set.mem_insert_of_mem _ ⟨(j, i), rfl⟩) }
  refine ⟨F, fun m n hmn ↦ Submodule.span_mono ?_,
    fun n ↦ FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).insert _), ?_⟩
  · rintro _ (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨(⟨i.val, i.isLt.trans_le hmn⟩, ⟨j.val, j.isLt.trans_le hmn⟩),
        rfl⟩
  · have hcomm_le : (adjoin (⋃ n, (F n : Set (H →L[ℂ] H)))).commutant ≤ ⊥ := by
      intro T hT; rw [mem_bot]
      refine ⟨⟪e 0, T (e 0)⟫_ℂ, (clm_eq_of_apply_single fun i ↦ ?_).symm⟩
      have hEi_mem : E i 0 ∈ adjoin (⋃ n, (F n : Set (H →L[ℂ] H))) :=
        subset_adjoin _ (Set.mem_iUnion.mpr ⟨i + 1, Submodule.subset_span (s := S (i + 1))
          (Set.mem_insert_of_mem _ ⟨(⟨i, Nat.lt_succ_self i⟩, ⟨0, Nat.succ_pos i⟩), rfl⟩)⟩)
      have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp hT (E i 0) hEi_mem) (e 0)
      have hEi0 : E i 0 (e 0) = e i := by rw [InnerProductSpace.rankOne_apply, he_inner]; simp
      simp only [mul_apply_eq_comp, hEi0, E, InnerProductSpace.rankOne_apply] at hcomm
      simpa [Algebra.algebraMap_eq_smul_one, e] using hcomm.symm
    have htop_le := commutant_le_commutant hcomm_le
    rw [commutant_bot, commutant_commutant] at htop_le
    exact eq_top_iff.mpr htop_le

end BaseCases

/-! ### Section 3: Discrete Group von Neumann Algebras and the Canonical Trace -/

section GroupVonNeumann

/-- Reindexing $\ell^2(G, \mathbb{C})$ along a permutation `e : G ≃ G` as a unitary equivalence. -/
noncomputable def lpReindexEquiv {G : Type*} (e : G ≃ G) :
    lp (fun _ : G ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun ξ := ⟨fun x ↦ ξ (e x), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    ((e.summable_iff (f := fun x : G ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
  invFun ξ := ⟨fun x ↦ ξ (e.symm x), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    ((e.symm.summable_iff (f := fun x : G ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ξ := by ext x; simp
  right_inv ξ := by ext x; simp
  norm_map' ξ := by
    let η : lp (fun _ : G ↦ ℂ) 2 := ⟨fun x ↦ ξ (e x),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        ((e.summable_iff (f := fun x : G ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
          ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
    change ‖η‖ = ‖ξ‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖η‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      exact Equiv.tsum_eq e (fun x ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)
    rw [h2] at hsq
    exact (sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp (by simpa using hsq)

/-- Coordinatewise evaluation of `lpReindexEquiv e` on $\ell^2(G)$. -/
@[simp, grind =] theorem lpReindexEquiv_apply {G : Type*} (e : G ≃ G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (x : G) : lpReindexEquiv e ξ x = ξ (e x) := rfl

private lemma star_lpReindexEquiv {G : Type*} (e : G ≃ G) :
    star (lpReindexEquiv e).toLinearIsometry.toContinuousLinearMap =
      (lpReindexEquiv e.symm).toLinearIsometry.toContinuousLinearMap := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h := (lpReindexEquiv e).inner_map_map (lpReindexEquiv e.symm ξ) η
  have he : lpReindexEquiv e (lpReindexEquiv e.symm ξ) = ξ := by ext x; simp
  rw [he] at h; exact h

private lemma lpReindexEquiv_single {G : Type*} [DecidableEq G] (e : G ≃ G) (x : G) (c : ℂ) :
    lpReindexEquiv e (lp.single (E := fun _ : G ↦ ℂ) 2 x c) =
      lp.single (E := fun _ : G ↦ ℂ) 2 (e.symm x) c := by
  ext y; rw [lpReindexEquiv_apply, lp.single_apply, lp.single_apply]
  by_cases h : y = e.symm x
  · subst h; simp
  · have h' : e y ≠ x := fun hy ↦ h (by rw [← hy, Equiv.symm_apply_apply])
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

private lemma lpReindexEquiv_mem_unitary {G : Type*} (e : G ≃ G) :
    (lpReindexEquiv e).toLinearIsometry.toContinuousLinearMap ∈
      unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) := by
  rw [Unitary.mem_iff, star_lpReindexEquiv]
  exact ⟨by ext ξ x; simp, by ext ξ x; simp⟩

/-- The canonical standard basis vector $\delta_g \in \ell^2(G)$ (independent of decidable
equality on `G`). -/
noncomputable def groupDelta {G : Type*} (g : G) : lp (fun _ : G ↦ ℂ) 2 := by
  classical exact lp.single 2 g 1

/-- Identification of `groupDelta g` with `lp.single 2 g 1` when `G` has decidable equality. -/
theorem groupDelta_eq_single {G : Type*} [DecidableEq G] (g : G) :
    groupDelta g = lp.single (E := fun _ : G ↦ ℂ) 2 g 1 := by
  ext x; dsimp [groupDelta]; by_cases h : x = g
  · subst h; simp
  · simp [h]

/-- Taking the inner product with `groupDelta g` on the left extracts the `g`-th coordinate. -/
@[simp] theorem inner_groupDelta_left {G : Type*} (g : G) (ξ : lp (fun _ : G ↦ ℂ) 2) :
    ⟪groupDelta g, ξ⟫_ℂ = ξ g := by
  classical rw [groupDelta_eq_single, lp.inner_single_left]; simp

/-- Equality of bounded linear operators $\ell^2(\iota_1) \to \ell^2(\iota_2)$ checked on
matrix coefficients $\langle \delta_a, T \delta_b \rangle$. -/
theorem clm_eq_of_inner_groupDelta_het {ι₁ ι₂ : Type*}
    {T S : lp (fun _ : ι₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι₂ ↦ ℂ) 2}
    (h : ∀ (a : ι₂) (b : ι₁),
      ⟪groupDelta a, T (groupDelta b)⟫_ℂ = ⟪groupDelta a, S (groupDelta b)⟫_ℂ) :
    T = S := by
  classical
  have happly : ∀ b : ι₁, T (groupDelta b) = S (groupDelta b) := fun b ↦ by
    ext a
    rw [← inner_groupDelta_left, ← inner_groupDelta_left]
    exact h a b
  ext1 ξ
  have hT :=
    (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map T.toLinearMap T.continuous
  have hS :=
    (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map S.toLinearMap S.continuous
  refine (hT.congr_fun fun i ↦ ?_).unique hS
  have hsi : lp.single (E := fun _ : ι₁ ↦ ℂ) 2 i (ξ i) = ξ i • groupDelta i := by
    rw [groupDelta_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]
  change S (lp.single (E := fun _ : ι₁ ↦ ℂ) 2 i (ξ i)) =
    T (lp.single (E := fun _ : ι₁ ↦ ℂ) 2 i (ξ i))
  rw [hsi, map_smul, map_smul, happly i]

/-- The left regular unitary operator $\lambda_g \in \mathcal{B}(\ell^2(G))$, defined by
$(\lambda_g \xi)(x) = \xi(g^{-1} x)$. -/
noncomputable def leftRegularCLM (G : Type*) [Group G] (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  (lpReindexEquiv (Equiv.mulLeft g⁻¹)).toLinearIsometry.toContinuousLinearMap

/-- Coordinatewise evaluation $(\lambda_g \xi)(x) = \xi(g^{-1} x)$ of `leftRegularCLM`. -/
@[simp, grind =] theorem leftRegularCLM_apply {G : Type*} [Group G] (g : G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (x : G) : leftRegularCLM G g ξ x = ξ (g⁻¹ * x) := rfl

/-- The left regular operator at the identity element is the identity operator. -/
@[simp] theorem leftRegularCLM_one (G : Type*) [Group G] : leftRegularCLM G 1 = 1 := by
  ext ξ x; simp

/-- Multiplicativity of the left regular representation: $\lambda_{gh} = \lambda_g \lambda_h$. -/
theorem leftRegularCLM_mul {G : Type*} [Group G] (g h : G) :
    leftRegularCLM G (g * h) = leftRegularCLM G g * leftRegularCLM G h := by
  ext ξ x; simp [mul_assoc]

/-- Adjoint of the left regular unitary operator: $\lambda_g^* = \lambda_{g^{-1}}$. -/
@[simp] theorem star_leftRegularCLM {G : Type*} [Group G] (g : G) :
    star (leftRegularCLM G g) = leftRegularCLM G g⁻¹ := by
  rw [leftRegularCLM, star_lpReindexEquiv]; ext ξ x; simp

/-- Every left regular operator $\lambda_g$ is unitary in $\mathcal{B}(\ell^2(G))$. -/
theorem leftRegularCLM_mem_unitary {G : Type*} [Group G] (g : G) :
    leftRegularCLM G g ∈ unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  lpReindexEquiv_mem_unitary _

/-- Action of `leftRegularCLM G g` on a single-entry vector `lp.single 2 x c`. -/
@[simp] theorem leftRegularCLM_single {G : Type*} [Group G] [DecidableEq G] (g x : G) (c : ℂ) :
    leftRegularCLM G g (lp.single (E := fun _ : G ↦ ℂ) 2 x c) =
      lp.single (E := fun _ : G ↦ ℂ) 2 (g * x) c := by
  simpa [leftRegularCLM] using lpReindexEquiv_single (Equiv.mulLeft g⁻¹) x c

/-- The right regular unitary operator $\rho_g \in \mathcal{B}(\ell^2(G))$, defined by
$(\rho_g \xi)(x) = \xi(x g)$. -/
noncomputable def rightRegularCLM (G : Type*) [Group G] (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  (lpReindexEquiv (Equiv.mulRight g)).toLinearIsometry.toContinuousLinearMap

/-- Coordinatewise evaluation $(\rho_g \xi)(x) = \xi(x g)$ of `rightRegularCLM`. -/
@[simp, grind =] theorem rightRegularCLM_apply {G : Type*} [Group G] (g : G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (x : G) : rightRegularCLM G g ξ x = ξ (x * g) := rfl

/-- The right regular operator at the identity element is the identity operator. -/
@[simp] theorem rightRegularCLM_one (G : Type*) [Group G] : rightRegularCLM G 1 = 1 := by
  ext ξ x; simp

/-- Multiplicativity of the right regular representation: $\rho_{gh} = \rho_g \rho_h$. -/
theorem rightRegularCLM_mul {G : Type*} [Group G] (g h : G) :
    rightRegularCLM G (g * h) = rightRegularCLM G g * rightRegularCLM G h := by
  ext ξ x; simp [mul_assoc]

/-- Adjoint of the right regular unitary operator: $\rho_g^* = \rho_{g^{-1}}$. -/
@[simp] theorem star_rightRegularCLM {G : Type*} [Group G] (g : G) :
    star (rightRegularCLM G g) = rightRegularCLM G g⁻¹ := by
  rw [rightRegularCLM, star_lpReindexEquiv]; ext ξ x; simp

/-- Every right regular operator $\rho_g$ is unitary in $\mathcal{B}(\ell^2(G))$. -/
theorem rightRegularCLM_mem_unitary {G : Type*} [Group G] (g : G) :
    rightRegularCLM G g ∈ unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  lpReindexEquiv_mem_unitary _

/-- Left and right regular representations commute on $\ell^2(G)$. -/
theorem commute_leftRegularCLM_rightRegularCLM {G : Type*} [Group G] (g h : G) :
    Commute (leftRegularCLM G g) (rightRegularCLM G h) := by
  rw [commute_iff_eq]; ext ξ x; simp [mul_assoc]

/-- Action of `rightRegularCLM G g` on a single-entry vector `lp.single 2 x c`. -/
@[simp] theorem rightRegularCLM_single {G : Type*} [Group G] [DecidableEq G] (g x : G) (c : ℂ) :
    rightRegularCLM G g (lp.single (E := fun _ : G ↦ ℂ) 2 x c) =
      lp.single (E := fun _ : G ↦ ℂ) 2 (x * g⁻¹) c := by
  simpa [rightRegularCLM] using lpReindexEquiv_single (Equiv.mulRight g) x c

/-- Action of the left regular operator on standard basis vectors:
$\lambda_g \delta_x = \delta_{g x}$. -/
@[simp] theorem leftRegularCLM_groupDelta {G : Type*} [Group G] (g x : G) :
    leftRegularCLM G g (groupDelta x) = groupDelta (g * x) := by
  classical rw [groupDelta_eq_single, groupDelta_eq_single, leftRegularCLM_single]

/-- Action of the right regular operator on standard basis vectors:
$\rho_g \delta_x = \delta_{x g^{-1}}$. -/
@[simp] theorem rightRegularCLM_groupDelta {G : Type*} [Group G] (g x : G) :
    rightRegularCLM G g (groupDelta x) = groupDelta (x * g⁻¹) := by
  classical rw [groupDelta_eq_single, groupDelta_eq_single, rightRegularCLM_single]

/-- The **discrete group von Neumann algebra** $L(G) \coloneqq \{\lambda_g : g \in G\}''$ acting on
$\ell^2(G)$. -/
noncomputable def groupVonNeumannAlgebra (G : Type*) [Group G] :
    VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2) :=
  adjoin (Set.range (leftRegularCLM G))

/-- Definitional unfolding of `VonNeumannAlgebra.groupVonNeumannAlgebra`. -/
theorem groupVonNeumannAlgebra_def (G : Type*) [Group G] :
    groupVonNeumannAlgebra G = adjoin (Set.range (leftRegularCLM G)) := rfl

/-- Every left regular unitary $\lambda_g$ belongs to the group von Neumann algebra $L(G)$. -/
theorem leftRegularCLM_mem_groupVonNeumannAlgebra {G : Type*} [Group G] (g : G) :
    leftRegularCLM G g ∈ groupVonNeumannAlgebra G := subset_adjoin _ ⟨g, rfl⟩

/-- The left regular unitary $\lambda_g$ viewed as an element of $L(G)$. -/
noncomputable def leftRegularElem (G : Type*) [Group G] (g : G) : groupVonNeumannAlgebra G :=
  ⟨leftRegularCLM G g, leftRegularCLM_mem_groupVonNeumannAlgebra g⟩

/-- Coercion of `leftRegularElem G g` to $\mathcal{B}(\ell^2(G))$ equals `leftRegularCLM G g`. -/
@[simp] theorem coe_leftRegularElem {G : Type*} [Group G] (g : G) :
    (leftRegularElem G g : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
      leftRegularCLM G g := rfl

/-- Every right regular unitary $\rho_g$ belongs to the commutant $L(G)'$. -/
theorem rightRegularCLM_mem_commutant_groupVonNeumannAlgebra {G : Type*} [Group G] (g : G) :
    rightRegularCLM G g ∈ (groupVonNeumannAlgebra G).commutant := by
  rw [groupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
  rintro T (⟨h, rfl⟩ | hT)
  · exact (commute_leftRegularCLM_rightRegularCLM h g).eq
  · obtain ⟨h, hh⟩ := Set.mem_star.mp hT
    rw [show T = leftRegularCLM G h⁻¹ by rw [← star_leftRegularCLM, hh, star_star]]
    exact (commute_leftRegularCLM_rightRegularCLM h⁻¹ g).eq

/-- The canonical vector state $\tau_G(x) = \langle \delta_1, x \delta_1 \rangle$ on the group von
Neumann algebra $L(G)$. -/
noncomputable def groupTrace (G : Type*) [Group G] : groupVonNeumannAlgebra G →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪groupDelta (1 : G), x.val (groupDelta (1 : G))⟫_ℂ
      map_add' := fun x y ↦ by
        change ⟪groupDelta (1 : G), (x.val + y.val) (groupDelta 1)⟫_ℂ = _
        rw [add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        change ⟪groupDelta (1 : G), (c • x.val) (groupDelta 1)⟫_ℂ = c * _
        rw [smul_apply, inner_smul_right] }
    fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right _

/-- Evaluation formula $\tau_G(x) = \langle \delta_1, x \delta_1 \rangle$ for `groupTrace`. -/
theorem groupTrace_apply {G : Type*} [Group G] (x : groupVonNeumannAlgebra G) :
    groupTrace G x = ⟪groupDelta (1 : G), x.val (groupDelta (1 : G))⟫_ℂ := rfl

/-- Evaluation of `groupTrace` using `lp.single 2 1 1` when `G` has decidable equality. -/
theorem groupTrace_apply_single {G : Type*} [Group G] [DecidableEq G]
    (x : groupVonNeumannAlgebra G) :
    groupTrace G x =
      ⟪lp.single (E := fun _ : G ↦ ℂ) 2 1 1, x.val (lp.single (E := fun _ : G ↦ ℂ) 2 1 1)⟫_ℂ := by
  rw [groupTrace_apply, groupDelta_eq_single]

/-- The canonical trace $\tau_G$ on $L(G)$ is invariant under conjugation by every left regular
unitary $\lambda_g$. -/
theorem groupTrace_conj_leftRegular {G : Type*} [Group G] (g : G) (x : groupVonNeumannAlgebra G) :
    groupTrace G (leftRegularElem G g * x * star (leftRegularElem G g)) = groupTrace G x := by
  rw [groupTrace_apply, groupTrace_apply]
  have hstar_vec : star (leftRegularCLM G g) (groupDelta (1 : G)) =
      rightRegularCLM G g (groupDelta (1 : G)) := by
    rw [star_leftRegularCLM, leftRegularCLM_groupDelta, rightRegularCLM_groupDelta, mul_one,
      one_mul]
  have hcomm : x.val (rightRegularCLM G g (groupDelta (1 : G))) =
      rightRegularCLM G g (x.val (groupDelta (1 : G))) :=
    DFunLike.congr_fun
      (mem_commutant_iff.mp
          (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g) x.val x.property)
      (groupDelta (1 : G))
  calc ⟪groupDelta (1 : G),
        (leftRegularCLM G g * x.val * star (leftRegularCLM G g)) (groupDelta (1 : G))⟫_ℂ
      = ⟪star (leftRegularCLM G g) (groupDelta (1 : G)),
          x.val (star (leftRegularCLM G g) (groupDelta (1 : G)))⟫_ℂ := by
        simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪rightRegularCLM G g (groupDelta (1 : G)),
          rightRegularCLM G g (x.val (groupDelta (1 : G)))⟫_ℂ := by rw [hstar_vec, hcomm]
    _ = ⟪groupDelta (1 : G), x.val (groupDelta (1 : G))⟫_ℂ :=
        (lpReindexEquiv (Equiv.mulRight g)).inner_map_map _ _

/-- The canonical vector state $\tau_G$ is a tracial state on $L(G)$. -/
theorem isTracialState_groupTrace (G : Type*) [Group G] : (groupTrace G).IsTracialState := by
  rw [PositiveLinearMap.isTracialState_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [groupTrace_apply]; change ⟪groupDelta (1 : G), groupDelta (1 : G)⟫_ℂ = 1
    rw [inner_groupDelta_left]; classical rw [groupDelta_eq_single, lp.single_apply_self]
  · let δ₁ := groupDelta (1 : G)
    let Tsub : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
      { carrier := {a | a ∈ groupVonNeumannAlgebra G ∧
          ∀ b : groupVonNeumannAlgebra G, ⟪δ₁, (a * b.val) δ₁⟫_ℂ = ⟪δ₁, (b.val * a) δ₁⟫_ℂ}
        mul_mem' := fun {a₁ a₂} ha₁ ha₂ ↦ ⟨mul_mem ha₁.1 ha₂.1, fun b ↦ by
          have h1 := ha₁.2 (⟨a₂, ha₂.1⟩ * b); have h2 := ha₂.2 (b * ⟨a₁, ha₁.1⟩)
          change ⟪δ₁, (a₁ * (a₂ * b.val)) δ₁⟫_ℂ = ⟪δ₁, ((a₂ * b.val) * a₁) δ₁⟫_ℂ at h1
          change ⟪δ₁, (a₂ * (b.val * a₁)) δ₁⟫_ℂ = ⟪δ₁, ((b.val * a₁) * a₂) δ₁⟫_ℂ at h2
          rw [mul_assoc, h1, mul_assoc, h2, mul_assoc]⟩
        one_mem' := ⟨one_mem _, fun _ ↦ by simp⟩
        add_mem' := fun {a₁ a₂} ha₁ ha₂ ↦ ⟨add_mem ha₁.1 ha₂.1, fun b ↦ by
          simp only [add_mul, mul_add, add_apply, inner_add_right, ha₁.2 b, ha₂.2 b]⟩
        zero_mem' := ⟨zero_mem _, fun _ ↦ by simp⟩
        algebraMap_mem' := fun c ↦ ⟨algebraMap_mem _ c, fun _ ↦ by
          simp [Algebra.algebraMap_eq_smul_one]⟩
        star_mem' := fun {a} ha ↦ ⟨star_mem ha.1, fun b ↦ by
          have h1 : ⟪δ₁, (star a * b.val) δ₁⟫_ℂ = (starRingEnd ℂ) ⟪δ₁, (star b.val * a) δ₁⟫_ℂ := by
            rw [← inner_conj_symm]; congr 1
            rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.adjoint_inner_right]
          have h2 : ⟪δ₁, (b.val * star a) δ₁⟫_ℂ = (starRingEnd ℂ) ⟪δ₁, (a * star b.val) δ₁⟫_ℂ := by
            rw [← inner_conj_symm]; congr 1
            rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right,
              ContinuousLinearMap.adjoint_inner_left]
          have hb := ha.2 (star b)
          change ⟪δ₁, (a * star b.val) δ₁⟫_ℂ = ⟪δ₁, (star b.val * a) δ₁⟫_ℂ at hb
          rw [h1, h2, hb]⟩ }
    have hadj_le : StarAlgebra.adjoin ℂ (Set.range (leftRegularCLM G)) ≤ Tsub :=
      StarAlgebra.adjoin_le fun _ ⟨g, hg⟩ ↦ hg ▸ ⟨leftRegularCLM_mem_groupVonNeumannAlgebra g,
        fun b ↦ by
          have hconj := groupTrace_conj_leftRegular g (b * leftRegularElem G g)
          have hu_star : leftRegularElem G g * (b * leftRegularElem G g) *
              star (leftRegularElem G g) = leftRegularElem G g * b := Subtype.ext <| by
            change leftRegularCLM G g * (b.val * leftRegularCLM G g) * star (leftRegularCLM G g) =
              leftRegularCLM G g * b.val
            rw [mul_assoc, mul_assoc, (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary g)).2,
              mul_one]
          rw [hu_star, groupTrace_apply, groupTrace_apply] at hconj; exact hconj⟩
    have hδ_norm : ‖δ₁‖ = 1 := by
      classical rw [show δ₁ = groupDelta (1 : G) from rfl, groupDelta_eq_single,
        lp.norm_single (by simp)]; simp
    apply eq_of_forall_dist_le; intro ε hε
    let δ : ℝ := ε / (2 * (‖y.val‖ + 1))
    obtain ⟨t, ht, happrox⟩ := exists_forall_norm_sub_apply_lt_of_mem_adjoin x.property
      (fun b : Bool ↦ if b then y.val δ₁ else δ₁) (div_pos hε (by positivity) : 0 < δ)
    have ht_eq := (hadj_le ht).2 y
    have hdiff : groupTrace G (x * y) - groupTrace G (y * x) =
        ⟪δ₁, x.val (y.val δ₁) - t (y.val δ₁)⟫_ℂ + ⟪y.val.adjoint δ₁, t δ₁ - x.val δ₁⟫_ℂ := by
      rw [groupTrace_apply, groupTrace_apply]
      change ⟪δ₁, (x.val * y.val) δ₁⟫_ℂ - ⟪δ₁, (y.val * x.val) δ₁⟫_ℂ = _
      simp only [mul_apply_eq_comp] at ht_eq ⊢
      rw [inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, ht_eq]; ring
    rw [dist_eq_norm, hdiff]
    have hbound1 : ‖⟪δ₁, x.val (y.val δ₁) - t (y.val δ₁)⟫_ℂ‖ ≤ δ :=
      (norm_inner_le_norm _ _).trans (by rw [hδ_norm, one_mul]; exact (happrox true).le)
    have hbound2 : ‖⟪y.val.adjoint δ₁, t δ₁ - x.val δ₁⟫_ℂ‖ ≤ ‖y.val‖ * δ :=
      (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (y.val.adjoint.le_opNorm _) (norm_nonneg _)).trans <| by
          rw [LinearIsometryEquiv.norm_map, hδ_norm, mul_one, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (happrox false).le (norm_nonneg _)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ δ + ‖y.val‖ * δ := add_le_add hbound1 hbound2
      _ = (‖y.val‖ + 1) * δ := by ring
      _ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : (‖y.val‖ + 1 : ℝ) ≠ 0)]
      _ ≤ ε := by linarith

private lemma eq_zero_of_apply_groupDelta_one {G : Type*} [Group G]
    {x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} (hx : x ∈ groupVonNeumannAlgebra G)
    (h0 : x (groupDelta (1 : G)) = 0) : x = 0 := by
  classical
  refine clm_eq_of_apply_single fun g ↦ ?_
  rw [← groupDelta_eq_single]
  have hg : groupDelta g = rightRegularCLM G g⁻¹ (groupDelta (1 : G)) := by
    rw [rightRegularCLM_groupDelta, one_mul, inv_inv]
  have hcomm := DFunLike.congr_fun
    (mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g⁻¹) x hx)
    (groupDelta (1 : G))
  simp only [mul_apply_eq_comp] at hcomm
  rw [hg, hcomm, h0, map_zero, zero_apply]

/-- The canonical vector state $\tau_G$ is faithful on $L(G)$. -/
theorem isFaithful_groupTrace (G : Type*) [Group G] : (groupTrace G).IsFaithful := by
  intro x hx; rw [groupTrace_apply] at hx
  have hinner : ⟪x.val (groupDelta (1 : G)), x.val (groupDelta (1 : G))⟫_ℂ = 0 := by
    change ⟪groupDelta (1 : G), (star x.val * x.val) (groupDelta (1 : G))⟫_ℂ = 0 at hx
    simpa [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] using hx
  exact Subtype.ext (eq_zero_of_apply_groupDelta_one x.property (inner_self_eq_zero.mp hinner))

end GroupVonNeumann

/-! ### Section 4: Diagonal Multiplication and the Amenability Obstruction -/

section AmenabilityObstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Coordinatewise diagonal multiplication by a bounded uniformly continuous real function
`f : TauCeti.UCB G` acting on $\ell^2(G)$. -/
noncomputable def mulUCB (f : UCB G) : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2)
    ⟨fun x ↦ ((f : G →ᵇ ℝ) x : ℂ), memℓp_infty ⟨‖f‖, by
      rintro _ ⟨x, rfl⟩
      simpa using BoundedContinuousFunction.norm_coe_le_norm (f : G →ᵇ ℝ) x⟩⟩

/-- Coordinatewise evaluation $(M_f \xi)(x) = f(x) \xi(x)$ of `mulUCB`. -/
@[simp, grind =] theorem mulUCB_apply (f : UCB G) (ξ : lp (fun _ : G ↦ ℂ) 2) (x : G) :
    mulUCB f ξ x = ((f : G →ᵇ ℝ) x : ℂ) * ξ x := by simp [mulUCB]

/-- Diagonal multiplication by the constant function $1 \in \mathrm{UCB}(G)$ is the identity
operator. -/
@[simp] theorem mulUCB_one : mulUCB (1 : UCB G) = 1 := by ext ξ x; simp

/-- Additivity of `mulUCB` in the bounded uniformly continuous function. -/
theorem mulUCB_add (f₁ f₂ : UCB G) : mulUCB (f₁ + f₂) = mulUCB f₁ + mulUCB f₂ := by
  ext ξ x; simp [add_mul]

/-- Real scalar homogeneity of `mulUCB`. -/
theorem mulUCB_smul (c : ℝ) (f : UCB G) : mulUCB (c • f) = (c : ℂ) • mulUCB f := by
  ext ξ x
  rw [mulUCB_apply, smul_apply, FunLike.coe_smul, Pi.smul_apply, mulUCB_apply, smul_eq_mul]
  change (((c * (f : G →ᵇ ℝ) x : ℝ) : ℂ)) * ξ x = _
  rw [Complex.ofReal_mul, mul_assoc]

/-- Nonnegative functions in `TauCeti.UCB G` act as positive operators on $\ell^2(G)$. -/
theorem mulUCB_nonneg {f : UCB G} (hf : 0 ≤ f) : 0 ≤ mulUCB f := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, mulUCB, lp.isPositive_diagonalCLM_iff]
  exact fun x ↦ Complex.zero_le_real.mpr (UCB.le_def.mp hf x)

/-- Left regular covariance of diagonal multiplication:
$\lambda_g M_f \lambda_g^* = M_{L_g f}$ for every $g \in G$ and $f \in \mathrm{UCB}(G)$. -/
theorem leftRegularCLM_mul_mulUCB_mul_star (g : G) (f : UCB G) :
    leftRegularCLM G g * mulUCB f * star (leftRegularCLM G g) =
      mulUCB (UCB.leftTranslation g f) := by
  ext ξ x; simp [UCB.leftTranslation_apply]

/-- **Amenability obstruction for injective group von Neumann algebras.** If the discrete group
von Neumann algebra $L(G)$ is injective, then $G$ is amenable. -/
theorem amenable_of_isInjective_groupVonNeumannAlgebra
    (h : (groupVonNeumannAlgebra G).IsInjective) : Amenable G := by
  obtain ⟨E, hE_pos, hE_one, hE_left, hE_right⟩ := exists_clm_expectation h
  let φ : UCB G →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (groupTrace G (E (mulUCB f))).re
      map_add' := fun f₁ f₂ ↦ by
        simp only [groupTrace_apply]
        have hadd : (E (mulUCB (f₁ + f₂))).val = (E (mulUCB f₁)).val + (E (mulUCB f₂)).val := by
          rw [mulUCB_add, map_add]; rfl
        rw [hadd, add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c f ↦ by
        simp only [groupTrace_apply, RingHom.id_apply, smul_eq_mul]
        have hsmul : (E (mulUCB (c • f))).val = (c : ℂ) • (E (mulUCB f)).val := by
          rw [mulUCB_smul, map_smul]; rfl
        rw [hsmul, smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] }
  have hφ_nonneg : ∀ f : UCB G, 0 ≤ f → 0 ≤ φ f := fun f hf ↦
    (Complex.nonneg_iff.mp (map_nonneg (groupTrace G) (hE_pos _ (mulUCB_nonneg hf)))).1
  have hφ_one : φ 1 = 1 := by
    change (groupTrace G (E (mulUCB 1))).re = 1
    rw [mulUCB_one, hE_one, (isTracialState_groupTrace G).map_one, Complex.one_re]
  refine (amenable_iff G).mpr
    ⟨Mean.mk₀ φ hφ_nonneg hφ_one, Mean.isLeftInvariant_iff.mpr fun g f ↦ ?_⟩
  rw [Mean.mk₀_apply, Mean.mk₀_apply]
  change (groupTrace G (E (mulUCB (UCB.leftTranslation g f)))).re =
    (groupTrace G (E (mulUCB f))).re
  have hcov : mulUCB (UCB.leftTranslation g f) =
      (leftRegularElem G g).val * mulUCB f * (star (leftRegularElem G g)).val :=
    (leftRegularCLM_mul_mulUCB_mul_star g f).symm
  rw [hcov, hE_right, hE_left, groupTrace_conj_leftRegular g]

end AmenabilityObstruction

/-! ### Section 5: Free Group Factors and Sharpness Counterexample $L(\mathbb{F}_2)$ -/

section FreeGroupFactors

/-- For any type `α` with at least two elements, the free group von Neumann algebra
$L(\mathbb{F}_\alpha)$ is not injective. -/
theorem not_isInjective_groupVonNeumannAlgebra_freeGroup {α : Type*} [Nontrivial α] :
    ¬ (groupVonNeumannAlgebra (FreeGroup α)).IsInjective := fun h ↦
  @not_amenable_freeGroup α _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl)
    (@amenable_of_isInjective_groupVonNeumannAlgebra (FreeGroup α) _ ⊥
      (@DiscreteTopology.mk _ ⊥ rfl) h)

/-- **Murray–von Neumann ICC criterion.** If every non-identity element $g \neq 1$ of a group $G$
has an infinite conjugacy class $\{h g h^{-1} : h \in G\}$, then $L(G)$ is a factor. -/
theorem isFactor_groupVonNeumannAlgebra_of_icc {G : Type*} [Group G]
    (hicc : ∀ g : G, g ≠ 1 → Set.Infinite {h * g * h⁻¹ | h : G}) :
    (groupVonNeumannAlgebra G).IsFactor := by
  rw [isFactor_iff, eq_bot_iff]; intro z hz
  obtain ⟨hzL, hzC⟩ := mem_center_iff.mp hz
  let ξ : lp (fun _ : G ↦ ℂ) 2 := z (groupDelta (1 : G))
  have hconj : ∀ h x : G, ξ (h * x * h⁻¹) = ξ x := fun h x ↦ by
    have hcommL := DFunLike.congr_fun
      (mem_commutant_iff.mp hzC (leftRegularCLM G h⁻¹)
        (leftRegularCLM_mem_groupVonNeumannAlgebra h⁻¹))
      (rightRegularCLM G h⁻¹ (groupDelta (1 : G)))
    have hcommR := DFunLike.congr_fun
      (mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra h⁻¹) z hzL)
      (groupDelta (1 : G))
    simp only [mul_apply_eq_comp] at hcommL hcommR
    have hfix : leftRegularCLM G h⁻¹ (rightRegularCLM G h⁻¹ ξ) = ξ := by
      dsimp [ξ]
      rw [← hcommR, hcommL, rightRegularCLM_groupDelta, leftRegularCLM_groupDelta, one_mul,
        inv_inv, inv_mul_cancel]
    simpa [mul_assoc] using congrArg (fun v : lp (fun _ : G ↦ ℂ) 2 ↦ v x) hfix
  have hzero : ∀ g : G, g ≠ 1 → ξ g = 0 := fun g hg ↦ by
    by_contra hne
    set c : ℝ := ‖ξ g‖ ^ 2
    have hc : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hsumm : Summable fun x : G ↦ ‖ξ x‖ ^ 2 := by
      have h := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h; simpa using h
    obtain ⟨N, hN⟩ := exists_nat_gt ((∑' x : G, ‖ξ x‖ ^ 2) / c)
    obtain ⟨t, ht_sub, ht_card⟩ := (hicc g hg).exists_subset_card_eq N
    have hsum_eq : ∑ x ∈ t, ‖ξ x‖ ^ 2 = (N : ℝ) * c := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ c) fun x hx ↦ by
          obtain ⟨h, rfl⟩ := ht_sub hx; rw [hconj h g],
        Finset.sum_const, ht_card, nsmul_eq_mul]
    have hle : (N : ℝ) * c ≤ ∑' x : G, ‖ξ x‖ ^ 2 :=
      hsum_eq ▸ hsumm.sum_le_tsum t fun _ _ ↦ sq_nonneg _
    linarith [(div_lt_iff₀ hc).mp hN]
  have hvec : (z - algebraMap ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (ξ 1))
      (groupDelta (1 : G)) = 0 := by
    classical
    ext g
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, sub_eq_zero]
    change ξ g = ξ 1 * groupDelta (1 : G) g; rw [groupDelta_eq_single]
    by_cases hg : g = 1
    · subst hg; rw [lp.single_apply_self, mul_one]
    · rw [hzero g hg, lp.single_apply_ne (E := fun _ : G ↦ ℂ) 2 1 1 hg, mul_zero]
  rw [mem_bot]
  exact ⟨ξ 1, (sub_eq_zero.mp
    (eq_zero_of_apply_groupDelta_one (sub_mem hzL (algebraMap_mem _ (ξ 1))) hvec)).symm⟩

private lemma freeGroup_of_zpow_ne_one {α : Type*} (c : α) {k : ℤ} (hk : k ≠ 0) :
    FreeGroup.of c ^ k ≠ 1 := by
  intro h
  have hlift := congrArg (FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ℤ)) h
  simp only [map_zpow, FreeGroup.lift_apply_of, map_one] at hlift
  rw [show Multiplicative.ofAdd (1 : ℤ) ^ k = Multiplicative.ofAdd k by
    rw [← ofAdd_zsmul]; simp] at hlift
  exact hk (Multiplicative.ofAdd.injective hlift)

/-- For any type `α` with at least two elements, the free group von Neumann algebra
$L(\mathbb{F}_\alpha)$ is a factor. -/
theorem isFactor_groupVonNeumannAlgebra_freeGroup {α : Type*} [Nontrivial α] :
    (groupVonNeumannAlgebra (FreeGroup α)).IsFactor := by
  refine isFactor_groupVonNeumannAlgebra_of_icc fun g hg ↦ ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hnc : ∃ c : α, ¬ Commute g (FreeGroup.of c) := by
    by_contra hall; push Not at hall
    exact hg (FreeGroup.eq_one_of_commute_of_of_commute_of hab (hall a) (hall b))
  obtain ⟨c, hc⟩ := hnc
  let φ : ℤ → FreeGroup α := fun k ↦ FreeGroup.of c ^ k * g * (FreeGroup.of c ^ k)⁻¹
  have hφ_inj : Function.Injective φ := fun m n hmn ↦ by
    by_contra hne
    have hcomm_pow : Commute g (FreeGroup.of c ^ (m - n)) := by
      have h1 : FreeGroup.of c ^ m * g = FreeGroup.of c ^ n * g * (FreeGroup.of c ^ n)⁻¹ *
          FreeGroup.of c ^ m := by
        simpa [φ, mul_assoc] using congrArg (· * FreeGroup.of c ^ m) hmn
      have h2 : FreeGroup.of c ^ (m - n) * g = g * FreeGroup.of c ^ (m - n) := by
        calc FreeGroup.of c ^ (m - n) * g
            = (FreeGroup.of c ^ n)⁻¹ * (FreeGroup.of c ^ m * g) := by
              rw [sub_eq_neg_add, zpow_add, zpow_neg, mul_assoc]
          _ = (FreeGroup.of c ^ n)⁻¹ *
                (FreeGroup.of c ^ n * g * (FreeGroup.of c ^ n)⁻¹ * FreeGroup.of c ^ m) := by
              rw [h1]
          _ = g * ((FreeGroup.of c ^ n)⁻¹ * FreeGroup.of c ^ m) := by group
          _ = g * FreeGroup.of c ^ (m - n) := by rw [sub_eq_neg_add, zpow_add, zpow_neg]
      exact h2.symm
    exact hc (IsFreeGroup.commute_trans hcomm_pow (Commute.zpow_left rfl _)
      (freeGroup_of_zpow_ne_one c (sub_ne_zero.mpr hne)))
  exact (Set.infinite_range_of_injective hφ_inj).mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)

/-- For every infinite group $G$, the group von Neumann algebra $L(G)$ is infinite-dimensional over
$\mathbb{C}$. -/
theorem not_finiteDimensional_groupVonNeumannAlgebra_of_infinite {G : Type*} [Group G]
    [Infinite G] : ¬ FiniteDimensional ℂ (groupVonNeumannAlgebra G) := by
  intro hfin; classical
  let ev : groupVonNeumannAlgebra G →ₗ[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    { toFun := fun x ↦ x.val (groupDelta (1 : G)), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : ev ∘ leftRegularElem G = fun g : G ↦ lp.single (E := fun _ : G ↦ ℂ) 2 g 1 := by
    funext g
    change leftRegularCLM G g (groupDelta (1 : G)) = lp.single (E := fun _ : G ↦ ℂ) 2 g 1
    rw [leftRegularCLM_groupDelta, mul_one, groupDelta_eq_single]
  have hli : LinearIndependent ℂ (leftRegularElem G) :=
    LinearIndependent.of_comp ev (hcomp ▸ lp.linearIndependent_single_one)
  have : Finite G := Cardinal.mk_lt_aleph0_iff.mp hli.lt_aleph0_of_finiteDimensional
  exact not_finite G

/-- **Sharpness counterexample $L(\mathbb{F}_2)$.** The free group von Neumann algebra
$L(\mathbb{F}_2)$ acts on a separable Hilbert space, is an infinite-dimensional factor admitting a
faithful tracial state, and is not injective. -/
theorem freeGroupTwo_factor_sharpness :
    TopologicalSpace.SeparableSpace (lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) ∧
      ¬ FiniteDimensional ℂ (groupVonNeumannAlgebra (FreeGroup (Fin 2))) ∧
      (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsFactor ∧
      (groupTrace (FreeGroup (Fin 2))).IsTracialState ∧
      (groupTrace (FreeGroup (Fin 2))).IsFaithful ∧
      ¬ (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsInjective := by
  have : Countable (FreeGroup (Fin 2)) :=
    Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
  have : Infinite (FreeGroup (Fin 2)) :=
    Infinite.of_injective (fun k : ℤ ↦ FreeGroup.of (0 : Fin 2) ^ k) fun m n hmn ↦ by
      dsimp only at hmn; by_contra hne
      exact freeGroup_of_zpow_ne_one (0 : Fin 2) (sub_ne_zero.mpr hne)
        (by rw [zpow_sub, hmn, mul_inv_cancel])
  exact ⟨lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤),
    not_finiteDimensional_groupVonNeumannAlgebra_of_infinite,
    isFactor_groupVonNeumannAlgebra_freeGroup,
    isTracialState_groupTrace (FreeGroup (Fin 2)),
    isFaithful_groupTrace (FreeGroup (Fin 2)),
    not_isInjective_groupVonNeumannAlgebra_freeGroup⟩

end FreeGroupFactors

end VonNeumannAlgebra
