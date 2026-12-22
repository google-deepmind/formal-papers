module

public import PaperLib.RingTheory.Henselian.Valuation
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Valuation.RamificationGroup

import PaperLib.RingTheory.Valuation.GaloisDefect
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Henselization of Valued Fields via the Decomposition Field

Constructs `(A.henselizationField, A.henselizationSubring)` for `A : ValuationSubring K` inside
`SeparableClosure K` as the decomposition fixed field, proving Henselianity, immediacy in arbitrary
rank, self-henselization, and witnesses over `ℚ` and `ℚ⸨X⸩`.

## Main declarations

* **Galois action & Krull topology (`ValuationSubring`)**: `isClosed_decompositionSubgroup`,
  `exists_lift_decompositionSubgroup_of_finiteGalois`,
  `exists_valuation_sub_lt_one_of_mem_fixedField_decompositionSubgroup`,
  `exists_valuation_eq_of_mem_fixedField_decompositionSubgroup`.
* **Valued field henselization (`ValuationSubring`)**: `henselizationField`, `henselizationSubring`,
  `exists_sepClosure_henselization_spec`, `comap_henselizationSubring`,
  `algebraMap_mem_henselizationSubring_iff`, `isLocalHom_henselizationSubring`,
  `henselianLocalRing_henselizationSubring`.
* **Immediacy & self-henselization (`ValuationSubring`)**:
  `residueField_henselizationSubring_bijective`,
  `exists_valuation_algebraMap_eq_henselizationSubring`, `henselizationField_eq_bot_iff`,
  `henselizationField_eq_bot_of_henselian`, `henselizationField_ratFiveValuationSubring_ne_bot`,
  `henselizationField_laurentSeries_rat_eq_bot`.
-/

public section

universe u

open Polynomial IsLocalRing
open scoped Pointwise IntermediateField LaurentSeries

namespace ValuationSubring

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem comap_smul_eq (V : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    (σ • V).comap (algebraMap K L) = V.comap (algebraMap K L) := by
  ext x; simp

private theorem valuation_smul_apply_lt_one_iff (V : ValuationSubring L) (σ : L ≃ₐ[K] L) {x : L} :
    V.valuation (σ x) < 1 ↔ (σ⁻¹ • V).valuation x < 1 := by
  rw [← mem_nonunits_iff, ← mem_nonunits_iff, mem_nonunits_iff_or, mem_nonunits_iff_or, map_eq_zero,
    mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def, map_inv₀]

private theorem valuation_smul_apply_eq_one_iff (V : ValuationSubring L) (σ : L ≃ₐ[K] L) {x : L} :
    V.valuation (σ x) = 1 ↔ (σ⁻¹ • V).valuation x = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_one_iff, valuation_le_one_iff,
    mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def, ← not_lt, ← not_lt,
    valuation_smul_apply_lt_one_iff]

private theorem exists_algEquiv_smul_eq [FiniteDimensional K L] [Normal K L]
    {V₁ V₂ : ValuationSubring L} (h : V₁.comap (algebraMap K L) = V₂.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, σ • V₁ = V₂ := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comap_eq h
  refine ⟨σ, ?_⟩
  ext x
  rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
  have hx := (SetLike.ext_iff.mp hσ (σ⁻¹ x)).symm
  rw [mem_comap] at hx
  simpa using hx

end

section
variable {K : Type u} [Field K]

/-- The decomposition subgroup of any `B : ValuationSubring (SeparableClosure K)` is closed in the
Krull topology on `Gal(SeparableClosure K / K)`. -/
theorem isClosed_decompositionSubgroup (B : ValuationSubring (SeparableClosure K)) :
    IsClosed (B.decompositionSubgroup K : Set (SeparableClosure K ≃ₐ[K] SeparableClosure K)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro σ hσ
  have hnot := (mem_decompositionSubgroup_iff B σ).not.mp hσ; push Not at hnot
  obtain ⟨x, hx⟩ := hnot; let L := FiniteGaloisIntermediateField.adjoin K {x}
  refine mem_nhds_iff.mpr ⟨σ • (L.toIntermediateField.fixingSubgroup :
      Set (SeparableClosure K ≃ₐ[K] SeparableClosure K)), fun _ hτ hmem ↦ ?_,
    (IntermediateField.fixingSubgroup_isOpen L.toIntermediateField).smul σ,
    ⟨1, L.toIntermediateField.fixingSubgroup.one_mem, mul_one σ⟩⟩
  rcases hτ with ⟨ρ, hρ, rfl⟩; have hτx := (mem_decompositionSubgroup_iff B (σ * ρ)).mp hmem x
  rw [AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hρ x
    (FiniteGaloisIntermediateField.subset_adjoin K {x} rfl)] at hτx
  exact hx.elim (fun ⟨h1, h2⟩ ↦ h2 (hτx.mp h1)) fun ⟨h1, h2⟩ ↦ h1 (hτx.mpr h2)

private noncomputable def sepClosureExtension (A : ValuationSubring K) :
    ValuationSubring (SeparableClosure K) :=
  (A.exists_comap_eq (algebraMap K (SeparableClosure K))).choose

private theorem comap_sepClosureExtension (A : ValuationSubring K) :
    (sepClosureExtension A).comap (algebraMap K (SeparableClosure K)) = A :=
  (A.exists_comap_eq (algebraMap K (SeparableClosure K))).choose_spec

/-- The henselization field `K^h` of `(K, A)` as the decomposition fixed field in
`SeparableClosure K`. -/
noncomputable def henselizationField (A : ValuationSubring K) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField ((sepClosureExtension A).decompositionSubgroup K)

/-- The valuation subring `A^h` of `A.henselizationField` contracted from `SeparableClosure K`. -/
noncomputable def henselizationSubring (A : ValuationSubring K) :
    ValuationSubring A.henselizationField :=
  (sepClosureExtension A).comap A.henselizationField.val.toRingHom

/-- `(A.henselizationField, A.henselizationSubring)` is realized as the decomposition fixed field
and contraction of a valuation extension of `A` to `SeparableClosure K`. -/
theorem exists_sepClosure_henselization_spec (A : ValuationSubring K) :
    ∃ B : ValuationSubring (SeparableClosure K),
      B.comap (algebraMap K (SeparableClosure K)) = A ∧
        A.henselizationField = IntermediateField.fixedField (B.decompositionSubgroup K) ∧
        A.henselizationSubring = B.comap A.henselizationField.val.toRingHom :=
  ⟨sepClosureExtension A, comap_sepClosureExtension A, rfl, rfl⟩

/-- `A.henselizationSubring` contracts along `algebraMap K A.henselizationField` to `A`. -/
@[simp, grind =]
theorem comap_henselizationSubring (A : ValuationSubring K) :
    A.henselizationSubring.comap (algebraMap K A.henselizationField) = A := by
  rw [henselizationSubring, comap_comap]; exact comap_sepClosureExtension A

/-- An element of `K` maps into `A.henselizationSubring` if and only if it lies in `A`. -/
@[simp, grind =]
theorem algebraMap_mem_henselizationSubring_iff (A : ValuationSubring K) {a : K} :
    algebraMap K A.henselizationField a ∈ A.henselizationSubring ↔ a ∈ A := by
  rw [← mem_comap, comap_henselizationSubring]

/-- The canonical homomorphism `A →+* A.henselizationSubring` is a local homomorphism. -/
instance isLocalHom_henselizationSubring (A : ValuationSubring K) :
    IsLocalHom ((algebraMap K A.henselizationField).restrict A A.henselizationSubring
      fun _ hx ↦ (A.algebraMap_mem_henselizationSubring_iff).mpr hx) :=
  isLocalHom_restrict _ _ A.comap_henselizationSubring.symm

private theorem eq_of_comap_eq_separable_henselization (A : ValuationSubring K) {E : Type u}
    [Field E] [Algebra A.henselizationField E] [FiniteDimensional A.henselizationField E]
    [Algebra.IsSeparable A.henselizationField E] {W₁ W₂ : ValuationSubring E}
    (h₁ : W₁.comap (algebraMap A.henselizationField E) = A.henselizationSubring)
    (h₂ : W₂.comap (algebraMap A.henselizationField E) = A.henselizationSubring) : W₁ = W₂ := by
  let ι : E →ₐ[A.henselizationField] SeparableClosure K := IsSepClosed.lift
  have : FiniteDimensional A.henselizationField ι.fieldRange :=
    LinearEquiv.finiteDimensional ι.equivFieldRange.toLinearEquiv
  let M := IntermediateField.normalClosure A.henselizationField ι.fieldRange (SeparableClosure K)
  have : FiniteDimensional A.henselizationField M :=
    normalClosure.is_finiteDimensional _ ι.fieldRange (SeparableClosure K)
  have : IsGalois A.henselizationField M :=
    IsGalois.normalClosure _ ι.fieldRange (SeparableClosure K)
  let f : E →ₐ[A.henselizationField] M := (IntermediateField.inclusion
    (IntermediateField.le_normalClosure ι.fieldRange)).comp ι.equivFieldRange.toAlgHom
  let _ : Algebra E M := f.toRingHom.toAlgebra
  have : IsScalarTower A.henselizationField E M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let BM : ValuationSubring M := (sepClosureExtension A).comap M.val.toRingHom
  have hfix : A.henselizationField.fixingSubgroup =
      (sepClosureExtension A).decompositionSubgroup K :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_decompositionSubgroup _⟩
  have hBM : ∀ W : ValuationSubring E,
      W.comap (algebraMap A.henselizationField E) = A.henselizationSubring →
        W = BM.comap f.toRingHom := fun W hW ↦ by
    obtain ⟨U, hU⟩ := W.exists_comap_eq (algebraMap E M)
    obtain ⟨σ₀, hσ₀⟩ := exists_algEquiv_smul_eq (V₁ := U) (V₂ := BM) <| by
      rw [show BM.comap (algebraMap A.henselizationField M) = A.henselizationSubring by
        rw [henselizationSubring, comap_comap]; rfl,
        IsScalarTower.algebraMap_eq A.henselizationField E M, ← comap_comap, hU, hW]
    let σ := σ₀.liftNormal (SeparableClosure K)
    let σK := A.henselizationField.fixingSubgroupEquiv.symm σ
    have hσ_B : ∀ z, σ z ∈ sepClosureExtension A ↔ z ∈ sepClosureExtension A := fun z ↦ by
      rw [show σ z = σK.val z by simp [σK]]
      exact (mem_decompositionSubgroup_iff _ _).mp (hfix ▸ σK.property) z
    have hσ₀_BM : σ₀ • BM = BM := by
      ext m; rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, mem_comap, mem_comap]
      have hlift : σ (algebraMap M (SeparableClosure K) (σ₀⁻¹ m)) =
          algebraMap M (SeparableClosure K) m := by
        rw [σ₀.liftNormal_commutes (SeparableClosure K) (σ₀⁻¹ m)]
        change algebraMap M _ ((σ₀ * σ₀⁻¹) m) = _; rw [mul_inv_cancel, AlgEquiv.one_apply]
      exact (hσ_B (algebraMap M (SeparableClosure K) (σ₀⁻¹ m))).symm.trans (by rw [hlift]; rfl)
    exact hU.symm.trans (congrArg (fun V : ValuationSubring M ↦ V.comap f.toRingHom)
      (by rw [← inv_smul_smul σ₀ U, hσ₀]; nth_rw 1 [← hσ₀_BM]; exact inv_smul_smul σ₀ BM))
  exact (hBM W₁ h₁).trans (hBM W₂ h₂).symm

/-- **Henselianity of the valuation henselization.** For every valuation subring `A` of a field
`K`, the henselization valuation subring `A.henselizationSubring` is a Henselian local ring. -/
instance henselianLocalRing_henselizationSubring (A : ValuationSubring K) :
    HenselianLocalRing A.henselizationSubring := by
  refine henselianLocalRing_of_forall_finite_comap_eq _ fun L _ _ _ W₁ W₂ h₁ h₂ ↦ ?_
  let E := separableClosure A.henselizationField L
  have : FiniteDimensional A.henselizationField E := FiniteDimensional.left _ E L
  have hE := eq_of_comap_eq_separable_henselization A
    (W₁ := W₁.comap (algebraMap E L)) (W₂ := W₂.comap (algebraMap E L))
    (by rw [comap_comap]; exact h₁) (by rw [comap_comap]; exact h₂)
  obtain ⟨q, _⟩ := ExpChar.exists E; ext x; obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem E q x
  have hpow : ∀ W : ValuationSubring L, x ∈ W ↔ x ^ q ^ n ∈ W := fun W ↦ by
    rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
    exact ⟨fun hx ↦ pow_le_one hx _, fun hxn ↦ not_lt.mp fun hgt ↦
      not_lt_of_ge hxn (one_lt_pow₀ hgt (pow_pos (expChar_pos E q) n).ne')⟩
  rw [hpow W₁, hpow W₂, ← hy]; exact SetLike.ext_iff.mp hE y

private theorem restrict_mem_decompositionSubgroup_mono (B : ValuationSubring (SeparableClosure K))
    {M₁ M₂ : FiniteGaloisIntermediateField K (SeparableClosure K)}
    (hle : M₁.toIntermediateField ≤ M₂.toIntermediateField)
    {τ : SeparableClosure K ≃ₐ[K] SeparableClosure K}
    (h : AlgEquiv.restrictNormalHom M₂.toIntermediateField τ ∈
      (B.comap M₂.toIntermediateField.val.toRingHom).decompositionSubgroup K) :
    AlgEquiv.restrictNormalHom M₁.toIntermediateField τ ∈
      (B.comap M₁.toIntermediateField.val.toRingHom).decompositionSubgroup K :=
  (mem_decompositionSubgroup_iff _ _).mpr fun x ↦ by
    have hmem := (mem_decompositionSubgroup_iff _ _).mp h ⟨x.val, hle x.property⟩
    rw [mem_comap, mem_comap] at hmem ⊢
    rwa [show M₁.toIntermediateField.val.toRingHom
        (AlgEquiv.restrictNormalHom M₁.toIntermediateField τ x) = τ x.val from
        AlgEquiv.restrictNormalHom_apply M₁.toIntermediateField τ x,
      ← show M₂.toIntermediateField.val.toRingHom
        (AlgEquiv.restrictNormalHom M₂.toIntermediateField τ ⟨x.val, hle x.property⟩) = τ x.val from
        AlgEquiv.restrictNormalHom_apply M₂.toIntermediateField τ ⟨x.val, hle x.property⟩]

private theorem surj_decompositionSubgroup_restrictNormal_step
    (B : ValuationSubring (SeparableClosure K))
    (N M : FiniteGaloisIntermediateField K (SeparableClosure K)) {σ₀ : N ≃ₐ[K] N}
    (hσ₀ : σ₀ ∈ (B.comap N.toIntermediateField.val.toRingHom).decompositionSubgroup K) :
    ∃ τ : SeparableClosure K ≃ₐ[K] SeparableClosure K,
      AlgEquiv.restrictNormalHom N.toIntermediateField τ = σ₀ ∧
        AlgEquiv.restrictNormalHom M.toIntermediateField τ ∈
          (B.comap M.toIntermediateField.val.toRingHom).decompositionSubgroup K := by
  let P : FiniteGaloisIntermediateField K (SeparableClosure K) := N ⊔ M
  let _ : Algebra N P := (IntermediateField.inclusion
    (le_sup_left (a := N.toIntermediateField) (b := M.toIntermediateField))).toRingHom.toAlgebra
  have : IsScalarTower K N P := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional N P := FiniteDimensional.right K N P
  have : IsGalois N P := IsGalois.tower_top_of_isGalois K N P
  let τ₁ : P ≃ₐ[K] P := σ₀.liftNormal P
  let BP : ValuationSubring P := B.comap P.toIntermediateField.val.toRingHom
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_smul_eq (K := N) (V₁ := τ₁ • BP) (V₂ := BP) <| by
    ext x; rw [mem_comap, mem_comap, mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      mem_comap, mem_comap]
    have h2 : τ₁⁻¹ (algebraMap N P x) = algebraMap N P (σ₀⁻¹ x) := τ₁.symm_apply_eq.mpr <| by
      rw [σ₀.liftNormal_commutes P (σ₀⁻¹ x)]
      change _ = algebraMap N P ((σ₀ * σ₀⁻¹) x); rw [mul_inv_cancel, AlgEquiv.one_apply]
    rw [show P.toIntermediateField.val.toRingHom (τ₁⁻¹ (algebraMap N P x)) =
      N.toIntermediateField.val.toRingHom (σ₀⁻¹ x) by rw [h2]; rfl]
    exact (mem_decompositionSubgroup_iff _ _).mp (Subgroup.inv_mem _ hσ₀) x
  let τP : P ≃ₐ[K] P := (ρ.restrictScalars K) * τ₁
  let τ := τP.liftNormal (SeparableClosure K)
  refine ⟨τ, AlgEquiv.ext fun x ↦ Subtype.val_injective <|
      (AlgEquiv.restrictNormalHom_apply N.toIntermediateField τ x).trans <|
        (τP.liftNormal_commutes (SeparableClosure K) (algebraMap N P x)).trans ?_,
    restrict_mem_decompositionSubgroup_mono B (M₂ := P)
      (le_sup_right (a := N.toIntermediateField) (b := M.toIntermediateField)) ?_⟩
  · change (ρ (τ₁ (algebraMap N P x)) : SeparableClosure K) = (σ₀ x : SeparableClosure K)
    rw [σ₀.liftNormal_commutes P x, ρ.commutes]; rfl
  · rwa [show AlgEquiv.restrictNormalHom P.toIntermediateField τ = τP from
      τP.restrict_liftNormal (SeparableClosure K), MulAction.mem_stabilizer_iff, mul_smul]

/-- **Profinite lifting of decomposition automorphisms.** For any valuation subring `B` of
`SeparableClosure K` and any finite Galois subextension `N / K`, every element of the
decomposition subgroup of `B ∩ N` over `K` lifts to an element of `B.decompositionSubgroup K`. -/
theorem exists_lift_decompositionSubgroup_of_finiteGalois
    (B : ValuationSubring (SeparableClosure K))
    (N : FiniteGaloisIntermediateField K (SeparableClosure K)) {σ₀ : N ≃ₐ[K] N}
    (hσ₀ : σ₀ ∈ (B.comap N.toIntermediateField.val.toRingHom).decompositionSubgroup K) :
    ∃ τ : SeparableClosure K ≃ₐ[K] SeparableClosure K,
      τ ∈ B.decompositionSubgroup K ∧ AlgEquiv.restrictNormalHom N.toIntermediateField τ = σ₀ := by
  let F : FiniteGaloisIntermediateField K (SeparableClosure K) →
      Set (SeparableClosure K ≃ₐ[K] SeparableClosure K) := fun M ↦
    {τ | AlgEquiv.restrictNormalHom N.toIntermediateField τ = σ₀} ∩
      (AlgEquiv.restrictNormalHom M.toIntermediateField) ⁻¹'
        ((B.comap M.toIntermediateField.val.toRingHom).decompositionSubgroup K : Set (M ≃ₐ[K] M))
  have hcl : ∀ M, IsClosed (F M) := fun M ↦
    (isClosed_singleton.preimage (InfiniteGalois.restrictNormalHom_continuous _)).inter
      (Set.toFinite _ |>.isClosed.preimage (InfiniteGalois.restrictNormalHom_continuous _))
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    (fun M₁ M₂ ↦ ⟨M₁ ⊔ M₂,
      fun _ ⟨hN, hs⟩ ↦ ⟨hN, restrict_mem_decompositionSubgroup_mono B (M₂ := M₁ ⊔ M₂)
        (le_sup_left (a := M₁.toIntermediateField) (b := M₂.toIntermediateField)) hs⟩,
      fun _ ⟨hN, hs⟩ ↦ ⟨hN, restrict_mem_decompositionSubgroup_mono B (M₂ := M₁ ⊔ M₂)
        (le_sup_right (a := M₁.toIntermediateField) (b := M₂.toIntermediateField)) hs⟩⟩)
    (fun M ↦ surj_decompositionSubgroup_restrictNormal_step B N M hσ₀)
    (fun M ↦ (hcl M).isCompact) hcl
  refine ⟨τ, (mem_decompositionSubgroup_iff _ _).mpr fun z ↦ ?_, (Set.mem_iInter.mp hτ N).1⟩
  let M := FiniteGaloisIntermediateField.adjoin K {z}
  have hzM := FiniteGaloisIntermediateField.subset_adjoin K {z} rfl
  have hM := (mem_decompositionSubgroup_iff _ _).mp (Set.mem_iInter.mp hτ M).2 ⟨z, hzM⟩
  rw [mem_comap, mem_comap] at hM
  rwa [show M.toIntermediateField.val.toRingHom
    (AlgEquiv.restrictNormalHom M.toIntermediateField τ ⟨z, hzM⟩) = τ z from
    AlgEquiv.restrictNormalHom_apply M.toIntermediateField τ ⟨z, hzM⟩] at hM

private theorem mem_fixedField_decompositionSubgroup_of_mem_henselizationField
    (A : ValuationSubring K) (N : FiniteGaloisIntermediateField K (SeparableClosure K))
    {x : N} (hx : (x : SeparableClosure K) ∈ A.henselizationField) :
    x ∈ IntermediateField.fixedField
      (((sepClosureExtension A).comap
        N.toIntermediateField.val.toRingHom).decompositionSubgroup K) :=
  (IntermediateField.mem_fixedField_iff _ _).mpr fun σ₀ hσ₀ ↦ by
    obtain ⟨τ, hτD, hτN⟩ :=
      exists_lift_decompositionSubgroup_of_finiteGalois (sepClosureExtension A) N hσ₀
    exact Subtype.ext <| (show (σ₀ x : SeparableClosure K) = τ x.val by
      rw [← hτN, AlgEquiv.restrictNormalHom_apply]).trans
      ((IntermediateField.mem_fixedField_iff _ _).mp hx τ hτD)

private theorem exists_kd_separator {F N : Type*} [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (A : ValuationSubring F) (BN : ValuationSubring N)
    (hBN : BN.comap (algebraMap F N) = A) :
    ∃ u t : IntermediateField.fixedField (BN.decompositionSubgroup F),
      BN.valuation (u : N) = 1 ∧ BN.valuation (t : N) < 1 ∧
      ∀ emb : IntermediateField.fixedField (BN.decompositionSubgroup F) →ₐ[F] N,
        emb ≠ (IntermediateField.fixedField (BN.decompositionSubgroup F)).val →
          BN.valuation (emb u) < 1 ∧ 1 < BN.valuation (emb t) := by
  classical
  let S : Finset (ValuationSubring N) := Finset.univ.image (· • BN : (N ≃ₐ[F] N) → _)
  obtain ⟨e, he⟩ := exists_valuation_eq_one_and_lt_one A S fun W hW ↦ by
    rcases Finset.mem_image.mp hW with ⟨σ, -, rfl⟩; exact (comap_smul_eq BN σ).trans hBN
  have hBN_S : BN ∈ S := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
  let DN := BN.decompositionSubgroup F; let Kd := IntermediateField.fixedField DN
  let Dfin : Finset (N ≃ₐ[F] N) := Finset.univ.filter (· ∈ DN)
  have h1_Dfin : (1 : N ≃ₐ[F] N) ∈ Dfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, DN.one_mem⟩
  let u : N := ∏ δ ∈ Dfin, δ (e BN)
  let w : N := ∑ W ∈ S.erase BN, e W; let d : N := ∏ δ ∈ Dfin, δ w
  have hw_BN : BN.valuation w < 1 := Valuation.map_sum_lt _ one_ne_zero fun U hU ↦
    (he U (Finset.mem_of_mem_erase hU)).2 BN hBN_S (Finset.ne_of_mem_erase hU).symm
  have hw_other : ∀ W ∈ S, W ≠ BN → W.valuation w = 1 := fun W hW hWne ↦ by
    rw [show w = e W + ∑ U ∈ (S.erase BN).erase W, e U from
      (Finset.add_sum_erase (S.erase BN) e (Finset.mem_erase.mpr ⟨hWne, hW⟩)).symm]
    refine (W.valuation.map_add_eq_of_lt_left ?_).trans (he W hW).1; rw [(he W hW).1]
    exact Valuation.map_sum_lt _ one_ne_zero fun U hU ↦
      (he U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU))).2 W hW
        (Finset.ne_of_mem_erase hU).symm
  have hfix : ∀ z : N, (∏ δ ∈ Dfin, δ z) ∈ Kd := fun z ↦
    (IntermediateField.mem_fixedField_iff _ _).mpr fun γ hγ ↦ (map_prod γ _ _).trans <|
      Finset.prod_equiv (Equiv.mulLeft γ) (fun δ ↦ by simp [Dfin, DN.mul_mem_cancel_left hγ])
        fun _ _ ↦ rfl
  have hu_BN : BN.valuation u = 1 := (map_prod BN.valuation _ _).trans <|
    Finset.prod_eq_one fun δ hδ ↦ (valuation_smul_apply_eq_one_iff BN δ).mpr <|
      (MulAction.mem_stabilizer_iff.mp (DN.inv_mem (Finset.mem_filter.mp hδ).2)).symm ▸
        (he BN hBN_S).1
  have hd_BN : BN.valuation d < 1 := by
    rw [map_prod, ← Finset.mul_prod_erase Dfin _ h1_Dfin]
    exact mul_lt_one_of_lt_of_le (by simpa using hw_BN) (Finset.prod_le_one fun δ hδ ↦
      ((valuation_smul_apply_lt_one_iff BN δ).mpr <| (MulAction.mem_stabilizer_iff.mp
        (DN.inv_mem (Finset.mem_filter.mp (Finset.mem_of_mem_erase hδ)).2)).symm ▸ hw_BN).le)
  let uKd : Kd := ⟨u, hfix (e BN)⟩
  let tKd : Kd := ⟨d * u⁻¹, Kd.mul_mem (hfix w) (Kd.inv_mem (hfix (e BN)))⟩
  refine ⟨uKd, tKd, hu_BN, (by
    change BN.valuation (d * u⁻¹) < 1; rwa [map_mul, map_inv₀, hu_BN, inv_one, mul_one]),
    fun emb hemb ↦ ?_⟩
  let σ : N ≃ₐ[F] N := AlgEquiv.ofBijective (emb.liftNormal N) (AlgHom.normal_bijective F N N _)
  have hσ_eq : ∀ z : Kd, σ z.val = emb z := fun z ↦ emb.liftNormal_commutes N z
  have hσ : σ ∉ DN := fun h ↦ hemb <| AlgHom.ext fun z ↦ (hσ_eq z).symm.trans
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp
      ((IntermediateField.fixingSubgroup_fixedField DN).symm ▸ h) z.val z.property)
  have hW_ne : σ⁻¹ • BN ≠ BN := fun hEq ↦ hσ (by rwa [← inv_mem_iff, MulAction.mem_stabilizer_iff])
  have hne : ∀ δ ∈ DN, δ⁻¹ • (σ⁻¹ • BN) ≠ BN := fun δ hδ hEq ↦ hW_ne <| by
    rw [← smul_inv_smul δ (σ⁻¹ • BN), hEq, MulAction.mem_stabilizer_iff.mp hδ]
  have hu_lt : BN.valuation (emb uKd) < 1 := by
    rw [← hσ_eq uKd, valuation_smul_apply_lt_one_iff, map_prod,
      ← Finset.mul_prod_erase Dfin _ h1_Dfin]
    exact mul_lt_one_of_lt_of_le
      (by simpa using (he BN hBN_S).2 _ (Finset.mem_image.mpr ⟨σ⁻¹, Finset.mem_univ _, rfl⟩) hW_ne)
      (Finset.prod_le_one fun δ hδ ↦ ((valuation_smul_apply_lt_one_iff (σ⁻¹ • BN) δ).mpr
        ((he BN hBN_S).2 _ (Finset.mem_image.mpr ⟨δ⁻¹ * σ⁻¹, Finset.mem_univ _, mul_smul _ _ _⟩)
          (hne δ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hδ)).2))).le)
  have hd_one : BN.valuation (σ d) = 1 := by
    rw [valuation_smul_apply_eq_one_iff, map_prod]
    exact Finset.prod_eq_one fun δ hδ ↦ (valuation_smul_apply_eq_one_iff (σ⁻¹ • BN) δ).mpr
      (hw_other _ (Finset.mem_image.mpr ⟨δ⁻¹ * σ⁻¹, Finset.mem_univ _, mul_smul _ _ _⟩)
        (hne δ (Finset.mem_filter.mp hδ).2))
  have hu_pos : 0 < BN.valuation (emb uKd) := pos_iff_ne_zero.mpr <| BN.valuation.ne_zero_iff.mpr <|
    (map_ne_zero emb).mpr fun h0 ↦ by
      have := congrArg Subtype.val h0; simp [uKd] at this; simp [this] at hu_BN
  refine ⟨hu_lt, ?_⟩; rw [← hσ_eq tKd]; change 1 < BN.valuation (σ (d * u⁻¹))
  rw [map_mul, map_inv₀, map_mul, hd_one, one_mul, map_inv₀, hσ_eq uKd]
  exact (one_lt_inv₀ hu_pos).mpr hu_lt

private theorem exists_pow_pred_of_finite {α : Type*} [Finite α] {P : ℕ → α → Prop}
    (hstep : ∀ {m₁ m₂ : ℕ} {a : α}, 1 ≤ m₁ → m₁ < m₂ → P m₁ a → P m₂ a → False) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a : α, ¬ P m a := by
  classical
  cases nonempty_fintype α; by_contra hall; push Not at hall
  choose af haf using fun m : Fin (Fintype.card α + 1) ↦
    hall (m.val + 1) (Nat.succ_le_succ (Nat.zero_le m.val))
  obtain ⟨m₁, m₂, hm_ne, ha_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt af
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hm_ne)).elim
    (fun hlt ↦ hstep (Nat.succ_le_succ (Nat.zero_le _)) (Nat.add_lt_add_right hlt 1) (haf m₁)
      (ha_eq ▸ haf m₂))
    fun hgt ↦ hstep (Nat.succ_le_succ (Nat.zero_le _)) (Nat.add_lt_add_right hgt 1) (haf m₂)
      (ha_eq.symm ▸ haf m₁)

private theorem exists_polynomial_over_base_of_intermediateField {F N : Type*}
    [Field F] [Field N] [Algebra F N] [FiniteDimensional F N] [IsGalois F N]
    (Kd : IntermediateField F N) (y : Kd) :
    ∃ p : F[X], p.map (algebraMap F N) = ∏ emb : Kd →ₐ[F] N, (X - C (emb y)) := by
  classical
  let P : N[X] := ∏ emb : Kd →ₐ[F] N, (X - C (emb y))
  refine (Polynomial.mem_lifts P).mp ((Polynomial.lifts_iff_coeff_lifts P).mpr fun k ↦ ?_)
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  refine fun σ ↦ (AddMonoidAlgebra.coeff_smul_apply σ P k).symm.trans <|
    congrArg (fun q : N[X] ↦ q.coeff k) ?_
  change σ • (∏ emb : Kd →ₐ[F] N, (X - C (emb y))) = _; rw [Finset.smul_prod']
  exact Finset.prod_equiv (Equiv.ofBijective (fun emb : Kd →ₐ[F] N ↦ σ.toAlgHom.comp emb)
    ⟨fun _ _ h ↦ AlgHom.ext fun z ↦ σ.injective (AlgHom.congr_fun h z),
     fun emb ↦ ⟨σ.symm.toAlgHom.comp emb, AlgHom.ext fun z ↦ σ.apply_symm_apply (emb z)⟩⟩)
    (by simp) fun _ _ ↦ by rw [smul_sub, Polynomial.smul_X, Polynomial.smul_C]; rfl

private theorem valuation_coeff_eq_prod_of_unique_max {F N : Type*}
    [Field F] [Field N] [Algebra F N] [FiniteDimensional F N]
    {Kd : IntermediateField F N} {p : F[X]} {yKd : Kd}
    (hp : p.map (algebraMap F N) = ∏ emb : Kd →ₐ[F] N, (X - C (emb yKd)))
    (BN : ValuationSubring N) {c : BN.ValueGroup} (hc : 0 < c) {M : Finset (Kd →ₐ[F] N)}
    (hM_ge : ∀ emb ∈ M, c ≤ BN.valuation (emb yKd))
    (hnotM_lt : ∀ emb : Kd →ₐ[F] N, emb ∉ M → BN.valuation (emb yKd) < c) :
    BN.valuation (algebraMap F N (p.coeff (Fintype.card (Kd →ₐ[F] N) - M.card))) =
      ∏ emb ∈ M, BN.valuation (emb yKd) := by
  classical
  let r := Fintype.card (Kd →ₐ[F] N); have hM_le : M.card ≤ r := Finset.card_le_univ M
  have hval_prod : ∀ T : Finset (Kd →ₐ[F] N),
      BN.valuation (∏ emb ∈ T, (-emb yKd)) = ∏ emb ∈ T, BN.valuation (emb yKd) := fun T ↦ by
    rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ Valuation.map_neg _ _
  rw [← coeff_map (algebraMap F N), hp, show (∏ emb : Kd →ₐ[F] N, (X - C (emb yKd))) =
      ∏ emb ∈ (Finset.univ : Finset (Kd →ₐ[F] N)), (X + C (-emb yKd)) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [sub_eq_add_neg, map_neg],
    Finset.prod_X_add_C_coeff _ _ (by rw [Finset.card_univ]; omega), Finset.card_univ,
    show r - (r - M.card) = M.card by omega,
    ← Finset.add_sum_erase _ _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩),
    BN.valuation.map_add_eq_of_lt_left, hval_prod]
  refine Valuation.map_sum_lt _ (hval_prod M ▸ Finset.prod_ne_zero_iff.mpr fun emb hemb ↦
    (hc.trans_le (hM_ge emb hemb)).ne') fun T hT ↦ ?_
  rw [hval_prod, hval_prod]
  obtain ⟨_, hT_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase hT)
  have hne : (T \ M).attach.Nonempty := Finset.attach_nonempty_iff.mpr <| Finset.sdiff_nonempty.mpr
    fun hsub ↦ Finset.ne_of_mem_erase hT (Finset.eq_of_subset_of_card_le hsub hT_card.ge)
  let e : ↥(T \ M) ≃ ↥(M \ T) := Finset.equivOfCardEq (Finset.card_sdiff_comm hT_card)
  let v := fun emb : Kd →ₐ[F] N ↦ BN.valuation (emb yKd)
  have hsplit : ∀ A B : Finset (Kd →ₐ[F] N),
      ∏ x ∈ A, v x = (∏ x ∈ A \ B, v x) * ∏ x ∈ A ∩ B, v x := fun A B ↦ by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  rw [hsplit T M, hsplit M T, Finset.inter_comm M T, ← Finset.prod_attach (T \ M),
    ← Finset.prod_attach (M \ T), show (∏ y ∈ (M \ T).attach, v y.val) = ∏ x ∈ (T \ M).attach,
      v (e x).val from (Fintype.prod_equiv e (fun x ↦ v (e x).val)
          (fun y ↦ v y.val) fun _ ↦ rfl).symm]
  refine mul_lt_mul_of_pos_right ?_ (Finset.prod_pos fun x hx ↦
    hc.trans_le (hM_ge x (Finset.mem_inter.mp hx).2))
  rcases eq_or_ne (∏ x ∈ (T \ M).attach, v x.val) 0 with h0 | hpos
  · rw [h0]; exact Finset.prod_pos fun x _ ↦
      hc.trans_le (hM_ge (e x).val (Finset.mem_sdiff.mp (e x).property).1)
  · exact Finset.prod_lt_prod_of_nonempty₀
      (fun x hx ↦ pos_iff_ne_zero.mpr ((Finset.prod_ne_zero_iff.mp hpos) x hx))
      (fun x _ ↦ (hnotM_lt x.val (Finset.mem_sdiff.mp x.property).2).trans_le
        (hM_ge (e x).val (Finset.mem_sdiff.mp (e x).property).1)) hne

/-- Every unit-valuation element of the decomposition fixed field in a finite Galois extension
`N / F` is approximated in residue by an element of `F`. -/
theorem exists_valuation_sub_lt_one_of_mem_fixedField_decompositionSubgroup {F N : Type*}
    [Field F] [Field N] [Algebra F N] [FiniteDimensional F N] [IsGalois F N]
    (A : ValuationSubring F) (BN : ValuationSubring N) (hBN : BN.comap (algebraMap F N) = A)
    {xKd : IntermediateField.fixedField (BN.decompositionSubgroup F)}
    (hxBN_val : BN.valuation (xKd : N) = 1) :
    ∃ a : F, BN.valuation (algebraMap F N a - xKd) < 1 := by
  classical
  let Kd := IntermediateField.fixedField (BN.decompositionSubgroup F)
  obtain ⟨_, tKd, -, ht_BN, ht_other⟩ := exists_kd_separator A BN hBN
  obtain ⟨m, hm_pos, hm_ne_one⟩ := exists_pow_pred_of_finite
    (P := fun m (emb : Kd →ₐ[F] N) ↦ emb ≠ Kd.val ∧ BN.valuation (emb (tKd ^ m * xKd)) = 1)
    fun {m₁ m₂ emb} _ hlt ⟨hemb, h₁⟩ ⟨_, h₂⟩ ↦
      (show 1 < BN.valuation (emb (tKd ^ m₂ * xKd)) by
        rw [show emb (tKd ^ m₂ * xKd) = (emb tKd) ^ (m₂ - m₁) * emb (tKd ^ m₁ * xKd) by
          simp only [map_mul, map_pow]; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le],
          map_mul, h₁, mul_one, map_pow]
        exact one_lt_pow₀ (ht_other emb hemb).2 (Nat.sub_pos_of_lt hlt).ne').ne' h₂
  let yKd : Kd := xKd / (1 + tKd ^ m * xKd)
  have hden_BN : BN.valuation (1 + (tKd : N) ^ m * xKd) = 1 := BN.valuation.map_one_add_of_lt <| by
    rw [map_mul, hxBN_val, mul_one, map_pow]; exact pow_lt_one₀ zero_le ht_BN (by omega)
  have hden_ne : 1 + (tKd : N) ^ m * xKd ≠ 0 := fun h0 ↦ by simp [h0] at hden_BN
  have hy_diff_BN : BN.valuation ((yKd : N) - xKd) < 1 := by
    have hsub : (xKd : N) / (1 + (tKd : N) ^ m * xKd) - xKd =
        -((tKd : N) ^ m * (xKd : N) ^ 2) / (1 + (tKd : N) ^ m * xKd) :=
      mul_right_cancel₀ hden_ne <| by
        rw [sub_mul, div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne]; ring
    change BN.valuation ((xKd : N) / (1 + (tKd : N) ^ m * xKd) - xKd) < 1
    rw [hsub, map_div₀, hden_BN, div_one, Valuation.map_neg, map_mul, sq, map_mul, hxBN_val,
      mul_one, mul_one, map_pow]; exact pow_lt_one₀ zero_le ht_BN (by omega)
  have hy_other : ∀ emb : Kd →ₐ[F] N, emb ≠ Kd.val → BN.valuation (emb yKd) < 1 := fun emb hemb ↦ by
    have htm_gt : 1 < BN.valuation (emb (tKd ^ m)) := by
      rw [map_pow, map_pow]; exact one_lt_pow₀ (ht_other emb hemb).2 (by omega)
    rw [show emb yKd = emb xKd / (1 + emb (tKd ^ m * xKd)) by simp [yKd], map_div₀]
    rcases lt_or_gt_of_ne (not_and.mp (hm_ne_one emb) hemb) with hlt1 | hgt1
    · rw [BN.valuation.map_one_add_of_lt hlt1, div_one]
      exact not_le.mp fun hxge ↦ (hlt1.trans (by
        rw [map_mul emb, Valuation.map_mul]; exact one_lt_mul_of_lt_of_le htm_gt hxge)).ne rfl
    · have hx_ne : BN.valuation (emb xKd) ≠ 0 := BN.valuation.ne_zero_iff.mpr <|
        (map_ne_zero emb).mpr fun h0 ↦ by simp [h0] at hxBN_val
      rw [BN.valuation.map_add_eq_of_lt_right (by rwa [map_one]), map_mul emb, Valuation.map_mul,
        mul_comm (BN.valuation (emb (tKd ^ m))), div_mul_eq_div_div, div_self hx_ne, one_div]
      exact inv_lt_one_of_one_lt₀ htm_gt
  obtain ⟨p, hp⟩ := exists_polynomial_over_base_of_intermediateField Kd yKd
  refine ⟨-p.coeff ((Finset.univ : Finset (Kd →ₐ[F] N)).card - 1), ?_⟩
  rw [map_neg, ← coeff_map, hp, Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ
      (fun emb : Kd →ₐ[F] N ↦ emb yKd) (Finset.univ_nonempty_iff.mpr ⟨Kd.val⟩).card_pos, neg_neg,
    ← Finset.add_sum_erase Finset.univ (fun emb : Kd →ₐ[F] N ↦ emb yKd) (Finset.mem_univ Kd.val)]
  change BN.valuation (((yKd : N) + ∑ emb ∈ Finset.univ.erase Kd.val, emb yKd) - xKd) < 1
  rw [show (yKd : N) + (∑ emb ∈ Finset.univ.erase Kd.val, emb yKd) - xKd =
    ((yKd : N) - xKd) + ∑ emb ∈ Finset.univ.erase Kd.val, emb yKd by ring]
  exact (BN.valuation.map_add _ _).trans_lt <| max_lt hy_diff_BN <|
    Valuation.map_sum_lt _ one_ne_zero fun emb hemb ↦ hy_other emb (Finset.ne_of_mem_erase hemb)

/-- **Residue field surjectivity / bijectivity for the valued field henselization.** The canonical
residue-field homomorphism from `A` to `A.henselizationSubring` is bijective. -/
theorem residueField_henselizationSubring_bijective (A : ValuationSubring K) :
    Function.Bijective (IsLocalRing.ResidueField.map
      ((algebraMap K A.henselizationField).restrict A A.henselizationSubring
        fun _ hx ↦ (A.algebraMap_mem_henselizationSubring_iff).mpr hx)) := by
  refine ⟨RingHom.injective _, fun r ↦ ?_⟩; obtain ⟨⟨x, hxA⟩, rfl⟩ := residue_surjective r
  by_cases hx_max : (⟨x, hxA⟩ : A.henselizationSubring) ∈ maximalIdeal A.henselizationSubring
  · exact ⟨0, by rw [map_zero, (residue_eq_zero_iff _).mpr hx_max]⟩
  let N := FiniteGaloisIntermediateField.adjoin K {(x : SeparableClosure K)}
  let xN : N := ⟨x.val, FiniteGaloisIntermediateField.subset_adjoin K _ rfl⟩
  let BN : ValuationSubring N := (sepClosureExtension A).comap N.toIntermediateField.val.toRingHom
  have hBN : BN.comap (algebraMap K N) = A := by rw [comap_comap]; exact comap_sepClosureExtension A
  obtain ⟨a, ha_lt⟩ := exists_valuation_sub_lt_one_of_mem_fixedField_decompositionSubgroup A BN hBN
    (xKd := ⟨xN, mem_fixedField_decompositionSubgroup_of_mem_henselizationField A N x.property⟩)
    (le_antisymm ((BN.valuation_le_one_iff xN).mpr hxA) (not_lt.mp fun hlt ↦ hx_max <|
      coe_mem_nonunits_iff.mp <| by
        change x ∈ A.henselizationSubring.nonunits; rw [henselizationSubring, mem_nonunits_comap]
        exact (mem_nonunits_comap (f := N.toIntermediateField.val.toRingHom) (x := xN)).mp
          ((BN.mem_nonunits_iff).mpr hlt)))
  have ha_BN : algebraMap K N a ∈ BN := by
    rw [show algebraMap K N a = (algebraMap K N a - xN) + xN by ring]
    exact BN.add_mem _ _ (BN.nonunits_subset ((BN.mem_nonunits_iff).mpr ha_lt)) hxA
  refine ⟨residue A ⟨a, hBN ▸ ha_BN⟩, ?_⟩
  rw [ResidueField.map_residue, ← sub_eq_zero, ← RingHom.map_sub, residue_eq_zero_iff,
    ← coe_mem_nonunits_iff]
  change (algebraMap K A.henselizationField a - x : _) ∈ A.henselizationSubring.nonunits
  rw [henselizationSubring, mem_nonunits_comap]
  have h1 : N.toIntermediateField.val.toRingHom (algebraMap K N a - xN) =
      algebraMap K (SeparableClosure K) a - (x : SeparableClosure K) := by rw [map_sub]; rfl
  simpa using h1 ▸ (mem_nonunits_comap (f := N.toIntermediateField.val.toRingHom)
    (x := algebraMap K N a - xN)).mp ((BN.mem_nonunits_iff).mpr ha_lt)

/-- Every element of the decomposition fixed field in a finite Galois extension `N / F` has the
same valuation as an element of `F`. -/
theorem exists_valuation_eq_of_mem_fixedField_decompositionSubgroup {F N : Type*}
    [Field F] [Field N] [Algebra F N] [FiniteDimensional F N] [IsGalois F N]
    (A : ValuationSubring F) (BN : ValuationSubring N) (hBN : BN.comap (algebraMap F N) = A)
    (xKd : IntermediateField.fixedField (BN.decompositionSubgroup F)) :
    ∃ a : F, BN.valuation (algebraMap F N a) = BN.valuation (xKd : N) := by
  classical
  by_cases hx0 : xKd = 0; · exact ⟨0, by simp [hx0]⟩
  let Kd := IntermediateField.fixedField (BN.decompositionSubgroup F)
  obtain ⟨uKd, _, hu_BN, -, hu_other⟩ := exists_kd_separator A BN hBN
  have hxN_pos : 0 < BN.valuation (xKd : N) :=
    pos_iff_ne_zero.mpr (BN.valuation.ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hx0))
  obtain ⟨m, -, hm_ne⟩ := exists_pow_pred_of_finite
    (P := fun m (emb : Kd →ₐ[F] N) ↦
      emb ≠ Kd.val ∧ BN.valuation (emb (xKd * uKd ^ m)) = BN.valuation (xKd : N))
    fun {m₁ m₂ emb} _ hlt ⟨hemb, h₁⟩ ⟨_, h₂⟩ ↦
      (show BN.valuation (emb (xKd * uKd ^ m₂)) < BN.valuation (xKd : N) by
        rw [show emb (xKd * uKd ^ m₂) = emb (xKd * uKd ^ m₁) * (emb uKd) ^ (m₂ - m₁) by
          simp only [map_mul, map_pow]; rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le],
          map_mul, h₁, map_pow]
        exact mul_lt_of_lt_one_right hxN_pos
          (pow_lt_one₀ zero_le (hu_other emb hemb).1 (Nat.sub_pos_of_lt hlt).ne')).ne h₂
  let yKd : Kd := xKd * uKd ^ m
  have hy_BN : BN.valuation (Kd.val yKd) = BN.valuation (xKd : N) := by
    change BN.valuation ((xKd : N) * (uKd : N) ^ m) = _
    rw [map_mul, map_pow, hu_BN, one_pow, mul_one]
  let Big := Finset.univ.filter
    (fun emb : Kd →ₐ[F] N ↦ BN.valuation (xKd : N) < BN.valuation (emb yKd))
  have hKd_not_Big : Kd.val ∉ Big := by rw [Finset.mem_filter, hy_BN]; exact fun h ↦ lt_irrefl _ h.2
  obtain ⟨p, hp⟩ := exists_polynomial_over_base_of_intermediateField Kd yKd
  let r := Fintype.card (Kd →ₐ[F] N); let c₁ : F := p.coeff (r - (insert Kd.val Big).card)
  have hc₁_val : BN.valuation (algebraMap F N c₁) =
      ∏ emb ∈ insert Kd.val Big, BN.valuation (emb yKd) :=
    valuation_coeff_eq_prod_of_unique_max hp BN hxN_pos
      (fun emb hemb ↦ (Finset.mem_insert.mp hemb).elim (fun h ↦ h ▸ hy_BN.symm.le)
        fun h ↦ (Finset.mem_filter.mp h).2.le)
      fun emb hemb ↦ lt_of_le_of_ne
        (not_lt.mp fun hgt ↦ hemb (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)))
        (not_and.mp (hm_ne emb) fun hEq ↦ hemb (hEq ▸ Finset.mem_insert_self _ _))
  by_cases hBig_empty : Big = ∅
  · exact ⟨c₁, by rw [hc₁_val, Finset.prod_insert hKd_not_Big, hBig_empty, Finset.prod_empty,
      mul_one, hy_BN]⟩
  · obtain ⟨emb_min, hemb_min_mem, hemb_min_le⟩ := Big.exists_min_image
      (fun emb ↦ BN.valuation (emb yKd)) (Finset.ne_empty_iff_nonempty.mp hBig_empty)
    have hc'_gt := (Finset.mem_filter.mp hemb_min_mem).2; let c₀ : F := p.coeff (r - Big.card)
    have hc₀_val : BN.valuation (algebraMap F N c₀) = ∏ emb ∈ Big, BN.valuation (emb yKd) :=
      valuation_coeff_eq_prod_of_unique_max hp BN (hxN_pos.trans hc'_gt) hemb_min_le fun emb hemb ↦
        (not_lt.mp fun hgt ↦ hemb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).trans_lt hc'_gt
    have hc₀_ne : BN.valuation (algebraMap F N c₀) ≠ 0 := hc₀_val ▸ Finset.prod_ne_zero_iff.mpr
      fun emb hemb ↦ (hxN_pos.trans (Finset.mem_filter.mp hemb).2).ne'
    exact ⟨c₁ / c₀, by rw [map_div₀, map_div₀, hc₁_val, Finset.prod_insert hKd_not_Big, hy_BN,
      ← hc₀_val, mul_div_cancel_right₀ _ hc₀_ne]⟩

/-- **Value group surjectivity for the valued field henselization.** Every element of
`A.henselizationField` has the same valuation as an element of `K`. -/
theorem exists_valuation_algebraMap_eq_henselizationSubring (A : ValuationSubring K)
    (x : A.henselizationField) :
    ∃ a : K, A.henselizationSubring.valuation (algebraMap K A.henselizationField a) =
      A.henselizationSubring.valuation x := by
  let N := FiniteGaloisIntermediateField.adjoin K {(x : SeparableClosure K)}
  let xN : N := ⟨x.val, FiniteGaloisIntermediateField.subset_adjoin K _ rfl⟩
  let B := sepClosureExtension A; let BN : ValuationSubring N := B.comap N.toIntermediateField.val
  obtain ⟨a, ha_eq⟩ := exists_valuation_eq_of_mem_fixedField_decompositionSubgroup A BN
    (by rw [comap_comap]; exact comap_sepClosureExtension A)
    ⟨xN, mem_fixedField_decompositionSubgroup_of_mem_henselizationField A N x.property⟩
  have hle : ∀ {F : Type u} [Field F] (f : F →+* SeparableClosure K) {y z : F},
      (B.comap f).valuation y ≤ (B.comap f).valuation z ↔
        B.valuation (f y) ≤ B.valuation (f z) := fun {F _} f {y z} ↦ by
    by_cases hz : z = 0; · simp [hz]
    rw [← div_le_one₀ (pos_iff_ne_zero.mpr ((B.comap f).valuation.ne_zero_iff.mpr hz)),
      ← div_le_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr ((map_ne_zero f).mpr hz))),
      ← map_div₀, ← map_div₀, valuation_le_one_iff, valuation_le_one_iff, mem_comap, map_div₀]
  refine ⟨a, ?_⟩; rw [henselizationSubring, le_antisymm_iff, hle, hle]
  let fN := N.toIntermediateField.val.toRingHom
  change B.valuation (fN (algebraMap K N a)) ≤ B.valuation (fN xN) ∧
    B.valuation (fN xN) ≤ B.valuation (fN (algebraMap K N a))
  rwa [← hle, ← hle, ← le_antisymm_iff]

private noncomputable def ringEquivHenselizationSubringOfEqBot {A : ValuationSubring K}
    (hbot : A.henselizationField = ⊥) : A ≃+* A.henselizationSubring :=
  let e : K ≃+* A.henselizationField :=
    (IntermediateField.botEquiv K (SeparableClosure K)).symm.toRingEquiv.trans
      (IntermediateField.equivOfEq hbot.symm).toRingEquiv
  have he : ∀ a : K, e a = algebraMap K A.henselizationField a := fun _ ↦ rfl
  RingEquiv.ofBijective ((algebraMap K A.henselizationField).restrict A A.henselizationSubring
    fun _ hx ↦ (A.algebraMap_mem_henselizationSubring_iff).mpr hx)
    ⟨fun _ _ hab ↦ Subtype.ext ((algebraMap K A.henselizationField).injective
        (congrArg Subtype.val hab)),
     fun y ↦ ⟨⟨e.symm y, (A.algebraMap_mem_henselizationSubring_iff).mp <|
        ((he (e.symm y)).trans (e.apply_symm_apply y.val)).symm ▸ y.property⟩,
      Subtype.ext ((he (e.symm y)).trans (e.apply_symm_apply y.val))⟩⟩

/-- If `A` is already a Henselian valuation subring of `K`, then its henselization field coincides
with `K` (`⊥`). -/
theorem henselizationField_eq_bot_of_henselian (A : ValuationSubring K) [HenselianLocalRing A] :
    A.henselizationField = ⊥ := by
  rw [henselizationField, show (sepClosureExtension A).decompositionSubgroup K = ⊤ by
    ext σ; simp only [Subgroup.mem_top, iff_true, MulAction.mem_stabilizer_iff]
    exact eq_of_comap_eq A ((comap_smul_eq _ σ).trans (comap_sepClosureExtension A))
      (comap_sepClosureExtension A)]
  exact InfiniteGalois.fixedField_bot

/-- **Self-henselization characterization.** For a valuation subring `A` of `K`, its henselization
field `A.henselizationField` equals `⊥` if and only if `A` is already Henselian. -/
theorem henselizationField_eq_bot_iff (A : ValuationSubring K) :
    A.henselizationField = ⊥ ↔ HenselianLocalRing A :=
  ⟨fun hbot ↦
    let e := (ringEquivHenselizationSubringOfEqBot hbot).symm
    e.toRingHom.henselianLocalRing_of_surjective e.surjective,
   fun _ ↦ A.henselizationField_eq_bot_of_henselian⟩

end

/-- The `5`-adic valuation subring `ℤ_{(5)}` of `ℚ` has a strictly larger henselization field
inside `SeparableClosure ℚ`. -/
theorem henselizationField_ratFiveValuationSubring_ne_bot :
    ratFiveValuationSubring.henselizationField ≠ ⊥ := fun hbot ↦
  not_henselianLocalRing_ratFiveValuationSubring
    ((ratFiveValuationSubring.henselizationField_eq_bot_iff).mp hbot)

/-- The `X`-adic valuation subring of `ℚ⸨X⸩` is already Henselian, so its henselization field
coincides with `⊥`. -/
theorem henselizationField_laurentSeries_rat_eq_bot :
    (Valued.v (R := ℚ⸨X⸩)).valuationSubring.henselizationField = ⊥ :=
  henselizationField_eq_bot_of_henselian _

end ValuationSubring
