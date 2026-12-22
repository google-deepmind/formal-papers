module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Composite
public import Mathlib.RingTheory.Valuation.Extension

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Fundamental Inequality for Arbitrary-Rank Valuations

Extension theory of arbitrary-rank (Krull) valuation subrings along field extensions `L / K`:
extensions fiber `A.extensions L`, induced local algebra structure, value-group embeddings,
ramification index `e` and residue degree `f` (with additive subgroup index bridges), the
single-extension bound `e * f ≤ [L : K]`, finiteness of extensions, arbitrary-rank independence
and coarsening multiplicativity yielding `∑ e_i * f_i ≤ [L : K]`, and concrete witnesses over `ℚ`.

## Main declarations

* `ValuationSubring.extensions`, `ValuationSubring.extensionCount`,
  `ValuationSubring.hasExtension_valuation_iff`, `ValuationSubring.instAlgebraOfHasExtension`,
  `ValuationSubring.instIsLocalHomOfHasExtension`: extensions fiber and induced local algebra.
* `ValuationSubring.valueGroupSubgroup`, `ValuationSubring.ValueGroup.map`,
  `ValuationSubring.ValueGroup.unitMap`, `ValuationSubring.ramificationIndexOver`,
  `ValuationSubring.residueDegreeOver`, `ValuationSubring.ramificationIndex`,
  `ValuationSubring.residueDegree`, `ValuationSubring.IsImmediateExtension`: `e`, `f`, and
  immediate extensions.
* `ValuationSubring.linearIndependent_mul_of_residue_and_coset`,
  `ValuationSubring.ramificationIndex_mul_residueDegree_le_finrank`,
  `ValuationSubring.finite_extensions`, `ValuationSubring.extensionCount_le_finrank`:
  single-extension bound `e * f ≤ [L : K]` and finiteness of extensions.
* `ValuationSubring.exists_valuation_lt_and_lt_valuation_of_sup_eq_top`,
  `ValuationSubring.exists_valuation_lt_and_forall_lt_of_sup_eq_top`,
  `ValuationSubring.exists_valuation_sub_one_lt_and_forall_lt_of_sup_eq_top`,
  `ValuationSubring.coarsenOver`, `ValuationSubring.residueDegreeOver_mapResidue_eq`,
  `ValuationSubring.ramificationIndexOver_eq_mul_mapResidue`: independence and coarsening.
* `ValuationSubring.sum_ramificationIndexOver_mul_residueDegreeOver_le_finrank`,
  `ValuationSubring.sum_ramificationIndex_mul_residueDegree_le_finrank`,
  `ValuationSubring.fintype_sum_ramificationIndex_mul_residueDegree_le_finrank`,
  `ValuationSubring.toFinset_sum_ramificationIndex_mul_residueDegree_le_finrank`:
  arbitrary-rank fundamental inequality `∑ e_i * f_i ≤ [L : K]`.
* `ValuationSubring.isImmediateExtension_top_rat`,
  `ValuationSubring.not_isImmediateExtension_top_rat_adjoinRoot`,
  `ValuationSubring.extensionCount_ratFiveValuationSubring_eq_two`: witnesses over `ℚ`.
-/

public section
universe u v
open IsLocalRing Polynomial
open Finset (mem_filter mem_image mem_erase mem_univ mem_insert mem_singleton mem_sdiff
  mem_insert_self mem_insert_of_mem mem_of_mem_erase ne_of_mem_erase sum_congr card_image_of_injOn)

namespace ValuationSubring

/-! ### 1. Extensions Fiber and Induced Local Algebra Structure -/

section ExtensionsExplicit
variable {K : Type u} [Field K]
/-- The set of valuation subrings of `L` extending `A : ValuationSubring K`. -/
def extensions (A : ValuationSubring K) (L : Type v) [Field L] [Algebra K L] :
    Set (ValuationSubring L) := {B | B.comap (algebraMap K L) = A}

/-- Type-level witness that `A.extensions L` is nonempty. -/
theorem nonempty_extensions (A : ValuationSubring K) (L : Type v) [Field L] [Algebra K L] :
    Nonempty (A.extensions L) := let ⟨B, hB⟩ := A.exists_comap_eq (algebraMap K L); ⟨⟨B, hB⟩⟩

/-- The number of valuation subrings of `L` extending `A` (`0` if infinite). -/
noncomputable def extensionCount (A : ValuationSubring K) (L : Type v) [Field L] [Algebra K L] :
    ℕ := Nat.card (A.extensions L)

theorem extensionCount_def (A : ValuationSubring K) (L : Type v) [Field L] [Algebra K L] :
    A.extensionCount L = Nat.card (A.extensions L) := by rfl
end ExtensionsExplicit

section Extensions
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

@[simp, grind =] theorem mem_extensions_iff {A : ValuationSubring K} {B : ValuationSubring L} :
    B ∈ A.extensions L ↔ B.comap (algebraMap K L) = A := by rfl

/-- By Chevalley's extension theorem, `A.extensions L` is always nonempty. -/
theorem extensions_nonempty (A : ValuationSubring K) : (A.extensions L).Nonempty :=
  A.exists_comap_eq (algebraMap K L)

theorem hasExtension_valuation_iff (A : ValuationSubring K) (B : ValuationSubring L) :
    A.valuation.HasExtension B.valuation ↔ B ∈ A.extensions L := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨by
    rw [Valuation.isEquiv_iff_val_le_one]; intro x
    rw [Valuation.comap_apply, A.valuation_le_one_iff, B.valuation_le_one_iff, ← mem_comap, h]⟩⟩
  ext x; rw [mem_comap, ← B.valuation_le_one_iff, ← A.valuation_le_one_iff]
  exact Valuation.HasExtension.val_map_le_one_iff A.valuation B.valuation x

/-- Every `B : A.extensions L` yields `A.valuation.HasExtension B.1.valuation`. -/
instance instHasExtensionOfMem {A : ValuationSubring K} (B : A.extensions L) :
    A.valuation.HasExtension B.val.valuation := (A.hasExtension_valuation_iff B.val).mpr B.property

/-- Every `B : ValuationSubring L` satisfies `HasExtension` over `B.comap (algebraMap K L)`. -/
instance instHasExtensionComap (B : ValuationSubring L) :
    (B.comap (algebraMap K L)).valuation.HasExtension B.valuation :=
  ((B.comap (algebraMap K L)).hasExtension_valuation_iff B).mpr rfl

/-- Canonical `A`-algebra structure on `B` induced by `[A.valuation.HasExtension B.valuation]`. -/
instance instAlgebraOfHasExtension (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] : Algebra A B where
  smul r b := ⟨(r : K) • (b : L), by
    rw [Algebra.smul_def]; exact B.mul_mem _ _ ((B.valuation_le_one_iff _).mp
      ((Valuation.HasExtension.val_map_le_one_iff A.valuation B.valuation r).mpr
        ((A.valuation_le_one_iff _).mpr r.property))) b.property⟩
  algebraMap := (algebraMap K L).restrict A B fun _ hx ↦ (B.valuation_le_one_iff _).mp
    ((Valuation.HasExtension.val_map_le_one_iff A.valuation B.valuation _).mpr
      ((A.valuation_le_one_iff _).mpr hx))
  commutes' _ _ := Subtype.ext (Algebra.commutes _ _)
  smul_def' _ _ := Subtype.ext (Algebra.smul_def _ _)

@[simp] theorem coe_algebraMap_of_hasExtension {A : ValuationSubring K} {B : ValuationSubring L}
    [A.valuation.HasExtension B.valuation] (a : A) :
    ((algebraMap A B a : B) : L) = algebraMap K L (a : K) := by rfl

/-- Scalar tower `A → B → L` induced by `[A.valuation.HasExtension B.valuation]`. -/
instance instIsScalarTowerOfHasExtension (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] : IsScalarTower A B L where
  smul_assoc _ _ _ := smul_mul_assoc _ _ _

/-- The induced ring homomorphism `algebraMap A B : A →+* B` is local. -/
instance instIsLocalHomOfHasExtension (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] : IsLocalHom (algebraMap A B) where
  map_nonunit r hr := (A.valuation_eq_one_iff r).mpr
    ((Valuation.HasExtension.val_map_eq_one_iff A.valuation B.valuation r).mp
      ((B.valuation_eq_one_iff _).mp hr))

/-- When `A.extensions L` is subsingleton, `A.extensionCount L = 1`. -/
theorem extensionCount_eq_one_of_subsingleton (A : ValuationSubring K)
    (hsub : Subsingleton (A.extensions L)) : A.extensionCount L = 1 := by
  have : Unique (A.extensions L) := uniqueOfSubsingleton (A.nonempty_extensions L).some
  rw [extensionCount_def, Nat.card_unique]
end Extensions

/-! ### 2. Value-Group Maps, Ramification Index, Residue Degree, and Additive Bridges -/

private noncomputable def unitsValuationHom {L : Type v} [Field L] (B : ValuationSubring L) :
    Lˣ →* B.ValueGroupˣ where
  toFun x := Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr x.ne_zero)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

private theorem unitsValuationHom_surjective {L : Type v} [Field L] (B : ValuationSubring L) :
    Function.Surjective (unitsValuationHom B) := fun g ↦ by
  obtain ⟨x, hx⟩ := B.valuation_surjective (g : B.ValueGroup)
  exact ⟨Units.mk0 x (by rintro rfl; exact g.ne_zero (by simpa using hx.symm)), Units.ext hx⟩

/-- The subgroup of `B.ValueGroupˣ` consisting of values of nonzero elements of `K`. -/
noncomputable def valueGroupSubgroup (K : Type u) [Field K] {L : Type v} [Field L] [Algebra K L]
    (B : ValuationSubring L) : Subgroup B.ValueGroupˣ :=
  ((Units.map (algebraMap K L).toMonoidHom).range).map (unitsValuationHom B)

/-- Unconditional ramification index of `B : ValuationSubring L` over `K`. -/
noncomputable def ramificationIndexOver (K : Type u) [Field K] {L : Type v} [Field L]
    [Algebra K L] (B : ValuationSubring L) : ℕ := (B.valueGroupSubgroup K).index

theorem ramificationIndexOver_def (K : Type u) [Field K] {L : Type v} [Field L] [Algebra K L]
    (B : ValuationSubring L) : B.ramificationIndexOver K = (B.valueGroupSubgroup K).index := by rfl

/-- Unconditional residue degree of `B : ValuationSubring L` over `K`. -/
noncomputable def residueDegreeOver (K : Type u) [Field K] {L : Type v} [Field L] [Algebra K L]
    (B : ValuationSubring L) : ℕ :=
  Module.finrank (ResidueField (B.comap (algebraMap K L))) (ResidueField B)

theorem residueDegreeOver_def (K : Type u) [Field K] {L : Type v} [Field L] [Algebra K L]
    (B : ValuationSubring L) : B.residueDegreeOver K =
      Module.finrank (ResidueField (B.comap (algebraMap K L))) (ResidueField B) := by rfl

section ValueGroupAndIndices
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

@[simp, grind =] theorem mem_valueGroupSubgroup_iff (B : ValuationSubring L) {g : B.ValueGroupˣ} :
    g ∈ B.valueGroupSubgroup K ↔
      ∃ k : K, k ≠ 0 ∧ B.valuation (algebraMap K L k) = (g : B.ValueGroup) := by
  simp only [valueGroupSubgroup, Subgroup.mem_map, MonoidHom.mem_range]
  refine ⟨fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k.val, k.ne_zero, by rw [← hk]; rfl⟩,
    fun ⟨k, hk, heq⟩ ↦ ⟨Units.map (algebraMap K L).toMonoidHom (Units.mk0 k hk),
      ⟨Units.mk0 k hk, rfl⟩, Units.ext heq⟩⟩

private noncomputable def vgMapFun (A : ValuationSubring K) (B : ValuationSubring L)
    (g : A.ValueGroup) : B.ValueGroup :=
  B.valuation (algebraMap K L (A.valuation_surjective g).choose)

private theorem vgMapFun_eq (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] {x : K} {g : A.ValueGroup} (hx : A.valuation x = g) :
    vgMapFun A B g = B.valuation (algebraMap K L x) :=
  (Valuation.HasExtension.val_map_eq_iff A.valuation B.valuation _ _).mpr
    ((A.valuation_surjective g).choose_spec.trans hx.symm)

section HasExtAPI
variable (A : ValuationSubring K) (B : ValuationSubring L) [A.valuation.HasExtension B.valuation]
namespace ValueGroup
/-- The canonical order-preserving monoid-with-zero embedding `A.ValueGroup →*₀o B.ValueGroup`. -/
noncomputable def map : A.ValueGroup →*₀o B.ValueGroup where
  toFun := vgMapFun A B
  map_zero' := by rw [vgMapFun_eq A B (x := 0) (map_zero _), map_zero, map_zero]
  map_one' := by rw [vgMapFun_eq A B (x := 1) (map_one _), map_one, map_one]
  map_mul' g₁ g₂ := by
    obtain ⟨x₁, rfl⟩ := A.valuation_surjective g₁; obtain ⟨x₂, rfl⟩ := A.valuation_surjective g₂
    rw [← map_mul, vgMapFun_eq A B rfl, vgMapFun_eq A B rfl, vgMapFun_eq A B rfl, map_mul, map_mul]
  monotone' g₁ g₂ hle := by
    obtain ⟨x₁, rfl⟩ := A.valuation_surjective g₁; obtain ⟨x₂, rfl⟩ := A.valuation_surjective g₂
    rw [vgMapFun_eq A B rfl, vgMapFun_eq A B rfl]
    exact (Valuation.HasExtension.val_map_le_iff A.valuation B.valuation x₁ x₂).mpr hle

@[simp] theorem map_valuation (x : K) : map A B (A.valuation x) = B.valuation (algebraMap K L x) :=
  vgMapFun_eq A B rfl

/-- `ValueGroup.map A B` is strictly monotone (and hence injective). -/
theorem map_strictMono : StrictMono (map A B) := fun g₁ g₂ hlt ↦ by
  obtain ⟨x₁, rfl⟩ := A.valuation_surjective g₁; obtain ⟨x₂, rfl⟩ := A.valuation_surjective g₂
  rw [map_valuation, map_valuation]
  exact (Valuation.HasExtension.val_map_lt_iff A.valuation B.valuation x₁ x₂).mpr hlt

/-- The canonical order-preserving group embedding `A.ValueGroupˣ →*o B.ValueGroupˣ`. -/
noncomputable def unitMap : A.ValueGroupˣ →*o B.ValueGroupˣ where
  toMonoidHom := Units.map (map A B).toMonoidHom
  monotone' _ _ h := OrderHomClass.mono (map A B) h

@[simp] theorem coe_unitMap (u : A.ValueGroupˣ) :
    ((unitMap A B u : B.ValueGroupˣ) : B.ValueGroup) = map A B u := by rfl

theorem range_unitMap_eq_valueGroupSubgroup :
    (unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range = B.valueGroupSubgroup K := by
  ext g; rw [MonoidHom.mem_range, mem_valueGroupSubgroup_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨k, hk, heq⟩ ↦ ⟨Units.mk0 (A.valuation k)
    (A.valuation.ne_zero_iff.mpr hk), Units.ext (by
      rw [MonoidHom.coe_ofClass, coe_unitMap, Units.val_mk0, map_valuation, heq])⟩⟩
  obtain ⟨k, hk⟩ := A.valuation_surjective (u : A.ValueGroup)
  exact ⟨k, by rintro rfl; exact u.ne_zero (by simpa using hk.symm),
    by rw [← hu, MonoidHom.coe_ofClass, coe_unitMap, ← hk, map_valuation]⟩
end ValueGroup

/-- The ramification index `e(B / A)` of a valuation extension `B` over `A`. -/
noncomputable def ramificationIndex : ℕ :=
  (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range.index

theorem ramificationIndex_def : A.ramificationIndex B =
    (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range.index := by rfl

theorem ramificationIndex_eq_ramificationIndexOver :
    A.ramificationIndex B = B.ramificationIndexOver K := by
  rw [ramificationIndex_def, ramificationIndexOver_def,
    ValueGroup.range_unitMap_eq_valueGroupSubgroup]

theorem ramificationIndex_eq_one_iff : A.ramificationIndex B = 1 ↔ B.valueGroupSubgroup K = ⊤ := by
  rw [ramificationIndex_eq_ramificationIndexOver, ramificationIndexOver_def, Subgroup.index_eq_one]

/-- The residue degree `f(B / A)` of a valuation extension `B` over `A`. -/
noncomputable def residueDegree : ℕ := Module.finrank (ResidueField A) (ResidueField B)

theorem residueDegree_def :
    A.residueDegree B = Module.finrank (ResidueField A) (ResidueField B) := by rfl

theorem residueDegree_eq_residueDegreeOver : A.residueDegree B = B.residueDegreeOver K := by
  have h : B.comap (algebraMap K L) = A := (A.hasExtension_valuation_iff B).mp inferInstance
  subst h; rfl

theorem residueDegree_eq_one_iff_surjective [FiniteDimensional (ResidueField A) (ResidueField B)] :
    A.residueDegree B = 1 ↔ Function.Surjective (algebraMap (ResidueField A) (ResidueField B)) := by
  rw [residueDegree_def]
  refine ⟨fun h1 y ↦ ?_, fun hs ↦
    (LinearEquiv.ofBijective (Algebra.linearMap (ResidueField A) (ResidueField B))
      ⟨(algebraMap (ResidueField A) (ResidueField B)).injective, hs⟩).finrank_eq.symm.trans
      (Module.finrank_self (ResidueField A))⟩
  have htop : LinearMap.range (Algebra.linearMap (ResidueField A) (ResidueField B)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj (algebraMap (ResidueField A) (ResidueField B)).injective,
        Module.finrank_self, h1])
  exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)

/-- A valuation extension `B` over `A` is *immediate* when `e(B / A) = 1` and `f(B / A) = 1`. -/
def IsImmediateExtension : Prop := A.ramificationIndex B = 1 ∧ A.residueDegree B = 1

@[simp, grind =] theorem isImmediateExtension_iff :
    A.IsImmediateExtension B ↔ A.ramificationIndex B = 1 ∧ A.residueDegree B = 1 := by rfl
end HasExtAPI
end ValueGroupAndIndices

/-! ### 3. Single-Extension Fundamental Bound and Finiteness of Extensions -/

section SingleExtensionAndFiniteness
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private theorem valuation_sum_eq_of_residue_linearIndependent
    {A : ValuationSubring K} {B : ValuationSubring L} [A.valuation.HasExtension B.valuation]
    {ι : Type*} {x : ι → B} (hx : LinearIndependent (ResidueField A) (fun i ↦ residue B (x i)))
    {s : Finset ι} {c : ι → K} (hne : ∃ i ∈ s, c i ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (∀ i ∈ s, c i / c k ∈ A) ∧
      B.valuation (∑ i ∈ s, c i • (x i : L)) = B.valuation (algebraMap K L (c k)) := by
  classical
  obtain ⟨k, hks, hck, hdiv⟩ := A.exists_ne_zero_and_div_mem hne; refine ⟨k, hks, hck, hdiv, ?_⟩
  let fA : ι → A := fun i ↦ if hi : i ∈ s then ⟨c i / c k, hdiv i hi⟩ else 0
  let u : B := ∑ i ∈ s, algebraMap A B (fA i) * x i
  have hsum : ∑ i ∈ s, c i • (x i : L) = algebraMap K L (c k) * (u : L) := by
    have huL : (u : L) = ∑ i ∈ s, algebraMap K L (fA i : K) * (x i : L) := by
      change B.subtype u = _; rw [map_sum]; exact sum_congr rfl fun _ _ ↦ rfl
    rw [huL, Finset.mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    rw [show (fA i : K) = c i / c k by simp [fA, hi], Algebra.smul_def, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ hck]
  have hres : residue B u ≠ 0 := fun h0 ↦ by
    have hlin : ∑ i ∈ s, residue A (fA i) • residue B (x i) = 0 := by
      rw [← h0, map_sum]; exact sum_congr rfl fun _ _ ↦ by
        rw [Algebra.smul_def, ResidueField.algebraMap_residue, map_mul]
    have hk0 := (linearIndependent_iff'.mp hx) s (fun i ↦ residue A (fA i)) hlin k hks
    rw [show fA k = 1 from Subtype.ext (by simp [fA, hks, div_self hck]), map_one] at hk0
    exact one_ne_zero hk0
  rw [hsum, map_mul, (B.valuation_eq_one_iff u).mp ((residue_ne_zero_iff_isUnit u).mp hres),
    mul_one]

private theorem valuation_prod_sum_ge
    {A : ValuationSubring K} {B : ValuationSubring L} [A.valuation.HasExtension B.valuation]
    {ι κ : Type*} {x : ι → B} (hx : LinearIndependent (ResidueField A) (fun i ↦ residue B (x i)))
    {y : κ → Lˣ} (hy : Function.Injective fun j ↦
      QuotientGroup.mk (s := B.valueGroupSubgroup K) (unitsValuationHom B (y j)))
    {s : Finset ι} {t : Finset κ} {c : ι → κ → K} {i₀ : ι} {j₀ : κ}
    (hi₀ : i₀ ∈ s) (hj₀ : j₀ ∈ t) (hc₀ : c i₀ j₀ ≠ 0) :
    B.valuation (algebraMap K L (c i₀ j₀)) * B.valuation (y j₀ : L) ≤
      B.valuation (∑ j ∈ t, (∑ i ∈ s, c i j • (x i : L)) * (y j : L)) := by
  classical
  let u : κ → L := fun j ↦ ∑ i ∈ s, c i j • (x i : L)
  let J : Finset κ := t.filter fun j ↦ ∃ i ∈ s, c i j ≠ 0
  have hj₀J : j₀ ∈ J := mem_filter.mpr ⟨hj₀, i₀, hi₀, hc₀⟩
  have hsum_eq : ∑ j ∈ t, u j * (y j : L) = ∑ j ∈ J, u j * (y j : L) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ by
      have hall : ∀ i ∈ s, c i j = 0 := fun i hi ↦ by
        by_contra h; exact hnot (mem_filter.mpr ⟨hj, i, hi, h⟩)
      dsimp only [u]
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hall i hi, zero_smul], zero_mul]).symm
  have huv : ∀ j ∈ J, ∃ k ∈ s, c k j ≠ 0 ∧ (∀ i ∈ s, c i j / c k j ∈ A) ∧
      B.valuation (u j) = B.valuation (algebraMap K L (c k j)) := fun j hj ↦
    valuation_sum_eq_of_residue_linearIndependent hx (mem_filter.mp hj).2
  have hne : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
      B.valuation (u j₁ * y j₁) ≠ B.valuation (u j₂ * y j₂) := fun j₁ h1 j₂ h2 hne heq ↦ by
    obtain ⟨k₁, _, hk₁, _, hv₁⟩ := huv j₁ h1; obtain ⟨k₂, _, hk₂, _, hv₂⟩ := huv j₂ h2
    apply hne; apply hy; rw [QuotientGroup.eq, mem_valueGroupSubgroup_iff]
    refine ⟨c k₁ j₁ / c k₂ j₂, div_ne_zero hk₁ hk₂, ?_⟩
    have h12 : B.valuation (algebraMap K L (c k₁ j₁)) * B.valuation (y j₁) =
        B.valuation (algebraMap K L (c k₂ j₂)) * B.valuation (y j₂) := by
      rw [← hv₁, ← hv₂, ← map_mul, ← map_mul, heq]
    have hk₂L := B.valuation.ne_zero_iff.mpr
      ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hk₂)
    have hy₁ := B.valuation.ne_zero_iff.mpr (y j₁).ne_zero
    rw [map_div₀, map_div₀]; change _ / _ = (B.valuation (y j₁))⁻¹ * B.valuation (y j₂)
    rw [div_eq_iff hk₂L]; apply mul_left_cancel₀ hy₁
    rw [mul_comm (B.valuation (y j₁)), h12, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hy₁,
      one_mul, mul_comm]
  obtain ⟨jm, hjm, hmax⟩ := J.exists_max_image (fun j ↦ B.valuation (u j * y j)) ⟨j₀, hj₀J⟩
  rw [show (∑ j ∈ t, (∑ i ∈ s, c i j • (x i : L)) * (y j : L)) = ∑ j ∈ J, u j * y j from hsum_eq,
    B.valuation.map_sum_eq_of_lt hjm fun j hj ↦ lt_of_le_of_ne (hmax j (mem_sdiff.mp hj).1)
      (hne j (mem_sdiff.mp hj).1 jm hjm (Finset.notMem_singleton.mp (mem_sdiff.mp hj).2))]
  obtain ⟨k₀, _, hk₀, hdiv₀, hvk₀⟩ := huv j₀ hj₀J
  have hle_k : B.valuation (algebraMap K L (c i₀ j₀)) ≤ B.valuation (algebraMap K L (c k₀ j₀)) := by
    have h1 : B.valuation (algebraMap K L (c i₀ j₀ / c k₀ j₀)) ≤ 1 :=
      (Valuation.HasExtension.val_map_le_one_iff A.valuation B.valuation _).mpr
        ((A.valuation_le_one_iff _).mpr (hdiv₀ i₀ hi₀))
    rw [map_div₀, map_div₀] at h1
    exact (div_le_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr
      ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hk₀)))).mp h1
  exact (mul_le_mul_of_nonneg_right hle_k zero_le).trans
    ((by rw [map_mul, hvk₀] : _ = B.valuation (u j₀ * y j₀)).trans_le (hmax j₀ hj₀J))

/-- **Product linear-independence criterion.** -/
theorem linearIndependent_mul_of_residue_and_coset
    {A : ValuationSubring K} {B : ValuationSubring L} [A.valuation.HasExtension B.valuation]
    {ι κ : Type*} {x : ι → B} (hx : LinearIndependent (ResidueField A) (fun i ↦ residue B (x i)))
    {y : κ → L} (hy0 : ∀ j, y j ≠ 0)
    (hy_coset : Pairwise fun j₁ j₂ ↦
      QuotientGroup.mk (s := B.valueGroupSubgroup K)
        (Units.mk0 (B.valuation (y j₁)) (B.valuation.ne_zero_iff.mpr (hy0 j₁))) ≠
      QuotientGroup.mk (s := B.valueGroupSubgroup K)
        (Units.mk0 (B.valuation (y j₂)) (B.valuation.ne_zero_iff.mpr (hy0 j₂)))) :
    LinearIndependent K (fun p : ι × κ ↦ (x p.1 : L) * y p.2) := by
  classical
  rw [linearIndependent_iff']; intro s c hsum p₀ hp₀; by_contra hcp₀
  let c' : ι → κ → K := fun i j ↦ if (i, j) ∈ s then c (i, j) else 0
  have hprod : ∑ j ∈ s.image Prod.snd, (∑ i ∈ s.image Prod.fst, c' i j • (x i : L)) * y j =
      ∑ p ∈ s, c p • ((x p.1 : L) * y p.2) := by
    calc _ = ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd,
            if p ∈ s then c p • ((x p.1 : L) * y p.2) else 0 := by
          rw [Finset.sum_product_right]; refine sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; refine sum_congr rfl fun i _ ↦ ?_; dsimp [c']; split_ifs <;> simp
      _ = _ := by
          rw [← Finset.sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
          ext ⟨i, j⟩; simp only [mem_filter, Finset.mem_product, mem_image]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨(i, j), h, rfl⟩, ⟨(i, j), h, rfl⟩⟩, h⟩⟩
  have hcp' : c' p₀.1 p₀.2 ≠ 0 := by simp [c', hp₀, hcp₀]
  have hy_inj : Function.Injective fun j ↦ QuotientGroup.mk (s := B.valueGroupSubgroup K)
      (unitsValuationHom B (Units.mk0 (y j) (hy0 j))) := fun _ _ heq ↦ by
    by_contra hne; exact hy_coset hne heq
  have hge := valuation_prod_sum_ge hx hy_inj (c := c')
    (mem_image.mpr ⟨p₀, hp₀, rfl⟩) (mem_image.mpr ⟨p₀, hp₀, rfl⟩) hcp'
  rw [show (∑ j ∈ s.image Prod.snd, (∑ i ∈ s.image Prod.fst, c' i j • (x i : L)) *
    (Units.mk0 (y j) (hy0 j) : L)) = ∑ p ∈ s, c p • ((x p.1 : L) * y p.2) from hprod,
    hsum, map_zero] at hge
  exact mul_ne_zero (B.valuation.ne_zero_iff.mpr
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hcp'))
    (B.valuation.ne_zero_iff.mpr (hy0 p₀.2)) (le_antisymm hge zero_le)

private theorem exists_lift_cosets (B : ValuationSubring L) {ι : Type*}
    {f : ι → B.ValueGroupˣ ⧸ B.valueGroupSubgroup K} (hf : Function.Injective f) :
    ∃ y : ι → Lˣ, Function.Injective fun i ↦
      QuotientGroup.mk (s := B.valueGroupSubgroup K) (unitsValuationHom B (y i)) := by
  choose q hq using fun i ↦ QuotientGroup.mk_surjective (f i)
  choose y hy using fun i ↦ unitsValuationHom_surjective B (q i)
  exact ⟨y, fun i j heq ↦ hf (by simpa [hy, hq] using heq)⟩

section FiniteDimensional
variable [FiniteDimensional K L]
section HasExtFD
variable (A : ValuationSubring K) (B : ValuationSubring L) [A.valuation.HasExtension B.valuation]
/-- For finite `L / K`, `ResidueField B` is finite-dimensional over `ResidueField A`. -/
theorem finiteDimensional_residueField : FiniteDimensional (ResidueField A) (ResidueField B) := by
  let b := Module.Basis.ofVectorSpace (ResidueField A) (ResidueField B)
  have : Finite (Module.Basis.ofVectorSpaceIndex (ResidueField A) (ResidueField B)) := by
    by_contra hinf; have : Infinite _ := not_finite_iff_infinite.mp hinf
    let f : Fin (Module.finrank K L + 1) →
        Module.Basis.ofVectorSpaceIndex (ResidueField A) (ResidueField B) :=
      fun i ↦ Infinite.natEmbedding _ i.val
    choose x hx using fun i ↦ residue_surjective (R := B) (b (f i))
    have hli : LinearIndependent (ResidueField A) (fun i ↦ residue B (x i)) := by
      rw [show (fun i ↦ residue B (x i)) = b ∘ f from funext hx]
      exact b.linearIndependent.comp f ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
    have hc := (linearIndependent_mul_of_residue_and_coset (A := A) (B := B) hli
      (y := fun _ : Unit ↦ (1 : L)) (fun _ ↦ one_ne_zero)
      (fun _ _ h ↦ (h rfl).elim)).fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one] at hc; omega
  exact Module.Finite.of_basis b

theorem residueDegree_pos : 0 < A.residueDegree B := by
  have := A.finiteDimensional_residueField B; exact Module.finrank_pos

theorem one_le_residueDegree : 1 ≤ A.residueDegree B := A.residueDegree_pos B
end HasExtFD

/-- For finite `L / K`, `B.valueGroupSubgroup K` has finite index in `B.ValueGroupˣ`. -/
theorem finiteIndex_valueGroupSubgroup (B : ValuationSubring L) :
    (B.valueGroupSubgroup K).FiniteIndex := by
  have : Finite (B.ValueGroupˣ ⧸ B.valueGroupSubgroup K) := by
    by_contra hinf; have : Infinite _ := not_finite_iff_infinite.mp hinf
    obtain ⟨y, hy⟩ := exists_lift_cosets (K := K) B
      (f := fun i : Fin (Module.finrank K L + 1) ↦ Infinite.natEmbedding _ i.val)
      ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
    have hc := (linearIndependent_mul_of_residue_and_coset (A := B.comap (algebraMap K L)) (B := B)
      (x := fun _ : Unit ↦ (1 : B)) (by rw [linearIndependent_unique_iff]; simp)
      (y := fun i ↦ (y i : L)) (fun i ↦ (y i).ne_zero)
      (fun _ _ hne h ↦ hne (hy h))).fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul] at hc; omega
  exact Subgroup.finiteIndex_iff.mpr (by rw [Subgroup.index]; exact Nat.card_pos.ne')

section HasExtFD2
variable (A : ValuationSubring K) (B : ValuationSubring L) [A.valuation.HasExtension B.valuation]
theorem ramificationIndex_pos : 0 < A.ramificationIndex B := by
  rw [ramificationIndex_eq_ramificationIndexOver, ramificationIndexOver_def]
  have := B.finiteIndex_valueGroupSubgroup (K := K); exact Subgroup.index_pos

theorem one_le_ramificationIndex : 1 ≤ A.ramificationIndex B := A.ramificationIndex_pos B

/-- **Single-extension fundamental inequality**: `e(B / A) * f(B / A) ≤ [L : K]`. -/
theorem ramificationIndex_mul_residueDegree_le_finrank :
    A.ramificationIndex B * A.residueDegree B ≤ Module.finrank K L := by
  classical
  have := A.finiteDimensional_residueField B; have := B.finiteIndex_valueGroupSubgroup (K := K)
  let b := Module.finBasis (ResidueField A) (ResidueField B)
  choose x hx using fun i ↦ residue_surjective (R := B) (b i)
  let _ := Fintype.ofFinite (B.ValueGroupˣ ⧸ B.valueGroupSubgroup K)
  obtain ⟨y, hy⟩ := exists_lift_cosets (K := K) B (f := id) Function.injective_id
  have hc := (linearIndependent_mul_of_residue_and_coset (A := A) (B := B)
    ((funext hx) ▸ b.linearIndependent) (y := fun c ↦ (y c : L)) (fun c ↦ (y c).ne_zero)
    (fun _ _ hne h ↦ hne (hy h))).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Subgroup.index,
    ← ramificationIndexOver_def, ← ramificationIndex_eq_ramificationIndexOver A B,
    ← residueDegree_def, mul_comm] at hc
  exact hc
end HasExtFD2

/-- Any finite subset of `A.extensions L` has cardinality at most `[L : K]`. -/
theorem card_le_finrank_of_subset_extensions (A : ValuationSubring K)
    (S : Finset (ValuationSubring L)) (hS : ∀ B ∈ S, B ∈ A.extensions L) :
    S.card ≤ Module.finrank K L := by
  obtain ⟨e, he⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one A S hS
  have hli : LinearIndependent K (fun B : S ↦ e B.val) :=
    Valuation.linearIndependent_of_map_lt (O := A) (v := fun B : S ↦ B.val.valuation)
      (fun B a ha ↦ (B.val.valuation_le_one_iff _).mpr
          (hS B.val B.property ▸ ha : a ∈ B.val.comap _))
      (fun B ↦ by rw [(he B.val B.property).1]; exact one_ne_zero)
      (fun B C hCB ↦ by
        rw [(he B.val B.property).1]; exact (he C.val C.property).2 B.val B.property fun h ↦ hCB
            (Subtype.ext h.symm))
  simpa using hli.fintype_card_le_finrank

/-- For a finite field extension `L / K`, `A.extensions L` is finite. -/
theorem finite_extensions (A : ValuationSubring K) : (A.extensions L).Finite := by
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ :=
    (show (A.extensions L).Infinite from hinf).exists_subset_card_eq (Module.finrank K L + 1)
  have := card_le_finrank_of_subset_extensions A S (fun B hB ↦ hSsub hB); omega

theorem extensionCount_pos (A : ValuationSubring K) : 0 < A.extensionCount L := by
  have : Finite (A.extensions L) := A.finite_extensions.to_subtype
  have : Nonempty (A.extensions L) := A.nonempty_extensions L
  rw [extensionCount_def]; exact Nat.card_pos

theorem extensionCount_le_finrank (A : ValuationSubring K) :
    A.extensionCount L ≤ Module.finrank K L := by
  rw [extensionCount_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ A.finite_extensions]
  exact card_le_finrank_of_subset_extensions A A.finite_extensions.toFinset
    fun _ hB ↦ A.finite_extensions.mem_toFinset.mp hB
end FiniteDimensional
end SingleExtensionAndFiniteness

/-! ### 4. Arbitrary-Rank Independence, Coarsening, and Fundamental Inequality -/

section ArbitraryRankFundamentalInequality
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private theorem exists_mem_le_valuation_of_sup_eq_top {B₁ B₂ : ValuationSubring L}
    (hsup : B₁.toSubring ⊔ B₂.toSubring = ⊤) (y : L) :
    ∃ b ∈ B₂, B₁.valuation y ≤ B₁.valuation b := by
  let H : Subring L :=
    { carrier := {x : L | ∃ b ∈ B₂, B₁.valuation x ≤ B₁.valuation b}
      one_mem' := ⟨1, B₂.one_mem, le_rfl⟩, zero_mem' := ⟨1, B₂.one_mem, by simp⟩
      neg_mem' := fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by rwa [Valuation.map_neg]⟩
      add_mem' := fun ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ ↦
        (le_total (B₁.valuation b₁) (B₁.valuation b₂)).elim
          (fun h ↦ ⟨b₂, hb₂, (B₁.valuation.map_add _ _).trans (max_le (h₁.trans h) h₂)⟩)
          (fun h ↦ ⟨b₁, hb₁, (B₁.valuation.map_add _ _).trans (max_le h₁ (h₂.trans h))⟩)
      mul_mem' := fun ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ ↦
        ⟨b₁ * b₂, B₂.mul_mem _ _ hb₁ hb₂, by rw [map_mul, map_mul]; exact mul_le_mul' h₁ h₂⟩ }
  exact (hsup ▸ sup_le
    (fun x hx ↦ ⟨1, B₂.one_mem, by simpa using (B₁.valuation_le_one_iff x).mpr hx⟩)
    fun b hb ↦ ⟨b, hb, le_rfl⟩ : (⊤ : Subring L) ≤ H) (Subring.mem_top y)

/-- **Arbitrary-rank independence (2 valuations).** -/
theorem exists_valuation_lt_and_lt_valuation_of_sup_eq_top {B₁ B₂ : ValuationSubring L}
    (h1 : B₁ ≠ ⊤) (h2 : B₂ ≠ ⊤) (hsup : B₁.toSubring ⊔ B₂.toSubring = ⊤)
    {γ₁ : B₁.ValueGroup} (hγ₁ : γ₁ ≠ 0) (γ₂ : B₂.ValueGroup) :
    ∃ w : L, B₁.valuation w < γ₁ ∧ γ₂ < B₂.valuation w := by
  have hex : ∀ {B : ValuationSubring L}, B ≠ ⊤ → ∃ a : L, 1 < B.valuation a := fun {B} hB ↦ by
    by_contra! hall; exact hB (by ext x; simpa using (B.valuation_le_one_iff x).mp (hall x))
  obtain ⟨a₁, ha₁⟩ := hex h1; obtain ⟨a₂, ha₂⟩ := hex h2
  obtain ⟨y₁, hy₁⟩ := B₁.valuation_surjective (γ₁⁻¹ * B₁.valuation a₁)
  obtain ⟨u, huB₂, hu_ge⟩ := exists_mem_le_valuation_of_sup_eq_top hsup y₁
  have hu_gt : γ₁⁻¹ < B₁.valuation u :=
    (lt_mul_of_one_lt_right (pos_iff_ne_zero.mpr (inv_ne_zero hγ₁)) ha₁).trans_le (hy₁ ▸ hu_ge)
  have hu0 : u ≠ 0 := fun h0 ↦ (zero_le.trans_lt hu_gt).ne' (by simp [h0])
  obtain ⟨y₂, hy₂⟩ := B₂.valuation_surjective (max 1 γ₂ * B₂.valuation a₂)
  obtain ⟨v, hvB₁, hv_ge⟩ := exists_mem_le_valuation_of_sup_eq_top
    (sup_comm (a := B₁.toSubring) (b := B₂.toSubring) ▸ hsup) y₂
  refine ⟨u⁻¹ * v, ?_, ?_⟩
  · rw [map_mul]; refine lt_of_le_of_lt
      (mul_le_of_le_one_right' ((B₁.valuation_le_one_iff v).mpr hvB₁)) ?_
    rw [map_inv₀]; exact (inv_lt_comm₀ (pos_iff_ne_zero.mpr hγ₁)
      (pos_iff_ne_zero.mpr (B₁.valuation.ne_zero_iff.mpr hu0))).mp hu_gt
  · rw [map_mul]; refine ((le_max_right 1 γ₂).trans_lt ((lt_mul_of_one_lt_right
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ha₂).trans_le (hy₂ ▸ hv_ge))).trans_le
      (le_mul_of_one_le_left' ?_)
    rw [map_inv₀, one_le_inv₀ (pos_iff_ne_zero.mpr (B₂.valuation.ne_zero_iff.mpr hu0))]
    exact (B₂.valuation_le_one_iff u).mpr huB₂

/-- **Arbitrary-rank multi-valuation independence.** -/
theorem exists_valuation_lt_and_forall_lt_of_sup_eq_top {B₀ : ValuationSubring L} (h0 : B₀ ≠ ⊤)
    (S : Finset (ValuationSubring L)) (hS : ∀ B ∈ S, B ≠ ⊤ ∧ B₀.toSubring ⊔ B.toSubring = ⊤)
    {γ₀ : B₀.ValueGroup} (hγ₀ : γ₀ ≠ 0) (γ : ∀ B : ValuationSubring L, B.ValueGroup) :
    ∃ z : L, B₀.valuation z < γ₀ ∧ ∀ B ∈ S, γ B < B.valuation z := by
  classical
  induction S using Finset.induction_on generalizing γ with
  | empty => exact ⟨0, by rw [map_zero]; exact pos_iff_ne_zero.mpr hγ₀,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert Bk S' _ ih =>
    have hBk := hS Bk (mem_insert_self Bk S')
    obtain ⟨y, hy0, hyk⟩ :=
      exists_valuation_lt_and_lt_valuation_of_sup_eq_top h0 hBk.1 hBk.2 hγ₀ (γ Bk)
    obtain ⟨x, hx0, hxS⟩ := ih (fun B hB ↦ hS B (mem_insert_of_mem hB))
      (fun B ↦ max (γ B) (B.valuation y))
    by_cases hkx : γ Bk < Bk.valuation x
    · exact ⟨x, hx0, fun B hB ↦ (mem_insert.mp hB).elim (fun h ↦ h ▸ hkx)
        fun hB' ↦ (le_max_left _ _).trans_lt (hxS B hB')⟩
    · push Not at hkx
      refine ⟨x + y, (B₀.valuation.map_add x y).trans_lt (max_lt hx0 hy0), fun B hB ↦ ?_⟩
      rcases mem_insert.mp hB with rfl | hB'
      · rw [add_comm, Valuation.map_add_eq_of_lt_left _ (hkx.trans_lt hyk)]; exact hyk
      · have hlt := hxS B hB'
        rw [Valuation.map_add_eq_of_lt_left _ ((le_max_right _ _).trans_lt hlt)]
        exact (le_max_left _ _).trans_lt hlt

/-- **Simultaneous approximation around `1` and `0` in arbitrary rank.** -/
theorem exists_valuation_sub_one_lt_and_forall_lt_of_sup_eq_top {B₀ : ValuationSubring L}
    (h0 : B₀ ≠ ⊤) (S : Finset (ValuationSubring L))
    (hS : ∀ B ∈ S, B ≠ ⊤ ∧ B₀.toSubring ⊔ B.toSubring = ⊤)
    (δ : ∀ B : ValuationSubring L, B.ValueGroup) (hδ : ∀ B ∈ S, δ B ≠ 0) :
    ∃ t : L, B₀.valuation (t - 1) < 1 ∧ B₀.valuation t = 1 ∧
      ∀ B ∈ S, B.valuation t < δ B := by
  obtain ⟨z, hz0, hzS⟩ := exists_valuation_lt_and_forall_lt_of_sup_eq_top h0 S hS one_ne_zero
    (fun B ↦ max 1 (δ B)⁻¹)
  have h1z : B₀.valuation (1 + z) = 1 := by
    rw [B₀.valuation.map_add_eq_of_lt_left (by simpa using hz0), map_one]
  have h1z_ne : 1 + z ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, map_zero] at h1z)
  refine ⟨(1 + z)⁻¹, ?_, by rw [map_inv₀, h1z, inv_one], fun B hB ↦ ?_⟩
  · rw [show (1 + z)⁻¹ - 1 = -z / (1 + z) by field_simp [h1z_ne]; ring,
      map_div₀, Valuation.map_neg, h1z, div_one]; exact hz0
  · have hlt := hzS B hB; have h1_lt : 1 < B.valuation z := (le_max_left _ _).trans_lt hlt
    rw [map_inv₀, show B.valuation (1 + z) = B.valuation z by
      rw [add_comm]; exact Valuation.map_add_eq_of_lt_left _ (by simpa using h1_lt)]
    exact (inv_lt_comm₀ (pos_iff_ne_zero.mpr (hδ B hB)) (lt_trans zero_lt_one h1_lt)).mp
      ((le_max_right _ _).trans_lt hlt)

private theorem sum_le_finrank_of_pairwise_sup_eq_top [FiniteDimensional K L]
    (A : ValuationSubring K) (S : Finset (ValuationSubring L))
    (hS : ∀ B ∈ S, B ∈ A.extensions L) (hproper : ∀ B ∈ S, B ≠ ⊤)
    (hindep : ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → B₁.toSubring ⊔ B₂.toSubring = ⊤) :
    ∑ B ∈ S, B.ramificationIndexOver K * B.residueDegreeOver K ≤ Module.finrank K L := by
  classical
  have hpos_e : ∀ B : S, 0 < B.val.ramificationIndexOver K := fun B ↦ by
    have := (A.hasExtension_valuation_iff B.val).mpr (hS B.val B.property)
    rw [← A.ramificationIndex_eq_ramificationIndexOver B.val]; exact A.ramificationIndex_pos B.val
  have hpos_f : ∀ B : S, 0 < B.val.residueDegreeOver K := fun B ↦ by
    have := (A.hasExtension_valuation_iff B.val).mpr (hS B.val B.property)
    rw [← A.residueDegree_eq_residueDegreeOver B.val]; exact A.residueDegree_pos B.val
  choose x hx using fun B : S ↦ show ∃ x : Fin (B.val.residueDegreeOver K) → B.val,
      LinearIndependent (ResidueField (B.val.comap (algebraMap K L)))
        (fun i ↦ residue B.val (x i)) from by
    have := (B.val.comap (algebraMap K L)).finiteDimensional_residueField B.val
    let b := Module.finBasis (ResidueField (B.val.comap (algebraMap K L))) (ResidueField B.val)
    let eqF := Fin.cast (B.val.residueDegreeOver_def K)
    choose x hx using fun i ↦ residue_surjective (R := B.val) (b (eqF i))
    exact ⟨x, (funext hx) ▸ b.linearIndependent.comp eqF (Fin.cast_injective _)⟩
  choose y hy using fun B : S ↦ let _ := B.val.finiteIndex_valueGroupSubgroup (K := K)
    exists_lift_cosets (K := K) B.val (Finite.equivFinOfCardEq (n := B.val.ramificationIndexOver K)
      (by rw [ramificationIndexOver_def, Subgroup.index])).symm.injective
  let γ : ∀ B : S, B.val.ValueGroup := fun B ↦ Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos_e B⟩⟩) (fun j ↦ B.val.valuation (y B j : L))
  have hγ : ∀ B : S, γ B ≠ 0 := fun B ↦ by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos_e B⟩⟩) (fun j ↦ B.val.valuation (y B j : L))
    rw [show γ B = B.val.valuation (y B j : L) from hj]
    exact B.val.valuation.ne_zero_iff.mpr (y B j).ne_zero
  let M : ∀ (B : S) (W : ValuationSubring L), W.ValueGroup := fun B W ↦
    max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hpos_f B⟩, ⟨0, hpos_e B⟩)⟩)
      (fun p : Fin (B.val.residueDegreeOver K) × Fin (B.val.ramificationIndexOver K) ↦
        W.valuation ((x B p.1 : L) * (y B p.2 : L))))
  have hM : ∀ B W, M B W ≠ 0 := fun _ _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  choose t ht1 ht_lt using fun B : S ↦ show ∃ t : L, B.val.valuation t = 1 ∧
      ∀ B' : S, B' ≠ B → ∀ i j, B'.val.valuation (((x B i : L) * (y B j : L)) * t) < γ B' from by
    let δ : ∀ W : ValuationSubring L, W.ValueGroup := fun W ↦
      if hW : W ∈ S then γ ⟨W, hW⟩ / M B W else 1
    obtain ⟨t, _, ht1, ht_lt⟩ := exists_valuation_sub_one_lt_and_forall_lt_of_sup_eq_top
      (hproper B.val B.property) (S.erase B.val) (fun W hW ↦ ⟨hproper W (mem_of_mem_erase hW),
        hindep B.val B.property W (mem_of_mem_erase hW) (ne_of_mem_erase hW).symm⟩) δ
      (fun W hW ↦ by
        have hWS := mem_of_mem_erase hW; simp only [δ, dite_eq_left hWS]
        exact div_ne_zero (hγ ⟨W, hWS⟩) (hM B W))
    refine ⟨t, ht1, fun B' hne i j ↦ ?_⟩
    have hlt := ht_lt B'.val (mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), B'.property⟩)
    simp only [δ, dite_eq_left B'.property] at hlt; rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ((Finset.le_sup' (f := fun p : Fin _ × Fin _ ↦
      B'.val.valuation ((x B p.1 : L) * (y B p.2 : L))) (mem_univ (i, j))).trans
      (le_max_right _ _)) zero_le).trans_lt
      ((mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.mpr (hM B B'.val))).trans_eq
        (mul_div_cancel₀ _ (hM B B'.val)))
  let ι := Σ B : S, Fin (B.val.residueDegreeOver K) × Fin (B.val.ramificationIndexOver K)
  let z : ι → L := fun p ↦ ((x p.1 p.2.1 : L) * (y p.1 p.2.2 : L)) * t p.1
  have hli : LinearIndependent K z := by
    rw [Fintype.linearIndependent_iff]; intro c hsum; by_contra hne; push Not at hne
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨q₀, -, hcq₀, hdiv⟩ := A.exists_ne_zero_and_div_mem ⟨p₀, mem_univ p₀, hp₀⟩
    let d : ι → K := fun p ↦ c p / c q₀
    have hsum_d : ∑ p : ι, d p • z p = 0 := by
      have := congrArg ((c q₀)⁻¹ • ·) hsum
      simp only [smul_zero, Finset.smul_sum, smul_smul] at this
      simpa only [d, div_eq_inv_mul] using this
    let B₀ : S := q₀.1; let SB : S → L := fun B ↦ ∑ p : Fin _ × Fin _, d ⟨B, p⟩ • z ⟨B, p⟩
    have hge : γ B₀ ≤ B₀.val.valuation (SB B₀) := by
      have hSB : SB B₀ = (∑ j, (∑ i, d ⟨B₀, (i, j)⟩ • (x B₀ i : L)) * (y B₀ j : L)) * t B₀ := by
        simp only [SB, z]; rw [Fintype.sum_prod_type_right, Finset.sum_mul]
        exact sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact sum_congr rfl fun _ _ ↦ by simp [Algebra.smul_def]; ring
      rw [hSB, map_mul, ht1 B₀, mul_one]
      have hd1 : d ⟨B₀, (q₀.2.1, q₀.2.2)⟩ = 1 := div_self hcq₀
      have hg := valuation_prod_sum_ge (B := B₀.val) (hx B₀) (hy B₀) (c := fun i j ↦ d ⟨B₀, (i, j)⟩)
        (mem_univ q₀.2.1) (mem_univ q₀.2.2) (by rw [hd1]; exact one_ne_zero)
      rw [hd1, map_one, map_one, one_mul] at hg; exact (Finset.inf'_le _ (mem_univ q₀.2.2)).trans hg
    have hlt : B₀.val.valuation (∑ B ∈ Finset.univ.erase B₀, SB B) < γ B₀ :=
      Valuation.map_sum_lt _ (hγ B₀) fun B hB ↦ Valuation.map_sum_lt _ (hγ B₀) fun p _ ↦ by
        rw [Algebra.smul_def, map_mul]
        have hdp : B₀.val.valuation (algebraMap K L (d ⟨B, p⟩)) ≤ 1 := by
          rw [B₀.val.valuation_le_one_iff, ← mem_comap, hS B₀.val B₀.property]; exact hdiv ⟨B, p⟩
              (mem_univ _)
        exact (mul_le_of_le_one_left' hdp).trans_lt (ht_lt B B₀ (ne_of_mem_erase hB).symm p.1 p.2)
    have hv0 := B₀.val.valuation.map_add_eq_of_lt_left (hlt.trans_le hge)
    rw [Finset.add_sum_erase _ _ (mem_univ B₀),
      (Fintype.sum_sigma (fun p : ι ↦ d p • z p)).symm.trans hsum_d, map_zero] at hv0
    exact hγ B₀ (le_antisymm (hge.trans_eq hv0.symm) zero_le)
  have hcard := hli.fintype_card_le_finrank
  simp only [ι, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at hcard
  rwa [show ∑ B : S, B.val.residueDegreeOver K * B.val.ramificationIndexOver K =
      ∑ B ∈ S, B.ramificationIndexOver K * B.residueDegreeOver K by
    rw [Finset.sum_coe_sort S (fun B ↦ B.residueDegreeOver K * B.ramificationIndexOver K)]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _] at hcard

/-- Localization of `B` at `(B.comap (algebraMap K L)) ∩ Vˣ` for a coarsening `V` in `K`. -/
def coarsenOver (V : ValuationSubring K) (B : ValuationSubring L) : ValuationSubring L where
  carrier := {y : L | ∃ s : K, algebraMap K L s ∈ B ∧ s ≠ 0 ∧ s⁻¹ ∈ V ∧ algebraMap K L s * y ∈ B}
  zero_mem' := ⟨1, by simp, one_ne_zero, by simp, by simp⟩
  one_mem' := ⟨1, by simp, one_ne_zero, by simp, by simp⟩
  neg_mem' := fun ⟨s, h1, h2, h3, h4⟩ ↦ ⟨s, h1, h2, h3, by rw [mul_neg]; exact B.neg_mem _ h4⟩
  add_mem' := fun ⟨s₁, h1s, h10, h1V, h1B⟩ ⟨s₂, h2s, h20, h2V, h2B⟩ ↦
    ⟨s₁ * s₂, by rw [map_mul]; exact B.mul_mem _ _ h1s h2s, mul_ne_zero h10 h20,
      by rw [mul_inv]; exact V.mul_mem _ _ h1V h2V, by
        rw [map_mul, mul_add]
        exact B.add_mem _ _ (by rw [mul_right_comm]; exact B.mul_mem _ _ h1B h2s)
          (by rw [mul_assoc]; exact B.mul_mem _ _ h1s h2B)⟩
  mul_mem' := fun ⟨s₁, h1s, h10, h1V, h1B⟩ ⟨s₂, h2s, h20, h2V, h2B⟩ ↦
    ⟨s₁ * s₂, by rw [map_mul]; exact B.mul_mem _ _ h1s h2s, mul_ne_zero h10 h20,
      by rw [mul_inv]; exact V.mul_mem _ _ h1V h2V,
      by rw [map_mul, mul_mul_mul_comm]; exact B.mul_mem _ _ h1B h2B⟩
  mem_or_inv_mem' y := (B.mem_or_inv_mem y).imp
    (fun hy ↦ ⟨1, by simp, one_ne_zero, by simp, by simpa using hy⟩)
    (fun hy ↦ ⟨1, by simp, one_ne_zero, by simp, by simpa using hy⟩)

theorem le_coarsenOver (V : ValuationSubring K) (B : ValuationSubring L) : B ≤ coarsenOver V B :=
  fun _ hy ↦ ⟨1, by simp, one_ne_zero, by simp, by simpa using hy⟩

theorem comap_coarsenOver {V : ValuationSubring K} {B : ValuationSubring L}
    (hBV : B.comap (algebraMap K L) ≤ V) : (coarsenOver V B).comap (algebraMap K L) = V := by
  ext x; constructor
  · rintro ⟨s, _, hs0, hsinv, hsx⟩; rw [← map_mul] at hsx
    exact (show s⁻¹ * (s * x) = x by field_simp [hs0]) ▸
      V.mul_mem _ _ hsinv (hBV (mem_comap.mpr hsx))
  · intro hxV; rcases (B.comap (algebraMap K L)).mem_or_inv_mem x with hx | hinv
    · exact le_coarsenOver V B hx
    · by_cases hx0 : x = 0
      · subst hx0; exact ((coarsenOver V B).comap (algebraMap K L)).zero_mem
      · exact ⟨x⁻¹, hinv, inv_ne_zero hx0, by simpa using hxV,
          by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]; exact B.one_mem⟩

theorem eq_coarsenOver_of_le_of_comap_eq [Algebra.IsAlgebraic K L] {V : ValuationSubring K}
    {B W : ValuationSubring L} (hBV : B.comap (algebraMap K L) ≤ V) (hBW : B ≤ W)
    (hW : W.comap (algebraMap K L) = V) : W = coarsenOver V B := by
  refine (eq_of_le_of_comap_eq (K := K) ?_ ((comap_coarsenOver hBV).trans hW.symm)).symm
  rintro y ⟨s, _, hs0, hsinv, hsy⟩
  have hsL := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hs0
  have hinvW : (algebraMap K L s)⁻¹ ∈ W := by rw [← map_inv₀]; exact mem_comap.mp (hW.symm ▸ hsinv)
  exact (show (algebraMap K L s)⁻¹ * (algebraMap K L s * y) = y by field_simp [hsL]) ▸
    W.mul_mem _ _ hinvW (hBW hsy)

theorem comap_mapResidue_eq {B W : ValuationSubring L} (hBW : B ≤ W) :
    (W.mapResidue B hBW).comap
        (algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W)) =
      (W.comap (algebraMap K L)).mapResidue (B.comap (algebraMap K L))
        (fun _ hx ↦ mem_comap.mpr (hBW (mem_comap.mp hx))) := by
  ext r; obtain ⟨a, rfl⟩ := residue_surjective r
  rw [mem_comap, ResidueField.algebraMap_residue, mem_mapResidue_iff, mem_mapResidue_iff]
  refine ⟨fun ⟨w, hw, hwB⟩ ↦ ?_, fun ⟨a', ha', ha'B⟩ ↦ ⟨algebraMap _ W a',
    by rw [← ResidueField.algebraMap_residue, ha', ResidueField.algebraMap_residue], ha'B⟩⟩
  have hm : algebraMap K L (a : K) ∈ W.comapResidue (W.mapResidue B hBW) :=
    (W.mem_comapResidue_iff).mpr ⟨(algebraMap _ W a).property,
        (W.mem_mapResidue_iff).mpr ⟨w, hw, hwB⟩⟩
  rw [W.comapResidue_mapResidue B hBW] at hm; exact ⟨a, rfl, hm⟩

/-- Multiplicativity of residue degrees along a refinement `B ≤ W`. -/
theorem residueDegreeOver_mapResidue_eq {B W : ValuationSubring L} (hBW : B ≤ W) :
    (W.mapResidue B hBW).residueDegreeOver (ResidueField (W.comap (algebraMap K L))) =
      B.residueDegreeOver K := by
  let V := W.comap (algebraMap K L)
  have haux : ∀ (Bbar : ValuationSubring (ResidueField W)),
      Bbar.residueDegreeOver (ResidueField V) = (W.comapResidue Bbar).residueDegreeOver K := by
    intro Bbar; let Abar := Bbar.comap (algebraMap (ResidueField V) (ResidueField W))
    have hcomap : (W.comapResidue Bbar).comap (algebraMap K L) = V.comapResidue Abar := by
      ext x; rw [mem_comap, mem_comapResidue_iff, mem_comapResidue_iff]; exact Iff.rfl
    have : (V.comapResidue Abar).valuation.HasExtension (W.comapResidue Bbar).valuation :=
      ((V.comapResidue Abar).hasExtension_valuation_iff _).mpr hcomap
    have hcomm : (algebraMap (ResidueField Abar) (ResidueField Bbar)).comp
        (V.residueFieldComapResidueEquiv Abar).toRingHom =
        (W.residueFieldComapResidueEquiv Bbar).toRingHom.comp
          (algebraMap (ResidueField (V.comapResidue Abar))
            (ResidueField (W.comapResidue Bbar))) := RingHom.ext fun r ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective r
      change algebraMap _ _ (V.residueFieldComapResidueEquiv Abar (residue _ a)) =
        W.residueFieldComapResidueEquiv Bbar (residue _ (algebraMap _ _ a))
      rw [V.residueFieldComapResidueEquiv_residue, W.residueFieldComapResidueEquiv_residue,
        ResidueField.algebraMap_residue]; refine congrArg (residue Bbar) (Subtype.ext ?_)
      change algebraMap _ _ (V.comapResidueToSubring Abar a : ResidueField V) =
        (W.comapResidueToSubring Bbar (algebraMap _ _ a) : ResidueField W)
      rw [V.coe_comapResidueToSubring_apply, W.coe_comapResidueToSubring_apply]
      exact ResidueField.algebraMap_residue _
    rw [residueDegreeOver_def, ← Algebra.finrank_eq_of_equiv_equiv
      (V.residueFieldComapResidueEquiv Abar) (W.residueFieldComapResidueEquiv Bbar) hcomm,
      ← residueDegree_def, residueDegree_eq_residueDegreeOver]
  simpa only [W.comapResidue_mapResidue B hBW] using haux (W.mapResidue B hBW)

/-- Multiplicativity of ramification indices along a refinement `B ≤ W`. -/
theorem ramificationIndexOver_eq_mul_mapResidue {B W : ValuationSubring L} (hBW : B ≤ W) :
    B.ramificationIndexOver K = W.ramificationIndexOver K *
        (W.mapResidue B hBW).ramificationIndexOver (ResidueField (W.comap (algebraMap K L))) := by
  let V := W.comap (algebraMap K L)
  have haux : ∀ (Bbar : ValuationSubring (ResidueField W)),
      (W.comapResidue Bbar).ramificationIndexOver K =
        W.ramificationIndexOver K * Bbar.ramificationIndexOver (ResidueField V) := fun Bbar ↦ by
    let C := W.comapResidue Bbar; have hleC : C ≤ W := W.comapResidue_le Bbar
    let φ : C.ValueGroupˣ →* W.ValueGroupˣ := Units.map (C.mapOfLE W hleC).toMonoidHom
    let emb : Bbar.ValueGroupˣ →* C.ValueGroupˣ := (W.valueGroupConvexEmbedding Bbar).toMonoidHom
    rw [ramificationIndexOver_def, ramificationIndexOver_def, ramificationIndexOver_def,
      ← Subgroup.relIndex_mul_index (le_sup_left : C.valueGroupSubgroup K ≤ _ ⊔ φ.ker),
      Subgroup.relIndex_sup_left, ← Subgroup.comap_map_eq,
      Subgroup.index_comap_of_surjective _ (unitsMap_mapOfLE_surjective hleC), mul_comm]
    congr 1
    · congr 1; ext g; rw [Subgroup.mem_map, mem_valueGroupSubgroup_iff]
      refine ⟨fun ⟨u, hu, hgu⟩ ↦ ?_, fun ⟨k, hk, heq⟩ ↦ ?_⟩
      · obtain ⟨k, hk, heq⟩ := (mem_valueGroupSubgroup_iff C).mp hu
        exact ⟨k, hk, by rw [← hgu]; change W.valuation _ = C.mapOfLE W hleC u
                         rw [← heq, C.mapOfLE_valuation_apply W hleC]⟩
      · exact ⟨Units.mk0 (C.valuation (algebraMap K L k))
          (C.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hk)),
          (mem_valueGroupSubgroup_iff C).mpr ⟨k, hk, rfl⟩, Units.ext (by
            change C.mapOfLE W hleC (C.valuation (algebraMap K L k)) = g
            rw [C.mapOfLE_valuation_apply W hleC, heq])⟩
    · rw [← W.range_valueGroupConvexEmbedding_eq_ker Bbar,
        ← Subgroup.index_comap (H := C.valueGroupSubgroup K) emb]
      have hlift : ∀ (uV : Vˣ) (δ : Bbar.ValueGroupˣ), (δ : Bbar.ValueGroup) = Bbar.valuation
          (algebraMap (ResidueField V) (ResidueField W) (residue V (uV : V))) →
          (emb δ : C.ValueGroup) = C.valuation (algebraMap K L ((uV : V) : K)) := fun uV δ hδ ↦ by
        let uW : Wˣ := (uV.isUnit.map (algebraMap V W)).unit
        have hδ' : δ = Units.mk0 (Bbar.valuation (residue W (uW : W)))
            (Bbar.valuation.ne_zero_iff.mpr ((residue_ne_zero_iff_isUnit _).mpr uW.isUnit)) :=
          Units.ext (hδ.trans (by rw [ResidueField.algebraMap_residue]; rfl))
        rw [hδ']; dsimp only [emb]
        rw [show ((W.valueGroupConvexEmbedding Bbar).toMonoidHom _ : C.ValueGroupˣ) =
          (W.valueGroupUnitsEquivConvexSubgroup Bbar _ : C.ValueGroupˣ) from
            W.valueGroupConvexEmbedding_apply Bbar _]
        exact W.valueGroupUnitsEquivConvexSubgroup_apply_unit Bbar uW
      congr 1; ext δ
      rw [Subgroup.mem_comap, mem_valueGroupSubgroup_iff, mem_valueGroupSubgroup_iff]
      refine ⟨fun ⟨k, _, hval⟩ ↦ ?_, fun ⟨r, hr0, hr⟩ ↦ ?_⟩
      · have hWk : W.valuation (algebraMap K L k) = 1 := by
          have hker : emb δ ∈ φ.ker := (W.range_valueGroupConvexEmbedding_eq_ker Bbar) ▸ ⟨δ, rfl⟩
          have h1 : C.mapOfLE W hleC (emb δ : C.ValueGroup) = 1 :=
            congrArg Units.val (MonoidHom.mem_ker.mp hker)
          rwa [← hval, C.mapOfLE_valuation_apply W hleC] at h1
        have hVk : V.valuation k = 1 :=
          (Valuation.HasExtension.val_map_eq_one_iff V.valuation W.valuation k).mp hWk
        let uV : Vˣ := ((V.valuation_eq_one_iff
          ⟨k, (V.valuation_le_one_iff k).mp hVk.le⟩).mpr hVk).unit
        let δ' : Bbar.ValueGroupˣ := Units.mk0
          (Bbar.valuation (algebraMap (ResidueField V) (ResidueField W) (residue V (uV : V))))
          (Bbar.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap _ _).injective).mpr
            ((residue_ne_zero_iff_isUnit (uV : V)).mpr uV.isUnit)))
        have hδeq : δ' = δ := W.valueGroupConvexEmbedding_injective Bbar
          (Units.ext ((hlift uV δ' rfl).trans hval))
        exact ⟨residue V (uV : V), (residue_ne_zero_iff_isUnit (uV : V)).mpr uV.isUnit,
          by rw [← hδeq]; rfl⟩
      · obtain ⟨uK, huK⟩ := V.surjective_unitGroupToResidueFieldUnits (Units.mk0 r hr0)
        let uV : Vˣ := V.unitGroupMulEquiv uK
        have hresV : residue V (uV : V) = r := by
          change Ideal.Quotient.mk _ (uV : V) = (Units.mk0 r hr0 : ResidueField V)
          rw [← V.coe_unitGroupToResidueFieldUnits_apply, huK]
        exact ⟨((uV : V) : K), fun h0 ↦ uV.ne_zero (Subtype.ext h0),
          (hlift uV δ (by rw [hresV, hr])).symm⟩
  simpa only [W.comapResidue_mapResidue B hBW] using haux (W.mapResidue B hBW)

private def supFinset (S : Finset (ValuationSubring L)) (hS : S.Nonempty) : ValuationSubring L where
  toSubring := S.sup ValuationSubring.toSubring
  mem_or_inv_mem' x := let ⟨B₀, hB₀⟩ := hS
    (B₀.mem_or_inv_mem x).imp (fun h ↦ (Finset.le_sup (f := ValuationSubring.toSubring) hB₀) h)
      (fun h ↦ (Finset.le_sup (f := ValuationSubring.toSubring) hB₀) h)

private theorem le_supFinset {S : Finset (ValuationSubring L)} {hS : S.Nonempty}
    {B : ValuationSubring L} (hB : B ∈ S) : B ≤ supFinset S hS :=
  Finset.le_sup (f := ValuationSubring.toSubring) hB

private theorem mapResidue_eq_of_eq {F : Type*} [Field F] {U B₁ B₂ : ValuationSubring F}
    (h : B₁ = B₂) (h₁ : B₁ ≤ U) (h₂ : B₂ ≤ U) : U.mapResidue B₁ h₁ = U.mapResidue B₂ h₂ := by
  subst h; rfl

private theorem lift_residue_finset {A : ValuationSubring K} {U : ValuationSubring L}
    (fib : Finset (ValuationSubring L)) (hfib : ∀ B ∈ fib, B ∈ A.extensions L)
    (hleU : ∀ B ∈ fib, B ≤ U) (hAU : A ≤ U.comap (algebraMap K L))
    (mapFn : ValuationSubring L → ValuationSubring (ResidueField U))
    (hfn : ∀ B, (hB : B ≤ U) → mapFn B = U.mapResidue B hB)
    [DecidableEq (ValuationSubring (ResidueField U))] :
    Set.InjOn mapFn fib ∧ (∀ Bbar ∈ fib.image mapFn,
      Bbar ∈ ((U.comap (algebraMap K L)).mapResidue A hAU).extensions (ResidueField U)) ∧
      ∑ B ∈ fib, B.ramificationIndexOver K * B.residueDegreeOver K = U.ramificationIndexOver K *
        ∑ Bbar ∈ fib.image mapFn,
          Bbar.ramificationIndexOver (ResidueField (U.comap (algebraMap K L))) *
            Bbar.residueDegreeOver (ResidueField (U.comap (algebraMap K L))) := by
  have hinj : Set.InjOn mapFn fib := fun B₁ h₁ B₂ h₂ heq ↦ by
    rw [hfn B₁ (hleU B₁ h₁), hfn B₂ (hleU B₂ h₂)] at heq
    have := congrArg U.comapResidue heq
    rwa [U.comapResidue_mapResidue, U.comapResidue_mapResidue] at this
  refine ⟨hinj, fun Bbar hBbar ↦ ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.mp hBbar
    rw [hfn B (hleU B hB), mem_extensions_iff, comap_mapResidue_eq (hleU B hB)]
    exact mapResidue_eq_of_eq (hfib B hB) _ hAU
  · rw [Finset.sum_image hinj, Finset.mul_sum]
    exact sum_congr rfl fun B hB ↦ by
      rw [hfn B (hleU B hB), ramificationIndexOver_eq_mul_mapResidue (hleU B hB),
        ← residueDegreeOver_mapResidue_eq (hleU B hB), mul_assoc]

private theorem exists_ne_in_finset {α : Type*} {s : Finset α} (hs : 1 < s.card) (a : α) :
    ∃ b ∈ s, b ≠ a := let ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
  (eq_or_ne x a).elim (fun h ↦ ⟨y, hy, h ▸ hxy.symm⟩) (fun h ↦ ⟨x, hx, h⟩)

private theorem fundamental_inequality_spanning [FiniteDimensional K L] {n : ℕ} (hn : 1 < n)
    (ih : ∀ m < n, ∀ {K' : Type u} {L' : Type v} [Field K'] [Field L'] [Algebra K' L']
      [FiniteDimensional K' L'] (A' : ValuationSubring K') (S' : Finset (ValuationSubring L')),
      S'.card = m → (∀ B ∈ S', B ∈ A'.extensions L') →
      ∑ B ∈ S', B.ramificationIndexOver K' * B.residueDegreeOver K' ≤ Module.finrank K' L')
    (A : ValuationSubring K) (S : Finset (ValuationSubring L)) (hSne : S.Nonempty)
    (hcard : S.card = n) (hS : ∀ B ∈ S, B ∈ A.extensions L) (htop : supFinset S hSne = ⊤) :
    ∑ B ∈ S, B.ramificationIndexOver K * B.residueDegreeOver K ≤ Module.finrank K L := by
  classical
  have hproper : ∀ B ∈ S, B ≠ ⊤ := fun B hB hBtop ↦ by
    have hAtop : A = ⊤ := by
      have := hS B hB; rw [mem_extensions_iff, hBtop] at this; rw [← this]; ext x; simp
    obtain ⟨B', hB', hne⟩ := exists_ne_in_finset (by omega : 1 < S.card) B
    exact hne ((eq_of_le_of_comap_eq (K := K) B'.le_top
      (by rw [hS B' hB', hAtop]; ext x; simp)).trans hBtop.symm)
  by_cases hindep : ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → B₁.toSubring ⊔ B₂.toSubring = ⊤
  · exact sum_le_finrank_of_pairwise_sup_eq_top A S hS hproper hindep
  push Not at hindep; obtain ⟨B₁, hB₁, B₂, hB₂, hBne, hsup_ne⟩ := hindep
  let W : ValuationSubring L :=
    { toSubring := B₁.toSubring ⊔ B₂.toSubring
      mem_or_inv_mem' := fun x ↦ (B₁.mem_or_inv_mem x).imp
        (fun h ↦ (le_sup_left : B₁.toSubring ≤ _) h) (fun h ↦ (le_sup_left : B₁.toSubring ≤ _) h) }
  let V : ValuationSubring K := W.comap (algebraMap K L)
  have hAV : A ≤ V := fun _ hx ↦
    (le_sup_left : B₁.toSubring ≤ _) (mem_comap.mp ((hS B₁ hB₁).symm ▸ hx))
  let T := S.image (coarsenOver V)
  have hT_ext : ∀ U ∈ T, U ∈ V.extensions L := fun U hU ↦
    let ⟨B, hB, hBU⟩ := mem_image.mp hU; hBU ▸ comap_coarsenOver (hS B hB ▸ hAV)
  have hW1 : coarsenOver V B₁ = W :=
    (eq_coarsenOver_of_le_of_comap_eq (hS B₁ hB₁ ▸ hAV) (le_sup_left : B₁.toSubring ≤ _) rfl).symm
  have hW2 : coarsenOver V B₂ = W :=
    (eq_coarsenOver_of_le_of_comap_eq (hS B₂ hB₂ ▸ hAV) (le_sup_right : B₂.toSubring ≤ _) rfl).symm
  have hT_lt : T.card < n := by
    have heq : T = (S.erase B₂).image (coarsenOver V) := by
      ext U; simp only [T, mem_image, mem_erase]
      refine ⟨fun ⟨B, hB, hBU⟩ ↦ ?_, fun ⟨B, ⟨_, hB⟩, hBU⟩ ↦ ⟨B, hB, hBU⟩⟩
      exact (eq_or_ne B B₂).elim (fun h ↦ ⟨B₁, ⟨hBne, hB₁⟩, hW1.trans (hW2.symm.trans (h ▸ hBU))⟩)
        (fun h ↦ ⟨B, ⟨h, hB⟩, hBU⟩)
    rw [heq]; exact Finset.card_image_le.trans_lt (by rw [Finset.card_erase_of_mem hB₂]; omega)
  have hT_gt1 : 1 < T.card := by
    by_contra! hle1; have hW_mem : W ∈ T := mem_image.mpr ⟨B₁, hB₁, hW1⟩
    obtain ⟨U, hU⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr ⟨W, hW_mem⟩))
    have hT_eq : T = {W} := by rw [hU] at hW_mem; rw [hU, mem_singleton.mp hW_mem]
    have hleW : supFinset S hSne ≤ W :=
      Finset.sup_le (f := ValuationSubring.toSubring) fun B hB ↦ by
        have hm : coarsenOver V B = W := mem_singleton.mp
          (hT_eq ▸ (show coarsenOver V B ∈ T from Finset.mem_image_of_mem _ hB))
        rw [← hm]; exact le_coarsenOver V B
    rw [htop, top_le_iff] at hleW; exact hsup_ne (congrArg ValuationSubring.toSubring hleW)
  have hfib : ∀ U ∈ T, ∑ B ∈ S.filter (fun B ↦ coarsenOver V B = U),
      B.ramificationIndexOver K * B.residueDegreeOver K ≤
        U.ramificationIndexOver K * U.residueDegreeOver K := fun U hU ↦ by
    let fib := S.filter (fun B ↦ coarsenOver V B = U)
    have hfib_lt : fib.card < n := by
      obtain ⟨U', hU', hUU'⟩ := exists_ne_in_finset hT_gt1 U
      obtain ⟨B', hB', hB'U'⟩ := mem_image.mp hU'
      refine hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ hUU' (hB'U'.symm.trans
          (mem_filter.mp (heq ▸ hB' : B' ∈ fib)).2)⟩)
    have := (U.comap (algebraMap K L)).finiteDimensional_residueField U
    obtain ⟨hinj, hext, hsum_eq⟩ := lift_residue_finset fib
      (fun B hB ↦ hS B (mem_filter.mp hB).1) (fun B hB ↦ (mem_filter.mp hB).2 ▸ le_coarsenOver V B)
      ((hT_ext U hU) ▸ hAV) (fun B ↦ if hB : B ≤ U then U.mapResidue B hB else ⊤)
      (fun _ hB ↦ dite_eq_left hB)
    rw [hsum_eq]
    exact Nat.mul_le_mul_left _ (ih _ ((card_image_of_injOn hinj).trans_lt hfib_lt) _ _ rfl hext)
  calc ∑ B ∈ S, B.ramificationIndexOver K * B.residueDegreeOver K
      = ∑ U ∈ T, ∑ B ∈ S.filter (fun B ↦ coarsenOver V B = U),
          B.ramificationIndexOver K * B.residueDegreeOver K :=
        (Finset.sum_fiberwise_of_maps_to (fun _ hB ↦ Finset.mem_image_of_mem _ hB) _).symm
    _ ≤ ∑ U ∈ T, U.ramificationIndexOver K * U.residueDegreeOver K := Finset.sum_le_sum hfib
    _ ≤ Module.finrank K L := ih T.card hT_lt V T rfl hT_ext

private theorem fundamental_inequality_aux :
    ∀ n : ℕ, ∀ {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
      [FiniteDimensional K L] (A : ValuationSubring K) (S : Finset (ValuationSubring L)),
      S.card = n → (∀ B ∈ S, B ∈ A.extensions L) →
      ∑ B ∈ S, B.ramificationIndexOver K * B.residueDegreeOver K ≤ Module.finrank K L := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K L _ _ _ _ A S hcard hS; classical
    by_cases h0 : n = 0
    · subst h0; rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]; exact Nat.zero_le _
    by_cases h1 : n = 1
    · subst h1; obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hcard; rw [Finset.sum_singleton]
      have := (A.hasExtension_valuation_iff B).mpr (hS B (Finset.mem_singleton_self B))
      rw [← A.ramificationIndex_eq_ramificationIndexOver B,
        ← A.residueDegree_eq_residueDegreeOver B]
      exact A.ramificationIndex_mul_residueDegree_le_finrank B
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let W₀ := supFinset S hSne; let V₀ := W₀.comap (algebraMap K L)
    have hAV₀ : A ≤ V₀ := let ⟨B₀, hB₀⟩ := hSne
      fun _ hx ↦ le_supFinset hB₀ (mem_comap.mp ((hS B₀ hB₀).symm ▸ hx))
    have := V₀.finiteDimensional_residueField W₀
    let mapFn : ValuationSubring L → ValuationSubring (ResidueField W₀) :=
      fun B ↦ if hB : B ≤ W₀ then W₀.mapResidue B hB else ⊤
    obtain ⟨hinj, hSbar_ext, hsum_eq⟩ := lift_residue_finset S hS (fun _ hB ↦ le_supFinset hB)
      hAV₀ mapFn (fun _ hB ↦ dite_eq_left hB)
    let Sbar := S.image mapFn; have hSbar_ne : Sbar.Nonempty := hSne.image mapFn
    have hSbar_top : supFinset Sbar hSbar_ne = ⊤ := by
      ext r; simp only [mem_top, iff_true]
      have hle_sup : W₀ ≤ W₀.comapResidue (supFinset Sbar hSbar_ne) :=
        Finset.sup_le (f := ValuationSubring.toSubring) fun B hB ↦ by
          have hle := W₀.comapResidue_mono (le_supFinset (hS := hSbar_ne)
            (mem_image.mpr ⟨B, hB, dite_eq_left (le_supFinset hB)⟩))
          rwa [W₀.comapResidue_mapResidue] at hle
      obtain ⟨w, rfl⟩ := residue_surjective (R := W₀) r
      exact ((W₀.mem_comapResidue_iff).mp (hle_sup w.property)).2
    have hspan := fundamental_inequality_spanning (by omega) ih (V₀.mapResidue A hAV₀) Sbar
      hSbar_ne ((card_image_of_injOn hinj).trans hcard) hSbar_ext hSbar_top
    rw [hsum_eq]
    exact (Nat.mul_le_mul_left _ hspan).trans <| by
      rw [← V₀.ramificationIndex_eq_ramificationIndexOver W₀, ← V₀.residueDegree_def W₀]
      exact V₀.ramificationIndex_mul_residueDegree_le_finrank W₀

/-- **Arbitrary-rank fundamental inequality (Finset form, base-free indices).** -/
theorem sum_ramificationIndexOver_mul_residueDegreeOver_le_finrank [FiniteDimensional K L]
    (A : ValuationSubring K) (s : Finset (ValuationSubring L))
    (hs : ∀ B ∈ s, B ∈ A.extensions L) :
    ∑ B ∈ s, B.ramificationIndexOver K * B.residueDegreeOver K ≤ Module.finrank K L :=
  fundamental_inequality_aux s.card A s rfl hs

/-- **Arbitrary-rank fundamental inequality (Finset of extensions).** -/
theorem sum_ramificationIndex_mul_residueDegree_le_finrank [FiniteDimensional K L]
    (A : ValuationSubring K) (s : Finset (A.extensions L)) :
    ∑ B ∈ s, A.ramificationIndex B.val * A.residueDegree B.val ≤ Module.finrank K L := by
  classical
  calc ∑ B ∈ s, A.ramificationIndex B.val * A.residueDegree B.val
      = ∑ B ∈ s, B.val.ramificationIndexOver K * B.val.residueDegreeOver K :=
          sum_congr rfl fun B _ ↦ by
          rw [A.ramificationIndex_eq_ramificationIndexOver B.val,
            A.residueDegree_eq_residueDegreeOver B.val]
    _ = ∑ B ∈ s.image Subtype.val, B.ramificationIndexOver K * B.residueDegreeOver K :=
        (Finset.sum_image (f := fun B : ValuationSubring L ↦
          B.ramificationIndexOver K * B.residueDegreeOver K) fun _ _ _ _ h ↦ Subtype.ext h).symm
    _ ≤ Module.finrank K L := sum_ramificationIndexOver_mul_residueDegreeOver_le_finrank A _
        fun _ hB ↦ let ⟨B', _, h⟩ := mem_image.mp hB; h ▸ B'.property

/-- **Arbitrary-rank fundamental inequality (`Fintype` form over all extensions).** -/
theorem fintype_sum_ramificationIndex_mul_residueDegree_le_finrank [FiniteDimensional K L]
    (A : ValuationSubring K) [Fintype (A.extensions L)] :
    ∑ B : A.extensions L, A.ramificationIndex B.val * A.residueDegree B.val ≤ Module.finrank K L :=
  sum_ramificationIndex_mul_residueDegree_le_finrank A Finset.univ

/-- **Arbitrary-rank fundamental inequality (`Set.Finite.toFinset` form over all extensions).** -/
theorem toFinset_sum_ramificationIndex_mul_residueDegree_le_finrank [FiniteDimensional K L]
    (A : ValuationSubring K) :
    ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
      B.ramificationIndexOver K * B.residueDegreeOver K ≤ Module.finrank K L :=
  sum_ramificationIndexOver_mul_residueDegreeOver_le_finrank A _
    fun _ hB ↦ (A.finite_extensions (L := L)).mem_toFinset.mp hB
end ArbitraryRankFundamentalInequality

/-! ### 5. Concrete Non-Vacuity Witnesses over `ℚ` -/

section Witnesses
private theorem finrank_adjoinRoot_six :
    have : Fact (Irreducible (X ^ 2 - C 6 : ℚ[X])) := ⟨irreducible_X_sq_sub_six_rat⟩
    Module.finrank ℚ (AdjoinRoot (X ^ 2 - C 6 : ℚ[X])) = 2 := by
  intro _; rw [(AdjoinRoot.powerBasis irreducible_X_sq_sub_six_rat.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]; compute_degree!

/-- Immediate extension witness over `ℚ`: `⊤` on `ℚ / ℚ` has `e = 1` and `f = 1`. -/
theorem isImmediateExtension_top_rat :
    have : (⊤ : ValuationSubring ℚ).valuation.HasExtension (⊤ : ValuationSubring ℚ).valuation :=
      ((⊤ : ValuationSubring ℚ).hasExtension_valuation_iff _).mpr (by ext x; simp)
    (⊤ : ValuationSubring ℚ).IsImmediateExtension (⊤ : ValuationSubring ℚ) := by
  intro _; let T : ValuationSubring ℚ := ⊤
  have hle := T.ramificationIndex_mul_residueDegree_le_finrank T; rw [Module.finrank_self] at hle
  have he := T.one_le_ramificationIndex T; have hf := T.one_le_residueDegree T
  exact ⟨by nlinarith, by nlinarith⟩

/-- Non-immediate witness over `ℚ`: `⊤` on `AdjoinRoot (X ^ 2 - C 6 : ℚ[X]) / ℚ` has `f = 2`. -/
theorem not_isImmediateExtension_top_rat_adjoinRoot :
    let L := AdjoinRoot (X ^ 2 - C 6 : ℚ[X])
    have : Fact (Irreducible (X ^ 2 - C 6 : ℚ[X])) := ⟨irreducible_X_sq_sub_six_rat⟩
    have : (⊤ : ValuationSubring ℚ).valuation.HasExtension (⊤ : ValuationSubring L).valuation :=
      ((⊤ : ValuationSubring ℚ).hasExtension_valuation_iff ⊤).mpr (by ext x; simp)
    ¬ (⊤ : ValuationSubring ℚ).IsImmediateExtension (⊤ : ValuationSubring L) := by
  intro L _ _ ⟨_, hf1⟩
  let toRes : ∀ (F : Type) [Field F], F ≃+* ResidueField (⊤ : ValuationSubring F) := fun F _ ↦
    RingEquiv.ofBijective ((residue (⊤ : ValuationSubring F)).comp
      { toFun := fun x ↦ ⟨x, trivial⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
      ⟨RingHom.injective _, fun r ↦ let ⟨⟨x, _⟩, hx⟩ := residue_surjective r; ⟨x, hx⟩⟩
  have heq : Module.finrank (ResidueField (⊤ : ValuationSubring ℚ))
      (ResidueField (⊤ : ValuationSubring L)) = 2 := by
    rw [← Algebra.finrank_eq_of_equiv_equiv (toRes ℚ) (toRes L) (RingHom.ext fun _ ↦ rfl)]
    exact finrank_adjoinRoot_six
  rw [residueDegree_def] at hf1; omega

/-- Splitting witness over `ℚ`: `ratFiveValuationSubring` has `2` extensions in `ℚ(√6)`. -/
theorem extensionCount_ratFiveValuationSubring_eq_two :
    let L := AdjoinRoot (X ^ 2 - C 6 : ℚ[X])
    have : Fact (Irreducible (X ^ 2 - C 6 : ℚ[X])) := ⟨irreducible_X_sq_sub_six_rat⟩
    ratFiveValuationSubring.extensionCount L = 2 := by
  classical
  intro L _
  have : FiniteDimensional ℚ L :=
    (AdjoinRoot.powerBasis irreducible_X_sq_sub_six_rat.ne_zero).finite
  have hle :=
    (ratFiveValuationSubring.extensionCount_le_finrank (L := L)).trans_eq finrank_adjoinRoot_six
  obtain ⟨O₁, O₂, hne, h1, h2⟩ := exists_ne_comap_eq_ratFiveValuationSubring
  have hge : 2 ≤ ratFiveValuationSubring.extensionCount L := by
    rw [extensionCount_def, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ (ratFiveValuationSubring.finite_extensions (L := L))]
    refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun B hB ↦ ?_)
    rw [Set.Finite.mem_toFinset, mem_extensions_iff]
    exact (mem_insert.mp hB).elim (fun h ↦ h ▸ h1) (fun h ↦ (mem_singleton.mp h) ▸ h2)
  omega
end Witnesses
end ValuationSubring
