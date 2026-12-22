/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Enriched.QuantaleCocomplete

/-!
# Equational Presentation of Cocomplete Quantale-Enriched Categories

This module formalizes, under standard Lean axioms, Stubbe's equational presentation of
`V`-suplattices (`V-Sup`) as complete join-lattices equipped with an associative, unital,
join-preserving action of a commutative unital quantale `V` (`QuantaleModule`), together with
their adjoint cotensor calculus, morphisms (`QuantaleModuleHom`), equivalence with skeletal
cocomplete `V`-categories, and the canonical models (`V`, `Downset V A`, and `K → V`).

## Main definitions

* `CategoryTheory.QuantaleEnriched.QuantaleModule`: class equipping a complete lattice `A` with a
  unital, associative, join-preserving scalar action `tensor : V → A → A`.
* `CategoryTheory.QuantaleEnriched.QuantaleModule.cotensor`: adjoint cotensor operation
  `v ▷ a = sSup {b : A | tensor v b ≤ a}`.
* `CategoryTheory.QuantaleEnriched.QuantaleModule.hom`: enriched hom-object
  `hom V a b = sSup {v : V | tensor v a ≤ b}`.
* `CategoryTheory.QuantaleEnriched.QuantaleModule.ofSymmetric`: symmetric constructor for
  `QuantaleModule` from an adjoint `(tensor, cotensor)` pair.
* `CategoryTheory.QuantaleEnriched.QuantaleModule.toEnrichedCategory`: `V`-category structure on
  a `QuantaleModule V A` with hom-object `QuantaleModule.hom V`.
* `CategoryTheory.QuantaleEnriched.IsEnrichedCocomplete.toQuantaleModule`: canonical
  `QuantaleModule` instance induced on any skeletal cocomplete `V`-category.
* `CategoryTheory.QuantaleEnriched.QuantaleModuleHom`: `sSup`- and `tensor`-preserving morphism of
  `QuantaleModule`s, together with `QuantaleModuleHom.toEnrichedFunctor`.
* `CategoryTheory.QuantaleEnriched.quantaleModuleSelf`,
  `CategoryTheory.QuantaleEnriched.quantaleModuleDownset`,
  `CategoryTheory.QuantaleEnriched.quantaleModuleFun`: canonical `QuantaleModule` structures on
  `V`, `Downset V A`, and `K → V`.

## Main results

* `CategoryTheory.QuantaleEnriched.QuantaleModule.sSup_cotensor`,
  `CategoryTheory.QuantaleEnriched.QuantaleModule.cotensor_sInf`: join-to-meet and
  meet-preservation laws for `QuantaleModule.cotensor`.
* `CategoryTheory.QuantaleEnriched.QuantaleModule.iSup_hom_tensor_eq_self`: recovery identity
  `⨆ a : A, tensor (hom V a b) a = b`.
* `CategoryTheory.QuantaleEnriched.QuantaleModule.toEnrichedCategory_skeletal`,
  `CategoryTheory.QuantaleEnriched.QuantaleModule.toEnrichedCategory_isEnrichedCocomplete`:
  `toEnrichedCategory V A` is skeletal and `V`-cocomplete.
* `CategoryTheory.QuantaleEnriched.isEnrichedCocontinuous_iff_preserves_sSup_tensorV`: an
  enriched functor between skeletal cocomplete `V`-categories is cocontinuous iff it preserves
  `sSup` and `tensorV`.
* `CategoryTheory.QuantaleEnriched.supV_downset_eq_downsetMul`: in `Downset V A`, the enriched
  supremum functor agrees with the Kock–Zöberlein monad multiplication.
* `CategoryTheory.QuantaleEnriched.isWeightedLimit_downset_iff`: pointwise formula for weighted
  limits in `Downset V A`.

## References

* André Joyal and Myles Tierney, *An extension of the Galois theory of Grothendieck*, Mem. Amer.
  Math. Soc. **51** (1984), no. 309, `doi:10.1090/memo/0309`.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Math. Soc. Lecture Note Ser.
  **64**, Cambridge University Press, 1982, ISBN 0-521-28702-2.
* Kimmo I. Rosenthal, *Quantales and Their Applications*, Pitman Res. Notes Math. Ser. **234**,
  Longman Scientific & Technical, 1990, ISBN 0-582-06423-6.
* Isar Stubbe, *Categorical structures enriched in a quantaloid: tensored and cotensored
  categories*, Theory Appl. Categ. **16** (2006), 283–306, `doi:10.70930/tac/yrov3qso`.
* Simon Willerton, *Tight spans, Isbell completions and semi-tropical modules*, Theory Appl. Categ.
  **28** (2013), 696–732, `doi:10.70930/tac/rkp3zgxc`.
* Adriana Balan, Alexander Kurz, *An equational approach to enriched distributivity*,
  arXiv:2112.13290 (2021) (source licensed under CC BY 4.0).
-/

public section

universe v u u₁ u₂ u₃

namespace CategoryTheory.QuantaleEnriched

open CategoryTheory Opposite
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

section QuantaleModules

/-- Stubbe's equational presentation of `V`-suplattices: a complete lattice `A` equipped with a
scalar action `tensor : V → A → A` preserving arbitrary joins in both arguments and satisfying
unitality and associativity (`1 ⋆ a = a`, `(v * w) ⋆ a = v ⋆ (w ⋆ a)`). -/
class QuantaleModule (V : Type v) (A : Type u) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    [CompleteLattice A] where
  /-- Scalar action (tensor) `v ⋆ a` of `V` on `A`. -/
  tensor : V → A → A
  /-- Unitality `1 ⋆ a = a`. -/
  one_tensor : ∀ a : A, tensor 1 a = a
  /-- Associativity `(v * w) ⋆ a = v ⋆ (w ⋆ a)`. -/
  mul_tensor : ∀ (v w : V) (a : A), tensor (v * w) a = tensor v (tensor w a)
  /-- Left join preservation `(sSup S) ⋆ a = ⨆ v ∈ S, v ⋆ a`. -/
  sSup_tensor : ∀ (S : Set V) (a : A), tensor (sSup S) a = ⨆ v ∈ S, tensor v a
  /-- Right join preservation `v ⋆ (sSup T) = ⨆ a ∈ T, v ⋆ a`. -/
  tensor_sSup : ∀ (v : V) (T : Set A), tensor v (sSup T) = ⨆ a ∈ T, tensor v a

namespace QuantaleModule

section BasicAPI

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
variable {A : Type u} [CompleteLattice A] [QuantaleModule V A]

/-- Indexed left join preservation `(⨆ i, v i) ⋆ a = ⨆ i, v i ⋆ a`. -/
theorem iSup_tensor {ι : Sort*} (v : ι → V) (a : A) :
    tensor (⨆ i, v i) a = ⨆ i, tensor (v i) a := by
  rw [iSup, sSup_tensor, iSup_range]

/-- Indexed right join preservation `v ⋆ (⨆ i, a i) = ⨆ i, v ⋆ a i`. -/
theorem tensor_iSup {ι : Sort*} (v : V) (a : ι → A) :
    tensor v (⨆ i, a i) = ⨆ i, tensor v (a i) := by
  rw [iSup, tensor_sSup, iSup_range]

/-- Bottom scalar annihilation `⊥ ⋆ a = ⊥`. -/
@[simp]
lemma bot_tensor (a : A) : tensor (⊥ : V) a = ⊥ := by
  apply le_bot_iff.mp
  rw [← sSup_empty, sSup_tensor]
  exact iSup₂_le fun _ h ↦ False.elim h

/-- Bottom module annihilation `v ⋆ ⊥ = ⊥`. -/
@[simp]
lemma tensor_bot (v : V) : tensor v (⊥ : A) = ⊥ := by
  apply le_bot_iff.mp
  rw [← sSup_empty, tensor_sSup]
  exact iSup₂_le fun _ h ↦ False.elim h

/-- Monotonicity of `QuantaleModule.tensor` in the quantale argument. -/
lemma tensor_mono_left {v₁ v₂ : V} (h : v₁ ≤ v₂) (a : A) : tensor v₁ a ≤ tensor v₂ a := by
  calc
    tensor v₁ a ≤ tensor (sSup {v₁, v₂}) a := by
      rw [sSup_tensor]; exact le_iSup₂_of_le v₁ (by simp) le_rfl
    _ = tensor v₂ a := by rw [sSup_pair, sup_eq_right.mpr h]

/-- Monotonicity of `QuantaleModule.tensor` in the module argument. -/
lemma tensor_mono_right (v : V) {a₁ a₂ : A} (h : a₁ ≤ a₂) : tensor v a₁ ≤ tensor v a₂ := by
  calc
    tensor v a₁ ≤ tensor v (sSup {a₁, a₂}) := by
      rw [tensor_sSup]; exact le_iSup₂_of_le a₁ (by simp) le_rfl
    _ = tensor v a₂ := by rw [sSup_pair, sup_eq_right.mpr h]

/-- Bimonotonicity of `QuantaleModule.tensor`. -/
lemma tensor_mono {v₁ v₂ : V} {a₁ a₂ : A} (hv : v₁ ≤ v₂) (ha : a₁ ≤ a₂) :
    tensor v₁ a₁ ≤ tensor v₂ a₂ :=
  (tensor_mono_left hv a₁).trans (tensor_mono_right v₂ ha)

variable (V) in
/-- Adjoint cotensor operation `v ▷ a = sSup {b : A | tensor v b ≤ a}` in a `QuantaleModule`. -/
noncomputable def cotensor (v : V) (a : A) : A :=
  sSup {b : A | tensor v b ≤ a}

/-- Galois adjunction `tensor v a ≤ b ↔ a ≤ cotensor v b` in a `QuantaleModule`. -/
theorem tensor_le_iff_le_cotensor {v : V} {a b : A} : tensor v a ≤ b ↔ a ≤ cotensor V v b := by
  constructor
  · intro h; exact le_sSup h
  · intro h
    refine (tensor_mono_right v h).trans ?_
    rw [cotensor, tensor_sSup]
    exact iSup₂_le fun c hc ↦ hc

/-- `QuantaleModule.tensor v` and `QuantaleModule.cotensor V v` form a Galois connection. -/
theorem galoisConnection_tensor_cotensor (v : V) :
    GaloisConnection (tensor v : A → A) (cotensor V v) := fun _ _ ↦
  tensor_le_iff_le_cotensor

/-- Unit law for cotensors: `1 ▷ a = a`. -/
@[simp]
theorem one_cotensor (a : A) : cotensor V (1 : V) a = a := by
  apply le_antisymm
  · have h : tensor (1 : V) (cotensor V (1 : V) a) ≤ a := tensor_le_iff_le_cotensor.mpr le_rfl
    rwa [one_tensor] at h
  · rw [← tensor_le_iff_le_cotensor, one_tensor]

/-- Associativity of cotensors: `cotensor V v (cotensor V w a) = cotensor V (v * w) a`. -/
theorem cotensor_cotensor (v w : V) (a : A) :
    cotensor V v (cotensor V w a) = cotensor V (v * w) a := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  simp only [← tensor_le_iff_le_cotensor, mul_tensor, mul_comm v w]

/-- `cotensor` turns joins in `V` into meets in `A`:
`cotensor V (sSup S) a = ⨅ v ∈ S, cotensor V v a`. -/
theorem sSup_cotensor (S : Set V) (a : A) :
    cotensor V (sSup S) a = ⨅ v ∈ S, cotensor V v a := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  simp only [le_iInf_iff, ← tensor_le_iff_le_cotensor, sSup_tensor, iSup₂_le_iff]

/-- Indexed form of `sSup_cotensor`: `cotensor V (⨆ i, v i) a = ⨅ i, cotensor V (v i) a`. -/
theorem iSup_cotensor {ι : Sort*} (v : ι → V) (a : A) :
    cotensor V (⨆ i, v i) a = ⨅ i, cotensor V (v i) a := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  simp only [le_iInf_iff, ← tensor_le_iff_le_cotensor, iSup_tensor, iSup_le_iff]

/-- Cotensor preserves arbitrary meets in `A`:
`cotensor V v (sInf T) = ⨅ a ∈ T, cotensor V v a`. -/
theorem cotensor_sInf (v : V) (T : Set A) :
    cotensor V v (sInf T) = ⨅ a ∈ T, cotensor V v a :=
  (galoisConnection_tensor_cotensor v).u_sInf

/-- Indexed form of `cotensor_sInf`. -/
theorem cotensor_iInf {ι : Sort*} (v : V) (a : ι → A) :
    cotensor V v (⨅ i, a i) = ⨅ i, cotensor V v (a i) :=
  (galoisConnection_tensor_cotensor v).u_iInf

/-- Top law for cotensors: `v ▷ ⊤ = ⊤`. -/
@[simp]
lemma cotensor_top (v : V) : cotensor V v (⊤ : A) = ⊤ :=
  (galoisConnection_tensor_cotensor v).u_top

/-- Bottom scalar law for cotensors: `⊥ ▷ a = ⊤`. -/
@[simp]
lemma bot_cotensor (a : A) : cotensor V (⊥ : V) a = ⊤ := by
  apply top_unique
  rw [← sSup_empty, sSup_cotensor]
  exact le_iInf₂ fun _ h ↦ False.elim h

/-- Monotonicity of `QuantaleModule.cotensor` in the module argument. -/
lemma cotensor_mono_right (v : V) {a₁ a₂ : A} (h : a₁ ≤ a₂) :
    cotensor V v a₁ ≤ cotensor V v a₂ :=
  (galoisConnection_tensor_cotensor v).monotone_u h

/-- Antitonicity of `QuantaleModule.cotensor` in the quantale argument. -/
lemma cotensor_mono_left {v₁ v₂ : V} (h : v₁ ≤ v₂) (a : A) :
    cotensor V v₂ a ≤ cotensor V v₁ a := by
  rw [← tensor_le_iff_le_cotensor]
  exact (tensor_mono_left h _).trans (tensor_le_iff_le_cotensor.mpr le_rfl)

variable (V) in
/-- Enriched hom-object recovered from `QuantaleModule`: `hom a b = sSup {v : V | v ⋆ a ≤ b}`. -/
noncomputable def hom (a b : A) : V :=
  sSup {v : V | tensor v a ≤ b}

/-- Residuation characterization `v ≤ hom V a b ↔ tensor v a ≤ b`. -/
@[simp]
theorem le_hom_iff {v : V} {a b : A} : v ≤ hom V a b ↔ tensor v a ≤ b := by
  constructor
  · intro h
    refine (tensor_mono_left h a).trans ?_
    rw [hom, sSup_tensor]
    exact iSup₂_le fun w hw ↦ hw
  · intro h; exact le_sSup h

/-- Dual expression `hom V a b = sSup {v : V | a ≤ cotensor V v b}` in terms of cotensors. -/
theorem hom_eq_sSup_cotensor (a b : A) : hom V a b = sSup {v : V | a ≤ cotensor V v b} := by
  rw [hom]
  congr 1
  ext v
  exact tensor_le_iff_le_cotensor

/-- `1 ≤ hom V a b ↔ a ≤ b`. -/
theorem one_le_hom_iff {a b : A} : 1 ≤ hom V a b ↔ a ≤ b := by
  rw [le_hom_iff, one_tensor]

/-- Reflexivity `1 ≤ hom V a a`. -/
lemma one_le_hom_self (a : A) : 1 ≤ hom V a a := one_le_hom_iff.mpr le_rfl

/-- Composition inequality `hom V a b * hom V b c ≤ hom V a c`. -/
lemma hom_mul_hom_le (a b c : A) : hom V a b * hom V b c ≤ hom V a c := by
  rw [le_hom_iff, mul_comm, mul_tensor]
  exact (tensor_mono_right (hom V b c) (le_hom_iff.mp le_rfl)).trans (le_hom_iff.mp le_rfl)

/-- Every element `b : A` is recovered as `⨆ a : A, tensor (hom V a b) a = b`. -/
theorem iSup_hom_tensor_eq_self (b : A) : (⨆ a : A, tensor (hom V a b) a) = b := by
  apply le_antisymm
  · exact iSup_le fun a ↦ le_hom_iff.mp le_rfl
  · refine le_iSup_of_le b ?_
    calc
      b = tensor 1 b := (one_tensor b).symm
      _ ≤ tensor (hom V b b) b := tensor_mono_left (one_le_hom_self b) b

/-- Symmetric constructor for `QuantaleModule` from adjoint `tensor` / `cotensor` operations. -/
@[expose, instance_reducible]
def ofSymmetric (tensor cotensor : V → A → A)
    (hadj : ∀ (v : V) (a b : A), tensor v a ≤ b ↔ a ≤ cotensor v b)
    (one_tensor : ∀ a : A, tensor 1 a = a)
    (mul_tensor : ∀ (v w : V) (a : A), tensor (v * w) a = tensor v (tensor w a))
    (sSup_tensor : ∀ (S : Set V) (a : A), tensor (sSup S) a = ⨆ v ∈ S, tensor v a) :
    QuantaleModule V A where
  tensor := tensor
  one_tensor := one_tensor
  mul_tensor := mul_tensor
  sSup_tensor := sSup_tensor
  tensor_sSup v T := by
    let gc : GaloisConnection (tensor v) (cotensor v) := fun a b ↦ hadj v a b
    exact gc.l_sSup

variable (V A) in
/-- Enriched category structure on a `QuantaleModule V A` with hom-object `QuantaleModule.hom V`.
-/
@[expose, instance_reducible]
noncomputable def toEnrichedCategory : EnrichedCategory V A :=
  ofQuantaleHom (hom V) one_le_hom_self hom_mul_hom_le

lemma toEnrichedCategory_hom (a b : A) :
    let _ := toEnrichedCategory V A
    (a ⟶[V] b) = hom V a b := rfl

/-- The enriched category `toEnrichedCategory V A` is skeletal. -/
theorem toEnrichedCategory_skeletal :
    let _ := toEnrichedCategory V A
    Skeletal (ForgetEnrichment V A) := by
  let _ := toEnrichedCategory V A
  rw [skeletal_forgetEnrichment_iff]
  intro a b hab hba
  change 1 ≤ hom V a b at hab
  change 1 ≤ hom V b a at hba
  exact le_antisymm (one_le_hom_iff.mp hab) (one_le_hom_iff.mp hba)

/-- In `toEnrichedCategory V A`, `tensor v a` is the enriched tensor of `v` and `a`. -/
theorem toEnrichedCategory_isEnrichedTensor (v : V) (a : A) :
    let _ := toEnrichedCategory V A
    IsEnrichedTensor V v a (tensor v a) := by
  let _ := toEnrichedCategory V A
  rw [isEnrichedTensor_iff]
  intro b
  apply eq_of_forall_le_iff
  intro w
  change w ≤ hom V (tensor v a) b ↔ w ≤ v ⇨ᵣ hom V a b
  rw [le_hom_iff, Quantale.le_rightMulResiduation_iff, le_hom_iff, mul_comm, mul_tensor]

/-- In `toEnrichedCategory V A`, `cotensor V v a` is the enriched cotensor of `v` and `a`. -/
theorem toEnrichedCategory_isEnrichedCotensor (v : V) (a : A) :
    let _ := toEnrichedCategory V A
    IsEnrichedCotensor V v a (cotensor V v a) := by
  let _ := toEnrichedCategory V A
  rw [isEnrichedCotensor_iff]
  intro b
  apply eq_of_forall_le_iff
  intro w
  change w ≤ hom V b (cotensor V v a) ↔ w ≤ v ⇨ᵣ hom V b a
  rw [le_hom_iff, Quantale.le_rightMulResiduation_iff, le_hom_iff, ← tensor_le_iff_le_cotensor,
    ← mul_tensor]

/-- In `toEnrichedCategory V A`, the enriched supremum of `φ` is
`⨆ a : A, tensor (φ.obj (op a)) a`. -/
theorem toEnrichedCategory_isEnrichedSup (φ : @Downset V _ _ _ A (toEnrichedCategory V A)) :
    let _ := toEnrichedCategory V A
    IsEnrichedSup V φ (⨆ a : A, tensor (φ.obj (op a)) a) := by
  let _ := toEnrichedCategory V A
  rw [isEnrichedSup_iff]
  intro b
  rw [downset_hom_eq_iInf]
  simp_rw [yonedaV_obj_obj]
  apply eq_of_forall_le_iff
  intro v
  change v ≤ hom V (⨆ a : A, tensor (φ.obj (op a)) a) b ↔
    v ≤ ⨅ a : A, φ.obj (op a) ⇨ᵣ hom V a b
  simp only [le_hom_iff, le_iInf_iff, tensor_iSup, iSup_le_iff, Quantale.le_rightMulResiduation_iff,
    ← mul_tensor]
  refine forall_congr' fun a ↦ ?_
  rw [mul_comm v (φ.obj (op a))]

/-- The enriched category `toEnrichedCategory V A` is `V`-cocomplete. -/
theorem toEnrichedCategory_isEnrichedCocomplete :
    let _ := toEnrichedCategory V A
    IsEnrichedCocomplete V A := by
  let _ := toEnrichedCategory V A
  exact ⟨fun φ ↦ ⟨_, toEnrichedCategory_isEnrichedSup φ⟩⟩

end BasicAPI

end QuantaleModule

private lemma one_le_tensorV_hom_iff {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a b : A) :
    1 ≤ (tensorV V A v a ⟶[V] b) ↔ v ≤ (a ⟶[V] b) := by
  rw [tensorV_hom_eq, one_le_rightMulResiduation_iff]

/-- Any skeletal cocomplete `V`-category `A` canonically defines a `QuantaleModule V A`. -/
@[expose, instance_reducible]
noncomputable def IsEnrichedCocomplete.toQuantaleModule {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (A : Type u) [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) :
    @QuantaleModule V A _ _ _ (completeLatticeOfEnrichedCocomplete V A hA) :=
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  { tensor := tensorV V A
    one_tensor := fun a ↦ by
      refine (skeletal_forgetEnrichment_iff A).mp hA _ _ ?_ ?_
      · rw [tensorV_hom_eq, Quantale.one_rightMulResiduation]
        exact one_le_eHom_self V a
      · have h1 : 1 ≤ (tensorV V A 1 a ⟶[V] tensorV V A 1 a) := one_le_eHom_self V _
        rw [tensorV_hom_eq, Quantale.one_rightMulResiduation] at h1
        exact h1
    mul_tensor := fun v w a ↦ by
      refine (skeletal_forgetEnrichment_iff A).mp hA _ _ ?_ ?_
      · rw [tensorV_hom_eq, mul_comm v w, ← Quantale.rightMulResiduation_rightMulResiduation,
          ← tensorV_hom_eq, ← tensorV_hom_eq]
        exact one_le_eHom_self V _
      · rw [tensorV_hom_eq, tensorV_hom_eq, Quantale.rightMulResiduation_rightMulResiduation,
          mul_comm w v, ← tensorV_hom_eq]
        exact one_le_eHom_self V _
    sSup_tensor := fun S a ↦ by
      refine (skeletal_forgetEnrichment_iff A).mp hA _ _ ?_ ?_
      · -- Step 1: `(sSup S) ⋆ a ≤ ⨆ v ∈ S, v ⋆ a` via `tensorV` adjunction and `sSup`.
        change 1 ≤ (tensorV V A (sSup S) a ⟶[V] ⨆ v ∈ S, tensorV V A v a)
        rw [one_le_tensorV_hom_iff, sSup_le_iff]
        intro v hv
        rw [← one_le_tensorV_hom_iff]
        change tensorV V A v a ≤ ⨆ w ∈ S, tensorV V A w a
        exact le_iSup₂_of_le v hv le_rfl
      · -- Step 2: `⨆ v ∈ S, v ⋆ a ≤ (sSup S) ⋆ a` by monotonicity of `tensorV`.
        change ⨆ v ∈ S, tensorV V A v a ≤ tensorV V A (sSup S) a
        refine iSup₂_le fun v hv ↦ ?_
        change 1 ≤ (tensorV V A v a ⟶[V] tensorV V A (sSup S) a)
        rw [one_le_tensorV_hom_iff]
        exact (le_sSup hv).trans ((one_le_tensorV_hom_iff (sSup S) a _).mp (one_le_eHom_self V _))
    tensor_sSup := fun v T ↦ by
      refine (skeletal_forgetEnrichment_iff A).mp hA _ _ ?_ ?_
      · -- Step 1: `v ⋆ (sSup T) ≤ ⨆ a ∈ T, v ⋆ a` using cotensor adjunction and `sSup`.
        change 1 ≤ (tensorV V A v (sSup T) ⟶[V] ⨆ a ∈ T, tensorV V A v a)
        rw [one_le_tensorV_hom_iff, completeLattice_eHom_sSup_eq_iInf (V := V) (fun _ _ ↦ Iff.rfl)
          (fun w x ↦ ⟨cotensorV V A w x, isEnrichedCotensor_cotensorV A w x⟩)
          T (⨆ a ∈ T, tensorV V A v a)]
        refine le_iInf₂ fun a ha ↦ ?_
        rw [← one_le_tensorV_hom_iff]
        change tensorV V A v a ≤ ⨆ b ∈ T, tensorV V A v b
        exact le_iSup₂_of_le a ha le_rfl
      · -- Step 2: `⨆ a ∈ T, v ⋆ a ≤ v ⋆ (sSup T)` via enriched composition.
        change (⨆ a ∈ T, tensorV V A v a) ≤ tensorV V A v (sSup T)
        refine iSup₂_le fun a ha ↦ ?_
        change 1 ≤ (tensorV V A v a ⟶[V] tensorV V A v (sSup T))
        rw [one_le_tensorV_hom_iff]
        have h1 : v ≤ (sSup T ⟶[V] tensorV V A v (sSup T)) :=
          (one_le_tensorV_hom_iff v (sSup T) _).mp (one_le_eHom_self V _)
        calc
          v = 1 * v := (one_mul v).symm
          _ ≤ (a ⟶[V] sSup T) * (sSup T ⟶[V] tensorV V A v (sSup T)) :=
              mul_le_mul' (le_sSup ha : a ≤ sSup T) h1
          _ ≤ (a ⟶[V] tensorV V A v (sSup T)) := eHom_mul_eHom_le V _ _ _ }

/-- Bundled homomorphism of `QuantaleModule`s (a `sSup`-preserving map preserving the `V`-action
`tensor`). -/
structure QuantaleModuleHom (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u₁) (B : Type u₂) [CompleteLattice A] [CompleteLattice B]
    [QuantaleModule V A] [QuantaleModule V B] extends sSupHom A B where
  /-- Preservation of the `V`-action `tensor`. -/
  map_tensor' : ∀ (v : V) (a : A), toFun (QuantaleModule.tensor v a) =
    QuantaleModule.tensor v (toFun a)

namespace QuantaleModuleHom

section Basic

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
variable {A : Type u₁} {B : Type u₂} [CompleteLattice A] [CompleteLattice B]
variable [QuantaleModule V A] [QuantaleModule V B]

instance : FunLike (QuantaleModuleHom V A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

instance : sSupHomClass (QuantaleModuleHom V A B) A B where
  map_sSup f := f.map_sSup'

@[ext]
lemma ext {f g : QuantaleModuleHom V A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma map_tensor (f : QuantaleModuleHom V A B) (v : V) (a : A) :
    f (QuantaleModule.tensor v a) = QuantaleModule.tensor v (f a) :=
  f.map_tensor' v a

end Basic

/-- Identity `QuantaleModuleHom`. -/
@[expose]
def id (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [CompleteLattice A] [QuantaleModule V A] : QuantaleModuleHom V A A where
  __ := sSupHom.id A
  map_tensor' _ _ := rfl

@[simp]
lemma id_apply {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [CompleteLattice A] [QuantaleModule V A] (a : A) : id V A a = a := rfl

section API

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [CompleteLattice A] [CompleteLattice B] [CompleteLattice C]
variable [QuantaleModule V A] [QuantaleModule V B] [QuantaleModule V C]

/-- Composition of `QuantaleModuleHom`s. -/
@[expose]
def comp (g : QuantaleModuleHom V B C) (f : QuantaleModuleHom V A B) :
    QuantaleModuleHom V A C where
  __ := g.tosSupHom.comp f.tosSupHom
  map_tensor' v a := by
    change g (f (QuantaleModule.tensor v a)) = QuantaleModule.tensor v (g (f a))
    rw [f.map_tensor, g.map_tensor]

@[simp]
lemma comp_apply (g : QuantaleModuleHom V B C) (f : QuantaleModuleHom V A B) (a : A) :
    comp g f a = g (f a) := rfl

/-- Every `QuantaleModuleHom` induces an enriched `V`-functor between the underlying `V`-categories.
-/
noncomputable def toEnrichedFunctor (f : QuantaleModuleHom V A B) :
    @EnrichedFunctor V _ _ A (QuantaleModule.toEnrichedCategory V A)
      B (QuantaleModule.toEnrichedCategory V B) :=
  let _ := QuantaleModule.toEnrichedCategory V A
  let _ := QuantaleModule.toEnrichedCategory V B
  enrichedFunctorMk f fun a₁ a₂ ↦ by
    change QuantaleModule.hom V a₁ a₂ ≤ QuantaleModule.hom V (f a₁) (f a₂)
    rw [QuantaleModule.le_hom_iff, ← f.map_tensor]
    exact OrderHomClass.mono f (QuantaleModule.le_hom_iff.mp le_rfl)

@[simp]
lemma toEnrichedFunctor_obj (f : QuantaleModuleHom V A B) (a : A) :
    let _ := QuantaleModule.toEnrichedCategory V A
    let _ := QuantaleModule.toEnrichedCategory V B
    f.toEnrichedFunctor.obj a = f a := by
  let _ := QuantaleModule.toEnrichedCategory V A
  let _ := QuantaleModule.toEnrichedCategory V B
  rw [toEnrichedFunctor]
  exact @enrichedFunctorMk_obj V _ _ _ A (QuantaleModule.toEnrichedCategory V A)
    B (QuantaleModule.toEnrichedCategory V B) f _ a

end API

end QuantaleModuleHom

/-- Equivalence characterizing enriched cocontinuity between skeletal cocomplete `V`-categories as
preservation of `sSup` and `tensorV`. -/
theorem isEnrichedCocontinuous_iff_preserves_sSup_tensorV {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) {B : Type u₂}
    [EnrichedCategory V B] [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    (F : EnrichedFunctor V A B) :
    IsEnrichedCocontinuous F ↔
      (let _ := completeLatticeOfEnrichedCocomplete V A hA
       let _ := completeLatticeOfEnrichedCocomplete V B hB
       (∀ S : Set A, F.obj (sSup S) = sSup (F.obj '' S)) ∧
         (∀ (v : V) (a : A), F.obj (tensorV V A v a) = tensorV V B v (F.obj a))) :=
  ⟨fun hF ↦ ⟨hF.map_sSup hA hB, hF.map_tensorV hB⟩,
    fun ⟨hs, ht⟩ ↦ isEnrichedCocontinuous_of_preserves_sSup_tensorV hA hB hs ht⟩

end QuantaleModules

section CanonicalModels

/-- A commutative unital quantale `V` as a `QuantaleModule V V` via multiplication. -/
@[expose, instance_reducible]
def quantaleModuleSelf (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V] :
    QuantaleModule V V where
  tensor := (· * ·)
  one_tensor := one_mul
  mul_tensor := mul_assoc
  sSup_tensor _ _ := sSup_mul_distrib
  tensor_sSup _ _ := mul_sSup_distrib

@[simp]
lemma quantaleModuleSelf_tensor {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (v w : V) : (quantaleModuleSelf V).tensor v w = v * w := rfl

@[simp]
lemma quantaleModuleSelf_cotensor {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (v w : V) : @QuantaleModule.cotensor V _ _ _ V _ (quantaleModuleSelf V) v w = v ⇨ᵣ w := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  rw [← @QuantaleModule.tensor_le_iff_le_cotensor V _ _ _ V _ (quantaleModuleSelf V) v x w,
    Quantale.le_rightMulResiduation_iff]
  rfl

@[simp]
lemma quantaleModuleSelf_hom {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (v w : V) : @QuantaleModule.hom V _ _ _ V _ (quantaleModuleSelf V) v w = v ⇨ᵣ w := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  rw [@QuantaleModule.le_hom_iff V _ _ _ V _ (quantaleModuleSelf V) x v w,
    Quantale.le_rightMulResiduation_iff, quantaleModuleSelf_tensor, mul_comm]

/-- `Downset V A` as a `QuantaleModule V (Downset V A)` with pointwise `v * φ(a)`. -/
@[expose, instance_reducible]
noncomputable def quantaleModuleDownset (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (A : Type u) [EnrichedCategory V A] :
    QuantaleModule V (Downset V A) where
  tensor v φ := mkDownset V (fun a ↦ v * φ.obj (op a)) fun a₁ a₂ ↦ by
    rw [mul_left_comm]
    exact mul_le_mul_right (downset_map_le φ a₁ a₂) _
  one_tensor φ := enrichedFunctor_ext_obj fun x ↦ by
    simp only [mkDownset_obj, one_mul]
  mul_tensor v w φ := enrichedFunctor_ext_obj fun x ↦ by
    simp only [mkDownset_obj, mul_assoc]
  sSup_tensor S φ := enrichedFunctor_ext_obj fun x ↦ by
    simp only [mkDownset_obj, sSup_mul_distrib, enrichedFunctorSelf_iSup_obj]
  tensor_sSup v T := enrichedFunctor_ext_obj fun x ↦ by
    simp only [mkDownset_obj, enrichedFunctorSelf_sSup_obj, enrichedFunctorSelf_iSup_obj,
      Quantale.mul_iSup_distrib]
    refine iSup_congr fun φ ↦ ?_
    by_cases hφ : φ ∈ T <;> simp [hφ]

@[simp]
lemma quantaleModuleDownset_tensor_obj {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} [EnrichedCategory V A] (v : V) (φ : Downset V A) (x : Aᵒᵖ) :
    ((quantaleModuleDownset V A).tensor v φ).obj x = v * φ.obj x := by
  change (mkDownset V (fun a ↦ v * φ.obj (op a)) _).obj x = _
  rw [mkDownset_obj]

/-- In `Downset V A`, `sup_{D A} Φ` coincides with the Kock–Zöberlein multiplication `μ_A(Φ)`. -/
theorem supV_downset_eq_downsetMul (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] (Φ : Downset V (Downset V A)) :
    (supV V (Downset V A)).obj Φ = (downsetMul V A).obj Φ := by
  have h1 : IsEnrichedSup V Φ ((supV V (Downset V A)).obj Φ) := supV_spec V (Downset V A) Φ
  have h2 : IsEnrichedSup V Φ ((downsetMul V A).obj Φ) := by
    rw [isEnrichedSup_iff]
    intro ψ
    exact (isEnrichedAdjunction_iff V (downsetMul V A) (yonedaV V (Downset V A))).mp
      (downsetMul_adj_yonedaV V A) Φ ψ
  exact h1.unique (skeletal_forgetEnrichment_enrichedFunctor (V := V)
    skeletal_forgetEnrichment_self) h2

/-- Weighted limits in `Downset V A` are computed pointwise by
`(lim_w G)(a) = ⨅ k, w(k) ⇨ᵣ G(k)(a)`. -/
theorem isWeightedLimit_downset_iff {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} [EnrichedCategory V A] {K : Type u₁} [EnrichedCategory V K]
    (w : EnrichedFunctor V K V) (G : EnrichedFunctor V K (Downset V A)) (l : Downset V A) :
    IsWeightedLimit w G l ↔ ∀ a : A, l.obj (op a) = ⨅ k : K, w.obj k ⇨ᵣ (G.obj k).obj (op a) := by
  -- Step 1: construct the candidate pointwise weighted limit `limObj` in `Downset V A`.
  let limObj : Downset V A :=
    mkDownset V (fun a ↦ ⨅ k : K, w.obj k ⇨ᵣ (G.obj k).obj (op a)) fun a₁ a₂ ↦ by
      refine le_iInf fun k ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      calc
        w.obj k * ((a₁ ⟶[V] a₂) * ⨅ j : K, w.obj j ⇨ᵣ (G.obj j).obj (op a₂))
            ≤ w.obj k * ((a₁ ⟶[V] a₂) * (w.obj k ⇨ᵣ (G.obj k).obj (op a₂))) :=
              mul_le_mul_right (mul_le_mul_right (iInf_le _ k) _) _
        _ = (a₁ ⟶[V] a₂) * (w.obj k * (w.obj k ⇨ᵣ (G.obj k).obj (op a₂))) := by ac_rfl
        _ ≤ (a₁ ⟶[V] a₂) * (G.obj k).obj (op a₂) :=
              mul_le_mul_right (mul_rightMulResiduation_le _ _) _
        _ ≤ (G.obj k).obj (op a₁) := downset_map_le (G.obj k) a₁ a₂
  -- Step 2: verify `limObj` satisfies the defining weighted-limit identity by currying.
  have hLim : IsWeightedLimit w G limObj := by
    rw [isWeightedLimit_iff]
    intro φ
    rw [downset_hom_eq_iInf]
    calc
      (⨅ a : A, φ.obj (op a) ⇨ᵣ limObj.obj (op a))
          = ⨅ a : A, φ.obj (op a) ⇨ᵣ ⨅ k : K, w.obj k ⇨ᵣ (G.obj k).obj (op a) := by
            simp only [limObj, mkDownset_obj]
      _ = ⨅ k : K, w.obj k ⇨ᵣ ⨅ a : A, φ.obj (op a) ⇨ᵣ (G.obj k).obj (op a) := by
          simp_rw [rightMulResiduation_iInf]
          rw [iInf_comm]
          refine iInf_congr fun k ↦ iInf_congr fun a ↦ ?_
          rw [Quantale.rightMulResiduation_rightMulResiduation,
            Quantale.rightMulResiduation_rightMulResiduation, mul_comm]
      _ = ⨅ k : K, w.obj k ⇨ᵣ (φ ⟶[V] G.obj k) := by
          simp_rw [downset_hom_eq_iInf]
  -- Step 3: conclude equivalence by skeletality of `Downset V A`.
  have hS := skeletal_forgetEnrichment_enrichedFunctor (V := V) (C := Aᵒᵖ)
    (D := V) skeletal_forgetEnrichment_self
  constructor
  · intro hl a
    have heq := hl.unique hS hLim
    rw [heq]
    simp only [limObj, mkDownset_obj]
  · intro hl
    have heq : l = limObj := enrichedFunctor_ext_obj fun x ↦ by
      rw [← op_unop x, hl x.unop]
      simp only [limObj, mkDownset_obj]
    exact heq ▸ hLim

/-- Function space `K → V` as a `QuantaleModule V (K → V)` via pointwise operations. -/
@[expose, instance_reducible]
def quantaleModuleFun (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (K : Type u) : QuantaleModule V (K → V) where
  tensor v f k := v * f k
  one_tensor f := funext fun k ↦ one_mul (f k)
  mul_tensor v w f := funext fun k ↦ mul_assoc v w (f k)
  sSup_tensor S f := funext fun k ↦ by
    simp only [sSup_mul_distrib, iSup_apply]
  tensor_sSup v T := funext fun k ↦ by
    simp only [sSup_apply, iSup_apply, Quantale.mul_iSup_distrib]
    exact le_antisymm (iSup_le fun i ↦ le_iSup₂_of_le i.val i.property le_rfl)
      (iSup₂_le fun g hg ↦ le_iSup (fun i : T ↦ v * (i : K → V) k) ⟨g, hg⟩)

@[simp]
lemma quantaleModuleFun_tensor {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {K : Type u} (v : V) (f : K → V) (k : K) :
    (quantaleModuleFun V K).tensor v f k = v * f k := rfl

end CanonicalModels

end CategoryTheory.QuantaleEnriched
