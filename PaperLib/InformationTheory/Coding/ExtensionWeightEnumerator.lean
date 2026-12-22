module

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.Basic
public import PaperLib.InformationTheory.Coding.GeneralizedCovering.Basic
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# Jurrius Extension Weight Enumerator for Linear Codes

This module provides the `CodingTheory.scalarExtend` compatibility layer on top of
`PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.Basic`, together with higher weight
counts `CodingTheory.higherWeightCount` and Jurrius's extension weight enumerator coefficient
`CodingTheory.jurriusWeightEnumerator`:

1. **Higher weight counts (`CodingTheory.higherWeightCount`)**: $A_w^{(r)}(C)$, the number of
   `r`-dimensional subcodes `W ≤ C` of support size `w`, with evaluations at `r = 0`,
   `r > finrank F C`, `w = 0`, and `(q - 1) * A_w^(1)(C) = A_w(C)`.
2. **Jurrius weight enumerator (`CodingTheory.jurriusWeightEnumerator`)**:
   $\sum_{r = 0}^{\dim_F C} A_w^{(r)}(C) \prod_{i = 0}^{r - 1} (Q - q^i)$, plus evaluations at
   `w = 0` and `Q = q`.
3. **Carrier bridge and tensor-product / coordinate equivalences**:
   `CodingTheory.scalarExtend_eq_extensionCode` identifying `scalarExtend E C` with
   `C.extensionCode E`, together with `CodingTheory.scalarExtendEquivTensorProduct`,
   `CodingTheory.scalarExtendEquivPi`, and `CodingTheory.scalarExtendEquivPiOfBasis` factored
   through `TauCeti.LinearCode.extensionCodeEquivTensorProduct`,
   `TauCeti.LinearCode.extensionCodeEquivPi`, and `TauCeti.LinearCode.extensionCodeEquivPiOfBasis`.
4. **Main theorem (`CodingTheory.weightDistribution_scalarExtend_eq_jurriusWeightEnumerator`)**:
   `(scalarExtend E C : Set (ι → E)).weightDistribution w = jurriusWeightEnumerator C w |E|` for
   finite `F`, `E / F`, and `ι`, factored directly through
   `TauCeti.LinearCode.weightDistribution_extensionCode_eq_sum_subcodeSupport`.
5. **Specializations and concrete witness**: specializations to `w = 0`, `E = F`, and
   `TauCeti.repetitionCode (ZMod 2) (Fin 2)` over `GaloisField 2 2`.

## References

* Mrinmoy Datta, Trygve Johnsen, *Codes from symmetric polynomials*, arXiv:2201.01930 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Function Set
open scoped TensorProduct

namespace CodingTheory

open TauCeti

/-! ### 1. Higher weight counts and Jurrius weight enumerator -/

section HigherWeightCounts

/-- The `r`-th higher weight count $A_w^{(r)}(C)$ of a linear code `C : TauCeti.LinearCode F ι`,
counting `r`-dimensional `F`-subcodes `W ≤ C` with coordinate support size `w`. -/
noncomputable def higherWeightCount {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (r w : ℕ) : ℕ :=
  Set.ncard {W : TauCeti.LinearCode F ι |
    W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w}

/-- Definitional expansion of `CodingTheory.higherWeightCount`. -/
theorem higherWeightCount_def {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (r w : ℕ) :
    higherWeightCount C r w = Set.ncard {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} := by
  rfl

/-- At dimension `r = 0`, `higherWeightCount C 0 w` equals `1` if `w = 0` and `0` otherwise. -/
theorem higherWeightCount_zero_left {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) (w : ℕ) :
    higherWeightCount C 0 w = if w = 0 then 1 else 0 := by
  rw [higherWeightCount_def]
  have hset : {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = 0 ∧ (TauCeti.subcodeSupport W).ncard = w} =
      if w = 0 then {(⊥ : TauCeti.LinearCode F ι)} else ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq]
    by_cases hw : w = 0
    · subst hw
      simp only [ite_true, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hdim, _⟩ ↦ Submodule.finrank_eq_zero.mp hdim,
        fun hW ↦ hW ▸ ⟨bot_le, by simp, by simp⟩⟩
    · simp only [hw, ite_false, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hdim, hsupp⟩
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
      subst hbot
      simp at hsupp
      exact hw hsupp.symm
  rw [hset]
  split_ifs <;> simp

/-- For `r > Module.finrank F C`, no subcode of `C` has dimension `r`, so `higherWeightCount`
vanishes. -/
theorem higherWeightCount_eq_zero_of_finrank_lt {F ι : Type*} [Field F] [Finite ι]
    {C : TauCeti.LinearCode F ι} {r : ℕ} (hr : Module.finrank F C < r) (w : ℕ) :
    higherWeightCount C r w = 0 := by
  rw [higherWeightCount_def]
  have hempty : {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} = ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hWC, hdim, -⟩
    have hle := Submodule.finrank_mono hWC
    omega
  rw [hempty, Set.ncard_empty]

/-- Every positive-dimensional subcode has nonempty finite support when `ι` is finite, so
`higherWeightCount C r 0 = 0` for all `0 < r`. -/
theorem higherWeightCount_eq_zero_of_pos_zero {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) {r : ℕ} (hr : 0 < r) :
    higherWeightCount C r 0 = 0 := by
  rw [higherWeightCount_def]
  have hempty : {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = 0} = ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hdim, hsupp⟩
    obtain ⟨c, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hdim ▸ hr)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hc0 (Subtype.ext h))
    have hpos : 0 < (TauCeti.subcodeSupport W).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, TauCeti.mem_subcodeSupport.mpr ⟨c, c.property, hi⟩⟩
    omega
  rw [hempty, Set.ncard_empty]

/-- At `r = 1` and `w = 0`, `higherWeightCount C 1 0 = 0` whenever `ι` is finite. -/
theorem higherWeightCount_one_zero {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) :
    higherWeightCount C 1 0 = 0 :=
  higherWeightCount_eq_zero_of_pos_zero C Nat.one_pos

/-- Each `1`-dimensional subcode of support size `w ≠ 0` contains `|F| - 1` nonzero codewords of
weight `w`, yielding `(Fintype.card F - 1) * higherWeightCount C 1 w = weightDistribution C w`. -/
theorem mul_higherWeightCount_one {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) {w : ℕ} (hw : w ≠ 0) :
    (Fintype.card F - 1) * higherWeightCount C 1 w = (C : Set (ι → F)).weightDistribution w := by
  classical
  let _ : Finite (TauCeti.LinearCode F ι) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype (TauCeti.LinearCode F ι) := Fintype.ofFinite _
  let S₁ : Finset (TauCeti.LinearCode F ι) :=
    Finset.univ.filter fun W ↦
      W ≤ C ∧ Module.finrank F W = 1 ∧ (TauCeti.subcodeSupport W).ncard = w
  let Cw : Finset (ι → F) := Finset.univ.filter fun x ↦ x ∈ C ∧ hammingNorm x = w
  have hS₁ : S₁.card = higherWeightCount C 1 w := by
    rw [higherWeightCount_def, ← Set.ncard_coe_finset]
    congr 1; ext W; simp [S₁]
  have hCw : Cw.card = (C : Set (ι → F)).weightDistribution w := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    congr 1; ext x; simp [Cw]
  let f : (ι → F) → TauCeti.LinearCode F ι := fun x ↦ Submodule.span F ({x} : Set (ι → F))
  have hmaps : ∀ x ∈ Cw, f x ∈ S₁ := by
    intro x hx
    obtain ⟨hxC, hxw⟩ := (Finset.mem_filter.mp hx).2
    have hx0 : x ≠ 0 := fun h ↦ hw (by subst h; simpa [hammingNorm_zero] using hxw.symm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxC), finrank_span_singleton hx0, ?_⟩
    rw [TauCeti.subcodeSupport_span_singleton, ← TauCeti.hammingNorm_eq_ncard_support, hxw]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := Cw) (t := S₁) hmaps
  have hfiber_card : ∀ W ∈ S₁, (Cw.filter fun x ↦ f x = W).card = Fintype.card F - 1 := by
    intro W hW
    obtain ⟨hWC, hdim, hsupp⟩ := (Finset.mem_filter.mp hW).2
    have hfilter : Cw.filter (fun x ↦ f x = W) =
        Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ x ≠ 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cw, f]
      refine ⟨fun ⟨⟨_, hxw⟩, hfx⟩ ↦ ⟨hfx ▸ Submodule.mem_span_singleton_self x,
          fun h ↦ hw (by subst h; simpa [hammingNorm_zero] using hxw.symm)⟩,
        fun ⟨hxW, hx0⟩ ↦ ?_⟩
      have hfx_eq : Submodule.span F ({x} : Set (ι → F)) = W :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxW))
          ((finrank_span_singleton hx0).trans hdim.symm)
      refine ⟨⟨hWC hxW, ?_⟩, hfx_eq⟩
      rw [TauCeti.hammingNorm_eq_ncard_support, ← TauCeti.subcodeSupport_span_singleton,
        hfx_eq, hsupp]
    rw [hfilter]
    have hsplit : (Finset.univ.filter fun x : ι → F ↦ x ∈ W) =
        insert 0 (Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ x ≠ 0) := by
      ext x; by_cases hx0 : x = 0 <;> simp [hx0, W.zero_mem]
    have hnot : (0 : ι → F) ∉ Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ x ≠ 0 := by simp
    have hcard_insert := congrArg Finset.card hsplit
    rw [Finset.card_insert_of_notMem hnot] at hcard_insert
    have hWcard : (Finset.univ.filter fun x : ι → F ↦ x ∈ W).card = Fintype.card F := by
      have hset : ((Finset.univ.filter fun x : ι → F ↦ x ∈ W : Finset (ι → F)) : Set (ι → F)) =
          (W : Set (ι → F)) := by ext x; simp
      have hcoe : (Finset.univ.filter fun x : ι → F ↦ x ∈ W).card = Nat.card W := by
        rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]; rfl
      rw [hcoe, Module.natCard_eq_pow_finrank (K := F), hdim, pow_one, Nat.card_eq_fintype_card]
    omega
  rw [← hCw, hfib, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm, hS₁]

/-- Jurrius's weight enumerator coefficient at weight `w` and extension cardinality `Q`:
$\sum_{r = 0}^{\dim_F C} A_w^{(r)}(C) \prod_{i = 0}^{r - 1} (Q - q^i)$, where $q = |F|$. -/
noncomputable def jurriusWeightEnumerator {F ι : Type*} [Field F] [Fintype F]
    (C : TauCeti.LinearCode F ι) (w Q : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (Module.finrank F C + 1),
    higherWeightCount C r w * ∏ i ∈ Finset.range r, (Q - Fintype.card F ^ i)

/-- Definitional expansion of `CodingTheory.jurriusWeightEnumerator`. -/
theorem jurriusWeightEnumerator_def {F ι : Type*} [Field F] [Fintype F]
    (C : TauCeti.LinearCode F ι) (w Q : ℕ) :
    jurriusWeightEnumerator C w Q =
      ∑ r ∈ Finset.range (Module.finrank F C + 1),
        higherWeightCount C r w * ∏ i ∈ Finset.range r, (Q - Fintype.card F ^ i) := by
  rfl

/-- At weight `w = 0`, `jurriusWeightEnumerator C 0 Q = 1` for every `Q : ℕ`. -/
theorem jurriusWeightEnumerator_zero {F ι : Type*} [Field F] [Fintype F] [Finite ι]
    (C : TauCeti.LinearCode F ι) (Q : ℕ) :
    jurriusWeightEnumerator C 0 Q = 1 := by
  rw [jurriusWeightEnumerator_def, Finset.sum_eq_single 0]
  · simp [higherWeightCount_zero_left]
  · intro r _ hr0
    rw [higherWeightCount_eq_zero_of_pos_zero C (Nat.pos_of_ne_zero hr0), zero_mul]
  · simp

end HigherWeightCounts

/-! ### 2. Carrier bridge and tensor-product / coordinate equivalences for scalar extensions -/

section ScalarExtendEquivs

/-- Carrier identification between `CodingTheory.scalarExtend` and the canonical
`TauCeti.LinearCode.extensionCode`. -/
theorem scalarExtend_eq_extensionCode {F ι : Type*} [Field F] (E : Type*) [Field E]
    [Algebra F E] (C : TauCeti.LinearCode F ι) :
    scalarExtend E C = C.extensionCode E := by
  rw [scalarExtend_def, TauCeti.LinearCode.extensionCode_def]
  congr 1
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩⟩

/-- Canonical `E`-linear equivalence identifying `E ⊗[F] C` with `scalarExtend E C` via
`e ⊗ₜ[F] c ↦ e • (algebraMap F E ∘ c.1)`. -/
noncomputable def scalarExtendEquivTensorProduct {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : TauCeti.LinearCode F ι) :
    (E ⊗[F] C) ≃ₗ[E] scalarExtend E C :=
  (C.extensionCodeEquivTensorProduct E).trans
    (LinearEquiv.ofEq _ _ (scalarExtend_eq_extensionCode E C).symm)

/-- Action of `CodingTheory.scalarExtendEquivTensorProduct` on a pure tensor `e ⊗ₜ[F] c`. -/
@[simp]
theorem scalarExtendEquivTensorProduct_tmul {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : TauCeti.LinearCode F ι) (e : E) (c : C) :
    ((scalarExtendEquivTensorProduct E C (e ⊗ₜ[F] c)) : ι → E) =
      e • (algebraMap F E ∘ c.val) := by
  exact C.extensionCodeEquivTensorProduct_tmul E e c

/-- `E`-linear equivalence identifying `scalarExtend E C` with `Fin (Module.finrank F C) → E`
using `Module.finBasis F C`. -/
noncomputable def scalarExtendEquivPi {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : TauCeti.LinearCode F ι) :
    scalarExtend E C ≃ₗ[E] (Fin (Module.finrank F C) → E) :=
  (LinearEquiv.ofEq _ _ (scalarExtend_eq_extensionCode E C)).trans (C.extensionCodeEquivPi E)

/-- Coordinate evaluation of `CodingTheory.scalarExtendEquivPi`. -/
theorem scalarExtendEquivPi_apply {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : TauCeti.LinearCode F ι)
    (y : scalarExtend E C) (j : Fin (Module.finrank F C)) :
    scalarExtendEquivPi E C y j =
      C.extensionCodeEquivPi E ⟨y.val, (scalarExtend_eq_extensionCode E C) ▸ y.property⟩ j := by
  dsimp [scalarExtendEquivPi]
  exact congrArg (fun z ↦ C.extensionCodeEquivPi E z j) (Subtype.ext rfl)

/-- Explicit expansion of `(scalarExtendEquivPi E C).symm α` as an `E`-linear combination of
the lifted `F`-basis `Module.finBasis F C`. -/
theorem val_scalarExtendEquivPi_symm {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : TauCeti.LinearCode F ι)
    (α : Fin (Module.finrank F C) → E) :
    ((scalarExtendEquivPi E C).symm α : ι → E) =
      ∑ j : Fin (Module.finrank F C), α j • (algebraMap F E ∘ (Module.finBasis F C j).val) :=
  C.val_extensionCodeEquivPi_symm E α

/-- Given a finite `F`-basis `B` of `E`, `scalarExtend E C` is `F`-linearly equivalent to
`κ → C` via coordinate projections. -/
noncomputable def scalarExtendEquivPiOfBasis {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] [Fintype κ] (B : Module.Basis κ F E) (C : TauCeti.LinearCode F ι) :
    scalarExtend E C ≃ₗ[F] (κ → C) :=
  let e := ((LinearEquiv.ofEq _ _ (scalarExtend_eq_extensionCode E C)).restrictScalars F).trans
    (C.extensionCodeEquivPiOfBasis B)
  { toFun := fun w s ↦
      ⟨fun i ↦ B.coord s (w.val i), (mem_scalarExtend_iff_forall_coord B).mp w.property s⟩
    map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
    map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _)
    invFun := e.symm
    left_inv := fun w ↦ by
      have h : (fun s ↦ ⟨fun i ↦ B.coord s (w.val i),
          (mem_scalarExtend_iff_forall_coord B).mp w.property s⟩) = e w :=
        funext fun s ↦ Subtype.ext (funext fun i ↦
          (C.extensionCodeEquivPiOfBasis_apply B
            ⟨w.val, (scalarExtend_eq_extensionCode E C) ▸ w.property⟩ s i).symm)
      dsimp
      rw [h, e.symm_apply_apply]
    right_inv := fun f ↦ funext fun s ↦ Subtype.ext <| funext fun i ↦ by
      have h1 : B.coord s ((e.symm f).val i) = ((e (e.symm f) s : C) : ι → F) i :=
        (C.extensionCodeEquivPiOfBasis_apply B
          ⟨(e.symm f).val, (scalarExtend_eq_extensionCode E C) ▸ (e.symm f).property⟩ s i).symm
      dsimp
      rw [h1, e.apply_symm_apply] }

/-- Coordinate evaluation of `CodingTheory.scalarExtendEquivPiOfBasis`. -/
@[simp]
theorem scalarExtendEquivPiOfBasis_apply {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] [Fintype κ] (B : Module.Basis κ F E) (C : TauCeti.LinearCode F ι)
    (y : scalarExtend E C) (s : κ) (i : ι) :
    ((scalarExtendEquivPiOfBasis B C y s : C) : ι → F) i = B.coord s (y.val i) := by
  rfl

/-- Inverse formula for `CodingTheory.scalarExtendEquivPiOfBasis`. -/
@[simp]
theorem coe_scalarExtendEquivPiOfBasis_symm {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] [Fintype κ] (B : Module.Basis κ F E) (C : TauCeti.LinearCode F ι)
    (f : κ → C) (i : ι) :
    (((scalarExtendEquivPiOfBasis B C).symm f : scalarExtend E C) : ι → E) i =
      ∑ s : κ, (f s).val i • B s := by
  dsimp [scalarExtendEquivPiOfBasis]
  exact C.coe_extensionCodeEquivPiOfBasis_symm B f i

end ScalarExtendEquivs

/-! ### 3. Jurrius's weight enumerator identity -/

section JurriusIdentity

/-- **Jurrius's weight enumerator identity**: for every linear code `C : TauCeti.LinearCode F ι`
over a finite field `F`, finite field extension `E / F`, finite coordinate set `ι`, and weight
`w : ℕ`, `(scalarExtend E C : Set (ι → E)).weightDistribution w` equals
`jurriusWeightEnumerator C w (Fintype.card E)`. -/
theorem weightDistribution_scalarExtend_eq_jurriusWeightEnumerator {F E ι : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (w : ℕ) :
    (scalarExtend E C : Set (ι → E)).weightDistribution w =
      jurriusWeightEnumerator C w (Fintype.card E) := by
  rw [scalarExtend_eq_extensionCode,
    TauCeti.LinearCode.weightDistribution_extensionCode_eq_sum_subcodeSupport,
    jurriusWeightEnumerator_def]
  rfl

end JurriusIdentity

/-! ### 4. Boundary specializations and concrete witness -/

section SpecializationsAndWitness

/-- Extending scalars from `F` to `F` itself leaves every linear code unchanged. -/
@[simp]
theorem scalarExtend_self {F ι : Type*} [Field F] (C : TauCeti.LinearCode F ι) :
    scalarExtend F C = C := by
  rw [scalarExtend_eq_extensionCode, TauCeti.LinearCode.extensionCode_self]

/-- The extended code `scalarExtend E C` always contains a unique codeword of weight `0`. -/
theorem weightDistribution_scalarExtend_zero {F E ι : Type*} [Field F] [Field E] [DecidableEq E]
    [Algebra F E] [Fintype ι] (C : TauCeti.LinearCode F ι) :
    (scalarExtend E C : Set (ι → E)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero (scalarExtend E C).zero_mem

/-- Algebraic specialization of `jurriusWeightEnumerator` at `Q = Fintype.card F`: terms with
`r ≥ 2` vanish at the `i = 1` factor, recovering `(C : Set (ι → F)).weightDistribution w`. -/
theorem jurriusWeightEnumerator_self {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) (w : ℕ) :
    jurriusWeightEnumerator C w (Fintype.card F) = (C : Set (ι → F)).weightDistribution w := by
  rw [jurriusWeightEnumerator_def]
  have hsplit : ∑ r ∈ Finset.range (Module.finrank F C + 1),
      higherWeightCount C r w * ∏ i ∈ Finset.range r, (Fintype.card F - Fintype.card F ^ i) =
      higherWeightCount C 0 w + (Fintype.card F - 1) * higherWeightCount C 1 w := by
    by_cases hdim0 : Module.finrank F C = 0
    · rw [hdim0, Finset.sum_range_one]
      simp [higherWeightCount_eq_zero_of_finrank_lt (C := C) (r := 1) (by omega)]
    · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ Module.finrank F C + 1)]
      have htail : ∑ r ∈ Finset.Ico 2 (Module.finrank F C + 1), higherWeightCount C r w *
          ∏ i ∈ Finset.range r, (Fintype.card F - Fintype.card F ^ i) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hprod0 : ∏ i ∈ Finset.range r, (Fintype.card F - Fintype.card F ^ i) = 0 :=
            Finset.prod_eq_zero (i := 1)
              (Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hr).1; omega))
              (by simp)
          rw [hprod0, mul_zero]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
      simp [mul_comm]
  rw [hsplit]
  by_cases hw : w = 0
  · subst hw
    rw [higherWeightCount_zero_left, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      higherWeightCount_one_zero, mul_zero, add_zero, Set.weightDistribution_zero C.zero_mem]
  · rw [higherWeightCount_zero_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hw), zero_add,
      mul_higherWeightCount_one C hw]

/-- Self-extension weight distribution identity `(scalarExtend F C).weightDistribution w =
C.weightDistribution w`. -/
theorem weightDistribution_scalarExtend_self {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) (w : ℕ) :
    (scalarExtend F C : Set (ι → F)).weightDistribution w =
      (C : Set (ι → F)).weightDistribution w := by
  rw [scalarExtend_self]

/-- Matching Jurrius weight enumerator evaluation for `TauCeti.repetitionCode (ZMod 2) (Fin 2)`
at `Q = Fintype.card (GaloisField 2 2)`, computed directly from higher weight counts. -/
theorem jurriusWeightEnumerator_repetitionCode_fin_two_gf4 (w : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    jurriusWeightEnumerator (TauCeti.repetitionCode (ZMod 2) (Fin 2)) w
      (Fintype.card (GaloisField 2 2)) =
      if w = 0 then 1 else if w = 2 then 3 else 0 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let C := TauCeti.repetitionCode (ZMod 2) (Fin 2)
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [TauCeti.natCard_repetitionCode, Nat.card_zmod] at hpow
  have hdim : Module.finrank (ZMod 2) C = 1 :=
    Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hpow.symm)
  have hcardE : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  rw [jurriusWeightEnumerator_def, hdim, hcardE, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.prod_range_zero, Finset.prod_range_one, mul_one, pow_zero,
    higherWeightCount_zero_left]
  by_cases hw : w = 0
  · subst hw
    simp [higherWeightCount_one_zero]
  · have hmul := mul_higherWeightCount_one C hw
    rw [ZMod.card 2] at hmul
    simp only [Nat.reduceSub, one_mul] at hmul
    have hcw := TauCeti.weightDistribution_eq_of_constant_weight
      (C := (C : Set (Fin 2 → ZMod 2))) (d := 2) (Set.toFinite _) C.zero_mem
      (fun x hx hx0 ↦ by
        obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode _ _).mp hx
        have ha0 : a ≠ 0 := fun ha ↦ hx0 (by simp [ha])
        rw [TauCeti.hammingNorm_const, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0),
          Fintype.card_fin]) w
    have hcardC : Nat.card (C : Set (Fin 2 → ZMod 2)) = 2 := by
      change Nat.card C = 2
      rw [TauCeti.natCard_repetitionCode, Nat.card_zmod]
    rw [hmul, hcw, hcardC]
    by_cases hw2 : w = 2 <;> simp [hw, hw2]

/-- Concrete witness over `GaloisField 2 2`: the scalar extension of the `[2, 1, 2]_2`
repetition code has weight distribution `1` at weight `0`, `3` at weight `2`, and `0` elsewhere. -/
theorem weightDistribution_scalarExtend_repetitionCode_fin_two_gf4 (w : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    (scalarExtend (GaloisField 2 2) (TauCeti.repetitionCode (ZMod 2) (Fin 2)) :
      Set (Fin 2 → GaloisField 2 2)).weightDistribution w =
      if w = 0 then 1 else if w = 2 then 3 else 0 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  rw [weightDistribution_scalarExtend_eq_jurriusWeightEnumerator]
  exact jurriusWeightEnumerator_repetitionCode_fin_two_gf4 w

end SpecializationsAndWitness

end CodingTheory
