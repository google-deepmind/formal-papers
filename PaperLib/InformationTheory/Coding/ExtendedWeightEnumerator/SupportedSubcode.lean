module

public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Ambient Supported Subcodes, Support Duality, and Extension Codes

This module develops the algebraic and combinatorial theory of ambient supported subcodes,
Ravagnani's support-duality theorem, scalar extensions of linear codes along arbitrary field
extensions, generator-matrix base change, and the basis-expansion row-codeword matrix isomorphism:

1. **Ambient supported subcodes and shortening isomorphism**:
   - `TauCeti.LinearCode.supportedSubcode`: the ambient subcode
     $\mathcal{C}(S) = \{x \in \mathcal{C} : \forall i \notin S,\, x_i = 0\} \le R^\iota$.
   - `TauCeti.LinearCode.supportedSubcodeEquivShorten`: canonical $F$-linear isomorphism
     $\mathcal{C}(S) \simeq_F \mathrm{shorten}\,\mathcal{C}\,S$ preserving dimension and
     cardinality.
2. **Ravagnani support duality**:
   - `InformationTheory.finrank_shorten_add_natCard_compl`,
     `InformationTheory.finrank_shorten_finset_add_card_sub`,
     `TauCeti.LinearCode.finrank_supportedSubcode_add_natCard_compl`,
     `TauCeti.LinearCode.finrank_supportedSubcode_finset_add_card_sub`,
     `TauCeti.LinearCode.natCard_supportedSubcode_mul_pow_natCard_compl`, and
     `TauCeti.LinearCode.natCard_supportedSubcode_finset_mul_pow_sub`: Ravagnani's support-duality
     identities relating shortened and ambient supported subcodes of $\mathcal{C}$ and
     $\mathcal{C}^\perp$.
3. **Extension codes and row-codeword matrix representations**:
   - `TauCeti.LinearCode.extensionCode`: the extension code $\mathcal{C} \otimes_F E \le E^\iota$
     spanned over $E$ by coordinatewise images of $\mathcal{C}$, commuting with generator matrices
     (`Matrix.generatedBy_map_algebraMap`) and preserving basis and dimension
     (`TauCeti.LinearCode.extensionCodeBasis`, `TauCeti.LinearCode.finrank_extensionCode`).
   - `TauCeti.LinearCode.rowCodewordSubmodule` and `TauCeti.LinearCode.extensionCodeMatrixEquiv`:
     expanding coordinates in an $F$-basis $b$ of $E$ identifies $\mathcal{C} \otimes_F E$
     $F$-linearly with matrices whose rows belong to $\mathcal{C}$, yielding the Jurrius--Pellikaan
     support equivalence (`TauCeti.LinearCode.forall_notMem_eq_zero_iff_extensionCodeMatrixEquiv`),
     commutativity with `supportedSubcode` (`TauCeti.LinearCode.extensionCode_supportedSubcode`),
     and $|\mathcal{C}_E(S)| = |\mathcal{C}(S)|^{[E : F]}$
     (`TauCeti.LinearCode.natCard_supportedSubcode_extensionCode`).

## Main declarations

* `TauCeti.LinearCode.supportedSubcode`, `TauCeti.LinearCode.supportedSubcodeEquivShorten`,
  `TauCeti.LinearCode.finrank_supportedSubcode_eq_finrank_shorten`,
  `TauCeti.LinearCode.natCard_supportedSubcode_eq_natCard_shorten`,
  `TauCeti.LinearCode.finrank_puncture_add_finrank_supportedSubcode_compl`.
* `InformationTheory.finrank_shorten_add_natCard_compl`,
  `InformationTheory.finrank_shorten_finset_add_card_sub`,
  `TauCeti.LinearCode.finrank_supportedSubcode_add_natCard_compl`,
  `TauCeti.LinearCode.finrank_supportedSubcode_finset_add_card_sub`,
  `TauCeti.LinearCode.natCard_supportedSubcode_mul_pow_natCard_compl`,
  `TauCeti.LinearCode.natCard_supportedSubcode_finset_mul_pow_sub`.
* `TauCeti.LinearCode.extensionCode`, `Matrix.generatedBy_map_algebraMap`,
  `TauCeti.LinearCode.extensionCodeBasis`, `TauCeti.LinearCode.finrank_extensionCode`,
  `TauCeti.LinearCode.rowCodewordSubmodule`, `TauCeti.LinearCode.extensionCodeMatrixEquiv`,
  `TauCeti.LinearCode.forall_notMem_eq_zero_iff_extensionCodeMatrixEquiv`,
  `TauCeti.LinearCode.supportedSubcodeExtensionEquivPi`,
  `TauCeti.LinearCode.extensionCode_supportedSubcode`,
  `TauCeti.LinearCode.natCard_supportedSubcode_extensionCode`.

## Verification status

All declarations in this module are proved without `sorry` under standard Lean axioms.

## References

* Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi, *The DNA Coverage Depth Problem: Duality,
  Weight Distributions, and Applications*, arXiv:2603.06489 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Submodule
open scoped BigOperators

/-! ### 1. Ambient supported subcodes and shortening isomorphism -/

namespace TauCeti.LinearCode

open TauCeti

section SupportedSubcodeSemiring

variable {R ι : Type*} [Semiring R]

/-- The ambient subcode $\mathcal{C}(s) = \{x \in \mathcal{C} : \forall i \notin s,\, x_i = 0\}$
consisting of codewords of `C` vanishing outside the coordinate set `s`. -/
def supportedSubcode (C : LinearCode R ι) (s : Set ι) : LinearCode R ι :=
  C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule R R)

/-- Definitional formula for `TauCeti.LinearCode.supportedSubcode` as an intersection with the
coordinate-vanishing submodule on `sᶜ`. -/
theorem supportedSubcode_def (C : LinearCode R ι) (s : Set ι) :
    C.supportedSubcode s = C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule R R) := (rfl)

@[simp, grind =]
theorem mem_supportedSubcode {C : LinearCode R ι} {s : Set ι} {x : ι → R} :
    x ∈ C.supportedSubcode s ↔ x ∈ C ∧ ∀ i ∉ s, x i = 0 := by
  simp [supportedSubcode_def, Submodule.mem_pi]

/-- Explicit carrier description of `C.supportedSubcode s`. -/
theorem coe_supportedSubcode (C : LinearCode R ι) (s : Set ι) :
    (C.supportedSubcode s : Set (ι → R)) = {x ∈ C | ∀ i ∉ s, x i = 0} := by
  ext x; exact mem_supportedSubcode

/-- Every codeword in `C.supportedSubcode s` belongs to `C`. -/
theorem supportedSubcode_le (C : LinearCode R ι) (s : Set ι) : C.supportedSubcode s ≤ C :=
  inf_le_left

/-- `supportedSubcode` is monotone in both the code and the retained coordinate set. -/
theorem supportedSubcode_mono {C D : LinearCode R ι} {s t : Set ι} (hCD : C ≤ D) (hst : s ⊆ t) :
    C.supportedSubcode s ≤ D.supportedSubcode t := fun _ hx ↦
  mem_supportedSubcode.mpr ⟨hCD (mem_supportedSubcode.mp hx).1,
    fun i hit ↦ (mem_supportedSubcode.mp hx).2 i fun his ↦ hit (hst his)⟩

/-- Supporting on the empty coordinate set yields the zero code `⊥`. -/
@[simp]
theorem supportedSubcode_empty (C : LinearCode R ι) : C.supportedSubcode ∅ = ⊥ := by
  ext x
  simp only [mem_supportedSubcode, Set.mem_empty_iff_false, not_false_eq_true, forall_const,
    Submodule.mem_bot, funext_iff, Pi.zero_apply, and_iff_right_iff_imp]
  intro hx
  convert C.zero_mem
  ext i; exact hx i

/-- Supporting on `Set.univ` recovers the code `C` itself. -/
@[simp]
theorem supportedSubcode_univ (C : LinearCode R ι) : C.supportedSubcode Set.univ = C := by
  ext x; simp

/-- Supporting the zero code `⊥` on any set gives `⊥`. -/
@[simp]
theorem supportedSubcode_bot (s : Set ι) : (⊥ : LinearCode R ι).supportedSubcode s = ⊥ := by
  ext x
  simp only [mem_supportedSubcode, Submodule.mem_bot]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i _ ↦ by simp [h]⟩⟩

/-- `supportedSubcode` commutes with intersections of codes. -/
@[simp]
theorem supportedSubcode_inf (C D : LinearCode R ι) (s : Set ι) :
    (C ⊓ D).supportedSubcode s = C.supportedSubcode s ⊓ D.supportedSubcode s := by
  ext x; simp only [mem_supportedSubcode, Submodule.mem_inf]; tauto

end SupportedSubcodeSemiring

section SupportedSubcodeField

variable {F ι : Type*} [Field F]

/-- Canonical $F$-linear isomorphism between the ambient supported subcode `C.supportedSubcode s`
and the shortened code `TauCeti.shorten C s`, given in the forward direction by coordinate
restriction to `s` and in the inverse direction by zero-extension outside `s`. -/
noncomputable def supportedSubcodeEquivShorten (C : LinearCode F ι) (s : Set ι) :
    C.supportedSubcode s ≃ₗ[F] TauCeti.shorten C s where
  toFun x := ⟨fun j : s ↦ x.val j,
    mem_shorten.mpr ⟨x.val, (mem_supportedSubcode.mp x.property).1,
      (mem_supportedSubcode.mp x.property).2,
      fun _ ↦ rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨Subtype.val.extend y.val 0, mem_supportedSubcode.mpr
    ⟨mem_shorten_iff_extend_mem.mp y.property, fun i hi ↦ by
      rw [Function.extend_val_apply' hi, Pi.zero_apply]⟩⟩
  left_inv x := by
    ext i
    dsimp only
    by_cases hi : i ∈ s
    · exact Subtype.val_injective.extend_apply (fun j : s ↦ x.val j) 0 ⟨i, hi⟩
    · rw [Function.extend_val_apply' hi, Pi.zero_apply, (mem_supportedSubcode.mp x.property).2 i hi]
  right_inv y := by
    ext j
    exact Subtype.val_injective.extend_apply y.val 0 j

@[simp, grind =]
theorem coe_supportedSubcodeEquivShorten_apply (C : LinearCode F ι) (s : Set ι)
    (x : C.supportedSubcode s) (j : s) :
    (C.supportedSubcodeEquivShorten s x : s → F) j = x.val j := (rfl)

@[simp, grind =]
theorem coe_supportedSubcodeEquivShorten_symm_apply (C : LinearCode F ι) (s : Set ι)
    (y : TauCeti.shorten C s) :
    ((C.supportedSubcodeEquivShorten s).symm y : ι → F) = Subtype.val.extend y.val 0 := (rfl)

/-- The ambient supported subcode `C.supportedSubcode s` and the shortened code
`TauCeti.shorten C s` have the same vector-space dimension over `F`. -/
theorem finrank_supportedSubcode_eq_finrank_shorten (C : LinearCode F ι) (s : Set ι) :
    Module.finrank F (C.supportedSubcode s) = Module.finrank F (TauCeti.shorten C s) :=
  (C.supportedSubcodeEquivShorten s).finrank_eq

/-- The ambient supported subcode `C.supportedSubcode s` and the shortened code
`TauCeti.shorten C s` have the same `Nat.card`. -/
theorem natCard_supportedSubcode_eq_natCard_shorten (C : LinearCode F ι) (s : Set ι) :
    Nat.card (C.supportedSubcode s) = Nat.card (TauCeti.shorten C s) :=
  Nat.card_congr (C.supportedSubcodeEquivShorten s).toEquiv

/-- Rank--nullity for coordinate restriction to `s` expressed via the ambient supported subcode on
`sᶜ`: `dim (puncture C s) + dim (C.supportedSubcode sᶜ) = dim C`. -/
theorem finrank_puncture_add_finrank_supportedSubcode_compl (C : LinearCode F ι)
    [FiniteDimensional F C] (s : Set ι) :
    Module.finrank F (TauCeti.puncture C s) + Module.finrank F (C.supportedSubcode sᶜ) =
      Module.finrank F C := by
  rw [finrank_supportedSubcode_eq_finrank_shorten]
  exact finrank_puncture_add_finrank_shorten_compl C s

end SupportedSubcodeField

end TauCeti.LinearCode

/-! ### 2. Ravagnani support duality -/

namespace InformationTheory

open TauCeti

variable {F ι : Type*} [Field F] [Fintype ι]

/-- **Ravagnani's Support-Duality Formula** (shortening form): for any linear code
`C : LinearCode F ι` on a finite coordinate set `ι` and any subset `s : Set ι`,
`dim (shorten C s) + |sᶜ| = dim C + dim (shorten C^⊥ sᶜ)`. -/
theorem finrank_shorten_add_natCard_compl (C : LinearCode F ι) (s : Set ι) :
    Module.finrank F (TauCeti.shorten C s) + Nat.card (sᶜ : Set ι) =
      Module.finrank F C + Module.finrank F (TauCeti.shorten C.euclideanDual sᶜ) := by
  classical
  have hrn := finrank_shorten_add_finrank_puncture_compl C s
  have hdual : (TauCeti.puncture C sᶜ).euclideanDual = TauCeti.shorten C.euclideanDual sᶜ :=
    euclideanDual_puncture sᶜ C
  have horth := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C sᶜ)
  rw [hdual, Fintype.card_eq_nat_card] at horth
  omega

/-- **Ravagnani's Support-Duality Formula** for a finite coordinate subset `S : Finset ι`
(shortening form). -/
theorem finrank_shorten_finset_add_card_sub (C : LinearCode F ι) (S : Finset ι) :
    Module.finrank F (TauCeti.shorten C (S : Set ι)) + (Fintype.card ι - S.card) =
      Module.finrank F C + Module.finrank F (TauCeti.shorten C.euclideanDual (S : Set ι)ᶜ) := by
  have hcard : Nat.card ((S : Set ι)ᶜ : Set ι) = Fintype.card ι - S.card := by
    classical
    rw [← Finset.coe_compl, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_compl]
  rw [← hcard]
  exact finrank_shorten_add_natCard_compl C (S : Set ι)

end InformationTheory

namespace TauCeti.LinearCode

open TauCeti

section RavagnaniSupportDuality

variable {F ι : Type*} [Field F] [Fintype ι]

private lemma natCard_compl_coe_finset (S : Finset ι) :
    Nat.card ((S : Set ι)ᶜ : Set ι) = Fintype.card ι - S.card := by
  classical
  rw [← Finset.coe_compl, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_compl]

/-- **Ravagnani's Support-Duality Formula** (ambient supported-subcode form): for any linear code
`C : LinearCode F ι` on a finite coordinate set `ι` and any subset `s : Set ι`,
`dim (C.supportedSubcode s) + |sᶜ| = dim C + dim (C^⊥.supportedSubcode sᶜ)`. -/
theorem finrank_supportedSubcode_add_natCard_compl (C : LinearCode F ι) (s : Set ι) :
    Module.finrank F (C.supportedSubcode s) + Nat.card (sᶜ : Set ι) =
      Module.finrank F C + Module.finrank F (LinearCode.supportedSubcode C.euclideanDual sᶜ) := by
  rw [finrank_supportedSubcode_eq_finrank_shorten, finrank_supportedSubcode_eq_finrank_shorten]
  exact InformationTheory.finrank_shorten_add_natCard_compl C s

/-- **Ravagnani's Support-Duality Formula** for a finite coordinate subset `S : Finset ι`
(ambient supported-subcode form). -/
theorem finrank_supportedSubcode_finset_add_card_sub (C : LinearCode F ι) (S : Finset ι) :
    Module.finrank F (C.supportedSubcode (S : Set ι)) + (Fintype.card ι - S.card) =
      Module.finrank F C +
        Module.finrank F (LinearCode.supportedSubcode C.euclideanDual (S : Set ι)ᶜ) := by
  rw [← natCard_compl_coe_finset S]
  exact finrank_supportedSubcode_add_natCard_compl C (S : Set ι)

/-- Finite-field cardinality form of **Ravagnani's Support-Duality Formula** for any subset
`s : Set ι`: `|C(s)| * |F|^|sᶜ| = |C| * |C^⊥(sᶜ)|`. -/
theorem natCard_supportedSubcode_mul_pow_natCard_compl [Fintype F]
    (C : LinearCode F ι) (s : Set ι) :
    Nat.card (C.supportedSubcode s) * Fintype.card F ^ Nat.card (sᶜ : Set ι) =
      Nat.card C * Nat.card (LinearCode.supportedSubcode C.euclideanDual sᶜ) := by
  have hcard : ∀ W : Submodule F (ι → F), Nat.card W = Fintype.card F ^ Module.finrank F W :=
    fun W ↦ by rw [Module.natCard_eq_pow_finrank (K := F) (V := W), Nat.card_eq_fintype_card]
  rw [hcard (C.supportedSubcode s), hcard C,
    hcard (LinearCode.supportedSubcode C.euclideanDual sᶜ), ← pow_add, ← pow_add,
    finrank_supportedSubcode_add_natCard_compl]

/-- Finite-field cardinality form of **Ravagnani's Support-Duality Formula** for `S : Finset ι`:
`|C(S)| * |F|^(|ι| - |S|) = |C| * |C^⊥(Sᶜ)|`. -/
theorem natCard_supportedSubcode_finset_mul_pow_sub [Fintype F]
    (C : LinearCode F ι) (S : Finset ι) :
    Nat.card (C.supportedSubcode (S : Set ι)) * Fintype.card F ^ (Fintype.card ι - S.card) =
      Nat.card C * Nat.card (LinearCode.supportedSubcode C.euclideanDual (S : Set ι)ᶜ) := by
  rw [← natCard_compl_coe_finset S]
  exact natCard_supportedSubcode_mul_pow_natCard_compl C (S : Set ι)

end RavagnaniSupportDuality

/-! ### 3. Extension codes, generator matrices, and basis-expansion matrix isomorphism -/

section ExtensionCode

variable {F ι : Type*} [Field F]

/-- The extension code $\mathcal{C} \otimes_F E \le E^\iota$ obtained by extending scalars along a
field extension $E / F$, defined directly inside `ι → E` as the $E$-span of the coordinatewise
images `fun i ↦ algebraMap F E (x i)` for `x ∈ C`. -/
def extensionCode (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) : LinearCode E ι :=
  Submodule.span E {y : ι → E | ∃ x ∈ C, y = fun i ↦ algebraMap F E (x i)}

/-- Definitional formula for `TauCeti.LinearCode.extensionCode`. -/
theorem extensionCode_def (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    C.extensionCode E =
      Submodule.span E {y : ι → E | ∃ x ∈ C, y = fun i ↦ algebraMap F E (x i)} := (rfl)

/-- Extending scalars along the identity algebra `F / F` recovers `C`. -/
@[simp]
theorem extensionCode_self (C : LinearCode F ι) : C.extensionCode F = C := by
  rw [extensionCode_def]
  have hset : {y : ι → F | ∃ x ∈ C, y = fun i ↦ algebraMap F F (x i)} = (C : Set (ι → F)) := by
    ext y
    simp only [Set.mem_ofPred, Algebra.algebraMap_self, RingHom.id_apply, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [hset, C.span_eq]

/-- Applying `algebraMap F E` coordinatewise to any codeword of `C` yields a codeword of
`C.extensionCode E`. -/
theorem algebraMap_comp_mem_extensionCode (E : Type*) [Field E] [Algebra F E]
    {C : LinearCode F ι} {x : ι → F} (hx : x ∈ C) :
    (fun i ↦ algebraMap F E (x i)) ∈ C.extensionCode E :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- `extensionCode E` is monotone with respect to code inclusion. -/
theorem extensionCode_mono (E : Type*) [Field E] [Algebra F E] {C D : LinearCode F ι}
    (h : C ≤ D) : C.extensionCode E ≤ D.extensionCode E :=
  Submodule.span_mono fun _ ⟨x, hx, hy⟩ ↦ ⟨x, h hx, hy⟩

/-- Extending scalars on the zero code `⊥` gives the zero code `⊥`. -/
@[simp]
theorem extensionCode_bot (E : Type*) [Field E] [Algebra F E] :
    (⊥ : LinearCode F ι).extensionCode E = ⊥ := by
  rw [extensionCode_def, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  rw [(Submodule.mem_bot (R := F)).mp hx]
  ext i; simp

/-- Extending scalars on an $F$-span equals the $E$-span of the coordinatewise mapped generators. -/
theorem extensionCode_span (E : Type*) [Field E] [Algebra F E] (s : Set (ι → F)) :
    extensionCode E (Submodule.span F s) =
      Submodule.span E ((fun (x : ι → F) i ↦ algebraMap F E (x i)) '' s) := by
  let φ : (ι → F) →ₗ[F] (ι → E) :=
    { toFun := fun x i ↦ algebraMap F E (x i)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp [Algebra.smul_def] }
  have himg : {y : ι → E | ∃ x ∈ Submodule.span F s, y = fun i ↦ algebraMap F E (x i)} =
      φ '' (Submodule.span F s : Set (ι → F)) := by
    ext y
    simp only [Set.mem_ofPred, Set.mem_image, φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩⟩
  rw [extensionCode_def, himg]
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  have hle : Submodule.span F s ≤
      ((Submodule.span E (φ '' s)).restrictScalars F).comap φ := by
    rw [Submodule.span_le]
    exact fun z hz ↦ Submodule.subset_span ⟨z, hz, rfl⟩
  exact hle hx

/-- Extending scalars commutes with binary suprema of codes. -/
@[simp]
theorem extensionCode_sup (E : Type*) [Field E] [Algebra F E] (C D : LinearCode F ι) :
    (C ⊔ D).extensionCode E = C.extensionCode E ⊔ D.extensionCode E := by
  rw [← C.span_eq, ← D.span_eq, ← Submodule.span_union, extensionCode_span, Set.image_union,
    Submodule.span_union, ← extensionCode_span, ← extensionCode_span, C.span_eq, D.span_eq]

/-- On a finite coordinate set `ι`, extending scalars on the full word space `⊤` yields `⊤`. -/
@[simp]
theorem extensionCode_top (E : Type*) [Field E] [Algebra F E] [Finite ι] :
    (⊤ : LinearCode F ι).extensionCode E = ⊤ := by
  classical
  cases nonempty_fintype ι
  refine top_unique fun y _ ↦ ?_
  have hy : y = ∑ i : ι, y i • (fun j ↦ algebraMap F E ((Pi.single i (1 : F) : ι → F) j)) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro i hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
  rw [hy]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (algebraMap_comp_mem_extensionCode E Submodule.mem_top)

/-- Transporting an $F$-basis `bC` of `C` coordinatewise along `algebraMap F E` produces an
$E$-basis of `C.extensionCode E`. -/
noncomputable def extensionCodeBasis (E : Type*) [Field E] [Algebra F E] {ρ : Type*}
    {C : LinearCode F ι} (bC : Module.Basis ρ F C) :
    Module.Basis ρ E (C.extensionCode E) := by
  let w : ρ → ι → E := fun r i ↦ algebraMap F E ((bC r : C).val i)
  have hli : LinearIndependent E w := by
    rw [linearIndependent_iff']
    intro s c hc r₀ hr₀
    let bE := Module.Basis.ofVectorSpace F E
    apply bE.repr.injective
    rw [map_zero]
    ext α
    have hvec : ∑ r ∈ s, (bE.repr (c r) α) • (bC r : C) = 0 := by
      ext i
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, w] at hci
      have hsmul : ∀ r ∈ s, c r • algebraMap F E ((bC r : C).val i) =
          ((bC r : C).val i) • c r := fun r _ ↦ by
        rw [smul_eq_mul, Algebra.smul_def, mul_comm]
      rw [Finset.sum_congr rfl hsmul] at hci
      have hlin : ∑ r ∈ s, (bE.repr (c r) α) * (bC r : C).val i =
          (bE.coord α) (∑ r ∈ s, ((bC r : C).val i) • c r) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, hci] using hlin
    exact linearIndependent_iff'.mp bC.linearIndependent s (fun r ↦ bE.repr (c r) α) hvec r₀ hr₀
  have hspan : Submodule.span E (Set.range w) = C.extensionCode E := by
    have hC : C = Submodule.span F (Set.range fun r ↦ (bC r : C).val) := by
      have h1 := congrArg (Submodule.map C.subtype) bC.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h1
      exact h1.symm
    conv_rhs => rw [hC]
    rw [extensionCode_span, ← Set.range_comp]
    rfl
  exact (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

@[simp, grind =]
theorem coe_extensionCodeBasis_apply (E : Type*) [Field E] [Algebra F E] {ρ : Type*}
    {C : LinearCode F ι} (bC : Module.Basis ρ F C) (r : ρ) (i : ι) :
    ((C.extensionCodeBasis E bC r : C.extensionCode E) : ι → E) i =
      algebraMap F E ((bC r : C).val i) := by
  simp [extensionCodeBasis]

/-- Extending scalars along any field extension $E / F$ preserves vector-space dimension:
`finrank E (C.extensionCode E) = finrank F C`. -/
@[simp]
theorem finrank_extensionCode (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    Module.finrank E (C.extensionCode E) = Module.finrank F C := by
  let bF := Module.Basis.ofVectorSpace F C
  rw [Module.finrank_eq_nat_card_basis (C.extensionCodeBasis E bF),
    Module.finrank_eq_nat_card_basis bF]

end ExtensionCode

end TauCeti.LinearCode

namespace Matrix

/-- **Generator-matrix compatibility for extension codes**: mapping the entries of a generator
matrix `G : Matrix ρ ι F` along `algebraMap F E` generates `G.generatedBy.extensionCode E`. -/
theorem generatedBy_map_algebraMap {F E ρ ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ρ] (G : Matrix ρ ι F) :
    (G.map (algebraMap F E)).generatedBy = G.generatedBy.extensionCode E := by
  rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows,
    TauCeti.LinearCode.extensionCode_span]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨G.row r, ⟨r, rfl⟩, hr⟩, fun ⟨_, ⟨r, rfl⟩, hr⟩ ↦ ⟨r, hr⟩⟩

end Matrix

namespace TauCeti.LinearCode

open TauCeti

section RowCodewordMatrix

/-- The $R$-submodule of $\kappa \times \iota$ matrices over $R$ whose rows all belong to `C`. -/
def rowCodewordSubmodule {R ι : Type*} [Semiring R] (C : LinearCode R ι) (κ : Type*) :
    Submodule R (Matrix κ ι R) where
  carrier := {M | ∀ r : κ, M.row r ∈ C}
  zero_mem' _ := C.zero_mem
  add_mem' hM hN r := C.add_mem (hM r) (hN r)
  smul_mem' c _ hM r := C.smul_mem c (hM r)

/-- Definitional carrier formula for `TauCeti.LinearCode.rowCodewordSubmodule`. -/
theorem rowCodewordSubmodule_def {R ι : Type*} [Semiring R] (C : LinearCode R ι) (κ : Type*) :
    (C.rowCodewordSubmodule κ : Set (Matrix κ ι R)) = {M | ∀ r : κ, M.row r ∈ C} := (rfl)

@[simp, grind =]
theorem mem_rowCodewordSubmodule {R ι κ : Type*} [Semiring R] {C : LinearCode R ι}
    {M : Matrix κ ι R} :
    M ∈ C.rowCodewordSubmodule κ ↔ ∀ r : κ, M.row r ∈ C := Iff.rfl

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

private lemma repr_row_mem_of_mem_extensionCode [Finite κ] (b : Module.Basis κ F E)
    {C : LinearCode F ι} {y : ι → E} (hy : y ∈ C.extensionCode E) :
    ∀ r : κ, (fun i ↦ b.repr (y i) r) ∈ C := by
  cases nonempty_fintype κ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, hxC, rfl⟩ r
    have hrow : (fun i ↦ b.repr (algebraMap F E (x i)) r) = (b.repr 1 r) • x := by
      ext i
      have h1 : algebraMap F E (x i) = x i • (1 : E) := by rw [Algebra.smul_def, mul_one]
      rw [h1, map_smul, smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    exact hrow ▸ C.smul_mem _ hxC
  · intro r
    have h0 : (fun i : ι ↦ b.repr (0 : E) r) = 0 := by ext i; simp
    exact h0 ▸ C.zero_mem
  · intro y₁ y₂ _ _ ih₁ ih₂ r
    have hadd : (fun i ↦ b.repr ((y₁ + y₂) i) r) =
        (fun i ↦ b.repr (y₁ i) r) + (fun i ↦ b.repr (y₂ i) r) := by ext i; simp
    exact hadd ▸ C.add_mem (ih₁ r) (ih₂ r)
  · intro c y _ ih r
    have hrow : (fun i ↦ b.repr ((c • y) i) r) =
        ∑ s : κ, (b.repr (c * b s) r) • (fun i ↦ b.repr (y i) s) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hmul : ∀ s ∈ (Finset.univ : Finset κ),
          c * (b.repr (y i) s • b s) = (b.repr (y i) s) • (c * b s) := fun s _ ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
      change (b.coord r) (c * y i) = _
      conv_lhs => rw [← b.sum_repr (y i), Finset.mul_sum, Finset.sum_congr rfl hmul, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
    rw [hrow]
    exact Submodule.sum_mem C fun s _ ↦ C.smul_mem _ (ih s)

section FintypeKappa

variable [Fintype κ]

/-- **Basis-expansion $F$-linear isomorphism**: given an $F$-basis `b : Module.Basis κ F E` of a
finite-dimensional field extension $E / F$, expanding each coordinate of `y ∈ C.extensionCode E`
in the basis `b` defines an $F$-linear equivalence onto `C.rowCodewordSubmodule κ`. -/
noncomputable def extensionCodeMatrixEquiv (b : Module.Basis κ F E) (C : LinearCode F ι) :
    C.extensionCode E ≃ₗ[F] C.rowCodewordSubmodule κ where
  toFun y := ⟨Matrix.of fun r i ↦ b.repr (y.val i) r,
    fun r ↦ repr_row_mem_of_mem_extensionCode b y.property r⟩
  map_add' _ _ := by ext r i; simp
  map_smul' _ _ := by ext r i; simp
  invFun M := ⟨fun i ↦ ∑ r : κ, M.val r i • b r, by
    have hsum : (fun i ↦ ∑ r : κ, M.val r i • b r) =
        ∑ r : κ, b r • (fun i ↦ algebraMap F E (M.val r i)) := by
      ext i; simp [Algebra.smul_def, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (algebraMap_comp_mem_extensionCode E (M.property r))⟩
  left_inv y := by ext i; exact b.sum_repr (y.val i)
  right_inv M := by
    ext r i
    change (b.coord r) (∑ s : κ, M.val s i • b s) = M.val r i
    rw [map_sum]
    classical
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

@[simp, grind =]
theorem coe_extensionCodeMatrixEquiv_apply (b : Module.Basis κ F E) (C : LinearCode F ι)
    (y : C.extensionCode E) (r : κ) (i : ι) :
    (C.extensionCodeMatrixEquiv b y : Matrix κ ι F) r i = b.repr (y.val i) r := (rfl)

@[simp, grind =]
theorem coe_extensionCodeMatrixEquiv_symm_apply (b : Module.Basis κ F E) (C : LinearCode F ι)
    (M : C.rowCodewordSubmodule κ) (i : ι) :
    ((C.extensionCodeMatrixEquiv b).symm M : ι → E) i = ∑ r : κ, M.val r i • b r := (rfl)

/-- Coordinatewise zero characterization under `extensionCodeMatrixEquiv`: coordinate `i` of
`y ∈ C.extensionCode E` vanishes if and only if column `i` of `C.extensionCodeMatrixEquiv b y`
vanishes identically. -/
theorem apply_eq_zero_iff_extensionCodeMatrixEquiv (b : Module.Basis κ F E) {C : LinearCode F ι}
    (y : C.extensionCode E) (i : ι) :
    y.val i = 0 ↔ ∀ r : κ, (C.extensionCodeMatrixEquiv b y).val r i = 0 := by
  simp only [coe_extensionCodeMatrixEquiv_apply]
  refine ⟨fun h r ↦ by simp [h], fun h ↦ b.repr.injective ?_⟩
  ext r; simpa using h r

/-- **Jurrius--Pellikaan Support Equivalence**: a codeword `y ∈ C.extensionCode E` vanishes outside
`s` if and only if every row of its basis-expansion matrix `C.extensionCodeMatrixEquiv b y`
vanishes outside `s`. -/
theorem forall_notMem_eq_zero_iff_extensionCodeMatrixEquiv (b : Module.Basis κ F E)
    {C : LinearCode F ι} (y : C.extensionCode E) (s : Set ι) :
    (∀ i ∉ s, y.val i = 0) ↔ ∀ r : κ, ∀ i ∉ s, (C.extensionCodeMatrixEquiv b y).val r i = 0 := by
  simp_rw [apply_eq_zero_iff_extensionCodeMatrixEquiv b y]
  exact ⟨fun h r i hi ↦ h i hi r, fun h i hi r ↦ h r i hi⟩

/-- Restricting `extensionCodeMatrixEquiv b` to codewords supported in `s` yields an $F$-linear
isomorphism `((C.extensionCode E).supportedSubcode s) ≃ₗ[F] (κ → C.supportedSubcode s)`. -/
noncomputable def supportedSubcodeExtensionEquivPi (b : Module.Basis κ F E) (C : LinearCode F ι)
    (s : Set ι) :
    (C.extensionCode E).supportedSubcode s ≃ₗ[F] (κ → C.supportedSubcode s) where
  toFun y := fun r ↦
    ⟨(C.extensionCodeMatrixEquiv b ⟨y.val, (mem_supportedSubcode.mp y.property).1⟩).val.row r,
      mem_supportedSubcode.mpr
        ⟨(C.extensionCodeMatrixEquiv b ⟨y.val, (mem_supportedSubcode.mp y.property).1⟩).property r,
          (forall_notMem_eq_zero_iff_extensionCodeMatrixEquiv b
            ⟨y.val,
              (mem_supportedSubcode.mp y.property).1⟩ s).mp
              (mem_supportedSubcode.mp y.property).2 r⟩⟩
  map_add' _ _ := by ext r i; simp
  map_smul' _ _ := by ext r i; simp
  invFun f :=
    let M : C.rowCodewordSubmodule κ :=
      ⟨Matrix.of fun r i ↦ (f r).val i, fun r ↦ (mem_supportedSubcode.mp (f r).property).1⟩
    ⟨((C.extensionCodeMatrixEquiv b).symm M).val,
      mem_supportedSubcode.mpr
        ⟨((C.extensionCodeMatrixEquiv b).symm M).property,
          (forall_notMem_eq_zero_iff_extensionCodeMatrixEquiv b
            ((C.extensionCodeMatrixEquiv b).symm M) s).mpr fun r i hi ↦ by
              rw [LinearEquiv.apply_symm_apply]
              exact (mem_supportedSubcode.mp (f r).property).2 i hi⟩⟩
  left_inv y := by
    ext i
    exact congrFun (congrArg Subtype.val
      ((C.extensionCodeMatrixEquiv b).symm_apply_apply
        ⟨y.val, (mem_supportedSubcode.mp y.property).1⟩)) i
  right_inv f := by
    ext r i
    let M : C.rowCodewordSubmodule κ :=
      ⟨Matrix.of fun r' i' ↦ (f r').val i', fun r' ↦ (mem_supportedSubcode.mp (f r').property).1⟩
    exact congrFun (congrFun (congrArg Subtype.val
      ((C.extensionCodeMatrixEquiv b).apply_symm_apply M)) r) i

@[simp, grind =]
theorem coe_supportedSubcodeExtensionEquivPi_apply (b : Module.Basis κ F E) (C : LinearCode F ι)
    (s : Set ι) (y : (C.extensionCode E).supportedSubcode s) (r : κ) (i : ι) :
    ((C.supportedSubcodeExtensionEquivPi b s y r : C.supportedSubcode s) : ι → F) i =
      b.repr (y.val i) r := (rfl)

@[simp, grind =]
theorem coe_supportedSubcodeExtensionEquivPi_symm_apply (b : Module.Basis κ F E)
    (C : LinearCode F ι) (s : Set ι) (f : κ → C.supportedSubcode s) (i : ι) :
    (((C.supportedSubcodeExtensionEquivPi b s).symm f :
        (C.extensionCode E).supportedSubcode s) : ι → E) i =
      ∑ r : κ, (f r).val i • b r := (rfl)

end FintypeKappa

end RowCodewordMatrix

/-- Extending scalars commutes with `supportedSubcode` for any field extension $E / F$:
`(C.supportedSubcode s).extensionCode E = (C.extensionCode E).supportedSubcode s`. -/
theorem extensionCode_supportedSubcode {F ι : Type*} [Field F] (E : Type*) [Field E] [Algebra F E]
    (C : LinearCode F ι) (s : Set ι) :
    (C.supportedSubcode s).extensionCode E = (C.extensionCode E).supportedSubcode s := by
  classical
  refine le_antisymm ?_ ?_
  · rw [extensionCode_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_supportedSubcode.mp hx with ⟨hxC, hx0⟩
    exact mem_supportedSubcode.mpr ⟨algebraMap_comp_mem_extensionCode E hxC,
      fun i hi ↦ by simp [hx0 i hi]⟩
  · intro y hy
    rcases mem_supportedSubcode.mp hy with ⟨hyE, hy0⟩
    rw [extensionCode_def, Submodule.mem_span_iff_exists_finset_subset] at hyE
    obtain ⟨c, T, hTsub, _, rfl⟩ := hyE
    choose x hxC hx_eq using fun z (hz : z ∈ T) ↦ hTsub hz
    let b := Module.Basis.ofVectorSpace F E
    let B : Finset (Module.Basis.ofVectorSpaceIndex F E) :=
      T.biUnion fun z ↦ (b.repr (c z)).support
    let w : Module.Basis.ofVectorSpaceIndex F E → ι → F :=
      fun r ↦ ∑ z ∈ T.attach, (b.repr (c z.val) r) • x z.val z.property
    have hwC : ∀ r, w r ∈ C := fun r ↦
      Submodule.sum_mem C fun z _ ↦ C.smul_mem _ (hxC z.val z.property)
    have hy_eq : (∑ z ∈ T, c z • z) =
        ∑ r ∈ B, b r • (fun i ↦ algebraMap F E (w r i)) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, map_sum]
      calc
        ∑ z ∈ T, c z * z i
            = ∑ z ∈ T.attach, c z.val * algebraMap F E (x z.val z.property i) := by
              rw [← Finset.sum_attach T]
              exact Finset.sum_congr rfl fun z _ ↦
                congrArg (c z.val * ·) (congrFun (hx_eq z.val z.property) i)
        _ = ∑ z ∈ T.attach,
              (∑ r ∈ B, b.repr (c z.val) r • b r) * algebraMap F E (x z.val z.property i) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              congr 1
              conv_lhs => rw [← b.linearCombination_repr (c z.val)]
              rw [Finsupp.linearCombination_apply]
              exact Finsupp.sum_of_support_subset _
                (Finset.subset_biUnion_of_mem (fun u ↦ (b.repr (c u)).support) z.property) _
                fun _ _ ↦ zero_smul F _
        _ = ∑ r ∈ B, b r * ∑ z ∈ T.attach,
              algebraMap F E ((b.repr (c z.val) r) * x z.val z.property i) := by
              simp_rw [Finset.sum_mul, Algebra.smul_def, map_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ ↦ by ring
    have hw0 : ∀ r ∈ B, ∀ i ∉ s, w r i = 0 := by
      intro r hrB i hi
      have h0 : ∑ r' ∈ B, w r' i • b r' = 0 := by
        have hi0 := hy0 i hi
        rw [hy_eq] at hi0
        simpa [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def, mul_comm] using hi0
      exact linearIndependent_iff'.mp b.linearIndependent B (fun r' ↦ w r' i) h0 r hrB
    rw [hy_eq]
    exact Submodule.sum_mem _ fun r hrB ↦ Submodule.smul_mem _ _
      (algebraMap_comp_mem_extensionCode E (mem_supportedSubcode.mpr ⟨hwC r, hw0 r hrB⟩))

/-- **Jurrius--Pellikaan Supported-Subcode Cardinality Formula**: over finite fields $E / F$ on any
coordinate set `ι`, `|((C.extensionCode E).supportedSubcode s)| = |C(s)| ^ [E : F]`. -/
theorem natCard_supportedSubcode_extensionCode {F E ι : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (C : LinearCode F ι) (s : Set ι) :
    Nat.card ((C.extensionCode E).supportedSubcode s) =
      Nat.card (C.supportedSubcode s) ^ Module.finrank F E := by
  cases nonempty_fintype F
  cases nonempty_fintype E
  let bE := Module.Basis.ofVectorSpace F E
  have _ : Finite (Module.Basis.ofVectorSpaceIndex F E) := Finite.of_injective bE bE.injective
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex F E) := Fintype.ofFinite _
  have : Module.Finite F E := Module.Finite.of_basis bE
  let b := Module.finBasis F E
  rw [Nat.card_congr (C.supportedSubcodeExtensionEquivPi b s).toEquiv, Nat.card_fun, Nat.card_fin]

end TauCeti.LinearCode
