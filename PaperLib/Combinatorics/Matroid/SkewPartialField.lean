/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.KinserInequality
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Opposite

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Skew Partial Fields, Chain Groups, and Matroid Representability

This module develops skew partial fields $\mathbb{P} = (R, G)$ (`Matroid.SkewPartialField`),
left $R$-chain groups (`Matroid.RChainGroup`), elementary and $G$-primitive chains
(`Matroid.IsElementarySkewChain`, `Matroid.IsGPrimitiveChain`), and $\mathbb{P}$-chain groups
(`Matroid.SkewPartialFieldChainGroup`) following Pendavingh and van Zwam (2013). It proves the
fundamental circuit-axiom theorem that the supports of elementary chains in any $\mathbb{P}$-chain
group on a finite set form the cocircuits of a matroid (`Matroid.skewPartialFieldMatroid`), shows
that finite matroids linearly representable over fields or division rings are representable over the
corresponding full skew partial field
(`Matroid.IsRepresentableOver.isRepresentableOverSkewPartialField`,
`Matroid.IsRepresentableOver.isRepresentableOverSkewPartialField_mop`), defines the open
Kinser-inequality conjecture for skew partial fields (`Matroid.SkewPartialFieldKinserConjecture`),
and gives concrete examples of regular chain groups and of an $R$-chain group that fails to be a
$\mathbb{P}$-chain group.

## Main declarations

- **Skew partial fields and chain groups**: `Matroid.SkewPartialField`,
  `Matroid.fullSkewPartialField`, `Matroid.regularSkewPartialField`, `Matroid.RChainGroup`,
  `Matroid.IsElementarySkewChain`, `Matroid.IsGPrimitiveChain`,
  `Matroid.SkewPartialFieldChainGroup`.
- **Matroid of a $\mathbb{P}$-chain group**: `Matroid.skewPartialFieldMatroid`,
  `Matroid.skewPartialFieldMatroid_ground`, `Matroid.skewPartialFieldMatroid_isCocircuit_iff`,
  `Matroid.skewPartialFieldMatroid_isHyperplane_iff`.
- **$\mathbb{P}$-representability and open conjecture**:
  `Matroid.IsRepresentableOverSkewPartialField`,
  `Matroid.Iso.isRepresentableOverSkewPartialField_iff`,
  `Matroid.IsRepresentableOver.isRepresentableOverSkewPartialField`,
  `Matroid.IsRepresentableOver.isRepresentableOverSkewPartialField_mop`,
  `Matroid.SkewPartialFieldKinserConjecture`,
  `Matroid.SkewPartialFieldKinserConjecture.for_matroid`.
- **Examples**: `Matroid.regularSumZeroChainGroup`,
  `Matroid.regularSumZeroChainGroup_isCocircuit_iff`,
  `Matroid.regularSumZero_isRepresentableOverSkewPartialField`,
  `Matroid.exists_rChainGroup_not_skewPartialFieldChainGroup`.

## References

* Amanda Cameron, *Kinser inequalities and related matroids*, arXiv:1401.0500 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Set Function Submodule

namespace Matroid

/-! ### 1. Skew Partial Fields and Chain Groups -/

section SkewPartialFieldDefs

/-- A *skew partial field* is a pair `(R, G)` where `R` is a (possibly noncommutative) ring and
`G` is a subgroup of the unit group `Rˣ` containing `-1`. -/
@[ext]
structure SkewPartialField (R : Type*) [Ring R] where
  /-- The subgroup `G` of units of `R`. -/
  units : Subgroup Rˣ
  /-- The negative unit `-1` lies in `G`. -/
  neg_one_mem : (-1 : Rˣ) ∈ units

/-- The *full skew partial field* `(R, Rˣ)` associated to any ring `R`. -/
def fullSkewPartialField (R : Type*) [Ring R] : SkewPartialField R where
  units := ⊤
  neg_one_mem := trivial

@[simp]
theorem fullSkewPartialField_units (R : Type*) [Ring R] :
    (fullSkewPartialField R).units = ⊤ := by
  rw [fullSkewPartialField]

/-- The *regular skew partial field* `(ℤ, {1, -1})`, whose unit subgroup is `ℤˣ`. -/
def regularSkewPartialField : SkewPartialField ℤ :=
  fullSkewPartialField ℤ

@[simp]
theorem regularSkewPartialField_units : regularSkewPartialField.units = ⊤ := by
  rw [regularSkewPartialField, fullSkewPartialField]

/-- An *`R`-chain group* on a ground set `E : Set α` is a left `R`-submodule of `α → R` whose
members are supported inside `E`. -/
structure RChainGroup (R : Type*) [Ring R] {α : Type*} (E : Set α) where
  /-- The underlying left `R`-submodule of chains. -/
  carrier : Submodule R (α → R)
  /-- Every chain in the group vanishes outside `E`. -/
  support_subset : ∀ c ∈ carrier, Function.support c ⊆ E

namespace RChainGroup

variable {R : Type*} [Ring R] {α : Type*} {E : Set α}

instance instSetLikeRChainGroup : SetLike (RChainGroup R E) (α → R) where
  coe C := C.carrier
  coe_injective C₁ C₂ h := by
    cases C₁; cases C₂
    congr 1
    exact SetLike.coe_injective h

@[ext]
theorem ext {C₁ C₂ : RChainGroup R E} (h : ∀ c, c ∈ C₁ ↔ c ∈ C₂) : C₁ = C₂ :=
  SetLike.ext h

/-- Membership in `RChainGroup` is membership in its underlying submodule. -/
theorem mem_iff {C : RChainGroup R E} {c : α → R} : c ∈ C ↔ c ∈ C.carrier := Iff.rfl

/-- The zero chain belongs to every `RChainGroup`. -/
theorem zero_mem (C : RChainGroup R E) : (0 : α → R) ∈ C := C.carrier.zero_mem

/-- Every `RChainGroup` is closed under addition. -/
theorem add_mem (C : RChainGroup R E) {f g : α → R} (hf : f ∈ C) (hg : g ∈ C) :
    f + g ∈ C :=
  C.carrier.add_mem hf hg

/-- Every `RChainGroup` is closed under left scalar multiplication by `R`. -/
theorem smul_mem (C : RChainGroup R E) (r : R) {f : α → R} (hf : f ∈ C) : r • f ∈ C :=
  C.carrier.smul_mem r hf

/-- Every `RChainGroup` is closed under negation. -/
theorem neg_mem (C : RChainGroup R E) {f : α → R} (hf : f ∈ C) : -f ∈ C :=
  C.carrier.neg_mem hf

/-- Every `RChainGroup` is closed under subtraction. -/
theorem sub_mem (C : RChainGroup R E) {f g : α → R} (hf : f ∈ C) (hg : g ∈ C) :
    f - g ∈ C :=
  C.carrier.sub_mem hf hg

/-- The support of any chain in `C` is contained in the ground set `E`. -/
theorem support_subset_ground (C : RChainGroup R E) {c : α → R} (hc : c ∈ C) :
    Function.support c ⊆ E :=
  C.support_subset c hc

/-- Any chain in `C` vanishes outside the ground set `E`. -/
theorem apply_eq_zero_of_notMem (C : RChainGroup R E) {c : α → R} (hc : c ∈ C) {a : α}
    (ha : a ∉ E) : c a = 0 := by
  by_contra hne
  exact ha (C.support_subset c hc hne)

end RChainGroup

/-- A chain `c` in an `R`-chain group `C` is *elementary* if `c ∈ C`, `c ≠ 0`, and no nonzero
chain `c' ∈ C` has strictly smaller support `support c' ⊂ support c`. -/
def IsElementarySkewChain {R : Type*} [Ring R] {α : Type*} {E : Set α}
    (C : RChainGroup R E) (c : α → R) : Prop :=
  c ∈ C ∧ c ≠ 0 ∧ ∀ c' ∈ C, c' ≠ 0 → ¬ (Function.support c' ⊂ Function.support c)

/-- Definitional expansion of `Matroid.IsElementarySkewChain`. -/
theorem isElementarySkewChain_def {R : Type*} [Ring R] {α : Type*} {E : Set α}
    (C : RChainGroup R E) (c : α → R) :
    IsElementarySkewChain C c ↔
      c ∈ C ∧ c ≠ 0 ∧ ∀ c' ∈ C, c' ≠ 0 → ¬ (Function.support c' ⊂ Function.support c) :=
  Iff.rfl

/-- Every elementary chain is a member of `C`. -/
theorem IsElementarySkewChain.mem {R : Type*} [Ring R] {α : Type*} {E : Set α}
    {C : RChainGroup R E} {c : α → R} (hc : IsElementarySkewChain C c) : c ∈ C :=
  hc.1

/-- Every elementary chain is nonzero. -/
theorem IsElementarySkewChain.ne_zero {R : Type*} [Ring R] {α : Type*} {E : Set α}
    {C : RChainGroup R E} {c : α → R} (hc : IsElementarySkewChain C c) : c ≠ 0 :=
  hc.2.1

/-- Every elementary chain has nonempty support contained in `E`. -/
theorem IsElementarySkewChain.support_nonempty {R : Type*} [Ring R] {α : Type*} {E : Set α}
    {C : RChainGroup R E} {c : α → R} (hc : IsElementarySkewChain C c) :
    (Function.support c).Nonempty :=
  Function.support_nonempty_iff.mpr hc.2.1

/-- A chain `c : α → R` is *`G`-primitive* for a skew partial field `P = (R, G)` if every
coordinate `c i` equals `0` or lies in the unit subgroup `P.units`. -/
def IsGPrimitiveChain {R : Type*} [Ring R] (P : SkewPartialField R) {α : Type*}
    (c : α → R) : Prop :=
  ∀ i : α, c i = 0 ∨ ∃ g ∈ P.units, (g : R) = c i

/-- Definitional expansion of `Matroid.IsGPrimitiveChain`. -/
theorem isGPrimitiveChain_def {R : Type*} [Ring R] (P : SkewPartialField R) {α : Type*}
    (c : α → R) :
    IsGPrimitiveChain P c ↔ ∀ i : α, c i = 0 ∨ ∃ g ∈ P.units, (g : R) = c i :=
  Iff.rfl

/-- Every chain over the full skew partial field `fullSkewPartialField K` where `K` is a
division ring is `G`-primitive. -/
theorem IsGPrimitiveChain.of_divisionRing {K : Type*} [DivisionRing K] {α : Type*} (c : α → K) :
    IsGPrimitiveChain (fullSkewPartialField K) c := by
  intro i
  by_cases hi : c i = 0
  · exact Or.inl hi
  · exact Or.inr ⟨Units.mk0 (c i) hi, trivial, rfl⟩

/-- Scaling a `G`-primitive chain on the left by a unit in `P.units` yields a `G`-primitive
chain. -/
theorem IsGPrimitiveChain.smul_unit {R : Type*} [Ring R] {P : SkewPartialField R} {α : Type*}
    {c : α → R} (hc : IsGPrimitiveChain P c) {u : Rˣ} (hu : u ∈ P.units) :
    IsGPrimitiveChain P ((u : R) • c) := by
  intro i
  rcases hc i with hi | ⟨g, hg, hgi⟩
  · left; simp [hi]
  · right; refine ⟨u * g, P.units.mul_mem hu hg, ?_⟩
    simp [hgi]

/-- Negating a `G`-primitive chain yields a `G`-primitive chain (using `-1 ∈ P.units`). -/
theorem IsGPrimitiveChain.neg {R : Type*} [Ring R] {P : SkewPartialField R} {α : Type*}
    {c : α → R} (hc : IsGPrimitiveChain P c) : IsGPrimitiveChain P (-c) := by
  have hsmul : (-c) = ((-1 : Rˣ) : R) • c := by
    ext i; simp
  rw [hsmul]
  exact hc.smul_unit P.neg_one_mem

/-- If `c'` is `G`-primitive for `P` and `r • c' ≠ 0`, then `r • c'` has the exact same support as
`c'`, because every nonzero coordinate of `c'` is a unit in `R`. -/
theorem support_smul_eq_of_isGPrimitiveChain {R : Type*} [Ring R] {P : SkewPartialField R}
    {α : Type*} {c' : α → R} (hc' : IsGPrimitiveChain P c') {r : R} (hne : r • c' ≠ 0) :
    Function.support (r • c') = Function.support c' := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hne (zero_smul R c')
  ext i
  simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, ne_eq]
  constructor
  · intro h hi
    rw [hi, mul_zero] at h
    exact h rfl
  · intro h hmul
    rcases hc' i with hi | ⟨g, -, hgi⟩
    · exact h hi
    · rw [← hgi] at hmul
      have hr : r = 0 := by
        calc
          r = r * ((g : R) * (g⁻¹ : Rˣ)) := by rw [Units.mul_inv, mul_one]
          _ = (r * (g : R)) * (g⁻¹ : Rˣ) := by rw [mul_assoc]
          _ = 0 := by rw [hmul, zero_mul]
      exact hr0 hr

/-- A *`P`-chain group* on `E : Set α` is an `R`-chain group in which every elementary chain is a
left `R`-multiple of a `G`-primitive chain in the group. -/
structure SkewPartialFieldChainGroup {R : Type*} [Ring R] (P : SkewPartialField R)
    {α : Type*} (E : Set α) extends RChainGroup R E where
  /-- Every elementary chain factors as `r • c'` for a `G`-primitive chain `c'` in the group. -/
  elementary_eq_smul_primitive :
    ∀ ⦃c : α → R⦄, IsElementarySkewChain toRChainGroup c →
      ∃ r : R, ∃ c' ∈ toRChainGroup, IsGPrimitiveChain P c' ∧ c = r • c'

namespace SkewPartialFieldChainGroup

variable {R : Type*} [Ring R] {P : SkewPartialField R} {α : Type*} {E : Set α}

instance instSetLikeSkewPartialFieldChainGroup :
    SetLike (SkewPartialFieldChainGroup P E) (α → R) where
  coe C := C.toRChainGroup
  coe_injective C₁ C₂ h := by
    cases C₁ with
    | mk R₁ h₁ =>
      cases C₂ with
      | mk R₂ h₂ =>
        congr 1
        exact SetLike.coe_injective h

@[ext]
theorem ext {C₁ C₂ : SkewPartialFieldChainGroup P E} (h : ∀ c, c ∈ C₁ ↔ c ∈ C₂) : C₁ = C₂ :=
  SetLike.ext h

/-- Membership in `SkewPartialFieldChainGroup` is membership in its underlying `RChainGroup`. -/
theorem mem_iff {C : SkewPartialFieldChainGroup P E} {c : α → R} :
    c ∈ C ↔ c ∈ C.toRChainGroup := Iff.rfl

/-- Every elementary chain `c` in a `P`-chain group `C` shares its support with a `G`-primitive
elementary chain `c' ∈ C`. -/
theorem exists_elementary_isGPrimitiveChain (C : SkewPartialFieldChainGroup P E) {c : α → R}
    (hc : IsElementarySkewChain C.toRChainGroup c) :
    ∃ c' ∈ C.toRChainGroup, IsElementarySkewChain C.toRChainGroup c' ∧
      IsGPrimitiveChain P c' ∧ Function.support c' = Function.support c := by
  obtain ⟨r, c', hc'mem, hc'prim, hceq⟩ := C.elementary_eq_smul_primitive hc
  have hc'ne : c' ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hceq
    exact hc.ne_zero hceq
  have hsupp : Function.support c' = Function.support c := by
    rw [hceq]
    exact (support_smul_eq_of_isGPrimitiveChain hc'prim (hceq ▸ hc.ne_zero)).symm
  refine ⟨c', hc'mem, ⟨hc'mem, hc'ne, fun d hd hdn hslt ↦ ?_⟩, hc'prim, hsupp⟩
  rw [hsupp] at hslt
  exact hc.2.2 d hd hdn hslt

end SkewPartialFieldChainGroup

end SkewPartialFieldDefs

/-! ### 2. The Matroid of a $\mathbb{P}$-Chain Group -/

section SkewPartialFieldMatroid

variable {α : Type*}

private lemma circuit_indep_aug_of_c123 {E : Set α} (hE : E.Finite) (𝒞 : Set α → Prop)
    (hc3 : ∀ ⦃C D e⦄, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∩ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z) :
    ∀ ⦃I J⦄, (I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ I) → (J ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ J) →
      I.ncard < J.ncard →
      ∃ e ∈ J, e ∉ I ∧ (insert e I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ insert e I) := by
  classical
  let Ind : Set α → Prop := fun I ↦ I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ I
  intro I J hI hJ hlt
  let S : Set (Set α) := {K | K ⊆ I ∪ J ∧ Ind K ∧ I.ncard < K.ncard}
  have hSfin : S.Finite :=
    (hE.subset (union_subset hI.1 hJ.1)).finite_subsets.subset fun _ hK ↦ hK.1
  have hJS : J ∈ S := ⟨subset_union_right, hJ, hlt⟩
  obtain ⟨K, hKS, hKmax⟩ :=
    Set.Finite.exists_maximalFor (fun K ↦ (K ∩ I).ncard) S hSfin ⟨J, hJS⟩
  obtain ⟨hKIJ, hKind, hIKcard⟩ := hKS
  have hKfin : K.Finite := hE.subset hKind.1
  by_cases hIK : I ⊆ K
  · have hne : I ≠ K := fun heq ↦ by rw [heq] at hIKcard; exact lt_irrefl _ hIKcard
    obtain ⟨e, heK, heI⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hIK hne)
    have heJ : e ∈ J := (hKIJ heK).resolve_left heI
    exact ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, fun C hC hCI ↦
      hKind.2 C hC (hCI.trans (insert_subset heK hIK))⟩
  · obtain ⟨x, hxI, hxK⟩ := not_subset.mp hIK
    have hxInd : ¬ Ind (insert x K) := fun hind ↦ by
      have hmem : insert x K ∈ S := ⟨insert_subset (Or.inl hxI) hKIJ, hind, by
        rw [ncard_insert_of_notMem hxK hKfin]; exact Nat.lt_succ_of_lt hIKcard⟩
      have hle := hKmax hmem
      dsimp only at hle
      have hinter : (insert x K ∩ I) = insert x (K ∩ I) := by
        ext z; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨hz, hzI⟩ ↦ hz.elim Or.inl fun h ↦ Or.inr ⟨h, hzI⟩,
          fun hz ↦ hz.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hxI⟩)
            fun ⟨hzK, hzI⟩ ↦ ⟨Or.inr hzK, hzI⟩⟩
      have hnotMem : x ∉ K ∩ I := fun h ↦ hxK ((mem_inter_iff x K I).mp h).1
      rw [hinter, ncard_insert_of_notMem hnotMem (hKfin.inter_of_left I)] at hle
      omega
    have hnot : ¬ ∀ C, 𝒞 C → ¬ C ⊆ insert x K := fun h ↦
      hxInd ⟨insert_subset (hI.1 hxI) hKind.1, h⟩
    push Not at hnot
    obtain ⟨C, hC, hCK⟩ := hnot
    have hxC : x ∈ C := by_contra fun hxC ↦
      hKind.2 C hC (subset_sdiff_singleton hCK hxC |>.trans (by simp))
    have hCI : ¬ C ⊆ I := hI.2 C hC
    obtain ⟨y, hyC, hyI⟩ := not_subset.mp hCI
    have hyx : y ≠ x := fun hyx ↦ hyI (hyx ▸ hxI)
    have hyK : y ∈ K := (mem_insert_iff.mp (hCK hyC)).resolve_left hyx
    let K' : Set α := insert x (K \ {y})
    have hK'ind : Ind K' := by
      refine ⟨insert_subset (hI.1 hxI) (sdiff_subset.trans hKind.1), fun D hD hDK' ↦ ?_⟩
      have hxD : x ∈ D := by_contra fun hxD ↦ by
        have hDK : D ⊆ K := fun z hz ↦ by
          rcases mem_insert_iff.mp (hDK' hz) with rfl | hz'
          · exact absurd hz hxD
          · exact hz'.1
        exact hKind.2 D hD hDK
      have hyD : y ∉ D := fun hyD ↦ by
        rcases mem_insert_iff.mp (hDK' hyD) with hyx' | hyKs
        · exact hyx hyx'
        · exact hyKs.2 rfl
      have hCD : C ≠ D := fun heq ↦ hyD (heq ▸ hyC)
      obtain ⟨Z, hZsub, hZ⟩ := hc3 hC hD hCD ⟨hxC, hxD⟩
      refine hKind.2 Z hZ (hZsub.trans fun z hz ↦ ?_)
      have hzK : z ∈ insert x K := (hz.1).elim (fun h ↦ hCK h) fun h ↦
        (hDK' h).elim (fun hzx ↦ hzx ▸ mem_insert x K) (fun hzKs ↦ mem_insert_of_mem x hzKs.1)
      exact (mem_insert_iff.mp hzK).resolve_left hz.2
    have hK'card : K'.ncard = K.ncard := ncard_exchange hxK hyK
    have hK'S : K' ∈ S := ⟨insert_subset (Or.inl hxI) (sdiff_subset.trans hKIJ), hK'ind,
      hK'card.symm ▸ hIKcard⟩
    have hle := hKmax hK'S
    dsimp only at hle
    have hinter : K' ∩ I = insert x (K ∩ I) := by
      ext z; simp only [K', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨hz, hzI⟩ ↦ hz.elim Or.inl fun h ↦ Or.inr ⟨h.1, hzI⟩,
        fun hz ↦ hz.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hxI⟩)
          fun ⟨hzK, hzI⟩ ↦ ⟨Or.inr ⟨hzK, fun hzy ↦ hyI (hzy ▸ hzI)⟩, hzI⟩⟩
    have hnotMem : x ∉ K ∩ I := fun h ↦ hxK ((mem_inter_iff x K I).mp h).1
    rw [hinter, ncard_insert_of_notMem hnotMem (hKfin.inter_of_left I)] at hle
    omega

private def matroidOfCircuits {E : Set α} (hE : E.Finite) (𝒞 : Set α → Prop)
    (hc1 : ¬ 𝒞 ∅)
    (hc3 : ∀ ⦃C D e⦄, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∩ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z) :
    Matroid α :=
  (IndepMatroid.ofFinite hE (fun I ↦ I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ I)
    ⟨empty_subset E, fun _ hC hCE ↦ hc1 ((subset_empty_iff.mp hCE) ▸ hC)⟩
    (fun _ _ ⟨hJE, hJ⟩ hIJ ↦ ⟨hIJ.trans hJE, fun C hC hCI ↦ hJ C hC (hCI.trans hIJ)⟩)
    (circuit_indep_aug_of_c123 hE 𝒞 hc3)
    (fun _ h ↦ h.1)).matroid

private lemma matroidOfCircuits_isCircuit_iff {E : Set α} (hE : E.Finite) (𝒞 : Set α → Prop)
    (hsub : ∀ ⦃C⦄, 𝒞 C → C ⊆ E) (hc1 : ¬ 𝒞 ∅)
    (hc2 : ∀ ⦃C D⦄, 𝒞 C → 𝒞 D → C ⊆ D → C = D)
    (hc3 : ∀ ⦃C D e⦄, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∩ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z)
    (C : Set α) :
    (matroidOfCircuits hE 𝒞 hc1 hc3).IsCircuit C ↔ 𝒞 C := by
  let M := matroidOfCircuits hE 𝒞 hc1 hc3
  have hM_ground : M.E = E := rfl
  have hM_indep : ∀ I, M.Indep I ↔ I ⊆ E ∧ ∀ D, 𝒞 D → ¬ D ⊆ I := fun _ ↦ Iff.rfl
  have hback : ∀ ⦃D⦄, 𝒞 D → M.IsCircuit D := fun D hD ↦ by
    rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff, hM_ground, hM_indep]
    refine ⟨⟨fun ⟨_, h⟩ ↦ h D hD Subset.rfl, hsub hD⟩, fun I hID ↦
      ⟨hID.subset.trans (hsub hD), fun C' hC' hC'I ↦
        hID.not_subset ((hc2 hC' hD (hC'I.trans hID.subset)) ▸ hC'I)⟩⟩
  refine ⟨fun hC ↦ ?_, fun hC ↦ hback hC⟩
  have hdep := hC.dep
  rw [Matroid.dep_iff, hM_ground, hM_indep] at hdep
  have hnot : ¬ ∀ C', 𝒞 C' → ¬ C' ⊆ C := fun h ↦ hdep.1 ⟨hdep.2, h⟩
  push Not at hnot
  obtain ⟨C', hC', hC'C⟩ := hnot
  exact (hback hC').eq_of_subset_isCircuit hC hC'C ▸ hC'

private def cocircuitFamily {R : Type*} [Ring R] {E : Set α} (C : RChainGroup R E) :
    Set α → Prop :=
  fun K ↦ ∃ c, IsElementarySkewChain C c ∧ Function.support c = K

private lemma cocircuitFamily_subset {R : Type*} [Ring R] {E : Set α} (C : RChainGroup R E) :
    ∀ ⦃K⦄, cocircuitFamily C K → K ⊆ E := by
  rintro K ⟨c, hc, rfl⟩
  exact C.support_subset_ground hc.1

private lemma cocircuitFamily_not_empty {R : Type*} [Ring R] {E : Set α} (C : RChainGroup R E) :
    ¬ cocircuitFamily C ∅ := by
  rintro ⟨c, hc, hemp⟩
  obtain ⟨x, hx⟩ := hc.support_nonempty
  rw [hemp] at hx
  exact hx

private lemma cocircuitFamily_antichain {R : Type*} [Ring R] {E : Set α} (C : RChainGroup R E) :
    ∀ ⦃K L⦄, cocircuitFamily C K → cocircuitFamily C L → K ⊆ L → K = L := by
  rintro K L ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ hKL
  by_contra hne
  exact hd.2.2 c hc.1 hc.ne_zero (ssubset_of_subset_of_ne hKL hne)

private lemma cocircuitFamily_elim {R : Type*} [Ring R] {P : SkewPartialField R} {E : Set α}
    (hE : E.Finite) (C : SkewPartialFieldChainGroup P E) :
    ∀ ⦃K L e⦄, cocircuitFamily C.toRChainGroup K → cocircuitFamily C.toRChainGroup L →
      K ≠ L → e ∈ K ∩ L → ∃ Z ⊆ (K ∪ L) \ {e}, cocircuitFamily C.toRChainGroup Z := by
  rintro K L e ⟨c₀, hc₀, rfl⟩ ⟨d₀, hd₀, rfl⟩ hne ⟨heK, heL⟩
  obtain ⟨c, hc_mem, hc_elem, hc_prim, hcsupp⟩ := C.exists_elementary_isGPrimitiveChain hc₀
  obtain ⟨d, hd_mem, -, hd_prim, hdsupp⟩ := C.exists_elementary_isGPrimitiveChain hd₀
  rw [← hcsupp] at heK hne ⊢
  rw [← hdsupp] at heL hne ⊢
  have hnot_sub : ¬ Function.support c ⊆ Function.support d := fun hsub ↦
    hne (cocircuitFamily_antichain C.toRChainGroup ⟨c, hc_elem, rfl⟩ ⟨d₀, hd₀, hdsupp.symm⟩ hsub)
  obtain ⟨f, hf_c, hf_d⟩ := not_subset.mp hnot_sub
  rcases hc_prim e with hec0 | ⟨u, -, hueq⟩
  · exact absurd hec0 heK
  rcases hd_prim e with hed0 | ⟨v, -, hveq⟩
  · exact absurd hed0 heL
  rcases hc_prim f with hfc0 | ⟨w, -, hweq⟩
  · exact absurd hfc0 hf_c
  let z : α → R := ((u⁻¹ : Rˣ) : R) • c - ((v⁻¹ : Rˣ) : R) • d
  have hz_mem : z ∈ C.toRChainGroup :=
    C.toRChainGroup.sub_mem (C.toRChainGroup.smul_mem _ hc_mem)
      (C.toRChainGroup.smul_mem _ hd_mem)
  have hze : z e = 0 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hueq, ← hveq]
    calc
      ((u⁻¹ : Rˣ) : R) * (u : R) - ((v⁻¹ : Rˣ) : R) * (v : R) =
          (((u⁻¹ * u : Rˣ) : R)) - (((v⁻¹ * v : Rˣ) : R)) := by simp
      _ = 1 - 1 := by simp
      _ = 0 := sub_self 1
  have h10 : (1 : R) ≠ 0 := by
    intro h
    apply heK
    rw [← hueq, ← mul_one (u : R), h, mul_zero]
  have hzf : z f ≠ 0 := by
    have hdf : d f = 0 := by_contra fun h ↦ hf_d h
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdf, mul_zero, sub_zero, ← hweq]
    have hmul : ((u⁻¹ : Rˣ) : R) * (w : R) = ((u⁻¹ * w : Rˣ) : R) := (Units.val_mul u⁻¹ w).symm
    rw [hmul]
    intro h0
    apply h10
    have hinv : (((u⁻¹ * w)⁻¹ : Rˣ) : R) * ((u⁻¹ * w : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [h0, mul_zero] at hinv
    exact hinv.symm
  have hzne : z ≠ 0 := fun h ↦ hzf (by rw [h]; rfl)
  have hz_sub : Function.support z ⊆ (Function.support c ∪ Function.support d) \ {e} := by
    intro x hx
    refine ⟨?_, fun hxe ↦ hx (by rw [hxe]; exact hze)⟩
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hcx : c x = 0 := by_contra fun h ↦ hnot.1 h
    have hdx : d x = 0 := by_contra fun h ↦ hnot.2 h
    apply hx
    simp [z, hcx, hdx]
  let S : Set (Set α) :=
    {W | W ⊆ Function.support z ∧ ∃ w' ∈ C.toRChainGroup, w' ≠ 0 ∧ Function.support w' = W}
  have hSfin : S.Finite :=
    (hE.subset (C.toRChainGroup.support_subset_ground hz_mem)).finite_subsets.subset
      fun _ hW ↦ hW.1
  have hzS : Function.support z ∈ S := ⟨Subset.rfl, z, hz_mem, hzne, rfl⟩
  obtain ⟨W, ⟨hWz, w', hw'_mem, hw'_ne, rfl⟩, hWmin⟩ :=
    Set.Finite.exists_minimalFor Set.ncard S hSfin ⟨_, hzS⟩
  refine ⟨Function.support w', hWz.trans hz_sub,
    w', ⟨hw'_mem, hw'_ne, fun y hy_mem hy_ne hy_lt ↦ ?_⟩, rfl⟩
  have hyS : Function.support y ∈ S := ⟨hy_lt.subset.trans hWz, y, hy_mem, hy_ne, rfl⟩
  have hlt : (Function.support y).ncard < (Function.support w').ncard :=
    Set.ncard_lt_ncard hy_lt (hE.subset (C.toRChainGroup.support_subset_ground hw'_mem))
  have hle := hWmin hyS (Nat.le_of_lt hlt)
  omega

private noncomputable def dualCircuitMatroid {R : Type*} [Ring R] {P : SkewPartialField R}
    {E : Set α} (hE : E.Finite) (C : SkewPartialFieldChainGroup P E) : Matroid α :=
  matroidOfCircuits hE (cocircuitFamily C.toRChainGroup)
    (cocircuitFamily_not_empty C.toRChainGroup) (cocircuitFamily_elim hE C)

/-- **Matroid of a $\mathbb{P}$-Chain Group**: given a skew partial field `P = (R, G)` and a
`P`-chain group `C` on a finite ground set `E`, the supports of the elementary chains of `C` form
the cocircuits of a finite matroid `skewPartialFieldMatroid hE C` on `E`. -/
noncomputable def skewPartialFieldMatroid {R : Type*} [Ring R] {P : SkewPartialField R}
    {E : Set α} (hE : E.Finite) (C : SkewPartialFieldChainGroup P E) : Matroid α :=
  (dualCircuitMatroid hE C)✶

/-- The ground set of `skewPartialFieldMatroid hE C` is `E`. -/
@[simp, grind =]
theorem skewPartialFieldMatroid_ground {R : Type*} [Ring R] {P : SkewPartialField R}
    {E : Set α} (hE : E.Finite) (C : SkewPartialFieldChainGroup P E) :
    (skewPartialFieldMatroid hE C).E = E := by
  rw [skewPartialFieldMatroid, Matroid.dual_ground, dualCircuitMatroid, matroidOfCircuits]
  rfl

/-- `skewPartialFieldMatroid hE C` is always a finite matroid. -/
instance instFiniteSkewPartialFieldMatroid {R : Type*} [Ring R] {P : SkewPartialField R}
    {E : Set α} (hE : E.Finite) (C : SkewPartialFieldChainGroup P E) :
    (skewPartialFieldMatroid hE C).Finite :=
  ⟨by rw [skewPartialFieldMatroid_ground]; exact hE⟩

/-- **Cocircuit characterization of `skewPartialFieldMatroid`**: `K` is a cocircuit of
`skewPartialFieldMatroid hE C` if and only if `K` is the support of an elementary chain of `C`. -/
theorem skewPartialFieldMatroid_isCocircuit_iff {R : Type*} [Ring R] {P : SkewPartialField R}
    {E : Set α} (hE : E.Finite) (C : SkewPartialFieldChainGroup P E) (K : Set α) :
    (skewPartialFieldMatroid hE C).IsCocircuit K ↔
      ∃ c, IsElementarySkewChain C.toRChainGroup c ∧ Function.support c = K := by
  rw [skewPartialFieldMatroid, Matroid.dual_isCocircuit_iff, dualCircuitMatroid]
  exact matroidOfCircuits_isCircuit_iff hE (cocircuitFamily C.toRChainGroup)
    (cocircuitFamily_subset C.toRChainGroup) (cocircuitFamily_not_empty C.toRChainGroup)
    (cocircuitFamily_antichain C.toRChainGroup) (cocircuitFamily_elim hE C) K

/-- **Hyperplane characterization of `skewPartialFieldMatroid`**: `H` is a hyperplane of
`skewPartialFieldMatroid hE C` iff `H ⊆ E` and `E \ H` is the support of an elementary chain
of `C`. -/
theorem skewPartialFieldMatroid_isHyperplane_iff {R : Type*} [Ring R] {P : SkewPartialField R}
    {E : Set α} (hE : E.Finite) (C : SkewPartialFieldChainGroup P E) (H : Set α) :
    (skewPartialFieldMatroid hE C).IsHyperplane H ↔
      (∃ c, IsElementarySkewChain C.toRChainGroup c ∧ Function.support c = E \ H) ∧ H ⊆ E := by
  rw [Matroid.isHyperplane_iff_compl_isCocircuit, skewPartialFieldMatroid_ground,
    skewPartialFieldMatroid_isCocircuit_iff]

end SkewPartialFieldMatroid

/-! ### 3. $\mathbb{P}$-Representability, Field Bridge, and Open Conjecture -/

section RepresentabilityAndConjecture

/-- A matroid `M : Matroid α` is *representable over a skew partial field `P`*
(`P`-representable) if `M.E` is finite and `M = skewPartialFieldMatroid hE C` for some
`P`-chain group `C` on `M.E`. -/
def IsRepresentableOverSkewPartialField {R : Type*} [Ring R] {α : Type*}
    (M : Matroid α) (P : SkewPartialField R) : Prop :=
  ∃ (hE : M.E.Finite) (C : SkewPartialFieldChainGroup P M.E),
    M = skewPartialFieldMatroid hE C

/-- Definitional expansion of `Matroid.IsRepresentableOverSkewPartialField`. -/
theorem isRepresentableOverSkewPartialField_def {R : Type*} [Ring R] {α : Type*}
    (M : Matroid α) (P : SkewPartialField R) :
    M.IsRepresentableOverSkewPartialField P ↔
      ∃ (hE : M.E.Finite) (C : SkewPartialFieldChainGroup P M.E),
        M = skewPartialFieldMatroid hE C :=
  Iff.rfl

/-- Every `P`-representable matroid is finite. -/
theorem IsRepresentableOverSkewPartialField.finite {R : Type*} [Ring R] {α : Type*}
    {M : Matroid α} {P : SkewPartialField R} (hM : M.IsRepresentableOverSkewPartialField P) :
    M.Finite :=
  ⟨hM.1⟩

private noncomputable def mapChainLinear {R : Type*} [Ring R] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) : (α → R) →ₗ[R] (β → R) := by
  classical
  exact
    { toFun := fun c b ↦ if hb : b ∈ N.E then c (e.toEquiv.symm ⟨b, hb⟩).val else 0
      map_add' := fun c₁ c₂ ↦ by ext b; by_cases hb : b ∈ N.E <;> simp [hb]
      map_smul' := fun r c ↦ by ext b; by_cases hb : b ∈ N.E <;> simp [hb] }

private lemma mapChainLinear_apply_mem {R : Type*} [Ring R] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) (c : α → R) {b : β} (hb : b ∈ N.E) :
    mapChainLinear e c b = c (e.toEquiv.symm ⟨b, hb⟩).val := by
  classical
  change (if hb' : b ∈ N.E then c (e.toEquiv.symm ⟨b, hb'⟩).val else 0) = _
  simp [hb]

private lemma mapChainLinear_apply_notMem {R : Type*} [Ring R] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) (c : α → R) {b : β} (hb : b ∉ N.E) :
    mapChainLinear e c b = 0 := by
  classical
  change (if hb' : b ∈ N.E then c (e.toEquiv.symm ⟨b, hb'⟩).val else 0) = 0
  simp [hb]

private lemma support_mapChainLinear {R : Type*} [Ring R] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) {c : α → R} :
    Function.support (mapChainLinear e c) = e.image (Function.support c) := by
  ext b
  rw [Function.mem_support, Matroid.Iso.image_def]
  constructor
  · intro hb
    by_cases hbN : b ∈ N.E
    · rw [mapChainLinear_apply_mem e c hbN] at hb
      refine ⟨e.toEquiv (e.toEquiv.symm ⟨b, hbN⟩), ⟨_, hb, rfl⟩, ?_⟩
      simp
    · exact absurd (mapChainLinear_apply_notMem e c hbN) hb
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hbN : (e.toEquiv x).val ∈ N.E := (e.toEquiv x).property
    rw [mapChainLinear_apply_mem e c hbN]
    have hsub : e.toEquiv.symm ⟨(e.toEquiv x).val, hbN⟩ = x := by
      rw [e.toEquiv.symm_apply_eq]
    simpa [hsub] using hx

private noncomputable def mapChainGroup {R : Type*} [Ring R] {P : SkewPartialField R}
    {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    (C : SkewPartialFieldChainGroup P M.E) : SkewPartialFieldChainGroup P N.E where
  carrier := Submodule.map (mapChainLinear e) C.toRChainGroup.carrier
  support_subset := by
    rintro _ ⟨c, hc, rfl⟩ b hb
    rw [Function.mem_support] at hb
    by_contra hbN
    exact hb (mapChainLinear_apply_notMem e c hbN)
  elementary_eq_smul_primitive := by
    rintro d ⟨⟨c, hc_mem, rfl⟩, hd_ne, hd_min⟩
    have hc_elem : IsElementarySkewChain C.toRChainGroup c := by
      refine ⟨hc_mem, ?_, fun c' hc' hc'_ne hc'_lt ↦ ?_⟩
      · rintro rfl
        exact hd_ne (map_zero _)
      · have hd'_ne : mapChainLinear e c' ≠ 0 := by
          intro h0
          obtain ⟨a, ha⟩ := Function.support_nonempty_iff.mpr hc'_ne
          have haM : a ∈ M.E := C.toRChainGroup.support_subset_ground hc' ha
          have ha' : (e.toEquiv ⟨a, haM⟩).val ∈ Function.support (mapChainLinear e c') := by
            rw [support_mapChainLinear e, Matroid.Iso.image_def]
            exact ⟨e.toEquiv ⟨a, haM⟩, ⟨⟨a, haM⟩, ha, rfl⟩, rfl⟩
          rw [h0, Function.support_zero] at ha'
          exact ha'
        have hd'_lt : Function.support (mapChainLinear e c') ⊂
            Function.support (mapChainLinear e c) := by
          rw [support_mapChainLinear e, support_mapChainLinear e]
          refine ssubset_iff_subset_ne.mpr ⟨e.image_mono hc'_lt.subset, fun heq ↦ ?_⟩
          have heq' := congrArg e.symm.image heq
          rw [e.symm_image_image (C.toRChainGroup.support_subset_ground hc'),
            e.symm_image_image (C.toRChainGroup.support_subset_ground hc_mem)] at heq'
          exact hc'_lt.ne heq'
        exact hd_min (mapChainLinear e c') ⟨c', hc', rfl⟩ hd'_ne hd'_lt
    obtain ⟨r, c', hc'_mem, hc'_prim, hceq⟩ := C.elementary_eq_smul_primitive hc_elem
    refine ⟨r, mapChainLinear e c', ⟨c', hc'_mem, rfl⟩, ?_, ?_⟩
    · intro b
      by_cases hbN : b ∈ N.E
      · rw [mapChainLinear_apply_mem e c' hbN]
        exact hc'_prim _
      · left; exact mapChainLinear_apply_notMem e c' hbN
    · rw [hceq, map_smul]

private lemma iso_isRepresentableOverSkewPartialField_fwd {α β R : Type*} [Ring R]
    {P : SkewPartialField R} {A : Matroid α} {B : Matroid β} (eAB : A.Iso B)
    (hA : A.IsRepresentableOverSkewPartialField P) :
    B.IsRepresentableOverSkewPartialField P := by
  obtain ⟨hAE, C, hAeq⟩ := hA
  classical
  let _ : Fintype A.E := hAE.fintype
  let _ : Fintype B.E := Fintype.ofEquiv A.E eAB.toEquiv
  have hBE : B.E.Finite := Set.toFinite B.E
  let C' := mapChainGroup eAB C
  refine ⟨hBE, C', ?_⟩
  have hdual : B✶ = (skewPartialFieldMatroid hBE C')✶ := by
    refine Matroid.ext_isCircuit (by simp) fun K₀ hK₀ ↦ ?_
    rw [Matroid.dual_ground] at hK₀
    rw [← Matroid.dual_isCocircuit_iff, Matroid.dual_dual,
      ← Matroid.dual_isCocircuit_iff, Matroid.dual_dual,
      skewPartialFieldMatroid_isCocircuit_iff]
    constructor
    · intro hK₀_cocirc
      have hA_cocirc : A.IsCocircuit (eAB.symm.image K₀) := by
        change A✶.IsCircuit (eAB.dual.symm.image K₀)
        rw [eAB.dual.symm.isCircuit_image_iff hK₀]
        exact hK₀_cocirc
      set S := eAB.symm.image K₀
      rw [hAeq, skewPartialFieldMatroid_isCocircuit_iff] at hA_cocirc
      obtain ⟨c, hc_elem, hcsupp⟩ := hA_cocirc
      refine ⟨mapChainLinear eAB c, ⟨⟨c, hc_elem.1, rfl⟩, ?_, ?_⟩, ?_⟩
      · intro h0
        obtain ⟨x, hx⟩ := hc_elem.support_nonempty
        have hxA : x ∈ A.E := C.toRChainGroup.support_subset_ground hc_elem.1 hx
        have hx' : (eAB.toEquiv ⟨x, hxA⟩).val ∈ Function.support (mapChainLinear eAB c) := by
          rw [support_mapChainLinear eAB, Matroid.Iso.image_def]
          exact ⟨eAB.toEquiv ⟨x, hxA⟩, ⟨⟨x, hxA⟩, hx, rfl⟩, rfl⟩
        rw [h0, Function.support_zero] at hx'
        exact hx'
      · rintro _ ⟨d, hd_mem, rfl⟩ hd_ne hlt
        have hd_ne' : d ≠ 0 := fun h0 ↦ hd_ne (by rw [h0, map_zero])
        have hlt' : Function.support d ⊂ Function.support c := by
          rw [support_mapChainLinear eAB, support_mapChainLinear eAB] at hlt
          have hsub : Function.support d ⊆ Function.support c := by
            have h := eAB.symm.image_mono hlt.subset
            rwa [eAB.symm_image_image (C.toRChainGroup.support_subset_ground hd_mem),
              eAB.symm_image_image (C.toRChainGroup.support_subset_ground hc_elem.1)] at h
          refine ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hlt.ne ?_⟩
          rw [heq]
        exact hc_elem.2.2 d hd_mem hd_ne' hlt'
      · rw [support_mapChainLinear eAB, hcsupp]
        exact eAB.image_symm_image hK₀
    · rintro ⟨_, ⟨⟨c, hc_mem, rfl⟩, hc_ne, hc_min⟩, rfl⟩
      have hc_elem : IsElementarySkewChain C.toRChainGroup c := by
        refine ⟨hc_mem, fun h0 ↦ hc_ne (by rw [h0, map_zero]), fun d hd_mem hd_ne hlt ↦ ?_⟩
        have hd'_ne : mapChainLinear eAB d ≠ 0 := by
          intro h0
          obtain ⟨x, hx⟩ := Function.support_nonempty_iff.mpr hd_ne
          have hxA : x ∈ A.E := C.toRChainGroup.support_subset_ground hd_mem hx
          have hx' : (eAB.toEquiv ⟨x, hxA⟩).val ∈ Function.support (mapChainLinear eAB d) := by
            rw [support_mapChainLinear eAB, Matroid.Iso.image_def]
            exact ⟨eAB.toEquiv ⟨x, hxA⟩, ⟨⟨x, hxA⟩, hx, rfl⟩, rfl⟩
          rw [h0, Function.support_zero] at hx'
          exact hx'
        have hlt' : Function.support (mapChainLinear eAB d) ⊂
            Function.support (mapChainLinear eAB c) := by
          rw [support_mapChainLinear eAB, support_mapChainLinear eAB]
          refine ssubset_iff_subset_ne.mpr ⟨eAB.image_mono hlt.subset, fun heq ↦ hlt.ne ?_⟩
          have h := congrArg eAB.symm.image heq
          rwa [eAB.symm_image_image (C.toRChainGroup.support_subset_ground hd_mem),
            eAB.symm_image_image (C.toRChainGroup.support_subset_ground hc_mem)] at h
        exact hc_min (mapChainLinear eAB d) ⟨d, hd_mem, rfl⟩ hd'_ne hlt'
      have hA_cocirc : A.IsCocircuit (Function.support c) := by
        rw [hAeq, skewPartialFieldMatroid_isCocircuit_iff]
        exact ⟨c, hc_elem, rfl⟩
      rw [support_mapChainLinear eAB]
      change B✶.IsCircuit (eAB.dual.image (Function.support c))
      rw [eAB.dual.isCircuit_image_iff (C.toRChainGroup.support_subset_ground hc_mem)]
      exact hA_cocirc
  exact (Matroid.dual_dual B).symm.trans ((congrArg Matroid.dual hdual).trans (Matroid.dual_dual _))

/-- `P`-representability is invariant under matroid isomorphism `Matroid.Iso`. -/
theorem Iso.isRepresentableOverSkewPartialField_iff {α β : Type*} {M : Matroid α}
    {N : Matroid β} (e : M.Iso N) {R : Type*} [Ring R] (P : SkewPartialField R) :
    M.IsRepresentableOverSkewPartialField P ↔ N.IsRepresentableOverSkewPartialField P :=
  ⟨iso_isRepresentableOverSkewPartialField_fwd e,
    iso_isRepresentableOverSkewPartialField_fwd e.symm⟩

private lemma vectorMatroid_isCocircuit_iff_minimal_functional {K : Type*} [DivisionRing K]
    {α : Type*} {M : Matroid α} [M.Finite] {v : α → (M.E →₀ K)}
    (hMv : M = vectorMatroid K v M.E) :
    (∀ ⦃K₀ : Set α⦄, M.IsCocircuit K₀ →
      ∃ φ : Module.Dual K (M.E →₀ K), {a ∈ M.E | φ (v a) ≠ 0} = K₀) ∧
    (∀ φ : Module.Dual K (M.E →₀ K), {a ∈ M.E | φ (v a) ≠ 0}.Nonempty →
      ∃ K₀, M.IsCocircuit K₀ ∧ K₀ ⊆ {a ∈ M.E | φ (v a) ≠ 0}) := by
  let V := M.E →₀ K
  have h1 : ∀ ⦃K₀ : Set α⦄, M.IsCocircuit K₀ →
      ∃ φ : Module.Dual K V, {a ∈ M.E | φ (v a) ≠ 0} = K₀ := by
    intro K₀ hK₀
    obtain ⟨hH, hK₀E⟩ := Matroid.isCocircuit_iff_compl_isHyperplane.mp hK₀
    let H := M.E \ K₀
    obtain ⟨x₀, hx₀K₀⟩ := hK₀.nonempty
    have hx₀E : x₀ ∈ M.E := hK₀E hx₀K₀
    have hx₀H : x₀ ∉ H := fun h ↦ h.2 hx₀K₀
    let W : Submodule K V := Submodule.span K (v '' H)
    have hvx₀_notMem : v x₀ ∉ W := by
      intro hmem
      have hx₀_cl : x₀ ∈ M.closure H := by
        rw [hMv, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left sdiff_subset]
        exact ⟨hx₀E, hmem⟩
      rw [hH.isFlat.closure] at hx₀_cl
      exact hx₀H hx₀_cl
    obtain ⟨φ, hφx₀, hφW⟩ := W.exists_dual_map_eq_bot_of_notMem hvx₀_notMem inferInstance
    refine ⟨φ, ?_⟩
    have hkerW : ∀ u ∈ W, φ u = 0 := fun u hu ↦ by
      rw [← Submodule.mem_bot K, ← hφW]
      exact Submodule.mem_map_of_mem hu
    ext a
    simp only [mem_sep_iff]
    constructor
    · rintro ⟨haE, haφ⟩
      by_contra haK₀
      exact haφ (hkerW (v a) (Submodule.subset_span (mem_image_of_mem v ⟨haE, haK₀⟩)))
    · intro haK₀
      have haE : a ∈ M.E := hK₀E haK₀
      refine ⟨haE, fun ha0 ↦ ?_⟩
      have hx₀_cl : x₀ ∈ M.closure (insert a H) := by
        rw [hH.closure_insert_eq_ground ⟨haE, fun h ↦ h.2 haK₀⟩]
        exact hx₀E
      rw [hMv, mem_vectorMatroid_closure_iff,
        inter_eq_self_of_subset_left (insert_subset haE sdiff_subset), Set.image_insert_eq,
        Submodule.mem_span_insert] at hx₀_cl
      obtain ⟨c, u, huW, hveq⟩ := hx₀_cl.2
      have h0 : φ (v x₀) = 0 := by
        rw [hveq, map_add, map_smul, smul_eq_mul, ha0, mul_zero, zero_add, hkerW u huW]
      exact hφx₀ h0
  refine ⟨h1, fun φ hne ↦ ?_⟩
  let S₀ := M.E \ {a ∈ M.E | φ (v a) ≠ 0}
  have hS₀E : S₀ ⊆ M.E := sdiff_subset
  have hS₀_nonsp : ¬ M.Spanning S₀ := by
    intro hsp
    obtain ⟨y, hyE, hyφ⟩ := hne
    have hy_cl : y ∈ M.closure S₀ := by
      rw [hsp.closure_eq]; exact hyE
    rw [hMv, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hS₀E] at hy_cl
    have hsub : v '' S₀ ⊆ LinearMap.ker φ := by
      rintro _ ⟨z, ⟨hzE, hznot⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_contra hz0
      exact hznot ⟨hzE, hz0⟩
    exact hyφ (LinearMap.mem_ker.mp (Submodule.span_le.mpr hsub hy_cl.2))
  let flats : Set (Set α) := {F | M.IsFlat F ∧ F ⊂ M.E ∧ S₀ ⊆ F}
  have hflats_fin : flats.Finite :=
    M.ground_finite.finite_subsets.subset fun _ hF ↦ hF.2.1.subset
  have hcl_mem : M.closure S₀ ∈ flats := by
    refine ⟨M.isFlat_closure S₀, ?_, M.subset_closure S₀ hS₀E⟩
    exact (Matroid.not_spanning_iff_closure_ssubset hS₀E).mp hS₀_nonsp
  obtain ⟨H, ⟨hHflat, hHE, hS₀H⟩, hHmax⟩ :=
    Set.Finite.exists_maximalFor id flats hflats_fin ⟨M.closure S₀, hcl_mem⟩
  have hH_hyp : M.IsHyperplane H := by
    refine ⟨⟨hHflat, hHE⟩, fun F ⟨hFflat, hFE⟩ hHF ↦ ?_⟩
    have hFmem : F ∈ flats := ⟨hFflat, hFE, hS₀H.trans hHF⟩
    exact hHmax hFmem hHF
  have hK₀ : M.IsCocircuit (M.E \ H) :=
    Matroid.isHyperplane_iff_compl_isCocircuit.mp hH_hyp |>.1
  refine ⟨M.E \ H, hK₀, fun a ⟨haE, haH⟩ ↦ ⟨haE, ?_⟩⟩
  intro ha0
  exact haH (hS₀H ⟨haE, fun h ↦ h.2 ha0⟩)

private lemma isRepresentableOverSkewPartialField_of_eval {K R : Type*} [DivisionRing K]
    [Ring R] (P : SkewPartialField R) {α : Type*} {M : Matroid α} [M.Finite]
    {v : α → (M.E →₀ K)} (hMv : M = vectorMatroid K v M.E)
    (eval : Module.Dual K (M.E →₀ K) → α → R) (C : SkewPartialFieldChainGroup P M.E)
    (hmem : ∀ c, c ∈ C.toRChainGroup ↔ ∃ φ, eval φ = c)
    (hsupp : ∀ φ, Function.support (eval φ) = {a ∈ M.E | φ (v a) ≠ 0}) :
    M.IsRepresentableOverSkewPartialField P := by
  obtain ⟨h1, h2⟩ := vectorMatroid_isCocircuit_iff_minimal_functional hMv
  refine ⟨M.ground_finite, C, ?_⟩
  have hdual : M✶ = (skewPartialFieldMatroid M.ground_finite C)✶ := by
    refine Matroid.ext_isCircuit (by simp) fun K₀ _ ↦ ?_
    rw [← Matroid.dual_isCocircuit_iff, Matroid.dual_dual,
      ← Matroid.dual_isCocircuit_iff, Matroid.dual_dual,
      skewPartialFieldMatroid_isCocircuit_iff]
    constructor
    · intro hK₀
      obtain ⟨φ, hφ_eq⟩ := h1 hK₀
      refine ⟨eval φ, ⟨(hmem _).mpr ⟨φ, rfl⟩, ?_, fun c' hc'mem hc'_ne hc'_lt ↦ ?_⟩, ?_⟩
      · intro h0
        obtain ⟨x, hx⟩ := hK₀.nonempty
        have hxf : eval φ x ≠ 0 := by
          have hx' : x ∈ Function.support (eval φ) := by rw [hsupp, hφ_eq]; exact hx
          exact hx'
        exact hxf (by rw [h0]; rfl)
      · obtain ⟨φ', rfl⟩ := (hmem c').mp hc'mem
        have hne' : {a ∈ M.E | φ' (v a) ≠ 0}.Nonempty := by
          rw [← hsupp]
          exact Function.support_nonempty_iff.mpr hc'_ne
        obtain ⟨K₁, hK₁, hK₁sub⟩ := h2 φ' hne'
        rw [hsupp, hsupp, hφ_eq] at hc'_lt
        have hlt : K₁ ⊂ K₀ := lt_of_le_of_lt hK₁sub hc'_lt
        exact hlt.ne (hK₁.isCircuit.eq_of_subset_isCircuit hK₀.isCircuit hlt.subset)
      · rw [hsupp, hφ_eq]
    · rintro ⟨c, ⟨hc_mem, hc_ne, hc_min⟩, rfl⟩
      obtain ⟨φ, rfl⟩ := (hmem c).mp hc_mem
      have hne : {a ∈ M.E | φ (v a) ≠ 0}.Nonempty := by
        rw [← hsupp]
        exact Function.support_nonempty_iff.mpr hc_ne
      obtain ⟨K₀, hK₀, hK₀sub⟩ := h2 φ hne
      obtain ⟨φ₀, hφ₀_eq⟩ := h1 hK₀
      have hsub : Function.support (eval φ₀) ⊆ Function.support (eval φ) := by
        rw [hsupp, hsupp, hφ₀_eq]; exact hK₀sub
      have hc₀_ne : eval φ₀ ≠ 0 := by
        intro h0
        obtain ⟨x, hx⟩ := hK₀.nonempty
        have hx' : x ∈ Function.support (eval φ₀) := by rw [hsupp, hφ₀_eq]; exact hx
        rw [h0, Function.support_zero] at hx'
        exact hx'
      have heq : Function.support (eval φ₀) = Function.support (eval φ) := by
        by_contra hne_s
        exact hc_min (eval φ₀) ((hmem _).mpr ⟨φ₀, rfl⟩) hc₀_ne
          (ssubset_of_subset_of_ne hsub hne_s)
      rwa [← heq, hsupp, hφ₀_eq]
  exact (Matroid.dual_dual M).symm.trans ((congrArg Matroid.dual hdual).trans (Matroid.dual_dual _))

/-- Every finite field-representable matroid is representable over the full skew partial field
`fullSkewPartialField K`. -/
theorem IsRepresentableOver.isRepresentableOverSkewPartialField {K : Type*} [Field K]
    {α : Type*} {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    M.IsRepresentableOverSkewPartialField (fullSkewPartialField K) := by
  classical
  obtain ⟨v, hMv⟩ := hM
  let V := M.E →₀ K
  let evalMap : Module.Dual K V →ₗ[K] (α → K) :=
    { toFun := fun φ a ↦ if a ∈ M.E then φ (v a) else 0
      map_add' := fun φ₁ φ₂ ↦ by ext a; by_cases ha : a ∈ M.E <;> simp [ha]
      map_smul' := fun r φ ↦ by ext a; by_cases ha : a ∈ M.E <;> simp [ha] }
  let C : SkewPartialFieldChainGroup (fullSkewPartialField K) M.E :=
    { carrier := LinearMap.range evalMap
      support_subset := by
        rintro _ ⟨φ, rfl⟩ a ha
        rw [Function.mem_support] at ha
        by_contra haE
        exact ha (by simp [evalMap, haE])
      elementary_eq_smul_primitive := fun c hc ↦
        ⟨1, c, hc.1, IsGPrimitiveChain.of_divisionRing c, (one_smul K c).symm⟩ }
  refine isRepresentableOverSkewPartialField_of_eval (fullSkewPartialField K) hMv evalMap C
    (fun c ↦ Iff.rfl) (fun φ ↦ ?_)
  ext a
  simp only [Function.mem_support, evalMap, LinearMap.coe_mk, AddHom.coe_mk, mem_sep_iff]
  split_ifs with ha
  · exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.1 ha⟩

/-- Every finite matroid linearly representable over an arbitrary (possibly noncommutative)
division ring `K` is representable over the opposite full skew partial field
`fullSkewPartialField Kᵐᵒᵖ`. -/
theorem IsRepresentableOver.isRepresentableOverSkewPartialField_mop {K : Type*} [DivisionRing K]
    {α : Type*} {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    M.IsRepresentableOverSkewPartialField (fullSkewPartialField Kᵐᵒᵖ) := by
  classical
  obtain ⟨v, hMv⟩ := hM
  let V := M.E →₀ K
  let evalMop (φ : Module.Dual K V) : α → Kᵐᵒᵖ :=
    fun a ↦ if a ∈ M.E then MulOpposite.op (φ (v a)) else 0
  let carrier : Submodule Kᵐᵒᵖ (α → Kᵐᵒᵖ) :=
    { carrier := Set.range evalMop
      zero_mem' := ⟨0, by ext a; simp [evalMop]⟩
      add_mem' := by
        rintro _ _ ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩
        refine ⟨φ₁ + φ₂, by ext a; by_cases ha : a ∈ M.E <;> simp [evalMop, ha]⟩
      smul_mem' := by
        rintro r _ ⟨φ, rfl⟩
        let ψ : Module.Dual K V :=
          { toFun := fun u ↦ φ u * MulOpposite.unop r
            map_add' := fun u₁ u₂ ↦ by rw [map_add, add_mul]
            map_smul' := fun s u ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]; rfl }
        refine ⟨ψ, ?_⟩
        ext a
        simp only [evalMop, ψ, Pi.smul_apply, smul_eq_mul]
        split_ifs with ha
        · rw [← MulOpposite.unop_inj]; simp
        · simp }
  let C : SkewPartialFieldChainGroup (fullSkewPartialField Kᵐᵒᵖ) M.E :=
    { carrier := carrier
      support_subset := by
        rintro _ ⟨φ, rfl⟩ a ha
        rw [Function.mem_support] at ha
        by_contra haE
        exact ha (by simp [evalMop, haE])
      elementary_eq_smul_primitive := fun c hc ↦
        ⟨1, c, hc.1, IsGPrimitiveChain.of_divisionRing c, (one_smul Kᵐᵒᵖ c).symm⟩ }
  refine isRepresentableOverSkewPartialField_of_eval (fullSkewPartialField Kᵐᵒᵖ) hMv evalMop C
    (fun c ↦ Iff.rfl) (fun φ ↦ ?_)
  ext a
  simp only [Function.mem_support, evalMop, mem_sep_iff]
  split_ifs with ha
  · exact ⟨fun h ↦ ⟨ha, fun h0 ↦ h (by rw [h0]; rfl)⟩,
      fun h hop ↦ h.2 (congrArg MulOpposite.unop hop)⟩
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.1 ha⟩

universe u in
/-- **Open Conjecture (Skew-Partial-Field Kinser Conjecture)**: every finite matroid representable
over a skew partial field `P = (R, G)` satisfies every Kinser inequality (`\mathcal{K}_\infty`). -/
def SkewPartialFieldKinserConjecture : Prop :=
  ∀ (m : ℕ) (M : Matroid (Fin m)) (R : Type u) [Ring R] (P : SkewPartialField R),
    M.IsRepresentableOverSkewPartialField P → M.IsInKinserClassInf

universe u in
/-- Definitional expansion of `Matroid.SkewPartialFieldKinserConjecture`. -/
theorem skewPartialFieldKinserConjecture_def :
    SkewPartialFieldKinserConjecture.{u} ↔
      ∀ (m : ℕ) (M : Matroid (Fin m)) (R : Type u) [Ring R] (P : SkewPartialField R),
        M.IsRepresentableOverSkewPartialField P → M.IsInKinserClassInf :=
  Iff.rfl

private def isoRestrictMapEquiv {α β : Type*} (M : Matroid α) (eqv : M.E ≃ β) :
    M.Iso ((M.restrictSubtype M.E).mapEquiv eqv) :=
  let hmem : ∀ x : β, x ∈ ((M.restrictSubtype M.E).mapEquiv eqv).E := fun x ↦ by
    rw [mapEquiv_ground_eq, restrictSubtype_ground]
    exact ⟨eqv.symm x, Set.mem_univ _, by simp⟩
  Matroid.Iso.ofForallIndep
    (eqv.trans (Equiv.subtypeUnivEquiv hmem).symm) fun I ↦ by
      have hsub :
          Subtype.val '' ((eqv.trans (Equiv.subtypeUnivEquiv hmem).symm) '' I) = eqv '' I := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have himg : eqv.symm '' (eqv '' I) = I := by ext y; simp
      rw [hsub, mapEquiv_indep_iff, himg, restrictSubtype_indep_iff]

universe u in
/-- Lift `SkewPartialFieldKinserConjecture` to arbitrary finite matroids `M : Matroid α`. -/
theorem SkewPartialFieldKinserConjecture.for_matroid
    (h : SkewPartialFieldKinserConjecture.{u}) {α : Type*} {R : Type u} [Ring R]
    {P : SkewPartialField R} {M : Matroid α} [M.Finite]
    (hrep : M.IsRepresentableOverSkewPartialField P) :
    M.IsInKinserClassInf := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let m := Fintype.card M.E
  let eqv : M.E ≃ Fin m := Fintype.equivFin M.E
  let N : Matroid (Fin m) := (M.restrictSubtype M.E).mapEquiv eqv
  have hiso : M.Iso N := isoRestrictMapEquiv M eqv
  have hNrep : N.IsRepresentableOverSkewPartialField P :=
    (hiso.isRepresentableOverSkewPartialField_iff P).mp hrep
  exact hiso.isInKinserClassInf_iff.mpr (h m N R P hNrep)

end RepresentabilityAndConjecture

/-! ### 4. Examples -/

section Witnesses

private lemma int_unit_iff (n : ℤ) : (∃ g : ℤˣ, (g : ℤ) = n) ↔ n = 1 ∨ n = -1 := by
  constructor
  · rintro ⟨g, rfl⟩
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

/-- Non-trivial regular (`(ℤ, {1, -1})`) chain group on `Fin 3` consisting of chains
`c : Fin 3 → ℤ` with zero coordinate sum `c 0 + c 1 + c 2 = 0`, representing `U_{2,3}`. -/
def regularSumZeroChainGroup :
    SkewPartialFieldChainGroup regularSkewPartialField (Set.univ : Set (Fin 3)) where
  carrier :=
    { carrier := {c : Fin 3 → ℤ | c 0 + c 1 + c 2 = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        dsimp at ha hb
        change (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = 0
        omega
      smul_mem' := fun r {a} ha ↦ by
        dsimp at ha
        change r * a 0 + r * a 1 + r * a 2 = 0
        calc
          r * a 0 + r * a 1 + r * a 2 = r * (a 0 + a 1 + a 2) := by ring
          _ = 0 := by rw [ha, mul_zero] }
  support_subset := fun _ _ ↦ subset_univ _
  elementary_eq_smul_primitive := by
    intro c ⟨hc_mem, hc_ne, hc_min⟩
    have hsum : c 0 + c 1 + c 2 = 0 := hc_mem
    let c01 : Fin 3 → ℤ := ![1, -1, 0]
    let c02 : Fin 3 → ℤ := ![1, 0, -1]
    let c12 : Fin 3 → ℤ := ![0, 1, -1]
    have hc01_mem : c01 ∈ ({c : Fin 3 → ℤ | c 0 + c 1 + c 2 = 0} : Set (Fin 3 → ℤ)) := by
      simp [c01]
    have hc02_mem : c02 ∈ ({c : Fin 3 → ℤ | c 0 + c 1 + c 2 = 0} : Set (Fin 3 → ℤ)) := by
      simp [c02]
    have hc12_mem : c12 ∈ ({c : Fin 3 → ℤ | c 0 + c 1 + c 2 = 0} : Set (Fin 3 → ℤ)) := by
      simp [c12]
    have hc01_ne : c01 ≠ 0 := by intro h; have := congrFun h 0; simp [c01] at this
    have hc02_ne : c02 ≠ 0 := by intro h; have := congrFun h 0; simp [c02] at this
    have hc12_ne : c12 ≠ 0 := by intro h; have := congrFun h 1; simp [c12] at this
    by_cases h0 : c 0 = 0
    · by_cases h1 : c 1 = 0
      · have h2 : c 2 = 0 := by omega
        exfalso; apply hc_ne; ext i; fin_cases i <;> assumption
      · have h2 : c 2 = -c 1 := by omega
        refine ⟨c 1, c12, hc12_mem, fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [c12, regularSkewPartialField]
        · ext i; fin_cases i <;> simp [c12, h0, h2]
    · by_cases h1 : c 1 = 0
      · have h2 : c 2 = -c 0 := by omega
        refine ⟨c 0, c02, hc02_mem, fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [c02, regularSkewPartialField]
        · ext i; fin_cases i <;> simp [c02, h1, h2]
      · by_cases h2 : c 2 = 0
        · have h1eq : c 1 = -c 0 := by omega
          refine ⟨c 0, c01, hc01_mem, fun i ↦ ?_, ?_⟩
          · fin_cases i <;> simp [c01, regularSkewPartialField]
          · ext i; fin_cases i <;> simp [c01, h1eq, h2]
        · exfalso
          have hlt : Function.support c01 ⊂ Function.support c := by
            refine ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
            · fin_cases i <;> simp [h0, h1, c01] at hi ⊢
            · have : (2 : Fin 3) ∈ Function.support c01 := by rw [heq]; exact h2
              simp [c01] at this
          exact hc_min c01 hc01_mem hc01_ne hlt

/-- The cocircuits of `skewPartialFieldMatroid Set.finite_univ regularSumZeroChainGroup` are
precisely the three pairs `{0, 1}`, `{0, 2}`, and `{1, 2}`. -/
theorem regularSumZeroChainGroup_isCocircuit_iff (K : Set (Fin 3)) :
    (skewPartialFieldMatroid Set.finite_univ regularSumZeroChainGroup).IsCocircuit K ↔
      K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} := by
  rw [skewPartialFieldMatroid_isCocircuit_iff]
  let c01 : Fin 3 → ℤ := ![1, -1, 0]
  let c02 : Fin 3 → ℤ := ![1, 0, -1]
  let c12 : Fin 3 → ℤ := ![0, 1, -1]
  have hmem : ∀ c : Fin 3 → ℤ,
      c ∈ regularSumZeroChainGroup.toRChainGroup ↔ c 0 + c 1 + c 2 = 0 := fun _ ↦ Iff.rfl
  have hc01_el : IsElementarySkewChain regularSumZeroChainGroup.toRChainGroup c01 := by
    refine ⟨by simp [hmem, c01], fun h ↦ by have := congrFun h 0; simp [c01] at this, ?_⟩
    intro c' hc' hc'ne hlt
    rw [hmem] at hc'
    have hc'2 : c' 2 = 0 := by
      by_contra h2
      have h2m : (2 : Fin 3) ∈ Function.support c01 := hlt.subset h2
      simp [c01] at h2m
    have hc'01 : c' 0 + c' 1 = 0 := by omega
    by_cases h0 : c' 0 = 0
    · have h1 : c' 1 = 0 := by omega
      apply hc'ne; ext i; fin_cases i <;> assumption
    · have h1 : c' 1 ≠ 0 := by omega
      apply hlt.ne; ext i; fin_cases i <;> simp [c01, h0, h1, hc'2]
  have hc02_el : IsElementarySkewChain regularSumZeroChainGroup.toRChainGroup c02 := by
    refine ⟨by simp [hmem, c02], fun h ↦ by have := congrFun h 0; simp [c02] at this, ?_⟩
    intro c' hc' hc'ne hlt
    rw [hmem] at hc'
    have hc'1 : c' 1 = 0 := by
      by_contra h1
      have h1m : (1 : Fin 3) ∈ Function.support c02 := hlt.subset h1
      simp [c02] at h1m
    have hc'02 : c' 0 + c' 2 = 0 := by omega
    by_cases h0 : c' 0 = 0
    · have h2 : c' 2 = 0 := by omega
      apply hc'ne; ext i; fin_cases i <;> assumption
    · have h2 : c' 2 ≠ 0 := by omega
      apply hlt.ne; ext i; fin_cases i <;> simp [c02, h0, hc'1, h2]
  have hc12_el : IsElementarySkewChain regularSumZeroChainGroup.toRChainGroup c12 := by
    refine ⟨by simp [hmem, c12], fun h ↦ by have := congrFun h 1; simp [c12] at this, ?_⟩
    intro c' hc' hc'ne hlt
    rw [hmem] at hc'
    have hc'0 : c' 0 = 0 := by
      by_contra h0
      have h0m : (0 : Fin 3) ∈ Function.support c12 := hlt.subset h0
      simp [c12] at h0m
    have hc'12 : c' 1 + c' 2 = 0 := by omega
    by_cases h1 : c' 1 = 0
    · have h2 : c' 2 = 0 := by omega
      apply hc'ne; ext i; fin_cases i <;> assumption
    · have h2 : c' 2 ≠ 0 := by omega
      apply hlt.ne; ext i; fin_cases i <;> simp [c12, hc'0, h1, h2]
  have hs01 : Function.support c01 = {0, 1} := by ext i; fin_cases i <;> simp [c01]
  have hs02 : Function.support c02 = {0, 2} := by ext i; fin_cases i <;> simp [c02]
  have hs12 : Function.support c12 = {1, 2} := by ext i; fin_cases i <;> simp [c12]
  constructor
  · rintro ⟨c, ⟨hcmem, hcne, hcmin⟩, rfl⟩
    rw [hmem] at hcmem
    by_cases h0 : c 0 = 0
    · by_cases h1 : c 1 = 0
      · have h2 : c 2 = 0 := by omega
        exfalso; apply hcne; ext i; fin_cases i <;> assumption
      · have h2 : c 2 ≠ 0 := by omega
        right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
    · by_cases h1 : c 1 = 0
      · have h2 : c 2 ≠ 0 := by omega
        right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · by_cases h2 : c 2 = 0
        · left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · exfalso
          have hlt : Function.support c01 ⊂ Function.support c := by
            rw [hs01]
            refine ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
            · fin_cases i <;> simp [h0, h1] at hi ⊢
            · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by rw [heq]; exact h2
              simp at this
          exact hcmin c01 hc01_el.1 hc01_el.ne_zero hlt
  · rintro (rfl | rfl | rfl)
    · exact ⟨c01, hc01_el, hs01⟩
    · exact ⟨c02, hc02_el, hs02⟩
    · exact ⟨c12, hc12_el, hs12⟩

/-- `skewPartialFieldMatroid Set.finite_univ regularSumZeroChainGroup` is
`regularSkewPartialField`-representable and belongs to `\mathcal{K}_\infty` (since it equals
`unif 2 3`, which is `ℚ`-representable). -/
theorem regularSumZero_isRepresentableOverSkewPartialField :
    (skewPartialFieldMatroid Set.finite_univ
        regularSumZeroChainGroup).IsRepresentableOverSkewPartialField regularSkewPartialField ∧
      (skewPartialFieldMatroid Set.finite_univ regularSumZeroChainGroup).IsInKinserClassInf := by
  let M := skewPartialFieldMatroid Set.finite_univ regularSumZeroChainGroup
  refine ⟨⟨Set.finite_univ, regularSumZeroChainGroup, rfl⟩, ?_⟩
  have hM_eq : M = Matroid.unif 2 3 := by
    have hdual : M✶ = (Matroid.unif 2 3)✶ := by
      refine Matroid.ext_isCircuit (by simp [M]) fun K _ ↦ ?_
      rw [← Matroid.dual_isCocircuit_iff, Matroid.dual_dual,
        regularSumZeroChainGroup_isCocircuit_iff, Matroid.unif_dual_eq (by decide),
        Matroid.unif_isCircuit_iff]
      have hfin : K.Finite := Set.toFinite K
      have h2 : (↑(3 - 2 : ℕ) : ℕ∞) + 1 = ((2 : ℕ) : ℕ∞) :=
        mod_cast (by decide : (3 - 2 : ℕ) + 1 = 2)
      rw [← hfin.cast_ncard_eq, h2, Nat.cast_inj]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Set.ncard_pair (by decide)
        · exact Set.ncard_pair (by decide)
        · exact Set.ncard_pair (by decide)
      · intro hcard
        by_cases h0 : (0 : Fin 3) ∈ K
        · by_cases h1 : (1 : Fin 3) ∈ K
          · have h2 : (2 : Fin 3) ∉ K := fun h2 ↦ by
              have : K = Set.univ := by ext i; fin_cases i <;> simp [*]
              rw [this, Set.ncard_univ, Nat.card_fin] at hcard; omega
            left; ext i; fin_cases i <;> simp [h0, h1, h2]
          · have h2 : (2 : Fin 3) ∈ K := by
              by_contra h2
              have : K = {0} := by ext i; fin_cases i <;> simp [h0, h1, h2]
              rw [this, Set.ncard_singleton] at hcard; omega
            right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · have h1 : (1 : Fin 3) ∈ K := by
            by_contra h1
            have : K ⊆ {2} := fun i hi ↦ by fin_cases i <;> simp [h0, h1] at hi ⊢
            have hle := Set.ncard_le_ncard this (Set.finite_singleton 2)
            rw [hcard, Set.ncard_singleton] at hle; omega
          have h2 : (2 : Fin 3) ∈ K := by
            by_contra h2
            have : K ⊆ {1} := fun i hi ↦ by fin_cases i <;> simp [h0, h2] at hi ⊢
            have hle := Set.ncard_le_ncard this (Set.finite_singleton 1)
            rw [hcard, Set.ncard_singleton] at hle; omega
          right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
    exact (Matroid.dual_dual M).symm.trans
      ((congrArg Matroid.dual hdual).trans (Matroid.dual_dual _))
  change M.IsInKinserClassInf
  rw [hM_eq]
  let v : Fin 3 → (Fin 2 → ℚ) := fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, _ => 1
    | _, _ => 0
  have hrep : (Matroid.unif 2 3).IsRepresentableOver ℚ := by
    refine IsRepresentableOver.of_vectorMatroid (v := v)
      (Matroid.ext_indep (by simp) fun I hI ↦ ?_)
    rw [Matroid.unif_indep_iff, Matroid.vectorMatroid_indep_iff, and_iff_right hI]
    have hIfin : I.Finite := Set.toFinite I
    rw [← hIfin.cast_ncard_eq, Nat.cast_le]
    have hv_pair : ∀ {a b : Fin 3}, a ≠ b → LinearIndependent ℚ ![v a, v b] := by
      intro a b hab
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at h0 h1
      fin_cases a <;> fin_cases b <;> simp at hab <;>
        (have hg0 : g 0 = 0 := by simp [v] at h0 h1; linarith) <;>
        (have hg1 : g 1 = 0 := by simp [v] at h0 h1; linarith) <;>
        (fin_cases i <;> simp [hg0, hg1])
    have hpair_sub : ∀ (a b : Fin 3), a ≠ b → (∀ x ∈ I, x = a ∨ x = b) →
        LinearIndependent ℚ (fun x : I ↦ v x.val) := by
      intro a b hab hsub
      let f : I → Fin 2 := fun x ↦ if x.val = a then 0 else 1
      have hcomp : (fun x : I ↦ v x.val) = ![v a, v b] ∘ f := funext fun ⟨x, hx⟩ ↦ by
        rcases hsub x hx with rfl | rfl
        · simp [f]
        · simp [f, hab.symm]
      rw [hcomp]
      refine (hv_pair hab).comp f fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext ?_
      rcases hsub x hx with rfl | rfl <;> rcases hsub y hy with rfl | rfl <;>
        simp [f, hab.symm] at hxy ⊢
    constructor
    · intro hcard
      by_cases h0 : (0 : Fin 3) ∈ I
      · by_cases h1 : (1 : Fin 3) ∈ I
        · have h2 : (2 : Fin 3) ∉ I := fun h2 ↦ by
            have : I = Set.univ := by ext j; fin_cases j <;> simp [h0, h1, h2]
            rw [this, Set.ncard_univ, Nat.card_fin] at hcard; omega
          exact hpair_sub 0 1 (by decide) fun x hx ↦ by
            fin_cases x <;> simp_all
        · exact hpair_sub 0 2 (by decide) fun x hx ↦ by
            fin_cases x <;> simp_all
      · exact hpair_sub 1 2 (by decide) fun x hx ↦ by
          fin_cases x <;> simp_all
    · intro hli
      by_contra hlt
      have huniv : I = Set.univ := by
        by_contra hne
        have hss : I ⊂ Set.univ := ssubset_of_subset_of_ne (Set.subset_univ I) hne
        have hnc := Set.ncard_lt_ncard hss Set.finite_univ
        rw [Set.ncard_univ, Nat.card_fin] at hnc
        omega
      subst huniv
      have hli3 : LinearIndependent ℚ v :=
        hli.comp (Equiv.Set.univ (Fin 3)).symm (Equiv.injective _)
      have hsum : ∑ i : Fin 3, (if i = 2 then (-1 : ℚ) else 1) • v i = 0 := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three, v]
      have h0 := Fintype.linearIndependent_iff.mp hli3 _ hsum 0
      norm_num at h0
  exact hrep.isInKinserClassInf

/-- Sharpness witness: there exists a finite `ℤ`-chain group that fails to be a
`regularSkewPartialField`-chain group (`{(2k, 3k) | k ∈ ℤ}` has elementary chain `(2, 3)` which
is not a scalar multiple of any `{0, ±1}`-valued chain in the group). -/
theorem exists_rChainGroup_not_skewPartialFieldChainGroup :
    ∃ C : RChainGroup ℤ (Set.univ : Set (Fin 2)),
      ¬ ∃ P : SkewPartialFieldChainGroup regularSkewPartialField (Set.univ : Set (Fin 2)),
        P.toRChainGroup = C := by
  let C : RChainGroup ℤ (Set.univ : Set (Fin 2)) :=
    { carrier :=
        { carrier := {c : Fin 2 → ℤ | 3 * c 0 = 2 * c 1}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            dsimp at ha hb
            change 3 * (a 0 + b 0) = 2 * (a 1 + b 1)
            omega
          smul_mem' := fun r {a} ha ↦ by
            dsimp at ha
            change 3 * (r * a 0) = 2 * (r * a 1)
            calc
              3 * (r * a 0) = r * (3 * a 0) := by ring
              _ = r * (2 * a 1) := by rw [ha]
              _ = 2 * (r * a 1) := by ring }
      support_subset := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨C, ?_⟩
  rintro ⟨P, hPC⟩
  let c : Fin 2 → ℤ := ![2, 3]
  have hc_elem : IsElementarySkewChain C c := by
    refine ⟨show 3 * c 0 = 2 * c 1 by simp [c],
      fun h ↦ by have := congrFun h 0; simp [c] at this, ?_⟩
    intro c' hc' hc'ne hlt
    have heq : 3 * c' 0 = 2 * c' 1 := hc'
    by_cases h0 : c' 0 = 0
    · have h1 : c' 1 = 0 := by omega
      apply hc'ne; ext i; fin_cases i <;> assumption
    · have h1 : c' 1 ≠ 0 := by omega
      apply hlt.ne
      ext i; fin_cases i <;> simp [c, h0, h1]
  rw [← hPC] at hc_elem
  obtain ⟨r, c', hc'mem, hc'prim, hceq⟩ := P.elementary_eq_smul_primitive hc_elem
  rw [hPC] at hc'mem
  have heq_rel : 3 * c' 0 = 2 * c' 1 := hc'mem
  have h2 : (2 : ℤ) = r * c' 0 := congrFun hceq 0
  have h3 : (3 : ℤ) = r * c' 1 := congrFun hceq 1
  have hc'0 : c' 0 = 0 ∨ c' 0 = 1 ∨ c' 0 = -1 := by
    rcases hc'prim 0 with h | ⟨g, -, hg⟩
    · exact Or.inl h
    · exact Or.inr ((int_unit_iff (c' 0)).mp ⟨g, hg⟩)
  have hc'1 : c' 1 = 0 ∨ c' 1 = 1 ∨ c' 1 = -1 := by
    rcases hc'prim 1 with h | ⟨g, -, hg⟩
    · exact Or.inl h
    · exact Or.inr ((int_unit_iff (c' 1)).mp ⟨g, hg⟩)
  rcases hc'0 with h0 | h0 | h0 <;> rcases hc'1 with h1 | h1 | h1 <;>
    simp only [h0, h1, mul_zero, mul_one, mul_neg_one] at h2 h3 heq_rel <;> omega

end Witnesses

end Matroid
