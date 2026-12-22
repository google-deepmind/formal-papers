module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Topology.Compactification.GleasonCover.Basic

import Mathlib.Order.Zorn
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Ogasawara–Maeda Representation Theorem for Archimedean Vector Lattices

This module establishes the **Ogasawara–Maeda Representation Theorem** for arbitrary Archimedean
real vector lattices via the Stonean spectrum of their complete Boolean algebra of bands:

1. **Complete Boolean algebra of bands (`VectorLattice.BandLattice E`)**: bundles bands in a real
   vector lattice `E` as a 1-field structure over `Submodule ℝ E` with `SetLike`, `CompleteLattice`,
   disjoint-complement negation, and—when `E` is Archimedean—`CompleteBooleanAlgebra`, together with
   principal band elements `VectorLattice.principalBandElem`.
2. **Stonean band spectrum (`VectorLattice.OgasawaraSpace E`)**: realized as
   `StoneSpectrum (BandLattice E)`, inheriting compactness, Hausdorffness, zero-dimensionality, and
   extremal disconnectedness from `StoneSpectrum`.
3. **Maximal pairwise disjoint positive family (`VectorLattice.maximalDisjointFamily E`)**: built
   via Zorn's lemma, giving a pairwise disjoint clopen family
   `{StoneSpectrum.basicSet (principalBandElem e)}` whose union is open and dense in
   `OgasawaraSpace E`.
4. **Local spectral cuts and global Ogasawara–Maeda representation**: for each `e ≥ 0` and `x : E`,
   defines the spectral bands `posBand e x r` and `negBand e x r`, the open subset
   `localDomain e x` dense in `StoneSpectrum.basicSet (principalBandElem e)`, and the continuous
   real-valued Dedekind-cut function `localFun e x`, then patches them into `ogasawaraDomain E x`
   and `ogasawaraFun E x : OgasawaraSpace E → ℝ`, proving openness, density, continuity, algebraic
   and lattice homomorphism laws (`0`, `-`, `+`, `•`, `⊔`), and faithfulness
   (`eq_zero_of_ogasawaraFun_eq_zero`, `eq_of_ogasawaraFun_eq_on`).
5. **Concrete nontrivial witnesses**: structural witnesses on `BandLattice ℝ`, `OgasawaraSpace ℝ`,
   and `OgasawaraSpace (ℝ × ℝ)`.

## Main declarations

- `VectorLattice.BandLattice`, `VectorLattice.BandLattice.instCompleteLattice`,
  `VectorLattice.BandLattice.instCompleteBooleanAlgebra`, `VectorLattice.principalBandElem`,
  `VectorLattice.principalBandElem_eq_bot_iff`, `VectorLattice.principalBandElem_le_of_abs_le`,
  `VectorLattice.principalBandElem_sup_nonneg`, `VectorLattice.principalBandElem_add_nonneg`,
  `VectorLattice.principalBandElem_inf_nonneg`, `VectorLattice.principalBandElem_smul_of_ne_zero`,
  `VectorLattice.principalBandElem_inf_eq_bot_of_disjoint`
- `VectorLattice.OgasawaraSpace`
- `VectorLattice.exists_maximal_disjoint_pos_family`, `VectorLattice.maximalDisjointFamily`,
  `VectorLattice.pairwise_disjoint_basicSet_maximalDisjointFamily`,
  `VectorLattice.iSup_principalBandElem_maximalDisjointFamily`,
  `VectorLattice.dense_iUnion_basicSet_maximalDisjointFamily`
- `VectorLattice.posBand`, `VectorLattice.negBand`, `VectorLattice.localDomain`,
  `VectorLattice.isOpen_localDomain`, `VectorLattice.closure_localDomain`,
  `VectorLattice.localFun`, `VectorLattice.continuousOn_localFun`,
  `VectorLattice.localFun_zero`, `VectorLattice.localFun_neg`, `VectorLattice.localFun_add`,
  `VectorLattice.localFun_smul`, `VectorLattice.localFun_sup`
- `VectorLattice.ogasawaraDomain`, `VectorLattice.isOpen_ogasawaraDomain`,
  `VectorLattice.dense_ogasawaraDomain`, `VectorLattice.ogasawaraFun`,
  `VectorLattice.continuousOn_ogasawaraFun`, `VectorLattice.ogasawaraFun_zero`,
  `VectorLattice.ogasawaraFun_neg`, `VectorLattice.ogasawaraFun_add`,
  `VectorLattice.ogasawaraFun_smul`, `VectorLattice.ogasawaraFun_sup`,
  `VectorLattice.eq_zero_of_ogasawaraFun_eq_zero`, `VectorLattice.eq_of_ogasawaraFun_eq_on`
- Concrete witnesses: `VectorLattice.nontrivial_bandLattice_real`,
  `VectorLattice.bandLattice_real_eq_bot_or_top`, `VectorLattice.nonempty_ogasawaraSpace_real`,
  `VectorLattice.subsingleton_ogasawaraSpace_real`, `VectorLattice.ogasawaraDomain_real`,
  `VectorLattice.nontrivial_ogasawaraSpace_real_prod`

## References

* Anthony W. Wickstead, *Tensor Products of Archimedean Riesz Spaces: a Representational
  Approach*, arXiv:2402.04934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

private lemma abs_eq_zero_iff' {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : E} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩

private lemma smul_le_smul_of_nonneg_right' {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {r s : ℝ} {u : E}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u := by
  have h := smul_nonneg (sub_nonneg.mpr hrs) hu; rwa [sub_smul, sub_nonneg] at h

private lemma inf_posPart_le_posPart_add {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (p q : E) : p⁺ ⊓ q⁺ ≤ (p + q)⁺ := by
  set u := p⁺ ⊓ q⁺; set v := p⁻ + q⁻
  have hu0 : 0 ≤ u := le_inf (posPart_nonneg p) (posPart_nonneg q)
  have hup : Disjoint u p⁻ := disjoint_of_abs_le_left
    (by rw [abs_of_nonneg hu0, abs_of_nonneg (posPart_nonneg p)]; exact inf_le_left)
    (disjoint_posPart_negPart p)
  have huq : Disjoint u q⁻ := disjoint_of_abs_le_left
    (by rw [abs_of_nonneg hu0, abs_of_nonneg (posPart_nonneg q)]; exact inf_le_right)
    (disjoint_posPart_negPart q)
  have huv_pos : (u - v)⁺ = u := by
    rw [sub_eq_add_neg,
      posPart_add_eq_of_disjoint (disjoint_neg_right.mpr (disjoint_add_right hup huq)),
      posPart_eq_self.mpr hu0, posPart_neg,
      negPart_eq_zero.mpr (add_nonneg (negPart_nonneg p) (negPart_nonneg q)), add_zero]
  have hle : u - v ≤ p + q := by
    have h1 : u ≤ p⁺ + q⁺ := inf_le_left.trans (le_add_of_nonneg_right (posPart_nonneg q))
    have h2 : (p⁺ + q⁺) - v = p + q := by
      dsimp only [v]; calc (p⁺ + q⁺) - (p⁻ + q⁻) = (p⁺ - p⁻) + (q⁺ - q⁻) := by abel
        _ = p + q := by rw [posPart_sub_negPart, posPart_sub_negPart]
    exact h2 ▸ sub_le_sub_right h1 v
  rw [← huv_pos]; exact sup_le_sup_right hle 0

/-! ### Section 1: Complete Boolean Algebra of Bands -/

section BandLatticeSection

/-- A bundled band in a real vector lattice `E`, realized as a `Submodule ℝ E` satisfying
`VectorLattice.IsBand`. -/
structure BandLattice (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E] where
  /-- The underlying real submodule of the band. -/
  toSubmodule : Submodule ℝ E
  /-- Proof that `toSubmodule` is a band in `E`. -/
  isBand' : IsBand toSubmodule

namespace BandLattice

section Basic
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- `SetLike` instance viewing each band `B : BandLattice E` as its carrier subset of `E`. -/
instance instSetLike : SetLike (BandLattice E) E where
  coe B := (B.toSubmodule : Set E)
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `BandLattice E`. -/
instance instPartialOrder : PartialOrder (BandLattice E) := PartialOrder.ofSetLike (BandLattice E)

/-- Extensionality for `BandLattice E` via carrier membership. -/
@[ext] theorem ext {A B : BandLattice E} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

/-- Equality of `BandLattice E` elements from equality of underlying submodules. -/
theorem ext_toSubmodule {A B : BandLattice E} (h : A.toSubmodule = B.toSubmodule) : A = B :=
  SetLike.coe_injective (congrArg (fun M : Submodule ℝ E ↦ (M : Set E)) h)

/-- The underlying `Submodule ℝ E` of a `BandLattice E` element satisfies `IsBand`. -/
lemma isBand (B : BandLattice E) : IsBand B.toSubmodule := B.isBand'

/-- `BandLattice.toSubmodule` is injective. -/
lemma toSubmodule_injective : Function.Injective (toSubmodule (E := E)) :=
  fun _ _ h ↦ ext_toSubmodule h

@[simp, grind =] lemma mem_toSubmodule {B : BandLattice E} {x : E} :
    x ∈ B.toSubmodule ↔ x ∈ B := Iff.rfl

@[simp, grind =] lemma coe_toSubmodule (B : BandLattice E) :
    (B.toSubmodule : Set E) = (B : Set E) := rfl

@[simp, grind =] lemma mem_mk {B : Submodule ℝ E} {hB : IsBand B} {x : E} :
    x ∈ (⟨B, hB⟩ : BandLattice E) ↔ x ∈ B := Iff.rfl

@[simp, grind =] lemma toSubmodule_le_iff {A B : BandLattice E} :
    A.toSubmodule ≤ B.toSubmodule ↔ A ≤ B := Iff.rfl

/-- Binary intersection of bands is a band. -/
lemma isBand_inf (A B : BandLattice E) : IsBand (A.toSubmodule ⊓ B.toSubmodule) :=
  ⟨fun _ _ hxy hy ↦ ⟨A.isBand'.1 hxy hy.1, B.isBand'.1 hxy hy.2⟩,
    fun _ _ hS hx ↦ ⟨A.isBand'.2 (fun s hs ↦ (hS s hs).1) hx,
      B.isBand'.2 (fun s hs ↦ (hS s hs).2) hx⟩⟩
end Basic

section CompleteLatticeInst
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- Bottom band `{0}`. -/
instance instBot : Bot (BandLattice E) where bot := ⟨⊥, isBand_bot⟩

/-- Top band `E`. -/
instance instTop : Top (BandLattice E) where top := ⟨⊤, isBand_top⟩

/-- Binary meet of bands given by intersection. -/
instance instMin : Min (BandLattice E) where
  min A B := ⟨A.toSubmodule ⊓ B.toSubmodule, isBand_inf A B⟩

/-- Binary join of bands given by `bandSpan`. -/
instance instMax : Max (BandLattice E) where
  max A B := ⟨bandSpan ((A : Set E) ∪ (B : Set E)), isBand_bandSpan _⟩

/-- Arbitrary infimum of bands given by submodule intersection. -/
instance instInfSet : InfSet (BandLattice E) where
  sInf S := ⟨sInf (toSubmodule '' S), isBand_sInf (by rintro _ ⟨B, _, rfl⟩; exact B.isBand')⟩

/-- Arbitrary supremum of bands given by `bandSpan`. -/
instance instSupSet : SupSet (BandLattice E) where
  sSup S := ⟨bandSpan (⋃ B ∈ S, (B : Set E)), isBand_bandSpan _⟩

/-- Inhabited instance on `BandLattice E` via `⊥`. -/
instance instInhabited : Inhabited (BandLattice E) := ⟨⊥⟩

/-- Complete lattice structure on `BandLattice E` ordered by inclusion, with meets given by
intersections and joins by `bandSpan`. -/
instance instCompleteLattice : CompleteLattice (BandLattice E) where
  __ := instPartialOrder
  bot := ⊥
  bot_le B x hx := by
    change x ∈ (⊥ : Submodule ℝ E) at hx; rw [Submodule.mem_bot] at hx
    exact hx ▸ B.toSubmodule.zero_mem
  top := ⊤; le_top _ _ _ := trivial
  inf := (· ⊓ ·); inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ hCA hCB _ hx := ⟨hCA hx, hCB hx⟩
  sup := (· ⊔ ·)
  le_sup_left A B := Set.subset_union_left.trans (subset_bandSpan ((A : Set E) ∪ (B : Set E)))
  le_sup_right A B := Set.subset_union_right.trans (subset_bandSpan ((A : Set E) ∪ (B : Set E)))
  sup_le _ _ C hAC hBC := (bandSpan_le_iff C.isBand').mpr (Set.union_subset hAC hBC)
  sInf := sInf
  isGLB_sInf S := ⟨fun B hB ↦ sInf_le (α := Submodule ℝ E) ⟨B, hB, rfl⟩,
    fun A hA ↦ le_sInf (α := Submodule ℝ E) (by rintro _ ⟨B, hB, rfl⟩; exact hA hB)⟩
  sSup := sSup
  isLUB_sSup S := ⟨fun _ hB ↦ (Set.subset_biUnion_of_mem hB).trans (subset_bandSpan _),
    fun C hC ↦ (bandSpan_le_iff C.isBand').mpr (Set.iUnion₂_subset fun _ hB ↦ hC hB)⟩

@[simp, grind =] lemma toSubmodule_bot : (⊥ : BandLattice E).toSubmodule = ⊥ := rfl

omit [IsOrderedAddMonoid E] in
@[simp, grind =] lemma toSubmodule_top : (⊤ : BandLattice E).toSubmodule = ⊤ := rfl

omit [IsOrderedAddMonoid E] in
@[simp, grind =] lemma toSubmodule_inf (A B : BandLattice E) :
    (A ⊓ B).toSubmodule = A.toSubmodule ⊓ B.toSubmodule := rfl

omit [IsOrderedAddMonoid E] in
@[simp, grind =] lemma toSubmodule_sup (A B : BandLattice E) :
    (A ⊔ B).toSubmodule = bandSpan ((A : Set E) ∪ (B : Set E)) := rfl

omit [IsOrderedAddMonoid E] in
@[simp, grind =] lemma toSubmodule_sInf (S : Set (BandLattice E)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl

omit [IsOrderedAddMonoid E] in
@[simp, grind =] lemma toSubmodule_sSup (S : Set (BandLattice E)) :
    (sSup S).toSubmodule = bandSpan (⋃ B ∈ S, (B : Set E)) := rfl

@[simp, grind =] lemma mem_bot {x : E} : x ∈ (⊥ : BandLattice E) ↔ x = 0 := Submodule.mem_bot ℝ

omit [IsOrderedAddMonoid E] in @[simp] lemma mem_top {x : E} : x ∈ (⊤ : BandLattice E) := trivial

omit [IsOrderedAddMonoid E] in @[simp, grind =] lemma mem_inf {A B : BandLattice E} {x : E} :
    x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

omit [IsOrderedAddMonoid E] in @[simp, grind =] lemma mem_sInf {S : Set (BandLattice E)} {x : E} :
    x ∈ sInf S ↔ ∀ B ∈ S, x ∈ B := by
  change x ∈ sInf (toSubmodule '' S) ↔ _; rw [Submodule.mem_sInf]
  exact ⟨fun h B hB ↦ h B.toSubmodule ⟨B, hB, rfl⟩, by rintro h _ ⟨B, hB, rfl⟩; exact h B hB⟩
end CompleteLatticeInst

section ComplAndBoolean
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E]

/-- Disjoint-complement negation `Bᶜ := B^d` on `BandLattice E`. -/
instance instCompl : Compl (BandLattice E) where
  compl B := ⟨disjointComplementSubmodule (B : Set E), isBand_disjointComplementSubmodule _⟩

@[simp, grind =] lemma toSubmodule_compl (B : BandLattice E) :
    (Bᶜ).toSubmodule = disjointComplementSubmodule (B : Set E) := rfl

@[simp, grind =] lemma mem_compl_iff {B : BandLattice E} {x : E} :
    x ∈ Bᶜ ↔ ∀ y ∈ B, Disjoint x y := Iff.rfl

/-- Two bands have trivial meet `⊥` if and only if the first is contained in the disjoint
complement of the second. -/
theorem inf_eq_bot_iff_le_compl (A B : BandLattice E) : A ⊓ B = ⊥ ↔ A ≤ Bᶜ := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h ↦ le_antisymm (fun x hx ↦ ?_) bot_le⟩
  · have hm : |a| ⊓ |b| ∈ A ⊓ B :=
      ⟨A.isBand'.1.mem_of_nonneg_of_le (le_inf (abs_nonneg a) (abs_nonneg b)) inf_le_left
          (A.isBand'.1.abs_mem ha),
        B.isBand'.1.mem_of_nonneg_of_le (le_inf (abs_nonneg a) (abs_nonneg b)) inf_le_right
          (B.isBand'.1.abs_mem hb)⟩
    rw [h, mem_bot] at hm; exact hm
  · exact mem_bot.mpr (disjoint_self_iff.mp (h hx.1 x hx.2))

section ArchimedeanBoolean
variable [IsArchimedeanLatticeGroup E]

private lemma compl_compl' (B : BandLattice E) : Bᶜᶜ = B :=
  ext_toSubmodule (isBand_iff_eq_doubleDisjointComplement.mp B.isBand').symm

private lemma le_iff_inf_compl_eq_bot' (A B : BandLattice E) : A ≤ B ↔ A ⊓ Bᶜ = ⊥ := by
  rw [inf_eq_bot_iff_le_compl, compl_compl']

omit [IsArchimedeanLatticeGroup E] in
private lemma compl_anti' {A B : BandLattice E} (h : A ≤ B) : Bᶜ ≤ Aᶜ :=
  fun _ hx y hy ↦ hx y (h hy)

private lemma compl_sup' (A B : BandLattice E) : (A ⊔ B)ᶜ = Aᶜ ⊓ Bᶜ := by
  refine le_antisymm (le_inf (compl_anti' le_sup_left) (compl_anti' le_sup_right)) ?_
  exact (compl_compl' (Aᶜ ⊓ Bᶜ)).symm.le.trans (compl_anti' (sup_le
    (fun a ha x hx ↦ (hx.1 a ha).symm) (fun b hb x hx ↦ (hx.2 b hb).symm)))

private lemma inf_sup_le_aux (A B C : BandLattice E) : A ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ (A ⊓ C) := by
  rw [le_iff_inf_compl_eq_bot', compl_sup']
  have hAB : A ⊓ (A ⊓ B)ᶜ ≤ Bᶜ := by
    rw [← inf_eq_bot_iff_le_compl]
    have hbot : (A ⊓ B) ⊓ (A ⊓ B)ᶜ = ⊥ := (inf_eq_bot_iff_le_compl _ _).mpr (compl_compl' _).symm.le
    exact le_antisymm
      (le_of_eq_of_le (by ac_rfl : (A ⊓ (A ⊓ B)ᶜ) ⊓ B = (A ⊓ B) ⊓ (A ⊓ B)ᶜ) hbot.le) bot_le
  have hAC : A ⊓ (A ⊓ C)ᶜ ≤ Cᶜ := by
    rw [← inf_eq_bot_iff_le_compl]
    have hbot : (A ⊓ C) ⊓ (A ⊓ C)ᶜ = ⊥ := (inf_eq_bot_iff_le_compl _ _).mpr (compl_compl' _).symm.le
    exact le_antisymm
      (le_of_eq_of_le (by ac_rfl : (A ⊓ (A ⊓ C)ᶜ) ⊓ C = (A ⊓ C) ⊓ (A ⊓ C)ᶜ) hbot.le) bot_le
  have hBC : A ⊓ ((A ⊓ B)ᶜ ⊓ (A ⊓ C)ᶜ) ≤ (B ⊔ C)ᶜ := by
    rw [compl_sup']
    exact le_inf ((inf_le_inf_left A inf_le_left).trans hAB)
      ((inf_le_inf_left A inf_le_right).trans hAC)
  have hbot : (B ⊔ C) ⊓ (B ⊔ C)ᶜ = ⊥ := (inf_eq_bot_iff_le_compl _ _).mpr (compl_compl' _).symm.le
  refine le_antisymm ?_ bot_le
  calc (A ⊓ (B ⊔ C)) ⊓ ((A ⊓ B)ᶜ ⊓ (A ⊓ C)ᶜ)
      = (A ⊓ ((A ⊓ B)ᶜ ⊓ (A ⊓ C)ᶜ)) ⊓ (B ⊔ C) := by ac_rfl
    _ ≤ (B ⊔ C)ᶜ ⊓ (B ⊔ C) := inf_le_inf_right _ hBC
    _ = (B ⊔ C) ⊓ (B ⊔ C)ᶜ := inf_comm _ _
    _ = ⊥ := hbot

/-- In an Archimedean real vector lattice, `BandLattice E` is a `CompleteBooleanAlgebra` with
complementation given by disjoint complement. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (BandLattice E) where
  __ := instCompleteLattice
  le_sup_inf A B C := by
    have h1 := inf_sup_le_aux (A ⊔ B) A C
    have h2 : (A ⊔ B) ⊓ A = A := inf_of_le_right le_sup_left
    have h3 := (inf_comm (A ⊔ B) C).le.trans (inf_sup_le_aux C A B)
    have h4 : (C ⊓ A) ⊔ (C ⊓ B) ≤ A ⊔ (B ⊓ C) :=
      sup_le (inf_le_right.trans le_sup_left) ((inf_comm C B).le.trans le_sup_right)
    exact h1.trans (sup_le (h2.le.trans le_sup_left) (h3.trans h4))
  compl := (·ᶜ); sdiff A B := A ⊓ Bᶜ; himp A B := B ⊔ Aᶜ
  sdiff_eq _ _ := rfl; himp_eq _ _ := rfl
  inf_compl_le_bot B :=
    ((inf_eq_bot_iff_le_compl B Bᶜ).mpr
      (ext_toSubmodule (isBand_iff_eq_doubleDisjointComplement.mp B.isBand')).le).le
  top_le_sup_compl B := by
    have hcc : ∀ A : BandLattice E, Aᶜᶜ = A := fun A ↦
      ext_toSubmodule (isBand_iff_eq_doubleDisjointComplement.mp A.isBand').symm
    have h1 : (⊤ : BandLattice E) ≤ B ⊔ Bᶜ ↔ ⊤ ⊓ (B ⊔ Bᶜ)ᶜ = ⊥ := by
      rw [inf_eq_bot_iff_le_compl, hcc (B ⊔ Bᶜ)]
    rw [h1, top_inf_eq, compl_sup', hcc B, inf_comm]
    exact (inf_eq_bot_iff_le_compl B Bᶜ).mpr (hcc B).symm.le
end ArchimedeanBoolean
end ComplAndBoolean
end BandLattice

section PrincipalBandElem

section Defs
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- The principal band generated by `x : E`, viewed as an element of `BandLattice E`. -/
def principalBandElem (x : E) : BandLattice E := ⟨principalBand x, isBand_principalBand x⟩

/-- Definitional unfolding of `VectorLattice.principalBandElem`. -/
lemma principalBandElem_def (x : E) :
    principalBandElem x = ⟨principalBand x, isBand_principalBand x⟩ := rfl

@[simp, grind =] lemma toSubmodule_principalBandElem (x : E) :
    (principalBandElem x).toSubmodule = principalBand x := rfl

/-- Every element belongs to its own principal band element. -/
lemma mem_principalBandElem_self (x : E) : x ∈ principalBandElem x := mem_principalBand_self x

@[simp, grind =] lemma principalBandElem_le_iff {x : E} {B : BandLattice E} :
    principalBandElem x ≤ B ↔ x ∈ B := principalBand_le_iff B.isBand'
end Defs

section OrderedAddMonoid
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

@[simp] lemma principalBandElem_zero : principalBandElem (0 : E) = ⊥ :=
  BandLattice.ext_toSubmodule principalBand_zero

@[simp] lemma principalBandElem_abs (x : E) : principalBandElem |x| = principalBandElem x :=
  BandLattice.ext_toSubmodule (principalBand_abs x)

@[simp] lemma principalBandElem_neg (x : E) : principalBandElem (-x) = principalBandElem x := by
  rw [← principalBandElem_abs (-x), abs_neg, principalBandElem_abs]

/-- `principalBandElem x = ⊥` if and only if `x = 0`. -/
@[simp] theorem principalBandElem_eq_bot_iff {x : E} : principalBandElem x = ⊥ ↔ x = 0 :=
  ⟨fun h ↦ BandLattice.mem_bot.mp (h ▸ mem_principalBandElem_self x),
    fun h ↦ h ▸ principalBandElem_zero⟩

omit [IsOrderedAddMonoid E] in
/-- If `|x| ≤ |y|`, then `principalBandElem x ≤ principalBandElem y`. -/
theorem principalBandElem_le_of_abs_le {x y : E} (h : |x| ≤ |y|) :
    principalBandElem x ≤ principalBandElem y :=
  principalBandElem_le_iff.mpr
    ((isBand_principalBand y).isOrderIdeal.mem_of_abs_le h (mem_principalBand_self y))

/-- If `0 ≤ x ≤ y`, then `principalBandElem x ≤ principalBandElem y`. -/
theorem principalBandElem_le_of_nonneg_le {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) :
    principalBandElem x ≤ principalBandElem y :=
  principalBandElem_le_of_abs_le ((abs_of_nonneg hx).trans_le (hxy.trans (le_abs_self y)))

/-- For `x, y ≥ 0`, `principalBandElem (x ⊔ y) = principalBandElem x ⊔ principalBandElem y`. -/
theorem principalBandElem_sup_nonneg {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    principalBandElem (x ⊔ y) = principalBandElem x ⊔ principalBandElem y := by
  refine le_antisymm ?_ (sup_le (principalBandElem_le_of_nonneg_le hx le_sup_left)
    (principalBandElem_le_of_nonneg_le hy le_sup_right))
  exact principalBandElem_le_iff.mpr ((principalBandElem x ⊔ principalBandElem y).isBand'.1.sup_mem
    ((le_sup_left : principalBandElem x ≤ _) (mem_principalBandElem_self x))
    ((le_sup_right : principalBandElem y ≤ _) (mem_principalBandElem_self y)))

/-- For `x, y ≥ 0`, `principalBandElem (x + y) = principalBandElem x ⊔ principalBandElem y`. -/
theorem principalBandElem_add_nonneg {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    principalBandElem (x + y) = principalBandElem x ⊔ principalBandElem y := by
  refine le_antisymm ?_ (sup_le
    (principalBandElem_le_of_nonneg_le hx (le_add_of_nonneg_right hy))
    (principalBandElem_le_of_nonneg_le hy (le_add_of_nonneg_left hx)))
  exact principalBandElem_le_iff.mpr
    ((principalBandElem x ⊔ principalBandElem y).toSubmodule.add_mem
      ((le_sup_left : principalBandElem x ≤ _) (mem_principalBandElem_self x))
      ((le_sup_right : principalBandElem y ≤ _) (mem_principalBandElem_self y)))

omit [IsOrderedAddMonoid E] in
/-- Nonzero real scaling preserves principal bands:
`principalBandElem (c • x) = principalBandElem x`. -/
theorem principalBandElem_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : E) :
    principalBandElem (c • x) = principalBandElem x := by
  refine le_antisymm
    (principalBandElem_le_iff.mpr
      ((principalBandElem x).toSubmodule.smul_mem c (mem_principalBandElem_self x)))
    (principalBandElem_le_iff.mpr ?_)
  have hmem := (principalBandElem (c • x)).toSubmodule.smul_mem c⁻¹
    (mem_principalBandElem_self (c • x))
  rwa [inv_smul_smul₀ hc] at hmem

section PosSMul
variable [PosSMulMono ℝ E]

/-- Membership in the complement `(principalBandElem x)ᶜ` is equivalent to disjointness from `x`. -/
@[grind =] lemma mem_compl_principalBandElem_iff {x y : E} :
    y ∈ (principalBandElem x)ᶜ ↔ Disjoint y x := by
  refine ⟨fun hy ↦ hy x (mem_principalBandElem_self x), fun h z hz ↦ ?_⟩
  let Dy : BandLattice E :=
    ⟨disjointComplementSubmodule {y}, isBand_disjointComplementSubmodule {y}⟩
  have hsub : principalBandElem x ≤ Dy :=
    principalBandElem_le_iff.mpr fun _ hw ↦ Set.mem_singleton_iff.mp hw ▸ h.symm
  exact (hsub hz y (Set.mem_singleton y)).symm

/-- Disjoint elements generate bands with trivial meet. -/
theorem principalBandElem_inf_eq_bot_of_disjoint {x y : E} (h : Disjoint x y) :
    principalBandElem x ⊓ principalBandElem y = ⊥ :=
  (BandLattice.inf_eq_bot_iff_le_compl _ _).mpr
    (principalBandElem_le_iff.mpr (mem_compl_principalBandElem_iff.mpr h))

/-- In an Archimedean real vector lattice,
`principalBandElem (x ⊓ y) = principalBandElem x ⊓ principalBandElem y` for `x, y ≥ 0`. -/
theorem principalBandElem_inf_nonneg [IsArchimedeanLatticeGroup E] {x y : E}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    principalBandElem (x ⊓ y) = principalBandElem x ⊓ principalBandElem y := by
  refine le_antisymm (le_inf (principalBandElem_le_of_nonneg_le (le_inf hx hy) inf_le_left)
    (principalBandElem_le_of_nonneg_le (le_inf hx hy) inf_le_right)) ?_
  rw [← sdiff_eq_bot_iff, sdiff_eq]
  refine le_antisymm (fun z ⟨⟨hzx, hzy⟩, hzc⟩ ↦ BandLattice.mem_bot.mpr ?_) bot_le
  have hz_disj : Disjoint |z| (x ⊓ y) :=
    mem_compl_principalBandElem_iff.mp ((principalBandElem (x ⊓ y))ᶜ.isBand'.1.abs_mem hzc)
  have hzx_disj : Disjoint (|z| ⊓ x) y := by
    rw [disjoint_iff_of_nonneg (le_inf (abs_nonneg z) hx) hy, inf_assoc]
    exact (disjoint_iff_of_nonneg (abs_nonneg z) (le_inf hx hy)).mp hz_disj
  have hzx_mem : |z| ⊓ x ∈ principalBandElem y ⊓ (principalBandElem y)ᶜ :=
    ⟨(principalBandElem y).isBand'.1.mem_of_nonneg_of_le (le_inf (abs_nonneg z) hx) inf_le_left
        ((principalBandElem y).isBand'.1.abs_mem hzy), mem_compl_principalBandElem_iff.mpr hzx_disj⟩
  rw [inf_compl_eq_bot, BandLattice.mem_bot] at hzx_mem
  have hz_mem_x : |z| ∈ principalBandElem x ⊓ (principalBandElem x)ᶜ :=
    ⟨(principalBandElem x).isBand'.1.abs_mem hzx,
      mem_compl_principalBandElem_iff.mpr ((disjoint_iff_of_nonneg (abs_nonneg z) hx).mpr hzx_mem)⟩
  rw [inf_compl_eq_bot, BandLattice.mem_bot] at hz_mem_x
  exact abs_eq_zero_iff'.mp hz_mem_x
end PosSMul
end OrderedAddMonoid
end PrincipalBandElem
end BandLatticeSection

/-! ### Section 2: Stonean Band Spectrum (`OgasawaraSpace`) -/

/-- The Stonean band spectrum $\mathrm{Spec}_{\mathrm{B}}(\mathrm{Band}(E))$ of an Archimedean real
vector lattice `E`, realized as `StoneSpectrum (BandLattice E)`. -/
abbrev OgasawaraSpace (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] : Type _ :=
  StoneSpectrum (BandLattice E)

/-! ### Section 3: Maximal Pairwise Disjoint Positive Family -/

section MaximalDisjointFamily

section Existence
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Every lattice-ordered abelian group admits a maximal pairwise disjoint family of strictly
positive elements (via Zorn's lemma). -/
theorem exists_maximal_disjoint_pos_family :
    ∃ S : Set E, (∀ e ∈ S, 0 < e) ∧ S.Pairwise Disjoint ∧
      ∀ x : E, 0 < x → ∃ e ∈ S, ¬ Disjoint x e := by
  let 𝒞 : Set (Set E) := {S : Set E | (∀ e ∈ S, 0 < e) ∧ S.Pairwise Disjoint}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ s ∈ c, s ⊆ ub := fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨fun _ ⟨_, hSc, heS⟩ ↦ (hc hSc).1 _ heS, ?_⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨S₁, hS₁, hx⟩ y ⟨S₂, hS₂, hy⟩ hxy
    rcases hch.total hS₁ hS₂ with h12 | h21
    · exact (hc hS₂).2 (h12 hx) hy hxy
    · exact (hc hS₁).2 hx (h21 hy) hxy
  obtain ⟨S, hSmax⟩ := zorn_subset 𝒞 hchain
  refine ⟨S, hSmax.prop.1, hSmax.prop.2, fun x hx ↦ ?_⟩
  by_contra hdisj; push Not at hdisj
  have hTmem : insert x S ∈ 𝒞 := ⟨fun e he ↦ he.elim (fun h ↦ h ▸ hx) (hSmax.prop.1 e),
    hSmax.prop.2.insert fun e he _ ↦ ⟨hdisj e he, (hdisj e he).symm⟩⟩
  exact hx.ne' (disjoint_self_iff.mp
    (hdisj x ((hSmax.le_of_ge hTmem (Set.subset_insert x S)) (Set.mem_insert x S))))

variable (E) in
/-- A canonical maximal pairwise disjoint family of strictly positive elements in `E`. -/
noncomputable def maximalDisjointFamily : Set E :=
  (exists_maximal_disjoint_pos_family (E := E)).choose

/-- Definitional unfolding of `VectorLattice.maximalDisjointFamily`. -/
lemma maximalDisjointFamily_def :
    maximalDisjointFamily E = (exists_maximal_disjoint_pos_family (E := E)).choose := rfl

/-- Every element of `maximalDisjointFamily E` is strictly positive. -/
theorem maximalDisjointFamily_pos {e : E} (he : e ∈ maximalDisjointFamily E) : 0 < e :=
  (exists_maximal_disjoint_pos_family (E := E)).choose_spec.1 e he

/-- Distinct elements of `maximalDisjointFamily E` are pairwise disjoint. -/
theorem maximalDisjointFamily_pairwise : (maximalDisjointFamily E).Pairwise Disjoint :=
  (exists_maximal_disjoint_pos_family (E := E)).choose_spec.2.1

/-- Every strictly positive element of `E` fails to be disjoint from some member of
`maximalDisjointFamily E`. -/
theorem exists_not_disjoint_maximalDisjointFamily {x : E} (hx : 0 < x) :
    ∃ e ∈ maximalDisjointFamily E, ¬ Disjoint x e :=
  (exists_maximal_disjoint_pos_family (E := E)).choose_spec.2.2 x hx
end Existence

section SpectralCover
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- The basic clopen sets `StoneSpectrum.basicSet (principalBandElem e)` for
`e ∈ maximalDisjointFamily E` are pairwise disjoint. -/
theorem pairwise_disjoint_basicSet_maximalDisjointFamily :
    (maximalDisjointFamily E).Pairwise fun e₁ e₂ ↦
      _root_.Disjoint (StoneSpectrum.basicSet (principalBandElem e₁))
        (StoneSpectrum.basicSet (principalBandElem e₂)) := by
  intro e₁ he₁ e₂ he₂ hne
  rw [Set.disjoint_iff_inter_eq_empty, ← StoneSpectrum.basicSet_inf,
    principalBandElem_inf_eq_bot_of_disjoint (maximalDisjointFamily_pairwise he₁ he₂ hne),
    StoneSpectrum.basicSet_bot]

/-- A point `σ : OgasawaraSpace E` belongs to at most one basic set
`StoneSpectrum.basicSet (principalBandElem e)` for `e ∈ maximalDisjointFamily E`. -/
theorem eq_of_mem_basicSet_maximalDisjointFamily {e₁ e₂ : E}
    (he₁ : e₁ ∈ maximalDisjointFamily E) (he₂ : e₂ ∈ maximalDisjointFamily E)
    {σ : OgasawaraSpace E} (h₁ : σ ∈ StoneSpectrum.basicSet (principalBandElem e₁))
    (h₂ : σ ∈ StoneSpectrum.basicSet (principalBandElem e₂)) : e₁ = e₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_basicSet_maximalDisjointFamily he₁ he₂ hne) h₁ h₂

variable (E) in
/-- The supremum of the principal bands generated by `maximalDisjointFamily E` is `⊤`. -/
theorem iSup_principalBandElem_maximalDisjointFamily :
    (⨆ e ∈ maximalDisjointFamily E, principalBandElem e) = (⊤ : BandLattice E) := by
  set M : BandLattice E := ⨆ e ∈ maximalDisjointFamily E, principalBandElem e
  rw [← compl_eq_bot]; refine le_antisymm (fun x hx ↦ ?_) bot_le; rw [BandLattice.mem_bot]
  by_contra hx0
  have habs_pos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (mt (abs_eq_zero_iff'.mp ∘ Eq.symm) hx0)
  obtain ⟨e, he, hndisj⟩ := exists_not_disjoint_maximalDisjointFamily habs_pos
  exact hndisj (disjoint_abs_left.mpr
    (hx e ((le_biSup (fun e ↦ principalBandElem e) he) (mem_principalBandElem_self e))))

variable (E) in
/-- The union of the basic clopen sets `StoneSpectrum.basicSet (principalBandElem e)` over
`e ∈ maximalDisjointFamily E` is open in `OgasawaraSpace E`. -/
theorem isOpen_iUnion_basicSet_maximalDisjointFamily :
    IsOpen (⋃ e ∈ maximalDisjointFamily E, StoneSpectrum.basicSet (principalBandElem e)) :=
  isOpen_biUnion fun e _ ↦ StoneSpectrum.isOpen_basicSet (principalBandElem e)

variable (E) in
/-- The union of the basic clopen sets `StoneSpectrum.basicSet (principalBandElem e)` over
`e ∈ maximalDisjointFamily E` is dense in `OgasawaraSpace E`. -/
theorem dense_iUnion_basicSet_maximalDisjointFamily :
    Dense (⋃ e ∈ maximalDisjointFamily E, StoneSpectrum.basicSet (principalBandElem e)) := by
  rw [dense_iff_closure_eq]
  have hrewrite :
      (⋃ e ∈ maximalDisjointFamily E, StoneSpectrum.basicSet (principalBandElem e)) =
        ⋃ e : maximalDisjointFamily E, StoneSpectrum.basicSet (principalBandElem e.val) := by
    ext σ; simp
  rw [hrewrite, StoneSpectrum.closure_iUnion_basicSet,
    iSup_subtype'' (maximalDisjointFamily E) principalBandElem,
    iSup_principalBandElem_maximalDisjointFamily, StoneSpectrum.basicSet_top]
end SpectralCover
end MaximalDisjointFamily

/-! ### Section 4: Local Spectral Cut Functions -/

section LocalRepresentation

section PosNegDefs
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- Upper spectral band `B_{(x - r • e)⁺}` of `x` relative to `e` at threshold `r : ℝ`. -/
def posBand (e x : E) (r : ℝ) : BandLattice E := principalBandElem (x - r • e)⁺

/-- Definitional unfolding of `VectorLattice.posBand`. -/
lemma posBand_def (e x : E) (r : ℝ) : posBand e x r = principalBandElem (x - r • e)⁺ := rfl

/-- Lower spectral band `B_{(r • e - x)⁺}` of `x` relative to `e` at threshold `r : ℝ`. -/
def negBand (e x : E) (r : ℝ) : BandLattice E := principalBandElem (r • e - x)⁺

/-- Definitional unfolding of `VectorLattice.negBand`. -/
lemma negBand_def (e x : E) (r : ℝ) : negBand e x r = principalBandElem (r • e - x)⁺ := rfl

/-- Negation swaps `posBand` and `negBand` with negated threshold. -/
lemma posBand_neg (e x : E) (r : ℝ) : posBand e (-x) r = negBand e x (-r) := by
  simp only [posBand, negBand, neg_smul, sub_eq_add_neg, add_comm]

/-- Negation swaps `negBand` and `posBand` with negated threshold. -/
lemma negBand_neg (e x : E) (r : ℝ) : negBand e (-x) r = posBand e x (-r) := by
  simp only [posBand, negBand, neg_smul, sub_eq_add_neg, neg_neg, add_comm]
end PosNegDefs

section PosNegOrder
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- `posBand` turns binary joins into joins of bands. -/
theorem posBand_sup (e x y : E) (r : ℝ) :
    posBand e (x ⊔ y) r = posBand e x r ⊔ posBand e y r := by
  have heq : ((x ⊔ y) - r • e)⁺ = (x - r • e)⁺ ⊔ (y - r • e)⁺ := by
    rw [posPart_def, posPart_def, posPart_def, sup_sub]; ac_rfl
  rw [posBand, heq, principalBandElem_sup_nonneg (posPart_nonneg _) (posPart_nonneg _)]; rfl

section PosSMul
variable [PosSMulMono ℝ E]

/-- At any threshold `r`, `posBand e x r` and `negBand e x r` have trivial meet. -/
theorem posBand_inf_negBand (e x : E) (r : ℝ) : posBand e x r ⊓ negBand e x r = ⊥ := by
  refine principalBandElem_inf_eq_bot_of_disjoint ?_
  rw [show r • e - x = -(x - r • e) by abel, posPart_neg]
  exact disjoint_posPart_negPart (x - r • e)

/-- For `0 ≤ e`, `posBand e x` is antitone in the threshold `r : ℝ`. -/
theorem posBand_antitone {e : E} (he : 0 ≤ e) (x : E) : Antitone (posBand e x) := fun _ _ hrs ↦
  principalBandElem_le_of_nonneg_le (posPart_nonneg _)
    (sup_le_sup_right (sub_le_sub_left (smul_le_smul_of_nonneg_right' hrs he) x) 0)

/-- For `0 ≤ e`, `negBand e x` is monotone in the threshold `r : ℝ`. -/
theorem negBand_mono {e : E} (he : 0 ≤ e) (x : E) : Monotone (negBand e x) := fun _ _ hrs ↦
  principalBandElem_le_of_nonneg_le (posPart_nonneg _)
    (sup_le_sup_right (sub_le_sub_right (smul_le_smul_of_nonneg_right' hrs he) x) 0)

/-- For `0 ≤ e` and `r < s`, `principalBandElem e` is covered by `posBand e x r ⊔ negBand e x s`. -/
theorem principalBandElem_le_posBand_sup_negBand {e : E} (he : 0 ≤ e) (x : E) {r s : ℝ}
    (hrs : r < s) : principalBandElem e ≤ posBand e x r ⊔ negBand e x s := by
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hdecomp : (s - r) • e = (x - r • e) + (s • e - x) := by rw [sub_smul]; abel
  have hle : (s - r) • e ≤ (x - r • e)⁺ + (s • e - x)⁺ := by
    calc (s - r) • e = ((s - r) • e)⁺ := (posPart_eq_self.mpr (smul_nonneg hsr.le he)).symm
      _ = ((x - r • e) + (s • e - x))⁺ := by rw [hdecomp]
      _ ≤ (x - r • e)⁺ + (s • e - x)⁺ := posPart_add_le _ _
  calc principalBandElem e = principalBandElem ((s - r) • e) :=
        (principalBandElem_smul_of_ne_zero hsr.ne' e).symm
    _ ≤ principalBandElem ((x - r • e)⁺ + (s • e - x)⁺) :=
        principalBandElem_le_of_nonneg_le (smul_nonneg hsr.le he) hle
    _ = posBand e x r ⊔ negBand e x s :=
        principalBandElem_add_nonneg (posPart_nonneg _) (posPart_nonneg _)

omit [IsOrderedAddMonoid E] in
/-- Positive scaling invariance for `posBand`. -/
theorem posBand_smul_of_pos (e x : E) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    posBand e (c • x) (c * r) = posBand e x r := by
  rw [posBand, posBand, mul_smul, ← smul_sub, posPart_smul_of_nonneg hc.le,
    principalBandElem_smul_of_ne_zero hc.ne']

omit [IsOrderedAddMonoid E] in
/-- Positive scaling invariance for `negBand`. -/
theorem negBand_smul_of_pos (e x : E) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    negBand e (c • x) (c * r) = negBand e x r := by
  rw [negBand, negBand, mul_smul, ← smul_sub, posPart_smul_of_nonneg hc.le,
    principalBandElem_smul_of_ne_zero hc.ne']
end PosSMul
end PosNegOrder

section ArchimedeanLocal
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- Meet subadditivity for `posBand`:
`posBand e x a ⊓ posBand e y b ≤ posBand e (x + y) (a + b)`. -/
theorem posBand_inf_le_posBand_add (e x y : E) (a b : ℝ) :
    posBand e x a ⊓ posBand e y b ≤ posBand e (x + y) (a + b) := by
  rw [posBand, posBand, ← principalBandElem_inf_nonneg (posPart_nonneg _) (posPart_nonneg _),
    posBand]
  refine principalBandElem_le_of_nonneg_le (le_inf (posPart_nonneg _) (posPart_nonneg _)) ?_
  have heq : (x - a • e) + (y - b • e) = (x + y) - (a + b) • e := by rw [add_smul]; abel
  exact heq ▸ inf_posPart_le_posPart_add (x - a • e) (y - b • e)

/-- Meet subadditivity for `negBand`:
`negBand e x a ⊓ negBand e y b ≤ negBand e (x + y) (a + b)`. -/
theorem negBand_inf_le_negBand_add (e x y : E) (a b : ℝ) :
    negBand e x a ⊓ negBand e y b ≤ negBand e (x + y) (a + b) := by
  rw [negBand, negBand, ← principalBandElem_inf_nonneg (posPart_nonneg _) (posPart_nonneg _),
    negBand]
  refine principalBandElem_le_of_nonneg_le (le_inf (posPart_nonneg _) (posPart_nonneg _)) ?_
  have heq : (a • e - x) + (b • e - y) = (a + b) • e - (x + y) := by rw [add_smul]; abel
  exact heq ▸ inf_posPart_le_posPart_add (a • e - x) (b • e - y)

/-- `negBand` turns binary joins into meets of bands. -/
theorem negBand_sup (e x y : E) (r : ℝ) :
    negBand e (x ⊔ y) r = negBand e x r ⊓ negBand e y r := by
  let _ : DistribLattice E := AddCommGroup.toDistribLattice E
  have hsub : r • e - (x ⊔ y) = (r • e - x) ⊓ (r • e - y) := by
    rw [sub_eq_add_neg, neg_sup, add_inf, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have heq : (r • e - (x ⊔ y))⁺ = (r • e - x)⁺ ⊓ (r • e - y)⁺ := by
    rw [posPart_def, posPart_def, posPart_def, hsub, sup_inf_right]
  rw [negBand, heq, principalBandElem_inf_nonneg (posPart_nonneg _) (posPart_nonneg _)]; rfl

/-- Local open domain on `StoneSpectrum.basicSet (principalBandElem e)` where `x` is spectrally
finite relative to `e`. -/
def localDomain (e x : E) : Set (OgasawaraSpace E) :=
  ⋃ n : ℕ,
    StoneSpectrum.basicSet (principalBandElem e) \ StoneSpectrum.basicSet (posBand e |x| (n : ℝ))

/-- Definitional unfolding of `VectorLattice.localDomain`. -/
lemma localDomain_def (e x : E) :
    localDomain e x =
      ⋃ n : ℕ,
        StoneSpectrum.basicSet (principalBandElem e) \
          StoneSpectrum.basicSet (posBand e |x| (n : ℝ)) := rfl

@[simp, grind =] lemma mem_localDomain_iff {e x : E} {σ : OgasawaraSpace E} :
    σ ∈ localDomain e x ↔
      principalBandElem e ∈ σ ∧ ∃ n : ℕ, posBand e |x| (n : ℝ) ∉ σ := by
  simp only [localDomain, Set.mem_iUnion, Set.mem_sdiff, StoneSpectrum.mem_basicSet]
  exact ⟨fun ⟨n, he, hn⟩ ↦ ⟨he, n, hn⟩, fun ⟨he, n, hn⟩ ↦ ⟨n, he, hn⟩⟩

/-- `localDomain e x` is contained in `StoneSpectrum.basicSet (principalBandElem e)`. -/
lemma localDomain_subset_basicSet (e x : E) :
    localDomain e x ⊆ StoneSpectrum.basicSet (principalBandElem e) :=
  fun _ hσ ↦ (mem_localDomain_iff.mp hσ).1

/-- `localDomain e x` is open in `OgasawaraSpace E`. -/
theorem isOpen_localDomain (e x : E) : IsOpen (localDomain e x) :=
  isOpen_iUnion fun n ↦ by
    rw [← StoneSpectrum.basicSet_sdiff]
    exact StoneSpectrum.isOpen_basicSet _

/-- For `0 ≤ e`, `localDomain e x` is dense in `StoneSpectrum.basicSet (principalBandElem e)`, so
its closure equals `StoneSpectrum.basicSet (principalBandElem e)`. -/
theorem closure_localDomain {e : E} (he : 0 ≤ e) (x : E) :
    closure (localDomain e x) = StoneSpectrum.basicSet (principalBandElem e) := by
  have hrewrite :
      localDomain e x =
        ⋃ n : ℕ, StoneSpectrum.basicSet (principalBandElem e \ posBand e |x| n) := by
    ext σ; simp [localDomain]
  rw [hrewrite, StoneSpectrum.closure_iUnion_basicSet]
  refine congrArg StoneSpectrum.basicSet (le_antisymm (iSup_le fun _ ↦ sdiff_le) ?_)
  set D : BandLattice E := ⨆ n : ℕ, (principalBandElem e \ posBand e |x| (n : ℝ))
  set B : BandLattice E := principalBandElem e ⊓ Dᶜ
  rw [← sdiff_eq_bot_iff, sdiff_eq]; change B = ⊥
  have hBle : ∀ n : ℕ, B ≤ posBand e |x| (n : ℝ) := fun n ↦ by
    rw [← sdiff_eq_bot_iff, sdiff_eq]; refine le_antisymm ?_ bot_le
    calc (principalBandElem e ⊓ Dᶜ) ⊓ (posBand e |x| (n : ℝ))ᶜ
        = (principalBandElem e \ posBand e |x| (n : ℝ)) ⊓ Dᶜ := by
          rw [sdiff_eq]; exact inf_right_comm _ _ _
      _ ≤ D ⊓ Dᶜ := inf_le_inf_right Dᶜ
            (le_iSup (fun k : ℕ ↦ principalBandElem e \ posBand e |x| k) n)
      _ = ⊥ := inf_compl_eq_bot
  refine le_antisymm (fun w hw ↦ BandLattice.mem_bot.mpr ?_) bot_le
  by_contra hw0
  have hwabsB : |w| ∈ B := B.isBand'.1.abs_mem hw
  set v := |w| ⊓ e; have hv0 : 0 ≤ v := le_inf (abs_nonneg w) he
  have hvB : v ∈ B := B.isBand'.1.mem_of_nonneg_of_le hv0 inf_le_left hwabsB
  have hvne : v ≠ 0 := fun hvz ↦ by
    have hmem : |w| ∈ principalBandElem e ⊓ (principalBandElem e)ᶜ :=
      ⟨hwabsB.1, BandLattice.mem_compl_iff.mpr
        (mem_compl_principalBandElem_iff.mpr ((disjoint_iff_of_nonneg (abs_nonneg w) he).mpr hvz))⟩
    rw [inf_compl_eq_bot, BandLattice.mem_bot] at hmem; exact hw0 (abs_eq_zero_iff'.mp hmem)
  have hnsmul : ∀ n : ℕ, n • v ≤ |x| := fun n ↦ by
    have hvn : v ∈ (negBand e |x| (n : ℝ))ᶜ :=
      ((BandLattice.inf_eq_bot_iff_le_compl _ _).mp
        (posBand_inf_negBand e |x| (n : ℝ))) (hBle n hvB)
    have hdisj2 : Disjoint ((n : ℝ) • v) ((n : ℝ) • v - |x|)⁺ :=
      disjoint_smul_left (n : ℝ) (disjoint_of_abs_le_right
        (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
            exact sup_le_sup_right (sub_le_sub_right
              (smul_le_smul_of_nonneg_left inf_le_right (Nat.cast_nonneg n)) |x|) 0)
        (mem_compl_principalBandElem_iff.mp hvn))
    have hself : Disjoint ((n : ℝ) • v - |x|)⁺ ((n : ℝ) • v - |x|)⁺ :=
      disjoint_of_abs_le_left
        (by rw [abs_of_nonneg (posPart_nonneg _),
              abs_of_nonneg (smul_nonneg (Nat.cast_nonneg n) hv0)]
            exact sup_le (sub_le_self _ (abs_nonneg x)) (smul_nonneg (Nat.cast_nonneg n) hv0))
        hdisj2
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact sub_nonpos.mp (posPart_eq_zero.mp (disjoint_self_iff.mp hself))
  exact hvne (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hv0 (abs_nonneg x) hnsmul)

@[simp] lemma localDomain_neg (e x : E) : localDomain e (-x) = localDomain e x := by
  simp only [localDomain, abs_neg]

/-- On `0`, `localDomain e 0` equals `StoneSpectrum.basicSet (principalBandElem e)`. -/
lemma localDomain_zero (e : E) :
    localDomain e (0 : E) = StoneSpectrum.basicSet (principalBandElem e) := by
  refine Set.Subset.antisymm (localDomain_subset_basicSet e 0) fun σ hσ ↦
    mem_localDomain_iff.mpr ⟨hσ, 0, ?_⟩
  have hzero : posBand e |(0 : E)| ((0 : ℕ) : ℝ) = ⊥ := by simp [posBand]
  rw [hzero]; exact σ.bot_notMem

private lemma localDomain_inter_subset_of_abs_le {e x y z : E} (hz : |z| ≤ |x| + |y|) :
    localDomain e x ∩ localDomain e y ⊆ localDomain e z := by
  rintro σ ⟨hx, hy⟩
  obtain ⟨he, m, hm⟩ := mem_localDomain_iff.mp hx; obtain ⟨-, n, hn⟩ := mem_localDomain_iff.mp hy
  refine mem_localDomain_iff.mpr ⟨he, m + n, fun hmem ↦ ?_⟩
  have h1 : |z| - ((m + n : ℕ) : ℝ) • e ≤ (|x| - (m : ℝ) • e) + (|y| - (n : ℝ) • e) := by
    rw [Nat.cast_add, add_smul]
    calc |z| - ((m : ℝ) • e + (n : ℝ) • e)
        ≤ (|x| + |y|) - ((m : ℝ) • e + (n : ℝ) • e) := sub_le_sub_right hz _
      _ = (|x| - (m : ℝ) • e) + (|y| - (n : ℝ) • e) := by abel
  have hband : posBand e |z| ((m + n : ℕ) : ℝ) ≤
      posBand e |x| (m : ℝ) ⊔ posBand e |y| (n : ℝ) := by
    rw [posBand, posBand, posBand,
      ← principalBandElem_add_nonneg (posPart_nonneg _) (posPart_nonneg _)]
    exact principalBandElem_le_of_nonneg_le (posPart_nonneg _)
      ((sup_le_sup_right h1 0).trans (posPart_add_le _ _))
  exact (StoneSpectrum.sup_mem_iff.mp (σ.mem_of_le hband hmem)).elim hm hn

/-- `localDomain e x ∩ localDomain e y` is contained in `localDomain e (x + y)`. -/
lemma localDomain_inter_subset_add (e x y : E) :
    localDomain e x ∩ localDomain e y ⊆ localDomain e (x + y) :=
  localDomain_inter_subset_of_abs_le (abs_add_le x y)

/-- `localDomain e x` is contained in `localDomain e (c • x)` for every `c : ℝ`. -/
lemma localDomain_subset_smul (e : E) (c : ℝ) (x : E) :
    localDomain e x ⊆ localDomain e (c • x) := by
  intro σ hσ; obtain ⟨he, n, hn⟩ := mem_localDomain_iff.mp hσ
  rcases eq_or_ne c 0 with rfl | hc
  · refine mem_localDomain_iff.mpr ⟨he, 0, ?_⟩; simp [posBand]
  · obtain ⟨m, hm⟩ := exists_nat_ge |c|
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero] at hm; exact hc (abs_eq_zero.mp (le_antisymm hm (abs_nonneg c)))
    refine mem_localDomain_iff.mpr ⟨he, m * n, fun hmem ↦ hn ?_⟩
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
    have h1 : |c • x| - ((m * n : ℕ) : ℝ) • e ≤ (m : ℝ) • (|x| - (n : ℝ) • e) := by
      rw [abs_smul, Nat.cast_mul, mul_smul, smul_sub]
      exact sub_le_sub_right (smul_le_smul_of_nonneg_right' hm (abs_nonneg x)) _
    have h2 : (|c • x| - ((m * n : ℕ) : ℝ) • e)⁺ ≤ (m : ℝ) • (|x| - (n : ℝ) • e)⁺ :=
      (sup_le_sup_right h1 0).trans_eq (posPart_smul_of_nonneg hm_pos_r.le _)
    exact σ.mem_of_le ((principalBandElem_le_of_nonneg_le (posPart_nonneg _) h2).trans_eq
      (principalBandElem_smul_of_ne_zero hm_pos_r.ne' _)) hmem

/-- `localDomain e x ∩ localDomain e y` is contained in `localDomain e (x ⊔ y)`. -/
lemma localDomain_inter_subset_sup (e x y : E) :
    localDomain e x ∩ localDomain e y ⊆ localDomain e (x ⊔ y) := by
  refine localDomain_inter_subset_of_abs_le (sup_le ?_ ?_)
  · exact sup_le ((le_abs_self x).trans (le_add_of_nonneg_right (abs_nonneg y)))
      ((le_abs_self y).trans (le_add_of_nonneg_left (abs_nonneg x)))
  · rw [neg_sup]
    exact inf_le_left.trans ((neg_le_abs x).trans (le_add_of_nonneg_right (abs_nonneg y)))

/-- Local Dedekind-cut function `localFun e x σ = sSup {r : ℝ | posBand e x r ∈ σ}`. -/
noncomputable def localFun (e x : E) (σ : OgasawaraSpace E) : ℝ :=
  sSup {r : ℝ | posBand e x r ∈ σ}

/-- Definitional unfolding of `VectorLattice.localFun`. -/
lemma localFun_def (e x : E) (σ : OgasawaraSpace E) :
    localFun e x σ = sSup {r : ℝ | posBand e x r ∈ σ} := rfl

/-- On `localDomain e x` (for `0 ≤ e`), the spectral cut `{r : ℝ | posBand e x r ∈ σ}` is bounded
above. -/
theorem bddAbove_posBand_mem {e : E} (he : 0 ≤ e) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) : BddAbove {r : ℝ | posBand e x r ∈ σ} := by
  obtain ⟨_, n, hn⟩ := mem_localDomain_iff.mp hσ
  refine ⟨(n : ℝ), fun r hr ↦ ?_⟩; by_contra hlt; push Not at hlt
  have hle1 : posBand e x r ≤ posBand e |x| r :=
    principalBandElem_le_of_nonneg_le (posPart_nonneg _)
      (sup_le_sup_right (sub_le_sub_right (le_abs_self x) _) 0)
  exact hn (σ.mem_of_le (hle1.trans (posBand_antitone he |x| hlt.le)) hr)

/-- On `localDomain e x` (for `0 ≤ e`), the spectral cut `{r : ℝ | posBand e x r ∈ σ}` is
nonempty. -/
theorem nonempty_posBand_mem {e : E} (he : 0 ≤ e) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) : {r : ℝ | posBand e x r ∈ σ}.Nonempty := by
  obtain ⟨heσ, n, hn⟩ := mem_localDomain_iff.mp hσ; refine ⟨-(n : ℝ) - 1, ?_⟩
  have hcov := principalBandElem_le_posBand_sup_negBand he x (r := -(n : ℝ) - 1) (s := -(n : ℝ))
    (by linarith)
  have hneg_le : negBand e x (-(n : ℝ)) ≤ posBand e |x| (n : ℝ) := by
    refine principalBandElem_le_of_nonneg_le (posPart_nonneg _) (sup_le_sup_right ?_ 0)
    rw [neg_smul]; calc -((n : ℝ) • e) - x = -x - (n : ℝ) • e := by abel
      _ ≤ |x| - (n : ℝ) • e := sub_le_sub_right (neg_le_abs x) _
  exact (StoneSpectrum.sup_mem_iff.mp (σ.mem_of_le hcov heσ)).resolve_right
    fun hneg ↦ hn (σ.mem_of_le hneg_le hneg)

/-- If `a < localFun e x σ`, then `posBand e x a ∈ σ`. -/
theorem posBand_mem_of_lt_localFun {e : E} (he : 0 ≤ e) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) {a : ℝ} (ha : a < localFun e x σ) : posBand e x a ∈ σ := by
  obtain ⟨r, hr, har⟩ := exists_lt_of_lt_csSup (nonempty_posBand_mem he hσ) ha
  exact σ.mem_of_le (posBand_antitone he x har.le) hr

/-- If `posBand e x a ∈ σ`, then `a ≤ localFun e x σ`. -/
theorem le_localFun_of_posBand_mem {e : E} (he : 0 ≤ e) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) {a : ℝ} (ha : posBand e x a ∈ σ) : a ≤ localFun e x σ :=
  le_csSup (bddAbove_posBand_mem he hσ) ha

/-- If `localFun e x σ < b`, then `negBand e x b ∈ σ`. -/
theorem negBand_mem_of_localFun_lt {e : E} (he : 0 ≤ e) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) {b : ℝ} (hb : localFun e x σ < b) : negBand e x b ∈ σ := by
  let m : ℝ := (localFun e x σ + b) / 2
  have hm1 : localFun e x σ < m := by dsimp only [m]; linarith
  have hm_not : posBand e x m ∉ σ := fun hmem ↦ hm1.not_ge (le_localFun_of_posBand_mem he hσ hmem)
  exact (StoneSpectrum.sup_mem_iff.mp
    (σ.mem_of_le (principalBandElem_le_posBand_sup_negBand he x (by dsimp only [m]; linarith))
      (localDomain_subset_basicSet e x hσ))).resolve_left hm_not

/-- If `negBand e x b ∈ σ`, then `localFun e x σ ≤ b`. -/
theorem localFun_le_of_negBand_mem {e : E} (he : 0 ≤ e) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) {b : ℝ} (hb : negBand e x b ∈ σ) : localFun e x σ ≤ b := by
  by_contra hlt; push Not at hlt
  have hbot : posBand e x b ⊓ negBand e x b ∈ σ :=
    StoneSpectrum.inf_mem_iff.mpr ⟨posBand_mem_of_lt_localFun he hσ hlt, hb⟩
  rw [posBand_inf_negBand] at hbot; exact σ.bot_notMem hbot

private lemma eq_of_forall_pos_bounds {u v : ℝ}
    (hlo : ∀ ε : ℝ, 0 < ε → v - ε ≤ u) (hhi : ∀ ε : ℝ, 0 < ε → u ≤ v + ε) : u = v := by
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt; linarith [hhi ((u - v) / 2) (half_pos (sub_pos.mpr hgt))]
  · by_contra hlt; push Not at hlt; linarith [hlo ((v - u) / 2) (half_pos (sub_pos.mpr hlt))]

/-- For `0 ≤ e`, `localFun e x` is continuous on `localDomain e x`. -/
theorem continuousOn_localFun {e : E} (he : 0 ≤ e) (x : E) :
    ContinuousOn (localFun e x) (localDomain e x) := by
  intro σ hσ; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let a : ℝ := localFun e x σ - ε / 2; let b : ℝ := localFun e x σ + ε / 2
  have ha : posBand e x a ∈ σ := posBand_mem_of_lt_localFun he hσ (by dsimp only [a]; linarith)
  have hb : negBand e x b ∈ σ := negBand_mem_of_localFun_lt he hσ (by dsimp only [b]; linarith)
  have hU_open : IsOpen (StoneSpectrum.basicSet (posBand e x a) ∩
      StoneSpectrum.basicSet (negBand e x b)) :=
    (StoneSpectrum.isOpen_basicSet _).inter (StoneSpectrum.isOpen_basicSet _)
  refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (hU_open.mem_nhds ⟨ha, hb⟩))) ?_
  rintro τ ⟨hτdom, hτa, hτb⟩; change dist (localFun e x τ) (localFun e x σ) < ε
  rw [Real.dist_eq, abs_lt]
  have h1 : a ≤ localFun e x τ := le_localFun_of_posBand_mem he hτdom hτa
  have h2 : localFun e x τ ≤ b := localFun_le_of_negBand_mem he hτdom hτb
  dsimp only [a, b] at h1 h2; constructor <;> linarith

/-- `localFun e 0 σ = 0` for `0 ≤ e` and `σ ∈ localDomain e 0`. -/
theorem localFun_zero {e : E} (he : 0 ≤ e) {σ : OgasawaraSpace E} (hσ : σ ∈ localDomain e 0) :
    localFun e 0 σ = 0 := by
  have heσ : principalBandElem e ∈ σ := localDomain_subset_basicSet e 0 hσ
  refine eq_of_forall_pos_bounds (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · refine le_localFun_of_posBand_mem he hσ ?_
    have hpos : posBand e 0 (0 - ε) = principalBandElem e := by
      rw [posBand, zero_sub, zero_sub, neg_smul, neg_neg,
        posPart_eq_self.mpr (smul_nonneg hε.le he), principalBandElem_smul_of_ne_zero hε.ne']
    exact hpos ▸ heσ
  · refine localFun_le_of_negBand_mem he hσ ?_
    have hneg : negBand e 0 (0 + ε) = principalBandElem e := by
      rw [negBand, zero_add, sub_zero, posPart_eq_self.mpr (smul_nonneg hε.le he),
        principalBandElem_smul_of_ne_zero hε.ne']
    exact hneg ▸ heσ

/-- `localFun e (-x) σ = -localFun e x σ` for `0 ≤ e` and `σ ∈ localDomain e x`. -/
theorem localFun_neg {e : E} (he : 0 ≤ e) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) : localFun e (-x) σ = -localFun e x σ := by
  have hσ' : σ ∈ localDomain e (-x) := (localDomain_neg e x).symm ▸ hσ
  refine eq_of_forall_pos_bounds (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · refine le_localFun_of_posBand_mem he hσ' ?_
    rw [posBand_neg, show -(-localFun e x σ - ε) = localFun e x σ + ε by ring]
    exact negBand_mem_of_localFun_lt he hσ (by linarith)
  · refine localFun_le_of_negBand_mem he hσ' ?_
    rw [negBand_neg, show -(-localFun e x σ + ε) = localFun e x σ - ε by ring]
    exact posBand_mem_of_lt_localFun he hσ (by linarith)

/-- Additivity of `localFun` on `localDomain e x ∩ localDomain e y`. -/
theorem localFun_add {e : E} (he : 0 ≤ e) {x y : E} {σ : OgasawaraSpace E}
    (hσx : σ ∈ localDomain e x) (hσy : σ ∈ localDomain e y) :
    localFun e (x + y) σ = localFun e x σ + localFun e y σ := by
  have hσxy : σ ∈ localDomain e (x + y) := localDomain_inter_subset_add e x y ⟨hσx, hσy⟩
  refine eq_of_forall_pos_bounds (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · have hxy := σ.mem_of_le (posBand_inf_le_posBand_add e x y _ _) (StoneSpectrum.inf_mem_iff.mpr
      ⟨posBand_mem_of_lt_localFun he hσx (a := localFun e x σ - ε / 2) (by linarith),
        posBand_mem_of_lt_localFun he hσy (a := localFun e y σ - ε / 2) (by linarith)⟩)
    rw [show (localFun e x σ - ε / 2) + (localFun e y σ - ε / 2) =
        localFun e x σ + localFun e y σ - ε by ring] at hxy
    exact le_localFun_of_posBand_mem he hσxy hxy
  · have hxy := σ.mem_of_le (negBand_inf_le_negBand_add e x y _ _) (StoneSpectrum.inf_mem_iff.mpr
      ⟨negBand_mem_of_localFun_lt he hσx (b := localFun e x σ + ε / 2) (by linarith),
        negBand_mem_of_localFun_lt he hσy (b := localFun e y σ + ε / 2) (by linarith)⟩)
    rw [show (localFun e x σ + ε / 2) + (localFun e y σ + ε / 2) =
        localFun e x σ + localFun e y σ + ε by ring] at hxy
    exact localFun_le_of_negBand_mem he hσxy hxy

private lemma localFun_smul_pos {e : E} (he : 0 ≤ e) {c : ℝ} (hc : 0 < c) {x : E}
    {σ : OgasawaraSpace E} (hσ : σ ∈ localDomain e x) :
    localFun e (c • x) σ = c * localFun e x σ := by
  have hσc : σ ∈ localDomain e (c • x) := localDomain_subset_smul e c x hσ
  refine eq_of_forall_pos_bounds (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · have hx := posBand_mem_of_lt_localFun he hσ (a := localFun e x σ - ε / c)
      (sub_lt_self _ (div_pos hε hc))
    rw [← posBand_smul_of_pos e x hc, mul_sub, mul_div_cancel₀ _ hc.ne'] at hx
    exact le_localFun_of_posBand_mem he hσc hx
  · have hx := negBand_mem_of_localFun_lt he hσ (b := localFun e x σ + ε / c)
      (lt_add_of_pos_right _ (div_pos hε hc))
    rw [← negBand_smul_of_pos e x hc, mul_add, mul_div_cancel₀ _ hc.ne'] at hx
    exact localFun_le_of_negBand_mem he hσc hx

/-- Scalar homogeneity of `localFun` on `localDomain e x`. -/
theorem localFun_smul {e : E} (he : 0 ≤ e) (c : ℝ) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ localDomain e x) : localFun e (c • x) σ = c * localFun e x σ := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hEq : c • x = -((-c) • x) := by rw [neg_smul, neg_neg]
    rw [hEq, localFun_neg he (localDomain_subset_smul e (-c) x hσ),
      localFun_smul_pos he (neg_pos.mpr hc) hσ]; ring
  · have hσ0 : σ ∈ localDomain e (0 : E) := by
      simpa only [zero_smul] using localDomain_subset_smul e 0 x hσ
    rw [zero_smul, zero_mul, localFun_zero he hσ0]
  · exact localFun_smul_pos he hc hσ

/-- Lattice-join preservation of `localFun` on `localDomain e x ∩ localDomain e y`. -/
theorem localFun_sup {e : E} (he : 0 ≤ e) {x y : E} {σ : OgasawaraSpace E}
    (hσx : σ ∈ localDomain e x) (hσy : σ ∈ localDomain e y) :
    localFun e (x ⊔ y) σ = max (localFun e x σ) (localFun e y σ) := by
  have hσxy : σ ∈ localDomain e (x ⊔ y) := localDomain_inter_subset_sup e x y ⟨hσx, hσy⟩
  refine eq_of_forall_pos_bounds (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · refine le_localFun_of_posBand_mem he hσxy ?_; rw [posBand_sup, StoneSpectrum.sup_mem_iff]
    rcases max_choice (localFun e x σ) (localFun e y σ) with hmax | hmax
    · exact Or.inl (posBand_mem_of_lt_localFun he hσx (by linarith))
    · exact Or.inr (posBand_mem_of_lt_localFun he hσy (by linarith))
  · refine localFun_le_of_negBand_mem he hσxy ?_; rw [negBand_sup, StoneSpectrum.inf_mem_iff]
    exact ⟨negBand_mem_of_localFun_lt he hσx (lt_of_le_of_lt (le_max_left _ _) (by linarith)),
      negBand_mem_of_localFun_lt he hσy (lt_of_le_of_lt (le_max_right _ _) (by linarith))⟩
end ArchimedeanLocal
end LocalRepresentation

/-! ### Section 5: Global Ogasawara–Maeda Representation -/

section GlobalRepresentation
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

variable (E) in
/-- The dense open domain of the Ogasawara–Maeda representation of `x : E` inside
`OgasawaraSpace E`. -/
def ogasawaraDomain (x : E) : Set (OgasawaraSpace E) :=
  ⋃ e ∈ maximalDisjointFamily E, localDomain e x

/-- Definitional unfolding of `VectorLattice.ogasawaraDomain`. -/
lemma ogasawaraDomain_def (x : E) :
    ogasawaraDomain E x = ⋃ e ∈ maximalDisjointFamily E, localDomain e x := rfl

@[simp, grind =] lemma mem_ogasawaraDomain_iff {x : E} {σ : OgasawaraSpace E} :
    σ ∈ ogasawaraDomain E x ↔ ∃ e ∈ maximalDisjointFamily E, σ ∈ localDomain e x := by
  simp only [ogasawaraDomain, Set.mem_iUnion, exists_prop]

/-- The Ogasawara–Maeda domain `ogasawaraDomain E x` is open in `OgasawaraSpace E`. -/
theorem isOpen_ogasawaraDomain (x : E) : IsOpen (ogasawaraDomain E x) :=
  isOpen_biUnion fun e _ ↦ isOpen_localDomain e x

/-- The Ogasawara–Maeda domain `ogasawaraDomain E x` is dense in `OgasawaraSpace E`. -/
theorem dense_ogasawaraDomain (x : E) : Dense (ogasawaraDomain E x) := by
  rw [dense_iff_closure_eq]
  have hsub : (⋃ e ∈ maximalDisjointFamily E, StoneSpectrum.basicSet (principalBandElem e)) ⊆
      closure (ogasawaraDomain E x) := Set.iUnion₂_subset fun e he ↦
    (closure_localDomain (maximalDisjointFamily_pos he).le x).symm.subset.trans
      (closure_mono (Set.subset_biUnion_of_mem (u := fun e' ↦ localDomain e' x) he))
  exact Set.Subset.antisymm (Set.subset_univ _) <| by
    simpa [closure_closure, (dense_iUnion_basicSet_maximalDisjointFamily E).closure_eq] using
      closure_mono hsub

@[simp] lemma ogasawaraDomain_neg (x : E) : ogasawaraDomain E (-x) = ogasawaraDomain E x := by
  simp only [ogasawaraDomain, localDomain_neg]

private lemma ogasawaraDomain_inter_lift {x y z : E}
    (hlocal : ∀ e : E, localDomain e x ∩ localDomain e y ⊆ localDomain e z) :
    ogasawaraDomain E x ∩ ogasawaraDomain E y ⊆ ogasawaraDomain E z := by
  rintro σ ⟨hx, hy⟩
  obtain ⟨e₁, he₁, hσ₁⟩ := mem_ogasawaraDomain_iff.mp hx
  obtain ⟨e₂, he₂, hσ₂⟩ := mem_ogasawaraDomain_iff.mp hy
  have heq : e₁ = e₂ := eq_of_mem_basicSet_maximalDisjointFamily he₁ he₂
    (localDomain_subset_basicSet e₁ x hσ₁) (localDomain_subset_basicSet e₂ y hσ₂)
  exact mem_ogasawaraDomain_iff.mpr ⟨e₁, he₁, hlocal e₁ ⟨hσ₁, heq ▸ hσ₂⟩⟩

/-- `ogasawaraDomain E x ∩ ogasawaraDomain E y` is contained in `ogasawaraDomain E (x + y)`. -/
lemma ogasawaraDomain_inter_subset_add (x y : E) :
    ogasawaraDomain E x ∩ ogasawaraDomain E y ⊆ ogasawaraDomain E (x + y) :=
  ogasawaraDomain_inter_lift fun e ↦ localDomain_inter_subset_add e x y

/-- `ogasawaraDomain E x` is contained in `ogasawaraDomain E (c • x)` for every `c : ℝ`. -/
lemma ogasawaraDomain_subset_smul (c : ℝ) (x : E) :
    ogasawaraDomain E x ⊆ ogasawaraDomain E (c • x) := fun _ hσ ↦ by
  obtain ⟨e, he, hσe⟩ := mem_ogasawaraDomain_iff.mp hσ
  exact mem_ogasawaraDomain_iff.mpr ⟨e, he, localDomain_subset_smul e c x hσe⟩

/-- `ogasawaraDomain E x ∩ ogasawaraDomain E y` is contained in `ogasawaraDomain E (x ⊔ y)`. -/
lemma ogasawaraDomain_inter_subset_sup (x y : E) :
    ogasawaraDomain E x ∩ ogasawaraDomain E y ⊆ ogasawaraDomain E (x ⊔ y) :=
  ogasawaraDomain_inter_lift fun e ↦ localDomain_inter_subset_sup e x y

variable (E) in
/-- The Ogasawara–Maeda functional representation of `x : E` on `OgasawaraSpace E`, equal to
`localFun e x σ` on `localDomain e x` for each `e ∈ maximalDisjointFamily E` and `0` outside
`ogasawaraDomain E x`. -/
noncomputable def ogasawaraFun (x : E) (σ : OgasawaraSpace E) : ℝ := by
  classical
  exact if h : ∃ e ∈ maximalDisjointFamily E, σ ∈ localDomain e x then localFun h.choose x σ else 0

/-- Definitional unfolding of `VectorLattice.ogasawaraFun`. -/
lemma ogasawaraFun_def (x : E) (σ : OgasawaraSpace E) :
    ogasawaraFun E x σ =
      @dite ℝ (∃ e ∈ maximalDisjointFamily E, σ ∈ localDomain e x) (Classical.propDecidable _)
        (fun h ↦ localFun h.choose x σ) (fun _ ↦ 0) := by classical rfl

/-- Outside `ogasawaraDomain E x`, `ogasawaraFun E x` evaluates to `0`. -/
theorem ogasawaraFun_eq_zero_of_notMem {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∉ ogasawaraDomain E x) : ogasawaraFun E x σ = 0 := by
  classical
  have hnot : ¬ ∃ e ∈ maximalDisjointFamily E, σ ∈ localDomain e x := by
    rwa [mem_ogasawaraDomain_iff] at hσ
  rw [ogasawaraFun_def]; exact dite_eq_right_of_eq_false (eq_false hnot)

/-- On each chart `localDomain e x` with `e ∈ maximalDisjointFamily E`, `ogasawaraFun E x` agrees
with `localFun e x`. -/
theorem ogasawaraFun_eq_localFun {x e : E} (he : e ∈ maximalDisjointFamily E)
    {σ : OgasawaraSpace E} (hσ : σ ∈ localDomain e x) :
    ogasawaraFun E x σ = localFun e x σ := by
  classical
  have hex : ∃ e' ∈ maximalDisjointFamily E, σ ∈ localDomain e' x := ⟨e, he, hσ⟩
  have hdite : ogasawaraFun E x σ = localFun hex.choose x σ := by
    rw [ogasawaraFun_def]; exact dite_eq_left_of_eq_true (eq_true hex)
  have heq : hex.choose = e := eq_of_mem_basicSet_maximalDisjointFamily
    hex.choose_spec.1 he (localDomain_subset_basicSet _ x hex.choose_spec.2)
    (localDomain_subset_basicSet e x hσ)
  rw [hdite, heq]

/-- `ogasawaraFun E x` is continuous on the dense open set `ogasawaraDomain E x`. -/
theorem continuousOn_ogasawaraFun (x : E) :
    ContinuousOn (ogasawaraFun E x) (ogasawaraDomain E x) := by
  intro σ hσ; obtain ⟨e, he, hσe⟩ := mem_ogasawaraDomain_iff.mp hσ
  have hcont_at : ContinuousAt (localFun e x) σ :=
    (continuousOn_localFun (maximalDisjointFamily_pos he).le x).continuousAt
      ((isOpen_localDomain e x).mem_nhds hσe)
  have heq : ogasawaraFun E x =ᶠ[nhds σ] localFun e x :=
    Filter.eventuallyEq_of_mem ((isOpen_localDomain e x).mem_nhds hσe) fun _ hτ ↦
      ogasawaraFun_eq_localFun he hτ
  exact (hcont_at.congr heq.symm).continuousWithinAt

/-- `ogasawaraFun E 0` vanishes everywhere on `OgasawaraSpace E`. -/
@[simp] theorem ogasawaraFun_zero (σ : OgasawaraSpace E) : ogasawaraFun E 0 σ = 0 := by
  by_cases h : σ ∈ ogasawaraDomain E 0
  · obtain ⟨e, he, hσe⟩ := mem_ogasawaraDomain_iff.mp h
    rw [ogasawaraFun_eq_localFun he hσe, localFun_zero (maximalDisjointFamily_pos he).le hσe]
  · exact ogasawaraFun_eq_zero_of_notMem h

/-- `ogasawaraFun E (-x) σ = -ogasawaraFun E x σ` for all `σ : OgasawaraSpace E`. -/
theorem ogasawaraFun_neg (x : E) (σ : OgasawaraSpace E) :
    ogasawaraFun E (-x) σ = -ogasawaraFun E x σ := by
  by_cases h : σ ∈ ogasawaraDomain E x
  · obtain ⟨e, he, hσe⟩ := mem_ogasawaraDomain_iff.mp h
    rw [ogasawaraFun_eq_localFun he ((localDomain_neg e x).symm ▸ hσe),
      ogasawaraFun_eq_localFun he hσe, localFun_neg (maximalDisjointFamily_pos he).le hσe]
  · have h' : σ ∉ ogasawaraDomain E (-x) := by rwa [ogasawaraDomain_neg]
    rw [ogasawaraFun_eq_zero_of_notMem h', ogasawaraFun_eq_zero_of_notMem h, neg_zero]

/-- Additivity of `ogasawaraFun` on `ogasawaraDomain E x ∩ ogasawaraDomain E y`. -/
theorem ogasawaraFun_add {x y : E} {σ : OgasawaraSpace E}
    (hσx : σ ∈ ogasawaraDomain E x) (hσy : σ ∈ ogasawaraDomain E y) :
    ogasawaraFun E (x + y) σ = ogasawaraFun E x σ + ogasawaraFun E y σ := by
  obtain ⟨e₁, he₁, hσ₁⟩ := mem_ogasawaraDomain_iff.mp hσx
  obtain ⟨e₂, he₂, hσ₂⟩ := mem_ogasawaraDomain_iff.mp hσy
  have heq : e₁ = e₂ := eq_of_mem_basicSet_maximalDisjointFamily he₁ he₂
    (localDomain_subset_basicSet e₁ x hσ₁) (localDomain_subset_basicSet e₂ y hσ₂)
  subst heq
  rw [ogasawaraFun_eq_localFun he₁ (localDomain_inter_subset_add e₁ x y ⟨hσ₁, hσ₂⟩),
    ogasawaraFun_eq_localFun he₁ hσ₁, ogasawaraFun_eq_localFun he₁ hσ₂,
    localFun_add (maximalDisjointFamily_pos he₁).le hσ₁ hσ₂]

/-- Real scalar homogeneity of `ogasawaraFun` on `ogasawaraDomain E x`. -/
theorem ogasawaraFun_smul (c : ℝ) {x : E} {σ : OgasawaraSpace E}
    (hσ : σ ∈ ogasawaraDomain E x) :
    ogasawaraFun E (c • x) σ = c * ogasawaraFun E x σ := by
  obtain ⟨e, he, hσe⟩ := mem_ogasawaraDomain_iff.mp hσ
  rw [ogasawaraFun_eq_localFun he (localDomain_subset_smul e c x hσe),
    ogasawaraFun_eq_localFun he hσe, localFun_smul (maximalDisjointFamily_pos he).le c hσe]

/-- Lattice-join preservation of `ogasawaraFun` on `ogasawaraDomain E x ∩ ogasawaraDomain E y`. -/
theorem ogasawaraFun_sup {x y : E} {σ : OgasawaraSpace E}
    (hσx : σ ∈ ogasawaraDomain E x) (hσy : σ ∈ ogasawaraDomain E y) :
    ogasawaraFun E (x ⊔ y) σ = max (ogasawaraFun E x σ) (ogasawaraFun E y σ) := by
  obtain ⟨e₁, he₁, hσ₁⟩ := mem_ogasawaraDomain_iff.mp hσx
  obtain ⟨e₂, he₂, hσ₂⟩ := mem_ogasawaraDomain_iff.mp hσy
  have heq : e₁ = e₂ := eq_of_mem_basicSet_maximalDisjointFamily he₁ he₂
    (localDomain_subset_basicSet e₁ x hσ₁) (localDomain_subset_basicSet e₂ y hσ₂)
  subst heq
  rw [ogasawaraFun_eq_localFun he₁ (localDomain_inter_subset_sup e₁ x y ⟨hσ₁, hσ₂⟩),
    ogasawaraFun_eq_localFun he₁ hσ₁, ogasawaraFun_eq_localFun he₁ hσ₂,
    localFun_sup (maximalDisjointFamily_pos he₁).le hσ₁ hσ₂]

private lemma false_of_posBand_inf_ne_bot {e y : E} (he : e ∈ maximalDisjointFamily E)
    (hy : ∀ σ ∈ ogasawaraDomain E y, ogasawaraFun E y σ = 0) {ε : ℝ} (hε : 0 < ε)
    (hne : posBand e y ε ⊓ principalBandElem e ≠ ⊥) : False := by
  set B : BandLattice E := posBand e y ε ⊓ principalBandElem e
  obtain ⟨σ₀, hσ₀⟩ : (StoneSpectrum.basicSet B).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]; intro hemp
    exact hne (StoneSpectrum.basicSet_injective (hemp.trans StoneSpectrum.basicSet_bot.symm))
  have hσ₀_cl : σ₀ ∈ closure (localDomain e y) := by
    rw [closure_localDomain (maximalDisjointFamily_pos he).le y]
    exact (StoneSpectrum.basicSet_subset_iff.mpr inf_le_right) hσ₀
  obtain ⟨σ, hσB, hσdom⟩ :=
    mem_closure_iff.mp hσ₀_cl (StoneSpectrum.basicSet B) (StoneSpectrum.isOpen_basicSet B) hσ₀
  have hle : ε ≤ localFun e y σ :=
    le_localFun_of_posBand_mem (maximalDisjointFamily_pos he).le hσdom
      (StoneSpectrum.inf_mem_iff.mp hσB).1
  have hzero : localFun e y σ = 0 := by
    rw [← ogasawaraFun_eq_localFun he hσdom]
    exact hy σ (mem_ogasawaraDomain_iff.mpr ⟨e, he, hσdom⟩)
  linarith

/-- **Faithfulness of the Ogasawara–Maeda representation**: if `ogasawaraFun E x` vanishes on its
dense open domain `ogasawaraDomain E x`, then `x = 0`. -/
theorem eq_zero_of_ogasawaraFun_eq_zero {x : E}
    (hx : ∀ σ ∈ ogasawaraDomain E x, ogasawaraFun E x σ = 0) : x = 0 := by
  by_contra hx0
  have habs_pos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (mt (abs_eq_zero_iff'.mp ∘ Eq.symm) hx0)
  obtain ⟨e, he, hndisj⟩ := exists_not_disjoint_maximalDisjointFamily habs_pos
  have he0 : 0 ≤ e := (maximalDisjointFamily_pos he).le
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ posBand e |x| ε ⊓ principalBandElem e ≠ ⊥ := by
    by_contra hall; push Not at hall
    set u := |x| ⊓ e; have hu0 : 0 ≤ u := le_inf (abs_nonneg x) he0
    have hule : ∀ ε : ℝ, 0 < ε → u ≤ ε • e := fun ε hε ↦ by
      have hle_compl : principalBandElem e ≤ (posBand e |x| ε)ᶜ :=
        (BandLattice.inf_eq_bot_iff_le_compl _ _).mp
          ((inf_comm (principalBandElem e) (posBand e |x| ε)).trans (hall ε hε))
      have hself : Disjoint (u - ε • e)⁺ (u - ε • e)⁺ :=
        disjoint_of_abs_le_left
          (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg he0]
              exact sup_le ((sub_le_self u (smul_nonneg hε.le he0)).trans inf_le_right) he0)
          (disjoint_of_abs_le_right
            (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
                exact sup_le_sup_right (sub_le_sub_right inf_le_left _) 0)
            (mem_compl_principalBandElem_iff.mp (hle_compl (mem_principalBandElem_self e))))
      exact sub_nonpos.mp (posPart_eq_zero.mp (disjoint_self_iff.mp hself))
    exact hndisj ((disjoint_iff_of_nonneg (abs_nonneg x) he0).mpr
      (le_antisymm (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul he0 hule) hu0))
  obtain ⟨ε, hε, hne⟩ := hex_eps
  have hsplit : posBand e |x| ε = posBand e x ε ⊔ posBand e (-x) ε := by rw [← posBand_sup]; rfl
  rw [hsplit, inf_sup_right] at hne
  by_cases h1 : posBand e x ε ⊓ principalBandElem e ≠ ⊥
  · exact false_of_posBand_inf_ne_bot he hx hε h1
  · push Not at h1
    have h2 : posBand e (-x) ε ⊓ principalBandElem e ≠ ⊥ := fun hbot ↦ by
      rw [h1, hbot, bot_sup_eq] at hne; exact hne rfl
    have hneg_zero : ∀ σ ∈ ogasawaraDomain E (-x), ogasawaraFun E (-x) σ = 0 := fun σ hσ ↦ by
      rw [ogasawaraFun_neg, hx σ (ogasawaraDomain_neg x ▸ hσ), neg_zero]
    exact false_of_posBand_inf_ne_bot he hneg_zero hε h2

/-- Uniqueness of elements represented by `ogasawaraFun`: if `ogasawaraFun E x` and
`ogasawaraFun E y` agree on `ogasawaraDomain E x ∩ ogasawaraDomain E y`, then `x = y`. -/
theorem eq_of_ogasawaraFun_eq_on {x y : E}
    (hxy : ∀ σ ∈ ogasawaraDomain E x ∩ ogasawaraDomain E y,
      ogasawaraFun E x σ = ogasawaraFun E y σ) : x = y := by
  refine sub_eq_zero.mp (eq_zero_of_ogasawaraFun_eq_zero fun σ hσ ↦ ?_)
  set U := ogasawaraDomain E x ∩ ogasawaraDomain E y
  have hU_dense : Dense U :=
    (dense_ogasawaraDomain x).inter_of_isOpen_left (dense_ogasawaraDomain y)
      (isOpen_ogasawaraDomain x)
  have hU_sub : U ⊆ ogasawaraDomain E (x - y) := by
    rw [sub_eq_add_neg]
    exact (Set.inter_subset_inter_right _ (ogasawaraDomain_neg y).symm.subset).trans
      (ogasawaraDomain_inter_subset_add x (-y))
  have hzero_on_U : Set.EqOn (ogasawaraFun E (x - y)) (fun _ ↦ (0 : ℝ)) U := fun τ ⟨hτx, hτy⟩ ↦ by
    rw [sub_eq_add_neg, ogasawaraFun_add hτx ((ogasawaraDomain_neg y).symm ▸ hτy),
      ogasawaraFun_neg, hxy τ ⟨hτx, hτy⟩, add_neg_cancel]
  by_contra hne
  obtain ⟨V₁, _, hV₁, _, h1, h2, hdisj⟩ := t2_separation hne
  have hpre1 : ogasawaraFun E (x - y) ⁻¹' V₁ ∈ nhdsWithin σ (ogasawaraDomain E (x - y)) :=
    (continuousOn_ogasawaraFun (x - y) σ hσ).preimage_mem_nhdsWithin (hV₁.mem_nhds h1)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre1
  obtain ⟨W, hW_nhds, hW_sub⟩ := hpre1; obtain ⟨O, hOW, hO_open, hσO⟩ := mem_nhds_iff.mp hW_nhds
  obtain ⟨τ, hτO, hτU⟩ := mem_closure_iff.mp (hU_dense σ) O hO_open hσO
  have hτ_in : ogasawaraFun E (x - y) τ ∈ V₁ := hW_sub ⟨hOW hτO, hU_sub hτU⟩
  rw [hzero_on_U hτU] at hτ_in; exact Set.disjoint_left.mp hdisj hτ_in h2

end GlobalRepresentation

/-! ### Section 6: Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: `BandLattice ℝ` is nontrivial (`⊥ ≠ ⊤`). -/
theorem nontrivial_bandLattice_real : Nontrivial (BandLattice ℝ) :=
  ⟨⊥, ⊤, fun h ↦ one_ne_zero (BandLattice.mem_bot.mp (h.symm ▸ BandLattice.mem_top))⟩

/-- Every band in `ℝ` is either `⊥` or `⊤`. -/
theorem bandLattice_real_eq_bot_or_top (B : BandLattice ℝ) : B = ⊥ ∨ B = ⊤ := by
  by_cases hB : B = ⊥
  · exact Or.inl hB
  · refine Or.inr (le_antisymm le_top fun y _ ↦ ?_)
    have hex : ∃ x ∈ B, x ≠ 0 := by
      by_contra h; push Not at h
      exact hB (le_antisymm (fun x hx ↦ BandLattice.mem_bot.mpr (h x hx)) bot_le)
    obtain ⟨x, hxB, hx0⟩ := hex
    have hy : y = (y * x⁻¹) • x := by
      change y = y * x⁻¹ * x; rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    exact hy ▸ B.toSubmodule.smul_mem (y * x⁻¹) hxB

/-- Positive witness: `OgasawaraSpace ℝ` is nonempty. -/
theorem nonempty_ogasawaraSpace_real : Nonempty (OgasawaraSpace ℝ) :=
  let _ : Nontrivial (BandLattice ℝ) := nontrivial_bandLattice_real
  StoneSpectrum.nonempty_iff_nontrivial.mpr inferInstance

/-- Positive witness: `OgasawaraSpace ℝ` has at most one point (so it is a singleton Stonean
space). -/
theorem subsingleton_ogasawaraSpace_real : Subsingleton (OgasawaraSpace ℝ) :=
  ⟨fun σ₁ σ₂ ↦ SetLike.ext fun B ↦ by
    rcases bandLattice_real_eq_bot_or_top B with rfl | rfl <;> simp⟩

/-- Positive witness: on `ℝ`, every element has full Ogasawara–Maeda domain `Set.univ`. -/
theorem ogasawaraDomain_real (x : ℝ) : ogasawaraDomain ℝ x = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) fun σ _ ↦ ?_
  obtain ⟨e, he, -⟩ := exists_not_disjoint_maximalDisjointFamily (E := ℝ) zero_lt_one
  have hepos : 0 < e := maximalDisjointFamily_pos he
  refine mem_ogasawaraDomain_iff.mpr ⟨e, he, mem_localDomain_iff.mpr ⟨?_, ?_⟩⟩
  · rcases bandLattice_real_eq_bot_or_top (principalBandElem e) with hbot | htop
    · exact (hepos.ne' (principalBandElem_eq_bot_iff.mp hbot)).elim
    · rw [htop]; exact σ.top_mem
  · obtain ⟨n, hn⟩ := exists_nat_ge (|x| / e); refine ⟨n, ?_⟩
    have hle : |x| - (n : ℝ) • e ≤ 0 := by
      change |x| - (n : ℝ) * e ≤ 0; nlinarith [div_le_iff₀ hepos |>.mp hn]
    have hzero : posBand e |x| (n : ℝ) = ⊥ := by
      rw [posBand, posPart_eq_zero.mpr hle, principalBandElem_zero]
    rw [hzero]; exact σ.bot_notMem

/-- Positive witness: `OgasawaraSpace (ℝ × ℝ)` is nontrivial (it has at least two distinct points,
separating the two coordinate principal bands). -/
theorem nontrivial_ogasawaraSpace_real_prod : Nontrivial (OgasawaraSpace (ℝ × ℝ)) := by
  set B₁ : BandLattice (ℝ × ℝ) := principalBandElem ((1, 0) : ℝ × ℝ)
  set B₂ : BandLattice (ℝ × ℝ) := principalBandElem ((0, 1) : ℝ × ℝ)
  have hB₁ : B₁ ≠ ⊥ := fun h ↦ one_ne_zero (congrArg Prod.fst (principalBandElem_eq_bot_iff.mp h))
  have hB₂ : B₂ ≠ ⊥ := fun h ↦ one_ne_zero (congrArg Prod.snd (principalBandElem_eq_bot_iff.mp h))
  have hdisj : Disjoint ((1, 0) : ℝ × ℝ) (0, 1) := by
    rw [disjoint_iff]
    exact Prod.ext (by change min |(1 : ℝ)| |0| = 0; simp) (by change min |(0 : ℝ)| |1| = 0; simp)
  have hne₁ : (StoneSpectrum.basicSet B₁).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]; intro hemp
    exact hB₁ (StoneSpectrum.basicSet_injective (hemp.trans StoneSpectrum.basicSet_bot.symm))
  have hne₂ : (StoneSpectrum.basicSet B₂).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]; intro hemp
    exact hB₂ (StoneSpectrum.basicSet_injective (hemp.trans StoneSpectrum.basicSet_bot.symm))
  obtain ⟨σ₁, hσ₁⟩ := hne₁; obtain ⟨σ₂, hσ₂⟩ := hne₂
  refine ⟨σ₁, σ₂, fun h ↦ ?_⟩
  have hbot : B₁ ⊓ B₂ ∈ σ₁ := StoneSpectrum.inf_mem_iff.mpr ⟨hσ₁, h ▸ hσ₂⟩
  rw [principalBandElem_inf_eq_bot_of_disjoint hdisj] at hbot; exact σ₁.bot_notMem hbot

end Witnesses
end VectorLattice
