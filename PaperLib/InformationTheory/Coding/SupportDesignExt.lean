/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# Weight-`w` Codeword Support Block Families and Support `t`-Designs

Combinatorial `t`-designs supported by the weight-`w` codewords of a code `C ⊆ ι → α`, verified
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Support block family and predicate**: `PaperLib.InformationTheory.weightSupportBlocks C w`
   collects the support finsets of weight-`w` words in `C`, and
   `PaperLib.InformationTheory.SupportsTDesign C t v w l` asserts that `weightSupportBlocks C w`
   is a `t`-`(v, w, l)`-design (`Finset.IsTDesign`), with projection and nonemptiness API.
2. **Scalar-uniqueness block count**: when proportional words are the only weight-`w` words sharing
   a support in a linear code `C ≤ ι → F` over a finite field of size `q`,
   `#(weightSupportBlocks (C : Set (ι → F)) w) * (q - 1) = (C : Set (ι → F)).weightDistribution w`.
3. **Coordinate reindexing and equivalence transport**: coordinate bijections and monomial
   equivalences induce bundled block-family isomorphisms `SteinerTriple.Iso` between weight-`w`
   support families and preserve `SupportsTDesign`.
4. **`t`-homogeneous group action criterion**: a `t`-homogeneous group action on `ι` preserving
   `weightSupportBlocks C w` yields a `t`-design whenever `t ≤ w` and `weightSupportBlocks C w` is
   nonempty (equivalently `0 < C.weightDistribution w` for finite `C`).
5. **Concrete binary length-`4` examples**: `singleParityCheckCode (ZMod 2) (Fin 4)` supports a
   `2`-`(4, 2, 1)`-design, while `repetitionCode (ZMod 2) (Fin 4)` and the `1`-dimensional code
   spanned by `(1, 1, 0, 0)` do not.

## Main definitions

* `PaperLib.InformationTheory.weightSupportBlocks`: finset of `w`-element coordinate supports of
  codewords in `C`.
* `PaperLib.InformationTheory.SupportsTDesign`: predicate asserting that `weightSupportBlocks C w`
  is a `t`-`(v, w, l)`-design.
* `PaperLib.InformationTheory.weightSupportBlocksIsoEquiv`: bundled `SteinerTriple.Iso` induced by
  a coordinate bijection `e : ι ≃ κ`.
* `PaperLib.InformationTheory.weightSupportBlocksIsoMonomial`: bundled `SteinerTriple.Iso` induced
  by a monomial equivalence `monomialEquiv u e`.

## Main results

* `PaperLib.InformationTheory.weightSupportBlocks_def`,
  `PaperLib.InformationTheory.mem_weightSupportBlocks_iff`,
  `PaperLib.InformationTheory.mem_weightSupportBlocks`,
  `PaperLib.InformationTheory.card_mem_weightSupportBlocks`,
  `PaperLib.InformationTheory.weightSupportBlocks_nonempty_iff`,
  `PaperLib.InformationTheory.supportsTDesign_def`,
  `PaperLib.InformationTheory.supportsTDesign_iff`,
  `PaperLib.InformationTheory.SupportsTDesign.isTDesign`,
  `PaperLib.InformationTheory.SupportsTDesign.card_ground`,
  `PaperLib.InformationTheory.SupportsTDesign.pos`,
  `PaperLib.InformationTheory.SupportsTDesign.card_block`,
  `PaperLib.InformationTheory.SupportsTDesign.card_filter_subset_eq`,
  `PaperLib.InformationTheory.SupportsTDesign.nonempty`: membership, projection, and nonemptiness
  API for support block families and `SupportsTDesign`.
* `PaperLib.InformationTheory.card_weightSupportBlocks_mul_eq_weightDistribution`: block counting
  under proportionality of same-support weight-`w` codewords.
* `PaperLib.InformationTheory.weightSupportBlocks_image_comp_symm`,
  `PaperLib.InformationTheory.weightSupportBlocksIsoEquiv_toEquiv`,
  `PaperLib.InformationTheory.supportsTDesign_image_comp_symm_iff`,
  `PaperLib.InformationTheory.weightSupportBlocks_map_monomialEquiv`,
  `PaperLib.InformationTheory.weightSupportBlocksIsoMonomial_toEquiv`,
  `PaperLib.InformationTheory.supportsTDesign_iff_of_isMonomialEquivalent`,
  `PaperLib.InformationTheory.supportsTDesign_iff_of_isPermutationEquivalent`: transport along
  coordinate bijections and monomial/permutation equivalences.
* `PaperLib.InformationTheory.mem_weightSupportBlocks_image_smul`,
  `PaperLib.InformationTheory.supportsTDesign_of_mulAction_homogeneous`,
  `PaperLib.InformationTheory.supportsTDesign_of_mulAction_homogeneous_of_pos_weightDistribution`:
  `t`-homogeneous group action criterion for support `t`-designs.
* `PaperLib.InformationTheory.supportsTDesign_singleParityCheckCode_zmod_two_fin_four`,
  `PaperLib.InformationTheory.not_supportsTDesign_repetitionCode_zmod_two_fin_four`,
  `PaperLib.InformationTheory.not_supportsTDesign_span_singleton_zmod_two_fin_four`: concrete
  binary length-`4` evaluations and counterexamples.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN `0-444-85193-3`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, `doi:10.1017/CBO9780511807077`, ISBN `978-0-521-78280-7`.
* E. F. Assmus, Jr. and H. F. Mattson, Jr., *New 5-designs*, J. Combinatorial Theory 6 (1969),
  122–151, `doi:10.1016/S0021-9800(69)80115-8`.
* T. Miezaki and H. Nakasora, *The support designs of the triply even binary codes of length 48*,
  J. Combin. Des. 27 (2019), 673–681, `doi:10.1002/jcd.21670`.
* Qianqian Yan, Junling Zhou, *Infinite Families of Linear Codes Supporting More t-Designs*,
  arXiv:2106.10903 (2021) (source licensed under CC BY 4.0).

## Tags

coding theory, combinatorial design, t-design, Assmus–Mattson, codeword support
-/

public section

open Finset TauCeti

namespace PaperLib.InformationTheory

/-! ### Weight-`w` support block family and `SupportsTDesign` -/

section SupportBlocks

/-- The **weight-`w` support block family** of a code `C : Set (ι → α)`: the finset of all
`w`-element coordinate subsets occurring as the support `{i | c i ≠ 0}` of a codeword `c ∈ C`. -/
@[expose] noncomputable def weightSupportBlocks {ι α : Type*} [Fintype ι] [Zero α]
    (C : Set (ι → α)) (w : ℕ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun B : Finset ι ↦ #B = w ∧ ∃ c ∈ C, ∀ i : ι, i ∈ B ↔ c i ≠ 0

/-- Definitional expansion of `PaperLib.InformationTheory.weightSupportBlocks`. -/
theorem weightSupportBlocks_def {ι α : Type*} [Fintype ι] [Zero α]
    (C : Set (ι → α)) (w : ℕ) :
    weightSupportBlocks C w = by
      classical
      exact Finset.univ.filter fun B : Finset ι ↦
        #B = w ∧ ∃ c ∈ C, ∀ i : ι, i ∈ B ↔ c i ≠ 0 := (rfl)

/-- Membership characterization of `weightSupportBlocks C w` without `[DecidableEq]`. -/
theorem mem_weightSupportBlocks_iff {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {w : ℕ} {B : Finset ι} :
    B ∈ weightSupportBlocks C w ↔ #B = w ∧ ∃ c ∈ C, ∀ i : ι, i ∈ B ↔ c i ≠ 0 := by
  classical
  rw [weightSupportBlocks_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Membership characterization of `weightSupportBlocks C w` using explicit `[DecidableEq α]`
and `Finset.univ.filter (fun i ↦ c i ≠ 0)`. -/
theorem mem_weightSupportBlocks {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    {C : Set (ι → α)} {w : ℕ} {B : Finset ι} :
    B ∈ weightSupportBlocks C w ↔
      ∃ c ∈ C, hammingNorm c = w ∧ Finset.univ.filter (fun i ↦ c i ≠ 0) = B := by
  classical
  rw [mem_weightSupportBlocks_iff]
  constructor
  · rintro ⟨hB, c, hcC, hsupp⟩
    have hfilt : Finset.univ.filter (fun i ↦ c i ≠ 0) = B := by
      ext i
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ (hsupp i).mpr h.2, fun hi ↦ ⟨Finset.mem_univ i, (hsupp i).mp hi⟩⟩
    exact ⟨c, hcC, by rw [hammingNorm, hfilt, hB], hfilt⟩
  · rintro ⟨c, hcC, hwt, rfl⟩
    refine ⟨by simpa only [hammingNorm] using hwt, c, hcC, fun i ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every block `B ∈ weightSupportBlocks C w` has cardinality `w`. -/
theorem card_mem_weightSupportBlocks {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {w : ℕ} {B : Finset ι} (hB : B ∈ weightSupportBlocks C w) :
    #B = w :=
  (mem_weightSupportBlocks_iff.mp hB).1

/-- For a finite code `C`, `weightSupportBlocks C w` is nonempty if and only if
`0 < C.weightDistribution w`. -/
theorem weightSupportBlocks_nonempty_iff {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    {C : Set (ι → α)} (hC : C.Finite) {w : ℕ} :
    (weightSupportBlocks C w).Nonempty ↔ 0 < C.weightDistribution w := by
  classical
  rw [Nat.pos_iff_ne_zero, Set.weightDistribution_ne_zero_iff hC]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨c, hcC, hwt, _⟩ := mem_weightSupportBlocks.mp hB
    exact ⟨c, hcC, hwt⟩
  · rintro ⟨c, hcC, hwt⟩
    exact ⟨Finset.univ.filter (fun i ↦ c i ≠ 0),
      mem_weightSupportBlocks.mpr ⟨c, hcC, hwt, rfl⟩⟩

/-- A code `C : Set (ι → α)` **supports a `t`-`(v, w, l)`-design** (`SupportsTDesign C t v w l`)
when its weight-`w` support block family `weightSupportBlocks C w` is a `t`-`(v, w, l)`-design. -/
@[expose] def SupportsTDesign {ι α : Type*} [Fintype ι] [Zero α]
    (C : Set (ι → α)) (t v w l : ℕ) : Prop :=
  (weightSupportBlocks C w).IsTDesign t v w l

/-- Definitional expansion of `PaperLib.InformationTheory.SupportsTDesign`. -/
theorem supportsTDesign_def {ι α : Type*} [Fintype ι] [Zero α]
    (C : Set (ι → α)) (t v w l : ℕ) :
    SupportsTDesign C t v w l ↔ (weightSupportBlocks C w).IsTDesign t v w l := Iff.rfl

/-- Explicit combinatorial characterization of `PaperLib.InformationTheory.SupportsTDesign` with
`[DecidableEq ι]`. -/
theorem supportsTDesign_iff {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq ι]
    {C : Set (ι → α)} {t v w l : ℕ} :
    SupportsTDesign C t v w l ↔
      Fintype.card ι = v ∧ 0 < l ∧
        ∀ T : Finset ι, #T = t → #((weightSupportBlocks C w).filter (T ⊆ ·)) = l := by
  rw [supportsTDesign_def, Finset.isTDesign_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨_, hT⟩ ↦ hT, fun hT ↦ ⟨fun _ hB ↦ card_mem_weightSupportBlocks hB, hT⟩⟩

/-- Unfold `SupportsTDesign C t v w l` to `Finset.IsTDesign` on `weightSupportBlocks C w`. -/
theorem SupportsTDesign.isTDesign {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {t v w l : ℕ} (h : SupportsTDesign C t v w l) :
    (weightSupportBlocks C w).IsTDesign t v w l :=
  h

/-- The ground set of a code supporting a `t`-`(v, w, l)`-design has cardinality `v`. -/
theorem SupportsTDesign.card_ground {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {t v w l : ℕ} (h : SupportsTDesign C t v w l) :
    Fintype.card ι = v :=
  h.isTDesign.card_ground

/-- The index `l` of a supported `t`-`(v, w, l)`-design is positive. -/
theorem SupportsTDesign.pos {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {t v w l : ℕ} (h : SupportsTDesign C t v w l) :
    0 < l :=
  h.isTDesign.pos

/-- Every block of `weightSupportBlocks C w` in a supported `t`-`(v, w, l)`-design has size `w`. -/
theorem SupportsTDesign.card_block {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {t v w l : ℕ} (h : SupportsTDesign C t v w l)
    {B : Finset ι} (hB : B ∈ weightSupportBlocks C w) : #B = w :=
  h.isTDesign.card_block hB

/-- Every `t`-subset of `ι` is contained in exactly `l` blocks of `weightSupportBlocks C w`. -/
theorem SupportsTDesign.card_filter_subset_eq {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq ι]
    {C : Set (ι → α)} {t v w l : ℕ} (h : SupportsTDesign C t v w l)
    {T : Finset ι} (hT : #T = t) :
    #((weightSupportBlocks C w).filter (T ⊆ ·)) = l :=
  h.isTDesign.card_filter_subset_eq hT

/-- When `t ≤ v`, a code supporting a `t`-`(v, w, l)`-design has at least one weight-`w` block. -/
theorem SupportsTDesign.nonempty {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {t v w l : ℕ} (h : SupportsTDesign C t v w l) (htv : t ≤ v) :
    (weightSupportBlocks C w).Nonempty :=
  h.isTDesign.nonempty htv

end SupportBlocks

/-! ### Scalar-uniqueness support block counting -/

section ScalarUniqueness

/-- **Support block counting under scalar uniqueness**: if `C ≤ ι → F` is a linear code over a
finite field `F` of size `q`, `1 ≤ w`, and any two weight-`w` codewords in `C` with the same
support are nonzero scalar multiples of each other, then
`#(weightSupportBlocks (C : Set (ι → F)) w) * (q - 1) = (C : Set (ι → F)).weightDistribution w`. -/
theorem card_weightSupportBlocks_mul_eq_weightDistribution
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {w : ℕ} (hw : 1 ≤ w)
    (huniq : ∀ c₁ ∈ C, ∀ c₂ ∈ C, hammingNorm c₁ = w → hammingNorm c₂ = w →
      (∀ i : ι, c₁ i ≠ 0 ↔ c₂ i ≠ 0) → ∃ a : F, a ≠ 0 ∧ c₁ = a • c₂) :
    #(weightSupportBlocks (C : Set (ι → F)) w) * (Fintype.card F - 1) =
      (C : Set (ι → F)).weightDistribution w := by
  classical
  -- Step 1: Partition the weight-`w` codewords `Cw` into fibers over `weightSupportBlocks`.
  let supp : (ι → F) → Finset ι := fun c ↦ Finset.univ.filter fun i ↦ c i ≠ 0
  let Cw : Finset (ι → F) := Finset.univ.filter fun c ↦ c ∈ C ∧ hammingNorm c = w
  have hCw_card : #Cw = (C : Set (ι → F)).weightDistribution w := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      SetLike.mem_coe, Cw]
  have hmaps : ∀ c ∈ Cw, supp c ∈ weightSupportBlocks (C : Set (ι → F)) w := by
    intro c hc
    rw [Finset.mem_filter] at hc
    exact mem_weightSupportBlocks.mpr ⟨c, hc.2.1, hc.2.2, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hCw_card] at hfib
  -- Step 2: Biject `Fˣ` onto each support fiber via scalar multiplication `u ↦ (u : F) • c₀`.
  have hfiber_card : ∀ B ∈ weightSupportBlocks (C : Set (ι → F)) w,
      #(Cw.filter fun c ↦ supp c = B) = Fintype.card F - 1 := by
    intro B hB
    obtain ⟨c₀, hc₀C, hc₀wt, hsupp₀⟩ := mem_weightSupportBlocks.mp hB
    have hc₀_ne : c₀ ≠ 0 := by
      rintro rfl
      simp only [hammingNorm_zero] at hc₀wt
      omega
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc₀_ne
    have hinj : Function.Injective (fun u : Fˣ ↦ (u : F) • c₀) := by
      intro u₁ u₂ hu
      have hu_at := congrFun hu i₀
      simp only [Pi.smul_apply, smul_eq_mul] at hu_at
      exact Units.ext (mul_right_cancel₀ hi₀ hu_at)
    have hbij : (Finset.univ : Finset Fˣ).image (fun u : Fˣ ↦ (u : F) • c₀) =
        Cw.filter fun c ↦ supp c = B := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Cw]
      constructor
      · rintro ⟨u, rfl⟩
        have hsupp_smul : supp ((u : F) • c₀) = B := by
          rw [← hsupp₀]
          ext i
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
            smul_eq_mul, mul_ne_zero_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨u.ne_zero, h⟩⟩
        have hwt_smul : hammingNorm ((u : F) • c₀) = w := by
          change #(supp ((u : F) • c₀)) = w
          rw [hsupp_smul, ← hsupp₀]
          exact hc₀wt
        exact ⟨⟨C.smul_mem (u : F) hc₀C, hwt_smul⟩, hsupp_smul⟩
      · rintro ⟨⟨hcC, hcwt⟩, hsuppc⟩
        have hiff : ∀ i : ι, c i ≠ 0 ↔ c₀ i ≠ 0 := by
          intro i
          have hi := Finset.ext_iff.mp (hsuppc.trans hsupp₀.symm) i
          simpa only [supp, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        obtain ⟨a, ha0, hca⟩ := huniq c hcC c₀ hc₀C hcwt hc₀wt hiff
        exact ⟨Units.mk0 a ha0, hca.symm⟩
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units]
  -- Step 3: Sum the constant fiber size `|F| - 1` over `weightSupportBlocks`.
  rw [hfib, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]

end ScalarUniqueness

/-! ### Coordinate reindexing and equivalence transport -/

section EquivalenceTransport

/-- Coordinate relabelling `e : ι ≃ κ` pushes `weightSupportBlocks C w` forward along
`SteinerTriple.map e`. -/
theorem weightSupportBlocks_image_comp_symm {ι κ α : Type*} [Fintype ι] [Fintype κ] [Zero α]
    (e : ι ≃ κ) (C : Set (ι → α)) (w : ℕ) :
    weightSupportBlocks ((· ∘ e.symm) '' C) w =
      SteinerTriple.map e (weightSupportBlocks C w) := by
  classical
  ext B'
  rw [SteinerTriple.mem_map_iff, mem_weightSupportBlocks_iff, mem_weightSupportBlocks_iff]
  constructor
  · rintro ⟨hB', c', ⟨c, hcC, rfl⟩, hsupp⟩
    refine ⟨by rw [← hB', Finset.card_map], c, hcC, fun i ↦ ?_⟩
    rw [Finset.mem_map_equiv]
    simpa only [Equiv.symm_symm, Function.comp_apply, Equiv.symm_apply_apply] using hsupp (e i)
  · rintro ⟨hB', c, hcC, hsupp⟩
    refine ⟨by rw [← hB', Finset.card_map], c ∘ e.symm, ⟨c, hcC, rfl⟩, fun j ↦ ?_⟩
    have hj := hsupp (e.symm j)
    rw [Finset.mem_map_equiv] at hj
    simpa only [Equiv.symm_symm, Function.comp_apply, Equiv.apply_symm_apply] using hj

/-- Bundled block-family isomorphism `SteinerTriple.Iso` induced by coordinate relabelling
`e : ι ≃ κ`. -/
@[expose] def weightSupportBlocksIsoEquiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [Zero α]
    (e : ι ≃ κ) (C : Set (ι → α)) (w : ℕ) :
    SteinerTriple.Iso (weightSupportBlocks C w) (weightSupportBlocks ((· ∘ e.symm) '' C) w) where
  toEquiv := e
  map_mem_iff {B} := by
    rw [weightSupportBlocks_image_comp_symm, SteinerTriple.map_mem_map_iff]

/-- The underlying equivalence of `weightSupportBlocksIsoEquiv e C w` is `e`. -/
@[simp]
theorem weightSupportBlocksIsoEquiv_toEquiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [Zero α]
    (e : ι ≃ κ) (C : Set (ι → α)) (w : ℕ) :
    (weightSupportBlocksIsoEquiv e C w).toEquiv = e := (rfl)

/-- Coordinate relabelling preserves `SupportsTDesign`. -/
theorem supportsTDesign_image_comp_symm_iff {ι κ α : Type*} [Fintype ι] [Fintype κ] [Zero α]
    (e : ι ≃ κ) (C : Set (ι → α)) (t v w l : ℕ) :
    SupportsTDesign ((· ∘ e.symm) '' C) t v w l ↔ SupportsTDesign C t v w l := by
  rw [supportsTDesign_def, supportsTDesign_def, weightSupportBlocks_image_comp_symm,
    SteinerTriple.map_def]
  exact e.isTDesign_map_iff

/-- Monomial transformations `monomialEquiv u e` transport `weightSupportBlocks` via
`SteinerTriple.map e`. -/
theorem weightSupportBlocks_map_monomialEquiv {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] (u : ι → Rˣ) (e : ι ≃ κ) (C : Submodule R (ι → R)) (w : ℕ) :
    weightSupportBlocks (C.map (monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)) : Set (κ → R)) w =
      SteinerTriple.map e (weightSupportBlocks (C : Set (ι → R)) w) := by
  classical
  ext B'
  rw [SteinerTriple.mem_map_iff, mem_weightSupportBlocks_iff, mem_weightSupportBlocks_iff]
  constructor
  · rintro ⟨hB', y, hy, hsupp⟩
    rcases (Submodule.mem_map.mp hy) with ⟨x, hxC, rfl⟩
    refine ⟨by rw [← hB', Finset.card_map], x, hxC, fun i ↦ ?_⟩
    rw [Finset.mem_map_equiv]
    have hi := hsupp (e i)
    simp only [Equiv.symm_symm, LinearEquiv.coe_toLinearMap, monomialEquiv_apply,
      Equiv.symm_apply_apply] at hi ⊢
    exact hi.trans (not_congr (u i).isUnit.mul_right_eq_zero)
  · rintro ⟨hB', x, hxC, hsupp⟩
    refine ⟨by rw [← hB', Finset.card_map],
      monomialEquiv u e x, Submodule.mem_map_of_mem hxC, fun j ↦ ?_⟩
    have hj := hsupp (e.symm j)
    rw [Finset.mem_map_equiv] at hj
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply, monomialEquiv_apply] at hj ⊢
    exact hj.trans (not_congr (u (e.symm j)).isUnit.mul_right_eq_zero).symm

/-- Bundled block-family isomorphism `SteinerTriple.Iso` induced by `monomialEquiv u e`. -/
@[expose] def weightSupportBlocksIsoMonomial {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] (u : ι → Rˣ) (e : ι ≃ κ) (C : Submodule R (ι → R)) (w : ℕ) :
    SteinerTriple.Iso (weightSupportBlocks (C : Set (ι → R)) w)
      (weightSupportBlocks
        (C.map (monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)) : Set (κ → R)) w) where
  toEquiv := e
  map_mem_iff {B} := by
    rw [weightSupportBlocks_map_monomialEquiv, SteinerTriple.map_mem_map_iff]

/-- The underlying equivalence of `weightSupportBlocksIsoMonomial u e C w` is `e`. -/
@[simp]
theorem weightSupportBlocksIsoMonomial_toEquiv {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] (u : ι → Rˣ) (e : ι ≃ κ) (C : Submodule R (ι → R)) (w : ℕ) :
    (weightSupportBlocksIsoMonomial u e C w).toEquiv = e := (rfl)

/-- Monomial equivalence preserves `SupportsTDesign`. -/
theorem supportsTDesign_iff_of_isMonomialEquivalent {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : IsMonomialEquivalent C D) (t v w l : ℕ) :
    SupportsTDesign (C : Set (ι → R)) t v w l ↔ SupportsTDesign (D : Set (κ → R)) t v w l := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  rw [supportsTDesign_def, supportsTDesign_def, weightSupportBlocks_map_monomialEquiv,
    SteinerTriple.map_def, e.isTDesign_map_iff]

/-- Permutation equivalence preserves `SupportsTDesign`. -/
theorem supportsTDesign_iff_of_isPermutationEquivalent {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : IsPermutationEquivalent C D) (t v w l : ℕ) :
    SupportsTDesign (C : Set (ι → R)) t v w l ↔ SupportsTDesign (D : Set (κ → R)) t v w l :=
  supportsTDesign_iff_of_isMonomialEquivalent h.isMonomialEquivalent t v w l

end EquivalenceTransport

/-! ### `t`-homogeneous group action criterion -/

section HomogeneousAction

/-- If a group `G` acts on `ι` and `C` is closed under coordinatewise `g⁻¹`-action, then
`weightSupportBlocks C w` is preserved setwise by `B ↦ B.image (g • ·)`. -/
theorem mem_weightSupportBlocks_image_smul {G ι α : Type*} [Group G] [MulAction G ι] [Fintype ι]
    [DecidableEq ι] [Zero α] {C : Set (ι → α)} {w : ℕ}
    (hC_act : ∀ g : G, ∀ c ∈ C, (fun i ↦ c (g⁻¹ • i)) ∈ C)
    (g : G) {B : Finset ι} (hB : B ∈ weightSupportBlocks C w) :
    B.image (g • ·) ∈ weightSupportBlocks C w := by
  obtain ⟨hBcard, c, hcC, hsupp⟩ := mem_weightSupportBlocks_iff.mp hB
  rw [mem_weightSupportBlocks_iff]
  refine ⟨by rw [Finset.card_image_of_injective B (MulAction.injective g), hBcard],
    fun i ↦ c (g⁻¹ • i), hC_act g c hcC, fun i ↦ ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hjB, rfl⟩
    dsimp only
    rw [inv_smul_smul]
    exact (hsupp j).mp hjB
  · intro hi
    exact ⟨g⁻¹ • i, (hsupp (g⁻¹ • i)).mpr hi, smul_inv_smul g i⟩

/-- **Homogeneous action support `t`-design theorem**: if `G` acts `t`-homogeneously on `ι`,
`t ≤ w`, `weightSupportBlocks C w` is nonempty, and `G` preserves `weightSupportBlocks C w`
setwise, then `C` supports a `t`-`(Fintype.card ι, w, l)`-design with
`l = #(weightSupportBlocks C w) * w.choose t / (Fintype.card ι).choose t`. -/
theorem supportsTDesign_of_mulAction_homogeneous {G ι α : Type*} [Group G] [MulAction G ι]
    [Fintype ι] [DecidableEq ι] [Zero α] {C : Set (ι → α)} {t w : ℕ}
    (htw : t ≤ w) (hne : (weightSupportBlocks C w).Nonempty)
    (hinv : ∀ g : G, ∀ B ∈ weightSupportBlocks C w, B.image (g • ·) ∈ weightSupportBlocks C w)
    (hhom : ∀ S₁ S₂ : Finset ι, #S₁ = t → #S₂ = t → ∃ g : G, S₁.image (g • ·) = S₂) :
    SupportsTDesign C t (Fintype.card ι) w
      (#(weightSupportBlocks C w) * w.choose t / (Fintype.card ι).choose t) :=
  Finset.isTDesign_of_mulAction_homogeneous (G := G) rfl hne htw
    (fun _ hB ↦ card_mem_weightSupportBlocks hB) hinv hhom

/-- Finite-code variant of `supportsTDesign_of_mulAction_homogeneous` replacing nonemptiness of
`weightSupportBlocks C w` by `0 < C.weightDistribution w`. -/
theorem supportsTDesign_of_mulAction_homogeneous_of_pos_weightDistribution
    {G ι α : Type*} [Group G] [MulAction G ι] [Fintype ι] [DecidableEq ι] [Zero α]
    [DecidableEq α] {C : Set (ι → α)} (hC : C.Finite) {t w : ℕ}
    (htw : t ≤ w) (hw : 0 < C.weightDistribution w)
    (hinv : ∀ g : G, ∀ B ∈ weightSupportBlocks C w, B.image (g • ·) ∈ weightSupportBlocks C w)
    (hhom : ∀ S₁ S₂ : Finset ι, #S₁ = t → #S₂ = t → ∃ g : G, S₁.image (g • ·) = S₂) :
    SupportsTDesign C t (Fintype.card ι) w
      (#(weightSupportBlocks C w) * w.choose t / (Fintype.card ι).choose t) :=
  supportsTDesign_of_mulAction_homogeneous htw
    ((weightSupportBlocks_nonempty_iff hC).mpr hw) hinv hhom

end HomogeneousAction

/-! ### Concrete binary length-`4` support `t`-design examples -/

section ConcreteExamples

/-- `singleParityCheckCode (ZMod 2) (Fin 4)` supports a `2`-`(4, 2, 1)`-design. -/
theorem supportsTDesign_singleParityCheckCode_zmod_two_fin_four :
    SupportsTDesign (singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) 2 4 2 1 := by
  have hblocks :
      weightSupportBlocks (singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) 2 =
        (Finset.univ : Finset (Fin 4)).powersetCard 2 := by
    ext B
    rw [mem_weightSupportBlocks_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hB, _⟩; exact ⟨Finset.subset_univ B, hB⟩
    · rintro ⟨_, hB⟩
      refine ⟨hB, fun i ↦ if i ∈ B then 1 else 0, ?_, fun i ↦ ?_⟩
      · rw [SetLike.mem_coe, mem_singleParityCheckCode, Finset.sum_ite, Finset.sum_const,
          Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, hB]
        decide
      · by_cases hi : i ∈ B
        · simp only [hi, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
        · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false]
  rw [supportsTDesign_def, hblocks]
  simpa only [Fintype.card_fin, Nat.reduceSub, Nat.choose_zero_right] using
    Finset.isTDesign_powersetCard_univ (V := Fin 4) (t := 2) (k := 2) le_rfl (by decide)

/-- `repetitionCode (ZMod 2) (Fin 4)` has no weight-`2` codewords and hence does not support a
`2`-`(4, 2, 1)`-design. -/
theorem not_supportsTDesign_repetitionCode_zmod_two_fin_four :
    ¬ SupportsTDesign (repetitionCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) 2 4 2 1 := by
  intro h
  obtain ⟨B, hB⟩ := h.nonempty (by decide)
  obtain ⟨c, hcC, hcwt, _⟩ := mem_weightSupportBlocks.mp hB
  obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hcC
  fin_cases a <;> revert hcwt <;> decide

/-- The `1`-dimensional binary code spanned by `(1, 1, 0, 0)` has `A_2 > 0` yet does not support
a `2`-`(4, 2, 1)`-design. -/
theorem not_supportsTDesign_span_singleton_zmod_two_fin_four :
    0 < (Submodule.span (ZMod 2) {![(1 : ZMod 2), 1, 0, 0]} :
        Set (Fin 4 → ZMod 2)).weightDistribution 2 ∧
      ¬ SupportsTDesign
        (Submodule.span (ZMod 2) {![(1 : ZMod 2), 1, 0, 0]} : Set (Fin 4 → ZMod 2)) 2 4 2 1 := by
  let C : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {![1, 1, 0, 0]}
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Nat.pos_iff_ne_zero, Set.weightDistribution_ne_zero_iff (Set.toFinite _)]
    exact ⟨![1, 1, 0, 0], Submodule.subset_span (Set.mem_singleton _), by decide⟩
  · have hT := h.card_filter_subset_eq (T := {2, 3}) (by decide)
    have hfilt : (weightSupportBlocks (C : Set (Fin 4 → ZMod 2)) 2).filter ({2, 3} ⊆ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B hB hsub
      obtain ⟨c, hcC, _, hsupp⟩ := mem_weightSupportBlocks.mp hB
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hcC
      have h2 : (2 : Fin 4) ∈ B := hsub (by simp only [Finset.mem_insert, true_or])
      rw [← hsupp, Finset.mem_filter] at h2
      have hval : (a • (![1, 1, 0, 0] : Fin 4 → ZMod 2)) 2 = 0 := by
        rw [Pi.smul_apply, show (![1, 1, 0, 0] : Fin 4 → ZMod 2) 2 = 0 from rfl, smul_zero]
      exact h2.2 hval
    rw [hfilt, Finset.card_empty] at hT
    omega

end ConcreteExamples

end PaperLib.InformationTheory
