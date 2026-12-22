module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic
public import Mathlib.Algebra.Field.ZMod

import PaperLib.Combinatorics.Design.ProjectiveArc.BallBlokhuisMazzocca
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Singleton Defect, Elementary Length Bounds, and Bush's Bound

This module defines the Singleton defect `singletonDefect` of a linear code and proves, under
standard Lean axioms, the elementary Singleton-defect length bound
`k + δ ≤ n ≤ (δ + 1)(q + 1) + k - 2`, Bush's bound `n ≤ k + 1` for MDS codes with `q ≤ k`, the
complete classification of binary MDS codes, the projective multi-arc correspondence for linear
codes, and the planar Barlotti–Ball–Blokhuis–Mazzocca bound for `3`-dimensional linear codes.

## Main declarations

* `InformationTheory.Coding.singletonDefect`, `InformationTheory.Coding.singletonDefect_def`,
  `InformationTheory.Coding.finrank_add_hammingMinDist_add_singletonDefect_eq`,
  `InformationTheory.Coding.singletonDefect_eq_zero_iff`,
  `InformationTheory.Coding.singletonDefect_eq_zero_of_isMDS`,
  `InformationTheory.Coding.singletonDefect_eq_of_isMonomialEquivalent`,
  `InformationTheory.Coding.singletonDefect_shortenAt_le`:
  the Singleton defect $\delta(C) = n - k + 1 - d$ and its monotonicity under shortening.
* `InformationTheory.Coding.card_add_singletonDefect_le`,
  `InformationTheory.Coding.card_le_add_one_mul_add_finrank_sub_two`,
  `InformationTheory.Coding.card_le_add_one_mul_add_finrank_sub_two_of_singletonDefect_le`,
  `InformationTheory.Coding.card_le_card_field_add_one_of_isMDS_of_finrank_eq_two`:
  the Singleton-defect length bound and its `k = 2` MDS specialization.
* `InformationTheory.Coding.card_le_finrank_add_one_of_isMDS_of_card_le`,
  `InformationTheory.Coding.binary_mds_cases`:
  Bush's bound and the binary MDS classification.
* `PaperLib.InformationTheory.Coding.multisetOfCols_card_and_isSpanning_and_evalSubspace_le`,
  `PaperLib.InformationTheory.Coding.isProjectiveMultiArc_multisetOfCols_of_fullLength`,
  `PaperLib.InformationTheory.Coding.isSpanning_of_isProjectiveMultiArc`,
  `PaperLib.InformationTheory.Coding.toFinLinearCode_of_isProjectiveMultiArc`:
  correspondence between `k`-dimensional linear codes of defect `s` and projective
  `(n, k + s - 1)`-multi-arcs.
* `PaperLib.InformationTheory.Coding.card_le_of_finrank_eq_three_of_not_exists_pow_two`:
  Barlotti–Ball–Blokhuis–Mazzocca bound `n ≤ (s + 1) * (q + 1) - 1` for `3`-dimensional linear
  codes of defect `≤ s` when `0 < s < q - 2` and `(s + 2, q) ≠ (2 ^ e, 2 ^ h)`.

## References

* Tim L. Alderson, *Bounds on MLDR Codes Over ${\mathbb Z}_{p^t}$*, arXiv:2408.11107 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace InformationTheory.Coding

open TauCeti

/-! ### Singleton defect -/

section SingletonDefect

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- The **Singleton defect** of a linear code `C ≤ ι → F`:
`δ(C) = Fintype.card ι - Module.finrank F C + 1 - (C : Set (ι → F)).hammingMinDist`.
By the linear Singleton bound, nonzero codes satisfy `δ(C) ≥ 0` with `δ(C) = 0` iff `IsMDS C`. -/
noncomputable def singletonDefect (C : LinearCode F ι) : ℕ :=
  Fintype.card ι - Module.finrank F C + 1 - (C : Set (ι → F)).hammingMinDist

/-- Definitional formula for `singletonDefect`. -/
theorem singletonDefect_def (C : LinearCode F ι) :
    singletonDefect C =
      Fintype.card ι - Module.finrank F C + 1 - (C : Set (ι → F)).hammingMinDist := (rfl)

/-- For a nonzero linear code `C`, its dimension, minimum Hamming distance, and Singleton defect
sum to `Fintype.card ι + 1`. -/
theorem finrank_add_hammingMinDist_add_singletonDefect_eq
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist + singletonDefect C =
      Fintype.card ι + 1 := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hub := finrank_add_hammingMinDist_le_card_add_one hC
  rw [singletonDefect_def]
  omega

/-- A nonzero linear code is MDS if and only if its Singleton defect is zero. -/
@[simp, grind =]
theorem singletonDefect_eq_zero_iff {C : LinearCode F ι} (hC : C ≠ ⊥) :
    singletonDefect C = 0 ↔ IsMDS C := by
  rw [isMDS_iff_of_ne_bot hC]
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  omega

/-- Every MDS code has Singleton defect zero. -/
theorem singletonDefect_eq_zero_of_isMDS {C : LinearCode F ι} (hC : IsMDS C) :
    singletonDefect C = 0 :=
  (singletonDefect_eq_zero_iff hC.ne_bot).mpr hC

/-- The zero code has Singleton defect `Fintype.card ι + 1`. -/
@[simp]
theorem singletonDefect_bot :
    singletonDefect (⊥ : LinearCode F ι) = Fintype.card ι + 1 := by
  rw [singletonDefect_def, finrank_bot, Submodule.bot_coe, Set.hammingMinDist_singleton]
  omega

/-- Monomial equivalence preserves the Singleton defect. -/
theorem singletonDefect_eq_of_isMonomialEquivalent {κ : Type*} [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    singletonDefect C = singletonDefect D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  rw [singletonDefect_def, singletonDefect_def, hcard, h.finrank_eq, h.hammingMinDist_eq]

/-- Reindexing coordinates preserves the Singleton defect. -/
@[simp]
theorem singletonDefect_reindex {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    singletonDefect (reindex C e) = singletonDefect C :=
  singletonDefect_eq_of_isMonomialEquivalent
    (isPermutationEquivalent_reindex C e).isMonomialEquivalent

/-- Shortening at one coordinate cannot increase the Singleton defect when the shortened code is
nonzero. -/
theorem singletonDefect_shortenAt_le [DecidableEq ι] {C : LinearCode F ι} {i₀ : ι}
    (hS : shortenAt C i₀ ≠ ⊥) :
    singletonDefect (shortenAt C i₀) ≤ singletonDefect C := by
  have hC : C ≠ ⊥ := by
    intro h
    apply hS
    rw [h, shortenAt_def, shorten_bot]
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  have hsum' := finrank_add_hammingMinDist_add_singletonDefect_eq hS
  have hd : (C : Set (ι → F)).hammingMinDist ≤
      (shortenAt C i₀ : Set (({i₀}ᶜ : Set ι) → F)).hammingMinDist :=
    hammingMinDist_le_hammingMinDist_shortenAt C i₀ hS
  have hk : Module.finrank F C ≤ Module.finrank F (shortenAt C i₀) + 1 := by
    by_cases hex : ∃ x ∈ C, x i₀ ≠ 0
    · exact (finrank_shortenAt_add_one_of_exists_ne_zero C hex).ge
    · push Not at hex
      rw [finrank_shortenAt_of_forall_eq_zero C hex]
      exact Nat.le_succ _
  have hcard : Fintype.card ({i₀}ᶜ : Set ι) + 1 = Fintype.card ι := by
    rw [Fintype.card_compl_set, Fintype.card_unique (α := ({i₀} : Set ι)),
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩)]
  omega

end SingletonDefect

/-! ### Singleton-defect length bound -/

section DefectLengthBound

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- Lower bound in the Singleton-defect length theorem: any code of dimension at least `2`
satisfies `Module.finrank F C + singletonDefect C ≤ Fintype.card ι`. -/
theorem card_add_singletonDefect_le {C : LinearCode F ι} (hdim : 2 ≤ Module.finrank F C) :
    Module.finrank F C + singletonDefect C ≤ Fintype.card ι := by
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  have hnt : (C : Set (ι → F)).Nontrivial :=
    Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hC)
  have hd : 0 < (C : Set (ι → F)).hammingMinDist := Set.hammingMinDist_pos_iff.mpr hnt
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  omega

private lemma card_le_add_one_mul_of_finrank_eq_two [Fintype F]
    {C : LinearCode F ι} (hk : Module.finrank F C = 2) :
    Fintype.card ι ≤ (singletonDefect C + 1) * (Fintype.card F + 1) := by
  classical
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hk
    omega
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  let e : Fin 2 ≃ Fin (Module.finrank F C) := finCongr hk.symm
  let G2 : Matrix (Fin 2) ι F := G.submatrix e id
  have hG2 : C.IsGeneratorMatrix G2 := by
    rw [LinearCode.isGeneratorMatrix_def] at hG ⊢
    ext x
    rw [Matrix.mem_generatedBy_iff, ← hG, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e.symm, ?_⟩
      ext i
      simp only [G2, Matrix.vecMul_apply, dotProduct]
      rw [← Equiv.sum_comp e]
      simp
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e, ?_⟩
      ext i
      simp only [G2, Matrix.vecMul_apply, dotProduct]
      rw [← Equiv.sum_comp e]
      simp
  have hli2 : LinearIndependent F G2.row := hli.comp e e.injective
  have henc : Function.Injective (fun a : Fin 2 → F ↦ a ᵥ* G2) := by
    intro a b hab
    have hmap : (hG2.encodingEquiv hli2) a = (hG2.encodingEquiv hli2) b := by
      apply Subtype.ext
      simpa only [LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply] using hab
    exact (hG2.encodingEquiv hli2).injective hmap
  have horth_card : ∀ a : Fin 2 → F, a ≠ 0 →
      (Finset.univ.filter fun i : ι ↦ a ⬝ᵥ G2.col i = 0).card ≤ singletonDefect C + 1 := by
    intro a ha
    let x : ι → F := a ᵥ* G2
    have hxC : x ∈ C := (LinearCode.isGeneratorMatrix_iff_forall.mp hG2).2 a
    have hx0 : x ≠ 0 := by
      intro h0
      apply ha
      apply henc
      simpa only [x, Matrix.zero_vecMul] using h0
    have hd_le : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm x :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ a ⬝ᵥ G2.col i = 0)
    have hwt : (Finset.univ.filter fun i : ι ↦ ¬ a ⬝ᵥ G2.col i = 0).card = hammingNorm x := by
      rw [hammingNorm]
      refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
      simp [x, Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
    rw [Finset.card_univ, hwt] at hpart
    omega
  let aInf : Fin 2 → F := ![1, 0]
  let aSlope : F → Fin 2 → F := fun b ↦ ![-b, 1]
  have haInf_ne : aInf ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have haSlope_ne : ∀ b : F, aSlope b ≠ 0 := fun b h ↦ one_ne_zero (congrFun h 1)
  have hcov : (Finset.univ : Finset ι) ⊆
      (Finset.univ.filter fun i : ι ↦ aInf ⬝ᵥ G2.col i = 0) ∪
        Finset.univ.biUnion (fun b : F ↦ Finset.univ.filter fun i : ι ↦ aSlope b ⬝ᵥ G2.col i = 0)
      := by
    intro i _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    by_cases h0 : G2.col i 0 = 0
    · left
      refine ⟨Finset.mem_univ i, ?_⟩
      simpa [aInf, dotProduct, Fin.sum_univ_two, Matrix.col_apply] using h0
    · right
      refine ⟨G2.col i 1 * (G2.col i 0)⁻¹, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, ?_⟩⟩
      simp only [aSlope, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_mul, one_mul]
      rw [mul_assoc, inv_mul_cancel₀ h0, mul_one, neg_add_cancel]
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.filter fun i : ι ↦ aInf ⬝ᵥ G2.col i = 0).card +
          (Finset.univ.biUnion fun b : F ↦
            Finset.univ.filter fun i : ι ↦ aSlope b ⬝ᵥ G2.col i = 0).card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    _ ≤ (singletonDefect C + 1) +
          ∑ b : F, (Finset.univ.filter fun i : ι ↦ aSlope b ⬝ᵥ G2.col i = 0).card :=
        Nat.add_le_add (horth_card aInf haInf_ne) Finset.card_biUnion_le
    _ ≤ (singletonDefect C + 1) + ∑ _b : F, (singletonDefect C + 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun b _ ↦ horth_card (aSlope b) (haSlope_ne b)) _
    _ = (singletonDefect C + 1) * (Fintype.card F + 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

/-- **Singleton-defect length bound**: over a finite field `F`, any linear code `C ≤ ι → F` of
dimension `k ≥ 2` satisfies
`Fintype.card ι ≤ (singletonDefect C + 1) * (Fintype.card F + 1) + k - 2`. -/
theorem card_le_add_one_mul_add_finrank_sub_two [Fintype F]
    {C : LinearCode F ι} (hdim : 2 ≤ Module.finrank F C) :
    Fintype.card ι ≤
      (singletonDefect C + 1) * (Fintype.card F + 1) + Module.finrank F C - 2 := by
  suffices h : ∀ k : ℕ, 2 ≤ k →
      ∀ {κ : Type _} [Fintype κ] (D : LinearCode F κ), Module.finrank F D = k →
        Fintype.card κ ≤ (singletonDefect D + 1) * (Fintype.card F + 1) + k - 2 from
    h (Module.finrank F C) hdim C rfl
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro κ _ D hDk
    by_cases hk2 : k + 1 = 2
    · rw [hk2]
      have h2 := card_le_add_one_mul_of_finrank_eq_two (hDk.trans hk2)
      omega
    · have hk_ge : 2 ≤ k := by omega
      have hD : D ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hDk
        omega
      obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
      classical
      let D' := shortenAt D i₀
      have hD'_dim : Module.finrank F D' + 1 = Module.finrank F D :=
        finrank_shortenAt_add_one_of_exists_ne_zero D ⟨x, hxD, hi₀⟩
      have hD'k : Module.finrank F D' = k := by omega
      have hD'ne : D' ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hD'k
        omega
      have ihD' := ih hk_ge D' hD'k
      have hdef : singletonDefect D' ≤ singletonDefect D := singletonDefect_shortenAt_le hD'ne
      have hmul : (singletonDefect D' + 1) * (Fintype.card F + 1) ≤
          (singletonDefect D + 1) * (Fintype.card F + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hdef 1)
      have hcard : Fintype.card ({i₀}ᶜ : Set κ) + 1 = Fintype.card κ := by
        rw [Fintype.card_compl_set, Fintype.card_unique (α := ({i₀} : Set κ)),
          Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩)]
      omega

/-- Specialization of the Singleton-defect length bound to `A^s`-MDS codes
(`singletonDefect C ≤ s`). -/
theorem card_le_add_one_mul_add_finrank_sub_two_of_singletonDefect_le [Fintype F]
    {C : LinearCode F ι} (hdim : 2 ≤ Module.finrank F C) {s : ℕ}
    (hs : singletonDefect C ≤ s) :
    Fintype.card ι ≤ (s + 1) * (Fintype.card F + 1) + Module.finrank F C - 2 := by
  have h := card_le_add_one_mul_add_finrank_sub_two hdim
  have hmul : (singletonDefect C + 1) * (Fintype.card F + 1) ≤
      (s + 1) * (Fintype.card F + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hs 1)
  omega

/-- Every `2`-dimensional MDS code over a finite field `F` has length at most `Fintype.card F + 1`.
-/
theorem card_le_card_field_add_one_of_isMDS_of_finrank_eq_two [Fintype F]
    {C : LinearCode F ι} (hC : IsMDS C) (hk : Module.finrank F C = 2) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  have h := card_le_add_one_mul_add_finrank_sub_two (C := C) (by omega)
  rw [singletonDefect_eq_zero_of_isMDS hC, hk] at h
  omega

end DefectLengthBound

/-! ### Bush's bound and binary MDS classification -/

section BushAndBinaryMDS

/-- **Bush's bound (1952)**: over a finite field `F`, any MDS code `C ≤ ι → F` with
`Fintype.card F ≤ Module.finrank F C` has block length at most `Module.finrank F C + 1`. -/
theorem card_le_finrank_add_one_of_isMDS_of_card_le {F ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : IsMDS C) (hqk : Fintype.card F ≤ Module.finrank F C) :
    Fintype.card ι ≤ Module.finrank F C + 1 := by
  by_contra hlt
  have hlen : Module.finrank F C + 2 ≤ Fintype.card ι := by omega
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk2 : 2 ≤ Module.finrank F C := hq2.trans hqk
  obtain ⟨J, -, hJcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa only [Finset.card_univ] using hlen)
  classical
  let s : Set ι := (J : Set ι)
  let _ := Fintype.ofFinite s
  have hscard : Fintype.card s = Module.finrank F C + 2 := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, hJcard]
  have hdim_p : Module.finrank F (puncture C s) = Module.finrank F C := by
    refine finrank_puncture_eq C s fun x hx hxz ↦ ?_
    by_contra hx0
    have hgt := (isMDS_iff_forall_ncard_support_gt hC.ne_bot).mp hC x hx hx0
    have hsupp : Function.support x ⊆ sᶜ := fun i hi his ↦ hi (hxz ⟨i, his⟩)
    have hcompl : sᶜ.ncard = Fintype.card ι - (Module.finrank F C + 2) := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, hscard] at hsum
      omega
    have hle := (Set.ncard_le_ncard hsupp).trans_eq hcompl
    omega
  have hp_ne_bot : puncture C s ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim_p
    omega
  have hp_ne_top : puncture C s ≠ ⊤ := by
    intro h
    have htop : Module.finrank F (puncture C s) = Fintype.card s := by
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
    omega
  have hp_mds : IsMDS (puncture C s) := by
    rw [isMDS_iff_forall_ncard_support_gt hp_ne_bot]
    intro y hy hy0
    obtain ⟨x, hxC, hxy⟩ := mem_puncture.mp hy
    have hx0 : x ≠ 0 := by
      intro h0
      apply hy0
      ext j
      simpa only [h0, Pi.zero_apply] using (hxy j).symm
    have hgt := (isMDS_iff_forall_ncard_support_gt hC.ne_bot).mp hC x hxC hx0
    have hsupp : Function.support x ⊆ (Subtype.val '' Function.support y) ∪ sᶜ := by
      intro i hi
      by_cases his : i ∈ s
      · left
        refine ⟨⟨i, his⟩, ?_, rfl⟩
        rw [Function.mem_support] at hi ⊢
        simpa only [← hxy ⟨i, his⟩] using hi
      · right
        exact his
    have hcompl : sᶜ.ncard = Fintype.card ι - (Module.finrank F C + 2) := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, hscard] at hsum
      omega
    have hnc : (Function.support x).ncard ≤ (Function.support y).ncard + sᶜ.ncard := by
      refine (Set.ncard_le_ncard hsupp).trans ((Set.ncard_union_le _ _).trans ?_)
      exact Nat.add_le_add_right Set.ncard_image_le _
    rw [hcompl] at hnc
    rw [hscard, hdim_p]
    omega
  have hdual_mds : IsMDS (puncture C s).euclideanDual := hp_mds.euclideanDual hp_ne_top
  have hdual_dim : Module.finrank F (puncture C s).euclideanDual = 2 := by
    have hd := Submodule.finrank_add_finrank_euclideanDual (puncture C s)
    rw [hdim_p, hscard] at hd
    omega
  have hbound := card_le_card_field_add_one_of_isMDS_of_finrank_eq_two hdual_mds hdual_dim
  omega

/-- **Complete classification of binary MDS codes**: every MDS linear code over `ZMod 2` has
either dimension `1` (repetition code), full dimension `n`, or dimension `n - 1`
(single-parity-check regime). -/
theorem binary_mds_cases {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : IsMDS C) :
    Module.finrank (ZMod 2) C = 1 ∨
      Fintype.card ι = Module.finrank (ZMod 2) C ∨
        Fintype.card ι = Module.finrank (ZMod 2) C + 1 := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC.ne_bot
  have hpos : 0 < Module.finrank (ZMod 2) C := Module.finrank_pos
  have hle : Module.finrank (ZMod 2) C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  by_cases h1 : Module.finrank (ZMod 2) C = 1
  · exact Or.inl h1
  · have h2 : Fintype.card (ZMod 2) ≤ Module.finrank (ZMod 2) C := by
      rw [ZMod.card 2]
      omega
    have hub := card_le_finrank_add_one_of_isMDS_of_card_le hC h2
    omega

end BushAndBinaryMDS

end InformationTheory.Coding

open InformationTheory.Coding PaperLib.Projectivization Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.InformationTheory.Coding

open TauCeti

section ProjectiveMultiArcCorrespondence

private lemma evalSubspace_multisetOfCols {F ι : Type*} [Field F] [Fintype ι]
    {k : ℕ} [Fintype (ℙ F (Fin k → F))] (G : Matrix (Fin k) ι F)
    (S : Submodule F (Fin k → F))
    [DecidablePred fun i : ι ↦ G.col i ≠ 0 ∧ G.col i ∈ S] :
    (multisetOfCols G).evalSubspace S =
      (Finset.univ.filter fun i : ι ↦ G.col i ≠ 0 ∧ G.col i ∈ S).card := by
  classical
  rw [PointMultiset.evalSubspace_def]
  have hcol : ∀ (i : ι) (hi : G.col i ≠ 0),
      (Projectivization.mk F (G.col i) hi).submodule ≤ S ↔ G.col i ∈ S := by
    intro i hi
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  calc
    ∑ P : ℙ F (Fin k → F),
        (if P.submodule ≤ S then multisetOfCols G P else 0)
      = ∑ P : ℙ F (Fin k → F),
          (Finset.univ.filter fun i : ι ↦
            ∃ h : G.col i ≠ 0,
              Projectivization.mk F (G.col i) h = P ∧ P.submodule ≤ S).card := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        split_ifs with hPS
        · rw [multisetOfCols_def]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h, hm⟩ ↦ ⟨h, hm, hPS⟩, fun ⟨h, hm, _⟩ ↦ ⟨h, hm⟩⟩
        · symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ ⟨_, _, hmem⟩
          exact hPS hmem
    _ = ∑ P : ℙ F (Fin k → F),
          (Finset.univ.filter fun i : ι ↦
            (G.col i ≠ 0 ∧ G.col i ∈ S) ∧
              ∃ h : G.col i ≠ 0, Projectivization.mk F (G.col i) h = P).card := by
        refine Finset.sum_congr rfl fun P _ ↦ congrArg Finset.card ?_
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, rfl, hsub⟩
          exact ⟨⟨h, (hcol i h).mp hsub⟩, h, rfl⟩
        · rintro ⟨⟨h, hmem⟩, _, rfl⟩
          exact ⟨h, rfl, (hcol i h).mpr hmem⟩
    _ = (Finset.univ.filter fun i : ι ↦ G.col i ≠ 0 ∧ G.col i ∈ S).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · rintro ⟨P, h1, _, rfl⟩
            exact h1
          · rintro ⟨h, hmem⟩
            exact ⟨Projectivization.mk F (G.col i) h, ⟨h, hmem⟩, h, rfl⟩
        · intro P _ Q _ hPQ
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hP hQ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
          obtain ⟨_, _, rfl⟩ := hP
          obtain ⟨_, _, rfl⟩ := hQ
          exact hPQ rfl

private lemma evalSubspace_orthHyperplane_add_hammingNorm {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {k : ℕ} [Fintype (ℙ F (Fin k → F))] (G : Matrix (Fin k) ι F) (a : Fin k → F) :
    (multisetOfCols G).evalSubspace (orthHyperplane a) +
        (Finset.univ.filter fun i : ι ↦ G.col i = 0).card +
        hammingNorm (a ᵥ* G) =
      Fintype.card ι := by
  classical
  rw [evalSubspace_multisetOfCols]
  have hwt : hammingNorm (a ᵥ* G) =
      (Finset.univ.filter fun i : ι ↦ a ⬝ᵥ G.col i ≠ 0).card := by
    rw [hammingNorm]
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    simp [Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ a ⬝ᵥ G.col i = 0)
  have hsplit : (Finset.univ.filter fun i : ι ↦ a ⬝ᵥ G.col i = 0).card =
      (Finset.univ.filter fun i : ι ↦ G.col i ≠ 0 ∧ G.col i ∈ orthHyperplane a).card +
        (Finset.univ.filter fun i : ι ↦ G.col i = 0).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        mem_orthHyperplane]
      constructor
      · intro ha
        by_cases h0 : G.col i = 0
        · exact Or.inr h0
        · exact Or.inl ⟨h0, ha⟩
      · rintro (⟨_, ha⟩ | h0)
        · exact ha
        · simp [h0]
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.1 h2
  rw [hwt]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (by simpa [Finset.card_univ] using hpart)
  · convert hsplit.symm
  · convert rfl

/-- **Generator-matrix column multiset correspondence (forward direction)**: for any `k`-dimensional
linear code `C ≤ ι → F` (`k ≥ 2`) with Singleton defect `≤ s` and full-row-rank generator matrix
`G : Matrix (Fin k) ι F` having `z` zero columns, the column multiset `M_G = multisetOfCols G`
satisfies `M_G.card + z = Fintype.card ι`, is spanning, and satisfies
`M_G.evalSubspace H.submodule + z ≤ k + s - 1` for every hyperplane `H`. -/
theorem multisetOfCols_card_and_isSpanning_and_evalSubspace_le
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {k s : ℕ}
    [Fintype (ℙ F (Fin k → F))]
    {C : LinearCode F ι} (hk : 2 ≤ k) {G : Matrix (Fin k) ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hs : singletonDefect C ≤ s) :
    let z := (Finset.univ.filter fun i : ι ↦ G.col i = 0).card
    (multisetOfCols G).card + z = Fintype.card ι ∧
      (multisetOfCols G).IsSpanning ∧
      ∀ H : Projectivization.Subspace F (Fin k → F), IsProjectiveHyperplane H →
        (multisetOfCols G).evalSubspace H.submodule + z ≤ k + s - 1 := by
  classical
  intro z
  have hdim : Module.finrank F C = k := by
    have heq := (hG.encodingEquiv hli).finrank_eq.symm
    rwa [Module.finrank_fin_fun] at heq
  have hC : C ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  have henc : Function.Injective (fun a : Fin k → F ↦ a ᵥ* G) := by
    intro a b hab
    have hmap : (hG.encodingEquiv hli) a = (hG.encodingEquiv hli) b := by
      apply Subtype.ext
      simpa only [LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply] using hab
    exact (hG.encodingEquiv hli).injective hmap
  have hcard : (multisetOfCols G).card + z = Fintype.card ι := by
    rw [PointMultiset.card_def, evalSubspace_multisetOfCols]
    simp only [z]
    simpa [Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i : ι ↦ G.col i ≠ 0)
  have hhyp_sub : ∀ H : Submodule F (Fin k → F), Module.finrank F H + 1 = k →
      (multisetOfCols G).evalSubspace H < (multisetOfCols G).card ∧
        (multisetOfCols G).evalSubspace H + z ≤ k + s - 1 := by
    intro H hH
    obtain ⟨a, ha0, rfl⟩ := exists_orthHyperplane_eq hH
    have hxC : a ᵥ* G ∈ C := (LinearCode.isGeneratorMatrix_iff_forall.mp hG).2 a
    have hx0 : a ᵥ* G ≠ 0 := fun h0 ↦ ha0 (henc (by simpa only [Matrix.zero_vecMul] using h0))
    have hd_le : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm (a ᵥ* G) :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
    have hw_pos : 0 < hammingNorm (a ᵥ* G) := hammingNorm_pos_iff.mpr hx0
    have heq := evalSubspace_orthHyperplane_add_hammingNorm G a
    change (multisetOfCols G).evalSubspace (orthHyperplane a) + z + hammingNorm (a ᵥ* G) =
      Fintype.card ι at heq
    constructor <;> omega
  refine ⟨hcard, ?_, ?_⟩
  · rw [PointMultiset.isSpanning_iff]
    intro H hH
    rw [Module.finrank_fin_fun] at hH
    exact (hhyp_sub H hH).1
  · intro H hH
    have hH' := hH.finrank_submodule
    rw [Module.finrank_fin_fun] at hH'
    exact (hhyp_sub H.submodule hH').2

/-- When `C` has full length (`∀ i, ∃ c ∈ C, c i ≠ 0`) and `singletonDefect C = s`, the column
multiset `multisetOfCols G` is a spanning `(n, k + s - 1)`-multi-arc in `ℙ F (Fin k → F)`. -/
theorem isProjectiveMultiArc_multisetOfCols_of_fullLength
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {k s : ℕ}
    [Fintype (ℙ F (Fin k → F))]
    {C : LinearCode F ι} (hk : 2 ≤ k) {G : Matrix (Fin k) ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hfull : ∀ i : ι, ∃ c ∈ C, c i ≠ 0) (hs : singletonDefect C = s) :
    (multisetOfCols G).IsSpanning ∧
      IsProjectiveMultiArc (multisetOfCols G) (Fintype.card ι) (k + s - 1) := by
  have hz : (Finset.univ.filter fun i : ι ↦ G.col i = 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hcol0
    obtain ⟨c, hcC, hci⟩ := hfull i
    obtain ⟨a, rfl⟩ :=
      Matrix.mem_generatedBy_iff.mp ((LinearCode.isGeneratorMatrix_def C G).mp hG ▸ hcC)
    have hcol0' : ∀ r, G r i = 0 := fun r ↦ congrFun hcol0 r
    apply hci
    simp [Matrix.vecMul_apply, dotProduct, hcol0']
  obtain ⟨hcard, hspan, hH_le⟩ :=
    multisetOfCols_card_and_isSpanning_and_evalSubspace_le hk hG hli hs.le
  rw [hz, add_zero] at hcard
  have hH_le' : ∀ H : Projectivization.Subspace F (Fin k → F), IsProjectiveHyperplane H →
      (multisetOfCols G).evalSubspace H.submodule ≤ k + s - 1 := by
    intro H hH
    simpa only [hz, add_zero] using hH_le H hH
  have hdim : Module.finrank F C = k := by
    have heq := (hG.encodingEquiv hli).finrank_eq.symm
    rwa [Module.finrank_fin_fun] at heq
  have hC : C ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  have hC_sub : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hxC, hx0, hwt⟩ := by
    simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
      Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC_sub
  obtain ⟨a, ha_eq⟩ := Matrix.mem_generatedBy_iff.mp
    ((LinearCode.isGeneratorMatrix_def C G).mp hG ▸ hxC)
  have ha0 : a ≠ 0 := by
    intro h0
    apply hx0
    rw [← ha_eq, h0, Matrix.zero_vecMul]
  have hH₀_dim : Module.finrank F (orthHyperplane a) + 1 = k := finrank_orthHyperplane_add_one ha0
  have heq := evalSubspace_orthHyperplane_add_hammingNorm G a
  change (multisetOfCols G).evalSubspace (orthHyperplane a) +
      (Finset.univ.filter fun i : ι ↦ G.col i = 0).card + hammingNorm (a ᵥ* G) =
    Fintype.card ι at heq
  rw [hz, add_zero, ha_eq, hwt] at heq
  have hH₀_hyp : IsProjectiveHyperplane (orthHyperplane a).projectivization := by
    rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply, Module.finrank_fin_fun]
    exact hH₀_dim
  have hH₀_eval : (multisetOfCols G).evalSubspace (orthHyperplane a).projectivization.submodule =
      k + s - 1 := by
    rw [Subspace.submodule.apply_symm_apply]
    omega
  have hd_pos : 0 < (C : Set (ι → F)).hammingMinDist := by
    rw [← hwt]
    exact hammingNorm_pos_iff.mpr hx0
  refine ⟨hspan, ?_⟩
  rw [isProjectiveMultiArc_iff, Module.finrank_fin_fun]
  exact ⟨by omega, by omega, hcard, hH_le',
    ⟨(orthHyperplane a).projectivization, hH₀_hyp, hH₀_eval⟩⟩

/-- Every `(n, r)`-multi-arc `M` in `ℙ F (Fin k → F)` is spanning. -/
theorem isSpanning_of_isProjectiveMultiArc {F : Type*} [Field F] {k n r : ℕ}
    [Fintype (ℙ F (Fin k → F))] {M : TauCeti.PointMultiset F (Fin k → F)}
    (hM : IsProjectiveMultiArc M n r) :
    M.IsSpanning := by
  rw [PointMultiset.isSpanning_iff]
  intro H hH
  have hhyp : IsProjectiveHyperplane H.projectivization := by
    rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply]
    exact hH
  have hM' := isProjectiveMultiArc_iff.mp hM
  have hle := hM'.2.2.2.1 H.projectivization hhyp
  rw [Subspace.submodule.apply_symm_apply] at hle
  omega

/-- **Generator-matrix column multiset correspondence (converse direction)**: every
`(n, r)`-multi-arc `M` in `ℙ F (Fin k → F)` (`k ≥ 2`) induces via `M.toFinLinearCode` a
full-length linear `[n, k, n - r]_q` code `C_M ≤ Fin n → F` of Singleton defect
`singletonDefect C_M = r + 1 - k`. -/
theorem toFinLinearCode_of_isProjectiveMultiArc {F : Type*} [Field F] [DecidableEq F]
    {k n r : ℕ} [Fintype (ℙ F (Fin k → F))] {M : TauCeti.PointMultiset F (Fin k → F)}
    (hk : 2 ≤ k) (hM : IsProjectiveMultiArc M n r) :
    let C : LinearCode F (Fin n) :=
      reindex M.toFinLinearCode (finCongr (isProjectiveMultiArc_iff.mp hM).2.2.1.symm)
    (∀ i : Fin n, ∃ c ∈ C, c i ≠ 0) ∧
      Module.finrank F C = k ∧
      (C : Set (Fin n → F)).hammingMinDist = n - r ∧
      singletonDefect C = r + 1 - k := by
  intro C
  have hM' := isProjectiveMultiArc_iff.mp hM
  have hspan : M.IsSpanning := isSpanning_of_isProjectiveMultiArc hM
  let e1 : Fin M.card ≃ M.Coord := (Fintype.equivFinOfCardEq M.card_coord).symm
  have hC_eq : C = reindex M.toFinLinearCode (finCongr hM'.2.2.1.symm) := rfl
  have hfull : ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0 := by
    intro i
    let x : M.Coord := e1 (finCongr hM'.2.2.1.symm i)
    obtain ⟨c₀, hc₀, hcx⟩ := M.exists_apply_ne_zero_of_coord x
    refine ⟨(c₀ ∘ e1) ∘ finCongr hM'.2.2.1.symm, ?_, ?_⟩
    · rw [hC_eq, mem_reindex]
      refine ⟨c₀ ∘ e1, ?_, fun _ ↦ rfl⟩
      rw [PointMultiset.toFinLinearCode_def, mem_reindex]
      exact ⟨c₀, hc₀, fun _ ↦ rfl⟩
    · simpa [x] using hcx
  have hdim : Module.finrank F C = k := by
    rw [hC_eq, finrank_reindex, M.finrank_toFinLinearCode hspan]
  have hC_ne : C ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hC_sub : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
  have hd_ge : n - r ≤ (C : Set (Fin n → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_sub]
    intro c hc hc0
    rw [Submodule.mem_toAddSubgroup] at hc
    obtain ⟨c', hc', hcc'⟩ := (hC_eq ▸ mem_reindex).mp hc
    have hce : c = c' ∘ finCongr hM'.2.2.1.symm := funext fun j ↦ (hcc' j).symm
    have hc'0 : c' ≠ 0 := fun h0 ↦ hc0 (by rw [hce, h0]; rfl)
    have hall := (M.forall_le_hammingNorm_toFinLinearCode_iff hspan (n - r)).mpr (by
      intro H hH
      have hhyp : IsProjectiveHyperplane H.projectivization := by
        rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply, Module.finrank_fin_fun]
        exact hH
      have hle := hM'.2.2.2.1 H.projectivization hhyp
      rw [Subspace.submodule.apply_symm_apply] at hle
      omega)
    rw [hce, Equiv.hammingNorm_comp]
    exact hall c' hc' hc'0
  have hd_le : (C : Set (Fin n → F)).hammingMinDist ≤ n - r := by
    obtain ⟨H₀, hH₀, hH₀_eq⟩ := hM'.2.2.2.2
    have hH₀_dim := hH₀.finrank_submodule
    rw [Module.finrank_fin_fun] at hH₀_dim
    obtain ⟨a₀, ha₀, ha₀_eq⟩ := exists_orthHyperplane_eq hH₀_dim
    have hinj := M.isSpanning_iff_injective_evalLinearMap.mp hspan
    have hc₀_ne : M.evalLinearMap a₀ ≠ 0 :=
      fun h0 ↦ ha₀ (hinj (by simpa only [map_zero] using h0))
    have hc₀_wt : hammingNorm (M.evalLinearMap a₀) = n - r := by
      rw [M.hammingNorm_evalLinearMap a₀, hM'.2.2.1, ha₀_eq, hH₀_eq]
    let c : Fin n → F := (M.evalLinearMap a₀ ∘ e1) ∘ finCongr hM'.2.2.1.symm
    have hc_mem : c ∈ C := by
      rw [hC_eq, mem_reindex]
      refine ⟨M.evalLinearMap a₀ ∘ e1, ?_, fun _ ↦ rfl⟩
      rw [PointMultiset.toFinLinearCode_def, mem_reindex]
      exact ⟨M.evalLinearMap a₀, ⟨a₀, rfl⟩, fun _ ↦ rfl⟩
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hc₀_ne
      ext x
      have h1 := congrFun h0 ((finCongr hM'.2.2.1.symm).symm (e1.symm x))
      simpa [c] using h1
    have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hc_mem hc_ne
    have hwt_c : hammingNorm c = n - r := by
      change hammingNorm ((M.evalLinearMap a₀ ∘ e1) ∘ finCongr hM'.2.2.1.symm) = n - r
      rw [Equiv.hammingNorm_comp, Equiv.hammingNorm_comp]
      exact hc₀_wt
    omega
  have hd_eq : (C : Set (Fin n → F)).hammingMinDist = n - r := le_antisymm hd_le hd_ge
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC_ne
  rw [Fintype.card_fin, hdim, hd_eq] at hsum
  have hr_ge : k - 1 ≤ r := by
    have := hM'.1
    rwa [Module.finrank_fin_fun] at this
  have hr_lt : r < n := hM'.2.1
  have hk_ge : k ≤ r + 1 := by omega
  exact ⟨hfull, hdim, hd_eq, by omega⟩

end ProjectiveMultiArcCorrespondence

section PlanarBBMBound

/-- **Barlotti–Ball–Blokhuis–Mazzocca bound for linear codes of dimension `3`**:
over a finite field `F` of cardinality `q = Fintype.card F`, any `3`-dimensional linear code
`C ≤ ι → F` of Singleton defect `singletonDefect C ≤ s` with `0 < s < q - 2` and
`¬ ∃ e h, s + 2 = 2 ^ e ∧ q = 2 ^ h` satisfies `Fintype.card ι ≤ (s + 1) * (q + 1) - 1`. -/
theorem card_le_of_finrank_eq_three_of_not_exists_pow_two
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hdim : Module.finrank F C = 3)
    {s : ℕ} (hs_pos : 0 < s) (hs_lt : s < Fintype.card F - 2)
    (hδ : singletonDefect C ≤ s)
    (hnot : ¬ ∃ e h : ℕ, s + 2 = 2 ^ e ∧ Fintype.card F = 2 ^ h) :
    Fintype.card ι ≤ (s + 1) * (Fintype.card F + 1) - 1 := by
  have hq4 : 4 ≤ Fintype.card F := by omega
  by_cases hlt : singletonDefect C < s
  · have hbound := card_le_add_one_mul_add_finrank_sub_two (C := C) (by omega)
    rw [hdim] at hbound
    have h1 : (singletonDefect C + 1) * (Fintype.card F + 1) + 3 - 2 ≤
        s * (Fintype.card F + 1) + 1 := by
      have hm : (singletonDefect C + 1) * (Fintype.card F + 1) ≤ s * (Fintype.card F + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : s * (Fintype.card F + 1) + 1 ≤ (s + 1) * (Fintype.card F + 1) - 1 := by
      have hmul : (s + 1) * (Fintype.card F + 1) =
          s * (Fintype.card F + 1) + (Fintype.card F + 1) := by ring
      omega
    omega
  · have hδ_eq : singletonDefect C = s := by omega
    obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
    let e : Fin 3 ≃ Fin (Module.finrank F C) := finCongr hdim.symm
    let G3 : Matrix (Fin 3) ι F := G.submatrix e id
    have hG3 : C.IsGeneratorMatrix G3 := by
      rw [LinearCode.isGeneratorMatrix_def] at hG ⊢
      ext x
      rw [Matrix.mem_generatedBy_iff, ← hG, Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a ∘ e.symm, ?_⟩
        ext i
        simp only [G3, Matrix.vecMul_apply, dotProduct]
        rw [← Equiv.sum_comp e]
        simp
      · rintro ⟨a, rfl⟩
        refine ⟨a ∘ e, ?_⟩
        ext i
        simp only [G3, Matrix.vecMul_apply, dotProduct]
        rw [← Equiv.sum_comp e]
        simp
    have hli3 : LinearIndependent F G3.row := hli.comp e e.injective
    have : Finite (Fin 3 → F) := Module.finite_of_finite F
    let instProj : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite (ℙ F (Fin 3 → F))
    let z := (Finset.univ.filter fun i : ι ↦ G3.col i = 0).card
    by_cases hz : 0 < z
    · obtain ⟨hcard, hspan, hH_le⟩ :=
        multisetOfCols_card_and_isSpanning_and_evalSubspace_le (k := 3) (s := s) (by omega)
          hG3 hli3 hδ
      change (multisetOfCols G3).card + z = Fintype.card ι at hcard
      have hpos_card : 0 < (multisetOfCols G3).card := by
        have hH0 : Module.finrank F (orthHyperplane (![1, 0, 0] : Fin 3 → F)) + 1 =
            Module.finrank F (Fin 3 → F) := by
          rw [Module.finrank_fin_fun]
          exact finrank_orthHyperplane_add_one (fun h ↦ one_ne_zero (congrFun h 0))
        exact Nat.zero_lt_of_lt (hspan _ hH0)
      have hex_P : ∃ P : ℙ F (Fin 3 → F), 0 < multisetOfCols G3 P := by
        by_contra hnone
        push Not at hnone
        have hzero : (multisetOfCols G3).card = 0 := by
          rw [PointMultiset.card_eq_sum]
          exact Finset.sum_eq_zero fun P _ ↦ Nat.eq_zero_of_le_zero (hnone P)
        omega
      obtain ⟨P, hP_pos⟩ := hex_P
      have heval_P : (multisetOfCols G3).evalSubspace P.submodule = multisetOfCols G3 P := by
        classical
        rw [PointMultiset.evalSubspace_def, Finset.sum_eq_single P]
        · simp
        · intro Q _ hne
          have hnotP : ¬ Q.submodule ≤ P.submodule := fun hle ↦ hne <| submodule_injective <|
            Submodule.eq_of_le_of_finrank_eq hle
              (Q.finrank_submodule.trans P.finrank_submodule.symm)
          simp [hnotP]
        · intro hmem
          exact absurd (Finset.mem_univ P) hmem
      have hW : Module.finrank F P.submodule + 2 = Module.finrank F (Fin 3 → F) := by
        rw [P.finrank_submodule, Module.finrank_fin_fun]
      have hH_le' : ∀ H : Projectivization.Subspace F (Fin 3 → F), IsProjectiveHyperplane H →
          (multisetOfCols G3).evalSubspace H.submodule ≤ s + 2 - z := by
        intro H hH
        have h1 := hH_le H hH
        change (multisetOfCols G3).evalSubspace H.submodule + z ≤ 3 + s - 1 at h1
        omega
      have hz_le : z ≤ s + 2 := by
        have hH0 : Module.finrank F (orthHyperplane (![1, 0, 0] : Fin 3 → F)) + 1 = 3 :=
          finrank_orthHyperplane_add_one (fun h ↦ one_ne_zero (congrFun h 0))
        have hhyp : IsProjectiveHyperplane
            (orthHyperplane (![1, 0, 0] : Fin 3 → F)).projectivization := by
          rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply,
            Module.finrank_fin_fun]
          exact hH0
        have h1 := hH_le _ hhyp
        change (multisetOfCols G3).evalSubspace _ + z ≤ 3 + s - 1 at h1
        omega
      have hcount := card_add_card_mul_evalSubspace_le_of_forall_hyperplane_le
        (multisetOfCols G3) hH_le' hW
      rw [heval_P, Nat.card_eq_fintype_card] at hcount
      have hstep : (Fintype.card ι - z) + Fintype.card F ≤
          (Fintype.card F + 1) * (s + 2 - z) := by
        have h1 : Fintype.card ι - z + Fintype.card F * 1 ≤
            (multisetOfCols G3).card + Fintype.card F * multisetOfCols G3 P := by
          have : Fintype.card ι - z = (multisetOfCols G3).card := by omega
          rw [this]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hP_pos) _
        omega
      have hmul_z : (Fintype.card F + 1) * (s + 2 - z) + (Fintype.card F + 1) * z =
          (s + 1) * (Fintype.card F + 1) + Fintype.card F + 1 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hz_le]
        ring
      have hzi : z ≤ Fintype.card ι := by
        have := Finset.card_le_univ (Finset.univ.filter fun i : ι ↦ G3.col i = 0)
        simpa [z] using this
      have hadd : Fintype.card ι + Fintype.card F * z ≤
          (s + 1) * (Fintype.card F + 1) + 1 := by
        have hsub : Fintype.card ι - z + z = Fintype.card ι := Nat.sub_add_cancel hzi
        linarith
      have hqz : 4 ≤ Fintype.card F * z := by nlinarith
      omega
    · have hz0 : z = 0 := by omega
      have hfull : ∀ i : ι, ∃ c ∈ C, c i ≠ 0 := by
        intro i
        have hcol_ne : G3.col i ≠ 0 := by
          intro hcol0
          have hi : i ∈ Finset.univ.filter fun j : ι ↦ G3.col j = 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcol0⟩
          have hpos := Finset.card_pos.mpr ⟨i, hi⟩
          exact hz hpos
        obtain ⟨r, hr⟩ := Function.ne_iff.mp hcol_ne
        have hr' : G3 r i ≠ 0 := hr
        refine ⟨Pi.single r 1 ᵥ* G3, (LinearCode.isGeneratorMatrix_iff_forall.mp hG3).2 _, ?_⟩
        simp [Matrix.vecMul_apply, dotProduct, Pi.single_apply, hr']
      have harc := (isProjectiveMultiArc_multisetOfCols_of_fullLength (by omega : 2 ≤ 3)
        hG3 hli3 hfull hδ_eq).2
      rw [show (3 + s - 1) = s + 2 by omega] at harc
      have hnot' : ¬ ∃ e h : ℕ, s + 2 = 2 ^ e ∧ Nat.card F = 2 ^ h := by
        simpa [Nat.card_eq_fintype_card] using hnot
      have hbound := card_le_of_isProjectiveMultiArc_fin_three_of_not_exists_pow_two
        (by omega) (by rw [Nat.card_eq_fintype_card]; omega) hnot' harc
      rw [Nat.card_eq_fintype_card] at hbound
      simpa [show s + 2 - 1 = s + 1 by omega] using hbound

section Examples

private lemma fin4_ker_proj_three_props {F : Type*} [Field F] [DecidableEq F] :
    ∃ C : LinearCode F (Fin 4), Module.finrank F C = 3 ∧ singletonDefect C = 1 := by
  let C : LinearCode F (Fin 4) := LinearMap.ker (LinearMap.proj (3 : Fin 4))
  have hsurj : Function.Surjective (LinearMap.proj (3 : Fin 4) : (Fin 4 → F) →ₗ[F] F) :=
    fun y ↦ ⟨Pi.single 3 y, by simp⟩
  have hrange : LinearMap.range (LinearMap.proj (3 : Fin 4) : (Fin 4 → F) →ₗ[F] F) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (3 : Fin 4) : (Fin 4 → F) →ₗ[F] F)
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hdim_sum
  have hdim : Module.finrank F C = 3 := by
    change Module.finrank F (LinearMap.ker (LinearMap.proj (3 : Fin 4) :
      (Fin 4 → F) →ₗ[F] F)) = 3
    omega
  have hC : C ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hC_sub : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  have hd_ge : 1 ≤ (C : Set (Fin 4 → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_sub]
    intro x _ hx0
    exact hammingNorm_pos_iff.mpr hx0
  have he0_mem : (Pi.single (0 : Fin 4) (1 : F) : Fin 4 → F) ∈ C := by
    simp [C, LinearMap.mem_ker]
  have he0_ne : (Pi.single (0 : Fin 4) (1 : F) : Fin 4 → F) ≠ 0 := by
    intro h0
    have h0' := congrFun h0 (0 : Fin 4)
    simp at h0'
  have he0_wt : hammingNorm (Pi.single (0 : Fin 4) (1 : F) : Fin 4 → F) = 1 := by
    rw [hammingNorm, Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i <;> simp
  have hd_le : (C : Set (Fin 4 → F)).hammingMinDist ≤ 1 := by
    have := Set.hammingMinDist_le_hammingNorm C.zero_mem he0_mem he0_ne
    omega
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  rw [Fintype.card_fin, hdim, show (C : Set (Fin 4 → F)).hammingMinDist = 1 by omega] at hsum
  exact ⟨C, hdim, by omega⟩

-- Non-vacuity witness: `[4, 3, 1]_5` code of defect `1`.
example :
    ∃ (_ : Fact (Nat.Prime 5)) (C : LinearCode (ZMod 5) (Fin 4)),
      Module.finrank (ZMod 5) C = 3 ∧
      0 < 1 ∧ 1 < Fintype.card (ZMod 5) - 2 ∧
      singletonDefect C = 1 ∧
      (¬ ∃ e h : ℕ, 1 + 2 = 2 ^ e ∧ Fintype.card (ZMod 5) = 2 ^ h) ∧
      Fintype.card (Fin 4) ≤ (1 + 1) * (Fintype.card (ZMod 5) + 1) - 1 := by
  have inst5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨C, hdim, hδ⟩ := fin4_ker_proj_three_props (F := ZMod 5)
  have hnot : ¬ ∃ e h : ℕ, 1 + 2 = 2 ^ e ∧ Fintype.card (ZMod 5) = 2 ^ h := by
    rintro ⟨e, _, he, _⟩
    rcases Nat.lt_trichotomy e 2 with hlt2 | rfl | hgt2
    · interval_cases e <;> omega
    · omega
    · have : 4 ≤ 2 ^ e := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hgt2.le
      omega
  refine ⟨inst5, C, hdim, ?_⟩
  rw [ZMod.card 5, Fintype.card_fin]
  exact ⟨by omega, by omega, hδ, hnot, by omega⟩

-- Sharpness of `s > 0`: `[4, 3, 2]_3` single-parity-check MDS code.
example :
    let C := singleParityCheckCode (ZMod 3) (Fin 4)
    Module.finrank (ZMod 3) C = 3 ∧
      singletonDefect C = 0 ∧
      ¬ (Fintype.card (Fin 4) ≤ (0 + 1) * (Fintype.card (ZMod 3) + 1) - 1) := by
  intro C
  have hmds : IsMDS C := isMDS_singleParityCheckCode (by simp)
  have hδ : singletonDefect C = 0 := singletonDefect_eq_zero_of_isMDS hmds
  have hd : (C : Set (Fin 4 → ZMod 3)).hammingMinDist = 2 :=
    hammingMinDist_singleParityCheckCode (by simp)
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hmds.ne_bot
  rw [Fintype.card_fin, hd, hδ] at hsum
  rw [ZMod.card 3, Fintype.card_fin]
  exact ⟨by omega, hδ, by omega⟩

-- Sharpness of `s < q - 2`: `[9, 3, 6]_3` code of defect `1`.
example :
    ∃ C : LinearCode (ZMod 3) (Fin 9),
      Module.finrank (ZMod 3) C = 3 ∧
      singletonDefect C = 1 ∧
      ¬ (Fintype.card (Fin 9) ≤ (1 + 1) * (Fintype.card (ZMod 3) + 1) - 1) := by
  obtain ⟨_, _, _, K, hK⟩ := exists_isMaximalProjectiveArc_zmod_three_one
  have : Finite (Fin 3 → ZMod 3) := Module.finite_of_finite (ZMod 3)
  let instProj : Fintype (ℙ (ZMod 3) (Fin 3 → ZMod 3)) :=
    Fintype.ofFinite (ℙ (ZMod 3) (Fin 3 → ZMod 3))
  have hK' : IsProjectiveArc K 9 3 := by
    simpa [isMaximalProjectiveArc_iff, Nat.card_zmod] using hK
  obtain ⟨_, hdim, _, hδ⟩ := toFinLinearCode_of_isProjectiveMultiArc (by omega : 2 ≤ 3)
    hK'.toIsProjectiveMultiArc
  refine ⟨_, hdim, hδ, ?_⟩
  rw [ZMod.card 3, Fintype.card_fin]
  omega

-- Sharpness of `¬ ∃ e h, s + 2 = 2 ^ e ∧ q = 2 ^ h`: `[28, 3, 24]_8` code of defect `2`.
example :
    ∃ C : LinearCode (GaloisField 2 3) (Fin 28),
      Module.finrank (GaloisField 2 3) C = 3 ∧
      (@singletonDefect (GaloisField 2 3) (Fin 28) _ (Classical.decEq _) _ C) = 2 ∧
      ¬ (Fintype.card (Fin 28) ≤ (2 + 1) * (Nat.card (GaloisField 2 3) + 1) - 1) := by
  classical
  obtain ⟨_, _, _, K, hK⟩ := exists_isMaximalProjectiveArc_char_two_sharpness
  have : Finite (Fin 3 → GaloisField 2 3) := Module.finite_of_finite (GaloisField 2 3)
  let instProj : Fintype (ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3)) :=
    Fintype.ofFinite (ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3))
  have hcard : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide)
  have hK' : IsProjectiveArc K 28 4 := by
    simpa [isMaximalProjectiveArc_iff, hcard] using hK
  obtain ⟨_, hdim, _, hδ⟩ := toFinLinearCode_of_isProjectiveMultiArc (by omega : 2 ≤ 3)
    hK'.toIsProjectiveMultiArc
  refine ⟨_, hdim, hδ, ?_⟩
  rw [hcard, Fintype.card_fin]
  omega

end Examples

end PlanarBBMBound

end PaperLib.InformationTheory.Coding
