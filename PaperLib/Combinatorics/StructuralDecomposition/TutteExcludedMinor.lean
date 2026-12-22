/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Data.List.TFAE

import PaperLib.Combinatorics.Graph.Bipartite
import PaperLib.Combinatorics.StructuralDecomposition.TutteProof
import PaperLib.Combinatorics.StructuralDecomposition.TutteRegularProof
import Mathlib.Tactic.TautoSet

/-!
# Field Obstructions, Binary Excluded Minor, and Tutte's Excluded-Minor Theorems

This module develops field-homomorphism representability transfer and field-characteristic
representability criteria for $U_{2,4}$, $F_7$, and $F_7^*$, isomorphic minors
(`Matroid.HasIsoMinor`), (under standard Lean axioms) non-graphicness of the bond matroids
$M^*(K_5)$
and
$M^*(K_{3,3})$, the **(under standard Lean axioms)** proof of Tutte's binary excluded-minor theorem
(`Matroid.isBinary_iff_not_hasIsoMinor_unif_two_four`), (under standard Lean axioms) base-case and
sharpness
witnesses, and Tutte's canonical excluded-minor `megatheorem`s for regular and graphic matroids
together with their `@[megatheorem_corollary]` consequences.

## Main declarations

- Field-characteristic obstructions: `IsRepresentableOver.of_ringHom`,
  `IsRegular.isRepresentableOver_universe`, `unif_two_four_isRepresentableOver_iff`,
  `fanoMatroid_isRepresentableOver_iff`, `fanoMatroid_isRepresentableOver_iff_ringChar`,
  `fanoMatroid_dual_isRepresentableOver_iff`, `not_isRegular_fanoMatroid_dual`,
  `not_isGraphic_unif_two_four`, `not_isCographic_unif_two_four_dual`.
- Isomorphic minors, necessity & (under standard Lean axioms) non-graphicness: `HasIsoMinor`,
  `IsGraphic.minor`,
  `IsCographic.minor`, `cycleMatroidK5`, `bondMatroidK5`, `cycleMatroidK33`, `bondMatroidK33`,
  `not_isGraphic_bondMatroidK5`, `not_isGraphic_bondMatroidK33`,
  `IsBinary.not_hasIsoMinor_unif_two_four`, `IsRegular.not_hasIsoMinor_excluded`,
  `IsGraphic.not_hasIsoMinor_excluded`, `unif_two_four_dual_isIso`.
- standard Lean axioms Tutte binary excluded-minor theorem:
  `isBinary_of_not_hasIsoMinor_unif_two_four`,
  `isBinary_iff_not_hasIsoMinor_unif_two_four`.
- Base cases (under standard Lean axioms) & sharpness witnesses: `freeOn_not_hasIsoMinor_excluded`,
  `cycleMatroid_completeGraph_fin4_not_hasIsoMinor_excluded`,
  `matroidR10_not_hasIsoMinor_regular_excluded`, `unif_two_four_not_isBinary_and_hasIsoMinor`,
  `fanoMatroid_isBinary_and_not_isRegular`, `fanoMatroid_dual_isBinary_and_not_isRegular`,
  `bondMatroidK5_isRegular_and_not_isGraphic`, `bondMatroidK33_isRegular_and_not_isGraphic`.
- Tutte regular & graphic excluded-minor `megatheorem`s / corollaries:
  `exists_isTotallyUnimodular_of_not_hasIsoMinor_excluded`, `isRegular_of_not_hasIsoMinor_excluded`,
  `isRegular_iff_not_hasIsoMinor_excluded`, `IsRegular.exists_isTotallyUnimodular_matrix`,
  `tfae_isRegular`, `isGraphic_of_not_hasIsoMinor_excluded`,
  `isGraphic_iff_not_hasIsoMinor_excluded`, `isCographic_iff_not_hasIsoMinor_excluded`.

## References

* Dillon Mayhew, Andrew Probert, *Supersolvable saturated matroids and chordal graphs*,
  arXiv:2301.03776 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule Matrix
open scoped Graph

namespace Matroid

/-! ### 1. Field-Homomorphism Transfer and Field-Characteristic Obstructions -/

section FieldCharacteristicObstructions

variable {α : Type*}

/-- Pushing a linear representation forward along any field homomorphism `φ : K →+* L` preserves
linear representability. -/
theorem IsRepresentableOver.of_ringHom {K L : Type*} [Field K] [Field L] {M : Matroid α}
    (φ : K →+* L) (hM : M.IsRepresentableOver K) : M.IsRepresentableOver L := by
  classical
  obtain ⟨v, hMv⟩ := hM
  let w : α → (M.E →₀ L) := fun a ↦ (v a).mapRange φ φ.map_zero
  refine IsRepresentableOver.of_vectorMatroid (v := w) (hMv.trans (ext_indep rfl fun I hIE ↦ ?_))
  rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  constructor
  · intro hli; refine linearIndependent_iff'.mpr fun s d hsum x₀ hx₀ ↦ ?_
    let S : Finset M.E := s.biUnion fun x ↦ (v x.val).support
    let B : Matrix S s K := Matrix.of fun r x ↦ v x.val r.val
    have hB_inj : Injective B.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; ext x
      simpa [x.property] using linearIndependent_iff'.mp hli s
        (fun y ↦ if hy : y ∈ s then c ⟨y, hy⟩ else 0) (by
          ext r; by_cases hr : r ∈ S
          · have hcr := congr_fun hc ⟨r, hr⟩
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
              Pi.zero_apply] at hcr
            rw [sum_apply, FunLike.coe_zero, Pi.zero_apply, ← hcr]
            exact (Finset.sum_attach s _).symm.trans (Finset.sum_congr rfl fun y _ ↦ by
              simp [y.property, mul_comm])
          · rw [sum_apply, FunLike.coe_zero, Pi.zero_apply]
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            have hvr : v y.val r = 0 := Finsupp.notMem_support_iff.mp fun hsup ↦
              hr (Finset.mem_biUnion.mpr ⟨y, hy, hsup⟩)
            simp [hy, hvr]) x.val x.property
    obtain ⟨LC, hCB⟩ :=
      B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hB_inj)
    let C : Matrix s S K := Matrix.of fun x r ↦ LC (Pi.single r 1) x
    have hCB_mat : C * B = 1 := by
      ext x y
      have hlin : B.mulVecLin (Pi.single y 1) = ∑ r : S, B r y • Pi.single r (1 : K) := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
      have hmul : (C * B) x y = (LC (B.mulVecLin (Pi.single y 1))) x := by
        rw [hlin, map_sum, Finset.sum_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
      have hcb := LinearMap.ext_iff.mp hCB (Pi.single y 1)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcb
      rw [hmul, hcb, Pi.single_apply, Matrix.one_apply, eq_comm]
    have hCB_map : C.map φ * B.map φ = 1 := by
      ext x y; have hxy := congr_arg φ (congr_fun (congr_fun hCB_mat x) y)
      simp only [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, apply_ite φ, map_one,
        map_zero] at hxy
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] using hxy
    have hd_mul : (B.map φ) *ᵥ (fun x : s ↦ d x.val) = 0 := by
      ext r; have hr := Finsupp.ext_iff.mp hsum r.val
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        FunLike.coe_zero, Pi.zero_apply, w, Finsupp.mapRange_apply] at hr
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, B, Matrix.of_apply, Pi.zero_apply]
      rw [← hr, ← Finset.sum_attach s _]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h0 : (fun x : s ↦ d x.val) = 0 := by
      rw [← Matrix.one_mulVec (fun x : s ↦ d x.val), ← hCB_map, ← Matrix.mulVec_mulVec, hd_mul,
        Matrix.mulVec_zero]
    exact congr_fun h0 ⟨x₀, hx₀⟩
  · intro hli; refine linearIndependent_iff'.mpr fun s c hsum x₀ hx₀ ↦ ?_
    have hsum' : ∑ x ∈ s, φ (c x) • w x.val = 0 := by
      ext r; have hr := congr_arg φ (Finsupp.ext_iff.mp hsum r)
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        FunLike.coe_zero, Pi.zero_apply, map_sum, map_mul, map_zero] at hr
      simpa [w, sum_apply, Finsupp.mapRange_apply] using hr
    exact φ.injective (by
      rw [map_zero]; exact linearIndependent_iff'.mp hli s (fun x ↦ φ (c x)) hsum' x₀ hx₀)

/-- Every regular matroid is representable over every field `K : Type*` in any universe (lifting
from the prime subfield `ZMod (ringChar K)` or `ℚ`). -/
theorem IsRegular.isRepresentableOver_universe {M : Matroid α} (hM : M.IsRegular)
    (K : Type*) [Field K] : M.IsRepresentableOver K := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    exact (hM (ZMod (ringChar K))).of_ringHom (ZMod.castHom (dvd_refl _) K)
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact (hM ℚ).of_ringHom (Rat.castHom K)

/-- **Field-cardinality characterization of $U_{2,4}$**: for any field `K`, `unif 2 4` is linearly
representable over `K` if and only if `3 ≤ ENat.card K`. -/
theorem unif_two_four_isRepresentableOver_iff {K : Type*} [Field K] :
    (unif 2 4).IsRepresentableOver K ↔ 3 ≤ ENat.card K := by
  refine ⟨fun hrep ↦ by_contra fun hlt ↦ ?_, isRepresentableOver_unif_two_four_of_three_le_card⟩
  have hall : ∀ x : K, x = 0 ∨ x = 1 := fun x ↦ by_contra fun hnot ↦ by
    push Not at hnot
    have hinj : Injective (![0, 1, x] : Fin 3 → K) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    exact hlt (by simpa using ENat.card_le_card_of_injective hinj)
  have h2 : (2 : K) = 0 := (hall (2 : K)).elim id fun h ↦
    (one_ne_zero (add_eq_left.mp (by simpa [one_add_one_eq_two] using h : (1 : K) + 1 = 1))).elim
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  let φ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hsurj : Surjective φ := fun y ↦ (hall y).elim
    (fun hy ↦ ⟨0, (map_zero φ).trans hy.symm⟩) (fun hy ↦ ⟨1, (map_one φ).trans hy.symm⟩)
  exact not_isBinary_unif_two_four
    (hrep.of_ringHom (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).symm)

private lemma fanoMatroid_indep_of_ncard_le_two' {I : Set (Fin 7)} (hI : I.ncard ≤ 2) :
    fanoMatroid.Indep I := by
  classical
  have hne : ∀ i : Fin 7, fanoVec i ≠ 0 := fun i h0 ↦
    let ⟨j, hj⟩ := (by decide : ∀ x : Fin 7, ∃ j : Fin 3, fanoVec x j ≠ 0) i; hj (congr_fun h0 j)
  have hinj : Injective fanoVec := fun a b hab ↦
    (by decide : ∀ x y : Fin 7, (∀ j : Fin 3, fanoVec x j = fanoVec y j) → x = y) a b
      (fun j ↦ congr_fun hab j)
  change (vectorMatroid (ZMod 2) fanoVec Set.univ).Indep I
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  rcases le_or_gt I.ncard 1 with h1 | h2
  · rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact linearIndependent_empty_type
    · rw [Set.Subsingleton.eq_singleton_of_mem ((Set.ncard_le_one (Set.toFinite I)).mp h1) ha]
      exact LinearIndepOn.singleton (hne a)
  · obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp (by omega : I.ncard = 2)
    change LinearIndepOn (ZMod 2) fanoVec {a, b}
    rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hab)]
    refine ⟨LinearIndepOn.singleton (hne b), fun hmem ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
    · exact hne a (by simpa using hc.symm)
    · exact hab (hinj (by simpa using hc.symm))

private lemma fanoMatroid_isCircuit_triple' {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hsum : fanoVec a + fanoVec b + fanoVec c = 0) :
    fanoMatroid.IsCircuit ({a, b, c} : Set (Fin 7)) := by
  classical
  let C : Set (Fin 7) := {a, b, c}
  have hCcard : C.ncard = 3 := by rw [ncard_insert_of_notMem (by simp [hab, hac]), ncard_pair hbc]
  change fanoMatroid.IsCircuit C; rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨?_, fun e heC ↦ fanoMatroid_indep_of_ncard_le_two' (by
    have := ncard_insert_of_notMem (by simp : e ∉ C \ {e}) (Set.toFinite _)
    rw [insert_sdiff_singleton, insert_eq_of_mem heC, hCcard] at this; omega)⟩
  rw [dep_iff, fanoMatroid_ground, and_iff_left (subset_univ C)]
  change ¬ (vectorMatroid (ZMod 2) fanoVec Set.univ).Indep C
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ C)]
  intro hli
  let s : Finset C := {⟨a, by simp [C]⟩, ⟨b, by simp [C]⟩, ⟨c, by simp [C]⟩}
  have h0 : ∑ x ∈ s, (1 : ZMod 2) • fanoVec x.val = 0 := by
    simp only [s, one_smul]; rw [Finset.sum_insert (by simp [Subtype.ext_iff, hab, hac]),
      Finset.sum_insert (by simp [Subtype.ext_iff, hbc]), Finset.sum_singleton]
    simpa [add_assoc] using hsum
  exact one_ne_zero (linearIndependent_iff'.mp hli s (fun _ ↦ 1) h0 ⟨a, by simp [C]⟩ (by simp [s]))

private lemma field_circuit_triple_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : Fin 7 → V} (hv : fanoMatroid = vectorMatroid K v Set.univ)
    {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsum : fanoVec a + fanoVec b + fanoVec c = 0) :
    ∃ r s : K, r ≠ 0 ∧ s ≠ 0 ∧ v c = r • v a + s • v b := by
  have hdiff : ({a, b, c} : Set (Fin 7)) \ {c} = {a, b} := by
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxc⟩ ↦ hx.elim Or.inl fun h ↦ h.elim Or.inr fun hc ↦ (hxc hc).elim,
      fun hx ↦ ⟨hx.elim Or.inl (fun h ↦ Or.inr (Or.inl h)), hx.elim (· ▸ hac) (· ▸ hbc)⟩⟩
  have hcl : c ∈ (vectorMatroid K v Set.univ).closure ({a, b} : Set (Fin 7)) :=
    hdiff ▸ (hv ▸ fanoMatroid_isCircuit_triple' hab hac hbc hsum).mem_closure_sdiff_singleton_of_mem
      (by simp)
  rw [mem_vectorMatroid_closure_iff, inter_univ, image_pair] at hcl
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hcl.2
  have hnot_dep : ∀ {p q : Fin 7}, p ≠ q → ∀ t : K, v p ≠ t • v q := fun {p q} hpq t hEq ↦ by
    have hclq : p ∈ (vectorMatroid K v Set.univ).closure {q} := mem_vectorMatroid_closure_iff.mpr
      ⟨trivial, by
        rw [inter_univ, image_singleton, Submodule.mem_span_singleton]; exact ⟨t, hEq.symm⟩⟩
    have hind : (vectorMatroid K v Set.univ).Indep ({p, q} : Set (Fin 7)) :=
      hv ▸ fanoMatroid_indep_of_ncard_le_two' (by rw [ncard_pair hpq])
    have hqind : (vectorMatroid K v Set.univ).Indep {q} :=
      hind.subset (singleton_subset_iff.mpr (by simp))
    exact hpq (mem_singleton_iff.mp ((hqind.mem_closure_iff.mp hclq).resolve_left
      fun h ↦ h.not_indep (by simpa [pair_comm] using hind)))
  refine ⟨r, s, ?_, ?_, hrs.symm⟩
  · rintro rfl; rw [zero_smul, zero_add] at hrs; exact hnot_dep hbc.symm s hrs.symm
  · rintro rfl; rw [zero_smul, add_zero] at hrs; exact hnot_dep hac.symm r hrs.symm

/-- **Field-characteristic characterization of $F_7$**: for any field `K`, the Fano matroid $F_7$
is linearly representable over `K` if and only if `(2 : K) = 0`. -/
theorem fanoMatroid_isRepresentableOver_iff {K : Type*} [Field K] :
    fanoMatroid.IsRepresentableOver K ↔ (2 : K) = 0 := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · have hv' : fanoMatroid = vectorMatroid K v Set.univ := hv
    let e : Fin 3 ≃ ({0, 1, 2} : Set (Fin 7)) :=
      { toFun := fun | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩ | 2 => ⟨2, by simp⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by rcases hx with rfl | rfl | rfl <;> decide⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, hx⟩ ↦ by rcases hx with rfl | rfl | rfl <;> rfl }
    have h012_li : LinearIndependent K (fun i : Fin 3 ↦ v (e i).val) := by
      have hind : (vectorMatroid K v Set.univ).Indep ({0, 1, 2} : Set (Fin 7)) := by
        rw [← hv']; change (vectorMatroid (ZMod 2) fanoVec Set.univ).Indep _
        rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _), ← linearIndependent_equiv e]
        refine Fintype.linearIndependent_iff.mpr fun c hsum i ↦ ?_
        have hfv : ∀ j k : Fin 3, fanoVec (e j).val k = if j = k then 1 else 0 := by decide
        have hi := congr_fun hsum i; fin_cases i <;> simpa [Fin.sum_univ_three, hfv] using hi
      exact hind.2.comp e e.injective
    have hcoeff_eq : ∀ {x₀ x₁ x₂ y₀ y₁ y₂ : K},
        x₀ • v 0 + x₁ • v 1 + x₂ • v 2 = y₀ • v 0 + y₁ • v 1 + y₂ • v 2 →
        x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := fun {x₀ x₁ x₂ y₀ y₁ y₂} heq ↦ by
      have h := Fintype.linearIndependent_iff.mp h012_li
        (fun | 0 => x₀ - y₀ | 1 => x₁ - y₁ | 2 => x₂ - y₂) (by
          rw [Fin.sum_univ_three]; change (x₀ - y₀) • v 0 + (x₁ - y₁) • v 1 + (x₂ - y₂) • v 2 = 0
          simp only [sub_smul]; rw [← sub_eq_zero.mpr heq]; abel)
      exact ⟨sub_eq_zero.mp (h 0), sub_eq_zero.mp (h 1), sub_eq_zero.mp (h 2)⟩
    have htri : ∀ a b c : Fin 7,
        (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ i, fanoVec a i + fanoVec b i + fanoVec c i = 0) →
        ∃ r s : K, r ≠ 0 ∧ s ≠ 0 ∧ v c = r • v a + s • v b := fun _ _ _ h ↦
      field_circuit_triple_eq hv' h.1 h.2.1 h.2.2.1 (funext h.2.2.2)
    obtain ⟨a₁, b₁, _, _, hv3⟩ := htri 0 1 3 (by decide)
    obtain ⟨a₂, b₂, ha₂, _, hv4⟩ := htri 1 2 4 (by decide)
    obtain ⟨a₃, b₃, ha₃, hb₃, hv5⟩ := htri 0 2 5 (by decide)
    obtain ⟨c₁, d₁, _, _, hv6_1⟩ := htri 0 4 6 (by decide)
    obtain ⟨c₂, d₂, _, hd₂, hv6_2⟩ := htri 1 5 6 (by decide)
    obtain ⟨c₃, d₃, _, _, hv6_3⟩ := htri 2 3 6 (by decide)
    obtain ⟨e₁, e₂, he₁, _, hv5_rel⟩ := htri 3 4 5 (by decide)
    obtain ⟨h12_0, _, h12_2⟩ := hcoeff_eq (show c₁ • v 0 + (d₁ * a₂) • v 1 + (d₁ * b₂) • v 2 =
        (d₂ * a₃) • v 0 + c₂ • v 1 + (d₂ * b₃) • v 2 by
      have h6 := hv6_1.symm.trans hv6_2
      rw [hv4, hv5, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul] at h6
      rw [add_assoc, h6]; abel)
    obtain ⟨h13_0, h13_1, _⟩ := hcoeff_eq (show c₁ • v 0 + (d₁ * a₂) • v 1 + (d₁ * b₂) • v 2 =
        (d₃ * a₁) • v 0 + (d₃ * b₁) • v 1 + c₃ • v 2 by
      have h6 := hv6_1.symm.trans hv6_3
      rw [hv4, hv3, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul] at h6
      rw [add_assoc, h6]; abel)
    obtain ⟨h5_0, h5_1, h5_2⟩ := hcoeff_eq
      (show (e₁ * a₁) • v 0 + (e₁ * b₁ + e₂ * a₂) • v 1 + (e₂ * b₂) • v 2 =
          a₃ • v 0 + (0 : K) • v 1 + b₃ • v 2 by
        have h5 := hv5_rel.symm.trans hv5
        rw [hv3, hv4, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul] at h5
        rw [add_smul, zero_smul, add_zero, ← h5]; abel)
    have hrel1 : d₃ = e₁ * d₂ := (sub_eq_zero.mp ((mul_eq_zero.mp (show (e₁ * d₂ - d₃) * a₃ = 0 by
      linear_combination e₁ * (h12_0.symm.trans h13_0) + d₃ * h5_0)).resolve_right ha₃)).symm
    have hrel2 : e₂ * d₃ = -(e₁ * d₁) := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp
      (show (e₁ * d₁ + e₂ * d₃) * a₂ = 0 by
        linear_combination e₁ * h13_1 + d₃ * h5_1)).resolve_right ha₂)
    have hzero : (2 : K) * (d₂ * b₃) = 0 := (mul_eq_zero.mp (show e₁ * (2 * (d₂ * b₃)) = 0 by
      linear_combination -d₃ * h5_2 + b₂ * hrel2 - e₁ * h12_2 - b₃ * hrel1)).resolve_left he₁
    exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero hd₂ hb₃)
  · have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
    exact isBinary_fanoMatroid.of_ringHom (ZMod.castHom (dvd_refl 2) K)

/-- `ringChar` formulation of the field-characteristic criterion for $F_7$. -/
theorem fanoMatroid_isRepresentableOver_iff_ringChar {K : Type*} [Field K] :
    fanoMatroid.IsRepresentableOver K ↔ ringChar K = 2 := by
  rw [fanoMatroid_isRepresentableOver_iff]
  refine ⟨fun h2 ↦ ?_, fun hch ↦ by simpa [hch] using ringChar.Nat.cast_ringChar (R := K)⟩
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2; exact ringChar.eq K 2

/-- **Field-characteristic characterization of $F_7^*$**: `fanoMatroid✶` is representable over
`K` if and only if `(2 : K) = 0`. -/
theorem fanoMatroid_dual_isRepresentableOver_iff {K : Type*} [Field K] :
    fanoMatroid✶.IsRepresentableOver K ↔ (2 : K) = 0 :=
  isRepresentableOver_dual_iff.trans fanoMatroid_isRepresentableOver_iff

/-- The dual Fano matroid $F_7^*$ (`fanoMatroid✶`) is not regular. -/
theorem not_isRegular_fanoMatroid_dual : ¬ fanoMatroid✶.IsRegular := fun h ↦
  not_isRegular_fanoMatroid (isRegular_dual_iff.mp h)

/-- The four-point line $U_{2,4}$ (`unif 2 4`) is not graphic. -/
theorem not_isGraphic_unif_two_four : ¬ (unif 2 4).IsGraphic := fun h ↦
  not_isRegular_unif_two_four h.isRegular

/-- The dual four-point line $U_{2,4}^*$ (`(unif 2 4)✶`) is not cographic. -/
theorem not_isCographic_unif_two_four_dual : ¬ (unif 2 4)✶.IsCographic := fun h ↦
  not_isGraphic_unif_two_four (isCographic_dual_iff.mp h)

end FieldCharacteristicObstructions

/-! ### 2. Isomorphic Minors, Necessity, and standard Lean axioms Non-Graphicness of $M^*(K_5)$
and
$M^*(K_{3,3})$ -/

section IsomorphicMinors

variable {α β γ : Type*} {M : Matroid α} {N : Matroid β} {P : Matroid γ}

/-- A matroid `M` has `N` as an **isomorphic minor** (`M.HasIsoMinor N`) if some minor `M' ≤m M`
is isomorphic to `N`. -/
def HasIsoMinor (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso N

/-- Unfolded definition of `Matroid.HasIsoMinor`. -/
theorem hasIsoMinor_def (M : Matroid α) (N : Matroid β) :
    M.HasIsoMinor N ↔ ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso N := Iff.rfl

/-- Characterization of `Matroid.HasIsoMinor`. -/
@[simp] theorem hasIsoMinor_iff :
    M.HasIsoMinor N ↔ ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso N := Iff.rfl

/-- Reflexivity of `Matroid.HasIsoMinor`. -/
@[refl] theorem hasIsoMinor_refl (M : Matroid α) : M.HasIsoMinor M := ⟨M, .refl, isIso_refl M⟩

/-- Every ordinary minor `M' ≤m M` is an isomorphic minor of `M`. -/
theorem IsMinor.hasIsoMinor {M' : Matroid α} (h : M' ≤m M) : M.HasIsoMinor M' :=
  ⟨M', h, isIso_refl M'⟩

/-- Isomorphic matroids are isomorphic minors of each other. -/
theorem IsIso.hasIsoMinor (h : M.IsIso N) : M.HasIsoMinor N := ⟨M, IsMinor.refl, h⟩

private lemma Iso.exists_isMinor_isIso (e : M.Iso N) {M' : Matroid α} (hM' : M' ≤m M) :
    ∃ N' : Matroid β, N' ≤m N ∧ M'.IsIso N' := by
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hM'.exists_eq_contract_delete_disjoint
  let eC := e.contract hC
  have hD' : D ⊆ (M ／ C).E := by rw [contract_ground]; exact subset_sdiff.mpr ⟨hD, hCD.symm⟩
  exact ⟨N ／ e.image C ＼ eC.image D, contract_delete_isMinor _ _ _, ⟨eC.delete hD'⟩⟩

/-- Transitivity of `Matroid.HasIsoMinor`. -/
@[trans] theorem HasIsoMinor.trans (hMN : M.HasIsoMinor N) (hNP : N.HasIsoMinor P) :
    M.HasIsoMinor P := by
  obtain ⟨M₁, hM₁, ⟨e₁⟩⟩ := hMN; obtain ⟨N₁, hN₁, hIso⟩ := hNP
  obtain ⟨M₂, hM₂, hM₂N₁⟩ := e₁.symm.exists_isMinor_isIso hN₁
  exact ⟨M₂, hM₂.trans hM₁, hM₂N₁.symm.trans hIso⟩

/-- Bundled isomorphism invariance of `HasIsoMinor` on the left. -/
theorem Iso.hasIsoMinor_iff_left (e : M.Iso N) : M.HasIsoMinor P ↔ N.HasIsoMinor P :=
  ⟨fun h ↦ (IsIso.hasIsoMinor ⟨e.symm⟩).trans h, fun h ↦ (IsIso.hasIsoMinor ⟨e⟩).trans h⟩

/-- Propositional isomorphism invariance of `HasIsoMinor` on the left. -/
theorem IsIso.hasIsoMinor_iff_left (h : M.IsIso N) : M.HasIsoMinor P ↔ N.HasIsoMinor P :=
  let ⟨e⟩ := h; e.hasIsoMinor_iff_left

/-- Bundled isomorphism invariance of `HasIsoMinor` on the right. -/
theorem Iso.hasIsoMinor_iff_right (e : N.Iso P) : M.HasIsoMinor N ↔ M.HasIsoMinor P :=
  ⟨fun h ↦ h.trans (IsIso.hasIsoMinor ⟨e⟩), fun h ↦ h.trans (IsIso.hasIsoMinor ⟨e.symm⟩)⟩

/-- Propositional isomorphism invariance of `HasIsoMinor` on the right. -/
theorem IsIso.hasIsoMinor_iff_right (h : N.IsIso P) : M.HasIsoMinor N ↔ M.HasIsoMinor P :=
  let ⟨e⟩ := h; e.hasIsoMinor_iff_right

private lemma IsMinor.dual' {M' : Matroid α} (h : M' ≤m M) : M'✶ ≤m M✶ := by
  obtain ⟨C, D, -, -, hCD, rfl⟩ := h.exists_eq_contract_delete_disjoint
  rw [dual_contract_delete, ← contract_delete_comm _ hCD.symm]; exact contract_delete_isMinor _ _ _

/-- Duality preserves isomorphic minors. -/
theorem HasIsoMinor.dual (h : M.HasIsoMinor N) : M✶.HasIsoMinor N✶ :=
  let ⟨M', hM', ⟨e⟩⟩ := h; ⟨M'✶, hM'.dual', ⟨e.dual⟩⟩

/-- Duality invariance of `Matroid.HasIsoMinor`. -/
theorem hasIsoMinor_dual_iff : M✶.HasIsoMinor N✶ ↔ M.HasIsoMinor N :=
  ⟨fun h ↦ by simpa only [dual_dual] using h.dual, HasIsoMinor.dual⟩

/-- The four-point line `unif 2 4` is self-dual: `(unif 2 4)✶ = unif 2 4`. -/
theorem unif_two_four_dual_eq : (unif 2 4)✶ = unif 2 4 := by
  classical
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [dual_indep_iff_exists, unif_indep_iff]
  let toF (S : Set (Fin 4)) : Finset (Fin 4) := Finset.univ.filter (· ∈ S)
  have hmem : ∀ (S : Set (Fin 4)) (x : Fin 4), x ∈ toF S ↔ x ∈ S := fun S x ↦ by simp [toF]
  have hle2 : ∀ S : Set (Fin 4), S.encard ≤ (2 : ℕ) ↔ (toF S).card ≤ 2 := fun S ↦ by
    have hEq : S = (toF S : Set (Fin 4)) := by ext x; simp [hmem]
    conv_lhs => rw [hEq]
    rw [encard_coe_eq_coe_finsetCard]; exact Nat.cast_le (α := ℕ∞)
  rw [hle2]
  constructor
  · rintro ⟨B, hB, hdisj⟩
    have hB2 : (toF B).card = 2 := by
      have hle : (toF B).card ≤ 2 := (hle2 B).mp (unif_indep_iff.mp hB.indep)
      by_contra hlt
      obtain ⟨x, hx⟩ : (toF B)ᶜ.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
      have hxB : x ∉ B := by simpa [hmem] using hx
      have hind : (unif 2 4).Indep (insert x B) := unif_indep_iff.mpr ((hle2 _).mpr (by
        have hins : toF (insert x B) = insert x (toF B) := by ext y; simp [hmem]
        rw [hins, Finset.card_insert_of_notMem (by simpa [hmem] using hxB)]; omega))
      exact hxB (hB.eq_of_subset_indep hind (subset_insert x B) ▸ mem_insert x B)
    have hd : Disjoint (toF I) (toF B) := Finset.disjoint_left.mpr fun x h1 h2 ↦
      disjoint_left.mp hdisj ((hmem I x).mp h1) ((hmem B x).mp h2)
    have hu := Finset.card_union_of_disjoint hd
    have hle4 : (toF I ∪ toF B).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
    omega
  · intro hI2
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_compl, Fintype.card_fin]; omega : 2 ≤ (toF I)ᶜ.card)
    refine ⟨(s : Set (Fin 4)), isBase_iff_maximal_indep.mpr ⟨unif_indep_iff.mpr (by
      rw [encard_coe_eq_coe_finsetCard, hs_card]), fun J hJ hsJ x hxJ ↦ ?_⟩,
      disjoint_left.mpr fun x hxI hxs ↦ (Finset.mem_compl.mp (hs_sub hxs)) ((hmem I x).mpr hxI)⟩
    have hJ2 : (toF J).card ≤ 2 := (hle2 J).mp (unif_indep_iff.mp hJ)
    have heq : s = toF J :=
      Finset.eq_of_subset_of_card_le (fun y hy ↦ (hmem J y).mpr (hsJ hy)) (by omega)
    exact Finset.mem_coe.mpr (heq ▸ (hmem J x).mpr hxJ)

/-- The four-point line `unif 2 4` is isomorphic to its dual. -/
theorem unif_two_four_dual_isIso : (unif 2 4)✶.IsIso (unif 2 4) := by rw [unif_two_four_dual_eq]

/-- Linear representability over a division ring `K` is inherited by isomorphic minors. -/
theorem IsRepresentableOver.of_hasIsoMinor {K : Type*} [DivisionRing K]
    (hM : M.IsRepresentableOver K) (h : M.HasIsoMinor N) : N.IsRepresentableOver K :=
  let ⟨_, hM', hIso⟩ := h; hIso.isRepresentableOver_iff.mp (hM.minor hM')

/-- If `M` is representable over `K` and `N` is not, then `M` has no `N`-minor. -/
theorem IsRepresentableOver.not_hasIsoMinor {K : Type*} [DivisionRing K]
    (hM : M.IsRepresentableOver K) (hN : ¬ N.IsRepresentableOver K) : ¬ M.HasIsoMinor N :=
  fun h ↦ hN (hM.of_hasIsoMinor h)

/-- Being binary is inherited by isomorphic minors. -/
theorem IsBinary.of_hasIsoMinor (hM : M.IsBinary) (h : M.HasIsoMinor N) : N.IsBinary :=
  IsRepresentableOver.of_hasIsoMinor hM h

/-- Regularity is inherited by isomorphic minors. -/
theorem IsRegular.of_hasIsoMinor (hM : M.IsRegular) (h : M.HasIsoMinor N) : N.IsRegular :=
  let ⟨_, hM', hIso⟩ := h; hIso.isRegular_iff.mp (hM.minor hM')

/-- Deleting edges preserves graphicness of matroids. -/
theorem IsGraphic.delete (hM : M.IsGraphic) (D : Set α) : (M ＼ D).IsGraphic := by
  obtain ⟨G, rfl⟩ := hM; rw [← Graph.cycleMatroid_deleteEdges]; exact IsGraphic.of_cycleMatroid _

/-- Contracting edges preserves graphicness of matroids. -/
theorem IsGraphic.contract (hM : M.IsGraphic) (C : Set α) : (M ／ C).IsGraphic := by
  obtain ⟨G, rfl⟩ := hM; rw [← Graph.cycleMatroid_contractEdges]; exact IsGraphic.of_cycleMatroid _

/-- Minors of graphic matroids are graphic. -/
theorem IsGraphic.minor {M' : Matroid α} (hM' : M' ≤m M) (hM : M.IsGraphic) : M'.IsGraphic :=
  let ⟨C, D, hEq⟩ := hM'; hEq ▸ (hM.contract C).delete D

/-- Graphicness is inherited by isomorphic minors. -/
theorem IsGraphic.of_hasIsoMinor (hM : M.IsGraphic) (h : M.HasIsoMinor N) : N.IsGraphic :=
  let ⟨_, hM', hIso⟩ := h; hIso.isGraphic_iff.mp (hM.minor hM')

/-- Minors of cographic matroids are cographic. -/
theorem IsCographic.minor {M' : Matroid α} (hM' : M' ≤m M) (hM : M.IsCographic) :
    M'.IsCographic := (isCographic_def M').mpr (IsGraphic.minor hM'.dual' hM)

/-- Cographicness is inherited by isomorphic minors. -/
theorem IsCographic.of_hasIsoMinor (hM : M.IsCographic) (h : M.HasIsoMinor N) : N.IsCographic :=
  let ⟨_, hM', hIso⟩ := h; hIso.isCographic_iff.mp (hM.minor hM')

/-- Unconditional necessity of Tutte's binary excluded-minor criterion. -/
theorem IsBinary.not_hasIsoMinor_unif_two_four (hM : M.IsBinary) :
    ¬ M.HasIsoMinor (unif 2 4) := hM.not_hasIsoMinor not_isBinary_unif_two_four

/-- Unconditional necessity of Tutte's regular excluded-minor criterion. -/
theorem IsRegular.not_hasIsoMinor_excluded (hM : M.IsRegular) :
    ¬ M.HasIsoMinor (unif 2 4) ∧ ¬ M.HasIsoMinor fanoMatroid ∧ ¬ M.HasIsoMinor fanoMatroid✶ :=
  ⟨hM.isBinary.not_hasIsoMinor_unif_two_four,
    fun h ↦ not_isRegular_fanoMatroid (hM.of_hasIsoMinor h),
    fun h ↦ not_isRegular_fanoMatroid_dual (hM.of_hasIsoMinor h)⟩

/-! #### Bond Matroids $M^*(K_5)$ and $M^*(K_{3,3})$ and standard Lean axioms Non-Graphicness
-/

/-- The cycle matroid $M(K_5)$ of the complete graph $K_5$ on `Fin 5`. -/
noncomputable def cycleMatroidK5 : Matroid (Sym2 (Fin 5)) :=
  (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))).cycleMatroid

/-- The bond (cographic) matroid $M^*(K_5)$ of the complete graph $K_5$. -/
noncomputable def bondMatroidK5 : Matroid (Sym2 (Fin 5)) := cycleMatroidK5✶

/-- The cycle matroid $M(K_{3,3})$ of the complete bipartite graph $K_{3,3}$. -/
noncomputable def cycleMatroidK33 : Matroid (Sym2 (Fin 3 ⊕ Fin 3)) :=
  (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid

/-- The bond (cographic) matroid $M^*(K_{3,3})$ of the complete bipartite graph $K_{3,3}$. -/
noncomputable def bondMatroidK33 : Matroid (Sym2 (Fin 3 ⊕ Fin 3)) := cycleMatroidK33✶

/-- Definitional equation for `cycleMatroidK5`. -/
theorem cycleMatroidK5_def :
    cycleMatroidK5 = (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))).cycleMatroid := rfl

/-- Definitional equation for `bondMatroidK5`. -/
theorem bondMatroidK5_def : bondMatroidK5 = cycleMatroidK5✶ := rfl

/-- Definitional equation for `cycleMatroidK33`. -/
theorem cycleMatroidK33_def :
    cycleMatroidK33 =
      (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid := rfl

/-- Definitional equation for `bondMatroidK33`. -/
theorem bondMatroidK33_def : bondMatroidK33 = cycleMatroidK33✶ := rfl

/-- $M^*(K_5)$ is cographic. -/
theorem isCographic_bondMatroidK5 : bondMatroidK5.IsCographic := by
  rw [bondMatroidK5_def, cycleMatroidK5_def, ← Graph.bondMatroid_def]
  exact IsCographic.of_bondMatroid _

/-- $M^*(K_{3,3})$ is cographic. -/
theorem isCographic_bondMatroidK33 : bondMatroidK33.IsCographic := by
  rw [bondMatroidK33_def, cycleMatroidK33_def, ← Graph.bondMatroid_def]
  exact IsCographic.of_bondMatroid _

/-- $M^*(K_5)$ is regular. -/
theorem isRegular_bondMatroidK5 : bondMatroidK5.IsRegular := isCographic_bondMatroidK5.isRegular

/-- $M^*(K_{3,3})$ is regular. -/
theorem isRegular_bondMatroidK33 : bondMatroidK33.IsRegular := isCographic_bondMatroidK33.isRegular

private lemma not_isGraphic_of_forall_isCocircuit_ncard_ge {M : Matroid β} [M.Finite]
    (hne : M.E.Nonempty) (hloopless : ∀ e ∈ M.E, ¬ M.IsLoop e) {d : ℕ}
    (hcoc : ∀ K, M.IsCocircuit K → d ≤ K.ncard)
    (hlt : 2 * M.E.ncard < d * (M.rank + 1)) : ¬ M.IsGraphic := by
  classical
  rintro ⟨G, hG⟩
  let W : Set (β × Bool) := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  let H : Graph (β × Bool) β := G.induce W
  have hE1 : E(H) = E(G) := by
    ext e; simp only [H, Graph.edgeSet_induce, mem_ofPred_eq]
    refine ⟨fun ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem, fun he ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy, ⟨hxy.left_mem, e, he, hxy.inc_left⟩, ⟨hxy.right_mem, e, he, hxy.inc_right⟩⟩
  have hEH : E(H) = M.E := by rw [hE1, hG, Graph.cycleMatroid_ground]
  have hH_mat : H.cycleMatroid = M := by
    refine (ext_indep (by rw [Graph.cycleMatroid_ground, Graph.cycleMatroid_ground, hE1])
      fun I hIE ↦ ?_).trans hG.symm
    rw [Graph.cycleMatroid_ground, hE1] at hIE
    rw [Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff, hE1,
      and_iff_right hIE, and_iff_right hIE]
    have hle : H.restrict I ≤ G.restrict I :=
      Graph.restrict_mono_left (Graph.induce_le (X := W) fun _ h ↦ h.1) I
    refine ⟨fun hF ↦ Graph.isForest_def.mpr fun _ p hp ↦ ?_, fun hF ↦ hF.anti hle⟩
    have hpH : ∀ e, e ∈ p.edges → e ∈ E(H.restrict I) := fun e he ↦ by
      rw [Graph.edgeSet_restrict, hE1]; exact p.edges_subset_edgeSet he
    exact Graph.isForest_def.mp hF (p.transfer hle hpH)
      ((Graph.Walk.isCycle_transfer hle p hpH).mpr hp)
  have hEfin : Finite E(H) := by rw [hEH]; exact M.ground_finite.to_subtype
  have hWfin : W.Finite := by
    have : Finite M.E := M.ground_finite.to_subtype
    choose x y hxy using fun e : M.E ↦
      G.exists_isLink_of_mem_edgeSet (by rw [← Graph.cycleMatroid_ground, ← hG]; exact e.property)
    exact (finite_iUnion fun e : M.E ↦ (finite_singleton (y e)).insert (x e)).subset
      fun v ⟨_, e, heG, hv⟩ ↦ by
        have heM : e ∈ M.E := by rw [hG, Graph.cycleMatroid_ground]; exact heG
        exact mem_iUnion.mpr ⟨⟨e, heM⟩, by simpa using hv.eq_or_eq_of_isLink (hxy ⟨e, heM⟩)⟩
  have hVfin : Finite V(H) := hWfin.to_subtype; let _ : Fintype V(H) := hWfin.fintype
  have hVne : V(H).Nonempty := by
    obtain ⟨e, he⟩ := hne; obtain ⟨x, _, hxy⟩ := H.exists_isLink_of_mem_edgeSet (hEH ▸ he)
    exact ⟨x, hxy.left_mem⟩
  have hH_loopless : H.Loopless := ⟨fun e x hl ↦ hloopless e (hEH ▸ hl.edge_mem)
    (hH_mat ▸ Graph.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hl⟩)⟩
  have hdeg_ge : ∀ v : V(H), d ≤ H.degree v.val := fun v ↦ by
    obtain ⟨e, heG, w, hvw⟩ := v.property.2
    have hlink : H.IsLink e v.val w := ⟨hvw, v.property, ⟨hvw.right_mem, e, heG, hvw.inc_right⟩⟩
    have hvw_ne : v.val ≠ w := fun h ↦ hH_loopless.not_isLoopAt e v.val (h ▸ hlink)
    let S : Set β := H.incidenceSet v.val
    have hSE : S ⊆ M✶.E := fun f hf ↦ by rw [dual_ground, ← hEH]; exact hf.edge_mem
    have hdep : M✶.Dep S := by
      rw [dep_iff, and_iff_left hSE, ← hH_mat, ← Graph.bondMatroid_def, Graph.bondMatroid_indep_iff]
      rintro ⟨_, hreach⟩
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp ((hreach (x := v.val) (y := w)).mpr hlink.reachable)
      cases p with
      | nil => exact hvw_ne rfl
      | cons f hf _ => rw [Graph.deleteEdges_isLink] at hf; exact hf.2 hf.1.inc_left
    obtain ⟨K, hKS, hK⟩ := hdep.exists_isCircuit_subset
    rw [H.degree_eq_incidenceCount, Graph.incidenceCount_def]
    exact (hcoc K (isCocircuit_def.mpr hK)).trans (ncard_le_ncard hKS (M.ground_finite.subset hSE))
  have hcomp_pos : 1 ≤ H.componentCount := by
    rw [Graph.componentCount_eq_natCard_toSimpleGraph]
    have : Nonempty H.toSimpleGraph.ConnectedComponent :=
      ⟨H.toSimpleGraph.connectedComponentMk ⟨hVne.some, hVne.some_mem⟩⟩
    exact Nat.card_pos
  have hVge : M.rank + 1 ≤ V(H).ncard := by
    have h := H.cycleMatroid_rank_add_componentCount; rw [hH_mat] at h; omega
  have hsum : d * V(H).ncard ≤ 2 * M.E.ncard := by
    calc d * V(H).ncard = ∑ _v : V(H), d := by
          rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : V(H), H.degree v.val := Finset.sum_le_sum fun v _ ↦ hdeg_ge v
      _ = 2 * M.E.ncard := by rw [H.sum_degree_eq_two_mul_ncard_edgeSet, hEH]
  have hmul : d * (M.rank + 1) ≤ d * V(H).ncard := Nat.mul_le_mul_left d hVge
  omega

private lemma three_le_length_of_simple_isCycle {G : Graph α β} [G.Simple] {u : α}
    {p : G.Walk u u} (hp : p.IsCycle) : 3 ≤ p.length := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons e he r => cases r with
    | nil => exact (G.not_isLoopAt e u he).elim
    | cons f hf r' => cases r' with
      | nil =>
        exact (((Graph.Walk.cons_isCycle_iff e he _).mp hp).2
          (by simp [Graph.Simple.eq_of_isLink he hf.symm])).elim
      | cons _ _ _ => simp [Graph.Walk.length_cons]

private lemma ncard_edges_of_isCycle {G : Graph α β} {u : α} {p : G.Walk u u} (hp : p.IsCycle) :
    {e | e ∈ p.edges}.ncard = p.length := by
  classical
  rw [← p.length_edges, ← List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def p).mp hp.isTrail)]
  simpa using Set.ncard_coe_finset p.edges.toFinset

private lemma bondMatroid_ofSimpleGraph_rank {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected) :
    (Graph.ofSimpleGraph H).bondMatroid.rank + (Fintype.card V - 1) =
      E(Graph.ofSimpleGraph H).ncard := by
  classical
  let G := Graph.ofSimpleGraph H
  have hcomp : G.componentCount = 1 := by
    rw [Graph.componentCount_eq_natCard_toSimpleGraph]
    obtain ⟨v₀⟩ := hconn.nonempty
    have hv₀ : v₀ ∈ V(G) := by rw [Graph.vertexSet_ofSimpleGraph]; exact mem_univ v₀
    have : Unique G.toSimpleGraph.ConnectedComponent :=
      ⟨⟨G.toSimpleGraph.connectedComponentMk ⟨v₀, hv₀⟩⟩, fun C ↦ C.ind fun v ↦
        Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
          ((SimpleGraph.reachable_ofSimpleGraph_iff H v.val v₀).mpr (hconn v.val v₀))⟩
    exact Nat.card_unique
  have hrk : G.cycleMatroid.rank = Fintype.card V - 1 := by
    have h := G.cycleMatroid_rank_add_componentCount
    rw [Graph.vertexSet_ofSimpleGraph, ncard_univ, Nat.card_eq_fintype_card, hcomp] at h; omega
  have hd := G.cycleMatroid.rank_add_dual_rank
  rw [← Graph.bondMatroid_def, Graph.cycleMatroid_ground, hrk, add_comm] at hd; simpa [G] using hd

/-- **Under standard Lean axioms, non-graphicness of $M^*(K_5)$**: the bond matroid of $K_5$ is
not graphic. -/
theorem not_isGraphic_bondMatroidK5 : ¬ bondMatroidK5.IsGraphic := by
  classical
  let H : SimpleGraph (Fin 5) := SimpleGraph.completeGraph (Fin 5); let G := Graph.ofSimpleGraph H
  have hEcard : bondMatroidK5.E.ncard = 10 := by
    rw [bondMatroidK5_def, dual_ground, cycleMatroidK5_def, Graph.cycleMatroid_ground]
    have hset : E(G) = (Finset.univ.filter (fun e : Sym2 (Fin 5) ↦ ¬ e.IsDiag) : Set _) := by
      ext e; simp [G, H, Graph.edgeSet_ofSimpleGraph]
    change E(G).ncard = 10; rw [hset, ncard_coe_finset]; decide
  have hrk : bondMatroidK5.rank = 6 := by
    have h := bondMatroid_ofSimpleGraph_rank H SimpleGraph.connected_top
    rw [Graph.bondMatroid_def, ← cycleMatroidK5_def, ← bondMatroidK5_def,
      ← Graph.bondMatroid_ground (G := G), Graph.bondMatroid_def, ← cycleMatroidK5_def,
      ← bondMatroidK5_def, hEcard, Fintype.card_fin] at h; omega
  refine not_isGraphic_of_forall_isCocircuit_ncard_ge (d := 3)
    (nonempty_of_ncard_ne_zero (by omega)) (fun e he hl ↦ ?_) (fun K hK ↦ ?_) (by omega)
  · rw [bondMatroidK5_def, dual_isLoop_iff_isColoop, cycleMatroidK5_def,
      Graph.cycleMatroid_isColoop_iff] at hl
    rw [bondMatroidK5_def, dual_ground, cycleMatroidK5_def, Graph.cycleMatroid_ground] at he
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    have huv_ne : u ≠ v := fun h ↦ G.not_isLoopAt e u (h ▸ huv)
    obtain ⟨w, hwu, hwv⟩ := (by decide : ∀ u v : Fin 5, ∃ w, w ≠ u ∧ w ≠ v) u v
    have hvw : G.IsLink s(v, w) v w := (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, hwv.symm⟩
    have hwu' : G.IsLink s(w, u) w u := (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, hwu⟩
    have he_eq : e = s(u, v) := ((Graph.ofSimpleGraph_isLink ..).mp huv).1
    have hne : e ≠ s(v, w) ∧ e ≠ s(w, u) := by
      constructor <;> (rw [he_eq, ne_eq, Sym2.eq_iff]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> simp_all)
    let p : G.Walk u u := Graph.Walk.cons e huv (Graph.Walk.cons s(v, w) hvw hwu'.toWalk)
    exact hl.notMem_edges_of_isCycle (p := p) ((Graph.Walk.cons_isCycle_iff _ _ _).mpr
      ⟨(Graph.Walk.isPath_cons _ _ _).mpr ⟨hwu'.isPath_toWalk_iff.mpr hwu,
        by simp [huv_ne.symm, hwv.symm]⟩, by simp [hne.1, hne.2]⟩) (by simp [p])
  · rw [bondMatroidK5_def, isCocircuit_def, dual_dual, cycleMatroidK5_def,
      Graph.cycleMatroid_isCircuit_iff] at hK
    obtain ⟨_, _, p, hp, rfl⟩ := hK
    rw [ncard_edges_of_isCycle hp]; exact three_le_length_of_simple_isCycle hp

/-- **Under standard Lean axioms, non-graphicness of $M^*(K_{3,3})$**: the bond matroid of
$K_{3,3}$ is not graphic. -/
theorem not_isGraphic_bondMatroidK33 : ¬ bondMatroidK33.IsGraphic := by
  classical
  let H : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
  let G := Graph.ofSimpleGraph H
  have hEcard : bondMatroidK33.E.ncard = 9 := by
    rw [bondMatroidK33_def, dual_ground, cycleMatroidK33_def, Graph.cycleMatroid_ground]
    let P : Sym2 (Fin 3 ⊕ Fin 3) → Bool :=
      Sym2.lift ⟨fun x y ↦ decide (x.isLeft ≠ y.isLeft), fun _ _ ↦ by simp [ne_comm]⟩
    have hset : E(G) = (Finset.univ.filter (fun e ↦ P e = true) : Set _) := by
      ext e; induction e using Sym2.ind with | _ x y =>
        rcases x with _ | _ <;> rcases y with _ | _ <;> simp [G, H, P, Graph.edgeSet_ofSimpleGraph]
    change E(G).ncard = 9; rw [hset, ncard_coe_finset]; decide
  have hconn : H.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · exact (SimpleGraph.Adj.reachable (show H.Adj (Sum.inl i) (Sum.inr 0) by simp [H])).trans
        (SimpleGraph.Adj.reachable (show H.Adj (Sum.inr 0) (Sum.inl i') by simp [H]))
    · exact SimpleGraph.Adj.reachable (show H.Adj (Sum.inl i) (Sum.inr j') by simp [H])
    · exact SimpleGraph.Adj.reachable (show H.Adj (Sum.inr j) (Sum.inl i') by simp [H])
    · exact (SimpleGraph.Adj.reachable (show H.Adj (Sum.inr j) (Sum.inl 0) by simp [H])).trans
        (SimpleGraph.Adj.reachable (show H.Adj (Sum.inl 0) (Sum.inr j') by simp [H]))
  have hrk : bondMatroidK33.rank = 4 := by
    have h := bondMatroid_ofSimpleGraph_rank H hconn
    rw [Graph.bondMatroid_def, ← cycleMatroidK33_def, ← bondMatroidK33_def,
      ← Graph.bondMatroid_ground (G := G), Graph.bondMatroid_def, ← cycleMatroidK33_def,
      ← bondMatroidK33_def, hEcard, Fintype.card_sum, Fintype.card_fin] at h; omega
  have hbip : G.IsBipartite := Graph.IsBipartiteWith.isBipartite (A := range Sum.inl)
    (B := range Sum.inr) ⟨disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h),
      fun v _ ↦ by rcases v with _ | _ <;> simp, fun e x y hxy ↦ by
        obtain ⟨rfl, hadj⟩ := (Graph.ofSimpleGraph_isLink ..).mp hxy
        rcases x with _ | _ <;> rcases y with _ | _ <;> simp [H] at hadj ⊢⟩
  refine not_isGraphic_of_forall_isCocircuit_ncard_ge (d := 4)
    (nonempty_of_ncard_ne_zero (by omega)) (fun e he hl ↦ ?_) (fun K hK ↦ ?_) (by omega)
  · rw [bondMatroidK33_def, dual_isLoop_iff_isColoop, cycleMatroidK33_def,
      Graph.cycleMatroid_isColoop_iff] at hl
    rw [bondMatroidK33_def, dual_ground, cycleMatroidK33_def, Graph.cycleMatroid_ground] at he
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    have h4 : ∀ i j : Fin 3, ¬ G.IsBridge s(Sum.inl i, Sum.inr j) := fun i j hbr ↦ by
      obtain ⟨i', hi'⟩ := (by decide : ∀ i : Fin 3, ∃ i', i' ≠ i) i
      obtain ⟨j', hj'⟩ := (by decide : ∀ j : Fin 3, ∃ j', j' ≠ j) j
      let u₁ : Fin 3 ⊕ Fin 3 := Sum.inl i; let v₁ : Fin 3 ⊕ Fin 3 := Sum.inr j
      let u₂ : Fin 3 ⊕ Fin 3 := Sum.inl i'; let v₂ : Fin 3 ⊕ Fin 3 := Sum.inr j'
      have h1 : G.IsLink s(u₁, v₁) u₁ v₁ := by rw [Graph.ofSimpleGraph_isLink]; simp [H, u₁, v₁]
      have h2 : G.IsLink s(v₁, u₂) v₁ u₂ := by rw [Graph.ofSimpleGraph_isLink]; simp [H, v₁, u₂]
      have h3 : G.IsLink s(u₂, v₂) u₂ v₂ := by rw [Graph.ofSimpleGraph_isLink]; simp [H, u₂, v₂]
      have h4' : G.IsLink s(v₂, u₁) v₂ u₁ := by rw [Graph.ofSimpleGraph_isLink]; simp [H, v₂, u₁]
      let p : G.Walk u₁ u₁ :=
        Graph.Walk.cons _ h1 (Graph.Walk.cons _ h2 (Graph.Walk.cons _ h3 h4'.toWalk))
      exact hbr.notMem_edges_of_isCycle (p := p) ((Graph.Walk.cons_isCycle_iff _ _ _).mpr
        ⟨(Graph.Walk.isPath_cons _ _ _).mpr ⟨(Graph.Walk.isPath_cons _ _ _).mpr
          ⟨h4'.isPath_toWalk_iff.mpr (by simp [v₂, u₁]), by simp [u₂, v₂, u₁, hi']⟩,
          by simp [v₁, u₂, v₂, u₁, hj'.symm]⟩, by simp [u₁, v₁, u₂, v₂, hi'.symm, hj'.symm]⟩)
        (by simp [p, u₁, v₁])
    obtain ⟨rfl, hadj⟩ := (Graph.ofSimpleGraph_isLink ..).mp huv
    rcases u with i | j <;> rcases v with i' | j' <;>
      first | (simp [H] at hadj; done) | exact h4 i j' hl |
        (rw [Sym2.eq_swap] at hl; exact h4 i' j hl)
  · rw [bondMatroidK33_def, isCocircuit_def, dual_dual, cycleMatroidK33_def,
      Graph.cycleMatroid_isCircuit_iff] at hK
    obtain ⟨_, _, p, hp, rfl⟩ := hK; rw [ncard_edges_of_isCycle hp]
    have hge3 := three_le_length_of_simple_isCycle hp
    obtain ⟨k, hk⟩ := hbip.even_length_closed_walk p; omega

/-- Unconditional necessity of Tutte's graphic excluded-minor criterion: every finite graphic
matroid avoids $U_{2,4}$, $F_7$, $F_7^*$, $M^*(K_5)$, and $M^*(K_{3,3})$ as isomorphic minors. -/
theorem IsGraphic.not_hasIsoMinor_excluded [M.Finite] (hM : M.IsGraphic) :
    ¬ M.HasIsoMinor (unif 2 4) ∧ ¬ M.HasIsoMinor fanoMatroid ∧ ¬ M.HasIsoMinor fanoMatroid✶ ∧
      ¬ M.HasIsoMinor bondMatroidK5 ∧ ¬ M.HasIsoMinor bondMatroidK33 :=
  let ⟨hu, hf, hfd⟩ := hM.isRegular.not_hasIsoMinor_excluded
  ⟨hu, hf, hfd, fun h ↦ not_isGraphic_bondMatroidK5 (hM.of_hasIsoMinor h),
    fun h ↦ not_isGraphic_bondMatroidK33 (hM.of_hasIsoMinor h)⟩

/-! #### Proof (under standard Lean axioms) of Tutte's Binary Excluded-Minor Theorem -/

private lemma subset_of_odd_inter_isCocircuit_of_contract_isBinary {M : Matroid α} [M.Finite]
    (hcon : ∀ e ∈ M.E, (M ／ {e}).IsBinary) {C K : Set α}
    (hC : M.IsCircuit C) (hK : M.IsCocircuit K) (hodd : Odd (C ∩ K).ncard) : C ⊆ K := by
  intro e heC; by_contra heK
  have hne : (C ∩ K).Nonempty := nonempty_of_ncard_ne_zero (by rcases hodd with ⟨k, hk⟩; omega)
  obtain ⟨x, hxC, hxK⟩ := hne
  have hnt : C.Nontrivial := ⟨x, hxC, e, heC, fun h ↦ heK (h ▸ hxK)⟩
  have hC' : (M ／ {e}).IsCircuit (C \ {e}) := hC.contractElem_isCircuit hnt heC
  have hK' : (M ／ {e}).IsCocircuit K :=
    contract_isCocircuit_iff.mpr ⟨hK, disjoint_singleton_right.mpr heK⟩
  have : (M ／ {e}).Finite := ⟨M.ground_finite.sdiff⟩
  have hev := isBinary_iff_forall_isCircuit_isCocircuit_even.mp
    (hcon e (hC.subset_ground heC)) hC' hK'
  have hEq : (C \ {e}) ∩ K = C ∩ K := by
    ext a; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun h ↦ heK (h ▸ h2)⟩, h2⟩⟩
  rw [hEq] at hev
  exact (Nat.not_even_iff_odd.mpr hodd) hev

private lemma eq_of_odd_inter_isCocircuit_of_min {M : Matroid α} [M.Finite]
    (hcon : ∀ e ∈ M.E, (M ／ {e}).IsBinary) (hdel : ∀ e ∈ M.E, (M ＼ {e}).IsBinary)
    {C K : Set α} (hC : M.IsCircuit C) (hK : M.IsCocircuit K) (hodd : Odd (C ∩ K).ncard) :
    C = K := by
  refine Subset.antisymm (subset_of_odd_inter_isCocircuit_of_contract_isBinary hcon hC hK hodd) ?_
  have hcon_dual : ∀ e ∈ M✶.E, (M✶ ／ {e}).IsBinary := fun e he ↦ by
    have : (M ＼ {e}).Finite := ⟨M.ground_finite.sdiff⟩
    rw [← dual_delete]; exact isBinary_dual_iff.mpr (hdel e he)
  exact subset_of_odd_inter_isCocircuit_of_contract_isBinary hcon_dual hK.isCircuit hC.isCocircuit
    (by rwa [inter_comm])

private lemma compl_isCocircuit_indep_of_min {M : Matroid α} [M.Finite]
    (hdel : ∀ e ∈ M.E, (M ＼ {e}).IsBinary) {C : Set α}
    (hC : M.IsCircuit C) (hK : M.IsCocircuit C) (hodd : Odd C.ncard) : M.Indep (M.E \ C) := by
  by_contra hnot
  set H : Set α := M.E \ C
  obtain ⟨D, hDH, hD⟩ := (dep_iff.mpr ⟨hnot, sdiff_subset⟩ : M.Dep H).exists_isCircuit_subset
  obtain ⟨e, heD⟩ := hD.nonempty
  have heH : e ∈ H := hDH heD
  have heC : e ∉ C := heH.2
  have hecl : e ∈ M.closure (H \ {e}) :=
    M.closure_subset_closure (sdiff_subset_sdiff_left hDH)
      (hD.mem_closure_sdiff_singleton_of_mem heD)
  have hK' : (M ＼ {e}).IsCocircuit C := by
    rw [isCocircuit_iff_minimal_compl_nonspanning']
    have hKmin := isCocircuit_iff_minimal_compl_nonspanning.mp hK
    have hCE' : C ⊆ (M ＼ {e}).E := by
      rw [delete_ground]
      exact subset_sdiff.mpr ⟨hC.subset_ground, disjoint_singleton_right.mpr heC⟩
    refine ⟨⟨fun hsp ↦ hKmin.1 ?_, hCE'⟩, fun X ⟨hXsp, hXE⟩ hXC ↦ ?_⟩
    · rw [spanning_iff_closure_eq sdiff_subset, delete_ground, delete_closure_eq] at hsp
      have hsub : M.E \ {e} ⊆ M.closure (H \ {e}) := by
        have h1 : ((M.E \ {e}) \ C) \ {e} = H \ {e} := by
          ext a; simp only [H, mem_sdiff, mem_singleton_iff]; tauto
        rw [h1] at hsp
        rw [← hsp]; exact sdiff_subset
      rw [spanning_iff_closure_eq sdiff_subset]
      refine Subset.antisymm (M.closure_subset_ground _) fun x hx ↦ ?_
      by_cases hxe : x = e
      · exact hxe ▸ M.closure_subset_closure sdiff_subset hecl
      · exact M.closure_subset_closure sdiff_subset (hsub ⟨hx, hxe⟩)
    · refine hKmin.2 (fun hsp ↦ hXsp ?_) hXC
      have hHE : H \ {e} ⊆ (M.E \ {e}) \ X := fun a ⟨haH, hae⟩ ↦
        ⟨⟨haH.1, hae⟩, fun haX ↦ haH.2 (hXC haX)⟩
      have hcl_eq : M.closure ((M.E \ {e}) \ X) = M.E := by
        refine Subset.antisymm (M.closure_subset_ground _) ?_
        have hsub : M.E \ X ⊆ M.closure ((M.E \ {e}) \ X) := fun a ha ↦ by
          by_cases hae : a = e
          · exact hae ▸ M.closure_subset_closure hHE hecl
          · exact M.subset_closure _ (sdiff_subset.trans sdiff_subset) ⟨⟨ha.1, hae⟩, ha.2⟩
        calc M.E = M.closure (M.E \ X) := (spanning_iff_closure_eq sdiff_subset).mp hsp |>.symm
          _ ⊆ M.closure ((M.E \ {e}) \ X) := M.closure_subset_closure_of_subset_closure hsub
      have h2 : ((M.E \ {e}) \ X) \ {e} = (M.E \ {e}) \ X := by
        ext a; simp only [mem_sdiff, mem_singleton_iff]; tauto
      rw [spanning_iff_closure_eq sdiff_subset, delete_ground, delete_closure_eq, h2, hcl_eq]
  have hC' : (M ＼ {e}).IsCircuit C :=
    delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr heC⟩
  have : (M ＼ {e}).Finite := ⟨M.ground_finite.sdiff⟩
  have hev := isBinary_iff_forall_isCircuit_isCocircuit_even.mp (hdel e heH.1) hC' hK'
  rw [inter_self] at hev
  exact (Nat.not_even_iff_odd.mpr hodd) hev

private lemma isIso_unif_two_four_of_ncard_eq_four {M : Matroid α} [M.Finite]
    (hE4 : M.E.ncard = 4) (hind : ∀ I ⊆ M.E, M.Indep I ↔ I.ncard ≤ 2) : M.IsIso (unif 2 4) := by
  classical
  have : Finite M.E := M.ground_finite.to_subtype
  have hcard : Nat.card M.E = 4 := by rw [Nat.card_coe_set_eq]; exact hE4
  let e : M.E ≃ (unif 2 4).E :=
    (Finite.equivFinOfCardEq hcard).trans (Equiv.Set.univ (Fin 4)).symm
  refine ⟨⟨e, ext_indep ?_ fun I _ ↦ ?_⟩⟩
  · rw [mapEquiv_ground_eq, restrictSubtype_ground, restrictSubtype_ground,
      image_univ, range_eq_univ]
    exact e.surjective
  rw [mapEquiv_indep_iff, restrictSubtype_indep_iff, restrictSubtype_indep_iff, unif_indep_iff]
  have hsub : ((↑) '' (e.symm '' I) : Set α) ⊆ M.E := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  rw [hind _ hsub, ncard_image_of_injective _ Subtype.val_injective,
    ncard_image_of_injective _ e.symm.injective,
    ← (Set.toFinite ((↑) '' I : Set (Fin 4))).cast_ncard_eq,
    ncard_image_of_injective _ Subtype.val_injective]
  exact Nat.cast_le.symm

private lemma isBinary_of_not_hasIsoMinor_unif_two_four_aux (n : ℕ) :
    ∀ {α : Type*} {M : Matroid α} [M.Finite], M.E.ncard = n →
      ¬ M.HasIsoMinor (unif 2 4) → M.IsBinary := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α M _ hEn hu
    by_contra hnb
    have hminor_bin : ∀ {N : Matroid α}, N ≤m M → N.E.ncard < n → N.IsBinary :=
      fun {N} hNM hlt ↦ by
        have : N.Finite := ⟨M.ground_finite.subset hNM.subset⟩
        exact ih N.E.ncard hlt rfl fun h ↦ hu (hNM.hasIsoMinor.trans h)
    have hcon : ∀ e ∈ M.E, (M ／ {e}).IsBinary := fun e he ↦
      hminor_bin (by simpa using contract_delete_isMinor M {e} ∅) (by
        have h1 := ncard_insert_of_notMem (by simp : e ∉ M.E \ {e}) M.ground_finite.sdiff
        rw [insert_sdiff_singleton, insert_eq_of_mem he, hEn] at h1
        rw [contract_ground]; omega)
    have hdel : ∀ e ∈ M.E, (M ＼ {e}).IsBinary := fun e he ↦
      hminor_bin (by simpa using contract_delete_isMinor M ∅ {e}) (by
        have h1 := ncard_insert_of_notMem (by simp : e ∉ M.E \ {e}) M.ground_finite.sdiff
        rw [insert_sdiff_singleton, insert_eq_of_mem he, hEn] at h1
        rw [delete_ground]; omega)
    have hex := isBinary_iff_forall_isCircuit_isCocircuit_even.not.mp hnb
    push Not at hex
    obtain ⟨C, K, hC, hK, hnot_ev⟩ := hex
    have hodd0 : Odd (C ∩ K).ncard := hnot_ev
    have hCK : C = K := eq_of_odd_inter_isCocircuit_of_min hcon hdel hC hK hodd0
    subst hCK
    have hodd : Odd C.ncard := by simpa only [inter_self] using hodd0
    have hC3 : 3 ≤ C.ncard := by
      rcases hodd with ⟨k, hk⟩
      by_contra hlt
      have h1 : C.ncard = 1 := by omega
      obtain ⟨a, rfl⟩ := ncard_eq_one.mp h1
      exact hC.inter_isCocircuit_ne_singleton hK (e := a) (by simp)
    set H : Set α := M.E \ C
    have hHind : M.Indep H := compl_isCocircuit_indep_of_min hdel hC hK hodd
    have hHcoind : M✶.Indep H := by
      have hdel_d : ∀ e ∈ M✶.E, (M✶ ＼ {e}).IsBinary := fun e he ↦ by
        have : (M ／ {e}).Finite := ⟨M.ground_finite.sdiff⟩
        rw [← dual_contract]; exact isBinary_dual_iff.mpr (hcon e he)
      exact compl_isCocircuit_indep_of_min hdel_d hK.isCircuit hC.isCocircuit hodd
    have hCspan : M.Spanning C := by
      have := (coindep_iff_compl_spanning (sdiff_subset : H ⊆ M.E)).mp hHcoind
      rwa [sdiff_sdiff_cancel_left hC.subset_ground] at this
    have hKmin := isCocircuit_iff_minimal_compl_nonspanning.mp hK
    have hHx_base : ∀ x ∈ C, M.IsBase (insert x H) := fun x hxC ↦ by
      have hsp : M.Spanning (insert x H) := by
        have hEq : M.E \ (C \ {x}) = insert x H := by
          ext a; simp only [H, mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨haE, hnot⟩ ↦ by by_cases hax : a = x <;> tauto,
            fun h ↦ h.elim (fun hax ↦ ⟨hax ▸ hC.subset_ground hxC, by simp [hax]⟩)
              (fun ⟨haE, haC⟩ ↦ ⟨haE, fun ⟨h1, _⟩ ↦ haC h1⟩)⟩
        rw [← hEq]; by_contra hnot
        exact (sdiff_singleton_ssubset.mpr hxC).not_subset (hKmin.2 hnot sdiff_subset)
      have hxcl : x ∉ M.closure H := fun hcl ↦ hKmin.1 <| by
        rw [spanning_iff_closure_eq sdiff_subset]
        have := (spanning_iff_closure_eq (insert_subset (hC.subset_ground hxC) sdiff_subset)).mp hsp
        rwa [closure_insert_eq_of_mem_closure hcl] at this
      exact (hHind.insert_indep_iff.mpr
        (Or.inl ⟨hC.subset_ground hxC, hxcl⟩)).isBase_of_spanning hsp
    have hCx_base : ∀ x ∈ C, M.IsBase (C \ {x}) := fun x hxC ↦
      (hC.sdiff_singleton_indep hxC).isBase_of_spanning <| by
        rw [spanning_iff_closure_eq (sdiff_subset.trans hC.subset_ground),
          hC.closure_sdiff_singleton_eq x, hCspan.closure_eq]
    obtain ⟨x₀, hx₀C⟩ := hC.nonempty
    have hHcard_eq : H.ncard + 2 = C.ncard := by
      have h1 := (hHx_base x₀ hx₀C).encard_eq_encard_of_isBase (hCx_base x₀ hx₀C)
      rw [← (M.ground_finite.subset
            (insert_subset (hC.subset_ground hx₀C) sdiff_subset)).cast_ncard_eq,
        ← (M.ground_finite.subset (sdiff_subset.trans hC.subset_ground)).cast_ncard_eq] at h1
      have h2 := Nat.cast_injective h1
      rw [ncard_insert_of_notMem (by simp [hx₀C]) M.ground_finite.sdiff] at h2
      change H.ncard + 1 = (C \ {x₀}).ncard at h2
      have h3 := ncard_insert_of_notMem (by simp : x₀ ∉ C \ {x₀})
        (M.ground_finite.subset hC.subset_ground).sdiff
      rw [insert_sdiff_singleton, insert_eq_of_mem hx₀C] at h3
      omega
    have hH1 : 1 ≤ H.ncard := by omega
    obtain ⟨e, heH⟩ := nonempty_of_ncard_ne_zero (by omega : H.ncard ≠ 0)
    have hH_le_one : H.ncard ≤ 1 := by
      by_contra hH2
      set S : Set α := H \ {e}
      have hSne : S.Nonempty := nonempty_of_ncard_ne_zero (by
        have h1 := ncard_insert_of_notMem (by simp [S] : e ∉ S) M.ground_finite.sdiff.sdiff
        rw [insert_sdiff_singleton, insert_eq_of_mem heH] at h1; omega)
      set N : Matroid α := M ／ S
      have hNE : N.E = insert e C := by
        ext a; simp only [N, contract_ground, S, H, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨haE, hnot⟩ ↦ by by_cases haC : a ∈ C <;> tauto,
          fun h ↦ h.elim (fun hae ↦ ⟨hae ▸ heH.1, by simp [hae]⟩)
            (fun haC ↦ ⟨hC.subset_ground haC, fun ⟨⟨_, haC'⟩, _⟩ ↦ haC' haC⟩)⟩
      have hNbin : N.IsBinary := hminor_bin (by simpa using contract_delete_isMinor M S ∅) (by
        obtain ⟨s, hs⟩ := hSne
        have hss : N.E ⊂ M.E := ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦ by
          have hsN : s ∈ N.E := hEq ▸ hs.1.1
          rw [contract_ground] at hsN; exact hsN.2 hs⟩
        rw [← hEn]; exact ncard_lt_ncard hss M.ground_finite)
      have hSind : M.Indep S := hHind.subset sdiff_subset
      have hNbase : ∀ x ∈ C, N.IsBase ({e, x} : Set α) := fun x hxC ↦ by
        have hdisj : Disjoint ({e, x} : Set α) S := disjoint_left.mpr fun a ha haS ↦ by
          rcases ha with rfl | rfl
          · exact haS.2 rfl
          · exact haS.1.2 hxC
        have hunion : ({e, x} : Set α) ∪ S = insert x H := by
          ext a; simp only [S, mem_union, mem_insert_iff, mem_singleton_iff, mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (· ▸ Or.inr heH) Or.inl) (fun h2 ↦ Or.inr h2.1),
            fun h ↦ h.elim (fun hax ↦ Or.inl (Or.inr hax))
              (fun haH ↦ by by_cases hae : a = e <;> tauto)⟩
        have hind : N.Indep ({e, x} : Set α) :=
          hSind.contract_indep_iff.mpr ⟨hdisj, hunion ▸ (hHx_base x hxC).indep⟩
        have hsp : N.Spanning ({e, x} : Set α) := by
          rw [spanning_iff_closure_eq hind.subset_ground, contract_closure_eq, hunion,
            (hHx_base x hxC).closure_eq, contract_ground]
        exact hind.isBase_of_spanning hsp
      obtain ⟨v, hv⟩ := hNbin
      have hv_ne : v e ≠ 0 ∧ v x₀ ≠ 0 ∧ v e ≠ v x₀ := by
        have hind0 : (vectorMatroid (ZMod 2) v N.E).Indep ({e, x₀} : Set α) :=
          hv ▸ (hNbase x₀ hx₀C).indep
        have hex0 : e ≠ x₀ := fun h ↦ heH.2 (h ▸ hx₀C)
        have hli := (vectorMatroid_indep_iff.mp hind0).2
        have hne0 : ∀ a ∈ ({e, x₀} : Set α), v a ≠ 0 := fun a ha ↦
          hli.ne_zero (⟨a, ha⟩ : ({e, x₀} : Set α))
        refine ⟨hne0 e (by simp), hne0 x₀ (by simp), fun heq ↦ ?_⟩
        exact hex0 (Subtype.ext_iff.mp
          (hli.injective (a₁ := ⟨e, by simp⟩) (a₂ := ⟨x₀, by simp⟩) heq))
      have hv_dich : ∀ y ∈ C, v y = v x₀ ∨ v y = v e + v x₀ := fun y hyC ↦ by
        have hmem : y ∈ (vectorMatroid (ZMod 2) v N.E).closure ({e, x₀} : Set α) := by
          rw [← hv, (hNbase x₀ hx₀C).closure_eq, hNE]; exact Or.inr hyC
        rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left
          (hv ▸ (hNbase x₀ hx₀C).subset_ground), image_pair] at hmem
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem.2
        have hindy : (vectorMatroid (ZMod 2) v N.E).Indep ({e, y} : Set α) :=
          hv ▸ (hNbase y hyC).indep
        have hey : e ≠ y := fun h ↦ heH.2 (h ▸ hyC)
        have hliy := (vectorMatroid_indep_iff.mp hindy).2
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl <;>
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl
        · exact (hliy.ne_zero (⟨y, by simp⟩ : ({e, y} : Set α)) (by simpa using hab.symm)).elim
        · exact Or.inl (by simpa using hab.symm)
        · exact (hey (Subtype.ext_iff.mp (hliy.injective (a₁ := ⟨e, by simp⟩) (a₂ := ⟨y, by simp⟩)
            (by simpa using hab)))).elim
        · exact Or.inr (by simpa using hab.symm)
      set P₁ : Set α := {y ∈ C | v y = v x₀}
      set P₂ : Set α := {y ∈ C | v y = v e + v x₀}
      have hP_union : P₁ ∪ P₂ = C := by
        ext y; simp only [P₁, P₂, mem_union, mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hy ↦ (hv_dich y hy).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)⟩
      have hP_disj : Disjoint P₁ P₂ := disjoint_left.mpr fun y h1 h2 ↦
        hv_ne.1 (add_eq_right.mp (h2.2.symm.trans h1.2))
      have hP2_ne : P₂.Nonempty := by
        by_contra hP2e
        rw [Set.not_nonempty_iff_eq_empty] at hP2e
        have hecl : e ∈ (vectorMatroid (ZMod 2) v N.E).closure C := by
          rw [← hv, contract_closure_eq, show C ∪ S = M.E \ {e} by
            ext a; simp only [S, H, mem_union, mem_sdiff, mem_singleton_iff]
            exact ⟨fun h ↦ h.elim (fun haC ↦ ⟨hC.subset_ground haC, fun hae ↦ heH.2 (hae ▸ haC)⟩)
              (fun ⟨⟨haE, _⟩, hae⟩ ↦ ⟨haE, hae⟩),
              fun ⟨haE, hae⟩ ↦ by by_cases haC : a ∈ C <;> tauto⟩]
          have hclE : M.closure (M.E \ {e}) = M.E := by
            refine Subset.antisymm (M.closure_subset_ground _) ?_
            calc M.E = M.closure C := hCspan.closure_eq.symm
              _ ⊆ M.closure (M.E \ {e}) := M.closure_subset_closure
                  (subset_sdiff.mpr ⟨hC.subset_ground, disjoint_singleton_right.mpr heH.2⟩)
          rw [hclE]; exact ⟨heH.1, fun hs ↦ hs.2 rfl⟩
        rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left
          (by rw [hNE]; exact subset_insert e C)] at hecl
        have himg : v '' C ⊆ {v x₀} := by
          rintro _ ⟨y, hyC, rfl⟩
          have : y ∈ P₁ := by rw [← hP_union, hP2e, union_empty] at hyC; exact hyC
          exact this.2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.span_mono himg hecl.2)
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
        · exact hv_ne.1 (by simpa using hc.symm)
        · exact hv_ne.2.2 (by simpa using hc.symm)
      obtain ⟨y₀, hy₀P2⟩ := hP2_ne
      have hv_sum_ne : v e + v x₀ ≠ 0 := fun h0 ↦ hv_ne.2.2 <| by
        ext i; have hi := congr_arg (fun f : N.E →₀ ZMod 2 ↦ f i) h0
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_zero, Pi.zero_apply] at hi
        exact (by decide : ∀ u w : ZMod 2, u + w = 0 → u = w) _ _ hi
      have hclP1 : N.closure {x₀} = P₁ := by
        ext z; rw [hv, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left
          (singleton_subset_iff.mpr (by rw [hNE]; exact Or.inr hx₀C)), image_singleton,
          Submodule.mem_span_singleton]
        constructor
        · rintro ⟨hzNE, c, hc⟩
          have hzE : z ∈ insert e C := hNE ▸ hzNE
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
          · exfalso
            rcases hzE with hze | hzC
            · exact hv_ne.1 (by simpa [hze] using hc.symm)
            · rcases hv_dich z hzC with h1 | h2
              · exact hv_ne.2.1 (h1.symm.trans (by simpa using hc.symm))
              · exact hv_sum_ne (h2.symm.trans (by simpa using hc.symm))
          · rcases hzE with hze | hzC
            · exact (hv_ne.2.2 (by simpa [hze] using hc.symm)).elim
            · exact ⟨hzC, by simpa using hc.symm⟩
        · rintro ⟨hzC, hzv⟩
          exact ⟨by rw [hNE]; exact Or.inr hzC, 1, by simpa using hzv.symm⟩
      have hclP2 : N.closure {y₀} = P₂ := by
        ext z; rw [hv, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left
          (singleton_subset_iff.mpr (by rw [hNE]; exact Or.inr hy₀P2.1)), image_singleton,
          Submodule.mem_span_singleton]
        constructor
        · rintro ⟨hzNE, c, hc⟩
          have hzE : z ∈ insert e C := hNE ▸ hzNE
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
          · exfalso
            rcases hzE with hze | hzC
            · exact hv_ne.1 (by simpa [hze] using hc.symm)
            · rcases hv_dich z hzC with h1 | h2
              · exact hv_ne.2.1 (h1.symm.trans (by simpa using hc.symm))
              · exact hv_sum_ne (h2.symm.trans (by simpa using hc.symm))
          · rcases hzE with hze | hzC
            · exact (hv_ne.2.1 (by simpa [hze, hy₀P2.2] using hc)).elim
            · exact ⟨hzC, by simpa [hy₀P2.2] using hc.symm⟩
        · rintro ⟨hzC, hzv⟩
          exact ⟨by rw [hNE]; exact Or.inr hzC, 1, by simpa [hy₀P2.2] using hzv.symm⟩
      have hK1 : M.IsCocircuit (insert e P₂) := by
        have h1 := (hNbase x₀ hx₀C).compl_closure_sdiff_singleton_isCocircuit (by simp : e ∈ _)
        have hex0 : e ≠ x₀ := fun h ↦ heH.2 (h ▸ hx₀C)
        rw [show ({e, x₀} : Set α) \ {e} = {x₀} by
          ext a; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun h ↦ ⟨Or.inr h, h ▸ hex0.symm⟩⟩, hclP1] at h1
        have hEq : N.E \ P₁ = insert e P₂ := by
          rw [hNE, ← hP_union]; ext a; simp only [mem_sdiff, mem_insert_iff, mem_union]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun h3 ↦ Or.inr (h3.resolve_left h2),
            fun h ↦ h.elim (fun hae ↦ ⟨Or.inl hae, fun hP ↦ heH.2 (hae ▸ hP.1)⟩)
              (fun hP ↦ ⟨Or.inr (Or.inr hP), disjoint_right.mp hP_disj hP⟩)⟩
        exact (hEq ▸ h1).of_contract
      have hK2 : M.IsCocircuit (insert e P₁) := by
        have h1 := (hNbase y₀ hy₀P2.1).compl_closure_sdiff_singleton_isCocircuit (by simp : e ∈ _)
        have hey0 : e ≠ y₀ := fun h ↦ heH.2 (h ▸ hy₀P2.1)
        rw [show ({e, y₀} : Set α) \ {e} = {y₀} by
          ext a; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun h ↦ ⟨Or.inr h, h ▸ hey0.symm⟩⟩, hclP2] at h1
        have hEq : N.E \ P₂ = insert e P₁ := by
          rw [hNE, ← hP_union]; ext a; simp only [mem_sdiff, mem_insert_iff, mem_union]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun h3 ↦ Or.inr (h3.resolve_right h2),
            fun h ↦ h.elim (fun hae ↦ ⟨Or.inl hae, fun hP ↦ heH.2 (hae ▸ hP.1)⟩)
              (fun hP ↦ ⟨Or.inr (Or.inl hP), disjoint_left.mp hP_disj hP⟩)⟩
        exact (hEq ▸ h1).of_contract
      have hPsum : P₁.ncard + P₂.ncard = C.ncard := by
        rw [← ncard_union_eq hP_disj (M.ground_finite.subset (fun _ h ↦ hC.subset_ground h.1))
          (M.ground_finite.subset (fun _ h ↦ hC.subset_ground h.1)), hP_union]
      have hodd_or : Odd P₁.ncard ∨ Odd P₂.ncard := by
        rcases hodd with ⟨k, hk⟩
        by_cases h1 : Odd P₁.ncard
        · exact Or.inl h1
        · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp h1
          exact Or.inr ⟨k - m, by omega⟩
      rcases hodd_or with hodd1 | hodd2
      · have hEq := eq_of_odd_inter_isCocircuit_of_min hcon hdel hC hK2 (by
          have : C ∩ insert e P₁ = P₁ := by
            ext a; simp only [mem_inter_iff, mem_insert_iff]
            exact ⟨fun ⟨haC, h⟩ ↦ h.elim (fun hae ↦ (heH.2 (hae ▸ haC)).elim) id,
              fun h ↦ ⟨h.1, Or.inr h⟩⟩
          rwa [this])
        exact heH.2 (hEq ▸ mem_insert e P₁)
      · have hEq := eq_of_odd_inter_isCocircuit_of_min hcon hdel hC hK1 (by
          have : C ∩ insert e P₂ = P₂ := by
            ext a; simp only [mem_inter_iff, mem_insert_iff]
            exact ⟨fun ⟨haC, h⟩ ↦ h.elim (fun hae ↦ (heH.2 (hae ▸ haC)).elim) id,
              fun h ↦ ⟨h.1, Or.inr h⟩⟩
          rwa [this])
        exact heH.2 (hEq ▸ mem_insert e P₂)
    have hH_eq : H = {e} := Set.Subsingleton.eq_singleton_of_mem
      ((Set.ncard_le_one M.ground_finite.sdiff).mp hH_le_one) heH
    have hH1_eq : H.ncard = 1 := by omega
    have hCcard : C.ncard = 3 := by omega
    have hE4 : M.E.ncard = 4 := by
      have h1 := ncard_union_eq disjoint_sdiff_left M.ground_finite.sdiff
        (M.ground_finite.subset hC.subset_ground)
      rw [sdiff_union_of_subset hC.subset_ground] at h1
      change M.E.ncard = H.ncard + C.ncard at h1; omega
    have hind_iff : ∀ I ⊆ M.E, M.Indep I ↔ I.ncard ≤ 2 := fun I hIE ↦ by
      constructor
      · intro hI
        obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
        have hB2 : B.ncard = 2 := by
          have h1 := hB.encard_eq_encard_of_isBase (hHx_base x₀ hx₀C)
          rw [← (M.ground_finite.subset hB.subset_ground).cast_ncard_eq,
            ← (M.ground_finite.subset
              (insert_subset (hC.subset_ground hx₀C) sdiff_subset)).cast_ncard_eq] at h1
          have h2 := Nat.cast_injective h1
          rw [ncard_insert_of_notMem (by simp [hx₀C]) M.ground_finite.sdiff] at h2
          change B.ncard = H.ncard + 1 at h2; omega
        exact (ncard_le_ncard hIB (M.ground_finite.subset hB.subset_ground)).trans hB2.le
      · intro hI2
        by_cases heI : e ∈ I
        · by_cases hIe : I = {e}
          · exact hIe ▸ hH_eq ▸ hHind
          · obtain ⟨x, hxI, hxe⟩ : ∃ x ∈ I, x ≠ e := by
              by_contra hall; push Not at hall
              exact hIe (Subset.antisymm (fun a ha ↦ hall a ha) (singleton_subset_iff.mpr heI))
            have hxC : x ∈ C := by
              by_contra hxC'
              have hxH : x ∈ H := ⟨hIE hxI, hxC'⟩
              exact hxe (mem_singleton_iff.mp (hH_eq ▸ hxH))
            have hsub : I ⊆ insert x H := fun a haI ↦ by
              by_cases hae : a = e
              · exact Or.inr (hH_eq ▸ hae)
              · by_cases hax : a = x
                · exact Or.inl hax
                · exfalso
                  have h3 : ({e, x, a} : Set α).ncard = 3 := by
                    rw [ncard_insert_of_notMem (by simp [Ne.symm hxe, Ne.symm hae]),
                      ncard_pair (Ne.symm hax)]
                  have hle := ncard_le_ncard
                    (insert_subset heI (pair_subset hxI haI)) (M.ground_finite.subset hIE)
                  omega
            exact (hHx_base x hxC).indep.subset hsub
        · have hIC : I ⊆ C := fun a haI ↦ by
            by_contra haC
            have haH : a ∈ H := ⟨hIE haI, haC⟩
            exact heI ((mem_singleton_iff.mp (hH_eq ▸ haH)) ▸ haI)
          have hss : I ⊂ C := ssubset_iff_subset_ne.mpr ⟨hIC, fun hEq ↦ by rw [hEq] at hI2; omega⟩
          exact hC.ssubset_indep hss
    exact hu (isIso_unif_two_four_of_ncard_eq_four hE4 hind_iff).hasIsoMinor

/-- **Tutte's Excluded-Minor Theorem for Binary Matroids** (Tutte, 1958, Trans. AMS 88; proved in
standard Lean axioms): every finite matroid with no isomorphic $U_{2,4}$-minor is binary. -/
theorem isBinary_of_not_hasIsoMinor_unif_two_four {M : Matroid α} [M.Finite]
    (hu : ¬ M.HasIsoMinor (unif 2 4)) : M.IsBinary :=
  isBinary_of_not_hasIsoMinor_unif_two_four_aux M.E.ncard rfl hu

/-- **Tutte's Excluded-Minor Characterization of Binary Matroids** (under standard Lean axioms): a
finite matroid is
binary if and only if it has no isomorphic $U_{2,4}$-minor. -/
theorem isBinary_iff_not_hasIsoMinor_unif_two_four {M : Matroid α} [M.Finite] :
    M.IsBinary ↔ ¬ M.HasIsoMinor (unif 2 4) :=
  ⟨IsBinary.not_hasIsoMinor_unif_two_four, isBinary_of_not_hasIsoMinor_unif_two_four⟩

end IsomorphicMinors

/-! ### 3. Base Cases and Sharpness Witnesses (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- **Base case**: every finite free matroid `freeOn E` is graphic and avoids all five excluded
minors $U_{2,4}, F_7, F_7^*, M^*(K_5), M^*(K_{3,3})$. -/
theorem freeOn_not_hasIsoMinor_excluded {α : Type*} {E : Set α} (hE : E.Finite) :
    (freeOn E).IsGraphic ∧ ¬ (freeOn E).HasIsoMinor (unif 2 4) ∧
      ¬ (freeOn E).HasIsoMinor fanoMatroid ∧ ¬ (freeOn E).HasIsoMinor fanoMatroid✶ ∧
      ¬ (freeOn E).HasIsoMinor bondMatroidK5 ∧ ¬ (freeOn E).HasIsoMinor bondMatroidK33 :=
  have : (freeOn E).Finite := ⟨hE⟩
  ⟨isGraphic_freeOn E, (isGraphic_freeOn E).not_hasIsoMinor_excluded⟩

/-- **Base case**: the cycle matroid $M(K_4)$ is graphic and avoids all five excluded minors
$U_{2,4}, F_7, F_7^*, M^*(K_5), M^*(K_{3,3})$. -/
theorem cycleMatroid_completeGraph_fin4_not_hasIsoMinor_excluded :
    let M := (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid
    M.IsGraphic ∧ ¬ M.HasIsoMinor (unif 2 4) ∧ ¬ M.HasIsoMinor fanoMatroid ∧
      ¬ M.HasIsoMinor fanoMatroid✶ ∧ ¬ M.HasIsoMinor bondMatroidK5 ∧
      ¬ M.HasIsoMinor bondMatroidK33 := by
  intro M; have : M.Finite := ⟨Set.toFinite _⟩
  exact ⟨IsGraphic.of_cycleMatroid _, (IsGraphic.of_cycleMatroid _).not_hasIsoMinor_excluded⟩

/-- **Base case**: $R_{10}$ (`matroidR10`) is regular and avoids $U_{2,4}$, $F_7$, and $F_7^*$. -/
theorem matroidR10_not_hasIsoMinor_regular_excluded :
    matroidR10.IsRegular ∧ ¬ matroidR10.HasIsoMinor (unif 2 4) ∧
      ¬ matroidR10.HasIsoMinor fanoMatroid ∧ ¬ matroidR10.HasIsoMinor fanoMatroid✶ :=
  ⟨isRegular_matroidR10, isRegular_matroidR10.not_hasIsoMinor_excluded⟩

/-- **Sharpness witness**: $U_{2,4}$ has itself as a minor and fails binary/regular/graphic. -/
theorem unif_two_four_not_isBinary_and_hasIsoMinor :
    (unif 2 4).HasIsoMinor (unif 2 4) ∧ ¬ (unif 2 4).IsBinary ∧ ¬ (unif 2 4).IsRegular ∧
      ¬ (unif 2 4).IsGraphic :=
  ⟨hasIsoMinor_refl _, not_isBinary_unif_two_four, not_isRegular_unif_two_four,
    not_isGraphic_unif_two_four⟩

/-- **Sharpness witness**: $F_7$ is binary yet fails regularity and graphicness. -/
theorem fanoMatroid_isBinary_and_not_isRegular :
    fanoMatroid.IsBinary ∧ ¬ fanoMatroid.IsRegular ∧ ¬ fanoMatroid.IsGraphic :=
  ⟨isBinary_fanoMatroid, not_isRegular_fanoMatroid, fun h ↦ not_isRegular_fanoMatroid h.isRegular⟩

/-- **Sharpness witness**: $F_7^*$ is binary yet fails regularity and graphicness. -/
theorem fanoMatroid_dual_isBinary_and_not_isRegular :
    fanoMatroid✶.IsBinary ∧ ¬ fanoMatroid✶.IsRegular ∧ ¬ fanoMatroid✶.IsGraphic :=
  ⟨isBinary_fanoMatroid.dual, not_isRegular_fanoMatroid_dual,
    fun h ↦ not_isRegular_fanoMatroid_dual h.isRegular⟩

/-- **Sharpness witness**: $M^*(K_5)$ is regular yet fails graphicness. -/
theorem bondMatroidK5_isRegular_and_not_isGraphic :
    bondMatroidK5.IsRegular ∧ ¬ bondMatroidK5.IsGraphic :=
  ⟨isRegular_bondMatroidK5, not_isGraphic_bondMatroidK5⟩

/-- **Sharpness witness**: $M^*(K_{3,3})$ is regular yet fails graphicness. -/
theorem bondMatroidK33_isRegular_and_not_isGraphic :
    bondMatroidK33.IsRegular ∧ ¬ bondMatroidK33.IsGraphic :=
  ⟨isRegular_bondMatroidK33, not_isGraphic_bondMatroidK33⟩

end BaseCasesAndSharpness

/-! ### 4. Tutte's Regular and Graphic Excluded-Minor Theorems -/

section TutteExcludedMinorTheorems

universe u

/-- **Tutte's Homotopy / Excluded-Minor Theorem for Regular Matroids** (Tutte, 1958, Trans. AMS
88): every finite matroid avoiding $U_{2,4}$, $F_7$, and $F_7^*$ as isomorphic minors is
represented over `ℚ` by a totally unimodular integer matrix with finitely many rows. -/
theorem exists_isTotallyUnimodular_of_not_hasIsoMinor_excluded {α : Type u} {M : Matroid α}
    [M.Finite] (hu : ¬ M.HasIsoMinor (unif 2 4)) (hf : ¬ M.HasIsoMinor fanoMatroid)
    (hfd : ¬ M.HasIsoMinor fanoMatroid✶) :
    ∃ (m : ℕ) (A : Matrix (Fin m) α ℤ),
      A.IsTotallyUnimodular ∧ M = vectorMatroid ℚ (fun e i ↦ (A i e : ℚ)) M.E :=
  exists_isTotallyUnimodular_of_isBinary_not_fano
    (isBinary_of_not_hasIsoMinor_unif_two_four hu) hf hfd

/-- **Tutte's Excluded-Minor Theorem for Graphic Matroids** (Tutte, 1959, Trans. AMS 90): every
finite matroid avoiding $U_{2,4}$, $F_7$, $F_7^*$, $M^*(K_5)$, and $M^*(K_{3,3})$ as isomorphic
minors is graphic. -/
theorem isGraphic_of_not_hasIsoMinor_excluded {α : Type u} {M : Matroid α} [M.Finite]
    (hu : ¬ M.HasIsoMinor (unif 2 4)) (hf : ¬ M.HasIsoMinor fanoMatroid)
    (hfd : ¬ M.HasIsoMinor fanoMatroid✶) (hk5 : ¬ M.HasIsoMinor bondMatroidK5)
    (hk33 : ¬ M.HasIsoMinor bondMatroidK33) : M.IsGraphic :=
  isGraphic_of_not_hasIsoMinor_excluded_binary
    (isBinary_of_not_hasIsoMinor_unif_two_four hu) hf hfd hk5 hk33

/-- Every finite matroid avoiding $U_{2,4}$, $F_7$, and $F_7^*$ as isomorphic minors is regular. -/
theorem isRegular_of_not_hasIsoMinor_excluded {α : Type u} {M : Matroid α} [M.Finite]
    (hu : ¬ M.HasIsoMinor (unif 2 4)) (hf : ¬ M.HasIsoMinor fanoMatroid)
    (hfd : ¬ M.HasIsoMinor fanoMatroid✶) : M.IsRegular :=
  let ⟨_, _, hTU, hEq⟩ := exists_isTotallyUnimodular_of_not_hasIsoMinor_excluded hu hf hfd
  hEq ▸ isRegular_vectorMatroid_of_isTotallyUnimodular hTU M.E

/-- **Tutte's Excluded-Minor Characterization of Regular Matroids**: a finite matroid is regular
if and only if it avoids $U_{2,4}$, $F_7$, and $F_7^*$ as isomorphic minors. -/
theorem isRegular_iff_not_hasIsoMinor_excluded {α : Type u} {M : Matroid α} [M.Finite] :
    M.IsRegular ↔
      ¬ M.HasIsoMinor (unif 2 4) ∧ ¬ M.HasIsoMinor fanoMatroid ∧ ¬ M.HasIsoMinor fanoMatroid✶ :=
  ⟨IsRegular.not_hasIsoMinor_excluded,
    fun ⟨hu, hf, hfd⟩ ↦ isRegular_of_not_hasIsoMinor_excluded hu hf hfd⟩

/-- Every finite regular matroid admits a totally unimodular integer matrix representation over
`ℚ`. -/
theorem IsRegular.exists_isTotallyUnimodular_matrix {α : Type u} {M : Matroid α} [M.Finite]
    (hM : M.IsRegular) :
    ∃ (m : ℕ) (A : Matrix (Fin m) α ℤ),
      A.IsTotallyUnimodular ∧ M = vectorMatroid ℚ (fun e i ↦ (A i e : ℚ)) M.E :=
  let ⟨hu, hf, hfd⟩ := hM.not_hasIsoMinor_excluded
  exists_isTotallyUnimodular_of_not_hasIsoMinor_excluded hu hf hfd

/-- **Tutte's 4-Way Equivalence for Finite Regular Matroids**: regularity, total unimodularity over
`ℚ`, representability over `ZMod 2` and `ZMod 3`, and exclusion of $\{U_{2,4}, F_7, F_7^*\}$ are
all equivalent for any finite matroid. -/
theorem tfae_isRegular {α : Type u} {M : Matroid α} [M.Finite] :
    List.TFAE
      [ M.IsRegular,
        ∃ (m : ℕ) (A : Matrix (Fin m) α ℤ),
          A.IsTotallyUnimodular ∧ M = vectorMatroid ℚ (fun e i ↦ (A i e : ℚ)) M.E,
        M.IsBinary ∧ M.IsRepresentableOver (ZMod 3),
        ¬ M.HasIsoMinor (unif 2 4) ∧ ¬ M.HasIsoMinor fanoMatroid ∧
          ¬ M.HasIsoMinor fanoMatroid✶ ] := by
  tfae_have 1 → 3 := fun hM ↦ ⟨hM.isBinary, hM (ZMod 3)⟩
  tfae_have 3 → 4 := fun ⟨hbin, h3⟩ ↦
    ⟨hbin.not_hasIsoMinor_unif_two_four,
      h3.not_hasIsoMinor (fanoMatroid_isRepresentableOver_iff.not.mpr (by decide)),
      h3.not_hasIsoMinor (fanoMatroid_dual_isRepresentableOver_iff.not.mpr (by decide))⟩
  tfae_have 4 → 2 := fun ⟨hu, hf, hfd⟩ ↦
    exists_isTotallyUnimodular_of_not_hasIsoMinor_excluded hu hf hfd
  tfae_have 2 → 1 := fun ⟨_, _, hTU, hEq⟩ ↦
    hEq ▸ isRegular_vectorMatroid_of_isTotallyUnimodular hTU M.E
  tfae_finish

/-- **Tutte's Excluded-Minor Characterization of Graphic Matroids**: a finite matroid is graphic
if and only if it avoids $U_{2,4}$, $F_7$, $F_7^*$, $M^*(K_5)$, and $M^*(K_{3,3})$. -/
theorem isGraphic_iff_not_hasIsoMinor_excluded {α : Type u} {M : Matroid α} [M.Finite] :
    M.IsGraphic ↔
      ¬ M.HasIsoMinor (unif 2 4) ∧ ¬ M.HasIsoMinor fanoMatroid ∧ ¬ M.HasIsoMinor fanoMatroid✶ ∧
        ¬ M.HasIsoMinor bondMatroidK5 ∧ ¬ M.HasIsoMinor bondMatroidK33 :=
  ⟨IsGraphic.not_hasIsoMinor_excluded,
    fun ⟨hu, hf, hfd, hk5, hk33⟩ ↦ isGraphic_of_not_hasIsoMinor_excluded hu hf hfd hk5 hk33⟩

/-- **Tutte's Excluded-Minor Characterization of Cographic Matroids**: a finite matroid is
cographic if and only if it avoids $U_{2,4}$, $F_7$, $F_7^*$, $M(K_5)$, and $M(K_{3,3})$. -/
theorem isCographic_iff_not_hasIsoMinor_excluded {α : Type u} {M : Matroid α} [M.Finite] :
    M.IsCographic ↔
      ¬ M.HasIsoMinor (unif 2 4) ∧ ¬ M.HasIsoMinor fanoMatroid ∧ ¬ M.HasIsoMinor fanoMatroid✶ ∧
        ¬ M.HasIsoMinor cycleMatroidK5 ∧ ¬ M.HasIsoMinor cycleMatroidK33 := by
  rw [isCographic_def, isGraphic_iff_not_hasIsoMinor_excluded,
    ← unif_two_four_dual_isIso.hasIsoMinor_iff_right, hasIsoMinor_dual_iff,
    show M✶.HasIsoMinor fanoMatroid ↔ M.HasIsoMinor fanoMatroid✶ from by
      simpa only [dual_dual] using hasIsoMinor_dual_iff (M := M) (N := fanoMatroid✶),
    hasIsoMinor_dual_iff, bondMatroidK5_def, hasIsoMinor_dual_iff,
    bondMatroidK33_def, hasIsoMinor_dual_iff]
  tauto

end TutteExcludedMinorTheorems

end Matroid
