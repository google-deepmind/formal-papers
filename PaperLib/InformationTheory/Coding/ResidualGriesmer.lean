module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Reindex

import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Full-Length and Projective Linear Codes, General Residual Bounds, and Griesmer Parameters

Develops coding-theoretic foundations for optimal linear codes, binary self-orthogonal codes,
and Griesmer parameter representations:
1. Full-length and projective linear codes, Euclidean dual weight characterizations, and binary
   projectivity equivalence.
2. General residual code bound: dimension drop, division-free and ceiling-shifted residual weight
   bounds under `(q - 1) * w < q * d`, and full-length preservation.
3. Optimal block length functions `minLinearCodeLength`, `minSelfOrthogonalCodeLength`, and
   `griesmerSOBound`, with `sInf` APIs, Griesmer lower bounds, monotonicity, shortening, and
   full-length attainment.
4. Base-`q` Griesmer defect representation, Griesmer closure of minimum-weight residuals, periodic
   shifts, `q`-power divisibility via vanishing defect digits, and the binary `d - 2` shift.

## Main declarations

* `TauCeti.LinearCode.IsFullLength`, `TauCeti.LinearCode.IsProjective`,
  `TauCeti.LinearCode.isFullLength_iff_euclideanDual`,
  `TauCeti.LinearCode.isProjective_iff_euclideanDual`, `TauCeti.LinearCode.isProjective_binary_iff`,
  `TauCeti.LinearCode.isFullLength_residualCode_iff`.
* `TauCeti.finrank_residualCode_add_one_of_lt`,
  `TauCeti.card_mul_le_sub_one_mul_hammingNorm_add_of_mem_residualCode`,
  `TauCeti.add_ceilDiv_sub_le_hammingNorm_of_mem_residualCode`, `TauCeti.residualCode_bound`.
* `TauCeti.HasLinearCodeParams`, `TauCeti.HasSelfOrthogonalCodeParams`,
  `TauCeti.minLinearCodeLength`, `TauCeti.minSelfOrthogonalCodeLength`, `TauCeti.griesmerSOBound`,
  `TauCeti.griesmerBound_le_minLinearCodeLength`,
  `TauCeti.minLinearCodeLength_le_minSelfOrthogonalCodeLength`,
  `TauCeti.HasSelfOrthogonalCodeParams.shorten_step`,
  `TauCeti.minSelfOrthogonalCodeLength_succ_ge`, `TauCeti.isFullLength_of_minLinearCodeLength_eq`,
  `TauCeti.isFullLength_of_minSelfOrthogonalCodeLength_eq`.
* `TauCeti.qarySimplexLength`, `TauCeti.griesmerCeiling`, `TauCeti.griesmerDefectDigit`,
  `TauCeti.add_sum_griesmerDefectDigit_mul_pow`, `TauCeti.griesmerDefect_unique`,
  `TauCeti.griesmerBound_add_sum_griesmerDefectDigit`,
  `TauCeti.residualCode_griesmer_of_hammingNorm_eq`, `TauCeti.griesmerBound_add_mul_pow`,
  `TauCeti.pow_dvd_iff_griesmerDefectDigit_eq_zero`,
  `TauCeti.griesmerBound_two_eq_sub_two_add_three`.

## References

* Cunsheng Ding, Zhonghua Sun, Qianqian Yan, *The Support Designs of Several Families of Lifted
  Linear Codes*, arXiv:2407.15104 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

/-! ### Full-length and projective linear codes -/

section FullLengthProjective

namespace LinearCode

section Defs

variable {F ι : Type*} [Semiring F]

/-- A linear code `C : LinearCode F ι` has *full length* if no coordinate vanishes identically on
`C`. -/
def IsFullLength (C : LinearCode F ι) : Prop := ∀ i : ι, ∃ c ∈ C, c i ≠ 0

theorem isFullLength_def (C : LinearCode F ι) :
    C.IsFullLength = (∀ i : ι, ∃ c ∈ C, c i ≠ 0) := (rfl)

@[simp, grind =] theorem isFullLength_iff {C : LinearCode F ι} :
    C.IsFullLength ↔ ∀ i : ι, ∃ c ∈ C, c i ≠ 0 := Iff.rfl

/-- A linear code `C : LinearCode F ι` is *projective* if it has full length and no two distinct
coordinates are proportional across all codewords of `C`. -/
def IsProjective (C : LinearCode F ι) : Prop :=
  C.IsFullLength ∧ ∀ i j : ι, i ≠ j → ¬ ∃ a : F, ∀ c ∈ C, c i = a * c j

theorem isProjective_def (C : LinearCode F ι) :
    C.IsProjective =
      (C.IsFullLength ∧ ∀ i j : ι, i ≠ j → ¬ ∃ a : F, ∀ c ∈ C, c i = a * c j) := (rfl)

@[simp, grind =] theorem isProjective_iff {C : LinearCode F ι} :
    C.IsProjective ↔
      C.IsFullLength ∧ ∀ i j : ι, i ≠ j → ¬ ∃ a : F, ∀ c ∈ C, c i = a * c j := Iff.rfl

theorem IsProjective.isFullLength {C : LinearCode F ι} (h : C.IsProjective) : C.IsFullLength := h.1

theorem IsFullLength.mono {C D : LinearCode F ι} (hC : C.IsFullLength) (hCD : C ≤ D) :
    D.IsFullLength := fun i ↦ let ⟨c, hc, hci⟩ := hC i; ⟨c, hCD hc, hci⟩

theorem IsProjective.mono {C D : LinearCode F ι} (hC : C.IsProjective) (hCD : C ≤ D) :
    D.IsProjective :=
  ⟨hC.1.mono hCD, fun i j hij ⟨a, ha⟩ ↦ hC.2 i j hij ⟨a, fun c hc ↦ ha c (hCD hc)⟩⟩

end Defs

section FieldOps

variable {F ι κ : Type*} [Field F]

theorem isFullLength_top : (⊤ : LinearCode F ι).IsFullLength := fun i ↦ by
  classical exact ⟨Pi.single i (1 : F), Submodule.mem_top, by simp⟩

theorem isProjective_top : (⊤ : LinearCode F ι).IsProjective := by
  classical
  refine ⟨isFullLength_top, fun i j hij ⟨a, ha⟩ ↦ ?_⟩
  have h1 := ha (Pi.single i (1 : F)) Submodule.mem_top; simp [hij] at h1

theorem not_isFullLength_bot [Nonempty ι] : ¬ (⊥ : LinearCode F ι).IsFullLength := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rintro h; obtain ⟨c, hc, hci⟩ := h i₀
  rw [Submodule.mem_bot] at hc; exact hci (by simp [hc])

theorem not_isProjective_bot [Nonempty ι] : ¬ (⊥ : LinearCode F ι).IsProjective :=
  fun h ↦ not_isFullLength_bot h.1

theorem isFullLength_reindex_iff {C : LinearCode F ι} (e : κ ≃ ι) :
    (reindex C e).IsFullLength ↔ C.IsFullLength := by
  simp only [isFullLength_iff, mem_reindex]
  refine ⟨fun h i ↦ ?_, fun h j ↦
    ⟨_, ⟨_, (h (e j)).choose_spec.1, fun _ ↦ rfl⟩, (h (e j)).choose_spec.2⟩⟩
  obtain ⟨y, ⟨x, hx, hxy⟩, hyi⟩ := h (e.symm i)
  exact ⟨x, hx, by simpa [← hxy (e.symm i)] using hyi⟩

theorem isProjective_reindex_iff {C : LinearCode F ι} (e : κ ≃ ι) :
    (reindex C e).IsProjective ↔ C.IsProjective := by
  rw [isProjective_iff, isProjective_iff, isFullLength_reindex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ⟨a, ha⟩ ↦ ?_, fun h i j hij ⟨a, ha⟩ ↦
    h (e i) (e j) (e.injective.ne hij)
      ⟨a, fun x hx ↦ ha (fun k ↦ x (e k)) (mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩)⟩⟩
  refine h (e.symm i) (e.symm j) (e.symm.injective.ne hij) ⟨a, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_reindex.mp hy
  rw [← hxy (e.symm i), ← hxy (e.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ha x hx

/-- A binary linear code is projective iff no coordinate vanishes identically and any two
distinct coordinates are separated by some codeword. -/
theorem isProjective_binary_iff {C : LinearCode (ZMod 2) ι} :
    C.IsProjective ↔
      (∀ i : ι, ∃ c ∈ C, c i ≠ 0) ∧ ∀ i j : ι, i ≠ j → ∃ c ∈ C, c i ≠ c j := by
  rw [isProjective_iff, isFullLength_iff]
  refine and_congr_right fun hfull ↦ forall₃_congr fun i j hij ↦ ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne; push Not at hne; exact h ⟨1, fun c hc ↦ by simpa using hne c hc⟩
  · rintro ⟨c, hc, hcij⟩ ⟨a, ha⟩
    have ha_lt := ZMod.val_lt a; have ha_eq := ZMod.natCast_zmod_val a
    by_cases h0 : a.val = 0
    · obtain ⟨x, hx, hxi⟩ := hfull i
      have ha0 : a = 0 := by rw [← ha_eq, h0, Nat.cast_zero]
      exact hxi (by simpa [ha0] using ha x hx)
    · have ha1 : a = 1 := by
        have hv : a.val = 1 := by omega
        rw [← ha_eq, hv, Nat.cast_one]
      exact hcij (by simpa [ha1] using ha c hc)

/-- **Full-length preservation under residual codes**: `(residualCode C c).IsFullLength ↔
C.IsFullLength` for every `c ∈ C`. -/
theorem isFullLength_residualCode_iff {C : LinearCode F ι} {c : ι → F} (hc : c ∈ C) :
    (residualCode C c).IsFullLength ↔ C.IsFullLength := by
  simp only [isFullLength_iff, mem_residualCode]
  refine ⟨fun h i ↦ ?_, fun h j ↦ ⟨fun k : ↥(zeroCoords c) ↦ (h j.val).choose k.val,
    ⟨_, (h j.val).choose_spec.1, fun _ ↦ rfl⟩, (h j.val).choose_spec.2⟩⟩
  by_cases hci : c i = 0
  · obtain ⟨y, ⟨x, hx, hxy⟩, hyi⟩ := h ⟨i, mem_zeroCoords.mpr hci⟩
    exact ⟨x, hx, by simpa [← hxy ⟨i, mem_zeroCoords.mpr hci⟩] using hyi⟩
  · exact ⟨c, hc, hci⟩

end FieldOps

section DualCharacterization

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- A linear code has full length iff every nonzero dual codeword has weight at least `2`. -/
theorem isFullLength_iff_euclideanDual {C : LinearCode F ι} :
    C.IsFullLength ↔ ∀ y ∈ C.euclideanDual, y ≠ 0 → 2 ≤ hammingNorm y := by
  classical
  constructor
  · intro hfull y hy hy0; by_contra hlt
    have hpos := hammingNorm_pos_iff.mpr hy0
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : hammingNorm y = 1)
    have hyi : y i ≠ 0 := by
      simpa using (hi ▸ Finset.mem_singleton_self i : i ∈ Finset.univ.filter fun k ↦ y k ≠ 0)
    have hy0' : ∀ k, k ≠ i → y k = 0 := fun k hki ↦ by
      by_contra hyk
      have hm : k ∈ Finset.univ.filter (fun l ↦ y l ≠ 0) := by simp [hyk]
      rw [hi, Finset.mem_singleton] at hm; exact hki hm
    obtain ⟨c, hc, hci⟩ := hfull i
    have hsum : c ⬝ᵥ y = c i * y i :=
      Finset.sum_eq_single i (fun k _ hki ↦ by rw [hy0' k hki, mul_zero]) (by simp)
    exact mul_ne_zero hci hyi (hsum ▸ Submodule.mem_euclideanDual.mp hy c hc)
  · intro hdual i; by_contra hzero; push Not at hzero
    let y : ι → F := Pi.single i (1 : F)
    have hy_mem : y ∈ C.euclideanDual := Submodule.mem_euclideanDual.mpr fun c hc ↦
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k = i
        · subst hki; simp [hzero c hc]
        · simp [y, hki]
    have hy_ne : y ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [y] using congrFun h0 i)
    have hy_wt : hammingNorm y = 1 := by
      rw [hammingNorm, show (Finset.univ.filter fun k : ι ↦ y k ≠ 0) = {i} by
        ext k; simp [y, Pi.single_apply], Finset.card_singleton]
    have h2 := hdual y hy_mem hy_ne; omega

theorem isFullLength_iff_two_le_hammingMinDist_euclideanDual {C : LinearCode F ι}
    (hdual : C.euclideanDual ≠ ⊥) :
    C.IsFullLength ↔ 2 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  have hadd : C.euclideanDual.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hdual (Submodule.toAddSubgroup_injective h)
  rw [isFullLength_iff_euclideanDual]
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    (Set.le_hammingMinDist_iff_hammingNorm (E := C.euclideanDual.toAddSubgroup) hadd (d := 2)).symm

/-- A linear code is projective iff every nonzero dual codeword has Hamming weight at least `3`. -/
theorem isProjective_iff_euclideanDual {C : LinearCode F ι} :
    C.IsProjective ↔ ∀ y ∈ C.euclideanDual, y ≠ 0 → 3 ≤ hammingNorm y := by
  classical
  constructor
  · intro hproj y hy hy0
    have h2 := isFullLength_iff_euclideanDual.mp hproj.1 y hy hy0; by_contra hlt
    obtain ⟨i, j, hij, hflt⟩ := Finset.card_eq_two.mp (by omega : hammingNorm y = 2)
    have hyi : y i ≠ 0 := by
      simpa using (by rw [hflt]; simp : i ∈ Finset.univ.filter fun k ↦ y k ≠ 0)
    have hy0' : ∀ k, k ≠ i → k ≠ j → y k = 0 := fun k hki hkj ↦ by
      by_contra hyk
      have hm : k ∈ Finset.univ.filter (fun l ↦ y l ≠ 0) := by simp [hyk]
      rw [hflt, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hki hkj
    refine hproj.2 i j hij ⟨-(y i)⁻¹ * y j, fun c hc ↦ ?_⟩
    have hsum : c ⬝ᵥ y = c i * y i + c j * y j := by
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι))]
      · rw [Finset.sum_pair hij]
      · intro k _ hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hy0' k hk.1 hk.2, mul_zero]
    have hci : c i * y i = -(c j * y j) :=
      eq_neg_of_add_eq_zero_left (hsum ▸ Submodule.mem_euclideanDual.mp hy c hc)
    calc c i = (c i * y i) * (y i)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hyi, mul_one]
      _ = -(c j * y j) * (y i)⁻¹ := by rw [hci]
      _ = (-(y i)⁻¹ * y j) * c j := by ring
  · intro hdual
    refine ⟨isFullLength_iff_euclideanDual.mpr fun y hy hy0 ↦
      le_trans (by decide : 2 ≤ 3) (hdual y hy hy0), fun i j hij ⟨a, ha⟩ ↦ ?_⟩
    let y : ι → F := Pi.single i (1 : F) - Pi.single j a
    have hy_mem : y ∈ C.euclideanDual := Submodule.mem_euclideanDual.mpr fun c hc ↦ by
      have hsub : c ⬝ᵥ y = c i * 1 + c j * (-a) := by
        rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι))]
        · rw [Finset.sum_pair hij]; simp [y, hij, hij.symm]
        · intro k _ hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [y, hk.1, hk.2]
      rw [hsub, ha c hc]; ring
    have hy_ne : y ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : F) ≠ 0) (by simpa [y, hij] using congrFun h0 i)
    have hy_wt : hammingNorm y ≤ 2 := by
      rw [hammingNorm, ← Finset.card_pair hij]; refine Finset.card_le_card fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_insert, Finset.mem_singleton]; by_contra hnot; rw [not_or] at hnot
      exact hk (by simp [y, hnot.1, hnot.2])
    have h3 := hdual y hy_mem hy_ne; omega

theorem isProjective_iff_three_le_hammingMinDist_euclideanDual {C : LinearCode F ι}
    (hdual : C.euclideanDual ≠ ⊥) :
    C.IsProjective ↔ 3 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  have hadd : C.euclideanDual.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hdual (Submodule.toAddSubgroup_injective h)
  rw [isProjective_iff_euclideanDual]
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    (Set.le_hammingMinDist_iff_hammingNorm (E := C.euclideanDual.toAddSubgroup) hadd (d := 3)).symm

end DualCharacterization

section FullLengthProjectiveWitnesses

variable {F : Type*} [Field F]

/-- Non-vacuity witness: `⊤ : LinearCode F (Fin 3)` is full-length and projective. -/
theorem exists_isFullLength_and_isProjective_fin_three :
    ∃ C : LinearCode F (Fin 3), C.IsFullLength ∧ C.IsProjective :=
  ⟨⊤, isFullLength_top, isProjective_top⟩

/-- Non-tautology witness: `repetitionCode F (Fin 3)` is full-length yet not projective. -/
theorem exists_isFullLength_and_not_isProjective_fin_three :
    ∃ C : LinearCode F (Fin 3), C.IsFullLength ∧ ¬ C.IsProjective := by
  refine ⟨repetitionCode F (Fin 3), fun _ ↦
    ⟨Function.const (Fin 3) (1 : F), (mem_repetitionCode F (Fin 3)).mpr ⟨1, rfl⟩, one_ne_zero⟩,
    fun hproj ↦ hproj.2 (0 : Fin 3) (1 : Fin 3) (by decide) ⟨1, fun c hc ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := (mem_repetitionCode F (Fin 3)).mp hc; simp

/-- Non-tautology witness: a single-coordinate code on `Fin 3` is nonzero yet not full-length. -/
theorem exists_ne_bot_and_not_isFullLength_fin_three :
    ∃ C : LinearCode F (Fin 3), C ≠ ⊥ ∧ ¬ C.IsFullLength := by
  let x₀ : Fin 3 → F := Pi.single (0 : Fin 3) (1 : F)
  refine ⟨Submodule.span F {x₀}, fun hbot ↦ (one_ne_zero : (1 : F) ≠ 0) ?_, fun hfull ↦ ?_⟩
  · have hx : x₀ ∈ (⊥ : LinearCode F (Fin 3)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton x₀)
    simpa [x₀] using congrFun ((Submodule.mem_bot F).mp hx) 0
  · obtain ⟨c, hc, hc1⟩ := hfull (1 : Fin 3)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
    exact hc1 (by simp [x₀, (by decide : (1 : Fin 3) ≠ 0)])

end FullLengthProjectiveWitnesses

end LinearCode

end FullLengthProjective

/-! ### General residual code bound -/

section GeneralResidualBound

private lemma sum_ne_zero_sub_mul_eq_card_sub_one {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] (x c : ι → F) (j : ↥(zeroCoords c)ᶜ) :
    (∑ a : F, if x j.val - a * c j.val ≠ 0 then 1 else 0) = Fintype.card F - 1 := by
  have hcj : c j.val ≠ 0 := by simpa [mem_zeroCoords] using j.property
  have hiff (a : F) : x j.val - a * c j.val = 0 ↔ a = x j.val * (c j.val)⁻¹ :=
    ⟨fun h ↦ by
        calc a = (a * c j.val) * (c j.val)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hcj, mul_one]
          _ = x j.val * (c j.val)⁻¹ := by rw [sub_eq_zero.mp h],
      fun h ↦ by rw [h, mul_assoc, inv_mul_cancel₀ hcj, mul_one, sub_self]⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun a : F ↦ x j.val - a * c j.val = 0)
  have hflt : (Finset.univ.filter fun a : F ↦ x j.val - a * c j.val = 0) =
      {x j.val * (c j.val)⁻¹} := by
    ext a; simp [hiff]
  rw [Finset.card_univ, hflt, Finset.card_singleton] at hpart
  have hnot : (∑ a : F, if x j.val - a * c j.val ≠ 0 then 1 else 0) =
      (Finset.univ.filter fun a : F ↦ ¬(x j.val - a * c j.val = 0)).card := by
    rw [Finset.card_filter]
  rw [hnot]; omega

private lemma card_compl_zeroCoords_eq_hammingNorm {F ι : Type*} [Zero F] [DecidableEq F]
    [Fintype ι] (c : ι → F) : Fintype.card ↥(zeroCoords c)ᶜ = hammingNorm c := by
  rw [hammingNorm_eq_ncard_support, ← compl_zeroCoords, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

private lemma card_mul_le_of_not_mem_span {C : LinearCode F ι} {d : ℕ} {c x : ι → F}
    (hdist : ∀ z ∈ C, z ≠ 0 → d ≤ hammingNorm z)
    (hc : c ∈ C) (hx : x ∈ C) (hnotspan : x ∉ Submodule.span F {c}) :
    Fintype.card F * d ≤ (Fintype.card F - 1) * hammingNorm c +
        Fintype.card F * hammingNorm ((zeroCoords c).domRestrict x) := by
  have hdom (a : F) : (zeroCoords c).domRestrict (x - a • c) = (zeroCoords c).domRestrict x := by
    funext j; simp [Set.domRestrict, mem_zeroCoords.mp j.property]
  have hwt (a : F) : d ≤ hammingNorm ((zeroCoords c).domRestrict x) +
      ∑ j : ↥(zeroCoords c)ᶜ, if x j.val - a * c j.val ≠ 0 then 1 else 0 := by
    have hne : x - a • c ≠ 0 := fun h0 ↦
      hnotspan (Submodule.mem_span_singleton.mpr ⟨a, (sub_eq_zero.mp h0).symm⟩)
    calc d ≤ hammingNorm (x - a • c) := hdist _ (C.sub_mem hx (C.smul_mem a hc)) hne
      _ = hammingNorm ((zeroCoords c).domRestrict (x - a • c)) +
            hammingNorm ((zeroCoords c)ᶜ.domRestrict (x - a • c)) :=
          hammingNorm_eq_domRestrict_add_domRestrict_compl (zeroCoords c) (x - a • c)
      _ = hammingNorm ((zeroCoords c).domRestrict x) +
            ∑ j : ↥(zeroCoords c)ᶜ, if x j.val - a * c j.val ≠ 0 then 1 else 0 := by
          rw [hdom a]; congr 1; rw [hammingNorm, Finset.card_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : x j.val - a * c j.val = 0 <;> simp [Set.domRestrict, hj]
  calc Fintype.card F * d = ∑ _a : F, d := by simp
    _ ≤ ∑ a : F, (hammingNorm ((zeroCoords c).domRestrict x) +
          ∑ j : ↥(zeroCoords c)ᶜ, if x j.val - a * c j.val ≠ 0 then 1 else 0) :=
        Finset.sum_le_sum fun a _ ↦ hwt a
    _ = Fintype.card F * hammingNorm ((zeroCoords c).domRestrict x) +
          ∑ j : ↥(zeroCoords c)ᶜ, ∑ a : F, if x j.val - a * c j.val ≠ 0 then 1 else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]; simp
    _ = (Fintype.card F - 1) * hammingNorm c +
          Fintype.card F * hammingNorm ((zeroCoords c).domRestrict x) := by
        simp_rw [sum_ne_zero_sub_mul_eq_card_sub_one]
        rw [Finset.sum_const, Finset.card_univ, card_compl_zeroCoords_eq_hammingNorm, smul_eq_mul,
          mul_comm (hammingNorm c), add_comm]

/-- When a nonzero codeword `c ∈ C` has weight `w = hammingNorm c` with `(q - 1) * w < q * d`,
`Module.finrank F (residualCode C c) + 1 = Module.finrank F C`. -/
theorem finrank_residualCode_add_one_of_lt {C : LinearCode F ι} {d : ℕ} {c : ι → F}
    (hdist : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : (Fintype.card F - 1) * hammingNorm c < Fintype.card F * d) :
    Module.finrank F (residualCode C c) + 1 = Module.finrank F C := by
  have hinf : ((C : Submodule F (ι → F)) ⊓
      Submodule.pi (zeroCoords c)ᶜᶜ fun _ ↦ (⊥ : Submodule F F)) = Submodule.span F {c} := by
    apply le_antisymm
    · intro x ⟨hxC, hx0⟩; by_contra hnotspan
      have hdom : (zeroCoords c).domRestrict x = 0 := funext fun j ↦
        (Submodule.mem_bot F).mp
          (Submodule.mem_pi.mp hx0 j.val (by rw [compl_compl]; exact j.property))
      have hle := card_mul_le_of_not_mem_span hdist hc hxC hnotspan
      rw [hdom, hammingNorm_zero, mul_zero, add_zero] at hle; omega
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨hc, Submodule.mem_pi.mpr fun i hi ↦ ?_⟩
      rw [compl_compl, mem_zeroCoords] at hi; exact (Submodule.mem_bot F).mpr hi
  have hrn := finrank_puncture_add_finrank_shorten_compl C (zeroCoords c)
  rwa [← residualCode_def, finrank_shorten_eq, hinf, finrank_span_singleton hc0] at hrn

/-- Under `(q - 1) * hammingNorm c < q * d`, `residualCode C c` has dimension `finrank F C - 1`. -/
theorem finrank_residualCode_of_lt {C : LinearCode F ι} {d : ℕ} {c : ι → F}
    (hdist : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : (Fintype.card F - 1) * hammingNorm c < Fintype.card F * d) :
    Module.finrank F (residualCode C c) = Module.finrank F C - 1 := by
  have h := finrank_residualCode_add_one_of_lt hdist hc hc0 hw; omega

/-- **Division-free general residual weight bound**: for any `c ∈ C` and nonzero
`y ∈ residualCode C c`, `q * d ≤ (q - 1) * hammingNorm c + q * hammingNorm y`. -/
theorem card_mul_le_sub_one_mul_hammingNorm_add_of_mem_residualCode
    {C : LinearCode F ι} {d : ℕ} {c : ι → F} {y : ↥(zeroCoords c) → F}
    (hdist : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hc : c ∈ C) (hy : y ∈ residualCode C c) (hy0 : y ≠ 0) :
    Fintype.card F * d ≤
      (Fintype.card F - 1) * hammingNorm c + Fintype.card F * hammingNorm y := by
  obtain ⟨x, hx, hxy⟩ := mem_residualCode.mp hy
  have hdom : (zeroCoords c).domRestrict x = y := funext hxy
  have hnotspan : x ∉ Submodule.span F {c} := by
    intro hspan; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    apply hy0; rw [← hdom]; funext j; simp [Set.domRestrict, mem_zeroCoords.mp j.property]
  have h := card_mul_le_of_not_mem_span hdist hc hx hnotspan; rwa [hdom] at h

/-- Arithmetic positivity guard: if `(q - 1) * w < q * d` and `2 ≤ q`, then
`1 ≤ d + (w + q - 1) / q - w`. -/
theorem one_le_add_ceilDiv_sub_of_lt {q d w : ℕ} (hq : 2 ≤ q) (hw : (q - 1) * w < q * d) :
    1 ≤ d + (w + q - 1) / q - w := by
  have hq0 : 0 < q := by omega
  have h1 : (q - 1) * w + w = q * w := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left w hq0)]
  have hdiv : w ≤ q * ((w + q - 1) / q) := by
    have hmod := Nat.div_add_mod (w + q - 1) q; have hlt := Nat.mod_lt (w + q - 1) hq0; omega
  have hlt :=
    Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_add]; omega : q * w < q * (d + (w + q - 1) / q))
  omega

/-- Arithmetic no-truncation guard: if `(q - 1) * w < q * d` and `2 ≤ q`, then
`w ≤ d + (w + q - 1) / q`. -/
theorem hammingNorm_le_add_ceilDiv_of_lt {q d w : ℕ} (hq : 2 ≤ q) (hw : (q - 1) * w < q * d) :
    w ≤ d + (w + q - 1) / q := by have h := one_le_add_ceilDiv_sub_of_lt hq hw; omega

/-- **Exact ceiling-shifted general residual weight bound**: for any `c ∈ C` of weight `w` and
nonzero `y ∈ residualCode C c`, `d + (w + q - 1) / q - w ≤ hammingNorm y`. -/
theorem add_ceilDiv_sub_le_hammingNorm_of_mem_residualCode
    {C : LinearCode F ι} {d : ℕ} {c : ι → F} {y : ↥(zeroCoords c) → F}
    (hdist : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hc : c ∈ C) (hy : y ∈ residualCode C c) (hy0 : y ≠ 0) :
    d + (hammingNorm c + Fintype.card F - 1) / Fintype.card F - hammingNorm c ≤
      hammingNorm y := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have hq0 : 0 < Fintype.card F := by omega
  have hbase := card_mul_le_sub_one_mul_hammingNorm_add_of_mem_residualCode hdist hc hy hy0
  have hqw : (Fintype.card F - 1) * hammingNorm c + hammingNorm c =
      Fintype.card F * hammingNorm c := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq0)]
  by_cases hle : d + (hammingNorm c + Fintype.card F - 1) / Fintype.card F ≤ hammingNorm c
  · omega
  · have hceil_lt : Fintype.card F * ((hammingNorm c + Fintype.card F - 1) / Fintype.card F) <
        hammingNorm c + Fintype.card F := by
      have hmod := Nat.div_add_mod (hammingNorm c + Fintype.card F - 1) (Fintype.card F); omega
    have hq_ineq : Fintype.card F *
        (d + (hammingNorm c + Fintype.card F - 1) / Fintype.card F - hammingNorm c) <
        Fintype.card F * (hammingNorm y + 1) := by
      rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hle_mul : Fintype.card F * hammingNorm c ≤ Fintype.card F * d +
          Fintype.card F * ((hammingNorm c + Fintype.card F - 1) / Fintype.card F) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hlt_succ := Nat.lt_of_mul_lt_mul_left hq_ineq; omega

/-- **General residual code bound (one-step Griesmer bound)**: if every nonzero `x ∈ C` has weight
`≥ d` and `c ∈ C` is nonzero with `(q - 1) * w < q * d`, then `residualCode C c` has length
`card ι - w`, dimension `finrank F C - 1`, minimum weight `≥ d + (w + q - 1) / q - w ≥ 1`, and is
full-length iff `C` is full-length. -/
theorem residualCode_bound {C : LinearCode F ι} {d : ℕ} {c : ι → F}
    (hdist : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : (Fintype.card F - 1) * hammingNorm c < Fintype.card F * d) :
    Fintype.card ↥(zeroCoords c) = Fintype.card ι - hammingNorm c ∧
      Module.finrank F (residualCode C c) + 1 = Module.finrank F C ∧
      1 ≤ d + (hammingNorm c + Fintype.card F - 1) / Fintype.card F - hammingNorm c ∧
      (∀ y ∈ residualCode C c, y ≠ 0 →
        d + (hammingNorm c + Fintype.card F - 1) / Fintype.card F - hammingNorm c ≤
          hammingNorm y) ∧
      ((residualCode C c).IsFullLength ↔ C.IsFullLength) :=
  ⟨card_zeroCoords c, finrank_residualCode_add_one_of_lt hdist hc hc0 hw,
    one_le_add_ceilDiv_sub_of_lt Fintype.one_lt_card hw,
    fun _ hy hy0 ↦ add_ceilDiv_sub_le_hammingNorm_of_mem_residualCode hdist hc hy hy0,
    LinearCode.isFullLength_residualCode_iff hc⟩

end GeneralResidualBound

/-! ### Optimal block length functions -/

section OptimalLengths

/-- Existence of a linear `[n, k, ≥ d]` code over `F`. -/
def HasLinearCodeParams (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) : Prop :=
  ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c

theorem hasLinearCodeParams_def (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) :
    HasLinearCodeParams F n k d = (∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) := (rfl)

@[simp, grind =] theorem hasLinearCodeParams_iff {F : Type*} [Field F] [DecidableEq F]
    {n k d : ℕ} : HasLinearCodeParams F n k d ↔ ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c := Iff.rfl

/-- Existence of a self-orthogonal linear `[n, k, ≥ d]` code over `F`. -/
def HasSelfOrthogonalCodeParams (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) : Prop :=
  ∃ C : LinearCode F (Fin n),
    C.IsSelfOrthogonal ∧ Module.finrank F C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c

theorem hasSelfOrthogonalCodeParams_def (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) :
    HasSelfOrthogonalCodeParams F n k d = (∃ C : LinearCode F (Fin n),
      C.IsSelfOrthogonal ∧ Module.finrank F C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) := (rfl)

@[simp, grind =] theorem hasSelfOrthogonalCodeParams_iff {F : Type*} [Field F] [DecidableEq F]
    {n k d : ℕ} : HasSelfOrthogonalCodeParams F n k d ↔ ∃ C : LinearCode F (Fin n),
      C.IsSelfOrthogonal ∧ Module.finrank F C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c := Iff.rfl

/-- Minimum possible block length `n_q(k, d)` of a linear `[n, k, ≥ d]` code over `F`. -/
noncomputable def minLinearCodeLength (F : Type*) [Field F] [DecidableEq F] (k d : ℕ) : ℕ :=
  sInf {n : ℕ | HasLinearCodeParams F n k d}

theorem minLinearCodeLength_def (F : Type*) [Field F] [DecidableEq F] (k d : ℕ) :
    minLinearCodeLength F k d = sInf {n : ℕ | HasLinearCodeParams F n k d} := (rfl)

/-- Minimum possible block length `\tilde{n}_q(k, d)` of a self-orthogonal `[n, k, ≥ d]` code. -/
noncomputable def minSelfOrthogonalCodeLength (F : Type*) [Field F] [DecidableEq F]
    (k d : ℕ) : ℕ := sInf {n : ℕ | HasSelfOrthogonalCodeParams F n k d}

theorem minSelfOrthogonalCodeLength_def (F : Type*) [Field F] [DecidableEq F] (k d : ℕ) :
    minSelfOrthogonalCodeLength F k d = sInf {n : ℕ | HasSelfOrthogonalCodeParams F n k d} := (rfl)

/-- The binary self-orthogonal Griesmer bound `\tilde{g}_2(k, d)`: rounds `d` up to `d' = 2 ⌈d/2⌉`
and adds `1` to `griesmerBound 2 k d'` iff `d' ≡ 2 (mod 4)`. -/
def griesmerSOBound (k d : ℕ) : ℕ :=
  let d' := 2 * ((d + 1) / 2)
  if d' % 4 = 2 then griesmerBound 2 k d' + 1 else griesmerBound 2 k d'

theorem griesmerSOBound_def (k d : ℕ) : griesmerSOBound k d =
    if (2 * ((d + 1) / 2)) % 4 = 2 then griesmerBound 2 k (2 * ((d + 1) / 2)) + 1
    else griesmerBound 2 k (2 * ((d + 1) / 2)) := (rfl)

theorem griesmerSOBound_of_even {k d : ℕ} (hd : Even d) : griesmerSOBound k d =
    if d % 4 = 2 then griesmerBound 2 k d + 1 else griesmerBound 2 k d := by
  obtain ⟨m, rfl⟩ := hd; rw [griesmerSOBound_def, show 2 * ((m + m + 1) / 2) = m + m by omega]

theorem griesmerSOBound_of_four_dvd {k d : ℕ} (hd : 4 ∣ d) :
    griesmerSOBound k d = griesmerBound 2 k d := by
  rw [griesmerSOBound_of_even (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hd))]
  simp [Nat.mod_eq_zero_of_dvd hd]

theorem griesmerSOBound_of_mod_four_eq_two {k d : ℕ} (hd : d % 4 = 2) :
    griesmerSOBound k d = griesmerBound 2 k d + 1 := by
  rw [griesmerSOBound_of_even (even_iff_two_dvd.mpr (by omega)), ite_eq_left_iff]
  exact fun h ↦ absurd hd h

@[simp, grind =] theorem griesmerSOBound_zero_right (k : ℕ) : griesmerSOBound k 0 = 0 := by
  simp [griesmerSOBound_def]

section ParamsAPI

variable {F : Type*} [Field F] [DecidableEq F]

theorem HasSelfOrthogonalCodeParams.hasLinearCodeParams {n k d : ℕ}
    (h : HasSelfOrthogonalCodeParams F n k d) : HasLinearCodeParams F n k d :=
  let ⟨C, _, hdim, hdist⟩ := h; ⟨C, hdim, hdist⟩

private lemma reindex_fin_params {ι : Type*} [Fintype ι] {n k d : ℕ}
    (hn : Fintype.card ι = n) (C : LinearCode F ι) (hdim : Module.finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ D : LinearCode F (Fin n), Module.finrank F D = k ∧
      (C.IsSelfOrthogonal → D.IsSelfOrthogonal) ∧ (∀ y ∈ D, y ≠ 0 → d ≤ hammingNorm y) := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨reindex C e, by rw [finrank_reindex, hdim],
    fun hso ↦ (isPermutationEquivalent_reindex C e).isSelfOrthogonal_iff.mpr hso,
    fun y hy hy0 ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_reindex.mp hy; have hyeq : y = x ∘ e := funext fun j ↦ (hxy j).symm
  rw [hyeq, Equiv.hammingNorm_comp]; exact hdist x hx (fun h0 ↦ hy0 (by rw [hyeq, h0]; rfl))

/-- Transport a linear code on `ι` of cardinality `n` to `HasLinearCodeParams F n k d`. -/
theorem hasLinearCodeParams_of_fintype {ι : Type*} [Fintype ι] {n k d : ℕ}
    (hn : Fintype.card ι = n) (C : LinearCode F ι) (hdim : Module.finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) : HasLinearCodeParams F n k d :=
  let ⟨D, h1, _, h3⟩ := reindex_fin_params hn C hdim hdist; ⟨D, h1, h3⟩

/-- Transport a self-orthogonal linear code on `ι` of cardinality `n` to
`HasSelfOrthogonalCodeParams F n k d`. -/
theorem hasSelfOrthogonalCodeParams_of_fintype {ι : Type*} [Fintype ι] {n k d : ℕ}
    (hn : Fintype.card ι = n) (C : LinearCode F ι) (hso : C.IsSelfOrthogonal)
    (hdim : Module.finrank F C = k) (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    HasSelfOrthogonalCodeParams F n k d :=
  let ⟨D, h1, h2, h3⟩ := reindex_fin_params hn C hdim hdist; ⟨D, h2 hso, h1, h3⟩

private lemma pad_linearCode {n m : ℕ} (C : LinearCode F (Fin n)) :
    ∃ D : LinearCode F (Fin (n + m)),
      Module.finrank F D = Module.finrank F C ∧ (C.IsSelfOrthogonal → D.IsSelfOrthogonal) ∧
      (∀ d : ℕ, (∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) → ∀ y ∈ D, y ≠ 0 → d ≤ hammingNorm y) := by
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let D₀ := Submodule.directSum C (⊥ : LinearCode F (Fin m))
  refine ⟨reindex D₀ e, ?_, fun hso ↦
      (isPermutationEquivalent_reindex D₀ e).isSelfOrthogonal_iff.mpr
        (Submodule.isSelfOrthogonal_directSum_iff.mpr ⟨hso, Submodule.isSelfOrthogonal_bot⟩), ?_⟩
  · rw [finrank_reindex, (Submodule.directSumEquivProd C (⊥ : LinearCode F (Fin m))).finrank_eq,
      Module.finrank_prod, finrank_bot, add_zero]
  · intro d hdist y hy hy0
    obtain ⟨x, hx, hxy⟩ := mem_reindex.mp hy; have hyeq : y = x ∘ e := funext fun j ↦ (hxy j).symm
    obtain ⟨hxC, hxbot⟩ := Submodule.mem_directSum_iff.mp hx; rw [Submodule.mem_bot] at hxbot
    have hx_inl : (fun i : Fin n ↦ x (.inl i)) ≠ 0 := fun h0 ↦ hy0 <| by
      rw [hyeq]; funext j; change x (e j) = 0
      cases he : e j with | inl i => exact congrFun h0 i | inr i => exact congrFun hxbot i
    have hx_elim : x = Sum.elim (fun i : Fin n ↦ x (.inl i)) (0 : Fin m → F) := by
      funext z; cases z with | inl i => rfl | inr i => exact congrFun hxbot i
    rw [hyeq, Equiv.hammingNorm_comp,
      show hammingNorm x = hammingNorm (fun i : Fin n ↦ x (.inl i)) by
        rw [hx_elim, hammingNorm_sumElim, hammingNorm_zero, add_zero]; rfl]
    exact hdist _ hxC hx_inl

theorem HasLinearCodeParams.mono_length {n₁ n₂ k d : ℕ} (hn : n₁ ≤ n₂)
    (h : HasLinearCodeParams F n₁ k d) : HasLinearCodeParams F n₂ k d := by
  obtain ⟨C, hdim, hdist⟩ := h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨D, hDdim, _, hDdist⟩ := pad_linearCode (m := m) C
  exact ⟨D, hDdim.trans hdim, hDdist d hdist⟩

theorem HasSelfOrthogonalCodeParams.mono_length {n₁ n₂ k d : ℕ} (hn : n₁ ≤ n₂)
    (h : HasSelfOrthogonalCodeParams F n₁ k d) : HasSelfOrthogonalCodeParams F n₂ k d := by
  obtain ⟨C, hso, hdim, hdist⟩ := h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨D, hDdim, hDso, hDdist⟩ := pad_linearCode (m := m) C
  exact ⟨D, hDso hso, hDdim.trans hdim, hDdist d hdist⟩

theorem HasLinearCodeParams.mono_dist {n k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasLinearCodeParams F n k d₂) : HasLinearCodeParams F n k d₁ :=
  let ⟨C, hdim, hdist⟩ := h; ⟨C, hdim, fun c hc hc0 ↦ hd.trans (hdist c hc hc0)⟩

theorem HasSelfOrthogonalCodeParams.mono_dist {n k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasSelfOrthogonalCodeParams F n k d₂) : HasSelfOrthogonalCodeParams F n k d₁ :=
  let ⟨C, hso, hdim, hdist⟩ := h; ⟨C, hso, hdim, fun c hc hc0 ↦ hd.trans (hdist c hc hc0)⟩

private lemma repeat_block_code {k m : ℕ} (hm : 1 ≤ m) :
    ∃ C : LinearCode F (Fin k × Fin m), Module.finrank F C = k ∧
      (∀ c ∈ C, c ≠ 0 → m ≤ hammingNorm c) ∧ ((m : F) = 0 → C.IsSelfOrthogonal) := by
  let f : (Fin k → F) →ₗ[F] (Fin k × Fin m → F) :=
    { toFun := fun v p ↦ v p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfinj : Function.Injective f := fun u v huv ↦ funext fun i ↦ congrFun huv (i, ⟨0, hm⟩)
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hfinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · rintro _ ⟨v, rfl⟩ hv0
    have hv : v ≠ 0 := fun h ↦ hv0 (by simp [h])
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; have hi₀' : v i₀ ≠ 0 := hi₀
    have hsub : (Finset.univ.image fun j : Fin m ↦ (i₀, j)) ⊆
        Finset.univ.filter fun p : Fin k × Fin m ↦ f v p ≠ 0 := by
      intro p hp; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; simp [f, hi₀']
    rw [hammingNorm]
    calc m = (Finset.univ.image fun j : Fin m ↦ (i₀, j)).card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
              Finset.card_univ, Fintype.card_fin]
      _ ≤ (Finset.univ.filter fun p : Fin k × Fin m ↦ f v p ≠ 0).card := Finset.card_le_card hsub
  · intro hm0; rw [Submodule.isSelfOrthogonal_iff]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm0, zero_mul]

/-- Every `(k, d)` admits a linear code of block length `k * max d 1`. -/
theorem hasLinearCodeParams_mul_max (k d : ℕ) : HasLinearCodeParams F (k * max d 1) k d := by
  obtain ⟨C, hdim, hdist, _⟩ :=
    repeat_block_code (F := F) (k := k) (m := max d 1) (le_max_right d 1)
  exact hasLinearCodeParams_of_fintype (by simp) C hdim
    (fun c hc hc0 ↦ (le_max_left d 1).trans (hdist c hc hc0))

theorem hasLinearCodeParams_nonempty (k d : ℕ) : {n : ℕ | HasLinearCodeParams F n k d}.Nonempty :=
  ⟨k * max d 1, hasLinearCodeParams_mul_max (F := F) k d⟩

/-- Over `ZMod 2`, repeating each basis vector `max d 2` times (when `Even d`) yields a
self-orthogonal `[k * max d 2, k, ≥ d]_2` code. -/
theorem hasSelfOrthogonalCodeParams_binary_of_even {k d : ℕ} (hd : Even d) :
    HasSelfOrthogonalCodeParams (ZMod 2) (k * max d 2) k d := by
  have hm_even : Even (max d 2) := by
    rcases le_total d 2 with h | h <;> [simp [max_eq_right h]; simp [max_eq_left h, hd]]
  obtain ⟨C, hdim, hdist, hso⟩ :=
    repeat_block_code (F := ZMod 2) (k := k) (m := max d 2) (by omega)
  exact hasSelfOrthogonalCodeParams_of_fintype (by simp) C
    (hso (ZMod.natCast_eq_zero_iff_even.mpr hm_even)) hdim
    (fun c hc hc0 ↦ (le_max_left d 2).trans (hdist c hc hc0))

theorem hasSelfOrthogonalCodeParams_zero_dim (d : ℕ) : HasSelfOrthogonalCodeParams F 0 0 d :=
  ⟨⊥, Submodule.isSelfOrthogonal_bot, finrank_bot F _,
    fun _ hc hc0 ↦ absurd ((Submodule.mem_bot F).mp hc) hc0⟩

theorem hasSelfOrthogonalCodeParams_binary_nonempty {k d : ℕ} (hd : Even d) :
    {n : ℕ | HasSelfOrthogonalCodeParams (ZMod 2) n k d}.Nonempty :=
  ⟨k * max d 2, hasSelfOrthogonalCodeParams_binary_of_even hd⟩

theorem minLinearCodeLength_le_of_exists {n k d : ℕ} (h : HasLinearCodeParams F n k d) :
    minLinearCodeLength F k d ≤ n := Nat.sInf_le h

theorem exists_of_minLinearCodeLength_eq {n k d : ℕ} (h : minLinearCodeLength F k d = n) :
    HasLinearCodeParams F n k d := by
  rw [← h, minLinearCodeLength_def]; exact Nat.sInf_mem (hasLinearCodeParams_nonempty (F := F) k d)

theorem le_minLinearCodeLength_iff {m k d : ℕ} :
    m ≤ minLinearCodeLength F k d ↔ ∀ n, HasLinearCodeParams F n k d → m ≤ n :=
  ⟨fun h _ hn ↦ h.trans (minLinearCodeLength_le_of_exists hn),
    fun h ↦ h _ (exists_of_minLinearCodeLength_eq rfl)⟩

theorem minSelfOrthogonalCodeLength_le_of_exists {n k d : ℕ}
    (h : HasSelfOrthogonalCodeParams F n k d) : minSelfOrthogonalCodeLength F k d ≤ n :=
  Nat.sInf_le h

theorem exists_of_minSelfOrthogonalCodeLength_eq {n k d : ℕ}
    (hne : {m : ℕ | HasSelfOrthogonalCodeParams F m k d}.Nonempty)
    (h : minSelfOrthogonalCodeLength F k d = n) : HasSelfOrthogonalCodeParams F n k d := by
  rw [← h, minSelfOrthogonalCodeLength_def]; exact Nat.sInf_mem hne

theorem exists_of_minSelfOrthogonalCodeLength_binary_eq {n k d : ℕ} (hd : Even d)
    (h : minSelfOrthogonalCodeLength (ZMod 2) k d = n) :
    HasSelfOrthogonalCodeParams (ZMod 2) n k d :=
  exists_of_minSelfOrthogonalCodeLength_eq (hasSelfOrthogonalCodeParams_binary_nonempty hd) h

theorem le_minSelfOrthogonalCodeLength_iff {m k d : ℕ}
    (hne : {n : ℕ | HasSelfOrthogonalCodeParams F n k d}.Nonempty) :
    m ≤ minSelfOrthogonalCodeLength F k d ↔ ∀ n, HasSelfOrthogonalCodeParams F n k d → m ≤ n :=
  ⟨fun h _ hn ↦ h.trans (minSelfOrthogonalCodeLength_le_of_exists hn),
    fun h ↦ h _ (exists_of_minSelfOrthogonalCodeLength_eq hne rfl)⟩

/-- **Coding lower bound**: `minLinearCodeLength F k d ≤ minSelfOrthogonalCodeLength F k d`
whenever a self-orthogonal `[n, k, ≥ d]` code exists. -/
theorem minLinearCodeLength_le_minSelfOrthogonalCodeLength {k d : ℕ}
    (hne : {n : ℕ | HasSelfOrthogonalCodeParams F n k d}.Nonempty) :
    minLinearCodeLength F k d ≤ minSelfOrthogonalCodeLength F k d :=
  minLinearCodeLength_le_of_exists
    (exists_of_minSelfOrthogonalCodeLength_eq hne rfl).hasLinearCodeParams

/-- **Griesmer lower bound on `minLinearCodeLength`**: `griesmerBound q k d ≤ minLinearCodeLength
F k d` for all `1 ≤ k`. -/
theorem griesmerBound_le_minLinearCodeLength [Fintype F] {k d : ℕ} (hk : 1 ≤ k) :
    griesmerBound (Fintype.card F) k d ≤ minLinearCodeLength F k d := by
  rw [le_minLinearCodeLength_iff]; rintro n ⟨C, hdim, hdist⟩
  have hC : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  have hd_le : d ≤ (C : Set (Fin n → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hadd]
    exact fun x hx hx0 ↦ hdist x hx hx0
  calc griesmerBound (Fintype.card F) k d
      ≤ griesmerBound (Fintype.card F) (Module.finrank F C)
          (C : Set (Fin n → F)).hammingMinDist := by
        rw [hdim]; exact griesmerBound_mono_right hd_le _ _
    _ ≤ Fintype.card (Fin n) := griesmerBound_le_card hC
    _ = n := Fintype.card_fin n

theorem minLinearCodeLength_mono_right {k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    minLinearCodeLength F k d₁ ≤ minLinearCodeLength F k d₂ :=
  minLinearCodeLength_le_of_exists
    ((exists_of_minLinearCodeLength_eq (F := F) (k := k) (d := d₂) rfl).mono_dist hd)

theorem minSelfOrthogonalCodeLength_mono_right {k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hne : {n : ℕ | HasSelfOrthogonalCodeParams F n k d₂}.Nonempty) :
    minSelfOrthogonalCodeLength F k d₁ ≤ minSelfOrthogonalCodeLength F k d₂ :=
  minSelfOrthogonalCodeLength_le_of_exists
    ((exists_of_minSelfOrthogonalCodeLength_eq hne rfl).mono_dist hd)

omit [DecidableEq F] in
/-- Single-coordinate shortening preserves self-orthogonality. -/
theorem isSelfOrthogonal_shortenAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} (hso : C.IsSelfOrthogonal) (i : ι) :
    (shortenAt C i).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff]; intro y₁ hy₁ y₂ hy₂
  obtain ⟨x₁, hx₁, hx₁i, hxy₁⟩ := mem_shortenAt.mp hy₁
  obtain ⟨x₂, hx₂, hx₂i, hxy₂⟩ := mem_shortenAt.mp hy₂
  have hsum : y₁ ⬝ᵥ y₂ = x₁ ⬝ᵥ x₂ := by
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ x₁ j * x₂ j)
      (Finset.mem_univ i), hx₁i, zero_mul, zero_add]
    exact Finset.sum_nbij (fun j : ↥({i}ᶜ : Set ι) ↦ j.val)
      (fun j _ ↦
        Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp j.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, Set.mem_compl_singleton_iff.mp (Finset.mem_erase.mp hk).1⟩,
        Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by rw [hxy₁ j, hxy₂ j])
  rw [hsum, Submodule.isSelfOrthogonal_iff.mp hso x₁ hx₁ x₂ hx₂]

omit [DecidableEq F] in
private lemma exists_subcode_finrank_eq {ι : Type*} [Finite ι] (S : LinearCode F ι)
    {k : ℕ} (hk : k ≤ Module.finrank F S) :
    ∃ D : LinearCode F ι, D ≤ S ∧ Module.finrank F D = k := by
  let b := Module.finBasis F S
  have hli : LinearIndependent F (fun i : Fin k ↦ (b (Fin.castLE hk i) : ι → F)) :=
    (b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)).comp
      (Fin.castLE hk) (Fin.castLE_injective hk)
  refine ⟨Submodule.span F (Set.range fun i : Fin k ↦ (b (Fin.castLE hk i) : ι → F)),
    Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (b (Fin.castLE hk i)).property
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

theorem HasLinearCodeParams.mono_dim {n k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂)
    (h : HasLinearCodeParams F n k₂ d) : HasLinearCodeParams F n k₁ d := by
  obtain ⟨C, hdim, hdist⟩ := h; obtain ⟨D, hDC, hDdim⟩ := exists_subcode_finrank_eq C (hdim ▸ hk)
  exact ⟨D, hDdim, fun c hc hc0 ↦ hdist c (hDC hc) hc0⟩

theorem HasSelfOrthogonalCodeParams.mono_dim {n k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂)
    (h : HasSelfOrthogonalCodeParams F n k₂ d) : HasSelfOrthogonalCodeParams F n k₁ d := by
  obtain ⟨C, hso, hdim, hdist⟩ := h
  obtain ⟨D, hDC, hDdim⟩ := exists_subcode_finrank_eq C (hdim ▸ hk)
  exact ⟨D, hso.mono hDC, hDdim, fun c hc hc0 ↦ hdist c (hDC hc) hc0⟩

theorem minSelfOrthogonalCodeLength_mono_left {k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂)
    (hne : {n : ℕ | HasSelfOrthogonalCodeParams F n k₂ d}.Nonempty) :
    minSelfOrthogonalCodeLength F k₁ d ≤ minSelfOrthogonalCodeLength F k₂ d :=
  minSelfOrthogonalCodeLength_le_of_exists
    ((exists_of_minSelfOrthogonalCodeLength_eq hne rfl).mono_dim hk)

private lemma transfer_subcode_shortenAt {n k d : ℕ} {C : LinearCode F (Fin n)} {i : Fin n}
    {m : ℕ} (hcard : Fintype.card ↥({i}ᶜ : Set (Fin n)) = m)
    {D₀ : LinearCode F ↥({i}ᶜ : Set (Fin n))} (hDS : D₀ ≤ shortenAt C i)
    (hDdim : Module.finrank F D₀ = k) (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ D : LinearCode F (Fin m), Module.finrank F D = k ∧
      (C.IsSelfOrthogonal → D.IsSelfOrthogonal) ∧ (∀ y ∈ D, y ≠ 0 → d ≤ hammingNorm y) := by
  let e : Fin m ≃ ↥({i}ᶜ : Set (Fin n)) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨reindex D₀ e, by rw [finrank_reindex, hDdim], fun hso ↦
    (isPermutationEquivalent_reindex D₀ e).isSelfOrthogonal_iff.mpr
      ((isSelfOrthogonal_shortenAt hso i).mono hDS), fun y hy hy0 ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_reindex.mp hy; have hyeq : y = x ∘ e := funext fun j ↦ (hxy j).symm
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [hyeq, h0]; rfl)
  obtain ⟨z, hzC, hz0, hzx⟩ := mem_shortenAt.mp (hDS hx)
  have hz_ne : z ≠ 0 := fun h0 ↦ hx0 (funext fun j ↦ by rw [← hzx j, h0]; rfl)
  have hwt : hammingNorm x = hammingNorm z := by
    rw [hammingNorm, hammingNorm]
    refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rwa [hzx j])
      (fun _ _ _ _ h ↦ Subtype.ext h) fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hji : j ≠ i := fun h0 ↦ hj (h0 ▸ hz0)
    refine ⟨⟨j, Set.mem_compl_singleton_iff.mpr hji⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← hzx ⟨j, Set.mem_compl_singleton_iff.mpr hji⟩]
  rw [hyeq, Equiv.hammingNorm_comp, hwt]; exact hdist z hzC hz_ne

private lemma shorten_step_aux {n k d : ℕ} {C : LinearCode F (Fin (n + 1))}
    (hdim : Module.finrank F C = k + 1) (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ D : LinearCode F (Fin n), Module.finrank F D = k ∧
      (C.IsSelfOrthogonal → D.IsSelfOrthogonal) ∧ (∀ y ∈ D, y ≠ 0 → d ≤ hammingNorm y) := by
  have hk_le : k ≤ Module.finrank F (shortenAt C (0 : Fin (n + 1))) := by
    have hle := finrank_le_finrank_shorten_add_ncard_compl C ({(0 : Fin (n + 1))}ᶜ : Set _)
    rw [compl_compl, Set.ncard_singleton] at hle; rw [shortenAt_def]; omega
  obtain ⟨D₀, hDS, hDdim⟩ := exists_subcode_finrank_eq (shortenAt C (0 : Fin (n + 1))) hk_le
  have hcard : Fintype.card ↥({(0 : Fin (n + 1))}ᶜ : Set (Fin (n + 1))) = n := by
    rw [Fintype.card_compl_set, Fintype.card_fin, Set.card_singleton]; omega
  exact transfer_subcode_shortenAt hcard hDS hDdim hdist

theorem HasLinearCodeParams.shorten_step {n k d : ℕ}
    (h : HasLinearCodeParams F (n + 1) (k + 1) d) : HasLinearCodeParams F n k d := by
  obtain ⟨C, hdim, hdist⟩ := h
  obtain ⟨D, h1, _, h3⟩ := shorten_step_aux hdim hdist; exact ⟨D, h1, h3⟩

/-- Shortening a self-orthogonal `[n + 1, k + 1, ≥ d]` code at coordinate `0` (and taking a
`k`-dimensional subcode if needed) yields a self-orthogonal `[n, k, ≥ d]` code. -/
theorem HasSelfOrthogonalCodeParams.shorten_step {n k d : ℕ}
    (h : HasSelfOrthogonalCodeParams F (n + 1) (k + 1) d) :
    HasSelfOrthogonalCodeParams F n k d := by
  obtain ⟨C, hso, hdim, hdist⟩ := h
  obtain ⟨D, h1, h2, h3⟩ := shorten_step_aux hdim hdist; exact ⟨D, h2 hso, h1, h3⟩

theorem minLinearCodeLength_succ_ge (k d : ℕ) :
    minLinearCodeLength F k d + 1 ≤ minLinearCodeLength F (k + 1) d := by
  rw [le_minLinearCodeLength_iff]; rintro (_ | m) ⟨C, hdim, hdist⟩
  · have hle := Submodule.finrank_le C
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
  · exact Nat.add_le_add_right (minLinearCodeLength_le_of_exists
      (HasLinearCodeParams.shorten_step ⟨C, hdim, hdist⟩)) 1

theorem minLinearCodeLength_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (d : ℕ) :
    minLinearCodeLength F k₁ d ≤ minLinearCodeLength F k₂ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := minLinearCodeLength_succ_ge (F := F) (k₁ + m) d; rw [← Nat.add_assoc]; omega

/-- Strict step monotonicity of `minSelfOrthogonalCodeLength` in `k`. -/
theorem minSelfOrthogonalCodeLength_succ_ge {k d : ℕ}
    (hne : {n : ℕ | HasSelfOrthogonalCodeParams F n (k + 1) d}.Nonempty) :
    minSelfOrthogonalCodeLength F k d + 1 ≤ minSelfOrthogonalCodeLength F (k + 1) d := by
  rw [le_minSelfOrthogonalCodeLength_iff hne]; rintro (_ | m) ⟨C, hso, hdim, hdist⟩
  · have hle := Submodule.finrank_le C
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
  · exact Nat.add_le_add_right (minSelfOrthogonalCodeLength_le_of_exists
      (HasSelfOrthogonalCodeParams.shorten_step ⟨C, hso, hdim, hdist⟩)) 1

private lemma drop_zero_coord {n k d : ℕ} {C : LinearCode F (Fin n)} {i : Fin n}
    (hzero : ∀ c ∈ C, c i = 0) (hdim : Module.finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ D : LinearCode F (Fin (n - 1)), Module.finrank F D = k ∧
      (C.IsSelfOrthogonal → D.IsSelfOrthogonal) ∧ (∀ y ∈ D, y ≠ 0 → d ≤ hammingNorm y) := by
  have hSdim : Module.finrank F (shortenAt C i) = k := by
    rw [finrank_shortenAt_of_forall_eq_zero C hzero, hdim]
  have hcard : Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 := by
    rw [Fintype.card_compl_set, Fintype.card_fin, Set.card_singleton]
  exact transfer_subcode_shortenAt hcard le_rfl hSdim hdist

/-- Every length-optimal `[n, k, ≥ d]` linear code (`n = minLinearCodeLength F k d`) has full
length. -/
theorem isFullLength_of_minLinearCodeLength_eq {n k d : ℕ}
    (hopt : minLinearCodeLength F k d = n) {C : LinearCode F (Fin n)}
    (hdim : Module.finrank F C = k) (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    C.IsFullLength := by
  by_contra hnot; rw [LinearCode.isFullLength_iff] at hnot; push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hn_pos : 0 < n := Fintype.card_fin n ▸ Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨D, hDdim, _, hDdist⟩ := drop_zero_coord hi hdim hdist
  have hle := minLinearCodeLength_le_of_exists ⟨D, hDdim, hDdist⟩; omega

/-- Every length-optimal self-orthogonal `[n, k, ≥ d]` code
(`n = minSelfOrthogonalCodeLength F k d`) has full length. -/
theorem isFullLength_of_minSelfOrthogonalCodeLength_eq {n k d : ℕ}
    (hopt : minSelfOrthogonalCodeLength F k d = n) {C : LinearCode F (Fin n)}
    (hso : C.IsSelfOrthogonal) (hdim : Module.finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) : C.IsFullLength := by
  by_contra hnot; rw [LinearCode.isFullLength_iff] at hnot; push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hn_pos : 0 < n := Fintype.card_fin n ▸ Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨D, hDdim, hDso, hDdist⟩ := drop_zero_coord hi hdim hdist
  have hle := minSelfOrthogonalCodeLength_le_of_exists ⟨D, hDso hso, hDdim, hDdist⟩; omega

end ParamsAPI

end OptimalLengths

/-! ### Griesmer base-$q$ parameter representation and observations -/

section GriesmerParameters

/-- The $q$-ary simplex code length `[k]_q = ∑_{i=0}^{k-1} q^i = (q^k - 1) / (q - 1)`. -/
def qarySimplexLength (q k : ℕ) : ℕ := ∑ i ∈ Finset.range k, q ^ i

theorem qarySimplexLength_def (q k : ℕ) :
    qarySimplexLength q k = ∑ i ∈ Finset.range k, q ^ i := (rfl)

@[simp, grind =] theorem qarySimplexLength_zero (q : ℕ) : qarySimplexLength q 0 = 0 := by
  simp [qarySimplexLength_def]

@[simp, grind =] theorem qarySimplexLength_one (q : ℕ) : qarySimplexLength q 1 = 1 := by
  simp [qarySimplexLength_def]

theorem qarySimplexLength_succ (q k : ℕ) :
    qarySimplexLength q (k + 1) = qarySimplexLength q k + q ^ k := by
  rw [qarySimplexLength_def, qarySimplexLength_def, Finset.sum_range_succ]

theorem qarySimplexLength_succ' (q k : ℕ) :
    qarySimplexLength q (k + 1) = 1 + q * qarySimplexLength q k := by
  rw [qarySimplexLength_def, qarySimplexLength_def, Finset.sum_range_succ', pow_zero,
    Finset.mul_sum]
  simp only [pow_succ', add_comm]

theorem sub_one_mul_qarySimplexLength_add_one {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (q - 1) * qarySimplexLength q k + 1 = q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qarySimplexLength_succ, Nat.mul_add, pow_succ]
    have hq_mul : q ^ k * q = q ^ k + (q - 1) * q ^ k := by
      calc q ^ k * q = q ^ k * (1 + (q - 1)) := by rw [Nat.add_sub_of_le hq]
        _ = q ^ k + (q - 1) * q ^ k := by ring
    omega

/-- The Griesmer ceiling parameter `σ = ⌈d / q^(k - 1)⌉` in `ℕ`. -/
def griesmerCeiling (q k d : ℕ) : ℕ := (d + q ^ (k - 1) - 1) / q ^ (k - 1)

theorem griesmerCeiling_def (q k d : ℕ) :
    griesmerCeiling q k d = (d + q ^ (k - 1) - 1) / q ^ (k - 1) := (rfl)

/-- The `i`-th base-`q` digit of the Griesmer defect `σ * q^(k - 1) - d`. -/
def griesmerDefectDigit (q k d i : ℕ) : ℕ :=
  ((griesmerCeiling q k d * q ^ (k - 1) - d) / q ^ i) % q

theorem griesmerDefectDigit_def (q k d i : ℕ) :
    griesmerDefectDigit q k d i = ((griesmerCeiling q k d * q ^ (k - 1) - d) / q ^ i) % q := (rfl)

theorem griesmerDefectDigit_lt {q : ℕ} (hq : 1 ≤ q) (k d i : ℕ) :
    griesmerDefectDigit q k d i < q := Nat.mod_lt _ hq

private lemma sum_base_q_digits {q : ℕ} (hq : 2 ≤ q) :
    ∀ (r m : ℕ), m < q ^ r → ∑ i ∈ Finset.range r, ((m / q ^ i) % q) * q ^ i = m := by
  intro r; induction r with
  | zero => intro m hm; simp only [pow_zero] at hm; simp [Nat.lt_one_iff.mp hm]
  | succ r ih =>
    intro m hm; rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.div_one, mul_one]
    have hlt : m / q < q ^ r := by rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hm
    have hstep : ∑ i ∈ Finset.range r, ((m / q ^ (i + 1)) % q) * q ^ (i + 1) =
        q * ∑ i ∈ Finset.range r, (((m / q) / q ^ i) % q) * q ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [hstep, ih (m / q) hlt]; exact Nat.div_add_mod m q

private lemma sum_base_q_digits_mod {q : ℕ} (hq : 2 ≤ q) (j m : ℕ) :
    ∑ i ∈ Finset.range j, ((m / q ^ i) % q) * q ^ i = m % q ^ j := by
  have hq0 : 0 < q := by omega
  have hcongr : ∑ i ∈ Finset.range j, ((m / q ^ i) % q) * q ^ i =
      ∑ i ∈ Finset.range j, (((m % q ^ j) / q ^ i) % q) * q ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij := Finset.mem_range.mp hi
    have hpow : q ^ j = (q * q ^ (j - 1 - i)) * q ^ i := by
      rw [mul_comm, ← pow_succ', ← pow_add]; congr 1; omega
    have h1 : m = m % q ^ j + (q * (q ^ (j - 1 - i) * (m / q ^ j))) * q ^ i := by
      calc m = m % q ^ j + q ^ j * (m / q ^ j) := (Nat.mod_add_div m (q ^ j)).symm
        _ = m % q ^ j + (q * (q ^ (j - 1 - i) * (m / q ^ j))) * q ^ i := by rw [hpow]; ring
    have hdiv : m / q ^ i = (m % q ^ j) / q ^ i + q * (q ^ (j - 1 - i) * (m / q ^ j)) := by
      conv_lhs => rw [h1]; exact Nat.add_mul_div_right _ _ (Nat.pow_pos hq0)
    rw [hdiv, Nat.add_mul_mod_self_left]
  rw [hcongr, sum_base_q_digits hq j (m % q ^ j) (Nat.mod_lt m (Nat.pow_pos hq0))]

private lemma griesmerCeiling_bounds {q : ℕ} (hq : 1 ≤ q) (k d : ℕ) :
    d ≤ griesmerCeiling q k d * q ^ (k - 1) ∧
      griesmerCeiling q k d * q ^ (k - 1) - d < q ^ (k - 1) := by
  have hpos : 0 < q ^ (k - 1) := Nat.pow_pos hq; rw [griesmerCeiling_def]; set p := q ^ (k - 1)
  have hdm := Nat.div_add_mod (d + p - 1) p; have hlt := Nat.mod_lt (d + p - 1) hpos
  have hmul : p * ((d + p - 1) / p) = ((d + p - 1) / p) * p := mul_comm _ _
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega), zero_mul, Nat.zero_sub]; exact hpos
  · omega

/-- **Griesmer base-`q` defect expansion of `d`**. -/
theorem add_sum_griesmerDefectDigit_mul_pow {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) :
    d + ∑ i ∈ Finset.range (k - 1), griesmerDefectDigit q k d i * q ^ i =
      griesmerCeiling q k d * q ^ (k - 1) := by
  have ⟨hle, hlt⟩ := griesmerCeiling_bounds (by omega : 1 ≤ q) k d
  have hsum := sum_base_q_digits hq (k - 1) (griesmerCeiling q k d * q ^ (k - 1) - d) hlt
  simp_rw [griesmerDefectDigit_def]; rw [hsum, Nat.add_sub_of_le hle]

private lemma base_q_digits_unique {q : ℕ} (hq : 2 ≤ q) :
    ∀ (r : ℕ) (ε : ℕ → ℕ) (m : ℕ), (∀ i < r, ε i < q) →
      ∑ i ∈ Finset.range r, ε i * q ^ i = m → ∀ i < r, ε i = (m / q ^ i) % q := by
  intro r; induction r with
  | zero => intro _ _ _ _ i hi; omega
  | succ r ih =>
    intro ε m hr hsum i hi; have hq0 : 0 < q := by omega
    rw [Finset.sum_range_succ'] at hsum; simp only [pow_zero, mul_one] at hsum
    have hfac : ∑ j ∈ Finset.range r, ε (j + 1) * q ^ (j + 1) =
        q * ∑ j ∈ Finset.range r, ε (j + 1) * q ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring
    rw [hfac] at hsum
    have hm_mod : m % q = ε 0 := by
      rw [← hsum, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hr 0 (Nat.zero_lt_succ r))]
    have hm_div : m / q = ∑ j ∈ Finset.range r, ε (j + 1) * q ^ j := by
      rw [← hsum, Nat.mul_add_div hq0, Nat.div_eq_of_lt (hr 0 (Nat.zero_lt_succ r)), add_zero]
    cases i with
    | zero => simpa using hm_mod.symm
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (fun l ↦ ε (l + 1)) (m / q)
        (fun l hl ↦ hr (l + 1) (Nat.succ_lt_succ hl)) hm_div.symm j (Nat.lt_of_succ_lt_succ hi)

/-- **Uniqueness of the Griesmer base-`q` representation of `d`**. -/
theorem griesmerDefect_unique {q : ℕ} (hq : 2 ≤ q) {k d σ : ℕ} {ε : ℕ → ℕ}
    (hε : ∀ i < k - 1, ε i < q)
    (heq : d + ∑ i ∈ Finset.range (k - 1), ε i * q ^ i = σ * q ^ (k - 1)) :
    σ = griesmerCeiling q k d ∧ ∀ i < k - 1, ε i = griesmerDefectDigit q k d i := by
  have hbound : ∀ r : ℕ, (∀ i < r, ε i < q) → ∑ i ∈ Finset.range r, ε i * q ^ i < q ^ r := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr; rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih fun i hi ↦ hr i (Nat.lt_succ_of_lt hi)
      have h3 : (ε r + 1) * q ^ r ≤ q * q ^ r := Nat.mul_le_mul_right _ (hr r (Nat.lt_succ_self r))
      rw [Nat.add_mul, one_mul, mul_comm q (q ^ r)] at h3; omega
  have hsum_lt := hbound (k - 1) hε
  have ⟨hle, hlt⟩ := griesmerCeiling_bounds (by omega : 1 ≤ q) k d
  have hσ : σ = griesmerCeiling q k d := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · have hmul : (σ + 1) * q ^ (k - 1) ≤ griesmerCeiling q k d * q ^ (k - 1) :=
        Nat.mul_le_mul_right _ hlt'
      rw [Nat.add_mul, one_mul] at hmul; omega
    · have hmul : (griesmerCeiling q k d + 1) * q ^ (k - 1) ≤ σ * q ^ (k - 1) :=
        Nat.mul_le_mul_right _ hgt'
      rw [Nat.add_mul, one_mul] at hmul; omega
  refine ⟨hσ, ?_⟩; subst hσ
  intro i hi; rw [griesmerDefectDigit_def]
  exact base_q_digits_unique hq (k - 1) ε _ hε (by omega) i hi

private lemma ceilDiv_pow_add_defect_tail {q : ℕ} (hq : 2 ≤ q) {k d j : ℕ} (hj : j < k) :
    (d + q ^ j - 1) / q ^ j +
        ∑ i ∈ Finset.Ico j (k - 1), griesmerDefectDigit q k d i * q ^ (i - j) =
      griesmerCeiling q k d * q ^ (k - 1 - j) := by
  have hpow_pos : 0 < q ^ j := Nat.pow_pos (by omega)
  set m := griesmerCeiling q k d * q ^ (k - 1) - d
  have hsplit := add_sum_griesmerDefectDigit_mul_pow hq k d
  have hlow : ∑ i ∈ Finset.range j, griesmerDefectDigit q k d i * q ^ i = m % q ^ j := by
    simp_rw [griesmerDefectDigit_def]; exact sum_base_q_digits_mod hq j m
  have hrange : ∑ i ∈ Finset.range (k - 1), griesmerDefectDigit q k d i * q ^ i =
      (∑ i ∈ Finset.range j, griesmerDefectDigit q k d i * q ^ i) +
        ∑ i ∈ Finset.Ico j (k - 1), griesmerDefectDigit q k d i * q ^ i :=
    (Finset.sum_range_add_sum_Ico _ (by omega : j ≤ k - 1)).symm
  have hhigh : ∑ i ∈ Finset.Ico j (k - 1), griesmerDefectDigit q k d i * q ^ i =
      q ^ j * ∑ i ∈ Finset.Ico j (k - 1), griesmerDefectDigit q k d i * q ^ (i - j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show q ^ i = q ^ j * q ^ (i - j) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hi).1]]; ring
  have hpow_k : q ^ (k - 1) = q ^ j * q ^ (k - 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ k - 1)]
  set T := ∑ i ∈ Finset.Ico j (k - 1), griesmerDefectDigit q k d i * q ^ (i - j)
  have hT_eq : d + m % q ^ j + q ^ j * T = q ^ j * (griesmerCeiling q k d * q ^ (k - 1 - j)) := by
    have h1 : griesmerCeiling q k d * q ^ (k - 1) =
        q ^ j * (griesmerCeiling q k d * q ^ (k - 1 - j)) := by rw [hpow_k]; ring
    rw [← h1, ← hsplit, hrange, hlow, hhigh, add_assoc]
  have hmod_lt := Nat.mod_lt m hpow_pos
  have hT_le : T ≤ griesmerCeiling q k d * q ^ (k - 1 - j) :=
    Nat.le_of_mul_le_mul_left (by omega : q ^ j * T ≤ _) hpow_pos
  set R := griesmerCeiling q k d * q ^ (k - 1 - j) - T
  have hd_add : d + m % q ^ j = q ^ j * R := by rw [Nat.mul_sub]; omega
  have hceil : (d + q ^ j - 1) / q ^ j = R := by
    rw [show d + q ^ j - 1 = q ^ j * R + (q ^ j - 1 - m % q ^ j) by omega,
      Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt (by omega), add_zero]
  omega

/-- **Griesmer base-`q` length identity (`lemma_parameters_griesmer_code`)**. -/
theorem griesmerBound_add_sum_griesmerDefectDigit {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    (d : ℕ) :
    griesmerBound q k d +
        ∑ i ∈ Finset.range (k - 1),
          griesmerDefectDigit q k d i * qarySimplexLength q (i + 1) =
      griesmerCeiling q k d * qarySimplexLength q k := by
  have hsum_eq := Finset.sum_congr rfl fun j (hj : j ∈ Finset.range k) ↦
    ceilDiv_pow_add_defect_tail hq (Finset.mem_range.mp hj) (d := d)
  rw [Finset.sum_add_distrib, ← griesmerBound_def] at hsum_eq
  have hrhs : ∑ j ∈ Finset.range k, griesmerCeiling q k d * q ^ (k - 1 - j) =
      griesmerCeiling q k d * qarySimplexLength q k := by
    rw [← Finset.mul_sum, qarySimplexLength_def, ← Finset.sum_range_reflect (fun j ↦ q ^ j) k]
  have hlhs : ∑ j ∈ Finset.range k,
        ∑ i ∈ Finset.Ico j (k - 1), griesmerDefectDigit q k d i * q ^ (i - j) =
      ∑ i ∈ Finset.range (k - 1), griesmerDefectDigit q k d i * qarySimplexLength q (i + 1) := by
    have hswap : ∑ j ∈ Finset.range k,
          ∑ i ∈ Finset.Ico j (k - 1), griesmerDefectDigit q k d i * q ^ (i - j) =
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (k - 1),
          if j ≤ i then griesmerDefectDigit q k d i * q ^ (i - j) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; tauto
    rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik := Finset.mem_range.mp hi
    have hflt : (Finset.range k).filter (fun j ↦ j ≤ i) = Finset.range (i + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hflt, ← Finset.mul_sum, qarySimplexLength_def]
    congr 1; rw [← Finset.sum_range_reflect (fun j ↦ q ^ j) (i + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rwa [hlhs, hrhs] at hsum_eq

/-- Equivalent codistance form of `lemma_parameters_griesmer_code`. -/
theorem griesmerBound_sub_add_sum_griesmerDefectDigit {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    (d : ℕ) :
    (griesmerBound q k d - d) +
        ∑ i ∈ Finset.range (k - 1), griesmerDefectDigit q k d i * qarySimplexLength q i =
      griesmerCeiling q k d * qarySimplexLength q (k - 1) := by
  have hd_le : d ≤ griesmerBound q k d := by
    cases k with | zero => omega | succ k' =>
      rw [griesmerBound_succ (by omega : 1 ≤ q)]; exact Nat.le_add_right d _
  have h1 := griesmerBound_add_sum_griesmerDefectDigit hq hk d
  have h2 := add_sum_griesmerDefectDigit_mul_pow hq k d
  have hsum_split :
      ∑ i ∈ Finset.range (k - 1), griesmerDefectDigit q k d i * qarySimplexLength q (i + 1) =
        (∑ i ∈ Finset.range (k - 1), griesmerDefectDigit q k d i * qarySimplexLength q i) +
          ∑ i ∈ Finset.range (k - 1), griesmerDefectDigit q k d i * q ^ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [qarySimplexLength_succ, Nat.mul_add]
  have hsimp_k : qarySimplexLength q k = qarySimplexLength q (k - 1) + q ^ (k - 1) := by
    cases k with | zero => omega | succ k' => exact qarySimplexLength_succ q k'
  rw [hsum_split, hsimp_k, Nat.mul_add] at h1; omega

/-- **Lemma 7(1) (`lemma_griesmer_observations`)**: the residual code of a Griesmer code w.r.t.
a minimum-weight codeword `c ∈ C` is a Griesmer code of dimension `k - 1` and distance
`(d + q - 1) / q`. -/
theorem residualCode_griesmer_of_hammingNorm_eq {F ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {c : ι → F} (hk : 2 ≤ Module.finrank F C)
    (hgriesmer : Fintype.card ι =
      griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist) :
    Module.finrank F (residualCode C c) = Module.finrank F C - 1 ∧
      (residualCode C c : Set (↥(zeroCoords c) → F)).hammingMinDist =
        ((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F ∧
      Fintype.card ↥(zeroCoords c) =
        griesmerBound (Fintype.card F) (Module.finrank F (residualCode C c))
          (residualCode C c : Set (↥(zeroCoords c) → F)).hammingMinDist := by
  have hdim := finrank_residualCode hc hc0 hcw
  have hR_ne : residualCode C c ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hd_ge := ceilDiv_hammingMinDist_le_hammingMinDist_residualCode hc hc0 hcw hk
  have hcardZ : Fintype.card ↥(zeroCoords c) = griesmerBound (Fintype.card F)
      (Module.finrank F C - 1)
      (((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F) := by
    have hrec : griesmerBound (Fintype.card F) (Module.finrank F C)
        (C : Set (ι → F)).hammingMinDist = (C : Set (ι → F)).hammingMinDist +
        griesmerBound (Fintype.card F) (Module.finrank F C - 1)
          (((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F) := by
      have hk_eq : Module.finrank F C = (Module.finrank F C - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      exact griesmerBound_succ Fintype.card_pos (Module.finrank F C - 1) _
    rw [card_zeroCoords_of_hammingNorm_eq hcw, hgriesmer, hrec]; omega
  have hgr_R : griesmerBound (Fintype.card F) (Module.finrank F C - 1)
      (residualCode C c : Set (↥(zeroCoords c) → F)).hammingMinDist ≤
      Fintype.card ↥(zeroCoords c) := by rw [← hdim]; exact griesmerBound_le_card hR_ne
  have hd_eq : (residualCode C c : Set (↥(zeroCoords c) → F)).hammingMinDist =
      ((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F := by
    apply le_antisymm _ hd_ge; by_contra hgt
    have hk1 : Module.finrank F C - 1 = (Module.finrank F C - 2) + 1 := by omega
    have h1 := griesmerBound_succ (q := Fintype.card F) Fintype.card_pos (Module.finrank F C - 2)
      (((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F)
    have h2 := griesmerBound_succ (q := Fintype.card F) Fintype.card_pos (Module.finrank F C - 2)
      (residualCode C c : Set (↥(zeroCoords c) → F)).hammingMinDist
    have hmono := griesmerBound_mono_right (Nat.div_le_div_right (c := Fintype.card F) (by omega :
      ((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F +
          Fintype.card F - 1 ≤
        (residualCode C c : Set (↥(zeroCoords c) → F)).hammingMinDist +
          Fintype.card F - 1)) (Fintype.card F) (Module.finrank F C - 2)
    rw [hk1] at hcardZ hgr_R; rw [h1] at hcardZ; rw [h2] at hgr_R; omega
  exact ⟨hdim, hd_eq, by rw [hdim, hd_eq, hcardZ]⟩

/-- **Lemma 7(2) (`lemma_griesmer_observations`)**: shifting `d` by `r * q ^ (k - 1)` shifts the
Griesmer bound by `r * [k]_q`. -/
theorem griesmerBound_add_mul_pow {q : ℕ} (hq : 1 ≤ q) {k : ℕ} (hk : 1 ≤ k) (d r : ℕ) :
    griesmerBound q k (d + r * q ^ (k - 1)) =
      griesmerBound q k d + r * qarySimplexLength q k := by
  rw [griesmerBound_def, griesmerBound_def, qarySimplexLength_def, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range k, (d + r * q ^ (k - 1) + q ^ j - 1) / q ^ j =
      ∑ j ∈ Finset.range k, ((d + q ^ j - 1) / q ^ j + r * q ^ (k - 1 - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
    have hpow : q ^ (k - 1) = q ^ (k - 1 - j) * q ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    have hpow_pos : 0 < q ^ j := Nat.pow_pos hq
    have hassoc : r * q ^ (k - 1) = (r * q ^ (k - 1 - j)) * q ^ j := by rw [hpow, mul_assoc]
    have heq : d + r * q ^ (k - 1) + q ^ j - 1 =
        (d + q ^ j - 1) + (r * q ^ (k - 1 - j)) * q ^ j := by rw [hassoc]; omega
    rw [heq, Nat.add_mul_div_right _ _ hpow_pos]
  rw [hsum, Finset.sum_add_distrib]
  congr 1; rw [← Finset.sum_range_reflect (fun j ↦ r * q ^ j) k]

/-- **Lemma 7(3) (`lemma_griesmer_observations`)**: for `2 ≤ q` and `m ≤ k - 1`, `q ^ m ∣ d` iff
the first `m` base-`q` Griesmer defect digits vanish. -/
theorem pow_dvd_iff_griesmerDefectDigit_eq_zero {q : ℕ} (hq : 2 ≤ q) {k m : ℕ}
    (hm : m ≤ k - 1) (d : ℕ) : q ^ m ∣ d ↔ ∀ i < m, griesmerDefectDigit q k d i = 0 := by
  have hpow_dvd : q ^ m ∣ q ^ (k - 1) := Nat.pow_dvd_pow q hm
  set Δ := griesmerCeiling q k d * q ^ (k - 1) - d
  have ⟨hle, _⟩ := griesmerCeiling_bounds (by omega : 1 ≤ q) k d
  have hd_iff : q ^ m ∣ d ↔ Δ % q ^ m = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    refine ⟨fun hdvd ↦ Nat.dvd_sub (dvd_mul_of_dvd_right hpow_dvd _) hdvd, fun hΔ ↦ ?_⟩
    rw [← Nat.sub_sub_self hle]; exact Nat.dvd_sub (dvd_mul_of_dvd_right hpow_dvd _) hΔ
  rw [hd_iff, ← sum_base_q_digits_mod hq m Δ]; simp_rw [griesmerDefectDigit_def]
  constructor
  · intro hsum i hi
    have hterm : ((Δ / q ^ i) % q) * q ^ i = 0 := by
      have hle0 := Finset.single_le_sum (f := fun j ↦ ((Δ / q ^ j) % q) * q ^ j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)
      omega
    exact (Nat.mul_eq_zero.mp hterm).resolve_right (Nat.pow_pos (by omega : 0 < q)).ne'
  · intro hall
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hall i (Finset.mem_range.mp hi), zero_mul]

/-- **Lemma 7(3) in full-range form**: `q ^ (k - 1) ∣ d` iff every defect digit vanishes. -/
theorem pow_sub_one_dvd_iff_griesmerDefectDigit_eq_zero {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) :
    q ^ (k - 1) ∣ d ↔ ∀ i < k - 1, griesmerDefectDigit q k d i = 0 :=
  pow_dvd_iff_griesmerDefectDigit_eq_zero hq le_rfl d

/-- **Lemma 7(4) (`lemma_griesmer_observations`)**: for `2 ≤ k`, `4 ∣ d`, `4 ≤ d`,
`griesmerBound 2 k d = griesmerBound 2 k (d - 2) + 3`. -/
theorem griesmerBound_two_eq_sub_two_add_three {k d : ℕ} (hk : 2 ≤ k) (hd4 : 4 ∣ d) (hd : 4 ≤ d) :
    griesmerBound 2 k d = griesmerBound 2 k (d - 2) + 3 := by
  obtain ⟨m, rfl⟩ := hd4; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 k', griesmerBound_succ (by decide : 1 ≤ 2),
    griesmerBound_succ (by decide : 1 ≤ 2), griesmerBound_succ (by decide : 1 ≤ 2),
    griesmerBound_succ (by decide : 1 ≤ 2)]
  have h1 : (4 * m + 2 - 1) / 2 = 2 * m := by omega
  have h2 : (2 * m + 2 - 1) / 2 = m := by omega
  have h3 : (4 * m - 2 + 2 - 1) / 2 = 2 * m - 1 := by omega
  have h4 : (2 * m - 1 + 2 - 1) / 2 = m := by omega
  rw [h1, h2, h3, h4]; omega

end GriesmerParameters

end TauCeti
