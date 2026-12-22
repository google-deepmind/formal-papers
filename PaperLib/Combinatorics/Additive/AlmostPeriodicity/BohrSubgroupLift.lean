module

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import PaperLib.Combinatorics.Additive.RegularBohr.MultiBohr

import PaperLib.Combinatorics.Additive.AlmostPeriodicity.FourierApprox
import PaperLib.Combinatorics.Additive.AlmostPeriodicity.SpectralChang

/-!
# Zero-Width Subgroup Bridge and Lifted Spectral Chang's Lemma for Bohr Specifications

This module bridges general Bohr specifications `AddChar.BohrSpec G` (whose width function is
allowed to vanish on some frequencies) with positive-width multi-width Bohr sets
`AddChar.MultiBohr` on the zero-width annihilator subgroup.

## Main definitions

* `PaperLib.AddChar.BohrSpec.zeroWidthSubgroup`: the subgroup of elements annihilated by every
  zero-width frequency of `B`.
* `PaperLib.AddChar.BohrSpec.posMultiBohr`: the positive-width `MultiBohr` restriction of `B` to
  `zeroWidthSubgroup B`, taking the minimum width over each restriction fiber.

## Main results

* `PaperLib.AddChar.BohrSpec.mem_dilate_toFinset_iff_posMultiBohr`,
  `PaperLib.AddChar.BohrSpec.card_dilate_toFinset_eq_posMultiBohr`, and
  `PaperLib.AddChar.BohrSpec.isRegular_dilate_of_posMultiBohr`: exact membership, cardinality, and
  regularity transfer between `B.dilate ρ` and `(posMultiBohr B).dilate ρ` for `ρ > 0`.
* `PaperLib.AddChar.BohrSpec.exists_regular_dilate_posMultiBohr`: existence of a dilation factor
  `ρ ∈ [c / 2, c]` making both `B.dilate ρ` and `posMultiBohr (B.dilate ρ)` regular.
* `PaperLib.AddChar.BohrSpec.spectral_chang_of_posMultiBohr`: lifted spectral Chang's lemma for
  `BohrSpec G` obtained by applying `PaperLib.AddChar.multiBohr_spectral_chang` on
  `zeroWidthSubgroup B₀` and lifting newly added frequencies back to `G`.
* `PaperLib.AddChar.BohrSpec.abs_expectInner_expectConv_diffConv_sub_le_right` and
  `PaperLib.AddChar.BohrSpec.abs_expectInner_expectConv_diffConv_sub_le_left`: inner-product
  approximation estimates for `ν ∗ (μ_{M₁} ∘ μ_{M₂})` against `1_S` when `M₂` or `M₁` is dense in
  a regular Bohr set.

## References

* T. Schoen and O. Sisask, *Roth's theorem for four variables and additive structures in sums of
  sparse sets*, Forum Math. Sigma 4 (2016), e5.
* T. F. Bloom and O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essential Number Theory 2 (2023), no. 1, 15–44.
* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset AddChar AddChar.BohrSpec

namespace PaperLib.AddChar

namespace BohrSpec

/-! ### Zero-Width Subgroup and Positive-Width Restriction -/

section ZeroWidthSubgroup

variable {G : Type*} [AddCommGroup G]

/-- The subgroup of `G` consisting of all elements annihilated by every zero-width frequency of
`B`. -/
def zeroWidthSubgroup (B : BohrSpec G) : AddSubgroup G where
  carrier := {x : G | ∀ ψ ∈ B.freq, B.width ψ = 0 → ψ x = 1}
  zero_mem' := fun ψ _ _ ↦ ψ.map_zero_eq_one
  add_mem' := fun {a b} ha hb ψ hψ hw ↦ by
    rw [ψ.map_add_eq_mul, ha ψ hψ hw, hb ψ hψ hw, one_mul]
  neg_mem' := fun {a} ha ψ hψ hw ↦ by
    rw [ψ.map_neg_eq_inv, ha ψ hψ hw, inv_one]

/-- Membership characterization for `PaperLib.AddChar.BohrSpec.zeroWidthSubgroup`. -/
@[grind =]
theorem mem_zeroWidthSubgroup_iff {B : BohrSpec G} {x : G} :
    x ∈ (zeroWidthSubgroup B) ↔ ∀ ψ ∈ B.freq, B.width ψ = 0 → ψ x = 1 :=
  Iff.rfl

/-- Every element of `B.toFinset` lies in `(zeroWidthSubgroup B)`. -/
theorem toFinset_subset_zeroWidthSubgroup [Fintype G] (B : BohrSpec G) {x : G}
    (hx : x ∈ B.toFinset) : x ∈ (zeroWidthSubgroup B) := by
  intro ψ hψ hw
  have hnorm : ‖ψ x - 1‖ ≤ B.width ψ := (mem_toFinset_iff.mp hx) ψ hψ
  rw [hw] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Positive dilation preserves the zero-width subgroup of a `BohrSpec`. -/
theorem dilate_zeroWidthSubgroup (B : BohrSpec G) {ρ : ℝ} (hρ : 0 < ρ) :
    (zeroWidthSubgroup (B.dilate ρ)) = (zeroWidthSubgroup B) := by
  ext x
  simp only [mem_zeroWidthSubgroup_iff, dilate_freq, dilate_width_of_nonneg B hρ.le,
    mul_eq_zero, hρ.ne', false_or]

/-- The positive-width `MultiBohr` obtained by restricting the positive-width frequencies of `B`
to `(zeroWidthSubgroup B)`, taking the minimum width on each restriction fiber. -/
noncomputable def posMultiBohr (B : BohrSpec G) : MultiBohr (zeroWidthSubgroup B) :=
  let _ := Classical.decEq (AddChar (zeroWidthSubgroup B) ℂ)
  let _ := Classical.decPred (fun ψ : AddChar G ℂ ↦ 0 < B.width ψ)
  let Γpos : Finset (AddChar G ℂ) := B.freq.filter (fun ψ ↦ 0 < B.width ψ)
  { freq := Γpos.image (fun ψ ↦ ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype)
    width := fun χ ↦
      if h : (Γpos.filter (fun ψ ↦
          ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype = χ)).Nonempty then
        (Γpos.filter (fun ψ ↦
          ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype = χ)).inf' h (fun ψ ↦ B.width ψ)
      else 0 }

/-- Membership characterization for the frequency set of `(posMultiBohr B)`. -/
theorem mem_posMultiBohr_freq_iff (B : BohrSpec G) (χ : AddChar (zeroWidthSubgroup B) ℂ) :
    χ ∈ (posMultiBohr B).freq ↔
      ∃ ψ ∈ B.freq, 0 < B.width ψ ∧ ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype = χ := by
  classical
  simp only [posMultiBohr, mem_image, mem_filter]
  exact ⟨fun ⟨ψ, ⟨hψ, hw⟩, h⟩ ↦ ⟨ψ, hψ, hw, h⟩,
    fun ⟨ψ, hψ, hw, h⟩ ↦ ⟨ψ, ⟨hψ, hw⟩, h⟩⟩

/-- The width of `(posMultiBohr B)` at the restriction of a positive-width frequency `ψ ∈ B.freq`
is at most `B.width ψ`. -/
theorem posMultiBohr_width_le {B : BohrSpec G} {ψ : AddChar G ℂ} (hψ : ψ ∈ B.freq)
    (hw : 0 < B.width ψ) :
    (posMultiBohr B).width (ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype) ≤ B.width ψ := by
  classical
  dsimp only [posMultiBohr]
  have hmem : ψ ∈ (B.freq.filter (fun φ ↦ 0 < B.width φ)).filter
      (fun φ ↦ φ.compAddMonoidHom (zeroWidthSubgroup B).subtype =
        ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hψ, hw⟩, rfl⟩
  have hne : ((B.freq.filter (fun φ ↦ 0 < B.width φ)).filter
      (fun φ ↦ φ.compAddMonoidHom (zeroWidthSubgroup B).subtype =
        ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype)).Nonempty := ⟨ψ, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun φ ↦ B.width φ) hmem

/-- Every frequency `χ ∈ (posMultiBohr B).freq` is attained by some positive-width frequency
`ψ ∈ B.freq` whose width equals `(posMultiBohr B).width χ`. -/
theorem exists_mem_freq_posMultiBohr_width_eq {B : BohrSpec G}
    {χ : AddChar (zeroWidthSubgroup B) ℂ} (hχ : χ ∈ (posMultiBohr B).freq) :
    ∃ ψ ∈ B.freq, 0 < B.width ψ ∧
      ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype = χ ∧
      (posMultiBohr B).width χ = B.width ψ := by
  classical
  obtain ⟨ψ₀, hψ₀, hw₀, hres₀⟩ := (mem_posMultiBohr_freq_iff B χ).mp hχ
  let Γpos := B.freq.filter (fun ψ ↦ 0 < B.width ψ)
  let S := Γpos.filter (fun ψ ↦ ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype = χ)
  have hS : S.Nonempty := ⟨ψ₀, mem_filter.mpr ⟨mem_filter.mpr ⟨hψ₀, hw₀⟩, hres₀⟩⟩
  obtain ⟨ψ, hψS, hψmin⟩ := Finset.exists_mem_eq_inf' hS (fun φ ↦ B.width φ)
  have hψS' : (ψ ∈ B.freq ∧ 0 < B.width ψ) ∧
      ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype = χ := by
    simpa only [S, Γpos, mem_filter] using hψS
  refine ⟨ψ, hψS'.1.1, hψS'.1.2, hψS'.2, ?_⟩
  dsimp only [posMultiBohr]
  simp only [show ((B.freq.filter (fun ψ ↦ 0 < B.width ψ)).filter
      (fun ψ ↦ ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype = χ)).Nonempty from hS, ↓reduceDIte]
  exact hψmin

/-- `(posMultiBohr B)` has strictly positive widths on all its frequencies. -/
theorem posMultiBohr_posWidth (B : BohrSpec G) : (posMultiBohr B).PosWidth := by
  rw [MultiBohr.posWidth_def]
  intro χ hχ
  obtain ⟨ψ, _, hw, _, hweq⟩ := exists_mem_freq_posMultiBohr_width_eq hχ
  exact hweq.symm ▸ hw

/-- The rank of `(posMultiBohr B)` is at most the rank of `B`. -/
theorem posMultiBohr_rank_le (B : BohrSpec G) : (posMultiBohr B).rank ≤ B.rank := by
  classical
  rw [MultiBohr.rank_def, BohrSpec.rank_def]
  exact Finset.card_image_le.trans (Finset.card_filter_le B.freq _)

/-- Exact membership transfer between `(B.dilate ρ).toFinset` and
`((posMultiBohr B).dilate ρ).toFinset` for every `ρ > 0`. -/
theorem mem_dilate_toFinset_iff_posMultiBohr [Fintype G] (B : BohrSpec G)
    [Fintype (zeroWidthSubgroup B)] {ρ : ℝ} (hρ : 0 < ρ) {x : G} :
    x ∈ (B.dilate ρ).toFinset ↔
      ∃ h : (zeroWidthSubgroup B), (h : G) = x ∧ h ∈ ((posMultiBohr B).dilate ρ).toFinset := by
  constructor
  · intro hx
    have hxH : x ∈ (zeroWidthSubgroup B) :=
      dilate_zeroWidthSubgroup B hρ ▸ toFinset_subset_zeroWidthSubgroup (B.dilate ρ) hx
    refine ⟨⟨x, hxH⟩, rfl, MultiBohr.mem_toFinset_iff.mpr fun χ hχ ↦ ?_⟩
    rw [MultiBohr.dilate_freq] at hχ
    obtain ⟨ψ, hψ, _, hres, hweq⟩ := exists_mem_freq_posMultiBohr_width_eq hχ
    have hnorm := (mem_toFinset_iff.mp hx) ψ (by rwa [dilate_freq])
    rw [dilate_width_of_nonneg B hρ.le] at hnorm
    rw [MultiBohr.dilate_width]
    dsimp only
    rw [hweq, ← hres]
    exact hnorm
  · rintro ⟨h, rfl, hh⟩
    rw [mem_toFinset_iff]
    intro ψ hψ
    rw [dilate_freq] at hψ
    rw [dilate_width_of_nonneg B hρ.le]
    rcases eq_or_lt_of_le (B.width_nonneg ψ) with hw0 | hwpos
    · rw [(mem_zeroWidthSubgroup_iff.mp h.property) ψ hψ hw0.symm, sub_self, norm_zero, ← hw0,
        mul_zero]
    · have hχ : ψ.compAddMonoidHom (zeroWidthSubgroup B).subtype ∈
          ((posMultiBohr B).dilate ρ).freq := by
        rw [MultiBohr.dilate_freq, mem_posMultiBohr_freq_iff]
        exact ⟨ψ, hψ, hwpos, rfl⟩
      have hnorm := (MultiBohr.mem_toFinset_iff.mp hh) _ hχ
      rw [MultiBohr.dilate_width] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left (posMultiBohr_width_le hψ hwpos) hρ.le)

/-- Exact cardinality transfer between `(B.dilate ρ).toFinset` and
`((posMultiBohr B).dilate ρ).toFinset` for every `ρ > 0`. -/
theorem card_dilate_toFinset_eq_posMultiBohr [Fintype G] (B : BohrSpec G)
    [Fintype (zeroWidthSubgroup B)] {ρ : ℝ} (hρ : 0 < ρ) :
    #(B.dilate ρ).toFinset = #((posMultiBohr B).dilate ρ).toFinset := by
  symm
  refine Finset.card_bij (fun (h : (zeroWidthSubgroup B)) _ ↦ (h : G))
    (fun h hh ↦ (mem_dilate_toFinset_iff_posMultiBohr B hρ).mpr ⟨h, rfl, hh⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq) fun x hx ↦ ?_
  obtain ⟨h, rfl, hh⟩ := (mem_dilate_toFinset_iff_posMultiBohr B hρ).mp hx
  exact ⟨h, hh, rfl⟩

private lemma isRegular_of_multiBohr_card_eq [Fintype G] {B'' : BohrSpec G} {H : AddSubgroup G}
    [Fintype H] {M : MultiBohr H} (hM_reg : M.IsRegular) (hrank : max M.rank 1 ≤ B''.rank)
    (hcard : ∀ {ρ : ℝ}, 0 < ρ → #(B''.dilate ρ).toFinset = #(M.dilate ρ).toFinset) :
    B''.IsRegular := by
  rw [BohrSpec.isRegular_def]
  intro κ hκ0 hκ1
  have hrank_real : (max M.rank 1 : ℝ) ≤ (B''.rank : ℝ) := by exact_mod_cast hrank
  have hκ_M : |κ| ≤ 1 / (100 * (max M.rank 1 : ℝ)) := by
    rw [abs_of_nonneg hκ0]
    exact hκ1.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hκ_neg_M : |-κ| ≤ 1 / (100 * (max M.rank 1 : ℝ)) := by rwa [abs_neg]
  have hrank_ge1 : (1 : ℝ) ≤ (B''.rank : ℝ) := by exact_mod_cast B''.rank_pos
  have hκ_le_cent : κ ≤ 1 / 100 :=
    hκ1.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hbase : #B''.toFinset = #M.toFinset := by
    simpa only [BohrSpec.dilate_one, MultiBohr.dilate_one] using hcard zero_lt_one
  have hadd : #(B''.dilate (1 + κ)).toFinset = #(M.dilate (1 + κ)).toFinset :=
    hcard (by linarith)
  have hsub : #(B''.dilate (1 - κ)).toFinset = #(M.dilate (1 + (-κ))).toFinset := by
    rw [← sub_eq_add_neg]; exact hcard (by linarith)
  have hhi := hM_reg.card_dilate_le hκ_M
  have hlo := hM_reg.le_card_dilate hκ_neg_M
  rw [abs_of_nonneg hκ0] at hhi
  rw [abs_neg, abs_of_nonneg hκ0] at hlo
  have hM_nn : (0 : ℝ) ≤ (#M.toFinset : ℝ) := Nat.cast_nonneg _
  rw [hadd, hsub, hbase]
  exact ⟨hhi.trans (mul_le_mul_of_nonneg_right (by nlinarith) hM_nn),
    (mul_le_mul_of_nonneg_right (by nlinarith) hM_nn).trans hlo⟩

/-- Regularity of `(posMultiBohr B).dilate ρ` implies regularity of `B.dilate ρ` for every
`ρ > 0`. -/
theorem isRegular_dilate_of_posMultiBohr [Fintype G] (B : BohrSpec G)
    [Fintype (zeroWidthSubgroup B)] {ρ : ℝ} (hρ : 0 < ρ)
    (hreg : ((posMultiBohr B).dilate ρ).IsRegular) :
    (B.dilate ρ).IsRegular := by
  refine isRegular_of_multiBohr_card_eq hreg ?_ fun {t} ht ↦ ?_
  · rw [dilate_rank, MultiBohr.dilate_rank]
    exact max_le (posMultiBohr_rank_le B) B.rank_pos
  · rw [BohrSpec.dilate_dilate B hρ.le,
      card_dilate_toFinset_eq_posMultiBohr B (mul_pos hρ ht),
      MultiBohr.dilate_dilate, mul_comm]

/-! ### Simultaneous Regular Dilation of a BohrSpec and its Positive-Width MultiBohr -/

private lemma posMultiBohr_dilate_rank_eq (B : BohrSpec G) {ρ : ℝ} (hρ : 0 < ρ) :
    (posMultiBohr (B.dilate ρ)).rank = (posMultiBohr B).rank := by
  rw [MultiBohr.rank_def, MultiBohr.rank_def]
  have hsub : (zeroWidthSubgroup (B.dilate ρ)) = (zeroWidthSubgroup B) :=
    dilate_zeroWidthSubgroup B hρ
  let e : (zeroWidthSubgroup B) →+ (zeroWidthSubgroup (B.dilate ρ)) :=
    ⟨⟨fun h ↦ ⟨h.val, hsub.symm ▸ h.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  refine Finset.card_bij (fun χ _ ↦ χ.compAddMonoidHom e) ?_ ?_ ?_
  · intro χ hχ
    rw [mem_posMultiBohr_freq_iff] at hχ ⊢
    obtain ⟨ψ, hψ, hw, rfl⟩ := hχ
    rw [dilate_freq] at hψ
    rw [dilate_width_of_nonneg B hρ.le] at hw
    exact ⟨ψ, hψ, pos_of_mul_pos_right hw hρ.le, by ext h; rfl⟩
  · intro χ₁ _ χ₂ _ heq
    ext h
    exact DFunLike.congr_fun heq ⟨h.val, hsub ▸ h.property⟩
  · intro χ hχ
    obtain ⟨ψ, hψ, hw, rfl⟩ := (mem_posMultiBohr_freq_iff B χ).mp hχ
    refine ⟨ψ.compAddMonoidHom (zeroWidthSubgroup (B.dilate ρ)).subtype, ?_, by ext h; rfl⟩
    rw [mem_posMultiBohr_freq_iff]
    exact ⟨ψ, by rwa [dilate_freq], by rw [dilate_width_of_nonneg B hρ.le]; exact mul_pos hρ hw,
      rfl⟩

/-- For every `BohrSpec G` and every `c > 0`, there exists `ρ ∈ [c / 2, c]` such that both
`B.dilate ρ` and `(posMultiBohr (B.dilate ρ))` are regular. -/
theorem exists_regular_dilate_posMultiBohr [Fintype G] (B : BohrSpec G) {c : ℝ} (hc : 0 < c) :
    ∃ ρ ∈ Set.Icc (c / 2) c,
      (B.dilate ρ).IsRegular ∧
      ∀ [Fintype (zeroWidthSubgroup (B.dilate ρ))], (posMultiBohr (B.dilate ρ)).IsRegular := by
  classical
  let _ : Fintype (zeroWidthSubgroup B) := Fintype.ofFinite _
  obtain ⟨t, ht, hreg_t⟩ :=
    MultiBohr.exists_regular_dilate_between ((posMultiBohr_posWidth B).dilate hc)
  set ρ := c * t
  have hρ : 0 < ρ := mul_pos hc (by linarith [ht.1])
  have hreg_M : ((posMultiBohr B).dilate ρ).IsRegular := by
    have heq : ((posMultiBohr B).dilate c).dilate t = (posMultiBohr B).dilate ρ := by
      rw [MultiBohr.dilate_dilate, mul_comm]
    rwa [heq] at hreg_t
  refine ⟨ρ, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
    isRegular_dilate_of_posMultiBohr B hρ hreg_M, ?_⟩
  intro _
  rw [MultiBohr.isRegular_def]
  refine ⟨posMultiBohr_posWidth (B.dilate ρ), fun κ hκ ↦ ?_⟩
  have hrank_eq : (posMultiBohr (B.dilate ρ)).rank = ((posMultiBohr B).dilate ρ).rank := by
    rw [MultiBohr.dilate_rank, posMultiBohr_dilate_rank_eq B hρ]
  have hκ' : |κ| ≤ 1 / (100 * (max ((posMultiBohr B).dilate ρ).rank 1 : ℝ)) := by
    rwa [← hrank_eq]
  have hge1 : (1 : ℝ) ≤ (max ((posMultiBohr B).dilate ρ).rank 1 : ℝ) := by
    exact_mod_cast le_max_right _ 1
  have hκ_le_cent : |κ| ≤ 1 / 100 :=
    hκ'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h1add_pos : 0 < 1 + κ := by linarith [(abs_le.mp hκ_le_cent).1]
  have hcard_base :
      #(posMultiBohr (B.dilate ρ)).toFinset = #((posMultiBohr B).dilate ρ).toFinset := by
    have h1 := card_dilate_toFinset_eq_posMultiBohr (B.dilate ρ) zero_lt_one
    rw [BohrSpec.dilate_one, MultiBohr.dilate_one] at h1
    rw [← h1, card_dilate_toFinset_eq_posMultiBohr B hρ]
  have hcard_dil :
      #((posMultiBohr (B.dilate ρ)).dilate (1 + κ)).toFinset =
        #(((posMultiBohr B).dilate ρ).dilate (1 + κ)).toFinset := by
    rw [← card_dilate_toFinset_eq_posMultiBohr (B.dilate ρ) h1add_pos,
      BohrSpec.dilate_dilate B hρ.le,
      card_dilate_toFinset_eq_posMultiBohr B (mul_pos hρ h1add_pos),
      MultiBohr.dilate_dilate, mul_comm]
  rw [hrank_eq, hcard_base, hcard_dil]
  exact ⟨hreg_M.le_card_dilate hκ', hreg_M.card_dilate_le hκ'⟩

end ZeroWidthSubgroup

/-! ### Lifted Spectral Chang's Lemma for Bohr Specifications -/

section LiftedSpectralChang

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma card_restrictFinset_eq {B₀ : BohrSpec G} [Fintype (zeroWidthSubgroup B₀)]
    {T : Finset G} [DecidablePred (fun h : (zeroWidthSubgroup B₀) ↦ (h : G) ∈ T)]
    (hT_sub : T ⊆ B₀.toFinset) :
    #(Finset.univ.filter fun h : (zeroWidthSubgroup B₀) ↦ (h : G) ∈ T) = #T :=
  Finset.card_bij (fun (h : (zeroWidthSubgroup B₀)) _ ↦ (h : G))
    (fun _ hh ↦ (mem_filter.mp hh).2) (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun x hx ↦ ⟨⟨x, toFinset_subset_zeroWidthSubgroup B₀ (hT_sub hx)⟩, by simp [hx], rfl⟩)

private lemma charSum_restrictFinset_eq {B₀ : BohrSpec G} [Fintype (zeroWidthSubgroup B₀)]
    {T : Finset G} [DecidablePred (fun h : (zeroWidthSubgroup B₀) ↦ (h : G) ∈ T)]
    (hT_sub : T ⊆ B₀.toFinset) (γ : AddChar G ℂ) :
    (γ.compAddMonoidHom (zeroWidthSubgroup B₀).subtype).charSum
        (Finset.univ.filter fun h : (zeroWidthSubgroup B₀) ↦ (h : G) ∈ T) =
      γ.charSum T := by
  rw [charSum_def, charSum_def]
  exact Finset.sum_bij (fun (h : (zeroWidthSubgroup B₀)) _ ↦ (h : G))
    (fun _ hh ↦ (mem_filter.mp hh).2) (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun x hx ↦ ⟨⟨x, toFinset_subset_zeroWidthSubgroup B₀ (hT_sub hx)⟩, by simp [hx], rfl⟩)
    (fun _ _ ↦ rfl)

private lemma exp_spectral_chang_mono {r₁ r₂ k₀ : ℕ} (hr : r₁ ≤ r₂) (hk₀ : 0 < k₀)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    Real.exp (-4 * (r₂ + k₀ : ℝ) *
        Real.log (16000 * ((r₂ + 1 : ℝ) * (k₀ : ℝ) / θ))) ≤
      Real.exp (-4 * (r₁ + k₀ : ℝ) *
        Real.log (16000 * ((r₁ + 1 : ℝ) * (k₀ : ℝ) / θ))) := by
  apply Real.exp_le_exp.mpr
  have hr_real : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
  have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := Nat.one_le_cast.mpr hk₀
  have harg1_ge1 : (1 : ℝ) ≤ 16000 * ((r₁ + 1 : ℝ) * (k₀ : ℝ) / θ) := by
    have hnum : (1 : ℝ) ≤ (r₁ + 1 : ℝ) * (k₀ : ℝ) := by nlinarith
    have hdiv : (1 : ℝ) ≤ (r₁ + 1 : ℝ) * (k₀ : ℝ) / θ := (le_div_iff₀ hθ₀).mpr (by linarith)
    linarith
  have harg_le : 16000 * ((r₁ + 1 : ℝ) * (k₀ : ℝ) / θ) ≤
      16000 * ((r₂ + 1 : ℝ) * (k₀ : ℝ) / θ) := by gcongr
  have hlog1_nn : 0 ≤ Real.log (16000 * ((r₁ + 1 : ℝ) * (k₀ : ℝ) / θ)) :=
    Real.log_nonneg harg1_ge1
  have hlog_le := Real.log_le_log (by linarith) harg_le
  have hprod_le : (r₁ + k₀ : ℝ) * Real.log (16000 * ((r₁ + 1 : ℝ) * (k₀ : ℝ) / θ)) ≤
      (r₂ + k₀ : ℝ) * Real.log (16000 * ((r₂ + 1 : ℝ) * (k₀ : ℝ) / θ)) :=
    mul_le_mul (by linarith) hlog_le hlog1_nn (by positivity)
  linarith

/-- **Lifted Bohr-specification spectral Chang's lemma**: given a `BohrSpec G` whose positive-width
restriction `(posMultiBohr B₀)` on `(zeroWidthSubgroup B₀)` is regular, and a nonempty subset
`T ⊆ B₀.toFinset` of relative density `δ = #T / #B₀.toFinset`, for any `η, θ ∈ (0, 1]` with
`k₀ = ⌈16 * η⁻¹ ^ 2 * Real.log (4 / δ)⌉₊ + 1`, there exists a regular sub-Bohr specification
`B'' ≤ B₀` of rank at most `B₀.rank + k₀`, cardinality at least
`exp (-4 * (B₀.rank + k₀) * log (16000 * ((B₀.rank + 1) * k₀ / θ))) * #B₀.toFinset`, such that
`‖γ t - 1‖ ≤ θ` for every `γ ∈ largeSpectrum T η` and `t ∈ B''.toFinset`. -/
theorem spectral_chang_of_posMultiBohr (B₀ : BohrSpec G) [Fintype (zeroWidthSubgroup B₀)]
    (hreg : (posMultiBohr B₀).IsRegular)
    (T : Finset G) (hT_sub : T ⊆ B₀.toFinset) (hT_ne : T.Nonempty)
    {η θ : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    let δ : ℝ := (#T : ℝ) / (#B₀.toFinset : ℝ)
    let k₀ : ℕ := ⌈16 * η⁻¹ ^ 2 * Real.log (4 / δ)⌉₊ + 1
    ∃ B'' : BohrSpec G,
      B''.IsRegular ∧
      B'' ≤ B₀ ∧
      B''.rank ≤ B₀.rank + k₀ ∧
      Real.exp (-4 * (B₀.rank + k₀ : ℝ) *
          Real.log (16000 * ((B₀.rank + 1 : ℝ) * (k₀ : ℝ) / θ))) *
        (#B₀.toFinset : ℝ) ≤ (#B''.toFinset : ℝ) ∧
      ∀ γ ∈ largeSpectrum T η, ∀ t ∈ B''.toFinset, ‖γ t - 1‖ ≤ θ := by
  classical
  intro δ k₀
  let H := (zeroWidthSubgroup B₀)
  let B_H := (posMultiBohr B₀)
  let T_H : Finset H := Finset.univ.filter fun h : H ↦ (h : G) ∈ T
  have hT_H_card : #T_H = #T := card_restrictFinset_eq hT_sub
  have hB_H_card : #B_H.toFinset = #B₀.toFinset := by
    have h := card_dilate_toFinset_eq_posMultiBohr B₀ zero_lt_one
    rw [BohrSpec.dilate_one, MultiBohr.dilate_one] at h
    exact h.symm
  have hT_H_sub : T_H ⊆ B_H.toFinset := by
    intro h hh
    have hxB : (h : G) ∈ (B₀.dilate 1).toFinset := by
      rw [BohrSpec.dilate_one]; exact hT_sub (mem_filter.mp hh).2
    obtain ⟨h', hh'eq, hh'mem⟩ := (mem_dilate_toFinset_iff_posMultiBohr B₀ zero_lt_one).mp hxB
    rw [← Subtype.ext hh'eq]
    rwa [MultiBohr.dilate_one] at hh'mem
  have hT_H_ne : T_H.Nonempty := by
    obtain ⟨x, hx⟩ := hT_ne
    exact ⟨⟨x, toFinset_subset_zeroWidthSubgroup B₀ (hT_sub hx)⟩, by simp [T_H, hx]⟩
  obtain ⟨B''', hB'''_reg, hB'''_freq, hB'''_rank, _, hB'''_width, hB'''_card, hB'''_spec⟩ :=
    multiBohr_spectral_chang B_H hreg T_H hT_H_sub hT_H_ne hη₀ hη₁ hθ₀ hθ₁
  have hk₀_eq : ⌈16 * η⁻¹ ^ 2 * Real.log (4 / ((#T_H : ℝ) / (#B_H.toFinset : ℝ)))⌉₊ + 1 = k₀ := by
    simp only [k₀, δ, hT_H_card, hB_H_card]
  rw [hk₀_eq] at hB'''_rank hB'''_card
  choose ext hext using surjective_restrict_addSubgroup H
  have hext' : ∀ χ : AddChar H ℂ, (ext χ).compAddMonoidHom H.subtype = χ := hext
  have hext_inj : Function.Injective ext := fun χ₁ χ₂ h ↦ by rw [← hext' χ₁, ← hext' χ₂, h]
  let Γ₀ := B₀.freq.filter (fun ψ ↦ B₀.width ψ = 0)
  let S_new : Finset (AddChar H ℂ) :=
    if Γ₀.Nonempty then (B'''.freq \ B_H.freq).erase 0 else B'''.freq \ B_H.freq
  let Λ_lift : Finset (AddChar G ℂ) := S_new.image ext
  have hS_new_sub : S_new ⊆ B'''.freq \ B_H.freq := by
    dsimp only [S_new]; split_ifs
    · exact Finset.erase_subset 0 _
    · exact Subset.rfl
  have hdisj : Disjoint B₀.freq Λ_lift := by
    rw [Finset.disjoint_left]
    intro ψ hψB₀ hψΛ
    obtain ⟨χ, hχS, rfl⟩ := mem_image.mp hψΛ
    have hχ_not : χ ∉ B_H.freq := (mem_sdiff.mp (hS_new_sub hχS)).2
    rcases eq_or_lt_of_le (B₀.width_nonneg (ext χ)) with hw0 | hwpos
    · have hΓ₀ : Γ₀.Nonempty := ⟨ext χ, mem_filter.mpr ⟨hψB₀, hw0.symm⟩⟩
      have hχ0 : χ = 0 := by
        ext h; rw [← hext' χ]
        exact (mem_zeroWidthSubgroup_iff.mp h.property) (ext χ) hψB₀ hw0.symm
      rw [hχ0] at hχS
      simp only [S_new, hΓ₀, ↓reduceIte, mem_erase, ne_eq, not_true_eq_false, false_and] at hχS
    · exact hχ_not ((mem_posMultiBohr_freq_iff B₀ χ).mpr ⟨ext χ, hψB₀, hwpos, hext' χ⟩)
  have hres_mem : ∀ ψ ∈ B₀.freq ∪ Λ_lift, ¬(ψ ∈ B₀.freq ∧ B₀.width ψ = 0) →
      ψ.compAddMonoidHom H.subtype ∈ B'''.freq := by
    intro ψ hψ hnot0
    rcases mem_union.mp hψ with hψB₀ | hψΛ
    · have hwpos : 0 < B₀.width ψ :=
        lt_of_le_of_ne (B₀.width_nonneg ψ) (fun hw ↦ hnot0 ⟨hψB₀, hw.symm⟩)
      exact hB'''_freq ((mem_posMultiBohr_freq_iff B₀ _).mpr ⟨ψ, hψB₀, hwpos, rfl⟩)
    · obtain ⟨χ, hχS, rfl⟩ := mem_image.mp hψΛ
      rw [hext' χ]; exact (mem_sdiff.mp (hS_new_sub hχS)).1
  let B'' : BohrSpec G :=
    { freq := B₀.freq ∪ Λ_lift
      freq_nonempty := B₀.freq_nonempty.mono Finset.subset_union_left
      width := fun ψ ↦
        if ψ ∈ B₀.freq ∪ Λ_lift ∧ ¬(ψ ∈ B₀.freq ∧ B₀.width ψ = 0) then
          B'''.width (ψ.compAddMonoidHom H.subtype)
        else 0
      width_nonneg := fun ψ ↦ by
        split_ifs with h
        · exact hB'''_reg.nonnegWidth _ (hres_mem ψ h.1 h.2)
        · exact le_rfl
      width_eq_zero_of_notMem := fun ψ hψ ↦ by simp [hψ] }
  have hB''_le : B'' ≤ B₀ := by
    rw [BohrSpec.le_def]
    refine ⟨Finset.subset_union_left, fun ψ hψ ↦ ?_⟩
    dsimp only [B'']; split_ifs with h
    · have hwpos : 0 < B₀.width ψ :=
        lt_of_le_of_ne (B₀.width_nonneg ψ) (fun hw ↦ h.2 ⟨hψ, hw.symm⟩)
      have hχ_mem : ψ.compAddMonoidHom H.subtype ∈ B_H.freq :=
        (mem_posMultiBohr_freq_iff B₀ _).mpr ⟨ψ, hψ, hwpos, rfl⟩
      exact (hB'''_width _ hχ_mem).trans (posMultiBohr_width_le hψ hwpos)
    · exact B₀.width_nonneg ψ
  have hB''_rank_eq : B''.rank = B₀.rank + #S_new := by
    rw [BohrSpec.rank_def, BohrSpec.rank_def]
    dsimp only [B'']
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S_new hext_inj]
  have hB''_rank_le : B''.rank ≤ B₀.rank + k₀ := by
    rw [hB''_rank_eq]
    have h1 : #S_new ≤ #(B'''.freq \ B_H.freq) := Finset.card_le_card hS_new_sub
    have h2 : #(B'''.freq \ B_H.freq) = B'''.rank - B_H.rank := by
      rw [MultiBohr.rank_def, MultiBohr.rank_def, Finset.card_sdiff_of_subset hB'''_freq]
    omega
  have hrank_ge_B''' : max B'''.rank 1 ≤ B''.rank := by
    refine max_le ?_ B''.rank_pos
    rw [hB''_rank_eq, BohrSpec.rank_def]
    let Γpos := B₀.freq.filter (fun ψ ↦ 0 < B₀.width ψ)
    have hsplit : #B₀.freq = #Γ₀ + #Γpos := by
      have hdisj0 : Disjoint Γ₀ Γpos := Finset.disjoint_left.mpr fun ψ h0 hp ↦
        (ne_of_gt (mem_filter.mp hp).2) (mem_filter.mp h0).2
      have hunion : Γ₀ ∪ Γpos = B₀.freq := by
        ext ψ; simp only [Γ₀, Γpos, mem_union, mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
          (eq_or_lt_of_le (B₀.width_nonneg ψ)).elim (fun hw ↦ Or.inl ⟨h, hw.symm⟩)
            (fun hw ↦ Or.inr ⟨h, hw⟩)⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj0]
    have hBH_le : B_H.rank ≤ #Γpos := Finset.card_image_le
    have hB'''_split : B'''.rank = B_H.rank + #(B'''.freq \ B_H.freq) := by
      rw [MultiBohr.rank_def, MultiBohr.rank_def, Finset.card_sdiff_of_subset hB'''_freq]
      have := Finset.card_le_card hB'''_freq; omega
    rw [hB'''_split, hsplit]
    by_cases hΓ₀ : Γ₀.Nonempty
    · have hΓ₀_pos : 1 ≤ #Γ₀ := hΓ₀.card_pos
      have hS_le : #(B'''.freq \ B_H.freq) ≤ #S_new + 1 := by
        rw [show S_new = (B'''.freq \ B_H.freq).erase 0 by simp [S_new, hΓ₀]]
        by_cases h0 : (0 : AddChar H ℂ) ∈ B'''.freq \ B_H.freq
        · have := Finset.card_erase_add_one h0; omega
        · rw [Finset.erase_eq_of_notMem h0]; omega
      omega
    · rw [show S_new = B'''.freq \ B_H.freq by simp [S_new, hΓ₀]]; omega
  have hmem_dilate : ∀ {ρ : ℝ}, 0 < ρ → ∀ x : G,
      x ∈ (B''.dilate ρ).toFinset ↔ ∃ h : H, (h : G) = x ∧ h ∈ (B'''.dilate ρ).toFinset := by
    intro ρ hρ x
    constructor
    · intro hx
      have hxH : x ∈ H := by
        intro ψ hψ hw0
        have hnorm := (mem_toFinset_iff.mp hx) ψ (by rw [dilate_freq]; exact mem_union_left _ hψ)
        rw [dilate_width_of_nonneg B'' hρ.le] at hnorm
        have hB''_w0 : B''.width ψ = 0 := by simp [B'', hψ, hw0]
        rw [hB''_w0, mul_zero] at hnorm
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
      refine ⟨⟨x, hxH⟩, rfl, MultiBohr.mem_toFinset_iff.mpr fun χ hχ ↦ ?_⟩
      rw [MultiBohr.dilate_freq] at hχ
      rw [MultiBohr.dilate_width]
      dsimp only
      by_cases hχBH : χ ∈ B_H.freq
      · obtain ⟨ψ, hψB₀, hwpos, hres, _⟩ := exists_mem_freq_posMultiBohr_width_eq hχBH
        have hnorm := (mem_toFinset_iff.mp hx) ψ (by rw [dilate_freq]; exact mem_union_left _ hψB₀)
        rw [dilate_width_of_nonneg B'' hρ.le] at hnorm
        have hw_eq : B''.width ψ = B'''.width χ := by
          have hc : ψ ∈ B₀.freq ∪ Λ_lift ∧ ¬(ψ ∈ B₀.freq ∧ B₀.width ψ = 0) :=
            ⟨mem_union_left _ hψB₀, fun hc ↦ (ne_of_gt hwpos) hc.2⟩
          change (if ψ ∈ B₀.freq ∪ Λ_lift ∧ ¬(ψ ∈ B₀.freq ∧ B₀.width ψ = 0) then
            B'''.width (ψ.compAddMonoidHom H.subtype) else 0) = B'''.width χ
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc))]
          exact congr_arg B'''.width hres
        rw [← hw_eq, ← hres]
        exact hnorm
      · by_cases hχS : χ ∈ S_new
        · have hψΛ : ext χ ∈ Λ_lift := mem_image.mpr ⟨χ, hχS, rfl⟩
          have hnorm := (mem_toFinset_iff.mp hx) (ext χ)
            (by rw [dilate_freq]; exact mem_union_right _ hψΛ)
          rw [dilate_width_of_nonneg B'' hρ.le] at hnorm
          have hnotB₀ : ext χ ∉ B₀.freq := Finset.disjoint_right.mp hdisj hψΛ
          have hw_eq : B''.width (ext χ) = B'''.width χ := by
            have hc : ext χ ∈ B₀.freq ∪ Λ_lift ∧ ¬(ext χ ∈ B₀.freq ∧ B₀.width (ext χ) = 0) :=
              ⟨mem_union_right _ hψΛ, fun hc ↦ hnotB₀ hc.1⟩
            simp [B'', hc, hext' χ]
          have hval : χ ⟨x, hxH⟩ = ext χ x := by
            simpa only [AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype] using
              DFunLike.congr_fun (hext' χ).symm ⟨x, hxH⟩
          rwa [hval, ← hw_eq]
        · have hχ0 : χ = 0 := by
            have hχ_sdiff : χ ∈ B'''.freq \ B_H.freq := mem_sdiff.mpr ⟨hχ, hχBH⟩
            dsimp only [S_new] at hχS; split_ifs at hχS
            · by_contra hne; exact hχS (mem_erase.mpr ⟨hne, hχ_sdiff⟩)
            · exact False.elim (hχS hχ_sdiff)
          rw [hχ0, show (0 : AddChar H ℂ) ⟨x, hxH⟩ = 1 from rfl, sub_self, norm_zero]
          exact mul_nonneg hρ.le (hB'''_reg.nonnegWidth _ (hχ0 ▸ hχ))
    · rintro ⟨h, rfl, hh⟩
      rw [mem_toFinset_iff]
      intro ψ hψ
      rw [dilate_freq] at hψ
      rw [dilate_width_of_nonneg B'' hρ.le]
      by_cases h0 : ψ ∈ B₀.freq ∧ B₀.width ψ = 0
      · rw [(mem_zeroWidthSubgroup_iff.mp h.property) ψ h0.1 h0.2, sub_self, norm_zero]
        exact mul_nonneg hρ.le (B''.width_nonneg ψ)
      · have hnorm := (MultiBohr.mem_toFinset_iff.mp hh) _
          (by rw [MultiBohr.dilate_freq]; exact hres_mem ψ hψ h0)
        rw [MultiBohr.dilate_width] at hnorm
        rwa [show B''.width ψ = B'''.width (ψ.compAddMonoidHom H.subtype) by simp [B'', hψ, h0]]
  have hcard_dilate : ∀ {ρ : ℝ}, 0 < ρ →
      #(B''.dilate ρ).toFinset = #(B'''.dilate ρ).toFinset := fun {ρ} hρ ↦ by
    symm
    refine Finset.card_bij (fun (h : H) _ ↦ (h : G))
      (fun h hh ↦ (hmem_dilate hρ (h : G)).mpr ⟨h, rfl, hh⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq) fun x hx ↦ ?_
    obtain ⟨h, rfl, hh⟩ := (hmem_dilate hρ x).mp hx
    exact ⟨h, hh, rfl⟩
  have hcard_base : #B''.toFinset = #B'''.toFinset := by
    simpa only [BohrSpec.dilate_one, MultiBohr.dilate_one] using hcard_dilate zero_lt_one
  refine ⟨B'', isRegular_of_multiBohr_card_eq hB'''_reg hrank_ge_B''' hcard_dilate,
    hB''_le, hB''_rank_le, ?_, ?_⟩
  · have hexp_le := exp_spectral_chang_mono (k₀ := k₀) (posMultiBohr_rank_le B₀)
      (Nat.succ_pos _) hθ₀ hθ₁
    calc
      Real.exp (-4 * (B₀.rank + k₀ : ℝ) *
          Real.log (16000 * ((B₀.rank + 1 : ℝ) * (k₀ : ℝ) / θ))) * (#B₀.toFinset : ℝ)
        ≤ Real.exp (-4 * (B_H.rank + k₀ : ℝ) *
            Real.log (16000 * ((B_H.rank + 1 : ℝ) * (k₀ : ℝ) / θ))) * (#B_H.toFinset : ℝ) := by
            rw [hB_H_card]; exact mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
      _ ≤ (#B'''.toFinset : ℝ) := hB'''_card
      _ = (#B''.toFinset : ℝ) := by rw [hcard_base]
  · intro γ hγ t ht
    obtain ⟨h, rfl, hh⟩ := (hmem_dilate zero_lt_one t).mp (by rwa [BohrSpec.dilate_one])
    rw [MultiBohr.dilate_one] at hh
    have hχ : γ.compAddMonoidHom H.subtype ∈ largeSpectrum T_H η := by
      rw [mem_largeSpectrum_iff] at hγ ⊢
      rwa [hT_H_card, charSum_restrictFinset_eq hT_sub γ]
    exact hB'''_spec _ hχ h hh

end LiftedSpectralChang

/-! ### Small-Density Bohr Convolution Inner-Product Approximations -/

section SmallDensityApprox

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma expectLinfNorm_expectConv_le_one [Nonempty G] {μ f : G → ℝ}
    (hμ : IsProbDist μ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    expectLinfNorm (expectConv μ f) ≤ 1 := by
  obtain ⟨hμ_nn, hμ_sum⟩ := (isProbDist_def μ).mp hμ
  rw [expectLinfNorm_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [abs_of_nonneg (expectConv_nonneg hμ_nn hf0 x), expectConv_apply]
  calc
    𝔼 y : G, μ y * f (x - y)
      ≤ 𝔼 y : G, μ y * 1 := Finset.expect_le_expect fun y _ ↦
          mul_le_mul_of_nonneg_left (hf1 (x - y)) (hμ_nn y)
    _ = 1 := by simp only [mul_one]; exact hμ_sum

private lemma expectLinfNorm_diffConv_le_one [Nonempty G] {f μ : G → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hμ : IsProbDist μ) :
    expectLinfNorm (diffConv f μ) ≤ 1 := by
  obtain ⟨hμ_nn, hμ_sum⟩ := (isProbDist_def μ).mp hμ
  rw [expectLinfNorm_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [abs_of_nonneg (diffConv_nonneg hf0 hμ_nn x), diffConv_apply]
  calc
    𝔼 y : G, f y * μ (x + y)
      ≤ 𝔼 y : G, 1 * μ (x + y) := Finset.expect_le_expect fun y _ ↦
          mul_le_mul_of_nonneg_right (hf1 y) (hμ_nn (x + y))
    _ = 𝔼 z : G, μ z := by
          simp only [one_mul]; exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
    _ = 1 := hμ_sum

private lemma expectInner_diffConv_eq_expectConv_left (μ₁ μ₂ s : G → ℝ) :
    expectInner (diffConv μ₁ μ₂) s = expectInner (expectConv μ₁ s) μ₂ := by
  rw [expectInner_def, expectInner_def]
  simp only [diffConv_apply, expectConv_apply, Finset.expect_mul]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  ring

private lemma expectInner_expectConv_diffConv_eq_right (ν μ₁ μ₂ s : G → ℝ) :
    expectInner (expectConv ν (diffConv μ₁ μ₂)) s =
      expectInner (expectConv (expectConv μ₁ s) (fun w ↦ ν (-w))) μ₂ := by
  rw [expectInner_def, expectInner_def]
  simp only [expectConv_apply, diffConv_apply, Finset.expect_mul, Finset.mul_expect]
  calc
    𝔼 x : G, 𝔼 w : G, 𝔼 y : G, ν w * (μ₁ y * μ₂ (x - w + y)) * s x
      = 𝔼 w : G, 𝔼 y : G, 𝔼 x : G, ν w * (μ₁ y * μ₂ (x - w + y)) * s x := by
          rw [Finset.expect_comm]
          exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]
    _ = 𝔼 w : G, 𝔼 y : G, 𝔼 z : G, ν w * (μ₁ y * μ₂ z) * s (z + w - y) := by
          refine Finset.expect_congr rfl fun w _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
          refine Fintype.expect_equiv (Equiv.addRight (-w + y)) _ _ fun x ↦ ?_
          simp only [Equiv.coe_addRight]
          congr 2 <;> abel_nf
    _ = 𝔼 z : G, 𝔼 u : G, 𝔼 y : G, μ₁ y * s (u - y) * ν (-(z - u)) * μ₂ z := by
          rw [Finset.expect_comm]
          have h1 : (𝔼 y : G, 𝔼 w : G, 𝔼 z : G, ν w * (μ₁ y * μ₂ z) * s (z + w - y)) =
              𝔼 y : G, 𝔼 z : G, 𝔼 w : G, ν w * (μ₁ y * μ₂ z) * s (z + w - y) :=
            Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]
          rw [h1, Finset.expect_comm]
          refine Finset.expect_congr rfl fun z _ ↦ ?_
          rw [Finset.expect_comm]
          refine Fintype.expect_equiv (Equiv.addLeft z) _ _ fun w ↦
            Finset.expect_congr rfl fun y _ ↦ ?_
          simp only [Equiv.coe_addLeft]
          rw [show -(z - (z + w)) = w by abel]; ring

private lemma expectInner_diffConv_eq_right (μ₁ μ₂ s : G → ℝ) :
    expectInner (diffConv μ₁ μ₂) s = expectInner (diffConv s μ₂) μ₁ := by
  rw [expectInner_def, expectInner_def]
  simp only [diffConv_apply, Finset.expect_mul]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
  rw [add_comm x y]; ring

private lemma expectInner_expectConv_diffConv_eq_left (ν μ₁ μ₂ s : G → ℝ) :
    expectInner (expectConv ν (diffConv μ₁ μ₂)) s =
      expectInner (expectConv (diffConv s μ₂) ν) μ₁ := by
  rw [expectInner_def, expectInner_def]
  simp only [expectConv_apply, diffConv_apply, Finset.expect_mul, Finset.mul_expect]
  calc
    𝔼 x : G, 𝔼 w : G, 𝔼 y : G, ν w * (μ₁ y * μ₂ (x - w + y)) * s x
      = 𝔼 y : G, 𝔼 w : G, 𝔼 x : G, ν w * (μ₁ y * μ₂ (x - w + y)) * s x := by
          rw [Finset.expect_comm]
          have h1 : (𝔼 w : G, 𝔼 x : G, 𝔼 y : G, ν w * (μ₁ y * μ₂ (x - w + y)) * s x) =
              𝔼 w : G, 𝔼 y : G, 𝔼 x : G, ν w * (μ₁ y * μ₂ (x - w + y)) * s x :=
            Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]
          rw [h1, Finset.expect_comm]
    _ = 𝔼 y : G, 𝔼 u : G, 𝔼 x : G, s x * μ₂ (u + x) * ν (y - u) * μ₁ y := by
          refine Finset.expect_congr rfl fun y _ ↦
            Fintype.expect_equiv (Equiv.subLeft y) _ _ fun w ↦
              Finset.expect_congr rfl fun x _ ↦ ?_
          simp only [Equiv.subLeft_apply]
          rw [show y - (y - w) = w by abel, show y - w + x = x - w + y by abel]; ring

private lemma abs_expectInner_sub_le_of_subset [Nonempty G] {B : BohrSpec G} (hB : B.IsRegular)
    {M : Finset G} (hM : M.Nonempty) (hM_sub : M ⊆ B.toFinset)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) {ν' : G → ℝ} (hν' : IsProbDist ν')
    (hsupp' : ∀ y, ν' y ≠ 0 → y ∈ (B.dilate ρ).toFinset)
    {f : G → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |expectInner (expectConv f ν') (normalizedIndicator M) -
        expectInner f (normalizedIndicator M)| ≤
      4 * (1 - (#M : ℝ) / (#B.toFinset : ℝ)) + 200 * ρ * (B.rank : ℝ) := by
  let μM := normalizedIndicator M
  let μB := normalizedIndicator B.toFinset
  have hf_linf : expectLinfNorm f ≤ 1 := by
    rw [expectLinfNorm_def]
    exact Finset.sup'_le _ _ fun x _ ↦ by rw [abs_of_nonneg (hf0 x)]; exact hf1 x
  have hconv_linf : expectLinfNorm (expectConv f ν') ≤ 1 := by
    rw [expectConv_comm]; exact expectLinfNorm_expectConv_le_one hν' hf0 hf1
  have hl1 : expectLpNorm 1 (μM - μB) ≤ 2 * (1 - (#M : ℝ) / (#B.toFinset : ℝ)) :=
    expectLpNorm_one_normalizedIndicator_sub_le hM hM_sub
  have hl1_nn : 0 ≤ expectLpNorm 1 (μM - μB) := by
    rw [expectLpNorm_one]; exact Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  have hterm1 : |expectInner (expectConv f ν') (μM - μB)| ≤
      2 * (1 - (#M : ℝ) / (#B.toFinset : ℝ)) :=
    (abs_expectInner_le_expectLinfNorm_mul_expectLpNorm_one _ _).trans
      ((mul_le_mul hconv_linf hl1 hl1_nn zero_le_one).trans_eq (one_mul _))
  have hterm2 : |expectInner (expectConv f ν') μB - expectInner f μB| ≤
      200 * ρ * (B.rank : ℝ) := by
    have hbohr := abs_expectInner_expectConv_sub_le hB hρ0 hν' hsupp' f
    have hmul : 200 * expectLinfNorm f * ρ * (B.rank : ℝ) ≤ 200 * 1 * ρ * (B.rank : ℝ) := by
      gcongr
    linarith
  have hterm3 : |expectInner f (μM - μB)| ≤ 2 * (1 - (#M : ℝ) / (#B.toFinset : ℝ)) :=
    (abs_expectInner_le_expectLinfNorm_mul_expectLpNorm_one _ _).trans
      ((mul_le_mul hf_linf hl1 hl1_nn zero_le_one).trans_eq (one_mul _))
  have hsplit : expectInner (expectConv f ν') μM - expectInner f μM =
      expectInner (expectConv f ν') (μM - μB) +
        (expectInner (expectConv f ν') μB - expectInner f μB) -
        expectInner f (μM - μB) := by
    have h1 : expectInner (expectConv f ν') (μM - μB) =
        expectInner (expectConv f ν') μM - expectInner (expectConv f ν') μB := by
      rw [expectInner_comm, expectInner_sub_left, expectInner_comm μM, expectInner_comm μB]
    have h2 : expectInner f (μM - μB) = expectInner f μM - expectInner f μB := by
      rw [expectInner_comm, expectInner_sub_left, expectInner_comm μM, expectInner_comm μB]
    linarith
  rw [hsplit]
  have htri1 := abs_sub (expectInner (expectConv f ν') (μM - μB) +
      (expectInner (expectConv f ν') μB - expectInner f μB)) (expectInner f (μM - μB))
  have htri2 := abs_add_le (expectInner (expectConv f ν') (μM - μB))
      (expectInner (expectConv f ν') μB - expectInner f μB)
  linarith

/-- Right-side Bohr dilation approximation for the inner product of `ν ∗ (μ_{M₁} ∘ μ_{M₂})`
with `1_S` when `M₂ ⊆ B'.toFinset` and `B'` is regular. -/
theorem abs_expectInner_expectConv_diffConv_sub_le_right {B' : BohrSpec G} (hB' : B'.IsRegular)
    {M₁ M₂ : Finset G} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (hM₂_sub : M₂ ⊆ B'.toFinset)
    (S : Finset G) {ρ : ℝ} (hρ0 : 0 ≤ ρ) {ν : G → ℝ} (hν : IsProbDist ν)
    (hsupp : ∀ y, ν y ≠ 0 → y ∈ (B'.dilate ρ).toFinset) :
    |expectInner (expectConv ν (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
        (indicatorFun S) -
      expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S)| ≤
      4 * (1 - (#M₂ : ℝ) / (#B'.toFinset : ℝ)) + 200 * ρ * (B'.rank : ℝ) := by
  have : Nonempty G := ⟨hM₁.choose⟩
  rw [expectInner_expectConv_diffConv_eq_right, expectInner_diffConv_eq_expectConv_left]
  let f : G → ℝ := expectConv (normalizedIndicator M₁) (indicatorFun S)
  have hf0 : ∀ x, 0 ≤ f x :=
    expectConv_nonneg (normalizedIndicator_nonneg M₁) (indicatorFun_nonneg S)
  have hf1 : ∀ x, f x ≤ 1 := fun x ↦ (le_abs_self (f x)).trans
    ((abs_apply_le_expectLinfNorm f x).trans
      (expectLinfNorm_expectConv_le_one (isProbDist_normalizedIndicator hM₁)
        (indicatorFun_nonneg S) (indicatorFun_le_one S)))
  exact abs_expectInner_sub_le_of_subset hB' hM₂ hM₂_sub hρ0 (isProbDist_neg hν)
    (fun y hy ↦ neg_mem_toFinset_iff.mp (hsupp (-y) hy)) hf0 hf1

/-- Left-side Bohr dilation approximation for the inner product of `ν ∗ (μ_{M₁} ∘ μ_{M₂})`
with `1_S` when `M₁ ⊆ B.toFinset` and `B` is regular. -/
theorem abs_expectInner_expectConv_diffConv_sub_le_left {B : BohrSpec G} (hB : B.IsRegular)
    {M₁ M₂ : Finset G} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (hM₁_sub : M₁ ⊆ B.toFinset)
    (S : Finset G) {ρ : ℝ} (hρ0 : 0 ≤ ρ) {ν : G → ℝ} (hν : IsProbDist ν)
    (hsupp : ∀ y, ν y ≠ 0 → y ∈ (B.dilate ρ).toFinset) :
    |expectInner (expectConv ν (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
        (indicatorFun S) -
      expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S)| ≤
      4 * (1 - (#M₁ : ℝ) / (#B.toFinset : ℝ)) + 200 * ρ * (B.rank : ℝ) := by
  have : Nonempty G := ⟨hM₁.choose⟩
  rw [expectInner_expectConv_diffConv_eq_left, expectInner_diffConv_eq_right]
  let g : G → ℝ := diffConv (indicatorFun S) (normalizedIndicator M₂)
  have hg0 : ∀ x, 0 ≤ g x :=
    diffConv_nonneg (indicatorFun_nonneg S) (normalizedIndicator_nonneg M₂)
  have hg1 : ∀ x, g x ≤ 1 := fun x ↦ (le_abs_self (g x)).trans
    ((abs_apply_le_expectLinfNorm g x).trans
      (expectLinfNorm_diffConv_le_one (indicatorFun_nonneg S) (indicatorFun_le_one S)
        (isProbDist_normalizedIndicator hM₂)))
  exact abs_expectInner_sub_le_of_subset hB hM₁ hM₁_sub hρ0 hν hsupp hg0 hg1

end SmallDensityApprox

end BohrSpec

/-! ### Non-Vacuity Witness on `ZMod 4 × ZMod 4` -/

section Witness

private noncomputable def zmod4BaseChar : AddChar (ZMod 4) ℂ where
  toFun := fun x ↦ Complex.I ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' := fun x y ↦ by
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    rw [ZMod.val_add, ← pow_add, Nat.mod_def]
    have hdiv : (x.val + y.val) / 4 * 4 + (x.val + y.val) % 4 = x.val + y.val := by
      have := Nat.div_add_mod (x.val + y.val) 4; linarith
    conv_rhs => rw [← hdiv, pow_add, mul_comm ((x.val + y.val) / 4) 4, pow_mul, hI4, one_pow,
      one_mul]
    rw [show x.val + y.val - 4 * ((x.val + y.val) / 4) = (x.val + y.val) % 4 by omega]

private lemma norm_zmod4BaseChar_sub_one (x : ZMod 4) :
    (x = 0 → ‖zmod4BaseChar x - 1‖ = 0) ∧
    (x = 1 → ‖zmod4BaseChar x - 1‖ = Real.sqrt 2) ∧
    (x = 2 → ‖zmod4BaseChar x - 1‖ = 2) ∧
    (x = 3 → ‖zmod4BaseChar x - 1‖ = Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [zmod4BaseChar]
  · rintro rfl
    have hv : zmod4BaseChar (1 : ZMod 4) = Complex.I := by
      change (Complex.I : ℂ) ^ ((1 : ZMod 4).val) = Complex.I
      rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
    rw [hv, Complex.norm_def, Complex.normSq_apply]; norm_num
  · rintro rfl
    have hv : zmod4BaseChar (2 : ZMod 4) = -1 := by
      change (Complex.I : ℂ) ^ ((2 : ZMod 4).val) = -1
      rw [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]
    rw [hv]; norm_num
  · rintro rfl
    have hv : zmod4BaseChar (3 : ZMod 4) = -Complex.I := by
      change (Complex.I : ℂ) ^ ((3 : ZMod 4).val) = -Complex.I
      rw [show (3 : ZMod 4).val = 3 by decide, pow_succ, Complex.I_sq]; ring
    rw [hv, Complex.norm_def, Complex.normSq_apply]; norm_num

private noncomputable def zmod4FstChar : AddChar (ZMod 4 × ZMod 4) ℂ :=
  zmod4BaseChar.compAddMonoidHom (AddMonoidHom.fst (ZMod 4) (ZMod 4))

private noncomputable def zmod4SndChar : AddChar (ZMod 4 × ZMod 4) ℂ :=
  zmod4BaseChar.compAddMonoidHom (AddMonoidHom.snd (ZMod 4) (ZMod 4))

private lemma zmod4FstChar_ne_sndChar : zmod4FstChar ≠ zmod4SndChar := by
  intro h
  have h1 := DFunLike.congr_fun h ((1 : ZMod 4), (0 : ZMod 4))
  have hv1 : zmod4FstChar ((1 : ZMod 4), (0 : ZMod 4)) = Complex.I := by
    change (Complex.I : ℂ) ^ ((1 : ZMod 4).val) = Complex.I
    rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
  have hv2 : zmod4SndChar ((1 : ZMod 4), (0 : ZMod 4)) = 1 := by
    change (Complex.I : ℂ) ^ ((0 : ZMod 4).val) = 1
    rw [show (0 : ZMod 4).val = 0 by decide, pow_zero]
  rw [hv1, hv2] at h1
  have him := congr_arg Complex.im h1
  norm_num at him

/-- Non-vacuity witness on `ZMod 4 × ZMod 4`: there exists a rank-`2` `BohrSpec` having both a
zero-width frequency and a positive-width frequency whose zero-width subgroup is proper and
nontrivial, whose `posMultiBohr` is regular of rank `1`, and to which
`BohrSpec.spectral_chang_of_posMultiBohr` applies non-vacuously. -/
private theorem bohrSpec_subgroup_lift_witness :
    ∃ (B₀ : BohrSpec (ZMod 4 × ZMod 4)) (T : Finset (ZMod 4 × ZMod 4))
      (B'' : BohrSpec (ZMod 4 × ZMod 4)),
      B₀.rank = 2 ∧
      (∃ ψ ∈ B₀.freq, B₀.width ψ = 0) ∧
      (∃ ψ ∈ B₀.freq, 0 < B₀.width ψ) ∧
      ((1, 0) : ZMod 4 × ZMod 4) ∈ (BohrSpec.zeroWidthSubgroup B₀) ∧
      ((0, 1) : ZMod 4 × ZMod 4) ∉ (BohrSpec.zeroWidthSubgroup B₀) ∧
      (BohrSpec.posMultiBohr B₀).rank = 1 ∧
      (∀ [Fintype (BohrSpec.zeroWidthSubgroup B₀)], (BohrSpec.posMultiBohr B₀).IsRegular) ∧
      T.Nonempty ∧
      T ⊆ B₀.toFinset ∧
      B''.IsRegular ∧
      B'' ≤ B₀ ∧
      (∀ γ ∈ largeSpectrum T (1 / 2), ∀ t ∈ B''.toFinset, ‖γ t - 1‖ ≤ 1 / 2) := by
  classical
  let B₀ : BohrSpec (ZMod 4 × ZMod 4) :=
    { freq := {zmod4FstChar, zmod4SndChar}
      freq_nonempty := ⟨zmod4FstChar, by simp⟩
      width := fun ψ ↦ if ψ = zmod4FstChar then 3 / 2 else 0
      width_nonneg := fun ψ ↦ by split_ifs <;> norm_num
      width_eq_zero_of_notMem := fun ψ hψ ↦ by
        have hne : ψ ≠ zmod4FstChar := fun h ↦ hψ (by simp [h])
        simp [hne] }
  have hsqrt2_le : Real.sqrt 2 ≤ 297 / 200 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hzmod4 : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hnorm_pos : ∀ {b : ZMod 4}, b ≠ 0 → 0 < ‖zmod4BaseChar b - 1‖ := by
    intro b hb
    have hnb := norm_zmod4BaseChar_sub_one b
    rcases hzmod4 b with rfl | rfl | rfl | rfl
    · exact False.elim (hb rfl)
    · rw [hnb.2.1 rfl]; exact hsqrt2_pos
    · rw [hnb.2.2.1 rfl]; norm_num
    · rw [hnb.2.2.2 rfl]; exact hsqrt2_pos
  have hrank : B₀.rank = 2 := by
    rw [AddChar.BohrSpec.rank_def]; exact Finset.card_pair zmod4FstChar_ne_sndChar
  have hzero_sub : ∀ x : ZMod 4 × ZMod 4, x ∈ (BohrSpec.zeroWidthSubgroup B₀) ↔ x.2 = 0 := by
    intro ⟨a, b⟩
    rw [BohrSpec.mem_zeroWidthSubgroup_iff]
    constructor
    · intro h
      have hsnd : zmod4SndChar (a, b) = 1 :=
        h zmod4SndChar (by simp [B₀]) (by simp [B₀, zmod4FstChar_ne_sndChar.symm])
      by_contra hb
      have hp := hnorm_pos hb
      have h0 : ‖zmod4BaseChar b - 1‖ = 0 := by
        change ‖zmod4SndChar (a, b) - 1‖ = 0; rw [hsnd, sub_self, norm_zero]
      linarith
    · intro hb ψ hψ hw0
      dsimp only at hb
      rcases (by simpa [B₀] using hψ : ψ = zmod4FstChar ∨ ψ = zmod4SndChar) with rfl | rfl
      · dsimp only [B₀] at hw0; norm_num at hw0
      · change zmod4BaseChar b = 1
        rw [hb]
        exact zmod4BaseChar.map_zero_eq_one
  have hdil_set : ∀ {ρ : ℝ}, 99 / 100 ≤ ρ → ρ ≤ 101 / 100 →
      (B₀.dilate ρ).toFinset = ({(0, 0), (1, 0), (3, 0)} : Finset (ZMod 4 × ZMod 4)) := by
    intro ρ hρ_lo hρ_hi
    ext ⟨a, b⟩
    rw [AddChar.BohrSpec.mem_toFinset_iff]
    have hlhs : (∀ ψ ∈ (B₀.dilate ρ).freq, ‖ψ (a, b) - 1‖ ≤ (B₀.dilate ρ).width ψ) ↔
        ‖zmod4BaseChar a - 1‖ ≤ ρ * (3 / 2) ∧ ‖zmod4BaseChar b - 1‖ ≤ 0 := by
      simp only [AddChar.BohrSpec.dilate_freq,
        AddChar.BohrSpec.dilate_width_of_nonneg B₀ (by linarith : 0 ≤ ρ),
        B₀, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        zmod4FstChar_ne_sndChar.symm, ↓reduceIte, mul_zero]
      rfl
    rw [hlhs]
    have hna := norm_zmod4BaseChar_sub_one a
    by_cases hb0 : b = 0
    · subst hb0
      rw [(norm_zmod4BaseChar_sub_one 0).1 rfl]
      rcases hzmod4 a with rfl | rfl | rfl | rfl
      · rw [hna.1 rfl]
        simp only [show ((0, 0) : ZMod 4 × ZMod 4) ∈ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_true]
        exact ⟨by linarith, le_rfl⟩
      · rw [hna.2.1 rfl]
        simp only [show ((1, 0) : ZMod 4 × ZMod 4) ∈ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_true]
        exact ⟨by linarith, le_rfl⟩
      · rw [hna.2.2.1 rfl]
        simp only [show ((2, 0) : ZMod 4 × ZMod 4) ∉ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_false]
        intro h; linarith [h.1]
      · rw [hna.2.2.2 rfl]
        simp only [show ((3, 0) : ZMod 4 × ZMod 4) ∈ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_true]
        exact ⟨by linarith, le_rfl⟩
    · have hnot : (a, b) ∉ ({(0, 0), (1, 0), (3, 0)} : Finset (ZMod 4 × ZMod 4)) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hb0 rfl
      simp only [hnot, iff_false]
      exact fun h ↦ (hnorm_pos hb0).not_ge h.2
  have hpos_freq : (BohrSpec.posMultiBohr B₀).freq =
      {zmod4FstChar.compAddMonoidHom (BohrSpec.zeroWidthSubgroup B₀).subtype} := by
    ext χ
    rw [BohrSpec.mem_posMultiBohr_freq_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨ψ, hψ, hw, rfl⟩
      rcases (by simpa [B₀] using hψ : ψ = zmod4FstChar ∨ ψ = zmod4SndChar) with rfl | rfl
      · rfl
      · dsimp only [B₀] at hw; simp [zmod4FstChar_ne_sndChar.symm] at hw
    · rintro rfl; exact ⟨zmod4FstChar, by simp [B₀], by dsimp only [B₀]; norm_num, rfl⟩
  have hpos_rank : (BohrSpec.posMultiBohr B₀).rank = 1 := by
    rw [MultiBohr.rank_def, hpos_freq, Finset.card_singleton]
  have hpos_reg : ∀ [Fintype (BohrSpec.zeroWidthSubgroup B₀)],
      (BohrSpec.posMultiBohr B₀).IsRegular := by
    intro _
    rw [MultiBohr.isRegular_def]
    refine ⟨BohrSpec.posMultiBohr_posWidth B₀, fun κ hκ ↦ ?_⟩
    rw [hpos_rank] at hκ ⊢
    rw [show (max (1 : ℕ) 1 : ℝ) = 1 by norm_num] at hκ ⊢
    have hκ_bds : -(1 / 100 : ℝ) ≤ κ ∧ κ ≤ 1 / 100 := by
      have := abs_le.mp hκ; norm_num at this; exact this
    have hbase : #(BohrSpec.posMultiBohr B₀).toFinset = 3 := by
      have h := BohrSpec.card_dilate_toFinset_eq_posMultiBohr B₀ zero_lt_one
      rw [AddChar.BohrSpec.dilate_one, MultiBohr.dilate_one] at h
      rw [← h, ← AddChar.BohrSpec.dilate_one B₀, hdil_set (by norm_num) (by norm_num)]; decide
    have hdil : #((BohrSpec.posMultiBohr B₀).dilate (1 + κ)).toFinset = 3 := by
      rw [← BohrSpec.card_dilate_toFinset_eq_posMultiBohr B₀ (by linarith [hκ_bds.1]),
        hdil_set (by linarith [hκ_bds.1]) (by linarith [hκ_bds.2])]; decide
    rw [hbase, hdil]
    have habs : 0 ≤ |κ| := abs_nonneg κ
    constructor <;> nlinarith
  let T : Finset (ZMod 4 × ZMod 4) := {(0, 0), (1, 0)}
  have hT_ne : T.Nonempty := ⟨(0, 0), by simp [T]⟩
  have hT_sub : T ⊆ B₀.toFinset := by
    rw [← AddChar.BohrSpec.dilate_one B₀, hdil_set (by norm_num) (by norm_num)]; decide
  let _ : Fintype (BohrSpec.zeroWidthSubgroup B₀) := Fintype.ofFinite _
  obtain ⟨B'', hB''_reg, hB''_le, _, _, hB''_spec⟩ :=
    BohrSpec.spectral_chang_of_posMultiBohr B₀ hpos_reg T hT_sub hT_ne
      (η := 1 / 2) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B₀, T, B'', hrank,
    ⟨zmod4SndChar, by simp [B₀], by simp [B₀, zmod4FstChar_ne_sndChar.symm]⟩,
    ⟨zmod4FstChar, by simp [B₀], by dsimp only [B₀]; norm_num⟩,
    (hzero_sub (1, 0)).mpr rfl, by rw [hzero_sub (0, 1)]; decide,
    hpos_rank, hpos_reg, hT_ne, hT_sub, hB''_reg, hB''_le, hB''_spec⟩

end Witness

end PaperLib.AddChar
