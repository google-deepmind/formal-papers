module

public import PaperLib.Combinatorics.Additive.RegularBohr.MultiBohr
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regular Bohr Sets and Sub-Bohr Order on Finite Abelian Groups

This module defines per-frequency Bohr specifications (`AddChar.BohrSpec`, factored onto
`AddChar.MultiBohr`), dilations, the sub-Bohr partial order, and Bourgain regularity on finite
abelian groups, together with concrete `ZMod 11` witnesses:

1. **Bohr specifications (`AddChar.BohrSpec`)**: nonempty frequency sets `freq`, nonnegative
   per-frequency chordal width function `width : AddChar G ℂ → ℝ` vanishing outside `freq`,
   canonical embedding `BohrSpec.toMultiBohr` into `AddChar.MultiBohr`, constant-width constructor
   `BohrSpec.ofConst`, rank `rank = #freq`, ambient finset `toFinset`, zero membership, negation
   symmetry, and strict positivity of rank and cardinality.
2. **Dilations and the sub-Bohr order (`BohrSpec.dilate`, `BohrSpec.instPartialOrder`,
   `BohrSpec.univ`)**: nonnegative dilation scaling `width ψ ↦ max 0 (ρ * width ψ)`, dilated
   sumset subadditivity `(B.dilate ρ₁).toFinset + (B.dilate ρ₂).toFinset ⊆ (B.dilate (ρ₁ +
   ρ₂)).toFinset`, sub-Bohr refinement order `B' ≤ B ↔ B.freq ⊆ B'.freq ∧ ∀ ψ ∈ B.freq,
   B'.width ψ ≤ B.width ψ`, and the trivial full-group Bohr set `BohrSpec.univ G`.
3. **Regular Bohr sets (`BohrSpec.IsRegular`)**: two-sided `100`-regularity controlling boundary
   growth and shrinkage under small dilations `1 ± κ` for `0 ≤ κ ≤ 1 / (100 * rank)`, bridged to
   `AddChar.MultiBohr.IsRegular`, together with regularity of `BohrSpec.univ G` and the two-sided
   absolute cardinality difference bound `IsRegular.abs_card_dilate_sub_le`.
4. **Non-vacuity witnesses on `ZMod 11`**: explicit nontrivial regular and non-regular Bohr
   specifications on `ZMod 11`.

## Main declarations

- `AddChar.BohrSpec`, `AddChar.BohrSpec.ext`, `AddChar.BohrSpec.toMultiBohr`,
  `AddChar.BohrSpec.toMultiBohr_def`, `AddChar.BohrSpec.toMultiBohr_freq`,
  `AddChar.BohrSpec.toMultiBohr_width`, `AddChar.BohrSpec.toMultiBohr_rank`,
  `AddChar.BohrSpec.toMultiBohr_nonnegWidth`, `AddChar.BohrSpec.ofConst`,
  `AddChar.BohrSpec.rank`, `AddChar.BohrSpec.rank_pos`, `AddChar.BohrSpec.toFinset`,
  `AddChar.BohrSpec.toFinset_eq_toMultiBohr_toFinset`, `AddChar.BohrSpec.toFinset_ofConst`,
  `AddChar.BohrSpec.zero_mem_toFinset`, `AddChar.BohrSpec.neg_toFinset`,
  `AddChar.BohrSpec.toFinset_nonempty`, `AddChar.BohrSpec.card_toFinset_pos`
- `AddChar.BohrSpec.dilate`, `AddChar.BohrSpec.toMultiBohr_dilate_of_nonneg`,
  `AddChar.BohrSpec.dilate_width_of_nonneg`, `AddChar.BohrSpec.dilate_ofConst`,
  `AddChar.BohrSpec.dilate_one`, `AddChar.BohrSpec.dilate_dilate`,
  `AddChar.BohrSpec.add_dilate_toFinset_subset`
- `AddChar.BohrSpec.instPartialOrder`, `AddChar.BohrSpec.le_def`,
  `AddChar.BohrSpec.subBohr_toFinset_subset`, `AddChar.BohrSpec.subBohr_dilate`
- `AddChar.BohrSpec.univ`, `AddChar.BohrSpec.univ_rank`, `AddChar.BohrSpec.univ_toFinset`,
  `AddChar.BohrSpec.univ_dilate_eq_univ`
- `AddChar.BohrSpec.IsRegular`, `AddChar.BohrSpec.isRegular_def`,
  `AddChar.BohrSpec.IsRegular.of_toMultiBohr`, `AddChar.BohrSpec.isRegular_iff_toMultiBohr`,
  `AddChar.BohrSpec.isRegular_univ`, `AddChar.BohrSpec.IsRegular.abs_card_dilate_sub_le`
- `AddChar.zmodElevenRegularBohr`, `AddChar.isRegular_zmodElevenRegularBohr`,
  `AddChar.zmodElevenNonRegularBohr`, `AddChar.not_isRegular_zmodElevenNonRegularBohr`,
  `AddChar.exists_regular_and_not_regular_zmod_eleven`

## References

* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace AddChar

/-! ### Bohr Specifications, Dilations, and the Sub-Bohr Partial Order -/

/-- A specification of a per-frequency chordal Bohr set on an additive abelian group `G`, pairing
a nonempty finite frequency set `freq` of complex additive characters with a nonnegative chordal
width function `width : AddChar G ℂ → ℝ` vanishing outside `freq`. -/
@[ext]
structure BohrSpec (G : Type*) [AddCommGroup G] where
  /-- The nonempty finite frequency set of complex additive characters. -/
  freq : Finset (AddChar G ℂ)
  /-- Nonemptiness of the frequency set (ensuring strictly positive rank). -/
  freq_nonempty : freq.Nonempty
  /-- The per-frequency chordal width function. -/
  width : AddChar G ℂ → ℝ
  /-- Nonnegativity of the chordal widths. -/
  width_nonneg : ∀ ψ, 0 ≤ width ψ
  /-- Vanishing of the chordal width outside the defining frequency set. -/
  width_eq_zero_of_notMem : ∀ ψ ∉ freq, width ψ = 0

namespace BohrSpec

section Basic

variable {G : Type*} [AddCommGroup G]

/-- Forgetful embedding of a `BohrSpec G` into the canonical `MultiBohr G` carrier. -/
@[expose]
def toMultiBohr (B : BohrSpec G) : MultiBohr G :=
  ⟨B.freq, B.width⟩

/-- Definitional unfolding of `BohrSpec.toMultiBohr`. -/
theorem toMultiBohr_def (B : BohrSpec G) :
    B.toMultiBohr = ⟨B.freq, B.width⟩ := rfl

/-- Frequency set of `B.toMultiBohr` equals `B.freq`. -/
@[simp, grind =]
theorem toMultiBohr_freq (B : BohrSpec G) : B.toMultiBohr.freq = B.freq := rfl

/-- Width function of `B.toMultiBohr` equals `B.width`. -/
@[simp, grind =]
theorem toMultiBohr_width (B : BohrSpec G) : B.toMultiBohr.width = B.width := rfl

/-- Every `BohrSpec` embeds as a `MultiBohr` with nonnegative widths. -/
theorem toMultiBohr_nonnegWidth (B : BohrSpec G) : B.toMultiBohr.NonnegWidth :=
  fun ψ _ ↦ B.width_nonneg ψ

/-- Construct a constant-width Bohr specification with uniform chordal width `w ≥ 0` on `freq`. -/
@[expose]
noncomputable def ofConst (freq : Finset (AddChar G ℂ)) (freq_nonempty : freq.Nonempty)
    (w : ℝ) (hw : 0 ≤ w) : BohrSpec G where
  freq := freq
  freq_nonempty := freq_nonempty
  width := (freq : Set (AddChar G ℂ)).indicator fun _ ↦ w
  width_nonneg ψ := by
    by_cases hψ : ψ ∈ (freq : Set (AddChar G ℂ))
    · rw [Set.indicator_of_mem hψ]; exact hw
    · rw [Set.indicator_of_notMem hψ]
  width_eq_zero_of_notMem ψ hψ :=
    Set.indicator_of_notMem (mt Finset.mem_coe.mp hψ) _

/-- Frequency set of `BohrSpec.ofConst`. -/
@[simp, grind =]
theorem ofConst_freq (freq : Finset (AddChar G ℂ)) (freq_nonempty : freq.Nonempty)
    (w : ℝ) (hw : 0 ≤ w) :
    (ofConst freq freq_nonempty w hw).freq = freq := rfl

/-- Width evaluation of `BohrSpec.ofConst` on a frequency `ψ ∈ freq`. -/
@[simp, grind =]
theorem ofConst_width_of_mem {freq : Finset (AddChar G ℂ)} (freq_nonempty : freq.Nonempty)
    {w : ℝ} (hw : 0 ≤ w) {ψ : AddChar G ℂ} (hψ : ψ ∈ freq) :
    (ofConst freq freq_nonempty w hw).width ψ = w := by
  dsimp [ofConst]
  exact Set.indicator_of_mem (Finset.mem_coe.mpr hψ) _

/-- The rank `#B.freq` of a Bohr specification `B`, factored through `MultiBohr.rank`. -/
@[expose]
def rank (B : BohrSpec G) : ℕ := B.toMultiBohr.rank

/-- Definitional unfolding of `BohrSpec.rank`. -/
theorem rank_def (B : BohrSpec G) : B.rank = #B.freq := rfl

/-- Compatibility between `BohrSpec.rank` and `MultiBohr.rank`. -/
theorem toMultiBohr_rank (B : BohrSpec G) : B.toMultiBohr.rank = B.rank := rfl

/-- Every Bohr specification has strictly positive rank. -/
theorem rank_pos (B : BohrSpec G) : 0 < B.rank := B.freq_nonempty.card_pos

/-- The underlying finite subset `{x : G | ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.width ψ}` of a finite
abelian group `G`, factored through `MultiBohr.toFinset`. -/
@[expose]
noncomputable def toFinset [Fintype G] (B : BohrSpec G) : Finset G :=
  B.toMultiBohr.toFinset

/-- Definitional unfolding of `BohrSpec.toFinset`. -/
theorem toFinset_def [Fintype G] (B : BohrSpec G) :
    B.toFinset = Finset.univ.filter fun x ↦ ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.width ψ := rfl

/-- Exact equality between `B.toFinset` and `B.toMultiBohr.toFinset`. -/
theorem toFinset_eq_toMultiBohr_toFinset [Fintype G] (B : BohrSpec G) :
    B.toFinset = B.toMultiBohr.toFinset := rfl

/-- Membership characterization of `BohrSpec.toFinset`. -/
@[simp, grind =]
theorem mem_toFinset_iff [Fintype G] {B : BohrSpec G} {x : G} :
    x ∈ B.toFinset ↔ ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.width ψ := by
  simp [toFinset]

/-- Underlying finset of a constant-width Bohr specification equals `AddChar.bohrFinset`. -/
@[simp]
theorem toFinset_ofConst [Fintype G] (freq : Finset (AddChar G ℂ))
    (freq_nonempty : freq.Nonempty) (w : ℝ) (hw : 0 ≤ w) :
    (ofConst freq freq_nonempty w hw).toFinset = bohrFinset freq w := by
  ext x
  simp only [mem_toFinset_iff, ofConst_freq, mem_bohrFinset_iff]
  refine forall₂_congr fun ψ hψ ↦ ?_
  rw [ofConst_width_of_mem freq_nonempty hw hψ]

/-- Zero always belongs to `B.toFinset`. -/
theorem zero_mem_toFinset [Fintype G] (B : BohrSpec G) : 0 ∈ B.toFinset :=
  B.toMultiBohr.zero_mem_toFinset B.toMultiBohr_nonnegWidth

/-- `B.toFinset` is invariant under negation on a finite abelian group. -/
@[simp]
theorem neg_toFinset [Fintype G] [DecidableEq G] (B : BohrSpec G) :
    -B.toFinset = B.toFinset :=
  B.toMultiBohr.neg_toFinset

/-- Membership in `B.toFinset` is invariant under negation. -/
theorem neg_mem_toFinset_iff [Fintype G] {B : BohrSpec G} {x : G} :
    -x ∈ B.toFinset ↔ x ∈ B.toFinset := by
  classical
  constructor
  · intro hx
    have h := Finset.neg_mem_neg hx
    rwa [B.neg_toFinset, neg_neg] at h
  · intro hx
    rw [← B.neg_toFinset]
    exact Finset.neg_mem_neg hx

/-- `B.toFinset` is always nonempty (as it contains `0`). -/
theorem toFinset_nonempty [Fintype G] (B : BohrSpec G) : B.toFinset.Nonempty :=
  ⟨0, B.zero_mem_toFinset⟩

/-- `B.toFinset` has strictly positive cardinality. -/
theorem card_toFinset_pos [Fintype G] (B : BohrSpec G) : 0 < #B.toFinset :=
  B.toFinset_nonempty.card_pos

/-! ### Dilations -/

/-- The `ρ`-dilation of a Bohr specification `B`, preserving `freq` and scaling each chordal
width `B.width ψ` to `max 0 (ρ * B.width ψ)`. -/
@[expose]
def dilate (B : BohrSpec G) (ρ : ℝ) : BohrSpec G where
  freq := B.freq
  freq_nonempty := B.freq_nonempty
  width ψ := max 0 (ρ * B.width ψ)
  width_nonneg _ := le_max_left 0 _
  width_eq_zero_of_notMem ψ hψ := by
    rw [B.width_eq_zero_of_notMem ψ hψ, mul_zero, max_self]

/-- Definitional unfolding of `BohrSpec.dilate`. -/
theorem dilate_def (B : BohrSpec G) (ρ : ℝ) :
    B.dilate ρ = ⟨B.freq, B.freq_nonempty, fun ψ ↦ max 0 (ρ * B.width ψ),
      fun _ ↦ le_max_left 0 _,
      fun ψ hψ ↦ by rw [B.width_eq_zero_of_notMem ψ hψ, mul_zero, max_self]⟩ := rfl

/-- Dilation preserves the frequency set. -/
@[simp, grind =]
theorem dilate_freq (B : BohrSpec G) (ρ : ℝ) : (B.dilate ρ).freq = B.freq := rfl

/-- Dilation preserves the rank. -/
@[simp, grind =]
theorem dilate_rank (B : BohrSpec G) (ρ : ℝ) : (B.dilate ρ).rank = B.rank := rfl

/-- The width of `B.dilate ρ` at `ψ` is `max 0 (ρ * B.width ψ)`. -/
theorem dilate_width (B : BohrSpec G) (ρ : ℝ) (ψ : AddChar G ℂ) :
    (B.dilate ρ).width ψ = max 0 (ρ * B.width ψ) := rfl

/-- For `0 ≤ ρ`, the width of `B.dilate ρ` at `ψ` equals `ρ * B.width ψ`. -/
theorem dilate_width_of_nonneg (B : BohrSpec G) {ρ : ℝ} (hρ : 0 ≤ ρ) (ψ : AddChar G ℂ) :
    (B.dilate ρ).width ψ = ρ * B.width ψ :=
  max_eq_right (mul_nonneg hρ (B.width_nonneg ψ))

/-- For `0 ≤ ρ`, `toMultiBohr` commutes with dilation. -/
theorem toMultiBohr_dilate_of_nonneg (B : BohrSpec G) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (B.dilate ρ).toMultiBohr = B.toMultiBohr.dilate ρ := by
  ext ψ
  · rfl
  · exact B.dilate_width_of_nonneg hρ ψ

/-- Nonnegative dilation commutes with `BohrSpec.ofConst`. -/
theorem dilate_ofConst (freq : Finset (AddChar G ℂ)) (freq_nonempty : freq.Nonempty)
    {w : ℝ} (hw : 0 ≤ w) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (ofConst freq freq_nonempty w hw).dilate ρ =
      ofConst freq freq_nonempty (ρ * w) (mul_nonneg hρ hw) := by
  ext ψ
  · rfl
  · by_cases hψ : ψ ∈ freq
    · rw [dilate_width_of_nonneg _ hρ, ofConst_width_of_mem _ hw hψ,
        ofConst_width_of_mem _ (mul_nonneg hρ hw) hψ]
    · rw [(ofConst _ _ _ _).dilate ρ |>.width_eq_zero_of_notMem ψ hψ,
        (ofConst freq freq_nonempty (ρ * w) (mul_nonneg hρ hw)).width_eq_zero_of_notMem ψ hψ]

/-- Dilation by `1` returns the original Bohr specification. -/
@[simp]
theorem dilate_one (B : BohrSpec G) : B.dilate 1 = B := by
  ext ψ
  · rfl
  · simp [dilate_width_of_nonneg B zero_le_one]

/-- Composition of dilations for a nonnegative first dilation factor `0 ≤ ρ₁`. -/
theorem dilate_dilate (B : BohrSpec G) {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) (ρ₂ : ℝ) :
    (B.dilate ρ₁).dilate ρ₂ = B.dilate (ρ₁ * ρ₂) := by
  ext ψ
  · rfl
  · rw [dilate_width, dilate_width_of_nonneg B hρ₁, dilate_width]
    congr 1
    ring

/-- Sumset subadditivity of dilated Bohr sets for nonnegative dilation factors `0 ≤ ρ₁, ρ₂`. -/
theorem add_dilate_toFinset_subset [Fintype G] [DecidableEq G] (B : BohrSpec G)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    (B.dilate ρ₁).toFinset + (B.dilate ρ₂).toFinset ⊆ (B.dilate (ρ₁ + ρ₂)).toFinset := by
  rw [toFinset_eq_toMultiBohr_toFinset, toFinset_eq_toMultiBohr_toFinset,
    toFinset_eq_toMultiBohr_toFinset, toMultiBohr_dilate_of_nonneg B hρ₁,
    toMultiBohr_dilate_of_nonneg B hρ₂, toMultiBohr_dilate_of_nonneg B (add_nonneg hρ₁ hρ₂)]
  exact B.toMultiBohr.add_dilate_toFinset_subset ρ₁ ρ₂

/-! ### Sub-Bohr Partial Order -/

/-- Sub-Bohr partial order on `BohrSpec G`: `B' ≤ B` when `B.freq ⊆ B'.freq` and
`B'.width ψ ≤ B.width ψ` for every `ψ ∈ B.freq`, guaranteeing `B'.toFinset ⊆ B.toFinset`. -/
instance instPartialOrder : PartialOrder (BohrSpec G) where
  le B' B := B.freq ⊆ B'.freq ∧ ∀ ψ ∈ B.freq, B'.width ψ ≤ B.width ψ
  le_refl _ := ⟨Subset.rfl, fun _ _ ↦ le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₂₃.1.trans h₁₂.1, fun ψ hψ ↦ (h₁₂.2 ψ (h₂₃.1 hψ)).trans (h₂₃.2 ψ hψ)⟩
  le_antisymm B₁ B₂ h₁₂ h₂₁ := by
    classical
    have hfreq : B₁.freq = B₂.freq := Subset.antisymm h₂₁.1 h₁₂.1
    refine BohrSpec.ext hfreq (funext fun ψ ↦ ?_)
    by_cases hψ : ψ ∈ B₁.freq
    · exact le_antisymm (h₁₂.2 ψ (hfreq ▸ hψ)) (h₂₁.2 ψ hψ)
    · rw [B₁.width_eq_zero_of_notMem ψ hψ, B₂.width_eq_zero_of_notMem ψ (hfreq ▸ hψ)]

/-- Definitional unfolding of the sub-Bohr order `B' ≤ B`. -/
theorem le_def {B' B : BohrSpec G} :
    B' ≤ B ↔ B.freq ⊆ B'.freq ∧ ∀ ψ ∈ B.freq, B'.width ψ ≤ B.width ψ := Iff.rfl

/-- A sub-Bohr relation `B' ≤ B` implies inclusion of the underlying finsets. -/
theorem subBohr_toFinset_subset [Fintype G] {B' B : BohrSpec G} (h : B' ≤ B) :
    B'.toFinset ⊆ B.toFinset := by
  intro x hx
  rw [mem_toFinset_iff] at hx ⊢
  intro ψ hψ
  exact (hx ψ (h.1 hψ)).trans (h.2 ψ hψ)

/-- Nonnegative dilation preserves the sub-Bohr order. -/
theorem subBohr_dilate {B' B : BohrSpec G} (h : B' ≤ B) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    B'.dilate ρ ≤ B.dilate ρ := by
  rw [le_def, dilate_freq, dilate_freq]
  refine ⟨h.1, fun ψ hψ ↦ ?_⟩
  rw [dilate_width_of_nonneg B' hρ, dilate_width_of_nonneg B hρ]
  exact mul_le_mul_of_nonneg_left (h.2 ψ hψ) hρ

/-- Monotonicity of dilation in the dilation factor `ρ`. -/
theorem dilate_le_dilate (B : BohrSpec G) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    B.dilate ρ₁ ≤ B.dilate ρ₂ := by
  rw [le_def, dilate_freq, dilate_freq]
  refine ⟨Subset.rfl, fun ψ _ ↦ ?_⟩
  rw [dilate_width, dilate_width]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right hρ (B.width_nonneg ψ))

/-- Monotonicity of `(B.dilate ρ).toFinset` in `ρ`. -/
theorem dilate_toFinset_mono [Fintype G] (B : BohrSpec G) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    (B.dilate ρ₁).toFinset ⊆ (B.dilate ρ₂).toFinset :=
  subBohr_toFinset_subset (B.dilate_le_dilate hρ)

end Basic

section Univ

/-- The full-group Bohr specification with trivial frequency set `{0}` and width `2` on `{0}`. -/
@[expose]
noncomputable def univ (G : Type*) [AddCommGroup G] : BohrSpec G :=
  ofConst {0} (singleton_nonempty 0) 2 (by norm_num)

noncomputable instance instInhabited (G : Type*) [AddCommGroup G] : Inhabited (BohrSpec G) :=
  ⟨univ G⟩

/-- The frequency set of `BohrSpec.univ G` is `{0}`. -/
@[simp, grind =]
theorem univ_freq (G : Type*) [AddCommGroup G] : (univ G).freq = {0} := rfl

/-- The width of `BohrSpec.univ G` at the trivial character `0` is `2`. -/
@[simp, grind =]
theorem univ_width_zero (G : Type*) [AddCommGroup G] : (univ G).width 0 = 2 :=
  ofConst_width_of_mem _ (by norm_num) (mem_singleton_self 0)

/-- The rank of `BohrSpec.univ G` is `1`. -/
@[simp, grind =]
theorem univ_rank (G : Type*) [AddCommGroup G] : (univ G).rank = 1 := by
  simp [rank_def]

/-- The underlying finset of `BohrSpec.univ G` is `Finset.univ`. -/
@[simp]
theorem univ_toFinset {G : Type*} [AddCommGroup G] [Fintype G] :
    (univ G).toFinset = Finset.univ := by
  ext x
  simp [univ]

/-- For any `ρ` with `1 ≤ 2 * ρ`, `((univ G).dilate ρ).toFinset = Finset.univ`. -/
theorem univ_dilate_eq_univ {G : Type*} [AddCommGroup G] [Fintype G] {ρ : ℝ} (hρ : 1 ≤ 2 * ρ) :
    ((univ G).dilate ρ).toFinset = Finset.univ := by
  ext x
  simp only [mem_toFinset_iff, dilate_freq, univ_freq, mem_singleton, forall_eq,
    AddChar.zero_apply, sub_self, norm_zero, mem_univ, iff_true]
  rw [dilate_width_of_nonneg (univ G) (by linarith), univ_width_zero]
  linarith

end Univ

/-! ### Regular Bohr Sets -/

section Regular

variable {G : Type*} [AddCommGroup G]

/-- Regularity of a Bohr specification `B` on a finite abelian group `G`: for every
`0 ≤ κ ≤ 1 / (100 * B.rank)`,
`#(B.dilate (1 + κ)).toFinset ≤ (1 + 100 * κ * B.rank) * #B.toFinset` and
`(1 - 100 * κ * B.rank) * #B.toFinset ≤ #(B.dilate (1 - κ)).toFinset`. -/
@[expose]
def IsRegular [Fintype G] (B : BohrSpec G) : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 / (100 * (B.rank : ℝ)) →
    (#(B.dilate (1 + κ)).toFinset : ℝ) ≤ (1 + 100 * κ * B.rank) * #B.toFinset ∧
      (1 - 100 * κ * B.rank) * #B.toFinset ≤ #(B.dilate (1 - κ)).toFinset

/-- Definitional unfolding of `BohrSpec.IsRegular`. -/
theorem isRegular_def [Fintype G] (B : BohrSpec G) :
    B.IsRegular ↔
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 / (100 * (B.rank : ℝ)) →
        (#(B.dilate (1 + κ)).toFinset : ℝ) ≤ (1 + 100 * κ * B.rank) * #B.toFinset ∧
          (1 - 100 * κ * B.rank) * #B.toFinset ≤ #(B.dilate (1 - κ)).toFinset :=
  Iff.rfl

/-- Upper growth bound extracted from `BohrSpec.IsRegular`. -/
theorem IsRegular.card_dilate_add_le [Fintype G] {B : BohrSpec G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / (100 * (B.rank : ℝ))) :
    (#(B.dilate (1 + κ)).toFinset : ℝ) ≤ (1 + 100 * κ * B.rank) * #B.toFinset :=
  (hB κ hκ0 hκ1).1

/-- Lower shrinkage bound extracted from `BohrSpec.IsRegular`. -/
theorem IsRegular.card_dilate_sub_ge [Fintype G] {B : BohrSpec G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / (100 * (B.rank : ℝ))) :
    (1 - 100 * κ * B.rank) * #B.toFinset ≤ #(B.dilate (1 - κ)).toFinset :=
  (hB κ hκ0 hκ1).2

/-- Two-sided absolute-value bound for a regular Bohr set: for all `|κ| ≤ 1 / (100 * B.rank)`,
`|(#(B.dilate (1 + κ)).toFinset : ℝ) - #B.toFinset| ≤ 100 * |κ| * B.rank * #B.toFinset`. -/
theorem IsRegular.abs_card_dilate_sub_le [Fintype G] {B : BohrSpec G} (hB : B.IsRegular)
    {κ : ℝ} (hκ : |κ| ≤ 1 / (100 * (B.rank : ℝ))) :
    |(#(B.dilate (1 + κ)).toFinset : ℝ) - #B.toFinset| ≤ 100 * |κ| * B.rank * #B.toFinset := by
  rcases le_total 0 κ with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at hκ ⊢
    have hsub : B.toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
      simpa using B.dilate_toFinset_mono (by linarith : (1 : ℝ) ≤ 1 + κ)
    have hge : (#B.toFinset : ℝ) ≤ #(B.dilate (1 + κ)).toFinset :=
      Nat.cast_le.mpr (card_le_card hsub)
    have hle := hB.card_dilate_add_le hnonneg hκ
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  · have hknonneg : 0 ≤ -κ := neg_nonneg.mpr hnonpos
    rw [abs_of_nonpos hnonpos] at hκ ⊢
    have hsub : (B.dilate (1 + κ)).toFinset ⊆ B.toFinset := by
      simpa using B.dilate_toFinset_mono (by linarith : 1 + κ ≤ 1)
    have hle : (#(B.dilate (1 + κ)).toFinset : ℝ) ≤ #B.toFinset :=
      Nat.cast_le.mpr (card_le_card hsub)
    have hge := hB.card_dilate_sub_ge hknonneg hκ
    rw [sub_neg_eq_add] at hge
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith

/-- Regularity of `B.toMultiBohr` implies `BohrSpec.IsRegular` for `B`. -/
theorem IsRegular.of_toMultiBohr [Fintype G] {B : BohrSpec G} (hB : B.toMultiBohr.IsRegular) :
    B.IsRegular := by
  intro κ hκ0 hκ1
  have hrank : max (B.toMultiBohr.rank : ℝ) 1 = (B.rank : ℝ) :=
    max_eq_left (Nat.one_le_cast.mpr B.rank_pos)
  have hκ_abs : |κ| ≤ 1 / (100 * max (B.toMultiBohr.rank : ℝ) 1) := by
    rwa [abs_of_nonneg hκ0, hrank]
  have h100 : (1 : ℝ) ≤ B.rank := Nat.one_le_cast.mpr B.rank_pos
  have hκ_le1 : κ ≤ 1 := hκ1.trans (by
    rw [div_le_one (by positivity)]
    nlinarith)
  have hadd := hB.card_dilate_le hκ_abs
  have hsub := hB.le_card_dilate (by simpa [abs_neg] using hκ_abs :
    |-κ| ≤ 1 / (100 * max (B.toMultiBohr.rank : ℝ) 1))
  rw [abs_of_nonneg hκ0, hrank] at hadd
  rw [abs_neg, abs_of_nonneg hκ0, hrank, show (1 : ℝ) + -κ = 1 - κ by ring] at hsub
  simp only [toFinset_eq_toMultiBohr_toFinset,
    toMultiBohr_dilate_of_nonneg B (by linarith : (0 : ℝ) ≤ 1 + κ),
    toMultiBohr_dilate_of_nonneg B (by linarith : (0 : ℝ) ≤ 1 - κ)]
  constructor <;> linarith

/-- When `B.toMultiBohr` has strictly positive widths on `B.freq`, `BohrSpec.IsRegular` is
equivalent to `MultiBohr.IsRegular` on `B.toMultiBohr`. -/
theorem isRegular_iff_toMultiBohr [Fintype G] {B : BohrSpec G} (hpos : B.toMultiBohr.PosWidth) :
    B.IsRegular ↔ B.toMultiBohr.IsRegular := by
  refine ⟨fun hB ↦ ⟨hpos, fun κ hκ ↦ ?_⟩, IsRegular.of_toMultiBohr⟩
  have hrank : max (B.toMultiBohr.rank : ℝ) 1 = (B.rank : ℝ) :=
    max_eq_left (Nat.one_le_cast.mpr B.rank_pos)
  have h100 : (1 : ℝ) ≤ B.rank := Nat.one_le_cast.mpr B.rank_pos
  have hκ_abs : |κ| ≤ 1 / (100 * (B.rank : ℝ)) := by rwa [hrank] at hκ
  have hκ_le1 : |κ| ≤ 1 := hκ_abs.trans (by
    rw [div_le_one (by positivity)]
    nlinarith)
  have h_nonneg : 0 ≤ 1 + κ := by linarith [(abs_le.mp hκ_le1).1]
  have hres := hB.abs_card_dilate_sub_le hκ_abs
  rw [toFinset_eq_toMultiBohr_toFinset B, toFinset_eq_toMultiBohr_toFinset (B.dilate (1 + κ)),
    toMultiBohr_dilate_of_nonneg B h_nonneg] at hres
  rw [hrank]
  have hle := abs_le.mp hres
  constructor <;> linarith [hle.1, hle.2]

/-- The full-group Bohr specification `BohrSpec.univ G` is always regular. -/
theorem isRegular_univ [Fintype G] : (univ G).IsRegular := by
  intro κ hκ0 hκ1
  rw [univ_rank] at hκ1 ⊢
  have h1 : 1 ≤ 2 * (1 + κ) := by linarith
  have h2 : 1 ≤ 2 * (1 - κ) := by linarith
  rw [univ_dilate_eq_univ h1, univ_dilate_eq_univ h2, univ_toFinset, Nat.cast_one]
  have hcard : (0 : ℝ) ≤ #(Finset.univ : Finset G) := Nat.cast_nonneg _
  constructor <;> nlinarith

end Regular

end BohrSpec

/-! ### Non-Vacuity Positive and Negative Witnesses on `ZMod 11` -/

private lemma norm_exp_mul_I_sub_one_local (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsq : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm, hnorm,
      one_pow, map_one, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      simpa [two_mul] using Real.cos_two_mul_eq_one_sub (θ / 2)
    rw [mul_zero, zero_mul, sub_zero, add_zero, hcos]
    calc
      1 + 1 - 2 * (1 - 2 * Real.sin (θ / 2) ^ 2) = 4 * Real.sin (θ / 2) ^ 2 := by ring
      _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have h1 : 0 ≤ ‖Complex.exp (θ * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

private lemma norm_zmodEleven_one_apply (k : ℕ) :
    ‖(zmodAddEquiv (1 : ZMod 11)) (k : ZMod 11) - 1‖ =
      2 * |Real.sin (Real.pi * (k : ℝ) / 11)| := by
  have h1 : (1 : ZMod 11) = ((1 : ℤ) : ZMod 11) := by norm_cast
  have hk : (k : ZMod 11) = ((k : ℤ) : ZMod 11) := by norm_cast
  rw [zmodAddEquiv_apply, h1, hk]
  change ‖(zmod 11 ((1 : ℤ) : ZMod 11) ((k : ℤ) : ZMod 11) : ℂ) - 1‖ = _
  rw [zmod_intCast, Circle.coe_exp]
  have harg : ((2 * Real.pi * ((1 : ℤ) * (k : ℤ) / (11 : ℕ)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (k : ℝ) / 11 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, norm_exp_mul_I_sub_one_local]
  congr 3
  ring

private lemma norm_zmodEleven_one_le_of_k_one :
    ‖(zmodAddEquiv (1 : ZMod 11)) (1 : ZMod 11) - 1‖ < 63 / 110 := by
  have h := norm_zmodEleven_one_apply 1
  simp only [Nat.cast_one, mul_one] at h
  have hsin : |Real.sin (Real.pi / 11)| ≤ Real.pi / 11 := by
    calc
      |Real.sin (Real.pi / 11)| ≤ |Real.pi / 11| := Real.abs_sin_le_abs
      _ = Real.pi / 11 := abs_of_pos (div_pos Real.pi_pos (by norm_num))
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  calc
    ‖(zmodAddEquiv (1 : ZMod 11)) (1 : ZMod 11) - 1‖ = 2 * |Real.sin (Real.pi / 11)| := h
    _ ≤ 2 * (Real.pi / 11) := by gcongr
    _ < 63 / 110 := by linarith

private lemma norm_zmodEleven_one_ge_of_k_ge_two {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    8 / 11 ≤ ‖(zmodAddEquiv (1 : ZMod 11)) (k : ZMod 11) - 1‖ := by
  have h := norm_zmodEleven_one_apply k
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_le5 : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have htheta0 : 0 ≤ Real.pi * (k : ℝ) / 11 := by positivity
  have htheta_pi : Real.pi * (k : ℝ) / 11 ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin htheta0 htheta_pi
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (k : ℝ) / 11) :=
    Real.sin_nonneg_of_nonneg_of_le_pi htheta0 (by linarith [Real.pi_pos])
  rw [h, abs_of_nonneg hsin_nn]
  have hmul : 4 / 11 * (k : ℝ) ≤ 2 * Real.sin (Real.pi * (k : ℝ) / 11) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc
      4 / 11 * (k : ℝ) = 2 * (2 / Real.pi * (Real.pi * (k : ℝ) / 11)) := by field_simp; ring
      _ ≤ 2 * Real.sin (Real.pi * (k : ℝ) / 11) := by gcongr
  nlinarith

private lemma norm_zmodEleven_one_gt_of_k_ge_two {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    ‖(zmodAddEquiv (1 : ZMod 11)) (1 : ZMod 11) - 1‖ <
      ‖(zmodAddEquiv (1 : ZMod 11)) (k : ZMod 11) - 1‖ := by
  have h1 := norm_zmodEleven_one_apply 1
  have hk := norm_zmodEleven_one_apply k
  simp only [Nat.cast_one, mul_one] at h1
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_le5 : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have h1_nn : 0 ≤ Real.sin (Real.pi / 11) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hk_nn : 0 ≤ Real.sin (Real.pi * (k : ℝ) / 11) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [h1, hk, abs_of_nonneg h1_nn, abs_of_nonneg hk_nn]
  have hstrict := Real.strictMonoOn_sin
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      Real.pi / 11 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
      Real.pi * (k : ℝ) / 11 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (by nlinarith [Real.pi_pos])
  linarith

private lemma zmodEleven_eq_zero_or_one_or_neg_one (x : ZMod 11) :
    x = 0 ∨ x = 1 ∨ x = -1 ∨
      (∃ k : ℕ, 2 ≤ k ∧ k ≤ 5 ∧ (x = (k : ZMod 11) ∨ x = -(k : ZMod 11))) := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr ⟨2, by decide, by decide, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨3, by decide, by decide, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨4, by decide, by decide, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨5, by decide, by decide, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨5, by decide, by decide, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨4, by decide, by decide, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨3, by decide, by decide, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, by decide, by decide, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inl rfl))

private lemma norm_char_neg_sub_one {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x : G) :
    ‖ψ (-x) - 1‖ = ‖ψ x - 1‖ := by
  calc
    ‖ψ (-x) - 1‖ = ‖(starRingEnd ℂ) (ψ x - 1)‖ := by rw [ψ.map_neg_eq_conj, map_sub, map_one]
    _ = ‖ψ x - 1‖ := RCLike.norm_conj _

/-- Explicit nontrivial regular Bohr specification on `ZMod 11` with frequency `{zmodAddEquiv 1}`
and width `7 / 10`. -/
@[expose]
noncomputable def zmodElevenRegularBohr : BohrSpec (ZMod 11) :=
  BohrSpec.ofConst {zmodAddEquiv (1 : ZMod 11)} (singleton_nonempty _) (7 / 10) (by norm_num)

/-- Definitional characterization of `zmodElevenRegularBohr`'s frequency set. -/
theorem zmodElevenRegularBohr_freq :
    zmodElevenRegularBohr.freq = {zmodAddEquiv (1 : ZMod 11)} := rfl

/-- Evaluation of `zmodElevenRegularBohr`'s width at `zmodAddEquiv 1`. -/
theorem zmodElevenRegularBohr_width :
    zmodElevenRegularBohr.width (zmodAddEquiv (1 : ZMod 11)) = 7 / 10 :=
  BohrSpec.ofConst_width_of_mem _ (by norm_num) (mem_singleton_self _)

private lemma bohrFinset_zmodEleven_eq_of_interval {w : ℝ} (hw1 : 63 / 110 ≤ w)
    (hw2 : w < 8 / 11) :
    bohrFinset {zmodAddEquiv (1 : ZMod 11)} w = ({0, 1, -1} : Finset (ZMod 11)) := by
  ext x
  simp only [mem_bohrFinset_iff, mem_singleton, forall_eq, mem_insert]
  constructor
  · intro hx
    rcases zmodEleven_eq_zero_or_one_or_neg_one x with rfl | rfl | rfl | ⟨k, hk2, hk5, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have := (norm_zmodEleven_one_ge_of_k_ge_two hk2 hk5).trans hx
      linarith
    · rw [norm_char_neg_sub_one] at hx
      have := (norm_zmodEleven_one_ge_of_k_ge_two hk2 hk5).trans hx
      linarith
  · rintro (rfl | rfl | rfl)
    · rw [map_zero_eq_one, sub_self, norm_zero]
      linarith
    · exact norm_zmodEleven_one_le_of_k_one.le.trans hw1
    · rw [norm_char_neg_sub_one]
      exact norm_zmodEleven_one_le_of_k_one.le.trans hw1

/-- The regular Bohr set `zmodElevenRegularBohr.toFinset` equals `{0, 1, -1} ⊂ ZMod 11`. -/
theorem zmodElevenRegularBohr_toFinset :
    zmodElevenRegularBohr.toFinset = ({0, 1, -1} : Finset (ZMod 11)) := by
  rw [zmodElevenRegularBohr, BohrSpec.toFinset_ofConst]
  exact bohrFinset_zmodEleven_eq_of_interval (by norm_num) (by norm_num)

/-- The cardinality of `zmodElevenRegularBohr.toFinset` is `3`. -/
theorem card_zmodElevenRegularBohr_toFinset : #zmodElevenRegularBohr.toFinset = 3 := by
  rw [zmodElevenRegularBohr_toFinset]
  decide

/-- The nontrivial Bohr specification `zmodElevenRegularBohr` on `ZMod 11` is regular. -/
theorem isRegular_zmodElevenRegularBohr : zmodElevenRegularBohr.IsRegular := by
  intro κ hκ0 hκ1
  have hrank : zmodElevenRegularBohr.rank = 1 := by
    simp [BohrSpec.rank_def, zmodElevenRegularBohr_freq]
  rw [hrank, Nat.cast_one, mul_one] at hκ1 ⊢
  have hadd :
      (zmodElevenRegularBohr.dilate (1 + κ)).toFinset = ({0, 1, -1} : Finset (ZMod 11)) := by
    rw [zmodElevenRegularBohr, BohrSpec.dilate_ofConst _ _ (by norm_num) (by linarith),
      BohrSpec.toFinset_ofConst]
    exact bohrFinset_zmodEleven_eq_of_interval (by nlinarith) (by nlinarith)
  have hsub :
      (zmodElevenRegularBohr.dilate (1 - κ)).toFinset = ({0, 1, -1} : Finset (ZMod 11)) := by
    rw [zmodElevenRegularBohr, BohrSpec.dilate_ofConst _ _ (by norm_num) (by linarith),
      BohrSpec.toFinset_ofConst]
    exact bohrFinset_zmodEleven_eq_of_interval (by nlinarith) (by nlinarith)
  rw [hadd, hsub, zmodElevenRegularBohr_toFinset]
  have hc : (0 : ℝ) ≤ #({0, 1, -1} : Finset (ZMod 11)) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- Explicit non-regular Bohr specification on `ZMod 11` with frequency `{zmodAddEquiv 1}` and
critical width `‖(zmodAddEquiv (1 : ZMod 11)) (1 : ZMod 11) - 1‖`. -/
@[expose]
noncomputable def zmodElevenNonRegularBohr : BohrSpec (ZMod 11) :=
  BohrSpec.ofConst {zmodAddEquiv (1 : ZMod 11)} (singleton_nonempty _)
    ‖(zmodAddEquiv (1 : ZMod 11)) (1 : ZMod 11) - 1‖ (norm_nonneg _)

/-- Definitional characterization of `zmodElevenNonRegularBohr`'s frequency set. -/
theorem zmodElevenNonRegularBohr_freq :
    zmodElevenNonRegularBohr.freq = {zmodAddEquiv (1 : ZMod 11)} := rfl

/-- Evaluation of `zmodElevenNonRegularBohr`'s width at `zmodAddEquiv 1`. -/
theorem zmodElevenNonRegularBohr_width :
    zmodElevenNonRegularBohr.width (zmodAddEquiv (1 : ZMod 11)) =
      ‖(zmodAddEquiv (1 : ZMod 11)) (1 : ZMod 11) - 1‖ :=
  BohrSpec.ofConst_width_of_mem _ (norm_nonneg _) (mem_singleton_self _)

/-- The underlying finset of `zmodElevenNonRegularBohr` equals `{0, 1, -1} ⊂ ZMod 11`. -/
theorem zmodElevenNonRegularBohr_toFinset :
    zmodElevenNonRegularBohr.toFinset = ({0, 1, -1} : Finset (ZMod 11)) := by
  ext x
  simp only [BohrSpec.mem_toFinset_iff, zmodElevenNonRegularBohr_freq, mem_singleton,
    forall_eq, zmodElevenNonRegularBohr_width, mem_insert]
  constructor
  · intro hx
    rcases zmodEleven_eq_zero_or_one_or_neg_one x with rfl | rfl | rfl | ⟨k, hk2, hk5, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim ((not_lt_of_ge hx) (norm_zmodEleven_one_gt_of_k_ge_two hk2 hk5))
    · rw [norm_char_neg_sub_one] at hx
      exact False.elim ((not_lt_of_ge hx) (norm_zmodEleven_one_gt_of_k_ge_two hk2 hk5))
  · rintro (rfl | rfl | rfl)
    · rw [map_zero_eq_one, sub_self, norm_zero]
      exact norm_nonneg _
    · exact le_rfl
    · rw [norm_char_neg_sub_one]

/-- The Bohr specification `zmodElevenNonRegularBohr` on `ZMod 11` is not regular. -/
theorem not_isRegular_zmodElevenNonRegularBohr : ¬ zmodElevenNonRegularBohr.IsRegular := by
  intro hreg
  have hwpos : 0 < zmodElevenNonRegularBohr.width (zmodAddEquiv (1 : ZMod 11)) := by
    have h1 := norm_zmodEleven_one_apply 1
    simp only [Nat.cast_one, mul_one] at h1
    rw [zmodElevenNonRegularBohr_width, h1]
    have hsin_pos : 0 < Real.sin (Real.pi / 11) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by norm_num))
        (by linarith [Real.pi_pos])
    rw [abs_of_pos hsin_pos]
    positivity
  have hrank : zmodElevenNonRegularBohr.rank = 1 := by
    simp [BohrSpec.rank_def, zmodElevenNonRegularBohr_freq]
  have hκ := hreg.card_dilate_sub_ge (κ := 1 / 200) (by norm_num)
    (by rw [hrank]; norm_num)
  have hcard : #zmodElevenNonRegularBohr.toFinset = 3 := by
    rw [zmodElevenNonRegularBohr_toFinset]
    decide
  have hdil_eq :
      (zmodElevenNonRegularBohr.dilate (1 - 1 / 200)).toFinset = ({0} : Finset (ZMod 11)) := by
    ext x
    simp only [BohrSpec.mem_toFinset_iff, BohrSpec.dilate_freq, zmodElevenNonRegularBohr_freq,
      mem_singleton, forall_eq]
    rw [BohrSpec.dilate_width_of_nonneg zmodElevenNonRegularBohr (by norm_num),
      zmodElevenNonRegularBohr_width]
    constructor
    · intro hx
      rcases zmodEleven_eq_zero_or_one_or_neg_one x with rfl | rfl | rfl | ⟨k, hk2, hk5, rfl | rfl⟩
      · rfl
      · rw [zmodElevenNonRegularBohr_width] at hwpos
        linarith
      · rw [norm_char_neg_sub_one] at hx
        rw [zmodElevenNonRegularBohr_width] at hwpos
        linarith
      · have hgt := norm_zmodEleven_one_gt_of_k_ge_two hk2 hk5
        rw [zmodElevenNonRegularBohr_width] at hwpos
        linarith
      · rw [norm_char_neg_sub_one] at hx
        have hgt := norm_zmodEleven_one_gt_of_k_ge_two hk2 hk5
        rw [zmodElevenNonRegularBohr_width] at hwpos
        linarith
    · rintro rfl
      rw [map_zero_eq_one, sub_self, norm_zero]
      positivity
  rw [hrank, hcard, hdil_eq, card_singleton] at hκ
  norm_num at hκ

/-- Non-vacuity witness on `ZMod 11`: there exist both a nontrivial regular Bohr set of
cardinality `3` and a non-regular Bohr set. -/
theorem exists_regular_and_not_regular_zmod_eleven :
    ∃ (Breg Bnonreg : BohrSpec (ZMod 11)),
      Breg.IsRegular ∧ ¬ Bnonreg.IsRegular ∧
        1 < #Breg.toFinset ∧ #Breg.toFinset < 11 :=
  ⟨zmodElevenRegularBohr, zmodElevenNonRegularBohr, isRegular_zmodElevenRegularBohr,
    not_isRegular_zmodElevenNonRegularBohr, by rw [card_zmodElevenRegularBohr_toFinset]; norm_num,
    by rw [card_zmodElevenRegularBohr_toFinset]; norm_num⟩

end AddChar
