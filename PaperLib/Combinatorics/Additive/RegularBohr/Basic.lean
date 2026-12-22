module

public import PaperLib.Combinatorics.Additive.Bohr

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regular Bohr Sets, Chordal Doubling, and Bourgain's Regularity Lemma

This module develops formal chordal Bohr sets, Bourgain regularity, the chordal `36 ^ d` doubling
inequality, and Bourgain's regularity existence theorem via a finite-step Rising Sun covering
argument, all proved in Lean with standard axioms:

1. **Formal Bohr sets (`AddChar.Bohr`)**: bundled frequency sets and radii (`freq`, `radius`), rank
   (`Bohr.rank`), radius dilation (`Bohr.dilate`), set/finset realizations (`Bohr.toSet`,
   `Bohr.toFinset`), subadditivity and symmetry APIs, and the `ℓ^∞`-grid cardinality bound
   (`Bohr.card_le_grid_pow_mul_card_toFinset`).
2. **Regular Bohr sets (`AddChar.Bohr.IsRegular`)**: the two-sided cardinality stability condition
   under `1 + κ` radius perturbations for `|κ| ≤ 1 / (100 * max B.rank 1)`, sumset growth bounds
   (`Bohr.IsRegular.card_add_dilate_le`), symmetric translation stability
   (`Bohr.IsRegular.card_sdiff_vadd_le`, `Bohr.IsRegular.card_vadd_sdiff_le`), and rank-zero
   regularity (`Bohr.IsRegular.rank_zero`).
3. **Chordal Bohr doubling (`AddChar.card_bohrFinset_le_thirtySix_pow_mul_half`)**: a `6 × 6` grid
   pigeonhole proof of `#(bohrFinset Γ ρ) ≤ 36 ^ #Γ * #(bohrFinset Γ (ρ / 2))` for `0 ≤ ρ`.
4. **Finite-step Rising Sun and Bourgain's regularity theorem**: the `Set.Ico` finite covering
   length inequality (`AddChar.le_sum_length_of_Ico_subset_biUnion`) and the existence of a regular
   Bohr radius `ρ ∈ [r / 2, r]` (in fact `ρ ∈ [5 / 8 * r, 7 / 8 * r)`) for every finite frequency
   set `Γ` and `0 < r` (`AddChar.exists_regular_bohr_between_Ico`,
   `AddChar.exists_regular_bohr_between`).
5. **Non-vacuity witness on `ZMod 4`**: `AddChar.exists_regular_bohr_rank_one_zmod_four` constructs
   an explicit regular rank-one Bohr set on `ZMod 4` of cardinality `3`.

## Main declarations

- `AddChar.Bohr`, `AddChar.Bohr.rank`, `AddChar.Bohr.rank_def`, `AddChar.Bohr.dilate`,
  `AddChar.Bohr.dilate_freq`, `AddChar.Bohr.dilate_radius`, `AddChar.Bohr.dilate_rank`,
  `AddChar.Bohr.dilate_one`, `AddChar.Bohr.dilate_dilate`, `AddChar.Bohr.toSet`,
  `AddChar.Bohr.toSet_def`, `AddChar.Bohr.mem_toSet_iff`, `AddChar.Bohr.toFinset`,
  `AddChar.Bohr.toFinset_def`, `AddChar.Bohr.mem_toFinset_iff`, `AddChar.Bohr.coe_toFinset`,
  `AddChar.Bohr.zero_mem_toFinset`, `AddChar.Bohr.toFinset_nonempty`,
  `AddChar.Bohr.card_toFinset_pos`, `AddChar.Bohr.neg_toFinset`,
  `AddChar.Bohr.add_dilate_toFinset_subset`, `AddChar.Bohr.sub_toFinset_dilate_subset`,
  `AddChar.Bohr.dilate_toFinset_mono`, `AddChar.Bohr.card_le_grid_pow_mul_card_toFinset`
- `AddChar.Bohr.IsRegular`, `AddChar.Bohr.isRegular_def`, `AddChar.Bohr.IsRegular.radius_pos`,
  `AddChar.Bohr.IsRegular.card_dilate_le`, `AddChar.Bohr.IsRegular.le_card_dilate`,
  `AddChar.Bohr.IsRegular.card_dilate_le_two_mul`, `AddChar.Bohr.IsRegular.card_add_dilate_le`,
  `AddChar.Bohr.IsRegular.card_add_dilate_le_two_mul`, `AddChar.Bohr.IsRegular.card_sdiff_vadd_le`,
  `AddChar.Bohr.IsRegular.card_vadd_sdiff_le`, `AddChar.Bohr.IsRegular.rank_zero`
- `AddChar.card_le_card_mul_of_sig`, `AddChar.card_bohrFinset_le_thirtySix_pow_mul_half`
- `AddChar.le_sum_length_of_Ico_subset_biUnion`, `AddChar.exists_good_scale_of_jump_set`,
  `AddChar.exists_regular_bohr_between_Ico`, `AddChar.exists_regular_bohr_between`
- `AddChar.exists_regular_bohr_rank_one_zmod_four`

## References

* Thomas F. Bloom, Olof Sisask, *An improvement to the Kelley-Meka bounds on three-term
  arithmetic progressions*, arXiv:2309.02353 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace AddChar

/-! ### Formal Bohr Sets -/

section BohrType

/-- A formal chordal Bohr set on an abelian group `G`, bundling a finite set of complex additive
characters `freq` and a real radius `radius`. -/
@[ext]
structure Bohr (G : Type*) [AddCommGroup G] where
  /-- The finite frequency set of characters defining the Bohr set. -/
  freq : Finset (AddChar G ℂ)
  /-- The chordal radius parameter. -/
  radius : ℝ

variable {G : Type*} [AddCommGroup G]

/-- The rank (number of frequencies) of a formal Bohr set `B`. -/
@[expose]
def Bohr.rank (B : Bohr G) : ℕ :=
  B.freq.card

/-- Definitional unfolding of `AddChar.Bohr.rank`. -/
theorem Bohr.rank_def (B : Bohr G) : B.rank = B.freq.card := rfl

/-- Dilating the radius of a formal Bohr set `B` by a real scalar `c`. -/
@[expose]
def Bohr.dilate (c : ℝ) (B : Bohr G) : Bohr G :=
  ⟨B.freq, c * B.radius⟩

/-- The frequency set of a dilated Bohr set is unchanged. -/
@[simp, grind =]
theorem Bohr.dilate_freq (c : ℝ) (B : Bohr G) : (B.dilate c).freq = B.freq := rfl

/-- The radius of `B.dilate c` equals `c * B.radius`. -/
@[simp, grind =]
theorem Bohr.dilate_radius (c : ℝ) (B : Bohr G) : (B.dilate c).radius = c * B.radius := rfl

/-- Dilation preserves the rank of a formal Bohr set. -/
@[simp, grind =]
theorem Bohr.dilate_rank (c : ℝ) (B : Bohr G) : (B.dilate c).rank = B.rank := rfl

/-- Dilating a formal Bohr set by `1` returns the same Bohr set. -/
@[simp, grind =]
theorem Bohr.dilate_one (B : Bohr G) : B.dilate 1 = B := by
  ext <;> simp

/-- Repeated dilation multiplies the dilation scalars. -/
@[simp, grind =]
theorem Bohr.dilate_dilate (c₁ c₂ : ℝ) (B : Bohr G) :
    (B.dilate c₁).dilate c₂ = B.dilate (c₂ * c₁) := by
  ext
  · rfl
  · simp [mul_assoc]

/-- The subset of `G` cut out by a formal Bohr set `B`. -/
@[expose]
def Bohr.toSet (B : Bohr G) : Set G :=
  bohrSet B.freq B.radius

/-- Definitional unfolding of `AddChar.Bohr.toSet`. -/
theorem Bohr.toSet_def (B : Bohr G) : B.toSet = bohrSet B.freq B.radius := rfl

/-- Membership characterization of `AddChar.Bohr.toSet`. -/
@[simp, grind =]
theorem Bohr.mem_toSet_iff {B : Bohr G} {x : G} :
    x ∈ B.toSet ↔ ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.radius := Iff.rfl

section FinsetAPI

variable [Fintype G]

/-- The finite subset of `G` cut out by a formal Bohr set `B`. -/
@[expose]
noncomputable def Bohr.toFinset (B : Bohr G) : Finset G :=
  bohrFinset B.freq B.radius

/-- Definitional unfolding of `AddChar.Bohr.toFinset`. -/
theorem Bohr.toFinset_def (B : Bohr G) : B.toFinset = bohrFinset B.freq B.radius := rfl

/-- Membership characterization of `AddChar.Bohr.toFinset`. -/
@[simp, grind =]
theorem Bohr.mem_toFinset_iff {B : Bohr G} {x : G} :
    x ∈ B.toFinset ↔ ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.radius := by
  simp [Bohr.toFinset]

/-- Coercing `B.toFinset` to `Set G` yields `B.toSet`. -/
@[simp]
theorem Bohr.coe_toFinset (B : Bohr G) : (B.toFinset : Set G) = B.toSet := by
  ext x
  simp

/-- Zero belongs to `B.toFinset` whenever `0 ≤ B.radius`. -/
theorem Bohr.zero_mem_toFinset {B : Bohr G} (hB : 0 ≤ B.radius) : 0 ∈ B.toFinset :=
  zero_mem_bohrFinset hB

/-- `B.toFinset` is nonempty whenever `0 ≤ B.radius`. -/
theorem Bohr.toFinset_nonempty {B : Bohr G} (hB : 0 ≤ B.radius) : B.toFinset.Nonempty :=
  ⟨0, B.zero_mem_toFinset hB⟩

/-- `#B.toFinset` is positive whenever `0 ≤ B.radius`. -/
theorem Bohr.card_toFinset_pos {B : Bohr G} (hB : 0 ≤ B.radius) : 0 < #B.toFinset :=
  (B.toFinset_nonempty hB).card_pos

/-- Negation symmetry `-B.toFinset = B.toFinset` on a finite abelian group. -/
@[simp]
theorem Bohr.neg_toFinset [DecidableEq G] (B : Bohr G) : -B.toFinset = B.toFinset :=
  neg_bohrFinset B.freq B.radius

/-- Dilated sumset inclusion `(B.dilate c₁).toFinset + (B.dilate c₂).toFinset ⊆
(B.dilate (c₁ + c₂)).toFinset`. -/
theorem Bohr.add_dilate_toFinset_subset [DecidableEq G] (B : Bohr G) (c₁ c₂ : ℝ) :
    (B.dilate c₁).toFinset + (B.dilate c₂).toFinset ⊆ (B.dilate (c₁ + c₂)).toFinset := by
  simpa [Bohr.toFinset, Bohr.dilate, add_mul] using
    add_bohrFinset_subset B.freq (c₁ * B.radius) (c₂ * B.radius)

/-- Dilated difference-set inclusion `(B.dilate c₁).toFinset - (B.dilate c₂).toFinset ⊆
(B.dilate (c₁ + c₂)).toFinset`. -/
theorem Bohr.sub_toFinset_dilate_subset [DecidableEq G] (B : Bohr G) (c₁ c₂ : ℝ) :
    (B.dilate c₁).toFinset - (B.dilate c₂).toFinset ⊆ (B.dilate (c₁ + c₂)).toFinset := by
  rw [sub_eq_add_neg, Bohr.neg_toFinset]
  exact B.add_dilate_toFinset_subset c₁ c₂

/-- Monotonicity of `(B.dilate c).toFinset` in `c` when `0 ≤ B.radius`. -/
theorem Bohr.dilate_toFinset_mono {B : Bohr G} (hB : 0 ≤ B.radius) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    (B.dilate c₁).toFinset ⊆ (B.dilate c₂).toFinset :=
  bohrFinset_mono Subset.rfl (mul_le_mul_of_nonneg_right hc hB)

/-- Grid pigeonhole lower bound on `#B.toFinset` when `0 < B.radius`. -/
theorem Bohr.card_le_grid_pow_mul_card_toFinset {B : Bohr G} (hB : 0 < B.radius) :
    Fintype.card G ≤ (max 1 ⌈2 * Real.sqrt 2 / B.radius⌉₊) ^ (2 * B.rank) * #B.toFinset :=
  card_le_grid_pow_mul_card_bohrFinset hB

end FinsetAPI

end BohrType

/-! ### Regular Bohr Sets -/

section Regularity

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A formal Bohr set `B` is regular if `0 < B.radius` and for every `|κ| ≤ 1 / (100 * max d 1)`
(where `d = B.rank`), the cardinality of `(B.dilate (1 + κ)).toFinset` lies within a factor
`1 ± 100 * max d 1 * |κ|` of `#B.toFinset`. -/
@[expose]
def Bohr.IsRegular (B : Bohr G) : Prop :=
  0 < B.radius ∧
    ∀ κ : ℝ, |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) →
      (1 - 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) ≤
          (#(B.dilate (1 + κ)).toFinset : ℝ) ∧
        (#(B.dilate (1 + κ)).toFinset : ℝ) ≤
          (1 + 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ)

/-- Definitional unfolding of `AddChar.Bohr.IsRegular`. -/
theorem Bohr.isRegular_def (B : Bohr G) :
    B.IsRegular ↔
      0 < B.radius ∧
        ∀ κ : ℝ, |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) →
          (1 - 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) ≤
              (#(B.dilate (1 + κ)).toFinset : ℝ) ∧
            (#(B.dilate (1 + κ)).toFinset : ℝ) ≤
              (1 + 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) := Iff.rfl

/-- A regular Bohr set has strictly positive radius. -/
theorem Bohr.IsRegular.radius_pos {B : Bohr G} (hB : B.IsRegular) : 0 < B.radius :=
  hB.1

/-- Upper cardinality bound on small dilations of a regular Bohr set. -/
theorem Bohr.IsRegular.card_dilate_le {B : Bohr G} (hB : B.IsRegular) {κ : ℝ}
    (hκ : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.dilate (1 + κ)).toFinset : ℝ) ≤
      (1 + 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) :=
  (hB.2 κ hκ).2

/-- Lower cardinality bound on small dilations of a regular Bohr set. -/
theorem Bohr.IsRegular.le_card_dilate {B : Bohr G} (hB : B.IsRegular) {κ : ℝ}
    (hκ : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (1 - 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) :=
  (hB.2 κ hκ).1

/-- Doubling bound `#(B.dilate (1 + κ)).toFinset ≤ 2 * #B.toFinset` for small perturbations of a
regular Bohr set. -/
theorem Bohr.IsRegular.card_dilate_le_two_mul {B : Bohr G} (hB : B.IsRegular) {κ : ℝ}
    (hκ : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.dilate (1 + κ)).toFinset : ℝ) ≤ 2 * (#B.toFinset : ℝ) := by
  have hD : (0 : ℝ) < max B.rank 1 := by positivity
  have hmul : 100 * (max B.rank 1 : ℝ) * |κ| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 100 * (max B.rank 1 : ℝ))
    rwa [mul_one_div_cancel (by positivity)] at this
  have hle := hB.card_dilate_le hκ
  nlinarith [Nat.cast_nonneg (α := ℝ) #B.toFinset]

/-- Sumset stability upper bound for `B.toFinset + (B.dilate κ).toFinset` when `B` is regular
and `0 ≤ κ ≤ 1 / (100 * max B.rank 1)`. -/
theorem Bohr.IsRegular.card_add_dilate_le [DecidableEq G] {B : Bohr G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤
      (1 + 100 * (max B.rank 1 : ℝ) * κ) * (#B.toFinset : ℝ) := by
  have hsub : B.toFinset + (B.dilate κ).toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    simpa [Bohr.dilate_one] using B.add_dilate_toFinset_subset 1 κ
  have hcard : (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have habs : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) := by rwa [abs_of_nonneg hκ0]
  have hreg := hB.card_dilate_le habs
  rw [abs_of_nonneg hκ0] at hreg
  exact hcard.trans hreg

/-- Doubling bound `#(B.toFinset + (B.dilate κ).toFinset) ≤ 2 * #B.toFinset` for a regular Bohr
set and `0 ≤ κ ≤ 1 / (100 * max B.rank 1)`. -/
theorem Bohr.IsRegular.card_add_dilate_le_two_mul [DecidableEq G] {B : Bohr G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤ 2 * (#B.toFinset : ℝ) := by
  have hsub : B.toFinset + (B.dilate κ).toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    simpa [Bohr.dilate_one] using B.add_dilate_toFinset_subset 1 κ
  have hcard : (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have habs : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) := by rwa [abs_of_nonneg hκ0]
  exact hcard.trans (hB.card_dilate_le_two_mul habs)

/-- Translation stability `B.toFinset \ (x +ᵥ B.toFinset)` for a regular Bohr set `B` and
`x ∈ (B.dilate κ).toFinset`. -/
theorem Bohr.IsRegular.card_sdiff_vadd_le [DecidableEq G] {B : Bohr G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ)))
    {x : G} (hx : x ∈ (B.dilate κ).toFinset) :
    (#(B.toFinset \ (x +ᵥ B.toFinset)) : ℝ) ≤
      100 * (max B.rank 1 : ℝ) * κ * (#B.toFinset : ℝ) := by
  have hinner_sub : (B.dilate (1 - κ)).toFinset ⊆ B.toFinset := by
    simpa [Bohr.dilate_one] using
      B.dilate_toFinset_mono hB.radius_pos.le (by linarith : 1 - κ ≤ 1)
  have hvadd_sub : x +ᵥ (B.dilate (1 - κ)).toFinset ⊆ B.toFinset := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
    have hmem : x + y ∈ (B.dilate κ).toFinset + (B.dilate (1 - κ)).toFinset :=
      Finset.add_mem_add hx hy
    have hsum := B.add_dilate_toFinset_subset κ (1 - κ) hmem
    simpa [show κ + (1 - κ) = 1 by ring, Bohr.dilate_one] using hsum
  have hsdiff_sub : B.toFinset \ (x +ᵥ B.toFinset) ⊆
      B.toFinset \ (x +ᵥ (B.dilate (1 - κ)).toFinset) :=
    Finset.sdiff_subset_sdiff Subset.rfl (Finset.vadd_finset_subset_vadd_finset hinner_sub)
  have hcard_vadd : #(x +ᵥ (B.dilate (1 - κ)).toFinset) = #(B.dilate (1 - κ)).toFinset := by
    refine (Finset.card_bij (fun y _ ↦ x + y)
      (fun y hy ↦ Finset.mem_vadd_finset.mpr ⟨y, hy, rfl⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h) ?_).symm
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
    exact ⟨y, hy, rfl⟩
  have hcard_le : #(B.toFinset \ (x +ᵥ B.toFinset)) ≤
      #B.toFinset - #(B.dilate (1 - κ)).toFinset := by
    calc
      #(B.toFinset \ (x +ᵥ B.toFinset))
        ≤ #(B.toFinset \ (x +ᵥ (B.dilate (1 - κ)).toFinset)) := Finset.card_le_card hsdiff_sub
      _ = #B.toFinset - #(x +ᵥ (B.dilate (1 - κ)).toFinset) := Finset.card_sdiff_of_subset hvadd_sub
      _ = #B.toFinset - #(B.dilate (1 - κ)).toFinset := by rw [hcard_vadd]
  have hcard_real : (#(B.toFinset \ (x +ᵥ B.toFinset)) : ℝ) ≤
      (#B.toFinset : ℝ) - (#(B.dilate (1 - κ)).toFinset : ℝ) := by
    have hle_inner : #(B.dilate (1 - κ)).toFinset ≤ #B.toFinset := Finset.card_le_card hinner_sub
    have h1 : (#(B.toFinset \ (x +ᵥ B.toFinset)) : ℝ) ≤
        ((#B.toFinset - #(B.dilate (1 - κ)).toFinset : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rwa [Nat.cast_sub hle_inner] at h1
  have habs : |-κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) := by
    rwa [abs_neg, abs_of_nonneg hκ0]
  have hlow := hB.le_card_dilate habs
  rw [abs_neg, abs_of_nonneg hκ0, show 1 + (-κ) = 1 - κ by ring] at hlow
  linarith

/-- Symmetric translation stability `(x +ᵥ B.toFinset) \ B.toFinset` for a regular Bohr set `B`
and `x ∈ (B.dilate κ).toFinset`. -/
theorem Bohr.IsRegular.card_vadd_sdiff_le [DecidableEq G] {B : Bohr G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ)))
    {x : G} (hx : x ∈ (B.dilate κ).toFinset) :
    (#((x +ᵥ B.toFinset) \ B.toFinset) : ℝ) ≤
      100 * (max B.rank 1 : ℝ) * κ * (#B.toFinset : ℝ) := by
  have houter_sub : B.toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    simpa [Bohr.dilate_one] using
      B.dilate_toFinset_mono hB.radius_pos.le (by linarith : 1 ≤ 1 + κ)
  have hvadd_sub : x +ᵥ B.toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
    have hmem : y + x ∈ (B.dilate 1).toFinset + (B.dilate κ).toFinset := by
      simpa [Bohr.dilate_one] using Finset.add_mem_add hy hx
    have hsum := B.add_dilate_toFinset_subset 1 κ hmem
    rwa [add_comm y x] at hsum
  have hsdiff_sub : (x +ᵥ B.toFinset) \ B.toFinset ⊆
      (B.dilate (1 + κ)).toFinset \ B.toFinset :=
    Finset.sdiff_subset_sdiff hvadd_sub Subset.rfl
  have hcard_le : #((x +ᵥ B.toFinset) \ B.toFinset) ≤
      #(B.dilate (1 + κ)).toFinset - #B.toFinset :=
    (Finset.card_le_card hsdiff_sub).trans_eq (Finset.card_sdiff_of_subset houter_sub)
  have hcard_real : (#((x +ᵥ B.toFinset) \ B.toFinset) : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) - (#B.toFinset : ℝ) := by
    have hle_outer : #B.toFinset ≤ #(B.dilate (1 + κ)).toFinset := Finset.card_le_card houter_sub
    have h1 : (#((x +ᵥ B.toFinset) \ B.toFinset) : ℝ) ≤
        ((#(B.dilate (1 + κ)).toFinset - #B.toFinset : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rwa [Nat.cast_sub hle_outer] at h1
  have habs : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) := by rwa [abs_of_nonneg hκ0]
  have hhi := hB.card_dilate_le habs
  rw [abs_of_nonneg hκ0] at hhi
  linarith

/-- Any formal Bohr set with empty frequency set and positive radius is regular. -/
theorem Bohr.IsRegular.rank_zero {B : Bohr G} (hfreq : B.freq = ∅) (hr : 0 < B.radius) :
    B.IsRegular := by
  refine ⟨hr, fun κ _ ↦ ?_⟩
  have hcard₁ : B.toFinset = univ := by
    ext x
    simp [Bohr.toFinset, hfreq]
  have hcard₂ : (B.dilate (1 + κ)).toFinset = univ := by
    ext x
    simp [Bohr.toFinset, Bohr.dilate, hfreq]
  rw [hcard₁, hcard₂]
  have hnn : (0 : ℝ) ≤ 100 * (max B.rank 1 : ℝ) * |κ| := by positivity
  have hcard_nn : (0 : ℝ) ≤ #(univ : Finset G) := Nat.cast_nonneg _
  constructor <;> nlinarith

end Regularity

/-! ### Chordal Bohr Doubling Bound -/

section Doubling

variable {G : Type*} [AddCommGroup G] [Fintype G]

private noncomputable def bin6 (t : ℝ) : Fin 6 :=
  ⟨min 5 ⌊(t + 1) * 3⌋₊, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)⟩

private lemma abs_sub_le_one_third_of_bin6_eq {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (heq : bin6 t₁ = bin6 t₂) :
    |t₁ - t₂| ≤ 1 / 3 := by
  set i := (bin6 t₁).val
  have hbin : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (bin6 t).val = i →
      (i : ℝ) ≤ (t + 1) * 3 ∧ (t + 1) * 3 ≤ (i : ℝ) + 1 := by
    intro t ht hti
    have hnn : 0 ≤ (t + 1) * 3 := by linarith [ht.1]
    have htop : (t + 1) * 3 ≤ 6 := by linarith [ht.2]
    dsimp [bin6] at hti
    set n := ⌊(t + 1) * 3⌋₊
    rcases le_total 5 n with h5n | hn5
    · have hi_eq : 5 = i := by simpa [min_eq_left h5n] using hti
      constructor
      · have hle : ((5 : ℕ) : ℝ) ≤ (t + 1) * 3 :=
          (Nat.cast_le.mpr h5n).trans (Nat.floor_le hnn)
        norm_num at hle
        rw [← hi_eq]
        norm_num
        exact hle
      · rw [← hi_eq]
        norm_num
        exact htop
    · have hi_eq : n = i := by simpa [min_eq_right hn5] using hti
      rw [← hi_eq]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hl₁, hu₁⟩ := hbin t₁ ht₁ rfl
  obtain ⟨hl₂, hu₂⟩ := hbin t₂ ht₂ (congr_arg Fin.val heq.symm)
  rw [abs_le]
  constructor <;> linarith

omit [Fintype G] in
/-- Fiberwise pigeonhole bound: if every pair `x, y ∈ S` with `f x = f y` satisfies `x - y ∈ T`,
then `#S ≤ Fintype.card α * #T`. -/
theorem card_le_card_mul_of_sig {α : Type*} [Fintype α]
    (S T : Finset G) (f : G → α)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x - y ∈ T) :
    #S ≤ Fintype.card α * #T := by
  classical
  have hpart : #S = ∑ a : α, #{x ∈ S | f x = a} := by
    simp [card_eq_sum_card_fiberwise (f := f) (s := S) (t := univ)]
  rw [hpart]
  calc
    ∑ a : α, #{x ∈ S | f x = a}
      ≤ ∑ _a : α, #T := by
        refine sum_le_sum fun a _ ↦ ?_
        rcases ({x ∈ S | f x = a} : Finset G).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
        · simp [hemp]
        · obtain ⟨hx₀S, hx₀f⟩ := mem_filter.mp hx₀
          refine card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
            (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
          obtain ⟨hxS, hxf⟩ := mem_filter.mp hx
          exact hf x hxS x₀ hx₀S (hxf.trans hx₀f.symm)
    _ = Fintype.card α * #T := by simp

/-- **Chordal Bohr doubling bound**: for every finite frequency set `Γ` on a finite abelian group
`G` and every `0 ≤ ρ`, `#(bohrFinset Γ ρ) ≤ 36 ^ #Γ * #(bohrFinset Γ (ρ / 2))`. -/
theorem card_bohrFinset_le_thirtySix_pow_mul_half (Γ : Finset (AddChar G ℂ)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    #(bohrFinset Γ ρ) ≤ 36 ^ #Γ * #(bohrFinset Γ (ρ / 2)) := by
  classical
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · norm_num
    exact Nat.le_mul_of_pos_left _ (by positivity)
  let c : ℂ → Fin 6 × Fin 6 := fun z ↦ (bin6 (z.re / ρ), bin6 (z.im / ρ))
  let C : G → (Γ → Fin 6 × Fin 6) := fun x ψ ↦ c (ψ.val x - 1)
  have hcard : Fintype.card (Γ → Fin 6 × Fin 6) = 36 ^ #Γ := by
    simp [show (6 : ℕ) * 6 = 36 by decide]
  rw [← hcard]
  refine card_le_card_mul_of_sig (bohrFinset Γ ρ) (bohrFinset Γ (ρ / 2)) C ?_
  intro x hx y hy hxy
  rw [mem_bohrFinset_iff]
  intro ψ hψ
  have hc : c (ψ x - 1) = c (ψ y - 1) := congr_fun hxy ⟨ψ, hψ⟩
  have hxψ : ‖ψ x - 1‖ ≤ ρ := (mem_bohrFinset_iff.mp hx) ψ hψ
  have hyψ : ‖ψ y - 1‖ ≤ ρ := (mem_bohrFinset_iff.mp hy) ψ hψ
  have hmem_Icc : ∀ z : ℂ, ‖z‖ ≤ ρ →
      z.re / ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im / ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have hre : |z.re| ≤ ρ := (Complex.abs_re_le_norm z).trans hz
    have him : |z.im| ≤ ρ := (Complex.abs_im_le_norm z).trans hz
    rw [abs_le] at hre him
    exact ⟨⟨by rw [le_div_iff₀ hρ_pos]; linarith, by rw [div_le_iff₀ hρ_pos]; linarith⟩,
      ⟨by rw [le_div_iff₀ hρ_pos]; linarith, by rw [div_le_iff₀ hρ_pos]; linarith⟩⟩
  obtain ⟨hx_re, hx_im⟩ := hmem_Icc (ψ x - 1) hxψ
  obtain ⟨hy_re, hy_im⟩ := hmem_Icc (ψ y - 1) hyψ
  have hre_div : |(ψ x - 1).re / ρ - (ψ y - 1).re / ρ| ≤ 1 / 3 :=
    abs_sub_le_one_third_of_bin6_eq hx_re hy_re (Prod.ext_iff.mp hc).1
  have him_div : |(ψ x - 1).im / ρ - (ψ y - 1).im / ρ| ≤ 1 / 3 :=
    abs_sub_le_one_third_of_bin6_eq hx_im hy_im (Prod.ext_iff.mp hc).2
  have hre_diff : |(ψ x).re - (ψ y).re| ≤ ρ / 3 := by
    have h1 : |((ψ x).re - (ψ y).re) / ρ| ≤ 1 / 3 := by
      simpa [Complex.sub_re, Complex.one_re, sub_div] using hre_div
    rw [abs_div, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos] at h1
    linarith
  have him_diff : |(ψ x).im - (ψ y).im| ≤ ρ / 3 := by
    have h1 : |((ψ x).im - (ψ y).im) / ρ| ≤ 1 / 3 := by
      simpa [Complex.sub_im, Complex.one_im, sub_div] using him_div
    rw [abs_div, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos] at h1
    linarith
  have hnorm_eq : ‖ψ (x - y) - 1‖ = ‖ψ x - ψ y‖ := by
    calc
      ‖ψ (x - y) - 1‖ = ‖ψ y‖ * ‖ψ (x - y) - 1‖ := by rw [ψ.norm_apply, one_mul]
      _ = ‖ψ y * (ψ (x - y) - 1)‖ := (norm_mul _ _).symm
      _ = ‖ψ x - ψ y‖ := by
          congr 1
          rw [mul_sub, mul_one, ← ψ.map_add_eq_mul, add_sub_cancel]
  rw [hnorm_eq]
  have hsq : ‖ψ x - ψ y‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre_sq : ((ψ x - ψ y).re) ^ 2 ≤ (ρ / 3) ^ 2 := by
      rw [Complex.sub_re, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ψ x).re - (ψ y).re)]) hre_diff
    have him_sq : ((ψ x - ψ y).im) ^ 2 ≤ (ρ / 3) ^ 2 := by
      rw [Complex.sub_im, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ψ x).im - (ψ y).im)]) him_diff
    rw [← sq ((ψ x - ψ y).re), ← sq ((ψ x - ψ y).im)]
    nlinarith [sq_nonneg ρ]
  have hhalf : 0 ≤ ρ / 2 := by positivity
  nlinarith [norm_nonneg (ψ x - ψ y)]

end Doubling

/-! ### Finite-Step Rising Sun and Bourgain's Regularity Existence Theorem -/

section BourgainRegularity

/-- Length covering inequality for half-open intervals: if `Set.Ico a b` is covered by finitely
many intervals `Set.Ico (l i) (r i)`, then `b - a ≤ ∑ i ∈ s, max 0 (r i - l i)`. -/
theorem le_sum_length_of_Ico_subset_biUnion {ι : Type*} (s : Finset ι)
    (l r : ι → ℝ) {a b : ℝ}
    (hcov : Set.Ico a b ⊆ ⋃ i ∈ s, Set.Ico (l i) (r i)) :
    b - a ≤ ∑ i ∈ s, max 0 (r i - l i) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing a s with
  | ind n ih =>
    rcases le_or_gt b a with hba | hab
    · have hsum_nn : 0 ≤ ∑ i ∈ s, max 0 (r i - l i) :=
        Finset.sum_nonneg fun i _ ↦ le_max_left 0 _
      linarith
    · have ha : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
      have hmem := hcov ha
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨i₀, hi₀s, hl₀, hr₀⟩ := hmem
      have hcov' : Set.Ico (r i₀) b ⊆ ⋃ i ∈ s.erase i₀, Set.Ico (l i) (r i) := by
        intro x hx
        have hxab : x ∈ Set.Ico a b := ⟨hr₀.le.trans hx.1, hx.2⟩
        have hmem' := hcov hxab
        rw [Set.mem_iUnion₂] at hmem'
        obtain ⟨i, his, hli, hri⟩ := hmem'
        have hine : i ≠ i₀ := by
          rintro rfl
          linarith [hx.1]
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hine, his⟩, hli, hri⟩
      have hlt : (s.erase i₀).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hi₀s
      have hrec := ih (s.erase i₀).card hlt (s.erase i₀) hcov' rfl
      have hfirst : r i₀ - a ≤ max 0 (r i₀ - l i₀) :=
        (by linarith : r i₀ - a ≤ r i₀ - l i₀).trans (le_max_right _ _)
      have hsum : ∑ i ∈ s, max 0 (r i - l i) =
          max 0 (r i₀ - l i₀) + ∑ i ∈ s.erase i₀, max 0 (r i - l i) :=
        (Finset.add_sum_erase s (fun i ↦ max 0 (r i - l i)) hi₀s).symm
      linarith

private lemma log_thirtySix_lt_four : Real.log 36 < 4 := by
  have h36 : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
  rw [h36, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hneg : 1 - u ≤ Real.exp (-u) := by
    linarith [Real.add_one_le_exp (-u)]
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact (inv_anti₀ hpos hneg).trans_eq (by simp)
  have hrat : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  exact hinv.trans hrat

private lemma sum_fin_list_map {α : Type*} (L : List α) (f : α → ℝ) :
    ∑ i : Fin L.length, f L[i] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs =>
    simp [Fin.sum_univ_succ]

private lemma rising_sun_right (g : ℝ → ℝ) {K : ℝ} (hK : 0 < K) {a b : ℝ} (hab : a ≤ b)
    (hmono : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → g s ≤ g t)
    (P : Finset ℝ) (hP : ∀ p ∈ P, a < p ∧ p ≤ b)
    (hconst : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b →
      (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t) :
    ∃ L : List (ℝ × ℝ),
      (∀ t ∈ Set.Ico a b, (∃ y ∈ Set.Ioc t b, K * (y - t) < g y - g t) →
        ∃ lr ∈ L, t ∈ Set.Ico lr.1 lr.2) ∧
      (L.map fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤ (g b - g a) / K := by
  classical
  induction hn : P.card using Nat.strong_induction_on generalizing a P with
  | ind n ih =>
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · refine ⟨[], fun t ht ⟨y, hy, hbad⟩ ↦ ?_,
        by simp [div_nonneg (sub_nonneg.mpr (hmono le_rfl hab le_rfl)) hK.le]⟩
      have hgy : g t = g y := hconst ht.1 hy.1.le hy.2 (by simp)
      have hpos : 0 < K * (y - t) := mul_pos hK (sub_pos.mpr hy.1)
      linarith
    · let F : ℝ → ℝ := fun x ↦ g x - K * x
      obtain ⟨pstar, hpstar_mem, hpstar_max⟩ := P.exists_max_image F hPne
      obtain ⟨hpstar_a, hpstar_b⟩ := hP pstar hpstar_mem
      have hnot_bad_of_le : ∀ t ∈ Set.Ico a pstar, F pstar ≤ F t →
          ¬∃ y ∈ Set.Ioc t b, K * (y - t) < g y - g t := by
        intro t ht hFt ⟨y, hy, hbad⟩
        have hFy : F t < F y := by dsimp [F]; linarith
        have hg_lt : g t < g y := by
          have hKt : K * t < K * y := mul_lt_mul_of_pos_left hy.1 hK
          dsimp [F] at hFy
          linarith
        have hex_jump : ∃ u ∈ P, t < u ∧ u ≤ y := by
          by_contra hno
          push Not at hno
          have heq := hconst ht.1 hy.1.le hy.2 (fun u hu ↦ by
            rintro ⟨htu, huy⟩
            exact (hno u hu htu).not_ge huy)
          linarith
        let U : Finset ℝ := P.filter fun u ↦ u ≤ y
        have hUne : U.Nonempty := by
          obtain ⟨w, hwP, _, hwy⟩ := hex_jump
          exact ⟨w, mem_filter.mpr ⟨hwP, hwy⟩⟩
        let u := U.max' hUne
        have hu_mem : u ∈ U := U.max'_mem hUne
        have huP : u ∈ P := (mem_filter.mp hu_mem).1
        have huy : u ≤ y := (mem_filter.mp hu_mem).2
        have htu : t < u := by
          obtain ⟨w, hwP, htw, hwy⟩ := hex_jump
          exact htw.trans_le (U.le_max' w (mem_filter.mpr ⟨hwP, hwy⟩))
        have hua : a ≤ u := ht.1.trans htu.le
        have hguy : g u = g y := by
          refine hconst hua huy hy.2 fun z hz ⟨huz, hzy⟩ ↦ ?_
          have hz_le : z ≤ u := U.le_max' z (mem_filter.mpr ⟨hz, hzy⟩)
          linarith
        have hFyFu : F y ≤ F u := by
          dsimp [F]
          rw [hguy]
          linarith [mul_le_mul_of_nonneg_left huy hK.le]
        have hFup : F u ≤ F pstar := hpstar_max u huP
        linarith
      let P' : Finset ℝ := P.filter fun q ↦ pstar < q
      have hP'card : P'.card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        have := (mem_filter.mp (hsub hpstar_mem)).2
        exact lt_irrefl pstar this
      have hP' : ∀ q ∈ P', pstar < q ∧ q ≤ b := fun q hq ↦
        ⟨(mem_filter.mp hq).2, (hP q (mem_filter.mp hq).1).2⟩
      have hmono' : ∀ ⦃s t : ℝ⦄, pstar ≤ s → s ≤ t → t ≤ b → g s ≤ g t :=
        fun s t hs hst htb ↦ hmono (hpstar_a.le.trans hs) hst htb
      have hconst' : ∀ ⦃s t : ℝ⦄, pstar ≤ s → s ≤ t → t ≤ b →
          (∀ q ∈ P', ¬(s < q ∧ q ≤ t)) → g s = g t := by
        intro s t hs hst htb hno
        refine hconst (hpstar_a.le.trans hs) hst htb fun q hq ⟨hsq, hqt⟩ ↦ ?_
        exact hno q (mem_filter.mpr ⟨hq, hs.trans_lt hsq⟩) ⟨hsq, hqt⟩
      obtain ⟨L', hL'cov, hL'sum⟩ := ih P'.card hP'card hpstar_b hmono' P' hP' hconst' rfl
      let P_before : Finset ℝ := insert a (P.filter fun q ↦ q < pstar)
      have hP_before_bounds : ∀ q ∈ P_before, a ≤ q ∧ q < pstar := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq'
        · exact ⟨le_rfl, hpstar_a⟩
        · exact ⟨(hP q (mem_filter.mp hq').1).1.le, (mem_filter.mp hq').2⟩
      let T : Finset ℝ := P_before.filter fun q ↦
        ∃ t ∈ Set.Ico a pstar, q ≤ t ∧ (∀ u ∈ P, ¬(q < u ∧ u ≤ t)) ∧ F t < F pstar
      rcases T.eq_empty_or_nonempty with hTempty | hTne
      · refine ⟨L', fun t ht hbad ↦ ?_, ?_⟩
        · rcases lt_or_ge t pstar with htp | hpt
          · exfalso
            let S_t : Finset ℝ := P_before.filter fun q ↦ q ≤ t
            have hSt_ne : S_t.Nonempty := ⟨a, mem_filter.mpr ⟨mem_insert_self a _, ht.1⟩⟩
            let q := S_t.max' hSt_ne
            have hq_mem : q ∈ S_t := S_t.max'_mem hSt_ne
            have hq_Pb : q ∈ P_before := (mem_filter.mp hq_mem).1
            have hqt : q ≤ t := (mem_filter.mp hq_mem).2
            have hq_no : ∀ u ∈ P, ¬(q < u ∧ u ≤ t) := by
              intro u hu ⟨hqu, hut⟩
              have hu_Pb : u ∈ P_before :=
                mem_insert_of_mem (mem_filter.mpr ⟨hu, hut.trans_lt htp⟩)
              have hu_le : u ≤ q := S_t.le_max' u (mem_filter.mpr ⟨hu_Pb, hut⟩)
              linarith
            have hFt_ge : F pstar ≤ F t := by
              by_contra hFt_lt
              push Not at hFt_lt
              have hqT : q ∈ T := mem_filter.mpr ⟨hq_Pb, t, ⟨ht.1, htp⟩, hqt, hq_no, hFt_lt⟩
              simp [hTempty] at hqT
            exact hnot_bad_of_le t ⟨ht.1, htp⟩ hFt_ge hbad
          · exact hL'cov t ⟨hpt, ht.2⟩ hbad
        · have hga : g a ≤ g pstar := hmono le_rfl hpstar_a.le hpstar_b
          exact hL'sum.trans (div_le_div_of_nonneg_right (by linarith) hK.le)
      · let qstar := T.min' hTne
        have hqstar_T : qstar ∈ T := T.min'_mem hTne
        have hqstar_Pb : qstar ∈ P_before := (mem_filter.mp hqstar_T).1
        obtain ⟨hqstar_a, hqstar_p⟩ := hP_before_bounds qstar hqstar_Pb
        obtain ⟨t₀, ht₀, hqstar_t₀, ht₀_no, hFt₀⟩ := (mem_filter.mp hqstar_T).2
        have hg_qt₀ : g qstar = g t₀ := hconst hqstar_a hqstar_t₀ (ht₀.2.le.trans hpstar_b) ht₀_no
        have hrat_lt : (g qstar - F pstar) / K < t₀ := by
          rw [div_lt_iff₀ hK]
          dsimp [F] at hFt₀
          rw [← hg_qt₀] at hFt₀
          linarith
        let l : ℝ := max qstar ((g qstar - F pstar) / K)
        have hlp : l < pstar := max_lt hqstar_p (hrat_lt.trans ht₀.2)
        refine ⟨(l, pstar) :: L', fun t ht hbad ↦ ?_, ?_⟩
        · rcases lt_or_ge t pstar with htp | hpt
          · rcases le_or_gt l t with hlt | htl
            · exact ⟨(l, pstar), by simp, hlt, htp⟩
            · exfalso
              let S_t : Finset ℝ := P_before.filter fun q ↦ q ≤ t
              have hSt_ne : S_t.Nonempty := ⟨a, mem_filter.mpr ⟨mem_insert_self a _, ht.1⟩⟩
              let q := S_t.max' hSt_ne
              have hq_mem : q ∈ S_t := S_t.max'_mem hSt_ne
              have hq_Pb : q ∈ P_before := (mem_filter.mp hq_mem).1
              have hqt : q ≤ t := (mem_filter.mp hq_mem).2
              have hq_no : ∀ u ∈ P, ¬(q < u ∧ u ≤ t) := by
                intro u hu ⟨hqu, hut⟩
                have hu_Pb : u ∈ P_before :=
                  mem_insert_of_mem (mem_filter.mpr ⟨hu, hut.trans_lt htp⟩)
                have hu_le : u ≤ q := S_t.le_max' u (mem_filter.mpr ⟨hu_Pb, hut⟩)
                linarith
              have hFt_ge : F pstar ≤ F t := by
                by_contra hFt_lt
                push Not at hFt_lt
                have hqT : q ∈ T := mem_filter.mpr ⟨hq_Pb, t, ⟨ht.1, htp⟩, hqt, hq_no, hFt_lt⟩
                have hqstar_le_q : qstar ≤ q := T.min'_le q hqT
                have hqstar_le_t : qstar ≤ t := hqstar_le_q.trans hqt
                have ht_lt_rat : t < (g qstar - F pstar) / K := by
                  rcases lt_max_iff.mp htl with h1 | h2
                  · linarith
                  · exact h2
                have hKt_lt : K * t < g qstar - F pstar := by
                  rw [mul_comm]
                  exact (lt_div_iff₀ hK).mp ht_lt_rat
                have hg_qt : g qstar ≤ g t := hmono hqstar_a hqstar_le_t (htp.le.trans hpstar_b)
                dsimp [F] at hFt_lt
                linarith
              exact hnot_bad_of_le t ⟨ht.1, htp⟩ hFt_ge hbad
          · obtain ⟨lr, hlr_mem, hlr_t⟩ := hL'cov t ⟨hpt, ht.2⟩ hbad
            exact ⟨lr, by simp [hlr_mem], hlr_t⟩
        · simp only [List.map_cons, List.sum_cons]
          have hmax_pos : max 0 (pstar - l) = pstar - l := max_eq_right (sub_nonneg.mpr hlp.le)
          have hpl_le : pstar - l ≤ (g pstar - g a) / K := by
            have hl_ge : (g qstar - F pstar) / K ≤ l := le_max_right _ _
            have hga_gq : g a ≤ g qstar := hmono le_rfl hqstar_a (hqstar_p.le.trans hpstar_b)
            have hdiff : pstar - (g qstar - F pstar) / K = (g pstar - g qstar) / K := by
              dsimp [F]
              field_simp [hK.ne']
              ring
            calc
              pstar - l ≤ pstar - (g qstar - F pstar) / K := by linarith
              _ = (g pstar - g qstar) / K := hdiff
              _ ≤ (g pstar - g a) / K := div_le_div_of_nonneg_right (by linarith) hK.le
          rw [hmax_pos]
          calc
            (pstar - l) + (L'.map fun lr ↦ max 0 (lr.2 - lr.1)).sum
              ≤ (g pstar - g a) / K + (g b - g pstar) / K := add_le_add hpl_le hL'sum
            _ = (g b - g a) / K := by ring

/-- Finite-step Rising Sun scale-selection lemma: a monotone step function `g` on `[1/2, 1]` with
jump set `P ⊆ (1/2, 1]` and total growth `g 1 - g (1/2) ≤ 4 * D` admits a scale
`t₀ ∈ [5/8, 7/8)` that is two-sided `(50 * D)`-Lipschitz-stable within `[1/2, 1]`. -/
theorem exists_good_scale_of_jump_set (g : ℝ → ℝ) (P : Finset ℝ) {D : ℝ} (hD_pos : 0 < D)
    (hg_mono : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → g s ≤ g t)
    (hg_total : g 1 - g (1 / 2) ≤ 4 * D)
    (hP_bounds : ∀ p ∈ P, 1 / 2 < p ∧ p ≤ 1)
    (hg_const : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 →
      (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t) :
    ∃ t₀ ∈ Set.Ico (5 / 8 : ℝ) (7 / 8),
      (¬∃ y ∈ Set.Ioc t₀ 1, (50 * D) * (y - t₀) < g y - g t₀) ∧
      (¬∃ x ∈ Set.Ico (1 / 2) t₀, (50 * D) * (t₀ - x) < g t₀ - g x) := by
  classical
  let K : ℝ := 50 * D
  have hK_pos : 0 < K := by positivity
  obtain ⟨L₁, hL₁cov, hL₁sum⟩ := rising_sun_right g hK_pos (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hg_mono P hP_bounds hg_const
  have hL₁_bound : (L₁.map fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤ 2 / 25 := by
    have hdiv : (g 1 - g (1 / 2)) / K ≤ (4 * D) / (50 * D) :=
      div_le_div_of_nonneg_right hg_total hK_pos.le
    have hsimp : (4 * D) / (50 * D) = 2 / 25 := by
      field_simp [hD_pos.ne']
      norm_num
    linarith
  let P_before_fn : ℝ → Finset ℝ := fun t ↦ insert (1 / 2) (P.filter fun q ↦ q < t)
  let g_minus : ℝ → ℝ := fun t ↦
    if t ∈ P then g ((P_before_fn t).max' ⟨1 / 2, mem_insert_self _ _⟩) else g t
  have hP_before_le : ∀ {t : ℝ}, 1 / 2 ≤ t → t ≤ 1 →
      ∀ q ∈ P_before_fn t, 1 / 2 ≤ q ∧ q ≤ t := by
    intro t ht _ q hq
    rcases mem_insert.mp hq with rfl | hq'
    · exact ⟨le_rfl, ht⟩
    · exact ⟨(hP_bounds q (mem_filter.mp hq').1).1.le, (mem_filter.mp hq').2.le⟩
  have hgm_eq : ∀ {t : ℝ}, t ∈ P →
      ∃ p' ∈ P_before_fn t, p' < t ∧ (∀ q ∈ P, ¬(p' < q ∧ q < t)) ∧ g_minus t = g p' := by
    intro t ht
    have hne : (P_before_fn t).Nonempty := ⟨1 / 2, mem_insert_self _ _⟩
    let p' := (P_before_fn t).max' hne
    have hp'mem : p' ∈ P_before_fn t := Finset.max'_mem _ hne
    have hp'lt : p' < t := by
      rcases mem_insert.mp hp'mem with hp'eq | hq'
      · rw [hp'eq]
        exact (hP_bounds t ht).1
      · exact (mem_filter.mp hq').2
    have hp'no : ∀ q ∈ P, ¬(p' < q ∧ q < t) := by
      intro q hq ⟨hp'q, hqt⟩
      have hq_mem : q ∈ P_before_fn t := mem_insert_of_mem (mem_filter.mpr ⟨hq, hqt⟩)
      have hle := Finset.le_max' (P_before_fn t) q hq_mem
      linarith
    exact ⟨p', hp'mem, hp'lt, hp'no, by simp [g_minus, ht, p']⟩
  have hgm_mono : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → g_minus s ≤ g_minus t := by
    intro s t hs hst ht
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · rfl
    have hgs_le : g_minus s ≤ g s := by
      by_cases hsP : s ∈ P
      · obtain ⟨p', hp'mem, hp'lt, _, heq⟩ := hgm_eq hsP
        rw [heq]
        exact hg_mono (hP_before_le hs (hst.trans ht) p' hp'mem).1 hp'lt.le (hst.trans ht)
      · simp [g_minus, hsP]
    by_cases htP : t ∈ P
    · obtain ⟨p', hp'mem, hp'lt, hp'no, heq⟩ := hgm_eq htP
      rw [heq]
      have hp'ge : 1 / 2 ≤ p' := (hP_before_le (hs.trans hst) ht p' hp'mem).1
      rcases le_or_gt s p' with hsp' | hp's
      · exact hgs_le.trans (hg_mono hs hsp' (hp'lt.le.trans ht))
      · have hgs_eq : g p' = g s := by
          refine hg_const hp'ge hp's.le (hst.trans ht) fun q hq ⟨hp'q, hqs⟩ ↦ ?_
          exact hp'no q hq ⟨hp'q, hqs.trans_lt hst_lt⟩
        rw [hgs_eq]
        exact hgs_le
    · have hgt : g_minus t = g t := by simp [g_minus, htP]
      rw [hgt]
      exact hgs_le.trans (hg_mono hs hst ht)
  let g_hat : ℝ → ℝ := fun u ↦ -g_minus (3 / 2 - u)
  let Q : Finset ℝ := (P.filter fun p ↦ p < 1).image fun p ↦ 3 / 2 - p
  have hQ_bounds : ∀ q ∈ Q, 1 / 2 < q ∧ q ≤ 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hp_mem, hp_lt1⟩ := mem_filter.mp hp
    obtain ⟨hp_half, _⟩ := hP_bounds p hp_mem
    exact ⟨by linarith, by linarith⟩
  have hgh_mono : ∀ ⦃u v : ℝ⦄, 1 / 2 ≤ u → u ≤ v → v ≤ 1 → g_hat u ≤ g_hat v := by
    intro u v hu huv hv
    dsimp [g_hat]
    have h1 : 1 / 2 ≤ 3 / 2 - v := by linarith
    have h2 : 3 / 2 - u ≤ 1 := by linarith
    linarith [hgm_mono h1 (by linarith) h2]
  have hgh_const : ∀ ⦃u v : ℝ⦄, 1 / 2 ≤ u → u ≤ v → v ≤ 1 →
      (∀ q ∈ Q, ¬(u < q ∧ q ≤ v)) → g_hat u = g_hat v := by
    intro u v hu huv hv hno
    dsimp [g_hat]
    congr 1
    let s := 3 / 2 - v
    let t := 3 / 2 - u
    have hs : 1 / 2 ≤ s := by dsimp [s]; linarith
    have ht : t ≤ 1 := by dsimp [t]; linarith
    have hst : s ≤ t := by dsimp [s, t]; linarith
    have hnoP : ∀ p ∈ P, p < 1 → ¬(s ≤ p ∧ p < t) := by
      intro p hp hp1 ⟨hsp, hpt⟩
      have hqQ : 3 / 2 - p ∈ Q := mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hp1⟩, rfl⟩
      have hsp' : s ≤ p := hsp
      have hpt' : p < t := hpt
      dsimp [s] at hsp'
      dsimp [t] at hpt'
      exact hno (3 / 2 - p) hqQ ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hst with heq | hst_lt
    · exact congrArg g_minus heq.symm
    · have hs_notP : s ∉ P := fun hsP ↦ hnoP s hsP (hst_lt.trans_le ht) ⟨le_rfl, hst_lt⟩
      have hgms : g_minus s = g s := by simp [g_minus, hs_notP]
      rw [hgms]
      by_cases htP : t ∈ P
      · obtain ⟨p', hp'mem, hp'lt, hp'no, heq⟩ := hgm_eq htP
        rw [heq]
        have hp'ge : 1 / 2 ≤ p' := (hP_before_le (hs.trans hst) ht p' hp'mem).1
        have hp'le_s : p' ≤ s := by
          by_contra hsp'
          push Not at hsp'
          rcases eq_or_lt_of_le hp'ge with hp'half | hp'gt
          · linarith
          · have hp'P : p' ∈ P := by
              rcases mem_insert.mp hp'mem with h12 | hp'f
              · linarith
              · exact (mem_filter.mp hp'f).1
            exact hnoP p' hp'P (hp'lt.trans_le ht) ⟨hsp'.le, hp'lt⟩
        refine hg_const hp'ge hp'le_s (hst.trans ht) fun q hq ⟨hp'q, hqs⟩ ↦ ?_
        exact hp'no q hq ⟨hp'q, hqs.trans_lt hst_lt⟩
      · have hgmt : g_minus t = g t := by simp [g_minus, htP]
        rw [hgmt]
        symm
        refine hg_const hs hst ht fun q hq ⟨hsq, hqt⟩ ↦ ?_
        rcases eq_or_lt_of_le hqt with hq_eq | hqt_lt
        · exact htP (hq_eq ▸ hq)
        · exact hnoP q hq (hqt_lt.trans_le ht) ⟨hsq.le, hqt_lt⟩
  obtain ⟨L₂, hL₂cov, hL₂sum⟩ := rising_sun_right g_hat hK_pos (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hgh_mono Q hQ_bounds hgh_const
  have hgh_total : g_hat 1 - g_hat (1 / 2) ≤ 4 * D := by
    have h12notP : (1 / 2 : ℝ) ∉ P := fun h ↦ lt_irrefl _ (hP_bounds (1 / 2) h).1
    have hhat1 : g_hat 1 = -g (1 / 2) := by
      dsimp [g_hat]
      have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      rw [hsub]
      congr 1
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (h12notP h)
    have hhat12 : -g 1 ≤ g_hat (1 / 2) := by
      dsimp [g_hat]
      have hsub : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
      rw [hsub]
      by_cases h1P : (1 : ℝ) ∈ P
      · obtain ⟨p', hp'mem, hp'lt, _, heq⟩ := hgm_eq h1P
        rw [heq]
        have h12p' := (hP_before_le (by norm_num) le_rfl p' hp'mem).1
        linarith [hg_mono h12p' hp'lt.le le_rfl]
      · have hgm1 : g_minus 1 = g 1 := ite_eq_right_iff.mpr fun h ↦ False.elim (h1P h)
        rw [hgm1]
    linarith
  have hL₂_bound : (L₂.map fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤ 2 / 25 := by
    have hdiv : (g_hat 1 - g_hat (1 / 2)) / K ≤ (4 * D) / (50 * D) :=
      div_le_div_of_nonneg_right hgh_total hK_pos.le
    have hsimp : (4 * D) / (50 * D) = 2 / 25 := by
      field_simp [hD_pos.ne']
      norm_num
    linarith
  have hden_pos : (0 : ℝ) < (L₂.length : ℝ) + P.card + 1 := by
    have h1 : (0 : ℝ) ≤ L₂.length := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    linarith
  let ε : ℝ := 1 / (200 * ((L₂.length : ℝ) + P.card + 1))
  have hε_pos : 0 < ε := one_div_pos.mpr (mul_pos (by norm_num) hden_pos)
  let L₂_shift : List (ℝ × ℝ) := L₂.map fun lr ↦ (3 / 2 - lr.2, 3 / 2 - lr.1 + ε)
  let L_jump : List (ℝ × ℝ) := P.toList.map fun p ↦ (p, p + ε)
  let L : List (ℝ × ℝ) := L₁ ++ (L₂_shift ++ L_jump)
  have hL_sum_lt : (L.map fun lr ↦ max 0 (lr.2 - lr.1)).sum < 1 / 4 := by
    have hshift_sum : ∀ M : List (ℝ × ℝ),
        ((M.map fun lr ↦ (3 / 2 - lr.2, 3 / 2 - lr.1 + ε)).map
          fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤
          (M.map fun lr ↦ max 0 (lr.2 - lr.1)).sum + (M.length : ℝ) * ε := by
      intro M
      induction M with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        have hterm : max 0 ((3 / 2 - x.1 + ε) - (3 / 2 - x.2)) ≤ max 0 (x.2 - x.1) + ε := by
          have h1 : (3 / 2 - x.1 + ε) - (3 / 2 - x.2) = (x.2 - x.1) + ε := by ring
          rw [h1]
          exact max_le (by linarith [le_max_left 0 (x.2 - x.1), hε_pos])
            (by linarith [le_max_right 0 (x.2 - x.1)])
        linarith
    have hL₂_shift_sum : (L₂_shift.map fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤
        (L₂.map fun lr ↦ max 0 (lr.2 - lr.1)).sum + (L₂.length : ℝ) * ε := hshift_sum L₂
    have hL_jump_sum : (L_jump.map fun lr ↦ max 0 (lr.2 - lr.1)).sum = (P.card : ℝ) * ε := by
      have hlen : P.toList.length = P.card := Finset.length_toList P
      have hconst_ε : ∀ p ∈ P.toList, max 0 ((p + ε) - p) = ε := fun p _ ↦ by
        rw [show p + ε - p = ε by ring, max_eq_right hε_pos.le]
      have hsum_map : (L_jump.map fun lr ↦ max 0 (lr.2 - lr.1)).sum =
          (P.toList.map fun _ ↦ ε).sum := by
        dsimp [L_jump]
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun p hp ↦ hconst_ε p hp
      rw [hsum_map, List.map_const', List.sum_replicate, nsmul_eq_mul, hlen]
    have hε_total : ((L₂.length : ℝ) + P.card) * ε < 1 / 100 := by
      dsimp [ε]
      have hlt1 : ((L₂.length : ℝ) + P.card) / ((L₂.length : ℝ) + P.card + 1) < 1 := by
        rw [div_lt_one hden_pos]
        linarith
      have hmul : ((L₂.length : ℝ) + P.card) *
          (1 / (200 * ((L₂.length : ℝ) + P.card + 1))) =
          (((L₂.length : ℝ) + P.card) / ((L₂.length : ℝ) + P.card + 1)) / 200 := by
        rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [hmul]
      linarith
    dsimp [L]
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    linarith
  by_contra hnone
  push Not at hnone
  have hcov : Set.Ico (5 / 8 : ℝ) (7 / 8) ⊆
      ⋃ i : Fin L.length, Set.Ico L[i].1 L[i].2 := by
    intro t ht
    have ht_in : ∃ lr ∈ L, t ∈ Set.Ico lr.1 lr.2 := by
      by_cases hright : ∃ y ∈ Set.Ioc t 1, K * (y - t) < g y - g t
      · obtain ⟨lr, hlr, htlr⟩ := hL₁cov t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hright
        exact ⟨lr, by simp [L, hlr], htlr⟩
      · have hright_le : ∀ y ∈ Set.Ioc t 1, g y - g t ≤ K * (y - t) := fun y hy ↦
          not_lt.mp fun hlt ↦ hright ⟨y, hy, hlt⟩
        obtain ⟨x, hx, hleft⟩ := hnone t ht hright_le
        by_cases htP : t ∈ P
        · refine ⟨(t, t + ε), ?_, ⟨le_rfl, by linarith⟩⟩
          simp only [L, List.mem_append, L_jump, List.mem_map, Finset.mem_toList]
          exact Or.inr (Or.inr ⟨t, htP, rfl⟩)
        · have hgx_lt : g x < g t := by
            have hKx : 0 < K * (t - x) := mul_pos hK_pos (sub_pos.mpr hx.2)
            linarith
          have hex_p : ∃ p ∈ P, x < p ∧ p < t := by
            by_contra hno
            push Not at hno
            have heq : g x = g t := by
              refine hg_const hx.1 hx.2.le (by linarith [ht.2]) fun p hp ⟨hxp, hpt⟩ ↦ ?_
              rcases eq_or_lt_of_le hpt with rfl | hpt_lt
              · exact htP hp
              · exact (hno p hp hxp).not_gt hpt_lt
            linarith
          let S_p : Finset ℝ := P.filter fun p ↦ x < p
          have hSp_ne : S_p.Nonempty := by
            obtain ⟨w, hwP, hxw, _⟩ := hex_p
            exact ⟨w, mem_filter.mpr ⟨hwP, hxw⟩⟩
          let p_next := S_p.min' hSp_ne
          have hp_mem : p_next ∈ S_p := S_p.min'_mem hSp_ne
          have hpP : p_next ∈ P := (mem_filter.mp hp_mem).1
          have hxp : x < p_next := (mem_filter.mp hp_mem).2
          have hpt : p_next < t := by
            obtain ⟨w, hwP, hxw, hwt⟩ := hex_p
            exact (S_p.min'_le w (mem_filter.mpr ⟨hwP, hxw⟩)).trans_lt hwt
          obtain ⟨p', hp'mem, hp'lt, hp'no, hgm_pnext⟩ := hgm_eq hpP
          have hp'le_x : p' ≤ x := by
            by_contra hxp'
            push Not at hxp'
            have hp'P : p' ∈ P := by
              rcases mem_insert.mp hp'mem with rfl | hp'f
              · linarith [hx.1]
              · exact (mem_filter.mp hp'f).1
            have := S_p.min'_le p' (mem_filter.mpr ⟨hp'P, hxp'⟩)
            linarith
          have hgp'_x : g p' = g x := by
            have hp'ge : 1 / 2 ≤ p' := (hP_before_le (hP_bounds p_next hpP).1.le
              (hP_bounds p_next hpP).2 p' hp'mem).1
            refine hg_const hp'ge hp'le_x (hx.2.le.trans (by linarith [ht.2])) ?_
            intro q hq ⟨hp'q, hqx⟩
            exact hp'no q hq ⟨hp'q, hqx.trans_lt hxp⟩
          have hu_mem : 3 / 2 - t ∈ Set.Ico (1 / 2 : ℝ) 1 :=
            ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have hy_mem : 3 / 2 - p_next ∈ Set.Ioc (3 / 2 - t) 1 :=
            ⟨by linarith, by linarith [(hP_bounds p_next hpP).1]⟩
          have hbad_hat : K * ((3 / 2 - p_next) - (3 / 2 - t)) <
              g_hat (3 / 2 - p_next) - g_hat (3 / 2 - t) := by
            have hgt_hat : g_hat (3 / 2 - t) = -g t := by
              dsimp [g_hat]
              rw [show 3 / 2 - (3 / 2 - t) = t by ring]
              simp [g_minus, htP]
            have hgp_hat : g_hat (3 / 2 - p_next) = -g x := by
              dsimp [g_hat]
              rw [show 3 / 2 - (3 / 2 - p_next) = p_next by ring, hgm_pnext, hgp'_x]
            rw [hgt_hat, hgp_hat]
            have hK_lt : K * (t - p_next) < K * (t - x) :=
              mul_lt_mul_of_pos_left (by linarith) hK_pos
            linarith
          obtain ⟨lr, hlr_mem, hlr_u⟩ :=
            hL₂cov (3 / 2 - t) hu_mem ⟨3 / 2 - p_next, hy_mem, hbad_hat⟩
          refine ⟨(3 / 2 - lr.2, 3 / 2 - lr.1 + ε), ?_,
            ⟨by linarith [hlr_u.2], by linarith [hlr_u.1]⟩⟩
          simp only [L, List.mem_append, L₂_shift, List.mem_map]
          exact Or.inr (Or.inl ⟨lr, hlr_mem, rfl⟩)
    obtain ⟨lr, hlr_mem, htlr⟩ := ht_in
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlr_mem
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, htlr⟩
  have hlen := le_sum_length_of_Ico_subset_biUnion univ (fun i : Fin L.length ↦ L[i].1)
    (fun i : Fin L.length ↦ L[i].2) (by simpa using hcov)
  have hsum_eq : ∑ i : Fin L.length, max 0 (L[i].2 - L[i].1) =
      (L.map fun lr ↦ max 0 (lr.2 - lr.1)).sum :=
    sum_fin_list_map L (fun lr ↦ max 0 (lr.2 - lr.1))
  rw [hsum_eq] at hlen
  linarith

/-- **Bourgain's regularity existence theorem (tighter `[5/8 * r, 7/8 * r)` form)**: for every
finite frequency set `Γ` on a finite abelian group `G` and every `0 < r`, there exists
`ρ ∈ Set.Ico (5 / 8 * r) (7 / 8 * r)` such that `(Bohr.mk Γ ρ).IsRegular`. -/
theorem exists_regular_bohr_between_Ico {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ ∈ Set.Ico (5 / 8 * r) (7 / 8 * r), (Bohr.mk Γ ρ).IsRegular := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ
  · refine ⟨3 / 4 * r, ⟨by linarith, by linarith⟩, ?_⟩
    exact Bohr.IsRegular.rank_zero rfl (by linarith)
  · have hD_eq : (max Γ.card 1 : ℝ) = Γ.card := by
      have h1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hΓ.card_pos
      exact max_eq_left h1
    let D : ℝ := (max Γ.card 1 : ℝ)
    have hD_pos : 0 < D := by positivity
    let g : ℝ → ℝ := fun t ↦ Real.log (#(bohrFinset Γ (t * r)) : ℝ)
    have hg_card_pos : ∀ {t : ℝ}, 0 ≤ t → (1 : ℝ) ≤ #(bohrFinset Γ (t * r)) := by
      intro t ht
      have h0 : (0 : G) ∈ bohrFinset Γ (t * r) := zero_mem_bohrFinset (mul_nonneg ht hr.le)
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
    have hg_mono : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → g s ≤ g t := by
      intro s t hs hst _
      have hspos : (0 : ℝ) < #(bohrFinset Γ (s * r)) := by
        linarith [hg_card_pos (by linarith : 0 ≤ s)]
      have hsub : bohrFinset Γ (s * r) ⊆ bohrFinset Γ (t * r) :=
        bohrFinset_mono Subset.rfl (mul_le_mul_of_nonneg_right hst hr.le)
      have hcard : (#(bohrFinset Γ (s * r)) : ℝ) ≤ #(bohrFinset Γ (t * r)) := by
        exact_mod_cast Finset.card_le_card hsub
      exact Real.log_le_log hspos hcard
    have hg_total : g 1 - g (1 / 2) ≤ 4 * D := by
      have hdoub := card_bohrFinset_le_thirtySix_pow_mul_half Γ hr.le
      have h1 : (#(bohrFinset Γ (1 * r)) : ℝ) ≤
          (36 : ℝ) ^ Γ.card * #(bohrFinset Γ (1 / 2 * r)) := by
        rw [one_mul, show 1 / 2 * r = r / 2 by ring]
        exact_mod_cast hdoub
      have hhalf_pos : (0 : ℝ) < #(bohrFinset Γ (1 / 2 * r)) := by
        linarith [hg_card_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1_pos : (0 : ℝ) < #(bohrFinset Γ (1 * r)) := by
        linarith [hg_card_pos (by norm_num : (0 : ℝ) ≤ 1)]
      have hlog : g 1 ≤ Real.log ((36 : ℝ) ^ Γ.card * #(bohrFinset Γ (1 / 2 * r))) :=
        Real.log_le_log h1_pos h1
      rw [Real.log_mul (by positivity) hhalf_pos.ne', Real.log_pow] at hlog
      have h36 : (Γ.card : ℝ) * Real.log 36 ≤ 4 * D := by
        rw [← hD_eq]
        have hle := mul_le_mul_of_nonneg_left log_thirtySix_lt_four.le hD_pos.le
        linarith
      dsimp [g]
      linarith
    let J₀ : Finset ℝ := (Γ ×ˢ Finset.univ).image fun p ↦ ‖p.1 p.2 - 1‖ / r
    let P : Finset ℝ := J₀.filter fun p ↦ 1 / 2 < p ∧ p ≤ 1
    have hP_bounds : ∀ p ∈ P, 1 / 2 < p ∧ p ≤ 1 := fun p hp ↦ (mem_filter.mp hp).2
    have hg_const : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 →
        (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t := by
      intro s t hs hst ht hno
      have heq : bohrFinset Γ (s * r) = bohrFinset Γ (t * r) := by
        refine Subset.antisymm
          (bohrFinset_mono Subset.rfl (mul_le_mul_of_nonneg_right hst hr.le)) ?_
        intro x hx
        rw [mem_bohrFinset_iff] at hx ⊢
        intro ψ hψ
        have hψr : ‖ψ x - 1‖ / r ≤ t := (div_le_iff₀ hr).mpr (hx ψ hψ)
        have hmemJ₀ : ‖ψ x - 1‖ / r ∈ J₀ :=
          mem_image.mpr ⟨(ψ, x), mem_product.mpr ⟨hψ, mem_univ x⟩, rfl⟩
        have hle_s : ‖ψ x - 1‖ / r ≤ s := by
          by_contra hgt
          push Not at hgt
          have hmemP : ‖ψ x - 1‖ / r ∈ P :=
            mem_filter.mpr ⟨hmemJ₀, hs.trans_lt hgt, hψr.trans ht⟩
          exact hno _ hmemP ⟨hgt, hψr⟩
        exact (div_le_iff₀ hr).mp hle_s
      dsimp [g]
      rw [heq]
    obtain ⟨t₀, ht₀, ht₀_right, ht₀_left⟩ :=
      exists_good_scale_of_jump_set g P hD_pos hg_mono hg_total hP_bounds hg_const
    refine ⟨t₀ * r, ⟨mul_le_mul_of_nonneg_right ht₀.1 hr.le,
      mul_lt_mul_of_pos_right ht₀.2 hr⟩, ?_⟩
    refine ⟨mul_pos (by linarith [ht₀.1]) hr, fun κ hκ ↦ ?_⟩
    have hrank_eq : (max (Bohr.mk Γ (t₀ * r)).rank 1 : ℝ) = D := rfl
    rw [hrank_eq]
    have hκ_le : |κ| ≤ 1 / (100 * D) := by rwa [← hrank_eq]
    have h1D : (1 : ℝ) ≤ D := le_max_right _ _
    have hκ_eighth : |κ| ≤ 1 / 8 := by
      have h100 : 1 / (100 * D) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hD_pos) (by norm_num)]
        linarith
      linarith
    have hκ_bounds : -(1 / 8 : ℝ) ≤ κ ∧ κ ≤ 1 / 8 := abs_le.mp hκ_eighth
    have hs_mem : (1 + κ) * t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      have hlow : (1 / 2 : ℝ) ≤ (1 + κ) * t₀ := by
        have h1 : (7 / 8 : ℝ) ≤ 1 + κ := by linarith [hκ_bounds.1]
        have h2 : (5 / 8 : ℝ) ≤ t₀ := ht₀.1
        nlinarith
      have hhi : (1 + κ) * t₀ ≤ 1 := by
        have h1 : 1 + κ ≤ (9 / 8 : ℝ) := by linarith [hκ_bounds.2]
        have h2 : t₀ ≤ (7 / 8 : ℝ) := ht₀.2.le
        nlinarith
      exact ⟨hlow, hhi⟩
    have hcard_base_pos : (0 : ℝ) < #((Bohr.mk Γ (t₀ * r)).toFinset) := by
      simpa [Bohr.toFinset] using hg_card_pos (by linarith [ht₀.1] : 0 ≤ t₀)
    have hcard_dil_pos : (0 : ℝ) < #(((Bohr.mk Γ (t₀ * r)).dilate (1 + κ)).toFinset) := by
      have : 0 ≤ (1 + κ) * t₀ := by linarith [hs_mem.1]
      simpa [Bohr.toFinset, Bohr.dilate, mul_assoc] using hg_card_pos this
    have hexp_ratio : (#(((Bohr.mk Γ (t₀ * r)).dilate (1 + κ)).toFinset) : ℝ) =
        Real.exp (g ((1 + κ) * t₀) - g t₀) * #((Bohr.mk Γ (t₀ * r)).toFinset) := by
      dsimp [g]
      have hdil_eq : ((Bohr.mk Γ (t₀ * r)).dilate (1 + κ)).toFinset =
          bohrFinset Γ ((1 + κ) * t₀ * r) := by
        simp [Bohr.toFinset, Bohr.dilate, mul_assoc]
      have hbase_eq : (Bohr.mk Γ (t₀ * r)).toFinset = bohrFinset Γ (t₀ * r) := rfl
      rw [hdil_eq, hbase_eq, Real.exp_sub, Real.exp_log, Real.exp_log]
      · exact (div_mul_cancel₀ _ hcard_base_pos.ne').symm
      · simpa [hbase_eq] using hcard_base_pos
      · simpa [hdil_eq] using hcard_dil_pos
    rcases lt_trichotomy κ 0 with hκ_neg | rfl | hκ_pos
    · have hs_lt : (1 + κ) * t₀ < t₀ := by
        have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
        nlinarith
      have hbound : g t₀ - g ((1 + κ) * t₀) ≤ (50 * D) * (t₀ - (1 + κ) * t₀) := by
        by_contra hgt
        push Not at hgt
        exact ht₀_left ⟨(1 + κ) * t₀, ⟨hs_mem.1, hs_lt⟩, hgt⟩
      have hu_nn : 0 ≤ g t₀ - g ((1 + κ) * t₀) := by
        have := hg_mono hs_mem.1 hs_lt.le (ht₀.2.le.trans (by norm_num))
        linarith
      have hu_le : g t₀ - g ((1 + κ) * t₀) ≤ 50 * D * |κ| := by
        have hstep : (50 * D) * (t₀ - (1 + κ) * t₀) = 50 * D * |κ| * t₀ := by
          rw [abs_of_neg hκ_neg]
          ring
        rw [hstep] at hbound
        have ht₀_le1 : t₀ ≤ 1 := by linarith [ht₀.2]
        have hnn : 0 ≤ 50 * D * |κ| := by positivity
        nlinarith
      set u : ℝ := g t₀ - g ((1 + κ) * t₀)
      have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_ge : 1 - 100 * D * |κ| ≤ Real.exp (-u) := by
        have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
        have hDK_nn : 0 ≤ D * |κ| := by positivity
        linarith
      rw [hexp_ratio, show g ((1 + κ) * t₀) - g t₀ = -u by dsimp [u]; ring]
      have hD_nn : 0 ≤ 100 * D * |κ| := by positivity
      constructor <;> nlinarith
    · simp [Bohr.dilate_one]
    · have hs_gt : t₀ < (1 + κ) * t₀ := by
        have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
        nlinarith
      have hbound : g ((1 + κ) * t₀) - g t₀ ≤ (50 * D) * ((1 + κ) * t₀ - t₀) := by
        by_contra hgt
        push Not at hgt
        exact ht₀_right ⟨(1 + κ) * t₀, ⟨hs_gt, hs_mem.2⟩, hgt⟩
      have hu_nn : 0 ≤ g ((1 + κ) * t₀) - g t₀ := by
        have := hg_mono (by linarith [ht₀.1]) hs_gt.le hs_mem.2
        linarith
      have hu_le : g ((1 + κ) * t₀) - g t₀ ≤ 50 * D * |κ| := by
        have hstep : (50 * D) * ((1 + κ) * t₀ - t₀) = 50 * D * |κ| * t₀ := by
          rw [abs_of_pos hκ_pos]
          ring
        rw [hstep] at hbound
        have ht₀_le1 : t₀ ≤ 1 := by linarith [ht₀.2]
        have hnn : 0 ≤ 50 * D * |κ| := by positivity
        nlinarith
      have hu_half : g ((1 + κ) * t₀) - g t₀ ≤ 1 / 2 := by
        have h1 : 50 * D * |κ| ≤ 50 * D * (1 / (100 * D)) :=
          mul_le_mul_of_nonneg_left hκ_le (by positivity)
        have h2 : 50 * D * (1 / (100 * D)) = 1 / 2 := by
          field_simp [hD_pos.ne']
          norm_num
        linarith
      set u : ℝ := g ((1 + κ) * t₀) - g t₀
      have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu_nn
      have hexp_le : Real.exp u ≤ 1 + 100 * D * |κ| := by
        have := exp_le_one_add_two_mul hu_nn hu_half
        linarith
      rw [hexp_ratio]
      have hD_nn : 0 ≤ 100 * D * |κ| := by positivity
      constructor <;> nlinarith

/-- **Bourgain's regularity existence theorem**: for every finite frequency set `Γ` on a finite
abelian group `G` and every `0 < r`, there exists `ρ ∈ Set.Icc (r / 2) r` such that
`(Bohr.mk Γ ρ).IsRegular`. -/
theorem exists_regular_bohr_between {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ ∈ Set.Icc (r / 2) r, (Bohr.mk Γ ρ).IsRegular := by
  obtain ⟨ρ, hρ, hreg⟩ := exists_regular_bohr_between_Ico Γ hr
  exact ⟨ρ, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, hreg⟩

end BourgainRegularity

/-! ### Non-Vacuity Witness on `ZMod 4` -/

section ZModFourWitness

private def zmod4Char : AddChar (ZMod 4) ℂ where
  toFun x := Complex.I ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [ZMod.val_add]
    have hdiv : (a.val + b.val) % 4 + 4 * ((a.val + b.val) / 4) = a.val + b.val := by omega
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc
        (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by simp [Complex.I_sq]
    calc
      (Complex.I : ℂ) ^ ((a.val + b.val) % 4)
        = Complex.I ^ ((a.val + b.val) % 4) * ((Complex.I ^ 4) ^ ((a.val + b.val) / 4)) := by
            rw [hI4, one_pow, mul_one]
      _ = Complex.I ^ ((a.val + b.val) % 4 + 4 * ((a.val + b.val) / 4)) := by
            rw [← pow_mul, ← pow_add]
      _ = Complex.I ^ (a.val + b.val) := by rw [hdiv]
      _ = Complex.I ^ a.val * Complex.I ^ b.val := pow_add _ _ _

private lemma norm_I_sub_one : ‖Complex.I - 1‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private lemma norm_neg_I_sub_one : ‖-Complex.I - 1‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

/-- Non-vacuity witness on `ZMod 4`: there exists an explicit rank-one regular formal Bohr set on
`ZMod 4` whose finite realization has cardinality `3`. -/
theorem exists_regular_bohr_rank_one_zmod_four :
    ∃ B : Bohr (ZMod 4), B.rank = 1 ∧ B.IsRegular ∧ #B.toFinset = 3 := by
  let B : Bohr (ZMod 4) := ⟨{zmod4Char}, 3 / 2⟩
  have hsqrt2_le : Real.sqrt 2 ≤ 297 / 200 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h0 : zmod4Char 0 = 1 := by simp [zmod4Char]
  have h1 : zmod4Char 1 = Complex.I := by
    change Complex.I ^ (1 : ZMod 4).val = Complex.I
    have hv : (1 : ZMod 4).val = 1 := by decide
    rw [hv, pow_one]
  have h2 : zmod4Char 2 = -1 := by
    change Complex.I ^ (2 : ZMod 4).val = -1
    have hv : (2 : ZMod 4).val = 2 := by decide
    rw [hv, Complex.I_sq]
  have h3 : zmod4Char 3 = -Complex.I := by
    change Complex.I ^ (3 : ZMod 4).val = -Complex.I
    have hv : (3 : ZMod 4).val = 3 := by decide
    rw [hv, show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]
    ring
  have hzmod4 : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hset_eq : ∀ {ρ : ℝ}, Real.sqrt 2 ≤ ρ → ρ < 2 →
      bohrFinset ({zmod4Char} : Finset (AddChar (ZMod 4) ℂ)) ρ = {0, 1, 3} := by
    intro ρ hlo hhi
    ext x
    simp only [mem_bohrFinset_iff, Finset.mem_singleton, forall_eq]
    rcases hzmod4 x with rfl | rfl | rfl | rfl
    · rw [h0, sub_self, norm_zero]
      simp only [show (0 : ZMod 4) ∈ ({0, 1, 3} : Finset (ZMod 4)) by decide, iff_true]
      linarith [Real.sqrt_nonneg 2]
    · rw [h1, norm_I_sub_one]
      simp only [show (1 : ZMod 4) ∈ ({0, 1, 3} : Finset (ZMod 4)) by decide, iff_true]
      exact hlo
    · rw [h2]
      have h2norm : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
      rw [h2norm]
      simp only [show (2 : ZMod 4) ∉ ({0, 1, 3} : Finset (ZMod 4)) by decide, iff_false]
      exact hhi.not_ge
    · rw [h3, norm_neg_I_sub_one]
      simp only [show (3 : ZMod 4) ∈ ({0, 1, 3} : Finset (ZMod 4)) by decide, iff_true]
      exact hlo
  have hB_set : B.toFinset = {0, 1, 3} := by
    dsimp [Bohr.toFinset, B]
    exact hset_eq (hsqrt2_le.trans (by norm_num)) (by norm_num)
  refine ⟨B, rfl, ⟨by norm_num, fun κ hκ ↦ ?_⟩, ?_⟩
  · have hrank : (max B.rank 1 : ℝ) = 1 := by
      simp [B, Bohr.rank]
    rw [hrank, mul_one] at hκ ⊢
    have hκ_bounds : -(1 / 100 : ℝ) ≤ κ ∧ κ ≤ 1 / 100 := abs_le.mp hκ
    have hdil_set : (B.dilate (1 + κ)).toFinset = {0, 1, 3} := by
      dsimp [Bohr.toFinset, Bohr.dilate, B]
      exact hset_eq (hsqrt2_le.trans (by linarith [hκ_bounds.1])) (by linarith [hκ_bounds.2])
    rw [hB_set, hdil_set]
    have hcard_nn : (0 : ℝ) ≤ #({0, 1, 3} : Finset (ZMod 4)) := Nat.cast_nonneg _
    have habs_nn : 0 ≤ |κ| := abs_nonneg κ
    constructor <;> nlinarith
  · rw [hB_set]
    decide

end ZModFourWitness

end AddChar
