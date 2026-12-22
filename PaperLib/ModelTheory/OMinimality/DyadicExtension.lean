/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import PaperLib.ModelTheory.OMinimality.DyadicSubgroup

import PaperLib.FieldTheory.IsRealClosed.RealClosure
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic

/-!
# Transcendental Dyadic and Field-Cut Extensions of Real Closed Subfields

Formalizes the two one-generator transcendental subfield extension steps over a real closed,
dyadic-closed subfield `E ⊆ R₁` in van den Dries's (1985) model-completeness theorem:

1. **Matching dyadic cuts and monomial dominance (`HasSameDyadicCut`,
   `HasSameDyadicCut.monomial_dominance_dichotomy`,
   `HasSameDyadicCut.sign_eval_eq_and_dyadicFloor_mem`)**: when `a₁ ∈ A₁ \ E` and `a₂ ∈ A₂`
   realize the same order cut over `E ∩ A₁`, every nonzero polynomial `P ∈ E[X]` has a single
   exponentially dominant monomial at `a₁` and `a₂`, forcing sign equality `sign P(a₁) = sign P(a₂)`
   and placing `dyadicFloor R₁ A₁ |P(a₁)|` inside `(E ∩ A₁) · a₁^ℤ`.
2. **Rational-function subfield homomorphisms (`subfieldAdjoinRingHomOfSignEq`)**: sign agreement
   across `E[X]` induces a strictly monotone ring homomorphism `E(x₁) →+* R₂` extending `ι` and
   sending `x₁ ↦ x₂`.
3. **Dyadic-element and Dedekind-cut real-closure extensions
   (`IsDyadicSubgroup.extend_by_dyadic_element`, `IsDyadicSubgroup.extend_by_field_cut`)**:
   adjoining `a₁ ∈ A₁ \ E` (with matching `m`-th power residues) or `x₁ ∈ R₁ \ E` (once `A₁ ⊆ E`)
   and passing to the relative real closure inside `R₁` preserves `IsDyadicClosedSubfield` and
   `A`-compatibility.

## Main definitions

- `PaperLib.ModelTheory.OMinimality.HasSameDyadicCut`: predicate asserting that `a₁ ∈ A₁ \ E` and
  `a₂ ∈ A₂` realize the same strict order cut over `E ∩ A₁` along `ι : E →+* R₂`.
- `PaperLib.ModelTheory.OMinimality.subfieldAdjoinRingHomOfSignEq`: strictly monotone ring
  homomorphism `Subfield.closure (E ∪ {x₁}) →+* R₂` induced by `E[X]`-evaluation sign agreement.

## Main results

- `PaperLib.ModelTheory.OMinimality.HasSameDyadicCut.monomial_dominance_dichotomy`,
  `PaperLib.ModelTheory.OMinimality.HasSameDyadicCut.sign_eval_eq_and_dyadicFloor_mem`:
  Archimedean coset separation, monomial dominance, polynomial sign invariance, and monomial floor
  representation on `E[a₁]`.
- `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.extend_by_dyadic_element`,
  `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.extend_by_field_cut`: one-generator dyadic and
  Dedekind-cut real-closure extension theorems.

## References

- Lou van den Dries, "The field of reals with a predicate for the powers of two",
  *Manuscripta Mathematica* **54** (1985), 187–195 (DOI: 10.1007/BF01171706).

## Tags

o-minimality, real closed fields, powers of two, transcendental extension, model completeness
-/

public section

namespace PaperLib.ModelTheory.OMinimality

open IntermediateField Polynomial SignType

/-! ### 1. Matching Dyadic Cuts and Monomial Dominance -/

/-- Elements `a₁ ∈ R₁` and `a₂ ∈ R₂` *realize the same dyadic cut* over `(E, ι)` if `a₁ ∈ A₁ \ E`,
`a₂ ∈ A₂`, and `a₁`, `a₂` satisfy the same strict inequalities against `E ∩ A₁` and `ι(E ∩ A₁)`. -/
structure HasSameDyadicCut {R₁ R₂ : Type*} [Field R₁] [LinearOrder R₁]
    [Field R₂] [LinearOrder R₂] (A₁ : Set R₁) (A₂ : Set R₂) (E : Subfield R₁)
    (ι : E →+* R₂) (a₁ : R₁) (a₂ : R₂) : Prop where
  /-- `a₁` belongs to `A₁`. -/
  mem_left : a₁ ∈ A₁
  /-- `a₁` does not belong to `E`. -/
  notMem_subfield : a₁ ∉ E
  /-- `a₂` belongs to `A₂`. -/
  mem_right : a₂ ∈ A₂
  /-- Strict lower bounds in `E ∩ A₁` transfer via `ι`. -/
  cut_gt : ∀ c : E, (c : R₁) ∈ A₁ → (c : R₁) < a₁ → ι c < a₂
  /-- Strict upper bounds in `E ∩ A₁` transfer via `ι`. -/
  cut_lt : ∀ c : E, (c : R₁) ∈ A₁ → a₁ < (c : R₁) → a₂ < ι c

/-- Characterization of `HasSameDyadicCut` as a conjunction of its five fields. -/
theorem hasSameDyadicCut_iff {R₁ R₂ : Type*} [Field R₁] [LinearOrder R₁]
    [Field R₂] [LinearOrder R₂] {A₁ : Set R₁} {A₂ : Set R₂} {E : Subfield R₁}
    {ι : E →+* R₂} {a₁ : R₁} {a₂ : R₂} :
    HasSameDyadicCut A₁ A₂ E ι a₁ a₂ ↔
      a₁ ∈ A₁ ∧ a₁ ∉ E ∧ a₂ ∈ A₂ ∧
      (∀ c : E, (c : R₁) ∈ A₁ → (c : R₁) < a₁ → ι c < a₂) ∧
      (∀ c : E, (c : R₁) ∈ A₁ → a₁ < (c : R₁) → a₂ < ι c) :=
  ⟨fun h ↦ ⟨h.mem_left, h.notMem_subfield, h.mem_right, h.cut_gt, h.cut_lt⟩, fun ⟨h1, h2, h3, h4,
      h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

section MonomialDominance

variable {R₁ R₂ : Type*}
  [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
  [Field R₂] [LinearOrder R₂]
  {A₁ : Set R₁} {A₂ : Set R₂} {E : Subfield R₁} {ι : E →+* R₂} {a₁ : R₁} {a₂ : R₂}

/-- If `a₁ < c` (`c ∈ E ∩ A₁`), then `a₁ < 2^(-K) * c` and `a₂ < 2^(-K) * ι c` for all `K : ℕ`. -/
theorem HasSameDyadicCut.lt_two_zpow_neg_mul (hA₁ : IsDyadicSubgroup R₁ A₁)
    (hcut : HasSameDyadicCut A₁ A₂ E ι a₁ a₂) {c : E} (hc : (c : R₁) ∈ A₁)
    (hlt : a₁ < (c : R₁)) (K : ℕ) :
    a₁ < (2 : R₁) ^ (-(K : ℤ)) * (c : R₁) ∧ a₂ < (2 : R₂) ^ (-(K : ℤ)) * ι c := by
  have hc_pos : 0 < (c : R₁) := hA₁.pos hc
  have h2E : (2 : R₁) ∈ E := by
    rw [← one_add_one_eq_two]; exact E.add_mem E.one_mem E.one_mem
  have h1 : a₁ < (2 : R₁) ^ (-(K : ℤ)) * (c : R₁) := by
    by_contra hge
    push Not at hge
    let q : R₁ := a₁ / (c : R₁)
    have hq_A₁ : q ∈ A₁ := hA₁.div_mem hcut.mem_left hc
    have hq_lo : (2 : R₁) ^ (-(K : ℤ)) ≤ q := (le_div_iff₀ hc_pos).mpr hge
    have hq_hi : q ≤ (2 : R₁) ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact (div_le_one hc_pos).mpr hlt.le
    obtain ⟨z, _, _, hqz⟩ := hA₁.eq_two_zpow_of_zpow_le_zpow hq_A₁ (by omega) hq_lo hq_hi
    have ha₁_eq : a₁ = (2 : R₁) ^ z * (c : R₁) := (div_eq_iff hc_pos.ne').mp hqz
    exact hcut.notMem_subfield (ha₁_eq ▸ E.mul_mem (E.zpow_mem h2E z) c.property)
  let c' : E := ⟨(2 : R₁) ^ (-(K : ℤ)) * (c : R₁), E.mul_mem (E.zpow_mem h2E _) c.property⟩
  have hc'_A₁ : (c' : R₁) ∈ A₁ := hA₁.mul_mem (hA₁.zpow_two_mem _) hc
  have h2 : a₂ < ι c' := hcut.cut_lt c' hc'_A₁ h1
  have hιc' : ι c' = (2 : R₂) ^ (-(K : ℤ)) * ι c := by
    have hcoe : c' = (2 : E) ^ (-(K : ℤ)) * c := Subtype.ext rfl
    rw [hcoe, map_mul, map_zpow₀, map_ofNat]
  exact ⟨h1, hιc' ▸ h2⟩

/-- If `c < a₁` (`c ∈ E ∩ A₁`), then `2^K * c < a₁` and `2^K * ι c < a₂` for all `K : ℕ`. -/
theorem HasSameDyadicCut.two_zpow_mul_lt (hA₁ : IsDyadicSubgroup R₁ A₁)
    (hcut : HasSameDyadicCut A₁ A₂ E ι a₁ a₂) {c : E} (hc : (c : R₁) ∈ A₁)
    (hgt : (c : R₁) < a₁) (K : ℕ) :
    (2 : R₁) ^ (K : ℤ) * (c : R₁) < a₁ ∧ (2 : R₂) ^ (K : ℤ) * ι c < a₂ := by
  have hc_pos : 0 < (c : R₁) := hA₁.pos hc
  have h2E : (2 : R₁) ∈ E := by
    rw [← one_add_one_eq_two]; exact E.add_mem E.one_mem E.one_mem
  have h1 : (2 : R₁) ^ (K : ℤ) * (c : R₁) < a₁ := by
    by_contra hle
    push Not at hle
    let q : R₁ := a₁ / (c : R₁)
    have hq_A₁ : q ∈ A₁ := hA₁.div_mem hcut.mem_left hc
    have hq_lo : (2 : R₁) ^ (0 : ℤ) ≤ q := by
      rw [zpow_zero]
      exact (one_le_div hc_pos).mpr hgt.le
    have hq_hi : q ≤ (2 : R₁) ^ (K : ℤ) := (div_le_iff₀ hc_pos).mpr hle
    obtain ⟨z, _, _, hqz⟩ := hA₁.eq_two_zpow_of_zpow_le_zpow hq_A₁ (by omega) hq_lo hq_hi
    have ha₁_eq : a₁ = (2 : R₁) ^ z * (c : R₁) := (div_eq_iff hc_pos.ne').mp hqz
    exact hcut.notMem_subfield (ha₁_eq ▸ E.mul_mem (E.zpow_mem h2E z) c.property)
  let c' : E := ⟨(2 : R₁) ^ (K : ℤ) * (c : R₁), E.mul_mem (E.zpow_mem h2E _) c.property⟩
  have hc'_A₁ : (c' : R₁) ∈ A₁ := hA₁.mul_mem (hA₁.zpow_two_mem _) hc
  have h2 : ι c' < a₂ := hcut.cut_gt c' hc'_A₁ h1
  have hιc' : ι c' = (2 : R₂) ^ (K : ℤ) * ι c := by
    have hcoe : c' = (2 : E) ^ (K : ℤ) * c := Subtype.ext rfl
    rw [hcoe, map_mul, map_zpow₀, map_ofNat]
  exact ⟨h1, hιc' ▸ h2⟩

variable [IsStrictOrderedRing R₂]

/-- **Monomial Dominance Dichotomy**: for distinct exponents `i < j` and dyadic coefficients
`c₁, c₂ ∈ E ∩ A₁`, one monomial dominates the other by at least `2^K` simultaneously at `a₁`
and `a₂`. -/
theorem HasSameDyadicCut.monomial_dominance_dichotomy (hA₁ : IsDyadicSubgroup R₁ A₁)
    (hA₂ : IsDyadicSubgroup R₂ A₂) [IsRealClosed E] (hE : IsDyadicClosedSubfield R₁ A₁ E)
    (hι : StrictMono ι) (hmem : ∀ c : E, (c : R₁) ∈ A₁ → ι c ∈ A₂)
    (hcut : HasSameDyadicCut A₁ A₂ E ι a₁ a₂)
    {c₁ c₂ : E} (hc₁ : (c₁ : R₁) ∈ A₁) (hc₂ : (c₂ : R₁) ∈ A₁) {i j : ℕ} (hij : i < j)
    (K : ℕ) :
    ((2 : R₁) ^ K * ((c₁ : R₁) * a₁ ^ i) < (c₂ : R₁) * a₁ ^ j ∧
      (2 : R₂) ^ K * (ι c₁ * a₂ ^ i) < ι c₂ * a₂ ^ j) ∨
    ((2 : R₁) ^ K * ((c₂ : R₁) * a₁ ^ j) < (c₁ : R₁) * a₁ ^ i ∧
      (2 : R₂) ^ K * (ι c₂ * a₂ ^ j) < ι c₁ * a₂ ^ i) := by
  have _ : IsStrictOrderedRing E := E.toSubring.toIsStrictOrderedRing
  let r : ℕ := j - i
  have hr1 : 1 ≤ r := by omega
  have hj_eq : j = i + r := by omega
  have hc₁_pos : 0 < (c₁ : R₁) := hA₁.pos hc₁
  have hc₂_pos : 0 < (c₂ : R₁) := hA₁.pos hc₂
  have hdiv_posE : (0 : E) < c₁ / c₂ := div_pos hc₁_pos hc₂_pos
  obtain ⟨y, ⟨hy_posE, hyr⟩, -⟩ := existsUnique_pos_pow_eq_of_isRealClosed hdiv_posE hr1
  have hy_pos : (0 : R₁) < (y : R₁) := hy_posE
  let e : E := ⟨dyadicFloor R₁ A₁ y.val, (isDyadicClosedSubfield_iff.mp hE) y.property hy_pos⟩
  have he_A₁ : (e : R₁) ∈ A₁ := hA₁.dyadicFloor_mem hy_pos
  have he_pos : 0 < (e : R₁) := hA₁.pos he_A₁
  have hey : e ≤ y := hA₁.dyadicFloor_le hy_pos
  have hy2e : y < 2 * e := hA₁.lt_two_mul_dyadicFloor hy_pos
  have her_le : (e : R₁) ^ r ≤ (c₁ : R₁) / (c₂ : R₁) := by
    have := pow_le_pow_left₀ he_pos.le (show (e : R₁) ≤ (y : R₁) from hey) r
    exact this.trans_eq (congrArg Subtype.val hyr)
  have her_lt : (c₁ : R₁) / (c₂ : R₁) < (2 * (e : R₁)) ^ r := by
    have hyr_R₁ : (y : R₁) ^ r = (c₁ : R₁) / (c₂ : R₁) := congrArg Subtype.val hyr
    rw [← hyr_R₁]
    exact pow_lt_pow_left₀ (show (y : R₁) < 2 * (e : R₁) from hy2e) hy_pos.le (Nat.ne_of_gt hr1)
  have hιe_pos : 0 < ι e := hA₂.pos (hmem e he_A₁)
  have hιc₂_pos : 0 < ι c₂ := hA₂.pos (hmem c₂ hc₂)
  have hιer_le : (ι e) ^ r ≤ ι c₁ / ι c₂ := by
    have h1 := hι.monotone (pow_le_pow_left₀ (show (0 : E) ≤ e from he_pos.le) hey r)
    rwa [map_pow, hyr, map_div₀] at h1
  have hιer_lt : ι c₁ / ι c₂ < (2 * ι e) ^ r := by
    have h1 := hι (pow_lt_pow_left₀ hy2e hy_posE.le (Nat.ne_of_gt hr1))
    rwa [hyr, map_div₀, map_pow, map_mul, map_ofNat] at h1
  have ha₁_pos : 0 < a₁ := hA₁.pos hcut.mem_left
  have ha₂_pos : 0 < a₂ := hA₂.pos hcut.mem_right
  have ha₁_ne_e : a₁ ≠ (e : R₁) := fun h ↦ hcut.notMem_subfield (h ▸ e.property)
  rcases lt_or_gt_of_ne ha₁_ne_e with ha₁_lt | he_lt
  · obtain ⟨hb₁, hb₂⟩ := hcut.lt_two_zpow_neg_mul hA₁ he_A₁ ha₁_lt K
    right
    have hk_le : ((2 : R₁) ^ (-(K : ℤ))) ^ r ≤ (2 : R₁) ^ (-(K : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : R₁) ≤ 2) (by nlinarith)
    have hk_le₂ : ((2 : R₂) ^ (-(K : ℤ))) ^ r ≤ (2 : R₂) ^ (-(K : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : R₂) ≤ 2) (by nlinarith)
    constructor
    · have hp₁ : a₁ ^ r < (2 : R₁) ^ (-(K : ℤ)) * ((c₁ : R₁) / (c₂ : R₁)) := by
        calc a₁ ^ r < ((2 : R₁) ^ (-(K : ℤ)) * (e : R₁)) ^ r :=
              pow_lt_pow_left₀ hb₁ ha₁_pos.le (Nat.ne_of_gt hr1)
          _ = ((2 : R₁) ^ (-(K : ℤ))) ^ r * (e : R₁) ^ r := mul_pow _ _ _
          _ ≤ (2 : R₁) ^ (-(K : ℤ)) * ((c₁ : R₁) / (c₂ : R₁)) :=
              mul_le_mul hk_le her_le (pow_nonneg he_pos.le r) (by positivity)
      have hm₁ := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right hp₁ (mul_pos hc₂_pos (pow_pos ha₁_pos i)))
        (by positivity : (0 : R₁) < (2 : R₁) ^ K)
      rw [hj_eq, pow_add]
      calc (2 : R₁) ^ K * ((c₂ : R₁) * (a₁ ^ i * a₁ ^ r))
          = (2 : R₁) ^ K * (a₁ ^ r * ((c₂ : R₁) * a₁ ^ i)) := by ring
        _ < (2 : R₁) ^ K * ((2 : R₁) ^ (-(K : ℤ)) * ((c₁ : R₁) / (c₂ : R₁)) *
              ((c₂ : R₁) * a₁ ^ i)) := hm₁
        _ = (c₁ : R₁) * a₁ ^ i := by
            rw [← zpow_natCast (2 : R₁) K, ← mul_assoc, ← mul_assoc ((2 : R₁) ^ (K : ℤ)),
              ← zpow_add₀ (by norm_num : (2 : R₁) ≠ 0), add_neg_cancel, zpow_zero, one_mul]
            field_simp [hc₂_pos.ne']
    · have hp₂ : a₂ ^ r < (2 : R₂) ^ (-(K : ℤ)) * (ι c₁ / ι c₂) := by
        calc a₂ ^ r < ((2 : R₂) ^ (-(K : ℤ)) * ι e) ^ r :=
              pow_lt_pow_left₀ hb₂ ha₂_pos.le (Nat.ne_of_gt hr1)
          _ = ((2 : R₂) ^ (-(K : ℤ))) ^ r * (ι e) ^ r := mul_pow _ _ _
          _ ≤ (2 : R₂) ^ (-(K : ℤ)) * (ι c₁ / ι c₂) :=
              mul_le_mul hk_le₂ hιer_le (pow_nonneg hιe_pos.le r) (by positivity)
      have hm₂ := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right hp₂ (mul_pos hιc₂_pos (pow_pos ha₂_pos i)))
        (by positivity : (0 : R₂) < (2 : R₂) ^ K)
      rw [hj_eq, pow_add]
      calc (2 : R₂) ^ K * (ι c₂ * (a₂ ^ i * a₂ ^ r))
          = (2 : R₂) ^ K * (a₂ ^ r * (ι c₂ * a₂ ^ i)) := by ring
        _ < (2 : R₂) ^ K * ((2 : R₂) ^ (-(K : ℤ)) * (ι c₁ / ι c₂) * (ι c₂ * a₂ ^ i)) := hm₂
        _ = ι c₁ * a₂ ^ i := by
            rw [← zpow_natCast (2 : R₂) K, ← mul_assoc, ← mul_assoc ((2 : R₂) ^ (K : ℤ)),
              ← zpow_add₀ (by norm_num : (2 : R₂) ≠ 0), add_neg_cancel, zpow_zero, one_mul]
            field_simp [hιc₂_pos.ne']
  · obtain ⟨hb₁, hb₂⟩ := hcut.two_zpow_mul_lt hA₁ he_A₁ he_lt (K + 1)
    left
    have hk_ge : (2 : R₁) ^ K ≤ ((2 : R₁) ^ K) ^ r := by
      conv_lhs => rw [← pow_one ((2 : R₁) ^ K)]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hr1
    have hk_ge₂ : (2 : R₂) ^ K ≤ ((2 : R₂) ^ K) ^ r := by
      conv_lhs => rw [← pow_one ((2 : R₂) ^ K)]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hr1
    constructor
    · have hb₁' : (2 : R₁) ^ K * (2 * (e : R₁)) < a₁ := by
        convert hb₁ using 1
        rw [zpow_natCast, pow_succ]
        ring
      have hp₁ : (2 : R₁) ^ K * ((c₁ : R₁) / (c₂ : R₁)) < a₁ ^ r := by
        calc (2 : R₁) ^ K * ((c₁ : R₁) / (c₂ : R₁))
            < ((2 : R₁) ^ K) ^ r * (2 * (e : R₁)) ^ r :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hk_ge her_lt
                (div_nonneg hc₁_pos.le hc₂_pos.le) (by positivity)
          _ = ((2 : R₁) ^ K * (2 * (e : R₁))) ^ r := (mul_pow _ _ _).symm
          _ < a₁ ^ r := pow_lt_pow_left₀ hb₁' (by positivity) (Nat.ne_of_gt hr1)
      have hm₁ := mul_lt_mul_of_pos_right hp₁ (mul_pos hc₂_pos (pow_pos ha₁_pos i))
      rw [hj_eq, pow_add]
      calc (2 : R₁) ^ K * ((c₁ : R₁) * a₁ ^ i)
          = (2 : R₁) ^ K * ((c₁ : R₁) / (c₂ : R₁)) * ((c₂ : R₁) * a₁ ^ i) := by
              field_simp [hc₂_pos.ne']
        _ < a₁ ^ r * ((c₂ : R₁) * a₁ ^ i) := hm₁
        _ = (c₂ : R₁) * (a₁ ^ i * a₁ ^ r) := by ring
    · have hb₂' : (2 : R₂) ^ K * (2 * ι e) < a₂ := by
        convert hb₂ using 1
        rw [zpow_natCast, pow_succ]
        ring
      have hp₂ : (2 : R₂) ^ K * (ι c₁ / ι c₂) < a₂ ^ r := by
        calc (2 : R₂) ^ K * (ι c₁ / ι c₂)
            < ((2 : R₂) ^ K) ^ r * (2 * ι e) ^ r :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hk_ge₂ hιer_lt
                (div_nonneg (hA₂.pos (hmem c₁ hc₁)).le hιc₂_pos.le) (by positivity)
          _ = ((2 : R₂) ^ K * (2 * ι e)) ^ r := (mul_pow _ _ _).symm
          _ < a₂ ^ r := pow_lt_pow_left₀ hb₂' (by positivity) (Nat.ne_of_gt hr1)
      have hm₂ := mul_lt_mul_of_pos_right hp₂ (mul_pos hιc₂_pos (pow_pos ha₂_pos i))
      rw [hj_eq, pow_add]
      calc (2 : R₂) ^ K * (ι c₁ * a₂ ^ i)
          = (2 : R₂) ^ K * (ι c₁ / ι c₂) * (ι c₂ * a₂ ^ i) := by
              field_simp [hιc₂_pos.ne']
        _ < a₂ ^ r * (ι c₂ * a₂ ^ i) := hm₂
        _ = ι c₂ * (a₂ ^ i * a₂ ^ r) := by ring

private lemma sign_add_eq_of_abs_lt {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u v : R} (hu : u ≠ 0) (h : |v| < |u|) :
    SignType.sign (u + v) = SignType.sign u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · rw [abs_of_neg hneg] at h
    have hv : v < -u := (abs_lt.mp h).2
    rw [sign_neg (by linarith), sign_neg hneg]
  · rw [abs_of_pos hpos] at h
    have hv : -u < v := (abs_lt.mp h).1
    rw [sign_pos (by linarith), sign_pos hpos]

/-- **Polynomial Sign Invariance and Monomial Floor Representation**: if `a₁`, `a₂` realize the
same dyadic cut over `(E, ι)`, then `sign P(a₁) = sign (ι P)(a₂)` for every `P ∈ E[X]`, and if
`P ≠ 0`, then `P(a₁) ≠ 0` and `dyadicFloor R₁ A₁ |P(a₁)| ∈ (E ∩ A₁) · a₁^ℤ`. -/
theorem HasSameDyadicCut.sign_eval_eq_and_dyadicFloor_mem (hA₁ : IsDyadicSubgroup R₁ A₁)
    (hA₂ : IsDyadicSubgroup R₂ A₂) [IsRealClosed E] (hE : IsDyadicClosedSubfield R₁ A₁ E)
    (hι : StrictMono ι) (hmem : ∀ c : E, (c : R₁) ∈ A₁ → ι c ∈ A₂)
    (hcut : HasSameDyadicCut A₁ A₂ E ι a₁ a₂) (P : E[X]) :
    SignType.sign ((P.map E.subtype).eval a₁) = SignType.sign ((P.map ι).eval a₂) ∧
      (P ≠ 0 → (P.map E.subtype).eval a₁ ≠ 0 ∧
        ∃ (c : E) (z : ℤ), (c : R₁) ∈ A₁ ∧
          dyadicFloor R₁ A₁ |(P.map E.subtype).eval a₁| = (c : R₁) * a₁ ^ z) := by
  classical
  have _ : IsStrictOrderedRing E := E.toSubring.toIsStrictOrderedRing
  by_cases hP0 : P = 0
  · subst hP0
    simp
  · let S : Finset ℕ := P.support
    have hS_ne : S.Nonempty := Polynomial.support_nonempty.mpr hP0
    let n : ℕ := P.natDegree
    have ha₁_pos : 0 < a₁ := hA₁.pos hcut.mem_left
    have ha₂_pos : 0 < a₂ := hA₂.pos hcut.mem_right
    let d : ℕ → E := fun i ↦
      if hi : i ∈ S then
        have hci0 : (P.coeff i : R₁) ≠ 0 :=
          fun h0 ↦ (Polynomial.mem_support_iff.mp hi) (Subtype.ext h0)
        have habs_E : |(P.coeff i : R₁)| ∈ E := by
          rcases le_or_gt 0 (P.coeff i : R₁) with hnn | hneg
          · rw [abs_of_nonneg hnn]; exact (P.coeff i).property
          · rw [abs_of_neg hneg]; exact neg_mem (P.coeff i).property
        ⟨dyadicFloor R₁ A₁ |(P.coeff i : R₁)|,
          (isDyadicClosedSubfield_iff.mp hE) habs_E (abs_pos.mpr hci0)⟩
      else 1
    have hd_spec : ∀ i ∈ S, (d i : R₁) ∈ A₁ ∧ (d i : R₁) ≤ |(P.coeff i : R₁)| ∧
        |(P.coeff i : R₁)| < 2 * (d i : R₁) ∧
        ι (d i) ≤ |ι (P.coeff i)| ∧ |ι (P.coeff i)| < 2 * ι (d i) := by
      intro i hi
      have hci0 : (P.coeff i : R₁) ≠ 0 :=
        fun h0 ↦ (Polynomial.mem_support_iff.mp hi) (Subtype.ext h0)
      have habs_pos : 0 < |(P.coeff i : R₁)| := abs_pos.mpr hci0
      have hd_eq : (d i : R₁) = dyadicFloor R₁ A₁ |(P.coeff i : R₁)| := by simp [d, hi]
      have h1 : (d i : R₁) ∈ A₁ := hd_eq ▸ hA₁.dyadicFloor_mem habs_pos
      have h2 : (d i : R₁) ≤ |(P.coeff i : R₁)| := hd_eq ▸ hA₁.dyadicFloor_le habs_pos
      have h3 : |(P.coeff i : R₁)| < 2 * (d i : R₁) :=
        hd_eq ▸ hA₁.lt_two_mul_dyadicFloor habs_pos
      have habs_ι : |ι (P.coeff i)| = ι |P.coeff i| := by
        rcases le_or_gt 0 (P.coeff i) with hnn | hneg
        · rw [abs_of_nonneg hnn, abs_of_nonneg (by simpa using hι.monotone hnn)]
        · rw [abs_of_neg hneg, map_neg, abs_of_neg (by simpa using hι hneg)]
      have hcoe_abs : (|P.coeff i| : R₁) = |(P.coeff i : R₁)| := by
        rcases le_or_gt 0 (P.coeff i) with hnn | hneg
        · simp [abs_of_nonneg (show (0 : R₁) ≤ P.coeff i from hnn)]
        · simp [abs_of_neg (show (P.coeff i : R₁) < 0 from hneg)]
      have h4 : ι (d i) ≤ |ι (P.coeff i)| := by
        rw [habs_ι]
        exact hι.monotone (show (d i : R₁) ≤ (|P.coeff i| : R₁) from h2.trans_eq hcoe_abs.symm)
      have h5 : |ι (P.coeff i)| < 2 * ι (d i) := by
        rw [habs_ι]
        have h3E : |P.coeff i| < 2 * d i := by
          change (|P.coeff i| : R₁) < ((2 * d i : E) : R₁)
          push_cast
          exact hcoe_abs.trans_lt h3
        simpa [map_mul, map_ofNat] using hι h3E
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨j₀, hj₀S, hj₀_max⟩ := S.exists_max_image (fun i ↦ (d i : R₁) * a₁ ^ i) hS_ne
    let T : Finset ℕ := S.erase j₀
    have hT_card : T.card ≤ n := by
      have hsub : S ⊆ Finset.range (n + 1) := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      have h1 : S.card ≤ n + 1 := (Finset.card_le_card hsub).trans (by simp)
      have h2 : T.card = S.card - 1 := Finset.card_erase_of_mem hj₀S
      omega
    have hdom_all : ∀ i ∈ T,
        (2 : R₁) ^ (2 * n + 3) * ((d i : R₁) * a₁ ^ i) < (d j₀ : R₁) * a₁ ^ j₀ ∧
        (2 : R₂) ^ (2 * n + 3) * (ι (d i) * a₂ ^ i) < ι (d j₀) * a₂ ^ j₀ := by
      intro i hiT
      have hiS : i ∈ S := Finset.mem_of_mem_erase hiT
      have hij : i ≠ j₀ := Finset.ne_of_mem_erase hiT
      have hup : (d i : R₁) * a₁ ^ i ≤ (d j₀ : R₁) * a₁ ^ j₀ := hj₀_max i hiS
      have hd_pos : 0 < (d j₀ : R₁) * a₁ ^ j₀ :=
        mul_pos (hA₁.pos (hd_spec j₀ hj₀S).1) (pow_pos ha₁_pos j₀)
      have hgt1 : (1 : R₁) < (2 : R₁) ^ (2 * n + 3) := one_lt_pow₀ (by norm_num) (by omega)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rcases hcut.monomial_dominance_dichotomy hA₁ hA₂ hE hι hmem
          (hd_spec i hiS).1 (hd_spec j₀ hj₀S).1 hlt (2 * n + 3) with h | h
        · exact h
        · exfalso
          have := (mul_lt_mul_of_pos_right hgt1 hd_pos).trans h.1
          linarith
      · rcases hcut.monomial_dominance_dichotomy hA₁ hA₂ hE hι hmem
          (hd_spec j₀ hj₀S).1 (hd_spec i hiS).1 hgt (2 * n + 3) with h | h
        · exfalso
          have := (mul_lt_mul_of_pos_right hgt1 hd_pos).trans h.1
          linarith
        · exact h
    have htail₁ : |∑ i ∈ T, (P.coeff i : R₁) * a₁ ^ i| <
        (1 / 2 : R₁) * ((d j₀ : R₁) * a₁ ^ j₀) := by
      rcases T.eq_empty_or_nonempty with hTe | hTne
      · rw [hTe, Finset.sum_empty, abs_zero]
        exact mul_pos (by norm_num) (mul_pos (hA₁.pos (hd_spec j₀ hj₀S).1) (pow_pos ha₁_pos j₀))
      · have hterm : ∀ i ∈ T, |(P.coeff i : R₁) * a₁ ^ i| <
            (2 : R₁) ^ (-(2 * (n : ℤ) + 2)) * ((d j₀ : R₁) * a₁ ^ j₀) := by
          intro i hiT
          have hiS : i ∈ S := Finset.mem_of_mem_erase hiT
          have h1 : |(P.coeff i : R₁) * a₁ ^ i| < 2 * ((d i : R₁) * a₁ ^ i) := by
            rw [abs_mul, abs_of_pos (pow_pos ha₁_pos i), ← mul_assoc]
            exact mul_lt_mul_of_pos_right (hd_spec i hiS).2.2.1 (pow_pos ha₁_pos i)
          have hdom := (hdom_all i hiT).1
          have hposK : (0 : R₁) < (2 : R₁) ^ (-(2 * (n : ℤ) + 2)) := by positivity
          have h2 := mul_lt_mul_of_pos_left hdom hposK
          have hsimp : (2 : R₁) ^ (-(2 * (n : ℤ) + 2)) *
              ((2 : R₁) ^ (2 * n + 3) * ((d i : R₁) * a₁ ^ i)) =
              2 * ((d i : R₁) * a₁ ^ i) := by
            rw [← zpow_natCast (2 : R₁) (2 * n + 3), ← mul_assoc,
              ← zpow_add₀ (by norm_num : (2 : R₁) ≠ 0),
              show -(2 * (n : ℤ) + 2) + ((2 * n + 3 : ℕ) : ℤ) = 1 by omega, zpow_one]
          exact h1.trans (hsimp ▸ h2)
        have hsum := (Finset.abs_sum_le_sum_abs _ _).trans_lt
          (Finset.sum_lt_sum_of_nonempty hTne hterm)
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard_lt : (T.card : R₁) ≤ (2 : R₁) ^ (2 * n + 1) := by
          have : T.card < 2 ^ (2 * n + 1) := lt_of_le_of_lt (by omega : T.card ≤ 2 * n + 1)
            Nat.lt_two_pow_self
          exact_mod_cast this.le
        have hrhs_pos : 0 < (2 : R₁) ^ (-(2 * (n : ℤ) + 2)) * ((d j₀ : R₁) * a₁ ^ j₀) :=
          mul_pos (by positivity) (mul_pos (hA₁.pos (hd_spec j₀ hj₀S).1) (pow_pos ha₁_pos j₀))
        refine hsum.trans_le ((mul_le_mul_of_nonneg_right hcard_lt hrhs_pos.le).trans_eq ?_)
        rw [← zpow_natCast (2 : R₁) (2 * n + 1), ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : R₁) ≠ 0),
          show ((2 * n + 1 : ℕ) : ℤ) + -(2 * (n : ℤ) + 2) = -1 by omega]
        norm_num [mul_assoc]
    have htail₂ : |∑ i ∈ T, ι (P.coeff i) * a₂ ^ i| <
        (1 / 2 : R₂) * (ι (d j₀) * a₂ ^ j₀) := by
      rcases T.eq_empty_or_nonempty with hTe | hTne
      · rw [hTe, Finset.sum_empty, abs_zero]
        exact mul_pos (by norm_num)
          (mul_pos (hA₂.pos (hmem (d j₀) (hd_spec j₀ hj₀S).1)) (pow_pos ha₂_pos j₀))
      · have hterm : ∀ i ∈ T, |ι (P.coeff i) * a₂ ^ i| <
            (2 : R₂) ^ (-(2 * (n : ℤ) + 2)) * (ι (d j₀) * a₂ ^ j₀) := by
          intro i hiT
          have hiS : i ∈ S := Finset.mem_of_mem_erase hiT
          have h1 : |ι (P.coeff i) * a₂ ^ i| < 2 * (ι (d i) * a₂ ^ i) := by
            rw [abs_mul, abs_of_pos (pow_pos ha₂_pos i), ← mul_assoc]
            exact mul_lt_mul_of_pos_right (hd_spec i hiS).2.2.2.2 (pow_pos ha₂_pos i)
          have hdom := (hdom_all i hiT).2
          have hposK : (0 : R₂) < (2 : R₂) ^ (-(2 * (n : ℤ) + 2)) := by positivity
          have h2 := mul_lt_mul_of_pos_left hdom hposK
          have hsimp : (2 : R₂) ^ (-(2 * (n : ℤ) + 2)) *
              ((2 : R₂) ^ (2 * n + 3) * (ι (d i) * a₂ ^ i)) =
              2 * (ι (d i) * a₂ ^ i) := by
            rw [← zpow_natCast (2 : R₂) (2 * n + 3), ← mul_assoc,
              ← zpow_add₀ (by norm_num : (2 : R₂) ≠ 0),
              show -(2 * (n : ℤ) + 2) + ((2 * n + 3 : ℕ) : ℤ) = 1 by omega, zpow_one]
          exact h1.trans (hsimp ▸ h2)
        have hsum := (Finset.abs_sum_le_sum_abs _ _).trans_lt
          (Finset.sum_lt_sum_of_nonempty hTne hterm)
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard_lt : (T.card : R₂) ≤ (2 : R₂) ^ (2 * n + 1) := by
          have : T.card < 2 ^ (2 * n + 1) := lt_of_le_of_lt (by omega : T.card ≤ 2 * n + 1)
            Nat.lt_two_pow_self
          exact_mod_cast this.le
        have hrhs_pos : 0 < (2 : R₂) ^ (-(2 * (n : ℤ) + 2)) * (ι (d j₀) * a₂ ^ j₀) :=
          mul_pos (by positivity)
            (mul_pos (hA₂.pos (hmem (d j₀) (hd_spec j₀ hj₀S).1)) (pow_pos ha₂_pos j₀))
        refine hsum.trans_le ((mul_le_mul_of_nonneg_right hcard_lt hrhs_pos.le).trans_eq ?_)
        rw [← zpow_natCast (2 : R₂) (2 * n + 1), ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : R₂) ≠ 0),
          show ((2 * n + 1 : ℕ) : ℤ) + -(2 * (n : ℤ) + 2) = -1 by omega]
        norm_num [mul_assoc]
    have hev₁ : (P.map E.subtype).eval a₁ =
        (P.coeff j₀ : R₁) * a₁ ^ j₀ + ∑ i ∈ T, (P.coeff i : R₁) * a₁ ^ i := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
      exact (Finset.add_sum_erase S (fun i ↦ (P.coeff i : R₁) * a₁ ^ i) hj₀S).symm
    have hev₂ : (P.map ι).eval a₂ =
        ι (P.coeff j₀) * a₂ ^ j₀ + ∑ i ∈ T, ι (P.coeff i) * a₂ ^ i := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
      exact (Finset.add_sum_erase S (fun i ↦ ι (P.coeff i) * a₂ ^ i) hj₀S).symm
    have hcj₀_ne : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀S
    have hcj₀_R₁ : (P.coeff j₀ : R₁) ≠ 0 := fun h0 ↦ hcj₀_ne (Subtype.ext h0)
    have hlead₁_ne : (P.coeff j₀ : R₁) * a₁ ^ j₀ ≠ 0 :=
      mul_ne_zero hcj₀_R₁ (pow_pos ha₁_pos j₀).ne'
    have hlead₂_ne : ι (P.coeff j₀) * a₂ ^ j₀ ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff ι hι.injective).mpr hcj₀_ne) (pow_pos ha₂_pos j₀).ne'
    have hlead₁_ge : (d j₀ : R₁) * a₁ ^ j₀ ≤ |(P.coeff j₀ : R₁) * a₁ ^ j₀| := by
      rw [abs_mul, abs_of_pos (pow_pos ha₁_pos j₀)]
      exact mul_le_mul_of_nonneg_right (hd_spec j₀ hj₀S).2.1 (pow_nonneg ha₁_pos.le j₀)
    have hlead₂_ge : ι (d j₀) * a₂ ^ j₀ ≤ |ι (P.coeff j₀) * a₂ ^ j₀| := by
      rw [abs_mul, abs_of_pos (pow_pos ha₂_pos j₀)]
      exact mul_le_mul_of_nonneg_right (hd_spec j₀ hj₀S).2.2.2.1 (pow_nonneg ha₂_pos.le j₀)
    have hd₁_pos : 0 < (d j₀ : R₁) * a₁ ^ j₀ :=
      mul_pos (hA₁.pos (hd_spec j₀ hj₀S).1) (pow_pos ha₁_pos j₀)
    have hd₂_pos : 0 < ι (d j₀) * a₂ ^ j₀ :=
      mul_pos (hA₂.pos (hmem (d j₀) (hd_spec j₀ hj₀S).1)) (pow_pos ha₂_pos j₀)
    have hsign₁ : SignType.sign ((P.map E.subtype).eval a₁) = SignType.sign (P.coeff j₀ : R₁) := by
      rw [hev₁, sign_add_eq_of_abs_lt hlead₁_ne (by linarith), sign_mul,
        sign_pos (pow_pos ha₁_pos j₀), mul_one]
    have hsign₂ : SignType.sign ((P.map ι).eval a₂) = SignType.sign (P.coeff j₀ : R₁) := by
      rw [hev₂, sign_add_eq_of_abs_lt hlead₂_ne (by linarith), sign_mul,
        sign_pos (pow_pos ha₂_pos j₀), mul_one, hι.sign_comp]
      rcases lt_trichotomy (P.coeff j₀ : E) 0 with hneg | h0 | hpos
      · rw [sign_neg hneg, sign_neg (show (P.coeff j₀ : R₁) < 0 from hneg)]
      · exact absurd h0 hcj₀_ne
      · rw [sign_pos hpos, sign_pos (show (0 : R₁) < (P.coeff j₀ : R₁) from hpos)]
    refine ⟨hsign₁.trans hsign₂.symm, fun _ ↦ ?_⟩
    have hev₁_ne : (P.map E.subtype).eval a₁ ≠ 0 := by
      intro h0
      rw [h0, sign_zero] at hsign₁
      exact hcj₀_R₁ (sign_eq_zero_iff.mp hsign₁.symm)
    refine ⟨hev₁_ne, ?_⟩
    have habs_lo : (1 / 2 : R₁) * ((d j₀ : R₁) * a₁ ^ j₀) < |(P.map E.subtype).eval a₁| := by
      have htri : |(P.coeff j₀ : R₁) * a₁ ^ j₀| ≤
          |(P.map E.subtype).eval a₁| + |∑ i ∈ T, (P.coeff i : R₁) * a₁ ^ i| := by
        have h := abs_add_le ((P.map E.subtype).eval a₁) (- ∑ i ∈ T, (P.coeff i : R₁) * a₁ ^ i)
        rw [abs_neg] at h
        have heq : (P.map E.subtype).eval a₁ + - ∑ i ∈ T, (P.coeff i : R₁) * a₁ ^ i =
            (P.coeff j₀ : R₁) * a₁ ^ j₀ := by linarith [hev₁]
        rwa [heq] at h
      linarith
    have habs_hi : |(P.map E.subtype).eval a₁| < 4 * ((d j₀ : R₁) * a₁ ^ j₀) := by
      have hlead_lt : |(P.coeff j₀ : R₁) * a₁ ^ j₀| < 2 * ((d j₀ : R₁) * a₁ ^ j₀) := by
        rw [abs_mul, abs_of_pos (pow_pos ha₁_pos j₀), ← mul_assoc]
        exact mul_lt_mul_of_pos_right (hd_spec j₀ hj₀S).2.2.1 (pow_pos ha₁_pos j₀)
      have htri : |(P.map E.subtype).eval a₁| ≤
          |(P.coeff j₀ : R₁) * a₁ ^ j₀| + |∑ i ∈ T, (P.coeff i : R₁) * a₁ ^ i| := by
        rw [hev₁]; exact abs_add_le _ _
      linarith
    let fl : R₁ := dyadicFloor R₁ A₁ |(P.map E.subtype).eval a₁|
    have hfl_A₁ : fl ∈ A₁ := hA₁.dyadicFloor_mem (abs_pos.mpr hev₁_ne)
    have hfl_le : fl ≤ |(P.map E.subtype).eval a₁| := hA₁.dyadicFloor_le (abs_pos.mpr hev₁_ne)
    have hfl_gt : |(P.map E.subtype).eval a₁| < 2 * fl :=
      hA₁.lt_two_mul_dyadicFloor (abs_pos.mpr hev₁_ne)
    let ratio : R₁ := fl / ((d j₀ : R₁) * a₁ ^ j₀)
    have hratio_A₁ : ratio ∈ A₁ :=
      hA₁.div_mem hfl_A₁ (hA₁.mul_mem (hd_spec j₀ hj₀S).1 (hA₁.pow_mem hcut.mem_left j₀))
    have hratio_lo : (2 : R₁) ^ (-2 : ℤ) ≤ ratio := by
      have : (1 / 4 : R₁) * ((d j₀ : R₁) * a₁ ^ j₀) ≤ fl := by linarith
      rw [show (2 : R₁) ^ (-2 : ℤ) = 1 / 4 by norm_num]
      exact (le_div_iff₀ hd₁_pos).mpr this
    have hratio_hi : ratio ≤ (2 : R₁) ^ (2 : ℤ) := by
      rw [show (2 : R₁) ^ (2 : ℤ) = 4 by norm_num]
      exact (div_le_iff₀ hd₁_pos).mpr (by linarith)
    obtain ⟨w, _, _, hratio_eq⟩ :=
      hA₁.eq_two_zpow_of_zpow_le_zpow hratio_A₁ (by omega) hratio_lo hratio_hi
    have h2E : (2 : R₁) ∈ E := by
      rw [← one_add_one_eq_two]; exact E.add_mem E.one_mem E.one_mem
    refine ⟨⟨(2 : R₁) ^ w * (d j₀ : R₁), E.mul_mem (E.zpow_mem h2E w) (d j₀).property⟩,
      (j₀ : ℤ), hA₁.mul_mem (hA₁.zpow_two_mem w) (hd_spec j₀ hj₀S).1, ?_⟩
    have hfl_eq : fl = (2 : R₁) ^ w * ((d j₀ : R₁) * a₁ ^ j₀) :=
      (div_eq_iff hd₁_pos.ne').mp hratio_eq
    simpa [zpow_natCast, mul_assoc] using hfl_eq

end MonomialDominance

/-! ### 2. Univariate Rational-Function Subfield Extensions -/

private lemma exists_pos_denom_subfield_adjoin {R₁ : Type*} [Field R₁] [LinearOrder R₁]
    [IsStrictOrderedRing R₁] (E : Subfield R₁) (x₁ : R₁) {u : R₁}
    (hu : u ∈ Subfield.closure ((E : Set R₁) ∪ {x₁})) :
    ∃ P Q : E[X], 0 < (Q.map E.subtype).eval x₁ ∧
      (P.map E.subtype).eval x₁ / (Q.map E.subtype).eval x₁ = u := by
  have hsubring : ∀ v ∈ Subring.closure ((E : Set R₁) ∪ {x₁}),
      ∃ P : E[X], (P.map E.subtype).eval x₁ = v := by
    intro v hv
    refine Subring.closure_induction ?_ ⟨0, by simp⟩ ⟨1, by simp⟩
      (fun _ _ _ _ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ ↦ ⟨P₁ + P₂, by simp [h₁, h₂]⟩)
      (fun _ _ ⟨P₁, h₁⟩ ↦ ⟨-P₁, by simp [h₁]⟩)
      (fun _ _ _ _ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ ↦ ⟨P₁ * P₂, by simp [h₁, h₂]⟩) hv
    rintro y (hyE | rfl)
    · exact ⟨Polynomial.C ⟨y, hyE⟩, by simp⟩
    · exact ⟨Polynomial.X, by simp⟩
  obtain ⟨num, hnum, den, hden, rfl⟩ := Subfield.mem_closure_iff.mp hu
  obtain ⟨P, rfl⟩ := hsubring num hnum
  obtain ⟨Q, rfl⟩ := hsubring den hden
  by_cases hQ0 : (Q.map E.subtype).eval x₁ = 0
  · exact ⟨0, 1, by simp, by simp [hQ0]⟩
  · refine ⟨P * Q, Q * Q, ?_, ?_⟩
    · simpa [Polynomial.map_mul] using mul_self_pos.mpr hQ0
    · simp only [Polynomial.map_mul, Polynomial.eval_mul]
      exact mul_div_mul_right _ _ hQ0

private lemma eval_mem_subfield_adjoin {R₁ : Type*} [Field R₁] (E : Subfield R₁) (x₁ : R₁)
    (P : E[X]) : (P.map E.subtype).eval x₁ ∈ Subfield.closure ((E : Set R₁) ∪ {x₁}) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.eval_add]
    exact add_mem hp hq
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    exact mul_mem (Subfield.subset_closure (Or.inl c.property))
      (pow_mem (Subfield.subset_closure (Or.inr rfl)) k)

private noncomputable def subfieldAdjoinFun {R₁ R₂ : Type*} [Field R₁] [LinearOrder R₁]
    [IsStrictOrderedRing R₁] [Field R₂] (E : Subfield R₁) (ι : E →+* R₂) (x₁ : R₁) (x₂ : R₂)
    (u : Subfield.closure ((E : Set R₁) ∪ {x₁})) : R₂ :=
  let h := exists_pos_denom_subfield_adjoin E x₁ u.property
  (h.choose.map ι).eval x₂ / (h.choose_spec.choose.map ι).eval x₂

private lemma subfieldAdjoinFun_spec {R₁ R₂ : Type*} [Field R₁] [LinearOrder R₁]
    [IsStrictOrderedRing R₁] [Field R₂] [LinearOrder R₂]
    {E : Subfield R₁} {ι : E →+* R₂} {x₁ : R₁} {x₂ : R₂}
    (hsign : ∀ P : E[X],
      SignType.sign ((P.map E.subtype).eval x₁) = SignType.sign ((P.map ι).eval x₂))
    (u : Subfield.closure ((E : Set R₁) ∪ {x₁})) {P Q : E[X]}
    (hQ : 0 < (Q.map E.subtype).eval x₁)
    (hu : (P.map E.subtype).eval x₁ / (Q.map E.subtype).eval x₁ = u.val) :
    subfieldAdjoinFun E ι x₁ x₂ u = (P.map ι).eval x₂ / (Q.map ι).eval x₂ := by
  have hpos {S : E[X]} (hS : 0 < (S.map E.subtype).eval x₁) : 0 < (S.map ι).eval x₂ :=
    sign_eq_one_iff.mp ((hsign S).symm.trans (sign_eq_one_iff.mpr hS))
  let h := exists_pos_denom_subfield_adjoin E x₁ u.property
  have hQ₀ : 0 < (h.choose_spec.choose.map E.subtype).eval x₁ := h.choose_spec.choose_spec.1
  have heq₁ := (div_eq_div_iff hQ₀.ne' hQ.ne').mp (h.choose_spec.choose_spec.2.trans hu.symm)
  change (h.choose.map ι).eval x₂ / (h.choose_spec.choose.map ι).eval x₂ = _
  rw [div_eq_div_iff (hpos hQ₀).ne' (hpos hQ).ne']
  have hsub₁ : (((h.choose * Q - P * h.choose_spec.choose).map E.subtype).eval x₁) = 0 := by
    simpa [sub_eq_zero] using heq₁
  have hsub₂ : (((h.choose * Q - P * h.choose_spec.choose).map ι).eval x₂) = 0 :=
    sign_eq_zero_iff.mp ((hsign _).symm.trans (sign_eq_zero_iff.mpr hsub₁))
  simpa [sub_eq_zero] using hsub₂

/-- Strictly monotone ring homomorphism `Subfield.closure (E ∪ {x₁}) →+* R₂` extending `ι` and
mapping `x₁ ↦ x₂` whenever `P(x₁)` and `(ι P)(x₂)` have equal signs for all `P ∈ E[X]`. -/
noncomputable def subfieldAdjoinRingHomOfSignEq {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂]
    (E : Subfield R₁) (ι : E →+* R₂) (x₁ : R₁) (x₂ : R₂)
    (hsign : ∀ P : E[X],
      SignType.sign ((P.map E.subtype).eval x₁) = SignType.sign ((P.map ι).eval x₂)) :
    Subfield.closure ((E : Set R₁) ∪ {x₁}) →+* R₂ where
  toFun := subfieldAdjoinFun E ι x₁ x₂
  map_one' := by
    have h1 : (0 : R₁) < ((1 : E[X]).map E.subtype).eval x₁ := by simp
    simpa using subfieldAdjoinFun_spec hsign 1 h1 (P := 1) (Q := 1) (by simp)
  map_zero' := by
    have h1 : (0 : R₁) < ((1 : E[X]).map E.subtype).eval x₁ := by simp
    simpa using subfieldAdjoinFun_spec hsign 0 h1 (P := 0) (Q := 1) (by simp)
  map_mul' u v := by
    obtain ⟨Pu, Qu, hQu, hPu⟩ := exists_pos_denom_subfield_adjoin E x₁ u.property
    obtain ⟨Pv, Qv, hQv, hPv⟩ := exists_pos_denom_subfield_adjoin E x₁ v.property
    have hQ : 0 < ((Qu * Qv).map E.subtype).eval x₁ := by
      simpa [Polynomial.map_mul] using mul_pos hQu hQv
    have huv : ((Pu * Pv).map E.subtype).eval x₁ / ((Qu * Qv).map E.subtype).eval x₁ =
        (u * v).val := by
      change _ = u.val * v.val
      simp only [Polynomial.map_mul, Polynomial.eval_mul, ← div_mul_div_comm, hPu, hPv]
    rw [subfieldAdjoinFun_spec hsign (u * v) hQ huv,
      subfieldAdjoinFun_spec hsign u hQu hPu,
      subfieldAdjoinFun_spec hsign v hQv hPv]
    simp [Polynomial.map_mul, div_mul_div_comm]
  map_add' u v := by
    obtain ⟨Pu, Qu, hQu, hPu⟩ := exists_pos_denom_subfield_adjoin E x₁ u.property
    obtain ⟨Pv, Qv, hQv, hPv⟩ := exists_pos_denom_subfield_adjoin E x₁ v.property
    have hpos {S : E[X]} (hS : 0 < (S.map E.subtype).eval x₁) : 0 < (S.map ι).eval x₂ :=
      sign_eq_one_iff.mp ((hsign S).symm.trans (sign_eq_one_iff.mpr hS))
    have hQ : 0 < ((Qu * Qv).map E.subtype).eval x₁ := by
      simpa [Polynomial.map_mul] using mul_pos hQu hQv
    have huv : ((Pu * Qv + Qu * Pv).map E.subtype).eval x₁ /
        ((Qu * Qv).map E.subtype).eval x₁ = (u + v).val := by
      change _ = u.val + v.val
      rw [← hPu, ← hPv, div_add_div _ _ hQu.ne' hQv.ne']
      simp [Polynomial.map_add, Polynomial.map_mul]
    rw [subfieldAdjoinFun_spec hsign (u + v) hQ huv,
      subfieldAdjoinFun_spec hsign u hQu hPu,
      subfieldAdjoinFun_spec hsign v hQv hPv,
      div_add_div _ _ (hpos hQu).ne' (hpos hQv).ne']
    simp [Polynomial.map_add, Polynomial.map_mul]

/-- `subfieldAdjoinRingHomOfSignEq` is strictly monotone. -/
theorem subfieldAdjoinRingHomOfSignEq_strictMono {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    {E : Subfield R₁} {ι : E →+* R₂} {x₁ : R₁} {x₂ : R₂}
    (hsign : ∀ P : E[X],
      SignType.sign ((P.map E.subtype).eval x₁) = SignType.sign ((P.map ι).eval x₂)) :
    StrictMono (subfieldAdjoinRingHomOfSignEq E ι x₁ x₂ hsign) := by
  have _ : IsStrictOrderedRing (Subfield.closure ((E : Set R₁) ∪ {x₁})) :=
    (Subfield.closure ((E : Set R₁) ∪ {x₁})).toSubring.toIsStrictOrderedRing
  refine ((monotone_iff_map_nonneg _).mpr fun u hu ↦ ?_).strictMono_of_injective
    (subfieldAdjoinRingHomOfSignEq E ι x₁ x₂ hsign).injective
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_pos_denom_subfield_adjoin E x₁ u.property
  have hQ₂ : 0 < (Q.map ι).eval x₂ :=
    sign_eq_one_iff.mp ((hsign Q).symm.trans (sign_eq_one_iff.mpr hQ))
  have hP₁ : 0 ≤ (P.map E.subtype).eval x₁ := by
    have : 0 ≤ (P.map E.subtype).eval x₁ / (Q.map E.subtype).eval x₁ := hPQ ▸ hu
    exact (div_nonneg_iff.mp this).resolve_right (fun h ↦ absurd h.2 (not_le_of_gt hQ)) |>.1
  have hP₂ : 0 ≤ (P.map ι).eval x₂ :=
    sign_nonneg_iff.mp (hsign P ▸ sign_nonneg_iff.mpr hP₁)
  change 0 ≤ subfieldAdjoinFun E ι x₁ x₂ u
  rw [subfieldAdjoinFun_spec hsign u hQ hPQ]
  exact div_nonneg hP₂ hQ₂.le

/-- `subfieldAdjoinRingHomOfSignEq` extends `ι` on `E`. -/
theorem subfieldAdjoinRingHomOfSignEq_extends {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂]
    {E : Subfield R₁} {ι : E →+* R₂} {x₁ : R₁} {x₂ : R₂}
    (hsign : ∀ P : E[X],
      SignType.sign ((P.map E.subtype).eval x₁) = SignType.sign ((P.map ι).eval x₂))
    (e : E) :
    subfieldAdjoinRingHomOfSignEq E ι x₁ x₂ hsign
      ⟨(e : R₁), Subfield.subset_closure (Or.inl e.property)⟩ = ι e := by
  change subfieldAdjoinFun E ι x₁ x₂ _ = ι e
  have h1 : (0 : R₁) < ((1 : E[X]).map E.subtype).eval x₁ := by simp
  simpa using subfieldAdjoinFun_spec hsign
    ⟨(e : R₁), Subfield.subset_closure (Or.inl e.property)⟩ h1
    (P := Polynomial.C e) (Q := 1) (by simp)

/-- `subfieldAdjoinRingHomOfSignEq` maps the adjoined generator `x₁` to `x₂`. -/
theorem subfieldAdjoinRingHomOfSignEq_gen {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂]
    {E : Subfield R₁} {ι : E →+* R₂} {x₁ : R₁} {x₂ : R₂}
    (hsign : ∀ P : E[X],
      SignType.sign ((P.map E.subtype).eval x₁) = SignType.sign ((P.map ι).eval x₂)) :
    subfieldAdjoinRingHomOfSignEq E ι x₁ x₂ hsign
      ⟨x₁, Subfield.subset_closure (Or.inr rfl)⟩ = x₂ := by
  change subfieldAdjoinFun E ι x₁ x₂ _ = x₂
  have h1 : (0 : R₁) < ((1 : E[X]).map E.subtype).eval x₁ := by simp
  simpa using subfieldAdjoinFun_spec hsign
    ⟨x₁, Subfield.subset_closure (Or.inr rfl)⟩ h1
    (P := Polynomial.X) (Q := 1) (by simp)

/-! ### 3. Dyadic-Element and Dedekind-Cut Real-Closure Extensions -/

/-- **Dyadic-Element Extension Theorem**: adjoining `a₁ ∈ A₁ \ E` paired with `a₂ ∈ A₂` realizing
the same dyadic cut and matching `m`-th power residues extends `(E, ι)` to a real closed,
dyadic-closed subfield `E' ⊆ R₁` containing `a₁` with `ι'(E' ∩ A₁) ⊆ A₂`. -/
theorem IsDyadicSubgroup.extend_by_dyadic_element {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    {A₁ : Set R₁} {A₂ : Set R₂} (hA₁ : IsDyadicSubgroup R₁ A₁) (hA₂ : IsDyadicSubgroup R₂ A₂)
    {E : Subfield R₁} [IsRealClosed E] (hE : IsDyadicClosedSubfield R₁ A₁ E)
    (ι : E →+* R₂) (hι : StrictMono ι) (hmem : ∀ c : E, (c : R₁) ∈ A₁ → ι c ∈ A₂)
    {a₁ : R₁} {a₂ : R₂} (hcut : HasSameDyadicCut A₁ A₂ E ι a₁ a₂)
    (hcongr : ∀ (m : ℕ) (r : ℕ), 1 ≤ m → r < m →
      (∃ g ∈ A₁, a₁ = (2 : R₁) ^ r * g ^ m) → (∃ g ∈ A₂, a₂ = (2 : R₂) ^ r * g ^ m)) :
    ∃ (E' : Subfield R₁) (_ : IsRealClosed E') (ι' : E' →+* R₂) (hle : E ≤ E'),
      a₁ ∈ E' ∧ IsDyadicClosedSubfield R₁ A₁ E' ∧ StrictMono ι' ∧
      (∀ e : E, ι' ⟨e.val, hle e.property⟩ = ι e) ∧
      (∀ a : E', (a : R₁) ∈ A₁ → ι' a ∈ A₂) := by
  have hsign : ∀ P : E[X],
      SignType.sign ((P.map E.subtype).eval a₁) = SignType.sign ((P.map ι).eval a₂) :=
    fun P ↦ (hcut.sign_eval_eq_and_dyadicFloor_mem hA₁ hA₂ hE hι hmem P).1
  let F : Subfield R₁ := Subfield.closure ((E : Set R₁) ∪ {a₁})
  let ι₁ : F →+* R₂ := subfieldAdjoinRingHomOfSignEq E ι a₁ a₂ hsign
  have hι₁_mono : StrictMono ι₁ := subfieldAdjoinRingHomOfSignEq_strictMono hsign
  have hF_rep : ∀ u : F, 0 < (u : R₁) →
      ∃ (c : E) (z : ℤ), (c : R₁) ∈ A₁ ∧ dyadicFloor R₁ A₁ u.val = (c : R₁) * a₁ ^ z := by
    intro u hu_pos
    obtain ⟨P, Q, hQ_pos, hPQ⟩ := exists_pos_denom_subfield_adjoin E a₁ u.property
    have hP_pos : 0 < (P.map E.subtype).eval a₁ := by
      have : 0 < (P.map E.subtype).eval a₁ / (Q.map E.subtype).eval a₁ := hPQ ▸ hu_pos
      exact (div_pos_iff.mp this).resolve_right (fun h ↦ absurd h.2 (not_lt_of_ge hQ_pos.le)) |>.1
    have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_pos
    have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_pos
    obtain ⟨cP, zP, hcP_A₁, hflP⟩ :=
      ((hcut.sign_eval_eq_and_dyadicFloor_mem hA₁ hA₂ hE hι hmem P).2 hP0).2
    obtain ⟨cQ, zQ, hcQ_A₁, hflQ⟩ :=
      ((hcut.sign_eval_eq_and_dyadicFloor_mem hA₁ hA₂ hE hι hmem Q).2 hQ0).2
    rw [abs_of_pos hP_pos] at hflP
    rw [abs_of_pos hQ_pos] at hflQ
    let wP : R₁ := dyadicFloor R₁ A₁ ((P.map E.subtype).eval a₁)
    let wQ : R₁ := dyadicFloor R₁ A₁ ((Q.map E.subtype).eval a₁)
    have hwP_pos : 0 < wP := hA₁.pos (hA₁.dyadicFloor_mem hP_pos)
    have hwQ_pos : 0 < wQ := hA₁.pos (hA₁.dyadicFloor_mem hQ_pos)
    have hlo_u : (1 / 2 : R₁) * (wP / wQ) < u.val := by
      rw [← hPQ]
      have h1 : wP ≤ (P.map E.subtype).eval a₁ := hA₁.dyadicFloor_le hP_pos
      have h2 : (Q.map E.subtype).eval a₁ < 2 * wQ := hA₁.lt_two_mul_dyadicFloor hQ_pos
      calc (1 / 2 : R₁) * (wP / wQ) = wP / (2 * wQ) := by ring
        _ < wP / (Q.map E.subtype).eval a₁ := div_lt_div_of_pos_left hwP_pos hQ_pos h2
        _ ≤ (P.map E.subtype).eval a₁ / (Q.map E.subtype).eval a₁ :=
            div_le_div_of_nonneg_right h1 hQ_pos.le
    have hhi_u : u.val < 2 * (wP / wQ) := by
      rw [← hPQ]
      have h1 : (P.map E.subtype).eval a₁ < 2 * wP := hA₁.lt_two_mul_dyadicFloor hP_pos
      have h2 : wQ ≤ (Q.map E.subtype).eval a₁ := hA₁.dyadicFloor_le hQ_pos
      calc (P.map E.subtype).eval a₁ / (Q.map E.subtype).eval a₁
          ≤ (P.map E.subtype).eval a₁ / wQ := div_le_div_of_nonneg_left hP_pos.le hwQ_pos h2
        _ < (2 * wP) / wQ := div_lt_div_of_pos_right h1 hwQ_pos
        _ = 2 * (wP / wQ) := by ring
    let fl : R₁ := dyadicFloor R₁ A₁ u.val
    have hfl_A₁ : fl ∈ A₁ := hA₁.dyadicFloor_mem hu_pos
    have hfl_le : fl ≤ u.val := hA₁.dyadicFloor_le hu_pos
    have hfl_gt : u.val < 2 * fl := hA₁.lt_two_mul_dyadicFloor hu_pos
    have hwPQ_A₁ : wP / wQ ∈ A₁ :=
      hA₁.div_mem (hA₁.dyadicFloor_mem hP_pos) (hA₁.dyadicFloor_mem hQ_pos)
    have hwPQ_pos : 0 < wP / wQ := div_pos hwP_pos hwQ_pos
    have hrat_A₁ : fl / (wP / wQ) ∈ A₁ := hA₁.div_mem hfl_A₁ hwPQ_A₁
    have hrat_lo : (2 : R₁) ^ (-2 : ℤ) ≤ fl / (wP / wQ) := by
      rw [show (2 : R₁) ^ (-2 : ℤ) = 1 / 4 by norm_num]
      exact (le_div_iff₀ hwPQ_pos).mpr (by linarith)
    have hrat_hi : fl / (wP / wQ) ≤ (2 : R₁) ^ (1 : ℤ) := by
      rw [zpow_one]
      exact (div_le_iff₀ hwPQ_pos).mpr (by linarith)
    obtain ⟨k, _, _, hrat_eq⟩ :=
      hA₁.eq_two_zpow_of_zpow_le_zpow hrat_A₁ (by omega) hrat_lo hrat_hi
    have hfl_eq : fl = (2 : R₁) ^ k * (wP / wQ) := (div_eq_iff hwPQ_pos.ne').mp hrat_eq
    have h2E : (2 : R₁) ∈ E := by
      rw [← one_add_one_eq_two]; exact E.add_mem E.one_mem E.one_mem
    refine ⟨⟨(2 : R₁) ^ k * ((cP : R₁) / (cQ : R₁)),
        E.mul_mem (E.zpow_mem h2E k) (E.div_mem cP.property cQ.property)⟩,
      zP - zQ, hA₁.mul_mem (hA₁.zpow_two_mem k) (hA₁.div_mem hcP_A₁ hcQ_A₁), ?_⟩
    change fl = _
    rw [hfl_eq, show wP = (cP : R₁) * a₁ ^ zP from hflP,
      show wQ = (cQ : R₁) * a₁ ^ zQ from hflQ, zpow_sub₀ (hA₁.pos hcut.mem_left).ne']
    field_simp [(hA₁.pos hcQ_A₁).ne', (zpow_pos (hA₁.pos hcut.mem_left) zQ).ne']
  have hF_closed : IsDyadicClosedSubfield R₁ A₁ F :=
    isDyadicClosedSubfield_iff.mpr fun u hu hu_pos ↦ by
      obtain ⟨c, z, _, hfl⟩ := hF_rep ⟨u, hu⟩ hu_pos
      rw [hfl]
      exact F.mul_mem (Subfield.subset_closure (Or.inl c.property))
        (F.zpow_mem (Subfield.subset_closure (Or.inr rfl)) z)
  have hF_div : ∀ (a : F) (m : ℕ), (a : R₁) ∈ A₁ → 1 ≤ m →
      (∃ b ∈ A₁, (a : R₁) = b ^ m) → (∃ b ∈ A₂, ι₁ a = b ^ m) := by
    intro a m ha hm ⟨b₁, hb₁, hab₁⟩
    obtain ⟨c, z, hc_A₁, hfl⟩ := hF_rep a (hA₁.pos ha)
    have ha_eq : (a : R₁) = (c : R₁) * a₁ ^ z :=
      ((hA₁.mem_iff_dyadicFloor_eq).mp ha).2.symm.trans hfl
    have _ : IsStrictOrderedRing E := E.toSubring.toIsStrictOrderedRing
    have hAE : IsDyadicSubgroup E (Subtype.val ⁻¹' A₁) := hA₁.isDyadicSubgroup_subfield hE
    obtain ⟨s, _, d, hd_A₁, hcd⟩ := hAE.exists_eq_two_pow_mul_pow hc_A₁ hm
    have hcd_R₁ : (c : R₁) = (2 : R₁) ^ s * (d : R₁) ^ m := by
      have := congrArg Subtype.val hcd
      push_cast at this
      exact this
    obtain ⟨r, hr, g₁, hg₁_A₁, ha₁_eq⟩ := hA₁.exists_eq_two_pow_mul_pow hcut.mem_left hm
    obtain ⟨g₂, hg₂_A₂, ha₂_eq⟩ := hcongr m r hm hr ⟨g₁, hg₁_A₁, ha₁_eq⟩
    have hpow_two : (2 : R₁) ^ ((s : ℤ) + z * (r : ℤ)) =
        (b₁ * ((d : R₁) * g₁ ^ z)⁻¹) ^ m := by
      have hd_pos : (d : R₁) ≠ 0 := (hA₁.pos hd_A₁).ne'
      have hg₁_pos : g₁ ≠ 0 := (hA₁.pos hg₁_A₁).ne'
      have h2zr : ((2 : R₁) ^ r) ^ z = (2 : R₁) ^ (z * (r : ℤ)) := by
        rw [← zpow_natCast (2 : R₁) r, ← zpow_mul, mul_comm (r : ℤ) z]
      have hgz : (g₁ ^ m) ^ z = (g₁ ^ z) ^ m := by
        rw [← zpow_natCast g₁ m, ← zpow_mul, mul_comm (m : ℤ) z, zpow_mul, zpow_natCast]
      have h1 : b₁ ^ m = (2 : R₁) ^ ((s : ℤ) + z * (r : ℤ)) * ((d : R₁) * g₁ ^ z) ^ m := by
        rw [← hab₁, ha_eq, hcd_R₁, ha₁_eq, mul_zpow, h2zr, hgz,
          zpow_add₀ (by norm_num : (2 : R₁) ≠ 0), zpow_natCast, mul_pow]
        ring
      rw [mul_pow, inv_pow]
      have hne : ((d : R₁) * g₁ ^ z) ^ m ≠ 0 :=
        pow_ne_zero m (mul_ne_zero hd_pos (zpow_ne_zero _ hg₁_pos))
      exact (eq_mul_inv_iff_mul_eq₀ hne).mpr h1.symm
    have hb_comb_A₁ : b₁ * ((d : R₁) * g₁ ^ z)⁻¹ ∈ A₁ :=
      hA₁.mul_mem hb₁ (hA₁.inv_mem (hA₁.mul_mem hd_A₁ (hA₁.zpow_mem hg₁_A₁ z)))
    obtain ⟨q, hq⟩ := hA₁.dvd_of_two_zpow_eq_pow hm hb_comb_A₁ hpow_two
    have ha_F : a = ⟨(c : R₁), Subfield.subset_closure (Or.inl c.property)⟩ *
        (⟨a₁, Subfield.subset_closure (Or.inr rfl)⟩ : F) ^ z := Subtype.ext ha_eq
    have hι₁_a : ι₁ a = ι c * a₂ ^ z := by
      rw [ha_F, map_mul, map_zpow₀,
        subfieldAdjoinRingHomOfSignEq_extends hsign c,
        subfieldAdjoinRingHomOfSignEq_gen hsign]
    have hιc : ι c = (2 : R₂) ^ s * (ι d) ^ m := by
      rw [hcd, map_mul, map_pow, map_pow, map_ofNat]
    refine ⟨(2 : R₂) ^ q * (ι d * g₂ ^ z),
      hA₂.mul_mem (hA₂.zpow_two_mem q) (hA₂.mul_mem (hmem d hd_A₁) (hA₂.zpow_mem hg₂_A₂ z)), ?_⟩
    have h2zr₂ : ((2 : R₂) ^ r) ^ z = (2 : R₂) ^ (z * (r : ℤ)) := by
      rw [← zpow_natCast (2 : R₂) r, ← zpow_mul, mul_comm (r : ℤ) z]
    have hg₂z : (g₂ ^ m) ^ z = (g₂ ^ z) ^ m := by
      rw [← zpow_natCast g₂ m, ← zpow_mul, mul_comm (m : ℤ) z, zpow_mul, zpow_natCast]
    have hcomb : (2 : R₂) ^ s * (ι d) ^ m * ((2 : R₂) ^ (z * (r : ℤ)) * (g₂ ^ z) ^ m) =
        (2 : R₂) ^ ((s : ℤ) + z * (r : ℤ)) * ((ι d) ^ m * (g₂ ^ z) ^ m) := by
      rw [zpow_add₀ (by norm_num : (2 : R₂) ≠ 0), zpow_natCast]
      ring
    rw [hι₁_a, hιc, ha₂_eq, mul_zpow, h2zr₂, hg₂z, hcomb, hq, mul_comm (m : ℤ) q, zpow_mul,
      zpow_natCast, mul_pow, mul_pow]
  obtain ⟨ι', hι'_mono, hι'_ext, hι'_mem⟩ :=
    hA₁.lift_algebraicClosure_preserves_dyadic hA₂ hF_closed ι₁ hι₁_mono hF_div
  let E'I := algebraicClosure F R₁
  have hE_le : E ≤ E'I.toSubfield := fun x hx ↦
    E'I.algebraMap_mem ⟨x, Subfield.subset_closure (Or.inl hx)⟩
  have ha₁_mem : a₁ ∈ E'I.toSubfield :=
    E'I.algebraMap_mem ⟨a₁, Subfield.subset_closure (Or.inr rfl)⟩
  have hrc_E' : IsRealClosed E'I.toSubfield := inferInstanceAs (IsRealClosed E'I)
  refine ⟨E'I.toSubfield, hrc_E', ι', hE_le, ha₁_mem,
    hA₁.isDyadicClosedSubfield_algebraicClosure hF_closed, hι'_mono, fun e ↦ ?_, hι'_mem⟩
  exact (hι'_ext ⟨e.val, Subfield.subset_closure (Or.inl e.property)⟩).trans
    (subfieldAdjoinRingHomOfSignEq_extends hsign e)

private lemma rcf_monic_irreducible_quadratics {K : Type*} [Field K] [IsRealClosed K]
    {q : K[X]} (hqm : q.Monic) (hqr : q.roots = 0) :
    ∃ Q : Multiset K[X],
      (∀ g ∈ Q, g.Monic ∧ Irreducible g ∧ g.natDegree = 2) ∧ Q.prod = q := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, by simp, ?_⟩
      have hlc : q.coeff 0 = 1 := by
        simpa only [Polynomial.Monic.def, Polynomial.leadingCoeff, hn] using hqm
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hlc, Polynomial.C_1]; rfl
    · have hnu : ¬ IsUnit q := Polynomial.not_isUnit_of_natDegree_pos q (by omega)
      obtain ⟨f, hfi, hfdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hqm.ne_zero
      have hf0 : f ≠ 0 := hfi.ne_zero
      let g : K[X] := f * Polynomial.C f.leadingCoeff⁻¹
      have hgm : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hf0
      have hgi : Irreducible g := Polynomial.irreducible_mul_leadingCoeff_inv.mpr hfi
      have hgdvd : g ∣ q := dvd_trans ⟨Polynomial.C f.leadingCoeff, by
        dsimp [g]; rw [mul_assoc, ← Polynomial.C_mul,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0), Polynomial.C_1, mul_one]⟩
        hfdvd
      have hgdeg : g.natDegree = 2 := by
        have hle2 : g.natDegree ≤ 2 := g.natDegree_le_two_of_irreducible hgi
        have hpos : 0 < g.natDegree :=
          Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hgi)
        rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with hg1 | hg2
        · exfalso
          obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
            ((Polynomial.degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr hg1)
          have hqx : q.IsRoot x :=
            Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hx).trans hgdvd)
          have hmem : x ∈ q.roots := (Polynomial.mem_roots hqm.ne_zero).mpr hqx
          simp [hqr] at hmem
        · exact hg2
      obtain ⟨r, rfl⟩ := hgdvd
      have hrm : r.Monic := hgm.of_mul_monic_left hqm
      have hrr : r.roots = 0 := by
        rw [Polynomial.roots_mul (mul_ne_zero hgm.ne_zero hrm.ne_zero), add_eq_zero] at hqr
        exact hqr.2
      have hrdeg : r.natDegree < n := by
        have := Polynomial.natDegree_mul hgm.ne_zero hrm.ne_zero; omega
      obtain ⟨Q', hQ', rfl⟩ := ih r.natDegree hrdeg hrm hrr rfl
      refine ⟨g ::ₘ Q', fun h hh ↦ ?_, by simp⟩
      rcases Multiset.mem_cons.mp hh with rfl | hh'
      · exact ⟨hgm, hgi, hgdeg⟩
      · exact hQ' h hh'

private lemma rcf_quadratics_eval_pos {K R : Type*} [Field K] [IsRealClosed K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {Q : Multiset K[X]} (hQ : ∀ g ∈ Q, g.Monic ∧ Irreducible g ∧ g.natDegree = 2)
    (f : K →+* R) (y : R) : 0 < (Q.prod.map f).eval y := by
  rw [Polynomial.map_multiset_prod, eval_multiset_prod]
  refine Multiset.prod_pos fun v hv ↦ ?_
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hv
  rcases Multiset.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  have hgm : (g₀.map f).Monic := (hQ g₀ hg₀).1.map f
  have hgd : (g₀.map f).natDegree = 2 := by
    rw [(hQ g₀ hg₀).1.natDegree_map, (hQ g₀ hg₀).2.2]
  have hgi : Irreducible (g₀.map f) :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [Finset.mem_Icc, hgd]; decide)
      (fun z ↦ (hQ g₀ hg₀).2.1.not_isRoot_map_of_natDegree_ne_one
        (by rw [(hQ g₀ hg₀).2.2]; decide) f z)
  exact (TauCeti.irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hgi hgd y).mpr
    (by rw [hgm.leadingCoeff]; exact zero_lt_one)

private lemma rcf_sign_eval_eq_of_cut {K R₁ R₂ : Type*}
    [Field K] [LinearOrder K] [IsRealClosed K]
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    (ι₁ : K →+* R₁) (hι₁ : StrictMono ι₁) (ι₂ : K →+* R₂) (hι₂ : StrictMono ι₂)
    {x₁ : R₁} {x₂ : R₂}
    (hcut : ∀ e : K, (ι₁ e < x₁ → ι₂ e < x₂) ∧ (x₁ < ι₁ e → x₂ < ι₂ e))
    (hx₁_ne : ∀ e : K, x₁ ≠ ι₁ e) (p : K[X]) :
    SignType.sign ((p.map ι₁).eval x₁) = SignType.sign ((p.map ι₂).eval x₂) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · obtain ⟨q, hmul, _, hqroots⟩ := p.exists_prod_multiset_X_sub_C_mul
    have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [← hmul, h0, mul_zero])
    have hl_monic : (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.Monic :=
      Polynomial.monic_multisetProd_X_sub_C p.roots
    have hqlc : q.leadingCoeff = p.leadingCoeff := by
      have hlc := congrArg Polynomial.leadingCoeff hmul
      rwa [Polynomial.leadingCoeff_mul, hl_monic.leadingCoeff, one_mul] at hlc
    let qm : K[X] := q * Polynomial.C q.leadingCoeff⁻¹
    have hqmm : qm.Monic := Polynomial.monic_mul_leadingCoeff_inv hq0
    have hqmr : qm.roots = 0 := by
      dsimp [qm]
      rw [mul_comm, Polynomial.roots_C_mul _
        (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0)), hqroots]
    obtain ⟨Q, hQ, hQprod⟩ := rcf_monic_irreducible_quadratics hqmm hqmr
    have hp_eq : p = Polynomial.C p.leadingCoeff *
        (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod * Q.prod := by
      have hq_eq : q = Polynomial.C p.leadingCoeff * Q.prod := by
        rw [hQprod]; dsimp [qm]
        rw [mul_comm q _, ← mul_assoc, ← Polynomial.C_mul, ← hqlc,
          mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0), Polynomial.C_1, one_mul]
      calc p = (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod * q := hmul.symm
        _ = (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod *
              (Polynomial.C p.leadingCoeff * Q.prod) := by rw [hq_eq]
        _ = _ := by ring
    have hlin_sign :
        SignType.sign
          (((p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.map ι₁).eval x₁) =
        SignType.sign
          (((p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.map ι₂).eval x₂) := by
      rw [Polynomial.map_multiset_prod, Polynomial.map_multiset_prod,
        eval_multiset_prod, eval_multiset_prod]
      change signHom _ = signHom _
      rw [map_multiset_prod, map_multiset_prod]
      congr 1
      simp only [Multiset.map_map, Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      change SignType.sign (x₁ - ι₁ r) = SignType.sign (x₂ - ι₂ r)
      rcases lt_or_gt_of_ne (hx₁_ne r) with hlt | hgt
      · rw [sign_neg (sub_neg.mpr hlt), sign_neg (sub_neg.mpr ((hcut r).2 hlt))]
      · rw [sign_pos (sub_pos.mpr hgt), sign_pos (sub_pos.mpr ((hcut r).1 hgt))]
    conv_lhs => rw [hp_eq]
    conv_rhs => rw [hp_eq]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      sign_mul, sign_pos (rcf_quadratics_eval_pos hQ ι₁ x₁),
      sign_pos (rcf_quadratics_eval_pos hQ ι₂ x₂), mul_one,
      hι₁.sign_comp, hι₂.sign_comp, hlin_sign]

/-- **Field-Cut Extension Theorem**: once `A₁ ⊆ E`, adjoining `x₁ ∈ R₁ \ E` paired with `x₂ ∈ R₂`
realizing the same order cut over `(E, ι)` extends `(E, ι)` to a real closed, dyadic-closed
subfield `E' ⊆ R₁` containing `x₁` with `ι'(E' ∩ A₁) ⊆ A₂`. -/
theorem IsDyadicSubgroup.extend_by_field_cut {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    {A₁ : Set R₁} {A₂ : Set R₂} (hA₁ : IsDyadicSubgroup R₁ A₁)
    {E : Subfield R₁} [IsRealClosed E] (hAE_sub : A₁ ⊆ (E : Set R₁))
    (ι : E →+* R₂) (hι : StrictMono ι) (hmem : ∀ c : E, (c : R₁) ∈ A₁ → ι c ∈ A₂)
    {x₁ : R₁} (hx₁ : x₁ ∉ E) {x₂ : R₂}
    (hcut : ∀ e : E, ((e : R₁) < x₁ → ι e < x₂) ∧ (x₁ < (e : R₁) → x₂ < ι e)) :
    ∃ (E' : Subfield R₁) (_ : IsRealClosed E') (ι' : E' →+* R₂) (hle : E ≤ E'),
      x₁ ∈ E' ∧ IsDyadicClosedSubfield R₁ A₁ E' ∧ StrictMono ι' ∧
      (∀ e : E, ι' ⟨e.val, hle e.property⟩ = ι e) ∧
      (∀ a : E', (a : R₁) ∈ A₁ → ι' a ∈ A₂) := by
  have _ : IsStrictOrderedRing E := E.toSubring.toIsStrictOrderedRing
  have hsign : ∀ P : E[X],
      SignType.sign ((P.map E.subtype).eval x₁) = SignType.sign ((P.map ι).eval x₂) :=
    rcf_sign_eval_eq_of_cut E.subtype (fun _ _ h ↦ h) ι hι hcut (fun e h ↦ hx₁ (h ▸ e.property))
  let F : Subfield R₁ := Subfield.closure ((E : Set R₁) ∪ {x₁})
  let ι₁ : F →+* R₂ := subfieldAdjoinRingHomOfSignEq E ι x₁ x₂ hsign
  have hι₁_mono : StrictMono ι₁ := subfieldAdjoinRingHomOfSignEq_strictMono hsign
  let E'I := algebraicClosure F R₁
  have _ : IsStrictOrderedRing E'I := E'I.toSubalgebra.toIsStrictOrderedRing
  have _ : IsRealClosure F E'I :=
    algebraicClosure.isRealClosure fun x hx ↦ IsSquare.of_nonneg (R := R₁) hx
  have hf_sq : ∀ x : F, 0 ≤ x → IsSquare (ι₁ x) := fun x hx ↦
    IsSquare.of_nonneg (by simpa using hι₁_mono.monotone hx)
  let g : E'I →+* R₂ := IsRealClosure.liftRingHom (R := E'I) ι₁ hf_sq
  let ι' : E'I.toSubfield →+* R₂ := g
  have hι'_mono : StrictMono ι' := by
    refine ((monotone_iff_map_nonneg g).mpr fun x hx ↦ ?_).strictMono_of_injective g.injective
    obtain ⟨s, rfl⟩ := IsSquare.of_nonneg hx
    rw [map_mul]; exact mul_self_nonneg (g s)
  have hE_le : E ≤ E'I.toSubfield := fun x hx ↦
    E'I.algebraMap_mem ⟨x, Subfield.subset_closure (Or.inl hx)⟩
  have hx₁_mem : x₁ ∈ E'I.toSubfield :=
    E'I.algebraMap_mem ⟨x₁, Subfield.subset_closure (Or.inr rfl)⟩
  have hE'_closed : IsDyadicClosedSubfield R₁ A₁ E'I.toSubfield :=
    isDyadicClosedSubfield_iff.mpr fun _ _ hy_pos ↦ hE_le (hAE_sub (hA₁.dyadicFloor_mem hy_pos))
  have hg_ext : ∀ x : F, g (algebraMap F E'I x) = ι₁ x :=
    IsRealClosure.liftRingHom_algebraMap (R := E'I) ι₁ hf_sq
  have hι'_ext : ∀ e : E, ι' ⟨e.val, hE_le e.property⟩ = ι e := fun e ↦
    (hg_ext ⟨e.val, Subfield.subset_closure (Or.inl e.property)⟩).trans
      (subfieldAdjoinRingHomOfSignEq_extends hsign e)
  refine ⟨E'I.toSubfield, inferInstanceAs (IsRealClosed E'I), ι', hE_le, hx₁_mem, hE'_closed,
    hι'_mono, hι'_ext, fun a ha ↦ ?_⟩
  have haE : a.val ∈ E := hAE_sub ha
  have heq : a = ⟨a.val, hE_le haE⟩ := rfl
  rw [heq, hι'_ext ⟨a.val, haE⟩]
  exact hmem ⟨a.val, haE⟩ ha

end PaperLib.ModelTheory.OMinimality
