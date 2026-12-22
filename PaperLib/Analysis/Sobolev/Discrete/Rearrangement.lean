module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Discrete Schwarz Rearrangement and Compact Embedding on `ℤ^N`

This module develops discrete Schwarz symmetrization on $\mathbb{Z}^N$ (`Fin N → ℤ`) via
iterated 1D coordinate fiber rearrangements along `DiscreteSobolev.intSpiralEquiv : ℕ ≃ ℤ`,
following
Hajaiej–Han–Hua:

1. **1D spiral enumeration**: `DiscreteSobolev.intSpiralEquiv : ℕ ≃ ℤ` (`0 ↦ 0, 1 ↦ 1, 2 ↦ -1, ...`)
   and
   `DiscreteSobolev.intSpiralRank := intSpiralEquiv.symm`, mapping initial segments `{n | n < m}`
   onto
   contiguous intervals `Finset.Icc a b` (`DiscreteSobolev.intSpiralEquiv_image_Iio_eq_Icc`).
2. **Admissible class & 1D rearrangement**: `DiscreteSobolev.IsDiscreteRearrangeable` and 1D
   discrete
   Schwarz rearrangement `DiscreteSobolev.intSchwarzRearr` using strictly positive thresholds `0 <
   t`.
3. **Iterated coordinate rearrangement & Schwarz symmetry**: `DiscreteSobolev.fiberRearr`,
   `DiscreteSobolev.latticeSchwarzRearr`, equimeasurability
   (`DiscreteSobolev.ncard_setOf_lt_latticeSchwarzRearr`,
   `DiscreteSobolev.tsum_comp_latticeSchwarzRearr`, `DiscreteSobolev.tsum_rpow_latticeSchwarzRearr`,
   `DiscreteSobolev.iSup_latticeSchwarzRearr`), `DiscreteSobolev.IsLatticeSchwarzSymm`,
   axis-antitone
   characterization, pointwise-limit closure, and truncation commutation.
4. **Compact embedding in `ℓ^α`**: box decay bound, product decay summability for `1 < q`, and
   compact embedding of `ℓ^p`-bounded `IsLatticeSchwarzSymm` sequences into `ℓ^α` (`α > p > 0`).

## Main declarations

- `DiscreteSobolev.intSpiralEquiv`, `DiscreteSobolev.intSpiralRank`,
  `DiscreteSobolev.intSpiralEquiv_image_Iio_eq_Icc`
- `DiscreteSobolev.IsDiscreteRearrangeable`,
  `DiscreteSobolev.IsDiscreteRearrangeable.of_summable_rpow`,
  `DiscreteSobolev.IsDiscreteRearrangeable.of_finite_support`
- `DiscreteSobolev.intSchwarzRearr`, `DiscreteSobolev.intSchwarzRearr_nonneg`,
  `DiscreteSobolev.lt_intSchwarzRearr_iff`,
  `DiscreteSobolev.antitone_intSchwarzRearr_comp_intSpiralEquiv`,
  `DiscreteSobolev.ncard_setOf_lt_intSchwarzRearr`
- `DiscreteSobolev.fiberRearr`, `DiscreteSobolev.latticeSchwarzRearr`,
  `DiscreteSobolev.isDiscreteRearrangeable_fiberRearr`, `DiscreteSobolev.ncard_setOf_lt_fiberRearr`,
  `DiscreteSobolev.isDiscreteRearrangeable_latticeSchwarzRearr`,
  `DiscreteSobolev.ncard_setOf_lt_latticeSchwarzRearr`,
  `DiscreteSobolev.tsum_comp_latticeSchwarzRearr`,
  `DiscreteSobolev.tsum_rpow_latticeSchwarzRearr`, `DiscreteSobolev.iSup_latticeSchwarzRearr`,
  `DiscreteSobolev.IsLatticeSchwarzSymm`,
  `DiscreteSobolev.isLatticeSchwarzSymm_iff_forall_axis_antitone`,
  `DiscreteSobolev.isLatticeSchwarzSymm_latticeSchwarzRearr`,
  `DiscreteSobolev.isLatticeSchwarzSymm_of_tendsto_pointwise`,
  `DiscreteSobolev.latticeSchwarzRearr_sub_const_max`,
  `DiscreteSobolev.latticeSchwarzRearr_pair_induction`
- `DiscreteSobolev.rpow_mul_prod_intSpiralRank_le_of_isLatticeSchwarzSymm`,
  `DiscreteSobolev.summable_prod_intSpiralRank_rpow`,
  `DiscreteSobolev.exists_subseq_tendsto_tsum_rpow_of_isLatticeSchwarzSymm`

## References

* Chao Ji, Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal functions on the
  lattice graph $\mathbb Z^N$*, arXiv:2609.18142 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Topology

namespace DiscreteSobolev

/-! ### 1. 1D spiral bijection `ℕ ≃ ℤ` -/

section SpiralBijection

/-- The 1D spiral enumeration `ℕ ≃ ℤ`: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`, `3 ↦ 2`, `4 ↦ -2`, ...
(`2 * k + 1 ↦ k + 1`, `2 * k + 2 ↦ -(k + 1)`). -/
def intSpiralEquiv : ℕ ≃ ℤ where
  toFun n := if n % 2 = 0 then -((n / 2 : ℕ) : ℤ) else ((n / 2 + 1 : ℕ) : ℤ)
  invFun k := if 0 < k then 2 * k.natAbs - 1 else 2 * k.natAbs
  left_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, Left.neg_pos_iff]
      have hle : ¬ ((n / 2 : ℕ) : ℤ) < 0 := by omega
      simp only [hle, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega
    · simp only [h, ↓reduceIte]; have hp : (0 : ℤ) < ((n / 2 + 1 : ℕ) : ℤ) := by omega
      simp only [hp, ↓reduceIte, Int.natAbs_natCast]; omega
  right_inv k := by
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceIte]; have hm : (2 * k.natAbs - 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]; have hm : (2 * k.natAbs) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte]; omega

/-- Definitional unfolding of `DiscreteSobolev.intSpiralEquiv`. -/
lemma intSpiralEquiv_def (n : ℕ) :
    intSpiralEquiv n =
      if n % 2 = 0 then -((n / 2 : ℕ) : ℤ) else ((n / 2 + 1 : ℕ) : ℤ) := rfl

/-- `DiscreteSobolev.intSpiralEquiv` maps `0` to `0`. -/
@[simp, grind =] lemma intSpiralEquiv_zero : intSpiralEquiv 0 = 0 := by simp [intSpiralEquiv_def]

/-- `DiscreteSobolev.intSpiralEquiv` maps `2 * k + 1` to `k + 1`. -/
@[simp, grind =] lemma intSpiralEquiv_two_mul_add_one (k : ℕ) :
    intSpiralEquiv (2 * k + 1) = (k : ℤ) + 1 := by
  rw [intSpiralEquiv_def]; have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]; omega

/-- `DiscreteSobolev.intSpiralEquiv` maps `2 * k + 2` to `-(k + 1)`. -/
@[simp, grind =] lemma intSpiralEquiv_two_mul_add_two (k : ℕ) :
    intSpiralEquiv (2 * k + 2) = -((k : ℤ) + 1) := by
  rw [intSpiralEquiv_def]; have hmod : (2 * k + 2) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]; omega

/-- The inverse spiral rank `ℤ ≃ ℕ` associated with `DiscreteSobolev.intSpiralEquiv`. -/
def intSpiralRank : ℤ ≃ ℕ := intSpiralEquiv.symm

/-- Definitional unfolding of `DiscreteSobolev.intSpiralRank`. -/
lemma intSpiralRank_def : intSpiralRank = intSpiralEquiv.symm := rfl

/-- `DiscreteSobolev.intSpiralRank` of `0` is `0`. -/
@[simp, grind =] lemma intSpiralRank_zero : intSpiralRank 0 = 0 := by
  rw [intSpiralRank_def, Equiv.symm_apply_eq, intSpiralEquiv_zero]

/-- Forward-inverse cancellation for `DiscreteSobolev.intSpiralRank`. -/
@[simp, grind =] lemma intSpiralEquiv_intSpiralRank (k : ℤ) :
    intSpiralEquiv (intSpiralRank k) = k := intSpiralEquiv.apply_symm_apply k

/-- Inverse-forward cancellation for `DiscreteSobolev.intSpiralRank`. -/
@[simp, grind =] lemma intSpiralRank_intSpiralEquiv (n : ℕ) :
    intSpiralRank (intSpiralEquiv n) = n := intSpiralEquiv.symm_apply_apply n

/-- Every initial segment `Set.Iio m` maps under `DiscreteSobolev.intSpiralEquiv` to a contiguous
integer
interval `Finset.Icc a b`, and for `m ≥ 1` gives `a ≤ 0 ≤ b`, `b - a + 1 = m`, `0 ≤ a + b ≤ 1`. -/
theorem intSpiralEquiv_image_Iio_eq_Icc (m : ℕ) :
    ∃ a b : ℤ, intSpiralEquiv '' Set.Iio m = (Finset.Icc a b : Set ℤ) ∧
      (0 < m → a ≤ 0 ∧ 0 ≤ b ∧ b - a + 1 = (m : ℤ) ∧ 0 ≤ a + b ∧ a + b ≤ 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, 0, by simp, fun h ↦ absurd h (lt_irrefl 0)⟩
  · refine ⟨-(((m - 1) / 2 : ℕ) : ℤ), ((m / 2 : ℕ) : ℤ), ?_, fun _ ↦ by omega⟩
    ext k; simp only [Set.mem_image, Set.mem_Iio, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨fun ⟨n, hn, hnk⟩ ↦ ?_,
      fun ⟨hlo, hhi⟩ ↦ ⟨intSpiralRank k, ?_, intSpiralEquiv_intSpiralRank k⟩⟩
    · subst hnk; rw [intSpiralEquiv_def]; split_ifs <;> omega
    · change (if 0 < k then 2 * k.natAbs - 1 else 2 * k.natAbs) < m; split_ifs <;> omega

end SpiralBijection

/-! ### 2. Admissible discrete rearrangeable functions -/

section DiscreteRearrangeable

/-- A function `u : (Fin N → ℤ) → ℝ` is discrete rearrangeable if it is nonnegative and every
positive superlevel set `{x | t < u x}` (`t > 0`) is finite. -/
def IsDiscreteRearrangeable {N : ℕ} (u : (Fin N → ℤ) → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∀ t : ℝ, 0 < t → {x : Fin N → ℤ | t < u x}.Finite

/-- Definitional unfolding of `DiscreteSobolev.IsDiscreteRearrangeable`. -/
lemma isDiscreteRearrangeable_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsDiscreteRearrangeable u ↔
      (∀ x, 0 ≤ u x) ∧ ∀ t : ℝ, 0 < t → {x : Fin N → ℤ | t < u x}.Finite := Iff.rfl

/-- Nonnegativity of a `DiscreteSobolev.IsDiscreteRearrangeable` function. -/
lemma IsDiscreteRearrangeable.nonneg {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) : ∀ x, 0 ≤ u x := hu.1

/-- Finiteness of positive-threshold strict superlevel sets. -/
lemma IsDiscreteRearrangeable.finite_setOf_lt {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) {t : ℝ} (ht : 0 < t) :
    {x : Fin N → ℤ | t < u x}.Finite := hu.2 t ht

/-- Any nonnegative function in `ℓ^p(ℤ^N)` (`0 < p`) is `DiscreteSobolev.IsDiscreteRearrangeable`.
-/
theorem IsDiscreteRearrangeable.of_summable_rpow {N : ℕ} {u : (Fin N → ℤ) → ℝ} {p : ℝ}
    (hp : 0 < p) (hu : ∀ x, 0 ≤ u x) (hs : Summable (fun x ↦ |u x| ^ p)) :
    IsDiscreteRearrangeable u := by
  refine ⟨hu, fun t ht ↦ ?_⟩
  have hev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.rpow_pos_of_pos ht p))
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun x hx ↦ ?_
  change ¬ |u x| ^ p < t ^ p; rw [abs_of_nonneg (hu x)]
  exact not_lt_of_gt (Real.rpow_lt_rpow ht.le hx hp)

/-- Any nonnegative finitely supported function on `ℤ^N` is
`DiscreteSobolev.IsDiscreteRearrangeable`. -/
theorem IsDiscreteRearrangeable.of_finite_support {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hsupp : (Function.support u).Finite) : IsDiscreteRearrangeable u :=
  ⟨hu, fun _ ht ↦ hsupp.subset fun _ hx ↦ (ht.trans hx).ne'⟩

private lemma IsDiscreteRearrangeable.bddAbove_range {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) : BddAbove (Set.range u) := by
  classical
  let S := (hu.finite_setOf_lt zero_lt_one).toFinset
  by_cases hne : S.Nonempty
  · refine ⟨max 1 ((S.image u).max' (hne.image u)), fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    by_cases hx1 : 1 < u x
    · exact le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem u
        ((hu.finite_setOf_lt zero_lt_one).mem_toFinset.2 hx1))) (le_max_right _ _)
    · exact le_trans (not_lt.1 hx1) (le_max_left _ _)
  · refine ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩; by_contra! hx1
    exact hne ⟨x, (hu.finite_setOf_lt zero_lt_one).mem_toFinset.2 hx1⟩

end DiscreteRearrangeable

/-! ### 3. 1D discrete Schwarz rearrangement `intSchwarzRearr` -/

section OneDSchwarz

/-- The 1D discrete Schwarz rearrangement of `f : ℤ → ℝ` along `DiscreteSobolev.intSpiralRank`,
defined
using strictly positive thresholds `0 < t`. -/
noncomputable def intSchwarzRearr (f : ℤ → ℝ) : ℤ → ℝ :=
  fun k ↦ sSup {t : ℝ | 0 < t ∧ intSpiralRank k < {y : ℤ | t < f y}.ncard}

/-- Definitional unfolding of `DiscreteSobolev.intSchwarzRearr`. -/
lemma intSchwarzRearr_def (f : ℤ → ℝ) (k : ℤ) :
    intSchwarzRearr f k =
      sSup {t : ℝ | 0 < t ∧ intSpiralRank k < {y : ℤ | t < f y}.ncard} := rfl

/-- `DiscreteSobolev.intSchwarzRearr` is everywhere nonnegative. -/
theorem intSchwarzRearr_nonneg (f : ℤ → ℝ) (k : ℤ) : 0 ≤ intSchwarzRearr f k :=
  Real.sSup_nonneg fun _ ht ↦ ht.1.le

/-- The 1D discrete Schwarz rearrangement of the zero function is `0`. -/
@[simp, grind =] lemma intSchwarzRearr_zero : intSchwarzRearr 0 = 0 := by
  ext k; refine le_antisymm (Real.sSup_le ?_ le_rfl) (intSchwarzRearr_nonneg 0 k)
  rintro t ⟨ht, hc⟩
  simp only [Pi.zero_apply, ht.not_gt, Set.ofPred_false, Set.ncard_empty] at hc; omega

private lemma bddAbove_intSchwarzRearr_set {f : ℤ → ℝ}
    (hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite) (k : ℤ) :
    BddAbove {t : ℝ | 0 < t ∧ intSpiralRank k < {y : ℤ | t < f y}.ncard} := by
  classical
  set A := {t : ℝ | 0 < t ∧ intSpiralRank k < {y : ℤ | t < f y}.ncard}
  rcases A.eq_empty_or_nonempty with hemp | ⟨t₀, ht₀, hcard₀⟩
  · rw [hemp]; exact bddAbove_empty
  · obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : {y : ℤ | t₀ < f y}.ncard ≠ 0)
    let S := (hf_fin t₀ ht₀).toFinset
    have hSne : S.Nonempty := ⟨y₀, (hf_fin t₀ ht₀).mem_toFinset.2 hy₀⟩
    refine ⟨max t₀ ((S.image f).max' (hSne.image f)), fun t ⟨_, hc⟩ ↦ ?_⟩
    rcases le_or_gt t t₀ with hle | hlt
    · exact hle.trans (le_max_left _ _)
    · obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : {y : ℤ | t < f y}.ncard ≠ 0)
      exact le_trans hy.le ((Finset.le_max' (S.image f) (f y)
        (Finset.mem_image_of_mem f ((hf_fin t₀ ht₀).mem_toFinset.2 (hlt.trans hy)))).trans
          (le_max_right _ _))

/-- Layer-cake threshold characterization of `DiscreteSobolev.intSchwarzRearr` for `0 < s`. -/
theorem lt_intSchwarzRearr_iff {f : ℤ → ℝ}
    (hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite) {s : ℝ} (hs : 0 < s) (k : ℤ) :
    s < intSchwarzRearr f k ↔ intSpiralRank k < {y : ℤ | s < f y}.ncard := by
  classical
  rw [intSchwarzRearr_def]
  set A := {t : ℝ | 0 < t ∧ intSpiralRank k < {y : ℤ | t < f y}.ncard}
  have hbdd := bddAbove_intSchwarzRearr_set hf_fin k
  constructor
  · intro hlt
    have hne : A.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Real.sSup_empty] at hlt; exact hs.not_gt hlt
    obtain ⟨t, ⟨_, hc⟩, hst⟩ := (lt_csSup_iff hbdd hne).1 hlt
    exact lt_of_lt_of_le hc (Set.ncard_le_ncard (fun _ hy ↦ hst.trans hy) (hf_fin s hs))
  · intro hcard
    let S := (hf_fin s hs).toFinset
    obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : {y : ℤ | s < f y}.ncard ≠ 0)
    have hSne : S.Nonempty := ⟨y₀, (hf_fin s hs).mem_toFinset.2 hy₀⟩
    let m : ℝ := (S.image f).min' (hSne.image f)
    have hsm : s < m := by
      obtain ⟨y, hyS, hym⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image f) (hSne.image f))
      dsimp [m]; rw [← hym]; exact (hf_fin s hs).mem_toFinset.1 hyS
    have heq : {y : ℤ | (s + m) / 2 < f y} = {y : ℤ | s < f y} := by
      ext y; simp only [Set.mem_ofPred_eq]
      exact ⟨fun hy ↦ lt_trans (by linarith) hy, fun hy ↦ lt_of_lt_of_le (by linarith)
        (Finset.min'_le (S.image f) (f y)
          (Finset.mem_image_of_mem f ((hf_fin s hs).mem_toFinset.2 hy)))⟩
    exact (by linarith : s < (s + m) / 2).trans_le
      (le_csSup hbdd ⟨by linarith, by rw [heq]; exact hcard⟩)

/-- Along `DiscreteSobolev.intSpiralEquiv`, `DiscreteSobolev.intSchwarzRearr f` is antitone. -/
theorem antitone_intSchwarzRearr_comp_intSpiralEquiv {f : ℤ → ℝ}
    (hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite) :
    Antitone (intSchwarzRearr f ∘ intSpiralEquiv) := by
  intro m n hmn; dsimp only [Function.comp_def]; rw [intSchwarzRearr_def, intSchwarzRearr_def]
  set A := {t : ℝ | 0 < t ∧ intSpiralRank (intSpiralEquiv n) < {y : ℤ | t < f y}.ncard}
  rcases A.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact intSchwarzRearr_nonneg f (intSpiralEquiv m)
  · refine csSup_le_csSup (bddAbove_intSchwarzRearr_set hf_fin (intSpiralEquiv m)) hne ?_
    intro t ⟨ht, hcard⟩; rw [intSpiralRank_intSpiralEquiv] at hcard ⊢
    exact ⟨ht, lt_of_le_of_lt hmn hcard⟩

/-- 1D equimeasurability: for `0 < t`, `DiscreteSobolev.intSchwarzRearr f` preserves
`{y | t < f y}.ncard`. -/
theorem ncard_setOf_lt_intSchwarzRearr {f : ℤ → ℝ}
    (hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite) {t : ℝ} (ht : 0 < t) :
    {k : ℤ | t < intSchwarzRearr f k}.ncard = {y : ℤ | t < f y}.ncard := by
  have heq : {k : ℤ | t < intSchwarzRearr f k} =
      intSpiralEquiv '' Set.Iio {y : ℤ | t < f y}.ncard := by
    ext k
    simp only [Set.mem_ofPred_eq, lt_intSchwarzRearr_iff hf_fin ht, Set.mem_image, Set.mem_Iio]
    exact ⟨fun hk ↦ ⟨intSpiralRank k, hk, intSpiralEquiv_intSpiralRank k⟩,
      fun ⟨n, hn, hnk⟩ ↦ by subst hnk; simpa [intSpiralRank_intSpiralEquiv] using hn⟩
  rw [heq, Set.ncard_image_of_injective _ intSpiralEquiv.injective,
    ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

private lemma intSchwarzRearr_mono {f₁ f₂ : ℤ → ℝ}
    (hf₂_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f₂ y}.Finite) (hle : ∀ y : ℤ, f₁ y ≤ f₂ y) (k : ℤ) :
    intSchwarzRearr f₁ k ≤ intSchwarzRearr f₂ k := by
  rw [intSchwarzRearr_def, intSchwarzRearr_def]
  set A₁ := {t : ℝ | 0 < t ∧ intSpiralRank k < {y : ℤ | t < f₁ y}.ncard}
  rcases A₁.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact intSchwarzRearr_nonneg f₂ k
  · refine csSup_le_csSup (bddAbove_intSchwarzRearr_set hf₂_fin k) hne fun t ⟨ht, hc⟩ ↦
      ⟨ht, lt_of_lt_of_le hc (Set.ncard_le_ncard (fun y hy ↦ hy.trans_le (hle y)) (hf₂_fin t ht))⟩

private lemma eq_of_forall_pos_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → (s < a ↔ s < b)) : a = b := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (h ((a + b) / 2) (by linarith)).2 (by linarith); linarith
  · have h1 := (h ((a + b) / 2) (by linarith)).1 (by linarith); linarith

private lemma intSchwarzRearr_eq_self_of_antitone {f : ℤ → ℝ}
    (hf₀ : ∀ y, 0 ≤ f y) (hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite)
    (hanti : Antitone (f ∘ intSpiralEquiv)) : intSchwarzRearr f = f := by
  ext k; refine eq_of_forall_pos_lt_iff (intSchwarzRearr_nonneg f k) (hf₀ k) fun s hs ↦ ?_
  rw [lt_intSchwarzRearr_iff hf_fin hs]; constructor
  · intro hcard; by_contra! hle
    have hsub : {y : ℤ | s < f y} ⊆ intSpiralEquiv '' Set.Iio (intSpiralRank k) := by
      intro y hy; refine ⟨intSpiralRank y, ?_, intSpiralEquiv_intSpiralRank y⟩
      rw [Set.mem_Iio]; by_contra! hge
      exact hy.not_ge ((by simpa [Function.comp_def] using hanti hge : f y ≤ f k).trans hle)
    have hle_card := (Set.ncard_le_ncard hsub ((Set.finite_Iio _).image intSpiralEquiv)).trans_eq
      (by rw [Set.ncard_image_of_injective _ intSpiralEquiv.injective,
        ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range])
    omega
  · intro hsk
    have hsub : intSpiralEquiv '' Set.Iic (intSpiralRank k) ⊆ {y : ℤ | s < f y} := by
      rintro _ ⟨n, hn, rfl⟩; exact hsk.trans_le (by simpa [Function.comp_def] using hanti hn)
    have hle_card : intSpiralRank k + 1 ≤ {y : ℤ | s < f y}.ncard := by
      calc intSpiralRank k + 1 = (Finset.Iic (intSpiralRank k)).card := by simp
        _ = (intSpiralEquiv '' Set.Iic (intSpiralRank k)).ncard := by
            rw [Set.ncard_image_of_injective _ intSpiralEquiv.injective,
              ← Finset.coe_Iic, Set.ncard_coe_finset]
        _ ≤ {y : ℤ | s < f y}.ncard := Set.ncard_le_ncard hsub (hf_fin s hs)
    omega

private lemma intSchwarzRearr_sub_const_max {f : ℤ → ℝ}
    (hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite) {c : ℝ} (hc : 0 ≤ c) :
    intSchwarzRearr (fun y ↦ max (f y - c) 0) = fun k ↦ max (intSchwarzRearr f k - c) 0 := by
  have hsub_eq (s : ℝ) (hs : 0 < s) : {y : ℤ | s < max (f y - c) 0} = {y : ℤ | s + c < f y} := by
    ext y; simp only [Set.mem_ofPred_eq, lt_max_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2.le hs.not_ge),
      fun h ↦ Or.inl (by linarith)⟩
  have hfin_sub : ∀ t : ℝ, 0 < t → {y : ℤ | t < max (f y - c) 0}.Finite := fun t ht ↦ by
    rw [hsub_eq t ht]; exact hf_fin (t + c) (by linarith)
  ext k
  refine eq_of_forall_pos_lt_iff (intSchwarzRearr_nonneg _ k) (le_max_right _ _) fun s hs ↦ ?_
  rw [lt_intSchwarzRearr_iff hfin_sub hs, hsub_eq s hs,
    ← lt_intSchwarzRearr_iff hf_fin (by linarith : 0 < s + c), lt_max_iff]
  exact ⟨fun h ↦ Or.inl (by linarith),
    fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2.le hs.not_ge)⟩

/-- Threshold characterization of `0 < intSchwarzRearr f k` when `{y | 0 < f y}` is finite. -/
lemma lt_intSchwarzRearr_zero_iff_of_finite {f : ℤ → ℝ}
    (hfin : {y : ℤ | 0 < f y}.Finite) (k : ℤ) :
    0 < intSchwarzRearr f k ↔ intSpiralRank k < {y : ℤ | 0 < f y}.ncard := by
  classical
  have hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite :=
    fun _ ht ↦ hfin.subset fun _ hy ↦ ht.trans hy
  constructor
  · intro hk; exact lt_of_lt_of_le
      ((lt_intSchwarzRearr_iff hf_fin (half_pos hk) k).1 (half_lt_self hk))
      (Set.ncard_le_ncard (fun _ hy ↦ (half_pos hk).trans hy) hfin)
  · intro hcard
    obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : {y : ℤ | 0 < f y}.ncard ≠ 0)
    let S := hfin.toFinset; have hSne : S.Nonempty := ⟨y₀, hfin.mem_toFinset.2 hy₀⟩
    let m := (S.image f).min' (hSne.image f)
    have hm_pos : 0 < m := by
      obtain ⟨y, hyS, hym⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image f) (hSne.image f))
      dsimp [m]; rw [← hym]; exact hfin.mem_toFinset.1 hyS
    have heq : {y : ℤ | m / 2 < f y} = {y : ℤ | 0 < f y} := by
      ext y; simp only [Set.mem_ofPred_eq]
      exact ⟨fun hy ↦ (half_pos hm_pos).trans hy, fun hy ↦ (half_lt_self hm_pos).trans_le
        (Finset.min'_le (S.image f) (f y) (Finset.mem_image_of_mem f (hfin.mem_toFinset.2 hy)))⟩
    rw [← heq, ← lt_intSchwarzRearr_iff hf_fin (half_pos hm_pos)] at hcard
    exact (half_pos hm_pos).trans hcard

/-- Every value taken by `DiscreteSobolev.intSchwarzRearr f` is either `0` or a value of `f`. -/
lemma range_intSchwarzRearr_subset {f : ℤ → ℝ}
    (hf_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < f y}.Finite) :
    Set.range (intSchwarzRearr f) ⊆ insert 0 (Set.range f) := by
  classical
  rintro _ ⟨k, rfl⟩; rcases eq_or_lt_of_le (intSchwarzRearr_nonneg f k) with h0 | hpos
  · exact Or.inl h0.symm
  · right; by_contra hnot
    set v := intSchwarzRearr f k; have hv2 : 0 < v / 2 := half_pos hpos
    let S := (hf_fin (v / 2) hv2).toFinset; let Slt := S.filter (fun y ↦ f y < v)
    let b := if hne : Slt.Nonempty then max (v / 2) ((Slt.image f).max' (hne.image f)) else v / 2
    have hb_ge : v / 2 ≤ b := by dsimp [b]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    have hb_lt : b < v := by
      dsimp [b]; split_ifs with hne
      · obtain ⟨y, hy, hym⟩ := Finset.mem_image.1 (Finset.max'_mem (Slt.image f) (hne.image f))
        exact max_lt (half_lt_self hpos) (hym ▸ (Finset.mem_filter.1 hy).2)
      · exact half_lt_self hpos
    have heq : {y : ℤ | b < f y} = {y : ℤ | v < f y} := by
      ext y; simp only [Set.mem_ofPred_eq]; refine ⟨fun hy ↦ ?_, fun hy ↦ hb_lt.trans hy⟩
      have hyS := (hf_fin (v / 2) hv2).mem_toFinset.2 (lt_of_le_of_lt hb_ge hy)
      have hnlt : ¬ f y < v := fun hlt ↦ by
        have hySlt : y ∈ Slt := Finset.mem_filter.2 ⟨hyS, hlt⟩
        have hle_b : f y ≤ b := by
          dsimp [b]; rw [dite_eq_left ⟨y, hySlt⟩]
          exact le_trans (Finset.le_max' (Slt.image f) (f y) (Finset.mem_image_of_mem f hySlt))
            (le_max_right _ _)
        exact hy.not_ge hle_b
      exact lt_of_le_of_ne (not_lt.1 hnlt) fun hfv ↦ hnot ⟨y, hfv.symm⟩
    have hcard := (lt_intSchwarzRearr_iff hf_fin (lt_of_lt_of_le hv2 hb_ge) k).1 hb_lt
    rw [heq, ← lt_intSchwarzRearr_iff hf_fin hpos] at hcard; exact (lt_irrefl v) hcard

/-- `DiscreteSobolev.intSchwarzRearr` preserves finite support. -/
lemma finite_support_intSchwarzRearr {f : ℤ → ℝ} (hf_supp : (Function.support f).Finite) :
    (Function.support (intSchwarzRearr f)).Finite := by
  classical
  refine ((Finset.range hf_supp.toFinset.card).image intSpiralEquiv).finite_toSet.subset
    fun k hk ↦ ?_
  have hfin0 : {y : ℤ | 0 < f y}.Finite := hf_supp.subset fun _ hy ↦ hy.ne'
  have hpos := (lt_intSchwarzRearr_zero_iff_of_finite hfin0 k).1
    (lt_of_le_of_ne (intSchwarzRearr_nonneg f k) (Ne.symm hk))
  have hle : {y : ℤ | 0 < f y}.ncard ≤ hf_supp.toFinset.card := by
    have hc := Set.ncard_coe_finset hf_supp.toFinset; rw [hf_supp.coe_toFinset] at hc; rw [← hc]
    exact Set.ncard_le_ncard (fun _ hy ↦ hy.ne') hf_supp
  exact Finset.mem_coe.2 (Finset.mem_image.2
    ⟨intSpiralRank k, Finset.mem_range.2 (hpos.trans_le hle), intSpiralEquiv_intSpiralRank k⟩)

/-- Truncation `min (f ·) M` (`M ≥ 0`) commutes with `DiscreteSobolev.intSchwarzRearr`. -/
lemma intSchwarzRearr_min_const {f : ℤ → ℝ}
    (hf_fin : ∀ t : ℝ, 0 < t → {y | t < f y}.Finite) {M : ℝ} (hM : 0 ≤ M) :
    intSchwarzRearr (fun y ↦ min (f y) M) = fun k ↦ min (intSchwarzRearr f k) M := by
  have hfin' : ∀ t : ℝ, 0 < t → {y : ℤ | t < min (f y) M}.Finite :=
    fun t ht ↦ (hf_fin t ht).subset fun _ (hy : t < min (f _) M) ↦ (lt_min_iff.1 hy).1
  ext k; refine eq_of_forall_pos_lt_iff (intSchwarzRearr_nonneg _ k)
    (le_min (intSchwarzRearr_nonneg f k) hM) fun s hs ↦ ?_
  rw [lt_intSchwarzRearr_iff hfin' hs, lt_min_iff, lt_intSchwarzRearr_iff hf_fin hs]
  by_cases hsM : s < M
  · have heq : {y : ℤ | s < min (f y) M} = {y : ℤ | s < f y} := by
      ext y; simp only [Set.mem_ofPred_eq, lt_min_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsM⟩⟩
    rw [heq]; exact ⟨fun h ↦ ⟨h, hsM⟩, fun h ↦ h.1⟩
  · have hemp : {y : ℤ | s < min (f y) M} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, lt_min_iff]
      intro h; exact hsM h.2
    rw [hemp, Set.ncard_empty]; simp [hsM]

end OneDSchwarz

/-! ### 4. Coordinate fiber rearrangement, lattice Schwarz rearrangement, and symmetry -/

section LatticeSchwarz

/-- Coordinate fiber rearrangement `fiberRearr i u` rearranges `u` along the `i`-th coordinate
fiber using `DiscreteSobolev.intSchwarzRearr` while keeping all other coordinates fixed. -/
noncomputable def fiberRearr {N : ℕ} (i : Fin N) (u : (Fin N → ℤ) → ℝ) : (Fin N → ℤ) → ℝ :=
  fun x ↦ intSchwarzRearr (fun k ↦ u (Function.update x i k)) (x i)

/-- Definitional unfolding of `DiscreteSobolev.fiberRearr`. -/
lemma fiberRearr_def {N : ℕ} (i : Fin N) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    fiberRearr i u x = intSchwarzRearr (fun k ↦ u (Function.update x i k)) (x i) := rfl

/-- `DiscreteSobolev.fiberRearr` is everywhere nonnegative. -/
lemma fiberRearr_nonneg {N : ℕ} (i : Fin N) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    0 ≤ fiberRearr i u x := intSchwarzRearr_nonneg _ _

/-- `DiscreteSobolev.fiberRearr` of the zero function is `0`. -/
@[simp, grind =] lemma fiberRearr_zero {N : ℕ} (i : Fin N) :
    fiberRearr i (0 : (Fin N → ℤ) → ℝ) = 0 := by
  ext x; rw [fiberRearr_def, Pi.zero_apply]; exact congr_fun intSchwarzRearr_zero (x i)

private def fiberSplitEquiv {N : ℕ} (i : Fin N) :
    (Fin N → ℤ) ≃ ({y : Fin N → ℤ // y i = 0} × ℤ) where
  toFun x := (⟨Function.update x i 0, Function.update_self i 0 x⟩, x i)
  invFun p := Function.update p.1.val i p.2
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv p := by
    rcases p with ⟨⟨y, hy⟩, k⟩; ext j
    · by_cases hj : j = i <;> simp [hj, hy]
    · simp

private lemma update_injOn {N : ℕ} (x : Fin N → ℤ) (i : Fin N) (S : Set ℤ) :
    Set.InjOn (Function.update x i) S := fun _ _ _ _ hab ↦ by simpa using congr_fun hab i

private lemma finite_fiber_setOf_lt {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) (i : Fin N) (x : Fin N → ℤ) {t : ℝ} (ht : 0 < t) :
    {k : ℤ | t < u (Function.update x i k)}.Finite :=
  (hu.finite_setOf_lt ht).preimage (update_injOn x i _)

private lemma finite_fiberRearr_of_finite_superlevel {N : ℕ} (i : Fin N) {u : (Fin N → ℤ) → ℝ}
    {s : ℝ} (hfin : {z : Fin N → ℤ | s < u z}.Finite)
    (hchar : ∀ x, s < fiberRearr i u x →
      intSpiralRank (x i) < {k : ℤ | s < u (Function.update x i k)}.ncard) :
    {x : Fin N → ℤ | s < fiberRearr i u x}.Finite := by
  classical
  let Su := hfin.toFinset
  let Sbase : Finset {y : Fin N → ℤ // y i = 0} :=
    Su.image fun x ↦ ⟨Function.update x i 0, Function.update_self i 0 x⟩
  let Sfiber := (Finset.range Su.card).image intSpiralEquiv
  refine ((Sbase ×ˢ Sfiber).image (fiberSplitEquiv i).symm).finite_toSet.subset fun x hx ↦ ?_
  have hrank := hchar x hx
  obtain ⟨k₀, hk₀⟩ := Set.nonempty_of_ncard_ne_zero
    (by omega : {k : ℤ | s < u (Function.update x i k)}.ncard ≠ 0)
  have hy_mem : (⟨Function.update x i 0, Function.update_self i 0 x⟩ :
      {y : Fin N → ℤ // y i = 0}) ∈ Sbase := by
    refine Finset.mem_image.2 ⟨Function.update x i k₀, hfin.mem_toFinset.2 hk₀, Subtype.ext ?_⟩
    ext j; by_cases hj : j = i <;> simp [hj]
  have hle_card : {k : ℤ | s < u (Function.update x i k)}.ncard ≤ Su.card := by
    have hinj : Function.Injective (Function.update x i) := fun a b h ↦ by
      simpa using congr_fun h i
    rw [← Set.ncard_image_of_injective _ hinj]
    calc (Function.update x i '' {k : ℤ | s < u (Function.update x i k)}).ncard
        ≤ {z : Fin N → ℤ | s < u z}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨k, hk, rfl⟩; exact hk) hfin
      _ = Su.card := by rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  have hxi_mem : x i ∈ Sfiber := Finset.mem_image.2
    ⟨intSpiralRank (x i), Finset.mem_range.2 (hrank.trans_le hle_card),
      intSpiralEquiv_intSpiralRank _⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2
    ⟨fiberSplitEquiv i x, Finset.mem_product.2 ⟨hy_mem, hxi_mem⟩, (fiberSplitEquiv i).left_inv x⟩)

/-- `DiscreteSobolev.fiberRearr` preserves `DiscreteSobolev.IsDiscreteRearrangeable`. -/
theorem isDiscreteRearrangeable_fiberRearr {N : ℕ} (i : Fin N) {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) : IsDiscreteRearrangeable (fiberRearr i u) :=
  ⟨fun x ↦ fiberRearr_nonneg i u x, fun t ht ↦
    finite_fiberRearr_of_finite_superlevel i (hu.finite_setOf_lt ht) fun x hx ↦ by
      rwa [fiberRearr_def, lt_intSchwarzRearr_iff (fun _ hs ↦ finite_fiber_setOf_lt hu i x hs) ht]
        at hx⟩

/-- `DiscreteSobolev.fiberRearr` preserves the cardinality of every positive-threshold superlevel
set. -/
theorem ncard_setOf_lt_fiberRearr {N : ℕ} (i : Fin N) {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) {t : ℝ} (ht : 0 < t) :
    {x : Fin N → ℤ | t < fiberRearr i u x}.ncard = {x : Fin N → ℤ | t < u x}.ncard := by
  classical
  have hfin_u := hu.finite_setOf_lt ht
  have hfin_f := (isDiscreteRearrangeable_fiberRearr i hu).finite_setOf_lt ht
  let U := hfin_u.toFinset ∪ hfin_f.toFinset
  let Sbase : Finset {y : Fin N → ℤ // y i = 0} :=
    U.image fun x ↦ ⟨Function.update x i 0, Function.update_self i 0 x⟩
  let Sfib := U.image fun x ↦ x i
  have hcard_eq (g : (Fin N → ℤ) → ℝ) (hg : ∀ x, t < g x → x ∈ U) :
      {x : Fin N → ℤ | t < g x}.ncard =
        ∑ y ∈ Sbase, {k : ℤ | t < g (Function.update y.val i k)}.ncard := by
    have hfin_g : {x : Fin N → ℤ | t < g x}.Finite := U.finite_toSet.subset fun x hx ↦ hg x hx
    rw [← hfin_g.coe_toFinset, Set.ncard_coe_finset]
    have heq1 : hfin_g.toFinset.card =
        ((Sbase ×ˢ Sfib).filter fun p ↦ t < g (Function.update p.1.val i p.2)).card :=
      Finset.card_bij (fun x _ ↦ fiberSplitEquiv i x)
        (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ (hg x (hfin_g.mem_toFinset.1 hx)),
            Finset.mem_image_of_mem _ (hg x (hfin_g.mem_toFinset.1 hx))⟩,
          by simpa [fiberSplitEquiv] using hfin_g.mem_toFinset.1 hx⟩)
        (fun _ _ _ _ h ↦ (fiberSplitEquiv i).injective h)
        (fun ⟨y, k⟩ hp ↦ ⟨Function.update y.val i k,
          hfin_g.mem_toFinset.2 (Finset.mem_filter.1 hp).2,
          (fiberSplitEquiv i).right_inv (y, k)⟩)
    rw [heq1, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hfin_k : {k : ℤ | t < g (Function.update y.val i k)}.Finite :=
      hfin_g.preimage (update_injOn y.val i _)
    dsimp only; rw [← hfin_k.coe_toFinset, Set.ncard_coe_finset, ← Finset.card_filter]
    congr 1; ext k
    simp only [Finset.mem_filter, hfin_k.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hk; exact Finset.mem_image.2 ⟨Function.update y.val i k, hg _ hk, by simp⟩
  rw [hcard_eq (fiberRearr i u) fun x hx ↦ Finset.mem_union_right _ (hfin_f.mem_toFinset.2 hx),
    hcard_eq u fun x hx ↦ Finset.mem_union_left _ (hfin_u.mem_toFinset.2 hx)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hfib : ∀ k, fiberRearr i u (Function.update y.val i k) =
      intSchwarzRearr (fun m ↦ u (Function.update y.val i m)) k := fun k ↦ by
    rw [fiberRearr_def, Function.update_self]; congr 1; ext m; rw [Function.update_idem]
  simp_rw [hfib]
  exact ncard_setOf_lt_intSchwarzRearr (fun _ hs ↦ finite_fiber_setOf_lt hu i y.val hs) ht

private lemma fiberRearr_axis_antitone {N : ℕ} (i : Fin N) {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) (x : Fin N → ℤ) {a b : ℤ}
    (hab : intSpiralRank a ≤ intSpiralRank b) :
    fiberRearr i u (Function.update x i b) ≤ fiberRearr i u (Function.update x i a) := by
  rw [fiberRearr_def, fiberRearr_def, Function.update_self, Function.update_self]
  have hf_eq (c : ℤ) : (fun k ↦ u (Function.update (Function.update x i c) i k)) =
      fun k ↦ u (Function.update x i k) := by ext k; rw [Function.update_idem]
  rw [hf_eq b, hf_eq a]
  simpa only [Function.comp_def, intSpiralEquiv_intSpiralRank] using
    antitone_intSchwarzRearr_comp_intSpiralEquiv (fun _ hs ↦ finite_fiber_setOf_lt hu i x hs) hab

private lemma fiberRearr_preserves_axis_antitone {N : ℕ} {i j : Fin N} (hij : j ≠ i)
    {u : (Fin N → ℤ) → ℝ} (hu : IsDiscreteRearrangeable u)
    (hj_anti : ∀ (x : Fin N → ℤ) (a b : ℤ),
      intSpiralRank a ≤ intSpiralRank b → u (Function.update x j b) ≤ u (Function.update x j a))
    (x : Fin N → ℤ) {a b : ℤ} (hab : intSpiralRank a ≤ intSpiralRank b) :
    fiberRearr i u (Function.update x j b) ≤ fiberRearr i u (Function.update x j a) := by
  rw [fiberRearr_def, fiberRearr_def, Function.update_of_ne hij.symm,
    Function.update_of_ne hij.symm]
  refine intSchwarzRearr_mono (fun _ hs ↦ finite_fiber_setOf_lt hu i (Function.update x j a) hs)
    (fun k ↦ ?_) (x i)
  rw [Function.update_comm hij, Function.update_comm hij]
  exact hj_anti (Function.update x i k) a b hab

private lemma fiberRearr_eq_self_of_axis_antitone {N : ℕ} (i : Fin N) {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u)
    (hi_anti : ∀ (x : Fin N → ℤ) (a b : ℤ),
      intSpiralRank a ≤ intSpiralRank b → u (Function.update x i b) ≤ u (Function.update x i a)) :
    fiberRearr i u = u := by
  ext x; rw [fiberRearr_def]
  have hanti : Antitone ((fun k ↦ u (Function.update x i k)) ∘ intSpiralEquiv) :=
    fun m n hmn ↦ hi_anti x (intSpiralEquiv m) (intSpiralEquiv n) (by simpa)
  simpa using congr_fun (intSchwarzRearr_eq_self_of_antitone (fun _ ↦ hu.nonneg _)
    (fun _ hs ↦ finite_fiber_setOf_lt hu i x hs) hanti) (x i)

/-- `DiscreteSobolev.fiberRearr` preserves finite support. -/
lemma finite_support_fiberRearr {N : ℕ} (i : Fin N) {u : (Fin N → ℤ) → ℝ}
    (hsupp : (Function.support u).Finite) : (Function.support (fiberRearr i u)).Finite := by
  have heq : Function.support (fiberRearr i u) = {x : Fin N → ℤ | 0 < fiberRearr i u x} := by
    ext x; exact ⟨fun h ↦ lt_of_le_of_ne (fiberRearr_nonneg i u x) (Ne.symm h), fun h ↦ h.ne'⟩
  rw [heq]
  exact finite_fiberRearr_of_finite_superlevel i (hsupp.subset fun _ h ↦ h.ne') fun x hx ↦ by
    rwa [fiberRearr_def, lt_intSchwarzRearr_zero_iff_of_finite
      ((hsupp.preimage (update_injOn x i _)).subset fun _ h ↦ h.ne')] at hx

/-- Iterated 1D discrete Schwarz rearrangement on `Fin N → ℤ`, composing
`DiscreteSobolev.fiberRearr`
across coordinates `0, 1, ..., N - 1`. -/
noncomputable def latticeSchwarzRearr (N : ℕ) (u : (Fin N → ℤ) → ℝ) : (Fin N → ℤ) → ℝ :=
  Nat.rec (motive := fun _ ↦ (Fin N → ℤ) → ℝ) u
    (fun m prev ↦ if h : m < N then fiberRearr ⟨m, h⟩ prev else prev) N

private noncomputable def latticeSchwarzStep (N : ℕ) (u : (Fin N → ℤ) → ℝ) :
    ℕ → (Fin N → ℤ) → ℝ :=
  Nat.rec (motive := fun _ ↦ (Fin N → ℤ) → ℝ) u
    (fun m prev ↦ if h : m < N then fiberRearr ⟨m, h⟩ prev else prev)

private lemma latticeSchwarzStep_succ {N : ℕ} (u : (Fin N → ℤ) → ℝ) (m : ℕ) :
    latticeSchwarzStep N u (m + 1) =
      if h : m < N then fiberRearr ⟨m, h⟩ (latticeSchwarzStep N u m)
      else latticeSchwarzStep N u m := rfl

/-- Definitional unfolding of `DiscreteSobolev.latticeSchwarzRearr`. -/
lemma latticeSchwarzRearr_def (N : ℕ) (u : (Fin N → ℤ) → ℝ) :
    latticeSchwarzRearr N u =
      Nat.rec (motive := fun _ ↦ (Fin N → ℤ) → ℝ) u
        (fun m prev ↦ if h : m < N then fiberRearr ⟨m, h⟩ prev else prev) N := rfl

/-- In dimension `N = 0`, `DiscreteSobolev.latticeSchwarzRearr 0` is the identity. -/
@[simp, grind =] lemma latticeSchwarzRearr_zero_dim (u : (Fin 0 → ℤ) → ℝ) :
    latticeSchwarzRearr 0 u = u := rfl

/-- Coordinate-wise induction principle for `DiscreteSobolev.latticeSchwarzRearr`: any binary
relation
preserved by every `DiscreteSobolev.fiberRearr i` is preserved by
`DiscreteSobolev.latticeSchwarzRearr N`. -/
theorem latticeSchwarzRearr_pair_induction {N : ℕ}
    (P : ((Fin N → ℤ) → ℝ) → ((Fin N → ℤ) → ℝ) → Prop)
    (hstep : ∀ (i : Fin N) (u v : (Fin N → ℤ) → ℝ), P u v → P (fiberRearr i u) (fiberRearr i v))
    {u v : (Fin N → ℤ) → ℝ} (h0 : P u v) :
    P (latticeSchwarzRearr N u) (latticeSchwarzRearr N v) := by
  have haux (m : ℕ) : P (latticeSchwarzStep N u m) (latticeSchwarzStep N v m) := by
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [latticeSchwarzStep_succ (u := u), latticeSchwarzStep_succ (u := v)]
      split_ifs with hm
      · exact hstep ⟨m, hm⟩ _ _ ih
      · exact ih
  exact haux N

/-- `DiscreteSobolev.latticeSchwarzRearr` is everywhere nonnegative whenever `0 ≤ u`. -/
lemma latticeSchwarzRearr_nonneg {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (x : Fin N → ℤ) : 0 ≤ latticeSchwarzRearr N u x := by
  have haux (m : ℕ) : 0 ≤ latticeSchwarzStep N u m x := by
    induction m with
    | zero => exact hu x
    | succ m ih =>
      rw [latticeSchwarzStep_succ]; split_ifs <;> [exact fiberRearr_nonneg _ _ x; exact ih]
  exact haux N

/-- `DiscreteSobolev.latticeSchwarzRearr` of the zero function is `0`. -/
@[simp, grind =] lemma latticeSchwarzRearr_zero (N : ℕ) :
    latticeSchwarzRearr N (0 : (Fin N → ℤ) → ℝ) = 0 := by
  have haux (m : ℕ) : latticeSchwarzStep N 0 m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [latticeSchwarzStep_succ]; split_ifs <;> simp [ih]
  exact haux N

private lemma isDiscreteRearrangeable_latticeSchwarzStep {N m : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) : IsDiscreteRearrangeable (latticeSchwarzStep N u m) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    rw [latticeSchwarzStep_succ]; split_ifs
    · exact isDiscreteRearrangeable_fiberRearr _ ih
    · exact ih

/-- `DiscreteSobolev.latticeSchwarzRearr` preserves `DiscreteSobolev.IsDiscreteRearrangeable`. -/
theorem isDiscreteRearrangeable_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) : IsDiscreteRearrangeable (latticeSchwarzRearr N u) :=
  isDiscreteRearrangeable_latticeSchwarzStep hu

/-- Lattice equimeasurability: for `0 < t` and `DiscreteSobolev.IsDiscreteRearrangeable u`,
`DiscreteSobolev.latticeSchwarzRearr N u` preserves `{x | t < u x}.ncard`. -/
theorem ncard_setOf_lt_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) {t : ℝ} (ht : 0 < t) :
    {x : Fin N → ℤ | t < latticeSchwarzRearr N u x}.ncard = {x : Fin N → ℤ | t < u x}.ncard := by
  have haux (m : ℕ) : {x : Fin N → ℤ | t < latticeSchwarzStep N u m x}.ncard =
      {x : Fin N → ℤ | t < u x}.ncard := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [latticeSchwarzStep_succ]; split_ifs
      · rw [ncard_setOf_lt_fiberRearr _ (isDiscreteRearrangeable_latticeSchwarzStep hu) ht, ih]
      · exact ih
  exact haux N

private lemma ncard_setOf_eq_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) {c : ℝ} (hc : 0 < c) :
    {x : Fin N → ℤ | latticeSchwarzRearr N u x = c}.ncard = {x : Fin N → ℤ | u x = c}.ncard := by
  classical
  have hu_star := isDiscreteRearrangeable_latticeSchwarzRearr hu
  have hfin_u := hu.finite_setOf_lt (half_pos hc)
  have hfin_star := hu_star.finite_setOf_lt (half_pos hc)
  let Sval :=
    (hfin_u.toFinset.image u ∪ hfin_star.toFinset.image (latticeSchwarzRearr N u)).filter (· < c)
  let m := if hne : Sval.Nonempty then max (c / 2) (Sval.max' hne) else c / 2
  have hm_ge : c / 2 ≤ m := by dsimp [m]; split_ifs <;> simp
  have hm_lt : m < c := by
    dsimp [m]; split_ifs with hne
    · exact max_lt (half_lt_self hc) (Finset.mem_filter.1 (Finset.max'_mem Sval hne)).2
    · exact half_lt_self hc
  have hm_pos : 0 < m := lt_of_lt_of_le (half_pos hc) hm_ge
  have heq_ge (g : (Fin N → ℤ) → ℝ) (hS : ∀ x, c / 2 < g x → g x < c → g x ∈ Sval) :
      {x : Fin N → ℤ | c ≤ g x} = {x : Fin N → ℤ | m < g x} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ hm_lt.trans_le hx, fun hx ↦ ?_⟩; by_contra! hlt
    have hmem := hS x (lt_of_le_of_lt hm_ge hx) hlt
    have hle_m : g x ≤ m := by
      dsimp [m]; rw [dite_eq_left ⟨g x, hmem⟩]
      exact le_trans (Finset.le_max' Sval (g x) hmem) (le_max_right _ _)
    exact hx.not_ge hle_m
  have hge_u := heq_ge u fun x hx hlt ↦ Finset.mem_filter.2
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem u (hfin_u.mem_toFinset.2 hx)), hlt⟩
  have hge_star := heq_ge (latticeSchwarzRearr N u) fun x hx hlt ↦ Finset.mem_filter.2
    ⟨Finset.mem_union_right _
      (Finset.mem_image_of_mem (latticeSchwarzRearr N u) (hfin_star.mem_toFinset.2 hx)), hlt⟩
  have hdecomp (g : (Fin N → ℤ) → ℝ) (hfin_ge : {x : Fin N → ℤ | c ≤ g x}.Finite) :
      {x : Fin N → ℤ | g x = c}.ncard + {x : Fin N → ℤ | c < g x}.ncard =
        {x : Fin N → ℤ | c ≤ g x}.ncard := by
    have hunion : {x : Fin N → ℤ | g x = c} ∪ {x : Fin N → ℤ | c < g x} =
        {x : Fin N → ℤ | c ≤ g x} := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, le_iff_eq_or_lt, eq_comm]
    have hdisj : Disjoint {x : Fin N → ℤ | g x = c} {x : Fin N → ℤ | c < g x} :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h2.ne' h1
    rw [← Set.ncard_union_eq hdisj (hfin_ge.subset fun _ (h : g _ = c) ↦ h.ge)
      (hfin_ge.subset fun _ (h : c < g _) ↦ h.le), hunion]
  have h1 := hdecomp (latticeSchwarzRearr N u)
    (by rw [hge_star]; exact hu_star.finite_setOf_lt hm_pos)
  have h2 := hdecomp u (by rw [hge_u]; exact hu.finite_setOf_lt hm_pos)
  have h3 := ncard_setOf_lt_latticeSchwarzRearr hu hm_pos
  have h4 := ncard_setOf_lt_latticeSchwarzRearr hu hc
  rw [← hge_star, ← hge_u] at h3; omega

private lemma exists_equiv_pos_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) :
    ∃ e : {x : Fin N → ℤ // 0 < u x} ≃ {y : Fin N → ℤ // 0 < latticeSchwarzRearr N u y},
      ∀ x, latticeSchwarzRearr N u (e x).val = u x.val := by
  classical
  have hu_star := isDiscreteRearrangeable_latticeSchwarzRearr hu
  have hex_c (c : {r : ℝ // 0 < r}) :
      Nonempty ({x : Fin N → ℤ // u x = c.val} ≃
        {y : Fin N → ℤ // latticeSchwarzRearr N u y = c.val}) := by
    have hfin1 : {x : Fin N → ℤ | u x = c.val}.Finite :=
      (hu.finite_setOf_lt (half_pos c.property)).subset fun x (hx : u x = c.val) ↦
        (half_lt_self c.property).trans_eq hx.symm
    have hfin2 : {y : Fin N → ℤ | latticeSchwarzRearr N u y = c.val}.Finite :=
      (hu_star.finite_setOf_lt (half_pos c.property)).subset
        fun y (hy : latticeSchwarzRearr N u y = c.val) ↦ (half_lt_self c.property).trans_eq hy.symm
    have : Finite {x : Fin N → ℤ // u x = c.val} := hfin1.to_subtype
    have : Finite {y : Fin N → ℤ // latticeSchwarzRearr N u y = c.val} := hfin2.to_subtype
    refine Finite.card_eq.mp ?_
    calc Nat.card {x : Fin N → ℤ // u x = c.val}
        = Nat.card ({x : Fin N → ℤ | u x = c.val} : Set (Fin N → ℤ)) := rfl
      _ = {x : Fin N → ℤ | u x = c.val}.ncard := Nat.card_coe_set_eq _
      _ = {y : Fin N → ℤ | latticeSchwarzRearr N u y = c.val}.ncard :=
          (ncard_setOf_eq_latticeSchwarzRearr hu c.property).symm
      _ = Nat.card ({y : Fin N → ℤ | latticeSchwarzRearr N u y = c.val} : Set (Fin N → ℤ)) :=
          (Nat.card_coe_set_eq _).symm
      _ = Nat.card {y : Fin N → ℤ // latticeSchwarzRearr N u y = c.val} := rfl
  let e1 : {x : Fin N → ℤ // 0 < u x} ≃ Σ c : {r : ℝ // 0 < r}, {x // u x = c.val} :=
    { toFun := fun x ↦ ⟨⟨u x.val, x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun p ↦ ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨c, hc⟩, ⟨x, hxc⟩⟩; dsimp at hxc; subst hxc; rfl }
  let e2 : (Σ c : {r : ℝ // 0 < r}, {y // latticeSchwarzRearr N u y = c.val}) ≃
      {y : Fin N → ℤ // 0 < latticeSchwarzRearr N u y} :=
    { toFun := fun p ↦ ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
      invFun := fun y ↦ ⟨⟨latticeSchwarzRearr N u y.val, y.property⟩, ⟨y.val, rfl⟩⟩
      left_inv := by rintro ⟨⟨c, hc⟩, ⟨y, hyc⟩⟩; dsimp at hyc; subst hyc; rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨(e1.trans (Equiv.sigmaCongrRight fun c ↦ Classical.choice (hex_c c))).trans e2,
    fun x ↦ ((Classical.choice (hex_c ⟨u x.val, x.property⟩)) ⟨x.val, rfl⟩).property⟩

/-- Equimeasurability of `DiscreteSobolev.latticeSchwarzRearr` for real series: for any `Φ : ℝ → ℝ`
with `Φ 0 = 0`, `∑' x, Φ (latticeSchwarzRearr N u x) = ∑' x, Φ (u x)`. -/
theorem tsum_comp_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) {Φ : ℝ → ℝ} (hΦ₀ : Φ 0 = 0) :
    ∑' x : Fin N → ℤ, Φ (latticeSchwarzRearr N u x) = ∑' x : Fin N → ℤ, Φ (u x) := by
  obtain ⟨e, he⟩ := exists_equiv_pos_latticeSchwarzRearr hu
  have hu_star := isDiscreteRearrangeable_latticeSchwarzRearr hu
  have h1 : ∑' x : Fin N → ℤ, Φ (u x) = ∑' x : {x // 0 < u x}, Φ (u x.val) :=
    (tsum_subtype_eq_of_support_subset (s := {x | 0 < u x}) fun x hx ↦ by
      by_contra hn; exact hx (by simp [le_antisymm (not_lt.1 hn) (hu.nonneg x), hΦ₀])).symm
  have h2 : ∑' y : Fin N → ℤ, Φ (latticeSchwarzRearr N u y) =
      ∑' y : {y // 0 < latticeSchwarzRearr N u y}, Φ (latticeSchwarzRearr N u y.val) :=
    (tsum_subtype_eq_of_support_subset (s := {y | 0 < latticeSchwarzRearr N u y}) fun y hy ↦ by
      by_contra hn; exact hy (by simp [le_antisymm (not_lt.1 hn) (hu_star.nonneg y), hΦ₀])).symm
  rw [h2, h1, ← e.tsum_eq]; simp_rw [he]

/-- 1D equimeasurability of `DiscreteSobolev.intSchwarzRearr` for finitely supported nonnegative
functions:
for `Φ 0 = 0`, `∑' x : ℤ, Φ (intSchwarzRearr f x) = ∑' x : ℤ, Φ (f x)`. -/
lemma tsum_comp_intSchwarzRearr {f : ℤ → ℝ} (hf₀ : ∀ x, 0 ≤ f x)
    (hf_supp : (Function.support f).Finite) {Φ : ℝ → ℝ} (hΦ₀ : Φ 0 = 0) :
    ∑' x : ℤ, Φ (intSchwarzRearr f x) = ∑' x : ℤ, Φ (f x) := by
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  let u : (Fin 1 → ℤ) → ℝ := fun x ↦ f (x 0)
  have hu := IsDiscreteRearrangeable.of_finite_support (fun x ↦ hf₀ (x 0))
    (hf_supp.preimage e.injective.injOn)
  have hustar : latticeSchwarzRearr 1 u = fun x ↦ intSchwarzRearr f (x 0) := by
    ext x; rw [latticeSchwarzRearr_def]; dsimp; rw [fiberRearr_def]; congr 1
  have h1 := tsum_comp_latticeSchwarzRearr hu hΦ₀
  rw [hustar] at h1
  rw [← e.tsum_eq (fun k ↦ Φ (intSchwarzRearr f k)), ← e.tsum_eq (fun k ↦ Φ (f k))]
  exact h1

/-- Preservation of the `ℓ^q` sum under `DiscreteSobolev.latticeSchwarzRearr` for `0 < q`. -/
theorem tsum_rpow_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) {q : ℝ} (hq : 0 < q) :
    ∑' x : Fin N → ℤ, |latticeSchwarzRearr N u x| ^ q = ∑' x : Fin N → ℤ, |u x| ^ q :=
  tsum_comp_latticeSchwarzRearr hu (Φ := fun t ↦ |t| ^ q) (by simp [Real.zero_rpow hq.ne'])

/-- Preservation of the `ℓ^∞` supremum under `DiscreteSobolev.latticeSchwarzRearr`. -/
theorem iSup_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : IsDiscreteRearrangeable u) :
    ⨆ x : Fin N → ℤ, latticeSchwarzRearr N u x = ⨆ x : Fin N → ℤ, u x := by
  have hu_star := isDiscreteRearrangeable_latticeSchwarzRearr hu
  obtain ⟨e, he⟩ := exists_equiv_pos_latticeSchwarzRearr hu
  refine le_antisymm (ciSup_le fun y ↦ ?_) (ciSup_le fun x ↦ ?_)
  · rcases eq_or_lt_of_le (hu_star.nonneg y) with h0 | hpos
    · exact h0 ▸ le_ciSup_of_le hu.bddAbove_range 0 (hu.nonneg 0)
    · have hEq := he (e.symm ⟨y, hpos⟩); simp only [Equiv.apply_symm_apply] at hEq
      exact hEq ▸ le_ciSup hu.bddAbove_range _
  · rcases eq_or_lt_of_le (hu.nonneg x) with h0 | hpos
    · exact h0 ▸ le_ciSup_of_le hu_star.bddAbove_range 0 (hu_star.nonneg 0)
    · exact he ⟨x, hpos⟩ ▸ le_ciSup hu_star.bddAbove_range _

/-- Predicate asserting that `u : (Fin N → ℤ) → ℝ` is discrete rearrangeable and invariant under
`DiscreteSobolev.latticeSchwarzRearr`. -/
def IsLatticeSchwarzSymm {N : ℕ} (u : (Fin N → ℤ) → ℝ) : Prop :=
  IsDiscreteRearrangeable u ∧ latticeSchwarzRearr N u = u

/-- Definitional unfolding of `DiscreteSobolev.IsLatticeSchwarzSymm`. -/
lemma isLatticeSchwarzSymm_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsLatticeSchwarzSymm u ↔ IsDiscreteRearrangeable u ∧ latticeSchwarzRearr N u = u := Iff.rfl

private lemma latticeSchwarzStep_axis_antitone {N m : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) (i : Fin N) (hi : i.val < m)
    (x : Fin N → ℤ) {a b : ℤ} (hab : intSpiralRank a ≤ intSpiralRank b) :
    latticeSchwarzStep N u m (Function.update x i b) ≤
      latticeSchwarzStep N u m (Function.update x i a) := by
  induction m generalizing i x a b with
  | zero => omega
  | succ m ih =>
    rw [latticeSchwarzStep_succ]; split_ifs with hm
    · by_cases him : i.val = m
      · obtain rfl : i = ⟨m, hm⟩ := Fin.ext him
        exact fiberRearr_axis_antitone ⟨m, hm⟩ (isDiscreteRearrangeable_latticeSchwarzStep hu) x hab
      · exact fiberRearr_preserves_axis_antitone (fun h ↦ him (congrArg Fin.val h))
          (isDiscreteRearrangeable_latticeSchwarzStep hu)
          (fun y _ _ hcd ↦ ih i (by omega) y hcd) x hab
    · exact ih i (by omega) x hab

/-- Characterization of `DiscreteSobolev.IsLatticeSchwarzSymm`: discrete rearrangeable and antitone
along every coordinate fiber in `DiscreteSobolev.intSpiralRank`. -/
theorem isLatticeSchwarzSymm_iff_forall_axis_antitone {N : ℕ} {u : (Fin N → ℤ) → ℝ} :
    IsLatticeSchwarzSymm u ↔
      IsDiscreteRearrangeable u ∧
        ∀ (i : Fin N) (x : Fin N → ℤ) (a b : ℤ),
          intSpiralRank a ≤ intSpiralRank b →
            u (Function.update x i b) ≤ u (Function.update x i a) := by
  constructor
  · rintro ⟨hu, heq⟩; refine ⟨hu, fun i x a b hab ↦ ?_⟩
    rw [← heq, latticeSchwarzRearr_def]; exact latticeSchwarzStep_axis_antitone hu i i.isLt x hab
  · rintro ⟨hu, hanti⟩; refine ⟨hu, ?_⟩
    have haux (m : ℕ) : latticeSchwarzStep N u m = u := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [latticeSchwarzStep_succ]; split_ifs with hm
        · rw [ih]; exact fiberRearr_eq_self_of_axis_antitone ⟨m, hm⟩ hu (hanti ⟨m, hm⟩)
        · exact ih
    exact haux N

/-- `DiscreteSobolev.latticeSchwarzRearr N u` is always `DiscreteSobolev.IsLatticeSchwarzSymm` when
`u` is
`DiscreteSobolev.IsDiscreteRearrangeable`. -/
theorem isLatticeSchwarzSymm_latticeSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) : IsLatticeSchwarzSymm (latticeSchwarzRearr N u) := by
  rw [isLatticeSchwarzSymm_iff_forall_axis_antitone]
  exact ⟨isDiscreteRearrangeable_latticeSchwarzRearr hu,
    fun i x _ _ hab ↦ latticeSchwarzStep_axis_antitone hu i i.isLt x hab⟩

/-- Pointwise limit closure of `DiscreteSobolev.IsLatticeSchwarzSymm` (Hajaiej–Han–Hua Prop. 4.15).
-/
theorem isLatticeSchwarzSymm_of_tendsto_pointwise {N : ℕ}
    {u : ℕ → (Fin N → ℤ) → ℝ} {v : (Fin N → ℤ) → ℝ} (hu : ∀ n, IsLatticeSchwarzSymm (u n))
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hfin : ∀ t : ℝ, 0 < t → {x : Fin N → ℤ | t < v x}.Finite) : IsLatticeSchwarzSymm v := by
  rw [isLatticeSchwarzSymm_iff_forall_axis_antitone]
  refine ⟨⟨fun x ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim x)
      fun n ↦ (hu n).1.nonneg x, hfin⟩, fun i x a b hab ↦ ?_⟩
  exact le_of_tendsto_of_tendsto' (hlim (Function.update x i b)) (hlim (Function.update x i a))
    fun n ↦ (isLatticeSchwarzSymm_iff_forall_axis_antitone.1 (hu n)).2 i x a b hab

/-- `DiscreteSobolev.latticeSchwarzRearr` commutes with positive-part truncation `(u - c)_+` for `c
≥ 0`. -/
theorem latticeSchwarzRearr_sub_const_max {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteRearrangeable u) {c : ℝ} (hc : 0 ≤ c) :
    latticeSchwarzRearr N (fun x ↦ max (u x - c) 0) =
      fun x ↦ max (latticeSchwarzRearr N u x - c) 0 := by
  have haux (m : ℕ) : latticeSchwarzStep N (fun x ↦ max (u x - c) 0) m =
      fun x ↦ max (latticeSchwarzStep N u m x - c) 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [latticeSchwarzStep_succ, latticeSchwarzStep_succ]; split_ifs with hm
      · rw [ih]; ext x; rw [fiberRearr_def, fiberRearr_def]
        exact congr_fun (intSchwarzRearr_sub_const_max
          (fun _ hs ↦ finite_fiber_setOf_lt
            (isDiscreteRearrangeable_latticeSchwarzStep hu) ⟨m, hm⟩ x hs) hc) (x ⟨m, hm⟩)
      · exact ih
  exact haux N

end LatticeSchwarz

/-! ### 5. Compact embedding of `IsLatticeSchwarzSymm` in `ℓ^α` (`α > p > 0`) -/

section CompactEmbedding

private lemma le_of_forall_intSpiralRank_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeSchwarzSymm u) {x y : Fin N → ℤ}
    (hle : ∀ i : Fin N, intSpiralRank (y i) ≤ intSpiralRank (x i)) : u x ≤ u y := by
  have hanti := (isLatticeSchwarzSymm_iff_forall_axis_antitone.1 hu).2
  let blend : ℕ → Fin N → ℤ := fun m i ↦ if i.val < m then y i else x i
  have hstep (m : ℕ) : u (blend m) ≤ u (blend (m + 1)) := by
    by_cases hm : m < N
    · let i0 : Fin N := ⟨m, hm⟩
      have h1 : blend m = Function.update (blend m) i0 (x i0) := by
        ext j; by_cases hj : j = i0 <;> simp [blend, i0, hj]
      have h2 : blend (m + 1) = Function.update (blend m) i0 (y i0) := by
        ext j; by_cases hj : j = i0
        · subst hj; simp [blend, i0]
        · have hjne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
          simp [blend, hj, show j.val < m + 1 ↔ j.val < m by omega]
      rw [h1, h2]; exact hanti i0 (blend m) (y i0) (x i0) (hle i0)
    · exact le_of_eq (congrArg u (funext fun j ↦ by
        have hj1 : j.val < m := lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hm)
        simp [blend, hj1, Nat.lt_succ_of_lt hj1]))
  have hmono (m : ℕ) : u (blend 0) ≤ u (blend m) := by
    induction m with | zero => exact le_rfl | succ m ih => exact ih.trans (hstep m)
  simpa [blend, (funext fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h : blend N = y)]
    using hmono N

/-- Box pointwise decay bound: for `DiscreteSobolev.IsLatticeSchwarzSymm u` with
`∑' x, |u x| ^ p ≤ C` (`0 < p`),
`|u x| ^ p * ∏ i : Fin N, ((intSpiralRank (x i) + 1 : ℕ) : ℝ) ≤ C`. -/
theorem rpow_mul_prod_intSpiralRank_le_of_isLatticeSchwarzSymm {N : ℕ}
    {u : (Fin N → ℤ) → ℝ} (hu : IsLatticeSchwarzSymm u) {p C : ℝ} (hp : 0 < p)
    (hs : Summable (fun x ↦ |u x| ^ p)) (hC : ∑' x : Fin N → ℤ, |u x| ^ p ≤ C) (x : Fin N → ℤ) :
    |u x| ^ p * ∏ i : Fin N, ((intSpiralRank (x i) + 1 : ℕ) : ℝ) ≤ C := by
  classical
  let box : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun i : Fin N ↦ (Finset.range (intSpiralRank (x i) + 1)).image intSpiralEquiv
  have hcard : box.card = ∏ i : Fin N, (intSpiralRank (x i) + 1) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.card_image_of_injective _ intSpiralEquiv.injective, Finset.card_range]
  have hbox_le : ∀ y ∈ box, |u x| ^ p ≤ |u y| ^ p := fun y hy ↦ by
    rw [Fintype.mem_piFinset] at hy
    have hle_rank : ∀ i : Fin N, intSpiralRank (y i) ≤ intSpiralRank (x i) := fun i ↦ by
      obtain ⟨n, hn, hny⟩ := Finset.mem_image.1 (hy i)
      rw [← hny, intSpiralRank_intSpiralEquiv]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have huxy : u x ≤ u y := le_of_forall_intSpiralRank_le hu hle_rank
    rw [abs_of_nonneg (hu.1.nonneg x), abs_of_nonneg (hu.1.nonneg y)]
    exact Real.rpow_le_rpow (hu.1.nonneg x) huxy hp.le
  calc |u x| ^ p * ∏ i : Fin N, ((intSpiralRank (x i) + 1 : ℕ) : ℝ)
      = (box.card : ℝ) * |u x| ^ p := by rw [hcard, Nat.cast_prod, mul_comm]
    _ = ∑ _y ∈ box, |u x| ^ p := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ box, |u y| ^ p := Finset.sum_le_sum hbox_le
    _ ≤ ∑' y : Fin N → ℤ, |u y| ^ p :=
        hs.sum_le_tsum box (fun y _ ↦ Real.rpow_nonneg (abs_nonneg (u y)) p)
    _ ≤ C := hC

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma summable_prod_of_summable_nonneg {N : ℕ} {g : ℤ → ℝ}
    (hg0 : ∀ k : ℤ, 0 ≤ g k) (hg : Summable g) :
    Summable (fun x : Fin N → ℤ ↦ ∏ i : Fin N, g (x i)) := by
  induction N with
  | zero => exact (hasSum_fintype _).summable
  | succ N ih =>
    let e : (Fin (N + 1) → ℤ) ≃ ℤ × (Fin N → ℤ) :=
      ⟨fun x ↦ (x 0, Fin.tail x), fun p ↦ Fin.cons p.1 p.2,
        Fin.cons_self_tail, fun p ↦ Prod.ext rfl (by ext i; simp)⟩
    rw [← e.symm.summable_iff]
    exact (summable_mul_of_summable_norm (hg.congr fun k ↦ (Real.norm_of_nonneg (hg0 k)).symm)
      (ih.congr fun p2 ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hg0 _)).symm)).congr
      fun p ↦ by simp [e, Fin.prod_univ_succ]

/-- Summability of the box decay weight `(∏ i, (intSpiralRank (x i) + 1)) ^ (-q)` on `ℤ^N`
for every `1 < q`. -/
theorem summable_prod_intSpiralRank_rpow (N : ℕ) {q : ℝ} (hq : 1 < q) :
    Summable (fun x : Fin N → ℤ ↦
      (∏ i : Fin N, ((intSpiralRank (x i) + 1 : ℕ) : ℝ)) ^ (-q)) := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-q)) :=
    (Real.summable_nat_rpow (p := -q)).2 (by linarith)
  have h1d_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-q)) :=
    ((summable_nat_add_iff 1).2 hbase).congr fun n ↦ by simp
  have hprod := summable_prod_of_summable_nonneg (N := N)
    (fun k ↦ Real.rpow_nonneg (by positivity) _) ((intSpiralRank.summable_iff).2 h1d_nat)
  exact hprod.congr fun x ↦
    (finset_prod_rpow_of_nonneg Finset.univ (fun _ _ ↦ by positivity) (-q)).symm

/-- Compact embedding of `IsLatticeSchwarzSymm` functions in `ℓ^α` for `α > p > 0`
(Hajaiej–Han–Hua Thm. 4.16). -/
theorem exists_subseq_tendsto_tsum_rpow_of_isLatticeSchwarzSymm {N : ℕ}
    {p α C : ℝ} (hp : 0 < p) (hpα : p < α) {u : ℕ → (Fin N → ℤ) → ℝ}
    (hu_symm : ∀ n, IsLatticeSchwarzSymm (u n)) (hu_summ : ∀ n, Summable (fun x ↦ |u n x| ^ p))
    (hu_bd : ∀ n, ∑' x : Fin N → ℤ, |u n x| ^ p ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : (Fin N → ℤ) → ℝ),
      StrictMono φ ∧ IsLatticeSchwarzSymm v ∧ Summable (fun x ↦ |v x| ^ p) ∧
        (∑' x : Fin N → ℤ, |v x| ^ p ≤ C) ∧ (∀ k, Summable (fun x ↦ |u (φ k) x - v x| ^ α)) ∧
        Tendsto (fun k ↦ ∑' x : Fin N → ℤ, |u (φ k) x - v x| ^ α) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (tsum_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (u 0 x)) p).trans (hu_bd 0)
  let W : (Fin N → ℤ) → ℝ := fun x ↦ ∏ i : Fin N, ((intSpiralRank (x i) + 1 : ℕ) : ℝ)
  have hW_ge (x : Fin N → ℤ) : 1 ≤ W x := by
    have hnat : 1 ≤ ∏ i : Fin N, (intSpiralRank (x i) + 1) :=
      Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.succ_ne_zero _)
    have hreal : ((1 : ℕ) : ℝ) ≤ ((∏ i : Fin N, (intSpiralRank (x i) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [W, Nat.cast_prod] using hreal
  have hbox_pt {w : (Fin N → ℤ) → ℝ} (hw : IsLatticeSchwarzSymm w)
      (hws : Summable (fun x ↦ |w x| ^ p)) (hwb : ∑' x, |w x| ^ p ≤ C) (x : Fin N → ℤ) :
      w x ≤ C ^ (1 / p) * (W x) ^ (-(1 / p)) := by
    have hW_pos : 0 < W x := zero_lt_one.trans_le (hW_ge x)
    have hwp : (w x) ^ p ≤ C * (W x)⁻¹ := by
      rw [← abs_of_nonneg (hw.1.nonneg x)]
      exact ((le_div_iff₀ hW_pos).2
        (rpow_mul_prod_intSpiralRank_le_of_isLatticeSchwarzSymm hw hp hws hwb x)).trans_eq
        (div_eq_mul_inv _ _)
    calc w x = ((w x) ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (hw.1.nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (C * (W x)⁻¹) ^ (1 / p) := Real.rpow_le_rpow
          (Real.rpow_nonneg (hw.1.nonneg x) p) hwp (div_nonneg zero_le_one hp.le)
      _ = C ^ (1 / p) * (W x) ^ (-(1 / p)) := by
          rw [Real.mul_rpow hC0 (inv_nonneg.2 hW_pos.le), ← Real.rpow_neg_one (W x),
            ← Real.rpow_mul hW_pos.le, neg_one_mul]
  let M : ℝ := C ^ (1 / p)
  have hu_le_M (n : ℕ) (x : Fin N → ℤ) : u n x ∈ Set.Icc (0 : ℝ) M := by
    refine ⟨(hu_symm n).1.nonneg x, (hbox_pt (hu_symm n) (hu_summ n) (hu_bd n) x).trans
      (mul_le_of_le_one_right (Real.rpow_nonneg hC0 _) ?_)⟩
    rw [Real.rpow_neg (zero_le_one.trans (hW_ge x))]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hW_ge x) (div_nonneg zero_le_one hp.le))
  have hcpt : CompactSpace (Set.Icc (0 : ℝ) M) := isCompact_iff_compactSpace.1 isCompact_Icc
  obtain ⟨v_sub, φ, hφ_mono, hφ_lim⟩ :=
    CompactSpace.tendsto_subseq (fun n x ↦ (⟨u n x, hu_le_M n x⟩ : Set.Icc (0 : ℝ) M))
  let v : (Fin N → ℤ) → ℝ := fun x ↦ (v_sub x).val
  have hv_lim : ∀ x : Fin N → ℤ, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) := fun x ↦
    continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.1 hφ_lim) x)
  have hv_sum_le (s : Finset (Fin N → ℤ)) : ∑ x ∈ s, |v x| ^ p ≤ C := by
    have htend := tendsto_finsetSum s fun x _ ↦
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousAt.tendsto.comp (hv_lim x)
    exact le_of_tendsto htend (Eventually.of_forall fun k ↦ ((hu_summ (φ k)).sum_le_tsum s
      fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p).trans (hu_bd (φ k)))
  have hv_summ := summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hv_sum_le
  have hv_tsum_le := hv_summ.tsum_le_of_sum_le hv_sum_le
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦ (v_sub x).property.1
  have hv_symm : IsLatticeSchwarzSymm v := isLatticeSchwarzSymm_of_tendsto_pointwise
    (fun k ↦ hu_symm (φ k)) hv_lim (IsDiscreteRearrangeable.of_summable_rpow hp hv_nonneg hv_summ).2
  let q : ℝ := α / p; have hq : 1 < q := (one_lt_div hp).2 hpα; have hα0 : 0 < α := hp.trans hpα
  let bound : (Fin N → ℤ) → ℝ := fun x ↦ C ^ q * (W x) ^ (-q)
  have hbound_summ : Summable bound := (summable_prod_intSpiralRank_rpow N hq).mul_left (C ^ q)
  have hdom (k : ℕ) (x : Fin N → ℤ) : ‖|u (φ k) x - v x| ^ α‖ ≤ bound x := by
    have h1 := hbox_pt (hu_symm (φ k)) (hu_summ (φ k)) (hu_bd (φ k)) x
    have h2 := hbox_pt hv_symm hv_summ hv_tsum_le x
    have habs_le : |u (φ k) x - v x| ≤ C ^ (1 / p) * (W x) ^ (-(1 / p)) :=
      abs_le.2 ⟨by linarith [(hu_symm (φ k)).1.nonneg x], by linarith [hv_nonneg x]⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    calc |u (φ k) x - v x| ^ α ≤ (C ^ (1 / p) * (W x) ^ (-(1 / p))) ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) habs_le hα0.le
      _ = C ^ q * (W x) ^ (-q) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hC0 _)
            (Real.rpow_nonneg (zero_le_one.trans (hW_ge x)) _),
            ← Real.rpow_mul hC0, ← Real.rpow_mul (zero_le_one.trans (hW_ge x))]
          congr 2 <;> ring
  have hpt_zero (x : Fin N → ℤ) : Tendsto (fun k ↦ |u (φ k) x - v x| ^ α) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ u (φ k) x - v x) atTop (𝓝 0) := by
      simpa using (hv_lim x).sub_const (v x)
    simpa [Function.comp_def, abs_zero, Real.zero_rpow hα0.ne'] using
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le).continuousAt.tendsto.comp hsub
  have hsumm_diff (k : ℕ) : Summable (fun x ↦ |u (φ k) x - v x| ^ α) :=
    hbound_summ.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)
      fun x ↦ by simpa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)] using hdom k x
  have htend :=
    tendsto_tsum_of_dominated_convergence hbound_summ hpt_zero (Eventually.of_forall hdom)
  rw [tsum_zero] at htend
  exact ⟨φ, v, hφ_mono, hv_symm, hv_summ, hv_tsum_le, hsumm_diff, htend⟩

end CompactEmbedding

end DiscreteSobolev
