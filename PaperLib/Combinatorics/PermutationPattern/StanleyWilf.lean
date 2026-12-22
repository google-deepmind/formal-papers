module

public import PaperLib.Combinatorics.Permutation.PatienceSorting.Records
public import PaperLib.Combinatorics.PermutationPattern.ArratiaSupermult
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Stanley–Wilf Limit, Simion–Schmidt Bijection, and Catalan Length-Three Patterns

Canonical definition and convergence of the Stanley–Wilf growth rate
`PatternPerm.stanleyWilfLimit` via Arratia supermultiplicativity and Fekete's subadditive lemma,
dihedral invariance, containment monotonicity, general limit comparison criteria, and exact
small-pattern limits `L(1) = 0` and `L(12) = L(21) = 1`; the Simion–Schmidt
left-to-right-minima-preserving bijection `Equiv.Perm.avoids123Equiv132` via dual Ferrers-board
transversals; and exact Catalan enumeration (`|S_n(τ)| = C_n`) and `L(τ) = 4` for all length-`3`
patterns (with `4 ≤ L(τ)` for `|τ| ≥ 3`), proved under standard Lean axioms.

## Main declarations

* `PatternPerm.stanleyWilfLimit`, `PatternPerm.stanleyWilfLimit_nonneg`,
  `PatternPerm.tendsto_card_avoidsPattern_rpow`,
  `PatternPerm.card_avoidsPattern_le_stanleyWilfLimit_pow`,
  `PatternPerm.card_avoidsPattern_le_stanleyWilfLimit_pow_of_two_le_size`,
  `PatternPerm.one_le_stanleyWilfLimit_of_two_le_size`,
  `PatternPerm.IsWilfEquivalent.stanleyWilfLimit_eq`,
  `PatternPerm.isWilfEquivalent_reverse`, `PatternPerm.isWilfEquivalent_complement`,
  `PatternPerm.isWilfEquivalent_revComplement`, `PatternPerm.isWilfEquivalent_inv`,
  `PatternPerm.stanleyWilfLimit_mono`, `PatternPerm.stanleyWilfLimit_le_of_card_le_pow`,
  `PatternPerm.le_stanleyWilfLimit_of_pow_le_poly_mul_card`,
  `PatternPerm.le_stanleyWilfLimit_of_pow_le_card_mul`,
  `PatternPerm.le_stanleyWilfLimit_of_pow_le_card`: Stanley–Wilf limit API and comparisons.
* `Equiv.Perm.hasLowerLeftPoint`, `Equiv.Perm.avoids123Equiv132`,
  `Equiv.Perm.leftToRightMinima_avoids123Equiv132`,
  `Equiv.Perm.avoids123Equiv132_apply_of_mem_leftToRightMinima`,
  `PatternPerm.isStatWilfEquivalent_leftToRightMinima_perm123_perm132`,
  `PatternPerm.isWilfEquivalent_perm123_perm132`: Simion–Schmidt bijection.
* `PatternPerm.card_avoidsPattern_eq_catalan`,
  `PatternPerm.stanleyWilfLimit_eq_four_of_size_eq_three`,
  `PatternPerm.four_le_stanleyWilfLimit_of_three_le_size`: Catalan enumeration and `L(τ) = 4`.
* `PatternPerm.stanleyWilf_witnesses`: concrete witnesses across lengths `1`, `2`, and `3`.

## References

* Neal Madras, Lerna Pehlivan, *Large Deviations for Permutations Avoiding Monotone Patterns*,
  arXiv:1606.07906 (2016) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

/-! ### 1. The Stanley–Wilf limit via Fekete subadditivity -/

namespace PatternPerm
section LimitAPI

private lemma card_avoidsPattern_eq_zero_of_size_eq_one {τ : PatternPerm} (hτ : τ.size = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨ω, hω⟩ ↦ hω ?_⟩
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  have hsm : StrictMono (fun _ : Fin τ.size ↦ (⟨0, hn⟩ : Fin n)) := fun i j hij ↦ by
    have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega
  refine ⟨OrderEmbedding.ofStrictMono _ hsm, fun i j ↦ ?_⟩
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst hij; simp

private lemma card_avoidsPattern_pos_of_two_le_size {τ : PatternPerm} (hτ : 2 ≤ τ.size) (n : ℕ) :
    1 ≤ Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} := by
  by_cases hn : n < 2
  · exact Fintype.card_pos_iff.mpr ⟨⟨1, Equiv.Perm.avoidsPattern_of_lt 1 (by omega)⟩⟩
  · by_cases h1 : (1 : Equiv.Perm (Fin n)).AvoidsPattern τ
    · exact Fintype.card_pos_iff.mpr ⟨⟨1, h1⟩⟩
    · refine Fintype.card_pos_iff.mpr ⟨⟨Fin.revPerm, ?_⟩⟩
      rw [Equiv.Perm.avoidsPattern_iff] at h1 ⊢; rw [not_not] at h1; intro hrev
      rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at h1 hrev
      rcases h1 with ⟨e₁, hiso₁⟩; rcases hrev with ⟨e₂, hiso₂⟩
      let i0 : Fin τ.size := ⟨0, by omega⟩; let i1 : Fin τ.size := ⟨1, by omega⟩
      have hij : i0 < i1 := Fin.lt_def.mpr Nat.zero_lt_one
      have hlt : τ.perm i0 < τ.perm i1 := (hiso₁ i0 i1).mp (e₁.strictMono hij)
      exact (Fin.rev_lt_rev.mpr (e₂.strictMono hij)).asymm ((hiso₂ i0 i1).mpr hlt)

private noncomputable def negLogAvoids (τ : PatternPerm) (n : ℕ) : ℝ :=
  -Real.log (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ})

private lemma subadditive_negLogAvoids {τ : PatternPerm} (hτ : 2 ≤ τ.size) :
    Subadditive (negLogAvoids τ) := fun m n ↦ by
  have hm : (0 : ℝ) < Fintype.card {ω : Equiv.Perm (Fin m) // ω.AvoidsPattern τ} :=
    Nat.cast_pos.mpr (card_avoidsPattern_pos_of_two_le_size hτ m)
  have hn : (0 : ℝ) < Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} :=
    Nat.cast_pos.mpr (card_avoidsPattern_pos_of_two_le_size hτ n)
  have hle : (Fintype.card {ω : Equiv.Perm (Fin m) // ω.AvoidsPattern τ} : ℝ) *
      Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} ≤
      Fintype.card {ω : Equiv.Perm (Fin (m + n)) // ω.AvoidsPattern τ} := by
    exact_mod_cast card_avoidsPattern_mul_le τ m n
  have hlog :=
    (Real.log_mul hm.ne' hn.ne').symm.trans_le (Real.log_le_log (mul_pos hm hn) hle)
  dsimp [negLogAvoids]; linarith

private lemma bddBelow_negLogAvoids_div (τ : PatternPerm) :
    BddBelow (Set.range fun n : ℕ ↦ negLogAvoids τ n / (n : ℝ)) := by
  obtain ⟨B, hBpos, hB⟩ := exists_card_avoidsPattern_le_pow τ
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
  refine ⟨-Real.log (B : ℝ), ?_⟩; rintro _ ⟨n, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [negLogAvoids]; linarith
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_cases hc : Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} = 0
    · dsimp [negLogAvoids]; rw [hc]; simp; linarith
    · have hc_pos : (0 : ℝ) < Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hpow : (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ) ≤
          (B : ℝ) ^ n := by exact_mod_cast hB n
      have hlog := (Real.log_le_log hc_pos hpow).trans_eq (Real.log_pow (B : ℝ) n)
      rw [le_div_iff₀ hnR]; dsimp [negLogAvoids]; linarith

/-- **The Stanley–Wilf limit** `L(τ) = lim_{n → ∞} |S_n(τ)|^{1/n}` of a pattern `τ`. -/
noncomputable def stanleyWilfLimit (τ : PatternPerm) : ℝ :=
  if hτ : 2 ≤ τ.size then Real.exp (-(subadditive_negLogAvoids hτ).lim) else 0

/-- The Stanley–Wilf limit of any pattern is nonnegative. -/
theorem stanleyWilfLimit_nonneg (τ : PatternPerm) : 0 ≤ τ.stanleyWilfLimit := by
  dsimp [stanleyWilfLimit]; split_ifs with hτ
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- `|S_n(τ)|^{1/n}` converges to `τ.stanleyWilfLimit` as `n → ∞`. -/
theorem tendsto_card_avoidsPattern_rpow (τ : PatternPerm) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ) ^
        (1 / (n : ℝ)))
      Filter.atTop (nhds τ.stanleyWilfLimit) := by
  by_cases hτ : 2 ≤ τ.size
  · have hlim := (subadditive_negLogAvoids hτ).tendsto_lim (bddBelow_negLogAvoids_div τ)
    have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(negLogAvoids τ n / (n : ℝ))))
        Filter.atTop (nhds τ.stanleyWilfLimit) := by
      simp only [stanleyWilfLimit, hτ, ↓reduceDIte]
      exact (Real.continuous_exp.tendsto _).comp hlim.neg
    refine hexp.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩); dsimp only
    have hc : (0 : ℝ) < Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} :=
      Nat.cast_pos.mpr (card_avoidsPattern_pos_of_two_le_size hτ n)
    rw [Real.rpow_def_of_pos hc]; congr 1; dsimp [negLogAvoids]; ring
  · have h1 : τ.size = 1 := by have := τ.size_pos; omega
    simp only [stanleyWilfLimit, hτ, ↓reduceDIte]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [card_avoidsPattern_eq_zero_of_size_eq_one h1 hn, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

/-- Supermultiplicative Fekete upper bound: `|S_n(τ)| ≤ L(τ) ^ n` for all `n ≥ 1`. -/
theorem card_avoidsPattern_le_stanleyWilfLimit_pow (τ : PatternPerm) {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ) ≤
      τ.stanleyWilfLimit ^ n := by
  by_cases hτ : 2 ≤ τ.size
  · have hdiv := (subadditive_negLogAvoids hτ).lim_le_div (bddBelow_negLogAvoids_div τ)
      (by omega : n ≠ 0)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)] at hdiv
    have hc : (0 : ℝ) < Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} :=
      Nat.cast_pos.mpr (card_avoidsPattern_pos_of_two_le_size hτ n)
    have hlog : Real.log (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ}) ≤
        (n : ℝ) * (-(subadditive_negLogAvoids hτ).lim) := by
      dsimp [negLogAvoids] at hdiv; linarith
    simp only [stanleyWilfLimit, hτ, ↓reduceDIte, ← Real.exp_natCast_mul]
    rw [← Real.exp_log hc]; exact Real.exp_le_exp.mpr hlog
  · have h1 : τ.size = 1 := by have := τ.size_pos; omega
    rw [card_avoidsPattern_eq_zero_of_size_eq_one h1 hn, Nat.cast_zero]
    exact pow_nonneg (stanleyWilfLimit_nonneg τ) n

/-- Every pattern of size `≥ 2` has Stanley–Wilf limit at least `1`. -/
theorem one_le_stanleyWilfLimit_of_two_le_size {τ : PatternPerm} (hτ : 2 ≤ τ.size) :
    1 ≤ τ.stanleyWilfLimit := by
  have h1 := card_avoidsPattern_le_stanleyWilfLimit_pow τ le_rfl
  have hpos : (1 : ℝ) ≤ Fintype.card {ω : Equiv.Perm (Fin 1) // ω.AvoidsPattern τ} := by
    exact_mod_cast card_avoidsPattern_pos_of_two_le_size hτ 1
  simpa using hpos.trans h1

/-- For `|τ| ≥ 2`, `1 ≤ |S_n(τ)| ≤ L(τ) ^ n` holds for all `n : ℕ`. -/
theorem card_avoidsPattern_le_stanleyWilfLimit_pow_of_two_le_size {τ : PatternPerm}
    (hτ : 2 ≤ τ.size) (n : ℕ) :
    1 ≤ (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ) ∧
      (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ) ≤
        τ.stanleyWilfLimit ^ n := by
  refine ⟨by exact_mod_cast card_avoidsPattern_pos_of_two_le_size hτ n, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact card_avoidsPattern_le_stanleyWilfLimit_pow τ hn

/-- Wilf-equivalent patterns have identical Stanley–Wilf limits. -/
theorem IsWilfEquivalent.stanleyWilfLimit_eq {σ τ : PatternPerm} (h : σ.IsWilfEquivalent τ) :
    σ.stanleyWilfLimit = τ.stanleyWilfLimit := by
  have heq : ∀ n : ℕ, Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ} =
      Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} := fun n ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h n
  exact tendsto_nhds_unique (tendsto_card_avoidsPattern_rpow σ)
    ((tendsto_card_avoidsPattern_rpow τ).congr fun n ↦ by rw [heq n])

/-- Reversal preserves Wilf-equivalence: `τ.reverse` is Wilf-equivalent to `τ`. -/
theorem isWilfEquivalent_reverse (τ : PatternPerm) : τ.reverse.IsWilfEquivalent τ :=
  fun n ↦ by
    simpa only [← Equiv.Perm.avoidsFinset_def] using Equiv.Perm.card_avoidsFinset_reverse n τ

/-- Complement preserves Wilf-equivalence: `τ.complement` is Wilf-equivalent to `τ`. -/
theorem isWilfEquivalent_complement (τ : PatternPerm) : τ.complement.IsWilfEquivalent τ :=
  fun n ↦ by
    simpa only [← Equiv.Perm.avoidsFinset_def] using Equiv.Perm.card_avoidsFinset_complement n τ

/-- Reverse-complement preserves Wilf-equivalence: `τ.revComplement` is Wilf-equivalent to
`τ`. -/
theorem isWilfEquivalent_revComplement (τ : PatternPerm) : τ.revComplement.IsWilfEquivalent τ :=
  fun n ↦ by
    simpa only [← Equiv.Perm.avoidsFinset_def] using
      Equiv.Perm.card_avoidsFinset_revComplement n τ

/-- Inversion preserves Wilf-equivalence: `τ.inv` is Wilf-equivalent to `τ`. -/
theorem isWilfEquivalent_inv (τ : PatternPerm) : τ.inv.IsWilfEquivalent τ :=
  fun n ↦ by
    simpa only [← Equiv.Perm.avoidsFinset_def] using Equiv.Perm.card_avoidsFinset_inv n τ

/-- Reversal preserves the Stanley–Wilf limit. -/
@[simp, grind =] theorem stanleyWilfLimit_reverse (τ : PatternPerm) :
    τ.reverse.stanleyWilfLimit = τ.stanleyWilfLimit :=
  (isWilfEquivalent_reverse τ).stanleyWilfLimit_eq

/-- Complement preserves the Stanley–Wilf limit. -/
@[simp, grind =] theorem stanleyWilfLimit_complement (τ : PatternPerm) :
    τ.complement.stanleyWilfLimit = τ.stanleyWilfLimit :=
  (isWilfEquivalent_complement τ).stanleyWilfLimit_eq

/-- Reverse-complement preserves the Stanley–Wilf limit. -/
@[simp, grind =] theorem stanleyWilfLimit_revComplement (τ : PatternPerm) :
    τ.revComplement.stanleyWilfLimit = τ.stanleyWilfLimit :=
  (isWilfEquivalent_revComplement τ).stanleyWilfLimit_eq

/-- Inversion preserves the Stanley–Wilf limit. -/
@[simp, grind =] theorem stanleyWilfLimit_inv (τ : PatternPerm) :
    τ.inv.stanleyWilfLimit = τ.stanleyWilfLimit :=
  (isWilfEquivalent_inv τ).stanleyWilfLimit_eq

/-- Monotonicity of the Stanley–Wilf limit with respect to pattern containment `σ ≤ τ`. -/
theorem stanleyWilfLimit_mono {σ τ : PatternPerm} (h : σ ≤ τ) :
    σ.stanleyWilfLimit ≤ τ.stanleyWilfLimit := by
  refine le_of_tendsto_of_tendsto (tendsto_card_avoidsPattern_rpow σ)
    (tendsto_card_avoidsPattern_rpow τ) (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  have hcard : Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ} ≤
      Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} :=
    Fintype.card_le_of_injective (fun ω ↦ ⟨ω.val, ω.property.mono_right h⟩)
      (fun _ _ heq ↦ Subtype.ext (by simpa using congrArg Subtype.val heq))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) (by positivity)

/-- Upper-bound comparison for `stanleyWilfLimit`: if `|S_n(τ)| ≤ B ^ n` for all `n ≥ 1`
(with `0 ≤ B`), then `L(τ) ≤ B`. -/
theorem stanleyWilfLimit_le_of_card_le_pow {τ : PatternPerm} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n : ℕ, 1 ≤ n →
      (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ) ≤ B ^ n) :
    τ.stanleyWilfLimit ≤ B := by
  refine le_of_tendsto (tendsto_card_avoidsPattern_rpow τ)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ) ^ (1 / (n : ℝ))
      ≤ (B ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (h n hn) (by positivity)
    _ = B := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB, mul_one_div_cancel hn0, Real.rpow_one]

private lemma le_of_pow_le_poly_mul_pow {A L C : ℝ} {d : ℕ} (hA : 0 < A) (hL : 0 ≤ L) (hC : 0 < C)
    (h : ∀ q : ℕ, 1 ≤ q → A ^ q ≤ C * ((q : ℝ) + 1) ^ d * L ^ q) : A ≤ L := by
  by_contra! hlt
  let r : ℝ := L / A
  have hr0 : 0 ≤ r := div_nonneg hL hA.le
  have hr1 : r < 1 := (div_lt_one hA).mpr hlt
  have htend : Filter.Tendsto (fun q : ℕ ↦ C * (2 : ℝ) ^ d * ((q : ℝ) ^ d * r ^ q))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one d hr0 hr1).const_mul (C * (2 : ℝ) ^ d)
  obtain ⟨q, hlt1, hq1⟩ :=
    ((htend.eventually (gt_mem_nhds zero_lt_one)).and (Filter.eventually_ge_atTop 1)).exists
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hq_2 : (q : ℝ) + 1 ≤ 2 * q := by linarith
  have hstep : C * ((q : ℝ) + 1) ^ d * r ^ q < 1 := calc
    C * ((q : ℝ) + 1) ^ d * r ^ q ≤ C * (2 * (q : ℝ)) ^ d * r ^ q := by gcongr
      _ = C * (2 : ℝ) ^ d * ((q : ℝ) ^ d * r ^ q) := by rw [mul_pow]; ring
      _ < 1 := hlt1
  have hmul := mul_lt_mul_of_pos_right hstep (pow_pos hA q)
  rw [one_mul, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hA.ne'] at hmul
  exact hmul.not_ge (h q hq1)

/-- Polynomial-factor lower-bound comparison for `stanleyWilfLimit` along a step `m ≥ 1`: if
`A ^ (m * q) ≤ C * (q + 1) ^ d * |S_{m * q}(τ)|` for all `q ≥ 1` (with `0 < A`, `0 < C`), then
`A ≤ L(τ)`. -/
theorem le_stanleyWilfLimit_of_pow_le_poly_mul_card {τ : PatternPerm} {A C : ℝ} {d m : ℕ}
    (hA : 0 < A) (hC : 0 < C) (hm : 0 < m)
    (h : ∀ q : ℕ, 1 ≤ q →
      A ^ (m * q) ≤ C * ((q : ℝ) + 1) ^ d *
        (Fintype.card {ω : Equiv.Perm (Fin (m * q)) // ω.AvoidsPattern τ} : ℝ)) :
    A ≤ τ.stanleyWilfLimit := by
  have hpow : A ^ m ≤ τ.stanleyWilfLimit ^ m := by
    refine le_of_pow_le_poly_mul_pow (d := d) (pow_pos hA m)
      (pow_nonneg (stanleyWilfLimit_nonneg τ) m) hC fun q hq ↦ ?_
    have hcard := card_avoidsPattern_le_stanleyWilfLimit_pow τ (n := m * q) (by nlinarith)
    calc (A ^ m) ^ q = A ^ (m * q) := (pow_mul A m q).symm
      _ ≤ C * ((q : ℝ) + 1) ^ d *
            (Fintype.card {ω : Equiv.Perm (Fin (m * q)) // ω.AvoidsPattern τ} : ℝ) := h q hq
      _ ≤ C * ((q : ℝ) + 1) ^ d * τ.stanleyWilfLimit ^ (m * q) := by gcongr
      _ = C * ((q : ℝ) + 1) ^ d * (τ.stanleyWilfLimit ^ m) ^ q := by rw [pow_mul]
  exact le_of_pow_le_pow_left₀ hm.ne' (stanleyWilfLimit_nonneg τ) hpow

/-- Constant-factor lower-bound comparison for `stanleyWilfLimit` along a step `m ≥ 1`: if
`B ^ (m * q) ≤ C * |S_{m * q}(τ)|` for all `q ≥ 1` (with `0 ≤ B`, `0 < C`), then
`B ≤ L(τ)`. -/
theorem le_stanleyWilfLimit_of_pow_le_card_mul {τ : PatternPerm} {B C : ℝ} {m : ℕ}
    (hB : 0 ≤ B) (hC : 0 < C) (hm : 0 < m)
    (h : ∀ q : ℕ, 1 ≤ q →
      B ^ (m * q) ≤
        C * (Fintype.card {ω : Equiv.Perm (Fin (m * q)) // ω.AvoidsPattern τ} : ℝ)) :
    B ≤ τ.stanleyWilfLimit := by
  rcases hB.eq_or_lt with rfl | hBpos
  · exact stanleyWilfLimit_nonneg τ
  · refine le_stanleyWilfLimit_of_pow_le_poly_mul_card hBpos hC hm (d := 0) fun q hq ↦ ?_
    simpa only [pow_zero, mul_one] using h q hq

/-- Direct lower-bound comparison for `stanleyWilfLimit`: if `B ^ n ≤ |S_n(τ)|` for all `n ≥ 1`
(with `0 ≤ B`), then `B ≤ L(τ)`. -/
theorem le_stanleyWilfLimit_of_pow_le_card {τ : PatternPerm} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n : ℕ, 1 ≤ n →
      B ^ n ≤ (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} : ℝ)) :
    B ≤ τ.stanleyWilfLimit := by
  rcases hB.eq_or_lt with rfl | hBpos
  · exact stanleyWilfLimit_nonneg τ
  · exact le_of_pow_le_poly_mul_pow (d := 0) (C := 1) hBpos (stanleyWilfLimit_nonneg τ)
      zero_lt_one fun q hq ↦ by
        simpa using (h q hq).trans (card_avoidsPattern_le_stanleyWilfLimit_pow τ hq)

/-- The singleton pattern `1` has Stanley–Wilf limit `0`. -/
@[simp, grind =] theorem stanleyWilfLimit_perm1 : perm1.stanleyWilfLimit = 0 := by
  simp [stanleyWilfLimit]

private lemma avoidsPattern_perm12_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm12 ↔ StrictAnti ω := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · intro h i j hij; by_contra hle; rw [not_lt] at hle
    have hlt : ω i < ω j := lt_of_le_of_ne hle fun heq ↦ hij.ne (ω.injective heq)
    let g : Fin perm12.size → Fin n := fun t ↦ if t.val = 0 then i else j
    have hg : StrictMono g := fun a b hab ↦ by
      have hb_lt : b.val < 2 := b.isLt
      have : a.val < b.val := hab
      dsimp only [g]; split_ifs <;> first | exact hij | omega
    have hωg : StrictMono (fun t ↦ ω (g t)) := fun a b hab ↦ by
      have hb_lt : b.val < 2 := b.isLt
      have : a.val < b.val := hab
      dsimp only [g]; split_ifs <;> first | exact hlt | omega
    exact h ⟨OrderEmbedding.ofStrictMono g hg, fun a b ↦ hωg.lt_iff_lt⟩
  · rintro hanti ⟨e, hiso⟩
    have h01 : perm12.perm ⟨0, by decide⟩ < perm12.perm ⟨1, by decide⟩ := by decide
    exact (hanti (e.strictMono (by decide : (⟨0, by decide⟩ : Fin perm12.size) <
      ⟨1, by decide⟩))).asymm ((hiso ⟨0, by decide⟩ ⟨1, by decide⟩).mpr h01)

/-- The increasing length-`2` pattern `12` has Stanley–Wilf limit `1`. -/
@[simp, grind =] theorem stanleyWilfLimit_perm12 : perm12.stanleyWilfLimit = 1 := by
  refine le_antisymm (stanleyWilfLimit_le_of_card_le_pow zero_le_one fun n _ ↦ ?_)
    (one_le_stanleyWilfLimit_of_two_le_size (by decide))
  have hsub : Subsingleton {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern perm12} :=
    ⟨fun ω₁ ω₂ ↦ Subtype.ext (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦
      ((avoidsPattern_perm12_iff ω₁.val).mp ω₁.property).lt_iff_gt.trans
        ((avoidsPattern_perm12_iff ω₂.val).mp ω₂.property).lt_iff_gt.symm)⟩
  simpa using (Nat.cast_le (α := ℝ)).mpr (Fintype.card_le_one_iff_subsingleton.mpr hsub)

/-- The decreasing length-`2` pattern `21` has Stanley–Wilf limit `1`. -/
@[simp, grind =] theorem stanleyWilfLimit_perm21 : perm21.stanleyWilfLimit = 1 := by
  rw [← reverse_perm12, stanleyWilfLimit_reverse, stanleyWilfLimit_perm12]

end LimitAPI
end PatternPerm

/-! ### 2. The Simion–Schmidt bijection (`123` ↔ `132`) via dual Ferrers boards -/

namespace Equiv.Perm
section SimionSchmidt

/-- Cell `(i, y)` has a lower-left point of `ω : Perm (Fin n)` when `∃ t < i, ω t < y`. -/
def hasLowerLeftPoint {n : ℕ} (ω : Perm (Fin n)) (i y : Fin n) : Prop :=
  ∃ t : Fin n, t < i ∧ ω t < y

/-- Definitional characterization of `Equiv.Perm.hasLowerLeftPoint`. -/
theorem hasLowerLeftPoint_def {n : ℕ} (ω : Perm (Fin n)) (i y : Fin n) :
    ω.hasLowerLeftPoint i y ↔ ∃ t : Fin n, t < i ∧ ω t < y := Iff.rfl

/-- Simp characterization of `Equiv.Perm.hasLowerLeftPoint`. -/
@[simp, grind =] theorem hasLowerLeftPoint_iff {n : ℕ} (ω : Perm (Fin n)) (i y : Fin n) :
    ω.hasLowerLeftPoint i y ↔ ∃ t : Fin n, t < i ∧ ω t < y := Iff.rfl

/-- Computable decidability of `Equiv.Perm.hasLowerLeftPoint`. -/
instance instDecidableHasLowerLeftPoint {n : ℕ} (ω : Perm (Fin n)) (i y : Fin n) :
    Decidable (ω.hasLowerLeftPoint i y) :=
  inferInstanceAs (Decidable (∃ t : Fin n, t < i ∧ ω t < y))

private lemma mem_leftToRightMinima_iff_not_hasLowerLeftPoint {n : ℕ} (ω : Perm (Fin n))
    (j : Fin n) :
    j ∈ PaperLib.Equiv.Perm.leftToRightMinima ω ↔ ¬ ω.hasLowerLeftPoint j (ω j) := by
  rw [PaperLib.Equiv.Perm.mem_leftToRightMinima, hasLowerLeftPoint_iff, not_exists]
  refine forall_congr' fun t ↦ ⟨fun h ⟨htj, hω⟩ ↦ (h htj).asymm hω, fun h htj ↦ ?_⟩
  by_contra hle; rw [not_lt] at hle
  exact h ⟨htj, lt_of_le_of_ne hle fun heq ↦ htj.ne (ω.injective heq)⟩

private lemma exists_ltrMin_lowerLeftPoint {n : ℕ} (ω : Perm (Fin n)) {i y : Fin n}
    (h : ω.hasLowerLeftPoint i y) :
    ∃ t ∈ PaperLib.Equiv.Perm.leftToRightMinima ω, t < i ∧ ω t < y := by
  let W : Finset (Fin n) := Finset.univ.filter (fun t ↦ t < i ∧ ω t < y)
  have hW : W.Nonempty := by
    rcases h with ⟨t, hti, hty⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hty⟩⟩
  obtain ⟨t₀, ht₀W, hmin⟩ := Finset.exists_min_image W ω hW
  obtain ⟨ht₀i, ht₀y⟩ := (Finset.mem_filter.mp ht₀W).2
  refine ⟨t₀, PaperLib.Equiv.Perm.mem_leftToRightMinima.mpr fun s hs ↦ ?_, ht₀i, ht₀y⟩
  by_contra hle; rw [not_lt] at hle
  have hlt : ω s < ω t₀ := lt_of_le_of_ne hle fun heq ↦ hs.ne (ω.injective heq)
  exact hlt.not_ge (hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.trans ht₀i,
    hlt.trans ht₀y⟩))

private def dualBoard {n : ℕ} (ω : Perm (Fin n)) (a b : (Fin n)ᵒᵈ) : Prop :=
  ω.hasLowerLeftPoint (OrderDual.ofDual a) (OrderDual.ofDual b)

private lemma isFerrersBoard_dualBoard {n : ℕ} (ω : Perm (Fin n)) :
    IsFerrersBoard (dualBoard ω) := fun _ _ _ _ ha hb ⟨t, hti, hty⟩ ↦
  ⟨t, lt_of_lt_of_le hti ha, lt_of_lt_of_le hty hb⟩

private def activeDualDom {n : ℕ} (ω : Perm (Fin n)) : Finset (Fin n)ᵒᵈ :=
  ((PaperLib.Equiv.Perm.leftToRightMinima ω)ᶜ).map OrderDual.toDual.toEmbedding

private def activeDualCod {n : ℕ} (ω : Perm (Fin n)) : Finset (Fin n)ᵒᵈ :=
  (((PaperLib.Equiv.Perm.leftToRightMinima ω)ᶜ).image ω).map OrderDual.toDual.toEmbedding

private lemma mem_activeDualDom {n : ℕ} (ω : Perm (Fin n)) (a : (Fin n)ᵒᵈ) :
    a ∈ activeDualDom ω ↔ OrderDual.ofDual a ∉ PaperLib.Equiv.Perm.leftToRightMinima ω := by
  simp [activeDualDom]

private lemma mem_activeDualCod {n : ℕ} (ω : Perm (Fin n)) (b : (Fin n)ᵒᵈ) :
    b ∈ activeDualCod ω ↔
      ω.symm (OrderDual.ofDual b) ∉ PaperLib.Equiv.Perm.leftToRightMinima ω := by
  simp only [activeDualCod, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_image,
    Finset.mem_compl]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hb⟩ ↦ by simpa [← hb] using hx,
    fun hx ↦ ⟨OrderDual.ofDual b, ⟨ω.symm (OrderDual.ofDual b), hx, ω.apply_symm_apply _⟩, rfl⟩⟩

private def activeDualEquiv {n : ℕ} (ω : Perm (Fin n)) : activeDualDom ω ≃ activeDualCod ω where
  toFun x := ⟨OrderDual.toDual (ω (OrderDual.ofDual x.val)), (mem_activeDualCod ω _).mpr
    (by simpa using (mem_activeDualDom ω x.val).mp x.property)⟩
  invFun y := ⟨OrderDual.toDual (ω.symm (OrderDual.ofDual y.val)), (mem_activeDualDom ω _).mpr
    ((mem_activeDualCod ω y.val).mp y.property)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

private lemma isBoardTransversal_activeDualEquiv {n : ℕ} (ω : Perm (Fin n)) :
    IsBoardTransversal (dualBoard ω) (activeDualEquiv ω) := fun x ↦
  not_not.mp ((mem_leftToRightMinima_iff_not_hasLowerLeftPoint ω _).not.mp
    ((mem_activeDualDom ω x.val).mp x.property))

private def replaceNonMinima {n : ℕ} (ω : Perm (Fin n))
    (f : activeDualDom ω ≃ activeDualCod ω) : Perm (Fin n) where
  toFun x := if hx : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω then ω x
    else OrderDual.ofDual (f ⟨OrderDual.toDual x, (mem_activeDualDom ω _).mpr hx⟩).val
  invFun y := if hy : ω.symm y ∈ PaperLib.Equiv.Perm.leftToRightMinima ω then ω.symm y
    else OrderDual.ofDual (f.symm ⟨OrderDual.toDual y, (mem_activeDualCod ω _).mpr hy⟩).val
  left_inv x := by
    by_cases hx : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω
    · simp [hx]
    · have hfy := (mem_activeDualCod ω _).mp
        (f ⟨OrderDual.toDual x, (mem_activeDualDom ω _).mpr hx⟩).property
      simp [hx, hfy]
  right_inv y := by
    by_cases hy : ω.symm y ∈ PaperLib.Equiv.Perm.leftToRightMinima ω
    · simp [hy]
    · have hfx := (mem_activeDualDom ω _).mp
        (f.symm ⟨OrderDual.toDual y, (mem_activeDualCod ω _).mpr hy⟩).property
      simp [hy, hfx]

private lemma replaceNonMinima_apply_mem {n : ℕ} (ω : Perm (Fin n))
    (f : activeDualDom ω ≃ activeDualCod ω) {x : Fin n}
    (hx : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω) :
    replaceNonMinima ω f x = ω x := by
  change (if h : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω then ω x else _) = ω x
  simp [hx]

private lemma replaceNonMinima_apply_notMem {n : ℕ} (ω : Perm (Fin n))
    (f : activeDualDom ω ≃ activeDualCod ω) {x : Fin n}
    (hx : x ∉ PaperLib.Equiv.Perm.leftToRightMinima ω) :
    replaceNonMinima ω f x =
      OrderDual.ofDual (f ⟨OrderDual.toDual x, (mem_activeDualDom ω _).mpr hx⟩).val := by
  change (if h : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω then ω x else _) = _
  simp [hx]

private lemma hasLowerLeftPoint_replaceNonMinima {n : ℕ} {ω : Perm (Fin n)}
    {f : activeDualDom ω ≃ activeDualCod ω} (hf : IsBoardTransversal (dualBoard ω) f) :
    hasLowerLeftPoint (replaceNonMinima ω f) = hasLowerLeftPoint ω := by
  have hfwd : ∀ i y,
      ω.hasLowerLeftPoint i y → (replaceNonMinima ω f).hasLowerLeftPoint i y := by
    intro i y h; obtain ⟨t, ht_min, hti, hty⟩ := exists_ltrMin_lowerLeftPoint ω h
    exact ⟨t, hti, by rwa [replaceNonMinima_apply_mem ω f ht_min]⟩
  ext i y; refine ⟨fun h ↦ ?_, hfwd i y⟩
  obtain ⟨t, ht_min', hti, hty⟩ := exists_ltrMin_lowerLeftPoint (replaceNonMinima ω f) h
  have ht_min : t ∈ PaperLib.Equiv.Perm.leftToRightMinima ω := by
    by_contra ht_not
    have htr : ω.hasLowerLeftPoint t (replaceNonMinima ω f t) := by
      simpa [dualBoard, replaceNonMinima_apply_notMem ω f ht_not] using
        hf ⟨OrderDual.toDual t, (mem_activeDualDom ω _).mpr ht_not⟩
    exact ((mem_leftToRightMinima_iff_not_hasLowerLeftPoint _ t).mp ht_min') (hfwd t _ htr)
  exact ⟨t, hti, by rwa [replaceNonMinima_apply_mem ω f ht_min] at hty⟩

private lemma leftToRightMinima_replaceNonMinima {n : ℕ} {ω : Perm (Fin n)}
    {f : activeDualDom ω ≃ activeDualCod ω} (hf : IsBoardTransversal (dualBoard ω) f) :
    PaperLib.Equiv.Perm.leftToRightMinima (replaceNonMinima ω f) =
      PaperLib.Equiv.Perm.leftToRightMinima ω := by
  ext i
  rw [mem_leftToRightMinima_iff_not_hasLowerLeftPoint, hasLowerLeftPoint_replaceNonMinima hf]
  by_cases hi : i ∈ PaperLib.Equiv.Perm.leftToRightMinima ω
  · simp only [replaceNonMinima_apply_mem ω f hi, hi, iff_true]
    exact (mem_leftToRightMinima_iff_not_hasLowerLeftPoint ω i).mp hi
  · simp only [replaceNonMinima_apply_notMem ω f hi, hi, iff_false, not_not]
    exact hf ⟨OrderDual.toDual i, (mem_activeDualDom ω _).mpr hi⟩

private lemma avoidsPattern_perm123_replaceNonMinima_iff {n : ℕ} {ω : Perm (Fin n)}
    {f : activeDualDom ω ≃ activeDualCod ω} (hf : IsBoardTransversal (dualBoard ω) f) :
    (replaceNonMinima ω f).AvoidsPattern PatternPerm.perm123 ↔ Avoids12Transversal f := by
  let ω' := replaceNonMinima ω f
  have hmin_eq :
      PaperLib.Equiv.Perm.leftToRightMinima ω' = PaperLib.Equiv.Perm.leftToRightMinima ω :=
    leftToRightMinima_replaceNonMinima hf
  rw [avoidsPattern_perm123_iff, avoids12Transversal_def]; constructor
  · intro hav x y hxy
    let j : Fin n := OrderDual.ofDual x.val; let i : Fin n := OrderDual.ofDual y.val
    have hij : i < j := hxy
    have hi_not : i ∉ PaperLib.Equiv.Perm.leftToRightMinima ω' := by
      rw [hmin_eq]; exact (mem_activeDualDom ω y.val).mp y.property
    obtain ⟨t, hti, hωti⟩ :=
      not_not.mp ((mem_leftToRightMinima_iff_not_hasLowerLeftPoint ω' i).not.mp hi_not)
    have hnlt : ¬ ω' i < ω' j := fun hij_val ↦ hav t i j hti hij ⟨hωti, hij_val⟩
    have hgt : ω' j < ω' i :=
      lt_of_le_of_ne (not_lt.mp hnlt) fun heq ↦ hij.ne (ω'.injective heq.symm)
    change OrderDual.ofDual (f x).val < OrderDual.ofDual (f y).val
    simpa [ω', i, j,
      replaceNonMinima_apply_notMem ω f ((mem_activeDualDom ω y.val).mp y.property),
      replaceNonMinima_apply_notMem ω f ((mem_activeDualDom ω x.val).mp x.property)] using hgt
  · rintro hf12 a b c hab hbc ⟨hωab, hωbc⟩
    have hb : b ∉ PaperLib.Equiv.Perm.leftToRightMinima ω := by
      rw [← hmin_eq, mem_leftToRightMinima_iff_not_hasLowerLeftPoint, not_not]
      exact ⟨a, hab, hωab⟩
    have hc : c ∉ PaperLib.Equiv.Perm.leftToRightMinima ω := by
      rw [← hmin_eq, mem_leftToRightMinima_iff_not_hasLowerLeftPoint, not_not]
      exact ⟨a, hab.trans hbc, hωab.trans hωbc⟩
    have hlt := hf12 ⟨OrderDual.toDual c, (mem_activeDualDom ω _).mpr hc⟩
      ⟨OrderDual.toDual b, (mem_activeDualDom ω _).mpr hb⟩ hbc
    have hgt : ω' c < ω' b := by
      simpa [ω', replaceNonMinima_apply_notMem ω f hb, replaceNonMinima_apply_notMem ω f hc]
        using (Subtype.coe_lt_coe.mpr hlt :
          (f ⟨OrderDual.toDual b, _⟩).val < (f ⟨OrderDual.toDual c, _⟩).val)
    exact hgt.asymm hωbc

private lemma avoidsPattern_perm132_replaceNonMinima_iff {n : ℕ} {ω : Perm (Fin n)}
    {f : activeDualDom ω ≃ activeDualCod ω} (hf : IsBoardTransversal (dualBoard ω) f) :
    (replaceNonMinima ω f).AvoidsPattern PatternPerm.perm132 ↔
      Avoids21InBoard (dualBoard ω) f := by
  let ω' := replaceNonMinima ω f
  have hmin_eq :
      PaperLib.Equiv.Perm.leftToRightMinima ω' = PaperLib.Equiv.Perm.leftToRightMinima ω :=
    leftToRightMinima_replaceNonMinima hf
  have hll_eq : ω'.hasLowerLeftPoint = ω.hasLowerLeftPoint :=
    hasLowerLeftPoint_replaceNonMinima hf
  rw [avoidsPattern_perm132_iff, avoids21InBoard_def]; constructor
  · rintro hav x y hxy hfy ⟨t, htb, hωt⟩
    let c : Fin n := OrderDual.ofDual x.val; let b : Fin n := OrderDual.ofDual y.val
    have hbc : b < c := hxy
    have hb : b ∉ PaperLib.Equiv.Perm.leftToRightMinima ω :=
      (mem_activeDualDom ω y.val).mp y.property
    have hc : c ∉ PaperLib.Equiv.Perm.leftToRightMinima ω :=
      (mem_activeDualDom ω x.val).mp x.property
    have hcb_val : ω' c < ω' b := by
      simpa [ω', b, c, replaceNonMinima_apply_notMem ω f hb, replaceNonMinima_apply_notMem ω f hc]
        using (Subtype.coe_lt_coe.mpr hfy : (f y).val < (f x).val)
    have hll' : ω'.hasLowerLeftPoint b (ω' c) := by
      rw [hll_eq]; simpa [ω', b, c, replaceNonMinima_apply_notMem ω f hc] using ⟨t, htb, hωt⟩
    obtain ⟨a, hab, hωac⟩ := hll'
    exact hav a b c hab hbc ⟨hωac, hcb_val⟩
  · rintro hf21 a b c hab hbc ⟨hωac, hωcb⟩
    have hb : b ∉ PaperLib.Equiv.Perm.leftToRightMinima ω := by
      rw [← hmin_eq, mem_leftToRightMinima_iff_not_hasLowerLeftPoint, not_not]
      exact ⟨a, hab, hωac.trans hωcb⟩
    have hc : c ∉ PaperLib.Equiv.Perm.leftToRightMinima ω := by
      rw [← hmin_eq, mem_leftToRightMinima_iff_not_hasLowerLeftPoint, not_not]
      exact ⟨a, hab.trans hbc, hωac⟩
    let x : activeDualDom ω := ⟨OrderDual.toDual c, (mem_activeDualDom ω _).mpr hc⟩
    let y : activeDualDom ω := ⟨OrderDual.toDual b, (mem_activeDualDom ω _).mpr hb⟩
    have hfy : f y < f x := Subtype.coe_lt_coe.mp (by
      simpa [ω', x, y, replaceNonMinima_apply_notMem ω f hb, replaceNonMinima_apply_notMem ω f hc]
        using hωcb)
    refine hf21 x y hbc hfy ?_
    change ω.hasLowerLeftPoint b (OrderDual.ofDual (f x).val)
    rw [← hll_eq, ← replaceNonMinima_apply_notMem ω f hc]; exact ⟨a, hab, hωac⟩

private lemma replaceNonMinima_activeDualEquiv {n : ℕ} (ω : Perm (Fin n)) :
    replaceNonMinima ω (activeDualEquiv ω) = ω := by
  ext x; by_cases hx : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω
  · rw [replaceNonMinima_apply_mem ω _ hx]
  · rw [replaceNonMinima_apply_notMem ω _ hx]; rfl

private lemma activeDualCod_replaceNonMinima {n : ℕ} {ω : Perm (Fin n)}
    {f : activeDualDom ω ≃ activeDualCod ω} (hf : IsBoardTransversal (dualBoard ω) f) :
    activeDualCod (replaceNonMinima ω f) = activeDualCod ω := by
  ext b; rw [mem_activeDualCod, mem_activeDualCod, leftToRightMinima_replaceNonMinima hf]
  constructor
  · intro hnot hmem; have happ := replaceNonMinima_apply_mem ω f hmem
    have heq :
        (replaceNonMinima ω f).symm (OrderDual.ofDual b) = ω.symm (OrderDual.ofDual b) :=
      (replaceNonMinima ω f).injective (by simp [happ])
    exact hnot (heq ▸ hmem)
  · intro hnot hmem; have happ := replaceNonMinima_apply_mem ω f hmem
    have heq :
        ω.symm (OrderDual.ofDual b) = (replaceNonMinima ω f).symm (OrderDual.ofDual b) :=
      ω.injective (by simp [← happ])
    exact hnot (heq ▸ hmem)

private def castDualEquiv {n : ℕ} {ω₁ ω₂ : Perm (Fin n)}
    (hdom : activeDualDom ω₁ = activeDualDom ω₂) (hcod : activeDualCod ω₁ = activeDualCod ω₂)
    (f : activeDualDom ω₁ ≃ activeDualCod ω₁) : activeDualDom ω₂ ≃ activeDualCod ω₂ where
  toFun x := ⟨(f ⟨x.val, by rw [hdom]; exact x.property⟩).val,
    by rw [← hcod]; exact (f _).property⟩
  invFun y := ⟨(f.symm ⟨y.val, by rw [hcod]; exact y.property⟩).val,
    by rw [← hdom]; exact (f.symm _).property⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

private lemma replaceNonMinima_castDualEquiv {n : ℕ} {ω₁ ω₂ : Perm (Fin n)}
    (hmin :
      PaperLib.Equiv.Perm.leftToRightMinima ω₁ = PaperLib.Equiv.Perm.leftToRightMinima ω₂)
    (heq_min : ∀ x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω₁, ω₁ x = ω₂ x)
    (hcod : activeDualCod ω₁ = activeDualCod ω₂)
    (f : activeDualDom ω₁ ≃ activeDualCod ω₁) :
    replaceNonMinima ω₁ f =
      replaceNonMinima ω₂ (castDualEquiv (by simp [activeDualDom, hmin]) hcod f) := by
  ext x; by_cases hx : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω₁
  · have hx₂ : x ∈ PaperLib.Equiv.Perm.leftToRightMinima ω₂ := by rwa [← hmin]
    rw [replaceNonMinima_apply_mem ω₁ f hx, replaceNonMinima_apply_mem ω₂ _ hx₂, heq_min x hx]
  · have hx₂ : x ∉ PaperLib.Equiv.Perm.leftToRightMinima ω₂ := by rwa [← hmin]
    rw [replaceNonMinima_apply_notMem ω₁ f hx, replaceNonMinima_apply_notMem ω₂ _ hx₂]; rfl

private lemma isBoardTransversal_castDualEquiv {n : ℕ} {ω₁ ω₂ : Perm (Fin n)}
    (hdom : activeDualDom ω₁ = activeDualDom ω₂) (hcod : activeDualCod ω₁ = activeDualCod ω₂)
    (hboard : dualBoard ω₁ = dualBoard ω₂) {f : activeDualDom ω₁ ≃ activeDualCod ω₁}
    (hf : IsBoardTransversal (dualBoard ω₁) f) :
    IsBoardTransversal (dualBoard ω₂) (castDualEquiv hdom hcod f) := fun x ↦ by
  change dualBoard ω₂ x.val (f ⟨x.val, _⟩).val; rw [← hboard]
  exact hf ⟨x.val, by rw [hdom]; exact x.property⟩

private lemma avoids12Transversal_castDualEquiv {n : ℕ} {ω₁ ω₂ : Perm (Fin n)}
    (hdom : activeDualDom ω₁ = activeDualDom ω₂) (hcod : activeDualCod ω₁ = activeDualCod ω₂)
    {f : activeDualDom ω₁ ≃ activeDualCod ω₁} (hf : Avoids12Transversal f) :
    Avoids12Transversal (castDualEquiv hdom hcod f) := fun x y hxy ↦
  hf ⟨x.val, by rw [hdom]; exact x.property⟩ ⟨y.val, by rw [hdom]; exact y.property⟩ hxy

private lemma avoids21InBoard_castDualEquiv {n : ℕ} {ω₁ ω₂ : Perm (Fin n)}
    (hdom : activeDualDom ω₁ = activeDualDom ω₂) (hcod : activeDualCod ω₁ = activeDualCod ω₂)
    (hboard : dualBoard ω₁ = dualBoard ω₂) {f : activeDualDom ω₁ ≃ activeDualCod ω₁}
    (hf : Avoids21InBoard (dualBoard ω₁) f) :
    Avoids21InBoard (dualBoard ω₂) (castDualEquiv hdom hcod f) := fun x y hxy hfy ↦ by
  change ¬ dualBoard ω₂ y.val (f ⟨x.val, _⟩).val; rw [← hboard]
  exact hf ⟨x.val, by rw [hdom]; exact x.property⟩ ⟨y.val, by rw [hdom]; exact y.property⟩ hxy hfy

private noncomputable def mapTo132 {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  replaceNonMinima ω (uniqueAvoids21InBoard (isFerrersBoard_dualBoard ω)
    ⟨activeDualEquiv ω, isBoardTransversal_activeDualEquiv ω⟩)

private noncomputable def mapTo123 {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  replaceNonMinima ω (uniqueAvoids12Transversal (isFerrersBoard_dualBoard ω)
    ⟨activeDualEquiv ω, isBoardTransversal_activeDualEquiv ω⟩)

/-- **Simion–Schmidt bijection**: explicit bijection between `123`-avoiding and `132`-avoiding
permutations of `Fin n` fixing all left-to-right minima in both position and value. -/
noncomputable def avoids123Equiv132 (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132} where
  toFun ω := ⟨mapTo132 ω.val, (avoidsPattern_perm132_replaceNonMinima_iff
    (isBoardTransversal_uniqueAvoids21InBoard (isFerrersBoard_dualBoard ω.val)
      ⟨activeDualEquiv ω.val, isBoardTransversal_activeDualEquiv ω.val⟩)).mpr
    (avoids21InBoard_uniqueAvoids21InBoard (isFerrersBoard_dualBoard ω.val)
      ⟨activeDualEquiv ω.val, isBoardTransversal_activeDualEquiv ω.val⟩)⟩
  invFun ω := ⟨mapTo123 ω.val, (avoidsPattern_perm123_replaceNonMinima_iff
    (isBoardTransversal_uniqueAvoids12Transversal (isFerrersBoard_dualBoard ω.val)
      ⟨activeDualEquiv ω.val, isBoardTransversal_activeDualEquiv ω.val⟩)).mpr
    (avoids12Transversal_uniqueAvoids12Transversal (isFerrersBoard_dualBoard ω.val)
      ⟨activeDualEquiv ω.val, isBoardTransversal_activeDualEquiv ω.val⟩)⟩
  left_inv ω := Subtype.ext (by
    let hF := isFerrersBoard_dualBoard ω.val
    let hg : ∃ g, IsBoardTransversal (dualBoard ω.val) g :=
      ⟨activeDualEquiv ω.val, isBoardTransversal_activeDualEquiv ω.val⟩
    have hf21_tr := isBoardTransversal_uniqueAvoids21InBoard hF hg
    let ω' := mapTo132 ω.val
    have hmin :
        PaperLib.Equiv.Perm.leftToRightMinima ω' = PaperLib.Equiv.Perm.leftToRightMinima ω.val :=
      leftToRightMinima_replaceNonMinima hf21_tr
    have hdom : activeDualDom ω' = activeDualDom ω.val := by simp [activeDualDom, hmin]
    have hcod : activeDualCod ω' = activeDualCod ω.val := activeDualCod_replaceNonMinima hf21_tr
    have hboard : dualBoard ω' = dualBoard ω.val := by
      funext a b; exact congrFun (congrFun (hasLowerLeftPoint_replaceNonMinima hf21_tr) _) _
    let hF' := isFerrersBoard_dualBoard ω'
    let hg' : ∃ g, IsBoardTransversal (dualBoard ω') g :=
      ⟨activeDualEquiv ω', isBoardTransversal_activeDualEquiv ω'⟩
    let f12' := uniqueAvoids12Transversal hF' hg'
    let cEq := castDualEquiv hdom hcod f12'
    have hc_tr := isBoardTransversal_castDualEquiv hdom hcod hboard
      (isBoardTransversal_uniqueAvoids12Transversal hF' hg')
    have hc_av := avoids12Transversal_castDualEquiv hdom hcod
      (avoids12Transversal_uniqueAvoids12Transversal hF' hg')
    have hw_av : Avoids12Transversal (activeDualEquiv ω.val) :=
      (avoidsPattern_perm123_replaceNonMinima_iff (isBoardTransversal_activeDualEquiv ω.val)).mp
        (by rw [replaceNonMinima_activeDualEquiv]; exact ω.property)
    have heq_f : cEq = activeDualEquiv ω.val :=
      (eq_uniqueAvoids12Transversal hF hg hc_tr hc_av).trans
        (eq_uniqueAvoids12Transversal hF hg (isBoardTransversal_activeDualEquiv ω.val) hw_av).symm
    exact (replaceNonMinima_castDualEquiv hmin
      (fun x hx ↦ replaceNonMinima_apply_mem ω.val _ (by rwa [← hmin])) hcod f12').trans
        ((congrArg (replaceNonMinima ω.val) heq_f).trans (replaceNonMinima_activeDualEquiv ω.val)))
  right_inv ω := Subtype.ext (by
    let hF := isFerrersBoard_dualBoard ω.val
    let hg : ∃ g, IsBoardTransversal (dualBoard ω.val) g :=
      ⟨activeDualEquiv ω.val, isBoardTransversal_activeDualEquiv ω.val⟩
    have hf12_tr := isBoardTransversal_uniqueAvoids12Transversal hF hg
    let ω' := mapTo123 ω.val
    have hmin :
        PaperLib.Equiv.Perm.leftToRightMinima ω' = PaperLib.Equiv.Perm.leftToRightMinima ω.val :=
      leftToRightMinima_replaceNonMinima hf12_tr
    have hdom : activeDualDom ω' = activeDualDom ω.val := by simp [activeDualDom, hmin]
    have hcod : activeDualCod ω' = activeDualCod ω.val := activeDualCod_replaceNonMinima hf12_tr
    have hboard : dualBoard ω' = dualBoard ω.val := by
      funext a b; exact congrFun (congrFun (hasLowerLeftPoint_replaceNonMinima hf12_tr) _) _
    let hF' := isFerrersBoard_dualBoard ω'
    let hg' : ∃ g, IsBoardTransversal (dualBoard ω') g :=
      ⟨activeDualEquiv ω', isBoardTransversal_activeDualEquiv ω'⟩
    let f21' := uniqueAvoids21InBoard hF' hg'
    let cEq := castDualEquiv hdom hcod f21'
    have hc_tr := isBoardTransversal_castDualEquiv hdom hcod hboard
      (isBoardTransversal_uniqueAvoids21InBoard hF' hg')
    have hc_av := avoids21InBoard_castDualEquiv hdom hcod hboard
      (avoids21InBoard_uniqueAvoids21InBoard hF' hg')
    have hw_av : Avoids21InBoard (dualBoard ω.val) (activeDualEquiv ω.val) :=
      (avoidsPattern_perm132_replaceNonMinima_iff (isBoardTransversal_activeDualEquiv ω.val)).mp
        (by rw [replaceNonMinima_activeDualEquiv]; exact ω.property)
    have heq_f : cEq = activeDualEquiv ω.val :=
      (eq_uniqueAvoids21InBoard hF hg hc_tr hc_av).trans
        (eq_uniqueAvoids21InBoard hF hg (isBoardTransversal_activeDualEquiv ω.val) hw_av).symm
    exact (replaceNonMinima_castDualEquiv hmin
      (fun x hx ↦ replaceNonMinima_apply_mem ω.val _ (by rwa [← hmin])) hcod f21').trans
        ((congrArg (replaceNonMinima ω.val) heq_f).trans (replaceNonMinima_activeDualEquiv ω.val)))

/-- `avoids123Equiv132` preserves the finset of left-to-right minima. -/
@[simp] theorem leftToRightMinima_avoids123Equiv132 {n : ℕ}
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123}) :
    PaperLib.Equiv.Perm.leftToRightMinima (avoids123Equiv132 n ω).val =
      PaperLib.Equiv.Perm.leftToRightMinima ω.val :=
  leftToRightMinima_replaceNonMinima (isBoardTransversal_uniqueAvoids21InBoard
    (isFerrersBoard_dualBoard ω.val)
    ⟨activeDualEquiv ω.val, isBoardTransversal_activeDualEquiv ω.val⟩)

/-- `avoids123Equiv132` fixes the value of `ω` at every left-to-right minimum. -/
theorem avoids123Equiv132_apply_of_mem_leftToRightMinima {n : ℕ}
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123})
    {i : Fin n} (hi : i ∈ PaperLib.Equiv.Perm.leftToRightMinima ω.val) :
    (avoids123Equiv132 n ω).val i = ω.val i := replaceNonMinima_apply_mem ω.val _ hi

end SimionSchmidt
end Equiv.Perm

namespace PatternPerm

/-- `123` and `132` are statistic-Wilf-equivalent with respect to
`PaperLib.Equiv.Perm.leftToRightMinima`. -/
theorem isStatWilfEquivalent_leftToRightMinima_perm123_perm132 :
    IsStatWilfEquivalent (fun _ ω ↦ PaperLib.Equiv.Perm.leftToRightMinima ω)
      perm123 perm132 :=
  isStatWilfEquivalent_of_equiv Equiv.Perm.avoids123Equiv132
    fun _ ω ↦ Equiv.Perm.leftToRightMinima_avoids123Equiv132 ω

/-- `123` and `132` are Wilf-equivalent (Simion–Schmidt). -/
theorem isWilfEquivalent_perm123_perm132 : perm123.IsWilfEquivalent perm132 :=
  isWilfEquivalent_of_equiv Equiv.Perm.avoids123Equiv132

/-! ### 3. Catalan enumeration of length-`3` pattern avoidance and `L(τ) = 4` -/

section CatalanThree

private lemma card_avoidsPattern_perm231 (n : ℕ) :
    Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern perm231} = catalan n := by
  rw [Fintype.card_subtype, ← Equiv.Perm.avoidsFinset_def]
  exact Equiv.Perm.card_avoidsFinset_perm231 n

private lemma isWilfEquivalent_perm231_of_size_eq_three {τ : PatternPerm} (hτ : τ.size = 3) :
    τ.IsWilfEquivalent perm231 := by
  have h132 : perm132.IsWilfEquivalent perm231 := by
    rw [← reverse_perm231]; exact isWilfEquivalent_reverse perm231
  have h123 : perm123.IsWilfEquivalent perm231 := isWilfEquivalent_perm123_perm132.trans h132
  rcases eq_of_size_eq_three hτ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h123
  · exact h132
  · rw [← complement_perm231]; exact isWilfEquivalent_complement perm231
  · exact IsWilfEquivalent.refl _
  · rw [← complement_perm132]; exact (isWilfEquivalent_complement perm132).trans h132
  · rw [← reverse_perm123]; exact (isWilfEquivalent_reverse perm123).trans h123

/-- **Knuth–Simion–Schmidt theorem**: for every pattern `τ` of size `3` and every `n : ℕ`,
`|S_n(τ)| = catalan n`. -/
theorem card_avoidsPattern_eq_catalan {τ : PatternPerm} (hτ : τ.size = 3) (n : ℕ) :
    Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} = catalan n := by
  have hw := isWilfEquivalent_perm231_of_size_eq_three hτ n
  rw [← Fintype.card_subtype, ← Fintype.card_subtype] at hw
  exact hw.trans (card_avoidsPattern_perm231 n)

/-- Every pattern `τ` of size `3` has Stanley–Wilf limit `L(τ) = 4`. -/
theorem stanleyWilfLimit_eq_four_of_size_eq_three {τ : PatternPerm} (hτ : τ.size = 3) :
    τ.stanleyWilfLimit = 4 := by
  refine le_antisymm (stanleyWilfLimit_le_of_card_le_pow (by positivity) fun n _ ↦ ?_)
    (le_stanleyWilfLimit_of_pow_le_poly_mul_card (d := 2) (m := 1) (C := 2)
      (by positivity) (by positivity) one_pos fun q _ ↦ ?_)
  · rw [card_avoidsPattern_eq_catalan hτ n]; norm_cast
    have hcb : catalan n ≤ n.centralBinom := by
      rw [← succ_mul_catalan_eq_centralBinom]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    have hsum : n.centralBinom ≤ 4 ^ n := calc
      n.centralBinom = (2 * n).choose n := rfl
      _ ≤ ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
      _ = 4 ^ n := by rw [pow_mul]; norm_num
    exact hcb.trans hsum
  · rw [one_mul, card_avoidsPattern_eq_catalan hτ q]
    have hpow_nat : 4 ^ q ≤ 2 * (q + 1) ^ 2 * catalan q := calc
      4 ^ q = 2 ^ (2 * q) := by rw [pow_mul]; norm_num
      _ = ∑ i ∈ Finset.range (2 * q + 1), (2 * q).choose i := (Nat.sum_range_choose (2 * q)).symm
      _ ≤ ∑ _i ∈ Finset.range (2 * q + 1), q.centralBinom :=
          Finset.sum_le_sum fun i _ ↦ Nat.choose_le_centralBinom i q
      _ = (2 * q + 1) * ((q + 1) * catalan q) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, succ_mul_catalan_eq_centralBinom]
      _ ≤ 2 * (q + 1) ^ 2 * catalan q := by nlinarith
    exact_mod_cast hpow_nat

/-- Every pattern `τ` of size `≥ 3` has Stanley–Wilf limit `4 ≤ L(τ)`. -/
theorem four_le_stanleyWilfLimit_of_three_le_size {τ : PatternPerm} (hτ : 3 ≤ τ.size) :
    4 ≤ τ.stanleyWilfLimit := by
  have hinj : Function.Injective (fun i : Fin 3 ↦ τ.perm ⟨i.val, by omega⟩) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (τ.perm.injective h))
  let σ : PatternPerm := ofTuple (by decide : 0 < 3) (fun i ↦ τ.perm ⟨i.val, by omega⟩) hinj
  have hσ3 : σ.size = 3 := rfl
  have hle : σ ≤ τ := ⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by omega⟩) (fun _ _ h ↦ h),
    fun i j ↦ (isOrderIsomorphic_ofTuple (by decide : 0 < 3) _ hinj i j).symm⟩
  rw [← stanleyWilfLimit_eq_four_of_size_eq_three hσ3]; exact stanleyWilfLimit_mono hle

end CatalanThree

/-! ### 4. Non-vacuity and concrete evaluation witnesses -/

/-- Concrete witnesses evaluating `stanleyWilfLimit` on lengths `1`, `2`, and `3` (`0`, `1`, `4`),
verifying Catalan avoidance at `n = 3`, and witnessing preservation of
`PaperLib.Equiv.Perm.leftToRightMinima` by `Equiv.Perm.avoids123Equiv132` on
`Fin.revPerm : Equiv.Perm (Fin 3)`. -/
theorem stanleyWilf_witnesses :
    perm1.stanleyWilfLimit = 0 ∧
    perm12.stanleyWilfLimit = 1 ∧
    perm21.stanleyWilfLimit = 1 ∧
    perm132.stanleyWilfLimit = 4 ∧
    perm213.stanleyWilfLimit = 4 ∧
    Fintype.card {ω : Equiv.Perm (Fin 3) // ω.AvoidsPattern perm132} = 5 ∧
    PaperLib.Equiv.Perm.leftToRightMinima
        (Equiv.Perm.avoids123Equiv132 3 ⟨Fin.revPerm, by decide⟩).val =
      PaperLib.Equiv.Perm.leftToRightMinima (Fin.revPerm : Equiv.Perm (Fin 3)) := by
  refine ⟨stanleyWilfLimit_perm1, stanleyWilfLimit_perm12, stanleyWilfLimit_perm21,
    stanleyWilfLimit_eq_four_of_size_eq_three rfl,
    stanleyWilfLimit_eq_four_of_size_eq_three rfl, ?_,
    Equiv.Perm.leftToRightMinima_avoids123Equiv132 _⟩
  rw [card_avoidsPattern_eq_catalan (hτ := rfl) 3, catalan_three]

end PatternPerm
