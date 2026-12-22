module

public import PaperLib.NumberTheory.Denumerant.Basic
public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.RingTheory.PowerSeries.Expand

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Sylvester's Denumerant: Generating Series, Laurent Extraction, and Complex Residue Formula

This module extends the canonical Sylvester denumerant `Nat.denumerant` and generating series
`Nat.denumerantSeries` (`PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius`) with:

- equivalences bridging `Nat.denumerant` to `Nat.linearDenumerant`,
  `Finset.weightedFinsuppAntidiag`, and bounded finite-box filter counts;
- unit-weight weak composition evaluations (`Nat.denumerant_const_one`), deletion recurrences
  (`Nat.denumerant_option_add`, `Nat.denumerant_option_of_lt`), and `Option` generating-series
  identities;
- formal Laurent series constant-term and residue extraction in $R\llparenthesis X \rrparenthesis$;
- complex analyticity of $\prod_{i \in \iota} (1 - z^{a_i})^{-1}$ at $z = 0$, identification of
  its Taylor series at $0$ with `Nat.denumerantSeries ℂ a`, and the residue formula
  $\mathrm{Res}_{z = 0} \bigl(z^{-n - 1} / \prod_{i \in \iota} (1 - z^{a_i})\bigr)
  = \mathrm{denumerant}\ a\ n$.

## Main declarations

- `Nat.denumerant_eq_linearDenumerant`, `Nat.denumerantWeightedEquiv`,
  `Nat.denumerant_pnat_eq_card_weightedFinsuppAntidiag`, `Nat.denumerant_eq_card_filter`:
  canonical bridges between `Nat.denumerant`, `Nat.linearDenumerant`, and
  `Finset.weightedFinsuppAntidiag`.
- `Nat.denumerant_congr`, `Nat.denumerant_empty`, `Nat.denumerant_unique`,
  `Nat.denumerant_unique_natCast`, `Nat.denumerant_const_one`, `Nat.denumerant_fin_succ_const_one`,
  `Nat.denumerant_option_add`, `Nat.denumerant_option_of_lt`, `Nat.denumerant_two_three_six`,
  `Nat.denumerant_two_three_one`: base cases, weak compositions, deletion recurrence, and concrete
  evaluations.
- `Nat.constantCoeff_denumerantSeries`, `Nat.map_denumerantSeries`,
  `Nat.denumerantSeries_pnat_eq_prod_expand`, `Nat.denumerantSeries_mul_prod`,
  `Nat.isUnit_denumerantSeries`, `Nat.denumerantSeries_option_mul_one_sub`: generating series
  structure and `Expand` factorization.
- `Nat.coeff_zero_single_mul_denumerantSeries`,
  `Nat.coeff_zero_single_neg_mul_denumerantSeries`,
  `Nat.coeff_zero_single_pos_mul_denumerantSeries`,
  `Nat.coeff_zero_single_sub_mul_denumerantSeries`, `Nat.coe_denumerantSeries_eq_inv_prod`,
  `Nat.coeff_neg_one_single_div_prod_one_sub`: formal Laurent constant-term and residue extraction.
- `Nat.analyticAt_inv_prod_one_sub_pow_zero`, `Nat.taylorSeries_inv_prod_one_sub_pow_zero`,
  `Nat.iteratedDeriv_inv_prod_one_sub_pow_zero`, `Nat.residue_zpow_div_prod_one_sub_zero`,
  `Nat.residue_zpow_div_prod_one_sub_zero_of_nonneg`,
  `Nat.residue_zpow_sub_one_div_prod_one_sub_zero`,
  `Nat.residue_natCast_sub_one_zpow_div_prod_one_sub_zero`: complex analytic Taylor bridge and
  residue extraction at `0`.

## References

* Feihu Liu, Guoce Xin, Chen Zhang, *Three Simple Reduction Formulas for the Denumerant
  Functions*, arXiv:2404.13989 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Finset LaurentSeries PowerSeries

namespace Nat

/-! ### Bridges and base cases -/

section BridgesAndBasic

/-- On `Fin k`, `Nat.denumerant` coincides definitionally with `Nat.linearDenumerant`. -/
theorem denumerant_eq_linearDenumerant {k : ℕ} (a : Fin k → ℕ) (n : ℤ) :
    Nat.denumerant a n = Nat.linearDenumerant a n :=
  rfl

/-- Equivalence between `Finset.univ.weightedFinsuppAntidiag a n` and the solution set
`Nat.coinRepSet (fun i ↦ (a i : ℕ)) (n : ℤ)` for positive weights `a : ι → ℕ+`. -/
noncomputable def denumerantWeightedEquiv {ι : Type*} [Fintype ι] (a : ι → ℕ+) (n : ℕ) :
    (Finset.univ.weightedFinsuppAntidiag a n) ≃
      Nat.coinRepSet (fun i ↦ (a i : ℕ)) (n : ℤ) where
  toFun l := ⟨fun i ↦ l.val i, by
    rw [Nat.mem_coinRepSet_iff]
    exact_mod_cast (Finset.mem_weightedFinsuppAntidiag.1 l.property).2⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm x.val,
    Finset.mem_weightedFinsuppAntidiag.2 ⟨Finset.subset_univ _, by
      have hx := (Nat.mem_coinRepSet_iff).1 x.property
      have hcast : ((∑ i : ι, (a i : ℕ) * x.val i : ℕ) : ℤ) = (n : ℤ) := by
        simpa using hx
      exact_mod_cast hcast⟩⟩
  left_inv l := by
    ext i
    simp
  right_inv x := by
    ext i
    simp

/-- Evaluation of `Nat.denumerantWeightedEquiv`. -/
@[simp]
theorem denumerantWeightedEquiv_apply {ι : Type*} [Fintype ι] (a : ι → ℕ+) (n : ℕ)
    (l : Finset.univ.weightedFinsuppAntidiag a n) (i : ι) :
    (denumerantWeightedEquiv a n l).val i = l.val i := by
  rw [denumerantWeightedEquiv]
  rfl

/-- Evaluation of `(Nat.denumerantWeightedEquiv a n).symm`. -/
@[simp]
theorem denumerantWeightedEquiv_symm_apply {ι : Type*} [Fintype ι] (a : ι → ℕ+) (n : ℕ)
    (x : Nat.coinRepSet (fun i ↦ (a i : ℕ)) (n : ℤ)) (i : ι) :
    ((denumerantWeightedEquiv a n).symm x).val i = x.val i := by
  rw [denumerantWeightedEquiv]
  change (Finsupp.equivFunOnFinite.symm x.val) i = x.val i
  simp

/-- For positive weights `a : ι → ℕ+`, `Nat.denumerant (fun i ↦ (a i : ℕ)) n` equals the
cardinality of `Finset.univ.weightedFinsuppAntidiag a n`. -/
theorem denumerant_pnat_eq_card_weightedFinsuppAntidiag {ι : Type*} [Fintype ι]
    (a : ι → ℕ+) (n : ℕ) :
    Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) = #(Finset.univ.weightedFinsuppAntidiag a n) := by
  rw [Nat.denumerant_def, ← Nat.card_coe_set_eq, ← Nat.card_eq_finsetCard,
    Nat.card_congr (denumerantWeightedEquiv a n).symm]

/-- For positive weights `a : ι → ℕ` and `n : ℕ`, `Nat.denumerant a n` equals the cardinality of
the filtered finite box `Finset` over `ι → Fin (n + 1)`. -/
theorem denumerant_eq_card_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    Nat.denumerant a (n : ℤ) =
      #((Finset.univ : Finset (ι → Fin (n + 1))).filter
        fun x ↦ ∑ i : ι, a i * (x i : ℕ) = n) := by
  let a' : ι → ℕ+ := fun i ↦ ⟨a i, ha i⟩
  have hfun : (fun i ↦ (a' i : ℕ)) = a := rfl
  rw [← hfun, denumerant_pnat_eq_card_weightedFinsuppAntidiag a' n]
  refine Finset.card_bij
    (fun l hl i ↦ ⟨l i, by
      have hle := Finset.mul_le_of_mem_weightedFinsuppAntidiag hl i
      have ha1 : 1 ≤ (a' i : ℕ) := (a' i).pos
      have := Nat.le_mul_of_pos_left (l i) ha1
      omega⟩)
    ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_weightedFinsuppAntidiag.1 hl).2
  · intro l₁ _ l₂ _ h
    ext i
    exact congrArg Fin.val (congrFun h i)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (x i : ℕ)),
      Finset.mem_weightedFinsuppAntidiag.2 ⟨Finset.subset_univ _, by simpa using hx⟩, ?_⟩
    ext i
    simp

/-- Congruence of `Nat.denumerant` under pointwise equality of weights. -/
theorem denumerant_congr {ι : Type*} [Fintype ι] {a b : ι → ℕ} (h : ∀ i, a i = b i)
    (n : ℤ) :
    Nat.denumerant a n = Nat.denumerant b n := by
  have hab : a = b := funext h
  subst hab
  rfl

/-- Over an empty index type, `Nat.denumerant a n` is `1` when `n = 0` and `0` otherwise. -/
theorem denumerant_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (a : ι → ℕ) (n : ℤ) :
    Nat.denumerant a n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    exact Nat.denumerant_zero fun i ↦ isEmptyElim i
  · rw [Nat.denumerant_def]
    have hemp : Nat.coinRepSet a n = ∅ := by
      ext x
      simp only [Nat.mem_coinRepSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
        Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hn h.symm
    rw [hemp, Set.ncard_empty]

/-- Over a singleton index type `Unique ι` with positive weight `0 < a default`,
`Nat.denumerant a n` is `1` when `0 ≤ n` and `(a default : ℤ) ∣ n`, and `0` otherwise. -/
theorem denumerant_unique {ι : Type*} [Fintype ι] [Unique ι] {a : ι → ℕ} (ha : 0 < a default)
    (n : ℤ) :
    Nat.denumerant a n = if (a default : ℤ) ∣ n ∧ 0 ≤ n then 1 else 0 := by
  rw [Nat.denumerant_def]
  split_ifs with h
  · obtain ⟨⟨q, hq⟩, hn0⟩ := h
    have hq0 : 0 ≤ q := by
      have ha_pos : (0 : ℤ) < a default := by exact_mod_cast ha
      nlinarith
    have hset : Nat.coinRepSet a n = {fun _ ↦ q.toNat} := by
      ext x
      simp only [Nat.mem_coinRepSet_iff, Fintype.sum_unique, Set.mem_singleton_iff]
      constructor
      · intro hx
        ext i
        rw [Unique.eq_default i]
        have hx' : (a default : ℤ) * (x default : ℤ) = (a default : ℤ) * (q.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hq0, ← hq, hx]
        have ha_ne : (a default : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
        exact_mod_cast mul_left_cancel₀ ha_ne hx'
      · rintro rfl
        rw [Int.toNat_of_nonneg hq0, ← hq]
    rw [hset, Set.ncard_singleton]
  · have hemp : Nat.coinRepSet a n = ∅ := by
      ext x
      simp only [Nat.mem_coinRepSet_iff, Fintype.sum_unique, Set.mem_empty_iff_false, iff_false]
      intro hx
      apply h
      refine ⟨⟨(x default : ℤ), hx.symm⟩, ?_⟩
      rw [← hx]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [hemp, Set.ncard_empty]

/-- Singleton `ℕ`-target specialization of `Nat.denumerant_unique`. -/
theorem denumerant_unique_natCast {ι : Type*} [Fintype ι] [Unique ι] {a : ι → ℕ}
    (ha : 0 < a default) (n : ℕ) :
    Nat.denumerant a (n : ℤ) = if a default ∣ n then 1 else 0 := by
  rw [denumerant_unique ha (n : ℤ)]
  simp only [Int.natCast_dvd_natCast, Nat.cast_nonneg, and_true]

end BridgesAndBasic

/-! ### Generating series properties and Expand factorization -/

section GeneratingSeries

variable {ι : Type*} [Fintype ι]

/-- Constant coefficient of `Nat.denumerantSeries R a` is `1` when all weights are positive. -/
@[simp]
theorem constantCoeff_denumerantSeries (R : Type*) [Semiring R] {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) :
    PowerSeries.constantCoeff (Nat.denumerantSeries R a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Nat.coeff_denumerantSeries,
    Nat.cast_zero, Nat.denumerant_zero ha, Nat.cast_one]

/-- Ring homomorphisms preserve `Nat.denumerantSeries`. -/
@[simp]
theorem map_denumerantSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a : ι → ℕ) :
    PowerSeries.map f (Nat.denumerantSeries R a) = Nat.denumerantSeries S a := by
  ext n
  simp

/-- Factorization of `Nat.denumerantSeries R (fun i ↦ (a i : ℕ))` as a finite product of expanded
geometric series $\prod_{i \in \iota} \sum_{k \ge 0} X^{a_i k}$. -/
theorem denumerantSeries_pnat_eq_prod_expand (R : Type*) [CommRing R] (a : ι → ℕ+) :
    Nat.denumerantSeries R (fun i ↦ (a i : ℕ)) =
      ∏ i : ι, PowerSeries.expand (a i : ℕ) (a i).ne_zero (PowerSeries.mk 1 : R⟦X⟧) := by
  ext n
  rw [Nat.coeff_denumerantSeries, PowerSeries.coeff_prod_expand_mk_one,
    denumerant_pnat_eq_card_weightedFinsuppAntidiag]

/-- Right-handed companion to `Nat.prod_one_sub_X_pow_mul_denumerantSeries`. -/
theorem denumerantSeries_mul_prod (R : Type*) [CommRing R] {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    Nat.denumerantSeries R a * ∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ a i) = 1 := by
  rw [mul_comm, Nat.prod_one_sub_X_pow_mul_denumerantSeries R ha]

/-- Every denumerant generating series with positive weights is a unit in `R⟦X⟧`. -/
theorem isUnit_denumerantSeries (R : Type*) [CommRing R] {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    IsUnit (Nat.denumerantSeries R a) :=
  isUnit_iff_exists_inv.mpr ⟨_, denumerantSeries_mul_prod R ha⟩

/-- Adjoining a positive weight `d` via `Option ι` multiplies `Nat.denumerantSeries` by
`1 - X ^ d`. -/
theorem denumerantSeries_option_mul_one_sub (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d)
    {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    Nat.denumerantSeries R (fun o : Option ι ↦ Option.elim o d a) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ d) =
      Nat.denumerantSeries R a := by
  have ha' : ∀ o : Option ι, 0 < Option.elim o d a
    | none => hd
    | some i => ha i
  have hmul' := denumerantSeries_mul_prod R ha'
  rw [Fintype.prod_option, Option.elim_none] at hmul'
  have hprod : ∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ Option.elim (some i) d a) =
      ∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ a i) := rfl
  rw [hprod] at hmul'
  calc Nat.denumerantSeries R (fun o : Option ι ↦ Option.elim o d a) *
          (1 - (PowerSeries.X : R⟦X⟧) ^ d)
      = (Nat.denumerantSeries R (fun o : Option ι ↦ Option.elim o d a) *
          (1 - (PowerSeries.X : R⟦X⟧) ^ d)) *
          ((∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ a i)) * Nat.denumerantSeries R a) := by
          rw [Nat.prod_one_sub_X_pow_mul_denumerantSeries R ha, mul_one]
    _ = (Nat.denumerantSeries R (fun o : Option ι ↦ Option.elim o d a) *
          ((1 - (PowerSeries.X : R⟦X⟧) ^ d) *
            ∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ a i))) * Nat.denumerantSeries R a := by
          ring
    _ = Nat.denumerantSeries R a := by rw [hmul', one_mul]

end GeneratingSeries

/-! ### Unit-weight formula, deletion recurrence, and small examples -/

section CombinatorialConsequences

/-- **Constant-weight weak composition formula**: for `Nonempty ι` and all weights equal to `1`,
`Nat.denumerant (fun _ ↦ 1) n = Nat.choose (n + Fintype.card ι - 1) (Fintype.card ι - 1)`. -/
theorem denumerant_const_one {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ) :
    Nat.denumerant (fun _ : ι ↦ 1) (n : ℤ) =
      Nat.choose (n + Fintype.card ι - 1) (Fintype.card ι - 1) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hcomp : (fun _ : Fin (Fintype.card ι) ↦ 1) = (fun _ : ι ↦ 1) ∘ e := rfl
  rw [← Nat.denumerant_comp_equiv e (fun _ : ι ↦ 1) (n : ℤ), ← hcomp,
    denumerant_eq_linearDenumerant,
    Nat.linearDenumerant_const_one Fintype.card_pos (n : ℤ),
    Nat.truncChoose_def]
  have hle : ((Fintype.card ι - 1 : ℕ) : ℤ) ≤ (n : ℤ) + (Fintype.card ι : ℤ) - 1 := by
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  simp only [hle, ↓reduceIte]
  congr 1
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  omega

/-- On `Fin (k + 1)` with unit weights, `Nat.denumerant (fun _ ↦ 1) n = Nat.choose (n + k) k`. -/
theorem denumerant_fin_succ_const_one (k n : ℕ) :
    Nat.denumerant (fun _ : Fin (k + 1) ↦ 1) (n : ℤ) = Nat.choose (n + k) k := by
  simpa using denumerant_const_one (ι := Fin (k + 1)) n

/-- **Single-weight deletion recurrence**: adjoining a positive weight `d` to `a : ι → ℕ`
satisfies $d(n + d; a, d) = d(n + d; a) + d(n; a, d)$. -/
theorem denumerant_option_add {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d)
    {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    Nat.denumerant (fun o : Option ι ↦ Option.elim o d a) ((n + d : ℕ) : ℤ) =
      Nat.denumerant a ((n + d : ℕ) : ℤ) +
        Nat.denumerant (fun o : Option ι ↦ Option.elim o d a) (n : ℤ) := by
  have h := congrArg (PowerSeries.coeff (n + d))
    (denumerantSeries_option_mul_one_sub ℤ hd ha)
  rw [mul_sub, mul_one, map_sub, mul_comm _ (PowerSeries.X ^ d),
    PowerSeries.coeff_X_pow_mul'] at h
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel_right,
    Nat.coeff_denumerantSeries] at h
  omega

/-- Below the adjoined positive weight `d`, `Nat.denumerant` is unchanged by adjoining `d`. -/
theorem denumerant_option_of_lt {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d)
    {a : ι → ℕ} (ha : ∀ i, 0 < a i) {n : ℕ} (hn : n < d) :
    Nat.denumerant (fun o : Option ι ↦ Option.elim o d a) (n : ℤ) =
      Nat.denumerant a (n : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (denumerantSeries_option_mul_one_sub ℤ hd ha)
  rw [mul_sub, mul_one, map_sub, mul_comm _ (PowerSeries.X ^ d),
    PowerSeries.coeff_X_pow_mul'] at h
  simp only [ite_eq_right_iff.mpr fun hle ↦ absurd hle hn.not_ge, sub_zero,
    Nat.coeff_denumerantSeries, Nat.cast_inj] at h
  exact h

private def equivOptionFinOne : Option (Fin 1) ≃ Fin 2 where
  toFun
    | none => 1
    | some _ => 0
  invFun
    | ⟨0, _⟩ => some 0
    | ⟨1, _⟩ => none
  left_inv x := by cases x with | none => rfl | some i => fin_cases i; rfl
  right_inv i := by fin_cases i <;> rfl

/-- Example evaluation: `Nat.denumerant ![2, 3] 6 = 2`. -/
theorem denumerant_two_three_six :
    Nat.denumerant ![2, 3] 6 = 2 := by
  have h1 : Nat.coinRepSet ![2, 3] 6 = {![3, 0], ![0, 2]} := by
    ext x
    simp only [Nat.mem_coinRepSet_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hcases : x 0 = 3 ∧ x 1 = 0 ∨ x 0 = 0 ∧ x 1 = 2 := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl) <;> decide
  have hne : (![3, 0] : Fin 2 → ℕ) ≠ ![0, 2] := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  rw [Nat.denumerant_def, h1, Set.ncard_pair hne]

/-- Example evaluation: `Nat.denumerant ![2, 3] 1 = 0`. -/
theorem denumerant_two_three_one :
    Nat.denumerant ![2, 3] 1 = 0 := by
  let a₂ : Fin 2 → ℕ := ![2, 3]
  let a₁ : Fin 1 → ℕ := ![2]
  have ha₁ : ∀ i : Fin 1, 0 < a₁ i := fun i ↦ by fin_cases i; decide
  have hcomp : a₂ ∘ equivOptionFinOne = fun o : Option (Fin 1) ↦ Option.elim o 3 a₁ := by
    ext (_ | i)
    · rfl
    · fin_cases i
      rfl
  change Nat.denumerant a₂ (1 : ℕ) = 0
  rw [← Nat.denumerant_comp_equiv equivOptionFinOne a₂ (1 : ℕ), hcomp,
    denumerant_option_of_lt (by decide) ha₁ (by decide),
    denumerant_unique_natCast (by decide)]
  simp [a₁]

end CombinatorialConsequences

/-! ### Laurent series constant-term and residue extraction -/

section LaurentSeries

variable {ι : Type*} [Fintype ι]

/-- Constant-term extraction in $R\llparenthesis X \rrparenthesis$: for any `z : ℤ`, the
degree-`0` coefficient of $X^z \cdot \sum_{n \ge 0} d(n; a) X^n$ equals
`(Nat.denumerant a (-z) : R)` (which is `Nat.denumerant a z.natAbs` for `z ≤ 0` and `0` for
`0 < z`). -/
theorem coeff_zero_single_mul_denumerantSeries (R : Type*) [Semiring R] (a : ι → ℕ) (z : ℤ) :
    ((HahnSeries.single z (1 : R)) * (Nat.denumerantSeries R a : R⸨X⸩)).coeff 0 =
      (Nat.denumerant a (-z) : R) := by
  conv_lhs => rw [show (0 : ℤ) = (-z) + z by ring]
  rw [HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
  by_cases hz : z ≤ 0
  · have hnot : ¬ (-z < 0) := by omega
    simp only [hnot, ↓reduceIte, Nat.coeff_denumerantSeries,
      Int.natAbs_of_nonneg (by omega : 0 ≤ -z)]
  · have hlt : -z < 0 := by omega
    simp only [hlt, ↓reduceIte, Nat.denumerant_of_neg a hlt, Nat.cast_zero]

/-- Negative-power extraction in $R\llparenthesis X \rrparenthesis$: the degree-`0` coefficient of
$X^{-n} \cdot \sum_{k \ge 0} d(k; a) X^k$ is `(Nat.denumerant a n : R)`. -/
theorem coeff_zero_single_neg_mul_denumerantSeries (R : Type*) [Semiring R] (a : ι → ℕ)
    (n : ℕ) :
    ((HahnSeries.single (-(n : ℤ)) (1 : R)) * (Nat.denumerantSeries R a : R⸨X⸩)).coeff 0 =
      (Nat.denumerant a (n : ℤ) : R) := by
  rw [coeff_zero_single_mul_denumerantSeries, neg_neg]

/-- Positive-power vanishing in $R\llparenthesis X \rrparenthesis$: for `0 < m`, the degree-`0`
coefficient of $X^m \cdot \sum_{k \ge 0} d(k; a) X^k$ is `0`. -/
theorem coeff_zero_single_pos_mul_denumerantSeries (R : Type*) [Semiring R] (a : ι → ℕ)
    {m : ℤ} (hm : 0 < m) :
    ((HahnSeries.single m (1 : R)) * (Nat.denumerantSeries R a : R⸨X⸩)).coeff 0 = 0 := by
  rw [coeff_zero_single_mul_denumerantSeries, Nat.denumerant_of_neg a (by omega), Nat.cast_zero]

/-- Shifted constant-term extraction in $R\llparenthesis X \rrparenthesis$: the degree-`0`
coefficient of $X^{b - n} \cdot \sum_{k \ge 0} d(k; a) X^k$ is `Nat.denumerant a (n - b)` when
`b ≤ n` and `0` otherwise. -/
theorem coeff_zero_single_sub_mul_denumerantSeries (R : Type*) [Semiring R] (a : ι → ℕ)
    (b n : ℕ) :
    ((HahnSeries.single ((b : ℤ) - (n : ℤ)) (1 : R)) *
        (Nat.denumerantSeries R a : R⸨X⸩)).coeff 0 =
      if b ≤ n then (Nat.denumerant a ((n - b : ℕ) : ℤ) : R) else 0 := by
  rw [coeff_zero_single_mul_denumerantSeries]
  split_ifs with h
  · rw [show -((b : ℤ) - (n : ℤ)) = ((n - b : ℕ) : ℤ) by omega]
  · rw [Nat.denumerant_of_neg a (by omega), Nat.cast_zero]

/-- Over a field `K` with positive weights, the coerced power series `Nat.denumerantSeries K a`
equals the reciprocal of $\prod_{i \in \iota} (1 - X^{a_i})$ in $K\llparenthesis X \rrparenthesis$.
-/
theorem coe_denumerantSeries_eq_inv_prod (K : Type*) [Field K] {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    (Nat.denumerantSeries K a : K⸨X⸩) =
      (∏ i : ι, (1 - (HahnSeries.single (1 : ℤ) (1 : K)) ^ a i))⁻¹ := by
  have hmul : (Nat.denumerantSeries K a : K⸨X⸩) *
      (∏ i : ι, (1 - (HahnSeries.single (1 : ℤ) (1 : K)) ^ a i)) = 1 := by
    have hcoe := congrArg (fun f : K⟦X⟧ ↦ (f : K⸨X⸩)) (denumerantSeries_mul_prod K ha)
    simpa [PowerSeries.coe_mul, PowerSeries.coe_one, PowerSeries.coe_sub,
      PowerSeries.coe_pow, PowerSeries.coe_X] using hcoe
  exact eq_inv_of_mul_eq_one_left hmul

/-- Formal algebraic residue in $K\llparenthesis X \rrparenthesis$: the degree-`(-1)` coefficient
of $X^{-n - 1} / \prod_{i \in \iota} (1 - X^{a_i})$ equals `(Nat.denumerant a n : K)`. -/
theorem coeff_neg_one_single_div_prod_one_sub (K : Type*) [Field K] {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) (n : ℕ) :
    ((HahnSeries.single (-(n : ℤ) - 1) (1 : K)) /
        ∏ i : ι, (1 - (HahnSeries.single (1 : ℤ) (1 : K)) ^ a i)).coeff (-1) =
      (Nat.denumerant a (n : ℤ) : K) := by
  rw [div_eq_mul_inv, ← coe_denumerantSeries_eq_inv_prod K ha]
  conv_lhs => rw [show (-1 : ℤ) = (n : ℤ) + (-(n : ℤ) - 1) by ring]
  rw [HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries,
    Nat.coeff_denumerantSeries]

end LaurentSeries

/-! ### Complex analytic Taylor series and residue at zero -/

section Analytic

variable {ι : Type*} [Fintype ι]

private lemma prod_one_sub_pow_analyticAt_zero (a : ι → ℕ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∏ i : ι, (1 - z ^ a i)) 0 := by
  have h : AnalyticAt ℂ (∏ i : ι, fun z : ℂ ↦ 1 - z ^ a i) 0 :=
    Finset.analyticAt_prod Finset.univ fun i _ ↦
      analyticAt_const.sub (analyticAt_id.pow (a i))
  have heq : (∏ i : ι, fun z : ℂ ↦ 1 - z ^ a i) =
      fun z : ℂ ↦ ∏ i : ι, (1 - z ^ a i) :=
    funext fun z ↦ Finset.prod_apply z _ _
  exact heq ▸ h

private lemma prod_one_sub_pow_eval_zero {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    (∏ i : ι, (1 - (0 : ℂ) ^ a i)) = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [zero_pow (ha i).ne', sub_zero]

private lemma taylorSeries_one_sub_pow_zero (m : ℕ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ 1 - z ^ m) 0 = 1 - PowerSeries.X ^ m := by
  have hfun : (fun z : ℂ ↦ 1 - z ^ m) =
      (fun _ : ℂ ↦ (1 : ℂ)) + (fun _ : ℂ ↦ (-1 : ℂ)) * (fun z : ℂ ↦ z ^ m) := by
    ext z
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hid : TauCeti.taylorSeries (fun z : ℂ ↦ z) 0 = PowerSeries.X := by
    simp
  have hpow : TauCeti.taylorSeries (fun z : ℂ ↦ z ^ m) 0 = PowerSeries.X ^ m := by
    have h := TauCeti.taylorSeries_pow (f := fun z : ℂ ↦ z) (a := (0 : ℂ))
      (analyticAt_id (𝕜 := ℂ)) m
    change TauCeti.taylorSeries (fun z : ℂ ↦ z ^ m) 0 = _ at h
    rw [h, hid]
  rw [hfun,
    TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul (analyticAt_id.pow m)),
    TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.pow m),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, hpow, map_one, map_neg, map_one]
  ring

private lemma taylorSeries_prod_one_sub_pow_zero (a : ι → ℕ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ ∏ i : ι, (1 - z ^ a i)) 0 =
      ∏ i : ι, (1 - PowerSeries.X ^ a i) := by
  classical
  have hprod : ∀ s : Finset ι,
      TauCeti.taylorSeries (fun z : ℂ ↦ ∏ i ∈ s, (1 - z ^ a i)) 0 =
        ∏ i ∈ s, (1 - PowerSeries.X ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, TauCeti.taylorSeries_const, map_one]
    | insert i s hi ih =>
      have hsplit : (fun z : ℂ ↦ ∏ j ∈ insert i s, (1 - z ^ a j)) =
          (fun z : ℂ ↦ 1 - z ^ a i) * (fun z : ℂ ↦ ∏ j ∈ s, (1 - z ^ a j)) := by
        ext z
        exact Finset.prod_insert hi
      have hf1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ a i) 0 :=
        analyticAt_const.sub (analyticAt_id.pow (a i))
      have hf2 : AnalyticAt ℂ (fun z : ℂ ↦ ∏ j ∈ s, (1 - z ^ a j)) 0 := by
        have h : AnalyticAt ℂ (∏ j ∈ s, fun z : ℂ ↦ 1 - z ^ a j) 0 :=
          Finset.analyticAt_prod s fun j _ ↦ analyticAt_const.sub (analyticAt_id.pow (a j))
        have heq : (∏ j ∈ s, fun z : ℂ ↦ 1 - z ^ a j) =
            fun z : ℂ ↦ ∏ j ∈ s, (1 - z ^ a j) :=
          funext fun z ↦ Finset.prod_apply z _ _
        exact heq ▸ h
      rw [hsplit, TauCeti.taylorSeries_mul hf1 hf2, taylorSeries_one_sub_pow_zero, ih,
        Finset.prod_insert hi]
  exact hprod Finset.univ

/-- The complex generating function $z \mapsto \bigl(\prod_{i \in \iota} (1 - z^{a_i})\bigr)^{-1}$
is analytic at `0` whenever all weights `a i` are positive. -/
theorem analyticAt_inv_prod_one_sub_pow_zero {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    AnalyticAt ℂ (fun z : ℂ ↦ (∏ i : ι, (1 - z ^ a i))⁻¹) 0 :=
  (prod_one_sub_pow_analyticAt_zero a).inv
    (by rw [prod_one_sub_pow_eval_zero ha]; exact one_ne_zero)

/-- The formal Taylor series at `0` of
$z \mapsto \bigl(\prod_{i \in \iota} (1 - z^{a_i})\bigr)^{-1}$ coincides with
`Nat.denumerantSeries ℂ a`. -/
theorem taylorSeries_inv_prod_one_sub_pow_zero {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    TauCeti.taylorSeries (fun z : ℂ ↦ (∏ i : ι, (1 - z ^ a i))⁻¹) 0 =
      Nat.denumerantSeries ℂ a := by
  let f : ℂ → ℂ := fun z ↦ (∏ i : ι, (1 - z ^ a i))⁻¹
  let p : ℂ → ℂ := fun z ↦ ∏ i : ι, (1 - z ^ a i)
  have hf : AnalyticAt ℂ f 0 := analyticAt_inv_prod_one_sub_pow_zero ha
  have hp : AnalyticAt ℂ p 0 := prod_one_sub_pow_analyticAt_zero a
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), p z ≠ 0 :=
    hp.continuousAt.eventually_ne
      (by rw [show p 0 = 1 from prod_one_sub_pow_eval_zero ha]; exact one_ne_zero)
  have hmul_nhds : (f * p) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hne] with z hz
    simp [f, p, inv_mul_cancel₀ hz]
  have hts : TauCeti.taylorSeries f 0 * TauCeti.taylorSeries p 0 = 1 := by
    rw [← TauCeti.taylorSeries_mul hf hp, TauCeti.taylorSeries_congr hmul_nhds,
      TauCeti.taylorSeries_const, map_one]
  rw [taylorSeries_prod_one_sub_pow_zero] at hts
  exact left_inv_eq_right_inv hts (Nat.prod_one_sub_X_pow_mul_denumerantSeries ℂ ha)

/-- The `n`-th iterated derivative at `0` of
$z \mapsto \bigl(\prod_{i \in \iota} (1 - z^{a_i})\bigr)^{-1}$ is $n! \cdot d(n; a)$. -/
theorem iteratedDeriv_inv_prod_one_sub_pow_zero {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (∏ i : ι, (1 - z ^ a i))⁻¹) 0 =
      (n.factorial : ℂ) * (Nat.denumerant a (n : ℤ) : ℂ) := by
  obtain ⟨p, r, hr⟩ := analyticAt_inv_prod_one_sub_pow_zero ha
  have hsmul := hr.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hsmul
  have hcoeff : p.coeff n = (Nat.denumerant a (n : ℤ) : ℂ) := by
    rw [← hr.hasFPowerSeriesAt.coeff_taylorSeries n, taylorSeries_inv_prod_one_sub_pow_zero ha,
      Nat.coeff_denumerantSeries]
  rw [← hsmul, nsmul_eq_mul]
  change (n.factorial : ℂ) * p.coeff n = _
  rw [hcoeff]

/-- **Complex residue formula for Sylvester's denumerant**:
$\mathrm{Res}_{z = 0} \bigl(z^{-n - 1} / \prod_{i \in \iota} (1 - z^{a_i})\bigr)
= \mathrm{denumerant}\ a\ n$. -/
theorem residue_zpow_div_prod_one_sub_zero {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ z ^ (-(n : ℤ) - 1) / ∏ i : ι, (1 - z ^ a i)) 0 =
      (Nat.denumerant a (n : ℤ) : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ (∏ i : ι, (1 - z ^ a i))⁻¹
  have hcongr :
      (fun z : ℂ ↦ z ^ (-(n : ℤ) - 1) / ∏ i : ι, (1 - z ^ a i)) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z ↦ f z / (z - 0) ^ (n + 1) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    dsimp only
    have hexp : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, div_eq_inv_mul, div_eq_mul_inv, sub_zero, mul_comm]
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt
      (analyticAt_inv_prod_one_sub_pow_zero ha) n,
    iteratedDeriv_inv_prod_one_sub_pow_zero ha,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Vanishing of the residue at `0` for nonnegative integer powers of `z`:
$\mathrm{Res}_{z = 0} \bigl(z^m / \prod_{i \in \iota} (1 - z^{a_i})\bigr) = 0$ for `0 ≤ m`. -/
theorem residue_zpow_div_prod_one_sub_zero_of_nonneg {a : ι → ℕ} (ha : ∀ i, 0 < a i)
    {m : ℤ} (hm : 0 ≤ m) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ z ^ m / ∏ i : ι, (1 - z ^ a i)) 0 = 0 := by
  let f : ℂ → ℂ := fun z ↦ z ^ m.toNat * (∏ i : ι, (1 - z ^ a i))⁻¹
  have hcongr :
      (fun z : ℂ ↦ z ^ m / ∏ i : ι, (1 - z ^ a i)) =ᶠ[𝓝[≠] (0 : ℂ)] f := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    simp only [f, div_eq_mul_inv]
    rw [← zpow_natCast z m.toNat, Int.toNat_of_nonneg hm]
  have hf : AnalyticAt ℂ f 0 :=
    (analyticAt_id.pow m.toNat).mul (analyticAt_inv_prod_one_sub_pow_zero ha)
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hf]

/-- Unified integer-power residue formula at `0`: for any `k : ℤ`,
$\mathrm{Res}_{z = 0} \bigl(z^{k - 1} / \prod_{i \in \iota} (1 - z^{a_i})\bigr)
= \mathrm{denumerant}\ a\ (-k)$ (which vanishes for `0 < k`). -/
theorem residue_zpow_sub_one_div_prod_one_sub_zero {a : ι → ℕ} (ha : ∀ i, 0 < a i) (k : ℤ) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ z ^ (k - 1) / ∏ i : ι, (1 - z ^ a i)) 0 =
      (Nat.denumerant a (-k) : ℂ) := by
  by_cases hk : k ≤ 0
  · have hkn : k - 1 = -(k.natAbs : ℤ) - 1 := by omega
    have hkneg : -k = (k.natAbs : ℤ) := by omega
    rw [hkn, hkneg]
    exact residue_zpow_div_prod_one_sub_zero ha k.natAbs
  · have hm : 0 ≤ k - 1 := by omega
    rw [residue_zpow_div_prod_one_sub_zero_of_nonneg ha hm,
      Nat.denumerant_of_neg a (by omega), Nat.cast_zero]

/-- Natural-number shifted residue formula at `0`: for `b : ℕ`,
$\mathrm{Res}_{z = 0} \bigl(z^{b - 1} / \prod_{i \in \iota} (1 - z^{a_i})\bigr)$ equals
`1` when `b = 0` and `0` when `1 ≤ b`. -/
theorem residue_natCast_sub_one_zpow_div_prod_one_sub_zero {a : ι → ℕ} (ha : ∀ i, 0 < a i)
    (b : ℕ) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ z ^ ((b : ℤ) - 1) / ∏ i : ι, (1 - z ^ a i)) 0 =
      if b = 0 then 1 else 0 := by
  rw [residue_zpow_sub_one_div_prod_one_sub_zero ha]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [ha]
  · have hneg : -(b : ℤ) < 0 := by omega
    simp [Nat.denumerant_of_neg a hneg, hb.ne']

end Analytic

end Nat
