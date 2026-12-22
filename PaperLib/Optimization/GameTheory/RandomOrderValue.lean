module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.GameTheory.CooperativeGame
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Order Values and Weber's Representation of the Shapley Value

This module extends `PaperLib.Optimization.GameTheory.CooperativeGame` with the combinatorial
and probabilistic theory of predecessor coalitions and Weber's random-order values over an
arbitrary finite player type `I`:

- **Shapley combinatorial weight identities**: reciprocal binomial representations
  (`shapleyWeight_eq_inv_mul_choose_pred`, `shapleyWeight_eq_inv_succ_mul_choose`), strict
  positivity (`shapleyWeight_pos`), and normalization across coalition sizes and powersets
  (`sum_choose_mul_shapleyWeight`, `sum_shapleyWeight_powerset_erase`) for
  `GameTheory.shapleyWeight`.
- **Predecessor coalitions under linear orderings**: for a bijection `σ : Fin n ≃ I`, the
  strictly preceding coalition `orderPred σ i`, its cardinality `(σ.symm i : ℕ)`, and the exact
  combinatorial fiber count `card_filter_orderPred_eq` showing that precisely
  `|S|! (n - |S| - 1)!` linear orderings place `S` immediately before `i` whenever `i ∉ S`.
- **Random-order values**: Weber's random-order value `randomOrderValue μ v i` associated with
  any probability mass function `μ : PMF (Fin n ≃ I)`, pathwise telescoping of marginal
  contributions along every linear ordering (`sum_marginal_orderPred`), and unconditional
  efficiency (`sum_randomOrderValue`).
- **Weber's theorem and additional Shapley properties**: equivalence of `GameTheory.shapleyValue`
  with the uniform average over linear orderings (`shapleyValue_eq_uniform_perm_avg`,
  `shapleyValue_fin_eq_perm_avg`) and with Weber's uniform random-order value
  (`shapleyValue_eq_randomOrderValue_uniform`, `shapleyValue_fin_eq_randomOrderValue_uniform`),
  efficiency (`sum_shapleyValue`, `sum_shapleyValue_of_empty`), subtraction/sum linearity,
  marginal monotonicity (`shapleyValue_mono`, `shapleyValue_nonneg`), the dummy-player property
  (`IsDummyPlayer`, `IsDummyPlayer.shapleyValue_eq`), equivariance under player bijections and
  transpositions (`shapleyValue_comp_equiv`, `shapleyValue_eq_of_symmetric`), and concrete
  three-player cooperative game examples.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

- `GameTheory.shapleyWeight_apply`, `GameTheory.shapleyWeight_eq_inv_mul_choose_pred`,
  `GameTheory.shapleyWeight_eq_inv_succ_mul_choose`, `GameTheory.sum_choose_mul_shapleyWeight`,
  `GameTheory.sum_shapleyWeight_powerset_erase`: binomial identities and normalization for
  `GameTheory.shapleyWeight`.
- `GameTheory.orderPred`, `GameTheory.mem_orderPred_iff`, `GameTheory.card_orderPred`,
  `GameTheory.card_filter_orderPred_eq`: predecessor coalitions under linear orderings and exact
  bijection counting.
- `GameTheory.randomOrderValue`, `GameTheory.sum_marginal_orderPred`,
  `GameTheory.sum_randomOrderValue`: Weber random-order values and telescoping efficiency.
- `GameTheory.shapleyValue_eq`, `GameTheory.shapleyValue_eq_uniform_perm_avg`,
  `GameTheory.shapleyValue_fin_eq_perm_avg`,
  `GameTheory.shapleyValue_eq_randomOrderValue_uniform`,
  `GameTheory.shapleyValue_fin_eq_randomOrderValue_uniform`, `GameTheory.sum_shapleyValue`,
  `GameTheory.IsDummyPlayer`, `GameTheory.IsDummyPlayer.shapleyValue_eq`,
  `GameTheory.shapleyValue_comp_equiv`, `GameTheory.shapleyValue_eq_of_symmetric`: Weber's
  representation and axiomatic properties of `GameTheory.shapleyValue`.
- `GameTheory.capTwoGame`, `GameTheory.subadditiveThreeGame`: concrete three-player cooperative
  games attaining fractional (`2 / 3`) and subadditive (`1`) Shapley allocations.

## References

- L. S. Shapley, *A Value for $n$-Person Games*, in Contributions to the Theory of Games, Vol. II,
  Annals of Mathematics Studies 28, Princeton University Press, 1953, pp. 307–317.
- R. J. Weber, *Probabilistic Values for Games*, in The Shapley Value: Essays in Honor of
  Lloyd S. Shapley, Cambridge University Press, 1988, pp. 101–119.
* Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone Dimension-Defect
  Hierarchies*, arXiv:2610.06739 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace GameTheory

/-! ### Shapley combinatorial weights -/

section ShapleyWeight

/-- Pointwise evaluation of `shapleyWeight n s` with separate factorial casts. -/
@[simp, grind =]
theorem shapleyWeight_apply (n s : ℕ) :
    shapleyWeight n s =
      ((s.factorial : ℝ) * ((n - s - 1).factorial : ℝ)) / (n.factorial : ℝ) := by
  rw [shapleyWeight_def, Nat.cast_mul]

/-- Reciprocal binomial representation `shapleyWeight n s = (n * (n - 1).choose s)⁻¹` for
`s < n`. -/
theorem shapleyWeight_eq_inv_mul_choose_pred {n s : ℕ} (hs : s < n) :
    shapleyWeight n s = ((n : ℝ) * ((n - 1).choose s : ℝ))⁻¹ := by
  have hle : s ≤ n - 1 := by omega
  have hsub : n - 1 - s = n - s - 1 := by omega
  have hfact_nat :
      n * (n - 1).choose s * (s.factorial * (n - s - 1).factorial) = n.factorial := by
    calc
      n * (n - 1).choose s * (s.factorial * (n - s - 1).factorial) =
          n * ((n - 1).choose s * s.factorial * (n - 1 - s).factorial) := by rw [hsub]; ring
      _ = n * (n - 1).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hle]
      _ = n.factorial := Nat.mul_factorial_pred (by omega)
  have hfact :
      (n : ℝ) * ((n - 1).choose s : ℝ) *
        ((s.factorial : ℝ) * ((n - s - 1).factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast hfact_nat
  have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hprod_ne : (n : ℝ) * ((n - 1).choose s : ℝ) ≠ 0 := by
    intro hzero; rw [hzero, zero_mul] at hfact; exact hn_ne hfact.symm
  rw [shapleyWeight_apply, div_eq_iff hn_ne, eq_inv_mul_iff_mul_eq₀ hprod_ne, hfact]

/-- Symmetric reciprocal binomial representation
`shapleyWeight n s = ((s + 1) * n.choose (s + 1))⁻¹` for `s < n`. -/
theorem shapleyWeight_eq_inv_succ_mul_choose {n s : ℕ} (hs : s < n) :
    shapleyWeight n s = (((s + 1 : ℕ) : ℝ) * (n.choose (s + 1) : ℝ))⁻¹ := by
  have hsub : n - (s + 1) = n - s - 1 := by omega
  have hfact_nat :
      (s + 1) * n.choose (s + 1) * (s.factorial * (n - s - 1).factorial) = n.factorial := by
    calc
      (s + 1) * n.choose (s + 1) * (s.factorial * (n - s - 1).factorial) =
          n.choose (s + 1) * ((s + 1) * s.factorial) * (n - (s + 1)).factorial := by
            rw [hsub]; ring
      _ = n.choose (s + 1) * (s + 1).factorial * (n - (s + 1)).factorial := by
            rw [Nat.factorial_succ]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hs
  have hfact :
      (((s + 1 : ℕ) : ℝ) * (n.choose (s + 1) : ℝ)) *
        ((s.factorial : ℝ) * ((n - s - 1).factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast hfact_nat
  have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hprod_ne : (((s + 1 : ℕ) : ℝ) * (n.choose (s + 1) : ℝ)) ≠ 0 := by
    intro hzero; rw [hzero, zero_mul] at hfact; exact hn_ne hfact.symm
  rw [shapleyWeight_apply, div_eq_iff hn_ne, eq_inv_mul_iff_mul_eq₀ hprod_ne, hfact]

/-- For `s < n`, the Shapley weight `shapleyWeight n s` is strictly positive. -/
theorem shapleyWeight_pos {n s : ℕ} (hs : s < n) : 0 < shapleyWeight n s := by
  rw [shapleyWeight_eq_inv_mul_choose_pred hs]
  have hn : 0 < n := by omega
  have hchoose : 0 < (n - 1).choose s := Nat.choose_pos (by omega)
  positivity

/-- Weighted by the number `(n - 1).choose s` of coalitions of size `s` not containing a fixed
player, the Shapley weights sum to `1` across `0 ≤ s < n`. -/
theorem sum_choose_mul_shapleyWeight {n : ℕ} (hn : 1 ≤ n) :
    ∑ s ∈ Finset.range n, (((n - 1).choose s : ℝ) * shapleyWeight n s) = 1 := by
  have hterm : ∀ s ∈ Finset.range n,
      ((n - 1).choose s : ℝ) * shapleyWeight n s = (n : ℝ)⁻¹ := by
    intro s hs
    have hslt : s < n := Finset.mem_range.mp hs
    have hchoose_pos : (0 : ℝ) < ((n - 1).choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [shapleyWeight_eq_inv_mul_choose_pred hslt, mul_inv_rev,
      mul_inv_cancel_left₀ hchoose_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  exact mul_inv_cancel₀ hn_ne

/-- Over all coalitions `S ⊆ I \ {i}` not containing player `i`, the Shapley weights sum to
`1`. -/
theorem sum_shapleyWeight_powerset_erase {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight (Fintype.card I) S.card = 1 := by
  have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard_erase : (Finset.univ.erase i : Finset I).card = Fintype.card I - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hcard_succ : (Finset.univ.erase i : Finset I).card + 1 = Fintype.card I := by omega
  rw [Finset.sum_powerset, hcard_succ]
  have hinner : ∀ s ∈ Finset.range (Fintype.card I),
      (∑ S ∈ (Finset.univ.erase i).powersetCard s, shapleyWeight (Fintype.card I) S.card) =
        (((Fintype.card I - 1).choose s : ℝ) * shapleyWeight (Fintype.card I) s) := by
    intro s _
    have hconst : ∀ S ∈ (Finset.univ.erase i).powersetCard s,
        shapleyWeight (Fintype.card I) S.card = shapleyWeight (Fintype.card I) s := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hcard_erase,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  exact sum_choose_mul_shapleyWeight hn

end ShapleyWeight

/-! ### Predecessor coalitions under linear orderings -/

section OrderPred

/-- Given a linear ordering `σ : Fin n ≃ I` of the players and a player `i : I`, `orderPred σ i`
is the coalition `{σ k | k < σ⁻¹(i)}` of players strictly preceding `i` under `σ`. -/
def orderPred {I : Type*} {n : ℕ} (σ : Fin n ≃ I) (i : I) : Finset I :=
  (Finset.Iio (σ.symm i)).map σ.toEmbedding

/-- Definitional unfolding of `orderPred σ i`. -/
theorem orderPred_def {I : Type*} {n : ℕ} (σ : Fin n ≃ I) (i : I) :
    orderPred σ i = (Finset.Iio (σ.symm i)).map σ.toEmbedding := by rfl

/-- Under decidable equality on `I`, `orderPred σ i` equals `(Finset.Iio (σ.symm i)).image σ`. -/
theorem orderPred_eq_image {I : Type*} [DecidableEq I] {n : ℕ} (σ : Fin n ≃ I) (i : I) :
    orderPred σ i = (Finset.Iio (σ.symm i)).image σ := by
  rw [orderPred_def, Finset.map_eq_image]; rfl

/-- Player `j` belongs to `orderPred σ i` if and only if `j` precedes `i` under `σ`. -/
@[simp, grind =]
theorem mem_orderPred_iff {I : Type*} {n : ℕ} {σ : Fin n ≃ I} {i j : I} :
    j ∈ orderPred σ i ↔ σ.symm j < σ.symm i := by
  rw [orderPred_def, Finset.mem_map]
  exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using Finset.mem_Iio.mp hk,
    fun hlt ↦ ⟨σ.symm j, Finset.mem_Iio.mpr hlt, σ.apply_symm_apply j⟩⟩

/-- No player belongs to their own strict predecessor coalition `orderPred σ i`. -/
theorem notMem_orderPred_self {I : Type*} {n : ℕ} (σ : Fin n ≃ I) (i : I) :
    i ∉ orderPred σ i := by simp

/-- The predecessor coalition `orderPred σ i` is contained in `Finset.univ.erase i`. -/
theorem orderPred_subset_erase {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (σ : Fin n ≃ I) (i : I) :
    orderPred σ i ⊆ Finset.univ.erase i := by
  intro j hj
  exact Finset.mem_erase.mpr ⟨fun h ↦ notMem_orderPred_self σ i (h ▸ hj), Finset.mem_univ j⟩

/-- The cardinality of `orderPred σ i` equals the zero-based position `(σ.symm i : ℕ)` of `i`. -/
@[simp]
theorem card_orderPred {I : Type*} {n : ℕ} (σ : Fin n ≃ I) (i : I) :
    (orderPred σ i).card = (σ.symm i : ℕ) := by
  rw [orderPred_def, Finset.card_map, Fin.card_Iio]

/-- Evaluating `orderPred σ` at `σ k` yields the image of `Finset.Iio k` under `σ`. -/
@[simp]
theorem orderPred_apply {I : Type*} {n : ℕ} (σ : Fin n ≃ I) (k : Fin n) :
    orderPred σ (σ k) = (Finset.Iio k).map σ.toEmbedding := by
  rw [orderPred_def, σ.symm_apply_apply]

/-- Image form of `orderPred_apply` under `[DecidableEq I]`. -/
theorem orderPred_apply_image {I : Type*} [DecidableEq I] {n : ℕ} (σ : Fin n ≃ I) (k : Fin n) :
    orderPred σ (σ k) = (Finset.Iio k).image σ := by
  rw [orderPred_eq_image, σ.symm_apply_apply]

private def assembleToFun {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (i : I) (S : Finset I) (k₀ : Fin n)
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) (k : Fin n) : I :=
  if hk : k < k₀ then (α ⟨k, Finset.mem_Iio.mpr hk⟩ : I)
  else if hkeq : k = k₀ then i
  else (β ⟨k, Finset.mem_Ioi.mpr (lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hkeq))⟩ : I)

private def assembleInvFun {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (i : I) (S : Finset I) (k₀ : Fin n)
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) (x : I) : Fin n :=
  if hxS : x ∈ S then (α.symm ⟨x, hxS⟩ : ↥(Finset.Iio k₀)).val
  else if hxi : x = i then k₀
  else (β.symm ⟨x, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ x, by simp [hxS, hxi]⟩⟩ : ↥(Finset.Ioi k₀)).val

private lemma assembleToFun_lt {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} {k₀ : Fin n}
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S))
    {k : Fin n} (hk : k < k₀) :
    assembleToFun i S k₀ α β k = (α ⟨k, Finset.mem_Iio.mpr hk⟩ : I) := by
  simp [assembleToFun, hk]

private lemma assembleToFun_eq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} {k₀ : Fin n}
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) :
    assembleToFun i S k₀ α β k₀ = i := by
  simp [assembleToFun]

private lemma assembleToFun_gt {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} {k₀ : Fin n}
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S))
    {k : Fin n} (hk : k₀ < k) :
    assembleToFun i S k₀ α β k = (β ⟨k, Finset.mem_Ioi.mpr hk⟩ : I) := by
  simp [assembleToFun, not_lt.mpr hk.le, hk.ne']

private lemma assembleInvFun_mem {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} {k₀ : Fin n}
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S))
    {x : I} (hx : x ∈ S) :
    assembleInvFun i S k₀ α β x = (α.symm ⟨x, hx⟩ : ↥(Finset.Iio k₀)).val := by
  simp [assembleInvFun, hx]

private lemma assembleInvFun_self {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} (hi : i ∉ S) {k₀ : Fin n}
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) :
    assembleInvFun i S k₀ α β i = k₀ := by
  simp [assembleInvFun, hi]

private lemma assembleInvFun_other {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} {k₀ : Fin n}
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S))
    {x : I} (hxS : x ∉ S) (hxi : x ≠ i) :
    assembleInvFun i S k₀ α β x =
      (β.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxS, hxi]⟩⟩ :
        ↥(Finset.Ioi k₀)).val := by
  simp [assembleInvFun, hxS, hxi]

private def assembleOrderEquiv {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} (hi : i ∉ S) (k₀ : Fin n)
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) : Fin n ≃ I where
  toFun := assembleToFun i S k₀ α β
  invFun := assembleInvFun i S k₀ α β
  left_inv k := by
    rcases lt_trichotomy k k₀ with hk | rfl | hk
    · rw [assembleToFun_lt α β hk, assembleInvFun_mem α β (α ⟨k, Finset.mem_Iio.mpr hk⟩).property]
      simp
    · rw [assembleToFun_eq α β, assembleInvFun_self hi α β]
    · set y := β ⟨k, Finset.mem_Ioi.mpr hk⟩
      have hnot_ins : (y : I) ∉ insert i S := (Finset.mem_sdiff.mp y.property).2
      have hyS : (y : I) ∉ S := fun h ↦ hnot_ins (Finset.mem_insert_of_mem h)
      have hyi : (y : I) ≠ i := fun h ↦ hnot_ins (by rw [h]; exact Finset.mem_insert_self i S)
      rw [assembleToFun_gt α β hk, assembleInvFun_other α β hyS hyi]
      exact congrArg Subtype.val (β.symm_apply_apply _)
  right_inv x := by
    by_cases hxS : x ∈ S
    · have hlt : ((α.symm ⟨x, hxS⟩ : ↥(Finset.Iio k₀)).val) < k₀ :=
        Finset.mem_Iio.mp (α.symm ⟨x, hxS⟩).property
      rw [assembleInvFun_mem α β hxS, assembleToFun_lt α β hlt]
      exact congrArg Subtype.val (α.apply_symm_apply _)
    · by_cases hxi : x = i
      · subst hxi
        rw [assembleInvFun_self hi α β, assembleToFun_eq α β]
      · set z := β.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxS, hxi]⟩⟩
        have hgt : k₀ < (z : Fin n) := Finset.mem_Ioi.mp z.property
        rw [assembleInvFun_other α β hxS hxi, assembleToFun_gt α β hgt]
        exact congrArg Subtype.val (β.apply_symm_apply _)

private lemma orderPred_assembleOrderEquiv {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {i : I} {S : Finset I} (hi : i ∉ S) (k₀ : Fin n)
    (α : ↥(Finset.Iio k₀) ≃ ↥S)
    (β : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) :
    orderPred (assembleOrderEquiv hi k₀ α β) i = S := by
  ext x
  rw [mem_orderPred_iff]
  have hsymm_i : (assembleOrderEquiv hi k₀ α β).symm i = k₀ := assembleInvFun_self hi α β
  rw [hsymm_i]
  by_cases hxS : x ∈ S
  · simp only [hxS, iff_true]
    change assembleInvFun i S k₀ α β x < k₀
    rw [assembleInvFun_mem α β hxS]
    exact Finset.mem_Iio.mp (α.symm ⟨x, hxS⟩).property
  · simp only [hxS, iff_false]
    by_cases hxi : x = i
    · subst hxi
      change ¬ assembleInvFun x S k₀ α β x < k₀
      rw [assembleInvFun_self hxS α β]
      exact lt_irrefl k₀
    · change ¬ assembleInvFun i S k₀ α β x < k₀
      rw [assembleInvFun_other α β hxS hxi]
      exact not_lt.mpr (Finset.mem_Ioi.mp (β.symm _).property).le

private def orderPredFiberEquiv {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (i : I) {S : Finset I} (hi : i ∉ S) (k₀ : Fin n) (hk₀ : (k₀ : ℕ) = S.card) :
    {σ : Fin n ≃ I // orderPred σ i = S} ≃
      (↥(Finset.Iio k₀) ≃ ↥S) × (↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) where
  toFun := fun ⟨σ, hσ⟩ ↦
    have hk_eq : σ.symm i = k₀ := by
      apply Fin.ext
      rw [← card_orderPred σ i, hσ, hk₀]
    ( { toFun := fun ⟨k, hk⟩ ↦
          ⟨σ k, by
            rw [← hσ, mem_orderPred_iff, σ.symm_apply_apply, hk_eq]
            exact Finset.mem_Iio.mp hk⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨σ.symm x, Finset.mem_Iio.mpr (by
            rw [← hk_eq, ← mem_orderPred_iff, hσ]
            exact hx)⟩
        left_inv := fun ⟨k, _⟩ ↦ by simp
        right_inv := fun ⟨x, _⟩ ↦ by simp },
      { toFun := fun ⟨k, hk⟩ ↦
          ⟨σ k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            have hgt : k₀ < k := Finset.mem_Ioi.mp hk
            rw [Finset.mem_insert, not_or]
            refine ⟨?_, ?_⟩
            · intro h_eq
              have := congrArg σ.symm h_eq
              rw [σ.symm_apply_apply, hk_eq] at this
              exact hgt.ne' this
            · intro hmem
              rw [← hσ, mem_orderPred_iff, σ.symm_apply_apply, hk_eq] at hmem
              exact not_lt.mpr hgt.le hmem⟩⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨σ.symm x, Finset.mem_Ioi.mpr (by
            have hnot_ins := (Finset.mem_sdiff.mp hx).2
            have hne_i : x ≠ i := fun h ↦
              hnot_ins (by rw [h]; exact Finset.mem_insert_self i S)
            have hnot_S : x ∉ S := fun h ↦ hnot_ins (Finset.mem_insert_of_mem h)
            have hnot_lt : ¬ σ.symm x < k₀ := by
              rw [← hk_eq, ← mem_orderPred_iff, hσ]
              exact hnot_S
            have hne_k₀ : σ.symm x ≠ k₀ := by
              rw [← hk_eq]
              exact σ.symm.injective.ne hne_i
            exact lt_of_le_of_ne (not_lt.mp hnot_lt) (Ne.symm hne_k₀))⟩
        left_inv := fun ⟨k, _⟩ ↦ by simp
        right_inv := fun ⟨x, _⟩ ↦ by simp } )
  invFun := fun ⟨α, β⟩ ↦
    ⟨assembleOrderEquiv hi k₀ α β, orderPred_assembleOrderEquiv hi k₀ α β⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    have hk_eq : σ.symm i = k₀ := by
      apply Fin.ext
      rw [← card_orderPred σ i, hσ, hk₀]
    ext k
    change assembleToFun i S k₀ _ _ k = σ k
    rcases lt_trichotomy k k₀ with hk | rfl | hk
    · rw [assembleToFun_lt _ _ hk]; rfl
    · rw [assembleToFun_eq, ← hk_eq, σ.apply_symm_apply]
    · rw [assembleToFun_gt _ _ hk]; rfl
  right_inv := fun ⟨α, β⟩ ↦ by
    apply Prod.ext
    · ext ⟨k, hk⟩
      change assembleToFun i S k₀ α β k = (α ⟨k, hk⟩ : I)
      rw [assembleToFun_lt α β (Finset.mem_Iio.mp hk)]
    · ext ⟨k, hk⟩
      change assembleToFun i S k₀ α β k = (β ⟨k, hk⟩ : I)
      rw [assembleToFun_gt α β (Finset.mem_Ioi.mp hk)]

/-- Exact combinatorial count of linear orderings with a prescribed predecessor coalition: if
`n = Fintype.card I` and `i ∉ S`, there are exactly `|S|! (n - |S| - 1)!` bijections
`σ : Fin n ≃ I` satisfying `orderPred σ i = S`. -/
theorem card_filter_orderPred_eq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (hn : n = Fintype.card I) (i : I) {S : Finset I} (hi : i ∉ S) :
    (Finset.univ.filter fun σ : Fin n ≃ I ↦ orderPred σ i = S).card =
      S.card.factorial * (n - S.card - 1).factorial := by
  have hins_le : (insert i S).card ≤ Fintype.card I := by
    simpa using Finset.card_le_univ (insert i S)
  rw [Finset.card_insert_of_notMem hi, ← hn] at hins_le
  have hs_lt : S.card < n := by omega
  let k₀ : Fin n := ⟨S.card, hs_lt⟩
  have hcard_Iio : Fintype.card ↥(Finset.Iio k₀) = Fintype.card ↥S := by
    rw [Fintype.card_coe, Fintype.card_coe, Fin.card_Iio]
  have hcard_sdiff : (Finset.univ \ insert i S).card = n - S.card - 1 := by
    have hsub : insert i S ⊆ (Finset.univ : Finset I) := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_insert_of_notMem hi, ← hn]
    omega
  have hcard_Ioi :
      Fintype.card ↥(Finset.Ioi k₀) = Fintype.card ↥(Finset.univ \ insert i S) := by
    rw [Fintype.card_coe, Fintype.card_coe, Fin.card_Ioi, hcard_sdiff]
    change n - 1 - S.card = n - S.card - 1
    omega
  let eA : ↥(Finset.Iio k₀) ≃ ↥S := Fintype.equivOfCardEq hcard_Iio
  let eB : ↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S) := Fintype.equivOfCardEq hcard_Ioi
  have hcardA : Fintype.card (↥(Finset.Iio k₀) ≃ ↥S) = S.card.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr eA (Equiv.refl ↥S)), Fintype.card_perm,
      Fintype.card_coe]
  have hcardB :
      Fintype.card (↥(Finset.Ioi k₀) ≃ ↥(Finset.univ \ insert i S)) =
        (n - S.card - 1).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr eB (Equiv.refl _)), Fintype.card_perm,
      Fintype.card_coe, hcard_sdiff]
  rw [← Fintype.card_subtype, Fintype.card_congr (orderPredFiberEquiv i hi k₀ rfl),
    Fintype.card_prod, hcardA, hcardB]

end OrderPred

/-! ### Weber random-order values -/

section RandomOrderValue

/-- Weber's random-order value of player `i` in cooperative game `v` with respect to a probability
mass function `μ : PMF (Fin n ≃ I)` over linear orderings of `I`. -/
noncomputable def randomOrderValue {I : Type*} [Fintype I] {n : ℕ}
    (μ : PMF (Fin n ≃ I)) (v : Finset I → ℝ) (i : I) : ℝ := by
  classical
  exact ∑ σ : Fin n ≃ I, (μ σ).toReal * (v (insert i (orderPred σ i)) - v (orderPred σ i))

/-- Definitional unfolding of `randomOrderValue μ v i`. -/
theorem randomOrderValue_def {I : Type*} [Fintype I] {n : ℕ}
    (μ : PMF (Fin n ≃ I)) (v : Finset I → ℝ) (i : I) :
    randomOrderValue μ v i = by
      classical
      exact ∑ σ : Fin n ≃ I,
        (μ σ).toReal * (v (insert i (orderPred σ i)) - v (orderPred σ i)) := by rfl

/-- Explicit finite-sum formula for `randomOrderValue` under `[DecidableEq I]`. -/
@[simp, grind =]
theorem randomOrderValue_eq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (μ : PMF (Fin n ≃ I)) (v : Finset I → ℝ) (i : I) :
    randomOrderValue μ v i =
      ∑ σ : Fin n ≃ I, (μ σ).toReal * (v (insert i (orderPred σ i)) - v (orderPred σ i)) := by
  rw [randomOrderValue_def]; congr!

/-- Uniform probability mass function on linear orderings `Fin (Fintype.card I) ≃ I`. -/
noncomputable def uniformOrderPMF (I : Type*) [Fintype I] :
    PMF (Fin (Fintype.card I) ≃ I) := by
  classical
  have : Nonempty (Fin (Fintype.card I) ≃ I) := ⟨(Fintype.equivFin I).symm⟩
  exact PMF.uniformFintype (Fin (Fintype.card I) ≃ I)

/-- Definitional unfolding of `uniformOrderPMF I`. -/
theorem uniformOrderPMF_def (I : Type*) [Fintype I] :
    uniformOrderPMF I = by
      classical
      have : Nonempty (Fin (Fintype.card I) ≃ I) := ⟨(Fintype.equivFin I).symm⟩
      exact PMF.uniformFintype (Fin (Fintype.card I) ≃ I) := by rfl

/-- Every linear ordering `σ : Fin (Fintype.card I) ≃ I` receives mass `((|I|!) : ℝ≥0∞)⁻¹` under
`uniformOrderPMF I`. -/
@[simp, grind =]
theorem uniformOrderPMF_apply {I : Type*} [Fintype I]
    (σ : Fin (Fintype.card I) ≃ I) :
    uniformOrderPMF I σ = (((Fintype.card I).factorial : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hne : Nonempty (Fin (Fintype.card I) ≃ I) := ⟨(Fintype.equivFin I).symm⟩
  have hcard : Fintype.card (Fin (Fintype.card I) ≃ I) = (Fintype.card I).factorial := by
    let e := Fintype.equivFin I
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm,
      Fintype.card_fin]
  rw [uniformOrderPMF_def]
  change @PMF.uniformFintype (Fin (Fintype.card I) ≃ I) _ hne σ = _
  rw [PMF.uniformFintype_apply, hcard]

/-- Along any single linear ordering `σ : Fin n ≃ I`, the marginal contributions of all players
telescope to `v Finset.univ - v ∅`. -/
theorem sum_marginal_orderPred {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (σ : Fin n ≃ I) (v : Finset I → ℝ) :
    ∑ i : I, (v (insert i (orderPred σ i)) - v (orderPred σ i)) = v Finset.univ - v ∅ := by
  rw [← σ.sum_comp]
  let prefixSet : ℕ → Finset I := fun m ↦
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m).map σ.toEmbedding
  have h0 : prefixSet 0 = ∅ := by
    ext x
    simp [prefixSet]
  have hn : prefixSet n = Finset.univ := by
    ext x
    simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ.symm x, (σ.symm x).isLt, σ.apply_symm_apply x⟩⟩
  have hstep : ∀ k : Fin n, orderPred σ (σ k) = prefixSet (k : ℕ) := by
    intro k
    ext x
    simp [prefixSet]
  have hstep_succ : ∀ k : Fin n, insert (σ k) (orderPred σ (σ k)) = prefixSet ((k : ℕ) + 1) := by
    intro k
    ext x
    rw [Finset.mem_insert, mem_orderPred_iff]
    simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro (rfl | hlt)
      · exact ⟨k, Nat.lt_succ_self _, rfl⟩
      · rw [σ.symm_apply_apply] at hlt
        exact ⟨σ.symm x, Nat.lt_succ_of_lt hlt, σ.apply_symm_apply x⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · right
        simpa using hlt
      · left
        congr 1
        exact Fin.ext heq
  have hsum :
      (∑ k : Fin n, (v (insert (σ k) (orderPred σ (σ k))) - v (orderPred σ (σ k)))) =
        ∑ m ∈ Finset.range n, (v (prefixSet (m + 1)) - v (prefixSet m)) := by
    calc
      (∑ k : Fin n, (v (insert (σ k) (orderPred σ (σ k))) - v (orderPred σ (σ k)))) =
          ∑ k : Fin n, (v (prefixSet ((k : ℕ) + 1)) - v (prefixSet (k : ℕ))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hstep_succ k, hstep k]
      _ = ∑ m ∈ Finset.range n, (v (prefixSet (m + 1)) - v (prefixSet m)) :=
            Fin.sum_univ_eq_sum_range (fun m ↦ v (prefixSet (m + 1)) - v (prefixSet m)) n
  rw [hsum, Finset.sum_range_sub (fun m ↦ v (prefixSet m)) n, hn, h0]

/-- Efficiency of Weber's random-order value: for every probability mass function
`μ : PMF (Fin n ≃ I)` and cooperative game `v`, the allocations `randomOrderValue μ v i` sum to
`v Finset.univ - v ∅`. -/
theorem sum_randomOrderValue {I : Type*} [Fintype I] {n : ℕ}
    (μ : PMF (Fin n ≃ I)) (v : Finset I → ℝ) :
    ∑ i : I, randomOrderValue μ v i = v Finset.univ - v ∅ := by
  classical
  simp only [randomOrderValue_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Fin n ≃ I,
      (∑ i : I, (μ σ).toReal * (v (insert i (orderPred σ i)) - v (orderPred σ i))) =
        (μ σ).toReal * (v Finset.univ - v ∅) := by
    intro σ
    rw [← Finset.mul_sum, sum_marginal_orderPred]
  simp_rw [hinner, ← Finset.sum_mul]
  have hpmf : ∑ σ : Fin n ≃ I, (μ σ).toReal = 1 := by
    have htsum : (∑' σ : Fin n ≃ I, μ σ) = ∑ σ : Fin n ≃ I, μ σ :=
      tsum_eq_sum fun σ hσ ↦ (hσ (Finset.mem_univ σ)).elim
    rw [← ENNReal.toReal_sum (fun σ _ ↦ PMF.apply_ne_top μ σ), ← htsum, μ.tsum_coe,
      ENNReal.toReal_one]
  rw [hpmf, one_mul]

end RandomOrderValue

/-! ### The Shapley value and its axiomatic properties -/

section ShapleyValue

/-- Explicit coalition-sum formula for `shapleyValue v i` under `[DecidableEq I]`. -/
@[simp, grind =]
theorem shapleyValue_eq {I : Type*} [Fintype I] [DecidableEq I]
    (v : Finset I → ℝ) (i : I) :
    shapleyValue v i = ∑ S ∈ (Finset.univ.erase i).powerset,
      shapleyWeight (Fintype.card I) S.card * (v (insert i S) - v S) :=
  shapleyValue_def v i

/-- Weber's uniform random-order representation over `Fin n ≃ I` when `n = Fintype.card I`. -/
theorem shapleyValue_eq_perm_avg_of_card_eq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (hn : n = Fintype.card I) (v : Finset I → ℝ) (i : I) :
    shapleyValue v i =
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Fin n ≃ I, (v (insert i (orderPred σ i)) - v (orderPred σ i)) := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin n ≃ I)),
      orderPred σ i ∈ (Finset.univ.erase i).powerset :=
    fun σ _ ↦ Finset.mem_powerset.mpr (orderPred_subset_erase σ i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum, shapleyValue_eq, ← hn]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := fun hmem ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hmem)).1 rfl
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n ≃ I ↦ orderPred σ i = S),
      v (insert i (orderPred σ i)) - v (orderPred σ i) = v (insert i S) - v S :=
    fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_orderPred_eq hn i hi,
    nsmul_eq_mul, shapleyWeight_apply]
  push_cast; ring

/-- Weber's theorem: the Shapley value equals the uniform average of player `i`'s marginal
contributions across all `(Fintype.card I)!` linear orderings `σ : Fin (Fintype.card I) ≃ I`. -/
theorem shapleyValue_eq_uniform_perm_avg {I : Type*} [Fintype I] [DecidableEq I]
    (v : Finset I → ℝ) (i : I) :
    shapleyValue v i =
      ((Fintype.card I).factorial : ℝ)⁻¹ *
        ∑ σ : Fin (Fintype.card I) ≃ I, (v (insert i (orderPred σ i)) - v (orderPred σ i)) :=
  shapleyValue_eq_perm_avg_of_card_eq rfl v i

/-- Permutation-average formula for the Shapley value on `Fin n`: `shapleyValue v i` equals the
uniform average of marginal contributions over `π : Equiv.Perm (Fin n)`. -/
theorem shapleyValue_fin_eq_perm_avg {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue v i =
      (n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (v (insert i (orderPred π i)) - v (orderPred π i)) :=
  shapleyValue_eq_perm_avg_of_card_eq (Fintype.card_fin n).symm v i

/-- The Shapley value equals Weber's random-order value with respect to `PMF.uniformFintype` on
linear orderings `Fin (Fintype.card I) ≃ I`. -/
theorem shapleyValue_eq_randomOrderValue_uniform {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty (Fin (Fintype.card I) ≃ I)] (v : Finset I → ℝ) (i : I) :
    shapleyValue v i =
      randomOrderValue (PMF.uniformFintype (Fin (Fintype.card I) ≃ I)) v i := by
  have hcard : Fintype.card (Fin (Fintype.card I) ≃ I) = (Fintype.card I).factorial := by
    let e := Fintype.equivFin I
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm,
      Fintype.card_fin]
  rw [randomOrderValue_eq, shapleyValue_eq_uniform_perm_avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [PMF.uniformFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- On `Fin n`, the Shapley value equals Weber's random-order value under the uniform
distribution `PMF.uniformFintype (Equiv.Perm (Fin n))`. -/
theorem shapleyValue_fin_eq_randomOrderValue_uniform {n : ℕ}
    (v : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue v i =
      randomOrderValue (PMF.uniformFintype (Equiv.Perm (Fin n))) v i := by
  rw [randomOrderValue_eq, shapleyValue_fin_eq_perm_avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [PMF.uniformFintype_apply, Fintype.card_perm, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Form of Weber's uniform random-order characterization using `uniformOrderPMF I` (requiring
no explicit `Nonempty` witness). -/
theorem shapleyValue_eq_randomOrderValue_uniformOrderPMF {I : Type*} [Fintype I] [DecidableEq I]
    (v : Finset I → ℝ) (i : I) :
    shapleyValue v i = randomOrderValue (uniformOrderPMF I) v i := by
  classical
  have : Nonempty (Fin (Fintype.card I) ≃ I) := ⟨(Fintype.equivFin I).symm⟩
  rw [shapleyValue_eq_randomOrderValue_uniform, uniformOrderPMF_def]
  congr!

/-- Shapley's efficiency theorem: for every cooperative game `v : Finset I → ℝ`, the Shapley
values of all players sum to `v Finset.univ - v ∅`. -/
theorem sum_shapleyValue {I : Type*} [Fintype I] [DecidableEq I] (v : Finset I → ℝ) :
    ∑ i : I, shapleyValue v i = v Finset.univ - v ∅ := by
  simp_rw [shapleyValue_eq_randomOrderValue_uniformOrderPMF]
  exact sum_randomOrderValue (uniformOrderPMF I) v

/-- Efficiency for zero-normalized cooperative games (`v ∅ = 0`): the Shapley values sum to the
grand coalition worth `v Finset.univ`. -/
theorem sum_shapleyValue_of_empty {I : Type*} [Fintype I] [DecidableEq I] {v : Finset I → ℝ}
    (hv : v ∅ = 0) :
    ∑ i : I, shapleyValue v i = v Finset.univ := by
  rw [sum_shapleyValue, hv, sub_zero]

/-- Negation equivariance of the Shapley value. -/
theorem shapleyValue_neg {I : Type*} [Fintype I] [DecidableEq I] (v : Finset I → ℝ) (i : I) :
    shapleyValue (-v) i = -shapleyValue v i := by
  simpa [neg_one_mul] using shapleyValue_smul (-1 : ℝ) v i

/-- Subtraction linearity of the Shapley value. -/
theorem shapleyValue_sub {I : Type*} [Fintype I] [DecidableEq I] (u v : Finset I → ℝ) (i : I) :
    shapleyValue (u - v) i = shapleyValue u i - shapleyValue v i := by
  have hsub : u - v = fun S ↦ u S + (-v) S := rfl
  rw [hsub, shapleyValue_add, shapleyValue_neg, sub_eq_add_neg]

/-- Linearity of the Shapley value across finite sums of cooperative games. -/
theorem shapleyValue_sum {I ι : Type*} [Fintype I] [DecidableEq I] (s : Finset ι)
    (v : ι → Finset I → ℝ) (i : I) :
    shapleyValue (fun S ↦ ∑ a ∈ s, v a S) i = ∑ a ∈ s, shapleyValue (v a) i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hcons :
        (fun S : Finset I ↦ ∑ b ∈ Finset.cons a s ha, v b S) =
          fun S ↦ v a S + ∑ b ∈ s, v b S := by ext S; exact Finset.sum_cons ha
    rw [hcons, shapleyValue_add, ih, Finset.sum_cons ha]

/-- Marginal monotonicity (Young's strong monotonicity): if player `i`'s marginal contribution in
`u` never exceeds that in `v`, then `shapleyValue u i ≤ shapleyValue v i`. -/
theorem shapleyValue_mono {I : Type*} [Fintype I] [DecidableEq I] {u v : Finset I → ℝ} {i : I}
    (h : ∀ S : Finset I, i ∉ S → u (insert i S) - u S ≤ v (insert i S) - v S) :
    shapleyValue u i ≤ shapleyValue v i := by
  rw [shapleyValue_eq, shapleyValue_eq]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hi : i ∉ S := fun hmem ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hmem)).1 rfl
  exact mul_le_mul_of_nonneg_left (h S hi) (shapleyWeight_nonneg _ _)

/-- Nonnegativity of `shapleyValue v i` whenever player `i` has nonnegative marginal
contributions. -/
theorem shapleyValue_nonneg {I : Type*} [Fintype I] [DecidableEq I] {v : Finset I → ℝ} {i : I}
    (h : ∀ S : Finset I, i ∉ S → v S ≤ v (insert i S)) :
    0 ≤ shapleyValue v i := by
  rw [← shapleyValue_zero i]
  exact shapleyValue_mono fun S hi ↦ by simpa using sub_nonneg.mpr (h S hi)

/-- Player `i` is a dummy player in cooperative game `v` if their marginal contribution to every
coalition `S` not containing `i` equals their standalone increment `v {i} - v ∅`. -/
def IsDummyPlayer {I : Type*} [DecidableEq I] (v : Finset I → ℝ) (i : I) : Prop :=
  ∀ S : Finset I, i ∉ S → v (insert i S) - v S = v {i} - v ∅

/-- Definitional equality for `IsDummyPlayer v i`. -/
theorem isDummyPlayer_def {I : Type*} [DecidableEq I] (v : Finset I → ℝ) (i : I) :
    IsDummyPlayer v i = (∀ S : Finset I, i ∉ S → v (insert i S) - v S = v {i} - v ∅) := by rfl

/-- Characterization of `IsDummyPlayer v i` by constant marginal contributions. -/
@[simp, grind =]
theorem isDummyPlayer_iff {I : Type*} [DecidableEq I] {v : Finset I → ℝ} {i : I} :
    IsDummyPlayer v i ↔ ∀ S : Finset I, i ∉ S → v (insert i S) - v S = v {i} - v ∅ := by rfl

/-- Unnormalized dummy-player theorem: if `IsDummyPlayer v i`, then
`shapleyValue v i = v {i} - v ∅`. -/
theorem IsDummyPlayer.shapleyValue_eq_sub {I : Type*} [Fintype I] [DecidableEq I]
    {v : Finset I → ℝ} {i : I} (hd : IsDummyPlayer v i) :
    shapleyValue v i = v {i} - v ∅ := by
  rw [shapleyValue_eq]
  have hterm : ∀ S ∈ (Finset.univ.erase i).powerset,
      shapleyWeight (Fintype.card I) S.card * (v (insert i S) - v S) =
        shapleyWeight (Fintype.card I) S.card * (v {i} - v ∅) := by
    intro S hS
    exact congrArg _ (hd S fun hmem ↦
      (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hmem)).1 rfl)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_shapleyWeight_powerset_erase, one_mul]

/-- Dummy-player axiom for zero-normalized games (`v ∅ = 0`): a dummy player receives their
singleton worth `v {i}`. -/
theorem IsDummyPlayer.shapleyValue_eq {I : Type*} [Fintype I] [DecidableEq I]
    {v : Finset I → ℝ} {i : I} (hd : IsDummyPlayer v i) (hv : v ∅ = 0) :
    shapleyValue v i = v {i} := by
  rw [hd.shapleyValue_eq_sub, hv, sub_zero]

/-- Equivariance (anonymity) of the Shapley value under a bijection `e : I ≃ J` of player sets:
pulling back a game `v : Finset J → ℝ` along `e` maps the Shapley value of `e i` to `i`. -/
theorem shapleyValue_comp_equiv {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (v : Finset J → ℝ) (i : I) :
    shapleyValue (fun S : Finset I ↦ v (S.map e.toEmbedding)) i = shapleyValue v (e i) := by
  have hcard : Fintype.card I = Fintype.card J := Fintype.card_congr e
  rw [shapleyValue_eq_perm_avg_of_card_eq hcard.symm, shapleyValue_eq_uniform_perm_avg]
  congr 1
  let tr : (Fin (Fintype.card J) ≃ I) ≃ (Fin (Fintype.card J) ≃ J) :=
    Equiv.equivCongr (Equiv.refl _) e
  rw [← tr.sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have htr_symm : ∀ y : J, (tr σ).symm y = σ.symm (e.symm y) := fun _ ↦ rfl
  have hpred : (orderPred σ i).map e.toEmbedding = orderPred (tr σ) (e i) := by
    ext y
    rw [Finset.mem_map, mem_orderPred_iff, htr_symm, htr_symm, e.symm_apply_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Equiv.toEmbedding_apply, e.symm_apply_apply]
      exact mem_orderPred_iff.mp hx
    · intro hy
      exact ⟨e.symm y, mem_orderPred_iff.mpr hy, e.apply_symm_apply y⟩
  have hins :
      (insert i (orderPred σ i)).map e.toEmbedding = insert (e i) (orderPred (tr σ) (e i)) := by
    rw [Finset.map_insert, Equiv.toEmbedding_apply, hpred]
  rw [hins, hpred]

/-- Image-based equivariance of the Shapley value under a player bijection `e : I ≃ J`. -/
theorem shapleyValue_comp_image_equiv {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (v : Finset J → ℝ) (i : I) :
    shapleyValue (fun S : Finset I ↦ v (S.image e)) i = shapleyValue v (e i) := by
  have hfun :
      (fun S : Finset I ↦ v (S.image e)) = fun S : Finset I ↦ v (S.map e.toEmbedding) := by
    ext S; rw [Finset.map_eq_image]; rfl
  rw [hfun, shapleyValue_comp_equiv]

private lemma map_swap_eq_self_of_notMem {I : Type*} [DecidableEq I] {S : Finset I} {i j : I}
    (hi : i ∉ S) (hj : j ∉ S) :
    S.map (Equiv.swap i j).toEmbedding = S := by
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyi : y ≠ i := fun h ↦ hi (h ▸ hy)
    have hyj : y ≠ j := fun h ↦ hj (h ▸ hy)
    simpa [Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy
  · intro hx
    have hxi : x ≠ i := fun h ↦ hi (h ▸ hx)
    have hxj : x ≠ j := fun h ↦ hj (h ▸ hx)
    exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩

/-- Shapley's symmetry theorem: if two players `i, j : I` have identical marginal contributions to
every coalition `S` containing neither `i` nor `j`, then `shapleyValue v i = shapleyValue v j`. -/
theorem shapleyValue_eq_of_symmetric {I : Type*} [Fintype I] [DecidableEq I]
    {v : Finset I → ℝ} {i j : I}
    (hsym : ∀ S : Finset I, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) :
    shapleyValue v i = shapleyValue v j := by
  let π : I ≃ I := Equiv.swap i j
  have hinv : (fun T : Finset I ↦ v (T.map π.toEmbedding)) = v := by
    ext T
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · have hmap : T.map π.toEmbedding = T := by
        ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases hyi : y = i
          · subst hyi; simpa [π] using hj
          · by_cases hyj : y = j
            · subst hyj; simpa [π] using hi
            · simpa [π, Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy
        · intro hx
          refine ⟨π x, ?_, π.symm_apply_apply x⟩
          by_cases hxi : x = i
          · subst hxi; simpa [π] using hj
          · by_cases hxj : x = j
            · subst hxj; simpa [π] using hi
            · simpa [π, Equiv.swap_apply_of_ne_of_ne hxi hxj] using hx
      rw [hmap]
    · set S := T.erase i
      have hiS : i ∉ S := Finset.notMem_erase i T
      have hjS : j ∉ S := fun h ↦ hj (Finset.mem_of_mem_erase h)
      rw [(Finset.insert_erase hi).symm, Finset.map_insert, map_swap_eq_self_of_notMem hiS hjS,
        Equiv.toEmbedding_apply, Equiv.swap_apply_left]
      exact (hsym S hiS hjS).symm
    · set S := T.erase j
      have hjS : j ∉ S := Finset.notMem_erase j T
      have hiS : i ∉ S := fun h ↦ hi (Finset.mem_of_mem_erase h)
      rw [(Finset.insert_erase hj).symm, Finset.map_insert, map_swap_eq_self_of_notMem hiS hjS,
        Equiv.toEmbedding_apply, Equiv.swap_apply_right]
      exact hsym S hiS hjS
    · rw [map_swap_eq_self_of_notMem hi hj]
  calc
    shapleyValue v i = shapleyValue (fun T : Finset I ↦ v (T.map π.toEmbedding)) i := by
      rw [hinv]
    _ = shapleyValue v (π i) := shapleyValue_comp_equiv π v i
    _ = shapleyValue v j := by simp [π]

end ShapleyValue

/-! ### Concrete three-player cooperative game examples -/

section Examples

/-- Symmetric three-player cooperative game `v(S) = min(|S|, 2)` modeling a two-seat capacity
cap. -/
def capTwoGame (S : Finset (Fin 3)) : ℝ :=
  (min S.card 2 : ℕ)

/-- Unapplied definitional unfolding of `capTwoGame`. -/
theorem capTwoGame_def : capTwoGame = fun S : Finset (Fin 3) ↦ ((min S.card 2 : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation of `capTwoGame S`. -/
@[simp, grind =]
theorem capTwoGame_apply (S : Finset (Fin 3)) :
    capTwoGame S = ((min S.card 2 : ℕ) : ℝ) := by rfl

/-- Every player in `capTwoGame` receives the non-integer Shapley value `2 / 3`. -/
theorem shapleyValue_capTwoGame (i : Fin 3) : shapleyValue capTwoGame i = 2 / 3 := by
  have hall : ∀ j : Fin 3, shapleyValue capTwoGame j = shapleyValue capTwoGame i := fun j ↦
    shapleyValue_eq_of_symmetric fun S hj hi ↦ by
      simp [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi]
  have hsum : ∑ j : Fin 3, shapleyValue capTwoGame j = 2 := by
    rw [sum_shapleyValue]; norm_num [capTwoGame_apply]
  have hconst :
      (∑ j : Fin 3, shapleyValue capTwoGame j) = 3 * shapleyValue capTwoGame i := by
    rw [Finset.sum_congr rfl fun j _ ↦ hall j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  linarith

/-- Symmetric subadditive three-player cooperative game assigning `0` to `∅`, `2` to singletons,
and `3` to coalitions of size at least `2`. -/
def subadditiveThreeGame (S : Finset (Fin 3)) : ℝ :=
  if S.card = 0 then 0 else if S.card = 1 then 2 else 3

/-- Unapplied definitional unfolding of `subadditiveThreeGame`. -/
theorem subadditiveThreeGame_def :
    subadditiveThreeGame =
      fun S : Finset (Fin 3) ↦ if S.card = 0 then 0 else if S.card = 1 then 2 else 3 := by rfl

/-- Pointwise evaluation of `subadditiveThreeGame S`. -/
@[simp, grind =]
theorem subadditiveThreeGame_apply (S : Finset (Fin 3)) :
    subadditiveThreeGame S = if S.card = 0 then 0 else if S.card = 1 then 2 else 3 := by rfl

/-- Every player in `subadditiveThreeGame` receives Shapley value `1` (strictly less than their
singleton worth `2`, illustrating negative coalition synergy). -/
theorem shapleyValue_subadditiveThreeGame (i : Fin 3) :
    shapleyValue subadditiveThreeGame i = 1 := by
  have hall : ∀ j : Fin 3,
      shapleyValue subadditiveThreeGame j = shapleyValue subadditiveThreeGame i := by
    intro j
    refine shapleyValue_eq_of_symmetric fun S hj hi ↦ ?_
    simp [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi]
  have hsum : ∑ j : Fin 3, shapleyValue subadditiveThreeGame j = 3 := by
    rw [sum_shapleyValue]
    norm_num [subadditiveThreeGame_apply]
  have hconst :
      (∑ j : Fin 3, shapleyValue subadditiveThreeGame j) =
        3 * shapleyValue subadditiveThreeGame i := by
    rw [Finset.sum_congr rfl fun j _ ↦ hall j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  linarith

end Examples

end GameTheory
