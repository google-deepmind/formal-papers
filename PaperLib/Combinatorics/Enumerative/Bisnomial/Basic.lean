module

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-!
# Bisnomial and Capacity-Bounded Composition Coefficients

Enumerative, algebraic, and unimodality theory of capacity-bounded weak composition counts
$R_{\bm{s}}(k)$ and homogeneous bisnomial coefficients $\binom{n}{k}_s = [X^k](1+\dots+X^s)^n$,
built on `Combinatorics.boundedWeakCompositions` and `Polynomial.HasLogConcaveCoeffsAt`.

## Main declarations

- **Elementary integer binomial coefficient**: `PaperLib.Combinatorics.elemChoose`,
  `elemChoose_def`, `elemChoose_natCast`, `elemChoose_of_neg`, `elemChoose_nonneg`,
  `elemChoose_eq_zero_iff`, `elemChoose_pos_iff`, `elemChoose_eq_ring_choose_of_nonneg`,
  `elemChoose_zero_right_of_nonneg`, `elemChoose_succ_succ`, `elemChoose_neg_two_ne_ring_choose`.
- **Rank polynomial, bounded composition counts, and bisnomial coefficients**:
  `PaperLib.Combinatorics.rankPoly`, `rankPoly_def`, `PaperLib.Combinatorics.boundedCompCount`,
  `boundedCompCount_def`, `PaperLib.Combinatorics.bisnomial`, `bisnomial_def`,
  `boundedCompCount_eq_coeff_rankPoly`, `bisnomial_eq_coeff`, `boundedCompCount_equiv`,
  `boundedCompCount_zero`, `boundedCompCount_sum`, `boundedCompCount_eq_zero_of_lt`,
  `boundedCompCount_pos_iff`, `boundedCompCount_eq_zero_iff`, `bisnomial_one_right`,
  `bisnomial_zero_left`, `bisnomial_zero_right`, `bisnomial_zero_mid`, `bisnomial_self_mul`,
  `bisnomial_eq_zero_of_lt`, `bisnomial_pos_iff`, `bisnomial_eq_zero_iff`, `degree_rankPoly_le`,
  `sum_boundedCompCount`, `sum_bisnomial`, `bisnomial_succ`, `boundedCompCount_symm`,
  `bisnomial_symm`.
- **Inclusion--exclusion, stars-and-bars, and sharp summation bounds**:
  `prod_one_sub_X_pow_mul_invOneSubPow`, `boundedCompCount_eq_sum_powerset`,
  `boundedCompCount_eq_sum_proper_powerset`, `card_boundedWeakCompositions_const_self`,
  `bisnomial_eq_sum_range_succ`, `bisnomial_summand_ne_zero_iff`, `bisnomial_eq_sum_min`,
  `bisnomial_eq_sum_div`, `bisnomial_eq_sum_range`, `bisnomial_eq_sum_min_symm`,
  `bisnomial_symm_summand_count_le`.
- **Boundary collapse and alternating binomial identities**: `boundedCompCount_eq_choose_iff`,
  `boundedCompCount_eq_choose_sub_iff`, `bisnomial_eq_choose_of_le`,
  `bisnomial_eq_choose_sub_of_le`, `sum_alternating_choose_mul_choose_eq_zero`,
  `sum_alternating_choose_mul_choose_sub_two_eq`.
- **First differences and coordinate peeling**: `PaperLib.Combinatorics.boundedCompDiff`,
  `boundedCompDiff_def`, `boundedCompDiff_zero`, `boundedCompDiff_succ`,
  `PaperLib.Combinatorics.bisnomialDiff`, `bisnomialDiff_def`, `bisnomialDiff_zero`,
  `bisnomialDiff_succ`, `boundedCompDiff_eq_sum_powerset`, `bisnomialDiff_eq_sum_min`,
  `boundedCompDiff_eq_choose_of_le`, `bisnomialDiff_eq_choose_of_le`, `boundedCompDiff_peel`,
  `bisnomialDiff_eq_sub`.
- **Log-concavity, unimodality, central mode, and strict mode characterization**:
  `rankPoly_hasLogConcaveCoeffsAt`, `boundedCompCount_isLogConcaveFin`,
  `boundedCompCount_isUnimodalFin`, `bisnomial_isLogConcaveFin`, `bisnomial_isUnimodalFin`,
  `boundedCompCount_le_mid`, `bisnomial_le_mid`, `bisnomial_lt_succ_of_lt_half`,
  `bisnomial_eq_max_iff`, `bisnomial_eq_max_iff_of_even`, `bisnomial_eq_max_iff_of_odd`.

## References

- J. E. Freund, *Restricted Occupancy Theory—A Generalization of Pascal's Triangle*, Amer. Math.
  Monthly **63** (1956), no. 1, 20–27, doi:10.1080/00029890.1956.11988751.
- R. P. Stanley, *Log-Concave and Unimodal Sequences in Algebra, Combinatorics, and Geometry*,
  Ann. New York Acad. Sci. **576** (1989), 500–535, doi:10.1111/j.1749-6632.1989.tb16434.x.
- F. Brenti, *Unimodal, log-concave and Pólya frequency sequences in combinatorics*, Mem. Amer.
  Math. Soc. **81** (1989), no. 413, doi:10.1090/memo/0413.
- L. Comtet, *Advanced Combinatorics*, D. Reidel, Dordrecht, 1974, doi:10.1007/978-94-010-2196-8.
- G. E. Andrews, *The Theory of Partitions*, Cambridge Univ. Press, 1984,
  doi:10.1017/cbo9780511608650.
* Xiang-dong Hou, *Some Algebraic Questions about the Reed-Muller Code*, arXiv:2209.00169 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Polynomial
open Combinatorics

namespace PaperLib.Combinatorics

/-! ### 1. Elementary Integer Binomial Coefficient -/

section ElemChoose

/-- Elementary integer binomial coefficient $\binom{u}{v}_{\mathrm{elem}}$: equals
$\binom{u}{v} \in \mathbb{Z}$ for $u \ge 0$ and vanishes for $u < 0$. -/
def elemChoose (u : ℤ) (v : ℕ) : ℤ :=
  if 0 ≤ u then (u.toNat.choose v : ℤ) else 0

/-- Definitional equation for `PaperLib.Combinatorics.elemChoose`. -/
theorem elemChoose_def (u : ℤ) (v : ℕ) :
    elemChoose u v = if 0 ≤ u then (u.toNat.choose v : ℤ) else 0 := by rfl

@[simp, grind =]
theorem elemChoose_natCast (n k : ℕ) : elemChoose (n : ℤ) k = (n.choose k : ℤ) := by
  simp [elemChoose]

@[simp, grind =]
theorem elemChoose_of_neg {u : ℤ} (hu : u < 0) (v : ℕ) : elemChoose u v = 0 := by
  simp [elemChoose, not_le.mpr hu]

/-- `elemChoose` is always nonnegative. -/
theorem elemChoose_nonneg (u : ℤ) (v : ℕ) : 0 ≤ elemChoose u v := by
  rw [elemChoose_def]; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Exact vanishing characterization: `elemChoose u v = 0` iff `u < v`. -/
theorem elemChoose_eq_zero_iff (u : ℤ) (v : ℕ) : elemChoose u v = 0 ↔ u < (v : ℤ) := by
  rw [elemChoose_def]; split_ifs with hu
  · rw [Nat.cast_eq_zero, Nat.choose_eq_zero_iff]; omega
  · simp only [true_iff]; omega

/-- Exact positivity characterization: `0 < elemChoose u v` iff `v ≤ u`. -/
theorem elemChoose_pos_iff (u : ℤ) (v : ℕ) : 0 < elemChoose u v ↔ (v : ℤ) ≤ u := by
  refine ⟨fun hpos ↦ by
    by_contra hlt; exact ne_of_gt hpos ((elemChoose_eq_zero_iff u v).mpr (not_le.mp hlt)),
    fun hle ↦ lt_of_le_of_ne (elemChoose_nonneg u v)
      (Ne.symm fun h0 ↦ not_lt.mpr hle ((elemChoose_eq_zero_iff u v).mp h0))⟩

/-- On nonnegative integers, `elemChoose` agrees with `Ring.choose`. -/
theorem elemChoose_eq_ring_choose_of_nonneg {u : ℤ} (hu : 0 ≤ u) (v : ℕ) :
    elemChoose u v = Ring.choose u v := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu
  rw [elemChoose_natCast, Ring.choose_natCast]

/-- For `u ≥ 0`, `elemChoose u 0 = 1`. -/
theorem elemChoose_zero_right_of_nonneg {u : ℤ} (hu : 0 ≤ u) : elemChoose u 0 = 1 := by
  simp [elemChoose, hu]

/-- Global Pascal recurrence for `elemChoose`, valid for all `u : ℤ` and `v : ℕ`. -/
theorem elemChoose_succ_succ (u : ℤ) (v : ℕ) :
    elemChoose (u + 1) (v + 1) = elemChoose u v + elemChoose u (v + 1) := by
  by_cases hu : 0 ≤ u
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, elemChoose_natCast, elemChoose_natCast,
      elemChoose_natCast, Nat.choose_succ_succ, Nat.cast_add]
  · have hlt : u < 0 := not_le.mp hu
    rw [elemChoose_of_neg hlt, elemChoose_of_neg hlt, add_zero]
    exact (elemChoose_eq_zero_iff (u + 1) (v + 1)).mpr (by omega)

/-- Separation witness distinguishing the elementary truncation convention from `Ring.choose`:
`elemChoose (-2) 2 = 0` whereas `Ring.choose (-2 : ℤ) 2 = 3`. -/
theorem elemChoose_neg_two_ne_ring_choose :
    elemChoose (-2) 2 = 0 ∧ Ring.choose (-2 : ℤ) 2 = 3 ∧
      elemChoose (-2) 2 ≠ Ring.choose (-2 : ℤ) 2 := by
  have h1 : elemChoose (-2) 2 = 0 := elemChoose_of_neg (by decide) 2
  have h2 : Ring.choose (-2 : ℤ) 2 = 3 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, Ring.choose_neg,
      show ((2 : ℕ) : ℤ) + (2 : ℕ) - 1 = ((3 : ℕ) : ℤ) by norm_num, Ring.choose_natCast]
    decide
  exact ⟨h1, h2, by rw [h1, h2]; decide⟩

end ElemChoose

/-! ### 2. Rank Polynomial, Bounded Composition Counts, and Bisnomial Coefficients -/

section RankPolyAndBisnomial

variable {ι : Type*} [Fintype ι]

/-- The rank generating polynomial $\prod_{i \in \iota} \sum_{j = 0}^{s_i} X^j \in \mathbb{N}[X]$
of the product chain $\prod_{i \in \iota} \{0, \dots, s_i\}$. -/
noncomputable def rankPoly (s : ι → ℕ) : Polynomial ℕ :=
  ∏ i, ∑ j ∈ Finset.range (s i + 1), Polynomial.X ^ j

/-- Definitional equation for `PaperLib.Combinatorics.rankPoly`. -/
theorem rankPoly_def (s : ι → ℕ) :
    rankPoly s = ∏ i, ∑ j ∈ Finset.range (s i + 1), Polynomial.X ^ j := by rfl

/-- The number $R_{\bm{s}}(k)$ of capacity-bounded weak compositions of `k` bounded by `s`. -/
noncomputable def boundedCompCount (s : ι → ℕ) (k : ℕ) : ℕ :=
  #(boundedWeakCompositions s k)

/-- Definitional equation for `PaperLib.Combinatorics.boundedCompCount`. -/
theorem boundedCompCount_def (s : ι → ℕ) (k : ℕ) :
    boundedCompCount s k = #(boundedWeakCompositions s k) := by rfl

/-- The homogeneous bisnomial coefficient $\binom{n}{k}_s$, equal to the number of $n$-tuples
in $\{0, \dots, s\}^n$ summing to $k$. -/
noncomputable def bisnomial (n k s : ℕ) : ℕ :=
  boundedCompCount (fun _ : Fin n ↦ s) k

/-- Definitional equation for `PaperLib.Combinatorics.bisnomial`. -/
theorem bisnomial_def (n k s : ℕ) :
    bisnomial n k s = boundedCompCount (fun _ : Fin n ↦ s) k := by rfl

/-- Coefficient extraction: `boundedCompCount s k = (rankPoly s).coeff k`. -/
theorem boundedCompCount_eq_coeff_rankPoly (s : ι → ℕ) (k : ℕ) :
    boundedCompCount s k = (rankPoly s).coeff k := by
  classical
  rw [boundedCompCount_def, boundedWeakCompositions_def, rankPoly_def,
    Finset.prod_univ_sum (fun i ↦ Finset.range (s i + 1))
      (fun _ j ↦ (Polynomial.X : Polynomial ℕ) ^ j),
    ← Polynomial.lcoeff_apply, map_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow]
  by_cases h : ∑ i, x i = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Coefficient extraction for homogeneous bisnomial coefficients:
$\binom{n}{k}_s = [X^k] (1 + X + \dots + X^s)^n$. -/
theorem bisnomial_eq_coeff (n k s : ℕ) :
    bisnomial n k s =
      ((∑ j ∈ Finset.range (s + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ n).coeff k := by
  rw [bisnomial_def, boundedCompCount_eq_coeff_rankPoly, rankPoly_def, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Reindexing invariance of `boundedCompCount` along `e : ι ≃ κ`. -/
theorem boundedCompCount_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (s : κ → ℕ) (k : ℕ) :
    boundedCompCount (s ∘ e) k = boundedCompCount s k :=
  card_boundedWeakCompositions_equiv e s k

@[simp, grind =]
theorem boundedCompCount_zero (s : ι → ℕ) : boundedCompCount s 0 = 1 :=
  card_boundedWeakCompositions_zero s

/-- At full capacity `k = ∑ i, s i`, `boundedCompCount s (∑ i, s i) = 1`. -/
theorem boundedCompCount_sum (s : ι → ℕ) : boundedCompCount s (∑ i, s i) = 1 := by
  rw [boundedCompCount_def, boundedWeakCompositions_sum, Finset.card_singleton]

/-- Vanishing above total capacity: `boundedCompCount s k = 0` when `∑ i, s i < k`. -/
theorem boundedCompCount_eq_zero_of_lt {s : ι → ℕ} {k : ℕ} (h : ∑ i, s i < k) :
    boundedCompCount s k = 0 :=
  card_boundedWeakCompositions_eq_zero_of_sum_lt h

/-- Exact positivity support of `boundedCompCount`: positive iff `k ≤ ∑ i, s i`. -/
theorem boundedCompCount_pos_iff (s : ι → ℕ) (k : ℕ) :
    0 < boundedCompCount s k ↔ k ≤ ∑ i, s i := by
  rw [boundedCompCount_def, Finset.card_pos, boundedWeakCompositions_nonempty_iff]

/-- Exact vanishing characterization of `boundedCompCount`: zero iff `∑ i, s i < k`. -/
theorem boundedCompCount_eq_zero_iff (s : ι → ℕ) (k : ℕ) :
    boundedCompCount s k = 0 ↔ ∑ i, s i < k := by
  have := boundedCompCount_pos_iff s k; omega

@[simp, grind =]
theorem bisnomial_one_right (n k : ℕ) : bisnomial n k 1 = n.choose k := by
  rw [bisnomial_def, boundedCompCount_def, card_boundedWeakCompositions_const_one, Fintype.card_fin]

@[simp, grind =]
theorem bisnomial_zero_left (k s : ℕ) : bisnomial 0 k s = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact boundedCompCount_zero _
  · exact boundedCompCount_eq_zero_of_lt (by simp; omega)

@[simp, grind =]
theorem bisnomial_zero_right (n k : ℕ) : bisnomial n k 0 = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact boundedCompCount_zero _
  · exact boundedCompCount_eq_zero_of_lt (by simp; omega)

@[simp, grind =]
theorem bisnomial_zero_mid (n s : ℕ) : bisnomial n 0 s = 1 := boundedCompCount_zero _

/-- At full capacity `k = n * s`, `bisnomial n (n * s) s = 1`. -/
@[simp, grind =]
theorem bisnomial_self_mul (n s : ℕ) : bisnomial n (n * s) s = 1 := by
  simpa [bisnomial_def] using boundedCompCount_sum (fun _ : Fin n ↦ s)

/-- Vanishing above `n * s`: `bisnomial n k s = 0` whenever `n * s < k`. -/
theorem bisnomial_eq_zero_of_lt {n k s : ℕ} (h : n * s < k) : bisnomial n k s = 0 :=
  boundedCompCount_eq_zero_of_lt (by simpa using h)

/-- Exact positivity support of `bisnomial`: `0 < bisnomial n k s` iff `k ≤ n * s`. -/
theorem bisnomial_pos_iff (n k s : ℕ) : 0 < bisnomial n k s ↔ k ≤ n * s := by
  rw [bisnomial_def, boundedCompCount_pos_iff]; simp

/-- Exact vanishing characterization of `bisnomial`: `bisnomial n k s = 0` iff `n * s < k`. -/
theorem bisnomial_eq_zero_iff (n k s : ℕ) : bisnomial n k s = 0 ↔ n * s < k := by
  have := bisnomial_pos_iff n k s; omega

private lemma degree_geom_sum_le (R : Type*) [Semiring R] (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (Polynomial.X : Polynomial R) ^ j).degree ≤ (m : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun j hj ↦ ?_)
  exact (Polynomial.degree_X_pow_le j).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Degree bound for the rank polynomial: `(rankPoly s).degree ≤ ∑ i, s i`. -/
theorem degree_rankPoly_le (s : ι → ℕ) :
    (rankPoly s).degree ≤ ((∑ i, s i : ℕ) : WithBot ℕ) := by
  rw [rankPoly_def]
  calc
    (∏ i, ∑ j ∈ Finset.range (s i + 1), (Polynomial.X : Polynomial ℕ) ^ j).degree
      ≤ ∑ i, (∑ j ∈ Finset.range (s i + 1), (Polynomial.X : Polynomial ℕ) ^ j).degree :=
        Polynomial.degree_prod_le _ _
    _ ≤ ∑ i, (s i : WithBot ℕ) := Finset.sum_le_sum fun i _ ↦ degree_geom_sum_le ℕ (s i)
    _ = ((∑ i, s i : ℕ) : WithBot ℕ) := by simp

/-- Row-sum identity: $\sum_{k = 0}^{\sum_i s_i} R_{\bm{s}}(k) = \prod_i (s_i + 1)$. -/
theorem sum_boundedCompCount (s : ι → ℕ) :
    ∑ k ∈ Finset.range ((∑ i, s i) + 1), boundedCompCount s k = ∏ i, (s i + 1) := by
  have hnatDeg : (rankPoly s).natDegree < (∑ i, s i) + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (degree_rankPoly_le s))
  calc
    ∑ k ∈ Finset.range ((∑ i, s i) + 1), boundedCompCount s k
      = ∑ k ∈ Finset.range ((∑ i, s i) + 1), (rankPoly s).coeff k * 1 ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [boundedCompCount_eq_coeff_rankPoly, one_pow, mul_one]
    _ = (rankPoly s).eval 1 := (Polynomial.eval_eq_sum_range' hnatDeg 1).symm
    _ = ∏ i, (s i + 1) := by
        rw [rankPoly_def, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← Polynomial.coe_evalRingHom, map_sum]; simp

/-- Row-sum identity for homogeneous bisnomial coefficients:
$\sum_{k = 0}^{n s} \binom{n}{k}_s = (s + 1)^n$. -/
theorem sum_bisnomial (n s : ℕ) :
    ∑ k ∈ Finset.range (n * s + 1), bisnomial n k s = (s + 1) ^ n := by
  simpa [bisnomial_def] using sum_boundedCompCount (fun _ : Fin n ↦ s)

/-- Longitudinal recurrence for homogeneous bisnomial coefficients:
$\binom{n + 1}{k}_s = \sum_{j = 0}^{s} \binom{n}{k - j}_s$. -/
theorem bisnomial_succ (n k s : ℕ) :
    bisnomial (n + 1) k s =
      ∑ j ∈ Finset.range (s + 1), if j ≤ k then bisnomial n (k - j) s else 0 := by
  rw [bisnomial_eq_coeff, pow_succ', Finset.sum_mul, ← Polynomial.lcoeff_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul', bisnomial_eq_coeff]

/-- Complement symmetry: for `k ≤ ∑ i, s i`,
$R_{\bm{s}}\!\left(\sum_i s_i - k\right) = R_{\bm{s}}(k)$. -/
theorem boundedCompCount_symm {s : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, s i) :
    boundedCompCount s ((∑ i, s i) - k) = boundedCompCount s k := by
  rw [boundedCompCount_def, boundedCompCount_def]
  have hcompl : ∀ {x : ι → ℕ} {r : ℕ}, x ∈ boundedWeakCompositions s r →
      (fun i ↦ s i - x i) ∈ boundedWeakCompositions s ((∑ i, s i) - r) := by
    intro x r hx
    rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
    refine mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ Nat.sub_le _ _, ?_⟩
    have hadd : (∑ i, (s i - x i)) + ∑ i, x i = ∑ i, s i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    omega
  refine Finset.card_bij (fun x _ ↦ fun i ↦ s i - x i)
    (fun _ hx ↦ by simpa [Nat.sub_sub_self hk] using hcompl hx) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := (mem_boundedWeakCompositions_iff.mp hx₁).1
    have h2 := (mem_boundedWeakCompositions_iff.mp hx₂).1
    funext i
    have hi : s i - x₁ i = s i - x₂ i := congrFun h i
    have := h1 i; have := h2 i; omega
  · intro y hy
    refine ⟨fun i ↦ s i - y i, hcompl hy, funext fun i ↦ ?_⟩
    change s i - (s i - y i) = y i
    have := (mem_boundedWeakCompositions_iff.mp hy).1 i; omega

/-- Complement symmetry for homogeneous bisnomial coefficients: for `k ≤ n * s`,
$\binom{n}{n s - k}_s = \binom{n}{k}_s$. -/
theorem bisnomial_symm {n k s : ℕ} (hk : k ≤ n * s) :
    bisnomial n (n * s - k) s = bisnomial n k s := by
  simpa [bisnomial_def] using boundedCompCount_symm (s := fun _ : Fin n ↦ s) (by simpa using hk)

end RankPolyAndBisnomial

/-! ### 3. Inclusion--Exclusion, Stars-and-Bars, and Sharp Summation Bounds -/

section InclusionExclusion

/-- Generating-function factorization in $\mathbb{Z}[\![X]\!]$:
$\bigl(\prod_{i \in \iota} (1 - X^{s_i + 1})\bigr) (1 - X)^{-|\iota|} = R_{\bm{s}}(X)$. -/
theorem prod_one_sub_X_pow_mul_invOneSubPow {ι : Type*} [Fintype ι] (s : ι → ℕ) :
    (∏ i : ι, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (s i + 1))) *
        (PowerSeries.invOneSubPow ℤ (Fintype.card ι)).val =
      (((rankPoly s).map (Nat.castRingHom ℤ) : Polynomial ℤ) : PowerSeries ℤ) := by
  have hmap : (rankPoly s).map (Nat.castRingHom ℤ) =
      ∏ i : ι, ∑ j ∈ Finset.range (s i + 1), (Polynomial.X : Polynomial ℤ) ^ j := by
    rw [rankPoly_def, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
  have hprod :
      (1 - (PowerSeries.X : PowerSeries ℤ)) ^ Fintype.card ι *
          (((rankPoly s).map (Nat.castRingHom ℤ) : Polynomial ℤ) : PowerSeries ℤ) =
        ∏ i : ι, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (s i + 1)) := by
    rw [hmap, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod,
      show (1 - (PowerSeries.X : PowerSeries ℤ)) ^ Fintype.card ι =
        ∏ _i : ι, (1 - (PowerSeries.X : PowerSeries ℤ)) by
      rw [Finset.prod_const, Finset.card_univ], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      rw [mul_comm, geom_sum_mul_neg]
  rw [← hprod, mul_comm ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ Fintype.card ι), mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.inv_val, mul_one]

private lemma prod_one_sub_eq_sum_powerset {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (f : ι → R) :
    ∏ i : ι, (1 - f i) = ∑ I : Finset ι, (-1 : R) ^ #I * ∏ i ∈ I, f i := by
  classical
  have h : ∏ i : ι, (1 - f i) = ∏ i ∈ (Finset.univ : Finset ι), ((-f i) + 1) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [h, Finset.prod_add]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma invOneSubPow_mul_X_pow_coeff {n : ℕ} (hn : 1 ≤ n) (m k : ℕ) :
    PowerSeries.coeff k
        ((PowerSeries.X : PowerSeries ℤ) ^ m * (PowerSeries.invOneSubPow ℤ n).val) =
      elemChoose ((k : ℤ) - (m : ℤ) + ((n - 1 : ℕ) : ℤ)) (n - 1) := by
  have hval := PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (S := ℤ) (d := n)
    (by omega)
  rw [hval, PowerSeries.coeff_X_pow_mul']
  split_ifs with hmk
  · rw [PowerSeries.coeff_mk, show (k : ℤ) - (m : ℤ) + ((n - 1 : ℕ) : ℤ) =
        ((n - 1 + (k - m) : ℕ) : ℤ) by omega, elemChoose_natCast]
  · exact ((elemChoose_eq_zero_iff _ _).mpr (by omega)).symm

private lemma sum_finset_card_group (n : ℕ) (g : ℕ → ℤ) :
    ∑ I : Finset (Fin n), g #I = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * g j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : Finset (Fin n) ↦ #I)
      (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ #I = j) =
        (Finset.univ : Finset (Fin n)).powersetCard j := by
      ext I; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro I _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I))

private lemma sum_range_elemChoose_eq_sum_min (n k s r : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) *
          elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + (r : ℤ)) r =
      ∑ j ∈ Finset.range (min n (k / (s + 1)) + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((k - j * (s + 1) + r).choose r : ℤ) := by
  symm
  calc
    ∑ j ∈ Finset.range (min n (k / (s + 1)) + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((k - j * (s + 1) + r).choose r : ℤ)
      = ∑ j ∈ Finset.range (min n (k / (s + 1)) + 1),
          (-1 : ℤ) ^ j * (n.choose j : ℤ) *
            elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + (r : ℤ)) r := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff,
          Nat.le_div_iff_mul_le (Nat.succ_pos s)] at hj
        have harg : (k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + (r : ℤ) =
            ((k - j * (s + 1) + r : ℕ) : ℤ) := by
          have hle' : ((j * (s + 1) : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hj.2
          have hcast : ((j * (s + 1) : ℕ) : ℤ) = (j : ℤ) * ((s : ℤ) + 1) := by push_cast; ring
          omega
        rw [harg, elemChoose_natCast]
    _ = ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ j * (n.choose j : ℤ) *
            elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + (r : ℤ)) r := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) ?_
        intro j hj hjnot
        rw [Finset.mem_range, Nat.lt_succ_iff] at hj hjnot
        have hgt : k / (s + 1) < j := by omega
        have hlt : k < j * (s + 1) := by
          by_contra hle
          exact not_le_of_gt hgt ((Nat.le_div_iff_mul_le (Nat.succ_pos s)).mpr (not_lt.mp hle))
        have hlt' : (k : ℤ) < (j : ℤ) * ((s : ℤ) + 1) := by exact_mod_cast hlt
        rw [(elemChoose_eq_zero_iff _ _).mpr (by linarith [hlt']), mul_zero]

/-- Global inhomogeneous inclusion--exclusion formula for capacity-bounded weak compositions:
for every nonempty finite `ι` (`n = Fintype.card ι`) and every `k : ℕ`,
$$R_{\bm{s}}(k) = \sum_{I \subseteq \iota} (-1)^{|I|}
  \binom{k - \sum_{i \in I} (s_i + 1) + n - 1}{n - 1}_{\mathrm{elem}}.$$ -/
theorem boundedCompCount_eq_sum_powerset {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ι → ℕ) (k : ℕ) :
    (boundedCompCount s k : ℤ) =
      ∑ I : Finset ι,
        (-1 : ℤ) ^ #I *
          elemChoose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
            (Fintype.card ι - 1) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hgf := congrArg (PowerSeries.coeff k) (prod_one_sub_X_pow_mul_invOneSubPow s)
  rw [Polynomial.coeff_coe, Polynomial.coeff_map, ← boundedCompCount_eq_coeff_rankPoly] at hgf
  rw [show (boundedCompCount s k : ℤ) = (Nat.castRingHom ℤ) (boundedCompCount s k) by rfl,
    ← hgf, prod_one_sub_eq_sum_powerset, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, mul_assoc,
    show (-1 : PowerSeries ℤ) ^ #I = PowerSeries.C ((-1 : ℤ) ^ #I) by simp,
    PowerSeries.coeff_C_mul, invOneSubPow_mul_X_pow_coeff hcard]
  congr 2; push_cast; rfl

/-- Proper-subset inclusion--exclusion formula: when `k ≤ ∑ i, s i`, the full-set term `I = univ`
vanishes so the sum restricts to proper subsets `I ⊂ ι`. -/
theorem boundedCompCount_eq_sum_proper_powerset {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {s : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, s i) :
    (boundedCompCount s k : ℤ) =
      ∑ I ∈ (Finset.univ : Finset (Finset ι)).erase Finset.univ,
        (-1 : ℤ) ^ #I *
          elemChoose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
            (Fintype.card ι - 1) := by
  rw [boundedCompCount_eq_sum_powerset, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
  have htop :
      elemChoose ((k : ℤ) - ∑ i : ι, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
          (Fintype.card ι - 1) = 0 := by
    rw [elemChoose_eq_zero_iff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hsum : (k : ℤ) ≤ ∑ i : ι, (s i : ℤ) := by exact_mod_cast hk
    omega
  rw [htop, mul_zero, zero_add]

/-- Stars-and-bars count: for `1 ≤ n`, `#(boundedWeakCompositions (fun _ : Fin n ↦ k) k) =
(k + n - 1).choose (n - 1)`. -/
theorem card_boundedWeakCompositions_const_self {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    #(boundedWeakCompositions (fun _ : Fin n ↦ k) k) = (k + n - 1).choose (n - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hz : (boundedCompCount (fun _ : Fin n ↦ k) k : ℤ) = ((k + n - 1).choose (n - 1) : ℤ) := by
    rw [boundedCompCount_eq_sum_powerset, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, sub_zero, Fintype.card_fin]
      rw [show (k : ℤ) + ((n - 1 : ℕ) : ℤ) = ((k + n - 1 : ℕ) : ℤ) by omega, elemChoose_natCast]
    · intro I _ hIne
      have hpos : 1 ≤ #I := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hIne)
      have hzero :
          elemChoose ((k : ℤ) - ∑ _i ∈ I, ((k : ℤ) + 1) + ((Fintype.card (Fin n) - 1 : ℕ) : ℤ))
              (Fintype.card (Fin n) - 1) = 0 := by
        rw [elemChoose_eq_zero_iff, Finset.sum_const, nsmul_eq_mul]
        have h1 : (1 : ℤ) * ((k : ℤ) + 1) ≤ (#I : ℤ) * ((k : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpos) (by omega)
        linarith
      rw [hzero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact_mod_cast hz

/-- Global homogeneous inclusion--exclusion sum over `j ∈ Finset.range (n + 1)`. -/
theorem bisnomial_eq_sum_range_succ {n : ℕ} (hn : 1 ≤ n) (k s : ℕ) :
    (bisnomial n k s : ℤ) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) *
          elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [bisnomial_def, boundedCompCount_eq_sum_powerset]
  have hcongr :
      ∑ I : Finset (Fin n),
          (-1 : ℤ) ^ #I *
            elemChoose ((k : ℤ) - ∑ _i ∈ I, ((s : ℤ) + 1) + ((Fintype.card (Fin n) - 1 : ℕ) : ℤ))
              (Fintype.card (Fin n) - 1) =
        ∑ I : Finset (Fin n),
          (-1 : ℤ) ^ #I *
            elemChoose ((k : ℤ) - (#I : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1) :=
    Finset.sum_congr rfl fun I _ ↦ by simp [Finset.sum_const]
  rw [hcongr, sum_finset_card_group n (fun j ↦ (-1 : ℤ) ^ j *
    elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1))]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact nonzero support of the homogeneous inclusion--exclusion summand:
the `j`-th term is nonzero iff `j ≤ min n (k / (s + 1))`. -/
theorem bisnomial_summand_ne_zero_iff (n k s j : ℕ) :
    (-1 : ℤ) ^ j * (n.choose j : ℤ) *
        elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1) ≠ 0 ↔
      j ≤ min n (k / (s + 1)) := by
  have hpow : (-1 : ℤ) ^ j ≠ 0 := pow_ne_zero j (by decide)
  rw [mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hpow, Nat.cast_ne_zero, ne_eq,
    Nat.choose_eq_zero_iff, not_lt, ne_eq, elemChoose_eq_zero_iff, not_lt, le_min_iff,
    Nat.le_div_iff_mul_le (Nat.succ_pos s)]
  refine ⟨fun ⟨hjn, hle⟩ ↦ ⟨hjn, by
      have hmul : (j : ℤ) * ((s : ℤ) + 1) ≤ (k : ℤ) := by linarith [hle]
      exact_mod_cast hmul⟩,
    fun ⟨hjn, hmul⟩ ↦ ⟨hjn, by
      have hmul' : (j : ℤ) * ((s : ℤ) + 1) ≤ (k : ℤ) := by exact_mod_cast hmul
      linarith [hmul']⟩⟩

/-- Global sharp homogeneous inclusion--exclusion formula truncated at `min n (k / (s + 1))`. -/
theorem bisnomial_eq_sum_min {n : ℕ} (hn : 1 ≤ n) (k s : ℕ) :
    (bisnomial n k s : ℤ) =
      ∑ j ∈ Finset.range (min n (k / (s + 1)) + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((k - j * (s + 1) + n - 1).choose (n - 1) : ℤ) := by
  rw [bisnomial_eq_sum_range_succ hn, sum_range_elemChoose_eq_sum_min]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show k - j * (s + 1) + (n - 1) =
    k - j * (s + 1) + n - 1 by omega]

/-- Homogeneous inclusion--exclusion formula in range `0 ≤ j ≤ ⌊k / (s + 1)⌋` for `k ≤ n * s`. -/
theorem bisnomial_eq_sum_div {n : ℕ} (hn : 1 ≤ n) {k s : ℕ} (hk : k ≤ n * s) :
    (bisnomial n k s : ℤ) =
      ∑ j ∈ Finset.range (k / (s + 1) + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((k - j * (s + 1) + n - 1).choose (n - 1) : ℤ) := by
  have hdiv : k / (s + 1) ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos s)]; nlinarith
  rw [bisnomial_eq_sum_min hn, min_eq_right hdiv]

/-- Homogeneous proper-index inclusion--exclusion formula over `j ∈ Finset.range n` for
`k ≤ n * s`. -/
theorem bisnomial_eq_sum_range {n : ℕ} (hn : 1 ≤ n) {k s : ℕ} (hk : k ≤ n * s) :
    (bisnomial n k s : ℤ) =
      ∑ j ∈ Finset.range n,
        (-1 : ℤ) ^ j * (n.choose j : ℤ) *
          elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1) := by
  rw [bisnomial_eq_sum_range_succ hn, Finset.sum_range_succ]
  have htop : elemChoose ((k : ℤ) - (n : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1) = 0 := by
    rw [elemChoose_eq_zero_iff]
    have hk' : (k : ℤ) ≤ (n : ℤ) * (s : ℤ) := by exact_mod_cast hk
    linarith [hk']
  rw [htop, mul_zero, add_zero]

/-- Complement-shortened homogeneous inclusion--exclusion formula using `k* = min k (n * s - k)`. -/
theorem bisnomial_eq_sum_min_symm {n : ℕ} (hn : 1 ≤ n) {k s : ℕ} (hk : k ≤ n * s) :
    (bisnomial n k s : ℤ) =
      ∑ j ∈ Finset.range (min k (n * s - k) / (s + 1) + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) *
          ((min k (n * s - k) - j * (s + 1) + n - 1).choose (n - 1) : ℤ) := by
  rcases le_total k (n * s - k) with hle | hge
  · rw [min_eq_left hle]; exact bisnomial_eq_sum_div hn hk
  · rw [min_eq_right hge, ← bisnomial_symm hk]; exact bisnomial_eq_sum_div hn (Nat.sub_le _ _)

/-- Upper bound on the number of terms in the complement-shortened homogeneous formula:
`min k (n * s - k) / (s + 1) + 1 ≤ (n * s) / (2 * (s + 1)) + 1`. -/
theorem bisnomial_symm_summand_count_le (n k s : ℕ) :
    min k (n * s - k) / (s + 1) + 1 ≤ (n * s) / (2 * (s + 1)) + 1 := by
  have hmin : min k (n * s - k) ≤ n * s / 2 := by
    rcases le_total k (n * s - k) with hle | hge
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hge]; omega
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.succ_le_succ (Nat.div_le_div_right hmin)

end InclusionExclusion

/-! ### 4. Boundary Collapse and Alternating Binomial Identities -/

section BoundaryCollapse

/-- Lower boundary figurate collapse characterization: for nonempty `ι` (`n = Fintype.card ι`),
$R_{\bm{s}}(k) = \binom{k + n - 1}{n - 1}$ iff $k \le s_i$ for every $i \in \iota$. -/
theorem boundedCompCount_eq_choose_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ι → ℕ) (k : ℕ) :
    boundedCompCount s k = (k + Fintype.card ι - 1).choose (Fintype.card ι - 1) ↔
      ∀ i, k ≤ s i := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hfull : boundedCompCount (fun _ : ι ↦ k) k =
      (k + Fintype.card ι - 1).choose (Fintype.card ι - 1) := by
    rw [← boundedCompCount_equiv (Fintype.equivFin ι).symm (fun _ : ι ↦ k) k]
    exact card_boundedWeakCompositions_const_self hcard k
  have hsub : boundedWeakCompositions s k ⊆ boundedWeakCompositions (fun _ : ι ↦ k) k := by
    intro x hx
    rcases mem_boundedWeakCompositions_iff.mp hx with ⟨_, hsum⟩
    exact mem_boundedWeakCompositions_iff.mpr
      ⟨fun i ↦ hsum ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j)) (Finset.mem_univ i), hsum⟩
  rw [← hfull, boundedCompCount_def, boundedCompCount_def]
  constructor
  · intro heq i
    classical
    have hset : boundedWeakCompositions s k = boundedWeakCompositions (fun _ : ι ↦ k) k :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
    let x : ι → ℕ := Function.update 0 i k
    have hx : x ∈ boundedWeakCompositions (fun _ : ι ↦ k) k :=
      mem_boundedWeakCompositions_iff.mpr
        ⟨fun j ↦ by by_cases hj : j = i <;> simp [x, hj], by simp [x, Finset.sum_update_of_mem]⟩
    rw [← hset, mem_boundedWeakCompositions_iff] at hx
    simpa [x] using hx.1 i
  · intro hle
    have hset : boundedWeakCompositions s k = boundedWeakCompositions (fun _ : ι ↦ k) k :=
      Finset.Subset.antisymm hsub fun x hx ↦ by
        rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hxk, hsum⟩
        exact mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ le_trans (hxk i) (hle i), hsum⟩
    rw [hset]

/-- Upper boundary figurate collapse characterization: for nonempty `ι` (`n = Fintype.card ι`) and
`k ≤ ∑ i, s i`, $R_{\bm{s}}(k) = \binom{\sum_i s_i - k + n - 1}{n - 1}$ iff
$\sum_j s_j - k \le s_i$ for every $i \in \iota$. -/
theorem boundedCompCount_eq_choose_sub_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, s i) :
    boundedCompCount s k =
        ((∑ i, s i) - k + Fintype.card ι - 1).choose (Fintype.card ι - 1) ↔
      ∀ i, (∑ j, s j) - k ≤ s i := by
  rw [← boundedCompCount_symm hk]
  exact boundedCompCount_eq_choose_iff s ((∑ i, s i) - k)

/-- Homogeneous lower boundary figurate identity: for `1 ≤ n` and `k ≤ s`,
$\binom{n}{k}_s = \binom{k + n - 1}{n - 1}$. -/
theorem bisnomial_eq_choose_of_le {n : ℕ} (hn : 1 ≤ n) {k s : ℕ} (hks : k ≤ s) :
    bisnomial n k s = (k + n - 1).choose (n - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  simpa [bisnomial_def] using
    (boundedCompCount_eq_choose_iff (fun _ : Fin n ↦ s) k).mpr (fun _ ↦ hks)

/-- Homogeneous upper boundary figurate identity: for `1 ≤ n` and `(n - 1) * s ≤ k ≤ n * s`,
$\binom{n}{k}_s = \binom{n s - k + n - 1}{n - 1}$. -/
theorem bisnomial_eq_choose_sub_of_le {n : ℕ} (hn : 1 ≤ n) {k s : ℕ}
    (hlo : (n - 1) * s ≤ k) (hhi : k ≤ n * s) :
    bisnomial n k s = (n * s - k + n - 1).choose (n - 1) := by
  rw [← bisnomial_symm hhi]
  have hsub : n * s - k ≤ s := by
    have hmul : (n - 1) * s + s = n * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
    omega
  exact bisnomial_eq_choose_of_le hn hsub

/-- Alternating binomial annihilation identity: for `2 ≤ n` and any `s : ℕ`,
$\sum_{j = 0}^{n - 1} (-1)^j \binom{n}{j} \binom{(n - j)(s + 1)}{n - 1} = 0$. -/
theorem sum_alternating_choose_mul_choose_eq_zero {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    ∑ j ∈ Finset.range n,
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * (((n - j) * (s + 1)).choose (n - 1) : ℤ) = 0 := by
  have hzero : (bisnomial n (n * s + 1) s : ℤ) = 0 := by
    rw [bisnomial_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [bisnomial_eq_sum_range_succ (by omega : 1 ≤ n), Finset.sum_range_succ] at hzero
  have hlast :
      elemChoose (((n * s + 1 : ℕ) : ℤ) - (n : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ))
          (n - 1) = 0 := by
    rw [elemChoose_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring_nf; omega
  rw [hlast, mul_zero, add_zero] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  congr 1
  have harg : ((n * s + 1 : ℕ) : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ) =
      (((n - j) * (s + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hj), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  rw [harg, elemChoose_natCast]

/-- Alternating binomial evaluation identity: for `2 ≤ n` and `1 ≤ s`,
$\sum_{j = 0}^{n - 1} (-1)^j \binom{n}{j} \binom{(n - j)(s + 1) - 2}{n - 1} = n$. -/
theorem sum_alternating_choose_mul_choose_sub_two_eq {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) :
    ∑ j ∈ Finset.range n,
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * (((n - j) * (s + 1) - 2).choose (n - 1) : ℤ) =
      (n : ℤ) := by
  have hns : 2 ≤ n * s := by nlinarith
  have hval : (bisnomial n (n * s - 1) s : ℤ) = (n : ℤ) := by
    have h1 : bisnomial n (n * s - 1) s = n := by
      rw [bisnomial_symm (n := n) (k := 1) (s := s) (by omega),
        bisnomial_eq_choose_of_le (by omega) hs, show 1 + n - 1 = n by omega,
        Nat.choose_symm_of_eq_add (show n = n - 1 + 1 by omega), Nat.choose_one_right]
    exact_mod_cast h1
  rw [bisnomial_eq_sum_range (by omega : 1 ≤ n) (Nat.sub_le _ _)] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  congr 1
  have harg : ((n * s - 1 : ℕ) : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ) =
      (((n - j) * (s + 1) - 2 : ℕ) : ℤ) := by
    have hprod2 : 2 ≤ (n - j) * (s + 1) := by
      have : 1 ≤ n - j := by omega
      have : 2 ≤ s + 1 := by omega
      nlinarith
    rw [Nat.cast_sub hprod2, Nat.cast_mul, Nat.cast_sub (le_of_lt hj),
      Nat.cast_sub (by omega : 1 ≤ n * s), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  rw [harg, elemChoose_natCast]

end BoundaryCollapse

/-! ### 5. First Differences and Coordinate Peeling -/

section FirstDifferences

variable {ι : Type*} [Fintype ι]

/-- First backward difference $\Delta R_{\bm{s}}(k) = R_{\bm{s}}(k) - R_{\bm{s}}(k - 1)$
(with $R_{\bm{s}}(-1) = 0$). -/
noncomputable def boundedCompDiff (s : ι → ℕ) (k : ℕ) : ℤ :=
  (boundedCompCount s k : ℤ) - if k = 0 then 0 else (boundedCompCount s (k - 1) : ℤ)

/-- Definitional equation for `PaperLib.Combinatorics.boundedCompDiff`. -/
theorem boundedCompDiff_def (s : ι → ℕ) (k : ℕ) :
    boundedCompDiff s k =
      (boundedCompCount s k : ℤ) - if k = 0 then 0 else (boundedCompCount s (k - 1) : ℤ) := by rfl

@[simp, grind =]
theorem boundedCompDiff_zero (s : ι → ℕ) : boundedCompDiff s 0 = 1 := by simp [boundedCompDiff]

/-- Evaluation of `boundedCompDiff` at `k + 1`. -/
@[simp, grind =]
theorem boundedCompDiff_succ (s : ι → ℕ) (k : ℕ) :
    boundedCompDiff s (k + 1) = (boundedCompCount s (k + 1) : ℤ) - (boundedCompCount s k : ℤ) := by
  simp [boundedCompDiff]

/-- First backward difference of homogeneous bisnomial coefficients:
$\Delta \binom{n}{k}_s = \binom{n}{k}_s - \binom{n}{k - 1}_s$. -/
noncomputable def bisnomialDiff (n s k : ℕ) : ℤ :=
  boundedCompDiff (fun _ : Fin n ↦ s) k

/-- Definitional equation for `PaperLib.Combinatorics.bisnomialDiff`. -/
theorem bisnomialDiff_def (n s k : ℕ) :
    bisnomialDiff n s k = boundedCompDiff (fun _ : Fin n ↦ s) k := by rfl

@[simp, grind =]
theorem bisnomialDiff_zero (n s : ℕ) : bisnomialDiff n s 0 = 1 := boundedCompDiff_zero _

/-- Evaluation of `bisnomialDiff` at `k + 1`. -/
@[simp, grind =]
theorem bisnomialDiff_succ (n s k : ℕ) :
    bisnomialDiff n s (k + 1) = (bisnomial n (k + 1) s : ℤ) - (bisnomial n k s : ℤ) :=
  boundedCompDiff_succ _ k

/-- Closed inclusion--exclusion formula for `boundedCompDiff` when `2 ≤ Fintype.card ι`. -/
theorem boundedCompDiff_eq_sum_powerset (hcard : 2 ≤ Fintype.card ι) (s : ι → ℕ) (k : ℕ) :
    boundedCompDiff s k =
      ∑ I : Finset ι,
        (-1 : ℤ) ^ #I *
          elemChoose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 2 : ℕ) : ℤ))
            (Fintype.card ι - 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  cases k with
  | zero =>
    rw [boundedCompDiff_zero, Finset.sum_eq_single (∅ : Finset ι)]
    · simp [elemChoose_natCast]
    · intro I _ hIne
      have hpos : 1 ≤ #I := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hIne)
      have hsum : (1 : ℤ) ≤ ∑ i ∈ I, ((s i : ℤ) + 1) := by
        calc
          (1 : ℤ) ≤ (#I : ℤ) := by exact_mod_cast hpos
          _ = ∑ _i ∈ I, (1 : ℤ) := by simp
          _ ≤ ∑ i ∈ I, ((s i : ℤ) + 1) := Finset.sum_le_sum fun i _ ↦ by omega
      rw [(elemChoose_eq_zero_iff _ _).mpr (by omega), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | succ m =>
    rw [boundedCompDiff_succ, boundedCompCount_eq_sum_powerset, boundedCompCount_eq_sum_powerset,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← mul_sub]; congr 1
    have hv : Fintype.card ι - 1 = (Fintype.card ι - 2) + 1 := by omega
    have hpas := elemChoose_succ_succ
      ((m : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ)) (Fintype.card ι - 2)
    rw [← hv] at hpas
    have h1 : ((m + 1 : ℕ) : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ) =
        (m : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ) + 1 := by
      push_cast; ring
    have h2 : ((m + 1 : ℕ) : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 2 : ℕ) : ℤ) =
        (m : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ) := by
      rw [hv]; push_cast; ring
    rw [h1, h2]; linarith

/-- Closed sharp inclusion--exclusion formula for `bisnomialDiff` when `2 ≤ n`. -/
theorem bisnomialDiff_eq_sum_min {n : ℕ} (hn : 2 ≤ n) (s k : ℕ) :
    bisnomialDiff n s k =
      ∑ j ∈ Finset.range (min n (k / (s + 1)) + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((k - j * (s + 1) + n - 2).choose (n - 2) : ℤ) := by
  rw [bisnomialDiff_def, boundedCompDiff_eq_sum_powerset (by simpa using hn)]
  have hcongr :
      ∑ I : Finset (Fin n),
          (-1 : ℤ) ^ #I *
            elemChoose ((k : ℤ) - ∑ _i ∈ I, ((s : ℤ) + 1) + ((Fintype.card (Fin n) - 2 : ℕ) : ℤ))
              (Fintype.card (Fin n) - 2) =
        ∑ I : Finset (Fin n),
          (-1 : ℤ) ^ #I *
            elemChoose ((k : ℤ) - (#I : ℤ) * ((s : ℤ) + 1) + ((n - 2 : ℕ) : ℤ)) (n - 2) :=
    Finset.sum_congr rfl fun I _ ↦ by simp [Finset.sum_const]
  rw [hcongr, sum_finset_card_group n (fun j ↦ (-1 : ℤ) ^ j *
    elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 2 : ℕ) : ℤ)) (n - 2))]
  have hcomm :
      ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℤ) * ((-1 : ℤ) ^ j *
            elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 2 : ℕ) : ℤ)) (n - 2)) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ j * (n.choose j : ℤ) *
            elemChoose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 2 : ℕ) : ℤ)) (n - 2) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomm, sum_range_elemChoose_eq_sum_min]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show k - j * (s + 1) + (n - 2) =
    k - j * (s + 1) + n - 2 by omega]

/-- Boundary collapse for `boundedCompDiff`: when `2 ≤ Fintype.card ι` and `∀ i, k ≤ s i`,
$\Delta R_{\bm{s}}(k) = \binom{k + n - 2}{n - 2}$. -/
theorem boundedCompDiff_eq_choose_of_le (hcard : 2 ≤ Fintype.card ι) {s : ι → ℕ} {k : ℕ}
    (hk : ∀ i, k ≤ s i) :
    boundedCompDiff s k = ((k + Fintype.card ι - 2).choose (Fintype.card ι - 2) : ℤ) := by
  rw [boundedCompDiff_eq_sum_powerset hcard, Finset.sum_eq_single (∅ : Finset ι)]
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, sub_zero]
    rw [show (k : ℤ) + ((Fintype.card ι - 2 : ℕ) : ℤ) =
        ((k + Fintype.card ι - 2 : ℕ) : ℤ) by omega, elemChoose_natCast]
  · intro I _ hIne
    obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hIne
    have hsum : (k : ℤ) + 1 ≤ ∑ i ∈ I, ((s i : ℤ) + 1) := by
      have hsingle : (s i₀ : ℤ) + 1 ≤ ∑ i ∈ I, ((s i : ℤ) + 1) :=
        Finset.single_le_sum (fun i _ ↦ (by positivity : (0 : ℤ) ≤ (s i : ℤ) + 1)) hi₀
      have hki : (k : ℤ) ≤ (s i₀ : ℤ) := by exact_mod_cast hk i₀
      omega
    rw [(elemChoose_eq_zero_iff _ _).mpr (by omega), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Boundary collapse for `bisnomialDiff`: when `2 ≤ n` and `k ≤ s`,
$\Delta \binom{n}{k}_s = \binom{k + n - 2}{n - 2}$. -/
theorem bisnomialDiff_eq_choose_of_le {n : ℕ} (hn : 2 ≤ n) {s k : ℕ} (hks : k ≤ s) :
    bisnomialDiff n s k = ((k + n - 2).choose (n - 2) : ℤ) := by
  simpa [bisnomialDiff_def] using
    boundedCompDiff_eq_choose_of_le (s := fun _ : Fin n ↦ s) (by simpa using hn) (fun _ ↦ hks)

private lemma boundedCompDiff_eq_coeff_one_sub_mul (s : ι → ℕ) (k : ℕ) :
    boundedCompDiff s k =
      ((1 - (Polynomial.X : Polynomial ℤ)) * (rankPoly s).map (Nat.castRingHom ℤ)).coeff k := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  cases k with
  | zero =>
    rw [boundedCompDiff_zero, Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_map,
      ← boundedCompCount_eq_coeff_rankPoly, boundedCompCount_zero]
    simp
  | succ m =>
    rw [boundedCompDiff_succ, Polynomial.coeff_X_mul, Polynomial.coeff_map, Polynomial.coeff_map,
      ← boundedCompCount_eq_coeff_rankPoly, ← boundedCompCount_eq_coeff_rankPoly]
    simp

/-- Coordinate-peeling identity for `boundedCompDiff`: peeling any coordinate `i₀ : ι` expresses
$\Delta R_{\bm{s}}(k)$ as the difference of two lower-dimensional bounded composition counts. -/
theorem boundedCompDiff_peel [DecidableEq ι] (s : ι → ℕ) (i₀ : ι) (k : ℕ) :
    boundedCompDiff s k =
      (boundedCompCount (fun j : {x : ι // x ≠ i₀} ↦ s j.val) k : ℤ) -
        if s i₀ + 1 ≤ k then
          (boundedCompCount (fun j : {x : ι // x ≠ i₀} ↦ s j.val) (k - (s i₀ + 1)) : ℤ)
        else 0 := by
  have hrank :
      (rankPoly s).map (Nat.castRingHom ℤ) =
        (∑ j ∈ Finset.range (s i₀ + 1), (Polynomial.X : Polynomial ℤ) ^ j) *
          (rankPoly (fun j : {x : ι // x ≠ i₀} ↦ s j.val)).map (Nat.castRingHom ℤ) := by
    rw [rankPoly_def, rankPoly_def, Polynomial.map_prod, Polynomial.map_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
    · refine Finset.prod_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y _ ↦ ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ ↦ rfl)
  have hgeom :
      (1 - (Polynomial.X : Polynomial ℤ)) *
          (∑ j ∈ Finset.range (s i₀ + 1), (Polynomial.X : Polynomial ℤ) ^ j) =
        1 - (Polynomial.X : Polynomial ℤ) ^ (s i₀ + 1) := by
    rw [mul_comm, geom_sum_mul_neg]
  rw [boundedCompDiff_eq_coeff_one_sub_mul, hrank, ← mul_assoc, hgeom, sub_mul, one_mul,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_map,
    ← boundedCompCount_eq_coeff_rankPoly]
  congr 1
  split_ifs with hle
  · rw [Polynomial.coeff_map, ← boundedCompCount_eq_coeff_rankPoly]; simp
  · rfl

/-- Homogeneous peeling identity: for `1 ≤ n`,
$\Delta \binom{n}{k}_s = \binom{n - 1}{k}_s - \binom{n - 1}{k - (s + 1)}_s$. -/
theorem bisnomialDiff_eq_sub {n : ℕ} (hn : 1 ≤ n) (s k : ℕ) :
    bisnomialDiff n s k =
      (bisnomial (n - 1) k s : ℤ) -
        if s + 1 ≤ k then (bisnomial (n - 1) (k - (s + 1)) s : ℤ) else 0 := by
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hpeel := boundedCompDiff_peel (fun _ : Fin n ↦ s) i₀ k
  have heq :
      ∀ m, boundedCompCount (fun _ : {x : Fin n // x ≠ i₀} ↦ s) m = bisnomial (n - 1) m s := by
    intro m
    have hcard : Fintype.card {x : Fin n // x ≠ i₀} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact boundedCompCount_equiv (Fintype.equivFinOfCardEq hcard) (fun _ : Fin (n - 1) ↦ s) m
  rw [bisnomialDiff_def, hpeel, heq k]
  congr 1; split_ifs with hle <;> [rw [heq]; rfl]

end FirstDifferences

/-! ### 6. Log-Concavity, Unimodality, Central Mode, and Strict Mode Characterization -/

section LogConcavityAndMode

private lemma geomSum_hasLogConcaveCoeffsAt (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℤ) ^ j).HasLogConcaveCoeffsAt m := by
  have hcoeff : ∀ r ≤ m,
      (∑ j ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℤ) ^ j).coeff r = 1 := by
    intro r hr
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single r]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hjr
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjr]
    · exact fun hr' ↦ absurd (Finset.mem_range.mpr (by omega)) hr'
  refine ⟨degree_geom_sum_le ℤ m, fun i ↦ by rw [hcoeff i.val (by omega)]; exact zero_le_one,
    hasNoInternalZerosFin_of_pos fun i ↦ by rw [hcoeff i.val (by omega)]; exact zero_lt_one,
    fun k hk ↦ by
      dsimp only
      rw [hcoeff k (by omega), hcoeff (k + 2) (by omega), hcoeff (k + 1) (by omega)]
      norm_num⟩

/-- Every rank polynomial `(rankPoly s).map (Nat.castRingHom ℤ)` has log-concave coefficients
up to degree `∑ i, s i`, proved by iterated Cauchy convolution stability. -/
theorem rankPoly_hasLogConcaveCoeffsAt {ι : Type*} [Fintype ι] (s : ι → ℕ) :
    ((rankPoly s).map (Nat.castRingHom ℤ)).HasLogConcaveCoeffsAt (∑ i, s i) := by
  classical
  rw [rankPoly_def, Polynomial.map_prod]
  have hmap : ∀ i : ι,
      ((∑ j ∈ Finset.range (s i + 1), (Polynomial.X : Polynomial ℕ) ^ j).map
        (Nat.castRingHom ℤ)) =
        ∑ j ∈ Finset.range (s i + 1), (Polynomial.X : Polynomial ℤ) ^ j := fun i ↦ by
    simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
  simp_rw [hmap]
  suffices h : ∀ t : Finset ι,
      (∏ i ∈ t, ∑ j ∈ Finset.range (s i + 1),
        (Polynomial.X : Polynomial ℤ) ^ j).HasLogConcaveCoeffsAt (∑ i ∈ t, s i) from h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact (Polynomial.hasUltraLogConcaveCoeffsAt_zero_one (R := ℤ)).hasLogConcaveCoeffsAt
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (geomSum_hasLogConcaveCoeffsAt (s a)).mul ih

/-- Log-concavity of the sequence $k \mapsto R_{\bm{s}}(k)$ on $\{0, \dots, \sum_i s_i\}$. -/
theorem boundedCompCount_isLogConcaveFin {ι : Type*} [Fintype ι] (s : ι → ℕ) :
    IsLogConcaveFin (fun i : Fin ((∑ j, s j) + 1) ↦ boundedCompCount s i) := by
  have hlc := (rankPoly_hasLogConcaveCoeffsAt s).2.2.2
  intro k hk
  have hstep := hlc k hk
  dsimp only at hstep ⊢
  simp only [Polynomial.coeff_map, Nat.coe_castRingHom,
    ← boundedCompCount_eq_coeff_rankPoly] at hstep
  exact_mod_cast hstep

/-- Unimodality of the sequence $k \mapsto R_{\bm{s}}(k)$ on $\{0, \dots, \sum_i s_i\}$. -/
theorem boundedCompCount_isUnimodalFin {ι : Type*} [Fintype ι] (s : ι → ℕ) :
    IsUnimodalFin (fun i : Fin ((∑ j, s j) + 1) ↦ boundedCompCount s i) := by
  obtain ⟨_, hc0, hnoz, hlc⟩ := rankPoly_hasLogConcaveCoeffsAt s
  obtain ⟨m, hm⟩ := hlc.isUnimodalFin (Nat.succ_pos _) hc0 hnoz
  refine ⟨m, fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
  · have hle := hm.mono_left hij hjm
    dsimp only at hle ⊢
    simp only [Polynomial.coeff_map, Nat.coe_castRingHom,
      ← boundedCompCount_eq_coeff_rankPoly] at hle
    exact_mod_cast hle
  · have hle := hm.anti_right hmi hij
    dsimp only at hle ⊢
    simp only [Polynomial.coeff_map, Nat.coe_castRingHom,
      ← boundedCompCount_eq_coeff_rankPoly] at hle
    exact_mod_cast hle

/-- Log-concavity of the homogeneous bisnomial row $k \mapsto \binom{n}{k}_s$ on
$\{0, \dots, n s\}$. -/
theorem bisnomial_isLogConcaveFin (n s : ℕ) :
    IsLogConcaveFin (fun i : Fin (n * s + 1) ↦ bisnomial n i s) := by
  have h := boundedCompCount_isLogConcaveFin (fun _ : Fin n ↦ s)
  intro k hk; exact h k (by simpa using hk)

/-- Unimodality of the homogeneous bisnomial row $k \mapsto \binom{n}{k}_s$ on
$\{0, \dots, n s\}$. -/
theorem bisnomial_isUnimodalFin (n s : ℕ) :
    IsUnimodalFin (fun i : Fin (n * s + 1) ↦ bisnomial n i s) := by
  obtain ⟨m, hm⟩ := boundedCompCount_isUnimodalFin (fun _ : Fin n ↦ s)
  have hsum : ∑ _ : Fin n, s = n * s := by simp
  refine ⟨⟨m.val, by omega⟩, fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
  · exact hm.mono_left (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) hij hjm
  · exact hm.anti_right (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) hmi hij

/-- Central mode maximality for capacity-bounded weak compositions: for every `k : ℕ`,
$R_{\bm{s}}(k) \le R_{\bm{s}}(\lfloor (\sum_i s_i) / 2 \rfloor)$. -/
theorem boundedCompCount_le_mid {ι : Type*} [Fintype ι] (s : ι → ℕ) (k : ℕ) :
    boundedCompCount s k ≤ boundedCompCount s ((∑ i, s i) / 2) := by
  set S : ℕ := ∑ i, s i
  by_cases hk : k ≤ S
  · obtain ⟨m, hm⟩ := boundedCompCount_isUnimodalFin s
    have hmid_lt : S / 2 < S + 1 := by omega
    let mid : Fin (S + 1) := ⟨S / 2, hmid_lt⟩
    have hrev_val : m.rev.val = S - m.val := by simp only [Fin.val_rev]; omega
    have hsym : boundedCompCount s m.rev.val = boundedCompCount s m.val := by
      rw [hrev_val]; exact boundedCompCount_symm (by omega)
    have hmax_mid : boundedCompCount s m.val ≤ boundedCompCount s (S / 2) := by
      rcases le_or_gt m.val (S / 2) with hle | hgt
      · have h1 : boundedCompCount s m.rev.val ≤ boundedCompCount s mid.val :=
          hm.anti_right (i := mid) (j := m.rev) (Fin.le_iff_val_le_val.mpr hle)
            (Fin.le_iff_val_le_val.mpr (by rw [hrev_val]; dsimp [mid]; omega))
        rwa [hsym] at h1
      · have h1 : boundedCompCount s m.rev.val ≤ boundedCompCount s mid.val :=
          hm.mono_left (i := m.rev) (j := mid)
            (Fin.le_iff_val_le_val.mpr (by rw [hrev_val]; dsimp [mid]; omega))
            (Fin.le_iff_val_le_val.mpr (le_of_lt hgt))
        rwa [hsym] at h1
    exact le_trans (hm.le_mode ⟨k, Nat.lt_succ_of_le hk⟩) hmax_mid
  · rw [boundedCompCount_eq_zero_of_lt (not_le.mp hk)]; exact Nat.zero_le _

/-- Central mode maximality for homogeneous bisnomial coefficients: for every `k : ℕ`,
$\binom{n}{k}_s \le \binom{n}{\lfloor (n s + 1) / 2 \rfloor}_s$. -/
theorem bisnomial_le_mid (n k s : ℕ) :
    bisnomial n k s ≤ bisnomial n ((n * s + 1) / 2) s := by
  have hle : bisnomial n k s ≤ bisnomial n (n * s / 2) s := by
    simpa [bisnomial_def] using boundedCompCount_le_mid (fun _ : Fin n ↦ s) k
  have hsym : bisnomial n ((n * s + 1) / 2) s = bisnomial n (n * s / 2) s := by
    rw [show (n * s + 1) / 2 = n * s - n * s / 2 by omega]
    exact bisnomial_symm (by omega)
  rwa [hsym]

private lemma strictMono_of_lt_succ (f : ℕ → ℕ) {M : ℕ}
    (hstep : ∀ k < M, f k < f (k + 1)) {a b : ℕ} (hab : a < b) (hb : b ≤ M) :
    f a < f b := by
  induction b, hab using Nat.le_induction with
  | base => exact hstep a (by omega)
  | succ m _ ih => exact lt_trans (ih (by omega)) (hstep m (by omega))

/-- Strict ascent up to the central mode: for `2 ≤ n`, `1 ≤ s`, and `k < n * s / 2`,
$\binom{n}{k}_s < \binom{n}{k + 1}_s$. -/
theorem bisnomial_lt_succ_of_lt_half {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) {k : ℕ}
    (hk : k < n * s / 2) :
    bisnomial n k s < bisnomial n (k + 1) s := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have hdiff := bisnomialDiff_eq_sub (n := 2) (by omega) s (k + 1)
    rw [bisnomialDiff_succ, show 2 - 1 = 1 by rfl, ite_eq_right_iff.mpr (by omega),
      sub_zero] at hdiff
    have hpos : 0 < bisnomial 1 (k + 1) s := (bisnomial_pos_iff 1 (k + 1) s).mpr (by omega)
    omega
  | succ m hm ih =>
    have hdiff := bisnomialDiff_eq_sub (n := m + 1) (by omega) s (k + 1)
    rw [bisnomialDiff_succ, Nat.add_sub_cancel] at hdiff
    by_cases hsk : s + 1 ≤ k + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsk h),
        show k + 1 - (s + 1) = k - s by omega] at hdiff
      have h2k : 2 * k + 2 ≤ (m + 1) * s := by omega
      have hb_le : k + 1 ≤ m * s := by nlinarith
      have hab_lt : (k - s) + (k + 1) < m * s := by
        have hmul : (m + 1) * s = m * s + s := by ring
        omega
      let b' : ℕ := min (k + 1) (m * s - (k + 1))
      have ha_lt_b' : k - s < b' := by simp only [b', lt_min_iff]; omega
      have hb'_le : b' ≤ m * s / 2 := by
        simp only [b']
        rcases le_total (k + 1) (m * s - (k + 1)) with h1 | h2
        · rw [min_eq_left h1]; omega
        · rw [min_eq_right h2]; omega
      have hsym_b' : bisnomial m b' s = bisnomial m (k + 1) s := by
        simp only [b']
        rcases le_total (k + 1) (m * s - (k + 1)) with h1 | h2
        · rw [min_eq_left h1]
        · rw [min_eq_right h2]; exact bisnomial_symm hb_le
      have hlt : bisnomial m (k - s) s < bisnomial m (k + 1) s := by
        rw [← hsym_b']
        exact strictMono_of_lt_succ (fun j ↦ bisnomial m j s) (fun j hj ↦ ih hj) ha_lt_b' hb'_le
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsk), sub_zero] at hdiff
      have hpos : 0 < bisnomial m (k + 1) s :=
        (bisnomial_pos_iff m (k + 1) s).mpr (by nlinarith)
      omega

/-- Exact maximizer characterization for homogeneous bisnomial coefficients (`2 ≤ n`, `1 ≤ s`):
$\binom{n}{k}_s$ attains its maximum $\binom{n}{\lfloor n s / 2 \rfloor}_s$ if and only if
$k = \lfloor n s / 2 \rfloor$ or $k = \lfloor (n s + 1) / 2 \rfloor$. -/
theorem bisnomial_eq_max_iff {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (k : ℕ) :
    bisnomial n k s = bisnomial n (n * s / 2) s ↔
      k = n * s / 2 ∨ k = (n * s + 1) / 2 := by
  have hsym_mid : bisnomial n ((n * s + 1) / 2) s = bisnomial n (n * s / 2) s := by
    rw [show (n * s + 1) / 2 = n * s - n * s / 2 by omega]
    exact bisnomial_symm (by omega)
  constructor
  · intro heq
    by_cases hlt : k < n * s / 2
    · have hstrict := strictMono_of_lt_succ (fun j ↦ bisnomial n j s)
        (fun j hj ↦ bisnomial_lt_succ_of_lt_half hn hs hj) hlt le_rfl
      omega
    · by_cases hgt : (n * s + 1) / 2 < k
      · by_cases hk_le : k ≤ n * s
        · have hsym_k : bisnomial n (n * s - k) s = bisnomial n k s := bisnomial_symm hk_le
          have hstrict := strictMono_of_lt_succ (fun j ↦ bisnomial n j s)
            (fun j hj ↦ bisnomial_lt_succ_of_lt_half hn hs hj)
            (show n * s - k < n * s / 2 by omega) le_rfl
          omega
        · have hzero := bisnomial_eq_zero_of_lt (not_le.mp hk_le)
          have hpos : 0 < bisnomial n (n * s / 2) s :=
            (bisnomial_pos_iff n (n * s / 2) s).mpr (by omega)
          omega
      · omega
  · rintro (rfl | rfl)
    · rfl
    · exact hsym_mid

/-- Unique central mode when `n * s` is even (`2 ≤ n`, `1 ≤ s`): `k = n * s / 2` is the unique
maximizer of `bisnomial n k s`. -/
theorem bisnomial_eq_max_iff_of_even {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (heven : Even (n * s))
    (k : ℕ) :
    bisnomial n k s = bisnomial n (n * s / 2) s ↔ k = n * s / 2 := by
  obtain ⟨m, hm⟩ := heven
  rw [bisnomial_eq_max_iff hn hs, show (n * s + 1) / 2 = n * s / 2 by omega, or_self]

/-- Exact two-mode characterization when `n * s` is odd (`2 ≤ n`, `1 ≤ s`): `n * s / 2` and
`n * s / 2 + 1` are the exact two maximizers of `bisnomial n k s`. -/
theorem bisnomial_eq_max_iff_of_odd {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hodd : Odd (n * s))
    (k : ℕ) :
    bisnomial n k s = bisnomial n (n * s / 2) s ↔
      k = n * s / 2 ∨ k = n * s / 2 + 1 := by
  obtain ⟨m, hm⟩ := hodd
  rw [bisnomial_eq_max_iff hn hs, show (n * s + 1) / 2 = n * s / 2 + 1 by omega]

end LogConcavityAndMode

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete positive and negative witnesses on the nontrivial carriers `ℤ`, `Fin 2`, and `Fin 3`:
- on `ℤ`: `elemChoose 3 2 = 3 > 0` agrees with `Ring.choose 3 2`, whereas `elemChoose (-2) 2 = 0 ≠
  3 = Ring.choose (-2 : ℤ) 2`;
- on `Fin 2` (`s = ![2, 1]`): positive support at `k = 1` with boundary collapse, non-collapse at
  `k = 2`, vanishing at `k = 4`, and strict central-mode inequality at `k = 0`;
- on `Fin 3`: strict ascent, unique even-product central mode (`n = 3, s = 2`), positive and
  negative first differences, strict inequality vs equality in the complement-shortened summand
  count bound, and the odd-product two-mode tie (`n = 3, s = 1`). -/
private theorem exists_bisnomial_witness :
    Nontrivial ℤ ∧ Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧
      (elemChoose 3 2 = 3 ∧ 0 < elemChoose 3 2 ∧ elemChoose 3 2 = Ring.choose (3 : ℤ) 2) ∧
      (elemChoose (-2) 2 = 0 ∧ Ring.choose (-2 : ℤ) 2 = 3 ∧
        elemChoose (-2) 2 ≠ Ring.choose (-2 : ℤ) 2) ∧
      (∃ s : Fin 2 → ℕ,
        ∑ i, s i = 3 ∧
        0 < boundedCompCount s 1 ∧
        boundedCompCount s 1 = 2 ∧
        boundedCompCount s 1 =
          (1 + Fintype.card (Fin 2) - 1).choose (Fintype.card (Fin 2) - 1) ∧
        boundedCompCount s 2 = 2 ∧
        boundedCompCount s 2 ≠
          (2 + Fintype.card (Fin 2) - 1).choose (Fintype.card (Fin 2) - 1) ∧
        boundedCompCount s 4 = 0 ∧
        boundedCompCount s 0 < boundedCompCount s ((∑ i, s i) / 2)) ∧
      (bisnomial 3 2 2 = 6 ∧ bisnomial 3 3 2 = 7 ∧ bisnomial 3 4 2 = 6 ∧
        bisnomial 3 2 2 < bisnomial 3 3 2 ∧ bisnomial 3 4 2 < bisnomial 3 3 2 ∧
        bisnomialDiff 3 2 2 = 3 ∧ 0 < bisnomialDiff 3 2 2 ∧
        bisnomialDiff 3 2 4 = -1 ∧ bisnomialDiff 3 2 4 < 0 ∧
        min 0 (3 * 2 - 0) / (2 + 1) + 1 < (3 * 2) / (2 * (2 + 1)) + 1 ∧
        min 3 (3 * 2 - 3) / (2 + 1) + 1 = (3 * 2) / (2 * (2 + 1)) + 1) ∧
      (bisnomial 3 1 1 = 3 ∧ bisnomial 3 2 1 = 3 ∧ bisnomial 3 0 1 < bisnomial 3 1 1) := by
  have he3 : elemChoose 3 2 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, elemChoose_natCast]; decide
  have her : elemChoose 3 2 = Ring.choose (3 : ℤ) 2 :=
    elemChoose_eq_ring_choose_of_nonneg (by decide) 2
  have hs_sum : ∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i = 3 := by simp [Fin.sum_univ_two]
  have hs1 : boundedCompCount (![2, 1] : Fin 2 → ℕ) 1 = 2 := by
    have hcol := (boundedCompCount_eq_choose_iff (![2, 1] : Fin 2 → ℕ) 1).mpr fun i ↦ by
      fin_cases i <;> decide
    simpa using hcol
  have hs2 : boundedCompCount (![2, 1] : Fin 2 → ℕ) 2 = 2 := by
    rw [← boundedCompCount_symm (s := (![2, 1] : Fin 2 → ℕ)) (k := 2) (by rw [hs_sum]; omega),
      hs_sum]
    simpa using hs1
  have hb322 : bisnomial 3 2 2 = 6 := by
    rw [bisnomial_eq_choose_of_le (by omega) (le_refl 2)]; decide
  have hb332 : bisnomial 3 3 2 = 7 := by
    have hsum := bisnomial_eq_sum_min (n := 3) (by omega) 3 2
    have h5 : Nat.choose 5 2 = 10 := by decide
    have h3 : Nat.choose 3 1 = 3 := by decide
    simp [Finset.sum_range_succ, h5, h3] at hsum
    omega
  have hb342 : bisnomial 3 4 2 = 6 := by
    rw [← bisnomial_symm (n := 3) (k := 4) (s := 2) (by omega)]
    simpa using hb322
  have hd2 : bisnomialDiff 3 2 2 = 3 := by
    have hb312 : bisnomial 3 1 2 = 3 := by
      rw [bisnomial_eq_choose_of_le (by omega) (by omega)]; decide
    rw [bisnomialDiff_succ, hb322, hb312]; norm_num
  have hd4 : bisnomialDiff 3 2 4 = -1 := by
    rw [bisnomialDiff_succ, hb342, hb332]; norm_num
  refine ⟨inferInstance, inferInstance, inferInstance,
    ⟨he3, by omega, her⟩, elemChoose_neg_two_ne_ring_choose, ?_, ?_, ?_⟩
  · refine ⟨![2, 1], hs_sum, by omega, hs1, ?_, hs2, ?_, ?_, ?_⟩
    · rw [hs1]; decide
    · rw [hs2]; decide
    · exact boundedCompCount_eq_zero_of_lt (by omega)
    · rw [boundedCompCount_zero, hs_sum, show 3 / 2 = 1 by rfl, hs1]; decide
  · exact ⟨hb322, hb332, hb342, by omega, by omega, hd2, by omega, hd4, by omega,
      by decide, by decide⟩
  · rw [bisnomial_one_right, bisnomial_one_right, bisnomial_one_right]
    decide

end ConcreteWitnesses

end PaperLib.Combinatorics
