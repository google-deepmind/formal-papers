module

public import PaperLib.NumericalAnalysis.Approximation.BSplineInsertion
public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden

import Mathlib.Topology.Algebra.Polynomial

/-!
# Simple Open Knot Sequences and Dyadic Two-Scale B-Spline Refinement

Develops univariate simple open `(p + 1)`-clamped knot sequences on `[a, b]`, local positivity,
local linear independence and polynomial reproduction on active knot spans, Boehm single-knot
insertion on `ℕ`-indexed knot sequences, dyadic midpoint bisection `bisectKnot`, and the exact
two-scale refinement matrix `refineCoeff` with nonnegativity, column-stochasticity, uniqueness,
and open-support characterization.

## Main declarations
- `BSpline.IsSimpleOpenKnot`, `BSpline.numBasis`, `BSpline.numSpans`
- `BSpline.basis_pos_on_Ioo`, `BSpline.linearIndependent_basis_on_Ioo`,
  `BSpline.existsUnique_poly_eq_sum_basis_on_Ioo`
- `BSpline.insertKnotNat`, `BSpline.boehmWeightNat`, `BSpline.basis_eq_boehm_comb_nat`,
  `BSpline.isSimpleOpenKnot_insertKnotNat`, `BSpline.singleStepCoeff`
- `BSpline.bisectKnot`, `BSpline.isSimpleOpenKnot_bisectKnot`, `BSpline.refineCoeff`,
  `BSpline.basis_eq_sum_refineCoeff`, `BSpline.refineCoeff_nonneg`,
  `BSpline.sum_refineCoeff_eq_one`, `BSpline.refineCoeff_unique`, `BSpline.refineCoeff_pos_iff`
- `BSpline.exists_isSimpleOpenKnot`, `BSpline.exists_not_isSimpleOpenKnot`,
  `BSpline.exists_quadratic_dyadic_refinement_witness`

## References

* Kevin Dijkstra, Deepesh Toshniwal, *A characterization of linear independence of THB-splines
  in $\mathbb{R}^n$ and application to B\'ezier projection*, arXiv:2310.16537 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped BigOperators Polynomial

namespace BSpline

/-- A knot sequence `k : ℕ → ℝ` is a simple open `(p + 1)`-clamped knot sequence of degree `p`
  and last index `m` on `[a, b]` when `2 * (p + 1) ≤ m`, `a < b`, `k` is monotone, clamped to
  `a` on `{0, …, p}`, strictly increasing on `{p, …, m - p - 1}`, and clamped to `b` on `{m - p
  - 1, …}`. -/
def IsSimpleOpenKnot (k : ℕ → ℝ) (p m : ℕ) (a b : ℝ) : Prop :=
  2 * (p + 1) ≤ m ∧ a < b ∧ Monotone k ∧ (∀ j ≤ p, k j = a) ∧
    StrictMonoOn k (Set.Icc p (m - p - 1)) ∧ (∀ j, m - p - 1 ≤ j → k j = b)

theorem isSimpleOpenKnot_def (k : ℕ → ℝ) (p m : ℕ) (a b : ℝ) :
    IsSimpleOpenKnot k p m a b ↔
      2 * (p + 1) ≤ m ∧ a < b ∧ Monotone k ∧ (∀ j ≤ p, k j = a) ∧
        StrictMonoOn k (Set.Icc p (m - p - 1)) ∧ (∀ j, m - p - 1 ≤ j → k j = b) := Iff.rfl

@[simp, grind =]
theorem isSimpleOpenKnot_iff (k : ℕ → ℝ) (p m : ℕ) (a b : ℝ) :
    IsSimpleOpenKnot k p m a b ↔
      2 * (p + 1) ≤ m ∧ a < b ∧ Monotone k ∧ (∀ j ≤ p, k j = a) ∧
        StrictMonoOn k (Set.Icc p (m - p - 1)) ∧ (∀ j, m - p - 1 ≤ j → k j = b) := Iff.rfl

/-- Number `m - p - 1` of univariate B-spline basis functions for degree `p` and last knot index
  `m`. -/
def numBasis (p m : ℕ) : ℕ := m - p - 1

theorem numBasis_def (p m : ℕ) : numBasis p m = m - p - 1 := rfl

/-- Number `m - 2 * p - 1` of active knot spans for a simple open knot sequence of degree `p`
  and last index `m`. -/
def numSpans (p m : ℕ) : ℕ := m - 2 * p - 1

theorem numSpans_def (p m : ℕ) : numSpans p m = m - 2 * p - 1 := rfl

section SimpleOpenKnotAPI

variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}

theorem IsSimpleOpenKnot.two_mul_le (hk : IsSimpleOpenKnot k p m a b) : 2 * (p + 1) ≤ m := hk.1

theorem IsSimpleOpenKnot.lt_endpoints (hk : IsSimpleOpenKnot k p m a b) : a < b := hk.2.1

theorem IsSimpleOpenKnot.monotone (hk : IsSimpleOpenKnot k p m a b) : Monotone k := hk.2.2.1

theorem IsSimpleOpenKnot.left_clamped (hk : IsSimpleOpenKnot k p m a b) {j : ℕ} (hj : j ≤ p) :
    k j = a := hk.2.2.2.1 j hj

theorem IsSimpleOpenKnot.strictMonoOn (hk : IsSimpleOpenKnot k p m a b) :
    StrictMonoOn k (Set.Icc p (m - p - 1)) := hk.2.2.2.2.1

theorem IsSimpleOpenKnot.right_clamped (hk : IsSimpleOpenKnot k p m a b) {j : ℕ}
    (hj : m - p - 1 ≤ j) : k j = b := hk.2.2.2.2.2 j hj

theorem IsSimpleOpenKnot.numBasis_pos (hk : IsSimpleOpenKnot k p m a b) : 0 < numBasis p m := by
  have := hk.two_mul_le; rw [numBasis_def]; omega

theorem IsSimpleOpenKnot.numSpans_pos (hk : IsSimpleOpenKnot k p m a b) : 0 < numSpans p m := by
  have := hk.two_mul_le; rw [numSpans_def]; omega

theorem IsSimpleOpenKnot.strictMono_span (hk : IsSimpleOpenKnot k p m a b) {c : ℕ}
    (hc : c < numSpans p m) : k (p + c) < k (p + c + 1) := by
  have := hk.two_mul_le; rw [numSpans_def] at hc
  exact hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)

theorem IsSimpleOpenKnot.knot_lt_add_succ (hk : IsSimpleOpenKnot k p m a b) {j : ℕ}
    (hj : j < m - p - 1) : k j < k (j + p + 1) := by
  have := hk.two_mul_le
  have h1 : max p j ∈ Set.Icc p (m - p - 1) := ⟨le_max_left p j, max_le (by omega) (by omega)⟩
  have h2 : min (j + p + 1) (m - p - 1) ∈ Set.Icc p (m - p - 1) :=
    ⟨le_min (by omega) (by omega), min_le_right _ _⟩
  linarith [hk.monotone (le_max_right p j), hk.monotone (min_le_left (j + p + 1) (m - p - 1)),
    hk.strictMonoOn h1 h2 (by omega)]

theorem IsSimpleOpenKnot.mem_Icc (hk : IsSimpleOpenKnot k p m a b) (j : ℕ) :
    k j ∈ Set.Icc a b := by
  have := hk.two_mul_le
  refine ⟨hk.left_clamped (Nat.zero_le p) ▸ hk.monotone (Nat.zero_le j), ?_⟩
  rcases le_or_gt j (m - p - 1) with hj | hj
  · exact hk.right_clamped le_rfl ▸ hk.monotone hj
  · exact (hk.right_clamped hj.le).le

/-- Strict positivity of a Cox–de Boor B-spline `basis k p j x` on `(k j, k (j + p + 1))` for
  any monotone knot sequence. -/
theorem basis_pos_on_Ioo_of_monotone (hk : Monotone k) {p j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k j) (k (j + p + 1))) : 0 < basis k p j x := by
  induction p generalizing j with
  | zero => rw [basis_zero_apply, ite_eq_left ⟨hx.1.le, hx.2⟩]; exact zero_lt_one
  | succ p ih =>
    have hx2 : x < k (j + p + 2) := by simpa [Nat.add_assoc] using hx.2
    rw [basis_succ_apply]
    have h1_nn : 0 ≤ (if k (j + p + 1) = k j then 0
        else (x - k j) / (k (j + p + 1) - k j) * basis k p j x) := by
      split_ifs with heq
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1.le)
          (sub_pos.mpr (lt_of_le_of_ne (hk (by omega)) (Ne.symm heq))).le) (basis_nonneg hk p j x)
    have h2_nn : 0 ≤ (if k (j + p + 2) = k (j + 1) then 0
        else (k (j + p + 2) - x) / (k (j + p + 2) - k (j + 1)) * basis k p (j + 1) x) := by
      split_ifs with heq
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx2.le)
          (sub_pos.mpr (lt_of_le_of_ne (hk (by omega)) (Ne.symm heq))).le)
          (basis_nonneg hk p (j + 1) x)
    by_cases hmid : x < k (j + p + 1)
    · rw [ite_eq_right (ne_of_gt (hx.1.trans hmid))]
      have hpos := mul_pos (div_pos (sub_pos.mpr hx.1) (sub_pos.mpr (hx.1.trans hmid)))
        (ih ⟨hx.1, hmid⟩)
      linarith
    · push Not at hmid
      by_cases hmid2 : k (j + 1) < x
      · rw [ite_eq_right (ne_of_gt (hmid2.trans hx2))]
        linarith [mul_pos (div_pos (sub_pos.mpr hx2) (sub_pos.mpr (hmid2.trans hx2)))
          (ih (j := j + 1) ⟨hmid2, by simpa [Nat.add_assoc, Nat.add_left_comm] using hx2⟩)]
      · push Not at hmid2
        have hEq1 : k (j + 1) = x :=
          le_antisymm ((hk (by omega : j + 1 ≤ j + p + 1)).trans hmid) hmid2
        have hEq2 : k (j + p + 1) = x := le_antisymm hmid (hmid2.trans (hk (by omega)))
        have hpos2 : 0 < basis k p (j + 1) x := by
          have hb := zBasis_eq_basis_shift (fun i : ℤ ↦ k i.toNat) 1 p (j + 1) x
          rw [show (1 : ℤ) + ((j + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) + 1 : ℤ) by omega] at hb
          have hz : zBasis (fun i : ℤ ↦ k i.toNat) p ((j + 1 : ℕ) + 1 : ℤ) x =
              basis k p (j + 1) x := by rw [hb]; congr 1; ext r; congr 1; omega
          rw [← hz, zBasis_eval_knot_of_mult_eq_one (fun _ _ hab ↦ hk (by omega)) p _ x
            (by rw [show (((j + 1 : ℕ) : ℤ) + 1 - 1).toNat = j + 1 by omega]; exact hEq1.le)
            (fun r hr ↦ by
              rw [Finset.mem_Icc] at hr
              exact le_antisymm ((hk (by omega : r.toNat ≤ j + p + 1)).trans hEq2.le)
                (hEq1.symm.le.trans (hk (by omega : j + 1 ≤ r.toNat))))
            (by rw [show (((j + 1 : ℕ) : ℤ) + 1 + (p : ℤ)).toNat = j + p + 2 by omega]; exact hx2)]
          exact zero_lt_one
        have h2_pos : 0 < (if k (j + p + 2) = k (j + 1) then 0
            else (k (j + p + 2) - x) / (k (j + p + 2) - k (j + 1)) * basis k p (j + 1) x) := by
          have hlt2 : k (j + 1) < k (j + p + 2) := hEq1.symm ▸ hx2
          rw [ite_eq_right (ne_of_gt hlt2)]
          exact mul_pos (div_pos (sub_pos.mpr hx2) (sub_pos.mpr hlt2)) hpos2
        linarith

/-- Strict positivity of `basis k p j x` on `(k j, k (j + p + 1))` for a simple open knot
  sequence. -/
theorem basis_pos_on_Ioo (hk : IsSimpleOpenKnot k p m a b) {j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k j) (k (j + p + 1))) : 0 < basis k p j x :=
  basis_pos_on_Ioo_of_monotone hk.monotone hx

/-- Vanishing of `basis k p j x` outside `[a, b)` for an active basis index `j < m - p - 1` on a
  simple open knot sequence. -/
theorem basis_eq_zero_of_notMem_Ico (hk : IsSimpleOpenKnot k p m a b) {j : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ico (k j) (k (j + p + 1))) : basis k p j x = 0 :=
  basis_eq_zero_of_notMem hk.monotone hx

/-- Strict positivity of the integral of an active B-spline `basis k p j` over `[a, b]`. -/
theorem integral_basis_pos (hk : IsSimpleOpenKnot k p m a b) {j : ℕ} (hj : j < m - p - 1) :
    0 < ∫ x in a..b, basis k p j x := by
  rw [integral_basis_of_subset hk.monotone (hk.mem_Icc j).1 (hk.mem_Icc (j + p + 1)).2]
  exact div_pos (sub_pos.mpr (hk.knot_lt_add_succ hj)) (by positivity)

/-- Reindexing identity rewriting a sum over `Fin (p + 1)` as a sum over `{q - p, …, q}` when `p
  ≤ q`. -/
theorem sum_fin_eq_activeSpan {p q : ℕ} (hpq : p ≤ q) (f : ℕ → ℝ) :
    ∑ r : Fin (p + 1), f (q - p + r.val) = ∑ i ∈ activeSpanIndices p q, f i :=
  Finset.sum_bij (fun (r : Fin (p + 1)) _ ↦ q - p + r.val)
    (fun _ _ ↦ by rw [mem_activeSpanIndices]; omega) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ by
      rw [mem_activeSpanIndices] at hi
      exact ⟨⟨i - (q - p), by omega⟩, mem_univ _, by dsimp; omega⟩) (fun _ _ ↦ rfl)

/-- Local linear independence of the `p + 1` active B-splines on a nonempty knot span `(k q, k
  (q + 1))`. -/
theorem linearIndependent_basis_on_Ioo (hk : Monotone k) {q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) :
    LinearIndependent ℝ (fun (r : Fin (p + 1)) (x : Set.Ioo (k q) (k (q + 1))) ↦
      basis k p (q - p + r.val) x.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  refine Fintype.linearIndependent_iff.mp (linearIndependent_basisPoly hk hpq hq) c
    (Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hq).mono fun x hx ↦ ?_))
  have hx0 := congr_fun hc ⟨x, hx⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx0
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_smul, smul_eq_mul, eval_zero]; rw [← hx0]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [basis_eq_eval_basisPoly (fun j ↦ (le_or_gt j q).imp (hk ·) (hk ·)) p _ hx]

/-- Vanishing of all active B-spline coefficients on `(k (p + c), k (p + c + 1))` from vanishing
  of their linear combination. -/
theorem eq_zero_of_sum_basis_eq_zero_on_Ioo (hk : IsSimpleOpenKnot k p m a b) {c : ℕ → ℝ}
    (hsum : ∀ x ∈ Set.Ioo a b, ∑ j ∈ range (m - p - 1), c j * basis k p j x = 0) :
    ∀ j < m - p - 1, c j = 0 := by
  intro j hj; have hm := hk.two_mul_le; let q : ℕ := max p j
  have hq_lo : p ≤ q := le_max_left p j
  have hq_lt : k q < k (q + 1) :=
    hk.strictMonoOn ⟨hq_lo, by omega⟩ ⟨by omega, by omega⟩ (Nat.lt_succ_self q)
  have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_basis_on_Ioo hk.monotone hq_lo
    hq_lt) (fun r : Fin (p + 1) ↦ c (q - p + r.val)) (by
      ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [sum_fin_eq_activeSpan hq_lo (fun i ↦ c i * basis k p i x),
        Finset.sum_subset (s₂ := range (m - p - 1))
          (fun i hi ↦ by rw [mem_activeSpanIndices] at hi; exact mem_range.mpr (by omega))
          (fun i _ hi ↦ by by_contra hne; exact hi (mem_activeSpanIndices_of_basis_ne_zero
            hk.monotone ⟨hx.1.le, hx.2⟩ (right_ne_zero_of_mul hne)))]
      exact hsum x ⟨(hk.mem_Icc q).1.trans_lt hx.1, hx.2.trans_le (hk.mem_Icc (q + 1)).2⟩)
    ⟨j - (q - p), by omega⟩
  simpa [show q - p + (j - (q - p)) = j by omega] using hcoeff

/-- Unique representation of every polynomial of degree at most `p` on `(k q, k (q + 1))` as a
  linear combination of the `p + 1` active B-splines. -/
theorem existsUnique_poly_eq_sum_basis_on_Ioo (hk : Monotone k) {q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∃! c : Fin (p + 1) → ℝ, ∀ x ∈ Set.Ioo (k q) (k (q + 1)),
      P.eval x = ∑ r : Fin (p + 1), c r * basis k p (q - p + r.val) x := by
  let c₀ : Fin (p + 1) → ℝ := fun r ↦ deBoorFixDual k p (q - p + r.val) (k q) P
  have hc₀_eq : ∀ x ∈ Set.Ioo (k q) (k (q + 1)),
      P.eval x = ∑ r : Fin (p + 1), c₀ r * basis k p (q - p + r.val) x := fun x hx ↦ by
    have hrepro := congrArg (Polynomial.eval x) (sum_deBoorFixDual_mul_basisPoly hk hpq hq (k q) hP)
    simp only [eval_finsetSum, eval_mul, eval_C] at hrepro
    rw [← hrepro, sum_fin_eq_activeSpan hpq (fun i ↦ deBoorFixDual k p i (k q) P * basis k p i x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [basis_eq_eval_basisPoly (fun j ↦ (le_or_gt j q).imp (hk ·) (hk ·)) p _ hx]
  refine ⟨c₀, hc₀_eq, fun c hc ↦ funext fun r ↦ sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_basis_on_Ioo hk hpq hq)
      (fun s ↦ c s - c₀ s) (by
        ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          sub_mul, Finset.sum_sub_distrib]; rw [← hc x hx, ← hc₀_eq x hx, sub_self]) r)⟩

/-- Closed form of the rightmost active B-spline `basis k p q` on `(k q, k (q + 1))` as a
  positive multiple of `(x - k q) ^ p`. -/
theorem basis_eq_const_mul_sub_pow_on_Ioo (hk : Monotone k) (p q : ℕ) (hq : k q < k (q + 1)) :
    ∃ c > 0, ∀ x ∈ Set.Ioo (k q) (k (q + 1)), basis k p q x = c * (x - k q) ^ p := by
  induction p with
  | zero => exact ⟨1, zero_lt_one, fun x hx ↦ by
      rw [basis_zero_apply, ite_eq_left ⟨hx.1.le, hx.2⟩, pow_zero, mul_one]⟩
  | succ p ih =>
    obtain ⟨c, hc_pos, hc⟩ := ih; have hlt : k q < k (q + p + 1) := hq.trans_le (hk (by omega))
    refine ⟨c / (k (q + p + 1) - k q), div_pos hc_pos (sub_pos.mpr hlt), fun x hx ↦ ?_⟩
    rw [basis_succ_apply, ite_eq_right (ne_of_gt hlt),
      basis_eq_zero_of_lt hk hx.2, mul_zero, ite_self, add_zero, hc x hx, pow_succ]; ring

/-- Closed form of the leftmost active B-spline `basis k p (q - p)` on `(k q, k (q + 1))` as a
  positive multiple of `(k (q + 1) - x) ^ p`. -/
theorem basis_eq_const_mul_right_sub_pow_on_Ioo (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) :
    ∃ c > 0, ∀ x ∈ Set.Ioo (k q) (k (q + 1)), basis k p (q - p) x = c * (k (q + 1) - x) ^ p := by
  induction p with
  | zero => exact ⟨1, zero_lt_one, fun x hx ↦ by
      rw [Nat.sub_zero, basis_zero_apply, ite_eq_left ⟨hx.1.le, hx.2⟩, pow_zero, mul_one]⟩
  | succ p ih =>
    obtain ⟨c, hc_pos, hc⟩ := ih (Nat.le_of_succ_le hpq)
    have hlt : k (q - p) < k (q + 1) := (hk (by omega : q - p ≤ q)).trans_lt hq
    refine ⟨c / (k (q + 1) - k (q - p)), div_pos hc_pos (sub_pos.mpr hlt), fun x hx ↦ ?_⟩
    rw [basis_succ_apply, show q - (p + 1) + 1 = q - p by omega,
      show q - (p + 1) + p + 2 = q + 1 by omega,
      basis_eq_zero_of_le hk (by rw [show q - (p + 1) + p + 1 = q by omega]; exact hx.1.le),
      mul_zero, ite_self, zero_add, ite_eq_right (ne_of_gt hlt), hc x hx, pow_succ]; ring

/-- Insertion of a single knot value `z` at index `idx + 1` into a `ℕ`-indexed knot sequence
  `k`. -/
def insertKnotNat (k : ℕ → ℝ) (idx : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  if j ≤ idx then k j else if j = idx + 1 then z else k (j - 1)

theorem insertKnotNat_def (k : ℕ → ℝ) (idx : ℕ) (z : ℝ) :
    insertKnotNat k idx z = fun j ↦
      if j ≤ idx then k j else if j = idx + 1 then z else k (j - 1) := rfl

@[simp, grind =]
theorem insertKnotNat_apply (k : ℕ → ℝ) (idx : ℕ) (z : ℝ) (j : ℕ) :
    insertKnotNat k idx z j =
      if j ≤ idx then k j else if j = idx + 1 then z else k (j - 1) := rfl

/-- Boehm knot-insertion combination weight for inserting `z` after index `idx` at degree `p`. -/
noncomputable def boehmWeightNat (k : ℕ → ℝ) (p idx : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  if j + p ≤ idx then 1 else if j ≤ idx then (z - k j) / (k (j + p) - k j) else 0

theorem boehmWeightNat_def (k : ℕ → ℝ) (p idx : ℕ) (z : ℝ) :
    boehmWeightNat k p idx z = fun j ↦
      if j + p ≤ idx then 1 else if j ≤ idx then (z - k j) / (k (j + p) - k j) else 0 := rfl

@[simp, grind =]
theorem boehmWeightNat_apply (k : ℕ → ℝ) (p idx : ℕ) (z : ℝ) (j : ℕ) :
    boehmWeightNat k p idx z j =
      if j + p ≤ idx then 1 else if j ≤ idx then (z - k j) / (k (j + p) - k j) else 0 := rfl

private lemma boehmWeightNat_eq_boehmWeight (k : ℕ → ℝ) (p idx j : ℕ) (z : ℝ) :
    boehmWeightNat k p idx z j =
      boehmWeight (fun i : ℤ ↦ k i.toNat) p (idx : ℤ) z ((j : ℤ) + 1) := by
  rw [boehmWeightNat_apply, boehmWeight_apply, boehmRatio_apply]
  split_ifs <;> first | rfl | omega | (congr 1 <;> congr 1 <;> congr 1 <;> omega)

private lemma basis_eq_zBasis_toNat (k : ℕ → ℝ) (p j : ℕ) (x : ℝ) :
    basis k p j x = zBasis (fun i : ℤ ↦ k i.toNat) p ((j : ℤ) + 1) x := by
  have hb := zBasis_eq_basis_shift (fun i : ℤ ↦ k i.toNat) 1 p j x
  rw [show (1 : ℤ) + (j : ℤ) = (j : ℤ) + 1 by omega] at hb
  rw [hb]; congr 1; ext r; congr 1; omega

private lemma insertKnotNat_eq_insertKnot_toNat (k : ℕ → ℝ) (idx : ℕ) (z : ℝ) (j : ℕ) :
    insertKnotNat k idx z j = insertKnot (fun i : ℤ ↦ k i.toNat) (idx : ℤ) z (j : ℤ) := by
  rw [insertKnotNat_apply, insertKnot_apply]
  split_ifs <;> first | omega | simp

/-- Boehm's two-term knot-insertion formula expressing `basis k p j` in terms of `insertKnotNat
  k idx z`. -/
theorem basis_eq_boehm_comb_nat (hk : Monotone k) {idx : ℕ} {z : ℝ}
    (hleft : k idx ≤ z) (hright : z ≤ k (idx + 1)) (p j : ℕ) (x : ℝ) :
    basis k p j x =
      boehmWeightNat k p idx z j * basis (insertKnotNat k idx z) p j x +
        (1 - boehmWeightNat k p idx z (j + 1)) * basis (insertKnotNat k idx z) p (j + 1) x := by
  have hmonoZ : Monotone (fun i : ℤ ↦ k i.toNat) := fun _ _ hab ↦ hk (by omega)
  have hcomb := zBasis_eq_boehm_comb hmonoZ (k := (idx : ℤ)) (z := z)
    (by simpa using hleft) (by simpa [show ((idx : ℤ) + 1).toNat = idx + 1 by omega] using hright)
    p ((j : ℤ) + 1) x
  rw [← basis_eq_zBasis_toNat, ← boehmWeightNat_eq_boehmWeight,
    show boehmWeight (fun i : ℤ ↦ k i.toNat) p (idx : ℤ) z ((j : ℤ) + 1 + 1) =
      boehmWeightNat k p idx z (j + 1) by rw [boehmWeightNat_eq_boehmWeight]; congr 1] at hcomb
  have hcongr (r : ℕ) :
      zBasis (insertKnot (fun i : ℤ ↦ k i.toNat) (idx : ℤ) z) p ((r : ℤ) + 1) x =
        basis (insertKnotNat k idx z) p r x := by
    rw [basis_eq_zBasis_toNat]
    refine zBasis_congr_knots p ((r : ℤ) + 1) x fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [insertKnotNat_eq_insertKnot_toNat, Int.toNat_of_nonneg (by omega)]
  rw [hcomb, hcongr j, show ((j : ℤ) + 1 + 1) = (((j + 1 : ℕ) : ℤ) + 1) by omega, hcongr (j + 1)]

/-- Preservation of `IsSimpleOpenKnot` under inserting a new interior knot strictly inside an
  active knot span. -/
theorem isSimpleOpenKnot_insertKnotNat (hk : IsSimpleOpenKnot k p m a b) {idx : ℕ} {z : ℝ}
    (hlo : p ≤ idx) (hhi : idx < m - p - 1) (hz1 : k idx < z) (hz2 : z < k (idx + 1)) :
    IsSimpleOpenKnot (insertKnotNat k idx z) p (m + 1) a b := by
  have hm := hk.two_mul_le
  refine ⟨by omega, hk.lt_endpoints, fun i j hij ↦ ?_, fun j hj ↦ by
    rw [insertKnotNat_apply, ite_eq_left (by omega)]; exact hk.left_clamped hj,
    fun i hi j hj hij ↦ ?_, fun j hj ↦ by
    rw [insertKnotNat_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hk.right_clamped (by omega)⟩
  · rw [insertKnotNat_apply, insertKnotNat_apply]
    split_ifs with h1 h2 h3 h4 h5
    · exact hk.monotone hij
    · exact (hk.monotone h1).trans hz1.le
    · exact hk.monotone (by omega)
    · omega
    · exact le_rfl
    · exact hz2.le.trans (hk.monotone (by omega))
    · omega
    · omega
    · exact hk.monotone (by omega)
  · rw [Set.mem_Icc] at hi hj; rw [insertKnotNat_apply, insertKnotNat_apply]
    split_ifs with h1 h2 h3 h4 h5
    · exact hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij
    · exact (hk.monotone h1).trans_lt hz1
    · exact hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    · omega
    · omega
    · exact hz2.trans_le (hk.monotone (by omega))
    · omega
    · omega
    · exact hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)

/-- Two-scale matrix entry expressing a B-spline before single-knot insertion in terms of the
  post-insertion B-spline basis. -/
noncomputable def singleStepCoeff (k : ℕ → ℝ) (p idx : ℕ) (z : ℝ) (j q : ℕ) : ℝ :=
  if q = j then boehmWeightNat k p idx z j
  else if q = j + 1 then 1 - boehmWeightNat k p idx z (j + 1) else 0

theorem singleStepCoeff_def (k : ℕ → ℝ) (p idx : ℕ) (z : ℝ) (j q : ℕ) :
    singleStepCoeff k p idx z j q =
      if q = j then boehmWeightNat k p idx z j
      else if q = j + 1 then 1 - boehmWeightNat k p idx z (j + 1) else 0 := rfl

private lemma singleStepCoeff_nonneg (hk : Monotone k) (p idx : ℕ) {z : ℝ}
    (hz1 : k idx ≤ z) (hz2 : z ≤ k (idx + 1)) (j q : ℕ) : 0 ≤ singleStepCoeff k p idx z j q := by
  have hmonoZ : Monotone (fun i : ℤ ↦ k i.toNat) := fun _ _ h ↦ hk (by omega)
  have h1 : (fun i : ℤ ↦ k i.toNat) (idx : ℤ) ≤ z := by simpa using hz1
  have h2 : z ≤ (fun i : ℤ ↦ k i.toNat) ((idx : ℤ) + 1) := by
    simpa [show ((idx : ℤ) + 1).toNat = idx + 1 by omega] using hz2
  rw [singleStepCoeff_def]; split_ifs
  · rw [boehmWeightNat_eq_boehmWeight]; exact boehmWeight_nonneg hmonoZ p (idx : ℤ) z h1 h2 _
  · linarith [boehmWeightNat_eq_boehmWeight k p idx (j + 1) z ▸
      boehmWeight_le_one hmonoZ p (idx : ℤ) z h1 h2 ((j + 1 : ℕ) + 1 : ℤ)]
  · exact le_rfl

private lemma singleStepCoeff_sum_basis (hk : Monotone k) {idx : ℕ} {z : ℝ}
    (hz1 : k idx ≤ z) (hz2 : z ≤ k (idx + 1)) {j : ℕ} (hj : j < m - p - 1) (x : ℝ) :
    basis k p j x = ∑ q ∈ range (m + 1 - p - 1),
      singleStepCoeff k p idx z j q * basis (insertKnotNat k idx z) p q x := by
  rw [basis_eq_boehm_comb_nat hk hz1 hz2 p j x]
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ range (m + 1 - p - 1) := fun q hq ↦ by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> exact mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub (fun q _ hq ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hq; simp [singleStepCoeff, hq.1, hq.2]),
    Finset.sum_pair (by omega)]
  simp [singleStepCoeff]

private lemma sum_singleStepCoeff_eq_one {idx : ℕ} {z : ℝ} (hlo : p ≤ idx) (hhi : idx < m - p - 1)
    {q : ℕ} (hq : q < m + 1 - p - 1) :
    ∑ j ∈ range (m - p - 1), singleStepCoeff k p idx z j q = 1 := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [singleStepCoeff, hj.symm])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
    simp [singleStepCoeff, boehmWeightNat_apply, hlo]
  · by_cases hql : q = m - p - 1
    · subst hql
      rw [Finset.sum_eq_single (m - p - 2) (fun j hj hne ↦ by
          have := mem_range.mp hj
          simp [singleStepCoeff, show m - p - 1 ≠ j by omega, show m - p - 1 ≠ j + 1 by omega])
        (fun h ↦ absurd (mem_range.mpr (by omega)) h),
        singleStepCoeff, ite_eq_right (by omega), ite_eq_left (by omega),
        boehmWeightNat_apply, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    · have hsub : ({q - 1, q} : Finset ℕ) ⊆ range (m - p - 1) := fun j hj ↦ by
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
          simp only [mem_insert, mem_singleton, not_or] at hj
          simp [singleStepCoeff, show q ≠ j by omega, show q ≠ j + 1 by omega]),
        Finset.sum_pair (by omega), singleStepCoeff, ite_eq_right (by omega),
        ite_eq_left (by omega), singleStepCoeff, ite_eq_left rfl, show q - 1 + 1 = q by omega]; ring

private lemma singleStepCoeff_pos_iff_index (hk : IsSimpleOpenKnot k p m a b) {idx : ℕ} {z : ℝ}
    (hz1 : k idx < z) (hz2 : z < k (idx + 1)) {j q : ℕ} :
    0 < singleStepCoeff k p idx z j q ↔
      (q = j ∧ j ≤ idx) ∨ (q = j + 1 ∧ idx < j + 1 + p) := by
  have hrp (r : ℕ) (h1 : ¬ r + p ≤ idx) (h2 : r ≤ idx) :
      0 < (z - k r) / (k (r + p) - k r) ∧ (z - k r) / (k (r + p) - k r) < 1 := by
    have hlt1 : k r < z := (hk.monotone h2).trans_lt hz1
    have hlt2 : z < k (r + p) := hz2.trans_le (hk.monotone (by omega))
    exact ⟨div_pos (sub_pos.mpr hlt1) (sub_pos.mpr (hlt1.trans hlt2)),
      (div_lt_one (sub_pos.mpr (hlt1.trans hlt2))).mpr (by linarith)⟩
  rw [singleStepCoeff_def]; split_ifs with hqj hqj1
  · subst hqj; rw [boehmWeightNat_apply]; split_ifs with h1 h2
    · exact ⟨fun _ ↦ Or.inl ⟨rfl, by omega⟩, fun _ ↦ zero_lt_one⟩
    · exact ⟨fun _ ↦ Or.inl ⟨rfl, h2⟩, fun _ ↦ (hrp q h1 h2).1⟩
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
  · subst hqj1; rw [boehmWeightNat_apply]; split_ifs with h1 h2
    · exact ⟨fun h ↦ by linarith, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
    · exact ⟨fun _ ↦ Or.inr ⟨rfl, by omega⟩, fun _ ↦ by linarith [(hrp (j + 1) h1 h2).2]⟩
    · exact ⟨fun _ ↦ Or.inr ⟨rfl, by omega⟩, fun _ ↦ by norm_num⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction⟩

private lemma support_of_singleStepCoeff_pos (hk : IsSimpleOpenKnot k p m a b) {idx : ℕ} {z : ℝ}
    (hz1 : k idx < z) (hz2 : z < k (idx + 1)) {j q : ℕ}
    (hpos : 0 < singleStepCoeff k p idx z j q) :
    k j ≤ insertKnotNat k idx z q ∧ insertKnotNat k idx z (q + p + 1) ≤ k (j + p + 1) := by
  rcases (singleStepCoeff_pos_iff_index hk hz1 hz2).mp hpos with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
  · refine ⟨by rw [insertKnotNat_apply, ite_eq_left hj], ?_⟩
    rw [insertKnotNat_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact hz2.le.trans (hk.monotone (by omega))
    · exact hk.monotone (by omega)
  · refine ⟨?_, ?_⟩
    · rw [insertKnotNat_apply]
      split_ifs with h1 h2
      · exact hk.monotone (by omega)
      · exact (hk.monotone (by omega)).trans hz1.le
      · exact le_of_eq (congrArg k (by omega))
    · rw [insertKnotNat_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact le_of_eq (congrArg k (by omega))

/-- Dyadic midpoint refinement of a simple open knot sequence `k`, bisecting each of the
  `numSpans p m` active knot spans. -/
noncomputable def bisectKnot (k : ℕ → ℝ) (p m : ℕ) (j : ℕ) : ℝ :=
  if j ≤ p then k j
  else if j - p < 2 * numSpans p m then
    if (j - p) % 2 = 0 then k (p + (j - p) / 2)
    else (k (p + (j - p) / 2) + k (p + (j - p) / 2 + 1)) / 2
  else k (m - p - 1)

theorem bisectKnot_def (k : ℕ → ℝ) (p m : ℕ) :
    bisectKnot k p m = fun j ↦
      if j ≤ p then k j
      else if j - p < 2 * numSpans p m then
        if (j - p) % 2 = 0 then k (p + (j - p) / 2)
        else (k (p + (j - p) / 2) + k (p + (j - p) / 2 + 1)) / 2
      else k (m - p - 1) := rfl

/-- Even interior indices of `bisectKnot k p m` coincide with the original active knots `k (p +
  c)`. -/
theorem bisectKnot_even {c : ℕ} (hm : 2 * (p + 1) ≤ m) (hc : c ≤ numSpans p m) :
    bisectKnot k p m (p + 2 * c) = k (p + c) := by
  rw [numSpans_def] at hc; rw [bisectKnot]
  rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hc_pos
  · simp
  · rw [ite_eq_right (by omega)]
    rcases eq_or_lt_of_le hc with rfl | hc_lt
    · rw [ite_eq_right (by rw [numSpans_def]; omega)]; congr 1; omega
    · rw [ite_eq_left (by rw [numSpans_def]; omega), ite_eq_left (by omega),
        show p + (p + 2 * c - p) / 2 = p + c by omega]

/-- Odd interior indices of `bisectKnot k p m` are the midpoints `(k (p + c) + k (p + c + 1)) /
  2` of the original active spans. -/
theorem bisectKnot_odd {c : ℕ} (hc : c < numSpans p m) :
    bisectKnot k p m (p + 2 * c + 1) = (k (p + c) + k (p + c + 1)) / 2 := by
  rw [bisectKnot, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    show (p + 2 * c + 1 - p) / 2 = c by omega]

/-- Successor even interior knot formula for `bisectKnot k p m`. -/
theorem bisectKnot_even_succ {c : ℕ} (hm : 2 * (p + 1) ≤ m) (hc : c < numSpans p m) :
    bisectKnot k p m (p + 2 * c + 2) = k (p + c + 1) := by
  simpa [Nat.mul_add, Nat.add_assoc] using bisectKnot_even (k := k) (c := c + 1) hm (by omega)

/-- Each active span of `bisectKnot k p m` has half the length of its parent coarse span. -/
theorem bisectKnot_span_length {c : ℕ} (hm : 2 * (p + 1) ≤ m) (hc : c < numSpans p m) :
    bisectKnot k p m (p + 2 * c + 1) - bisectKnot k p m (p + 2 * c) =
        (k (p + c + 1) - k (p + c)) / 2 ∧
      bisectKnot k p m (p + 2 * c + 2) - bisectKnot k p m (p + 2 * c + 1) =
        (k (p + c + 1) - k (p + c)) / 2 := by
  rw [bisectKnot_even hm hc.le, bisectKnot_odd hc, bisectKnot_even_succ hm hc]; constructor <;> ring

/-- Dyadic midpoint bisection preserves `IsSimpleOpenKnot` with `m + numSpans p m` as the
  refined last knot index. -/
theorem isSimpleOpenKnot_bisectKnot (hk : IsSimpleOpenKnot k p m a b) :
    IsSimpleOpenKnot (bisectKnot k p m) p (m + (m - 2 * p - 1)) a b := by
  have hm := hk.two_mul_le; have hS : numSpans p m = m - 2 * p - 1 := rfl
  have hstep : ∀ i, p ≤ i → i < p + 2 * numSpans p m →
      bisectKnot k p m i < bisectKnot k p m (i + 1) := fun i hi1 hi2 ↦ by
    let c := (i - p) / 2; have hc : c < numSpans p m := by omega
    by_cases hev : (i - p) % 2 = 0
    · rw [show i = p + 2 * c by omega, bisectKnot_even hm hc.le, bisectKnot_odd hc]
      linarith [hk.strictMono_span hc]
    · rw [show i = p + 2 * c + 1 by omega, show p + 2 * c + 1 + 1 = p + 2 * c + 2 by omega,
        bisectKnot_odd hc, bisectKnot_even_succ hm hc]; linarith [hk.strictMono_span hc]
  have hstrict_Icc : StrictMonoOn (bisectKnot k p m) (Set.Icc p (p + 2 * numSpans p m)) := by
    intro i hi j hj hij; rw [Set.mem_Icc] at hi hj
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    induction d with
    | zero => exact hstep i hi.1 (by omega)
    | succ d ih =>
      exact (ih (by omega) (by omega)).trans (hstep (i + (d + 1)) (by omega) (by omega))
  have htop : m + (m - 2 * p - 1) - p - 1 = p + 2 * numSpans p m := by omega
  have hleft : ∀ j ≤ p, bisectKnot k p m j = a := fun j hj ↦ by
    rw [bisectKnot, ite_eq_left hj]; exact hk.left_clamped hj
  have hright : ∀ j, m + (m - 2 * p - 1) - p - 1 ≤ j → bisectKnot k p m j = b := fun j hj ↦ by
    rw [bisectKnot, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hk.right_clamped le_rfl
  refine ⟨by omega, hk.lt_endpoints, fun i j hij ↦ ?_, hleft, htop ▸ hstrict_Icc, hright⟩
  rcases le_or_gt i p with hi | hi
  · rw [hleft i hi]
    rcases le_or_gt j p with hj | hj
    · rw [hleft j hj]
    · rcases le_or_gt j (p + 2 * numSpans p m) with hj2 | hj2
      · rw [← hleft p le_rfl]; exact hstrict_Icc.monotoneOn ⟨le_rfl, by omega⟩ ⟨hj.le, hj2⟩ hj.le
      · rw [hright j (by omega)]; exact hk.lt_endpoints.le
  · rcases le_or_gt j (p + 2 * numSpans p m) with hj2 | hj2
    · exact hstrict_Icc.monotoneOn ⟨hi.le, by omega⟩ ⟨by omega, hj2⟩ hij
    · rw [hright j (by omega)]
      rcases le_or_gt i (p + 2 * numSpans p m) with hi2 | hi2
      · rw [← hright (p + 2 * numSpans p m) (by omega)]
        exact hstrict_Icc.monotoneOn ⟨hi.le, hi2⟩ ⟨by omega, le_rfl⟩ hi2
      · rw [hright i (by omega)]

/-- Intermediate knot sequence after inserting the first `s` span midpoints during dyadic
  refinement. -/
noncomputable def bisectStepKnot (k : ℕ → ℝ) (p m : ℕ) : ℕ → ℕ → ℝ
  | 0 => k
  | r + 1 => insertKnotNat (bisectStepKnot k p m r) (p + 2 * r)
      ((k (p + r) + k (p + r + 1)) / 2)

/-- Cumulative refinement matrix entries after `s` midpoint insertions. -/
noncomputable def bisectStepCoeff (k : ℕ → ℝ) (p m : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, j, q => if j = q then 1 else 0
  | r + 1, j, q =>
      ∑ u ∈ range (m + r - p - 1), bisectStepCoeff k p m r j u *
        singleStepCoeff (bisectStepKnot k p m r) p (p + 2 * r)
          ((k (p + r) + k (p + r + 1)) / 2) u q

/-- Two-scale dyadic refinement coefficient `R_{j, q}` expressing coarse B-spline `j` in the
  `bisectKnot k p m` basis. -/
noncomputable def refineCoeff (k : ℕ → ℝ) (p m j q : ℕ) : ℝ :=
  bisectStepCoeff k p m (numSpans p m) j q

theorem refineCoeff_def (k : ℕ → ℝ) (p m j q : ℕ) :
    refineCoeff k p m j q = bisectStepCoeff k p m (numSpans p m) j q := rfl

private lemma bisectStepKnot_spec :
    ∀ r ≤ numSpans p m, ∀ j : ℕ,
      bisectStepKnot k p m r j =
        if j ≤ p then k j
        else if j - p < 2 * r then
          if (j - p) % 2 = 0 then k (p + (j - p) / 2)
          else (k (p + (j - p) / 2) + k (p + (j - p) / 2 + 1)) / 2
        else k (j - r) := by
  intro r hr; induction r with
  | zero => intro j; simp [bisectStepKnot]
  | succ r ih =>
    intro j; rw [bisectStepKnot, insertKnotNat_apply]
    by_cases h1 : j ≤ p + 2 * r
    · rw [ite_eq_left h1, ih (by omega) j]
      by_cases hj : j ≤ p
      · simp [hj]
      · rw [ite_eq_right hj, ite_eq_right hj]
        by_cases hlt : j - p < 2 * r
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j - p < 2 * (r + 1))]
        · have heq : j = p + 2 * r := by omega
          subst heq; rw [ite_eq_right hlt, ite_eq_left (by omega), ite_eq_left (by omega)]
          congr 1; omega
    · by_cases h2 : j = p + 2 * r + 1
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega),
          show (p + 2 * r + 1 - p) / 2 = r by omega]
      · rw [ite_eq_right h1, ite_eq_right h2, ih (by omega) (j - 1), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1; omega

private lemma bisectStepKnot_final (hk : IsSimpleOpenKnot k p m a b) :
    bisectStepKnot k p m (numSpans p m) = bisectKnot k p m := by
  have hm := hk.two_mul_le; ext j; rw [bisectStepKnot_spec (numSpans p m) le_rfl j, bisectKnot]
  by_cases h1 : j ≤ p
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : j - p < 2 * numSpans p m
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2,
        hk.right_clamped (by rw [numSpans_def] at h2 ⊢; omega), hk.right_clamped le_rfl]

private lemma bisectStepKnot_endpoints {r : ℕ} (hr : r < numSpans p m) :
    bisectStepKnot k p m r (p + 2 * r) = k (p + r) ∧
      bisectStepKnot k p m r (p + 2 * r + 1) = k (p + r + 1) := by
  refine ⟨?_, ?_⟩
  · rw [bisectStepKnot_spec r hr.le]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
  · rw [bisectStepKnot_spec r hr.le, ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega

private lemma isSimpleOpenKnot_bisectStepKnot (hk : IsSimpleOpenKnot k p m a b) :
    ∀ r ≤ numSpans p m, IsSimpleOpenKnot (bisectStepKnot k p m r) p (m + r) a b := by
  intro r hr; induction r with
  | zero => simpa [bisectStepKnot] using hk
  | succ r ih =>
    obtain ⟨hL, hR⟩ := bisectStepKnot_endpoints (k := k) (p := p) (m := m) (r := r) (by omega)
    have hspan := hk.strictMono_span (by omega : r < numSpans p m)
    rw [bisectStepKnot, show m + (r + 1) = (m + r) + 1 by omega]
    exact isSimpleOpenKnot_insertKnotNat (ih (by omega)) (by omega)
      (by rw [numSpans_def] at hr; omega) (by rw [hL]; linarith) (by rw [hR]; linarith)

private lemma bisectStepCoeff_props (hk : IsSimpleOpenKnot k p m a b) :
    ∀ r ≤ numSpans p m,
      (∀ j < m - p - 1, ∀ q, 0 ≤ bisectStepCoeff k p m r j q) ∧
      (∀ j < m - p - 1, ∀ x : ℝ, basis k p j x = ∑ q ∈ range (m + r - p - 1),
          bisectStepCoeff k p m r j q * basis (bisectStepKnot k p m r) p q x) ∧
      (∀ q < m + r - p - 1, ∑ j ∈ range (m - p - 1), bisectStepCoeff k p m r j q = 1) ∧
      (∀ j < m - p - 1, ∀ q < m + r - p - 1, 0 < bisectStepCoeff k p m r j q →
          k j ≤ bisectStepKnot k p m r q ∧
            bisectStepKnot k p m r (q + p + 1) ≤ k (j + p + 1)) ∧
      (∀ j < m - p - 1, ∀ q < m + r - p - 1, 0 < bisectStepCoeff k p m r j q ↔
          j + min r (j - p) ≤ q ∧ q ≤ j + min r (j + 1)) := by
  have hm := hk.two_mul_le; intro r hr; induction r with
  | zero =>
    refine ⟨fun _ _ _ ↦ by simp [bisectStepCoeff]; split_ifs <;> norm_num,
      fun j hj x ↦ by
        simp only [Nat.add_zero, bisectStepCoeff, bisectStepKnot]
        rw [Finset.sum_eq_single j (fun _ _ hq ↦ by simp [hq.symm])
          (fun h ↦ absurd (mem_range.mpr hj) h)]; simp,
      fun q hq ↦ by
        simp only [bisectStepCoeff]
        rw [Finset.sum_eq_single q (fun _ _ hj ↦ by simp [hj])
          (fun h ↦ absurd (mem_range.mpr (by omega)) h)]; simp,
      fun j _ q _ hpos ↦ by
        simp only [bisectStepCoeff, bisectStepKnot] at hpos ⊢
        split_ifs at hpos with h
        · subst h; exact ⟨le_rfl, le_rfl⟩
        · exact absurd hpos (lt_irrefl 0),
      fun j _ q _ ↦ by
        simp only [bisectStepCoeff, Nat.zero_min, add_zero]; split_ifs with h
        · subst h; exact ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ zero_lt_one⟩
        · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun ⟨h1, h2⟩ ↦ absurd (le_antisymm h1 h2) h⟩⟩
  | succ r ih =>
    obtain ⟨hnn, hexp, hpart, hsupp, hidx⟩ := ih (by omega)
    have hkr := isSimpleOpenKnot_bisectStepKnot hk r (by omega)
    obtain ⟨hL, hR⟩ := bisectStepKnot_endpoints (k := k) (p := p) (m := m) (r := r) (by omega)
    have hspan := hk.strictMono_span (by omega : r < numSpans p m)
    have hz1 : bisectStepKnot k p m r (p + 2 * r) < (k (p + r) + k (p + r + 1)) / 2 := by
      rw [hL]; linarith
    have hz2 : (k (p + r) + k (p + r + 1)) / 2 < bisectStepKnot k p m r (p + 2 * r + 1) := by
      rw [hR]; linarith
    have hidx_hi : p + 2 * r < m + r - p - 1 := by rw [numSpans_def] at hr; omega
    have hterm_nn (j : ℕ) (hj : j < m - p - 1) (q : ℕ) :
        ∀ u ∈ range (m + r - p - 1), 0 ≤ bisectStepCoeff k p m r j u *
          singleStepCoeff (bisectStepKnot k p m r) p (p + 2 * r)
            ((k (p + r) + k (p + r + 1)) / 2) u q := fun u _ ↦
      mul_nonneg (hnn j hj u)
        (singleStepCoeff_nonneg hkr.monotone p (p + 2 * r) hz1.le hz2.le u q)
    have hsplit {j u q : ℕ} (hj : j < m - p - 1) (hpos : 0 < bisectStepCoeff k p m r j u *
        singleStepCoeff (bisectStepKnot k p m r) p (p + 2 * r)
          ((k (p + r) + k (p + r + 1)) / 2) u q) :
        0 < bisectStepCoeff k p m r j u ∧
          0 < singleStepCoeff (bisectStepKnot k p m r) p (p + 2 * r)
            ((k (p + r) + k (p + r + 1)) / 2) u q :=
      ⟨lt_of_le_of_ne (hnn j hj u) fun h0 ↦ by rw [← h0, zero_mul] at hpos; exact lt_irrefl 0 hpos,
       lt_of_le_of_ne (singleStepCoeff_nonneg hkr.monotone p (p + 2 * r) hz1.le hz2.le u q)
         fun h0 ↦ by rw [← h0, mul_zero] at hpos; exact lt_irrefl 0 hpos⟩
    refine ⟨fun j hj q ↦ Finset.sum_nonneg (hterm_nn j hj q), ?_, ?_, ?_, ?_⟩
    · intro j hj x; rw [hexp j hj x]
      have hsub : ∀ u ∈ range (m + r - p - 1),
          bisectStepCoeff k p m r j u * basis (bisectStepKnot k p m r) p u x =
            ∑ q ∈ range (m + (r + 1) - p - 1),
              (bisectStepCoeff k p m r j u * singleStepCoeff (bisectStepKnot k p m r) p (p + 2 * r)
                ((k (p + r) + k (p + r + 1)) / 2) u q) *
                basis (bisectStepKnot k p m (r + 1)) p q x := fun u hu ↦ by
        rw [singleStepCoeff_sum_basis hkr.monotone (m := m + r) hz1.le hz2.le (mem_range.mp hu) x,
          Finset.mul_sum, show m + r + 1 - p - 1 = m + (r + 1) - p - 1 by omega]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [bisectStepKnot]; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [bisectStepCoeff, Finset.sum_mul]
    · intro q hq; simp only [bisectStepCoeff]; rw [Finset.sum_comm]
      calc ∑ u ∈ range (m + r - p - 1), ∑ j ∈ range (m - p - 1),
              bisectStepCoeff k p m r j u * singleStepCoeff (bisectStepKnot k p m r) p (p + 2 * r)
                ((k (p + r) + k (p + r + 1)) / 2) u q
          = ∑ u ∈ range (m + r - p - 1), singleStepCoeff (bisectStepKnot k p m r) p (p + 2 * r)
              ((k (p + r) + k (p + r + 1)) / 2) u q := Finset.sum_congr rfl fun u hu ↦ by
            rw [← Finset.sum_mul, hpart u (mem_range.mp hu), one_mul]
        _ = 1 := sum_singleStepCoeff_eq_one (by omega) hidx_hi (by omega)
    · intro j hj q _ hpos; rw [bisectStepCoeff] at hpos
      obtain ⟨u, hu, hu_pos⟩ := (Finset.sum_pos_iff_of_nonneg (hterm_nn j hj q)).mp hpos
      obtain ⟨h1, h2⟩ := hsplit hj hu_pos
      obtain ⟨hs1, hs2⟩ := hsupp j hj u (mem_range.mp hu) h1
      obtain ⟨ht1, ht2⟩ := support_of_singleStepCoeff_pos hkr hz1 hz2 h2
      exact ⟨hs1.trans ht1, ht2.trans hs2⟩
    · intro j hj q hq; rw [bisectStepCoeff, Finset.sum_pos_iff_of_nonneg (hterm_nn j hj q)]
      constructor
      · rintro ⟨u, hu, hu_pos⟩
        obtain ⟨h1, h2⟩ := hsplit hj hu_pos
        obtain ⟨hlo, hhi⟩ := (hidx j hj u (mem_range.mp hu)).mp h1
        rcases (singleStepCoeff_pos_iff_index hkr hz1 hz2).mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · rintro ⟨hlo, hhi⟩
        by_cases hq_le : q ≤ p + 2 * r ∧ q ≤ j + min r (j + 1)
        · exact ⟨q, mem_range.mpr (by omega),
            mul_pos ((hidx j hj q (by omega)).mpr ⟨by omega, hq_le.2⟩)
              ((singleStepCoeff_pos_iff_index hkr hz1 hz2).mpr (Or.inl ⟨rfl, hq_le.1⟩))⟩
        · exact ⟨q - 1, mem_range.mpr (by omega),
            mul_pos ((hidx j hj (q - 1) (by omega)).mpr ⟨by omega, by omega⟩)
              ((singleStepCoeff_pos_iff_index hkr hz1 hz2).mpr (Or.inr ⟨by omega, by omega⟩))⟩

/-- Two-scale refinement identity expanding `basis k p j` as `∑ q, refineCoeff k p m j q * basis
  (bisectKnot k p m) p q`. -/
theorem basis_eq_sum_refineCoeff (hk : IsSimpleOpenKnot k p m a b) {j : ℕ} (hj : j < m - p - 1)
    (x : ℝ) : basis k p j x = ∑ q ∈ range (m + (m - 2 * p - 1) - p - 1),
      refineCoeff k p m j q * basis (bisectKnot k p m) p q x := by
  have h := (bisectStepCoeff_props hk (numSpans p m) le_rfl).2.1 j hj x
  rwa [bisectStepKnot_final hk] at h

/-- Nonnegativity of all dyadic two-scale B-spline refinement coefficients. -/
theorem refineCoeff_nonneg (hk : IsSimpleOpenKnot k p m a b) {j : ℕ} (hj : j < m - p - 1)
    (q : ℕ) : 0 ≤ refineCoeff k p m j q :=
  (bisectStepCoeff_props hk (numSpans p m) le_rfl).1 j hj q

/-- Column-stochasticity `∑ j, refineCoeff k p m j q = 1` of the dyadic B-spline refinement
  coefficients. -/
theorem sum_refineCoeff_eq_one (hk : IsSimpleOpenKnot k p m a b) {q : ℕ}
    (hq : q < m + (m - 2 * p - 1) - p - 1) :
    ∑ j ∈ range (m - p - 1), refineCoeff k p m j q = 1 :=
  (bisectStepCoeff_props hk (numSpans p m) le_rfl).2.2.1 q hq

/-- Uniqueness of the dyadic refinement coefficients from local linear independence on `[a, b)`. -/
theorem refineCoeff_unique (hk : IsSimpleOpenKnot k p m a b) {j : ℕ} (hj : j < m - p - 1)
    (c : ℕ → ℝ) (heq : ∀ x ∈ Set.Ioo a b, basis k p j x =
      ∑ q ∈ range (m + (m - 2 * p - 1) - p - 1), c q * basis (bisectKnot k p m) p q x) :
    ∀ q < m + (m - 2 * p - 1) - p - 1, c q = refineCoeff k p m j q := fun q hq ↦ sub_eq_zero.mp <|
  eq_zero_of_sum_basis_eq_zero_on_Ioo (isSimpleOpenKnot_bisectKnot hk)
    (c := fun q ↦ c q - refineCoeff k p m j q) (fun x hx ↦ by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← heq x hx, ← basis_eq_sum_refineCoeff hk hj x, sub_self]) q hq

/-- Combinatorial index characterization of strict positivity `0 < refineCoeff k p m j q`. -/
theorem refineCoeff_pos_iff_index (hk : IsSimpleOpenKnot k p m a b) {j q : ℕ}
    (hj : j < m - p - 1) (hq : q < m + (m - 2 * p - 1) - p - 1) :
    0 < refineCoeff k p m j q ↔
      j + (j - p) ≤ q ∧ q ≤ j + min (m - 2 * p - 1) (j + 1) := by
  have hm := hk.two_mul_le
  have h := (bisectStepCoeff_props hk (numSpans p m) le_rfl).2.2.2.2 j hj q hq
  rw [show min (numSpans p m) (j - p) = j - p by rw [numSpans_def]; omega] at h
  simpa only [refineCoeff_def, numSpans_def] using h

/-- Coarse-to-fine open-support containment `Ioo (k' q) (k' (q + p + 1)) ⊆ Ioo (k j) (k (j + p +
  1))` whenever `0 < refineCoeff k p m j q`. -/
theorem refineCoeff_support_of_pos (hk : IsSimpleOpenKnot k p m a b) {j q : ℕ}
    (hj : j < m - p - 1) (hq : q < m + (m - 2 * p - 1) - p - 1)
    (hpos : 0 < refineCoeff k p m j q) :
    k j ≤ bisectKnot k p m q ∧ bisectKnot k p m (q + p + 1) ≤ k (j + p + 1) := by
  have h := (bisectStepCoeff_props hk (numSpans p m) le_rfl).2.2.2.1 j hj q hq hpos
  rwa [bisectStepKnot_final hk] at h

/-- Vanishing `refineCoeff k p m j q = 0` whenever the fine open support is not contained in the
  coarse open support. -/
theorem refineCoeff_eq_zero_of_not_support (hk : IsSimpleOpenKnot k p m a b) {j q : ℕ}
    (hj : j < m - p - 1) (hq : q < m + (m - 2 * p - 1) - p - 1)
    (hnot : ¬ (k j ≤ bisectKnot k p m q ∧ bisectKnot k p m (q + p + 1) ≤ k (j + p + 1))) :
    refineCoeff k p m j q = 0 :=
  (refineCoeff_nonneg hk hj q).eq_or_lt.elim Eq.symm fun h ↦
    absurd (refineCoeff_support_of_pos hk hj hq h) hnot

private lemma refineCoeff_left_index_of_le (hk : IsSimpleOpenKnot k p m a b) {j q : ℕ}
    (hjp : p < j) (hj : j < m - p - 1) (hL : k j ≤ bisectKnot k p m q) : j + (j - p) ≤ q := by
  have hm := hk.two_mul_le; have hk' := isSimpleOpenKnot_bisectKnot hk
  have hkj : k j = bisectKnot k p m (j + (j - p)) := by
    have := bisectKnot_even (k := k) (p := p) (m := m) (c := j - p) hm (by rw [numSpans_def]; omega)
    simpa [show p + 2 * (j - p) = j + (j - p) by omega, show p + (j - p) = j by omega]
      using this.symm
  by_contra hlt; push Not at hlt; rw [hkj] at hL
  rcases le_or_gt q p with hqp | hqp
  · linarith [hk'.left_clamped hqp, hk'.left_clamped le_rfl,
      hk'.strictMonoOn ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega : p < j + (j - p))]
  · linarith [hk'.strictMonoOn ⟨hqp.le, by omega⟩ ⟨by omega, by omega⟩ hlt]

private lemma refineCoeff_right_index_of_le (hk : IsSimpleOpenKnot k p m a b) {j q : ℕ}
    (hhi : j + p + 1 < m - p - 1) (hR : bisectKnot k p m (q + p + 1) ≤ k (j + p + 1)) :
    q ≤ j + (j + 1) := by
  have hm := hk.two_mul_le; have hk' := isSimpleOpenKnot_bisectKnot hk
  have hkj_r : k (j + p + 1) = bisectKnot k p m (j + (j + 1) + p + 1) := by
    have := bisectKnot_even (k := k) (p := p) (m := m) (c := j + 1) hm (by rw [numSpans_def]; omega)
    simpa [show p + 2 * (j + 1) = j + (j + 1) + p + 1 by omega,
      show p + (j + 1) = j + p + 1 by omega] using this.symm
  by_contra hgt; push Not at hgt; rw [hkj_r] at hR
  rcases le_or_gt (q + p + 1) (m + (m - 2 * p - 1) - p - 1) with hqb' | hqb'
  · linarith [hk'.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, hqb'⟩
      (by omega : j + (j + 1) + p + 1 < q + p + 1)]
  · linarith [hk'.right_clamped hqb'.le, hk'.right_clamped le_rfl,
      hk'.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩
        (by omega : j + (j + 1) + p + 1 < m + (m - 2 * p - 1) - p - 1)]

/-- Clamped knot-index characterization of `0 < refineCoeff k p m j q`. -/
theorem refineCoeff_pos_iff_clamped (hk : IsSimpleOpenKnot k p m a b) {j q : ℕ}
    (hj : j < m - p - 1) (hq : q < m + (m - 2 * p - 1) - p - 1) :
    0 < refineCoeff k p m j q ↔
      k j ≤ bisectKnot k p m q ∧ bisectKnot k p m (q + p + 1) ≤ k (j + p + 1) ∧
        j ≤ q ∧ q ≤ j + (m - 2 * p - 1) := by
  have hm := hk.two_mul_le
  refine ⟨fun hpos ↦ ?_, fun ⟨hL, hR, hjb, hqb⟩ ↦ ?_⟩
  · obtain ⟨hL, hR⟩ := refineCoeff_support_of_pos hk hj hq hpos
    obtain ⟨h1, h2⟩ := (refineCoeff_pos_iff_index hk hj hq).mp hpos
    exact ⟨hL, hR, by omega, by omega⟩
  · rw [refineCoeff_pos_iff_index hk hj hq]; refine ⟨?_, ?_⟩
    · rcases le_or_gt j p with hjp | hjp
      · omega
      · exact refineCoeff_left_index_of_le hk hjp hj hL
    · rcases le_or_gt (m - p - 1) (j + p + 1) with hhi | hhi
      · omega
      · have := refineCoeff_right_index_of_le hk hhi hR; omega

/-- Exact characterization of `0 < refineCoeff k p m j q` by fine-in-coarse open-support
  containment. -/
theorem refineCoeff_pos_iff (hk : IsSimpleOpenKnot k p m a b) {j q : ℕ}
    (hj : j < m - p - 1) (hq : q < m + (m - 2 * p - 1) - p - 1)
    (hlo_j : p < j) (hhi_j : j + p + 1 < m - p - 1) :
    0 < refineCoeff k p m j q ↔
      k j ≤ bisectKnot k p m q ∧ bisectKnot k p m (q + p + 1) ≤ k (j + p + 1) := by
  have hm := hk.two_mul_le
  refine ⟨refineCoeff_support_of_pos hk hj hq, fun ⟨hL, hR⟩ ↦ ?_⟩
  have h1 := refineCoeff_left_index_of_le hk hlo_j hj hL
  have h2 := refineCoeff_right_index_of_le hk hhi_j hR
  exact (refineCoeff_pos_iff_clamped hk hj hq).mpr ⟨hL, hR, by omega, by omega⟩

end SimpleOpenKnotAPI

/-- Non-vacuity witness exhibiting a simple open knot sequence on `[0, 1]` for every degree `p`. -/
theorem exists_isSimpleOpenKnot (p : ℕ) :
    ∃ (k : ℕ → ℝ) (m : ℕ) (a b : ℝ), IsSimpleOpenKnot k p m a b := by
  refine ⟨fun j ↦ if j ≤ p then 0 else 1, 2 * (p + 1), 0, 1,
    le_rfl, zero_lt_one, ?_, fun j hj ↦ by simp [hj], ?_, fun j hj ↦ by
      dsimp only; rw [ite_eq_right (by omega)]⟩
  · intro i j hij; dsimp; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · intro i hi j hj hij; rw [Set.mem_Icc] at hi hj
    have hi' : i = p := by omega
    have hj' : j = p + 1 := by omega
    subst hi'; subst hj'; simp

/-- Negative witness exhibiting a monotone knot sequence on `[0, 1]` that fails
  `IsSimpleOpenKnot`. -/
theorem exists_not_isSimpleOpenKnot (p : ℕ) :
    ∃ (k : ℕ → ℝ) (m : ℕ) (a b : ℝ), ¬ IsSimpleOpenKnot k p m a b :=
  ⟨fun _ ↦ 0, 2 * (p + 1), 0, 1, fun hk ↦ by
    have h1 := hk.right_clamped (j := p + 1) (by omega); norm_num at h1⟩

/-- Concrete two-span quadratic (`p = 2`) dyadic refinement witness on `[0, 1]`. -/
theorem exists_quadratic_dyadic_refinement_witness :
    let k : ℕ → ℝ := clampedUniformKnot 3 2 0 1
    let k' : ℕ → ℝ := bisectKnot k 2 7
    IsSimpleOpenKnot k 2 7 0 1 ∧ IsSimpleOpenKnot k' 2 9 0 1 ∧
      k' 2 = 0 ∧ k' 3 = 1 / 4 ∧ k' 4 = 1 / 2 ∧ k' 5 = 3 / 4 ∧ k' 6 = 1 ∧
      (∀ j < 4, ∀ x : ℝ, basis k 2 j x =
        ∑ q ∈ range 6, refineCoeff k 2 7 j q * basis k' 2 q x) ∧
      (∀ q < 6, ∑ j ∈ range 4, refineCoeff k 2 7 j q = 1) ∧
      0 < refineCoeff k 2 7 1 2 := by
  intro k k'
  have hk : IsSimpleOpenKnot k 2 7 0 1 := by
    refine ⟨by decide, zero_lt_one, monotone_clampedUniformKnot 3 2 zero_le_one,
      fun j hj ↦ clampedUniformKnot_of_le 3 2 0 1 hj, ?_,
      fun j hj ↦ clampedUniformKnot_of_ge (by decide) 0 1 hj⟩
    intro i hi j hj hij; rw [Set.mem_Icc] at hi hj
    have hcases (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ 4) : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases i hi.1 hi.2 with rfl | rfl | rfl <;>
      rcases hcases j hj.1 hj.2 with rfl | rfl | rfl <;>
      first | omega | (norm_num [k, clampedUniformKnot_def])
  have hk2 : k 2 = 0 := clampedUniformKnot_of_le 3 2 0 1 le_rfl
  have hk3 : k 3 = 1 / 2 := by norm_num [k, clampedUniformKnot_def]
  have hk4 : k 4 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 le_rfl
  have h2 : k' 2 = 0 := by
    simpa [k', hk2] using
      bisectKnot_even (k := k) (p := 2) (m := 7) (c := 0) (by decide) (by decide)
  have h3 : k' 3 = 1 / 4 := by
    have := bisectKnot_odd (k := k) (p := 2) (m := 7) (c := 0) (by decide)
    rw [hk2, hk3] at this; linarith
  have h4 : k' 4 = 1 / 2 := by
    simpa [k', hk3] using
      bisectKnot_even (k := k) (p := 2) (m := 7) (c := 1) (by decide) (by decide)
  have h5 : k' 5 = 3 / 4 := by
    have := bisectKnot_odd (k := k) (p := 2) (m := 7) (c := 1) (by decide)
    rw [hk3, hk4] at this; linarith
  have h6 : k' 6 = 1 := by
    simpa [k', hk4] using
      bisectKnot_even (k := k) (p := 2) (m := 7) (c := 2) (by decide) (by decide)
  exact ⟨hk, isSimpleOpenKnot_bisectKnot hk, h2, h3, h4, h5, h6,
    fun j hj x ↦ basis_eq_sum_refineCoeff hk hj x,
    fun q hq ↦ sum_refineCoeff_eq_one hk hq,
    (refineCoeff_pos_iff_index hk (by decide) (by decide)).mpr (by decide)⟩

end BSpline
