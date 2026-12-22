module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Derivative

import PaperLib.Combinatorics.SymmetricFunction.HookContent

/-!
# Shifted Content and Gamma Products, Frobenius Dimension Formula, and Classical Monic Polynomials

This module establishes the enumerative and univariate Hermite/Laguerre polynomial prerequisites
for the classical multivariate orthogonal polynomial specializations:

1. **Shifted content product** `YoungDiagram.shiftedContentProd` ($C_\mu(n) = \prod_{c \in \mu}
   (n + \mathrm{content}(c))$), its truncated beta-number factorial ratio expression, and its
   bridge to `eval 1 (diagramSchurPoly n ℚ μ)` and `Module.finrank ℚ (spechtModule μ)`.
2. **Frobenius hook-dimension formula** in terms of row beta-numbers
   (`Nat.Partition.cast_finrank_spechtModule_eq_factorial_mul_prod_div`) and the **shifted Gamma
   product** `YoungDiagram.shiftedGammaProd` ($G_\mu(n, \gamma)$).
3. **Monic scaled Hermite and Laguerre polynomials** (`Polynomial.monicScaledHermite`,
   `Polynomial.monicScaledLaguerre`), their closed-form coefficients, monicity, and exact
   monomial-inversion formulas `X ^ m = ∑ r ≤ m, ...`.

## Main declarations

- `YoungDiagram.shiftedContentProd`, `YoungDiagram.shiftedContentProd_def`,
  `YoungDiagram.shiftedContentProd_bot`, `YoungDiagram.shiftedContentProd_eq_zero_of_lt_colLen`,
  `YoungDiagram.shiftedContentProd_pos`, `YoungDiagram.cast_shiftedContentProd_eq_prod_fin`,
  `YoungDiagram.cast_shiftedContentProd_eq_prod_range`,
  `YoungDiagram.cast_shiftedContentProd_eq_factorial_mul_eval_one_div_finrank`.
- `Nat.Partition.cast_finrank_spechtModule_eq_factorial_mul_prod_div`,
  `YoungDiagram.shiftedGammaProd`, `YoungDiagram.shiftedGammaProd_def`,
  `YoungDiagram.shiftedGammaProd_pos`, `YoungDiagram.shiftedGammaProd_zero`,
  `YoungDiagram.shiftedGammaProd_zero_div_bot`.
- `Polynomial.monicScaledHermite`, `Polynomial.monicScaledHermite_def`,
  `Polynomial.coeff_monicScaledHermite`, `Polynomial.natDegree_monicScaledHermite`,
  `Polynomial.monic_monicScaledHermite`, `Polynomial.eval_monicScaledHermite_eq_aeval_hermite`,
  `Polynomial.X_pow_eq_sum_monicScaledHermite`.
- `Polynomial.monicScaledLaguerre`, `Polynomial.monicScaledLaguerre_def`,
  `Polynomial.coeff_monicScaledLaguerre`, `Polynomial.natDegree_monicScaledLaguerre`,
  `Polynomial.monic_monicScaledLaguerre`, `Polynomial.coeff_monicScaledLaguerre_real`,
  `Polynomial.X_pow_eq_sum_monicScaledLaguerre`.

## References

* Bhargavi Jonnadula, Jonathan P. Keating, Francesco Mezzadri, *On the moments of characteristic
  polynomials*, arXiv:2106.11743 (2021) (source licensed under CC BY 4.0).
-/

open Finset MvPolynomial
open scoped Polynomial

public section

/-! ### Shifted content products, Frobenius hook-dimension formula, and Gamma products -/

namespace YoungDiagram

/-- **Shifted content product** $C_\mu(n) := \prod_{c \in \mu} (n + \mathrm{content}(c))$. -/
def shiftedContentProd (n : ℕ) (μ : YoungDiagram) : ℤ :=
  ∏ c ∈ μ.cells, ((n : ℤ) + cellContent c)

/-- Definitional expansion of `YoungDiagram.shiftedContentProd`. -/
theorem shiftedContentProd_def (n : ℕ) (μ : YoungDiagram) :
    μ.shiftedContentProd n = ∏ c ∈ μ.cells, ((n : ℤ) + cellContent c) := (rfl)

@[simp, grind =]
theorem shiftedContentProd_bot (n : ℕ) : (⊥ : YoungDiagram).shiftedContentProd n = 1 := by
  simp [shiftedContentProd_def]

/-- `μ.shiftedContentProd n` vanishes whenever `n < μ.colLen 0`. -/
theorem shiftedContentProd_eq_zero_of_lt_colLen {n : ℕ} {μ : YoungDiagram} (h : n < μ.colLen 0) :
    μ.shiftedContentProd n = 0 := by
  rw [shiftedContentProd_def]
  exact prod_eq_zero ((mem_cells (n, 0)).mpr (mem_iff_lt_colLen.mpr h)) (by simp [cellContent_def])

/-- `μ.shiftedContentProd n` is strictly positive whenever `μ.colLen 0 ≤ n`. -/
theorem shiftedContentProd_pos {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    0 < μ.shiftedContentProd n := by
  rw [shiftedContentProd_def]
  refine prod_pos fun c hc ↦ ?_
  have hc1 : c.1 < n := (lt_colLen_zero_of_mem hc).trans_le hμ
  rw [cellContent_def]; omega

private lemma prod_range_add_sub_eq_factorial_div (n i m : ℕ) (hi : i < n) :
    ∏ j ∈ range m, ((n : ℚ) + j - i) =
      (Nat.factorial (m + n - 1 - i) : ℚ) / (Nat.factorial (n - 1 - i) : ℚ) := by
  induction m with
  | zero =>
    simp only [range_zero, prod_empty, zero_add]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - i)))).symm
  | succ m ih =>
    rw [prod_range_succ, ih]
    have heq1 : m + 1 + n - 1 - i = (m + n - 1 - i) + 1 := by omega
    have heq2 : (n : ℚ) + m - i = ((m + n - 1 - i : ℕ) : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    rw [heq1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, heq2]; ring

/-- Over `ℚ`, for `μ.colLen 0 ≤ n`, `μ.shiftedContentProd n` equals
`∏ j : Fin n, (μ.rowLen j + n - 1 - j)! / (n - 1 - j)!`. -/
theorem cast_shiftedContentProd_eq_prod_fin {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (μ.shiftedContentProd n : ℚ) =
      ∏ j : Fin n,
        (Nat.factorial (μ.rowLen j + n - 1 - j) : ℚ) / (Nat.factorial (n - 1 - j) : ℚ) := by
  rw [shiftedContentProd_def, Int.cast_prod, prod_cells_eq_prod_range μ hμ,
    Fin.prod_univ_eq_prod_range (fun i ↦
      (Nat.factorial (μ.rowLen i + n - 1 - i) : ℚ) / (Nat.factorial (n - 1 - i) : ℚ)) n]
  refine prod_congr rfl fun i hi ↦ ?_
  simp only [cellContent_def, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  rw [show (∏ x ∈ range (μ.rowLen i), ((n : ℚ) + (x - i))) =
      ∏ x ∈ range (μ.rowLen i), ((n : ℚ) + x - i) from prod_congr rfl fun _ _ ↦ by ring]
  exact prod_range_add_sub_eq_factorial_div n i (μ.rowLen i) (mem_range.mp hi)

/-- Over `ℚ`, for `μ.colLen 0 ≤ n`, `μ.shiftedContentProd n` equals the truncated product over
`range (μ.colLen 0)`. -/
theorem cast_shiftedContentProd_eq_prod_range {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (μ.shiftedContentProd n : ℚ) =
      ∏ j ∈ range (μ.colLen 0),
        (Nat.factorial (μ.rowLen j + n - 1 - j) : ℚ) / (Nat.factorial (n - 1 - j) : ℚ) := by
  rw [cast_shiftedContentProd_eq_prod_fin hμ,
    Fin.prod_univ_eq_prod_range (fun i ↦
      (Nat.factorial (μ.rowLen i + n - 1 - i) : ℚ) / (Nat.factorial (n - 1 - i) : ℚ)) n]
  symm; refine prod_subset (range_mono hμ) fun i _ hnot ↦ ?_
  have hzero : μ.rowLen i = 0 :=
    rowLen_eq_zero_iff.mpr (Nat.not_lt.mp fun h ↦ hnot (mem_range.mpr h))
  rw [hzero, zero_add, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - i)))]

/-- Bridge between `μ.shiftedContentProd n`, the all-ones specialization `s_μ(1, …, 1)`, and the
Specht module dimension `dim V_μ`. -/
theorem cast_shiftedContentProd_eq_factorial_mul_eval_one_div_finrank {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    (μ.shiftedContentProd n : ℚ) =
      (Nat.factorial μ.card : ℚ) * MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n ℚ μ) /
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : ℚ) := by
  have hev := TauCeti.eval_one_diagramSchurPoly_eq_prod_div (K := ℚ) hμ
  have hdim := TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength
    (TauCeti.shapePartition μ)
  simp only [TauCeti.ofPartition_shapePartition] at hdim
  have hhook_ne : (∏ c ∈ μ.cells, (μ.hookLength c : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (μ.hookLength_pos c).ne'
  have hdim_ne : (Module.finrank ℚ
      (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : ℚ) ≠ 0 := by
    rw [hdim]; exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hhook_ne
  rw [eq_div_iff hdim_ne, hdim, hev, prod_div_distrib, shiftedContentProd_def, Int.cast_prod]
  simp_rw [cellContent_def, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  rw [show (∏ c ∈ μ.cells, ((n : ℚ) + ((c.2 : ℚ) - (c.1 : ℚ)))) =
      ∏ c ∈ μ.cells, ((n : ℚ) + c.2 - c.1) from prod_congr rfl fun _ _ ↦ by ring]
  field_simp [hhook_ne]

/-- **Shifted Gamma product**
$G_\mu(n, \gamma) := \prod_{j=0}^{n-1} \Gamma(\mu_j + n - 1 - j + \gamma + 1)$. -/
noncomputable def shiftedGammaProd (n : ℕ) (γ : ℝ) (μ : YoungDiagram) : ℝ :=
  ∏ j : Fin n, Real.Gamma ((μ.rowLen j : ℝ) + n - 1 - j + γ + 1)

/-- Definitional expansion of `YoungDiagram.shiftedGammaProd`. -/
theorem shiftedGammaProd_def (n : ℕ) (γ : ℝ) (μ : YoungDiagram) :
    μ.shiftedGammaProd n γ = ∏ j : Fin n, Real.Gamma ((μ.rowLen j : ℝ) + n - 1 - j + γ + 1) :=
  (rfl)

/-- For `-1 < γ`, `μ.shiftedGammaProd n γ` is strictly positive. -/
theorem shiftedGammaProd_pos (n : ℕ) {γ : ℝ} (hγ : -1 < γ) (μ : YoungDiagram) :
    0 < μ.shiftedGammaProd n γ := by
  rw [shiftedGammaProd_def]
  refine prod_pos fun j _ ↦ Real.Gamma_pos_of_pos ?_
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hrow : (0 : ℝ) ≤ μ.rowLen j := Nat.cast_nonneg _; linarith

/-- At `γ = 0`, `μ.shiftedGammaProd n 0` equals `∏ j : Fin n, (μ.rowLen j + n - 1 - j)!`. -/
theorem shiftedGammaProd_zero (n : ℕ) (μ : YoungDiagram) :
    μ.shiftedGammaProd n 0 = ∏ j : Fin n, (Nat.factorial (μ.rowLen j + n - 1 - j) : ℝ) := by
  rw [shiftedGammaProd_def]
  refine prod_congr rfl fun j _ ↦ ?_
  have hj := j.isLt
  rw [show (μ.rowLen j : ℝ) + n - 1 - j + 0 + 1 = ((μ.rowLen j + n - 1 - j : ℕ) : ℝ) + 1 by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring,
    Real.Gamma_nat_eq_factorial]

/-- For `μ.colLen 0 ≤ n`, the ratio `G_μ(n, 0) / G_⊥(n, 0)` equals `C_μ(n)`. -/
theorem shiftedGammaProd_zero_div_bot {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    μ.shiftedGammaProd n 0 / (⊥ : YoungDiagram).shiftedGammaProd n 0 =
      (μ.shiftedContentProd n : ℝ) := by
  rw [shiftedGammaProd_zero, shiftedGammaProd_zero, ← prod_div_distrib]
  have hq := congrArg (algebraMap ℚ ℝ) (cast_shiftedContentProd_eq_prod_fin hμ)
  simpa only [map_intCast, map_prod, map_div₀, map_natCast, YoungDiagram.rowLen_bot,
    zero_add] using hq.symm

end YoungDiagram

namespace Nat.Partition

section FrobeniusDim

open TauCeti

/-- **Frobenius hook-dimension formula** in terms of beta-numbers:
`dim V_μ = m! * ∏_{j < k < r} (μ_j - μ_k - j + k) / ∏_{j < r} (μ_j + r - 1 - j)!`. -/
theorem cast_finrank_spechtModule_eq_factorial_mul_prod_div {m : ℕ} (μ : m.Partition) {r : ℕ}
    (hr : μ.parts.card ≤ r) :
    (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) =
      (Nat.factorial m : ℚ) *
        (∏ j ∈ range r, ∏ k ∈ Ico (j + 1) r,
          (((YoungDiagram.ofPartition μ).rowLen j : ℚ) -
            (YoungDiagram.ofPartition μ).rowLen k - j + k)) /
        ∏ j ∈ range r, (Nat.factorial ((YoungDiagram.ofPartition μ).rowLen j + r - 1 - j) : ℚ) := by
  set D := YoungDiagram.ofPartition μ
  have hcol : D.colLen 0 ≤ r := (YoungDiagram.colLen_zero_ofPartition μ).trans_le hr
  have hhook := YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial D hcol
  have hdim := cast_finrank_spechtModule_eq_factorial_div_prod_hookLength μ
  have hhook_ne : (∏ c ∈ D.cells, (D.hookLength c : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (D.hookLength_pos c).ne'
  have hfac_ne : (∏ j ∈ range r, (Nat.factorial (D.rowLen j + r - 1 - j) : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hbeta_sub :
      (∏ j ∈ range r, ∏ k ∈ Ico (j + 1) r, ((D.betaNumber r j - D.betaNumber r k : ℕ) : ℚ)) =
        ∏ j ∈ range r, ∏ k ∈ Ico (j + 1) r,
          ((D.rowLen j : ℚ) - D.rowLen k - j + k) := by
    refine prod_congr rfl fun j hj ↦ prod_congr rfl fun k hk ↦ ?_
    have hkr := (mem_Ico.mp hk).2; have hjk := (mem_Ico.mp hk).1
    have hle : D.betaNumber r k ≤ D.betaNumber r j := (D.betaNumber_lt_betaNumber hjk hkr).le
    rw [Nat.cast_sub hle, D.betaNumber_def, D.betaNumber_def, Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hq := congrArg (Nat.cast (R := ℚ)) hhook
  simp only [Nat.cast_mul, Nat.cast_prod, hbeta_sub] at hq
  change _ = _ / ∏ j ∈ range r, (Nat.factorial (D.rowLen j + r - 1 - j) : ℚ)
  rw [eq_div_iff hfac_ne]; change (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) * _ = _
  rw [hdim, div_mul_eq_mul_div, div_eq_iff hhook_ne]
  have hfac_eq : (∏ j ∈ range r, (Nat.factorial (D.rowLen j + r - 1 - j) : ℚ)) =
      ∏ j ∈ range r, (Nat.factorial (D.betaNumber r j) : ℚ) :=
    prod_congr rfl fun j hj ↦ by
      have hjr := mem_range.mp hj
      rw [D.betaNumber_def, show D.rowLen j + (r - 1 - j) = D.rowLen j + r - 1 - j by omega]
  rw [hfac_eq, ← hq]; ring

end FrobeniusDim

end Nat.Partition

/-! ### Classical Monic Univariate Polynomials and Monomial Inversions -/

namespace Polynomial

private lemma prod_range_add_mul_Gamma_of_ne_zero {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) (n : ℕ) :
    (∏ t ∈ range n, (x + t)) * Real.Gamma x = Real.Gamma (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : x + n ≠ 0 := by
      cases n with
      | zero => simpa using hx0
      | succ m => have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; push_cast; linarith
    rw [prod_range_succ, mul_assoc, mul_left_comm, ih, ← Real.Gamma_add_one hxn, Nat.cast_succ,
      add_assoc]

private lemma ringChoose_eq_gamma_div_real {r x : ℝ} (hr : -1 < r) (hr0 : r ≠ 0) (n : ℕ)
    (hx : x = r + n - 1) :
    Ring.choose x n = Real.Gamma (r + n) / ((Nat.factorial n : ℝ) * Real.Gamma r) := by
  subst hx
  have h1 : (Nat.factorial n : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
    have h' : (Nat.factorial n : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h'
  have hpoch : (ascPochhammer ℝ n).eval r = ∏ t ∈ range n, (r + t) := by
    clear h1; induction n with
    | zero => simp
    | succ n ih => simp [ascPochhammer_succ_right, ih, prod_range_succ]
  have hgr : Real.Gamma r ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
    cases m with
    | zero => exact hr0 (by simpa using hm)
    | succ m => push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hg := prod_range_add_mul_Gamma_of_ne_zero hr hr0 n
  rw [hpoch] at h1
  have h1' : (Nat.factorial n : ℝ) * Ring.choose (r + n - 1) n * Real.Gamma r =
      Real.Gamma (r + n) := by
    calc (Nat.factorial n : ℝ) * Ring.choose (r + n - 1) n * Real.Gamma r
        = (∏ t ∈ range n, (r + t)) * Real.Gamma r := by rw [h1]
      _ = Real.Gamma (r + n) := hg
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hgr)]
  linarith

section Hermite

variable {K : Type*} [Field K]

/-- **Monic scaled probabilists' Hermite polynomial**
$\tilde{H}_n^{(N)}(X) = \sum_{m=0}^{\lfloor n/2 \rfloor}
\frac{(-1)^m n!}{(2N)^m m! (n - 2m)!} X^{n - 2m}$. -/
noncomputable def monicScaledHermite (N : K) (n : ℕ) : K[X] :=
  ∑ m ∈ range (n / 2 + 1),
    C ((-1 : K) ^ m * (Nat.factorial n : K) /
      ((2 * N) ^ m * (Nat.factorial m : K) * (Nat.factorial (n - 2 * m) : K))) * X ^ (n - 2 * m)

/-- Definitional expansion of `Polynomial.monicScaledHermite`. -/
theorem monicScaledHermite_def (N : K) (n : ℕ) :
    monicScaledHermite N n =
      ∑ m ∈ range (n / 2 + 1),
        C ((-1 : K) ^ m * (Nat.factorial n : K) /
          ((2 * N) ^ m * (Nat.factorial m : K) * (Nat.factorial (n - 2 * m) : K))) *
          X ^ (n - 2 * m) := (rfl)

variable [CharZero K]

omit [CharZero K] in
/-- Closed-form coefficient `[X^r] monicScaledHermite N n`. -/
theorem coeff_monicScaledHermite (N : K) (n r : ℕ) :
    (monicScaledHermite N n).coeff r =
      if r ≤ n ∧ Even (n - r) then
        (-1 : K) ^ ((n - r) / 2) * (Nat.factorial n : K) /
          ((2 * N) ^ ((n - r) / 2) * (Nat.factorial ((n - r) / 2) : K) * (Nat.factorial r : K))
      else 0 := by
  rw [monicScaledHermite_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  split_ifs with h
  · rcases h with ⟨hrn, m, hm⟩
    have hm_eq : (n - r) / 2 = m := by omega
    rw [sum_eq_single m (fun k hk hkm ↦ ite_eq_right (by have := mem_range.mp hk; omega))
      (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot)]
    simp [show n - 2 * m = r by omega, hm_eq]
  · refine sum_eq_zero fun m hm ↦ ite_eq_right fun heq ↦ ?_
    have := mem_range.mp hm; exact h ⟨by omega, ⟨m, by omega⟩⟩

@[simp]
theorem natDegree_monicScaledHermite (N : K) (n : ℕ) : (monicScaledHermite N n).natDegree = n := by
  refine le_antisymm (natDegree_sum_le_of_forall_le _ _ fun m _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_monicScaledHermite, ite_eq_left ⟨le_rfl, by simp⟩]
  simp [Nat.factorial_ne_zero]

theorem monic_monicScaledHermite (N : K) (n : ℕ) : (monicScaledHermite N n).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicScaledHermite, coeff_monicScaledHermite,
    ite_eq_left ⟨le_rfl, by simp⟩]
  simp [Nat.factorial_ne_zero]

/-- Over `ℝ`, for `0 < N`, `monicScaledHermite N n` equals `N ^ (-n/2) * hermite n (√N * x)`. -/
theorem eval_monicScaledHermite_eq_aeval_hermite {N : ℝ} (hN : 0 < N) (n : ℕ) (x : ℝ) :
    (monicScaledHermite N n).eval x = N ^ (-(n : ℝ) / 2) * aeval (Real.sqrt N * x) (hermite n) := by
  rw [show (monicScaledHermite N n).eval x = evalRingHom x (monicScaledHermite N n) from rfl,
    monicScaledHermite_def, map_sum]
  simp only [coe_evalRingHom]
  rw [aeval_eq_sum_range, natDegree_hermite, mul_sum]; symm
  have hsplit :
      (∑ k ∈ range (n + 1), N ^ (-(n : ℝ) / 2) * ((hermite n).coeff k • (Real.sqrt N * x) ^ k)) =
        ∑ k ∈ range (n + 1) with Even (n - k),
          N ^ (-(n : ℝ) / 2) * ((hermite n).coeff k • (Real.sqrt N * x) ^ k) := by
    refine (sum_filter_of_ne (p := fun k ↦ Even (n - k)) fun k hk hne ↦ ?_).symm
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_contra hev; apply hne
    have hodd : Odd (n + k) := by
      rcases Nat.even_or_odd (n + k) with ⟨m, hm⟩ | h
      · exact absurd (by
          rcases Nat.even_or_odd (n - k) with h1 | ⟨a, ha⟩
          · exact h1
          · omega) hev
      · exact h
    simp [coeff_hermite_of_odd_add hodd]
  rw [hsplit]
  refine sum_bij (fun k _ ↦ (n - k) / 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun m hm ↦ ?_) (fun k hk ↦ ?_)
  · simp only [mem_filter, mem_range] at hk ⊢; omega
  · simp only [mem_filter, mem_range] at hk₁ hk₂
    obtain ⟨m₁, _⟩ := hk₁.2; obtain ⟨m₂, _⟩ := hk₂.2; omega
  · have hm' := mem_range.mp hm
    refine ⟨n - 2 * m, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨m, by omega⟩⟩, by omega⟩
  · simp only [mem_filter, mem_range] at hk; obtain ⟨m, hm⟩ := hk.2
    have hmk : n = 2 * m + k := by omega
    have hm_eq : (n - k) / 2 = m := by omega
    have hfac : (Nat.factorial (2 * m) : ℝ) =
        2 ^ m * (Nat.factorial m : ℝ) * (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
          show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rfl
    have hchoose :
        (Nat.factorial n : ℝ) / (Nat.factorial (2 * m) * Nat.factorial k) = (n.choose k : ℝ) := by
      have hbc := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
      rw [show n - k = 2 * m by omega] at hbc
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      exact_mod_cast (by linarith [hbc] :
        Nat.factorial n = Nat.factorial (2 * m) * Nat.factorial k * n.choose k)
    have hpowN : N ^ (-(n : ℝ) / 2) * (Real.sqrt N) ^ k = (N ^ m)⁻¹ := by
      rw [Real.sqrt_eq_rpow N, ← Real.rpow_natCast (N ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hN.le,
        ← Real.rpow_add hN, show -(n : ℝ) / 2 + 1 / 2 * k = -(m : ℝ) by rw [hmk]; push_cast; ring,
        Real.rpow_neg hN.le, Real.rpow_natCast]
    simp only [eval_mul, eval_C, eval_pow, eval_X, hm_eq, show n - 2 * m = k by omega,
      zsmul_eq_mul, mul_pow]
    conv_lhs =>
      rw [show (hermite n).coeff k = (-1 : ℤ) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℤ) *
        (n.choose k : ℤ) by have hc := coeff_hermite_explicit m k; rwa [← hmk] at hc]
    push_cast
    calc N ^ (-(n : ℝ) / 2) * ((-1 : ℝ) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) *
            (n.choose k : ℝ) * ((Real.sqrt N) ^ k * x ^ k))
        = (N ^ (-(n : ℝ) / 2) * (Real.sqrt N) ^ k) *
            ((-1 : ℝ) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) *
              (n.choose k : ℝ)) * x ^ k := by ring
      _ = (N ^ m)⁻¹ * ((-1 : ℝ) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) *
            ((Nat.factorial n : ℝ) /
              (Nat.factorial (2 * m) * Nat.factorial k))) * x ^ k := by rw [hpowN, hchoose, hmk]
      _ = _ := by
          rw [hfac]; field_simp [hN.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
            Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne']

/-- Exact monomial-to-Hermite expansion of `X ^ m`. -/
theorem X_pow_eq_sum_monicScaledHermite {N : K} (hN : N ≠ 0) (m : ℕ) :
    (X : K[X]) ^ m =
      ∑ r ∈ range (m + 1),
        C (if Even (m - r) then
            (Nat.factorial m : K) /
              ((2 * N) ^ ((m - r) / 2) * (Nat.factorial ((m - r) / 2) : K) * (Nat.factorial r : K))
          else 0) * monicScaledHermite N r := by
  ext k; rw [coeff_X_pow, finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_monicScaledHermite]
  by_cases hmk : k ≤ m
  · by_cases hev : Even (m - k)
    · rcases eq_or_ne k m with rfl | hlt
      · rw [ite_eq_left rfl, sum_eq_single k]
        · rw [ite_eq_left hev, ite_eq_left ⟨le_rfl, hev⟩]; simp [Nat.factorial_ne_zero]
        · intro r hr hrk
          have hrk' : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hr)) hrk
          simp [ite_eq_right (not_and.mpr fun h _ ↦ not_le_of_gt hrk' h)]
        · exact fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self k)) hnot
      · obtain ⟨d, hd⟩ := hev; have hd_pos : 0 < d := by omega
        have hsum_zero :
            (∑ r ∈ range (m + 1),
              (if Even (m - r) then
                (Nat.factorial m : K) / ((2 * N) ^ ((m - r) / 2) *
                  (Nat.factorial ((m - r) / 2) : K) * (Nat.factorial r : K))
              else 0) *
              (if k ≤ r ∧ Even (r - k) then
                (-1 : K) ^ ((r - k) / 2) * (Nat.factorial r : K) /
                  ((2 * N) ^ ((r - k) / 2) * (Nat.factorial ((r - k) / 2) : K) *
                    (Nat.factorial k : K))
              else 0)) =
              ∑ j ∈ range (d + 1),
                ((Nat.factorial m : K) / ((2 * N) ^ d * (Nat.factorial k : K) *
                  (Nat.factorial d : K))) * ((d.choose j : K) * (-1 : K) ^ (d - j)) := by
          rw [← sum_filter_of_ne (p := fun r ↦ k ≤ r ∧ Even (r - k)) fun r _ hne ↦ by
            by_contra hnot; apply hne; simp [ite_eq_right hnot]]
          refine sum_bij (fun r _ ↦ (m - r) / 2) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
            (fun j hj ↦ ?_) (fun r hr ↦ ?_)
          · simp only [mem_filter, mem_range] at hr ⊢; omega
          · simp only [mem_filter, mem_range] at hr₁ hr₂
            obtain ⟨a₁, _⟩ := hr₁.2.2; obtain ⟨a₂, _⟩ := hr₂.2.2; omega
          · have hj' := mem_range.mp hj
            refine ⟨m - 2 * j,
              mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ⟨d - j, by omega⟩⟩, by omega⟩
          · simp only [mem_filter, mem_range] at hr; obtain ⟨a, ha⟩ := hr.2.2
            have hm_ev : Even (m - r) := ⟨d - a, by omega⟩; obtain ⟨b, hb⟩ := hm_ev
            have hbm : (m - r) / 2 = b := by omega
            have har : (r - k) / 2 = a := by omega
            have hpow : (2 * N) ^ b * (2 * N) ^ a = (2 * N) ^ d := by rw [← pow_add]; congr 1; omega
            have hchoose : (Nat.factorial d : K) =
                (d.choose b : K) * (Nat.factorial b : K) * (Nat.factorial a : K) := by
              have hbc := Nat.choose_mul_factorial_mul_factorial (show b ≤ d by omega)
              rw [show d - b = a by omega] at hbc; exact_mod_cast hbc.symm
            have hcb_ne : (d.choose b : K) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            rw [ite_eq_left ⟨d - a, by omega⟩, ite_eq_left hr.2, hbm, har,
              show d - b = a by omega, hchoose]
            field_simp [hN, hcb_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; rw [hpow]
        rw [ite_eq_right hlt, hsum_zero, ← mul_sum]
        have hbin := add_pow (1 : K) (-1 : K) d
        simp only [one_pow, one_mul, add_neg_cancel, zero_pow hd_pos.ne'] at hbin
        rw [show (∑ j ∈ range (d + 1), (d.choose j : K) * (-1 : K) ^ (d - j)) =
            ∑ j ∈ range (d + 1), (-1 : K) ^ (d - j) * (d.choose j : K) by
          exact sum_congr rfl fun _ _ ↦ mul_comm _ _, ← hbin, mul_zero]
    · rw [ite_eq_right (fun h ↦ hev (by subst h; exact ⟨0, by simp⟩))]
      symm; refine sum_eq_zero fun r hr ↦ ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      by_cases hev_mr : Even (m - r)
      · by_cases hkr : k ≤ r ∧ Even (r - k)
        · obtain ⟨a, _⟩ := hev_mr; obtain ⟨b, _⟩ := hkr.2; exact absurd ⟨a + b, by omega⟩ hev
        · simp [ite_eq_right hkr]
      · simp [ite_eq_right hev_mr]
  · rw [ite_eq_right (fun h ↦ hmk (by omega))]
    symm; refine sum_eq_zero fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    simp [ite_eq_right (not_and.mpr fun h _ ↦ hmk (Nat.le_trans h hrm))]

end Hermite

section Laguerre

variable {K : Type*} [Field K] [CharZero K]

/-- **Monic scaled generalized Laguerre polynomial**
$\tilde{L}_n^{(N, \gamma)}(X) = \frac{(-1)^n n!}{(2N)^n} L_n^{(\gamma)}(2 N X)$. -/
noncomputable def monicScaledLaguerre (N γ : K) (n : ℕ) : K[X] :=
  C ((-1 : K) ^ n * (Nat.factorial n : K) / (2 * N) ^ n) *
    (genLaguerre K γ n).comp (C (2 * N) * X)

/-- Definitional expansion of `Polynomial.monicScaledLaguerre`. -/
theorem monicScaledLaguerre_def (N γ : K) (n : ℕ) :
    monicScaledLaguerre N γ n =
      C ((-1 : K) ^ n * (Nat.factorial n : K) / (2 * N) ^ n) *
        (genLaguerre K γ n).comp (C (2 * N) * X) := (rfl)

/-- Closed-form coefficient `[X^r] monicScaledLaguerre N γ n` for `N ≠ 0`. -/
theorem coeff_monicScaledLaguerre {N : K} (hN : N ≠ 0) (γ : K) (n r : ℕ) :
    (monicScaledLaguerre N γ n).coeff r =
      if r ≤ n then
        (-1 : K) ^ (n - r) * (Nat.factorial n : K) * Ring.choose (γ + n) (n - r) /
          ((2 * N) ^ (n - r) * (Nat.factorial r : K))
      else 0 := by
  have hcomp : ((genLaguerre K γ n).comp (C (2 * N) * X)).coeff r =
      (genLaguerre K γ n).coeff r * (2 * N) ^ r := by
    conv_lhs => rw [genLaguerre_def, sum_comp]
    rw [finsetSum_coeff]
    simp_rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow]
    by_cases hrn : r ≤ n
    · rw [coeff_genLaguerre, ite_eq_left hrn, sum_eq_single r (fun k _ hkr ↦ by simp [hkr.symm])
        (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hrn)) hnot), ite_eq_left rfl, mul_pow]
      ring
    · rw [coeff_genLaguerre, ite_eq_right hrn, zero_mul, zero_mul]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hkr : r ≠ k := by have := mem_range.mp hk; omega
        simp [hkr]
  rw [monicScaledLaguerre_def, coeff_C_mul, hcomp, coeff_genLaguerre]
  split_ifs with hrn
  · have hsign : (-1 : K) ^ n * (-1 : K) ^ r = (-1 : K) ^ (n - r) := by
      rw [← pow_add, show n + r = (n - r) + 2 * r by omega, pow_add, pow_mul]; simp
    have hpow : (2 * N) ^ r / (2 * N) ^ n = ((2 * N) ^ (n - r))⁻¹ := by
      field_simp [mul_ne_zero two_ne_zero hN]; rw [← pow_add, Nat.add_sub_of_le hrn]
    calc (-1 : K) ^ n * (Nat.factorial n : K) / (2 * N) ^ n *
            ((-1 : K) ^ r * Ring.choose (γ + n) (n - r) / (Nat.factorial r : K) * (2 * N) ^ r)
        = ((-1 : K) ^ n * (-1 : K) ^ r) * (Nat.factorial n : K) * Ring.choose (γ + n) (n - r) /
            (Nat.factorial r : K) * ((2 * N) ^ r / (2 * N) ^ n) := by ring
      _ = _ := by rw [hsign, hpow]; ring
  · simp

@[simp]
theorem natDegree_monicScaledLaguerre {N : K} (hN : N ≠ 0) (γ : K) (n : ℕ) :
    (monicScaledLaguerre N γ n).natDegree = n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_monicScaledLaguerre hN, ite_eq_right (not_le.mpr hk)]) (le_natDegree_of_ne_zero ?_)
  rw [coeff_monicScaledLaguerre hN, ite_eq_left le_rfl]; simp [Nat.factorial_ne_zero]

theorem monic_monicScaledLaguerre {N : K} (hN : N ≠ 0) (γ : K) (n : ℕ) :
    (monicScaledLaguerre N γ n).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicScaledLaguerre hN, coeff_monicScaledLaguerre hN,
    ite_eq_left le_rfl]
  simp [Nat.factorial_ne_zero]

/-- Over `ℝ`, for `N ≠ 0` and `-1 < γ`, Gamma-function formula for
`[X^r] monicScaledLaguerre N γ n`. -/
theorem coeff_monicScaledLaguerre_real {N γ : ℝ} (hN : N ≠ 0) (hγ : -1 < γ) (n r : ℕ) :
    (monicScaledLaguerre N γ n).coeff r =
      if r ≤ n then (-1 : ℝ) ^ (n - r) *
        ((Real.Gamma (n + γ + 1) * (Nat.factorial n : ℝ)) /
          (Real.Gamma (r + γ + 1) * (Nat.factorial r : ℝ))) /
        ((2 * N) ^ (n - r) * (Nat.factorial (n - r) : ℝ))
      else 0 := by
  rw [coeff_monicScaledLaguerre hN]
  split_ifs with hrn
  · have hrp : 0 < (r : ℝ) + γ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hch := ringChoose_eq_gamma_div_real (by linarith) hrp.ne' (n - r)
      (r := (r : ℝ) + γ + 1) (x := γ + (n : ℝ)) (by rw [Nat.cast_sub hrn]; ring)
    rw [show (r : ℝ) + γ + 1 + ↑(n - r) = n + γ + 1 by rw [Nat.cast_sub hrn]; ring] at hch
    rw [hch]; field_simp [(Real.Gamma_pos_of_pos hrp).ne', mul_ne_zero two_ne_zero hN,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  · rfl

private lemma ascPochhammer_eval_eq_prod_field {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    (ascPochhammer R n).eval x = ∏ k ∈ range n, (x + k) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_right, ih, prod_range_succ]

/-- Exact monomial-to-Laguerre expansion of `X ^ m`. -/
theorem X_pow_eq_sum_monicScaledLaguerre {N : K} (hN : N ≠ 0) (γ : K) (m : ℕ) :
    (X : K[X]) ^ m =
      ∑ r ∈ range (m + 1),
        C ((Nat.factorial m : K) * Ring.choose (γ + m) (m - r) /
          ((2 * N) ^ (m - r) * (Nat.factorial r : K))) * monicScaledLaguerre N γ r := by
  ext k; rw [coeff_X_pow, finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_monicScaledLaguerre hN]
  by_cases hkm : k ≤ m
  · rcases eq_or_ne k m with rfl | hlt
    · rw [ite_eq_left rfl, sum_eq_single k]
      · rw [ite_eq_left le_rfl]; simp [Nat.factorial_ne_zero]
      · intro r hr hrk
        have hrk' : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hr)) hrk
        simp [ite_eq_right hrk'.not_ge]
      · exact fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self k)) hnot
    · obtain ⟨d, hm_eq⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne hkm hlt)
      have hm_eq' : m = k + (d + 1) := by omega
      have hd_pos : 0 < d + 1 := Nat.succ_pos d
      have hpoch (j : ℕ) (hj : j ≤ d + 1) :
          Ring.choose (γ + (k + (d + 1) : ℕ)) (d + 1 - j) * Ring.choose (γ + (k + j : ℕ)) j =
            ((d + 1).choose j : K) *
              ((ascPochhammer K (d + 1)).eval (γ + k + 1) / (Nat.factorial (d + 1) : K)) := by
        have hch1 : (Nat.factorial (d + 1 - j) : K) *
            Ring.choose (γ + (k + (d + 1) : ℕ)) (d + 1 - j) =
            (ascPochhammer K (d + 1 - j)).eval (γ + k + 1 + j) := by
          have h1 : (Nat.factorial (d + 1 - j) : K) *
              Ring.multichoose (γ + k + 1 + j : K) (d + 1 - j) =
              (ascPochhammer ℕ (d + 1 - j)).smeval (γ + k + 1 + j) := by
            simpa [nsmul_eq_mul] using
              Ring.factorial_nsmul_multichoose_eq_ascPochhammer (γ + k + 1 + j : K) (d + 1 - j)
          rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
            show γ + (k : K) + 1 + j + (d + 1 - j : ℕ) - 1 = γ + (k + (d + 1) : ℕ) by
              rw [Nat.cast_sub hj]; push_cast; ring] at h1
        have hch2 : (Nat.factorial j : K) * Ring.choose (γ + (k + j : ℕ)) j =
            (ascPochhammer K j).eval (γ + k + 1) := by
          have h1 : (Nat.factorial j : K) * Ring.multichoose (γ + k + 1 : K) j =
              (ascPochhammer ℕ j).smeval (γ + k + 1) := by
            simpa [nsmul_eq_mul] using
              Ring.factorial_nsmul_multichoose_eq_ascPochhammer (γ + k + 1 : K) j
          rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
            show γ + (k : K) + 1 + j - 1 = γ + (k + j : ℕ) by push_cast; ring] at h1
        have hmul_poch : (ascPochhammer K (d + 1 - j)).eval (γ + k + 1 + j) *
            (ascPochhammer K j).eval (γ + k + 1) = (ascPochhammer K (d + 1)).eval (γ + k + 1) := by
          rw [ascPochhammer_eval_eq_prod_field, ascPochhammer_eval_eq_prod_field,
            ascPochhammer_eval_eq_prod_field, mul_comm]
          have hpr := prod_range_add (fun t ↦ (γ + (k : K) + 1 + t)) j (d + 1 - j)
          rw [Nat.add_sub_of_le hj] at hpr; rw [hpr]
          exact congrArg ((∏ k_1 ∈ range j, (γ + ↑k + 1 + ↑k_1)) * ·)
            (prod_congr rfl fun t _ ↦ by push_cast; ring)
        have hbc' : ((d + 1).choose j : K) * (Nat.factorial j : K) *
            (Nat.factorial (d + 1 - j) : K) = (Nat.factorial (d + 1) : K) := by
          exact_mod_cast (by linarith [Nat.choose_mul_factorial_mul_factorial hj] :
            (d + 1).choose j * Nat.factorial j * Nat.factorial (d + 1 - j) = Nat.factorial (d + 1))
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
        calc Ring.choose (γ + ↑(k + (d + 1))) (d + 1 - j) *
              Ring.choose (γ + ↑(k + j)) j * ↑(Nat.factorial (d + 1))
            = Ring.choose (γ + ↑(k + (d + 1))) (d + 1 - j) * Ring.choose (γ + ↑(k + j)) j *
                (((d + 1).choose j : K) * ↑(Nat.factorial j) *
                  ↑(Nat.factorial (d + 1 - j))) := by rw [hbc']
          _ = ((d + 1).choose j : K) *
                ((↑(Nat.factorial (d + 1 - j)) * Ring.choose (γ + ↑(k + (d + 1))) (d + 1 - j)) *
                  (↑(Nat.factorial j) * Ring.choose (γ + ↑(k + j)) j)) := by ring
          _ = ((d + 1).choose j : K) * (ascPochhammer K (d + 1)).eval (γ + ↑k + 1) := by
              rw [hch1, hch2, hmul_poch]
      rw [hm_eq', ite_eq_right (by omega)]
      have hsplit :
          (∑ r ∈ range (k + (d + 1) + 1),
              (Nat.factorial (k + (d + 1)) : K) * Ring.choose (γ + (k + (d + 1) : ℕ))
                (k + (d + 1) - r) / ((2 * N) ^ (k + (d + 1) - r) * (Nat.factorial r : K)) *
              (if k ≤ r then
                (-1 : K) ^ (r - k) * (Nat.factorial r : K) * Ring.choose (γ + r) (r - k) /
                  ((2 * N) ^ (r - k) * (Nat.factorial k : K)) else 0)) =
            ∑ j ∈ range (d + 1 + 1),
              ((Nat.factorial (k + (d + 1)) : K) *
                ((ascPochhammer K (d + 1)).eval (γ + k + 1) / (Nat.factorial (d + 1) : K)) /
                ((2 * N) ^ (d + 1) * (Nat.factorial k : K))) *
                ((-1 : K) ^ j * ((d + 1).choose j : K)) := by
        rw [← sum_filter_of_ne (p := fun r ↦ k ≤ r) fun r _ hne ↦ by
          by_contra hnot; apply hne; simp [ite_eq_right hnot]]
        refine sum_bij (fun r _ ↦ r - k) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun r hr ↦ ?_)
        · simp only [mem_filter, mem_range] at hr ⊢; omega
        · simp only [mem_filter, mem_range] at hr₁ hr₂; omega
        · have hj' := mem_range.mp hj
          exact ⟨k + j, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.le_add_right _ _⟩, by omega⟩
        · simp only [mem_filter, mem_range] at hr
          have hrk : k ≤ r := hr.2; have hjd : r - k ≤ d + 1 := by omega
          have hpow : (2 * N) ^ (k + (d + 1) - r) * (2 * N) ^ (r - k) = (2 * N) ^ (d + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [ite_eq_left hrk, show k + (d + 1) - r = d + 1 - (r - k) by omega,
            show (r : K) = (k + (r - k) : ℕ) by rw [Nat.add_sub_of_le hrk]]
          have hp := hpoch (r - k) hjd; have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN
          have hfac_ch : Ring.choose (γ + ↑(k + (d + 1))) (d + 1 - (r - k)) *
              Ring.choose (γ + ↑(k + (r - k))) (r - k) * (Nat.factorial (d + 1) : K) =
              ((d + 1).choose (r - k) : K) * (ascPochhammer K (d + 1)).eval (γ + ↑k + 1) := by
            rw [hp]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
          field_simp [h2N, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
          rw [hfac_ch, show d + 1 - (r - k) = k + (d + 1) - r by omega,
            mul_assoc _ _ ((2 * N) ^ _), ← hpow]; ring
      rw [hsplit, ← mul_sum]
      have hbin := add_pow (-1 : K) (1 : K) (d + 1)
      simp only [one_pow, mul_one, neg_add_cancel, zero_pow hd_pos.ne'] at hbin
      rw [← hbin, mul_zero]
  · rw [ite_eq_right (fun h ↦ hkm (by omega))]
    symm; refine sum_eq_zero fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr); rw [ite_eq_right (by omega), mul_zero]

end Laguerre

end Polynomial

end
