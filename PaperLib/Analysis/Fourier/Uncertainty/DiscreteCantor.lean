module

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discrete Cantor Sets and the Dyatlov–Jin Fractal Uncertainty Principle

For base $M \ge 1$ and digit alphabet $\mathcal{A} \subseteq \{0, \dots, M - 1\}$, the $k$-th
discrete Cantor set $\mathcal{C}_k(M, \mathcal{A}) \subseteq \{0, \dots, M^k - 1\}$ consists of
integers whose $k$-digit base-$M$ expansions use only digits from $\mathcal{A}$. Restricting the
$1\mathrm{D}$ unitary DFT $F_{M^k}$ on both sides to $\mathcal{C}_k(M, \mathcal{A})$ yields the
symmetric matrix $B_k = P_{\mathcal{C}_k} F_{M^k} P_{\mathcal{C}_k}$ with operator norm
$r_k = \|B_k\|_{\ell^2 \to \ell^2}$. This module proves the Dyatlov–Jin discrete Cantor fractal
uncertainty principle under standard Lean axioms: for $M \ge 3$ and $1 < |\mathcal{A}| < M$, there
exist $\beta > \max(0, 1/2 - \delta)$ and $C > 0$ such that $r_k \le C (M^k)^{-\beta}$ for all $k$,
where $\delta = \log |\mathcal{A}| / \log M$, together with level-1 sharpness witnesses.

## Main declarations

- **Discrete Cantor sets and dimension**: `Fourier.baseMEval`, `Fourier.val_baseMEval`,
  `Fourier.baseMEval_injective`, `Fourier.discreteCantorSet`, `Fourier.discreteCantorSet_def`,
  `Fourier.card_discreteCantorSet`, `Fourier.mem_discreteCantorSet_iff`,
  `Fourier.discreteCantorSet_zero`, `Fourier.mem_discreteCantorSet_one_iff`,
  `Fourier.discreteCantorSet_univ`, `Fourier.mem_discreteCantorSet_add_iff`,
  `Fourier.cantorDim`, `Fourier.cantorDim_def`, `Fourier.cantorDim_nonneg`,
  `Fourier.cantorDim_pos`, `Fourier.cantorDim_lt_one`, `Fourier.rpow_cantorDim`,
  `Fourier.cantorLimitSet`, `Fourier.cantorLimitSet_def`.
- **Restricted unitary DFT and bounds**: `Fourier.finsetIndicatorMatrix`,
  `Fourier.finsetIndicatorMatrix_def`, `Fourier.finsetIndicatorMatrix_apply`,
  `Fourier.finsetIndicatorMatrix_isHermitian`, `Fourier.finsetIndicatorMatrix_mul_self`,
  `Fourier.norm_finsetIndicatorMatrix_le_one`, `Fourier.discreteCantorDFT`,
  `Fourier.discreteCantorDFT_def`, `Fourier.discreteCantorDFT_apply`,
  `Fourier.discreteCantorDFT_transpose`, `Fourier.discreteCantorNorm`,
  `Fourier.discreteCantorNorm_def`, `Fourier.discreteCantorNorm_nonneg`,
  `Fourier.discreteCantorNorm_le_one`, `Fourier.discreteCantorNorm_zero`,
  `Fourier.discreteCantorNorm_of_card_eq_one`, `Fourier.discreteCantorNorm_of_card_eq_base`,
  `Fourier.l2_opNorm_le_sqrt_sum_norm_sq`, `Fourier.discreteCantorNorm_le_hs`,
  `Fourier.discreteCantorNorm_le_volume`, `Fourier.lower_le_discreteCantorNorm`.
- **Submultiplicativity**: `Fourier.discreteCantorNorm_add_le`,
  `Fourier.discreteCantorNorm_le_pow`.
- **Sharp and asymptotic exponents**: `Fourier.sharpFUPExponent`, `Fourier.sharpFUPExponent_def`,
  `Fourier.sharpFUPExponent_nonneg`, `Fourier.sharpFUPExponent_eq_neg_log_div_log`,
  `Fourier.sharpFUPExponent_le_upper`, `Fourier.le_sharpFUPExponent_of_norm_one_le`,
  `Fourier.asymptoticFUPExponent`, `Fourier.asymptoticFUPExponent_def`,
  `Fourier.asymptoticFUPExponent_nonneg`, `Fourier.sharpFUPExponent_le_asymptoticFUPExponent`,
  `Fourier.asymptoticFUPExponent_le_upper`, `Fourier.le_asymptoticFUPExponent_of_exists_const`.
- **Dyatlov–Jin Theorem 2 and witnesses**: `Fourier.discreteCantorNorm_two_lt_volume`,
  `Fourier.exists_discreteCantorNorm_lt_one`, `Fourier.dyatlov_jin_discrete_cantor_fup`,
  `Fourier.max_lt_asymptoticFUPExponent`, `Fourier.discreteCantorNorm_four_even_one`,
  `Fourier.sharpFUPExponent_four_even`, `Fourier.discreteCantorNorm_nine_zero_three_one`,
  `Fourier.sharpFUPExponent_nine_zero_three`.

## References

* Suresh Eswarathasan, Xiaolong Han, *Fractal uncertainty principle for discrete Cantor sets
  with random alphabets*, arXiv:2107.08276 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Fourier

/-! ### Private Phase and Euclidean-Space Helpers -/

section Helpers

open scoped Matrix.Norms.L2Operator

private noncomputable def dftPhase (N : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (N : ℂ)))

private lemma dftPhase_add (N : ℕ) (a b : ℤ) :
    dftPhase N (a + b) = dftPhase N a * dftPhase N b := by
  rw [dftPhase, dftPhase, dftPhase, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma dftPhase_sub (N : ℕ) (a b : ℤ) :
    dftPhase N (a - b) = dftPhase N a / dftPhase N b := by
  rw [dftPhase, dftPhase, dftPhase, ← Complex.exp_sub]; congr 1; push_cast; ring

private lemma dftPhase_mul_nat (N : ℕ) (a : ℤ) (m : ℕ) :
    dftPhase N (a * m) = (dftPhase N a) ^ m := by
  rw [dftPhase, dftPhase, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

private lemma dftPhase_mul_self (N : ℕ) (hN : 0 < N) (q : ℤ) : dftPhase N (q * N) = 1 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [dftPhase, show -(2 * (Real.pi : ℂ) * Complex.I * ((q * N : ℤ) : ℂ) / (N : ℂ)) =
      ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne],
    Complex.exp_int_mul_two_pi_mul_I]

private lemma dftPhase_add_mul (N : ℕ) (hN : 0 < N) (a q : ℤ) :
    dftPhase N (a + q * N) = dftPhase N a := by
  rw [dftPhase_add, dftPhase_mul_self N hN q, mul_one]

private lemma norm_dftPhase (N : ℕ) (a : ℤ) : ‖dftPhase N a‖ = 1 := by
  rw [dftPhase, show -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (N : ℂ)) =
      ((-(2 * Real.pi * (a : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma dftPhase_ne_one {N : ℕ} (hN : 0 < N) {d : ℤ}
    (hd0 : d ≠ 0) (hdN : |d| < (N : ℤ)) : dftPhase N d ≠ 1 := by
  intro heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiv : (-(d : ℂ)) / (N : ℂ) = (n : ℂ) :=
    mul_right_cancel₀ h2piI ((show -(2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ)) =
      (-(d : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) by ring).symm.trans hn)
  have hint : -d = n * (N : ℤ) := by
    exact_mod_cast congrArg Complex.re (show (-(d : ℂ)) = (n : ℂ) * (N : ℂ) by
      rw [← hdiv, div_mul_cancel₀ _ hNne])
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hmul_lt : |n| * (N : ℤ) < 1 * (N : ℤ) := by
    rw [one_mul, ← abs_of_pos hNpos, ← abs_mul, ← hint, abs_neg, abs_of_pos hNpos]; exact hdN
  have hnlt : |n| < 1 := lt_of_mul_lt_mul_right hmul_lt hNpos.le
  have hnn : 0 ≤ |n| := abs_nonneg n
  have hn0 : n = 0 := abs_eq_zero.mp (by omega)
  subst hn0; omega

private lemma unitaryDFT1D_eq_dftPhase (N : ℕ) (i j : Fin N) :
    Matrix.unitaryDFT1D N i j = (Real.sqrt (N : ℝ) : ℂ)⁻¹ * dftPhase N ((i.val : ℤ) * j.val) := by
  rw [Matrix.unitaryDFT1D_apply, dftPhase]; congr 2; push_cast; ring

private noncomputable abbrev toCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) A

private noncomputable def unitBasis {N : ℕ} (j : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (Pi.single j (1 : ℂ))

private lemma norm_unitBasis {N : ℕ} (j : Fin N) : ‖unitBasis j‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin N, ‖(unitBasis j).ofLp i‖ ^ 2 = if i = j then (1 : ℝ) else 0 := fun i ↦ by
    by_cases hij : i = j <;> simp [unitBasis, hij]
  simp [hterm]

end Helpers

/-! ### Discrete Cantor Sets and Cantor Dimension -/

section DiscreteCantorSets

private lemma fin_pow_zero_eq_zero {M : ℕ} (x : Fin (M ^ 0)) : x = 0 :=
  Fin.ext (by have := x.isLt; simp at *; omega)

/-- Base-`M` evaluation of a digit tuple `d : Fin k → Fin M` as an element of `Fin (M ^ k)`. -/
def baseMEval {M k : ℕ} (d : Fin k → Fin M) : Fin (M ^ k) :=
  ⟨∑ j : Fin k, (d j).val * M ^ j.val, by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hlt := ih (fun j : Fin k ↦ d j.castSucc)
      have hmul : (d (Fin.last k)).val * M ^ k + M ^ k ≤ M ^ (k + 1) := by
        calc (d (Fin.last k)).val * M ^ k + M ^ k = ((d (Fin.last k)).val + 1) * M ^ k := by ring
          _ ≤ M * M ^ k := Nat.mul_le_mul_right (M ^ k) (d (Fin.last k)).isLt
          _ = M ^ (k + 1) := by rw [pow_succ']
      simp only [Fin.val_castSucc, Fin.val_last]; omega⟩

/-- Definitional expansion of `Fourier.baseMEval`. -/
theorem baseMEval_def {M k : ℕ} (d : Fin k → Fin M) :
    baseMEval d = ⟨∑ j : Fin k, (d j).val * M ^ j.val, (baseMEval d).isLt⟩ := rfl

@[simp, grind =] theorem val_baseMEval {M k : ℕ} (d : Fin k → Fin M) :
    (baseMEval d).val = ∑ j : Fin k, (d j).val * M ^ j.val := rfl

private lemma val_baseMEval_succ {M k : ℕ} (d : Fin (k + 1) → Fin M) :
    (baseMEval d).val = (d 0).val + M * (baseMEval (fun j : Fin k ↦ d j.succ)).val := by
  simp only [val_baseMEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring

private lemma baseMEval_digit {M : ℕ} :
    ∀ {k : ℕ} (d : Fin k → Fin M) (j : Fin k), ((baseMEval d).val / M ^ j.val) % M = (d j).val
  | 0, _, j => Fin.elim0 j
  | k + 1, d, j => by
    have hM : 0 < M := Nat.pos_of_ne_zero fun _ ↦ by have := (d 0).isLt; omega
    rw [val_baseMEval_succ]
    refine Fin.cases (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (d 0).isLt])
      (fun i ↦ ?_) j
    simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (d 0).isLt, zero_add]
    exact baseMEval_digit (fun r : Fin k ↦ d r.succ) i

private lemma baseMEval_digits_eq {M : ℕ} (hM : 1 ≤ M) :
    ∀ {k : ℕ} (x : Fin (M ^ k)),
      baseMEval (fun j : Fin k ↦ ⟨(x.val / M ^ j.val) % M, Nat.mod_lt _ (by omega)⟩) = x
  | 0, x => (fin_pow_zero_eq_zero _).trans (fin_pow_zero_eq_zero x).symm
  | k + 1, x => Fin.ext <| by
    rw [val_baseMEval_succ]
    have hxdiv : x.val / M < M ^ k := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using x.isLt)
    have hih := congrArg Fin.val (baseMEval_digits_eq hM ⟨x.val / M, hxdiv⟩)
    have hsub :
        (fun j : Fin k ↦ (⟨(x.val / M ^ j.succ.val) % M, Nat.mod_lt _ (by omega)⟩ : Fin M)) =
        (fun j : Fin k ↦ ⟨((x.val / M) / M ^ j.val) % M, Nat.mod_lt _ (by omega)⟩) := by
      funext j; exact Fin.ext (by simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul])
    rw [hsub, hih]; simpa using Nat.mod_add_div x.val M

/-- Base-`M` evaluation is injective on `k`-tuples of digits in `Fin M`. -/
theorem baseMEval_injective {M k : ℕ} : Function.Injective (@baseMEval M k) := fun d₁ d₂ h ↦ by
  funext j; exact Fin.ext (by rw [← baseMEval_digit d₁ j, ← baseMEval_digit d₂ j, h])

/-- The `k`-th discrete Cantor set in base `M` with digit alphabet `Ac : Finset (Fin M)`,
consisting of all `x : Fin (M ^ k)` whose `k` base-`M` digits lie in `Ac`. -/
def discreteCantorSet (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) : Finset (Fin (M ^ k)) :=
  (Fintype.piFinset fun _ : Fin k ↦ Ac).image baseMEval

/-- Definitional expansion of `Fourier.discreteCantorSet`. -/
theorem discreteCantorSet_def (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) :
    discreteCantorSet M Ac k = (Fintype.piFinset fun _ : Fin k ↦ Ac).image baseMEval := rfl

/-- The `k`-th discrete Cantor set has cardinality `Ac.card ^ k`. -/
@[simp, grind =] theorem card_discreteCantorSet (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) :
    (discreteCantorSet M Ac k).card = Ac.card ^ k := by
  rw [discreteCantorSet_def, Finset.card_image_of_injective _ baseMEval_injective,
    Fintype.card_piFinset]; simp

/-- Digitwise membership characterization of `Fourier.discreteCantorSet` for `1 ≤ M`. -/
theorem mem_discreteCantorSet_iff {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k : ℕ)
    (x : Fin (M ^ k)) :
    x ∈ discreteCantorSet M Ac k ↔
      ∀ j : Fin k, ⟨(x.val / M ^ j.val) % M, Nat.mod_lt _ (by omega)⟩ ∈ Ac := by
  rw [discreteCantorSet_def, Finset.mem_image]
  refine ⟨fun ⟨d, hd, hdx⟩ j ↦ ?_, fun hx ↦
    ⟨_, Fintype.mem_piFinset.mpr hx, baseMEval_digits_eq hM x⟩⟩
  subst hdx; convert (Fintype.mem_piFinset.mp hd) j using 1; exact Fin.ext (baseMEval_digit d j)

/-- At scale `k = 0`, the discrete Cantor set is the singleton `{0}`. -/
@[simp, grind =] theorem discreteCantorSet_zero (M : ℕ) (Ac : Finset (Fin M)) :
    discreteCantorSet M Ac 0 = {0} := by
  ext x
  simp only [discreteCantorSet_def, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_singleton]
  exact ⟨fun _ ↦ fin_pow_zero_eq_zero x,
    fun h ↦ ⟨Fin.elim0, fun j ↦ Fin.elim0 j, (fin_pow_zero_eq_zero _).trans h.symm⟩⟩

/-- At scale `k = 1`, membership in `Fourier.discreteCantorSet` reduces to membership in `Ac`. -/
theorem mem_discreteCantorSet_one_iff {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    (x : Fin (M ^ 1)) :
    x ∈ discreteCantorSet M Ac 1 ↔ ⟨x.val, by simpa using x.isLt⟩ ∈ Ac := by
  rw [mem_discreteCantorSet_iff hM]
  have hlt : x.val < M := by simpa using x.isLt
  exact ⟨fun h ↦ by simpa [Nat.mod_eq_of_lt hlt] using h 0,
    fun h j ↦ by rw [Subsingleton.elim j 0]; simpa [Nat.mod_eq_of_lt hlt] using h⟩

/-- For the full digit alphabet `Finset.univ` and `1 ≤ M`, the discrete Cantor set is all of
`Fin (M ^ k)`. -/
@[simp, grind =] theorem discreteCantorSet_univ {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    discreteCantorSet M Finset.univ k = Finset.univ := by
  ext x; simp [mem_discreteCantorSet_iff hM]

private lemma mod_pow_div_mod {M k₁ j n : ℕ} (hM : 1 ≤ M) (hj : j < k₁) :
    ((n % M ^ k₁) / M ^ j) % M = (n / M ^ j) % M := by
  have hpos : 0 < M ^ j := pow_pos (by omega) j
  have hdecomp : M ^ k₁ = M ^ j * (M * M ^ (k₁ - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hn : n = n % M ^ k₁ + M ^ j * (M * (M ^ (k₁ - j - 1) * (n / M ^ k₁))) := by
    calc n = n % M ^ k₁ + M ^ k₁ * (n / M ^ k₁) := (Nat.mod_add_div n (M ^ k₁)).symm
      _ = n % M ^ k₁ + M ^ j * (M * M ^ (k₁ - j - 1)) * (n / M ^ k₁) := by rw [hdecomp]
      _ = n % M ^ k₁ + M ^ j * (M * (M ^ (k₁ - j - 1) * (n / M ^ k₁))) := by ring
  conv_rhs => rw [hn, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]

/-- Additive-scale splitting of `Fourier.discreteCantorSet` into low `k₁` and high `k₂` digits. -/
theorem mem_discreteCantorSet_add_iff {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k₁ k₂ : ℕ)
    (x : Fin (M ^ (k₁ + k₂))) :
    x ∈ discreteCantorSet M Ac (k₁ + k₂) ↔
      (⟨x.val % M ^ k₁, Nat.mod_lt _ (pow_pos (by omega) k₁)⟩ : Fin (M ^ k₁)) ∈
          discreteCantorSet M Ac k₁ ∧
        (⟨x.val / M ^ k₁, Nat.div_lt_of_lt_mul (by simpa only [pow_add] using x.isLt)⟩ :
          Fin (M ^ k₂)) ∈ discreteCantorSet M Ac k₂ := by
  rw [mem_discreteCantorSet_iff hM, mem_discreteCantorSet_iff hM, mem_discreteCantorSet_iff hM]
  refine ⟨fun hx ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hx₁, hx₂⟩ j ↦ ?_⟩
  · convert hx ⟨j.val, by omega⟩ using 1; exact Fin.ext (mod_pow_div_mod hM j.isLt)
  · convert hx ⟨k₁ + j.val, by omega⟩ using 1
    exact Fin.ext (by simp only [Nat.div_div_eq_div_mul, pow_add])
  · by_cases hj : j.val < k₁
    · convert hx₁ ⟨j.val, hj⟩ using 1; exact Fin.ext (mod_pow_div_mod hM hj).symm
    · convert hx₂ ⟨j.val - k₁, by omega⟩ using 1
      exact Fin.ext (by
        simp only [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hj)])

/-- The Cantor dimension `δ = log A / log M` associated with base `M` and alphabet size `A`. -/
noncomputable def cantorDim (M A : ℕ) : ℝ := Real.log (A : ℝ) / Real.log (M : ℝ)

/-- Definitional expansion of `Fourier.cantorDim`. -/
theorem cantorDim_def (M A : ℕ) : cantorDim M A = Real.log (A : ℝ) / Real.log (M : ℝ) := rfl

/-- The Cantor dimension `Fourier.cantorDim M A` is nonnegative for all `M, A : ℕ`. -/
theorem cantorDim_nonneg (M A : ℕ) : 0 ≤ cantorDim M A :=
  div_nonneg (Real.log_natCast_nonneg A) (Real.log_natCast_nonneg M)

/-- The Cantor dimension `Fourier.cantorDim M A` is strictly positive for `2 ≤ M` and `1 < A`. -/
theorem cantorDim_pos {M A : ℕ} (hM : 2 ≤ M) (hA : 1 < A) : 0 < cantorDim M A :=
  div_pos (Real.log_pos (by exact_mod_cast hA))
    (Real.log_pos (by exact_mod_cast (by omega : 1 < M)))

/-- The Cantor dimension is strictly less than `1` for `2 ≤ M` and `1 ≤ A < M`. -/
theorem cantorDim_lt_one {M A : ℕ} (hM : 2 ≤ M) (hA : 1 ≤ A) (hAM : A < M) : cantorDim M A < 1 := by
  rw [cantorDim_def, div_lt_one (Real.log_pos (by exact_mod_cast (by omega : 1 < M)))]
  exact Real.log_lt_log (by exact_mod_cast hA) (by exact_mod_cast hAM)

/-- Exponential identity `M ^ cantorDim M A = A` for `2 ≤ M` and `1 ≤ A`. -/
@[simp] theorem rpow_cantorDim {M A : ℕ} (hM : 2 ≤ M) (hA : 1 ≤ A) :
    (M : ℝ) ^ cantorDim M A = (A : ℝ) := by
  have hlogM : Real.log (M : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < M))).ne'
  rw [cantorDim_def, Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hlogM,
    Real.exp_log (by positivity)]

private lemma pow_rpow_cantorDim {M A : ℕ} (hM : 2 ≤ M) (hA : 1 ≤ A) (k : ℕ) :
    ((M ^ k : ℕ) : ℝ) ^ cantorDim M A = ((A ^ k : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) k,
    ← Real.rpow_mul (Nat.cast_nonneg M), mul_comm, Real.rpow_mul (Nat.cast_nonneg M),
    rpow_cantorDim hM hA, Real.rpow_natCast]

/-- The limiting Cantor subset of `[0, 1]` obtained by intersecting the `M`-adic interval covers
indexed by `Fourier.discreteCantorSet M Ac k`. -/
noncomputable def cantorLimitSet (M : ℕ) (Ac : Finset (Fin M)) : Set ℝ :=
  ⋂ k : ℕ, ⋃ j ∈ discreteCantorSet M Ac k,
    Set.Icc ((j.val : ℝ) / ((M ^ k : ℕ) : ℝ)) (((j.val : ℝ) + 1) / ((M ^ k : ℕ) : ℝ))

/-- Definitional expansion of `Fourier.cantorLimitSet`. -/
theorem cantorLimitSet_def (M : ℕ) (Ac : Finset (Fin M)) :
    cantorLimitSet M Ac =
      ⋂ k : ℕ, ⋃ j ∈ discreteCantorSet M Ac k,
        Set.Icc ((j.val : ℝ) / ((M ^ k : ℕ) : ℝ)) (((j.val : ℝ) + 1) / ((M ^ k : ℕ) : ℝ)) := rfl

end DiscreteCantorSets

/-! ### Restricted Unitary DFT Matrix and Elementary Norm Bounds -/

section RestrictedDFT

open scoped Matrix.Norms.L2Operator

/-- The diagonal orthogonal projection matrix on `Fin N` with `1` on `S` and `0` outside `S`. -/
def finsetIndicatorMatrix {N : ℕ} (S : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ if i ∈ S then (1 : ℂ) else 0

/-- Definitional expansion of `Fourier.finsetIndicatorMatrix`. -/
theorem finsetIndicatorMatrix_def {N : ℕ} (S : Finset (Fin N)) :
    finsetIndicatorMatrix S = Matrix.diagonal fun i ↦ if i ∈ S then (1 : ℂ) else 0 := rfl

@[simp, grind =] theorem finsetIndicatorMatrix_apply {N : ℕ} (S : Finset (Fin N)) (i j : Fin N) :
    finsetIndicatorMatrix S i j = if i = j then (if i ∈ S then (1 : ℂ) else 0) else 0 := by
  simp [finsetIndicatorMatrix_def, Matrix.diagonal_apply]

/-- The indicator projection matrix `Fourier.finsetIndicatorMatrix S` is Hermitian. -/
theorem finsetIndicatorMatrix_isHermitian {N : ℕ} (S : Finset (Fin N)) :
    (finsetIndicatorMatrix S).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, finsetIndicatorMatrix_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij, Ne.symm hij]

/-- Idempotence of the indicator projection matrix: `P_S * P_S = P_S`. -/
@[simp] theorem finsetIndicatorMatrix_mul_self {N : ℕ} (S : Finset (Fin N)) :
    finsetIndicatorMatrix S * finsetIndicatorMatrix S = finsetIndicatorMatrix S := by
  ext i j
  simp only [finsetIndicatorMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The Euclidean operator norm of `Fourier.finsetIndicatorMatrix S` is at most `1`. -/
theorem norm_finsetIndicatorMatrix_le_one {N : ℕ} (S : Finset (Fin N)) :
    ‖finsetIndicatorMatrix S‖ ≤ 1 := by
  rw [finsetIndicatorMatrix_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

private lemma norm_unitaryDFT1D_apply {N : ℕ} (i j : Fin N) :
    ‖Matrix.unitaryDFT1D N i j‖ = (Real.sqrt (N : ℝ))⁻¹ := by
  rw [unitaryDFT1D_eq_dftPhase, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_dftPhase, mul_one]

private lemma norm_toCLM_unitaryDFT1D {N : ℕ} [NeZero N] (x : EuclideanSpace ℂ (Fin N)) :
    ‖toCLM (Matrix.unitaryDFT1D N) x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa only [Matrix.ofLp_toEuclideanCLM] using Matrix.sum_norm_sq_unitaryDFT1D_mulVec N x.ofLp

private lemma norm_unitaryDFT1D_eq_one {N : ℕ} [NeZero N] : ‖Matrix.unitaryDFT1D N‖ = 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [norm_toCLM_unitaryDFT1D, one_mul]) ?_
  have hle := (toCLM (Matrix.unitaryDFT1D N)).le_opNorm (unitBasis (0 : Fin N))
  rwa [norm_toCLM_unitaryDFT1D, norm_unitBasis, mul_one] at hle

/-- The restricted unitary DFT matrix `P_{C_k} F_{M^k} P_{C_k}` on `Fin (M ^ k)`. -/
noncomputable def discreteCantorDFT (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) :
    Matrix (Fin (M ^ k)) (Fin (M ^ k)) ℂ :=
  finsetIndicatorMatrix (discreteCantorSet M Ac k) *
    Matrix.unitaryDFT1D (M ^ k) *
    finsetIndicatorMatrix (discreteCantorSet M Ac k)

/-- Definitional expansion of `Fourier.discreteCantorDFT`. -/
theorem discreteCantorDFT_def (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) :
    discreteCantorDFT M Ac k =
      finsetIndicatorMatrix (discreteCantorSet M Ac k) *
        Matrix.unitaryDFT1D (M ^ k) *
        finsetIndicatorMatrix (discreteCantorSet M Ac k) := rfl

@[simp, grind =] theorem discreteCantorDFT_apply (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ)
    (i j : Fin (M ^ k)) :
    discreteCantorDFT M Ac k i j =
      if i ∈ discreteCantorSet M Ac k ∧ j ∈ discreteCantorSet M Ac k then
        Matrix.unitaryDFT1D (M ^ k) i j else 0 := by
  rw [discreteCantorDFT_def, finsetIndicatorMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hi : i ∈ discreteCantorSet M Ac k <;> by_cases hj : j ∈ discreteCantorSet M Ac k <;>
    simp [hi, hj]

/-- The restricted unitary DFT matrix `Fourier.discreteCantorDFT` is symmetric. -/
@[simp] theorem discreteCantorDFT_transpose (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) :
    (discreteCantorDFT M Ac k)ᵀ = discreteCantorDFT M Ac k := by
  ext i j
  rw [Matrix.transpose_apply, discreteCantorDFT_apply, discreteCantorDFT_apply]
  by_cases hi : i ∈ discreteCantorSet M Ac k <;> by_cases hj : j ∈ discreteCantorSet M Ac k
  · simp only [hi, hj, and_self, ↓reduceIte]
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (Matrix.unitaryDFT1D_transpose (M ^ k)) i) j
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- The Euclidean operator norm `r_k = ‖discreteCantorDFT M Ac k‖` of the restricted unitary DFT. -/
noncomputable def discreteCantorNorm (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) : ℝ :=
  ‖discreteCantorDFT M Ac k‖

/-- Definitional expansion of `Fourier.discreteCantorNorm`. -/
theorem discreteCantorNorm_def (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) :
    discreteCantorNorm M Ac k = ‖discreteCantorDFT M Ac k‖ := rfl

/-- The restricted DFT norm `Fourier.discreteCantorNorm` is nonnegative. -/
theorem discreteCantorNorm_nonneg (M : ℕ) (Ac : Finset (Fin M)) (k : ℕ) :
    0 ≤ discreteCantorNorm M Ac k := norm_nonneg _

/-- The restricted DFT norm `Fourier.discreteCantorNorm` is at most `1` for `1 ≤ M`. -/
theorem discreteCantorNorm_le_one {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k : ℕ) :
    discreteCantorNorm M Ac k ≤ 1 := by
  have : NeZero (M ^ k) := ⟨pow_ne_zero k (by omega)⟩
  rw [discreteCantorNorm_def, discreteCantorDFT_def]
  calc ‖finsetIndicatorMatrix (discreteCantorSet M Ac k) * Matrix.unitaryDFT1D (M ^ k) *
          finsetIndicatorMatrix (discreteCantorSet M Ac k)‖
      ≤ ‖finsetIndicatorMatrix (discreteCantorSet M Ac k) * Matrix.unitaryDFT1D (M ^ k)‖ *
          ‖finsetIndicatorMatrix (discreteCantorSet M Ac k)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖finsetIndicatorMatrix (discreteCantorSet M Ac k)‖ * ‖Matrix.unitaryDFT1D (M ^ k)‖) *
          ‖finsetIndicatorMatrix (discreteCantorSet M Ac k)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 := by
        rw [norm_unitaryDFT1D_eq_one]; gcongr <;> exact norm_finsetIndicatorMatrix_le_one _
    _ = 1 := by norm_num

/-- At scale `k = 0`, the restricted DFT norm equals `1`. -/
@[simp] theorem discreteCantorNorm_zero (M : ℕ) (Ac : Finset (Fin M)) :
    discreteCantorNorm M Ac 0 = 1 := by
  let f : Fin (M ^ 0) → ℂ := fun _ ↦ 1
  have hB : discreteCantorDFT M Ac 0 = Matrix.diagonal f := by
    ext i j; rw [fin_pow_zero_eq_zero i, fin_pow_zero_eq_zero j]
    simp only [f, discreteCantorDFT_apply, discreteCantorSet_zero, Finset.mem_singleton, and_self,
      ↓reduceIte, Matrix.diagonal_apply_eq, Matrix.unitaryDFT1D_apply]
    simp
  rw [discreteCantorNorm_def, hB, Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [f])
    (by simpa [f] using norm_le_pi_norm f 0)

/-- **Hilbert–Schmidt (Frobenius) operator-norm bound**: for any complex matrix `B`, the
Euclidean operator norm is at most the square root of the sum of squared entry moduli. -/
theorem l2_opNorm_le_sqrt_sum_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℂ) : ‖B‖ ≤ Real.sqrt (∑ i : ι, ∑ j : κ, ‖B i j‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsum_nonneg : 0 ≤ ∑ i : ι, ∑ j : κ, ‖B i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hsum_nonneg, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : ‖((Matrix.toEuclideanLin B).toContinuousLinearMap x).ofLp i‖ ≤
      ∑ j : κ, ‖B i j‖ * ‖x.ofLp j‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hrow 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖B i j‖) (fun j ↦ ‖x.ofLp j‖))

private lemma sum_norm_sq_discreteCantorDFT {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k : ℕ) :
    ∑ i : Fin (M ^ k), ∑ j : Fin (M ^ k), ‖discreteCantorDFT M Ac k i j‖ ^ 2 =
      ((Ac.card ^ k : ℕ) : ℝ) ^ 2 / ((M ^ k : ℕ) : ℝ) := by
  have hentry : ∀ i j : Fin (M ^ k), ‖discreteCantorDFT M Ac k i j‖ ^ 2 =
      if i ∈ discreteCantorSet M Ac k ∧ j ∈ discreteCantorSet M Ac k then
        (((M ^ k : ℕ) : ℝ))⁻¹ else 0 := fun i j ↦ by
    rw [discreteCantorDFT_apply]; split_ifs
    · rw [norm_unitaryDFT1D_apply, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [hentry]
  have hinner : ∀ i : Fin (M ^ k),
      (∑ j : Fin (M ^ k), if i ∈ discreteCantorSet M Ac k ∧ j ∈ discreteCantorSet M Ac k then
          (((M ^ k : ℕ) : ℝ))⁻¹ else 0) =
      if i ∈ discreteCantorSet M Ac k then
        ((discreteCantorSet M Ac k).card : ℝ) * (((M ^ k : ℕ) : ℝ))⁻¹ else 0 := fun i ↦ by
    by_cases hi : i ∈ discreteCantorSet M Ac k <;> simp [hi]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul, card_discreteCantorSet]
  have hNne : ((M ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by omega))
  field_simp [hNne]

/-- Hilbert–Schmidt upper bound on `Fourier.discreteCantorNorm`. -/
theorem discreteCantorNorm_le_hs {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k : ℕ) :
    discreteCantorNorm M Ac k ≤
      Real.sqrt (((Ac.card ^ k : ℕ) : ℝ) ^ 2 / ((M ^ k : ℕ) : ℝ)) := by
  rw [discreteCantorNorm_def, ← sum_norm_sq_discreteCantorDFT hM Ac k]
  exact l2_opNorm_le_sqrt_sum_norm_sq (discreteCantorDFT M Ac k)

private lemma sqrt_card_sq_div_eq_rpow_volume {M A : ℕ} (hM : 2 ≤ M) (hA : 1 ≤ A) (k : ℕ) :
    Real.sqrt (((A ^ k : ℕ) : ℝ) ^ 2 / ((M ^ k : ℕ) : ℝ)) =
      ((M ^ k : ℕ) : ℝ) ^ (-(1 / 2 - cantorDim M A)) := by
  set N : ℝ := ((M ^ k : ℕ) : ℝ); have hNpos : 0 < N := by positivity
  rw [(pow_rpow_cantorDim hM hA k).symm, Real.sqrt_eq_rpow, ← Real.rpow_two (N ^ cantorDim M A),
    ← Real.rpow_mul hNpos.le, ← Real.rpow_sub_one hNpos.ne', ← Real.rpow_mul hNpos.le]
  congr 1; ring

/-- Volume upper bound `r_k ≤ (M^k)^{-(1/2 - δ)}` for `2 ≤ M` and `1 ≤ Ac.card`. -/
theorem discreteCantorNorm_le_volume {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hA : 1 ≤ Ac.card) (k : ℕ) :
    discreteCantorNorm M Ac k ≤ ((M ^ k : ℕ) : ℝ) ^ (-(1 / 2 - cantorDim M Ac.card)) := by
  rw [← sqrt_card_sq_div_eq_rpow_volume hM hA k]; exact discreteCantorNorm_le_hs (by omega) Ac k

/-- Extreme alphabet case `Ac.card = 1`: `r_k = (M^k)^{-1/2}` for `1 ≤ M`. -/
theorem discreteCantorNorm_of_card_eq_one {M : ℕ} (hM : 1 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.card = 1) (k : ℕ) :
    discreteCantorNorm M Ac k = ((M ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < ((M ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < M) k
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (discreteCantorSet M Ac k).card = 1 by simp [hAc])
  have hval : ((M ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((M ^ k : ℕ) : ℝ))⁻¹ := by
    rw [Real.rpow_neg hNpos.le, Real.sqrt_eq_rpow, one_div]
  refine le_antisymm ((discreteCantorNorm_le_hs hM Ac k).trans_eq (by
    rw [hval]; simp [hAc, Real.sqrt_inv])) ?_
  have hBu : ‖toCLM (discreteCantorDFT M Ac k) (unitBasis a)‖ =
      (Real.sqrt ((M ^ k : ℕ) : ℝ))⁻¹ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin (M ^ k),
        ‖(toCLM (discreteCantorDFT M Ac k) (unitBasis a)).ofLp i‖ ^ 2 =
          if i = a then ((Real.sqrt ((M ^ k : ℕ) : ℝ))⁻¹) ^ 2 else 0 := fun i ↦ by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      have hdot : (∑ j : Fin (M ^ k), discreteCantorDFT M Ac k i j * (unitBasis a).ofLp j) =
          discreteCantorDFT M Ac k i a := by simp [unitBasis]
      rw [hdot, discreteCantorDFT_apply, ha]
      by_cases hia : i = a
      · subst hia
        simp only [Finset.mem_singleton, and_self, ↓reduceIte]
        rw [norm_unitaryDFT1D_apply]
      · simp [hia]
    simp_rw [hcoord]; simp
  rw [hval, ← hBu, discreteCantorNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  simpa [norm_unitBasis] using (toCLM (discreteCantorDFT M Ac k)).le_opNorm (unitBasis a)

/-- Extreme alphabet case `Ac.card = M`: `r_k = 1` for `1 ≤ M`. -/
theorem discreteCantorNorm_of_card_eq_base {M : ℕ} (hM : 1 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.card = M) (k : ℕ) : discreteCantorNorm M Ac k = 1 := by
  have : NeZero (M ^ k) := ⟨pow_ne_zero k (by omega)⟩
  have hAc_univ : Ac = Finset.univ := Finset.eq_univ_of_card Ac (by simpa using hAc)
  have hB : discreteCantorDFT M Ac k = Matrix.unitaryDFT1D (M ^ k) := by
    ext i j; simp [discreteCantorDFT_apply, hAc_univ, discreteCantorSet_univ hM]
  rw [discreteCantorNorm_def, hB, norm_unitaryDFT1D_eq_one]

private lemma sqrt_card_div_le_discreteCantorNorm {M : ℕ} {Ac : Finset (Fin M)}
    (hA : 1 ≤ Ac.card) (k : ℕ) :
    Real.sqrt (((Ac.card ^ k : ℕ) : ℝ) / ((M ^ k : ℕ) : ℝ)) ≤ discreteCantorNorm M Ac k := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < (discreteCantorSet M Ac k).card by
    rw [card_discreteCantorSet]; exact pow_pos (by omega) k)
  have hBu : ‖toCLM (discreteCantorDFT M Ac k) (unitBasis j₀)‖ =
      Real.sqrt (((Ac.card ^ k : ℕ) : ℝ) / ((M ^ k : ℕ) : ℝ)) := by
    have hsq : ‖toCLM (discreteCantorDFT M Ac k) (unitBasis j₀)‖ ^ 2 =
        ((Ac.card ^ k : ℕ) : ℝ) / ((M ^ k : ℕ) : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin (M ^ k),
          ‖(toCLM (discreteCantorDFT M Ac k) (unitBasis j₀)).ofLp i‖ ^ 2 =
            if i ∈ discreteCantorSet M Ac k then (((M ^ k : ℕ) : ℝ))⁻¹ else 0 := fun i ↦ by
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        have hdot : (∑ j : Fin (M ^ k), discreteCantorDFT M Ac k i j * (unitBasis j₀).ofLp j) =
            discreteCantorDFT M Ac k i j₀ := by simp [unitBasis]
        rw [hdot, discreteCantorDFT_apply]
        by_cases hi : i ∈ discreteCantorSet M Ac k
        · simp only [hi, hj₀, and_self, ↓reduceIte]
          rw [norm_unitaryDFT1D_apply, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · simp [hi]
      simp_rw [hcoord]
      rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        Finset.sum_const_zero, add_zero, nsmul_eq_mul, card_discreteCantorSet, div_eq_mul_inv]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hBu, discreteCantorNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  simpa [norm_unitBasis] using (toCLM (discreteCantorDFT M Ac k)).le_opNorm (unitBasis j₀)

/-- Trivial basis-vector lower bound `(M^k)^{-(1 - δ)/2} ≤ r_k` for `2 ≤ M` and `1 ≤ Ac.card`. -/
theorem lower_le_discreteCantorNorm {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hA : 1 ≤ Ac.card) (k : ℕ) :
    ((M ^ k : ℕ) : ℝ) ^ (-((1 - cantorDim M Ac.card) / 2)) ≤ discreteCantorNorm M Ac k := by
  set N : ℝ := ((M ^ k : ℕ) : ℝ); have hNpos : 0 < N := by positivity
  have heq : N ^ (-((1 - cantorDim M Ac.card) / 2)) = Real.sqrt (((Ac.card ^ k : ℕ) : ℝ) / N) := by
    rw [← pow_rpow_cantorDim hM hA k, Real.sqrt_eq_rpow, ← Real.rpow_sub_one hNpos.ne',
      ← Real.rpow_mul hNpos.le]; congr 1; ring
  rw [heq]; exact sqrt_card_div_le_discreteCantorNorm hA k

private lemma discreteCantorNorm_pos {M : ℕ} (hM : 1 ≤ M) {Ac : Finset (Fin M)}
    (hA : 1 ≤ Ac.card) (k : ℕ) : 0 < discreteCantorNorm M Ac k :=
  (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast pow_pos (by omega : 0 < Ac.card) k)
    (by exact_mod_cast pow_pos (by omega : 0 < M) k))).trans_le
    (sqrt_card_div_le_discreteCantorNorm hA k)

end RestrictedDFT

/-! ### Submultiplicativity via Mixed-Radix Factorization -/

section Submultiplicativity

open scoped Matrix.Norms.L2Operator

private def mixedRadixEquiv (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) : Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂) where
  toFun p := ⟨p.1.val + N₁ * p.2.val, by
    have h1 := p.1.isLt; have h2 : p.2.val + 1 ≤ N₂ := p.2.isLt
    calc p.1.val + N₁ * p.2.val < N₁ + N₁ * p.2.val := by omega
      _ = N₁ * (p.2.val + 1) := by ring
      _ ≤ N₁ * N₂ := Nat.mul_le_mul_left N₁ h2⟩
  invFun x := (⟨x.val % N₁, Nat.mod_lt _ hN₁⟩, ⟨x.val / N₁, Nat.div_lt_of_lt_mul x.isLt⟩)
  left_inv p := by
    ext
    · simp [Nat.mod_eq_of_lt p.1.isLt]
    · simp [Nat.add_mul_div_left _ _ hN₁, Nat.div_eq_of_lt p.1.isLt]
  right_inv x := Fin.ext (by simpa [mul_comm] using Nat.mod_add_div x.val N₁)

private lemma discreteCantorDFT_mixed_factor {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    (k₁ k₂ : ℕ) (j₁ l₁ : Fin (M ^ k₁)) (j₂ l₂ : Fin (M ^ k₂)) (j l : Fin (M ^ (k₁ + k₂)))
    (hj : j.val = j₁.val + M ^ k₁ * j₂.val) (hl : l.val = l₂.val + M ^ k₂ * l₁.val) :
    discreteCantorDFT M Ac (k₁ + k₂) j l =
      discreteCantorDFT M Ac k₂ j₂ l₂ * dftPhase (M ^ (k₁ + k₂)) ((j₁.val : ℤ) * l₂.val) *
        discreteCantorDFT M Ac k₁ j₁ l₁ := by
  have hN₁pos : 0 < M ^ k₁ := pow_pos (by omega) k₁
  have hN₂pos : 0 < M ^ k₂ := pow_pos (by omega) k₂
  have hNpos : 0 < M ^ (k₁ + k₂) := pow_pos (by omega) (k₁ + k₂)
  have hjmem : j ∈ discreteCantorSet M Ac (k₁ + k₂) ↔
      j₁ ∈ discreteCantorSet M Ac k₁ ∧ j₂ ∈ discreteCantorSet M Ac k₂ := by
    rw [mem_discreteCantorSet_add_iff hM]
    rw [show (⟨j.val % M ^ k₁, _⟩ : Fin (M ^ k₁)) = j₁ from
        Fin.ext (by simp [hj, Nat.mod_eq_of_lt j₁.isLt]),
      show (⟨j.val / M ^ k₁, _⟩ : Fin (M ^ k₂)) = j₂ from
        Fin.ext (by simp [hj, Nat.add_mul_div_left _ _ hN₁pos, Nat.div_eq_of_lt j₁.isLt])]
  have hlmem : l ∈ discreteCantorSet M Ac (k₁ + k₂) ↔
      l₁ ∈ discreteCantorSet M Ac k₁ ∧ l₂ ∈ discreteCantorSet M Ac k₂ := by
    have hl' : l ∈ discreteCantorSet M Ac (k₁ + k₂) ↔
        (⟨l.val, by simp [add_comm, l.isLt]⟩ : Fin (M ^ (k₂ + k₁))) ∈
          discreteCantorSet M Ac (k₂ + k₁) := by
      rw [mem_discreteCantorSet_iff hM, mem_discreteCantorSet_iff hM]
      exact ⟨fun h r ↦ h ⟨r.val, by omega⟩, fun h r ↦ h ⟨r.val, by omega⟩⟩
    rw [hl', mem_discreteCantorSet_add_iff hM, and_comm,
      show (⟨l.val % M ^ k₂, _⟩ : Fin (M ^ k₂)) = l₂ from
        Fin.ext (by simp [hl, Nat.mod_eq_of_lt l₂.isLt]),
      show (⟨l.val / M ^ k₂, _⟩ : Fin (M ^ k₁)) = l₁ from
        Fin.ext (by simp [hl, Nat.add_mul_div_left _ _ hN₂pos, Nat.div_eq_of_lt l₂.isLt])]
  simp only [discreteCantorDFT_apply, hjmem, hlmem]
  by_cases h1 : j₁ ∈ discreteCantorSet M Ac k₁ ∧ l₁ ∈ discreteCantorSet M Ac k₁
  · by_cases h2 : j₂ ∈ discreteCantorSet M Ac k₂ ∧ l₂ ∈ discreteCantorSet M Ac k₂
    · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte, unitaryDFT1D_eq_dftPhase]
      have hsqrt : (Real.sqrt ((M ^ (k₁ + k₂) : ℕ) : ℝ) : ℂ)⁻¹ =
          (Real.sqrt ((M ^ k₂ : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((M ^ k₁ : ℕ) : ℝ) : ℂ)⁻¹ := by
        rw [pow_add, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
          mul_inv, mul_comm]
      have hprod : (j.val : ℤ) * l.val =
          ((j₂.val : ℤ) * l₂.val * (M ^ k₁ : ℕ) + (j₁.val : ℤ) * l₂.val +
            (j₁.val : ℤ) * l₁.val * (M ^ k₂ : ℕ)) +
            ((j₂.val : ℤ) * l₁.val) * (M ^ (k₁ + k₂) : ℕ) := by
        rw [hj, hl, pow_add]; push_cast; ring
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hph1 : dftPhase (M ^ (k₁ + k₂)) ((j₂.val : ℤ) * l₂.val * (M ^ k₁ : ℕ)) =
          dftPhase (M ^ k₂) ((j₂.val : ℤ) * l₂.val) := by
        rw [dftPhase, dftPhase]; congr 1; rw [pow_add]; push_cast; field_simp [hMne]
      have hph2 : dftPhase (M ^ (k₁ + k₂)) ((j₁.val : ℤ) * l₁.val * (M ^ k₂ : ℕ)) =
          dftPhase (M ^ k₁) ((j₁.val : ℤ) * l₁.val) := by
        rw [dftPhase, dftPhase]; congr 1; rw [pow_add]; push_cast; field_simp [hMne]
      rw [hsqrt, hprod, dftPhase_add_mul _ hNpos, dftPhase_add, dftPhase_add, hph1, hph2]; ring
    · have : ¬((j₁ ∈ discreteCantorSet M Ac k₁ ∧ j₂ ∈ discreteCantorSet M Ac k₂) ∧
          (l₁ ∈ discreteCantorSet M Ac k₁ ∧ l₂ ∈ discreteCantorSet M Ac k₂)) := by tauto
      simp [this, h2]
  · have : ¬((j₁ ∈ discreteCantorSet M Ac k₁ ∧ j₂ ∈ discreteCantorSet M Ac k₂) ∧
        (l₁ ∈ discreteCantorSet M Ac k₁ ∧ l₂ ∈ discreteCantorSet M Ac k₂)) := by tauto
    simp [this, h1]

/-- **Submultiplicativity of the restricted DFT norm**: for `1 ≤ M` and any `k₁, k₂ : ℕ`,
`discreteCantorNorm M Ac (k₁ + k₂) ≤ discreteCantorNorm M Ac k₁ * discreteCantorNorm M Ac k₂`. -/
theorem discreteCantorNorm_add_le {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k₁ k₂ : ℕ) :
    discreteCantorNorm M Ac (k₁ + k₂) ≤
      discreteCantorNorm M Ac k₁ * discreteCantorNorm M Ac k₂ := by
  let eOut : Fin (M ^ k₁) × Fin (M ^ k₂) ≃ Fin (M ^ (k₁ + k₂)) :=
    (mixedRadixEquiv (M ^ k₁) (M ^ k₂) (pow_pos (by omega) k₁)).trans
      (finCongr (pow_add M k₁ k₂).symm)
  let eIn : Fin (M ^ k₁) × Fin (M ^ k₂) ≃ Fin (M ^ (k₁ + k₂)) :=
    (Equiv.prodComm _ _).trans <|
      (mixedRadixEquiv (M ^ k₂) (M ^ k₁) (pow_pos (by omega) k₂)).trans
        (finCongr (by rw [pow_add, mul_comm]))
  let B₁ := discreteCantorDFT M Ac k₁; let B₂ := discreteCantorDFT M Ac k₂
  let B := discreteCantorDFT M Ac (k₁ + k₂)
  rw [discreteCantorNorm_def, discreteCantorNorm_def, discreteCantorNorm_def,
    ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B₁) (norm_nonneg B₂))
    fun x ↦ ?_
  let v : Fin (M ^ k₂) → EuclideanSpace ℂ (Fin (M ^ k₁)) := fun l₂ ↦
    WithLp.toLp 2 fun l₁ ↦ x.ofLp (eIn (l₁, l₂))
  let w : Fin (M ^ k₁) → EuclideanSpace ℂ (Fin (M ^ k₂)) := fun j₁ ↦
    WithLp.toLp 2 fun l₂ ↦
      dftPhase (M ^ (k₁ + k₂)) ((j₁.val : ℤ) * l₂.val) * (B₁ *ᵥ (v l₂).ofLp) j₁
  have hBx : ∀ j₁ j₂, (B *ᵥ x.ofLp) (eOut (j₁, j₂)) = (B₂ *ᵥ (w j₁).ofLp) j₂ := fun j₁ j₂ ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eIn, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    change (∑ l₁, B (eOut (j₁, j₂)) (eIn (l₁, l₂)) * x.ofLp (eIn (l₁, l₂))) =
      B₂ j₂ l₂ * (dftPhase (M ^ (k₁ + k₂)) ((j₁.val : ℤ) * l₂.val) *
        ∑ l₁, B₁ j₁ l₁ * x.ofLp (eIn (l₁, l₂)))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    dsimp only [B, B₁, B₂]
    rw [discreteCantorDFT_mixed_factor hM Ac k₁ k₂ j₁ l₁ j₂ l₂ (eOut (j₁, j₂)) (eIn (l₁, l₂))
      rfl rfl]; ring
  refine le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg (norm_nonneg B₁) (norm_nonneg B₂)) (norm_nonneg x))
  calc ‖toCLM B x‖ ^ 2
      = ∑ j₁ : Fin (M ^ k₁), ‖toCLM B₂ (w j₁)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eOut, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j₂ _ ↦ by simp [Matrix.ofLp_toEuclideanCLM, hBx]
    _ ≤ ∑ j₁ : Fin (M ^ k₁), (‖B₂‖ * ‖w j₁‖) ^ 2 := Finset.sum_le_sum fun j₁ _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [Matrix.l2_opNorm_toEuclideanCLM] using (toCLM B₂).le_opNorm (w j₁)) 2
    _ = ‖B₂‖ ^ 2 * ∑ l₂ : Fin (M ^ k₂), ‖toCLM B₁ (v l₂)‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by
          simp [w, norm_dftPhase]
    _ ≤ ‖B₂‖ ^ 2 * ∑ l₂ : Fin (M ^ k₂), (‖B₁‖ * ‖v l₂‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l₂ _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [Matrix.l2_opNorm_toEuclideanCLM] using (toCLM B₁).le_opNorm (v l₂)) 2)
          (sq_nonneg _)
    _ = (‖B₁‖ * ‖B₂‖ * ‖x‖) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        have hsumx : (∑ l₂ : Fin (M ^ k₂), ∑ l₁ : Fin (M ^ k₁), ‖(v l₂).ofLp l₁‖ ^ 2) =
            ∑ l : Fin (M ^ (k₁ + k₂)), ‖x.ofLp l‖ ^ 2 := by
          rw [← Equiv.sum_comp eIn, Fintype.sum_prod_type_right]
        rw [hsumx]; ring

/-- Power upper bound `r_k ≤ r_1 ^ k` from submultiplicativity. -/
theorem discreteCantorNorm_le_pow {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k : ℕ) :
    discreteCantorNorm M Ac k ≤ discreteCantorNorm M Ac 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]; exact (discreteCantorNorm_add_le hM Ac k 1).trans
      (mul_le_mul_of_nonneg_right ih (discreteCantorNorm_nonneg M Ac 1))

private lemma discreteCantorNorm_le_pow_mul {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (m q : ℕ) :
    discreteCantorNorm M Ac (m * q) ≤ discreteCantorNorm M Ac m ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_succ]; exact (discreteCantorNorm_add_le hM Ac (m * q) m).trans
      (mul_le_mul_of_nonneg_right ih (discreteCantorNorm_nonneg M Ac m))

private lemma discreteCantorNorm_le_const_mul_rpow_of_scale {M m : ℕ} (hM : 2 ≤ M) (hm : 1 ≤ m)
    (Ac : Finset (Fin M)) {β : ℝ} (hβ : 0 ≤ β)
    (hrm : discreteCantorNorm M Ac m ≤ ((M ^ m : ℕ) : ℝ) ^ (-β)) :
    ∃ C > 0, ∀ k : ℕ, discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  refine ⟨(M : ℝ) ^ ((m : ℝ) * β), Real.rpow_pos_of_pos hMpos _, fun k ↦ ?_⟩
  set q : ℕ := k / m; set r : ℕ := k % m
  have hkr : m * q + r = k := Nat.div_add_mod k m
  have h1 : discreteCantorNorm M Ac k ≤ discreteCantorNorm M Ac m ^ q := by
    rw [← hkr]
    exact (discreteCantorNorm_add_le (by omega) Ac (m * q) r).trans <|
      (mul_le_mul (discreteCantorNorm_le_pow_mul (by omega) Ac m q)
        (discreteCantorNorm_le_one (by omega) Ac r) (discreteCantorNorm_nonneg M Ac r)
        (pow_nonneg (discreteCantorNorm_nonneg M Ac m) q)).trans_eq (mul_one _)
  have h2 : discreteCantorNorm M Ac m ^ q ≤ (M : ℝ) ^ (-((m * q : ℕ) : ℝ) * β) :=
    (pow_le_pow_left₀ (discreteCantorNorm_nonneg M Ac m) hrm q).trans_eq <| by
      rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) m, ← Real.rpow_mul hMpos.le,
        ← Real.rpow_natCast _ q, ← Real.rpow_mul hMpos.le]; congr 1; push_cast; ring
  have h3 : (M : ℝ) ^ (-((m * q : ℕ) : ℝ) * β) ≤
      (M : ℝ) ^ ((m : ℝ) * β) * ((M ^ k : ℕ) : ℝ) ^ (-β) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) k, ← Real.rpow_mul hMpos.le,
      ← Real.rpow_add hMpos]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) ?_
    have hkcast : ((k : ℕ) : ℝ) = ((m * q : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hkr.symm
    have hrm_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt k (by omega)).le
    rw [hkcast]; nlinarith
  exact h1.trans (h2.trans h3)

end Submultiplicativity

/-! ### Sharp and Asymptotic Fractal Uncertainty Exponents -/

section FUPExponents

/-- The sharp discrete FUP exponent `β^s(M, Ac)`, defined as the supremum of all `β ≥ 0`
satisfying `r_k ≤ (M^k)^{-β}` for every `k : ℕ`. -/
noncomputable def sharpFUPExponent (M : ℕ) (Ac : Finset (Fin M)) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ ∀ k : ℕ, discreteCantorNorm M Ac k ≤ ((M ^ k : ℕ) : ℝ) ^ (-β)}

/-- Definitional expansion of `Fourier.sharpFUPExponent`. -/
theorem sharpFUPExponent_def (M : ℕ) (Ac : Finset (Fin M)) :
    sharpFUPExponent M Ac =
      sSup {β : ℝ | 0 ≤ β ∧ ∀ k : ℕ, discreteCantorNorm M Ac k ≤ ((M ^ k : ℕ) : ℝ) ^ (-β)} := rfl

/-- The sharp FUP exponent is nonnegative. -/
theorem sharpFUPExponent_nonneg (M : ℕ) (Ac : Finset (Fin M)) : 0 ≤ sharpFUPExponent M Ac :=
  Real.sSup_nonneg fun _ h ↦ h.1

private lemma mem_sharpFUP_le {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)} (hAc : Ac.Nonempty)
    {β : ℝ} (hβ : β ∈ {β : ℝ | 0 ≤ β ∧ ∀ k : ℕ,
      discreteCantorNorm M Ac k ≤ ((M ^ k : ℕ) : ℝ) ^ (-β)}) :
    β ≤ (1 - cantorDim M Ac.card) / 2 := by
  have h1 : (M : ℝ) ^ (-((1 - cantorDim M Ac.card) / 2)) ≤ (M : ℝ) ^ (-β) := by
    simpa using (lower_le_discreteCantorNorm hM hAc.card_pos 1).trans (hβ.2 1)
  have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have := (Real.rpow_le_rpow_left_iff hMgt1).mp h1; linarith

/-- Exact formula for `Fourier.sharpFUPExponent` when `2 ≤ M` and `Ac.Nonempty`. -/
theorem sharpFUPExponent_eq_neg_log_div_log {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) :
    sharpFUPExponent M Ac = -Real.log (discreteCantorNorm M Ac 1) / Real.log (M : ℝ) := by
  set β₀ : ℝ := -Real.log (discreteCantorNorm M Ac 1) / Real.log (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hr1_pos : 0 < discreteCantorNorm M Ac 1 := discreteCantorNorm_pos (by omega) hAc.card_pos 1
  have hr1_eq : discreteCantorNorm M Ac 1 = (M : ℝ) ^ (-β₀) := by
    rw [Real.rpow_def_of_pos hMpos, show Real.log (M : ℝ) * (-β₀) =
      Real.log (discreteCantorNorm M Ac 1) by simp only [β₀]; field_simp [hlogM.ne'],
      Real.exp_log hr1_pos]
  have hβ₀_mem : β₀ ∈
      {β : ℝ | 0 ≤ β ∧ ∀ k : ℕ, discreteCantorNorm M Ac k ≤ ((M ^ k : ℕ) : ℝ) ^ (-β)} :=
    ⟨div_nonneg (neg_nonneg.mpr
        (Real.log_nonpos hr1_pos.le (discreteCantorNorm_le_one (by omega) Ac 1))) hlogM.le,
      fun k ↦ (discreteCantorNorm_le_pow (by omega) Ac k).trans_eq <| by
        rw [hr1_eq, Nat.cast_pow, ← Real.rpow_natCast _ k, ← Real.rpow_mul hMpos.le,
          ← Real.rpow_natCast (M : ℝ) k, ← Real.rpow_mul hMpos.le, mul_comm]⟩
  rw [sharpFUPExponent_def]
  refine le_antisymm (csSup_le ⟨β₀, hβ₀_mem⟩ fun β hβ ↦ ?_)
    (le_csSup ⟨_, fun _ h ↦ mem_sharpFUP_le hM hAc h⟩ hβ₀_mem)
  have hlog : Real.log (discreteCantorNorm M Ac 1) ≤ (-β) * Real.log (M : ℝ) := by
    rw [← Real.log_rpow hMpos]; exact Real.log_le_log hr1_pos (by simpa using hβ.2 1)
  rw [le_div_iff₀ hlogM]; linarith

/-- Upper bound `sharpFUPExponent M Ac ≤ (1 - cantorDim M Ac.card) / 2` for `2 ≤ M` and
`Ac.Nonempty`. -/
theorem sharpFUPExponent_le_upper {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)} (hAc : Ac.Nonempty) :
    sharpFUPExponent M Ac ≤ (1 - cantorDim M Ac.card) / 2 := by
  rw [sharpFUPExponent_def]
  exact csSup_le ⟨0, le_rfl, fun k ↦ by simpa using discreteCantorNorm_le_one (by omega) Ac k⟩
    fun _ h ↦ mem_sharpFUP_le hM hAc h

/-- Lower bound on `Fourier.sharpFUPExponent` from a level-1 norm estimate. -/
theorem le_sharpFUPExponent_of_norm_one_le {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) {β : ℝ} (hβ : 0 ≤ β) (h1 : discreteCantorNorm M Ac 1 ≤ (M : ℝ) ^ (-β)) :
    β ≤ sharpFUPExponent M Ac := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [sharpFUPExponent_def]
  refine le_csSup ⟨_, fun _ h ↦ mem_sharpFUP_le hM hAc h⟩ ⟨hβ, fun k ↦ ?_⟩
  exact ((discreteCantorNorm_le_pow (by omega) Ac k).trans
    (pow_le_pow_left₀ (discreteCantorNorm_nonneg M Ac 1) h1 k)).trans_eq <| by
      rw [Nat.cast_pow, ← Real.rpow_natCast _ k, ← Real.rpow_mul hMpos.le,
        ← Real.rpow_natCast (M : ℝ) k, ← Real.rpow_mul hMpos.le, mul_comm]

/-- The asymptotic Dyatlov–Jin FUP exponent `β_DJ(M, Ac)`, defined as the supremum of all `β ≥ 0`
admitting `C > 0` with `r_k ≤ C (M^k)^{-β}` for all `k : ℕ`. -/
noncomputable def asymptoticFUPExponent (M : ℕ) (Ac : Finset (Fin M)) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ ∃ C > 0, ∀ k : ℕ,
    discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β)}

/-- Definitional expansion of `Fourier.asymptoticFUPExponent`. -/
theorem asymptoticFUPExponent_def (M : ℕ) (Ac : Finset (Fin M)) :
    asymptoticFUPExponent M Ac =
      sSup {β : ℝ | 0 ≤ β ∧ ∃ C > 0, ∀ k : ℕ,
        discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β)} := rfl

/-- The asymptotic FUP exponent is nonnegative. -/
theorem asymptoticFUPExponent_nonneg (M : ℕ) (Ac : Finset (Fin M)) :
    0 ≤ asymptoticFUPExponent M Ac := Real.sSup_nonneg fun _ h ↦ h.1

private lemma mem_asymptoticFUP_le {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) {β : ℝ}
    (hβ : β ∈ {β : ℝ | 0 ≤ β ∧ ∃ C > 0, ∀ k : ℕ,
      discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β)}) :
    β ≤ (1 - cantorDim M Ac.card) / 2 := by
  obtain ⟨_, C, hCpos, hC⟩ := hβ
  by_contra hgt; push Not at hgt
  set ε : ℝ := β - (1 - cantorDim M Ac.card) / 2
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hbase : 1 < (M : ℝ) ^ ε :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < M)) (sub_pos.mpr hgt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hCpos) (inv_lt_one_of_one_lt₀ hbase)
  have hpow_gt : C < ((M : ℝ) ^ ε) ^ k := by
    rwa [inv_pow, inv_lt_inv₀ (pow_pos (by positivity) k) hCpos] at hk
  have hNpos : (0 : ℝ) < ((M ^ k : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right
    ((lower_le_discreteCantorNorm hM hAc.card_pos k).trans (hC k)) (Real.rpow_pos_of_pos hNpos β).le
  have hrhs : C * ((M ^ k : ℕ) : ℝ) ^ (-β) * ((M ^ k : ℕ) : ℝ) ^ β = C := by
    rw [mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hrhs, ← Real.rpow_add hNpos] at hmul
  have hEq : ((M : ℝ) ^ ε) ^ k = ((M ^ k : ℕ) : ℝ) ^ (-((1 - cantorDim M Ac.card) / 2) + β) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast _ k, ← Real.rpow_mul hMpos.le,
      ← Real.rpow_natCast (M : ℝ) k, ← Real.rpow_mul hMpos.le]; congr 1; simp only [ε]; ring
  linarith

/-- The sharp FUP exponent is at most the asymptotic FUP exponent for `2 ≤ M` and `Ac.Nonempty`. -/
theorem sharpFUPExponent_le_asymptoticFUPExponent {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) : sharpFUPExponent M Ac ≤ asymptoticFUPExponent M Ac := by
  rw [sharpFUPExponent_def, asymptoticFUPExponent_def]
  exact csSup_le_csSup ⟨_, fun _ h ↦ mem_asymptoticFUP_le hM hAc h⟩
    ⟨0, le_rfl, fun k ↦ by simpa using discreteCantorNorm_le_one (by omega) Ac k⟩
    fun β ⟨hβ, hk⟩ ↦ ⟨hβ, 1, zero_lt_one, fun k ↦ by simpa using hk k⟩

/-- Upper bound `asymptoticFUPExponent M Ac ≤ (1 - cantorDim M Ac.card) / 2` for `2 ≤ M` and
`Ac.Nonempty`. -/
theorem asymptoticFUPExponent_le_upper {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) : asymptoticFUPExponent M Ac ≤ (1 - cantorDim M Ac.card) / 2 := by
  rw [asymptoticFUPExponent_def]
  exact csSup_le ⟨0, le_rfl, 1, zero_lt_one,
    fun k ↦ by simpa using discreteCantorNorm_le_one (by omega) Ac k⟩
    fun _ h ↦ mem_asymptoticFUP_le hM hAc h

/-- Lower bound on `Fourier.asymptoticFUPExponent` from an asymptotic power-decay witness. -/
theorem le_asymptoticFUPExponent_of_exists_const {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) {β : ℝ} (hβ : 0 ≤ β)
    (hC : ∃ C > 0, ∀ k : ℕ, discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β)) :
    β ≤ asymptoticFUPExponent M Ac := by
  rw [asymptoticFUPExponent_def]
  exact le_csSup ⟨_, fun _ h ↦ mem_asymptoticFUP_le hM hAc h⟩ ⟨hβ, hC⟩

end FUPExponents

/-! ### Dyatlov–Jin Discrete Fractal Uncertainty Principle (Theorem 2) -/

section DyatlovJinTheorem2

open scoped Matrix.Norms.L2Operator

private lemma exists_unit_vector_attaining_l2_opNorm {N : ℕ} [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℂ) :
    ∃ u : EuclideanSpace ℂ (Fin N), ‖u‖ = 1 ∧ ‖toCLM B u‖ = ‖B‖ := by
  let T := toCLM B
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1).Nonempty :=
    ⟨unitBasis 0, by rw [Metric.mem_sphere, dist_zero_right, norm_unitBasis]⟩
  obtain ⟨u, hu_mem, hu_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin N)) 1).exists_isMaxOn
    hne (continuous_norm.comp T.continuous).continuousOn
  have hu : ‖u‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hu_mem
  refine ⟨u, hu, ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (by simpa [hu] using T.le_opNorm u)
    (T.opNorm_le_bound (norm_nonneg (T u)) fun x ↦ ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c]
    have hxs : c • x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, hc, inv_mul_cancel₀ hxpos.ne']
    have hle : ‖T (c • x)‖ ≤ ‖T u‖ := hu_max hxs
    rw [T.map_smul, norm_smul, hc] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hxpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm] at hmul

private lemma l2_opNorm_lt_sqrt_sum_norm_sq_of_minor_ne_zero {N : ℕ} [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℂ) {i₁ i₂ j₁ j₂ : Fin N}
    (hminor : B i₁ j₁ * B i₂ j₂ - B i₁ j₂ * B i₂ j₁ ≠ 0) :
    ‖B‖ < Real.sqrt (∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) := by
  refine lt_of_le_of_ne (l2_opNorm_le_sqrt_sum_norm_sq B) fun heq ↦ ?_
  obtain ⟨u, hu, hBu⟩ := exists_unit_vector_attaining_l2_opNorm B
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_eq : ∑ i : Fin N, ‖(B *ᵥ u.ofLp) i‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := by
    have h1 : ‖toCLM B u‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := by
      rw [hBu, heq, Real.sq_sqrt hsum_nonneg]
    rwa [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM] at h1
  let r : Fin N → EuclideanSpace ℂ (Fin N) := fun i ↦ WithLp.toLp 2 fun j ↦ star (B i j)
  have hinner_ru : ∀ i : Fin N, @inner ℂ _ _ (r i) u = (B *ᵥ u.ofLp) i := fun i ↦ by
    rw [PiLp.inner_apply]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [r, RCLike.inner_apply, mul_comm]
  have hpyth : ∀ i : Fin N, ‖r i - (@inner ℂ _ _ u (r i)) • u‖ ^ 2 =
      (∑ j : Fin N, ‖B i j‖ ^ 2) - ‖(B *ᵥ u.ofLp) i‖ ^ 2 := fun i ↦ by
    set c : ℂ := @inner ℂ _ _ u (r i)
    have hre : RCLike.re (@inner ℂ _ _ (r i) (c • u)) = ‖c‖ ^ 2 := by
      have hconj : @inner ℂ _ _ (r i) u = starRingEnd ℂ c := (inner_conj_symm (r i) u).symm
      rw [inner_smul_right, hconj, Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_to_complex,
        Complex.ofReal_re]
    have hnr : ‖r i‖ ^ 2 = ∑ j : Fin N, ‖B i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp [r]
    rw [norm_sub_sq (𝕜 := ℂ) (r i) (c • u), hre, norm_smul, hu, mul_one, hnr,
      show ‖c‖ = ‖(B *ᵥ u.ofLp) i‖ by rw [← hinner_ru i]; exact norm_inner_symm u (r i)]; ring
  have hsum_zero : ∑ i : Fin N, ‖r i - (@inner ℂ _ _ u (r i)) • u‖ ^ 2 = 0 := by
    simp_rw [hpyth, Finset.sum_sub_distrib, hsq_eq, sub_self]
  have hrank1 : ∀ i j : Fin N, B i j = (B *ᵥ u.ofLp) i * star (u.ofLp j) := fun i j ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_zero i
      (Finset.mem_univ i)
    have hri : r i = (@inner ℂ _ _ u (r i)) • u :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hstar := congrArg star (congrFun (congrArg WithLp.ofLp hri) j)
    simp only [r, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_star, star_mul'] at hstar
    rw [hstar, show star (@inner ℂ _ _ u (r i)) = (B *ᵥ u.ofLp) i by
      rw [← hinner_ru i]; exact inner_conj_symm (r i) u, mul_comm]
  apply hminor; rw [hrank1 i₁ j₁, hrank1 i₂ j₂, hrank1 i₁ j₂, hrank1 i₂ j₁]; ring

/-- **Strict volume improvement at scale `k = 2`**: for `3 ≤ M` and `1 < Ac.card`, the restricted
DFT norm at scale `2` is strictly smaller than the volume bound `(M^2)^{-(1/2 - δ)}`. -/
theorem discreteCantorNorm_two_lt_volume {M : ℕ} {Ac : Finset (Fin M)}
    (hM : 3 ≤ M) (hA : 1 < Ac.card) :
    discreteCantorNorm M Ac 2 < ((M ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 - cantorDim M Ac.card)) := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hA
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hMpos : 0 < M := by omega
  let x : Fin (M ^ 2) := ⟨a.val + a.val * M, by have := a.isLt; nlinarith [pow_two M]⟩
  let y : Fin (M ^ 2) :=
    ⟨b.val + a.val * M, by have := a.isLt; have := b.isLt; nlinarith [pow_two M]⟩
  have hmem : ∀ (d₀ d₁ : Fin M), d₀ ∈ Ac → d₁ ∈ Ac →
      (⟨d₀.val + d₁.val * M, by have := d₀.isLt; have := d₁.isLt; nlinarith [pow_two M]⟩ :
        Fin (M ^ 2)) ∈ discreteCantorSet M Ac 2 := fun d₀ d₁ h₀ h₁ ↦ by
    rw [mem_discreteCantorSet_iff (by omega)]
    intro j; fin_cases j
    · convert h₀ using 1
      exact Fin.ext (by simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d₀.isLt])
    · convert h₁ using 1
      exact Fin.ext (by
        simp [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt d₀.isLt, Nat.mod_eq_of_lt d₁.isLt])
  have hx : x ∈ discreteCantorSet M Ac 2 := hmem a a ha ha
  have hy : y ∈ discreteCantorSet M Ac 2 := hmem b a hb ha
  have hminor : discreteCantorDFT M Ac 2 x x * discreteCantorDFT M Ac 2 y y -
      discreteCantorDFT M Ac 2 x y * discreteCantorDFT M Ac 2 y x ≠ 0 := by
    simp only [discreteCantorDFT_apply, hx, hy, and_self, ↓reduceIte, unitaryDFT1D_eq_dftPhase]
    set s : ℂ := (Real.sqrt ((M ^ 2 : ℕ) : ℝ) : ℂ)⁻¹
    have hs : s ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast pow_pos hMpos 2)).ne')
    have hdiff : ((y.val : ℤ) - x.val) ^ 2 = (((b.val - a.val) ^ 2 : ℕ) : ℤ) := by
      simp only [x, y]; rw [Nat.cast_pow, Nat.cast_sub hlt.le]; push_cast; ring
    have h1 : dftPhase (M ^ 2) ((x.val : ℤ) * x.val) * dftPhase (M ^ 2) ((y.val : ℤ) * y.val) =
        dftPhase (M ^ 2) (2 * (x.val : ℤ) * y.val) *
          dftPhase (M ^ 2) (((b.val - a.val) ^ 2 : ℕ) : ℤ) := by
      rw [← dftPhase_add, ← dftPhase_add, ← hdiff]; congr 1; ring
    have h2 : dftPhase (M ^ 2) ((x.val : ℤ) * y.val) * dftPhase (M ^ 2) ((y.val : ℤ) * x.val) =
        dftPhase (M ^ 2) (2 * (x.val : ℤ) * y.val) := by
      rw [← dftPhase_add]; congr 1; ring
    have hfac :
        (s * dftPhase (M ^ 2) ((x.val : ℤ) * x.val)) *
          (s * dftPhase (M ^ 2) ((y.val : ℤ) * y.val)) -
        (s * dftPhase (M ^ 2) ((x.val : ℤ) * y.val)) *
          (s * dftPhase (M ^ 2) ((y.val : ℤ) * x.val)) =
        s * s * dftPhase (M ^ 2) (2 * (x.val : ℤ) * y.val) *
          (dftPhase (M ^ 2) (((b.val - a.val) ^ 2 : ℕ) : ℤ) - 1) := by
      linear_combination s * s * h1 - s * s * h2
    rw [hfac]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hs hs) (Complex.exp_ne_zero _))
      (sub_ne_zero.mpr ?_)
    have hd0 : (((b.val - a.val) ^ 2 : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (pow_pos (Nat.sub_pos_of_lt hlt) 2).ne'
    have hdN : |(((b.val - a.val) ^ 2 : ℕ) : ℤ)| < ((M ^ 2 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt) (by norm_num)
    exact dftPhase_ne_one (pow_pos hMpos 2) hd0 hdN
  rw [← sqrt_card_sq_div_eq_rpow_volume (by omega) (by omega) 2,
    ← sum_norm_sq_discreteCantorDFT (by omega) Ac 2, discreteCantorNorm_def]
  exact l2_opNorm_lt_sqrt_sum_norm_sq_of_minor_ne_zero (discreteCantorDFT M Ac 2) hminor

private def cyclicShiftEquiv {N : ℕ} (hN : 0 < N) (s : ℕ) : Fin N ≃ Fin N where
  toFun l' := ⟨(l'.val + s) % N, Nat.mod_lt _ hN⟩
  invFun l := ⟨(l.val + (N - s % N)) % N, Nat.mod_lt _ hN⟩
  left_inv l' := Fin.ext <| by
    have h1 : (l'.val + s) % N + (N - s % N) ≡ l'.val + s + (N - s % N) [MOD N] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have h2 : l'.val + s + (N - s % N) ≡ l'.val [MOD N] := by
      have hdiv := (Nat.mod_add_div s N).symm
      have hle := (Nat.mod_lt s hN).le
      have hmul : N * (s / N + 1) = N * (s / N) + N := by ring
      rw [show l'.val + s + (N - s % N) = l'.val + N * (s / N + 1) by omega,
        Nat.ModEq, Nat.add_mul_mod_self_left]
    exact Eq.trans (h1.trans h2) (Nat.mod_eq_of_lt l'.isLt)
  right_inv l := Fin.ext <| by
    have h1 : (l.val + (N - s % N)) % N + s ≡ l.val + (N - s % N) + s [MOD N] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have h2 : l.val + (N - s % N) + s ≡ l.val [MOD N] := by
      have hdiv := (Nat.mod_add_div s N).symm
      have hle := (Nat.mod_lt s hN).le
      have hmul : N * (s / N + 1) = N * (s / N) + N := by ring
      rw [show l.val + (N - s % N) + s = l.val + N * (s / N + 1) by omega,
        Nat.ModEq, Nat.add_mul_mod_self_left]
    exact Eq.trans (h1.trans h2) (Nat.mod_eq_of_lt l.isLt)

private lemma poly_degree_contradiction_of_support {N : ℕ} (gap : ℕ) (hN : 0 < N)
    {S : Finset (Fin N)} {u : Fin N → ℂ} (hu_ne : ∃ l₀ : Fin N, u l₀ ≠ 0)
    (hFu : ∀ j : Fin N, j ∉ S → (Matrix.unitaryDFT1D N *ᵥ u) j = 0)
    (s : ℕ) (hgap : ∀ l' : Fin N, N - gap ≤ l'.val → u (cyclicShiftEquiv hN s l') = 0)
    (hcard : S.card ≤ gap) : False := by
  let shift := cyclicShiftEquiv hN s
  let uTilde : Fin N → ℂ := fun l' ↦ u (shift l')
  let Q : Polynomial ℂ := ∑ l' : Fin N, Polynomial.C (uTilde l') * Polynomial.X ^ l'.val
  have hQ_coeff : ∀ n : ℕ, Q.coeff n = if h : n < N then uTilde ⟨n, h⟩ else 0 := fun n ↦ by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    split_ifs with hn
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hne; simp [show n ≠ b.val from fun heq ↦ hne (Fin.ext heq.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun b _ ↦ by
        simp [show n ≠ b.val from fun heq ↦ hn (heq ▸ b.isLt)]
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨l₀, hl₀⟩ := hu_ne; intro hQ0
    have h0 : Q.coeff (shift.symm l₀).val = 0 := by rw [hQ0]; simp
    simp only [hQ_coeff, Fin.isLt, ↓reduceDIte] at h0
    exact hl₀ ((show uTilde (shift.symm l₀) = u l₀ by simp [uTilde]).symm.trans h0)
  have hQ_deg : Q.natDegree < N - gap := by
    have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    rw [hQ_coeff] at hlc
    split_ifs at hlc with hlt
    · by_contra hge; exact hlc (hgap ⟨Q.natDegree, hlt⟩ (not_lt.mp hge))
    · exact absurd rfl hlc
  let ζ : Fin N → ℂ := fun j ↦ dftPhase N j.val
  have hζ_inj : Function.Injective ζ := fun j₁ j₂ h ↦ by
    by_contra hne
    have h1 : dftPhase N ((j₁.val : ℤ) - j₂.val) = 1 := by
      rw [dftPhase_sub]; exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr h
    have hdN : |(j₁.val : ℤ) - j₂.val| < (N : ℤ) := by
      have := j₁.isLt; have := j₂.isLt; rw [abs_lt]; omega
    exact dftPhase_ne_one hN (fun h0 ↦ hne (Fin.ext (by omega))) hdN h1
  have hQ_root : ∀ j : Fin N, j ∉ S → Q.eval (ζ j) = 0 := fun j hj ↦ by
    have hsum0 : ∑ l : Fin N, u l * dftPhase N ((j.val : ℤ) * l.val) = 0 := by
      have hsne : (Real.sqrt (N : ℝ) : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne')
      have hF : (Matrix.unitaryDFT1D N *ᵥ u) j =
          (Real.sqrt (N : ℝ) : ℂ)⁻¹ * ∑ l : Fin N, u l * dftPhase N ((j.val : ℤ) * l.val) := by
        simp only [Matrix.mulVec, dotProduct, unitaryDFT1D_eq_dftPhase, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      exact (mul_eq_zero.mp (hF.symm.trans (hFu j hj))).resolve_left hsne
    have hph_ne : dftPhase N ((j.val : ℤ) * s) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ hph_ne
    rw [mul_zero, ← hsum0, ← Equiv.sum_comp shift]
    have heval : Q.eval (ζ j) = ∑ l' : Fin N, uTilde l' * (ζ j) ^ l'.val := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun l' _ ↦ by simp
    rw [heval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hpow : (ζ j) ^ l'.val = dftPhase N ((j.val : ℤ) * l'.val) :=
      (dftPhase_mul_nat N j.val l'.val).symm
    have hperiod : dftPhase N ((j.val : ℤ) * (shift l').val) =
        dftPhase N ((j.val : ℤ) * s) * dftPhase N ((j.val : ℤ) * l'.val) := by
      set q : ℕ := (l'.val + s) / N
      rw [← dftPhase_add, ← dftPhase_add_mul N hN ((j.val : ℤ) * (shift l').val)
        ((j.val : ℤ) * (q : ℤ))]
      congr 1
      have hcast : ((shift l').val : ℤ) + (N : ℤ) * (q : ℤ) = (l'.val : ℤ) + s := by
        exact_mod_cast Nat.mod_add_div (l'.val + s) N
      linear_combination (j.val : ℤ) * hcast
    rw [hpow, hperiod]; simp only [uTilde]; ring
  let R : Finset ℂ := Sᶜ.image ζ
  have hR_sub : R.val ≤ Q.roots := (Multiset.le_iff_subset R.nodup).mpr fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
    exact (Polynomial.mem_roots hQ_ne).mpr (hQ_root j (Finset.mem_compl.mp hj))
  have hroot_le : N - S.card ≤ Q.natDegree := by
    calc N - S.card = R.card := by
          rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_compl, Fintype.card_fin]
      _ ≤ Multiset.card Q.roots := Multiset.card_le_card hR_sub
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

/-- **Strict contraction below `1` at some finite scale**: for `3 ≤ M` and `Ac.card < M`, there
exists `k ≥ 1` such that `discreteCantorNorm M Ac k < 1`. -/
theorem exists_discreteCantorNorm_lt_one {M : ℕ} {Ac : Finset (Fin M)}
    (hM : 3 ≤ M) (hAM : Ac.card < M) : ∃ k ≥ 1, discreteCantorNorm M Ac k < 1 := by
  by_cases hA0 : Ac.card = 0
  · refine ⟨1, le_rfl, (show discreteCantorNorm M Ac 1 ≤ 0 by
      simpa [hA0] using discreteCantorNorm_le_hs (by omega) Ac 1).trans_lt zero_lt_one⟩
  have hMpos : 0 < M := by omega
  obtain ⟨c, hc⟩ : ∃ c : Fin M, c ∉ Ac := by
    by_contra hall; push Not at hall
    have : Ac.card = M := by simp [Finset.eq_univ_iff_forall.mpr hall]
    omega
  have hratio_lt : (Ac.card : ℝ) / (M : ℝ) < 1 :=
    (div_lt_one (by exact_mod_cast hMpos)).mpr (by exact_mod_cast hAM)
  obtain ⟨k, hk_lt⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (M : ℝ)) hratio_lt
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have : (1 : ℝ) / (M : ℝ) < 1 :=
      (div_lt_one (by exact_mod_cast hMpos)).mpr (by exact_mod_cast (by omega : 1 < M))
    rw [pow_zero] at hk_lt; linarith
  have hcard_le : Ac.card ^ k ≤ M ^ (k - 1) := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hk_lt
    have hnat : Ac.card ^ k * M < M ^ (k - 1) * M := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]; exact_mod_cast hk_lt
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right hnat)
  refine ⟨k, hk1, ?_⟩; by_contra hnotlt
  have hrk_eq : discreteCantorNorm M Ac k = 1 :=
    le_antisymm (discreteCantorNorm_le_one (by omega) Ac k) (not_lt.mp hnotlt)
  set N : ℕ := M ^ k; have hNpos : 0 < N := pow_pos hMpos k; have : NeZero N := ⟨hNpos.ne'⟩
  set S : Finset (Fin N) := discreteCantorSet M Ac k
  set F : Matrix (Fin N) (Fin N) ℂ := Matrix.unitaryDFT1D N
  set P : Matrix (Fin N) (Fin N) ℂ := finsetIndicatorMatrix S
  obtain ⟨u, hu_norm, hBu_norm⟩ := exists_unit_vector_attaining_l2_opNorm (discreteCantorDFT M Ac k)
  rw [← discreteCantorNorm_def, hrk_eq] at hBu_norm
  have hP_sq : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖(P *ᵥ v) i‖ ^ 2 = ∑ i ∈ S, ‖v i‖ ^ 2 := fun v ↦ by
    have hterm : ∀ i : Fin N, ‖(P *ᵥ v) i‖ ^ 2 = if i ∈ S then ‖v i‖ ^ 2 else 0 := fun i ↦ by
      simp only [P, finsetIndicatorMatrix_def, Matrix.mulVec_diagonal]
      by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have hBu_sq : ∑ i ∈ S, ‖(F *ᵥ (P *ᵥ u.ofLp)) i‖ ^ 2 = 1 := by
    have h1 : ‖toCLM (discreteCantorDFT M Ac k) u‖ ^ 2 = 1 := by rw [hBu_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, discreteCantorDFT_def,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    change ∑ i : Fin N, ‖(P *ᵥ (F *ᵥ (P *ᵥ u.ofLp))) i‖ ^ 2 = 1 at h1
    rwa [hP_sq] at h1
  have hu_sq : ∑ l : Fin N, ‖u.ofLp l‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hu_norm]; norm_num
  have hplanch : ∑ i : Fin N, ‖(F *ᵥ (P *ᵥ u.ofLp)) i‖ ^ 2 = ∑ l ∈ S, ‖u.ofLp l‖ ^ 2 := by
    rw [Matrix.sum_norm_sq_unitaryDFT1D_mulVec, hP_sq]
  have hle1 : ∑ i ∈ S, ‖(F *ᵥ (P *ᵥ u.ofLp)) i‖ ^ 2 ≤ ∑ i : Fin N, ‖(F *ᵥ (P *ᵥ u.ofLp)) i‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hle2 : ∑ l ∈ S, ‖u.ofLp l‖ ^ 2 ≤ ∑ l : Fin N, ‖u.ofLp l‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hu_supp : ∀ l : Fin N, l ∉ S → u.ofLp l = 0 := fun l hl ↦ by
    have hcompl : ∑ r ∈ Sᶜ, ‖u.ofLp r‖ ^ 2 = 0 := by
      have := Finset.sum_add_sum_compl S (fun r : Fin N ↦ ‖u.ofLp r‖ ^ 2); linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hcompl l
        (Finset.mem_compl.mpr hl)))
  have hPu_eq : P *ᵥ u.ofLp = u.ofLp := by
    ext l; simp only [P, finsetIndicatorMatrix_def, Matrix.mulVec_diagonal]
    by_cases hl : l ∈ S <;> simp [hl, hu_supp]
  rw [hPu_eq] at hBu_sq hplanch
  have hFu_supp : ∀ j : Fin N, j ∉ S → (F *ᵥ u.ofLp) j = 0 := fun j hj ↦ by
    have hcompl : ∑ r ∈ Sᶜ, ‖(F *ᵥ u.ofLp) r‖ ^ 2 = 0 := by
      have hsplit := Finset.sum_add_sum_compl S (fun r : Fin N ↦ ‖(F *ᵥ u.ofLp) r‖ ^ 2)
      have hnn : 0 ≤ ∑ r ∈ Sᶜ, ‖(F *ᵥ u.ofLp) r‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hcompl j
        (Finset.mem_compl.mpr hj)))
  have hu_ne : ∃ l₀ : Fin N, u.ofLp l₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∑ l : Fin N, ‖u.ofLp l‖ ^ 2 = 0 := Finset.sum_eq_zero fun l _ ↦ by simp [hall l]
    linarith
  have hScard : S.card ≤ M ^ (k - 1) := by
    rw [show S.card = Ac.card ^ k from card_discreteCantorSet M Ac k]; exact hcard_le
  refine poly_degree_contradiction_of_support (M ^ (k - 1)) hNpos hu_ne hFu_supp
    ((c.val + 1) * M ^ (k - 1)) (fun l' hl' ↦ hu_supp _ fun hmem ↦ ?_) hScard
  have hdig := (mem_discreteCantorSet_iff (by omega) Ac k _).mp hmem ⟨k - 1, by omega⟩
  have hMkm1_pos : 0 < M ^ (k - 1) := pow_pos hMpos (k - 1)
  have hN_eq : N = M * M ^ (k - 1) := by simp only [N]; rw [← pow_succ', Nat.sub_add_cancel hk1]
  set r : ℕ := l'.val - (N - M ^ (k - 1))
  have hr_lt : r < M ^ (k - 1) := by omega
  have hadd_eq : l'.val + (c.val + 1) * M ^ (k - 1) = N + (c.val * M ^ (k - 1) + r) := by
    have : M ^ (k - 1) ≤ N := by rw [hN_eq]; exact Nat.le_mul_of_pos_left _ hMpos
    have : (c.val + 1) * M ^ (k - 1) = c.val * M ^ (k - 1) + M ^ (k - 1) := by ring
    omega
  have hrem_lt : c.val * M ^ (k - 1) + r < N := by
    rw [hN_eq]
    calc c.val * M ^ (k - 1) + r < c.val * M ^ (k - 1) + M ^ (k - 1) := by omega
      _ = (c.val + 1) * M ^ (k - 1) := by ring
      _ ≤ M * M ^ (k - 1) := Nat.mul_le_mul_right _ c.isLt
  have hshift_val : (cyclicShiftEquiv hNpos ((c.val + 1) * M ^ (k - 1)) l').val =
      c.val * M ^ (k - 1) + r := by
    change (l'.val + (c.val + 1) * M ^ (k - 1)) % N = _
    rw [hadd_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt]
  have htop : (cyclicShiftEquiv hNpos ((c.val + 1) * M ^ (k - 1)) l').val / M ^ (k - 1) % M =
      c.val := by
    rw [hshift_val, mul_comm c.val, Nat.mul_add_div hMkm1_pos, Nat.div_eq_of_lt hr_lt, add_zero,
      Nat.mod_eq_of_lt c.isLt]
  exact hc (by convert hdig using 1; exact Fin.ext htop.symm)

/-- **Dyatlov–Jin Discrete Cantor Fractal Uncertainty Principle**: for base `3 ≤ M` and proper
nontrivial alphabet `1 < Ac.card < M`, there exist `β > max 0 (1 / 2 - cantorDim M Ac.card)` and
`C > 0` such that `discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β)` for every `k : ℕ`. -/
theorem dyatlov_jin_discrete_cantor_fup {M : ℕ} {Ac : Finset (Fin M)}
    (hM : 3 ≤ M) (hA : 1 < Ac.card) (hAM : Ac.card < M) :
    ∃ β > max 0 (1 / 2 - cantorDim M Ac.card), ∃ C > 0, ∀ k : ℕ,
      discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β) := by
  have hscale : ∀ {m : ℕ} (hm : 1 ≤ m) {γ : ℝ}, 0 ≤ γ →
      discreteCantorNorm M Ac m < ((M ^ m : ℕ) : ℝ) ^ (-γ) →
      ∃ β > γ, ∃ C > 0, ∀ k : ℕ, discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β) := by
    intro m hm γ hγ hlt
    have hrm_pos : 0 < discreteCantorNorm M Ac m := discreteCantorNorm_pos (by omega) (by omega) m
    have hMm_pos : (0 : ℝ) < ((M ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < M) m
    have hlogMm : 0 < Real.log ((M ^ m : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast one_lt_pow₀ (by omega : 1 < M) (by omega))
    set β : ℝ := -Real.log (discreteCantorNorm M Ac m) / Real.log ((M ^ m : ℕ) : ℝ)
    have hβ_gt : γ < β := by
      have hlog : Real.log (discreteCantorNorm M Ac m) < (-γ) * Real.log ((M ^ m : ℕ) : ℝ) := by
        rw [← Real.log_rpow hMm_pos]; exact Real.log_lt_log hrm_pos hlt
      rw [lt_div_iff₀ hlogMm]; linarith
    have hrm_eq : discreteCantorNorm M Ac m = ((M ^ m : ℕ) : ℝ) ^ (-β) := by
      rw [Real.rpow_def_of_pos hMm_pos, show Real.log ((M ^ m : ℕ) : ℝ) * (-β) =
        Real.log (discreteCantorNorm M Ac m) by simp only [β]; field_simp [hlogMm.ne'],
        Real.exp_log hrm_pos]
    exact ⟨β, hβ_gt, discreteCantorNorm_le_const_mul_rpow_of_scale (by omega) hm Ac
      (hγ.trans hβ_gt.le) hrm_eq.le⟩
  by_cases hregime : 1 / 2 - cantorDim M Ac.card ≤ 0
  · obtain ⟨m, hm1, hrm_lt⟩ := exists_discreteCantorNorm_lt_one hM hAM
    rw [max_eq_left hregime]; exact hscale hm1 le_rfl (by simpa using hrm_lt)
  · push Not at hregime
    rw [max_eq_right hregime.le]
    exact hscale (by norm_num) hregime.le (discreteCantorNorm_two_lt_volume hM hA)

/-- Strict improvement of the asymptotic Dyatlov–Jin exponent over `max 0 (1 / 2 - δ)`. -/
theorem max_lt_asymptoticFUPExponent {M : ℕ} {Ac : Finset (Fin M)}
    (hM : 3 ≤ M) (hA : 1 < Ac.card) (hAM : Ac.card < M) :
    max 0 (1 / 2 - cantorDim M Ac.card) < asymptoticFUPExponent M Ac := by
  obtain ⟨β, hβ_gt, hC⟩ := dyatlov_jin_discrete_cantor_fup hM hA hAM
  exact hβ_gt.trans_le (le_asymptoticFUPExponent_of_exists_const (by omega)
    (Finset.card_pos.mp (by omega)) ((le_max_left 0 _).trans hβ_gt.le) hC)

end DyatlovJinTheorem2

/-! ### Concrete Level-1 Sharpness Witnesses -/

section SharpnessWitnesses

open scoped Matrix.Norms.L2Operator

private lemma discreteCantorNorm_one_eq_of_dvd {M : ℕ} (hM : 1 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) (hdvd : ∀ a ∈ Ac, ∀ b ∈ Ac, M ∣ a.val * b.val) :
    discreteCantorNorm M Ac 1 = (Ac.card : ℝ) / Real.sqrt (M : ℝ) := by
  have hMpos : 0 < M := by omega
  set S : Finset (Fin (M ^ 1)) := discreteCantorSet M Ac 1
  refine le_antisymm ?_ ?_
  · calc discreteCantorNorm M Ac 1
        ≤ Real.sqrt (((Ac.card ^ 1 : ℕ) : ℝ) ^ 2 / ((M ^ 1 : ℕ) : ℝ)) :=
          discreteCantorNorm_le_hs hM Ac 1
      _ = (Ac.card : ℝ) / Real.sqrt (M : ℝ) := by
          rw [pow_one, pow_one, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  · let u : EuclideanSpace ℂ (Fin (M ^ 1)) := WithLp.toLp 2 fun i ↦ if i ∈ S then (1 : ℂ) else 0
    have hu_pos : 0 < ‖u‖ := by
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < S.card by simp [S, hAc.card_pos])
      exact norm_pos_iff.mpr fun h0 ↦ by
        have := congrFun (congrArg WithLp.ofLp h0) j₀; simp [u, hj₀] at this
    have hBu : toCLM (discreteCantorDFT M Ac 1) u =
        (((Ac.card : ℝ) / Real.sqrt (M : ℝ) : ℝ) : ℂ) • u := by
      ext i; rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      by_cases hi : i ∈ S
      · have hconst : ∀ j ∈ S, discreteCantorDFT M Ac 1 i j = (Real.sqrt (M : ℝ) : ℂ)⁻¹ :=
          fun j hj ↦ by
            simp only [discreteCantorDFT_apply, show i ∈ discreteCantorSet M Ac 1 from hi,
              show j ∈ discreteCantorSet M Ac 1 from hj, and_self, ↓reduceIte,
              unitaryDFT1D_eq_dftPhase]
            obtain ⟨q, hq⟩ := hdvd ⟨i.val, by simpa using i.isLt⟩
              ((mem_discreteCantorSet_one_iff hM Ac i).mp hi)
              ⟨j.val, by simpa using j.isLt⟩
              ((mem_discreteCantorSet_one_iff hM Ac j).mp hj)
            have hcast : (i.val : ℤ) * j.val = (q : ℤ) * M := by
              have : i.val * j.val = q * M := by simpa [mul_comm] using hq
              exact_mod_cast this
            have hph : dftPhase (M ^ 1) ((i.val : ℤ) * j.val) = 1 := by
              rw [hcast, show dftPhase (M ^ 1) ((q : ℤ) * M) = dftPhase M ((q : ℤ) * M) by
                simp only [pow_one]]
              exact dftPhase_mul_self M hMpos q
            rw [hph, mul_one, pow_one]
        have hsum : (∑ j : Fin (M ^ 1), discreteCantorDFT M Ac 1 i j * u.ofLp j) =
            (((Ac.card : ℝ) / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
          have hterm : ∀ j : Fin (M ^ 1), discreteCantorDFT M Ac 1 i j * u.ofLp j =
              if j ∈ S then (Real.sqrt (M : ℝ) : ℂ)⁻¹ else 0 := fun j ↦ by
            by_cases hj : j ∈ S
            · simp only [u, hj, ↓reduceIte, mul_one]; exact hconst j hj
            · simp [u, hj]
          simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          rw [show S.card = Ac.card by simp [S], Complex.ofReal_div, div_eq_mul_inv,
            Complex.ofReal_natCast]
        simpa [u, hi] using hsum
      · have hsum : (∑ j : Fin (M ^ 1), discreteCantorDFT M Ac 1 i j * u.ofLp j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            simp only [discreteCantorDFT_apply, show i ∉ discreteCantorSet M Ac 1 from hi,
              false_and, ↓reduceIte, zero_mul]
        simpa [u, hi] using hsum
    have hle := (toCLM (discreteCantorDFT M Ac 1)).le_opNorm u
    rw [hBu, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
      Matrix.l2_opNorm_toEuclideanCLM, ← discreteCantorNorm_def] at hle
    exact le_of_mul_le_mul_right hle hu_pos

/-- Concrete witness `M = 4`, `Ac = {0, 2}`: the level-1 restricted DFT norm equals `1`. -/
theorem discreteCantorNorm_four_even_one :
    discreteCantorNorm 4 ({0, 2} : Finset (Fin 4)) 1 = 1 := by
  have h := discreteCantorNorm_one_eq_of_dvd (M := 4) (Ac := {0, 2})
    (by norm_num) ⟨0, by simp⟩ (by decide)
  have hsq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, show ({0, 2} : Finset (Fin 4)).card = 2 by decide, hsq]; norm_num

/-- Concrete witness `M = 4`, `Ac = {0, 2}`: the sharp FUP exponent vanishes (`β^s = 0`). -/
theorem sharpFUPExponent_four_even :
    sharpFUPExponent 4 ({0, 2} : Finset (Fin 4)) = 0 := by
  rw [sharpFUPExponent_eq_neg_log_div_log (by norm_num) ⟨0, by simp⟩,
    discreteCantorNorm_four_even_one]; simp

/-- Concrete witness `M = 9`, `Ac = {0, 3}`: the level-1 restricted DFT norm equals `2 / 3`,
saturating the Hilbert–Schmidt volume bound at scale `1`. -/
theorem discreteCantorNorm_nine_zero_three_one :
    discreteCantorNorm 9 ({0, 3} : Finset (Fin 9)) 1 = 2 / 3 := by
  have h := discreteCantorNorm_one_eq_of_dvd (M := 9) (Ac := {0, 3})
    (by norm_num) ⟨0, by simp⟩ (by decide)
  have hsq : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, show ({0, 3} : Finset (Fin 9)).card = 2 by decide, hsq]; norm_num

/-- Concrete witness `M = 9`, `Ac = {0, 3}`: the sharp FUP exponent equals the volume exponent
`1 / 2 - cantorDim 9 2`. -/
theorem sharpFUPExponent_nine_zero_three :
    sharpFUPExponent 9 ({0, 3} : Finset (Fin 9)) = 1 / 2 - cantorDim 9 2 := by
  rw [sharpFUPExponent_eq_neg_log_div_log (by norm_num) ⟨0, by simp⟩,
    discreteCantorNorm_nine_zero_three_one, cantorDim_def]
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log (3 : ℝ) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog3_ne : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.log_div (by norm_num) (by norm_num), Nat.cast_ofNat, Nat.cast_ofNat, hlog9]
  field_simp [hlog3_ne]; ring

end SharpnessWitnesses

end Fourier
