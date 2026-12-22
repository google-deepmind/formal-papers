module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.NumberField

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Matveev's Unified Lower Bound for Linear Forms in Principal Logarithms

This module registers Corollary 2.3 of E. M. Matveev (2000, *Izv. Math.* 64(6), 1217–1269) in its
canonical reduced-degree form for nonvanishing homogeneous $\mathbb{Z}$-linear forms
$\Lambda = \sum_{i=1}^n b_i \log \sigma(\alpha_i)$ in principal complex logarithms of nonzero
elements of any number field $L$ under a complex embedding $\sigma : L \hookrightarrow \mathbb{C}$,
parameterized by the embedding reality index $\varkappa(\sigma) =
\dim_{\mathbb{R}} \mathbb{R}[\sigma(L)] \in \{1, 2\}$, reduced degree
$D_{\mathrm{red}}(\sigma) = [L : \mathbb{Q}] / \varkappa(\sigma) \ge 1$, and logarithmic reality
rank $\chi = \dim_{\mathbb{R}} \mathbb{R}[\log \sigma(\alpha_1), \dots,
\log \sigma(\alpha_n)] \in \{1, 2\}$.

Alongside the single canonical `megatheorem`
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log`, we develop the reduced-degree and
full-degree constant API, prove the exact rank-$1$ ($n = 1$) inequality and a unit-circle
transcendental sharpness obstruction under standard Lean axioms, and deduce both the full-degree
bound `PaperLib.NumberField.matveev_linearForm_log` and the positive-real ($\chi = 1$)
multiplicative corollary `PaperLib.NumberField.realMatveev_linearForm_log` of
Bugeaud–Mignotte–Siksek (2006, Theorem 9.4)
as `@[megatheorem_corollary]` theorems. (In
`PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz`, the Baker–Wüstholz (1993)
quantitative theorem is likewise deduced as a `@[megatheorem_corollary]`.)

## Main declarations

- `PaperLib.NumberField.matveevRealityIndex`, `PaperLib.NumberField.matveevAdditiveConst`,
  `PaperLib.NumberField.matveevAdditiveLowerBoundRHS`: intrinsic reality rank $\chi \in \{1, 2\}$,
  full-degree Matveev additive constant $\chi^{-1} (e n / 2)^\chi 30^{n+3} n^{3.5} D^2 \log(e D)$,
  and additive lower-bound magnitude under standard Lean axioms.
- `PaperLib.NumberField.matveevEmbeddingIndex`, `PaperLib.NumberField.matveevReducedDegree`,
  `PaperLib.NumberField.matveevReducedAdditiveConst`,
  `PaperLib.NumberField.matveevReducedAdditiveLowerBoundRHS`: embedding reality index
  $\varkappa(\sigma) \in \{1, 2\}$, reduced degree
  $D_{\mathrm{red}}(\sigma) = [L : \mathbb{Q}] / \varkappa(\sigma)$, and reduced-degree Matveev
  constants with monotonicity in $D \ge 1$.
- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log_rank_one`,
  `PaperLib.NumberField.matveev_linearForm_log_rank_one`,
  `PaperLib.NumberField.exists_not_matveevAdditiveLowerBound`: unconditional rank-$1$ base cases
  and unit-circle transcendental sharpness counterexample under standard Lean axioms.
- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`: canonical `megatheorem` stating
  Matveev's (2000, Corollary 2.3) reduced-degree unified $\chi \in \{1, 2\}$ lower bound for
  additive linear forms in principal logarithms.
- `PaperLib.NumberField.matveev_linearForm_log`: `@[megatheorem_corollary]` full-degree
  specialization of `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`.
- `PaperLib.NumberField.realMatveev_linearForm_log`: `@[megatheorem_corollary]` proof of the
  positive-real ($\chi = 1$) multiplicative bound of Bugeaud–Mignotte–Siksek (2006, Theorem 9.4)
  over any number field $L$ and embedding $\sigma : L \to+* \mathbb{C}$.
- `PaperLib.NumberField.matveev_bakerWustholzShape_linearForm_log`: `@[megatheorem_corollary]`
  Baker–Wüstholz–shape lower bound for $n \ge 2$ deduced from Matveev's reduced-degree theorem.

## References

- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers. II*, Izvestiya: Mathematics **64** (2000), no. 6, 1217–1269, Corollary 2.3
  (p. 1221). DOI: `10.1070/IM2000v064n06ABEH000314`, MR1817252, Zbl 1013.11043.
- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers*, Izvestiya: Mathematics **62** (1998), no. 4, 723–772.
  DOI: `10.1070/IM1998v062n04ABEH000190`, MR1658143, Zbl 0928.11033.
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups: Transcendence Properties
  of the Exponential Function in Several Variables*, Grundlehren der mathematischen Wissenschaften
  **326**, Springer, Berlin, 2000, Chapter 9 (p. 285). ISBN `978-3-540-66785-8`,
  DOI: `10.1007/978-3-662-11569-5`, MR1756786, Zbl 0944.11024.
- Y. Bugeaud, M. Mignotte, and S. Siksek, *Classical and modular approaches to exponential
  Diophantine equations I. Fibonacci and Lucas perfect powers*, Annals of Mathematics **163**
  (2006), no. 3, 969–1018, Theorem 9.4 (p. 990). DOI: `10.4007/annals.2006.163.969`, MR2215137,
  Zbl 1113.11021.
* Bibhu Prasad Tripathy, Bijan Kumar Patel, *Common terms of generalized Pell and Narayana's
  cows sequences*, arXiv:2307.03919 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberField

open _root_.NumberField

/-! ### Intrinsic Logarithmic Reality Rank and Additive Matveev Constants -/

/-- Intrinsic logarithmic reality rank
$\chi(\sigma, \alpha) = \dim_{\mathbb{R}} \mathbb{R}[\log \sigma(\alpha_1), \dots,
\log \sigma(\alpha_n)] \in \{1, 2\}$ of a tuple of algebraic bases under
$\sigma : L \to+* \mathbb{C}$, equal to $1$ when every principal logarithm
$\log \sigma(\alpha_i)$ is real and $2$ otherwise. -/
noncomputable def matveevRealityIndex {L : Type*} [Ring L]
    {n : ℕ} (σ : L →+* ℂ) (α : Fin n → L) : ℕ :=
  Module.finrank ℝ (Algebra.adjoin ℝ (Set.range fun i : Fin n ↦ Complex.log (σ (α i))))

/-- Defining formula for `PaperLib.NumberField.matveevRealityIndex`. -/
theorem matveevRealityIndex_def {L : Type*} [Ring L]
    {n : ℕ} (σ : L →+* ℂ) (α : Fin n → L) :
    matveevRealityIndex σ α =
      Module.finrank ℝ (Algebra.adjoin ℝ (Set.range fun i : Fin n ↦ Complex.log (σ (α i)))) :=
  (rfl)

/-- The logarithmic reality rank `PaperLib.NumberField.matveevRealityIndex` is always at least
`1`. -/
theorem one_le_matveevRealityIndex {L : Type*} [Ring L]
    {n : ℕ} (σ : L →+* ℂ) (α : Fin n → L) :
    1 ≤ matveevRealityIndex σ α :=
  Module.finrank_pos

/-- The logarithmic reality rank `PaperLib.NumberField.matveevRealityIndex` is always at most
`2`. -/
theorem matveevRealityIndex_le_two {L : Type*} [Ring L]
    {n : ℕ} (σ : L →+* ℂ) (α : Fin n → L) :
    matveevRealityIndex σ α ≤ 2 := by
  rw [matveevRealityIndex_def]
  exact (Submodule.finrank_le
    (Algebra.adjoin ℝ (Set.range fun i : Fin n ↦ Complex.log (σ (α i)))).toSubmodule).trans_eq
    Complex.finrank_real_complex

/-- When every principal logarithm $\log \sigma(\alpha_i)$ has zero imaginary part,
`PaperLib.NumberField.matveevRealityIndex σ α` equals `1`. -/
theorem matveevRealityIndex_eq_one_of_im_eq_zero {L : Type*} [Ring L]
    {n : ℕ} (σ : L →+* ℂ) (α : Fin n → L)
    (him : ∀ i : Fin n, (Complex.log (σ (α i))).im = 0) :
    matveevRealityIndex σ α = 1 := by
  rw [matveevRealityIndex_def]
  have hS_bot : Algebra.adjoin ℝ (Set.range fun i : Fin n ↦ Complex.log (σ (α i))) = ⊥ := by
    rw [eq_bot_iff, Algebra.adjoin_le_iff]
    rintro z ⟨i, rfl⟩
    refine SetLike.mem_coe.mpr (Algebra.mem_bot.mpr ⟨(Complex.log (σ (α i))).re, ?_⟩)
    apply Complex.ext <;> simp [him i]
  rw [hS_bot]
  have hinj : Function.Injective (Algebra.ofId ℝ (⊥ : Subalgebra ℝ ℂ)).toLinearMap :=
    RingHom.injective (Algebra.ofId ℝ (⊥ : Subalgebra ℝ ℂ)).toRingHom
  have hsurj : Function.Surjective (Algebra.ofId ℝ (⊥ : Subalgebra ℝ ℂ)).toLinearMap := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hz
    exact ⟨r, Subtype.ext rfl⟩
  rw [← (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]

/-- When at least one principal logarithm $\log \sigma(\alpha_i)$ has nonzero imaginary part,
`PaperLib.NumberField.matveevRealityIndex σ α` equals `2`. -/
theorem matveevRealityIndex_eq_two_of_im_ne_zero {L : Type*} [Ring L]
    {n : ℕ} (σ : L →+* ℂ) (α : Fin n → L)
    (him : ∃ i : Fin n, (Complex.log (σ (α i))).im ≠ 0) :
    matveevRealityIndex σ α = 2 := by
  rw [matveevRealityIndex_def]
  obtain ⟨i₀, hi₀⟩ := him
  set S : Subalgebra ℝ ℂ := Algebra.adjoin ℝ (Set.range fun i : Fin n ↦ Complex.log (σ (α i)))
  set w : ℂ := Complex.log (σ (α i₀))
  have hw_mem : w ∈ S := Algebra.subset_adjoin ⟨i₀, rfl⟩
  have hre_mem : (w.re : ℂ) ∈ S := S.algebraMap_mem w.re
  have himI_eq : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have himI_mem : (w.im : ℂ) * Complex.I ∈ S := himI_eq ▸ S.sub_mem hw_mem hre_mem
  have hinv_mem : ((w.im⁻¹ : ℝ) : ℂ) ∈ S := S.algebraMap_mem (w.im)⁻¹
  have hI_mem : Complex.I ∈ S := by
    have hmul := S.mul_mem hinv_mem himI_mem
    have hcancel : ((w.im⁻¹ : ℝ) : ℂ) * ((w.im : ℂ) * Complex.I) = Complex.I := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hi₀, Complex.ofReal_one, one_mul]
    exact hcancel ▸ hmul
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [← Complex.re_add_im z]
    exact S.add_mem (S.algebraMap_mem z.re) (S.mul_mem (S.algebraMap_mem z.im) hI_mem)
  rw [hS_top]
  exact (Subalgebra.topEquiv (R := ℝ) (A := ℂ)).toLinearEquiv.finrank_eq.trans
    Complex.finrank_real_complex

/-- Matveev's (2000, Corollary 2.3) unified additive structural constant
$C_{\mathrm{Mat}}(n, \chi, D) = \chi^{-1} (e n / 2)^\chi 30^{n+3} n^{3.5} D^2 \log(e D)$. -/
noncomputable def matveevAdditiveConst (n χ D : ℕ) : ℝ :=
  (χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ * 30 ^ (n + 3) *
    (n : ℝ) ^ (3.5 : ℝ) * (D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))

/-- Defining formula for `PaperLib.NumberField.matveevAdditiveConst`. -/
theorem matveevAdditiveConst_def (n χ D : ℕ) :
    matveevAdditiveConst n χ D =
      (χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ * 30 ^ (n + 3) *
        (n : ℝ) ^ (3.5 : ℝ) * (D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)) :=
  (rfl)

/-- At degree $D = 0$, `PaperLib.NumberField.matveevAdditiveConst n χ 0` vanishes. -/
@[simp, grind =]
theorem matveevAdditiveConst_zero_degree (n χ : ℕ) : matveevAdditiveConst n χ 0 = 0 := by
  simp [matveevAdditiveConst_def]

/-- Strict positivity of `PaperLib.NumberField.matveevAdditiveConst` for $1 \le n$,
$1 \le \chi$, and $1 \le D$. -/
theorem matveevAdditiveConst_pos {n χ D : ℕ} (hn : 1 ≤ n) (hχ : 1 ≤ χ) (hD : 1 ≤ D) :
    0 < matveevAdditiveConst n χ D := by
  rw [matveevAdditiveConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hlog : 0 < Real.log (Real.exp 1 * (D : ℝ)) :=
    Real.log_pos (by nlinarith [Real.exp_one_gt_d9])
  positivity

/-- Matveev's (2000, Corollary 2.3) unified additive lower-bound magnitude
$M_{\mathrm{Mat}}(n, \chi, D, B, A) = C_{\mathrm{Mat}}(n, \chi, D) \log(e B) \prod_{i=1}^n A_i$. -/
noncomputable def matveevAdditiveLowerBoundRHS (n χ D : ℕ) (B : ℝ) (A : Fin n → ℝ) : ℝ :=
  matveevAdditiveConst n χ D * Real.log (Real.exp 1 * B) * ∏ i, A i

/-- Defining formula for `PaperLib.NumberField.matveevAdditiveLowerBoundRHS`. -/
theorem matveevAdditiveLowerBoundRHS_def (n χ D : ℕ) (B : ℝ) (A : Fin n → ℝ) :
    matveevAdditiveLowerBoundRHS n χ D B A =
      matveevAdditiveConst n χ D * Real.log (Real.exp 1 * B) * ∏ i, A i :=
  (rfl)

/-- At degree $D = 0$, `PaperLib.NumberField.matveevAdditiveLowerBoundRHS n χ 0 B A` vanishes. -/
@[simp, grind =]
theorem matveevAdditiveLowerBoundRHS_zero_degree (n χ : ℕ) (B : ℝ) (A : Fin n → ℝ) :
    matveevAdditiveLowerBoundRHS n χ 0 B A = 0 := by
  simp [matveevAdditiveLowerBoundRHS_def]

/-- Strict positivity of `PaperLib.NumberField.matveevAdditiveLowerBoundRHS` for $1 \le n$,
$1 \le \chi$, $1 \le D$, $1 \le B$, and $A_i > 0$. -/
theorem matveevAdditiveLowerBoundRHS_pos {n χ D : ℕ} (hn : 1 ≤ n) (hχ : 1 ≤ χ) (hD : 1 ≤ D)
    {B : ℝ} (hB : 1 ≤ B) {A : Fin n → ℝ} (hA : ∀ i, 0 < A i) :
    0 < matveevAdditiveLowerBoundRHS n χ D B A := by
  rw [matveevAdditiveLowerBoundRHS_def]
  have hc := matveevAdditiveConst_pos hn hχ hD
  have hlogB : 0 < Real.log (Real.exp 1 * B) :=
    Real.log_pos (by nlinarith [Real.exp_one_gt_d9])
  have hprod : 0 < ∏ i : Fin n, A i := Finset.prod_pos fun i _ ↦ hA i
  positivity

/-! ### Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

private lemma log_two_lt_one_matveev : Real.log 2 < 1 := by
  have hhalf3 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf3 2
  rw [← Real.exp_natCast_mul] at hsq
  have h2e : (2 : ℝ) < Real.exp 1 := by norm_num at hsq; linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two h2e
    _ = 1 := Real.log_exp 1

/-- **Exact rank-one ($n = 1$) additive Matveev bound (under standard Lean axioms)**: over every
number field `L`, every complex embedding `σ : L →+* ℂ`, every nonzero `α : Fin 1 → L`, and every
`b : Fin 1 → ℤ` with `(∑ i, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0`, Matveev's unified additive
lower bound holds unconditionally. -/
theorem matveev_linearForm_log_rank_one
    {L : Type*} [Field L] [NumberField L] (σ : L →+* ℂ)
    (α : Fin 1 → L) (b : Fin 1 → ℤ) (B : ℝ) (A : Fin 1 → ℝ)
    (hα : ∀ i : Fin 1, α i ≠ 0)
    (hΛ : (∑ i : Fin 1, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0)
    (hB : ∀ i : Fin 1, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin 1,
      max ((Module.finrank ℚ L : ℝ) * absLogHeight₁ (α i))
        (max ‖Complex.log (σ (α i))‖ 0.16) ≤ A i) :
    -matveevAdditiveLowerBoundRHS 1 (matveevRealityIndex σ α)
        (Module.finrank ℚ L) B A <
      Real.log ‖∑ i : Fin 1, (b i : ℂ) * Complex.log (σ (α i))‖ := by
  set D : ℕ := Module.finrank ℚ L
  set χ : ℕ := matveevRealityIndex σ α
  have hD : 1 ≤ D := Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hχ1 : 1 ≤ χ := one_le_matveevRealityIndex σ α
  have hχ2 : χ ≤ 2 := matveevRealityIndex_le_two σ α
  rw [Fin.sum_univ_one] at hΛ ⊢
  have hb0 : b 0 ≠ 0 := fun h0 ↦ hΛ (by simp [h0])
  have hlog_ne : Complex.log (σ (α 0)) ≠ 0 := fun h0 ↦ hΛ (by simp [h0])
  have hb0_ge1 : (1 : ℝ) ≤ |(b 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hb0
  have h1B : (1 : ℝ) ≤ B := hb0_ge1.trans (hB 0)
  have hA_ht : (D : ℝ) * absLogHeight₁ (α 0) ≤ A 0 := (le_max_left _ _).trans (hA 0)
  have hA16 : (0.16 : ℝ) ≤ A 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 0)
  have hnorm_ge : ‖Complex.log (σ (α 0))‖ ≤ ‖(b 0 : ℂ) * Complex.log (σ (α 0))‖ := by
    rw [norm_mul, Complex.norm_intCast]
    calc ‖Complex.log (σ (α 0))‖ = 1 * ‖Complex.log (σ (α 0))‖ := (one_mul _).symm
      _ ≤ |(b 0 : ℝ)| * ‖Complex.log (σ (α 0))‖ :=
          mul_le_mul_of_nonneg_right hb0_ge1 (norm_nonneg _)
  have hχ_pref : (1 / 2 : ℝ) ≤ (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 * ((1 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_one, mul_one]
      linarith [Real.exp_one_gt_d9]
    have hpow_ge1 : (1 : ℝ) ≤ (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ := one_le_pow₀ hexp_ge1
    have hinv_ge : (1 / 2 : ℝ) ≤ (χ : ℝ)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Nat.cast_pos.mpr hχ1) (by exact_mod_cast hχ2)
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ :=
          mul_le_mul hinv_ge hpow_ge1 zero_le_one (by positivity)
  have hrhs_gt : A 0 + (D : ℝ) + 1 < matveevAdditiveLowerBoundRHS 1 χ D B A := by
    rw [matveevAdditiveLowerBoundRHS_def, matveevAdditiveConst_def, Fin.prod_univ_one]
    have hlogD : 1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * (D : ℝ)) :=
            Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_gt_d9])
    have hlogB : 1 ≤ Real.log (Real.exp 1 * B) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * B) :=
            Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_gt_d9])
    have h1rpow : ((1 : ℕ) : ℝ) ^ (3.5 : ℝ) = 1 := by rw [Nat.cast_one, Real.one_rpow]
    rw [h1rpow, mul_one]
    have hD2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have hc1 : (1 / 2 : ℝ) * 30 ^ (1 + 3) * (D : ℝ) ^ 2 ≤
        (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ * 30 ^ (1 + 3) * (D : ℝ) ^ 2 := by
      gcongr
    have hc2 : (1 / 2 : ℝ) * 30 ^ (1 + 3) * (D : ℝ) ^ 2 * 1 * 1 * A 0 ≤
        (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ * 30 ^ (1 + 3) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) * Real.log (Real.exp 1 * B) * A 0 := by
      refine mul_le_mul ?_ le_rfl (by positivity) (by positivity)
      refine mul_le_mul ?_ hlogB zero_le_one (by positivity)
      exact mul_le_mul hc1 hlogD zero_le_one (by positivity)
    nlinarith
  rcases le_or_gt (1 / 2 : ℝ) ‖Complex.log (σ (α 0))‖ with hbig | hsmall
  · have hlog_ge : -Real.log 2 ≤ Real.log ‖(b 0 : ℂ) * Complex.log (σ (α 0))‖ := by
      have h1 := Real.log_le_log (by norm_num) (hbig.trans hnorm_ge)
      rwa [one_div, Real.log_inv] at h1
    linarith [log_two_lt_one_matveev]
  · set w : ℂ := Complex.log (σ (α 0))
    have hα0_ne1 : α 0 - 1 ≠ 0 := by
      rw [sub_ne_zero]
      intro h1
      apply hlog_ne
      dsimp only [w]
      rw [h1, map_one, Complex.log_one]
    let v : InfinitePlace L := InfinitePlace.mk σ
    have hv : v (α 0 - 1) = ‖σ (α 0 - 1)‖ := rfl
    have hfund : (Height.mulHeight₁ (α 0 - 1))⁻¹ ≤ ‖σ (α 0 - 1)‖ := by
      rw [← hv]
      exact (v.inv_mulHeight₁_le_min_one_apply hα0_ne1).trans (min_le_right _ _)
    have hlog_inv : -Height.logHeight₁ (α 0 - 1) ≤ Real.log ‖σ (α 0 - 1)‖ := by
      have h1 := Real.log_le_log (inv_pos.mpr (Height.mulHeight₁_pos (α 0 - 1))) hfund
      rwa [Real.log_inv, ← Height.logHeight₁_eq_log_mulHeight₁] at h1
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := L)).ne'
    have hht_sub : Height.logHeight₁ (α 0 - 1) ≤ (D : ℝ) * (absLogHeight₁ (α 0) + Real.log 2) := by
      calc Height.logHeight₁ (α 0 - 1)
          ≤ Height.totalWeight L * Real.log 2 + Height.logHeight₁ (α 0) +
              Height.logHeight₁ (1 : L) :=
            Height.logHeight₁_sub_le _ _
        _ = (D : ℝ) * Real.log 2 + (D : ℝ) * absLogHeight₁ (α 0) := by
            rw [totalWeight_eq_finrank L, Height.logHeight₁_one, add_zero, absLogHeight₁_eq_div]
            change (D : ℝ) * Real.log 2 + Height.logHeight₁ (α 0) =
              (D : ℝ) * Real.log 2 + (D : ℝ) * (Height.logHeight₁ (α 0) / (D : ℝ))
            rw [mul_div_cancel₀ _ hD0]
        _ = (D : ℝ) * (absLogHeight₁ (α 0) + Real.log 2) := by ring
    have hexp_w : Complex.exp w = σ (α 0) := Complex.exp_log ((map_ne_zero σ).mpr (hα 0))
    have hexp_le : ‖σ (α 0 - 1)‖ ≤ 2 * ‖w‖ := by
      rw [map_sub, map_one, ← hexp_w]
      exact Complex.norm_exp_sub_one_le (by linarith)
    have hσ_pos : 0 < ‖σ (α 0 - 1)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hα0_ne1)
    have hlog_step : Real.log ‖σ (α 0 - 1)‖ ≤ Real.log 2 + Real.log ‖w‖ := by
      calc Real.log ‖σ (α 0 - 1)‖
          ≤ Real.log (2 * ‖w‖) := Real.log_le_log hσ_pos hexp_le
        _ = Real.log 2 + Real.log ‖w‖ :=
            Real.log_mul two_ne_zero (norm_pos_iff.mpr hlog_ne).ne'
    have hlog_norm : Real.log ‖w‖ ≤ Real.log ‖(b 0 : ℂ) * w‖ :=
      Real.log_le_log (norm_pos_iff.mpr hlog_ne) hnorm_ge
    have hD_log2 : (D : ℝ) * Real.log 2 < (D : ℝ) := by
      have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
      nlinarith [log_two_lt_one_matveev]
    linarith [log_two_lt_one_matveev]

/-- **Sharpness counterexample (under standard Lean axioms) for Matveev's additive bound**:
algebraicity of $\alpha_1, \dots, \alpha_n$ cannot be dropped, witnessed on the unit circle by
$z_1 = e^i, z_2 = e^{i(1 + \delta)}$ with $b = (1, -1)$ at $D = 1$, $B = 1$, and $A = (2, 2)$. -/
theorem exists_not_matveevAdditiveLowerBound :
    ∃ (z : Fin 2 → ℂ) (b : Fin 2 → ℤ),
      (∀ i, z i ≠ 0) ∧ z 0 ≠ z 1 ∧ (∀ i, b i ≠ 0) ∧
      (∑ i, (b i : ℂ) * Complex.log (z i)) ≠ 0 ∧
      (∀ i, |(b i : ℝ)| ≤ 1) ∧ (∀ i, max ‖Complex.log (z i)‖ 0.16 ≤ 2) ∧
      ∀ χ ∈ ({1, 2} : Set ℕ),
        ¬ -matveevAdditiveLowerBoundRHS 2 χ 1 1 ![2, 2] <
          Real.log ‖∑ i, (b i : ℂ) * Complex.log (z i)‖ := by
  set M : ℝ := max (matveevAdditiveLowerBoundRHS 2 1 1 1 ![2, 2])
    (max (matveevAdditiveLowerBoundRHS 2 2 1 1 ![2, 2]) 0)
  set δ : ℝ := Real.exp (-(M + 1))
  have hM_nn : 0 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt_one : δ < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hδ_lt_pi : 1 + δ ≤ Real.pi := by linarith [Real.pi_gt_three]
  let z : Fin 2 → ℂ := ![Complex.exp Complex.I, Complex.exp (((1 + δ : ℝ) : ℂ) * Complex.I)]
  let b : Fin 2 → ℤ := ![1, -1]
  have hlog0 : Complex.log (z 0) = Complex.I :=
    Complex.log_exp (by simp; linarith [Real.pi_gt_three]) (by simp; linarith [Real.pi_gt_three])
  have hlog1 : Complex.log (z 1) = ((1 + δ : ℝ) : ℂ) * Complex.I :=
    Complex.log_exp
      (by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero]
        linarith [Real.pi_pos])
      (by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero]
        exact hδ_lt_pi)
  have hsum : (∑ i, (b i : ℂ) * Complex.log (z i)) = -((δ : ℂ) * Complex.I) := by
    rw [Fin.sum_univ_two]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hlog0, hlog1, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    push_cast
    ring
  have hnorm_sum : ‖∑ i, (b i : ℂ) * Complex.log (z i)‖ = δ := by
    rw [hsum, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos,
      Complex.norm_I, mul_one]
  refine ⟨z, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> exact Complex.exp_ne_zero _
  · intro h01
    have hlog := congrArg Complex.im (congrArg Complex.log h01)
    rw [hlog0, hlog1] at hlog
    simp only [Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero] at hlog
    linarith
  · intro i; fin_cases i <;> decide
  · rw [← norm_pos_iff, hnorm_sum]
    exact hδ_pos
  · intro i; fin_cases i <;> norm_num [b]
  · intro i
    fin_cases i
    · change max ‖Complex.log (z 0)‖ 0.16 ≤ 2
      rw [hlog0, Complex.norm_I]
      norm_num
    · change max ‖Complex.log (z 1)‖ 0.16 ≤ 2
      rw [hlog1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        Complex.norm_I, mul_one]
      exact max_le (by linarith) (by norm_num)
  · intro χ hχ
    rw [not_lt, hnorm_sum, Real.log_exp]
    rcases hχ with rfl | hχ2
    · have : matveevAdditiveLowerBoundRHS 2 1 1 1 ![2, 2] ≤ M := le_max_left _ _
      linarith
    · rw [Set.mem_singleton_iff] at hχ2
      subst hχ2
      have : matveevAdditiveLowerBoundRHS 2 2 1 1 ![2, 2] ≤ M :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith

/-! ### Reduced-Degree Matveev API and Canonical Megatheorem (Matveev 2000, Corollary 2.3) -/

/-- Embedding reality index $\varkappa(\sigma) = \dim_{\mathbb{R}} \mathbb{R}[\sigma(L)] \in
\{1, 2\}$ of a ring homomorphism $\sigma : L \to \mathbb{C}$, equal to `1` when
$\sigma(L) \subseteq \mathbb{R}$ and `2` otherwise. -/
noncomputable def matveevEmbeddingIndex {L : Type*} [Ring L] (σ : L →+* ℂ) : ℕ :=
  Module.finrank ℝ (Algebra.adjoin ℝ (Set.range σ))

/-- Defining formula for `PaperLib.NumberField.matveevEmbeddingIndex`. -/
theorem matveevEmbeddingIndex_def {L : Type*} [Ring L] (σ : L →+* ℂ) :
    matveevEmbeddingIndex σ = Module.finrank ℝ (Algebra.adjoin ℝ (Set.range σ)) :=
  (rfl)

/-- The embedding reality index `PaperLib.NumberField.matveevEmbeddingIndex` is at least `1`. -/
theorem one_le_matveevEmbeddingIndex {L : Type*} [Ring L] (σ : L →+* ℂ) :
    1 ≤ matveevEmbeddingIndex σ :=
  Module.finrank_pos

/-- The embedding reality index `PaperLib.NumberField.matveevEmbeddingIndex` is at most `2`. -/
theorem matveevEmbeddingIndex_le_two {L : Type*} [Ring L] (σ : L →+* ℂ) :
    matveevEmbeddingIndex σ ≤ 2 := by
  rw [matveevEmbeddingIndex_def]
  exact (Submodule.finrank_le
    (Algebra.adjoin ℝ (Set.range σ)).toSubmodule).trans_eq Complex.finrank_real_complex

/-- When $\sigma(L) \subseteq \mathbb{R}$, `PaperLib.NumberField.matveevEmbeddingIndex σ = 1`. -/
theorem matveevEmbeddingIndex_eq_one_of_im_eq_zero {L : Type*} [Ring L] (σ : L →+* ℂ)
    (him : ∀ x : L, (σ x).im = 0) :
    matveevEmbeddingIndex σ = 1 := by
  rw [matveevEmbeddingIndex_def]
  have hS_bot : Algebra.adjoin ℝ (Set.range σ) = ⊥ := by
    rw [eq_bot_iff, Algebra.adjoin_le_iff]
    rintro z ⟨x, rfl⟩
    refine SetLike.mem_coe.mpr (Algebra.mem_bot.mpr ⟨(σ x).re, ?_⟩)
    apply Complex.ext <;> simp [him x]
  rw [hS_bot]
  have hinj : Function.Injective (Algebra.ofId ℝ (⊥ : Subalgebra ℝ ℂ)).toLinearMap :=
    RingHom.injective (Algebra.ofId ℝ (⊥ : Subalgebra ℝ ℂ)).toRingHom
  have hsurj : Function.Surjective (Algebra.ofId ℝ (⊥ : Subalgebra ℝ ℂ)).toLinearMap := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hz
    exact ⟨r, Subtype.ext rfl⟩
  rw [← (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]

/-- When $\sigma(L) \not\subseteq \mathbb{R}$,
`PaperLib.NumberField.matveevEmbeddingIndex σ = 2`. -/
theorem matveevEmbeddingIndex_eq_two_of_im_ne_zero {L : Type*} [Ring L] (σ : L →+* ℂ)
    (him : ∃ x : L, (σ x).im ≠ 0) :
    matveevEmbeddingIndex σ = 2 := by
  rw [matveevEmbeddingIndex_def]
  obtain ⟨x₀, hx₀⟩ := him
  set S : Subalgebra ℝ ℂ := Algebra.adjoin ℝ (Set.range σ)
  set w : ℂ := σ x₀
  have hw_mem : w ∈ S := Algebra.subset_adjoin ⟨x₀, rfl⟩
  have hre_mem : (w.re : ℂ) ∈ S := S.algebraMap_mem w.re
  have himI_eq : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have himI_mem : (w.im : ℂ) * Complex.I ∈ S := himI_eq ▸ S.sub_mem hw_mem hre_mem
  have hinv_mem : ((w.im⁻¹ : ℝ) : ℂ) ∈ S := S.algebraMap_mem (w.im)⁻¹
  have hI_mem : Complex.I ∈ S := by
    have hmul := S.mul_mem hinv_mem himI_mem
    have hcancel : ((w.im⁻¹ : ℝ) : ℂ) * ((w.im : ℂ) * Complex.I) = Complex.I := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hx₀, Complex.ofReal_one, one_mul]
    exact hcancel ▸ hmul
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [← Complex.re_add_im z]
    exact S.add_mem (S.algebraMap_mem z.re) (S.mul_mem (S.algebraMap_mem z.im) hI_mem)
  rw [hS_top]
  exact (Subalgebra.topEquiv (R := ℝ) (A := ℂ)).toLinearEquiv.finrank_eq.trans
    Complex.finrank_real_complex

/-- Reduced degree $D_{\mathrm{red}}(\sigma) = [L : \mathbb{Q}] / \varkappa(\sigma)$ of a number
field $L$ under a complex embedding $\sigma : L \hookrightarrow \mathbb{C}$, equal to
$[L : \mathbb{Q}]$ when $\sigma(L) \subseteq \mathbb{R}$ and $[L : \mathbb{Q}] / 2$ otherwise. -/
noncomputable def matveevReducedDegree {L : Type*} [Field L] [_root_.NumberField L]
    (σ : L →+* ℂ) : ℝ :=
  (Module.finrank ℚ L : ℝ) / (matveevEmbeddingIndex σ : ℝ)

/-- Defining formula for `PaperLib.NumberField.matveevReducedDegree`. -/
theorem matveevReducedDegree_def {L : Type*} [Field L] [_root_.NumberField L] (σ : L →+* ℂ) :
    matveevReducedDegree σ = (Module.finrank ℚ L : ℝ) / (matveevEmbeddingIndex σ : ℝ) :=
  (rfl)

/-- For every number field `L` and complex embedding `σ : L →+* ℂ`, the reduced degree satisfies
`1 ≤ matveevReducedDegree σ`. -/
theorem one_le_matveevReducedDegree {L : Type*} [Field L] [_root_.NumberField L] (σ : L →+* ℂ) :
    1 ≤ matveevReducedDegree σ := by
  rw [matveevReducedDegree_def]
  by_cases him : ∀ x : L, (σ x).im = 0
  · rw [matveevEmbeddingIndex_eq_one_of_im_eq_zero σ him, Nat.cast_one, div_one]
    exact Nat.one_le_cast.mpr Module.finrank_pos
  · push Not at him
    obtain ⟨x₀, hx₀⟩ := him
    have hidx : matveevEmbeddingIndex σ = 2 :=
      matveevEmbeddingIndex_eq_two_of_im_ne_zero σ ⟨x₀, hx₀⟩
    have hdeg2 : 2 ≤ Module.finrank ℚ L := by
      by_contra hlt
      have hdeg1 : Module.finrank ℚ L = 1 := by
        have := Module.finrank_pos (R := ℚ) (M := L)
        omega
      have hsurj : Function.Surjective (algebraMap ℚ L) := by
        have hlin : Function.Injective (Algebra.linearMap ℚ L) := (algebraMap ℚ L).injective
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_self, hdeg1])).mp hlin
      obtain ⟨q, hq⟩ := hsurj x₀
      apply hx₀
      rw [← hq, eq_ratCast, map_ratCast]
      simp
    have hcast2 : (2 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by exact_mod_cast hdeg2
    rw [hidx, Nat.cast_ofNat]
    linarith

/-- The reduced degree never exceeds the full degree `[L : ℚ]`. -/
theorem matveevReducedDegree_le_finrank {L : Type*} [Field L] [_root_.NumberField L]
    (σ : L →+* ℂ) :
    matveevReducedDegree σ ≤ (Module.finrank ℚ L : ℝ) := by
  rw [matveevReducedDegree_def]
  exact div_le_self (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr (one_le_matveevEmbeddingIndex σ))

/-- When $\sigma(L) \subseteq \mathbb{R}$, `matveevReducedDegree σ = [L : ℚ]`. -/
theorem matveevReducedDegree_eq_finrank_of_im_eq_zero
    {L : Type*} [Field L] [_root_.NumberField L] (σ : L →+* ℂ)
    (him : ∀ x : L, (σ x).im = 0) :
    matveevReducedDegree σ = (Module.finrank ℚ L : ℝ) := by
  rw [matveevReducedDegree_def, matveevEmbeddingIndex_eq_one_of_im_eq_zero σ him,
    Nat.cast_one, div_one]

/-- When $\sigma(L) \not\subseteq \mathbb{R}$, `matveevReducedDegree σ = [L : ℚ] / 2`. -/
theorem matveevReducedDegree_eq_half_finrank_of_im_ne_zero
    {L : Type*} [Field L] [_root_.NumberField L] (σ : L →+* ℂ)
    (him : ∃ x : L, (σ x).im ≠ 0) :
    matveevReducedDegree σ = (Module.finrank ℚ L : ℝ) / 2 := by
  rw [matveevReducedDegree_def, matveevEmbeddingIndex_eq_two_of_im_ne_zero σ him,
    Nat.cast_ofNat]

/-- Matveev's (2000, Corollary 2.3) reduced-degree additive structural constant
$C_{\mathrm{Mat}}(n, \chi, D) = \chi^{-1} (e n / 2)^\chi 30^{n+3} n^{3.5} D^2 \log(e D)$
parameterized by a real reduced degree $D \in \mathbb{R}$. -/
noncomputable def matveevReducedAdditiveConst (n χ : ℕ) (D : ℝ) : ℝ :=
  (χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ * 30 ^ (n + 3) *
    (n : ℝ) ^ (3.5 : ℝ) * D ^ 2 * Real.log (Real.exp 1 * D)

/-- Defining formula for `PaperLib.NumberField.matveevReducedAdditiveConst`. -/
theorem matveevReducedAdditiveConst_def (n χ : ℕ) (D : ℝ) :
    matveevReducedAdditiveConst n χ D =
      (χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ * 30 ^ (n + 3) *
        (n : ℝ) ^ (3.5 : ℝ) * D ^ 2 * Real.log (Real.exp 1 * D) :=
  (rfl)

/-- On natural numbers `D : ℕ`, `matveevReducedAdditiveConst` agrees with
`PaperLib.NumberField.matveevAdditiveConst`. -/
theorem matveevReducedAdditiveConst_natCast (n χ D : ℕ) :
    matveevReducedAdditiveConst n χ (D : ℝ) = matveevAdditiveConst n χ D :=
  (rfl)

/-- Strict positivity of `PaperLib.NumberField.matveevReducedAdditiveConst` for $1 \le n$,
$1 \le \chi$, and $1 \le D$. -/
theorem matveevReducedAdditiveConst_pos {n χ : ℕ} {D : ℝ} (hn : 1 ≤ n) (hχ : 1 ≤ χ) (hD : 1 ≤ D) :
    0 < matveevReducedAdditiveConst n χ D := by
  rw [matveevReducedAdditiveConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  have hlog : 0 < Real.log (Real.exp 1 * D) :=
    Real.log_pos (by nlinarith [Real.exp_one_gt_d9])
  positivity

/-- Monotonicity of `PaperLib.NumberField.matveevReducedAdditiveConst` in the real degree
parameter `D` for `1 ≤ D₁ ≤ D₂`. -/
theorem matveevReducedAdditiveConst_mono_degree {n χ : ℕ} {D₁ D₂ : ℝ}
    (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) :
    matveevReducedAdditiveConst n χ D₁ ≤ matveevReducedAdditiveConst n χ D₂ := by
  rw [matveevReducedAdditiveConst_def, matveevReducedAdditiveConst_def]
  have hpre : 0 ≤ (χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ * 30 ^ (n + 3) *
      (n : ℝ) ^ (3.5 : ℝ) := by positivity
  have hlog₁ : 0 ≤ Real.log (Real.exp 1 * D₁) :=
    Real.log_nonneg (by nlinarith [Real.exp_one_gt_d9])
  have hlog_le : Real.log (Real.exp 1 * D₁) ≤ Real.log (Real.exp 1 * D₂) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hD (Real.exp_pos 1).le)
  have hsq : D₁ ^ 2 ≤ D₂ ^ 2 := by nlinarith
  have hprod : D₁ ^ 2 * Real.log (Real.exp 1 * D₁) ≤ D₂ ^ 2 * Real.log (Real.exp 1 * D₂) :=
    mul_le_mul hsq hlog_le hlog₁ (sq_nonneg D₂)
  rw [mul_assoc _ (D₁ ^ 2), mul_assoc _ (D₂ ^ 2)]
  exact mul_le_mul_of_nonneg_left hprod hpre

/-- Matveev's (2000, Corollary 2.3) reduced-degree additive lower-bound magnitude
$M_{\mathrm{Mat}}(n, \chi, D, B, A) = C_{\mathrm{Mat}}(n, \chi, D) \log(e B) \prod_{i=1}^n A_i$. -/
noncomputable def matveevReducedAdditiveLowerBoundRHS (n χ : ℕ) (D B : ℝ) (A : Fin n → ℝ) : ℝ :=
  matveevReducedAdditiveConst n χ D * Real.log (Real.exp 1 * B) * ∏ i, A i

/-- Defining formula for `PaperLib.NumberField.matveevReducedAdditiveLowerBoundRHS`. -/
theorem matveevReducedAdditiveLowerBoundRHS_def (n χ : ℕ) (D B : ℝ) (A : Fin n → ℝ) :
    matveevReducedAdditiveLowerBoundRHS n χ D B A =
      matveevReducedAdditiveConst n χ D * Real.log (Real.exp 1 * B) * ∏ i, A i :=
  (rfl)

/-- On natural numbers `D : ℕ`, `matveevReducedAdditiveLowerBoundRHS` agrees with
`PaperLib.NumberField.matveevAdditiveLowerBoundRHS`. -/
theorem matveevReducedAdditiveLowerBoundRHS_natCast (n χ D : ℕ) (B : ℝ) (A : Fin n → ℝ) :
    matveevReducedAdditiveLowerBoundRHS n χ (D : ℝ) B A =
      matveevAdditiveLowerBoundRHS n χ D B A :=
  (rfl)

/-- Monotonicity of `PaperLib.NumberField.matveevReducedAdditiveLowerBoundRHS` in `D` for
`1 ≤ D₁ ≤ D₂`, `1 ≤ B`, and `0 ≤ A i`. -/
theorem matveevReducedAdditiveLowerBoundRHS_mono_degree {n χ : ℕ} {D₁ D₂ B : ℝ}
    {A : Fin n → ℝ} (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) (hB : 1 ≤ B) (hA : ∀ i, 0 ≤ A i) :
    matveevReducedAdditiveLowerBoundRHS n χ D₁ B A ≤
      matveevReducedAdditiveLowerBoundRHS n χ D₂ B A := by
  rw [matveevReducedAdditiveLowerBoundRHS_def, matveevReducedAdditiveLowerBoundRHS_def]
  have hlogB : 0 ≤ Real.log (Real.exp 1 * B) :=
    Real.log_nonneg (by nlinarith [Real.exp_one_gt_d9])
  have hprod : 0 ≤ ∏ i : Fin n, A i := Finset.prod_nonneg fun i _ ↦ hA i
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (matveevReducedAdditiveConst_mono_degree hD₁ hD) hlogB) hprod

private lemma log_two_lt_one_reduced : Real.log 2 < 1 := by
  have hhalf3 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf3 2
  rw [← Real.exp_natCast_mul] at hsq
  have h2e : (2 : ℝ) < Real.exp 1 := by norm_num at hsq; linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two h2e
    _ = 1 := Real.log_exp 1

/-- **Exact rank-one ($n = 1$) reduced-degree additive Matveev bound (under standard Lean axioms)**:
over every number field `L`, every complex embedding `σ : L →+* ℂ`, every nonzero `α : Fin 1 → L`,
and every `b : Fin 1 → ℤ` with `(∑ i, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0`, Matveev's
reduced-degree additive lower bound holds unconditionally. -/
theorem matveev_reducedDegree_linearForm_log_rank_one
    {L : Type*} [Field L] [_root_.NumberField L] (σ : L →+* ℂ)
    (α : Fin 1 → L) (b : Fin 1 → ℤ) (B : ℝ) (A : Fin 1 → ℝ)
    (hα : ∀ i : Fin 1, α i ≠ 0)
    (hΛ : (∑ i : Fin 1, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0)
    (hB : ∀ i : Fin 1, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin 1,
      max ((Module.finrank ℚ L : ℝ) * _root_.NumberField.absLogHeight₁ (α i))
        (max ‖Complex.log (σ (α i))‖ 0.16) ≤ A i) :
    -matveevReducedAdditiveLowerBoundRHS 1 (matveevRealityIndex σ α)
        (matveevReducedDegree σ) B A <
      Real.log ‖∑ i : Fin 1, (b i : ℂ) * Complex.log (σ (α i))‖ := by
  set D : ℕ := Module.finrank ℚ L
  set Dred : ℝ := matveevReducedDegree σ
  set χ : ℕ := matveevRealityIndex σ α
  have hD : 1 ≤ D := Module.finrank_pos
  have hDred1 : (1 : ℝ) ≤ Dred := one_le_matveevReducedDegree σ
  have hD_le_2Dred : (D : ℝ) ≤ 2 * Dred := by
    have hidx_pos : (0 : ℝ) < (matveevEmbeddingIndex σ : ℝ) :=
      Nat.cast_pos.mpr (one_le_matveevEmbeddingIndex σ)
    have hidx_le2 : (matveevEmbeddingIndex σ : ℝ) ≤ 2 :=
      by exact_mod_cast matveevEmbeddingIndex_le_two σ
    have hD_eq : (D : ℝ) = Dred * (matveevEmbeddingIndex σ : ℝ) :=
      (div_mul_cancel₀ (D : ℝ) hidx_pos.ne').symm
    nlinarith
  have hχ1 : 1 ≤ χ := one_le_matveevRealityIndex σ α
  have hχ2 : χ ≤ 2 := matveevRealityIndex_le_two σ α
  rw [Fin.sum_univ_one] at hΛ ⊢
  have hb0 : b 0 ≠ 0 := fun h0 ↦ hΛ (by simp [h0])
  have hlog_ne : Complex.log (σ (α 0)) ≠ 0 := fun h0 ↦ hΛ (by simp [h0])
  have hb0_ge1 : (1 : ℝ) ≤ |(b 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hb0
  have h1B : (1 : ℝ) ≤ B := hb0_ge1.trans (hB 0)
  have hA_ht : (D : ℝ) * _root_.NumberField.absLogHeight₁ (α 0) ≤ A 0 :=
    (le_max_left _ _).trans (hA 0)
  have hA16 : (0.16 : ℝ) ≤ A 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 0)
  have hnorm_ge : ‖Complex.log (σ (α 0))‖ ≤ ‖(b 0 : ℂ) * Complex.log (σ (α 0))‖ := by
    rw [norm_mul, Complex.norm_intCast]
    calc ‖Complex.log (σ (α 0))‖ = 1 * ‖Complex.log (σ (α 0))‖ := (one_mul _).symm
      _ ≤ |(b 0 : ℝ)| * ‖Complex.log (σ (α 0))‖ :=
          mul_le_mul_of_nonneg_right hb0_ge1 (norm_nonneg _)
  have hχ_pref : (1 / 2 : ℝ) ≤ (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 * ((1 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_one, mul_one]
      linarith [Real.exp_one_gt_d9]
    have hpow_ge1 : (1 : ℝ) ≤ (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ := one_le_pow₀ hexp_ge1
    have hinv_ge : (1 / 2 : ℝ) ≤ (χ : ℝ)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Nat.cast_pos.mpr hχ1) (by exact_mod_cast hχ2)
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ :=
          mul_le_mul hinv_ge hpow_ge1 zero_le_one (by positivity)
  have hrhs_gt : A 0 + (D : ℝ) + 1 < matveevReducedAdditiveLowerBoundRHS 1 χ Dred B A := by
    rw [matveevReducedAdditiveLowerBoundRHS_def, matveevReducedAdditiveConst_def, Fin.prod_univ_one]
    have hlogD : 1 ≤ Real.log (Real.exp 1 * Dred) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * Dred) :=
            Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_gt_d9])
    have hlogB : 1 ≤ Real.log (Real.exp 1 * B) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * B) :=
            Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_gt_d9])
    have h1rpow : ((1 : ℕ) : ℝ) ^ (3.5 : ℝ) = 1 := by rw [Nat.cast_one, Real.one_rpow]
    rw [h1rpow, mul_one]
    have hD2 : Dred ≤ Dred ^ 2 := by nlinarith
    have hc1 : (1 / 2 : ℝ) * 30 ^ (1 + 3) * Dred ^ 2 ≤
        (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ * 30 ^ (1 + 3) * Dred ^ 2 := by
      gcongr
    have hc2 : (1 / 2 : ℝ) * 30 ^ (1 + 3) * Dred ^ 2 * 1 * 1 * A 0 ≤
        (χ : ℝ)⁻¹ * (Real.exp 1 * ((1 : ℕ) : ℝ) / 2) ^ χ * 30 ^ (1 + 3) * Dred ^ 2 *
          Real.log (Real.exp 1 * Dred) * Real.log (Real.exp 1 * B) * A 0 := by
      refine mul_le_mul ?_ le_rfl (by positivity) (by positivity)
      refine mul_le_mul ?_ hlogB zero_le_one (by positivity)
      exact mul_le_mul hc1 hlogD zero_le_one (by positivity)
    nlinarith
  rcases le_or_gt (1 / 2 : ℝ) ‖Complex.log (σ (α 0))‖ with hbig | hsmall
  · have hlog_ge : -Real.log 2 ≤ Real.log ‖(b 0 : ℂ) * Complex.log (σ (α 0))‖ := by
      have h1 := Real.log_le_log (by norm_num) (hbig.trans hnorm_ge)
      rwa [one_div, Real.log_inv] at h1
    linarith [log_two_lt_one_reduced]
  · set w : ℂ := Complex.log (σ (α 0))
    have hα0_ne1 : α 0 - 1 ≠ 0 := by
      rw [sub_ne_zero]
      intro h1
      apply hlog_ne
      dsimp only [w]
      rw [h1, map_one, Complex.log_one]
    let v : _root_.NumberField.InfinitePlace L := _root_.NumberField.InfinitePlace.mk σ
    have hv : v (α 0 - 1) = ‖σ (α 0 - 1)‖ := rfl
    have hfund : (Height.mulHeight₁ (α 0 - 1))⁻¹ ≤ ‖σ (α 0 - 1)‖ := by
      rw [← hv]
      exact (v.inv_mulHeight₁_le_min_one_apply hα0_ne1).trans (min_le_right _ _)
    have hlog_inv : -Height.logHeight₁ (α 0 - 1) ≤ Real.log ‖σ (α 0 - 1)‖ := by
      have h1 := Real.log_le_log (inv_pos.mpr (Height.mulHeight₁_pos (α 0 - 1))) hfund
      rwa [Real.log_inv, ← Height.logHeight₁_eq_log_mulHeight₁] at h1
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := L)).ne'
    have hht_sub : Height.logHeight₁ (α 0 - 1) ≤
        (D : ℝ) * (_root_.NumberField.absLogHeight₁ (α 0) + Real.log 2) := by
      calc Height.logHeight₁ (α 0 - 1)
          ≤ Height.totalWeight L * Real.log 2 + Height.logHeight₁ (α 0) +
              Height.logHeight₁ (1 : L) :=
            Height.logHeight₁_sub_le _ _
        _ = (D : ℝ) * Real.log 2 + (D : ℝ) * _root_.NumberField.absLogHeight₁ (α 0) := by
            rw [_root_.NumberField.totalWeight_eq_finrank L, Height.logHeight₁_one, add_zero,
              _root_.NumberField.absLogHeight₁_eq_div]
            change (D : ℝ) * Real.log 2 + Height.logHeight₁ (α 0) =
              (D : ℝ) * Real.log 2 + (D : ℝ) * (Height.logHeight₁ (α 0) / (D : ℝ))
            rw [mul_div_cancel₀ _ hD0]
        _ = (D : ℝ) * (_root_.NumberField.absLogHeight₁ (α 0) + Real.log 2) := by ring
    have hexp_w : Complex.exp w = σ (α 0) := Complex.exp_log ((map_ne_zero σ).mpr (hα 0))
    have hexp_le : ‖σ (α 0 - 1)‖ ≤ 2 * ‖w‖ := by
      rw [map_sub, map_one, ← hexp_w]
      exact Complex.norm_exp_sub_one_le (by linarith)
    have hσ_pos : 0 < ‖σ (α 0 - 1)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hα0_ne1)
    have hlog_step : Real.log ‖σ (α 0 - 1)‖ ≤ Real.log 2 + Real.log ‖w‖ := by
      calc Real.log ‖σ (α 0 - 1)‖
          ≤ Real.log (2 * ‖w‖) := Real.log_le_log hσ_pos hexp_le
        _ = Real.log 2 + Real.log ‖w‖ :=
            Real.log_mul two_ne_zero (norm_pos_iff.mpr hlog_ne).ne'
    have hlog_norm : Real.log ‖w‖ ≤ Real.log ‖(b 0 : ℂ) * w‖ :=
      Real.log_le_log (norm_pos_iff.mpr hlog_ne) hnorm_ge
    have hD_log2 : (D : ℝ) * Real.log 2 < (D : ℝ) := by
      have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
      nlinarith [log_two_lt_one_reduced]
    linarith [log_two_lt_one_reduced]

/-- **Matveev's Reduced-Degree Theorem for Homogeneous Linear Forms in Principal Logarithms**
(Matveev 2000, Corollary 2.3): for every number field `L`, every complex embedding
$\sigma : L \hookrightarrow \mathbb{C}$ with embedding reality index
$\varkappa(\sigma) = \dim_{\mathbb{R}} \mathbb{R}[\sigma(L)] \in \{1, 2\}$ and reduced degree
$D_{\mathrm{red}} = [L : \mathbb{Q}] / \varkappa(\sigma) \ge 1$, every $n \ge 1$, nonzero
algebraic bases $\alpha_1, \dots, \alpha_n \in L^\times$, and integers $b_1, \dots, b_n \in
\mathbb{Z}$ whose principal-logarithm linear form
$\Lambda = \sum_{i=1}^n b_i \log \sigma(\alpha_i)$ is nonzero, whenever $\lvert b_i \rvert \le B$
and $\max\{[L : \mathbb{Q}]\, h(\alpha_i), \lVert \log \sigma(\alpha_i) \rVert, 0.16\} \le A_i$
for all $i$,
\[
  \log \lVert \Lambda \rVert >
    -\frac{1}{\chi} \Bigl(\frac{e n}{2}\Bigr)^\chi 30^{n+3} n^{3.5}
      D_{\mathrm{red}}^2 \log(e D_{\mathrm{red}}) \log(e B) \prod_{i=1}^n A_i,
\]
where $\chi = \dim_{\mathbb{R}} \mathbb{R}[\log \sigma(\alpha_1), \dots, \log \sigma(\alpha_n)]
\in \{1, 2\}$.

References:
- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers. II*, Izvestiya: Mathematics **64** (2000), no. 6, 1217–1269, Corollary 2.3
  (p. 1221). DOI: `10.1070/IM2000v064n06ABEH000314`, MR1817252, Zbl 1013.11043.
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften **326**, Springer, Berlin, 2000, Chapter 9 (p. 285).
  ISBN `978-3-540-66785-8`, DOI: `10.1007/978-3-662-11569-5`, MR1756786. -/
megatheorem matveev_reducedDegree_linearForm_log
    {L : Type*} [Field L] [_root_.NumberField L] (σ : L →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → L) (b : Fin n → ℤ) (B : ℝ) (A : Fin n → ℝ)
    (hα : ∀ i : Fin n, α i ≠ 0)
    (hΛ : (∑ i : Fin n, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0)
    (hB : ∀ i : Fin n, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin n,
      max ((Module.finrank ℚ L : ℝ) * _root_.NumberField.absLogHeight₁ (α i))
        (max ‖Complex.log (σ (α i))‖ 0.16) ≤ A i) :
    -matveevReducedAdditiveLowerBoundRHS n (matveevRealityIndex σ α)
        (matveevReducedDegree σ) B A <
      Real.log ‖∑ i : Fin n, (b i : ℂ) * Complex.log (σ (α i))‖

/-- Hypothesis-sharpness counterexample (proved under standard Lean axioms): omitting the
coefficient bound `∀ i, |(b i : ℝ)| ≤ B` allows `B = 0`, where the reduced-degree RHS vanishes
while `Real.log ‖Complex.log (101 / 100)‖ < 0`, violating the conclusion. -/
private lemma matveev_reducedDegree_sharpness_hB :
    ¬ (-matveevReducedAdditiveLowerBoundRHS 1
        (matveevRealityIndex (Rat.castHom ℂ) ![(101 / 100 : ℚ)])
        (matveevReducedDegree (Rat.castHom ℂ)) 0 ![1] <
      Real.log ‖∑ i : Fin 1, ((![1] : Fin 1 → ℤ) i : ℂ) *
        Complex.log ((Rat.castHom ℂ) ((![(101 / 100 : ℚ)] : Fin 1 → ℚ) i))‖) := by
  have hrhs : matveevReducedAdditiveLowerBoundRHS 1
      (matveevRealityIndex (Rat.castHom ℂ) ![(101 / 100 : ℚ)])
      (matveevReducedDegree (Rat.castHom ℂ)) 0 ![1] = 0 := by
    simp [matveevReducedAdditiveLowerBoundRHS]
  rw [hrhs, neg_zero]
  push Not
  have h101 : ((Rat.castHom ℂ) (101 / 100 : ℚ)) = ((101 / 100 : ℝ) : ℂ) := by norm_num
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_one, one_mul, h101,
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 101 / 100), Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101 / 100))]
  have hlt : Real.log (101 / 100 : ℝ) < 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
  exact Real.log_nonpos (Real.log_nonneg (by norm_num)) hlt.le

/-! ### Full-Degree Matveev Theorem and Positive-Real Multiplicative Corollary -/

/-- **Matveev's Theorem for Homogeneous Linear Forms in Principal Logarithms** (Matveev 2000,
Corollary 2.3, full-degree specialization): for every number field `L` of degree
$D = [L : \mathbb{Q}]$, every complex embedding $\sigma : L \hookrightarrow \mathbb{C}$,
$n \ge 1$, nonzero algebraic bases $\alpha_1, \dots, \alpha_n \in L^\times$, and integers
$b_1, \dots, b_n \in \mathbb{Z}$ whose principal-logarithm linear form
$\Lambda = \sum_{i=1}^n b_i \log \sigma(\alpha_i)$ is nonzero, whenever $\lvert b_i \rvert \le B$
and $\max\{D\, h(\alpha_i), \lVert \log \sigma(\alpha_i) \rVert, 0.16\} \le A_i$ for all $i$,
\[
  \log \lVert \Lambda \rVert >
    -\frac{1}{\chi} \Bigl(\frac{e n}{2}\Bigr)^\chi 30^{n+3} n^{3.5} D^2 \log(e D) \log(e B)
      \prod_{i=1}^n A_i,
\]
where $\chi = \dim_{\mathbb{R}} \mathbb{R}[\log \sigma(\alpha_1), \dots, \log \sigma(\alpha_n)]
\in \{1, 2\}$.

Deduced from `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` via monotonicity in the
reduced degree $1 \le D_{\mathrm{red}}(\sigma) \le [L : \mathbb{Q}]$. -/
@[megatheorem_corollary]
theorem matveev_linearForm_log
    {L : Type*} [Field L] [NumberField L] (σ : L →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → L) (b : Fin n → ℤ) (B : ℝ) (A : Fin n → ℝ)
    (hα : ∀ i : Fin n, α i ≠ 0)
    (hΛ : (∑ i : Fin n, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0)
    (hB : ∀ i : Fin n, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin n,
      max ((Module.finrank ℚ L : ℝ) * absLogHeight₁ (α i))
        (max ‖Complex.log (σ (α i))‖ 0.16) ≤ A i) :
    -matveevAdditiveLowerBoundRHS n (matveevRealityIndex σ α)
        (Module.finrank ℚ L) B A <
      Real.log ‖∑ i : Fin n, (b i : ℂ) * Complex.log (σ (α i))‖ := by
  have hred := PaperLib.NumberField.matveev_reducedDegree_linearForm_log
    σ hn α b B A hα hΛ hB hA
  have h1B : 1 ≤ B := by
    have hb_ne : ∃ i : Fin n, b i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hΛ (by simp [hall])
    obtain ⟨i₀, hi₀⟩ := hb_ne
    exact (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (hB i₀)
  have hA_nn : ∀ i : Fin n, 0 ≤ A i := fun i ↦
    (by norm_num : (0 : ℝ) ≤ 0.16).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (hA i))
  have hmono :
      PaperLib.NumberField.matveevReducedAdditiveLowerBoundRHS n (matveevRealityIndex σ α)
          (PaperLib.NumberField.matveevReducedDegree σ) B A ≤
        matveevAdditiveLowerBoundRHS n (matveevRealityIndex σ α) (Module.finrank ℚ L) B A := by
    rw [← PaperLib.NumberField.matveevReducedAdditiveLowerBoundRHS_natCast]
    exact PaperLib.NumberField.matveevReducedAdditiveLowerBoundRHS_mono_degree
      (PaperLib.NumberField.one_le_matveevReducedDegree σ)
      (PaperLib.NumberField.matveevReducedDegree_le_finrank σ) h1B hA_nn
  linarith

private lemma thirty_pow_mul_prod_ge_four_eight {t : ℕ} {A : Fin t → ℝ}
    (ht : 1 ≤ t) (hA : ∀ i : Fin t, 0.16 ≤ A i) :
    (4.8 : ℝ) ≤ (30 : ℝ) ^ t * ∏ i : Fin t, A i := by
  have hprod_ge : (4.8 : ℝ) ^ t ≤ ∏ i : Fin t, (30 * A i) := by
    calc (4.8 : ℝ) ^ t = ∏ _i : Fin t, (4.8 : ℝ) := by simp
      _ ≤ ∏ i : Fin t, (30 * A i) := by
          gcongr with i
          linarith [hA i]
  have hpow_ge : (4.8 : ℝ) ≤ (4.8 : ℝ) ^ t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4.8) ht
  calc (4.8 : ℝ) ≤ (4.8 : ℝ) ^ t := hpow_ge
    _ ≤ ∏ i : Fin t, (30 * A i) := hprod_ge
    _ = (30 : ℝ) ^ t * ∏ i : Fin t, A i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Positive-Real Matveev Theorem over Number Fields** (Bugeaud–Mignotte–Siksek 2006,
Theorem 9.4 for $\chi = 1$): when every embedded algebraic base $\sigma(\alpha_i)$ is strictly
positive real ($\mathrm{Im}\,\sigma(\alpha_i) = 0$ and $\mathrm{Re}\,\sigma(\alpha_i) > 0$),
Matveev's unified additive bound at $\chi = 1$ yields
\[
  \log \lVert \sigma(\Lambda) \rVert >
    -1.4 \cdot 30^{t+3} t^{4.5} D^2 (1 + \log D)(1 + \log B) \prod_{i=1}^t A_i.
\] -/
@[megatheorem_corollary]
theorem realMatveev_linearForm_log
    {L : Type*} [Field L] [NumberField L] (σ : L →+* ℂ)
    {t : ℕ} (ht : 1 ≤ t) (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ)
    (hα_im : ∀ i : Fin t, (σ (α i)).im = 0)
    (hα_re : ∀ i : Fin t, 0 < (σ (α i)).re)
    (hb_ne : ∀ i : Fin t, b i ≠ 0)
    (hΛ : (∏ i, α i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ L : ℝ) * absLogHeight₁ (α i))
        (max |Real.log (σ (α i)).re| 0.16) ≤ A i) :
    -(1.4 * 30 ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ L : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ L : ℝ)) * (1 + Real.log B) * ∏ i, A i) <
      Real.log ‖σ ((∏ i, α i ^ b i) - 1)‖ := by
  set D : ℕ := Module.finrank ℚ L
  have hD : 1 ≤ D := Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let i₀ : Fin t := ⟨0, by omega⟩
  have h1B : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs (hb_ne i₀) : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (hB i₀)
  have hA16 : ∀ i : Fin t, 0.16 ≤ A i := fun i ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hA i)
  have hσ_eq_re : ∀ i : Fin t, σ (α i) = ((σ (α i)).re : ℂ) := fun i ↦ by
    apply Complex.ext <;> simp [hα_im i]
  have hα_ne : ∀ i : Fin t, α i ≠ 0 := fun i h0 ↦ by
    have := hα_re i
    simp [h0] at this
  have hlog_eq : ∀ i : Fin t, Complex.log (σ (α i)) = (Real.log (σ (α i)).re : ℂ) := fun i ↦ by
    conv_lhs => rw [hσ_eq_re i, ← Complex.ofReal_log (hα_re i).le]
  set S_R : ℝ := ∑ i : Fin t, (b i : ℝ) * Real.log (σ (α i)).re
  have hσ_prod : σ ((∏ i, α i ^ b i) - 1) = ((Real.exp S_R - 1 : ℝ) : ℂ) := by
    rw [map_sub, map_one, map_prod, Real.exp_sum, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [map_zpow₀, hσ_eq_re i]
    conv_rhs =>
      rw [mul_comm (b i : ℝ), Real.exp_mul, Real.exp_log (hα_re i), Real.rpow_intCast,
        Complex.ofReal_zpow]
  have hnorm_Λ : ‖σ ((∏ i, α i ^ b i) - 1)‖ = |Real.exp S_R - 1| := by
    rw [hσ_prod, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_Λ]
  have hexp_ne : Real.exp S_R - 1 ≠ 0 := by
    intro h0
    apply (map_ne_zero σ).mpr hΛ
    rw [hσ_prod, h0, Complex.ofReal_zero]
  have hSR_ne : S_R ≠ 0 := fun h0 ↦ hexp_ne (by simp [h0])
  have h30_prod : (4.8 : ℝ) ≤ (30 : ℝ) ^ t * ∏ i : Fin t, A i :=
    thirty_pow_mul_prod_ge_four_eight ht hA16
  have hrpow_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ (4.5 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr ht) (by norm_num)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg h1B
  have hcore_ge :
      (30 : ℝ) ^ 3 * 4.8 ≤
        (30 : ℝ) ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
          (1 + Real.log (D : ℝ)) * (1 + Real.log B) * ∏ i : Fin t, A i := by
    have hsplit :
        (30 : ℝ) ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
            (1 + Real.log (D : ℝ)) * (1 + Real.log B) * ∏ i : Fin t, A i =
          (30 : ℝ) ^ 3 * (((30 : ℝ) ^ t * ∏ i : Fin t, A i) *
            ((t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
              (1 + Real.log (D : ℝ)) * (1 + Real.log B))) := by
      rw [pow_add]
      ring
    rw [hsplit]
    have hrest_ge1 :
        1 ≤ (t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
          (1 + Real.log (D : ℝ)) * (1 + Real.log B) := by
      refine one_le_mul_of_one_le_of_one_le ?_ (by linarith)
      refine one_le_mul_of_one_le_of_one_le ?_ (by linarith)
      exact one_le_mul_of_one_le_of_one_le hrpow_ge1 (by nlinarith)
    have hprod_ge :
        4.8 ≤ ((30 : ℝ) ^ t * ∏ i : Fin t, A i) *
          ((t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
            (1 + Real.log (D : ℝ)) * (1 + Real.log B)) := by
      calc (4.8 : ℝ) = 4.8 * 1 := (mul_one _).symm
        _ ≤ ((30 : ℝ) ^ t * ∏ i : Fin t, A i) *
            ((t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
              (1 + Real.log (D : ℝ)) * (1 + Real.log B)) :=
            mul_le_mul h30_prod hrest_ge1 zero_le_one (by linarith)
    nlinarith
  rcases lt_or_ge (1 / 2 : ℝ) |Real.exp S_R - 1| with hbig | hsmall
  · have hlog_ge : -Real.log 2 < Real.log |Real.exp S_R - 1| := by
      have h1 := Real.log_lt_log (by norm_num) hbig
      rwa [one_div, Real.log_inv] at h1
    linarith [log_two_lt_one_matveev]
  · have hSR_le_two : |S_R| ≤ 2 * |Real.exp S_R - 1| := by
      rcases le_or_gt 0 S_R with hnn | hneg
      · have hexp_ge : 1 + S_R ≤ Real.exp S_R := by linarith [Real.add_one_le_exp S_R]
        rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith)]
        linarith
      · have habs_neg : |Real.exp S_R - 1| = 1 - Real.exp S_R := by
          have : Real.exp S_R < 1 := by
            rw [← Real.exp_zero]
            exact Real.exp_lt_exp.mpr hneg
          rw [abs_of_neg (by linarith)]
          ring
        have hexp_gt_half : (1 / 2 : ℝ) ≤ Real.exp S_R := by linarith
        have hneg_exp : 1 + (-S_R) ≤ Real.exp (-S_R) := by linarith [Real.add_one_le_exp (-S_R)]
        have hmul_exp := mul_le_mul_of_nonneg_left hneg_exp (Real.exp_pos S_R).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_add, mul_one] at hmul_exp
        rw [abs_of_neg hneg, habs_neg]
        nlinarith
    have hlog_step : Real.log |S_R| - Real.log 2 ≤ Real.log |Real.exp S_R - 1| := by
      have hhalf_le : (1 / 2 : ℝ) * |S_R| ≤ |Real.exp S_R - 1| := by linarith
      have h1 := Real.log_le_log (mul_pos (by norm_num) (abs_pos.mpr hSR_ne)) hhalf_le
      rw [Real.log_mul (by norm_num) (abs_pos.mpr hSR_ne).ne', one_div, Real.log_inv] at h1
      linarith
    have hsum_C : (∑ i : Fin t, (b i : ℂ) * Complex.log (σ (α i))) = (S_R : ℂ) := by
      simp_rw [hlog_eq]
      simp [S_R]
    have hχ1 : matveevRealityIndex σ α = 1 := by
      apply matveevRealityIndex_eq_one_of_im_eq_zero
      intro i
      rw [hlog_eq i, Complex.ofReal_im]
    have hA_cmat : ∀ i : Fin t,
        max ((D : ℝ) * absLogHeight₁ (α i)) (max ‖Complex.log (σ (α i))‖ 0.16) ≤ A i := by
      intro i
      rw [hlog_eq i, Complex.norm_real, Real.norm_eq_abs]
      exact hA i
    have hmat := matveev_linearForm_log σ ht α b B A hα_ne
      (by rw [hsum_C, ne_eq, Complex.ofReal_eq_zero]; exact hSR_ne) hB hA_cmat
    rw [hsum_C, Complex.norm_real, Real.norm_eq_abs, hχ1] at hmat
    have hrhs_rel :
        matveevAdditiveLowerBoundRHS t 1 D B A =
          (Real.exp 1 / 2) *
            ((30 : ℝ) ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
              (1 + Real.log (D : ℝ)) * (1 + Real.log B) * ∏ i : Fin t, A i) := by
      rw [matveevAdditiveLowerBoundRHS_def, matveevAdditiveConst_def]
      simp only [Nat.cast_one, inv_one, one_mul, pow_one]
      have hrpow_eq : (t : ℝ) * (t : ℝ) ^ (3.5 : ℝ) = (t : ℝ) ^ (4.5 : ℝ) := by
        calc (t : ℝ) * (t : ℝ) ^ (3.5 : ℝ)
            = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (3.5 : ℝ) := by rw [Real.rpow_one]
          _ = (t : ℝ) ^ (4.5 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
      have hlogD_eq : Real.log (Real.exp 1 * (D : ℝ)) = 1 + Real.log (D : ℝ) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have hlogB_eq : Real.log (Real.exp 1 * B) = 1 + Real.log B := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      rw [hlogD_eq, hlogB_eq]
      calc Real.exp 1 * (t : ℝ) / 2 * 30 ^ (t + 3) * (t : ℝ) ^ (3.5 : ℝ) * (D : ℝ) ^ 2 *
              (1 + Real.log (D : ℝ)) * (1 + Real.log B) * ∏ i : Fin t, A i
          = (Real.exp 1 / 2) * ((30 : ℝ) ^ (t + 3) * ((t : ℝ) * (t : ℝ) ^ (3.5 : ℝ)) *
              (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) * (1 + Real.log B) * ∏ i : Fin t, A i) := by
            ring
        _ = _ := by rw [hrpow_eq]
    have he2_lt : Real.exp 1 / 2 ≤ 1.36 := by linarith [Real.exp_one_lt_d9]
    have hcore_nn :
        0 ≤ (30 : ℝ) ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
          (1 + Real.log (D : ℝ)) * (1 + Real.log B) * ∏ i : Fin t, A i :=
      le_trans (by norm_num) hcore_ge
    have hle136 := mul_le_mul_of_nonneg_right he2_lt hcore_nn
    rw [hrhs_rel] at hmat
    linarith [log_two_lt_one_matveev]

/-! ### Baker–Wüstholz–Shape Corollary of Reduced-Degree Matveev -/

private lemma matveev_n_le_bw_n_of_three_le {n χ : ℕ} (hn : 3 ≤ n) (hχ1 : 1 ≤ χ) (hχ2 : χ ≤ 2) :
    2 * ((χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ * 30 ^ (n + 3) * (n : ℝ) ^ (3.5 : ℝ)) ≤
      18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hχ_le : (χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ ≤ (n : ℝ) ^ 2 := by
    have he : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
    rcases (by omega : χ = 1 ∨ χ = 2) with rfl | rfl <;>
      simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, pow_one]
    · nlinarith [Real.exp_pos 1]
    · nlinarith [sq_nonneg (n : ℝ)]
  have hrpow : (n : ℝ) ^ (3.5 : ℝ) ≤ (n : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (n : ℝ) 4]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hmain : ∀ m : ℕ, 3 ≤ m → 2 * (30 : ℝ) ^ (m + 3) * (m : ℝ) ^ 6 ≤
      18 * (Nat.factorial (m + 1) : ℝ) * (m : ℝ) ^ (m + 1) * 32 ^ (m + 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow6 : ((k + 1 : ℕ) : ℝ) ^ 6 ≤ (4 / 3 : ℝ) ^ 6 * (k : ℝ) ^ 6 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 6
      have hpowk : (k : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
      have hstep : 30 * (4 / 3 : ℝ) ^ 6 ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * 32 := by
        push_cast; nlinarith
      calc 2 * (30 : ℝ) ^ (k + 1 + 3) * ((k + 1 : ℕ) : ℝ) ^ 6
          = 30 * (2 * (30 : ℝ) ^ (k + 3)) * ((k + 1 : ℕ) : ℝ) ^ 6 := by
            rw [show k + 1 + 3 = k + 3 + 1 by omega, pow_succ]; ring
        _ ≤ (30 * (4 / 3 : ℝ) ^ 6) * (2 * (30 : ℝ) ^ (k + 3) * (k : ℝ) ^ 6) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 30) (k + 3)]
        _ ≤ (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * 32) *
              (18 * (Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) * 32 ^ (k + 2)) :=
            mul_le_mul hstep (ih.trans (by gcongr)) (by positivity) (by positivity)
        _ = 18 * (Nat.factorial (k + 1 + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1 + 1) *
              32 ^ (k + 1 + 2) := by
            rw [Nat.factorial_succ (k + 1), Nat.cast_mul, show k + 1 + 2 = k + 2 + 1 by omega,
              pow_succ (32 : ℝ), pow_succ ((k + 1 : ℕ) : ℝ)]
            push_cast; ring
  calc 2 * ((χ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ χ * 30 ^ (n + 3) * (n : ℝ) ^ (3.5 : ℝ))
      ≤ 2 * ((n : ℝ) ^ 2 * 30 ^ (n + 3) * (n : ℝ) ^ 4) := by gcongr
    _ = 2 * (30 : ℝ) ^ (n + 3) * (n : ℝ) ^ 6 := by ring
    _ ≤ _ := hmain n hn

private lemma matveev_n_le_bw_two_complex {χ : ℕ} (hχ1 : 1 ≤ χ) (hχ2 : χ ≤ 2) :
    2 * ((χ : ℝ)⁻¹ * (Real.exp 1 * (2 : ℝ) / 2) ^ χ * 30 ^ (2 + 3) *
        (2 : ℝ) ^ (3.5 : ℝ) * (1 / 4)) ≤
      18 * (Nat.factorial (2 + 1) : ℝ) * (2 : ℝ) ^ (2 + 1) * 32 ^ (2 + 2) := by
  have he : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 < 7.84 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    nlinarith [Real.exp_pos 1]
  have hrpow : (2 : ℝ) ^ (3.5 : ℝ) ≤ 16 := by
    calc (2 : ℝ) ^ (3.5 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := by rw [Real.rpow_natCast]; norm_num
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (3.5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  rcases (by omega : χ = 1 ∨ χ = 2) with rfl | rfl <;> norm_num [Nat.factorial] <;>
    nlinarith [Real.exp_pos 1, Real.exp_pos 2]

private lemma matveev_n_le_bw_two_real :
    (7 / 6 : ℝ) * (((1 : ℕ) : ℝ)⁻¹ * (Real.exp 1 * (2 : ℝ) / 2) ^ (1 : ℕ) * 30 ^ (2 + 3) *
        (2 : ℝ) ^ (3.5 : ℝ)) ≤
      18 * (Nat.factorial (2 + 1) : ℝ) * (2 : ℝ) ^ (2 + 1) * 32 ^ (2 + 2) := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (3.5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hrpow : (2 : ℝ) ^ (3.5 : ℝ) ≤ 11.4 := by
    have hsq : ((2 : ℝ) ^ (3.5 : ℝ)) ^ 2 ≤ (11.4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith
  norm_num [Nat.factorial]; nlinarith [Real.exp_pos 1]

private lemma matveev_rhs_le_bw_shape {n : ℕ} {D B c k lD : ℝ} {A : Fin n → ℝ}
    (hc : 0 ≤ c) (hlogB0 : 0 ≤ Real.log B) (hprod0 : 0 ≤ ∏ i, A i)
    (hlD0 : 0 ≤ lD) (hlD : lD ≤ Real.log (2 * (n : ℝ) * D))
    (hlogB : Real.log (Real.exp 1 * B) ≤ k * Real.log B)
    (hconst : k * c ≤ 18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2)) :
    c * D ^ 2 * lD * Real.log (Real.exp 1 * B) * (∏ i, A i) ≤
      18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2) *
        D ^ 2 * Real.log (2 * (n : ℝ) * D) * (∏ i, A i) * Real.log B := by
  have hstep : c * D ^ 2 * lD * Real.log (Real.exp 1 * B) ≤
      18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2) *
        D ^ 2 * Real.log (2 * (n : ℝ) * D) * Real.log B := by
    calc c * D ^ 2 * lD * Real.log (Real.exp 1 * B)
        ≤ c * D ^ 2 * lD * (k * Real.log B) := by gcongr
      _ = (k * c) * D ^ 2 * lD * Real.log B := by ring
      _ ≤ (18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2)) *
            D ^ 2 * Real.log (2 * (n : ℝ) * D) * Real.log B := by gcongr
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hstep hprod0
    _ = _ := by ring

private lemma hA_to_matveev {K : Type*} [Field K] [_root_.NumberField K] (σ : K →+* ℂ)
    {n : ℕ} {α : Fin n → K} {A : Fin n → ℝ}
    (hA : ∀ i, max ((Module.finrank ℚ K : ℝ) * _root_.NumberField.absLogHeight₁ (α i))
      (max ‖Complex.log (σ (α i))‖ 1) ≤ A i) (i : Fin n) :
    max ((Module.finrank ℚ K : ℝ) * _root_.NumberField.absLogHeight₁ (α i))
      (max ‖Complex.log (σ (α i))‖ 0.16) ≤ A i :=
  (max_le_max_left _ (max_le_max_left _ (by norm_num))).trans (hA i)

@[megatheorem_corollary]
private lemma matveev_bwShape_two_real_pos {K : Type*} [Field K] [_root_.NumberField K]
    (σ : K →+* ℂ) (α : Fin 2 → K) (hα : ∀ i, α i ≠ 0) (him : ∀ i, (Complex.log (σ (α i))).im = 0)
    (b : Fin 2 → ℤ) (hΛ : (∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0)
    (B : ℝ) (hBe : Real.exp 1 ≤ B) (hB : ∀ i, |(b i : ℝ)| ≤ B) (A : Fin 2 → ℝ)
    (hA : ∀ i, max ((Module.finrank ℚ K : ℝ) * _root_.NumberField.absLogHeight₁ (α i))
      (max ‖Complex.log (σ (α i))‖ 1) ≤ A i) :
    -(18 * (Nat.factorial (2 + 1) : ℝ) * (2 : ℝ) ^ (2 + 1) * 32 ^ (2 + 2) *
        (Module.finrank ℚ K : ℝ) ^ 2 * Real.log (2 * (2 : ℝ) * (Module.finrank ℚ K : ℝ)) *
        (∏ i, A i) * Real.log B) ≤
      Real.log ‖∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))‖ := by
  set D : ℕ := Module.finrank ℚ K
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr Module.finrank_pos
  have hD_pos : (0 : ℝ) < D := by linarith
  have hB_pos : 0 < B := (Real.exp_pos 1).trans_le hBe
  have hlogB_ge1 : 1 ≤ Real.log B := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hBe
  have hA_ge1 : ∀ i, 1 ≤ A i := fun i ↦ ((le_max_right _ _).trans (le_max_right _ _)).trans (hA i)
  have hprodA_ge1 : 1 ≤ ∏ i : Fin 2, A i := by
    rw [Fin.prod_univ_two]; exact one_le_mul_of_one_le_of_one_le (hA_ge1 0) (hA_ge1 1)
  rcases le_or_gt (Real.exp 6) B with hBlarge | hBsmall
  · have hlogB6 : 6 ≤ Real.log B := by
      rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hBlarge
    have hlog_eB : Real.log (Real.exp 1 * B) ≤ (7 / 6 : ℝ) * Real.log B := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hB_pos.ne', Real.log_exp]; linarith
    have hmat := matveev_linearForm_log σ (by norm_num : 1 ≤ 2) α b B A hα hΛ
      hB (hA_to_matveev σ hA)
    rw [matveevRealityIndex_eq_one_of_im_eq_zero σ α him,
      matveevAdditiveLowerBoundRHS_def,
      matveevAdditiveConst_def] at hmat
    have hcomp := matveev_rhs_le_bw_shape (D := (D : ℝ)) (lD := Real.log (Real.exp 1 * (D : ℝ)))
      (A := A) (by positivity) (by linarith) (by linarith)
      (Real.log_nonneg (by nlinarith [Real.exp_one_gt_d9]))
      (Real.log_le_log (by positivity) (by push_cast; nlinarith [Real.exp_one_lt_d9]))
      hlog_eB matveev_n_le_bw_two_real
    exact (neg_le_neg (by simpa only [Nat.cast_ofNat] using hcomp)).trans hmat.le
  · have hlog4D : 1 ≤ Real.log (2 * (2 : ℝ) * (D : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hbw_ge : 100000 * (D : ℝ) ^ 2 * (∏ i : Fin 2, A i) ≤
        18 * (Nat.factorial (2 + 1) : ℝ) * (2 : ℝ) ^ (2 + 1) * 32 ^ (2 + 2) *
          (D : ℝ) ^ 2 * Real.log (2 * (2 : ℝ) * (D : ℝ)) * (∏ i, A i) * Real.log B := by
      have hfac : 18 * (Nat.factorial (2 + 1) : ℝ) * (2 : ℝ) ^ (2 + 1) * 32 ^ (2 + 2) =
          905969664 := by norm_num [Nat.factorial]
      rw [hfac]
      have h1 : 100000 * (D : ℝ) ^ 2 ≤
          905969664 * (D : ℝ) ^ 2 * Real.log (2 * (2 : ℝ) * (D : ℝ)) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ ∏ i : Fin 2, A i)
      exact h2.trans (le_mul_of_one_le_right (by positivity) hlogB_ge1)
    rcases le_or_gt (1 / 2 : ℝ) ‖∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))‖ with hbig | hsmall
    · have h1 := Real.log_le_log (by norm_num) hbig
      rw [one_div, Real.log_inv] at h1
      have hprod_ge : (1 : ℝ) ≤ (D : ℝ) ^ 2 * (∏ i : Fin 2, A i) := by nlinarith
      linarith [log_two_lt_one_reduced]
    · set Λ : ℂ := ∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))
      have hΛ_im : Λ.im = 0 := by
        rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [him i]
      have hexp_ne1 : Complex.exp Λ ≠ 1 := by
        intro h1
        have hre_eq : Λ = (Λ.re : ℂ) := Complex.ext rfl (by simp [hΛ_im])
        rw [hre_eq, ← Complex.ofReal_exp] at h1
        have hre0 : Λ.re = 0 := Real.exp_injective (by rw [Real.exp_zero]; exact_mod_cast h1)
        exact hΛ (by rw [hre_eq, hre0, Complex.ofReal_zero])
      let P : K := (∏ i : Fin 2, α i ^ b i) - 1
      have hσP_eq : σ P = Complex.exp Λ - 1 := by
        rw [map_sub, map_one, map_prod, Complex.exp_sum]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_zpow₀, Complex.exp_intCast_mul, Complex.exp_log ((map_ne_zero σ).mpr (hα i))]
      have hP_ne : P ≠ 0 := fun h0 ↦ hexp_ne1 (sub_eq_zero.mp (by rw [← hσP_eq, h0, map_zero]))
      have hexp_le : ‖σ P‖ ≤ 2 * ‖Λ‖ := by
        rw [hσP_eq]; exact Complex.norm_exp_sub_one_le (by linarith)
      have hlog_inv : -Height.logHeight₁ P ≤ Real.log ‖σ P‖ := by
        have hfund : (Height.mulHeight₁ P)⁻¹ ≤ ‖σ P‖ :=
          ((_root_.NumberField.InfinitePlace.mk σ).inv_mulHeight₁_le_min_one_apply hP_ne).trans
            (min_le_right _ _)
        have h1 := Real.log_le_log (inv_pos.mpr (Height.mulHeight₁_pos P)) hfund
        rwa [Real.log_inv, ← Height.logHeight₁_eq_log_mulHeight₁] at h1
      have he6 : Real.exp 6 < 405 := by
        calc Real.exp 6 = Real.exp ((6 : ℕ) * 1) := by norm_num
          _ = Real.exp 1 ^ 6 := Real.exp_natCast_mul 6 1
          _ ≤ (2.72 : ℝ) ^ 6 := by gcongr; linarith [Real.exp_one_lt_d9]
          _ < 405 := by norm_num
      have hht_term : ∀ i : Fin 2, Height.logHeight₁ (α i ^ b i) ≤ 405 * A i := fun i ↦ by
        rw [Height.logHeight₁_zpow]
        have hbi : ((b i).natAbs : ℝ) ≤ 405 := by
          have h1 := (hB i).trans_lt (hBsmall.trans he6)
          rw [← Int.cast_abs, ← Nat.cast_natAbs] at h1; exact h1.le
        have hht_le : Height.logHeight₁ (α i) ≤ A i := by
          have := (le_max_left _ _).trans (hA i)
          rwa [_root_.NumberField.absLogHeight₁_eq_div, mul_div_cancel₀ _ hD_pos.ne'] at this
        exact mul_le_mul hbi hht_le (Height.zero_le_logHeight₁ _) (by norm_num)
      have hhtP : Height.logHeight₁ P ≤ (D : ℝ) + 405 * A 0 + 405 * A 1 := by
        have hP_def : P = α 0 ^ b 0 * α 1 ^ b 1 - 1 := by simp [P, Fin.prod_univ_two]
        have h1 := Height.logHeight₁_sub_le (α 0 ^ b 0 * α 1 ^ b 1) 1
        rw [_root_.NumberField.totalWeight_eq_finrank K, Height.logHeight₁_one, add_zero] at h1
        have h2 := Height.logHeight₁_mul_le (α 0 ^ b 0) (α 1 ^ b 1)
        rw [hP_def]
        nlinarith [hht_term 0, hht_term 1, log_two_lt_one_reduced]
      have hlog_step : Real.log ‖σ P‖ ≤ Real.log 2 + Real.log ‖Λ‖ := by
        calc Real.log ‖σ P‖ ≤ Real.log (2 * ‖Λ‖) :=
              Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr hP_ne)) hexp_le
          _ = Real.log 2 + Real.log ‖Λ‖ :=
              Real.log_mul two_ne_zero (norm_pos_iff.mpr hΛ).ne'
      have hA_sum : A 0 + A 1 ≤ 2 * (∏ i : Fin 2, A i) := by
        rw [Fin.prod_univ_two]; nlinarith [hA_ge1 0, hA_ge1 1]
      have hDsq : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
      have hD_le : (D : ℝ) ≤ (D : ℝ) ^ 2 * (∏ i : Fin 2, A i) := by nlinarith
      have hprod_le : ∏ i : Fin 2, A i ≤ (D : ℝ) ^ 2 * (∏ i : Fin 2, A i) := by nlinarith
      linarith [log_two_lt_one_reduced]

/-- **Baker–Wüstholz–shape lower bound deduced from Matveev's reduced-degree theorem**
(`PaperLib.NumberField.matveev_reducedDegree_linearForm_log`) for all $n \ge 2$:
for any number field `K` of degree $D = [K : \mathbb{Q}]$, complex embedding
$\sigma : K \hookrightarrow \mathbb{C}$, $n \ge 2$, nonzero $\alpha_1, \dots, \alpha_n \in
K^\times$, integers $b_1, \dots, b_n \in \mathbb{Z}$ with
$\Lambda = \sum_{i=1}^n b_i \log(\sigma \alpha_i) \ne 0$, coefficient bound $B \ge e$ with
$|b_i| \le B$, and height bounds $A_i \ge \max(D\,h(\alpha_i), \|\log(\sigma \alpha_i)\|, 1)$,
\[
  -\bigl(18(n+1)!\, n^{n+1} 32^{n+2} D^2 \log(2 n D)\bigr)
    \Bigl(\prod_{i=1}^n A_i\Bigr) \log B \le \log \|\Lambda\|.
\] -/
@[megatheorem_corollary]
theorem matveev_bakerWustholzShape_linearForm_log
    {K : Type*} [Field K] [_root_.NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (hΛ : (∑ i : Fin n, (b i : ℂ) * Complex.log (σ (α i))) ≠ 0)
    (B : ℝ) (hBe : Real.exp 1 ≤ B) (hB : ∀ i, |(b i : ℝ)| ≤ B) (A : Fin n → ℝ)
    (hA : ∀ i, max ((Module.finrank ℚ K : ℝ) * _root_.NumberField.absLogHeight₁ (α i))
      (max ‖Complex.log (σ (α i))‖ 1) ≤ A i) :
    -(18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2) *
        (Module.finrank ℚ K : ℝ) ^ 2 * Real.log (2 * (n : ℝ) * (Module.finrank ℚ K : ℝ)) *
        (∏ i, A i) * Real.log B) ≤
      Real.log ‖∑ i : Fin n, (b i : ℂ) * Complex.log (σ (α i))‖ := by
  set D : ℕ := Module.finrank ℚ K
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr Module.finrank_pos
  have hB_pos : 0 < B := (Real.exp_pos 1).trans_le hBe
  have hlogB_ge1 : 1 ≤ Real.log B := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hBe
  have hlog_eB : Real.log (Real.exp 1 * B) ≤ 2 * Real.log B := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hB_pos.ne', Real.log_exp]; linarith
  have hprodA_nn : 0 ≤ ∏ i : Fin n, A i := Finset.prod_nonneg fun i _ ↦
    zero_le_one.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (hA i))
  rcases eq_or_lt_of_le hn with rfl | hn3
  · by_cases hσ : ∀ x : K, (σ x).im = 0
    · let ε : Fin 2 → K := fun i ↦ if 0 < (σ (α i)).re then α i else -(α i)
      let δ : Fin 2 → ℤ := fun i ↦ if 0 < (σ (α i)).re then 0 else 1
      have hε_ne : ∀ i, ε i ≠ 0 := fun i ↦ by dsimp only [ε]; split_ifs <;> simp [hα i]
      have hsplit : ∀ i,
          Complex.log (σ (α i)) = Complex.log (σ (ε i)) + (δ i : ℂ) * (Real.pi : ℂ) * Complex.I ∧
            (Complex.log (σ (ε i))).im = 0 ∧
            max ((D : ℝ) * _root_.NumberField.absLogHeight₁ (ε i))
              (max ‖Complex.log (σ (ε i))‖ 1) ≤ A i := fun i ↦ by
        set r : ℝ := (σ (α i)).re
        have hσα_eq : σ (α i) = (r : ℂ) := Complex.ext rfl (by simp [hσ (α i)])
        have hre_ne : r ≠ 0 := fun h0 ↦
          (map_ne_zero σ).mpr (hα i) (by rw [hσα_eq, h0, Complex.ofReal_zero])
        dsimp only [ε, δ]
        split_ifs with hpos
        · exact ⟨by simp, by rw [hσα_eq, ← Complex.ofReal_log hpos.le, Complex.ofReal_im], hA i⟩
        · have hneg : r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hre_ne
          have hlogε : Complex.log (σ (-(α i))) = (Real.log (-r) : ℂ) := by
            rw [map_neg, hσα_eq, ← Complex.ofReal_neg, ← Complex.ofReal_log (by linarith)]
          have hlogα : Complex.log (σ (α i)) =
              (Real.log (-r) : ℂ) + (Real.pi : ℂ) * Complex.I := by
            rw [hσα_eq]
            apply Complex.ext
            · simp [Complex.log_re, abs_of_neg hneg]
            · simp [Complex.log_im, Complex.arg_ofReal_of_neg hneg]
          have hnorm_le : ‖Complex.log (σ (-(α i)))‖ ≤ ‖Complex.log (σ (α i))‖ := by
            rw [hlogε, Complex.norm_real, Real.norm_eq_abs,
              show Real.log (-r) = (Complex.log (σ (α i))).re by rw [hlogα]; simp]
            exact Complex.abs_re_le_norm _
          refine ⟨by rw [hlogα, hlogε]; simp, by rw [hlogε, Complex.ofReal_im], ?_⟩
          have hht : _root_.NumberField.absLogHeight₁ (-(α i)) =
              _root_.NumberField.absLogHeight₁ (α i) := by
            rw [_root_.NumberField.absLogHeight₁_eq_div, _root_.NumberField.absLogHeight₁_eq_div,
              Height.logHeight₁_neg]
          rw [hht]; exact (max_le_max_left _ (max_le_max_right _ hnorm_le)).trans (hA i)
      set k : ℤ := b 0 * δ 0 + b 1 * δ 1
      have hΛ_eq : (∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))) =
          (∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (ε i))) +
            (k : ℂ) * (Real.pi : ℂ) * Complex.I := by
        simp only [Fin.sum_univ_two, (hsplit 0).1, (hsplit 1).1, k]; push_cast; ring
      by_cases hk : k = 0
      · have hΛ_same : (∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))) =
            ∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (ε i)) := by rw [hΛ_eq, hk]; simp
        simpa only [hΛ_same, Nat.cast_ofNat] using
          matveev_bwShape_two_real_pos σ ε hε_ne (fun i ↦ (hsplit i).2.1) b
            (hΛ_same ▸ hΛ) B hBe hB A (fun i ↦ (hsplit i).2.2)
      · have hΛε_im : (∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (ε i))).im = 0 := by
          rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [(hsplit i).2.1]
        have hnorm_ge1 : 1 ≤ ‖∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))‖ := by
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
          have h1 := Complex.abs_im_le_norm (∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i)))
          have him_eq : (∑ i : Fin 2, (b i : ℂ) * Complex.log (σ (α i))).im =
              (k : ℝ) * Real.pi := by
            rw [hΛ_eq, Complex.add_im, hΛε_im, zero_add]; simp
          rw [him_eq, abs_mul, abs_of_pos Real.pi_pos] at h1
          nlinarith [Real.pi_gt_three]
        have hlog4D : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ) * (D : ℝ)) :=
          Real.log_nonneg (by push_cast; linarith)
        exact (neg_nonpos.mpr (by positivity)).trans (Real.log_nonneg hnorm_ge1)
    · push Not at hσ
      have hmat := matveev_reducedDegree_linearForm_log σ (by norm_num : 1 ≤ 2) α b B A hα hΛ hB
        (hA_to_matveev σ hA)
      rw [matveevReducedDegree_eq_half_finrank_of_im_ne_zero σ hσ,
        matveevReducedAdditiveLowerBoundRHS_def, matveevReducedAdditiveConst_def] at hmat
      have hDred1 : (1 : ℝ) ≤ (D : ℝ) / 2 := by
        rw [← matveevReducedDegree_eq_half_finrank_of_im_ne_zero σ hσ]
        exact one_le_matveevReducedDegree σ
      have hcomp := matveev_rhs_le_bw_shape (D := (D : ℝ))
        (lD := Real.log (Real.exp 1 * ((D : ℝ) / 2))) (A := A)
        (by positivity) (by linarith) hprodA_nn
        (Real.log_nonneg (by nlinarith [Real.exp_one_gt_d9]))
        (Real.log_le_log (by positivity) (by push_cast; nlinarith [Real.exp_one_lt_d9]))
        hlog_eB (matveev_n_le_bw_two_complex
          (one_le_matveevRealityIndex σ α)
          (matveevRealityIndex_le_two σ α))
      have heq : (matveevRealityIndex σ α : ℝ)⁻¹ *
            (Real.exp 1 * ((2 : ℕ) : ℝ) / 2) ^ matveevRealityIndex σ α *
            30 ^ (2 + 3) * ((2 : ℕ) : ℝ) ^ (3.5 : ℝ) * ((D : ℝ) / 2) ^ 2 *
            Real.log (Real.exp 1 * ((D : ℝ) / 2)) * Real.log (Real.exp 1 * B) * (∏ i, A i) =
          ((matveevRealityIndex σ α : ℝ)⁻¹ * (Real.exp 1 * (2 : ℝ) / 2) ^
            matveevRealityIndex σ α * 30 ^ (2 + 3) * (2 : ℝ) ^ (3.5 : ℝ) *
            (1 / 4)) * (D : ℝ) ^ 2 * Real.log (Real.exp 1 * ((D : ℝ) / 2)) *
            Real.log (Real.exp 1 * B) * (∏ i, A i) := by
        simp only [Nat.cast_ofNat]; ring
      exact (neg_le_neg (heq.trans_le (by simpa only [Nat.cast_ofNat] using hcomp))).trans hmat.le
  · have hmat := matveev_linearForm_log σ (by omega) α b B A hα hΛ hB
      (hA_to_matveev σ hA)
    rw [matveevAdditiveLowerBoundRHS_def,
      matveevAdditiveConst_def] at hmat
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hcomp := matveev_rhs_le_bw_shape (D := (D : ℝ)) (lD := Real.log (Real.exp 1 * (D : ℝ)))
      (A := A) (by positivity) (by linarith) hprodA_nn
      (Real.log_nonneg (by nlinarith [Real.exp_one_gt_d9]))
      (Real.log_le_log (by positivity) (by nlinarith [Real.exp_one_lt_d9]))
      hlog_eB (matveev_n_le_bw_n_of_three_le hn3
        (one_le_matveevRealityIndex σ α)
        (matveevRealityIndex_le_two σ α))
    exact (neg_le_neg hcomp).trans hmat.le

end PaperLib.NumberField

end
