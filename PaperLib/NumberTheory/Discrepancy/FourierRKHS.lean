module

public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.ZetaValues

/-!
# Fourier Representation, Diaphony, 1D Identities, and Sobolev RKHS Discrepancy

Fourier-analytic and reproducing-kernel Hilbert space theory of multidimensional $L_2$ star,
extreme, and periodic discrepancies for point configurations in $[0, 1)^d$:

1. **Zinterhof exponential-sum identity and diaphony**: weights $r(\mathbf{k})$, diaphony
   $F_N(\mathcal{P})$, absolute summability, and the exponential-sum representation of
   $(L_{2,N}^{\mathrm{per}}(\mathcal{P}))^2$.
2. **One-dimensional Koksma Parseval identity and comparison**: Koksma's Fourier identity for
   $(L_{2,N}(\mathcal{P}))^2$ and
   $L_{2,N}^{\mathrm{per}}(\mathcal{P}) \le \sqrt{2}\, L_{2,N}(\mathcal{P})$.
3. **One-dimensional periodic--extreme relation and monotone formulas**: the exact identity
   $(L_{2,N}^{\mathrm{per}}(\mathcal{P}))^2 = 2 (L_{2,N}^{\mathrm{extr}}(\mathcal{P}))^2$ and
   closed-form expressions for ordered point sets in $[0, 1)$.
4. **Anchored Sobolev RKHS and Morokoff--Caflisch inequality**: canonical `RKHS` realization of
   $H_d$ on $[0, 1)^d$, its closed extreme subspace $H_d^{\mathrm{extr}} \subseteq H_d$ via
   `RKHS.RKHSSubmodule`, reproducing kernels, worst-case quadrature error identities via
   `RKHS.quadratureErrorCLM`, and $L_{2,N}^{\mathrm{extr}}(\mathcal{P}) \le L_{2,N}(\mathcal{P})$.
-/

@[expose] public section

open MeasureTheory Set Filter
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Real

namespace NumberTheory.Discrepancy

/-! ### 1. Zinterhof Exponential-Sum Identity and Diaphony -/

/-- One-dimensional Zinterhof Fourier weight $r(k)$: $1$ for $k = 0$ and
$2\pi |k| / \sqrt{6}$ for $k \neq 0$. -/
noncomputable def zinterhofWeight1D (k : ℤ) : ℝ :=
  if k = 0 then 1 else 2 * Real.pi * |(k : ℝ)| / Real.sqrt 6

theorem zinterhofWeight1D_def (k : ℤ) :
    zinterhofWeight1D k = if k = 0 then 1 else 2 * Real.pi * |(k : ℝ)| / Real.sqrt 6 := rfl

@[simp, grind =] theorem zinterhofWeight1D_zero : zinterhofWeight1D 0 = 1 := by
  simp [zinterhofWeight1D]

theorem zinterhofWeight1D_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    zinterhofWeight1D k = 2 * Real.pi * |(k : ℝ)| / Real.sqrt 6 := by simp [zinterhofWeight1D, hk]

/-- Every 1D Zinterhof weight is strictly positive. -/
theorem zinterhofWeight1D_pos (k : ℤ) : 0 < zinterhofWeight1D k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [zinterhofWeight1D_of_ne_zero hk]
    have : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk); positivity

@[simp] theorem zinterhofWeight1D_neg (k : ℤ) : zinterhofWeight1D (-k) = zinterhofWeight1D k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [zinterhofWeight1D_of_ne_zero (neg_ne_zero.mpr hk), zinterhofWeight1D_of_ne_zero hk]; simp

/-- Multidimensional Zinterhof Fourier weight $r(\mathbf{k}) = \prod_{i=1}^d r(k_i)$. -/
noncomputable def zinterhofWeight {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ∏ i : Fin d, zinterhofWeight1D (k i)

theorem zinterhofWeight_def {d : ℕ} (k : Fin d → ℤ) :
    zinterhofWeight k = ∏ i : Fin d, zinterhofWeight1D (k i) := rfl

@[simp, grind =] theorem zinterhofWeight_zero (d : ℕ) :
    zinterhofWeight (0 : Fin d → ℤ) = 1 := by simp [zinterhofWeight]

/-- Every multidimensional Zinterhof weight is strictly positive. -/
theorem zinterhofWeight_pos {d : ℕ} (k : Fin d → ℤ) : 0 < zinterhofWeight k :=
  Finset.prod_pos fun i _ ↦ zinterhofWeight1D_pos (k i)

@[simp] theorem zinterhofWeight_neg {d : ℕ} (k : Fin d → ℤ) :
    zinterhofWeight (-k) = zinterhofWeight k := by simp [zinterhofWeight]

/-- Classical Zinterhof diaphony
$F_N(\mathcal{P}) = \left(\frac{1}{N^2} \sum_{\mathbf{k} \in \mathbb{Z}^d \setminus \{\mathbf{0}\}}
\frac{1}{r(\mathbf{k})^2} \left|\sum_{h=0}^{N-1} e^{2\pi i \mathbf{k} \cdot \mathbf{x}_h}\right|^2
\right)^{1/2}$. -/
noncomputable def diaphony {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ) ^ 2) *
    ∑' k : {k : Fin d → ℤ // k ≠ 0}, (1 / (zinterhofWeight k.val) ^ 2) *
      ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin d, (k.val i : ℝ) * P h i))‖ ^ 2)

theorem diaphony_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    diaphony P =
      Real.sqrt ((1 / (N : ℝ) ^ 2) *
        ∑' k : {k : Fin d → ℤ // k ≠ 0}, (1 / (zinterhofWeight k.val) ^ 2) *
          ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
            (∑ i : Fin d, (k.val i : ℝ) * P h i))‖ ^ 2) := rfl

/-- Nonnegativity of Zinterhof diaphony. -/
theorem diaphony_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) : 0 ≤ diaphony P :=
  Real.sqrt_nonneg _

private lemma norm_sum_exp_two_pi_I_le {N : ℕ} (θ : Fin N → ℝ) :
    ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I * (θ h : ℝ))‖ ≤ N :=
  calc ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I * (θ h : ℝ))‖
      ≤ ∑ h : Fin N, ‖Complex.exp (2 * Real.pi * Complex.I * (θ h : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _ : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun h _ ↦ by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ h : ℝ) =
            ((2 * Real.pi * θ h : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    _ = N := by simp

private lemma one_div_zinterhofWeight1D_sq_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    1 / (zinterhofWeight1D k) ^ 2 = 3 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
  rw [zinterhofWeight1D_of_ne_zero hk, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    one_div_div, mul_pow, mul_pow, sq_abs]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hk' : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hk)
  field_simp [hpi, hk']; ring

private lemma summable_one_div_zinterhofWeight1D_sq :
    Summable fun k : ℤ ↦ 1 / (zinterhofWeight1D k) ^ 2 := by
  have hbase : Summable fun k : ℤ ↦ (3 / (2 * Real.pi ^ 2)) * (1 / (k : ℝ) ^ 2) :=
    ((Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)).mul_left _
  have hdiff : Summable fun k : ℤ ↦
      1 / (zinterhofWeight1D k) ^ 2 - (3 / (2 * Real.pi ^ 2)) * (1 / (k : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun k hk ↦ by
      rw [one_div_zinterhofWeight1D_sq_of_ne_zero (Finset.notMem_singleton.mp hk)]; ring
  simpa using hdiff.add hbase

private lemma hasSum_zinterhof1D_complex {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℤ ↦ ((1 / (zinterhofWeight1D k) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)))
      (((3 * (1 / 2 - |u| + u ^ 2) : ℝ) : ℂ)) := by
  have hcore : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      HasSum (fun k : ℤ ↦ ((1 / (zinterhofWeight1D k) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))
        (((3 * (1 / 2 - x + x ^ 2) : ℝ) : ℂ)) := fun {x} hx ↦ by
    have hB := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl hx).mul_left
      ((3 / (2 * Real.pi ^ 2) : ℝ) : ℂ)
    rw [show ((3 / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
        (-(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ) *
          (bernoulliFun 2 x : ℂ)) = (((3 * (x ^ 2 - x + 1 / 6) : ℝ) : ℂ)) by
      rw [bernoulliFun_two]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; rw [mul_pow, mul_pow, Complex.I_sq]; norm_num [Nat.factorial]
      field_simp [hpi]; ring] at hB
    convert (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).add hB using 1
    · ext k; by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, zero_add, AddCircle.fourier_coe_apply, Complex.ofReal_one,
          div_one,
          one_div_zinterhofWeight1D_sq_of_ne_zero hk]; push_cast; ring
    · push_cast; ring
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]; exact hcore ⟨hu0, hu.2⟩
  · have h := hcore (x := u + 1) ⟨by linarith [hu.1], by linarith⟩
    rw [show (((3 * (1 / 2 - (u + 1) + (u + 1) ^ 2) : ℝ) : ℂ)) =
        (((3 * (1 / 2 - |u| + u ^ 2) : ℝ) : ℂ)) by
      rw [abs_of_nonpos hu0]; push_cast; ring] at h
    refine h.congr_fun fun k ↦ congrArg _ ?_
    rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma hasSum_fin_prod_complex {d : ℕ} (f : Fin d → ℤ → ℂ) (s : Fin d → ℂ)
    (hf : ∀ i, HasSum (f i) (s i)) (hfn : ∀ i, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun k : Fin d → ℤ ↦ ∏ i : Fin d, f i (k i)) (∏ i : Fin d, s i) ∧
      Summable (fun k : Fin d → ℤ ↦ ‖∏ i : Fin d, f i (k i)‖) := by
  induction d with
  | zero =>
    have hsum : HasSum (fun _ : Fin 0 → ℤ ↦ (1 : ℂ)) 1 := by
      convert hasSum_fintype (fun _ : Fin 0 → ℤ ↦ (1 : ℂ)); simp
    exact ⟨by simpa only [Finset.univ_eq_empty, Finset.prod_empty] using hsum,
      (hasSum_fintype (fun _ : Fin 0 → ℤ ↦ (1 : ℝ))).summable.congr fun _ ↦ by simp⟩
  | succ d ih =>
    obtain ⟨ihSum, ihNorm⟩ := ih (fun i ↦ f i.succ) (fun i ↦ s i.succ)
      (fun i ↦ hf i.succ) (fun i ↦ hfn i.succ)
    have hmulNorm : Summable fun p : ℤ × (Fin d → ℤ) ↦
        ‖f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)‖ := (hfn 0).mul_norm ihNorm
    have hmulSum : HasSum (fun p : ℤ × (Fin d → ℤ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))
        (s 0 * ∏ i : Fin d, s i.succ) := by
      have htsum := tsum_mul_tsum_of_summable_norm (hfn 0) ihNorm
      rw [(hf 0).tsum_eq, ihSum.tsum_eq] at htsum
      rw [htsum]; exact (Summable.of_norm hmulNorm).hasSum
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun k ↦ (k 0, fun i ↦ k i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl }
    have hcomp (k : Fin (d + 1) → ℤ) :
        ∏ i : Fin (d + 1), f i (k i) = f 0 (e k).1 * ∏ i : Fin d, f i.succ ((e k).2 i) :=
      Fin.prod_univ_succ fun i ↦ f i (k i)
    refine ⟨?_, (e.summable_iff.mpr hmulNorm).congr fun k ↦ congrArg norm (hcomp k).symm⟩
    rw [Fin.prod_univ_succ]
    exact (e.hasSum_iff.mpr hmulSum).congr_fun fun k ↦ hcomp k

private lemma one_div_zinterhofWeight_sq_eq_prod {d : ℕ} (k : Fin d → ℤ) :
    1 / (zinterhofWeight k) ^ 2 = ∏ i : Fin d, (1 / (zinterhofWeight1D (k i)) ^ 2) := by
  rw [zinterhofWeight_def, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (one_div _).symm

private lemma summable_one_div_zinterhofWeight_sq (d : ℕ) :
    Summable fun k : Fin d → ℤ ↦ 1 / (zinterhofWeight k) ^ 2 := by
  have h1 : ∀ _ : Fin d, HasSum (fun n : ℤ ↦ ((1 / (zinterhofWeight1D n) ^ 2 : ℝ) : ℂ))
      ((∑' n : ℤ, 1 / (zinterhofWeight1D n) ^ 2 : ℝ) : ℂ) := fun _ ↦
    Complex.hasSum_ofReal.mpr summable_one_div_zinterhofWeight1D_sq.hasSum
  have h1n : ∀ _ : Fin d,
      Summable fun n : ℤ ↦ ‖((1 / (zinterhofWeight1D n) ^ 2 : ℝ) : ℂ)‖ := fun _ ↦
    summable_one_div_zinterhofWeight1D_sq.congr fun n ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity [zinterhofWeight1D_pos n])]
  refine (hasSum_fin_prod_complex (d := d)
    (fun _ n ↦ ((1 / (zinterhofWeight1D n) ^ 2 : ℝ) : ℂ)) _ h1 h1n).2.congr fun k ↦ ?_
  rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
    ← one_div_zinterhofWeight_sq_eq_prod, abs_of_pos (by positivity [zinterhofWeight_pos k])]

/-- Absolute summability of the Zinterhof exponential-sum series for every point configuration
$\mathcal{P} : \mathrm{Fin}\,N \to \mathbb{R}^d$. -/
theorem summable_zinterhof_exp {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    Summable fun k : {k : Fin d → ℤ // k ≠ 0} ↦
      (1 / (zinterhofWeight k.val) ^ 2) *
        ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin d, (k.val i : ℝ) * P h i))‖ ^ 2 := by
  have hnn (k : Fin d → ℤ) : 0 ≤ 1 / (zinterhofWeight k) ^ 2 :=
    div_nonneg zero_le_one (sq_nonneg _)
  have hbd (k : Fin d → ℤ) :
      ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin d, (k i : ℝ) * P h i))‖ ≤ N :=
    norm_sum_exp_two_pi_I_le fun h ↦ ∑ i : Fin d, (k i : ℝ) * P h i
  have hall : Summable fun k : Fin d → ℤ ↦
      (1 / (zinterhofWeight k) ^ 2) *
        ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin d, (k i : ℝ) * P h i))‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hnn k) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd k) 2) (hnn k))
      ((summable_one_div_zinterhofWeight_sq d).mul_right ((N : ℝ) ^ 2))
  exact hall.subtype _

/-- Zinterhof's exponential-sum identity: for every point configuration $\mathcal{P}$ in $[0, 1)^d$,
$(L_{2,N}^{\mathrm{per}}(\mathcal{P}))^2 = \frac{1}{3^d}
\sum_{\mathbf{k} \in \mathbb{Z}^d \setminus \{\mathbf{0}\}} \frac{1}{r(\mathbf{k})^2}
\left|\sum_{h=0}^{N-1} e^{2\pi i \mathbf{k} \cdot \mathbf{x}_h}\right|^2$. -/
theorem l2PeriodicDiscrepancySq_eq_tsum_exp {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2PeriodicDiscrepancySq P =
      (1 / (3 : ℝ) ^ d) *
        ∑' k : {k : Fin d → ℤ // k ≠ 0}, (1 / (zinterhofWeight k.val) ^ 2) *
          ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
            (∑ i : Fin d, (k.val i : ℝ) * P h i))‖ ^ 2 := by
  let g (k : Fin d → ℤ) : ℝ :=
    (1 / (zinterhofWeight k) ^ 2) *
      ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin d, (k i : ℝ) * P h i))‖ ^ 2
  have hpair (h l : Fin N) :
      HasSum (fun k : Fin d → ℤ ↦ ((1 / (zinterhofWeight k) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin d, (k i : ℝ) * (P h i - P l i))))
        (((3 : ℝ) ^ d * ∏ i : Fin d,
          (1 / 2 - |P h i - P l i| + (P h i - P l i) ^ 2) : ℝ) : ℂ) := by
    have h1 : ∀ i : Fin d, HasSum
        (fun n : ℤ ↦ ((1 / (zinterhofWeight1D n) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((P h i - P l i : ℝ) : ℂ)))
        (((3 * (1 / 2 - |P h i - P l i| + (P h i - P l i) ^ 2) : ℝ) : ℂ)) := fun i ↦
      hasSum_zinterhof1D_complex
        ⟨by linarith [(mem_unitCube.mp (hP h) i).1, (mem_unitCube.mp (hP l) i).2],
          by linarith [(mem_unitCube.mp (hP h) i).2, (mem_unitCube.mp (hP l) i).1]⟩
    have h1n : ∀ i : Fin d, Summable fun n : ℤ ↦
        ‖((1 / (zinterhofWeight1D n) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((P h i - P l i : ℝ) : ℂ))‖ :=
      fun i ↦ summable_one_div_zinterhofWeight1D_sq.congr fun n ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity [zinterhofWeight1D_pos n]),
          show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((P h i - P l i : ℝ) : ℂ) =
            ((2 * Real.pi * (n : ℝ) * (P h i - P l i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    convert (hasSum_fin_prod_complex _ _ h1 h1n).1 using 1
    · ext k
      rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← one_div_zinterhofWeight_sq_eq_prod,
        ← Complex.exp_sum]
      congr 2; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  have hsum_all : HasSum (fun k : Fin d → ℤ ↦ (g k : ℂ))
      (((3 : ℝ) ^ d * ∑ h : Fin N, ∑ l : Fin N,
        ∏ i : Fin d, (1 / 2 - |P h i - P l i| + (P h i - P l i) ^ 2) : ℝ) : ℂ) := by
    convert (hasSum_sum (s := Finset.univ) fun h _ ↦
      hasSum_sum (s := Finset.univ) fun l _ ↦ hpair h l) using 1
    · ext k
      simp only [g, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_conj, show starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I *
          (∑ i : Fin d, (k i : ℝ) * P l i : ℝ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (k i : ℝ) * P l i : ℝ)) by
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring,
        ← Complex.exp_add]
      congr 2; push_cast
      rw [← mul_neg, ← mul_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · push_cast; simp_rw [Finset.mul_sum]
  have hsum_real := Complex.hasSum_ofReal.mp hsum_all
  have htsum_eq := hsum_real.tsum_eq
  have htsum_split : ∑' k : Fin d → ℤ, g k = g 0 + ∑' k : {k : Fin d → ℤ // k ≠ 0}, g k.val := by
    rw [hsum_real.summable.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)]; congr 1
    have hsupp : Function.support (fun k : Fin d → ℤ ↦ if k = 0 then 0 else g k) ⊆
        {k : Fin d → ℤ | k ≠ 0} := fun k hk h0 ↦ hk (by simp [h0])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    exact tsum_congr fun k ↦ by simp [ite_eq_right_iff.mpr fun h ↦ absurd h k.property]
  rw [htsum_split, show g 0 = (N : ℝ) ^ 2 by simp [g]] at htsum_eq
  rw [l2PeriodicDiscrepancySq_eq_warnock hP]
  have h3pos : (3 : ℝ) ^ d ≠ 0 := by positivity
  set S : ℝ := ∑ h : Fin N, ∑ l : Fin N,
      ∏ i : Fin d, (1 / 2 - |P h i - P l i| + (P h i - P l i) ^ 2)
  rw [show S = ((N : ℝ) ^ 2 + ∑' k : {k : Fin d → ℤ // k ≠ 0}, g k.val) / (3 : ℝ) ^ d by
    rw [eq_div_iff h3pos]; linarith]; ring

/-- Exact proportionality between periodic $L_2$ discrepancy and Zinterhof diaphony for every
nonempty point configuration in $[0, 1)^d$. -/
theorem l2PeriodicDiscrepancy_eq_diaphony {d N : ℕ} (hN : 1 ≤ N) {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2PeriodicDiscrepancy P = (N : ℝ) / Real.sqrt ((3 : ℝ) ^ d) * diaphony P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  have htsum_nn : 0 ≤ ∑' k : {k : Fin d → ℤ // k ≠ 0}, (1 / (zinterhofWeight k.val) ^ 2) *
      ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin d, (k.val i : ℝ) * P h i))‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _)
  have hsq : (l2PeriodicDiscrepancy P) ^ 2 =
      ((N : ℝ) / Real.sqrt ((3 : ℝ) ^ d) * diaphony P) ^ 2 := by
    rw [l2PeriodicDiscrepancy_sq, l2PeriodicDiscrepancySq_eq_tsum_exp hP, mul_pow, div_pow,
      Real.sq_sqrt h3pos.le, diaphony_def, Real.sq_sqrt (mul_nonneg (by positivity) htsum_nn)]
    have hNne : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hNpos.ne'
    field_simp [hNne, h3pos.ne']
  have hRHS : 0 ≤ (N : ℝ) / Real.sqrt ((3 : ℝ) ^ d) * diaphony P :=
    mul_nonneg (div_nonneg hNpos.le (Real.sqrt_nonneg _)) (diaphony_nonneg P)
  nlinarith [l2PeriodicDiscrepancy_nonneg P, hRHS]

/-! ### 2. One-Dimensional Koksma Parseval Identity and Periodic-to-Star Bound -/

/-- Summability of Koksma's one-dimensional exponential series over $\mathbb{N}_+$. -/
theorem summable_koksma_exp {N : ℕ} (P : Fin N → Fin 1 → ℝ) :
    Summable fun k : ℕ+ ↦
      (1 / ((k : ℕ) : ℝ) ^ 2) *
        ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
          ((k : ℕ) : ℝ) * P h 0)‖ ^ 2 := by
  have hbase : Summable fun k : ℕ+ ↦ (1 / ((k : ℕ) : ℝ) ^ 2) * ((N : ℝ) ^ 2) :=
    (((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective
      Subtype.val_injective).mul_right _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)) hbase
  simpa only [Complex.ofReal_mul, mul_assoc] using
    norm_sum_exp_two_pi_I_le (fun h : Fin N ↦ ((k : ℕ) : ℝ) * P h 0)

/-- One-dimensional periodic $L_2$ discrepancy written as a series over positive integers
$\mathbb{N}_+$. -/
theorem l2PeriodicDiscrepancySq_one_eq_tsum_pnat {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) :
    l2PeriodicDiscrepancySq P =
      (1 / Real.pi ^ 2) * ∑' k : ℕ+,
        (1 / ((k : ℕ) : ℝ) ^ 2) *
          ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
            ((k : ℕ) : ℝ) * P h 0)‖ ^ 2 := by
  rw [l2PeriodicDiscrepancySq_eq_tsum_exp hP]
  let e : (ℕ+ ⊕ ℕ+) ≃ {k : Fin 1 → ℤ // k ≠ 0} :=
    { toFun := Sum.elim
        (fun k ↦ ⟨fun _ ↦ (k : ℤ), fun h ↦ k.ne_zero (by simpa using congr_fun h 0)⟩)
        (fun k ↦ ⟨fun _ ↦ -(k : ℤ), fun h ↦ k.ne_zero (by simpa using congr_fun h 0)⟩)
      invFun := fun k ↦
        if h : 0 < k.val 0 then Sum.inl ⟨(k.val 0).toNat, by lia⟩
        else Sum.inr ⟨(-k.val 0).toNat, by
          have : k.val 0 ≠ 0 := fun h0 ↦ k.property (funext fun i ↦ by fin_cases i; exact h0); lia⟩
      left_inv := fun x ↦ by
        cases x with
        | inl k =>
          dsimp only [Sum.elim_inl]; split_ifs with h
          · exact congrArg Sum.inl (Subtype.ext (Int.toNat_natCast k))
          · exact absurd (Int.natCast_pos.mpr k.pos) h
        | inr k =>
          dsimp only [Sum.elim_inr]; split_ifs with h
          · lia
          · exact congrArg Sum.inr (Subtype.ext (by simp only [neg_neg, Int.toNat_natCast]; rfl))
      right_inv := fun k ↦ by
        apply Subtype.ext; ext i; fin_cases i; dsimp only; split_ifs with hpos
        · exact Int.toNat_of_nonneg hpos.le
        · have : k.val 0 ≠ 0 := fun h0 ↦ k.property (funext fun j ↦ by fin_cases j; exact h0)
          have h1 : ((-k.val 0).toNat : ℤ) = -k.val 0 := Int.toNat_of_nonneg (by lia)
          change -(((-k.val 0).toNat : ℤ)) = k.val 0; linarith }
  let F (k : {k : Fin 1 → ℤ // k ≠ 0}) : ℝ :=
    (1 / (zinterhofWeight k.val) ^ 2) *
      ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin 1, (k.val i : ℝ) * P h i))‖ ^ 2
  change (1 / (3 : ℝ) ^ 1) * ∑' k, F k = _
  rw [← e.tsum_eq F]
  have hsum_e : Summable (F ∘ e) := (summable_zinterhof_exp P).comp_injective e.injective
  rw [show (∑' c : ℕ+ ⊕ ℕ+, F (e c)) = ∑' c, (F ∘ e) c from rfl,
    Summable.tsum_sum (hsum_e.comp_injective Sum.inl_injective)
      (hsum_e.comp_injective Sum.inr_injective)]
  have hpos (k : ℕ+) : (F ∘ e) (Sum.inl k) = (3 / (2 * Real.pi ^ 2)) *
      ((1 / ((k : ℕ) : ℝ) ^ 2) *
        ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℝ) * P h 0)‖ ^ 2) := by
    simp only [Function.comp_apply, F, e, Equiv.coe_fn_mk, Sum.elim_inl, zinterhofWeight_def,
      Fin.prod_univ_one, Fin.sum_univ_one, Int.cast_natCast,
      one_div_zinterhofWeight1D_sq_of_ne_zero (Int.natCast_ne_zero.mpr k.ne_zero)]
    simp_rw [show ∀ h : Fin N, 2 * (Real.pi : ℂ) * Complex.I * (((k : ℕ) : ℝ) * P h 0 : ℝ) =
      2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℝ) * P h 0 by intro; push_cast; ring]; ring
  have hneg (k : ℕ+) : (F ∘ e) (Sum.inr k) = (F ∘ e) (Sum.inl k) := by
    simp only [Function.comp_apply, F, e, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
      zinterhofWeight_def, Fin.prod_univ_one, Fin.sum_univ_one, Int.cast_neg, zinterhofWeight1D_neg]
    congr 2; rw [← Complex.norm_conj, map_sum]; congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  simp_rw [hneg, hpos, tsum_mul_left]; ring

private lemma sum_periodic_1d_warnock {N : ℕ} (x : Fin N → ℝ) :
    ∑ h : Fin N, ∑ l : Fin N, (1 / 2 - |x h - x l| + (x h - x l) ^ 2) =
      (N : ℝ) ^ 2 / 2 - (∑ h : Fin N, ∑ l : Fin N, |x h - x l|) +
        2 * (N : ℝ) * (∑ h : Fin N, (x h) ^ 2) - 2 * (∑ h : Fin N, x h) ^ 2 := by
  have hsq : ∑ h : Fin N, ∑ l : Fin N, (x h - x l) ^ 2 =
      2 * (N : ℝ) * (∑ h : Fin N, (x h) ^ 2) - 2 * (∑ h : Fin N, x h) ^ 2 := by
    simp_rw [show ∀ h l : Fin N, (x h - x l) ^ 2 = (x h) ^ 2 - 2 * (x h * x l) + (x l) ^ 2 by
        intros; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hsq]; ring

private lemma l2StarDiscrepancySq_one_eq_half_periodic_add {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) :
    l2StarDiscrepancySq P =
      (∑ h : Fin N, (1 / 2 - P h 0)) ^ 2 + (1 / 2 : ℝ) * l2PeriodicDiscrepancySq P := by
  rw [l2StarDiscrepancySq_eq_warnock hP, l2PeriodicDiscrepancySq_eq_warnock hP]
  simp only [pow_one, Fin.prod_univ_one]
  set S1 : ℝ := ∑ h : Fin N, P h 0
  set S2 : ℝ := ∑ h : Fin N, (P h 0) ^ 2
  set Sab : ℝ := ∑ h : Fin N, ∑ l : Fin N, |P h 0 - P l 0|
  have h1 : ∑ h : Fin N, (1 / 2 - P h 0) = (N : ℝ) / 2 - S1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have h2 : ∑ h : Fin N, (1 - (P h 0) ^ 2) = (N : ℝ) - S2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have h3 : ∑ h : Fin N, ∑ l : Fin N, (1 - max (P h 0) (P l 0)) =
      (N : ℝ) ^ 2 - (N : ℝ) * S1 - (1 / 2 : ℝ) * Sab := by
    have hpt (h l : Fin N) : 1 - max (P h 0) (P l 0) =
        1 - (1 / 2 : ℝ) * P h 0 - (1 / 2 : ℝ) * P l 0 - (1 / 2 : ℝ) * |P h 0 - P l 0| := by
      rw [max_def_lt]; split_ifs with hlt
      · rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; simp only [S1, Sab]; ring
  rw [h1, h2, h3, sum_periodic_1d_warnock (fun h ↦ P h 0)]; ring

/-- Koksma's one-dimensional Parseval formula for the squared $L_2$ star discrepancy of any
configuration in $[0, 1)$. -/
theorem l2StarDiscrepancySq_one_eq_koksma {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) :
    l2StarDiscrepancySq P =
      (∑ h : Fin N, (1 / 2 - P h 0)) ^ 2 +
        (1 / (2 * Real.pi ^ 2)) * ∑' k : ℕ+,
          (1 / ((k : ℕ) : ℝ) ^ 2) *
            ‖∑ h : Fin N, Complex.exp (2 * Real.pi * Complex.I *
              ((k : ℕ) : ℝ) * P h 0)‖ ^ 2 := by
  rw [l2StarDiscrepancySq_one_eq_half_periodic_add hP, l2PeriodicDiscrepancySq_one_eq_tsum_pnat hP]
  ring

/-- In dimension one, $L_{2,N}^{\mathrm{per}}(\mathcal{P}) \le \sqrt{2}\, L_{2,N}(\mathcal{P})$
for every configuration in $[0, 1)$. -/
theorem l2PeriodicDiscrepancy_le_sqrt_two_mul_star {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) :
    l2PeriodicDiscrepancy P ≤ Real.sqrt 2 * l2StarDiscrepancy P := by
  rw [l2PeriodicDiscrepancy_def, l2StarDiscrepancy_def,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by
    linarith [l2StarDiscrepancySq_one_eq_half_periodic_add hP,
      sq_nonneg (∑ h : Fin N, (1 / 2 - P h 0))])

/-! ### 3. One-Dimensional Exact Periodic--Extreme Relation and Monotone Formulas -/

/-- In dimension one, $(L_{2,N}^{\mathrm{per}}(\mathcal{P}))^2 =
2 (L_{2,N}^{\mathrm{extr}}(\mathcal{P}))^2$ for every point configuration in $[0, 1)$. -/
theorem l2PeriodicDiscrepancySq_one_eq_two_mul_extreme {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) :
    l2PeriodicDiscrepancySq P = 2 * l2ExtremeDiscrepancySq P := by
  rw [l2PeriodicDiscrepancySq_eq_warnock hP, l2ExtremeDiscrepancySq_eq_warnock hP]
  simp only [pow_one, Fin.prod_univ_one]
  set S1 : ℝ := ∑ h : Fin N, P h 0
  set S2 : ℝ := ∑ h : Fin N, (P h 0) ^ 2
  set Sab : ℝ := ∑ h : Fin N, ∑ l : Fin N, |P h 0 - P l 0|
  have hlin : ∑ h : Fin N, P h 0 * (1 - P h 0) = S1 - S2 := by
    simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]; rfl
  have hmin : ∑ h : Fin N, ∑ l : Fin N, (min (P h 0) (P l 0) - P h 0 * P l 0) =
      (N : ℝ) * S1 - (1 / 2 : ℝ) * Sab - S1 ^ 2 := by
    have hpt (h l : Fin N) : min (P h 0) (P l 0) - P h 0 * P l 0 =
        (1 / 2 : ℝ) * P h 0 + (1 / 2 : ℝ) * P l 0 - (1 / 2 : ℝ) * |P h 0 - P l 0| -
          P h 0 * P l 0 := by
      rw [min_def]; split_ifs with hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [abs_of_pos (sub_pos.mpr (not_le.mp hle))]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [S1, Sab]; ring
  rw [hlin, hmin, sum_periodic_1d_warnock (fun h ↦ P h 0)]; ring

/-- In dimension one, $L_{2,N}^{\mathrm{per}}(\mathcal{P}) =
\sqrt{2}\, L_{2,N}^{\mathrm{extr}}(\mathcal{P})$ for every point configuration in $[0, 1)$. -/
theorem l2PeriodicDiscrepancy_one_eq_sqrt_two_mul_extreme {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) :
    l2PeriodicDiscrepancy P = Real.sqrt 2 * l2ExtremeDiscrepancy P := by
  rw [l2PeriodicDiscrepancy_def, l2ExtremeDiscrepancy_def,
    l2PeriodicDiscrepancySq_one_eq_two_mul_extreme hP,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sum_abs_sub_of_monotone {N : ℕ} {x : Fin N → ℝ} (hmono : Monotone x) :
    ∑ n : Fin N, ∑ m : Fin N, |x n - x m| =
      4 * ∑ n : Fin N, (n.val : ℝ) * x n - 2 * ((N : ℝ) - 1) * ∑ n : Fin N, x n := by
  have hsplit : ∑ n : Fin N, ∑ m : Fin N, |x n - x m| =
      ∑ n : Fin N, ∑ m : Fin N, (if m < n then x n - x m else 0) +
      ∑ n : Fin N, ∑ m : Fin N, (if n < m then x m - x n else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero,
        abs_of_nonneg (sub_nonneg.mpr (hmono hlt.le))]
    · simp
    · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add,
        abs_of_nonpos (sub_nonpos.mpr (hmono hgt.le))]; ring
  rw [hsplit, Finset.sum_comm (f := fun n m ↦ if n < m then x m - x n else 0), ← two_mul]
  have hsp : ∑ n : Fin N, ∑ m : Fin N, (if m < n then x n - x m else 0) =
      (∑ n : Fin N, ∑ m : Fin N, if m < n then x n else 0) -
        (∑ n : Fin N, ∑ m : Fin N, if m < n then x m else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  have h1 : ∑ n : Fin N, ∑ m : Fin N, (if m < n then x n else 0) =
      ∑ n : Fin N, (n.val : ℝ) * x n := Finset.sum_congr rfl fun n _ ↦ by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin N ↦ m < n) = Finset.Iio n by
      ext; simp, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have h2 : ∑ n : Fin N, ∑ m : Fin N, (if m < n then x m else 0) =
      ((N : ℝ) - 1) * ∑ m : Fin N, x m - ∑ m : Fin N, (m.val : ℝ) * x m := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ m : Fin N, ∑ n : Fin N, (if m < n then x m else 0) =
        ((N : ℝ) - 1) * x m - (m.val : ℝ) * x m by
      intro m; have hm := m.isLt
      rw [← Finset.sum_filter, show (Finset.univ.filter fun n : Fin N ↦ m < n) = Finset.Ioi m by
        ext; simp, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul,
        Nat.cast_sub (by lia : m.val ≤ N - 1), Nat.cast_sub (by lia : 1 ≤ N), Nat.cast_one]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsp, h1, h2]; ring

/-- Closed-form one-dimensional periodic $L_2$ discrepancy formula for monotone point
configurations $x_0 \le x_1 \le \cdots \le x_{N-1}$ in $[0, 1)$. -/
theorem l2PeriodicDiscrepancySq_one_of_monotone {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) (hmono : Monotone fun k ↦ P k 0) :
    l2PeriodicDiscrepancySq P =
      (N : ℝ) ^ 2 / 6 + ∑ n : Fin N, ∑ m : Fin N, (P n 0 - P m 0) ^ 2 -
        4 * ∑ n : Fin N, (n.val : ℝ) * P n 0 +
        2 * ((N : ℝ) - 1) * ∑ n : Fin N, P n 0 := by
  rw [l2PeriodicDiscrepancySq_eq_warnock hP]; simp only [pow_one, Fin.prod_univ_one]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [sum_abs_sub_of_monotone hmono]; ring

/-- Closed-form one-dimensional extreme $L_2$ discrepancy formula for monotone point
configurations $x_0 \le x_1 \le \cdots \le x_{N-1}$ in $[0, 1)$. -/
theorem l2ExtremeDiscrepancySq_one_of_monotone {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) (hmono : Monotone fun k ↦ P k 0) :
    l2ExtremeDiscrepancySq P =
      (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / 6 + ∑ n : Fin N, ∑ m : Fin N, (P n 0 - P m 0) ^ 2 -
        4 * ∑ n : Fin N, (n.val : ℝ) * P n 0 +
        2 * ((N : ℝ) - 1) * ∑ n : Fin N, P n 0) := by
  linarith [l2PeriodicDiscrepancySq_one_eq_two_mul_extreme hP,
    l2PeriodicDiscrepancySq_one_of_monotone hP hmono]

/-- Centered pairwise-difference formula for the one-dimensional extreme $L_2$ discrepancy of a
nonempty monotone configuration $x_0 \le x_1 \le \cdots \le x_{N-1}$ in $[0, 1)$. -/
theorem l2ExtremeDiscrepancySq_one_eq_twelfth_add_of_monotone {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ k, P k ∈ unitCube 1) (hmono : Monotone fun k ↦ P k 0) :
    l2ExtremeDiscrepancySq P =
      1 / 12 + (1 / 2 : ℝ) * ∑ n : Fin N, ∑ m : Fin N,
        (P n 0 - P m 0 - ((n.val : ℝ) - (m.val : ℝ)) / (N : ℝ)) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hsum_idx : ∑ n : Fin N, (n.val : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have h2 := congrArg (fun k : ℕ ↦ (k : ℝ)) (Finset.sum_range_id_mul_two N)
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ)) N]
    push_cast [Nat.cast_sub hN] at h2; linarith
  have hsum_sq_idx : ∑ n : Fin N, ((n.val : ℝ) ^ 2) =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
    have hnat : ∀ k : ℕ, 6 * ∑ i ∈ Finset.range k, (i : ℝ) ^ 2 =
        (k : ℝ) * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ) ^ 2) N]; linarith [hnat N]
  have hdiff_sq : ∑ n : Fin N, ∑ m : Fin N, ((n.val : ℝ) - (m.val : ℝ)) ^ 2 =
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 6 := by
    simp_rw [show ∀ n m : Fin N, ((n.val : ℝ) - (m.val : ℝ)) ^ 2 =
        (n.val : ℝ) ^ 2 - 2 * ((n.val : ℝ) * (m.val : ℝ)) + (m.val : ℝ) ^ 2 by intros; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      hsum_idx, hsum_sq_idx]; ring
  have hcross : ∑ n : Fin N, ∑ m : Fin N, (P n 0 - P m 0) * ((n.val : ℝ) - (m.val : ℝ)) =
      2 * (N : ℝ) * ∑ n : Fin N, (n.val : ℝ) * P n 0 -
        (N : ℝ) * ((N : ℝ) - 1) * ∑ n : Fin N, P n 0 := by
    simp_rw [show ∀ n m : Fin N, (P n 0 - P m 0) * ((n.val : ℝ) - (m.val : ℝ)) =
        (n.val : ℝ) * P n 0 - P n 0 * (m.val : ℝ) - (n.val : ℝ) * P m 0 +
          (m.val : ℝ) * P m 0 by intros; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsum_idx]; ring
  have hquad : ∑ n : Fin N, ∑ m : Fin N,
      (P n 0 - P m 0 - ((n.val : ℝ) - (m.val : ℝ)) / (N : ℝ)) ^ 2 =
      (∑ n : Fin N, ∑ m : Fin N, (P n 0 - P m 0) ^ 2) -
        (2 / (N : ℝ)) * (∑ n : Fin N, ∑ m : Fin N,
          (P n 0 - P m 0) * ((n.val : ℝ) - (m.val : ℝ))) +
        (1 / (N : ℝ) ^ 2) * ∑ n : Fin N, ∑ m : Fin N, ((n.val : ℝ) - (m.val : ℝ)) ^ 2 := by
    simp_rw [show ∀ n m : Fin N,
        (P n 0 - P m 0 - ((n.val : ℝ) - (m.val : ℝ)) / (N : ℝ)) ^ 2 = (P n 0 - P m 0) ^ 2 -
          (2 / (N : ℝ)) * ((P n 0 - P m 0) * ((n.val : ℝ) - (m.val : ℝ))) +
          (1 / (N : ℝ) ^ 2) * ((n.val : ℝ) - (m.val : ℝ)) ^ 2 by intros; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [l2ExtremeDiscrepancySq_one_of_monotone hP hmono, hquad, hcross, hdiff_sq]
  field_simp [hNne]; ring

/-! ### 4. Anchored Sobolev RKHS and the Morokoff--Caflisch Inequality -/

/-- The anchored Sobolev reproducing kernel Hilbert space $H_d$ on $[0, 1)^d$, canonically
realized by its mixed-derivative $L^2([0, 1)^d)$ carrier via
$f(x) = \int_{[x, \mathbf{1}) \cap [0, 1)^d} g(t)\,dt$. -/
@[ext]
structure AnchoredSobolevSpace (d : ℕ) where
  /-- The underlying $L^2([0, 1)^d)$ mixed derivative representing an element of $H_d$. -/
  toLp : Lp ℝ 2 (volume.restrict (unitCube d))

namespace AnchoredSobolevSpace

noncomputable instance instZero (d : ℕ) : Zero (AnchoredSobolevSpace d) := ⟨⟨0⟩⟩

noncomputable instance instAdd (d : ℕ) : Add (AnchoredSobolevSpace d) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩

noncomputable instance instNeg (d : ℕ) : Neg (AnchoredSobolevSpace d) := ⟨fun f ↦ ⟨-f.toLp⟩⟩

noncomputable instance instSub (d : ℕ) : Sub (AnchoredSobolevSpace d) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩

noncomputable instance instSMulNat (d : ℕ) : SMul ℕ (AnchoredSobolevSpace d) :=
  ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

noncomputable instance instSMulInt (d : ℕ) : SMul ℤ (AnchoredSobolevSpace d) :=
  ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

noncomputable instance instSMulReal (d : ℕ) : SMul ℝ (AnchoredSobolevSpace d) :=
  ⟨fun c f ↦ ⟨c • f.toLp⟩⟩

@[simp] theorem zero_toLp (d : ℕ) : (0 : AnchoredSobolevSpace d).toLp = 0 := rfl

@[simp] theorem add_toLp {d : ℕ} (f g : AnchoredSobolevSpace d) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp] theorem neg_toLp {d : ℕ} (f : AnchoredSobolevSpace d) : (-f).toLp = -f.toLp := rfl

@[simp] theorem sub_toLp {d : ℕ} (f g : AnchoredSobolevSpace d) :
    (f - g).toLp = f.toLp - g.toLp := rfl

@[simp] theorem smul_toLp {d : ℕ} (c : ℝ) (f : AnchoredSobolevSpace d) :
    (c • f).toLp = c • f.toLp := rfl

theorem toLp_injective (d : ℕ) : Function.Injective (@AnchoredSobolevSpace.toLp d) :=
  fun _ _ h ↦ AnchoredSobolevSpace.ext h

noncomputable instance instAddCommGroup (d : ℕ) : AddCommGroup (AnchoredSobolevSpace d) :=
  fast_instance% (toLp_injective d).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `toLp` as an additive homomorphism. -/
noncomputable def toLpAddHom (d : ℕ) :
    AnchoredSobolevSpace d →+ Lp ℝ 2 (volume.restrict (unitCube d)) :=
  { toFun := AnchoredSobolevSpace.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

noncomputable instance instModule (d : ℕ) : Module ℝ (AnchoredSobolevSpace d) :=
  fast_instance% (toLp_injective d).module ℝ (toLpAddHom d) fun _ _ ↦ rfl

/-- `toLp` as an $\mathbb{R}$-linear map. -/
noncomputable def toLpLinear (d : ℕ) :
    AnchoredSobolevSpace d →ₗ[ℝ] Lp ℝ 2 (volume.restrict (unitCube d)) :=
  { toFun := AnchoredSobolevSpace.toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

noncomputable instance instNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup (AnchoredSobolevSpace d) :=
  fast_instance% NormedAddCommGroup.induced (AnchoredSobolevSpace d)
    (Lp ℝ 2 (volume.restrict (unitCube d))) (toLpLinear d) (toLp_injective d)

@[simp] theorem norm_eq_norm_toLp {d : ℕ} (f : AnchoredSobolevSpace d) : ‖f‖ = ‖f.toLp‖ := rfl

noncomputable instance instNormedSpace (d : ℕ) : NormedSpace ℝ (AnchoredSobolevSpace d) :=
  ⟨fun c f ↦ norm_smul_le c f.toLp⟩

noncomputable instance instInnerProductSpace (d : ℕ) :
    InnerProductSpace ℝ (AnchoredSobolevSpace d) :=
  { inner := fun f g ↦ ⟪f.toLp, g.toLp⟫_ℝ
    norm_sq_eq_re_inner := fun f ↦ InnerProductSpace.norm_sq_eq_re_inner f.toLp
    conj_inner_symm := fun f g ↦ InnerProductSpace.conj_inner_symm f.toLp g.toLp
    add_left := fun f g h ↦ InnerProductSpace.add_left f.toLp g.toLp h.toLp
    smul_left := fun f g c ↦ InnerProductSpace.smul_left f.toLp g.toLp c }

@[simp] theorem inner_eq_inner_toLp {d : ℕ} (f g : AnchoredSobolevSpace d) :
    ⟪f, g⟫_ℝ = ⟪f.toLp, g.toLp⟫_ℝ := rfl

/-- The canonical isometric isomorphism $H_d \simeq L^2([0, 1)^d)$. -/
noncomputable def toLpEquiv (d : ℕ) :
    AnchoredSobolevSpace d ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (unitCube d)) :=
  { __ := toLpLinear d, invFun := AnchoredSobolevSpace.mk,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }

@[simp] theorem toLpEquiv_apply {d : ℕ} (f : AnchoredSobolevSpace d) :
    toLpEquiv d f = f.toLp := rfl

@[simp] theorem toLpEquiv_symm_apply {d : ℕ} (g : Lp ℝ 2 (volume.restrict (unitCube d))) :
    (toLpEquiv d).symm g = ⟨g⟩ := rfl

instance instCompleteSpace (d : ℕ) : CompleteSpace (AnchoredSobolevSpace d) :=
  (toLpEquiv d).toIsometryEquiv.completeSpace

end AnchoredSobolevSpace

private lemma isFiniteMeasure_unitCube (d : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩

/-- Every subset of $\mathbb{R}^d$ has finite measure under `volume.restrict (unitCube d)`. -/
theorem unitCube_measure_ne_top (d : ℕ) (s : Set (Fin d → ℝ)) :
    volume.restrict (unitCube d) s ≠ ⊤ := by
  have := isFiniteMeasure_unitCube d; exact measure_ne_top _ _

/-- The $L^2([0, 1)^d)$ indicator of the upper-right anchored box $[x, \mathbf{1})$. -/
noncomputable def anchoredBoxSection (d : ℕ) (x : Fin d → ℝ) : AnchoredSobolevSpace d :=
  ⟨indicatorConstLp 2 (measurableSet_axisBox x 1)
    (unitCube_measure_ne_top d (axisBox x 1)) (1 : ℝ)⟩

private lemma inner_anchoredBoxSection {d : ℕ} (x : Fin d → ℝ) (f : AnchoredSobolevSpace d) :
    ⟪anchoredBoxSection d x, f⟫_ℝ =
      ∫ t in axisBox x 1, (f.toLp : (Fin d → ℝ) → ℝ) t ∂(volume.restrict (unitCube d)) :=
  L2.inner_indicatorConstLp_one (measurableSet_axisBox x 1)
    (unitCube_measure_ne_top d (axisBox x 1)) f.toLp

private lemma ae_eq_zero_of_forall_setIntegral_axisBox_eq_zero {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : Integrable g (volume.restrict (unitCube d)))
    (h0 : ∀ x : Fin d → ℝ, ∫ t in axisBox x 1, g t ∂(volume.restrict (unitCube d)) = 0) :
    g =ᵐ[volume.restrict (unitCube d)] 0 := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have : IsFiniteMeasure μ := isFiniteMeasure_unitCube d
  have hIci (a : Fin d → ℝ) : ∫ t in Set.pi Set.univ (fun i ↦ Set.Ici (a i)), g t ∂μ = 0 := by
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici),
      ← h0 a, ← integral_indicator (measurableSet_axisBox a 1)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
    have hiff : t ∈ Set.pi Set.univ (fun i ↦ Set.Ici (a i)) ↔ t ∈ axisBox a 1 := by
      simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ici, mem_axisBox, Set.mem_Ico,
        Pi.one_apply]
      exact ⟨fun h i ↦ ⟨h i, (mem_unitCube.mp ht i).2⟩, fun h i ↦ (h i).1⟩
    by_cases h : t ∈ axisBox a 1
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (hiff.not.mpr h), Set.indicator_of_notMem h]
  have huniv : ∫ t, g t ∂μ = 0 := by
    have h1 := hIci 0
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)] at h1
    rw [← h1]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
    exact (Set.indicator_of_mem (fun i _ ↦ (mem_unitCube.mp ht i).1) g).symm
  let C1 : Set (Set ℝ) := Set.range Set.Ici
  have hC1_span : IsCountablySpanning C1 :=
    ⟨fun n ↦ Set.Ici (-(n : ℝ)), fun n ↦ ⟨-(n : ℝ), rfl⟩, by
      ext x; simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith⟩⟩
  have hC1_pi : IsPiSystem C1 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨max a b, Set.Ici_inter_Ici.symm⟩
  have hC_gen : (inferInstance : MeasurableSpace (Fin d → ℝ)) =
      MeasurableSpace.generateFrom (Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin d ↦ C1)) :=
    (generateFrom_eq_pi (fun _ ↦ (BorelSpace.measurable_eq (α := ℝ)).symm ▸
      (borel_eq_generateFrom_Ici (α := ℝ)).symm) (fun _ ↦ hC1_span)).symm
  have hall : ∀ s : Set (Fin d → ℝ), MeasurableSet s → ∫ t in s, g t ∂μ = 0 := fun s hs ↦ by
    induction s, hs using MeasurableSpace.induction_on_inter hC_gen
        (IsPiSystem.pi fun _ ↦ hC1_pi) with
    | empty => exact setIntegral_empty
    | basic s hs =>
      rcases hs with ⟨f, hf, rfl⟩; choose a ha using fun i : Fin d ↦ hf i (Set.mem_univ i)
      rw [show Set.pi Set.univ f = Set.pi Set.univ (fun i ↦ Set.Ici (a i)) by
        ext t; simp only [Set.mem_pi, Set.mem_univ, forall_const]
        exact forall_congr' fun i ↦ by rw [← ha i]]
      exact hIci a
    | compl t ht ih => rw [setIntegral_compl ht hg, ih, huniv, sub_zero]
    | iUnion f hdisj hmeas ih =>
      rw [integral_iUnion hmeas hdisj hg.integrableOn]; exact (tsum_congr ih).trans tsum_zero
  exact hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs

/-- Canonical `RKHS` instance on `AnchoredSobolevSpace d` with evaluation
$f(x) = \int_{[x, \mathbf{1}) \cap [0, 1)^d} g(t)\,dt$. -/
noncomputable instance instRKHSAnchoredSobolevSpace (d : ℕ) :
    RKHS ℝ (AnchoredSobolevSpace d) (Fin d → ℝ) ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦ innerSL ℝ (anchoredBoxSection d x)
  coeCLM_injective := fun f₁ f₂ h ↦ by
    have := isFiniteMeasure_unitCube d
    have h0 (x : Fin d → ℝ) : ∫ t in axisBox x 1, ((f₁ - f₂).toLp : (Fin d → ℝ) → ℝ) t
        ∂(volume.restrict (unitCube d)) = 0 := by
      rw [← inner_anchoredBoxSection x (f₁ - f₂), inner_sub_right]
      linarith [show ⟪anchoredBoxSection d x, f₁⟫_ℝ = ⟪anchoredBoxSection d x, f₂⟫_ℝ from
        congr_fun h x]
    exact sub_eq_zero.mp (AnchoredSobolevSpace.ext (Lp.ext
      ((ae_eq_zero_of_forall_setIntegral_axisBox_eq_zero
        ((Lp.memLp (f₁ - f₂).toLp).integrable one_le_two) h0).trans (Lp.coeFn_zero ℝ 2 _).symm)))

/-- Evaluation of an element of `AnchoredSobolevSpace d` as an anchored box integral of its
$L^2([0, 1)^d)$ mixed derivative. -/
theorem anchoredSobolev_apply_eq_setIntegral {d : ℕ} (f : AnchoredSobolevSpace d)
    (x : Fin d → ℝ) :
    f x = ∫ t in axisBox x 1, (f.toLp : (Fin d → ℝ) → ℝ) t ∂(volume.restrict (unitCube d)) :=
  inner_anchoredBoxSection x f

/-- The kernel section `RKHS.kerFun (AnchoredSobolevSpace d) x 1` is `anchoredBoxSection d x`. -/
theorem kerFun_anchoredSobolevSpace_one (d : ℕ) (x : Fin d → ℝ) :
    RKHS.kerFun (AnchoredSobolevSpace d) x 1 = anchoredBoxSection d x := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]; rfl

private lemma one_sub_max_eq_min (a b : ℝ) : 1 - max a b = min (1 - a) (1 - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

private lemma kernel_eq_inner_kerFun_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ := by
  have hk := RKHS.kernel_inner H x y 1 1
  rw [RCLike.inner_apply, conj_trivial, one_mul] at hk; exact hk

/-- The reproducing kernel of `AnchoredSobolevSpace d` on $[0, 1]^d$ is
$K_d(x, y) = \prod_{i=1}^d \min(1 - x_i, 1 - y_i)$. -/
theorem kernel_anchoredSobolevSpace {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    RKHS.kernel (AnchoredSobolevSpace d) x y 1 = ∏ i : Fin d, min (1 - x i) (1 - y i) := by
  rw [kernel_eq_inner_kerFun_one, kerFun_anchoredSobolevSpace_one, kerFun_anchoredSobolevSpace_one,
    AnchoredSobolevSpace.inner_eq_inner_toLp]
  change ⟪indicatorConstLp 2 (measurableSet_axisBox y 1) (unitCube_measure_ne_top d _) (1 : ℝ),
    indicatorConstLp 2 (measurableSet_axisBox x 1) (unitCube_measure_ne_top d _) (1 : ℝ)⟫_ℝ = _
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one
    (measurableSet_axisBox y 1) (measurableSet_axisBox x 1)
    (unitCube_measure_ne_top d _) (unitCube_measure_ne_top d _)]
  have hsub : axisBox y 1 ∩ axisBox x 1 = axisBox (fun i ↦ max (x i) (y i)) 1 := by
    ext t; simp only [Set.mem_inter_iff, mem_axisBox, Set.mem_Ico, max_le_iff]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h2 i).1, (h1 i).1⟩, (h2 i).2⟩,
      fun h ↦ ⟨fun i ↦ ⟨(h i).1.2, (h i).2⟩, fun i ↦ ⟨(h i).1.1, (h i).2⟩⟩⟩
  have hsub_cube : axisBox (fun i ↦ max (x i) (y i)) 1 ⊆ unitCube d := fun t ht ↦
    mem_unitCube.mpr fun i ↦ ⟨(hx.1 i).trans ((le_max_left _ _).trans (mem_axisBox.mp ht i).1),
      (mem_axisBox.mp ht i).2⟩
  rw [hsub, measureReal_def, Measure.restrict_apply (measurableSet_axisBox _ 1),
    Set.inter_eq_left.mpr hsub_cube, ← measureReal_def,
    volume_real_axisBox fun i ↦ max_le (hx.2 i) (hy.2 i)]
  change ∏ i : Fin d, ((1 : Fin d → ℝ) i - max (x i) (y i)) = _
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.one_apply, one_sub_max_eq_min]

/-- Bounded product function packaged as an element of `Lp ℝ 2 (volume.restrict (unitCube d))`. -/
noncomputable def prodUnitCubeLp {d : ℕ} (v : Fin d → ℝ → ℝ)
    (hm : ∀ i, Measurable (v i))
    (hb : ∀ i, ∃ C : ℝ, ∀ u ∈ Set.Ico (0 : ℝ) 1, |v i u| ≤ C) :
    Lp ℝ 2 (volume.restrict (unitCube d)) :=
  MemLp.toLp (fun t : Fin d → ℝ ↦ ∏ i : Fin d, v i (t i)) <| by
    have := isFiniteMeasure_unitCube d; choose C hC using hb
    refine MemLp.of_bound
      (Finset.measurable_prod _ fun i _ ↦ (hm i).comp (measurable_pi_apply i)).aestronglyMeasurable
      (∏ i : Fin d, C i) ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      fun i _ ↦ hC i (t i) (mem_unitCube.mp ht i)

private lemma coeFn_prodUnitCubeLp {d : ℕ} (v : Fin d → ℝ → ℝ)
    (hm : ∀ i, Measurable (v i)) (hb : ∀ i, ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |v i u| ≤ C) :
    (prodUnitCubeLp v hm hb : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict (unitCube d)]
      fun t ↦ ∏ i : Fin d, v i (t i) := MemLp.coeFn_toLp _

private lemma inner_prodUnitCubeLp {d : ℕ} (v w : Fin d → ℝ → ℝ)
    (hmv : ∀ i, Measurable (v i)) (hbv : ∀ i, ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |v i u| ≤ C)
    (hmw : ∀ i, Measurable (w i)) (hbw : ∀ i, ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |w i u| ≤ C) :
    ⟪prodUnitCubeLp v hmv hbv, prodUnitCubeLp w hmw hbw⟫_ℝ =
      ∏ i : Fin d, ∫ u in Set.Ico (0 : ℝ) 1, v i u * w i u := by
  have hae : (fun t ↦ ⟪(prodUnitCubeLp v hmv hbv : (Fin d → ℝ) → ℝ) t,
      (prodUnitCubeLp w hmw hbw : (Fin d → ℝ) → ℝ) t⟫_ℝ) =ᵐ[volume.restrict (unitCube d)]
      fun t ↦ ∏ i : Fin d, (fun u ↦ v i u * w i u) (t i) := by
    filter_upwards [coeFn_prodUnitCubeLp v hmv hbv, coeFn_prodUnitCubeLp w hmw hbw] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm, Finset.prod_mul_distrib]
  rw [L2.inner_def, integral_congr_ae hae, unitCube_def, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1))
    (f := fun i u ↦ v i u * w i u)

private lemma apply_prodUnitCubeLp {d : ℕ} (v : Fin d → ℝ → ℝ)
    (hm : ∀ i, Measurable (v i)) (hb : ∀ i, ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |v i u| ≤ C)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    (⟨prodUnitCubeLp v hm hb⟩ : AnchoredSobolevSpace d) x =
      ∏ i : Fin d, ∫ u in Set.Ico (x i) 1, v i u := by
  have hsub : axisBox x 1 ⊆ unitCube d := fun t ht ↦
    mem_unitCube.mpr fun i ↦ ⟨(hx.1 i).trans (mem_axisBox.mp ht i).1, (mem_axisBox.mp ht i).2⟩
  rw [anchoredSobolev_apply_eq_setIntegral,
    setIntegral_congr_ae (measurableSet_axisBox x 1)
      ((coeFn_prodUnitCubeLp v hm hb).mono fun _ ht _ ↦ ht),
    Measure.restrict_restrict (measurableSet_axisBox x 1), Set.inter_eq_left.mpr hsub,
    axisBox_def, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod
    (μ := fun i : Fin d ↦ volume.restrict (Set.Ico (x i) 1)) (f := v)

/-- The Riesz representer $h_\mu \in H_d$ of Lebesgue integration
$f \mapsto \int_{[0, 1)^d} f(x)\,dx$ on `AnchoredSobolevSpace d`, whose mixed derivative is
$t \mapsto \prod_{i=1}^d t_i$. -/
noncomputable def anchoredSobolevIntegralRepresenter (d : ℕ) : AnchoredSobolevSpace d :=
  ⟨prodUnitCubeLp (fun _ u ↦ u) (fun _ ↦ measurable_id)
    (fun _ ↦ ⟨1, fun u hu ↦ by rw [abs_of_nonneg hu.1]; exact hu.2.le⟩)⟩

/-- Squared norm $\|h_\mu\|_{H_d}^2 = 1 / 3^d$ of the integration representer in
`AnchoredSobolevSpace d`. -/
theorem norm_sq_anchoredSobolevIntegralRepresenter (d : ℕ) :
    ‖anchoredSobolevIntegralRepresenter d‖ ^ 2 = 1 / (3 : ℝ) ^ d := by
  rw [← real_inner_self_eq_norm_sq, AnchoredSobolevSpace.inner_eq_inner_toLp,
    anchoredSobolevIntegralRepresenter, inner_prodUnitCubeLp]
  have h1 : ∫ u in Set.Ico (0 : ℝ) 1, u * u = 1 / 3 := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [← sq]; rw [integral_pow]; norm_num
  simp [h1]

/-- Pointwise evaluation $h_\mu(x) = \frac{1}{2^d} \prod_{i=1}^d (1 - x_i^2)$ of the integration
representer on $[0, 1]^d$. -/
theorem anchoredSobolevIntegralRepresenter_apply {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    anchoredSobolevIntegralRepresenter d x =
      (1 / (2 : ℝ) ^ d) * ∏ i : Fin d, (1 - (x i) ^ 2) := by
  rw [anchoredSobolevIntegralRepresenter, apply_prodUnitCubeLp _ _ _ hx]
  have hi (i : Fin d) : ∫ u in Set.Ico (x i) 1, u = (1 - (x i) ^ 2) / 2 := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (show x i ≤ (1 : ℝ) from hx.2 i), integral_id]; ring
  simp_rw [hi, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; ring

/-- Pairing any $f \in H_d$ with `anchoredSobolevIntegralRepresenter d` computes its Lebesgue
integral $\int_{[0, 1)^d} f(x)\,dx$. -/
theorem inner_anchoredSobolevIntegralRepresenter {d : ℕ} (f : AnchoredSobolevSpace d) :
    ⟪f, anchoredSobolevIntegralRepresenter d⟫_ℝ = ∫ x in unitCube d, f x := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have : IsFiniteMeasure μ := isFiniteMeasure_unitCube d
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {q | ∀ i : Fin d, q.1 i ≤ q.2 i}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i ≤ q.2 i} by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have hLHS : ∫ x in unitCube d, f x =
      ∫ x, (∫ t, S.indicator (fun q ↦ (f.toLp : (Fin d → ℝ) → ℝ) q.2) (x, t) ∂μ) ∂μ := by
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [anchoredSobolev_apply_eq_setIntegral, ← integral_indicator (measurableSet_axisBox x 1)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
    have hiff : t ∈ axisBox x 1 ↔ (x, t) ∈ S := by
      simp only [mem_axisBox, Set.mem_Ico, Pi.one_apply, S, Set.mem_ofPred_eq]
      exact ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, (mem_unitCube.mp ht i).2⟩⟩
    by_cases h : (x, t) ∈ S <;> simp [h, hiff]
  have hprod_int : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      S.indicator (fun q ↦ (f.toLp : (Fin d → ℝ) → ℝ) q.2) q) (μ.prod μ) :=
    (((Lp.memLp f.toLp).integrable one_le_two).comp_snd μ).indicator hS_meas
  rw [hLHS, integral_integral_swap hprod_int, AnchoredSobolevSpace.inner_eq_inner_toLp,
    L2.inner_def]
  have hcoe : ((anchoredSobolevIntegralRepresenter d).toLp : (Fin d → ℝ) → ℝ) =ᵐ[μ]
      fun t ↦ ∏ i : Fin d, t i :=
    coeFn_prodUnitCubeLp (fun _ u ↦ u) (fun _ ↦ measurable_id)
      (fun _ ↦ ⟨1, fun u hu ↦ by rw [abs_of_nonneg hu.1]; exact hu.2.le⟩)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hcoe] with t ht hct
  rw [hct, RCLike.inner_apply, conj_trivial]; symm
  have hae_ne : ∀ᵐ x ∂μ, ∀ i : Fin d, x i ≠ t i := by
    rw [ae_all_iff]; intro i
    have hnull : volume {x : Fin d → ℝ | x i = t i} = 0 := by
      rw [show {x : Fin d → ℝ | x i = t i} =
          Set.pi Set.univ (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) i {t i}) by
        ext x; simp [Function.update_apply], volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact ae_iff.mpr (by
      simpa [μ, Measure.restrict_apply' (measurableSet_unitCube d)] using
        measure_mono_null (Set.inter_subset_left (t := unitCube d)) hnull)
  have hcongr : (fun x ↦ S.indicator (fun q ↦ (f.toLp : (Fin d → ℝ) → ℝ) q.2) (x, t)) =ᵐ[μ]
      (axisBox 0 t).indicator (fun _ ↦ (f.toLp : (Fin d → ℝ) → ℝ) t) := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hae_ne] with x hx hne
    have hiff : (x, t) ∈ S ↔ x ∈ axisBox 0 t := by
      simp only [S, Set.mem_ofPred_eq, mem_axisBox, Set.mem_Ico, Pi.zero_apply]
      exact ⟨fun h i ↦ ⟨(mem_unitCube.mp hx i).1, lt_of_le_of_ne (h i) (hne i)⟩,
        fun h i ↦ (h i).2.le⟩
    by_cases h : x ∈ axisBox 0 t <;> simp [h, hiff]
  have hsub : axisBox 0 t ⊆ unitCube d := fun x hx ↦
    mem_unitCube.mpr fun i ↦ ⟨(mem_axisBox.mp hx i).1,
      (mem_axisBox.mp hx i).2.trans (mem_unitCube.mp ht i).2⟩
  rw [integral_congr_ae hcongr, integral_indicator (measurableSet_axisBox 0 t), setIntegral_const,
    smul_eq_mul, measureReal_def, Measure.restrict_apply (measurableSet_axisBox 0 t),
    Set.inter_eq_left.mpr hsub, ← measureReal_def,
    volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1]

/-- Squared worst-case quadrature error in `AnchoredSobolevSpace d` equals the squared unnormalized
$L_2$ star discrepancy. -/
theorem norm_quadratureErrorCLM_anchoredSobolev_sq {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    ‖RKHS.quadratureErrorCLM ((N : ℝ) • anchoredSobolevIntegralRepresenter d) P (fun _ ↦ 1)‖ ^ 2 =
      l2StarDiscrepancySq P := by
  have hP_Icc (k : Fin N) : P k ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ (mem_unitCube.mp (hP k) i).1, fun i ↦ (mem_unitCube.mp (hP k) i).2.le⟩
  rw [RKHS.norm_quadratureErrorCLM_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), mul_pow, norm_sq_anchoredSobolevIntegralRepresenter,
    l2StarDiscrepancySq_eq_warnock hP]
  simp only [one_mul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [anchoredSobolevIntegralRepresenter_apply (hP_Icc _),
    kernel_anchoredSobolevSpace (hP_Icc _) (hP_Icc _), ← one_sub_max_eq_min, ← Finset.mul_sum]
  ring

/-- The closed extreme Sobolev subspace $H_d^{\mathrm{extr}} \subseteq H_d$: the orthogonal
complement of all mixed derivatives that are constant along at least one coordinate. -/
noncomputable def extremeSobolevSubspace (d : ℕ) : Submodule ℝ (AnchoredSobolevSpace d) :=
  (Submodule.span ℝ {h : AnchoredSobolevSpace d |
    ∃ (i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      (∀ t₁ t₂ : Fin d → ℝ, (∀ j, j ≠ i → t₁ j = t₂ j) → φ t₁ = φ t₂) ∧
      (h.toLp : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict (unitCube d)] φ})ᗮ

/-- `extremeSobolevSubspace d` is a closed subspace of `AnchoredSobolevSpace d`. -/
theorem isClosed_extremeSobolevSubspace (d : ℕ) :
    IsClosed (extremeSobolevSubspace d : Set (AnchoredSobolevSpace d)) :=
  Submodule.isClosed_orthogonal _

instance instCompleteSpaceExtremeSobolevSubspace (d : ℕ) :
    CompleteSpace (extremeSobolevSubspace d) :=
  (isClosed_extremeSobolevSubspace d).completeSpace_coe

/-- A product function whose 1D factors each integrate to zero on $[0, 1)$ lies in
`extremeSobolevSubspace d`. -/
theorem prodUnitCubeLp_mem_extremeSobolevSubspace {d : ℕ} (v : Fin d → ℝ → ℝ)
    (hm : ∀ i, Measurable (v i)) (hb : ∀ i, ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |v i u| ≤ C)
    (hmean : ∀ i : Fin d, ∫ u in Set.Ico (0 : ℝ) 1, v i u = 0) :
    (⟨prodUnitCubeLp v hm hb⟩ : AnchoredSobolevSpace d) ∈ extremeSobolevSubspace d := by
  rw [extremeSobolevSubspace, Submodule.mem_orthogonal]; intro h hh
  induction hh using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨i, φ, hφ_ind, hu_ae⟩
    cases d with
    | zero => exact i.elim0
    | succ d' =>
      rw [AnchoredSobolevSpace.inner_eq_inner_toLp, L2.inner_def]
      have hv_ae := coeFn_prodUnitCubeLp v hm hb
      have hφv_int : Integrable (fun t : Fin (d' + 1) → ℝ ↦
          φ t * ∏ j : Fin (d' + 1), v j (t j)) (volume.restrict (unitCube (d' + 1))) :=
        ((Lp.memLp u.toLp).integrable_mul (Lp.memLp (prodUnitCubeLp v hm hb))).congr
          (by filter_upwards [hu_ae, hv_ae] with t ht1 ht2; rw [Pi.mul_apply, ht1, ht2])
      rw [integral_congr_ae (by
        filter_upwards [hu_ae, hv_ae] with t ht1 ht2
        rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm])]
      let μ1 : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
      have hμ_eq : volume.restrict (unitCube (d' + 1)) =
          Measure.pi (fun _ : Fin (d' + 1) ↦ μ1) := by
        rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
      rw [hμ_eq] at hφv_int ⊢
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) i).symm
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ μ1) i).symm
      have hprod_int' : Integrable (fun p : ℝ × (Fin d' → ℝ) ↦
          φ (e p) * ∏ j : Fin (d' + 1), v j (e p j))
          (μ1.prod (Measure.pi fun _ : Fin d' ↦ μ1)) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr hφv_int
      rw [← hmp.integral_comp', integral_prod_symm _ hprod_int']
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hfactor (x : ℝ) : φ (e (x, y)) * ∏ j : Fin (d' + 1), v j (e (x, y) j) =
          (φ (i.insertNth 0 y) * ∏ j : Fin d', v (i.succAbove j) (y j)) * v i x := by
        change φ (i.insertNth x y) *
          ∏ j : Fin (d' + 1), v j ((i.insertNth x y : Fin (d' + 1) → ℝ) j) = _
        have hφ0 : φ (i.insertNth x y) = φ (i.insertNth 0 y) :=
          hφ_ind _ _ fun j hji ↦ by obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp
        rw [hφ0, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
        simp_rw [Fin.insertNth_apply_succAbove]; ring
      simp_rw [hfactor, integral_const_mul, μ1, hmean i, mul_zero]; rfl
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [real_inner_smul_left, hx, mul_zero]

private lemma prodUnitCubeLp_sub_centered_mem_orthogonal {d : ℕ}
    (a : Fin d → ℝ → ℝ) (c : Fin d → ℝ)
    (hm : ∀ i, Measurable (a i)) (hb : ∀ i, ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |a i u| ≤ C) :
    (⟨prodUnitCubeLp a hm hb⟩ : AnchoredSobolevSpace d) -
      ⟨prodUnitCubeLp (fun i u ↦ a i u - c i) (fun i ↦ (hm i).sub measurable_const)
        (fun i ↦ by
          obtain ⟨C, hC⟩ := hb i
          exact ⟨C + |c i|, fun u hu ↦ (abs_sub _ _).trans (add_le_add_left (hC u hu) _)⟩)⟩ ∈
      (extremeSobolevSubspace d)ᗮ := by
  refine Submodule.le_orthogonal_orthogonal _ ?_
  let b (i : Fin d) (u : ℝ) : ℝ := a i u - c i
  have hmb (i : Fin d) : Measurable (b i) := (hm i).sub measurable_const
  have hbb (i : Fin d) : ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |b i u| ≤ C := by
    obtain ⟨C, hC⟩ := hb i
    exact ⟨C + |c i|, fun u hu ↦ (abs_sub _ _).trans (add_le_add_left (hC u hu) _)⟩
  let fTerm (s : Finset (Fin d)) (i : Fin d) (u : ℝ) : ℝ := if i ∈ s then b i u else c i
  have hmf (s : Finset (Fin d)) (i : Fin d) : Measurable (fTerm s i) := by
    by_cases h : i ∈ s <;> simp [fTerm, h, hmb i, measurable_const]
  have hbf (s : Finset (Fin d)) (i : Fin d) :
      ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |fTerm s i u| ≤ C := by
    by_cases h : i ∈ s
    · simpa [fTerm, h] using hbb i
    · exact ⟨|c i|, fun _ _ ↦ by simp [fTerm, h]⟩
  let term (s : Finset (Fin d)) : AnchoredSobolevSpace d :=
    ⟨prodUnitCubeLp (fTerm s) (hmf s) (hbf s)⟩
  have hsum_coe (S : Finset (Finset (Fin d))) :
      ((∑ s ∈ S, term s).toLp : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict (unitCube d)]
        fun t ↦ ∑ s ∈ S, ∏ i : Fin d, fTerm s i (t i) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (unitCube d))] with t ht; simpa using ht
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, AnchoredSobolevSpace.add_toLp]
      filter_upwards [Lp.coeFn_add (term s).toLp (∑ x ∈ S, term x).toLp,
        coeFn_prodUnitCubeLp (fTerm s) (hmf s) (hbf s), ih] with t hadd hs' hS
      rw [hadd, Pi.add_apply, Finset.sum_insert hs, hS, hs']
  have hdiff : (⟨prodUnitCubeLp a hm hb⟩ : AnchoredSobolevSpace d) - ⟨prodUnitCubeLp b hmb hbb⟩ =
      ∑ s ∈ Finset.univ.erase Finset.univ, term s := by
    apply AnchoredSobolevSpace.ext; apply Lp.ext
    filter_upwards [Lp.coeFn_sub (prodUnitCubeLp a hm hb) (prodUnitCubeLp b hmb hbb),
      coeFn_prodUnitCubeLp a hm hb, coeFn_prodUnitCubeLp b hmb hbb,
      hsum_coe (Finset.univ.erase Finset.univ)] with t hsub ha hb' hs
    change ((prodUnitCubeLp a hm hb - prodUnitCubeLp b hmb hbb : Lp ℝ 2 _) :
      (Fin d → ℝ) → ℝ) t = _
    rw [hsub, Pi.sub_apply, ha, hb', hs]
    have hexp : ∏ i : Fin d, a i (t i) = ∑ s : Finset (Fin d), ∏ i : Fin d, fTerm s i (t i) := by
      simp_rw [show ∀ i : Fin d, a i (t i) = b i (t i) + c i by intro; simp [b],
        Finset.prod_add, show (Finset.univ : Finset (Fin d)).powerset = Finset.univ by ext; simp]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      symm; rw [← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [fTerm, hi])
        (Finset.prod_congr rfl fun i hi ↦ by simp [fTerm, (Finset.mem_sdiff.mp hi).2])
    rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin d)))]
    simp [fTerm]
  rw [hdiff]; refine Submodule.sum_mem _ fun s hs ↦ Submodule.subset_span ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, i₀ ∉ s := by
    by_contra h; push Not at h
    exact (Finset.mem_erase.mp hs).1 (Finset.eq_univ_iff_forall.mpr h)
  refine ⟨i₀, fun t ↦ ∏ i : Fin d, fTerm s i (t i), fun t₁ t₂ ht ↦
      Finset.prod_congr rfl fun i _ ↦ ?_, coeFn_prodUnitCubeLp (fTerm s) (hmf s) (hbf s)⟩
  by_cases hi : i ∈ s
  · simp [fTerm, hi, ht i fun heq ↦ hi₀ (heq ▸ hi)]
  · simp [fTerm, hi]

private lemma volume_Ico_zero_one_ne_top : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
  rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

private lemma volume_real_Ico_zero_one : volume.real (Set.Ico (0 : ℝ) 1) = 1 := by
  rw [measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one]

private lemma setIntegral_Ico_indicator_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in Set.Ico (0 : ℝ) 1, (Set.Ico r 1).indicator (fun _ ↦ (1 : ℝ)) u = 1 - r := by
  have hsub : Set.Ico r 1 ⊆ Set.Ico (0 : ℝ) 1 := fun u hu ↦ ⟨hr.1.trans hu.1, hu.2⟩
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2)]

private lemma setIntegral_centered_indicator_mul {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in Set.Ico (0 : ℝ) 1,
      ((Set.Ico y 1).indicator (fun _ ↦ (1 : ℝ)) u - (1 - y)) *
        ((Set.Ico x 1).indicator (fun _ ↦ (1 : ℝ)) u - (1 - x)) = min x y - x * y := by
  let ay : ℝ → ℝ := (Set.Ico y 1).indicator (fun _ ↦ (1 : ℝ))
  let ax : ℝ → ℝ := (Set.Ico x 1).indicator (fun _ ↦ (1 : ℝ))
  have hmul : (fun u ↦ ay u * ax u) = (Set.Ico (max x y) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    have hiff : u ∈ Set.Ico (max x y) 1 ↔ u ∈ Set.Ico x 1 ∧ u ∈ Set.Ico y 1 := by
      simp only [Set.mem_Ico, max_le_iff]; tauto
    by_cases hx' : u ∈ Set.Ico x 1 <;> by_cases hy' : u ∈ Set.Ico y 1 <;>
      simp [ay, ax, hx', hy', hiff]
  have hi_ind (r : ℝ) : IntegrableOn ((Set.Ico r 1).indicator fun _ ↦ (1 : ℝ))
      (Set.Ico (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := volume_Ico_zero_one_ne_top)).indicator measurableSet_Ico
  have hi_prod : IntegrableOn (fun u ↦ ay u * ax u) (Set.Ico (0 : ℝ) 1) volume := by
    rw [hmul]; exact hi_ind _
  change ∫ u in Set.Ico (0 : ℝ) 1, (ay u - (1 - y)) * (ax u - (1 - x)) = _
  rw [show (fun u : ℝ ↦ (ay u - (1 - y)) * (ax u - (1 - x))) =
      fun u ↦ (ay u * ax u - (1 - x) * ay u) - ((1 - y) * ax u - (1 - y) * (1 - x)) by ext; ring,
    integral_sub (f := fun u ↦ ay u * ax u - (1 - x) * ay u)
      (g := fun u ↦ (1 - y) * ax u - (1 - y) * (1 - x))
      (hi_prod.sub ((hi_ind y).const_mul _))
      (((hi_ind x).const_mul _).sub (integrableOn_const (hs := volume_Ico_zero_one_ne_top))),
    integral_sub (f := fun u ↦ ay u * ax u) (g := fun u ↦ (1 - x) * ay u)
      hi_prod ((hi_ind y).const_mul _),
    integral_sub (f := fun u ↦ (1 - y) * ax u) (g := fun _ ↦ (1 - y) * (1 - x))
      ((hi_ind x).const_mul _) (integrableOn_const (hs := volume_Ico_zero_one_ne_top)),
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
    volume_real_Ico_zero_one, one_mul, hmul,
    setIntegral_Ico_indicator_one ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩,
    setIntegral_Ico_indicator_one hy, setIntegral_Ico_indicator_one hx]
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; ring
  · rw [min_eq_right hle, max_eq_left hle]; ring

/-- The reproducing kernel of `extremeSobolevSubspace d` on $[0, 1]^d$ is
$K_d^{\mathrm{extr}}(x, y) = \prod_{i=1}^d (\min(x_i, y_i) - x_i y_i)$. -/
theorem kernel_extremeSobolevSubspace {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    RKHS.kernel (extremeSobolevSubspace d) x y 1 =
      ∏ i : Fin d, (min (x i) (y i) - x i * y i) := by
  let a (z : Fin d → ℝ) (i : Fin d) (u : ℝ) : ℝ :=
    (Set.Ico (z i) 1).indicator (fun _ ↦ (1 : ℝ)) u
  have hma (z : Fin d → ℝ) (i : Fin d) : Measurable (a z i) :=
    measurable_const.indicator measurableSet_Ico
  have hba (z : Fin d → ℝ) (i : Fin d) : ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |a z i u| ≤ C :=
    ⟨1, fun u _ ↦ by by_cases h : u ∈ Set.Ico (z i) 1 <;> simp [a, h]⟩
  have hbox_eq (z : Fin d → ℝ) :
      anchoredBoxSection d z = ⟨prodUnitCubeLp (a z) (hma z) (hba z)⟩ := by
    apply AnchoredSobolevSpace.ext; apply Lp.ext
    filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 (volume.restrict (unitCube d)) _
        (axisBox z 1) (measurableSet_axisBox z 1)
        (unitCube_measure_ne_top d (axisBox z 1)) (1 : ℝ),
      coeFn_prodUnitCubeLp (a z) (hma z) (hba z)] with t h1 h2
    change (indicatorConstLp 2 (measurableSet_axisBox z 1)
      (unitCube_measure_ne_top d (axisBox z 1)) (1 : ℝ) : (Fin d → ℝ) → ℝ) t = _
    rw [h1, h2]
    by_cases h : t ∈ axisBox z 1
    · rw [Set.indicator_of_mem h]
      exact (Finset.prod_eq_one fun i _ ↦
        Set.indicator_of_mem (mem_axisBox.mp h i) (fun _ ↦ (1 : ℝ))).symm
    · rw [Set.indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, t i ∉ Set.Ico (z i) 1 := by simpa [mem_axisBox] using h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, hi])).symm
  have hbp (z : Fin d → ℝ) (i : Fin d) :
      ∃ C, ∀ u ∈ Set.Ico (0 : ℝ) 1, |a z i u - (1 - z i)| ≤ C :=
    ⟨1 + |1 - z i|, fun u _ ↦ (abs_sub _ _).trans (add_le_add_left
      (by by_cases h : u ∈ Set.Ico (z i) 1 <;> simp [a, h]) _)⟩
  let p (z : Fin d → ℝ) : AnchoredSobolevSpace d :=
    ⟨prodUnitCubeLp (fun i u ↦ a z i u - (1 - z i)) (fun i ↦ (hma z i).sub measurable_const)
      (hbp z)⟩
  have hproj (z : Fin d → ℝ) (hz : z ∈ Set.Icc (0 : Fin d → ℝ) 1) :
      RKHS.kerFun (extremeSobolevSubspace d) z 1 =
        ⟨p z, prodUnitCubeLp_mem_extremeSobolevSubspace _ _ _ fun i ↦ by
          change ∫ u in Set.Ico (0 : ℝ) 1,
            ((Set.Ico (z i) 1).indicator (fun _ ↦ (1 : ℝ)) u - (1 - z i)) = 0
          rw [integral_sub ((integrableOn_const (hs := volume_Ico_zero_one_ne_top)).indicator
              measurableSet_Ico) (integrableOn_const (hs := volume_Ico_zero_one_ne_top)),
            setIntegral_Ico_indicator_one ⟨hz.1 i, hz.2 i⟩, setIntegral_const, smul_eq_mul,
            volume_real_Ico_zero_one, one_mul, sub_self]⟩ := by
    rw [RKHS.kerFun_submodule, ContinuousLinearMap.comp_apply, kerFun_anchoredSobolevSpace_one,
      hbox_eq z, ← add_sub_cancel (p z) ⟨prodUnitCubeLp (a z) (hma z) (hba z)⟩, map_add,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨p z, _⟩,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (prodUnitCubeLp_sub_centered_mem_orthogonal (a z) (fun i ↦ 1 - z i) (hma z) (hba z)),
      add_zero]
  rw [kernel_eq_inner_kerFun_one, hproj y hy, hproj x hx]
  change ⟪p y, p x⟫_ℝ = _
  rw [AnchoredSobolevSpace.inner_eq_inner_toLp, inner_prodUnitCubeLp]
  exact Finset.prod_congr rfl fun i _ ↦
    setIntegral_centered_indicator_mul ⟨hx.1 i, hx.2 i⟩ ⟨hy.1 i, hy.2 i⟩

/-- The Riesz representer $h_\mu^{\mathrm{extr}} \in H_d^{\mathrm{extr}}$ of Lebesgue integration
on `extremeSobolevSubspace d`, whose mixed derivative is $t \mapsto \prod_{i=1}^d (t_i - 1/2)$. -/
noncomputable def extremeSobolevIntegralRepresenter (d : ℕ) : extremeSobolevSubspace d :=
  ⟨⟨prodUnitCubeLp (fun _ u ↦ u - 1 / 2) (fun _ ↦ measurable_id.sub measurable_const)
      (fun _ ↦ ⟨1, fun u hu ↦ by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]⟩)⟩,
    prodUnitCubeLp_mem_extremeSobolevSubspace _ _ _ fun _ ↦ by
      rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]; norm_num⟩

private lemma anchored_sub_extreme_representer_mem_orthogonal (d : ℕ) :
    anchoredSobolevIntegralRepresenter d -
      (extremeSobolevIntegralRepresenter d : AnchoredSobolevSpace d) ∈
      (extremeSobolevSubspace d)ᗮ :=
  prodUnitCubeLp_sub_centered_mem_orthogonal (fun _ u ↦ u) (fun _ ↦ 1 / 2)
    (fun _ ↦ measurable_id)
    (fun _ ↦ ⟨1, fun u hu ↦ by rw [abs_of_nonneg hu.1]; exact hu.2.le⟩)

/-- Squared norm $\|h_\mu^{\mathrm{extr}}\|^2 = 1 / 12^d$ of the integration representer in
`extremeSobolevSubspace d`. -/
theorem norm_sq_extremeSobolevIntegralRepresenter (d : ℕ) :
    ‖extremeSobolevIntegralRepresenter d‖ ^ 2 = 1 / (12 : ℝ) ^ d := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(extremeSobolevIntegralRepresenter d : AnchoredSobolevSpace d).toLp,
    (extremeSobolevIntegralRepresenter d : AnchoredSobolevSpace d).toLp⟫_ℝ = _
  rw [extremeSobolevIntegralRepresenter, inner_prodUnitCubeLp]
  have h1 : ∫ u in Set.Ico (0 : ℝ) 1, (u - 1 / 2) * (u - 1 / 2) = 1 / 12 := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      show (fun u : ℝ ↦ (u - 1 / 2) * (u - 1 / 2)) = fun u ↦ (u ^ 2 - u) + 1 / 4 by ext; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [Finset.prod_congr rfl fun _ _ ↦ h1]; simp [one_div]

/-- Pointwise evaluation $h_\mu^{\mathrm{extr}}(x) = \frac{1}{2^d} \prod_{i=1}^d x_i (1 - x_i)$ on
$[0, 1]^d$. -/
theorem extremeSobolevIntegralRepresenter_apply {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    extremeSobolevIntegralRepresenter d x =
      (1 / (2 : ℝ) ^ d) * ∏ i : Fin d, x i * (1 - x i) := by
  rw [← RKHS.coe_subtypeVal, extremeSobolevIntegralRepresenter, apply_prodUnitCubeLp _ _ _ hx]
  have hi (i : Fin d) : ∫ u in Set.Ico (x i) 1, (u - 1 / 2) = x i * (1 - x i) / 2 := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (show x i ≤ (1 : ℝ) from hx.2 i),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [hi, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; ring

/-- Pairing any $f \in H_d^{\mathrm{extr}}$ with `extremeSobolevIntegralRepresenter d` computes its
Lebesgue integral $\int_{[0, 1)^d} f(x)\,dx$. -/
theorem inner_extremeSobolevIntegralRepresenter {d : ℕ} (f : extremeSobolevSubspace d) :
    ⟪f, extremeSobolevIntegralRepresenter d⟫_ℝ = ∫ x in unitCube d, f x := by
  have horth : ⟪(f : AnchoredSobolevSpace d),
      anchoredSobolevIntegralRepresenter d -
        (extremeSobolevIntegralRepresenter d : AnchoredSobolevSpace d)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (anchored_sub_extreme_representer_mem_orthogonal d)
      (f : AnchoredSobolevSpace d) f.property
  rw [inner_sub_right, sub_eq_zero] at horth
  change ⟪(f : AnchoredSobolevSpace d),
    (extremeSobolevIntegralRepresenter d : AnchoredSobolevSpace d)⟫_ℝ = _
  rw [← horth, inner_anchoredSobolevIntegralRepresenter]; rfl

/-- Squared worst-case quadrature error in `extremeSobolevSubspace d` equals the squared
unnormalized $L_2$ extreme discrepancy. -/
theorem norm_quadratureErrorCLM_extremeSobolev_sq {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    ‖RKHS.quadratureErrorCLM ((N : ℝ) • extremeSobolevIntegralRepresenter d) P (fun _ ↦ 1)‖ ^ 2 =
      l2ExtremeDiscrepancySq P := by
  have hP_Icc (k : Fin N) : P k ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ (mem_unitCube.mp (hP k) i).1, fun i ↦ (mem_unitCube.mp (hP k) i).2.le⟩
  rw [RKHS.norm_quadratureErrorCLM_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), mul_pow, norm_sq_extremeSobolevIntegralRepresenter,
    l2ExtremeDiscrepancySq_eq_warnock hP]
  simp only [one_mul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [extremeSobolevIntegralRepresenter_apply (hP_Icc _),
    kernel_extremeSobolevSubspace (hP_Icc _) (hP_Icc _), ← Finset.mul_sum]
  ring

/-- Morokoff--Caflisch inequality (squared form): for every point configuration $\mathcal{P}$ in
$[0, 1)^d$, the squared $L_2$ extreme discrepancy is bounded above by the squared $L_2$ star
discrepancy. -/
theorem l2ExtremeDiscrepancySq_le_star {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2ExtremeDiscrepancySq P ≤ l2StarDiscrepancySq P := by
  rw [← norm_quadratureErrorCLM_extremeSobolev_sq hP,
    ← norm_quadratureErrorCLM_anchoredSobolev_sq hP]
  let Q := RKHS.quadratureErrorCLM ((N : ℝ) • anchoredSobolevIntegralRepresenter d) P (fun _ ↦ 1)
  have hcomp : RKHS.quadratureErrorCLM ((N : ℝ) • extremeSobolevIntegralRepresenter d) P
        (fun _ ↦ 1) = Q.comp (extremeSobolevSubspace d).subtypeL := by
    ext f
    simp only [Q, RKHS.quadratureErrorCLM_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, real_inner_smul_right,
      inner_extremeSobolevIntegralRepresenter, inner_anchoredSobolevIntegralRepresenter,
      RKHS.coe_subtypeVal]
  rw [hcomp]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le _) (norm_nonneg _)).trans_eq
        (mul_one _))) 2

/-- Morokoff--Caflisch inequality: for every point configuration $\mathcal{P}$ in $[0, 1)^d$,
$L_{2,N}^{\mathrm{extr}}(\mathcal{P}) \le L_{2,N}(\mathcal{P})$. -/
theorem l2ExtremeDiscrepancy_le_star {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2ExtremeDiscrepancy P ≤ l2StarDiscrepancy P :=
  Real.sqrt_le_sqrt (l2ExtremeDiscrepancySq_le_star hP)

/-- Non-vacuity witness: `extremeSobolevSubspace d` is nontrivial for every dimension $d$. -/
theorem extremeSobolevIntegralRepresenter_ne_zero (d : ℕ) :
    extremeSobolevIntegralRepresenter d ≠ 0 := by
  intro h; have hsq := norm_sq_extremeSobolevIntegralRepresenter d
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq
  exact (by positivity : (0 : ℝ) < 1 / (12 : ℝ) ^ d).ne hsq

/-- Non-tautology witness: in dimension $d = 1$, `anchoredSobolevIntegralRepresenter 1` does not
belong to `extremeSobolevSubspace 1`, so $H_1^{\mathrm{extr}} \subsetneq H_1$. -/
theorem anchoredSobolevIntegralRepresenter_notMem_extremeSobolevSubspace_one :
    anchoredSobolevIntegralRepresenter 1 ∉ extremeSobolevSubspace 1 := by
  intro hmem
  have heq : anchoredSobolevIntegralRepresenter 1 =
      (extremeSobolevIntegralRepresenter 1 : AnchoredSobolevSpace 1) :=
    sub_eq_zero.mp (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal' _ _).mp (anchored_sub_extreme_representer_mem_orthogonal 1) _
        (Submodule.sub_mem _ hmem (extremeSobolevIntegralRepresenter 1).property)))
  have h1 := norm_sq_anchoredSobolevIntegralRepresenter 1
  have h2 := norm_sq_extremeSobolevIntegralRepresenter 1
  rw [show ‖anchoredSobolevIntegralRepresenter 1‖ =
      ‖extremeSobolevIntegralRepresenter 1‖ by rw [heq]; rfl] at h1
  norm_num at h1 h2; linarith

end NumberTheory.Discrepancy
