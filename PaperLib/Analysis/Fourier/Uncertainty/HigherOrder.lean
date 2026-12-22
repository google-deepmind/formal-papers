module

public import PaperLib.Algebra.LinearRecurrence.GirardWaring
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Higher-Order Fourier Identities: Waring, Lagrange, Integration by Parts, and PPR

This module establishes foundational higher-order differential and Plancherel identities on
$\mathbb{R}$ and Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C})$ in `namespace MeasureTheory`:

1. **Waring's product-conjugate differential identity**
   (`MeasureTheory.iteratedDeriv_mul_conj_add`), built from `PaperLib.Nat.waringCoeff` and
   `PaperLib.pow_add_pow_eq_sum_waringCoeff` in `PaperLib.Algebra.LinearRecurrence.GirardWaring`:
   $f(t)\overline{f^{(k)}(t)} + f^{(k)}(t)\overline{f(t)} = \sum_{l=0}^{\lfloor k/2 \rfloor} (-1)^l
   \frac{k}{k-l} \binom{k-l}{l} \frac{\mathrm{d}^{k-2l}}{\mathrm{d}t^{k-2l}} \|f^{(l)}(t)\|^2$.
2. **Lagrange's modulated modulus-squared expansion** (`MeasureTheory.lagrangeDiagCoeff`,
   `MeasureTheory.lagrangeCrossCoeff`, `MeasureTheory.norm_sq_iteratedDeriv_modulate`).
3. **Repeated integration by parts on $\mathbb{R}$**
   (`MeasureTheory.intervalIntegral_mul_iteratedDeriv`, `MeasureTheory.integral_mul_iteratedDeriv`,
   `MeasureTheory.schwartz_integral_hasTemperateGrowth_mul_iteratedDeriv`,
   `MeasureTheory.schwartz_integral_sub_pow_mul_iteratedDeriv`).
4. **Higher-order PPR identity & $2p$-order HPW functional**
   (`MeasureTheory.integrable_sub_pow_mul_norm_fourier_sq`,
   `MeasureTheory.integral_sub_pow_mul_norm_fourier_sq`,
   `MeasureTheory.schwartz_integral_sub_pow_mul_norm_fourier_sq`,
   `MeasureTheory.hpwFunctional`, `MeasureTheory.hpwFunctional_eq_two_mul_re_integral`).

## References

* Jia-Yin Peng, Bing-Zhao Li, *The 2p order Heisenberg-Pauli-Weyl uncertainty principles related
  to the offset linear canonical transform*, arXiv:2507.00010 (2025) (source licensed under CC
  BY 4.0).
-/
namespace MeasureTheory
public section
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open Filter MeasureTheory Topology

/-! ### Part 1: Waring's Product-Conjugate Differential Identity -/


private lemma iteratedDeriv_add_nat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (a b : ℕ) (t : ℝ) :
    iteratedDeriv a (iteratedDeriv b f) t = iteratedDeriv (b + a) f t := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, add_comm]

private lemma iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} {k : ℕ}
    (hg : ContDiff ℝ k g) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ L (g s)) t = L (iteratedDeriv k g t) := by
  induction k generalizing g t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hg_le : ContDiff ℝ k g := hg.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hfun : iteratedDeriv k (fun s : ℝ ↦ L (g s)) = fun s : ℝ ↦ L (iteratedDeriv k g s) :=
      funext fun s ↦ ih hg_le s
    rw [hfun]
    have hdg : DifferentiableAt ℝ (iteratedDeriv k g) t :=
      (hg.differentiable_iteratedDeriv k (Nat.cast_lt.mpr (Nat.lt_succ_self k))).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt t hdg.hasDerivAt).deriv

private lemma contDiff_iteratedDeriv_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k l m : ℕ} (hf : ContDiff ℝ k f) (hml : l + m ≤ k) :
    ContDiff ℝ m (iteratedDeriv l f) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hjl : l + j ≤ k := by omega
    have hcont : Continuous (iteratedDeriv (l + j) f) :=
      (hf.of_le (by exact_mod_cast hjl : (l + j : WithTop ℕ∞) ≤ k)).continuous_iteratedDeriv
        (l + j) le_rfl
    exact hcont.congr fun t ↦ (iteratedDeriv_add_nat f j l t).symm
  · have hjl : l + j + 1 ≤ k := by omega
    have hdiff : Differentiable ℝ (iteratedDeriv (l + j) f) :=
      (hf.of_le (by exact_mod_cast hjl : (l + j + 1 : WithTop ℕ∞) ≤ k)).differentiable_iteratedDeriv
        (l + j) (by exact_mod_cast Nat.lt_succ_self (l + j))
    exact fun t ↦ (hdiff t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ iteratedDeriv_add_nat f j l s)

private lemma iteratedDeriv_norm_sq_eq (f : ℝ → ℂ) {l n : ℕ} (hf : ContDiff ℝ (l + n) f)
    (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ ((‖iteratedDeriv l f s‖ ^ 2 : ℝ) : ℂ)) t =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℂ) *
          (iteratedDeriv (l + j) f t * starRingEnd ℂ (iteratedDeriv (l + (n - j)) f t)) := by
  have hfun : (fun s : ℝ ↦ ((‖iteratedDeriv l f s‖ ^ 2 : ℝ) : ℂ)) =
      (iteratedDeriv l f) * (Complex.conjCLE ∘ iteratedDeriv l f) :=
    funext fun s ↦ by
      rw [Pi.mul_apply, Function.comp_apply, Complex.conjCLE_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
  have hfl : ContDiff ℝ n (iteratedDeriv l f) := contDiff_iteratedDeriv_of_le hf le_rfl
  rw [hfun, iteratedDeriv_mul hfl.contDiffAt (Complex.conjCLE.contDiff.comp hfl).contDiffAt]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : ContDiff ℝ (n - j) (iteratedDeriv l f) :=
    contDiff_iteratedDeriv_of_le hf (by omega : l + (n - j) ≤ l + n)
  change (Nat.choose n j : ℂ) * iteratedDeriv j (iteratedDeriv l f) t *
      iteratedDeriv (n - j) (fun s : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (iteratedDeriv l f s)) t =
    _
  rw [iteratedDeriv_clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) hsub t, iteratedDeriv_add_nat]
  simp [iteratedDeriv_add_nat, mul_assoc]

private noncomputable def evalDerivPair (f : ℝ → ℂ) (t : ℝ)
    (P : MvPolynomial (Fin 2) ℂ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * (iteratedDeriv (m 0) f t * starRingEnd ℂ (iteratedDeriv (m 1) f t))

private lemma evalDerivPair_eq_sum (f : ℝ → ℂ) (t : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    {s : Finset (Fin 2 →₀ ℕ)} (hs : P.support ⊆ s) :
    evalDerivPair f t P =
      ∑ m ∈ s, P.coeff m * (iteratedDeriv (m 0) f t * starRingEnd ℂ (iteratedDeriv (m 1) f t)) :=
  Finset.sum_subset hs fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

private lemma evalDerivPair_add (f : ℝ → ℂ) (t : ℝ) (P Q : MvPolynomial (Fin 2) ℂ) :
    evalDerivPair f t (P + Q) = evalDerivPair f t P + evalDerivPair f t Q := by
  classical
  rw [evalDerivPair_eq_sum f t (P + Q) MvPolynomial.support_add,
    evalDerivPair_eq_sum f t P Finset.subset_union_left,
    evalDerivPair_eq_sum f t Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul]

private lemma evalDerivPair_sum {ι : Type*} (f : ℝ → ℂ) (t : ℝ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin 2) ℂ) :
    evalDerivPair f t (∑ i ∈ s, P i) = ∑ i ∈ s, evalDerivPair f t (P i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalDerivPair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalDerivPair_add, ih]

private lemma evalDerivPair_monomial (f : ℝ → ℂ) (t : ℝ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    evalDerivPair f t (MvPolynomial.monomial m c) =
      c * (iteratedDeriv (m 0) f t * starRingEnd ℂ (iteratedDeriv (m 1) f t)) := by
  classical
  rw [evalDerivPair_eq_sum f t (MvPolynomial.monomial m c) MvPolynomial.support_monomial_subset]
  simp

/-- **Waring's product-conjugate differential identity**: for $k \ge 1$ and
$f \in C^k(\mathbb{R}, \mathbb{C})$,
$$f(t) \overline{f^{(k)}(t)} + f^{(k)}(t) \overline{f(t)} =
\sum_{l = 0}^{\lfloor k/2 \rfloor} (-1)^l \, \mathrm{PaperLib.Nat.waringCoeff}(k, l) \,
\frac{\mathrm{d}^{k - 2l}}{\mathrm{d}t^{k - 2l}} \|f^{(l)}(t)\|^2.$$ -/
theorem iteratedDeriv_mul_conj_add (f : ℝ → ℂ) {k : ℕ} (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    (t : ℝ) :
    f t * starRingEnd ℂ (iteratedDeriv k f t) +
        iteratedDeriv k f t * starRingEnd ℂ (f t) =
      ∑ l ∈ Finset.range (k / 2 + 1),
        (-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff k l : ℕ) : ℂ) *
          iteratedDeriv (k - 2 * l) (fun s : ℝ ↦ ((‖iteratedDeriv l f s‖ ^ 2 : ℝ) : ℂ)) t := by
  have hev := congrArg (evalDerivPair f t)
    (PaperLib.pow_add_pow_eq_sum_waringCoeff
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) (MvPolynomial.X (1 : Fin 2)) hk)
  have hlhs : evalDerivPair f t ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k +
      MvPolynomial.X 1 ^ k) =
      f t * starRingEnd ℂ (iteratedDeriv k f t) + iteratedDeriv k f t * starRingEnd ℂ (f t) := by
    rw [evalDerivPair_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      evalDerivPair_monomial, evalDerivPair_monomial]
    simp [add_comm]
  rw [hlhs, evalDerivPair_sum] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hkl : l + (k - 2 * l) ≤ k := by omega
  set n : ℕ := k - 2 * l
  have hbin :
      (-1 : MvPolynomial (Fin 2) ℂ) ^ l * (PaperLib.Nat.waringCoeff k l : MvPolynomial (Fin 2) ℂ) *
          (MvPolynomial.X 0 + MvPolynomial.X 1) ^ n * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ l =
        ∑ j ∈ Finset.range (n + 1),
          MvPolynomial.monomial (Finsupp.single 0 (l + j) + Finsupp.single 1 (l + (n - j)))
            ((-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff k l : ℕ) : ℂ) *
              (Nat.choose n j : ℂ)) := by
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmon :
        (-1 : MvPolynomial (Fin 2) ℂ) ^ l *
            (PaperLib.Nat.waringCoeff k l : MvPolynomial (Fin 2) ℂ) *
            (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (n - j) *
              MvPolynomial.C (Nat.choose n j : ℂ)) *
            (MvPolynomial.X 0 * MvPolynomial.X 1) ^ l =
          MvPolynomial.C ((-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff k l : ℕ) : ℂ) *
              (Nat.choose n j : ℂ)) *
            (MvPolynomial.X 0 ^ (l + j) * MvPolynomial.X 1 ^ (l + (n - j))) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring_nf
    have hnat_cast :
        (Nat.choose n j : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (Nat.choose n j : ℂ) := by
      simp
    rw [hnat_cast, hmon, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
  rw [hbin, evalDerivPair_sum,
    iteratedDeriv_norm_sq_eq f (hf.of_le (by exact_mod_cast hkl)) t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalDerivPair_monomial]
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
  norm_num; ring_nf

/-! ### Part 2: Lagrange's Modulated Modulus-Squared Expansion -/

/-- Diagonal coefficient $\binom{q}{n}^2 \gamma^{2(q - n)}$ in Lagrange's modulated derivative
modulus-squared identity. -/
@[expose]
def lagrangeDiagCoeff (q n : ℕ) (γ : ℝ) : ℝ :=
  (Nat.choose q n : ℝ) ^ 2 * γ ^ (2 * (q - n))

/-- Definitional unfolding of `lagrangeDiagCoeff`. -/
@[simp, grind =]
theorem lagrangeDiagCoeff_def (q n : ℕ) (γ : ℝ) :
    lagrangeDiagCoeff q n γ = (Nat.choose q n : ℝ) ^ 2 * γ ^ (2 * (q - n)) :=
  rfl

/-- Off-diagonal cross coefficient $(-1)^{q - i} \binom{q}{i} \binom{q}{z} \gamma^{2q - z - i}$
in Lagrange's modulated derivative modulus-squared identity. -/
@[expose]
def lagrangeCrossCoeff (q i z : ℕ) (γ : ℝ) : ℝ :=
  (-1 : ℝ) ^ (q - i) * (Nat.choose q i : ℝ) * (Nat.choose q z : ℝ) * γ ^ (2 * q - z - i)

/-- Definitional unfolding of `lagrangeCrossCoeff`. -/
@[simp, grind =]
theorem lagrangeCrossCoeff_def (q i z : ℕ) (γ : ℝ) :
    lagrangeCrossCoeff q i z γ =
      (-1 : ℝ) ^ (q - i) * (Nat.choose q i : ℝ) * (Nat.choose q z : ℝ) * γ ^ (2 * q - z - i) :=
  rfl

private lemma iteratedDeriv_cexp_const_mul_real (c : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t =
      c ^ m * Complex.exp (c * (t : ℂ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) =
      fun s : ℝ ↦ c ^ m * Complex.exp (c * (s : ℂ)) from funext ih]
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul c
    rw [mul_one] at hlin
    rw [(hlin.cexp.const_mul (c ^ m)).deriv, pow_succ]
    ring

private lemma norm_sq_sum_range (N : ℕ) (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.range N, a n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 +
        2 * ∑ i ∈ Finset.range N, ∑ z ∈ Finset.Ioo i N, (a i * starRingEnd ℂ (a z)).re := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, norm_add_sq_real, ih, Finset.sum_range_succ (fun n ↦ ‖a n‖ ^ 2)]
    have hcross_eq :
        (∑ i ∈ Finset.range (N + 1), ∑ z ∈ Finset.Ioo i (N + 1),
          (a i * starRingEnd ℂ (a z)).re) =
        (∑ i ∈ Finset.range N, ∑ z ∈ Finset.Ioo i N, (a i * starRingEnd ℂ (a z)).re) +
          ∑ i ∈ Finset.range N, (a i * starRingEnd ℂ (a N)).re := by
      have hIoo_empty : Finset.Ioo N (N + 1) = ∅ :=
        Finset.ext fun z ↦ ⟨fun hz ↦ by have := Finset.mem_Ioo.mp hz; omega,
          fun hz ↦ False.elim (Finset.notMem_empty z hz)⟩
      rw [Finset.sum_range_succ, hIoo_empty, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hIoo_ins : Finset.Ioo i (N + 1) = insert N (Finset.Ioo i N) :=
        Finset.ext fun z ↦ ⟨fun hz ↦ by
            have := Finset.mem_Ioo.mp hz
            simp only [Finset.mem_insert, Finset.mem_Ioo]; omega,
          fun hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_Ioo] at hz ⊢
            rcases hz with rfl | ⟨h1, h2⟩ <;> omega⟩
      rw [hIoo_ins, Finset.sum_insert (fun h ↦ (Finset.mem_Ioo.mp h).2.ne rfl), add_comm]
    have hinner : inner ℝ (∑ i ∈ Finset.range N, a i) (a N) =
        ∑ i ∈ Finset.range N, (a i * starRingEnd ℂ (a N)).re := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.inner, mul_comm]
    rw [hcross_eq, hinner]
    ring

private lemma neg_one_cpow_half_nat (m : ℕ) :
    (-1 : ℂ) ^ ((m : ℂ) / 2) = Complex.I ^ m := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 2) =
      (m : ℂ) * ((Real.pi / 2 : ℝ) * Complex.I) from by push_cast; ring,
    Complex.exp_natCast_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- **Lagrange's modulated modulus-squared expansion**: for $f \in C^q(\mathbb{R}, \mathbb{C})$
and $\gamma \in \mathbb{R}$,
$$\left\|\frac{\mathrm{d}^q}{\mathrm{d}t^q}\bigl(e^{-i\gamma t} f(t)\bigr)\right\|^2 =
\sum_{n=0}^q \mathrm{lagrangeDiagCoeff}(q, n, \gamma) \|f^{(n)}(t)\|^2 +
2 \sum_{0 \le i < z \le q} \mathrm{lagrangeCrossCoeff}(q, i, z, \gamma) \,
\mathrm{Re}\!\left((-1)^{q - \frac{i+z}{2}} f^{(i)}(t) \overline{f^{(z)}(t)}\right).$$ -/
theorem norm_sq_iteratedDeriv_modulate (f : ℝ → ℂ) (γ : ℝ) (q : ℕ) (hf : ContDiff ℝ q f)
    (t : ℝ) :
    ‖iteratedDeriv q (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 =
      ∑ n ∈ Finset.range (q + 1), lagrangeDiagCoeff q n γ * ‖iteratedDeriv n f t‖ ^ 2 +
        2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
          lagrangeCrossCoeff q i z γ *
            (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
              iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re) := by
  let c : ℂ := -((γ : ℂ) * Complex.I)
  have hfun : (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) =
      f * (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) := by
    ext s; simp only [Pi.mul_apply, c, mul_comm (f s)]; congr 2; push_cast; ring
  have hcexp_cd : ContDiff ℝ q (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [hfun, iteratedDeriv_mul hf.contDiffAt hcexp_cd.contDiffAt]
  let a : ℕ → ℂ := fun n ↦ (Nat.choose q n : ℂ) * c ^ (q - n) * iteratedDeriv n f t
  have hfactor :
      (∑ n ∈ Finset.range (q + 1),
        (Nat.choose q n : ℂ) * iteratedDeriv n f t *
          iteratedDeriv (q - n) (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t) =
      Complex.exp (c * (t : ℂ)) * ∑ n ∈ Finset.range (q + 1), a n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [iteratedDeriv_cexp_const_mul_real]; simp only [a]; ring
  have hexp_norm : ‖Complex.exp (c * (t : ℂ))‖ = 1 := by
    rw [show c * (t : ℂ) = ((-(γ * t) : ℝ) : ℂ) * Complex.I from by simp only [c]; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hfactor, norm_mul, hexp_norm, one_mul, norm_sq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcnorm : ‖c‖ = |γ| := by
      simp [c, norm_neg, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    simp only [a, norm_mul, norm_pow, Complex.norm_natCast, hcnorm]
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (q - n) 2, pow_mul, sq_abs, ← pow_mul,
      lagrangeDiagCoeff_def]
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hzq : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_Ioo.mp hz).2
    have hconj_c : starRingEnd ℂ c = (γ : ℂ) * Complex.I := by simp [c]
    have hpow_I :
        (-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) = Complex.I ^ (2 * q - z - i) := by
      rw [show (q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2 = (((2 * q - z - i : ℕ) : ℂ) / 2) from by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; ring,
        neg_one_cpow_half_nat]
    have hprod : a i * starRingEnd ℂ (a z) =
        ((lagrangeCrossCoeff q i z γ : ℝ) : ℂ) *
          ((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
            iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)) := by
      simp only [a, map_mul, map_pow, Complex.conj_natCast, hconj_c, lagrangeCrossCoeff_def, hpow_I]
      have hci : c ^ (q - i) = (-1 : ℂ) ^ (q - i) * (γ : ℂ) ^ (q - i) * Complex.I ^ (q - i) := by
        simp only [c]; rw [← neg_one_mul ((γ : ℂ) * Complex.I), mul_pow, mul_pow, mul_assoc]
      rw [hci, mul_pow (γ : ℂ) Complex.I]
      push_cast
      calc (Nat.choose q i : ℂ) *
            ((-1 : ℂ) ^ (q - i) * (γ : ℂ) ^ (q - i) * Complex.I ^ (q - i)) *
            iteratedDeriv i f t *
            ((Nat.choose q z : ℂ) * ((γ : ℂ) ^ (q - z) * Complex.I ^ (q - z)) *
              starRingEnd ℂ (iteratedDeriv z f t))
          = ((-1 : ℂ) ^ (q - i) * (Nat.choose q i : ℂ) * (Nat.choose q z : ℂ) *
              ((γ : ℂ) ^ (q - i) * (γ : ℂ) ^ (q - z))) *
            ((Complex.I ^ (q - i) * Complex.I ^ (q - z)) *
              iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, show (q - i) + (q - z) = 2 * q - z - i from by omega]
    rw [hprod, Complex.re_ofReal_mul]

/-! ### Part 3: Repeated Integration by Parts on `ℝ` -/

/-- **Finite-interval repeated integration by parts**: for $i \in \mathbb{N}$ and
$u, h \in C^i(\mathbb{R}, \mathbb{R})$,
$$\int_a^b u(t) h^{(i)}(t)\,\mathrm{d}t =
\left[\sum_{r=0}^{i-1} (-1)^r u^{(r)}(t) h^{(i-1-r)}(t)\right]_a^b +
(-1)^i \int_a^b u^{(i)}(t) h(t)\,\mathrm{d}t.$$ -/
theorem intervalIntegral_mul_iteratedDeriv (i : ℕ) {u h : ℝ → ℝ}
    (hu : ContDiff ℝ i u) (hh : ContDiff ℝ i h) (a b : ℝ) :
    ∫ t in a..b, u t * iteratedDeriv i h t =
      (∑ r ∈ Finset.range i,
        (-1 : ℝ) ^ r * (iteratedDeriv r u b * iteratedDeriv (i - 1 - r) h b)) -
      (∑ r ∈ Finset.range i,
        (-1 : ℝ) ^ r * (iteratedDeriv r u a * iteratedDeriv (i - 1 - r) h a)) +
      (-1 : ℝ) ^ i * ∫ t in a..b, iteratedDeriv i u t * h t := by
  induction i generalizing u h with
  | zero => simp
  | succ i ih =>
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ (hu.differentiable (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)) t).hasDerivAt)
      (fun t _ ↦ by
        rw [iteratedDeriv_succ]
        exact (hh.differentiable_iteratedDeriv i (Nat.cast_lt.mpr (by omega)) t).hasDerivAt)
      (by rw [← iteratedDeriv_one]
          exact (hu.continuous_iteratedDeriv 1 (Nat.cast_le.mpr (by omega))).intervalIntegrable a b)
      ((hh.continuous_iteratedDeriv (i + 1) le_rfl).intervalIntegrable a b)
    have hdu : ContDiff ℝ i (deriv u) := by
      rw [← iteratedDeriv_one]
      exact contDiff_iteratedDeriv_of_le hu (by omega : 1 + i ≤ i + 1)
    have hrewrite :
        (∫ t in a..b, deriv u t * iteratedDeriv i h t) =
          (∑ r ∈ Finset.range i,
            (-1 : ℝ) ^ r * (iteratedDeriv (r + 1) u b * iteratedDeriv (i - 1 - r) h b)) -
          (∑ r ∈ Finset.range i,
            (-1 : ℝ) ^ r * (iteratedDeriv (r + 1) u a * iteratedDeriv (i - 1 - r) h a)) +
          (-1 : ℝ) ^ i * ∫ t in a..b, iteratedDeriv (i + 1) u t * h t := by
      simpa only [← iteratedDeriv_succ'] using
        ih hdu (hh.of_le (Nat.cast_le.mpr (by omega)))
    have hbdy (t : ℝ) :
        (∑ r ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ r * (iteratedDeriv r u t * iteratedDeriv (i + 1 - 1 - r) h t)) =
        u t * iteratedDeriv i h t -
          ∑ r ∈ Finset.range i,
            (-1 : ℝ) ^ r * (iteratedDeriv (r + 1) u t * iteratedDeriv (i - 1 - r) h t) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, iteratedDeriv_zero, tsub_zero, Nat.add_sub_cancel]
      have hsub :
          (∑ r ∈ Finset.range i,
            (-1 : ℝ) ^ (r + 1) * (iteratedDeriv (r + 1) u t * iteratedDeriv (i - (r + 1)) h t)) =
          -∑ r ∈ Finset.range i,
            (-1 : ℝ) ^ r * (iteratedDeriv (r + 1) u t * iteratedDeriv (i - 1 - r) h t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show i - (r + 1) = i - 1 - r from by omega, pow_succ (-1 : ℝ) r]; ring
      rw [hsub]; ring
    rw [hibp, hrewrite, hbdy b, hbdy a, pow_succ (-1 : ℝ) i]
    ring

/-- **Whole-line repeated integration by parts**: for $i \in \mathbb{N}$ and
$u, h \in C^i(\mathbb{R}, \mathbb{R})$ such that $u \cdot h^{(i)}$ and $u^{(i)} \cdot h$ are
integrable on $\mathbb{R}$ and the boundary sum vanishes at $\pm \infty$,
$$\int_{\mathbb{R}} u(t) h^{(i)}(t)\,\mathrm{d}t =
(-1)^i \int_{\mathbb{R}} u^{(i)}(t) h(t)\,\mathrm{d}t.$$ -/
theorem integral_mul_iteratedDeriv (i : ℕ) {u h : ℝ → ℝ}
    (hu : ContDiff ℝ i u) (hh : ContDiff ℝ i h)
    (hint1 : Integrable (fun t : ℝ ↦ u t * iteratedDeriv i h t) volume)
    (hint2 : Integrable (fun t : ℝ ↦ iteratedDeriv i u t * h t) volume)
    (htop : Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range i,
      (-1 : ℝ) ^ r * (iteratedDeriv r u t * iteratedDeriv (i - 1 - r) h t)) atTop (𝓝 0))
    (hbot : Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range i,
      (-1 : ℝ) ^ r * (iteratedDeriv r u t * iteratedDeriv (i - 1 - r) h t)) atBot (𝓝 0)) :
    ∫ t : ℝ, u t * iteratedDeriv i h t = (-1 : ℝ) ^ i * ∫ t : ℝ, iteratedDeriv i u t * h t := by
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlhs := intervalIntegral_tendsto_integral hint1 ha hb
  have hrhs := ((htop.comp hb).sub (hbot.comp ha)).add
    ((intervalIntegral_tendsto_integral hint2 ha hb).const_mul ((-1 : ℝ) ^ i))
  simp only [sub_zero, zero_add] at hrhs
  simp_rw [intervalIntegral_mul_iteratedDeriv i hu hh] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma hasTemperateGrowth_iteratedDeriv {u : ℝ → ℝ}
    (hu : Function.HasTemperateGrowth u) (r : ℕ) :
    Function.HasTemperateGrowth (iteratedDeriv r u) := by
  refine ⟨contDiff_infty.mpr fun m ↦
    contDiff_iteratedDeriv_of_le (hu.1.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl, fun n ↦ ?_⟩
  obtain ⟨k, C, _, hC⟩ := hu.norm_iteratedFDeriv_le_uniform (r + n)
  refine ⟨k, C, fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hnorm : ‖iteratedDeriv n (iteratedDeriv r u) x‖ = ‖iteratedFDeriv ℝ (r + n) u x‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_add_nat]
  rw [hnorm]
  exact hC (r + n) le_rfl x

private lemma coe_iterate_derivCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : 𝓢(ℝ, F)) (m : ℕ) (t : ℝ) :
    ((SchwartzMap.derivCLM ℝ F)^[m] h) t = iteratedDeriv m h t := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℝ F h), iteratedDeriv_succ']
    rfl

private lemma tendsto_zero_of_schwartz_real (ψ : 𝓢(ℝ, ℝ)) :
    Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := ψ.decay 1 0
  have hbound : ∀ x : ℝ, x ≠ 0 → ‖ψ x‖ ≤ C / |x| := fun x hx ↦ by
    have h1 := hC x
    rw [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    rwa [Real.norm_eq_abs, le_div_iff₀ (abs_pos.mpr hx), mul_comm]
  have hlim_top : Tendsto (fun x : ℝ ↦ C / |x|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ C / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact congrArg (C / ·) (abs_of_pos hx).symm
  have hlim_bot : Tendsto (fun x : ℝ ↦ C / |x|) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ C / (-x)) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact congrArg (C / ·) (abs_of_neg hx).symm
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ne_atTop 0 |>.mono hbound) hlim_top),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ne_atBot 0 |>.mono hbound) hlim_bot)⟩

private lemma tendsto_zero_sum_range (i : ℕ) (f : ℕ → ℝ → ℝ) {l : Filter ℝ}
    (hf : ∀ r < i, Tendsto (f r) l (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range i, f r t) l (𝓝 0) := by
  induction i with
  | zero => simp [tendsto_const_nhds]
  | succ i ih =>
    simp_rw [Finset.sum_range_succ]
    simpa using (ih fun r hr ↦ hf r (Nat.lt_succ_of_lt hr)).add (hf i (Nat.lt_succ_self i))

/-- **Schwartz specialization of whole-line repeated integration by parts** against a weight $u$
of temperate growth. -/
theorem schwartz_integral_hasTemperateGrowth_mul_iteratedDeriv (i : ℕ) {u : ℝ → ℝ}
    (hu : Function.HasTemperateGrowth u) (h : 𝓢(ℝ, ℝ)) :
    ∫ t : ℝ, u t * iteratedDeriv i h t = (-1 : ℝ) ^ i * ∫ t : ℝ, iteratedDeriv i u t * h t := by
  have hint1 : Integrable (fun t : ℝ ↦ u t * iteratedDeriv i h t) volume :=
    (SchwartzMap.smulLeftCLM ℝ u ((SchwartzMap.derivCLM ℝ ℝ)^[i] h)).integrable.congr
      (Eventually.of_forall fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply hu, smul_eq_mul, coe_iterate_derivCLM])
  have hint2 : Integrable (fun t : ℝ ↦ iteratedDeriv i u t * h t) volume :=
    (SchwartzMap.smulLeftCLM ℝ (iteratedDeriv i u) h).integrable.congr
      (Eventually.of_forall fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_iteratedDeriv hu i),
          smul_eq_mul])
  have hterm : ∀ r < i,
      Tendsto (fun t : ℝ ↦
        (-1 : ℝ) ^ r * (iteratedDeriv r u t * iteratedDeriv (i - 1 - r) h t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        (-1 : ℝ) ^ r * (iteratedDeriv r u t * iteratedDeriv (i - 1 - r) h t)) atBot (𝓝 0) := by
    intro r _
    have hur := hasTemperateGrowth_iteratedDeriv hu r
    let ψ : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (iteratedDeriv r u)
      ((SchwartzMap.derivCLM ℝ ℝ)^[i - 1 - r] h)
    have hψ_eq : (fun t : ℝ ↦ iteratedDeriv r u t * iteratedDeriv (i - 1 - r) h t) = ψ :=
      funext fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply hur, smul_eq_mul, coe_iterate_derivCLM]
    have hlim := tendsto_zero_of_schwartz_real ψ
    rw [← hψ_eq] at hlim
    exact ⟨by simpa using hlim.1.const_mul ((-1 : ℝ) ^ r),
      by simpa using hlim.2.const_mul ((-1 : ℝ) ^ r)⟩
  exact integral_mul_iteratedDeriv i (hu.1.of_le (WithTop.coe_le_coe.mpr le_top))
    ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) hint1 hint2
    (tendsto_zero_sum_range i _ fun r hr ↦ (hterm r hr).1)
    (tendsto_zero_sum_range i _ fun r hr ↦ (hterm r hr).2)

/-- **Schwartz specialization of repeated integration by parts** for polynomial-weighted functions
$u(t) = (t - t_m)^p \omega(t)$ where $\omega$ has temperate growth. -/
theorem schwartz_integral_sub_pow_mul_iteratedDeriv (i p : ℕ) (tₘ : ℝ) {ω : ℝ → ℝ}
    (hω : Function.HasTemperateGrowth ω) (h : 𝓢(ℝ, ℝ)) :
    ∫ t : ℝ, (t - tₘ) ^ p * ω t * iteratedDeriv i h t =
      (-1 : ℝ) ^ i * ∫ t : ℝ, iteratedDeriv i (fun s : ℝ ↦ (s - tₘ) ^ p * ω s) t * h t :=
  schwartz_integral_hasTemperateGrowth_mul_iteratedDeriv i
    (((Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow p).mul hω) h

/-! ### Part 4: Higher-Order Plancherel–Parseval–Rayleigh (PPR) Identity -/

private lemma integrable_finset_sum_aux {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_range_le {k : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), f j) ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), f j ^ 2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (k + 1)) (fun _ ↦ (1 : ℝ))
    (fun j ↦ |f j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have habs : (∑ j ∈ Finset.range (k + 1), f j) ^ 2 ≤
      (∑ j ∈ Finset.range (k + 1), |f j|) ^ 2 := by
    rw [← sq_abs (∑ j ∈ Finset.range (k + 1), f j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact habs.trans hsq

private lemma fourier_modulate_apply (ξₘ : ℝ) (f : ℝ → ℂ) (η : ℝ) :
    𝓕 (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) η =
      𝓕 f (η + ξₘ) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma contDiff_modulate (γ : ℝ) {f : ℝ → ℂ} {p : ℕ} (hf : ContDiff ℝ p f) :
    ContDiff ℝ p (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) := by
  have hlin : ContDiff ℝ p (fun s : ℝ ↦ -((γ : ℂ) * (s : ℂ)) * Complex.I) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg).mul contDiff_const
  exact (contDiff_iff_contDiffAt.mpr fun s ↦
    (Complex.contDiff_exp.comp hlin).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [Function.comp_def]; push_cast; ring)).mul hf

private lemma iteratedDeriv_modulate_eq (γ : ℝ) (f : ℝ → ℂ) {k : ℕ}
    (hf : ContDiff ℝ k f) (t : ℝ) :
    iteratedDeriv k
        (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) t =
      Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * (-(γ : ℂ) * Complex.I) ^ (k - j) *
            iteratedDeriv j f t := by
  let c : ℂ := -((γ : ℂ) * Complex.I)
  have hfun : (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) =
      (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) * f := by
    ext s; simp only [Pi.mul_apply, c]; congr 2; push_cast; ring
  have hcexp : ContDiff ℝ k (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [hfun, iteratedDeriv_mul hcexp.contDiffAt hf.contDiffAt, ← Finset.sum_range_reflect,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_cexp_const_mul_real, show k + 1 - 1 - j = k - j from by omega,
    Nat.choose_symm hjk, Nat.sub_sub_self hjk,
    show c * (t : ℂ) = (-((γ * t : ℝ) : ℂ)) * Complex.I from by simp only [c]; push_cast; ring]
  simp only [c]; ring

private lemma norm_modulate_eq (γ : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    ‖Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) * f t‖ = ‖f t‖ := by
  have hnorm1 : ‖Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [show (-((γ * t : ℝ) : ℂ)) * Complex.I = (((-(γ * t) : ℝ) : ℂ) * Complex.I) from by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hnorm1, one_mul]

private lemma norm_iteratedDeriv_modulate_le (γ : ℝ) (f : ℝ → ℂ) {k : ℕ}
    (hf : ContDiff ℝ k f) (t : ℝ) :
    ‖iteratedDeriv k
        (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ≤
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * |γ| ^ (k - j) * ‖iteratedDeriv j f t‖ := by
  have hnorm_c : ‖-(γ : ℂ) * Complex.I‖ = |γ| := by
    rw [show -(γ : ℂ) * Complex.I = ((-γ : ℝ) : ℂ) * Complex.I from by push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]
  rw [iteratedDeriv_modulate_eq γ f hf t, norm_modulate_eq γ (fun _ ↦ _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hnorm_c]

private lemma norm_sq_iteratedDeriv_modulate_le (γ : ℝ) (f : ℝ → ℂ) {k : ℕ}
    (hf : ContDiff ℝ k f) (t : ℝ) :
    ‖iteratedDeriv k
        (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) ^ 2 * γ ^ (2 * (k - j)) * ‖iteratedDeriv j f t‖ ^ 2 := by
  have hle := (pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedDeriv_modulate_le γ f hf t) 2).trans
    (sq_sum_range_le (k := k)
      (fun j ↦ (Nat.choose k j : ℝ) * |γ| ^ (k - j) * ‖iteratedDeriv j f t‖))
  refine hle.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (k - j) 2, pow_mul, sq_abs, ← pow_mul]

private lemma integrable_iteratedDeriv_modulate (γ : ℝ) {p k : ℕ} (hk : k ≤ p) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f) (hf_int : ∀ j ≤ p, Integrable (iteratedDeriv j f) volume) :
    Integrable (iteratedDeriv k
      (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s)) volume := by
  have hcd := contDiff_modulate γ hf
  have hdom : Integrable
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * |γ| ^ (k - j) * ‖iteratedDeriv j f t‖) volume :=
    integrable_finset_sum_aux (Finset.range (k + 1)) _ fun j hj ↦
      (hf_int j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)).norm.const_mul _
  exact hdom.mono'
    ((hcd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)).aestronglyMeasurable)
    (Eventually.of_forall (norm_iteratedDeriv_modulate_le γ f (hf.of_le (Nat.cast_le.mpr hk))))

private lemma memLp_iteratedDeriv_modulate (γ : ℝ) {p k : ℕ} (hk : k ≤ p) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f) (hf_memLp : ∀ j ≤ p, MemLp (iteratedDeriv j f) 2 volume) :
    MemLp (iteratedDeriv k
      (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s)) 2 volume := by
  have hcd := contDiff_modulate γ hf
  refine (memLp_two_iff_integrable_sq_norm
    ((hcd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)).aestronglyMeasurable)).mpr ?_
  have hdom : Integrable
      (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) ^ 2 * γ ^ (2 * (k - j)) * ‖iteratedDeriv j f t‖ ^ 2) volume :=
    Integrable.const_mul
      (integrable_finset_sum_aux (Finset.range (k + 1)) _ fun j hj ↦
        ((hf_memLp j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)).integrable_norm_pow
          two_ne_zero).const_mul _) _
  exact hdom.mono'
    (((hcd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sq_iteratedDeriv_modulate_le γ f (hf.of_le (Nat.cast_le.mpr hk)) t)

private lemma fourier_iteratedDeriv (p : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ p g)
    (hg_int : ∀ k ≤ p, Integrable (iteratedDeriv k g) volume) (η : ℝ) :
    𝓕 (iteratedDeriv p g) η = (2 * Real.pi * Complex.I * (η : ℂ)) ^ p * 𝓕 g η := by
  induction p generalizing g with
  | zero => simp
  | succ p ih =>
    have hdg : ContDiff ℝ p (deriv g) := by
      rw [← iteratedDeriv_one]
      exact contDiff_iteratedDeriv_of_le hg (by omega : 1 + p ≤ (p + 1 : ℕ))
    have hdg_int : ∀ k ≤ p, Integrable (iteratedDeriv k (deriv g)) volume := fun k hk ↦ by
      simpa only [← iteratedDeriv_succ'] using hg_int (k + 1) (by omega)
    rw [iteratedDeriv_succ', ih hdg hdg_int,
      Real.fourier_deriv (by simpa only [iteratedDeriv_zero] using hg_int 0 (Nat.zero_le _))
        (hg.differentiable (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)))
        (by simpa only [iteratedDeriv_one] using hg_int 1 (by omega))]
    simp only [smul_eq_mul, pow_succ']; ring

private lemma fourier_iteratedDeriv_modulate (p : ℕ) (ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume) (η : ℝ) :
    𝓕 (iteratedDeriv p (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s)) η =
      (2 * Real.pi * Complex.I * (η : ℂ)) ^ p * 𝓕 f (η + ξₘ) := by
  rw [fourier_iteratedDeriv p (contDiff_modulate _ hf)
    (fun k hk ↦ integrable_iteratedDeriv_modulate _ hk hf hf_int), fourier_modulate_apply]

private lemma coeFn_fourier_toLp_iteratedDeriv_modulate {p : ℕ} (ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f) (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    {k : ℕ} (hk : k ≤ p)
    (hk_memLp : MemLp (iteratedDeriv k
      (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s))
      2 volume) :
    ⇑(𝓕 (hk_memLp.toLp (iteratedDeriv k
        (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s))) :
        Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun η : ℝ ↦ (2 * Real.pi * Complex.I * η) ^ k * 𝓕 f (η + ξₘ) :=
  ((integrable_iteratedDeriv_modulate _ hk hf hf_int).coeFn_fourier_toLp hk_memLp).trans
    (Eventually.of_forall fun η ↦
      fourier_iteratedDeriv_modulate k ξₘ (hf.of_le (Nat.cast_le.mpr hk))
        (fun j hj ↦ hf_int j (hj.trans hk)) η)

private lemma norm_two_pi_I_mul_pow_sq (η : ℝ) (p : ℕ) :
    ‖(2 * Real.pi * Complex.I * (η : ℂ)) ^ p‖ ^ 2 = (2 * Real.pi) ^ (2 * p) * η ^ (2 * p) := by
  have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [norm_pow, norm_mul, norm_mul, h2pi, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, ← mul_pow, ← pow_mul, mul_comm p 2, pow_mul, mul_pow, sq_abs,
    ← mul_pow, ← pow_mul]

private lemma lp_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

/-- **Higher-order frequency moment integrability**: if $f \in C^p(\mathbb{R}, \mathbb{C})$ has
$f^{(k)} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ for all $0 \le k \le p$, then
$\xi \mapsto (\xi - \xi_m)^{2p} \|\mathcal{F}f(\xi)\|^2$ is integrable on $\mathbb{R}$. -/
theorem integrable_sub_pow_mul_norm_fourier_sq (p : ℕ) (ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume) :
    Integrable (fun ξ : ℝ ↦ (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) volume := by
  set γ : ℝ := 2 * Real.pi * ξₘ
  set h : ℝ → ℂ := fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s
  have hp_mem := memLp_iteratedDeriv_modulate γ le_rfl hf hf_memLp
  have hae := coeFn_fourier_toLp_iteratedDeriv_modulate ξₘ hf hf_int le_rfl hp_mem
  have hint_eta :
      Integrable (fun η : ℝ ↦ (2 * Real.pi) ^ (2 * p) * (η ^ (2 * p) * ‖𝓕 f (η + ξₘ)‖ ^ 2))
        volume :=
    ((Lp.memLp (𝓕 (hp_mem.toLp (iteratedDeriv p h)) :
      Lp ℂ 2 (volume : Measure ℝ))).integrable_norm_pow two_ne_zero).congr
      (hae.mono fun η hη ↦ by
        dsimp only; rw [hη, norm_mul, mul_pow, norm_two_pi_I_mul_pow_sq]; ring)
  have hint_shift : Integrable (fun η : ℝ ↦ η ^ (2 * p) * ‖𝓕 f (η + ξₘ)‖ ^ 2) volume :=
    (hint_eta.const_mul ((2 * Real.pi) ^ (2 * p))⁻¹).congr (Eventually.of_forall fun η ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])
  exact (hint_shift.comp_sub_right ξₘ).congr (Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [sub_add_cancel])

/-- **Higher-order Plancherel–Parseval–Rayleigh (PPR) identity**: for
$f \in C^p(\mathbb{R}, \mathbb{C})$ with $f^{(k)} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ for all
$0 \le k \le p$ and any frequency center $\xi_m \in \mathbb{R}$,
$$\int_{\mathbb{R}} (\xi - \xi_m)^{2p} \|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi =
(2\pi)^{-2p} \int_{\mathbb{R}} \left\|\frac{\mathrm{d}^p}{\mathrm{d}t^p}
\bigl(e^{-2\pi i \xi_m t} f(t)\bigr)\right\|^2 \,\mathrm{d}t.$$ -/
theorem integral_sub_pow_mul_norm_fourier_sq (p : ℕ) (ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume) :
    ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2 =
      ((2 * Real.pi) ^ (2 * p))⁻¹ *
        ∫ t : ℝ, ‖iteratedDeriv p
          (fun s : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 := by
  set γ : ℝ := 2 * Real.pi * ξₘ
  set h : ℝ → ℂ := fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s
  have hp_mem := memLp_iteratedDeriv_modulate γ le_rfl hf hf_memLp
  have hae := coeFn_fourier_toLp_iteratedDeriv_modulate ξₘ hf hf_int le_rfl hp_mem
  have hnorm_eq : ∫ t : ℝ, ‖iteratedDeriv p h t‖ ^ 2 = ‖hp_mem.toLp (iteratedDeriv p h)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    exact integral_congr_ae (hp_mem.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hplanch :
      ∫ t : ℝ, ‖iteratedDeriv p h t‖ ^ 2 =
        ∫ η : ℝ, ‖⇑(𝓕 (hp_mem.toLp (iteratedDeriv p h)) :
          Lp ℂ 2 (volume : Measure ℝ)) η‖ ^ 2 := by
    rw [hnorm_eq, ← Lp.norm_fourier_eq (hp_mem.toLp (iteratedDeriv p h)), lp_norm_sq_eq_integral]
  have hfreq :
      (∫ η : ℝ, ‖⇑(𝓕 (hp_mem.toLp (iteratedDeriv p h)) :
          Lp ℂ 2 (volume : Measure ℝ)) η‖ ^ 2) =
        (2 * Real.pi) ^ (2 * p) * ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2 := by
    rw [← integral_add_right_eq_self (μ := volume)
        (fun ξ : ℝ ↦ (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) ξₘ, ← integral_const_mul]
    exact integral_congr_ae (hae.mono fun η hη ↦ by
      dsimp only; rw [hη, add_sub_cancel_right, norm_mul, mul_pow, norm_two_pi_I_mul_pow_sq]; ring)
  rw [hplanch, hfreq, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma schwartz_contDiff (f : 𝓢(ℝ, ℂ)) (p : ℕ) : ContDiff ℝ (p : ℕ) f :=
  (f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma schwartz_integrable_iteratedDeriv (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Integrable (iteratedDeriv k f) volume :=
  ((SchwartzMap.derivCLM ℝ ℂ)^[k] f).integrable.congr
    (Eventually.of_forall fun t ↦ coe_iterate_derivCLM f k t)

private lemma schwartz_memLp_iteratedDeriv (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    MemLp (iteratedDeriv k f) 2 volume :=
  ((SchwartzMap.derivCLM ℝ ℂ)^[k] f).memLp 2 two_ne_zero |>.ae_eq
    (Eventually.of_forall fun t ↦ coe_iterate_derivCLM f k t)

private lemma schwartz_integrable_sub_pow_mul_norm_sq (f : 𝓢(ℝ, ℂ)) (tₘ : ℝ) (m k : ℕ) :
    Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * m) * ‖iteratedDeriv k f t‖ ^ 2) volume := by
  have hpol : Function.HasTemperateGrowth (fun t : ℝ ↦ ((t - tₘ) ^ m : ℝ)) :=
    (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow m
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ ((t - tₘ) ^ m : ℝ))
    ((SchwartzMap.derivCLM ℝ ℂ)^[k] f)
  refine ((ψ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [ψ]
  rw [SchwartzMap.smulLeftCLM_apply_apply hpol, coe_iterate_derivCLM, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm m 2]

/-- **Schwartz higher-order Plancherel–Parseval–Rayleigh (PPR) identity**: for any
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, $p \in \mathbb{N}$, and $\xi_m \in \mathbb{R}$,
$$\int_{\mathbb{R}} (\xi - \xi_m)^{2p} \|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi =
(2\pi)^{-2p} \int_{\mathbb{R}} \left\|\frac{\mathrm{d}^p}{\mathrm{d}t^p}
\bigl(e^{-2\pi i \xi_m t} f(t)\bigr)\right\|^2 \,\mathrm{d}t.$$ -/
theorem schwartz_integral_sub_pow_mul_norm_fourier_sq (p : ℕ) (ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2 =
      ((2 * Real.pi) ^ (2 * p))⁻¹ *
        ∫ t : ℝ, ‖iteratedDeriv p
          (fun s : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 :=
  integral_sub_pow_mul_norm_fourier_sq p ξₘ (schwartz_contDiff f p)
    (fun k _ ↦ schwartz_integrable_iteratedDeriv f k)
    (fun k _ ↦ schwartz_memLp_iteratedDeriv f k)

/-! ### Part 5: Integration-by-Parts Representation of the $2p$-Order HPW Functional -/

/-- The $2p$-order Heisenberg–Pauli–Weyl (HPW) uncertainty functional centered at $(t_m, \xi_m)$:
$$\mathcal{H}_p(t_m, \xi_m; f) := \sum_{l = 0}^{\lfloor p/2 \rfloor} (-1)^{p - l} \,
\mathrm{PaperLib.Nat.waringCoeff}(p, l) \, \frac{p!}{(2l)!} \int_{\mathbb{R}} (t - t_m)^{2l}
\left\|\frac{\mathrm{d}^l}{\mathrm{d}t^l}\bigl(e^{-2\pi i \xi_m t} f(t)\bigr)\right\|^2
\,\mathrm{d}t.$$ -/
@[expose]
noncomputable def hpwFunctional (p : ℕ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∑ l ∈ Finset.range (p / 2 + 1),
    (-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ) *
      ((Nat.factorial p / Nat.factorial (2 * l) : ℕ) : ℝ) *
      ∫ t : ℝ, (t - tₘ) ^ (2 * l) *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2

/-- Definitional unfolding of `hpwFunctional`. -/
@[simp, grind =]
theorem hpwFunctional_def (p : ℕ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) :
    hpwFunctional p tₘ ξₘ f =
      ∑ l ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ) *
          ((Nat.factorial p / Nat.factorial (2 * l) : ℕ) : ℝ) *
          ∫ t : ℝ, (t - tₘ) ^ (2 * l) *
            ‖iteratedDeriv l (fun s : ℝ ↦
              Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 :=
  rfl

private lemma pow_two_mul_le_one_add {a m : ℕ} (ham : a ≤ m) (s : ℝ) :
    s ^ (2 * a) ≤ 1 + s ^ (2 * m) := by
  rw [pow_mul, pow_mul]
  rcases le_total (s ^ 2) 1 with hs1 | hs1
  · exact (pow_le_one₀ (sq_nonneg s) hs1).trans
      (le_add_of_nonneg_right (pow_nonneg (sq_nonneg s) m))
  · exact (pow_le_pow_right₀ hs1 ham).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_sub_pow_mul_norm_iteratedDeriv_modulate_sq {p a b : ℕ}
    (hab : a + b ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * a) *
      ‖iteratedDeriv b (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) volume := by
  set γ : ℝ := 2 * Real.pi * ξₘ
  have hcd := contDiff_modulate γ hf
  have hterm : ∀ j ≤ b,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * a) * ‖iteratedDeriv j f t‖ ^ 2) volume := by
    intro j hj
    have hjp : j ≤ p := by omega
    have hL2 := (hf_memLp j hjp).integrable_norm_pow two_ne_zero
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simpa using hL2
    · refine (hL2.add (hf_mom j (by omega))).mono'
        (((continuous_id.sub continuous_const).pow (2 * a)).aestronglyMeasurable.mul
          (((hf.continuous_iteratedDeriv j (Nat.cast_le.mpr hjp)).norm.pow
            2).aestronglyMeasurable))
        (Eventually.of_forall fun t ↦ by
          change ‖(t - tₘ) ^ (2 * a) * ‖iteratedDeriv j f t‖ ^ 2‖ ≤
            ‖iteratedDeriv j f t‖ ^ 2 + (t - tₘ) ^ (2 * (p - j)) * ‖iteratedDeriv j f t‖ ^ 2
          rw [Real.norm_of_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul a) _) (sq_nonneg _))]
          have hle := pow_two_mul_le_one_add (by omega : a ≤ p - j) (t - tₘ)
          nlinarith [sq_nonneg ‖iteratedDeriv j f t‖])
  have hdom : Integrable
      (fun t : ℝ ↦ ((b + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (b + 1),
        (Nat.choose b j : ℝ) ^ 2 * γ ^ (2 * (b - j)) *
          ((t - tₘ) ^ (2 * a) * ‖iteratedDeriv j f t‖ ^ 2)) volume :=
    Integrable.const_mul
      (integrable_finset_sum_aux (Finset.range (b + 1)) _ fun j hj ↦
        (hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _) _
  refine hdom.mono'
    (((continuous_id.sub continuous_const).pow (2 * a)).aestronglyMeasurable.mul
      (((hcd.continuous_iteratedDeriv b
        (Nat.cast_le.mpr (by omega))).norm.pow 2).aestronglyMeasurable))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul a) _) (sq_nonneg _)),
    Finset.mul_sum]
  have hsq := norm_sq_iteratedDeriv_modulate_le γ f
    (hf.of_le (Nat.cast_le.mpr (by omega : (b : ℕ) ≤ p))) t
  refine (mul_le_mul_of_nonneg_left hsq (Even.pow_nonneg (even_two_mul a) _)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_finset_sum_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_sub_pow_mul_norm_mul_norm_iteratedDeriv_modulate {p a b r : ℕ}
    (hab : a + b ≤ r) (hr : r ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    Integrable (fun t : ℝ ↦ |t - tₘ| ^ r *
      ‖iteratedDeriv a (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ *
      ‖iteratedDeriv b (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖) volume := by
  set h : ℝ → ℂ := fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hcd := contDiff_modulate (2 * Real.pi * ξₘ) hf
  let r₁ : ℕ := min r (p - a)
  let r₂ : ℕ := r - r₁
  have h1 := integrable_sub_pow_mul_norm_iteratedDeriv_modulate_sq
    (by omega : r₁ + a ≤ p) tₘ ξₘ hf hf_memLp hf_mom
  have h2 := integrable_sub_pow_mul_norm_iteratedDeriv_modulate_sq
    (by omega : r₂ + b ≤ p) tₘ ξₘ hf hf_memLp hf_mom
  refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono'
    ((((continuous_id.sub continuous_const).abs.pow r).aestronglyMeasurable.mul
      (hcd.continuous_iteratedDeriv a (Nat.cast_le.mpr (by omega))).aestronglyMeasurable.norm).mul
      (hcd.continuous_iteratedDeriv b (Nat.cast_le.mpr (by omega))).aestronglyMeasurable.norm)
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq₁ : (|t - tₘ| ^ r₁ * ‖iteratedDeriv a h t‖) ^ 2 =
      (t - tₘ) ^ (2 * r₁) * ‖iteratedDeriv a h t‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm r₁ 2, pow_mul, sq_abs, ← pow_mul]
  have hsq₂ : (|t - tₘ| ^ r₂ * ‖iteratedDeriv b h t‖) ^ 2 =
      (t - tₘ) ^ (2 * r₂) * ‖iteratedDeriv b h t‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm r₂ 2, pow_mul, sq_abs, ← pow_mul]
  rw [show |t - tₘ| ^ r = |t - tₘ| ^ r₁ * |t - tₘ| ^ r₂ from by
    rw [← pow_add, show r₁ + r₂ = r from by omega]]
  nlinarith [sq_nonneg (|t - tₘ| ^ r₁ * ‖iteratedDeriv a h t‖ -
    |t - tₘ| ^ r₂ * ‖iteratedDeriv b h t‖)]

private lemma integrable_sub_pow_mul_re_iteratedDeriv_modulate {p a b r : ℕ}
    (hab : a + b ≤ r) (hr : r ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    Integrable (fun t : ℝ ↦ (t - tₘ) ^ r *
      (iteratedDeriv a (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t *
        starRingEnd ℂ (iteratedDeriv b (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t)).re)
      volume := by
  set h : ℝ → ℂ := fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hcd := contDiff_modulate (2 * Real.pi * ξₘ) hf
  refine (integrable_sub_pow_mul_norm_mul_norm_iteratedDeriv_modulate
    hab hr tₘ ξₘ hf hf_memLp hf_mom).mono'
    (((continuous_id.sub continuous_const).pow r).aestronglyMeasurable.mul
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((hcd.continuous_iteratedDeriv a (Nat.cast_le.mpr (by omega))).aestronglyMeasurable.mul
          (continuous_star.comp_aestronglyMeasurable
            (hcd.continuous_iteratedDeriv b
              (Nat.cast_le.mpr (by omega))).aestronglyMeasurable))))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) _)
  have := Complex.abs_re_le_norm (iteratedDeriv a h t * starRingEnd ℂ (iteratedDeriv b h t))
  rwa [norm_mul, Complex.norm_conj] at this

private lemma tendsto_zero_sub_pow_mul_re_iteratedDeriv_modulate {p a b r : ℕ}
    (hab : a + b + 1 ≤ r) (hr : r ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    let g : ℝ → ℝ := fun t ↦ (t - tₘ) ^ r *
      (iteratedDeriv a (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t *
        starRingEnd ℂ (iteratedDeriv b (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t)).re
    Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  intro g
  set γ : ℝ := 2 * Real.pi * ξₘ
  set h : ℝ → ℂ := fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s
  have hcd := contDiff_modulate γ hf
  have hg_int := integrable_sub_pow_mul_re_iteratedDeriv_modulate
    (by omega : a + b ≤ r) hr tₘ ξₘ hf hf_memLp hf_mom
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  let g' : ℝ → ℝ := fun t ↦
    ((r' + 1 : ℕ) : ℝ) * ((t - tₘ) ^ r' *
      (iteratedDeriv a h t * starRingEnd ℂ (iteratedDeriv b h t)).re) +
    ((t - tₘ) ^ (r' + 1) *
      (iteratedDeriv (a + 1) h t * starRingEnd ℂ (iteratedDeriv b h t)).re +
     (t - tₘ) ^ (r' + 1) *
      (iteratedDeriv a h t * starRingEnd ℂ (iteratedDeriv (b + 1) h t)).re)
  have hg'_int : Integrable g' volume :=
    ((integrable_sub_pow_mul_re_iteratedDeriv_modulate
      (by omega : a + b ≤ r') (by omega : r' ≤ p) tₘ ξₘ hf hf_memLp hf_mom).const_mul _).add
    ((integrable_sub_pow_mul_re_iteratedDeriv_modulate
      (by omega : (a + 1) + b ≤ r' + 1) hr tₘ ξₘ hf hf_memLp hf_mom).add
     (integrable_sub_pow_mul_re_iteratedDeriv_modulate
      (by omega : a + (b + 1) ≤ r' + 1) hr tₘ ξₘ hf hf_memLp hf_mom))
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - tₘ) ^ (r' + 1))
        (((r' + 1 : ℕ) : ℝ) * (t - tₘ) ^ r') t :=
      (((hasDerivAt_id t).sub_const tₘ).pow (r' + 1)).congr_deriv (by simp)
    have ha_cd : HasDerivAt (iteratedDeriv a h) (iteratedDeriv (a + 1) h t) t := by
      rw [iteratedDeriv_succ]
      exact ((hcd.differentiable_iteratedDeriv a
        (Nat.cast_lt.mpr (by omega))).differentiableAt).hasDerivAt
    have hb_cd : HasDerivAt (iteratedDeriv b h) (iteratedDeriv (b + 1) h t) t := by
      rw [iteratedDeriv_succ]
      exact ((hcd.differentiable_iteratedDeriv b
        (Nat.cast_lt.mpr (by omega))).differentiableAt).hasDerivAt
    have hre : HasDerivAt
        (fun s : ℝ ↦ (iteratedDeriv a h s * starRingEnd ℂ (iteratedDeriv b h s)).re)
        (iteratedDeriv (a + 1) h t * starRingEnd ℂ (iteratedDeriv b h t) +
          iteratedDeriv a h t * starRingEnd ℂ (iteratedDeriv (b + 1) h t)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (ha_cd.mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hb_cd))
    refine (hpow.mul hre).congr_deriv ?_
    simp only [g', Complex.add_re]; ring
  exact ⟨tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ ↦ hderiv x)
      hg'_int.integrableOn hg_int.integrableOn,
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ ↦ hderiv x)
      hg'_int.integrableOn hg_int.integrableOn⟩

private lemma iteratedDeriv_sub_pow (n k : ℕ) (tₘ t : ℝ) (hk : k ≤ n) :
    iteratedDeriv k (fun s : ℝ ↦ (s - tₘ) ^ n) t =
      ((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) * (t - tₘ) ^ (n - k) := by
  induction k generalizing t with
  | zero => simp [Nat.div_self (Nat.factorial_pos n)]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ ↦ (s - tₘ) ^ n) =
      fun s : ℝ ↦ ((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) * (s - tₘ) ^ (n - k) from
      funext fun s ↦ ih s (by omega)]
    have hderiv : HasDerivAt
        (fun s : ℝ ↦ ((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) * (s - tₘ) ^ (n - k))
        (((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) *
          (((n - k : ℕ) : ℝ) * (t - tₘ) ^ (n - k - 1))) t := by
      simpa using (((hasDerivAt_id t).sub_const tₘ).pow (n - k)).const_mul _
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    have hfac : Nat.factorial (n - k) = (n - k) * Nat.factorial (n - (k + 1)) := by
      rw [hm, Nat.factorial_succ, show m = n - (k + 1) from by omega]
    have hmul : Nat.factorial n / Nat.factorial (n - k) * (n - k) * Nat.factorial (n - (k + 1)) =
        Nat.factorial n := by
      rw [mul_assoc, ← hfac, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
    have hdiv : Nat.factorial n / Nat.factorial (n - k) * (n - k) =
        Nat.factorial n / Nat.factorial (n - (k + 1)) :=
      (Nat.div_eq_of_eq_mul_left (Nat.factorial_pos _) hmul.symm).symm
    rw [hderiv.deriv, ← mul_assoc, ← Nat.cast_mul, hdiv, show n - k - 1 = n - (k + 1) from by omega]

private lemma contDiff_norm_sq_iteratedDeriv_modulate (γ : ℝ) {f : ℝ → ℂ} {l m : ℕ}
    (hf : ContDiff ℝ (l + m) f) :
    ContDiff ℝ m (fun s : ℝ ↦ ‖iteratedDeriv l
      (fun r : ℝ ↦ Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) := by
  set h : ℝ → ℂ := fun r : ℝ ↦ Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r
  have hcd_l := contDiff_iteratedDeriv_of_le (contDiff_modulate γ hf) (le_rfl : l + m ≤ l + m)
  rw [show (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) =
      fun s : ℝ ↦ (iteratedDeriv l h s).re * (iteratedDeriv l h s).re +
        (iteratedDeriv l h s).im * (iteratedDeriv l h s).im from
      funext fun s ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]]
  exact ((Complex.reCLM.contDiff.comp hcd_l).mul (Complex.reCLM.contDiff.comp hcd_l)).add
    ((Complex.imCLM.contDiff.comp hcd_l).mul (Complex.imCLM.contDiff.comp hcd_l))

private lemma iteratedDeriv_norm_sq_modulate_eq (γ : ℝ) {f : ℝ → ℂ} {l m : ℕ}
    (hf : ContDiff ℝ (l + m) f) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ ‖iteratedDeriv l
        (fun r : ℝ ↦ Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
        (iteratedDeriv (l + j) (fun r : ℝ ↦
            Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r) t *
          starRingEnd ℂ (iteratedDeriv (l + (m - j)) (fun r : ℝ ↦
            Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r) t)).re := by
  set h : ℝ → ℂ := fun r : ℝ ↦ Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r
  have hcomp :
      iteratedDeriv m (fun s : ℝ ↦ ((‖iteratedDeriv l h s‖ ^ 2 : ℝ) : ℂ)) t =
        ((iteratedDeriv m (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t : ℝ) : ℂ) :=
    iteratedDeriv_clm_comp (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
      (contDiff_norm_sq_iteratedDeriv_modulate γ hf) t
  have hid := iteratedDeriv_norm_sq_eq h (contDiff_modulate γ hf) t
  rw [hcomp] at hid
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using congrArg Complex.re hid

private lemma integrable_sub_pow_mul_iteratedDeriv_norm_sq_modulate {p l m : ℕ}
    (hlm : 2 * l + m ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    Integrable (fun t : ℝ ↦ (t - tₘ) ^ p *
      iteratedDeriv m (fun s : ℝ ↦ ‖iteratedDeriv l
        (fun r : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2)
        t) volume := by
  set γ : ℝ := 2 * Real.pi * ξₘ
  set h : ℝ → ℂ := fun r : ℝ ↦ Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r
  have hlm' : l + m ≤ p := by omega
  rw [show (fun t : ℝ ↦ (t - tₘ) ^ p * iteratedDeriv m (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
        ((t - tₘ) ^ p *
          (iteratedDeriv (l + j) h t * starRingEnd ℂ (iteratedDeriv (l + (m - j)) h t)).re) from
      funext fun t ↦ by
        rw [iteratedDeriv_norm_sq_modulate_eq γ (hf.of_le (Nat.cast_le.mpr hlm')) t,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine integrable_finset_sum_aux (Finset.range (m + 1)) _ fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (integrable_sub_pow_mul_re_iteratedDeriv_modulate
    (by omega : (l + j) + (l + (m - j)) ≤ p) le_rfl tₘ ξₘ hf hf_memLp hf_mom).const_mul _

/-- **Integration-by-parts representation of the $2p$-order HPW functional**: for $p \ge 1$ and
$f \in C^p(\mathbb{R}, \mathbb{C})$ with finite Sobolev moments,
$$\mathcal{H}_p(t_m, \xi_m; f) = 2 \, \mathrm{Re} \int_{\mathbb{R}} (t - t_m)^p \,
h(t) \, \overline{h^{(p)}(t)} \,\mathrm{d}t, \qquad h(t) = e^{-2\pi i \xi_m t} f(t).$$ -/
theorem hpwFunctional_eq_two_mul_re_integral {p : ℕ} (hp : 1 ≤ p) (tₘ ξₘ : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    hpwFunctional p tₘ ξₘ f =
      2 * (∫ t : ℝ, (t - tₘ) ^ p *
        (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t *
          starRingEnd ℂ (iteratedDeriv p (fun s : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t))).re := by
  let h : ℝ → ℂ :=
    fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hcd := contDiff_modulate (2 * Real.pi * ξₘ) hf
  have hterm_ibp : ∀ l ∈ Finset.range (p / 2 + 1),
      ((Nat.factorial p / Nat.factorial (2 * l) : ℕ) : ℝ) *
        ∫ t : ℝ, (t - tₘ) ^ (2 * l) * ‖iteratedDeriv l h t‖ ^ 2 =
      (-1 : ℝ) ^ (p - 2 * l) *
        ∫ t : ℝ, (t - tₘ) ^ p *
          iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t := by
    intro l hl
    have h2lp : 2 * l ≤ p := by
      linarith [Nat.mul_le_of_le_div 2 l p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    have hle1 : l + (p - 2 * l) ≤ p := by omega
    have hu_cd : ContDiff ℝ ((p - 2 * l : ℕ)) (fun s : ℝ ↦ (s - tₘ) ^ p) :=
      ContDiff.pow (contDiff_id.sub contDiff_const) p
    have hh_cd : ContDiff ℝ ((p - 2 * l : ℕ)) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) :=
      contDiff_norm_sq_iteratedDeriv_modulate (2 * Real.pi * ξₘ)
        (hf.of_le (Nat.cast_le.mpr hle1))
    have hint1 := integrable_sub_pow_mul_iteratedDeriv_norm_sq_modulate
      (by omega : 2 * l + (p - 2 * l) ≤ p) tₘ ξₘ hf hf_memLp hf_mom
    have heq_fac : (fun t : ℝ ↦ iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ (s - tₘ) ^ p) t *
        ‖iteratedDeriv l h t‖ ^ 2) =
        fun t : ℝ ↦ ((Nat.factorial p / Nat.factorial (2 * l) : ℕ) : ℝ) *
          ((t - tₘ) ^ (2 * l) * ‖iteratedDeriv l h t‖ ^ 2) :=
      funext fun t ↦ by
        rw [iteratedDeriv_sub_pow p (p - 2 * l) tₘ t (by omega),
          show p - (p - 2 * l) = 2 * l from by omega]; ring
    have hint2 : Integrable (fun t : ℝ ↦
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ (s - tₘ) ^ p) t *
          ‖iteratedDeriv l h t‖ ^ 2) volume := by
      rw [heq_fac]
      exact (integrable_sub_pow_mul_norm_iteratedDeriv_modulate_sq
        (by omega : l + l ≤ p) tₘ ξₘ hf hf_memLp hf_mom).const_mul _
    have hbdy : ∀ (flt : Filter ℝ), (flt = atTop ∨ flt = atBot) →
        Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range (p - 2 * l),
          (-1 : ℝ) ^ r * (iteratedDeriv r (fun s : ℝ ↦ (s - tₘ) ^ p) t *
            iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t))
          flt (𝓝 0) := fun flt hflt ↦ by
      refine tendsto_zero_sum_range (p - 2 * l) _ fun r hr ↦ ?_
      have hrp : r ≤ p := by omega
      have hle2 : l + (p - 2 * l - 1 - r) ≤ p := by omega
      rw [show (fun t : ℝ ↦ (-1 : ℝ) ^ r *
          (iteratedDeriv r (fun s : ℝ ↦ (s - tₘ) ^ p) t *
            iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t)) =
          fun t : ℝ ↦ ∑ j ∈ Finset.range (p - 2 * l - 1 - r + 1),
            ((-1 : ℝ) ^ r * ((Nat.factorial p / Nat.factorial (p - r) : ℕ) : ℝ) *
              (Nat.choose (p - 2 * l - 1 - r) j : ℝ)) *
            ((t - tₘ) ^ (p - r) *
              (iteratedDeriv (l + j) h t *
                starRingEnd ℂ (iteratedDeriv (l + (p - 2 * l - 1 - r - j)) h t)).re) from
          funext fun t ↦ by
            rw [iteratedDeriv_sub_pow p r tₘ t hrp,
              iteratedDeriv_norm_sq_modulate_eq (2 * Real.pi * ξₘ)
                (hf.of_le (Nat.cast_le.mpr hle2)) t,
              Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine tendsto_zero_sum_range (p - 2 * l - 1 - r + 1) _ fun j hj ↦ ?_
      have hlim := tendsto_zero_sub_pow_mul_re_iteratedDeriv_modulate
        (by omega : (l + j) + (l + (p - 2 * l - 1 - r - j)) + 1 ≤ p - r)
        (by omega : p - r ≤ p) tₘ ξₘ hf hf_memLp hf_mom
      rcases hflt with rfl | rfl
      · simpa only [mul_zero] using hlim.1.const_mul _
      · simpa only [mul_zero] using hlim.2.const_mul _
    have hibp := integral_mul_iteratedDeriv (p - 2 * l) hu_cd hh_cd hint1 hint2
      (hbdy atTop (Or.inl rfl)) (hbdy atBot (Or.inr rfl))
    rw [heq_fac, integral_const_mul] at hibp
    rw [hibp, ← mul_assoc, ← mul_assoc, ← pow_add,
      show (p - 2 * l) + (p - 2 * l) = 2 * (p - 2 * l) from by omega, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [hpwFunctional_def]
  have hsum_eq :
      (∑ l ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ) *
          ((Nat.factorial p / Nat.factorial (2 * l) : ℕ) : ℝ) *
          ∫ t : ℝ, (t - tₘ) ^ (2 * l) * ‖iteratedDeriv l h t‖ ^ 2) =
      ∫ t : ℝ, (t - tₘ) ^ p *
        ∑ l ∈ Finset.range (p / 2 + 1),
          (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
            iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t := by
    have hterm_int : ∀ l ∈ Finset.range (p / 2 + 1),
        Integrable (fun t : ℝ ↦ (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
          ((t - tₘ) ^ p *
            iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t)) volume :=
      fun l hl ↦ (integrable_sub_pow_mul_iteratedDeriv_norm_sq_modulate
        (by have := Nat.mul_le_of_le_div 2 l p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
            omega)
        tₘ ξₘ hf hf_memLp hf_mom).const_mul _
    rw [show (fun t : ℝ ↦ (t - tₘ) ^ p * ∑ l ∈ Finset.range (p / 2 + 1),
          (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
            iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t) =
        fun t : ℝ ↦ ∑ l ∈ Finset.range (p / 2 + 1),
          (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
            ((t - tₘ) ^ p *
              iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t) from
        funext fun t ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finset_sum_aux _ _ hterm_int]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    conv_rhs => rw [integral_const_mul]
    rw [mul_assoc ((-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ)), hterm_ibp l hl]
    have h2lp := Nat.mul_le_of_le_div 2 l p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    have hsign : (-1 : ℝ) ^ (p - l) * (-1 : ℝ) ^ (p - 2 * l) = (-1 : ℝ) ^ l := by
      rw [← pow_add, show (p - l) + (p - 2 * l) = l + 2 * (p - 2 * l) from by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← mul_assoc ((-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ)),
      mul_right_comm ((-1 : ℝ) ^ (p - l)), hsign]
  rw [hsum_eq]
  have hwaring_pt : ∀ t : ℝ,
      (∑ l ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
          iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t) =
      2 * (h t * starRingEnd ℂ (iteratedDeriv p h t)).re := fun t ↦ by
    have hre := congrArg Complex.re (iteratedDeriv_mul_conj_add h hp hcd t)
    have hconj : (iteratedDeriv p h t * starRingEnd ℂ (h t)).re =
        (h t * starRingEnd ℂ (iteratedDeriv p h t)).re := by
      simp [Complex.mul_re]; ring
    rw [Complex.add_re, hconj, ← two_mul] at hre
    refine (hre.trans ?_).symm
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h2lp := Nat.mul_le_of_le_div 2 l p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    change ((-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff p l : ℕ) : ℂ) * iteratedDeriv (p - 2 * l)
      (fun s : ℝ ↦ Complex.ofRealCLM (‖iteratedDeriv l h s‖ ^ 2)) t).re = _
    rw [iteratedDeriv_clm_comp (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
      (contDiff_norm_sq_iteratedDeriv_modulate (2 * Real.pi * ξₘ)
        (hf.of_le (Nat.cast_le.mpr (by omega : l + (p - 2 * l) ≤ p)))) t,
      show (-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff p l : ℕ) : ℂ) *
        (Complex.ofRealCLM (iteratedDeriv (p - 2 * l)
          (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t)) =
        (((-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
          iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t : ℝ) : ℂ) from by
        change (-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff p l : ℕ) : ℂ) *
          ((iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t : ℝ) : ℂ) = _
        push_cast; ring,
      Complex.ofReal_re]
  simp_rw [hwaring_pt]
  have hint_prod := integrable_sub_pow_mul_norm_mul_norm_iteratedDeriv_modulate
    (by omega : 0 + p ≤ p) le_rfl tₘ ξₘ hf hf_memLp hf_mom
  rw [iteratedDeriv_zero] at hint_prod
  have hint_c : Integrable (fun t : ℝ ↦ ((t - tₘ : ℝ) : ℂ) ^ p *
      (h t * starRingEnd ℂ (iteratedDeriv p h t))) volume :=
    hint_prod.mono'
      (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow
        p).aestronglyMeasurable.mul (hcd.continuous.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable
          (hcd.continuous_iteratedDeriv p le_rfl).aestronglyMeasurable)))
      (Eventually.of_forall fun t ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj,
          ← mul_assoc])
  have hre_int := integral_re hint_c
  simp only [RCLike.re_to_complex] at hre_int
  rw [show (∫ t : ℝ, (↑t - ↑tₘ) ^ p * (h t * starRingEnd ℂ (iteratedDeriv p h t))) =
      ∫ t : ℝ, ((t - tₘ : ℝ) : ℂ) ^ p * (h t * starRingEnd ℂ (iteratedDeriv p h t)) from
      integral_congr_ae (.of_forall fun t ↦ by push_cast; rfl), ← hre_int, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]; ring)
end
end MeasureTheory
