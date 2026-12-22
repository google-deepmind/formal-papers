module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Dirichlet's Hyperbola Method, Number-Field Ideal Hyperbola Identity, and Mean-Value Asymptotics

`PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod` develops Dirichlet's hyperbola method
and its classical analytic number theory applications. For an arithmetic function
$f : \mathbb{N} \to M$ and a real cutoff $x \in \mathbb{R}$, the inclusive summatory function
$S_f(x) = \sum_{1 \le n \le \lfloor x \rfloor} f(n)$ converts Dirichlet convolution into
lattice-point summation below $ab \le x$. Splitting the hyperbolic region along cutoffs
$u, v \ge 0$ with $uv = x$ yields Dirichlet's two-parameter hyperbola identity across rational
integers and algebraic number fields:

1. **Summatory API and two-parameter hyperbola identity**: `PaperLib.ArithmeticFunction.summatory`
   at `AddCommMonoid` generality, $\zeta$ and $\mathrm{id}$ closed forms, one-parameter convolution
   regrouping, subtraction-free `Semiring` (`PaperLib.ArithmeticFunction.summatory_mul_add_mul_eq`)
   and `CommRing` (`PaperLib.ArithmeticFunction.summatory_mul_eq_hyperbola`) hyperbola identities,
   and $\sqrt{x}$ specializations.
2. **Number-field ideal hyperbola identity**: norm-regrouping bridge between
   `TauCeti.idealSummatory` and `PaperLib.ArithmeticFunction.summatory` via `TauCeti.normCoeff`,
   fiberwise reindexing over `TauCeti.idealsLE`, and two-parameter / $\sqrt{x}$ hyperbola
   identities for `TauCeti.IdealArithmeticFunction.convolution`.
3. **Dirichlet's two-term divisor asymptotic**: sharp harmonic-discrepancy bounds
   $0 \le \sum_{n=1}^N \frac{1}{n} - \log N - \gamma \le \frac{1}{N}$ ($N \ge 1$) and the uniform
   bound $\bigl|\sum_{n \le x} \sigma_0(n) - (x \log x + (2\gamma - 1)x)\bigr| \le 6\sqrt{x}$ for
   $x \ge 1$, hence $O(\sqrt{x})$ along `Filter.atTop`.
4. **Mean-value asymptotics for $\sigma_1$ and $\varphi$**: $\sigma_1 = \mathrm{id} \ast \zeta$,
   $\varphi = \mathrm{id} \ast \mu$, $\sum_{d=1}^\infty \mu(d)/d^2 = 6/\pi^2$, a general uniform
   bound for $\mathrm{id} \ast g$ ($|g(d)| \le 1$) with remainder $2x(\log x + 1)$, and
   $O(x \log x)$ asymptotics for $\sum_{n \le x} \sigma_1(n)$ and $\sum_{n \le x} \varphi(n)$.

## Main declarations

- `PaperLib.ArithmeticFunction.summatory`, `PaperLib.ArithmeticFunction.summatory_zeta`,
  `PaperLib.ArithmeticFunction.summatory_id`: inclusive summatory function of an
  `ArithmeticFunction` and closed forms for $\zeta$ and $\mathrm{id}$.
- `PaperLib.ArithmeticFunction.summatory_mul_add_mul_eq`,
  `PaperLib.ArithmeticFunction.summatory_mul_eq_hyperbola`,
  `PaperLib.ArithmeticFunction.summatory_mul_eq_sqrt_hyperbola`,
  `PaperLib.ArithmeticFunction.summatory_sq_eq_sqrt_hyperbola`: Dirichlet's two-parameter
  hyperbola identity over semirings and commutative rings, plus $\sqrt{x}$ specializations.
- `PaperLib.idealSummatory_eq_summatory_normCoeff`,
  `PaperLib.sum_Icc_normCoeff_mul_idealSummatory`,
  `PaperLib.idealSummatory_convolution_eq_hyperbola`,
  `PaperLib.idealSummatory_convolution_eq_sqrt_hyperbola`: number-field ideal hyperbola identities.
- `PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_nonneg`,
  `PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_le`,
  `PaperLib.ArithmeticFunction.abs_summatory_sigma_zero_sub_le`,
  `PaperLib.ArithmeticFunction.isBigO_summatory_sigma_zero_sub`: sharp harmonic-discrepancy bounds
  and Dirichlet's $O(\sqrt{x})$ two-term divisor asymptotic.
- `PaperLib.ArithmeticFunction.hasSum_moebius_div_sq`,
  `PaperLib.ArithmeticFunction.abs_summatory_id_mul_sub_le`,
  `PaperLib.ArithmeticFunction.abs_summatory_sigma_one_sub_le`,
  `PaperLib.ArithmeticFunction.isBigO_summatory_sigma_one_sub`,
  `PaperLib.ArithmeticFunction.abs_summatory_totient_sub_le`,
  `PaperLib.ArithmeticFunction.isBigO_summatory_totient_sub`: Möbius quadratic series evaluation
  and uniform mean-value asymptotics for $\sigma_1$ and $\varphi$.
-/

public section

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma

/-! ### Summatory functions of arithmetic functions -/

section SummatoryAddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- The inclusive summatory function $S_f(x) = \sum_{1 \le n \le \lfloor x \rfloor} f(n)$ of an
arithmetic function $f : \mathrm{ArithmeticFunction}\ M$ up to a real cutoff $x \in \mathbb{R}$.
For $x < 1$, `⌊x⌋₊ = 0` so the sum over `Finset.Icc 1 0` vanishes cleanly. -/
@[expose] noncomputable def summatory (f : ArithmeticFunction M) (x : ℝ) : M :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n

/-- Function-level unfolding of `PaperLib.ArithmeticFunction.summatory`. -/
theorem summatory_def (f : ArithmeticFunction M) :
    summatory f = fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n :=
  rfl

/-- Pointwise evaluation of `PaperLib.ArithmeticFunction.summatory` at a real cutoff $x$. -/
@[simp, grind =]
theorem summatory_apply (f : ArithmeticFunction M) (x : ℝ) :
    summatory f x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n :=
  rfl

/-- At a natural cutoff $N \in \mathbb{N}$, `summatory f N` sums $f(n)$ over $1 \le n \le N$. -/
theorem summatory_natCast (f : ArithmeticFunction M) (N : ℕ) :
    summatory f (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, f n := by rw [summatory_apply, Nat.floor_natCast]

/-- Every real cutoff $x \in \mathbb{R}$ gives the same summatory value as its natural floor
`⌊x⌋₊` (including $x < 0$, where both cutoffs yield empty `Finset.Icc 1 0` sums). -/
theorem summatory_eq_summatory_natFloor (f : ArithmeticFunction M) (x : ℝ) :
    summatory f x = summatory f (⌊x⌋₊ : ℝ) := by rw [summatory_natCast, summatory_apply]

/-- Rewriting `summatory f x` over the half-open interval `Finset.Ioc 0 ⌊x⌋₊`. -/
theorem summatory_eq_sum_Ioc (f : ArithmeticFunction M) (x : ℝ) :
    summatory f x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n := by
  rw [summatory_apply, show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]

/-- Below the cutoff $1$, no positive integer satisfies $1 \le n \le x$, so `summatory f x = 0`. -/
theorem summatory_eq_zero_of_lt_one (f : ArithmeticFunction M) {x : ℝ} (hx : x < 1) :
    summatory f x = 0 := by
  rw [summatory_apply, Nat.floor_eq_zero.mpr hx]
  simp

/-- At cutoff $1$, only $n = 1$ contributes: `summatory f 1 = f 1`. -/
theorem summatory_one (f : ArithmeticFunction M) : summatory f 1 = f 1 := by simp [summatory_apply]

/-- The summatory function of the zero arithmetic function vanishes identically. -/
theorem summatory_zero (x : ℝ) : summatory (0 : ArithmeticFunction M) x = 0 := by
  simp [summatory_apply]

/-- Summatory evaluation distributes over pointwise addition of arithmetic functions. -/
theorem summatory_add (f g : ArithmeticFunction M) (x : ℝ) :
    summatory (f + g) x = summatory f x + summatory g x := by
  simp [summatory_apply, Finset.sum_add_distrib]

/-- Summatory evaluation commutes with distributive scalar multiplication. -/
theorem summatory_smul {R : Type*} [DistribSMul R M] (c : R) (f : ArithmeticFunction M) (x : ℝ) :
    summatory (c • f) x = c • summatory f x := by
  simp [summatory_apply, _root_.smul_apply, Finset.smul_sum]

end SummatoryAddCommMonoid

section SummatorySubtractionAndOrder

/-- Summatory evaluation commutes with pointwise negation. -/
theorem summatory_neg {M : Type*} [SubtractionCommMonoid M] (f : ArithmeticFunction M) (x : ℝ) :
    summatory (-f) x = -summatory f x := by
  simp [summatory_apply, Finset.sum_neg_distrib]

/-- Summatory evaluation distributes over pointwise subtraction. -/
theorem summatory_sub {M : Type*} [SubtractionCommMonoid M] (f g : ArithmeticFunction M) (x : ℝ) :
    summatory (f - g) x = summatory f x - summatory g x := by
  simp [summatory_apply, Finset.sum_sub_distrib]

/-- Nonnegative arithmetic functions have nonnegative summatory values at every real cutoff. -/
theorem summatory_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {f : ArithmeticFunction M} (hf : ∀ n, 0 ≤ f n) (x : ℝ) :
    0 ≤ summatory f x :=
  Finset.sum_nonneg fun n _ ↦ hf n

/-- If $f(n) \ge 0$ for all $n \in \mathbb{N}$, then `summatory f` is monotone on $\mathbb{R}$. -/
theorem summatory_mono_of_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {f : ArithmeticFunction M} (hf : ∀ n, 0 ≤ f n) :
    Monotone (summatory f) := by
  intro x y hxy
  simp only [summatory_apply]
  rcases lt_or_ge y 0 with hy | hy
  · have hx : x < 0 := hxy.trans_lt hy
    rw [Nat.floor_of_nonpos hx.le, Nat.floor_of_nonpos hy.le]
  · have hfloor : ⌊x⌋₊ ≤ ⌊y⌋₊ := by
      rcases lt_or_ge x 0 with hx | hx
      · rw [Nat.floor_of_nonpos hx.le]
        exact Nat.zero_le _
      · exact Nat.floor_le_floor hxy
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfloor)
      fun n _ _ ↦ hf n

/-- Coercing an `ℕ`-valued arithmetic function to `R` commutes with `summatory`. -/
theorem summatory_natCoe {R : Type*} [AddCommMonoidWithOne R] (f : ArithmeticFunction ℕ) (x : ℝ) :
    summatory (f : ArithmeticFunction R) x = ((summatory f x : ℕ) : R) := by
  simp [summatory_apply]

/-- Coercing an `ℤ`-valued arithmetic function to `R` commutes with `summatory`. -/
theorem summatory_intCoe {R : Type*} [AddCommGroupWithOne R] (f : ArithmeticFunction ℤ) (x : ℝ) :
    summatory (f : ArithmeticFunction R) x = ((summatory f x : ℤ) : R) := by
  simp [summatory_apply]

/-- For every real cutoff $x \in \mathbb{R}$, the summatory function of $\zeta$ equals `⌊x⌋₊`. -/
theorem summatory_zeta (x : ℝ) : summatory (ζ : ArithmeticFunction ℕ) x = ⌊x⌋₊ := by
  rw [summatory_eq_sum_Ioc, sum_Ioc_zeta]

/-- Cast form of `PaperLib.ArithmeticFunction.summatory_zeta` in any `AddCommMonoidWithOne`. -/
theorem summatory_coe_zeta {R : Type*} [AddCommMonoidWithOne R] (x : ℝ) :
    summatory (ζ : ArithmeticFunction R) x = (⌊x⌋₊ : R) := by rw [summatory_natCoe, summatory_zeta]

/-- Gauss triangular-number closed form for the summatory function of `ArithmeticFunction.id`:
$\sum_{1 \le n \le \lfloor x \rfloor} n = \lfloor x \rfloor (\lfloor x \rfloor + 1) / 2$. -/
theorem summatory_id (x : ℝ) :
    summatory _root_.ArithmeticFunction.id x = ⌊x⌋₊ * (⌊x⌋₊ + 1) / 2 := by
  rw [summatory_apply]
  have hr : ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, _root_.ArithmeticFunction.id m =
      ∑ m ∈ Finset.range (⌊x⌋₊ + 1), m := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊),
      Finset.sum_insert (by simp), zero_add, zero_add]
    rfl
  have h2 : (∑ m ∈ Finset.range (⌊x⌋₊ + 1), m) * 2 = ⌊x⌋₊ * (⌊x⌋₊ + 1) := by
    rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]
  rw [hr, ← h2, Nat.mul_div_cancel _ two_pos]

end SummatorySubtractionAndOrder

/-! ### Dirichlet's general two-parameter hyperbola identity -/

section HyperbolaIdentity

/-- One-parameter left-factor convolution regrouping over any `Semiring`:
$S_{f \ast g}(x) = \sum_{1 \le a \le \lfloor x \rfloor} f(a)\,S_g(x / a)$ for all
$x \in \mathbb{R}$. -/
theorem summatory_mul_eq_sum_mul_summatory {R : Type*} [Semiring R]
    (f g : ArithmeticFunction R) (x : ℝ) :
    summatory (f * g) x = ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, f a * summatory g (x / a) := by
  rw [summatory_eq_sum_Ioc, sum_Ioc_mul_eq_sum_sum, ← Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [summatory_eq_sum_Ioc, Nat.floor_div_natCast]

/-- One-parameter right-factor convolution regrouping over any `Semiring`:
$S_{f \ast g}(x) = \sum_{1 \le b \le \lfloor x \rfloor} S_f(x / b)\,g(b)$ for all
$x \in \mathbb{R}$. -/
theorem summatory_mul_eq_sum_summatory_mul {R : Type*} [Semiring R]
    (f g : ArithmeticFunction R) (x : ℝ) :
    summatory (f * g) x = ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, summatory f (x / b) * g b := by
  rw [summatory_eq_sum_Ioc, sum_Ioc_mul_eq_sum_prod_filter, Finset.sum_filter,
    Finset.sum_product_right, ← Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  rw [← Finset.sum_filter, summatory_apply, Finset.sum_mul, Nat.floor_div_natCast]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨ha0, _⟩, hab⟩ ↦ ⟨ha0, (Nat.le_div_iff_mul_le hb1).mpr hab⟩, fun ⟨ha1, hadiv⟩ ↦ ?_⟩
  have hab : a * b ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hb1).mp hadiv
  exact ⟨⟨ha1, (Nat.le_mul_of_pos_right a hb1).trans hab⟩, hab⟩

/-- **Dirichlet's general two-parameter hyperbola identity (subtraction-free `Semiring` form)**:
for any semiring $R$, any $f, g : \mathrm{ArithmeticFunction}\ R$, and any $u, v, x \in \mathbb{R}$
with $0 \le u$, $0 \le v$, and $uv = x$,
$S_{f \ast g}(x) + S_f(u)\,S_g(v) =
  \sum_{1 \le a \le \lfloor u \rfloor} f(a)\,S_g(x / a)
  + \sum_{1 \le b \le \lfloor v \rfloor} S_f(x / b)\,g(b).$ -/
theorem summatory_mul_add_mul_eq {R : Type*} [Semiring R] (f g : ArithmeticFunction R)
    {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v = x) :
    summatory (f * g) x + summatory f u * summatory g v =
      (∑ a ∈ Finset.Icc 1 ⌊u⌋₊, f a * summatory g (x / a)) +
        ∑ b ∈ Finset.Icc 1 ⌊v⌋₊, summatory f (x / b) * g b := by
  have hx : 0 ≤ x := huv ▸ mul_nonneg hu hv
  set N := ⌊x⌋₊
  set U := ⌊u⌋₊
  set V := ⌊v⌋₊
  set H : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 * p.2 ≤ N)
  set A : Finset (ℕ × ℕ) := (Finset.Icc 1 U ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 * p.2 ≤ N)
  set B : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 V).filter (fun p ↦ p.1 * p.2 ≤ N)
  have hAB_union : A ∪ B = H := by
    ext ⟨a, b⟩
    simp only [A, B, H, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨⟨ha1, _⟩, ⟨hb1, hbN⟩⟩, habN⟩ | ⟨⟨⟨ha1, haN⟩, ⟨hb1, _⟩⟩, habN⟩)
      · exact ⟨⟨⟨ha1, (Nat.le_mul_of_pos_right a hb1).trans habN⟩, ⟨hb1, hbN⟩⟩, habN⟩
      · exact ⟨⟨⟨ha1, haN⟩, ⟨hb1, (Nat.le_mul_of_pos_left b ha1).trans habN⟩⟩, habN⟩
    · intro h
      by_contra! hnot
      have hau : U < a := by omega
      have hbv : V < b := by omega
      have hau' : u < (a : ℝ) := Nat.lt_of_floor_lt hau
      have hbv' : v < (b : ℝ) := Nat.lt_of_floor_lt hbv
      have hbpos : (0 : ℝ) < b := lt_of_le_of_lt hv hbv'
      have hlt : x < ((a * b : ℕ) : ℝ) := by
        calc x = u * v := huv.symm
          _ ≤ u * (b : ℝ) := mul_le_mul_of_nonneg_left hbv'.le hu
          _ < (a : ℝ) * (b : ℝ) := mul_lt_mul_of_pos_right hau' hbpos
          _ = ((a * b : ℕ) : ℝ) := (Nat.cast_mul a b).symm
      have hle : ((a * b : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr h.2).trans (Nat.floor_le hx)
      exact hlt.not_ge hle
  have hAB_inter : A ∩ B = Finset.Icc 1 U ×ˢ Finset.Icc 1 V := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h ↦ by omega, fun ⟨⟨ha1, haU⟩, ⟨hb1, hbV⟩⟩ ↦ ?_⟩
    have hab_le_x : ((a * b : ℕ) : ℝ) ≤ x := by
      rw [Nat.cast_mul, ← huv]
      exact mul_le_mul ((Nat.cast_le.mpr haU).trans (Nat.floor_le hu))
        ((Nat.cast_le.mpr hbV).trans (Nat.floor_le hv)) (Nat.cast_nonneg b) hu
    have habN : a * b ≤ N := Nat.le_floor hab_le_x
    have haN : a ≤ N := (Nat.le_mul_of_pos_right a hb1).trans habN
    have hbN : b ≤ N := (Nat.le_mul_of_pos_left b ha1).trans habN
    omega
  have hH : summatory (f * g) x = ∑ p ∈ H, f p.1 * g p.2 := by
    have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N
    simp only [summatory_apply, H]
    rw [show ⌊x⌋₊ = N from rfl, hIcc, sum_Ioc_mul_eq_sum_prod_filter]
  have hInter : summatory f u * summatory g v = ∑ p ∈ A ∩ B, f p.1 * g p.2 := by
    rw [hAB_inter, summatory_apply, summatory_apply, Finset.sum_mul_sum, ← Finset.sum_product']
  have hA : ∑ p ∈ A, f p.1 * g p.2 = ∑ a ∈ Finset.Icc 1 U, f a * summatory g (x / a) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [← Finset.sum_filter, summatory_apply, Finset.mul_sum, Nat.floor_div_natCast]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hb1, _⟩, hab⟩ ↦ ⟨hb1, (Nat.le_div_iff_mul_le ha1).mpr (mul_comm a b ▸ hab)⟩,
      fun ⟨hb1, hbdiv⟩ ↦ ?_⟩
    have hab : a * b ≤ N := mul_comm b a ▸ (Nat.le_div_iff_mul_le ha1).mp hbdiv
    exact ⟨⟨hb1, (Nat.le_mul_of_pos_left b ha1).trans hab⟩, hab⟩
  have hB : ∑ p ∈ B, f p.1 * g p.2 = ∑ b ∈ Finset.Icc 1 V, summatory f (x / b) * g b := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    rw [← Finset.sum_filter, summatory_apply, Finset.sum_mul, Nat.floor_div_natCast]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨ha1, _⟩, hab⟩ ↦ ⟨ha1, (Nat.le_div_iff_mul_le hb1).mpr hab⟩,
      fun ⟨ha1, hadiv⟩ ↦ ?_⟩
    have hab : a * b ≤ N := (Nat.le_div_iff_mul_le hb1).mp hadiv
    exact ⟨⟨ha1, (Nat.le_mul_of_pos_right a hb1).trans hab⟩, hab⟩
  rw [hH, hInter, ← hA, ← hB, ← hAB_union, Finset.sum_union_inter]

/-- **Dirichlet's general two-parameter hyperbola identity (`CommRing` subtraction form)**:
for any commutative ring $R$, any $f, g : \mathrm{ArithmeticFunction}\ R$, and any
$u, v, x \in \mathbb{R}$ with $0 \le u$, $0 \le v$, and $uv = x$,
$S_{f \ast g}(x) =
  \sum_{1 \le a \le \lfloor u \rfloor} f(a)\,S_g(x / a)
  + \sum_{1 \le b \le \lfloor v \rfloor} g(b)\,S_f(x / b)
  - S_f(u)\,S_g(v).$ -/
theorem summatory_mul_eq_hyperbola {R : Type*} [CommRing R] (f g : ArithmeticFunction R)
    {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v = x) :
    summatory (f * g) x =
      (∑ a ∈ Finset.Icc 1 ⌊u⌋₊, f a * summatory g (x / a)) +
        (∑ b ∈ Finset.Icc 1 ⌊v⌋₊, g b * summatory f (x / b)) -
        summatory f u * summatory g v := by
  have h := eq_sub_of_add_eq (summatory_mul_add_mul_eq f g hu hv huv)
  rw [h]
  congr 2
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- **Balanced $\sqrt{x}$ specialization of Dirichlet's hyperbola identity**: for any commutative
ring $R$, any $f, g : \mathrm{ArithmeticFunction}\ R$, and any real $x \ge 0$,
$S_{f \ast g}(x) =
  \sum_{1 \le a \le \lfloor \sqrt{x} \rfloor} f(a)\,S_g(x / a)
  + \sum_{1 \le b \le \lfloor \sqrt{x} \rfloor} g(b)\,S_f(x / b)
  - S_f(\sqrt{x})\,S_g(\sqrt{x}).$ -/
theorem summatory_mul_eq_sqrt_hyperbola {R : Type*} [CommRing R] (f g : ArithmeticFunction R)
    {x : ℝ} (hx : 0 ≤ x) :
    summatory (f * g) x =
      (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, f a * summatory g (x / a)) +
        (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, g b * summatory f (x / b)) -
        summatory f (Real.sqrt x) * summatory g (Real.sqrt x) :=
  summatory_mul_eq_hyperbola f g (Real.sqrt_nonneg x) (Real.sqrt_nonneg x) (Real.mul_self_sqrt hx)

/-- **Symmetric $\sqrt{x}$ hyperbola identity for $f \ast f$**: for any commutative ring $R$,
any $f : \mathrm{ArithmeticFunction}\ R$, and any real $x \ge 0$,
$S_{f \ast f}(x) =
  2 \sum_{1 \le a \le \lfloor \sqrt{x} \rfloor} f(a)\,S_f(x / a) - S_f(\sqrt{x})^2.$ -/
theorem summatory_sq_eq_sqrt_hyperbola {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    {x : ℝ} (hx : 0 ≤ x) :
    summatory (f * f) x =
      2 * (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, f a * summatory f (x / a)) -
        summatory f (Real.sqrt x) ^ 2 := by
  rw [summatory_mul_eq_sqrt_hyperbola f f hx]; ring

end HyperbolaIdentity

end PaperLib.ArithmeticFunction

/-! ### Number-field ideal hyperbola identity -/

namespace PaperLib

open TauCeti
open scoped nonZeroDivisors NumberField

section IdealHyperbola

variable (K : Type*) [Field K] [NumberField K]

/-- For every ideal arithmetic function $f$ on a number field $K$ and every real cutoff
$x \in \mathbb{R}$, the ideal summatory function agrees with
`PaperLib.ArithmeticFunction.summatory` of its norm-regrouped arithmetic function
`normCoeff K f`. -/
theorem idealSummatory_eq_summatory_normCoeff (f : IdealArithmeticFunction K) (x : ℝ) :
    idealSummatory K f x = PaperLib.ArithmeticFunction.summatory (normCoeff K f) x :=
  (idealSummatory_eq_sum_Icc_normCoeff K f x).trans
    (PaperLib.ArithmeticFunction.summatory_apply (normCoeff K f) x).symm

/-- Reindexing a norm-weighted partial sum of `normCoeff K f` over `1 ≤ a ≤ ⌊u⌋₊` as an ideal sum
over `idealsLE K u`, valid unconditionally for every real cutoff $u \in \mathbb{R}$. -/
theorem sum_Icc_normCoeff_mul_eq_sum_idealsLE (f : IdealArithmeticFunction K) (h : ℕ → ℂ)
    (u : ℝ) :
    ∑ a ∈ Finset.Icc 1 ⌊u⌋₊, normCoeff K f a * h a =
      ∑ B ∈ idealsLE K u, f B * h (Ideal.absNorm (B : Ideal (𝓞 K))) := by
  classical
  rcases lt_or_ge u 1 with hu | hu
  · rw [Nat.floor_eq_zero.mpr hu, idealsLE_eq_empty_of_lt_one hu]
    simp
  · have hu0 : 0 ≤ u := zero_le_one.trans hu
    let N : (Ideal (𝓞 K))⁰ → ℕ := fun I ↦ Ideal.absNorm (I : Ideal (𝓞 K))
    have hmaps : ∀ B ∈ idealsLE K u, N B ∈ Finset.Icc 1 ⌊u⌋₊ := fun B hB ↦
      Finset.mem_Icc.mpr ⟨Ideal.absNorm_pos_of_nonZeroDivisors B,
        Nat.le_floor ((mem_normLE N).mp hB)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun B : (Ideal (𝓞 K))⁰ ↦ f B * h (N B))]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [normCoeff_eq_sum_absNormFiber, Finset.sum_mul]
    have hfib : (idealsLE K u).filter (fun B : (Ideal (𝓞 K))⁰ ↦ N B = a) =
        Ideal.absNormFiber (𝓞 K) a := by
      ext B
      rw [Finset.mem_filter, mem_normLE, Ideal.mem_absNormFiber]
      exact ⟨And.right, fun hBa ↦
        ⟨hBa ▸ (Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2).trans (Nat.floor_le hu0), hBa⟩⟩
    rw [hfib]
    exact Finset.sum_congr rfl fun B hB ↦ by dsimp only [N]; rw [Ideal.mem_absNormFiber.mp hB]

/-- Fiberwise reindexing of $\sum_{1 \le a \le \lfloor u \rfloor} a_f(a)\,S_g(x / a)$ into a sum
over nonzero integral ideals $\mathfrak{b}$ of absolute norm at most $u$. -/
theorem sum_Icc_normCoeff_mul_idealSummatory (f g : IdealArithmeticFunction K) (u x : ℝ) :
    ∑ a ∈ Finset.Icc 1 ⌊u⌋₊, normCoeff K f a * idealSummatory K g (x / a) =
      ∑ B ∈ idealsLE K u, f B * idealSummatory K g (x / Ideal.absNorm (B : Ideal (𝓞 K))) :=
  sum_Icc_normCoeff_mul_eq_sum_idealsLE K f (fun a ↦ idealSummatory K g (x / a)) u

/-- One-parameter convolution regrouping for ideal arithmetic functions over a number field $K$:
for every $x \in \mathbb{R}$,
$\sum_{\mathfrak{N}\mathfrak{a} \le x} (f \ast g)(\mathfrak{a}) =
  \sum_{\mathfrak{N}\mathfrak{b} \le x} f(\mathfrak{b})
    \sum_{\mathfrak{N}\mathfrak{c} \le x / \mathfrak{N}\mathfrak{b}} g(\mathfrak{c}).$ -/
theorem idealSummatory_convolution_eq_sum_idealsLE (f g : IdealArithmeticFunction K) (x : ℝ) :
    idealSummatory K (f.convolution g) x =
      ∑ B ∈ idealsLE K x, f B * idealSummatory K g (x / Ideal.absNorm (B : Ideal (𝓞 K))) := by
  rw [idealSummatory_eq_summatory_normCoeff, normCoeff_convolution,
    PaperLib.ArithmeticFunction.summatory_mul_eq_sum_mul_summatory]
  simp_rw [← idealSummatory_eq_summatory_normCoeff]
  exact sum_Icc_normCoeff_mul_idealSummatory K f g x x

/-- **Number-field ideal hyperbola identity**: for any number field $K$, any ideal arithmetic
functions $f, g : \mathrm{IdealArithmeticFunction}\ K$, and any real cutoffs
$u, v, x \in \mathbb{R}$
with $0 \le u$, $0 \le v$, and $uv = x$,
$\sum_{\mathfrak{N}\mathfrak{a} \le x} (f \ast g)(\mathfrak{a}) =
  \sum_{\mathfrak{N}\mathfrak{b} \le u} f(\mathfrak{b})\,S_g(x / \mathfrak{N}\mathfrak{b})
  + \sum_{\mathfrak{N}\mathfrak{c} \le v} g(\mathfrak{c})\,S_f(x / \mathfrak{N}\mathfrak{c})
  - S_f(u)\,S_g(v).$ -/
theorem idealSummatory_convolution_eq_hyperbola (f g : IdealArithmeticFunction K)
    {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v = x) :
    idealSummatory K (f.convolution g) x =
      (∑ B ∈ idealsLE K u, f B * idealSummatory K g (x / Ideal.absNorm (B : Ideal (𝓞 K)))) +
        (∑ C ∈ idealsLE K v, g C * idealSummatory K f (x / Ideal.absNorm (C : Ideal (𝓞 K)))) -
        idealSummatory K f u * idealSummatory K g v := by
  rw [idealSummatory_eq_summatory_normCoeff, normCoeff_convolution,
    PaperLib.ArithmeticFunction.summatory_mul_eq_hyperbola _ _ hu hv huv]
  simp_rw [← idealSummatory_eq_summatory_normCoeff]
  rw [sum_Icc_normCoeff_mul_idealSummatory, sum_Icc_normCoeff_mul_idealSummatory]

/-- **Balanced $\sqrt{x}$ number-field ideal hyperbola identity**: for any number field $K$, any
$f, g : \mathrm{IdealArithmeticFunction}\ K$, and any real cutoff $x \ge 0$, setting
$u = v = \sqrt{x}$ expresses $S_{f \ast g}(x)$ via two ideal sums up to norm $\sqrt{x}$. -/
theorem idealSummatory_convolution_eq_sqrt_hyperbola (f g : IdealArithmeticFunction K)
    {x : ℝ} (hx : 0 ≤ x) :
    idealSummatory K (f.convolution g) x =
      (∑ B ∈ idealsLE K (Real.sqrt x),
          f B * idealSummatory K g (x / Ideal.absNorm (B : Ideal (𝓞 K)))) +
        (∑ C ∈ idealsLE K (Real.sqrt x),
          g C * idealSummatory K f (x / Ideal.absNorm (C : Ideal (𝓞 K)))) -
        idealSummatory K f (Real.sqrt x) * idealSummatory K g (Real.sqrt x) :=
  idealSummatory_convolution_eq_hyperbola K f g (Real.sqrt_nonneg x) (Real.sqrt_nonneg x)
    (Real.mul_self_sqrt hx)

/-- **Symmetric $\sqrt{x}$ number-field ideal hyperbola identity** for self-convolution
$f \ast f$ at any real cutoff $x \ge 0$. -/
theorem idealSummatory_convolution_self_eq_sqrt_hyperbola (f : IdealArithmeticFunction K)
    {x : ℝ} (hx : 0 ≤ x) :
    idealSummatory K (f.convolution f) x =
      2 * (∑ B ∈ idealsLE K (Real.sqrt x),
          f B * idealSummatory K f (x / Ideal.absNorm (B : Ideal (𝓞 K)))) -
        idealSummatory K f (Real.sqrt x) ^ 2 := by
  rw [idealSummatory_convolution_eq_sqrt_hyperbola K f f hx]; ring

end IdealHyperbola

end PaperLib

/-! ### Sharp harmonic-discrepancy bounds and Dirichlet's two-term divisor asymptotic -/

namespace PaperLib.Real

open _root_.Real

/-- Strict positivity of the harmonic Euler--Mascheroni remainder: for every integer $N \ge 1$,
$0 < \sum_{n=1}^N \frac{1}{n} - \log N - \gamma$. -/
theorem sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) - Real.log N - Real.eulerMascheroniConstant := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) = (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  have hN0 : N ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hN0, ↓reduceIte] at hlt
  linarith

/-- Nonnegativity of the harmonic Euler--Mascheroni remainder: for every integer $N \ge 1$,
$0 \le \sum_{n=1}^N \frac{1}{n} - \log N - \gamma$. -/
theorem sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_nonneg {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) - Real.log N - Real.eulerMascheroniConstant :=
  (sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_pos hN).le

/-- Strict $1 / N$ upper bound on the harmonic Euler--Mascheroni remainder: for every integer
$N \ge 1$, $\sum_{n=1}^N \frac{1}{n} - \log N - \gamma < \frac{1}{N}$. -/
theorem sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_lt {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) - Real.log N - Real.eulerMascheroniConstant <
      1 / (N : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hsum : (∑ n ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / n) = (harmonic (m + 1) : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  simp only [Real.eulerMascheroniSeq] at hlt
  have hsucc : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast] at hlt
  linarith

/-- Sharp elementary $1 / N$ upper bound on the harmonic Euler--Mascheroni remainder: for every
integer $N \ge 1$, $\sum_{n=1}^N \frac{1}{n} - \log N - \gamma \le \frac{1}{N}$. -/
theorem sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) - Real.log N - Real.eulerMascheroniConstant ≤
      1 / (N : ℝ) :=
  (sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_lt hN).le

end PaperLib.Real

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction Filter PaperLib.Real
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma
  LSeries.notation

section DivisorAsymptotic

/-- The divisor-counting function $\sigma_0$ is the Dirichlet square $\zeta \ast \zeta$ in
`ArithmeticFunction ℕ`. -/
theorem sigma_zero_eq_zeta_mul_zeta : σ 0 = ζ * ζ := by
  rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]

/-- Exact $\sqrt{x}$ hyperbola formula for the divisor summatory function: for every real cutoff
$x \ge 0$,
$\sum_{1 \le n \le \lfloor x \rfloor} \sigma_0(n) =
  2 \sum_{1 \le a \le \lfloor \sqrt{x} \rfloor} \lfloor x / a \rfloor
  - \lfloor \sqrt{x} \rfloor^2.$ -/
theorem summatory_sigma_zero_eq_sqrt_hyperbola {x : ℝ} (hx : 0 ≤ x) :
    ((summatory (σ 0) x : ℕ) : ℝ) =
      2 * (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (⌊x / (a : ℝ)⌋₊ : ℝ)) -
        (⌊Real.sqrt x⌋₊ : ℝ) ^ 2 := by
  rw [← summatory_natCoe, sigma_zero_eq_zeta_mul_zeta, natCoe_mul,
    summatory_sq_eq_sqrt_hyperbola (ζ : ArithmeticFunction ℝ) hx, summatory_coe_zeta]
  congr 2
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp ha).1
  rw [natCoe_apply, zeta_apply_ne ha0, Nat.cast_one, one_mul, summatory_coe_zeta]

/-- **Dirichlet's two-term divisor asymptotic (explicit uniform bound)**: for every real $x \ge 1$,
$\Bigl|\sum_{1 \le n \le \lfloor x \rfloor} \sigma_0(n)
  - \bigl(x \log x + (2\gamma - 1)x\bigr)\Bigr| \le 6\sqrt{x}.$ -/
theorem abs_summatory_sigma_zero_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |((summatory (σ 0) x : ℕ) : ℝ) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤
      6 * Real.sqrt x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [summatory_sigma_zero_eq_sqrt_hyperbola hx0]
  set s := Real.sqrt x
  set m := ⌊s⌋₊
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hx
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hm1 : 1 ≤ m := Nat.floor_pos.mpr hs1
  have hm_real1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm_real1
  have hm_le_s : (m : ℝ) ≤ s := Nat.floor_le (zero_le_one.trans hs1)
  have hs_le_succ : s ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one s).le
  have hsq : s ^ 2 = x := Real.sq_sqrt hx0
  have hlogx : x * Real.log x = 2 * s ^ 2 * Real.log s := by
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    ring
  set H := ∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / a
  set R := ∑ a ∈ Finset.Icc 1 m, (x / (a : ℝ) - (⌊x / (a : ℝ)⌋₊ : ℝ))
  have hsum_floor : (∑ a ∈ Finset.Icc 1 m, (⌊x / (a : ℝ)⌋₊ : ℝ)) = x * H - R := by
    simp only [H, R, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_one_div]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun a _ ↦
    sub_nonneg.mpr (Nat.floor_le (div_nonneg hx0 (Nat.cast_nonneg a)))
  have hR_le : R ≤ (m : ℝ) := by
    calc R ≤ ∑ _a ∈ Finset.Icc 1 m, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
          linarith [Nat.lt_floor_add_one (x / (a : ℝ))]
      _ = (m : ℝ) := by simp
  set d := H - Real.log m - Real.eulerMascheroniConstant
  have hd0 : 0 ≤ d :=
    PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_nonneg hm1
  have hd_le : d ≤ 1 / (m : ℝ) :=
    PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_le hm1
  have hmd_le : (m : ℝ) * d ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hd_le hm_pos.le
    rwa [mul_one_div_cancel hm_pos.ne'] at hmul
  have hlog_le : Real.log m ≤ Real.log s := Real.log_le_log hm_pos hm_le_s
  have hlog_lb : -(s - (m : ℝ)) ≤ (m : ℝ) * (Real.log m - Real.log s) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hs0 hm_pos)
    rw [Real.log_div hs0.ne' hm_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    have hcancel : (m : ℝ) * (s / (m : ℝ) - 1) = s - (m : ℝ) := by field_simp
    rw [hcancel] at h2
    linarith
  set E := (2 * (∑ a ∈ Finset.Icc 1 m, (⌊x / (a : ℝ)⌋₊ : ℝ)) - (m : ℝ) ^ 2) -
      (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)
  have hs_le_2m : s ≤ 2 * (m : ℝ) := by linarith
  have hE_eq : E = 2 * s ^ 2 * (Real.log m - Real.log s) + 2 * s ^ 2 * d - 2 * R +
      (s ^ 2 - (m : ℝ) ^ 2) := by
    have hH : H = Real.log m + Real.eulerMascheroniConstant + d := by simp [d]
    dsimp only [E]
    rw [hsum_floor, hlogx, ← hsq, hH]
    ring
  rw [abs_le]
  constructor
  · have hmE : -6 * (m : ℝ) * s ≤ (m : ℝ) * E := by
      have hcubic : s ^ 2 * (s - (m : ℝ)) ≤ 2 * (m : ℝ) * s := by
        have h1 : s * (s - (m : ℝ)) ≤ s * 1 := mul_le_mul_of_nonneg_left (by linarith) hs0.le
        have h2 := mul_le_mul hs_le_2m h1 (mul_nonneg hs0.le (sub_nonneg.mpr hm_le_s)) (by linarith)
        linarith
      have hterm1 : -4 * (m : ℝ) * s ≤
          (m : ℝ) * (2 * s ^ 2 * (Real.log m - Real.log s)) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_lb (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
        linarith
      have hterm2 : 0 ≤ (m : ℝ) * (2 * s ^ 2 * d) := by positivity
      have hterm3 : (m : ℝ) * R ≤ (m : ℝ) * s :=
        mul_le_mul_of_nonneg_left (hR_le.trans hm_le_s) hm_pos.le
      have hterm4 : 0 ≤ (m : ℝ) * (s ^ 2 - (m : ℝ) ^ 2) :=
        mul_nonneg hm_pos.le (by nlinarith)
      rw [hE_eq]
      linarith
    exact le_of_mul_le_mul_left (by linarith) hm_pos
  · have hsd_le : s * d ≤ 2 := by
      linarith [mul_le_mul_of_nonneg_right hs_le_2m hd0]
    rw [hE_eq]
    nlinarith

/-- **Dirichlet's two-term divisor asymptotic ($O(\sqrt{x})$ form)**:
$\sum_{n \le x} \sigma_0(n) - (x \log x + (2\gamma - 1)x) = O(\sqrt{x})$ along `Filter.atTop`. -/
theorem isBigO_summatory_sigma_zero_sub :
    (fun x : ℝ ↦ ((summatory (σ 0) x : ℕ) : ℝ) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
      =O[atTop] Real.sqrt := by
  refine Asymptotics.isBigO_iff.mpr ⟨6, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  exact abs_summatory_sigma_zero_sub_le hx

/-- Concrete evaluation at $x = 4$: $\sum_{n=1}^4 \sigma_0(n) = 1 + 2 + 2 + 3 = 8$. -/
theorem summatory_sigma_zero_four : summatory (σ 0) 4 = 8 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, summatory_natCast]; decide

end DivisorAsymptotic

/-! ### Mean-value asymptotics for $\sigma_1$ and Euler's totient $\varphi$ -/

section TotientAndSigmaOne

/-- The sum-of-divisors function $\sigma_1$ factors as the Dirichlet convolution
$\mathrm{id} \ast \zeta$ in `ArithmeticFunction ℕ`. -/
theorem sigma_one_eq_id_mul_zeta : σ 1 = _root_.ArithmeticFunction.id * ζ := by
  rw [← zeta_mul_pow_eq_sigma, pow_one_eq_id, zeta_mul_comm]

/-- Euler's totient function satisfies $\varphi = \mathrm{id} \ast \mu$ over $\mathbb{Z}$. -/
theorem coe_totient_eq_id_mul_moebius :
    (totient : ArithmeticFunction ℤ) =
      (_root_.ArithmeticFunction.id : ArithmeticFunction ℤ) * μ := by
  have htz : (totient : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ) =
      (_root_.ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    have hnat : totient * ζ = _root_.ArithmeticFunction.id := by
      ext n
      rw [mul_zeta_apply]
      simpa [totient_apply] using Nat.sum_totient n
    rw [← natCoe_mul, hnat]
  calc (totient : ArithmeticFunction ℤ)
      = (totient : ArithmeticFunction ℤ) * 1 := (mul_one _).symm
    _ = (totient : ArithmeticFunction ℤ) * ((ζ : ArithmeticFunction ℤ) * μ) := by
          rw [coe_zeta_mul_moebius]
    _ = ((totient : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) * μ :=
          (mul_assoc _ _ _).symm
    _ = (_root_.ArithmeticFunction.id : ArithmeticFunction ℤ) * μ := by rw [htz]

/-- Dirichlet series evaluation $\sum_{d=1}^\infty \frac{\mu(d)}{d^2} = \frac{6}{\pi^2}$ (indexed
over all $d \in \mathbb{N}$ since $\mu(0) / 0^2 = 0$). -/
theorem hasSum_moebius_div_sq :
    HasSum (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hsum : LSeriesHasSum ↗μ 2 (LSeries ↗μ 2) :=
    (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hzeta : LSeriesHasSum ↗ζ 2 ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr hasSum_zeta_two).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term, hn]
  have hmul := LSeries_zeta_mul_Lseries_moebius hs
  rw [hzeta.LSeries_eq] at hmul
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : LSeries ↗μ 2 = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [eq_inv_of_mul_eq_one_right hmul]
    push_cast
    field_simp
  rw [hval] at hsum
  refine Complex.hasSum_ofReal.mp (hsum.congr_fun fun d ↦ ?_)
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · simp [LSeries.term, hd]

/-- `tsum` form of `PaperLib.ArithmeticFunction.hasSum_moebius_div_sq`:
$\sum_{d=0}^\infty \frac{\mu(d)}{d^2} = \frac{6}{\pi^2}$. -/
theorem tsum_moebius_div_sq :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 :=
  hasSum_moebius_div_sq.tsum_eq

/-- Sharp triangular-sum quadratic approximation: for every real $y \ge 0$,
$\bigl|\sum_{1 \le m \le \lfloor y \rfloor} m - y^2 / 2\bigr| \le y / 2$. -/
theorem abs_summatory_id_sub_half_sq_le {y : ℝ} (hy : 0 ≤ y) :
    |((summatory _root_.ArithmeticFunction.id y : ℕ) : ℝ) - y ^ 2 / 2| ≤ y / 2 := by
  set M := ⌊y⌋₊
  have hM_le : (M : ℝ) ≤ y := Nat.floor_le hy
  have hy_le : y ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one y).le
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hgauss :
      ((summatory _root_.ArithmeticFunction.id y : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
    have h2 : (summatory _root_.ArithmeticFunction.id y) * 2 = M * (M + 1) := by
      rw [summatory_id]
      have heven : 2 ∣ M * (M + 1) := (Nat.even_mul_succ_self M).two_dvd
      exact Nat.div_mul_cancel heven
    have h2r := congrArg (Nat.cast (R := ℝ)) h2
    push_cast at h2r
    linarith
  rw [hgauss, abs_le]
  constructor <;> nlinarith

/-- **General mean-value bound for convolutions $\mathrm{id} \ast g$ with bounded weights**:
if $g : \mathrm{ArithmeticFunction}\ \mathbb{R}$ satisfies $|g(d)| \le 1$ for all $d \ge 1$ and
$\sum_{d=0}^\infty g(d)/d^2 = c$, then for every real $x \ge 1$,
$\Bigl|S_{\mathrm{id} \ast g}(x) - \frac{c}{2}\,x^2\Bigr| \le 2 x (\log x + 1).$ -/
theorem abs_summatory_id_mul_sub_le {g : ArithmeticFunction ℝ} {c : ℝ}
    (hg : ∀ d, 1 ≤ d → |g d| ≤ 1)
    (hc : HasSum (fun d : ℕ ↦ g d / (d : ℝ) ^ 2) c) {x : ℝ} (hx : 1 ≤ x) :
    |summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x - c / 2 * x ^ 2| ≤
      2 * x * (Real.log x + 1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hx_le_two_N : x ≤ 2 * (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    linarith [Nat.lt_floor_add_one x]
  have hconv : summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x =
      ∑ d ∈ Finset.Icc 1 N,
        g d * ((summatory _root_.ArithmeticFunction.id (x / d) : ℕ) : ℝ) := by
    rw [mul_comm, summatory_mul_eq_sum_mul_summatory]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [summatory_natCoe]
  set S_fin := ∑ d ∈ Finset.Icc 1 N, g d / (d : ℝ) ^ 2
  have herr1 : |summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x -
      x ^ 2 / 2 * S_fin| ≤ x / 2 * (Real.log x + 1) := by
    have hdiff : summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x -
        x ^ 2 / 2 * S_fin =
        ∑ d ∈ Finset.Icc 1 N,
          g d * (((summatory _root_.ArithmeticFunction.id (x / d) : ℕ) : ℝ) - (x / d) ^ 2 / 2) := by
      rw [hconv, show S_fin = _ from rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hdiff]
    calc |∑ d ∈ Finset.Icc 1 N,
            g d * (((summatory _root_.ArithmeticFunction.id (x / d) : ℕ) : ℝ) -
              (x / d) ^ 2 / 2)|
        ≤ ∑ d ∈ Finset.Icc 1 N,
            |g d * (((summatory _root_.ArithmeticFunction.id (x / d) : ℕ) : ℝ) -
              (x / d) ^ 2 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, x / 2 * (1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hxd0 : 0 ≤ x / (d : ℝ) := div_nonneg hx0 (Nat.cast_nonneg d)
          rw [abs_mul]
          calc |g d| *
                |((summatory _root_.ArithmeticFunction.id (x / d) : ℕ) : ℝ) - (x / d) ^ 2 / 2|
              ≤ 1 * ((x / (d : ℝ)) / 2) :=
                mul_le_mul (hg d hd1) (abs_summatory_id_sub_half_sq_le hxd0) (abs_nonneg _)
                  zero_le_one
            _ = x / 2 * (1 / (d : ℝ)) := by ring
      _ = x / 2 * (harmonic N : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ x / 2 * (Real.log x + 1) := by
          have hharm : (harmonic N : ℝ) ≤ Real.log x + 1 := by
            linarith [harmonic_floor_le_one_add_log x hx]
          exact mul_le_mul_of_nonneg_left hharm (by positivity)
  have htail_abs : |c - S_fin| ≤ 1 / (N : ℝ) := by
    have hsum_split := hc.summable.sum_add_tsum_nat_add (N + 1)
    rw [hc.tsum_eq] at hsum_split
    have hrange_eq : ∑ d ∈ Finset.range (N + 1), g d / (d : ℝ) ^ 2 = S_fin := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
        Finset.sum_insert (by simp)]
      simp [S_fin]
    have hsub : c - S_fin = ∑' k : ℕ, g (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
      linarith [hsum_split, hrange_eq]
    have hnorm_summable : Summable (fun k : ℕ ↦ ‖g (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖) :=
      ((summable_nat_add_iff (N + 1)).mpr hc.summable).norm
    have hmaj_summable : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (N + 1)).mpr hasSum_zeta_two.summable
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, g (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖
        ≤ ∑' k : ℕ, ‖g (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
          norm_tsum_le_tsum_norm hnorm_summable
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
          refine hnorm_summable.tsum_le_tsum (fun k ↦ ?_) hmaj_summable
          rw [Real.norm_eq_abs, abs_div, abs_sq]
          exact div_le_div_of_nonneg_right (hg (k + (N + 1)) (by omega)) (sq_nonneg _)
      _ = ∑' k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 :=
          tsum_congr fun k ↦ by rw [add_comm k (N + 1)]
      _ ≤ 1 / (N : ℝ) := by
          refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
          have hstep : ∀ k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
              1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ) := by
            intro k
            have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
            have heq1 : ((N + 1 + k : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
            have heq2 : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [heq1, heq2, div_sub_div _ _ hpos1.ne' (by linarith), one_mul, mul_one,
              add_sub_cancel_left]
            exact one_div_le_one_div_of_le (mul_pos hpos1 (by linarith)) (by nlinarith)
          calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2
              ≤ ∑ k ∈ Finset.range M,
                  (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun k _ ↦ hstep k
            _ = 1 / ((N + 0 : ℕ) : ℝ) - 1 / ((N + M : ℕ) : ℝ) :=
                Finset.sum_range_sub' (fun k ↦ 1 / ((N + k : ℕ) : ℝ)) M
            _ ≤ 1 / (N : ℝ) := by
                have hpos : (0 : ℝ) ≤ 1 / ((N + M : ℕ) : ℝ) := by positivity
                simp only [Nat.add_zero]
                linarith
  have herr2 : |x ^ 2 / 2 * S_fin - c / 2 * x ^ 2| ≤ x := by
    have hrew : x ^ 2 / 2 * S_fin - c / 2 * x ^ 2 = -(x ^ 2 / 2 * (c - S_fin)) := by ring
    rw [hrew, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
    calc x ^ 2 / 2 * |c - S_fin|
        ≤ x ^ 2 / 2 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left htail_abs (by positivity)
      _ = x ^ 2 / (2 * (N : ℝ)) := by ring
      _ ≤ x := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  have hsplit :
      summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x - c / 2 * x ^ 2 =
      (summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x -
        x ^ 2 / 2 * S_fin) +
        (x ^ 2 / 2 * S_fin - c / 2 * x ^ 2) := by ring
  rw [hsplit]
  calc |(summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x -
            x ^ 2 / 2 * S_fin) +
          (x ^ 2 / 2 * S_fin - c / 2 * x ^ 2)|
      ≤ |summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x -
            x ^ 2 / 2 * S_fin| +
          |x ^ 2 / 2 * S_fin - c / 2 * x ^ 2| := abs_add_le _ _
    _ ≤ x / 2 * (Real.log x + 1) + x := add_le_add herr1 herr2
    _ ≤ 2 * x * (Real.log x + 1) := by nlinarith

private lemma isBigO_mul_log_of_abs_le {F : ℝ → ℝ}
    (hF : ∀ {x : ℝ}, 1 ≤ x → |F x| ≤ 2 * x * (Real.log x + 1)) :
    F =O[atTop] (fun x : ℝ ↦ x * Real.log x) := by
  refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hx1 : 1 ≤ x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hx)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ x * Real.log x)]
  calc |F x|
      ≤ 2 * x * (Real.log x + 1) := hF hx1
    _ ≤ 4 * (x * Real.log x) := by nlinarith

/-- Asymptotic $O(x \log x)$ corollary of `PaperLib.ArithmeticFunction.abs_summatory_id_mul_sub_le`
along `Filter.atTop`. -/
theorem isBigO_summatory_id_mul_sub {g : ArithmeticFunction ℝ} {c : ℝ}
    (hg : ∀ d, 1 ≤ d → |g d| ≤ 1)
    (hc : HasSum (fun d : ℕ ↦ g d / (d : ℝ) ^ 2) c) :
    (fun x : ℝ ↦ summatory ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * g) x -
        c / 2 * x ^ 2)
      =O[atTop] (fun x : ℝ ↦ x * Real.log x) :=
  isBigO_mul_log_of_abs_le (abs_summatory_id_mul_sub_le hg hc)

/-- **Explicit uniform mean-value bound for $\sigma_1$**: for every real $x \ge 1$,
$\Bigl|\sum_{1 \le n \le \lfloor x \rfloor} \sigma_1(n) - \frac{\pi^2}{12}\,x^2\Bigr|
  \le 2 x (\log x + 1).$ -/
theorem abs_summatory_sigma_one_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |((summatory (σ 1) x : ℕ) : ℝ) - Real.pi ^ 2 / 12 * x ^ 2| ≤
      2 * x * (Real.log x + 1) := by
  have hcast : ((summatory (σ 1) x : ℕ) : ℝ) =
      summatory
        ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) x := by
    rw [← summatory_natCoe, sigma_one_eq_id_mul_zeta, natCoe_mul]
  have hzeta_sum : HasSum (fun d : ℕ ↦ ((ζ : ArithmeticFunction ℝ) d) / (d : ℝ) ^ 2)
      (Real.pi ^ 2 / 6) := by
    refine hasSum_zeta_two.congr_fun fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simp [zeta_apply_ne hd]
  have hzeta_le : ∀ d, 1 ≤ d → |(ζ : ArithmeticFunction ℝ) d| ≤ 1 := by
    intro d hd
    rw [natCoe_apply, zeta_apply_ne (Nat.pos_iff_ne_zero.mp hd), Nat.cast_one, abs_one]
  have hconst : Real.pi ^ 2 / 12 = (Real.pi ^ 2 / 6) / 2 := by ring
  rw [hcast, hconst]
  exact abs_summatory_id_mul_sub_le hzeta_le hzeta_sum hx

/-- **Mean-value asymptotic for $\sigma_1$ ($O(x \log x)$ form)**:
$\sum_{n \le x} \sigma_1(n) - \frac{\pi^2}{12}\,x^2 = O(x \log x)$ along `Filter.atTop`. -/
theorem isBigO_summatory_sigma_one_sub :
    (fun x : ℝ ↦ ((summatory (σ 1) x : ℕ) : ℝ) - Real.pi ^ 2 / 12 * x ^ 2)
      =O[atTop] (fun x : ℝ ↦ x * Real.log x) :=
  isBigO_mul_log_of_abs_le abs_summatory_sigma_one_sub_le

/-- **Explicit uniform mean-value bound for Euler's totient $\varphi$**: for every real $x \ge 1$,
$\Bigl|\sum_{1 \le n \le \lfloor x \rfloor} \varphi(n) - \frac{3}{\pi^2}\,x^2\Bigr|
  \le 2 x (\log x + 1).$ -/
theorem abs_summatory_totient_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |((summatory totient x : ℕ) : ℝ) - 3 / Real.pi ^ 2 * x ^ 2| ≤
      2 * x * (Real.log x + 1) := by
  have hcast : ((summatory totient x : ℕ) : ℝ) =
      summatory
        ((_root_.ArithmeticFunction.id : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) x := by
    have hint : ((summatory totient x : ℕ) : ℤ) = summatory (totient : ArithmeticFunction ℤ) x :=
      (summatory_natCoe totient x).symm
    have hreal : (((summatory totient x : ℕ) : ℤ) : ℝ) =
        summatory ((totient : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x := by
      rw [hint, summatory_intCoe]
    simpa only [Int.cast_natCast, coe_totient_eq_id_mul_moebius, intCoe_mul, coe_coe]
      using hreal
  have hmoeb_le : ∀ d, 1 ≤ d → |(μ : ArithmeticFunction ℝ) d| ≤ 1 := by
    intro d _
    rw [intCoe_apply, ← Int.cast_abs]
    exact_mod_cast abs_moebius_le_one
  have hconst : (3 : ℝ) / Real.pi ^ 2 = (6 / Real.pi ^ 2) / 2 := by ring
  rw [hcast, hconst]
  exact abs_summatory_id_mul_sub_le hmoeb_le hasSum_moebius_div_sq hx

/-- **Mean-value asymptotic for Euler's totient $\varphi$ ($O(x \log x)$ form)**:
$\sum_{n \le x} \varphi(n) - \frac{3}{\pi^2}\,x^2 = O(x \log x)$ along `Filter.atTop`. -/
theorem isBigO_summatory_totient_sub :
    (fun x : ℝ ↦ ((summatory totient x : ℕ) : ℝ) - 3 / Real.pi ^ 2 * x ^ 2)
      =O[atTop] (fun x : ℝ ↦ x * Real.log x) :=
  isBigO_mul_log_of_abs_le abs_summatory_totient_sub_le

/-- Concrete evaluation at $x = 4$: $\sum_{n=1}^4 \sigma_1(n) = 1 + 3 + 4 + 7 = 15$. -/
theorem summatory_sigma_one_four : summatory (σ 1) 4 = 15 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, summatory_natCast]; decide

/-- Concrete evaluation at $x = 6$: $\sum_{n=1}^6 \varphi(n) = 1 + 1 + 2 + 2 + 4 + 2 = 12$. -/
theorem summatory_totient_six : summatory totient 6 = 12 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, summatory_natCast,
    show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, totient_apply]
  have h4 : (4 : ℕ).totient = 2 := by
    simpa using Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 2)
  have h6t : (6 : ℕ).totient = 2 := by
    have hm := Nat.totient_mul (by decide : Nat.Coprime 2 3)
    rw [Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three] at hm
    exact hm
  rw [Nat.totient_one, Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three, h4,
    Nat.totient_prime Nat.prime_five, h6t]
  rfl

end TotientAndSigmaOne

end PaperLib.ArithmeticFunction
