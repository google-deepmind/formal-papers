/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Discrete Fractional Operators, Caputo Differences, and Volterra Map Stability

Foundational definitions and algebraic APIs for discrete fractional calculus on shifted lattices
$(h \mathbb{N})_a$ and $\mathbb{N}_a$:

1. **Shifted lattices and forward $h$-differences**:
   `DiscreteFractional.shiftedGrid`, `DiscreteFractional.shiftedNat`,
   `DiscreteFractional.forwardHDiff` ($\Delta_h x(t) = (x(t + h) - x(t)) / h$).
2. **Discrete fractional kernel, fractional sums, and Caputo-like fractional differences**:
   `DiscreteFractional.fracKernel` ($\frac{\Gamma(\beta + k)}{\Gamma(\beta)\Gamma(k + 1)}$),
   its identification with `Ring.multichoose`, `DiscreteFractional.discreteFracSum`,
   `DiscreteFractional.discreteFracSumOn`, `DiscreteFractional.caputoDiffOrder`,
   `DiscreteFractional.caputoDiff`, and `DiscreteFractional.caputoDiffOn`.
3. **Volterra summation difference equations and stability**:
   `DiscreteFractional.volterraMapOrbit`, `DiscreteFractional.volterraMapSol`,
   `DiscreteFractional.IsEquilibrium`, `DiscreteFractional.IsStable`,
   `DiscreteFractional.IsAsymptoticallyStable`, together with the delayed-feedback analogues
   `DiscreteFractional.delayedVolterraOrbit`, `DiscreteFractional.delayedVolterraSol`,
   `DiscreteFractional.IsDelayedStable`, and `DiscreteFractional.IsDelayedAsymptoticallyStable`.

## Main declarations

* `DiscreteFractional.shiftedGrid`, `DiscreteFractional.shiftedNat`,
  `DiscreteFractional.forwardHDiff`.
* `DiscreteFractional.fracKernel`, `DiscreteFractional.fracKernel_eq_multichoose`,
  `DiscreteFractional.discreteFracSum`, `DiscreteFractional.discreteFracSumOn`,
  `DiscreteFractional.caputoDiffOrder`, `DiscreteFractional.caputoDiff`,
  `DiscreteFractional.caputoDiffOn`, `DiscreteFractional.caputoDiff_eq_sum_binomial`.
* `DiscreteFractional.volterraMapOrbit`, `DiscreteFractional.volterraMapSol`,
  `DiscreteFractional.volterraMapSol_iff_eq_volterraMapOrbit`.
* `DiscreteFractional.IsEquilibrium`, `DiscreteFractional.IsStable`,
  `DiscreteFractional.IsAsymptoticallyStable`.
* `DiscreteFractional.delayedVolterraOrbit`, `DiscreteFractional.delayedVolterraSol`,
  `DiscreteFractional.delayedVolterraSol_iff_eq_delayedVolterraOrbit`,
  `DiscreteFractional.IsDelayedStable`, `DiscreteFractional.IsDelayedAsymptoticallyStable`.

## References

* Sachin Bhalekar, Janardhan Chevala, Prashant M. Gade, *Dynamical Analysis Of Fractional Order
  Generalized Logistic Map*, arXiv:2409.07174 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace DiscreteFractional

/-! ### Shifted Lattices and Forward h-Difference Operators -/

section ForwardHDiff

/-- The shifted lattice $(h \mathbb{N})_a = \{a + n h \mid n \in \mathbb{N}\}$. -/
def shiftedGrid (h a : ℝ) : Set ℝ :=
  Set.range fun n : ℕ ↦ a + (n : ℝ) * h

/-- Definitional unfolding of `DiscreteFractional.shiftedGrid`. -/
theorem shiftedGrid_def (h a : ℝ) :
    shiftedGrid h a = Set.range fun n : ℕ ↦ a + (n : ℝ) * h :=
  rfl

/-- Membership characterization for `DiscreteFractional.shiftedGrid`. -/
@[simp, grind =]
theorem mem_shiftedGrid_iff {h a t : ℝ} :
    t ∈ shiftedGrid h a ↔ ∃ n : ℕ, a + (n : ℝ) * h = t :=
  Iff.rfl

/-- The unit-step shifted lattice $\mathbb{N}_a = \{a + n \mid n \in \mathbb{N}\}$. -/
def shiftedNat (a : ℝ) : Set ℝ :=
  Set.range fun n : ℕ ↦ a + (n : ℝ)

/-- Definitional unfolding of `DiscreteFractional.shiftedNat`. -/
theorem shiftedNat_def (a : ℝ) :
    shiftedNat a = Set.range fun n : ℕ ↦ a + (n : ℝ) :=
  rfl

/-- Membership characterization for `DiscreteFractional.shiftedNat`. -/
@[simp, grind =]
theorem mem_shiftedNat_iff {a t : ℝ} :
    t ∈ shiftedNat a ↔ ∃ n : ℕ, a + (n : ℝ) = t :=
  Iff.rfl

/-- `DiscreteFractional.shiftedNat` is `DiscreteFractional.shiftedGrid 1`. -/
theorem shiftedNat_eq_shiftedGrid_one (a : ℝ) :
    shiftedNat a = shiftedGrid 1 a := by
  ext t
  simp [mul_one]

/-- The forward $h$-difference operator $(\Delta_h x)(t) = (x(t + h) - x(t)) / h$. -/
noncomputable def forwardHDiff (h : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x (t + h) - x t) / h

/-- Definitional unfolding of `DiscreteFractional.forwardHDiff`. -/
theorem forwardHDiff_def (h : ℝ) (x : ℝ → ℝ) :
    forwardHDiff h x = fun t ↦ (x (t + h) - x t) / h :=
  rfl

/-- Pointwise evaluation of `DiscreteFractional.forwardHDiff`. -/
@[simp, grind =]
theorem forwardHDiff_apply (h : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    forwardHDiff h x t = (x (t + h) - x t) / h :=
  rfl

/-- For unit step $h = 1$, `DiscreteFractional.forwardHDiff 1` coincides with Mathlib's
`fwdDiff 1`. -/
@[simp, grind =]
theorem forwardHDiff_one (x : ℝ → ℝ) :
    forwardHDiff 1 x = fwdDiff 1 x := by
  ext t
  simp [fwdDiff]

/-- Additivity of `DiscreteFractional.forwardHDiff`. -/
theorem forwardHDiff_add (h : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    forwardHDiff h (x + y) t = forwardHDiff h x t + forwardHDiff h y t := by
  simp only [forwardHDiff_apply, Pi.add_apply]
  ring

/-- Scalar homogeneity of `DiscreteFractional.forwardHDiff`. -/
theorem forwardHDiff_smul (h c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    forwardHDiff h (fun s ↦ c * x s) t = c * forwardHDiff h x t := by
  simp only [forwardHDiff_apply]
  ring

end ForwardHDiff

/-! ### Discrete Fractional Kernels, Sums, and Caputo Differences -/

section FractionalKernel

/-- The discrete fractional falling-binomial kernel
$\frac{\Gamma(\beta + k)}{\Gamma(\beta)\,\Gamma(k + 1)}$ for order $\beta \in \mathbb{R}$ and
index $k \in \mathbb{N}$. -/
noncomputable def fracKernel (β : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (β + (k : ℝ)) / (Real.Gamma β * Real.Gamma ((k : ℝ) + 1))

/-- Definitional unfolding of `DiscreteFractional.fracKernel`. -/
theorem fracKernel_def (β : ℝ) (k : ℕ) :
    fracKernel β k = Real.Gamma (β + (k : ℝ)) / (Real.Gamma β * Real.Gamma ((k : ℝ) + 1)) :=
  rfl

/-- For $\beta > 0$, `DiscreteFractional.fracKernel β 0 = 1`. -/
@[simp, grind =]
theorem fracKernel_zero {β : ℝ} (hβ : 0 < β) :
    fracKernel β 0 = 1 := by
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [fracKernel_def, Nat.cast_zero, add_zero, zero_add, Real.Gamma_one, mul_one, div_self hG]

/-- Recurrence step for `DiscreteFractional.fracKernel` when $\beta > 0$. -/
theorem fracKernel_succ {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    fracKernel β (k + 1) = fracKernel β k * (β + (k : ℝ)) / ((k : ℝ) + 1) := by
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGk : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [fracKernel_def, fracKernel_def, Nat.cast_succ, ← add_assoc,
    Real.Gamma_add_one (by positivity : β + (k : ℝ) ≠ 0),
    Real.Gamma_add_one hk1]
  field_simp

/-- Identification of `DiscreteFractional.fracKernel β k` with `Ring.multichoose β k` for all
$\beta > 0$ and $k \in \mathbb{N}$. -/
theorem fracKernel_eq_multichoose {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    fracKernel β k = Ring.multichoose β k := by
  induction k with
  | zero => rw [fracKernel_zero hβ, Ring.multichoose_zero_right]
  | succ k ih =>
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β (k + 1)
    have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β k
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ← Polynomial.ascPochhammer_smeval_eq_eval,
      ← h0, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
    have hmc :
        Ring.multichoose β (k + 1) =
          Ring.multichoose β k * (β + (k : ℝ)) / ((k : ℝ) + 1) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkfac : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ (mul_ne_zero hk1 hkfac)
      calc
        ((k : ℝ) + 1) * (Nat.factorial k : ℝ) * Ring.multichoose β (k + 1) =
            (Nat.factorial k : ℝ) * Ring.multichoose β k * (β + (k : ℝ)) := by
              linear_combination h1
        _ = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) *
              (Ring.multichoose β k * (β + (k : ℝ)) / ((k : ℝ) + 1)) := by
            field_simp
    rw [fracKernel_succ hβ k, ih, hmc]

/-- Strict positivity of `DiscreteFractional.fracKernel β k` for $\beta > 0$. -/
theorem fracKernel_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    0 < fracKernel β k := by
  rw [fracKernel_def]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos hβ) (Real.Gamma_pos_of_pos (by positivity)))

/-- Nonnegativity of `DiscreteFractional.fracKernel β k` for $\beta > 0$. -/
theorem fracKernel_nonneg {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    0 ≤ fracKernel β k :=
  (fracKernel_pos hβ k).le

/-- At order $\beta = 1$, `DiscreteFractional.fracKernel 1 k = 1` for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem fracKernel_one (k : ℕ) :
    fracKernel 1 k = 1 := by
  rw [fracKernel_eq_multichoose zero_lt_one, Ring.multichoose_one]

/-- The discrete fractional sum $(\Delta^{-\beta} x)(\beta + n)$ of order $\beta > 0$ at step
$n \in \mathbb{N}$ for $x : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def discreteFracSum (β : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), fracKernel β (n - s) * x s

/-- Definitional unfolding of `DiscreteFractional.discreteFracSum`. -/
theorem discreteFracSum_def (β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    discreteFracSum β x n = ∑ s ∈ Finset.range (n + 1), fracKernel β (n - s) * x s :=
  rfl

/-- Explicit Gamma-function expansion of `DiscreteFractional.discreteFracSum` matching the
textbook formula
$(\Delta^{-\beta} x)(\beta + n) = \frac{1}{\Gamma(\beta)} \sum_{s=0}^n
\frac{\Gamma(\beta + n - s)}{\Gamma(n - s + 1)} x(s)$. -/
theorem discreteFracSum_eq_inv_Gamma_mul_sum (β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    discreteFracSum β x n =
      (Real.Gamma β)⁻¹ *
        ∑ s ∈ Finset.range (n + 1),
          (Real.Gamma (β + ((n - s : ℕ) : ℝ)) / Real.Gamma (((n - s : ℕ) : ℝ) + 1)) * x s := by
  rw [discreteFracSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fracKernel_def]
  ring

/-- At index $n = 0$, the fractional sum evaluates to $x(0)$ when $\beta > 0$. -/
@[simp, grind =]
theorem discreteFracSum_zero {β : ℝ} (hβ : 0 < β) (x : ℕ → ℝ) :
    discreteFracSum β x 0 = x 0 := by
  simp [discreteFracSum_def, fracKernel_zero hβ]

/-- Additivity of `DiscreteFractional.discreteFracSum`. -/
theorem discreteFracSum_add (β : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    discreteFracSum β (x + y) n = discreteFracSum β x n + discreteFracSum β y n := by
  simp only [discreteFracSum_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `DiscreteFractional.discreteFracSum`. -/
theorem discreteFracSum_smul (β c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    discreteFracSum β (fun s ↦ c * x s) n = c * discreteFracSum β x n := by
  simp only [discreteFracSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Real-time evaluation of the fractional sum on $t \in \mathbb{N}_\beta$ via
$n = \lfloor t - \beta \rfloor$. -/
noncomputable def discreteFracSumOn (β : ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  discreteFracSum β x (Nat.floor (t - β))

/-- Definitional unfolding of `DiscreteFractional.discreteFracSumOn`. -/
theorem discreteFracSumOn_def (β : ℝ) (x : ℕ → ℝ) (t : ℝ) :
    discreteFracSumOn β x t = discreteFracSum β x (Nat.floor (t - β)) :=
  rfl

/-- Pointwise evaluation of `DiscreteFractional.discreteFracSumOn` at $t = \beta + n$. -/
@[simp, grind =]
theorem discreteFracSumOn_add_natCast (β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    discreteFracSumOn β x (β + (n : ℝ)) = discreteFracSum β x n := by
  rw [discreteFracSumOn_def, add_sub_cancel_left, Nat.floor_natCast]

/-- The Caputo-like fractional difference of order $\mu > 0$ with explicit integer ceiling
$m \in \mathbb{N}$ ($m - 1 < \mu \le m$), returning $\Delta^{-(m-\mu)} (\Delta^m x)(m - \mu + n)$
for $\mu < m$ and $(\Delta^m x)(n)$ at the integer endpoint $\mu = m$. -/
noncomputable def caputoDiffOrder (m : ℕ) (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if (m : ℝ) = μ then (fwdDiff 1)^[m] x n
  else discreteFracSum ((m : ℝ) - μ) ((fwdDiff 1)^[m] x) n

/-- Definitional unfolding of `DiscreteFractional.caputoDiffOrder`. -/
theorem caputoDiffOrder_def (m : ℕ) (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOrder m μ x n =
      if (m : ℝ) = μ then (fwdDiff 1)^[m] x n
      else discreteFracSum ((m : ℝ) - μ) ((fwdDiff 1)^[m] x) n :=
  rfl

/-- At an integer order $m$, `DiscreteFractional.caputoDiffOrder m m` is the $m$-th forward
difference. -/
@[simp, grind =]
theorem caputoDiffOrder_self (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOrder m (m : ℝ) x n = (fwdDiff 1)^[m] x n := by
  simp [caputoDiffOrder_def]

/-- For $m - 1 < \mu < m$, `DiscreteFractional.caputoDiffOrder` reduces to the fractional sum
of order $m - \mu$ applied to the $m$-th forward difference. -/
theorem caputoDiffOrder_of_lt {m : ℕ} {μ : ℝ} (hμ : μ < (m : ℝ)) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOrder m μ x n = discreteFracSum ((m : ℝ) - μ) ((fwdDiff 1)^[m] x) n := by
  simp [caputoDiffOrder_def, hμ.ne']

/-- The $\mu$-th Caputo-like fractional difference $\Delta^\mu x$ indexed by $n \in \mathbb{N}$
(corresponding to $t = \lceil \mu \rceil - \mu + n \in \mathbb{N}_{\lceil \mu \rceil - \mu}$). -/
noncomputable def caputoDiff (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  caputoDiffOrder ⌈μ⌉₊ μ x n

/-- Definitional unfolding of `DiscreteFractional.caputoDiff`. -/
theorem caputoDiff_def (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n = caputoDiffOrder ⌈μ⌉₊ μ x n :=
  rfl

/-- For $m - 1 < \mu \le m$ with $m \ge 1$, `DiscreteFractional.caputoDiff` uses ceiling $m$. -/
theorem caputoDiff_eq_caputoDiffOrder {m : ℕ} {μ : ℝ} (hm : 0 < m)
    (h1 : (m : ℝ) - 1 < μ) (h2 : μ ≤ (m : ℝ)) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n = caputoDiffOrder m μ x n := by
  have hceil : ⌈μ⌉₊ = m := by
    rw [Nat.ceil_eq_iff hm.ne']
    exact ⟨by rw [Nat.cast_sub hm]; simpa using h1, h2⟩
  rw [caputoDiff_def, hceil]

/-- For $0 < \alpha < 1$, the Caputo-like fractional difference is
$\Delta^{-(1 - \alpha)}(\Delta x)$. -/
theorem caputoDiff_of_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff α x n = discreteFracSum (1 - α) (fwdDiff 1 x) n := by
  have h := caputoDiff_eq_caputoDiffOrder (m := 1) Nat.one_pos
    (by simpa using h0) (by simpa using h1.le) x n
  rw [h, caputoDiffOrder_of_lt (by simpa using h1)]
  simp

/-- At order $\alpha = 1$, `DiscreteFractional.caputoDiff 1 x n = x (n + 1) - x n`. -/
@[simp, grind =]
theorem caputoDiff_one (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff 1 x n = x (n + 1) - x n := by
  simp [caputoDiff_def, caputoDiffOrder_def, fwdDiff]

/-- Explicit alternating binomial expansion of the $m$-th forward difference inside
`DiscreteFractional.caputoDiffOrder`:
$(\Delta^m x)(t) = \sum_{k=0}^m \binom{m}{k} (-1)^{m-k} x(t + k)$. -/
theorem fwdDiff_iter_one_eq_sum_binomial (m : ℕ) (x : ℕ → ℝ) (t : ℕ) :
    (fwdDiff 1)^[m] x t =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * x (t + k) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- Binomial expansion of `DiscreteFractional.caputoDiff` for $m - 1 < \mu < m$. -/
theorem caputoDiff_eq_sum_binomial {m : ℕ} {μ : ℝ} (hm : 0 < m)
    (h1 : (m : ℝ) - 1 < μ) (h2 : μ < (m : ℝ)) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n =
      discreteFracSum ((m : ℝ) - μ)
        (fun t ↦ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * x (t + k))
        n := by
  rw [caputoDiff_eq_caputoDiffOrder hm h1 h2.le, caputoDiffOrder_of_lt h2, discreteFracSum_def,
    discreteFracSum_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fwdDiff_iter_one_eq_sum_binomial]

/-- Real-time evaluation of the Caputo-like fractional difference on
$t \in \mathbb{N}_{\lceil \mu \rceil - \mu}$. -/
noncomputable def caputoDiffOn (μ : ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  caputoDiff μ x (Nat.floor (t - ((⌈μ⌉₊ : ℝ) - μ)))

/-- Definitional unfolding of `DiscreteFractional.caputoDiffOn`. -/
theorem caputoDiffOn_def (μ : ℝ) (x : ℕ → ℝ) (t : ℝ) :
    caputoDiffOn μ x t = caputoDiff μ x (Nat.floor (t - ((⌈μ⌉₊ : ℝ) - μ))) :=
  rfl

/-- Pointwise evaluation of `DiscreteFractional.caputoDiffOn` at
$t = (\lceil \mu \rceil - \mu) + n$. -/
@[simp, grind =]
theorem caputoDiffOn_add_natCast (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOn μ x (((⌈μ⌉₊ : ℝ) - μ) + (n : ℝ)) = caputoDiff μ x n := by
  rw [caputoDiffOn_def, add_sub_cancel_left, Nat.floor_natCast]

end FractionalKernel

/-! ### Volterra Summation Equations, Delayed Feedback, and Equilibrium Stability -/

section VolterraAndStability

/-- The unique trajectory $x : \mathbb{N} \to \mathbb{R}$ generated from initial condition $x_0$
by the fractional Volterra summation equation
$$x(t) = x_0 + \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\,\Gamma(t - j + 1)}
  (f(x(j - 1)) - x(j - 1)).$$ -/
noncomputable def volterraMapOrbit (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
      x₀ + ∑ j ∈ (Finset.range (t + 1)).attach,
        fracKernel α (t - j.val) *
          (f (volterraMapOrbit α f x₀ j.val) - volterraMapOrbit α f x₀ j.val)
termination_by t => t
decreasing_by
  exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp j.property))

/-- Zero-time value of `DiscreteFractional.volterraMapOrbit`. -/
@[simp, grind =]
theorem volterraMapOrbit_zero (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    volterraMapOrbit α f x₀ 0 = x₀ := by
  simp [volterraMapOrbit]

/-- Successor step of `DiscreteFractional.volterraMapOrbit`. -/
theorem volterraMapOrbit_succ (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (t : ℕ) :
    volterraMapOrbit α f x₀ (t + 1) =
      x₀ + ∑ j ∈ Finset.range (t + 1),
        fracKernel α (t - j) * (f (volterraMapOrbit α f x₀ j) - volterraMapOrbit α f x₀ j) := by
  conv_lhs => rw [volterraMapOrbit]
  rw [Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    fracKernel α (t - j) * (f (volterraMapOrbit α f x₀ j) - volterraMapOrbit α f x₀ j)]

/-- Predicate stating that $x : \mathbb{N} \to \mathbb{R}$ solves the fractional Volterra
summation equation for $f$ of order $\alpha$ over all $t \in \mathbb{N}$:
$$x(t) = x(0) + \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\,\Gamma(t - j + 1)}
  (f(x(j - 1)) - x(j - 1)).$$ -/
def volterraMapSol (α : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, x t =
    x 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * (f (x (j - 1)) - x (j - 1))

/-- Definitional unfolding of `DiscreteFractional.volterraMapSol`. -/
theorem volterraMapSol_def (α : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) :
    volterraMapSol α f x =
      (∀ t : ℕ, x t =
        x 0 + ∑ j ∈ Finset.Icc 1 t,
          fracKernel α (t - j) * (f (x (j - 1)) - x (j - 1))) :=
  rfl

/-- Explicit Gamma-function form of `DiscreteFractional.volterraMapSol`. -/
theorem volterraMapSol_iff_gamma (α : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) :
    volterraMapSol α f x ↔
      ∀ t : ℕ, x t =
        x 0 + (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
            (f (x (j - 1)) - x (j - 1)) := by
  rw [volterraMapSol_def]
  refine forall_congr' fun t ↦ ?_
  have hsum :
      ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (f (x (j - 1)) - x (j - 1)) =
        (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
            (f (x (j - 1)) - x (j - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fracKernel_def, add_comm α ((t - j : ℕ) : ℝ)]
    ring
  rw [hsum]

private lemma sum_Icc_one_succ_eq_sum_range (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 (t + 1), g j = ∑ j ∈ Finset.range (t + 1), g (j + 1) := by
  have hIcc :
      Finset.Icc 1 (t + 1) = (Finset.range (t + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk1, hkt⟩
      refine ⟨k - 1, ?_, ?_⟩ <;> omega
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  rfl

/-- A sequence $x$ satisfies `DiscreteFractional.volterraMapSol α f x` if and only if
$x = \mathrm{volterraMapOrbit}\ \alpha\ f\ (x(0))$. -/
@[simp, grind =]
theorem volterraMapSol_iff_eq_volterraMapOrbit {α : ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ} :
    volterraMapSol α f x ↔ x = volterraMapOrbit α f (x 0) := by
  constructor
  · intro hx
    ext t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => rw [volterraMapOrbit_zero]
      | succ t =>
        rw [hx (t + 1), volterraMapOrbit_succ, sum_Icc_one_succ_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [ih j (by have := Finset.mem_range.mp hj; omega)]
  · intro hx t
    rw [hx]
    cases t with
    | zero => simp [volterraMapOrbit_zero]
    | succ t =>
      rw [volterraMapOrbit_succ, volterraMapOrbit_zero, sum_Icc_one_succ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Nat.succ_sub_succ_eq_sub]

/-- `DiscreteFractional.volterraMapOrbit α f x₀` always solves
`DiscreteFractional.volterraMapSol`. -/
theorem volterraMapSol_volterraMapOrbit (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    volterraMapSol α f (volterraMapOrbit α f x₀) :=
  volterraMapSol_iff_eq_volterraMapOrbit.mpr (by rw [volterraMapOrbit_zero])

/-- A steady state (equilibrium) solution $x_*$ of the map $f$ satisfies $f(x_*) = x_*$. -/
def IsEquilibrium (f : ℝ → ℝ) (xStar : ℝ) : Prop :=
  f xStar = xStar

/-- Definitional unfolding of `DiscreteFractional.IsEquilibrium`. -/
theorem isEquilibrium_def (f : ℝ → ℝ) (xStar : ℝ) :
    IsEquilibrium f xStar = (f xStar = xStar) :=
  rfl

/-- Characterization of `DiscreteFractional.IsEquilibrium`. -/
@[simp, grind =]
theorem isEquilibrium_iff {f : ℝ → ℝ} {xStar : ℝ} :
    IsEquilibrium f xStar ↔ f xStar = xStar :=
  Iff.rfl

/-- Constant-orbit characterization of equilibria for $\alpha > 0$: $x_*$ is an equilibrium of $f$
if and only if the constant trajectory $t \mapsto x_*$ solves the fractional Volterra equation. -/
theorem isEquilibrium_iff_volterraMapSol_const {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) (xStar : ℝ) :
    IsEquilibrium f xStar ↔ volterraMapSol α f (fun _ ↦ xStar) := by
  constructor
  · intro h t
    simp [isEquilibrium_iff.mp h]
  · intro h
    have h1 := h 1
    simp only [Finset.Icc_self, Finset.sum_singleton, tsub_self, fracKernel_zero hα, one_mul,
      left_eq_add, sub_eq_zero] at h1
    exact h1

/-- Constant-orbit evaluation for `DiscreteFractional.volterraMapOrbit` at an equilibrium. -/
theorem volterraMapOrbit_of_isEquilibrium {α : ℝ} {f : ℝ → ℝ} {xStar : ℝ}
    (h : IsEquilibrium f xStar) (t : ℕ) :
    volterraMapOrbit α f xStar t = xStar := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [volterraMapOrbit_zero]
    | succ t =>
      rw [volterraMapOrbit_succ]
      have hz : ∑ j ∈ Finset.range (t + 1),
          fracKernel α (t - j) * (f (volterraMapOrbit α f xStar j) - volterraMapOrbit α f xStar j) =
          0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [ih j (by have := Finset.mem_range.mp hj; omega), isEquilibrium_iff.mp h, sub_self,
          mul_zero]
      rw [hz, add_zero]

/-- Lyapunov stability of an equilibrium $x_*$ for the fractional Volterra system of order
$\alpha$: $f(x_*) = x_*$ and for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$|x_0 - x_*| < \delta$ implies $|x(t) - x_*| < \varepsilon$ for all $t \ge 1$. -/
def IsStable (α : ℝ) (f : ℝ → ℝ) (xStar : ℝ) : Prop :=
  IsEquilibrium f xStar ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
      ∀ t : ℕ, 1 ≤ t → |volterraMapOrbit α f x₀ t - xStar| < ε

/-- Definitional unfolding of `DiscreteFractional.IsStable`. -/
theorem isStable_def (α : ℝ) (f : ℝ → ℝ) (xStar : ℝ) :
    IsStable α f xStar =
      (IsEquilibrium f xStar ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
          ∀ t : ℕ, 1 ≤ t → |volterraMapOrbit α f x₀ t - xStar| < ε) :=
  rfl

/-- Characterization of `DiscreteFractional.IsStable` over all solutions `volterraMapSol` and all
indices $t \in \mathbb{N}$. -/
theorem isStable_iff_forall_volterraMapSol {α : ℝ} {f : ℝ → ℝ} {xStar : ℝ} :
    IsStable α f xStar ↔
      IsEquilibrium f xStar ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, volterraMapSol α f x →
          |x 0 - xStar| < δ → ∀ t : ℕ, |x t - xStar| < ε := by
  constructor
  · rintro ⟨heq, hstab⟩
    refine ⟨heq, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := hstab ε hε
    refine ⟨min δ ε, lt_min hδ hε, fun x hx h0 t ↦ ?_⟩
    have hxo := volterraMapSol_iff_eq_volterraMapOrbit.mp hx
    rw [hxo]
    cases t with
    | zero =>
      rw [volterraMapOrbit_zero]
      exact lt_of_lt_of_le h0 (min_le_right _ _)
    | succ t => exact h (x 0) (lt_of_lt_of_le h0 (min_le_left _ _)) (t + 1) (Nat.succ_pos t)
  · rintro ⟨heq, hstab⟩
    refine ⟨heq, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := hstab ε hε
    refine ⟨δ, hδ, fun x₀ h0 t _ ↦ ?_⟩
    exact h (volterraMapOrbit α f x₀) (volterraMapSol_volterraMapOrbit α f x₀)
      (by simpa [volterraMapOrbit_zero] using h0) t

/-- Asymptotic stability of an equilibrium $x_*$ for the fractional Volterra system of order
$\alpha$: $x_*$ is stable and there exists $\delta > 0$ such that $|x_0 - x_*| < \delta$ implies
$\lim_{t \to \infty} x(t) = x_*$. -/
def IsAsymptoticallyStable (α : ℝ) (f : ℝ → ℝ) (xStar : ℝ) : Prop :=
  IsStable α f xStar ∧
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
      Tendsto (volterraMapOrbit α f x₀) atTop (𝓝 xStar)

/-- Definitional unfolding of `DiscreteFractional.IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_def (α : ℝ) (f : ℝ → ℝ) (xStar : ℝ) :
    IsAsymptoticallyStable α f xStar =
      (IsStable α f xStar ∧
        ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
          Tendsto (volterraMapOrbit α f x₀) atTop (𝓝 xStar)) :=
  rfl

/-- Characterization of `DiscreteFractional.IsAsymptoticallyStable` over all solutions
`volterraMapSol`. -/
theorem isAsymptoticallyStable_iff_forall_volterraMapSol {α : ℝ} {f : ℝ → ℝ} {xStar : ℝ} :
    IsAsymptoticallyStable α f xStar ↔
      IsStable α f xStar ∧
        ∃ δ > 0, ∀ x : ℕ → ℝ, volterraMapSol α f x →
          |x 0 - xStar| < δ → Tendsto x atTop (𝓝 xStar) := by
  rw [isAsymptoticallyStable_def]
  constructor
  · rintro ⟨hs, δ, hδ, hlim⟩
    refine ⟨hs, δ, hδ, fun x hx h0 ↦ ?_⟩
    rw [volterraMapSol_iff_eq_volterraMapOrbit.mp hx]
    exact hlim (x 0) h0
  · rintro ⟨hs, δ, hδ, hlim⟩
    exact ⟨hs, δ, hδ, fun x₀ h0 ↦ hlim (volterraMapOrbit α f x₀)
      (volterraMapSol_volterraMapOrbit α f x₀) (by simpa [volterraMapOrbit_zero] using h0)⟩

/-- The unique trajectory $x : \mathbb{N} \to \mathbb{R}$ generated from initial condition $x_0$
by the unit-delay feedback fractional Volterra equation ($\tau = 1$):
$$x(t) = x_0 + b\,x(t - 1) + \frac{1}{\Gamma(\alpha)} \sum_{j=1}^t
  \frac{\Gamma(t - j + \alpha)}{\Gamma(t - j + 1)} (f(x(j - 1)) - x(j - 1)) \qquad (t \ge 1).$$ -/
noncomputable def delayedVolterraOrbit (α b : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
      x₀ + b * delayedVolterraOrbit α b f x₀ t +
        ∑ j ∈ (Finset.range (t + 1)).attach,
          fracKernel α (t - j.val) *
            (f (delayedVolterraOrbit α b f x₀ j.val) - delayedVolterraOrbit α b f x₀ j.val)
termination_by t => t
decreasing_by
  · exact Nat.lt_succ_self t
  · exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp j.property))

/-- Zero-time value of `DiscreteFractional.delayedVolterraOrbit`. -/
@[simp, grind =]
theorem delayedVolterraOrbit_zero (α b : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    delayedVolterraOrbit α b f x₀ 0 = x₀ := by
  simp [delayedVolterraOrbit]

/-- Successor step of `DiscreteFractional.delayedVolterraOrbit`. -/
theorem delayedVolterraOrbit_succ (α b : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (t : ℕ) :
    delayedVolterraOrbit α b f x₀ (t + 1) =
      x₀ + b * delayedVolterraOrbit α b f x₀ t +
        ∑ j ∈ Finset.range (t + 1),
          fracKernel α (t - j) *
            (f (delayedVolterraOrbit α b f x₀ j) - delayedVolterraOrbit α b f x₀ j) := by
  conv_lhs => rw [delayedVolterraOrbit]
  rw [Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    fracKernel α (t - j) *
      (f (delayedVolterraOrbit α b f x₀ j) - delayedVolterraOrbit α b f x₀ j)]

/-- At zero feedback gain $b = 0$, `DiscreteFractional.delayedVolterraOrbit` reduces to
`DiscreteFractional.volterraMapOrbit`. -/
@[simp, grind =]
theorem delayedVolterraOrbit_zero_right (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    delayedVolterraOrbit α 0 f x₀ = volterraMapOrbit α f x₀ := by
  ext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [delayedVolterraOrbit_zero, volterraMapOrbit_zero]
    | succ t =>
      rw [delayedVolterraOrbit_succ, volterraMapOrbit_succ, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (by have := Finset.mem_range.mp hj; omega)]

/-- Predicate stating that $x : \mathbb{N} \to \mathbb{R}$ solves the unit-delay feedback
fractional Volterra equation of order $\alpha$ and gain $b$ for all $t \ge 1$. -/
def delayedVolterraSol (α b : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → x t =
    x 0 + b * x (t - 1) + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * (f (x (j - 1)) - x (j - 1))

/-- Definitional unfolding of `DiscreteFractional.delayedVolterraSol`. -/
theorem delayedVolterraSol_def (α b : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) :
    delayedVolterraSol α b f x =
      (∀ t : ℕ, 1 ≤ t → x t =
        x 0 + b * x (t - 1) + ∑ j ∈ Finset.Icc 1 t,
          fracKernel α (t - j) * (f (x (j - 1)) - x (j - 1))) :=
  rfl

/-- A sequence $x$ satisfies `DiscreteFractional.delayedVolterraSol α b f x` if and only if
$x = \mathrm{delayedVolterraOrbit}\ \alpha\ b\ f\ (x(0))$. -/
@[simp, grind =]
theorem delayedVolterraSol_iff_eq_delayedVolterraOrbit {α b : ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ} :
    delayedVolterraSol α b f x ↔ x = delayedVolterraOrbit α b f (x 0) := by
  constructor
  · intro hx
    ext t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => rw [delayedVolterraOrbit_zero]
      | succ t =>
        rw [hx (t + 1) (Nat.succ_pos t), delayedVolterraOrbit_succ, Nat.add_sub_cancel,
          ih t (Nat.lt_succ_self t), sum_Icc_one_succ_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [ih j (by have := Finset.mem_range.mp hj; omega)]
  · intro hx t ht
    rw [hx]
    cases t with
    | zero => exact absurd ht (by decide)
    | succ t =>
      rw [delayedVolterraOrbit_succ, delayedVolterraOrbit_zero, Nat.add_sub_cancel,
        sum_Icc_one_succ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Nat.succ_sub_succ_eq_sub]

/-- At zero feedback gain $b = 0$, `DiscreteFractional.delayedVolterraSol` reduces to
`DiscreteFractional.volterraMapSol`. -/
theorem delayedVolterraSol_zero_right (α : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) :
    delayedVolterraSol α 0 f x ↔ volterraMapSol α f x := by
  rw [delayedVolterraSol_iff_eq_delayedVolterraOrbit, delayedVolterraOrbit_zero_right,
    volterraMapSol_iff_eq_volterraMapOrbit]

/-- Lyapunov stability of an equilibrium $x_*$ for the unit-delay feedback fractional system
with gain $b$ (note that for $b \neq 0$, a nonzero equilibrium $x_*$ of $f$ is shifted by
the feedback term $b x_*$, so stability of $x_* = 0$ is the canonical equilibrium case). -/
def IsDelayedStable (α b : ℝ) (f : ℝ → ℝ) (xStar : ℝ) : Prop :=
  (∀ t : ℕ, delayedVolterraOrbit α b f xStar t = xStar) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
      ∀ t : ℕ, 1 ≤ t → |delayedVolterraOrbit α b f x₀ t - xStar| < ε

/-- Definitional unfolding of `DiscreteFractional.IsDelayedStable`. -/
theorem isDelayedStable_def (α b : ℝ) (f : ℝ → ℝ) (xStar : ℝ) :
    IsDelayedStable α b f xStar =
      ((∀ t : ℕ, delayedVolterraOrbit α b f xStar t = xStar) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
          ∀ t : ℕ, 1 ≤ t → |delayedVolterraOrbit α b f x₀ t - xStar| < ε) :=
  rfl

/-- Asymptotic stability of a fixed state $x_*$ for the unit-delay feedback fractional system. -/
def IsDelayedAsymptoticallyStable (α b : ℝ) (f : ℝ → ℝ) (xStar : ℝ) : Prop :=
  IsDelayedStable α b f xStar ∧
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
      Tendsto (delayedVolterraOrbit α b f x₀) atTop (𝓝 xStar)

/-- Definitional unfolding of `DiscreteFractional.IsDelayedAsymptoticallyStable`. -/
theorem isDelayedAsymptoticallyStable_def (α b : ℝ) (f : ℝ → ℝ) (xStar : ℝ) :
    IsDelayedAsymptoticallyStable α b f xStar =
      (IsDelayedStable α b f xStar ∧
        ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
          Tendsto (delayedVolterraOrbit α b f x₀) atTop (𝓝 xStar)) :=
  rfl

/-- At $x_* = 0$ with $f(0) = 0$, the constant zero orbit solves the delayed Volterra system for
every feedback gain $b \in \mathbb{R}$. -/
@[simp, grind =]
theorem delayedVolterraOrbit_zero_of_map_zero {α b : ℝ} {f : ℝ → ℝ} (hf : f 0 = 0) (t : ℕ) :
    delayedVolterraOrbit α b f 0 t = 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [delayedVolterraOrbit_zero]
    | succ t =>
      rw [delayedVolterraOrbit_succ, ih t (Nat.lt_succ_self t), mul_zero, zero_add, zero_add]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [ih j (by have := Finset.mem_range.mp hj; omega), hf, sub_self, mul_zero]

end VolterraAndStability

end DiscreteFractional
