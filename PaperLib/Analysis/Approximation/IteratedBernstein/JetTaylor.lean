module

public import PaperLib.Analysis.Approximation.IteratedBernstein.BaseRates

/-!
# Falling-Factorial Ratios, Taylor Jet Polynomials, and Shifted-Monomial Forward Differences

Quantitative Taylor jet calculus on $[0, 1]$ for higher-order Bernstein smoothness estimates:
- Falling-factorial ratio $\rho_{m, k} = m^{\underline{k}} / m^k$ with $0 \le \rho_{m, k} \le 1$
  and $1 - \rho_{m, k} \le k^2 / m$ for $m \ge 1$.
- Degree-$n$ Taylor jet polynomial $\mathcal{J}_n(f, z)(t) = \sum_{d = 0}^n \frac{f^{(d)}(z)}{d!}
  (t - z)^d$, exact jet derivative matching, and exact $k$-th forward differences of
  $\mathcal{J}_{k + 1}(f, z)$.
- Global weighted $(I - B_m)^{(k)}$ error bound on $[0, 1]$ for $\mathcal{J}_{k + 1}(f, z)$ under
  $\varphi_{0, 1}(x) \le \varphi_{0, 1}(z)$.
- Pointwise $k$-th derivative bound on $(0, 1)$ and singularity-free iterated integration bound
  $|f(y) - \mathcal{J}_{k + 1}(f, z)(y)| \le 4^{k + 1} |f|_{W_{k + 2}([0, 1])} z^{k / 2 + 1}$
  for $z \in (0, 1 / 2]$ and $y \in [0, z]$.

## Main declarations
- `Approximation.fallingFactorialRatio`, `Approximation.fallingFactorialRatio_zero`,
  `Approximation.fallingFactorialRatio_nonneg`, `Approximation.fallingFactorialRatio_le_one`,
  `Approximation.one_sub_fallingFactorialRatio_le`.
- `Approximation.jetTaylorPoly`, `Approximation.jetTaylorPoly_zero`,
  `Approximation.jetTaylorPoly_eval_self`, `Approximation.contDiff_jetTaylorPoly`,
  `Approximation.iteratedDeriv_jetTaylorPoly_eval_self`,
  `Approximation.iteratedDeriv_jetTaylorPoly_succ`.
- `Approximation.fwdDiff_iter_add_apply`, `Approximation.fwdDiff_iter_sub_apply`,
  `Approximation.fwdDiff_iter_jetTaylorPoly`,
  `Approximation.pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_jetTaylorPoly_le`.
- `Approximation.iteratedDeriv_sub_on_Ioo`,
  `Approximation.abs_iteratedDeriv_sub_jetTaylorPoly_le`,
  `Approximation.abs_sub_jetTaylorPoly_le_on_Icc`.

## References

* Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio, *A product integration rule on
  equispaced nodes for highly oscillating integrals*, arXiv:2207.08881 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace Approximation

/-! ### Falling-Factorial Ratio Bounds -/

/-- Falling-factorial ratio $\rho_{m, k} = m^{\underline{k}} / m^k = \frac{m!}{(m - k)!\,m^k}$
(with $0 / 0 = 0$ for $m = 0, k \ge 1$). -/
noncomputable def fallingFactorialRatio (m k : ℕ) : ℝ :=
  (Nat.descFactorial m k : ℝ) / (m : ℝ) ^ k

/-- Definitional unfolding of `Approximation.fallingFactorialRatio`. -/
lemma fallingFactorialRatio_def (m k : ℕ) :
    fallingFactorialRatio m k = (Nat.descFactorial m k : ℝ) / (m : ℝ) ^ k := rfl

/-- Zeroth-order identity $\rho_{m, 0} = 1$. -/
@[simp]
theorem fallingFactorialRatio_zero (m : ℕ) :
    fallingFactorialRatio m 0 = 1 := by
  simp [fallingFactorialRatio_def]

/-- Nonnegativity of `fallingFactorialRatio m k`. -/
theorem fallingFactorialRatio_nonneg (m k : ℕ) :
    0 ≤ fallingFactorialRatio m k := by
  rw [fallingFactorialRatio_def]
  positivity

private lemma descFactorial_le_pow (m k : ℕ) : Nat.descFactorial m k ≤ m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le m k) ih

/-- Upper bound $\rho_{m, k} \le 1$ for $m \ge 1$. -/
theorem fallingFactorialRatio_le_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    fallingFactorialRatio m k ≤ 1 := by
  rw [fallingFactorialRatio_def, div_le_one (pow_pos (Nat.cast_pos.mpr hm) k)]
  exact_mod_cast descFactorial_le_pow m k

/-- Quantitative deviation bound $1 - \rho_{m, k} \le k^2 / m$ for $m \ge 1$. -/
theorem one_sub_fallingFactorialRatio_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    1 - fallingFactorialRatio m k ≤ (k : ℝ) ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hkm : k < m
      · have hrec : fallingFactorialRatio m (k + 1) =
            fallingFactorialRatio m k * (1 - (k : ℝ) / (m : ℝ)) := by
          rw [fallingFactorialRatio_def, fallingFactorialRatio_def, Nat.descFactorial_succ,
            pow_succ, Nat.cast_mul, Nat.cast_sub hkm.le]
          field_simp [hm_pos.ne', (pow_pos hm_pos k).ne']
        have h1k_le : 1 - (k : ℝ) / (m : ℝ) ≤ 1 := by
          linarith [div_nonneg (Nat.cast_nonneg k) hm_pos.le]
        have hρ_le : 0 ≤ 1 - fallingFactorialRatio m k :=
          sub_nonneg.mpr (fallingFactorialRatio_le_one hm k)
        calc 1 - fallingFactorialRatio m (k + 1)
            = (1 - fallingFactorialRatio m k) * (1 - (k : ℝ) / (m : ℝ)) +
                (k : ℝ) / (m : ℝ) := by
              rw [hrec]
              ring
          _ ≤ (1 - fallingFactorialRatio m k) * 1 + (k : ℝ) / (m : ℝ) := by
              linarith [mul_le_mul_of_nonneg_left h1k_le hρ_le]
          _ ≤ (k : ℝ) ^ 2 / (m : ℝ) + (k : ℝ) / (m : ℝ) := by linarith
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
              rw [← add_div]
              refine div_le_div_of_nonneg_right ?_ hm_pos.le
              push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · push Not at hkm
        have hzero : Nat.descFactorial m (k + 1) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hkm)
        rw [fallingFactorialRatio_def, hzero, Nat.cast_zero, zero_div, sub_zero,
          one_le_div hm_pos]
        have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkm
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-! ### Jet Taylor Polynomials and Shifted-Monomial Calculus -/

/-- Degree-$n$ Taylor jet polynomial of $f$ centered at $z$:
$\mathcal{J}_n(f, z)(t) = \sum_{d = 0}^n \frac{f^{(d)}(z)}{d!} (t - z)^d$. -/
noncomputable def jetTaylorPoly (n : ℕ) (f : ℝ → ℝ) (z t : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (n + 1), (iteratedDeriv d f z / (d.factorial : ℝ)) * (t - z) ^ d

/-- Definitional unfolding of `Approximation.jetTaylorPoly`. -/
lemma jetTaylorPoly_def (n : ℕ) (f : ℝ → ℝ) (z t : ℝ) :
    jetTaylorPoly n f z t =
      ∑ d ∈ Finset.range (n + 1), (iteratedDeriv d f z / (d.factorial : ℝ)) * (t - z) ^ d := rfl

/-- Degree-$0$ jet Taylor polynomial reduces to the constant $f(z)$. -/
@[simp]
theorem jetTaylorPoly_zero (f : ℝ → ℝ) (z t : ℝ) :
    jetTaylorPoly 0 f z t = f z := by
  simp [jetTaylorPoly_def]

/-- Center-point evaluation identity $\mathcal{J}_n(f, z)(z) = f(z)$. -/
@[simp]
theorem jetTaylorPoly_eval_self (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    jetTaylorPoly n f z z = f z := by
  rw [jetTaylorPoly_def, Finset.sum_range_succ']
  simp

/-- Arbitrary-order $C^m$ smoothness of `jetTaylorPoly n f z` on $\mathbb{R}$. -/
theorem contDiff_jetTaylorPoly {m : WithTop ℕ∞} (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    ContDiff ℝ m (jetTaylorPoly n f z) := by
  have heq : jetTaylorPoly n f z = fun t ↦
      ∑ d ∈ Finset.range (n + 1), (iteratedDeriv d f z / (d.factorial : ℝ)) * (t - z) ^ d := by
    ext t
    exact jetTaylorPoly_def n f z t
  rw [heq]
  exact ContDiff.sum fun d _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).pow d)

private lemma iteratedDeriv_shifted_div_factorial (r d : ℕ) (z : ℝ) :
    iteratedDeriv r (fun t : ℝ ↦ (t - z) ^ d / (d.factorial : ℝ)) =
      if r ≤ d then fun t : ℝ ↦ (t - z) ^ (d - r) / ((d - r).factorial : ℝ)
      else fun _ ↦ 0 := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      rw [iteratedDeriv_succ, ih]
      by_cases hrd1 : r + 1 ≤ d
      · have hrd : r ≤ d := Nat.le_of_succ_le hrd1
        simp only [hrd, hrd1, ↓reduceIte]
        ext t
        have hsub_eq : d - r = (d - (r + 1)) + 1 := by omega
        have hhas : HasDerivAt (fun u : ℝ ↦ (u - z) ^ (d - r) / ((d - r).factorial : ℝ))
            ((t - z) ^ (d - (r + 1)) / ((d - (r + 1)).factorial : ℝ)) t := by
          have hp := (((hasDerivAt_id t).sub_const z).pow (d - r)).div_const
            ((d - r).factorial : ℝ)
          refine hp.congr_deriv ?_
          dsimp only [id]
          rw [hsub_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hne : (((d - (r + 1)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfne : ((d - (r + 1)).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
          field_simp [hne, hfne]
        exact hhas.deriv
      · simp only [hrd1, ↓reduceIte]
        by_cases hrd : r ≤ d
        · have hdr : d = r := by omega
          subst hdr
          simp only [le_rfl, ↓reduceIte]
          ext t
          simp
        · simp only [hrd, ↓reduceIte]
          ext t
          simp

private lemma iteratedDeriv_sum_smooth (r : ℕ) {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ r (g i)) (t : ℝ) :
    iteratedDeriv r (fun u ↦ ∑ i ∈ s, g i u) t = ∑ i ∈ s, iteratedDeriv r (g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hg_a : ContDiff ℝ r (g a) := hg a (Finset.mem_insert_self a s)
      have hg_s : ContDiff ℝ r (fun u ↦ ∑ i ∈ s, g i u) :=
        ContDiff.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hfun : (fun u ↦ ∑ i ∈ insert a s, g i u) =
          fun u ↦ g a u + ∑ i ∈ s, g i u := by
        ext u
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha, ← ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
        ← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
      exact iteratedDerivWithin_add (hf := hg_a.contDiffWithinAt) (hg := hg_s.contDiffWithinAt)
        (Set.mem_univ t) uniqueDiffOn_univ

private lemma iteratedDeriv_const_mul_smooth (r : ℕ) (c : ℝ) {g : ℝ → ℝ} (t : ℝ) :
    iteratedDeriv r (fun u ↦ c * g u) t = c * iteratedDeriv r g t :=
  iteratedDeriv_const_mul_field c g

/-- Exact jet matching $(\mathcal{J}_n(f, z))^{(r)}(z) = f^{(r)}(z)$ for all $r \le n$. -/
theorem iteratedDeriv_jetTaylorPoly_eval_self {r n : ℕ} (hrn : r ≤ n) (f : ℝ → ℝ) (z : ℝ) :
    iteratedDeriv r (jetTaylorPoly n f z) z = iteratedDeriv r f z := by
  have heq : jetTaylorPoly n f z = fun u ↦
      ∑ d ∈ Finset.range (n + 1),
        iteratedDeriv d f z * ((u - z) ^ d / (d.factorial : ℝ)) := by
    ext u
    rw [jetTaylorPoly_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [heq, iteratedDeriv_sum_smooth r (Finset.range (n + 1))
    (fun d u ↦ iteratedDeriv d f z * ((u - z) ^ d / (d.factorial : ℝ)))
    (fun d _ ↦ contDiff_const.mul (((contDiff_id.sub contDiff_const).pow d).div_const _))]
  have hterm : ∀ d ∈ Finset.range (n + 1),
      iteratedDeriv r (fun u ↦ iteratedDeriv d f z * ((u - z) ^ d / (d.factorial : ℝ))) z =
        if d = r then iteratedDeriv r f z else 0 := by
    intro d _
    rw [iteratedDeriv_const_mul_smooth, iteratedDeriv_shifted_div_factorial]
    by_cases hdr : d = r
    · subst hdr
      simp
    · by_cases hrd : r ≤ d
      · have hpos : d - r ≠ 0 := by omega
        simp [hdr, hrd, zero_pow hpos]
      · simp [hdr, hrd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hrn), ↓reduceIte]

/-- Exact $k$-th derivative of $\mathcal{J}_{k + 1}(f, z)$:
$(\mathcal{J}_{k + 1}(f, z))^{(k)}(t) = f^{(k)}(z) + f^{(k + 1)}(z)(t - z)$. -/
theorem iteratedDeriv_jetTaylorPoly_succ (k : ℕ) (f : ℝ → ℝ) (z t : ℝ) :
    iteratedDeriv k (jetTaylorPoly (k + 1) f z) t =
      iteratedDeriv k f z + iteratedDeriv (k + 1) f z * (t - z) := by
  have heq : jetTaylorPoly (k + 1) f z = fun u ↦
      ∑ d ∈ Finset.range (k + 2),
        iteratedDeriv d f z * ((u - z) ^ d / (d.factorial : ℝ)) := by
    ext u
    rw [jetTaylorPoly_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [heq, iteratedDeriv_sum_smooth k (Finset.range (k + 2))
    (fun d u ↦ iteratedDeriv d f z * ((u - z) ^ d / (d.factorial : ℝ)))
    (fun d _ ↦ contDiff_const.mul (((contDiff_id.sub contDiff_const).pow d).div_const _))]
  rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ d ∈ Finset.range k,
      iteratedDeriv k (fun u ↦ iteratedDeriv d f z * ((u - z) ^ d / (d.factorial : ℝ))) t = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdk : ¬ k ≤ d := Nat.not_le_of_gt (Finset.mem_range.mp hd)
    rw [iteratedDeriv_const_mul_smooth, iteratedDeriv_shifted_div_factorial]
    simp only [hdk, ↓reduceIte, mul_zero]
  rw [hlow, zero_add, iteratedDeriv_const_mul_smooth, iteratedDeriv_const_mul_smooth,
    iteratedDeriv_shifted_div_factorial, iteratedDeriv_shifted_div_factorial]
  simp only [le_rfl, Nat.le_succ k, ↓reduceIte]
  simp

/-! ### Forward Differences of Shifted Monomials and Bernstein Jet Error -/

/-- Pointwise additivity of iterated forward differences on $\mathbb{R}$. -/
theorem fwdDiff_iter_add_apply (k : ℕ) (δ : ℝ) (f g : ℝ → ℝ) (y : ℝ) :
    ((fwdDiff δ)^[k] (fun t ↦ f t + g t)) y = ((fwdDiff δ)^[k] f) y + ((fwdDiff δ)^[k] g) y := by
  have hfg : (fun t ↦ f t + g t) = f + g := rfl
  rw [hfg, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [smul_add]

private lemma fwdDiff_iter_const_mul (k : ℕ) (δ c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    ((fwdDiff δ)^[k] (fun t ↦ c * f t)) y = c * ((fwdDiff δ)^[k] f) y := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- Pointwise subtraction linearity of iterated forward differences on $\mathbb{R}$. -/
theorem fwdDiff_iter_sub_apply (k : ℕ) (δ : ℝ) (f g : ℝ → ℝ) (y : ℝ) :
    ((fwdDiff δ)^[k] (fun t ↦ f t - g t)) y = ((fwdDiff δ)^[k] f) y - ((fwdDiff δ)^[k] g) y := by
  have hsub : (fun t ↦ f t - g t) = fun t ↦ f t + (-1 : ℝ) * g t := by
    ext t
    ring
  rw [hsub, fwdDiff_iter_add_apply, fwdDiff_iter_const_mul]
  ring

private lemma fwdDiff_iter_sum {ι : Type*} (k : ℕ) (δ : ℝ) (s : Finset ι) (g : ι → ℝ → ℝ)
    (y : ℝ) :
    ((fwdDiff δ)^[k] (fun t ↦ ∑ i ∈ s, g i t)) y = ∑ i ∈ s, ((fwdDiff δ)^[k] (g i)) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [fwdDiff_iter_eq_sum_shift]
      simp
  | @insert a s ha ih =>
      have hfun : (fun t ↦ ∑ i ∈ insert a s, g i t) = fun t ↦ g a t + ∑ i ∈ s, g i t := by
        ext t
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha, fwdDiff_iter_add_apply, ih]

private lemma fwdDiff_iter_sub_pow_eq_zero {k d : ℕ} (hdk : d < k) (z δ y : ℝ) :
    ((fwdDiff δ)^[k] (fun t ↦ (t - z) ^ d)) y = 0 := by
  induction k generalizing d y with
  | zero => omega
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((fwdDiff δ)^[k] (fun t ↦ (t - z) ^ d)) (y + δ) -
          ((fwdDiff δ)^[k] (fun t ↦ (t - z) ^ d)) y = 0
      by_cases hdk' : d < k
      · rw [ih hdk' (y + δ), ih hdk' y, sub_self]
      · have hdk_eq : d = k := by omega
        subst hdk_eq
        clear hdk
        have hstep : (fun t : ℝ ↦ ((t + δ) - z) ^ d - (t - z) ^ d) =
            fun t : ℝ ↦ ∑ i ∈ Finset.range d,
              ((d.choose i : ℝ) * δ ^ (d - i)) * (t - z) ^ i := by
          ext t
          have hbin : ((t - z) + δ) ^ d =
              ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * (t - z) ^ i * δ ^ (d - i) := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          have hrew : (t + δ) - z = (t - z) + δ := by ring
          rw [hrew, hbin, Finset.sum_range_succ]
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
          have hsum_eq2 : ∑ i ∈ Finset.range d, (d.choose i : ℝ) * (t - z) ^ i * δ ^ (d - i) =
              ∑ i ∈ Finset.range d, ((d.choose i : ℝ) * δ ^ (d - i)) * (t - z) ^ i :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_eq2]
          ring
        have h1 : ((fwdDiff δ)^[d] (fun t ↦ (t - z) ^ d)) (y + δ) -
            ((fwdDiff δ)^[d] (fun t ↦ (t - z) ^ d)) y =
            ((fwdDiff δ)^[d] (fun t ↦ ((t + δ) - z) ^ d - (t - z) ^ d)) y := by
          rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, ← mul_sub]
          congr 2
          ring
        rw [h1, hstep, fwdDiff_iter_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [fwdDiff_iter_const_mul, ih (Finset.mem_range.mp hi) y, mul_zero]

private lemma fwdDiff_iter_sub_pow_self (k : ℕ) (z δ y : ℝ) :
    ((fwdDiff δ)^[k] (fun t ↦ (t - z) ^ k)) y = (k.factorial : ℝ) * δ ^ k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
      have h1 : ((fwdDiff δ)^[k + 1] (fun t ↦ (t - z) ^ (k + 1))) y =
          ((fwdDiff δ)^[k] (fun t ↦ ((t + δ) - z) ^ (k + 1) - (t - z) ^ (k + 1))) y :=
        congrFun (Function.iterate_succ_apply (fwdDiff δ) k _) y
      have hbin : (fun t : ℝ ↦ ((t + δ) - z) ^ (k + 1) - (t - z) ^ (k + 1)) =
          fun t : ℝ ↦ (((k + 1 : ℕ) : ℝ) * δ) * (t - z) ^ k +
            ∑ i ∈ Finset.range k,
              (((k + 1).choose i : ℝ) * δ ^ (k + 1 - i)) * (t - z) ^ i := by
        ext t
        have heq : (t + δ) - z = (t - z) + δ := by ring
        rw [heq, add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]
        have hsum_eq :
            ∑ x ∈ Finset.range k, (t - z) ^ x * δ ^ (k + 1 - x) * ↑((k + 1).choose x) =
              ∑ i ∈ Finset.range k,
                (((k + 1).choose i : ℝ) * δ ^ (k + 1 - i)) * (t - z) ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsum_eq]
        ring
      rw [h1, hbin, fwdDiff_iter_add_apply, fwdDiff_iter_const_mul, ih y, fwdDiff_iter_sum]
      have hlow : ∑ i ∈ Finset.range k,
          ((fwdDiff δ)^[k] (fun t ↦ (((k + 1).choose i : ℝ) * δ ^ (k + 1 - i)) *
            (t - z) ^ i)) y = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [fwdDiff_iter_const_mul, fwdDiff_iter_sub_pow_eq_zero (Finset.mem_range.mp hi),
          mul_zero]
      rw [hlow, add_zero, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

private lemma fwdDiff_iter_sub_pow_succ (k : ℕ) (z δ y : ℝ) :
    ((fwdDiff δ)^[k] (fun t ↦ (t - z) ^ (k + 1))) y =
      ((k + 1).factorial : ℝ) * (y - z) * δ ^ k +
        δ ^ (k + 1) * ((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 := by
  have hshift : (fun t : ℝ ↦ (t - z) ^ (k + 1)) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (k + 2),
        (((k + 1).choose i : ℝ) * (y - z) ^ (k + 1 - i)) * (t - y) ^ i := by
    ext t
    have heq : t - z = (t - y) + (y - z) := by ring
    rw [heq, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hshift, fwdDiff_iter_sum, show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have hlow : ∑ i ∈ Finset.range k,
      ((fwdDiff δ)^[k] (fun t ↦ (((k + 1).choose i : ℝ) * (y - z) ^ (k + 1 - i)) *
        (t - y) ^ i)) y = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [fwdDiff_iter_const_mul, fwdDiff_iter_sub_pow_eq_zero (Finset.mem_range.mp hi), mul_zero]
  rw [hlow, zero_add, fwdDiff_iter_const_mul, fwdDiff_iter_sub_pow_self]
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one,
    Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
  have hfac : ((k + 1 : ℕ) : ℝ) * (y - z) * ((k.factorial : ℝ) * δ ^ k) =
      ((k + 1).factorial : ℝ) * (y - z) * δ ^ k := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring
  rw [hfac]
  congr 1
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, zero_add, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    add_sub_cancel_left, mul_pow]
  ring

/-- Exact rescaled $k$-th forward difference of $\mathcal{J}_{k + 1}(f, z)$ with step $1 / m$. -/
theorem fwdDiff_iter_jetTaylorPoly {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (f : ℝ → ℝ) (z y : ℝ) :
    (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorPoly (k + 1) f z)) y =
      iteratedDeriv k f z +
        iteratedDeriv (k + 1) f z *
          ((y - z) +
            (((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 / ((k + 1).factorial : ℝ)) /
              (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hP_eq : jetTaylorPoly (k + 1) f z = fun t ↦ ∑ d ∈ Finset.range (k + 2),
      (iteratedDeriv d f z / (d.factorial : ℝ)) * (t - z) ^ d :=
    funext (jetTaylorPoly_def (k + 1) f z)
  rw [hP_eq, fwdDiff_iter_sum, show k + 2 = (k + 1) + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ d ∈ Finset.range k,
      ((fwdDiff (1 / (m : ℝ)))^[k]
        (fun t ↦ (iteratedDeriv d f z / (d.factorial : ℝ)) * (t - z) ^ d)) y = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [fwdDiff_iter_const_mul, fwdDiff_iter_sub_pow_eq_zero (Finset.mem_range.mp hd), mul_zero]
  rw [hlow, zero_add, fwdDiff_iter_const_mul, fwdDiff_iter_const_mul,
    fwdDiff_iter_sub_pow_self, fwdDiff_iter_sub_pow_succ, pow_succ (1 / (m : ℝ)) k, one_div_pow]
  have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hfac_k1 : ((k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (k + 1)).ne'
  field_simp [hfac_k, hfac_k1, hm_pos.ne', (pow_pos hm_pos k).ne']

/-- Global weighted $(I - B_m)^{(k)}$ error bound on $[0, 1]$ for the degree-$(k + 1)$ jet Taylor
polynomial $\mathcal{J}_{k + 1}(f, z)$ whenever $k \ge 1$, $m \ge k + 1$, $z \in (0, 1)$, and
$\varphi_{0, 1}(x) \le \varphi_{0, 1}(z)$. -/
theorem pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_jetTaylorPoly_le (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, k + 1 ≤ m → ∀ {f : ℝ → ℝ},
      InDitzianTotikSobolev 0 1 (k + 2) f → ∀ {z x : ℝ}, z ∈ Set.Ioo (0 : ℝ) 1 →
      x ∈ Set.Icc (0 : ℝ) 1 → ditzianTotikWeight 0 1 x ≤ ditzianTotikWeight 0 1 z →
        ditzianTotikWeight 0 1 x ^ k *
            |iteratedDeriv k (bernsteinRemainder m (jetTaylorPoly (k + 1) f z)) x| ≤
          C / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  obtain ⟨C₀, hC₀_pos, hmono_k⟩ := inDitzianTotikSobolev_mono hk (by omega : k ≤ k + 2)
  obtain ⟨C₁, hC₁_pos, hsucc_k⟩ := pow_weight_mul_abs_iteratedDeriv_succ_le k hk
  let γ : ℝ := ((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 / ((k + 1).factorial : ℝ)
  let C : ℝ := 1 + (k : ℝ) ^ 2 * C₀ + ((k : ℝ) ^ 2 + |γ| + (k : ℝ)) * C₁
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun {m} hkm {f} hf {z x} hz hx hwt_xz ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hkm_le : k ≤ m := by omega
  have hmk1 : 1 ≤ m - k := by omega
  let P : ℝ → ℝ := jetTaylorPoly (k + 1) f z
  have hrem_deriv : iteratedDeriv k (bernsteinRemainder m P) x =
      iteratedDeriv k P x - iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m P) x := by
    rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
    exact iteratedDerivWithin_sub
      (hf := (contDiff_jetTaylorPoly (k + 1) f z).contDiffWithinAt)
      (hg := (contDiff_intervalBernsteinApprox_unit m P).contDiffWithinAt)
      (Set.mem_univ x) uniqueDiffOn_univ
  have hBP : iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m P) x =
      fallingFactorialRatio m k *
        (iteratedDeriv k f z +
          iteratedDeriv (k + 1) f z * ((x - z) + (γ - (k : ℝ) * x) / (m : ℝ))) := by
    rw [iteratedDeriv_intervalBernsteinApprox_unit_of_le hkm_le]
    have hterm : ∀ j ∈ Finset.range (m - k + 1),
        ((fwdDiff (1 / (m : ℝ)))^[k] P) ((j : ℝ) / (m : ℝ)) =
          (1 / (m : ℝ)) ^ k *
            (iteratedDeriv k f z +
              iteratedDeriv (k + 1) f z * (((j : ℝ) / (m : ℝ) - z) + γ / (m : ℝ))) := by
      intro j _
      have hfj := fwdDiff_iter_jetTaylorPoly hm1 k f z ((j : ℝ) / (m : ℝ))
      dsimp only [P, γ] at hfj ⊢
      rw [one_div_pow, ← hfj]
      field_simp [(pow_pos hm_pos k).ne']
    have hsum1 : ∑ j ∈ Finset.range (m - k + 1), (bernsteinPolynomial ℝ (m - k) j).eval x = 1 := by
      rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
    have hsum_j : ∑ j ∈ Finset.range (m - k + 1),
          ((j : ℝ) / (m : ℝ)) * (bernsteinPolynomial ℝ (m - k) j).eval x =
        x - (k : ℝ) * x / (m : ℝ) := by
      have hm1_mom := bernsteinCentralMoment_one hmk1 x
      rw [bernsteinCentralMoment_def] at hm1_mom
      have hmk_pos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr hmk1
      have hlin : ∑ j ∈ Finset.range (m - k + 1),
            ((j : ℝ) / ((m - k : ℕ) : ℝ)) * (bernsteinPolynomial ℝ (m - k) j).eval x = x := by
        simp_rw [pow_one, sub_mul, Finset.sum_sub_distrib] at hm1_mom
        rw [← Finset.mul_sum, hsum1, mul_one] at hm1_mom
        linarith
      have hscale : ∀ j : ℕ, (j : ℝ) / (m : ℝ) =
          (((m - k : ℕ) : ℝ) / (m : ℝ)) * ((j : ℝ) / ((m - k : ℕ) : ℝ)) := fun j ↦ by
        field_simp [hm_pos.ne', hmk_pos.ne']
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hscale j, mul_assoc], ← Finset.mul_sum, hlin,
        Nat.cast_sub hkm_le]
      field_simp [hm_pos.ne']
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj]]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    have hinner : ∑ j ∈ Finset.range (m - k + 1),
          (iteratedDeriv k f z +
            iteratedDeriv (k + 1) f z * ((j : ℝ) / (m : ℝ) - z + γ / (m : ℝ))) *
            (bernsteinPolynomial ℝ (m - k) j).eval x =
        iteratedDeriv k f z +
          iteratedDeriv (k + 1) f z * ((x - z) + (γ - (k : ℝ) * x) / (m : ℝ)) := by
      have hexp : ∀ j : ℕ,
          (iteratedDeriv k f z +
              iteratedDeriv (k + 1) f z * ((j : ℝ) / (m : ℝ) - z + γ / (m : ℝ))) *
            (bernsteinPolynomial ℝ (m - k) j).eval x =
          (iteratedDeriv k f z + iteratedDeriv (k + 1) f z * (-z + γ / (m : ℝ))) *
              (bernsteinPolynomial ℝ (m - k) j).eval x +
            iteratedDeriv (k + 1) f z *
              (((j : ℝ) / (m : ℝ)) * (bernsteinPolynomial ℝ (m - k) j).eval x) := fun j ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum_j]
      field_simp [hm_pos.ne']
      ring
    rw [hinner, fallingFactorialRatio_def, one_div_pow]
    ring
  rw [hrem_deriv, iteratedDeriv_jetTaylorPoly_succ, hBP]
  have halg : iteratedDeriv k f z + iteratedDeriv (k + 1) f z * (x - z) -
        fallingFactorialRatio m k *
          (iteratedDeriv k f z +
            iteratedDeriv (k + 1) f z * ((x - z) + (γ - (k : ℝ) * x) / (m : ℝ))) =
      (1 - fallingFactorialRatio m k) * iteratedDeriv k f z +
        ((1 - fallingFactorialRatio m k) * (x - z) -
          fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))) *
            iteratedDeriv (k + 1) f z := by ring
  rw [halg]
  have hfk_z : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k f z| ≤
      C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    obtain ⟨hfk_in, hfk_norm⟩ := hmono_k hf
    have hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1) := by
      have hf' := hf
      rw [inDitzianTotikSobolev_def] at hf'
      have hcd1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo 0 1) := hf'.2.2.1
      exact hcd1.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hsemi := pow_weight_mul_abs_iteratedDeriv_le_seminorm hfk_in hf_cd hz
    have hsemi_le : ditzianTotikSeminorm 0 1 k f ≤ ditzianTotikSobolevNorm 0 1 k f := by
      rw [ditzianTotikSobolevNorm_def]
      linarith [intervalSupNorm_nonneg 0 1 f]
    calc ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k f z|
        ≤ ditzianTotikWeight 0 1 z ^ k * |iteratedDeriv k f z| :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (ditzianTotikWeight_nonneg 0 1 x) hwt_xz k) (abs_nonneg _)
      _ ≤ C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
          (hsemi.trans hsemi_le).trans hfk_norm
  have hfk1_z : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f z| ≤
      C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ditzianTotikWeight_nonneg 0 1 x) hwt_xz k) (abs_nonneg _)).trans
      (hsucc_k hf z hz)
  have hρ_nn : 0 ≤ fallingFactorialRatio m k := fallingFactorialRatio_nonneg m k
  have hρ_le : fallingFactorialRatio m k ≤ 1 := fallingFactorialRatio_le_one hm1 k
  have h1ρ_nn : 0 ≤ 1 - fallingFactorialRatio m k := sub_nonneg.mpr hρ_le
  have h1ρ_le : 1 - fallingFactorialRatio m k ≤ (k : ℝ) ^ 2 / (m : ℝ) :=
    one_sub_fallingFactorialRatio_le hm1 k
  have hxz_abs : |x - z| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
  have hγx_abs : |γ - (k : ℝ) * x| ≤ |γ| + (k : ℝ) := by
    have hkx : |(k : ℝ) * x| ≤ (k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) hx.2
    linarith [abs_sub γ ((k : ℝ) * x)]
  have hcoef2 : |(1 - fallingFactorialRatio m k) * (x - z) -
        fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))| ≤
      ((k : ℝ) ^ 2 + |γ| + (k : ℝ)) / (m : ℝ) := by
    have hp1 : |(1 - fallingFactorialRatio m k) * (x - z)| ≤ (k : ℝ) ^ 2 / (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg h1ρ_nn]
      exact (mul_le_of_le_one_right h1ρ_nn hxz_abs).trans h1ρ_le
    have hp2 : |fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))| ≤
        (|γ| + (k : ℝ)) / (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg hρ_nn, abs_div, abs_of_pos hm_pos]
      exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hm_pos.le) hρ_le).trans
        (div_le_div_of_nonneg_right hγx_abs hm_pos.le)
    calc |(1 - fallingFactorialRatio m k) * (x - z) -
            fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))|
        ≤ |(1 - fallingFactorialRatio m k) * (x - z)| +
            |fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))| := abs_sub _ _
      _ ≤ (k : ℝ) ^ 2 / (m : ℝ) + (|γ| + (k : ℝ)) / (m : ℝ) := add_le_add hp1 hp2
      _ = ((k : ℝ) ^ 2 + |γ| + (k : ℝ)) / (m : ℝ) := by ring
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  calc ditzianTotikWeight 0 1 x ^ k *
          |(1 - fallingFactorialRatio m k) * iteratedDeriv k f z +
            ((1 - fallingFactorialRatio m k) * (x - z) -
              fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))) *
                iteratedDeriv (k + 1) f z|
      ≤ (1 - fallingFactorialRatio m k) *
            (ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k f z|) +
          |(1 - fallingFactorialRatio m k) * (x - z) -
              fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))| *
            (ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f z|) := by
        have htri := abs_add_le ((1 - fallingFactorialRatio m k) * iteratedDeriv k f z)
          (((1 - fallingFactorialRatio m k) * (x - z) -
            fallingFactorialRatio m k * ((γ - (k : ℝ) * x) / (m : ℝ))) *
              iteratedDeriv (k + 1) f z)
        rw [abs_mul, abs_of_nonneg h1ρ_nn, abs_mul] at htri
        have hmul := mul_le_mul_of_nonneg_left htri
          (pow_nonneg (ditzianTotikWeight_nonneg 0 1 x) k)
        linarith
    _ ≤ ((k : ℝ) ^ 2 / (m : ℝ)) * (C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f) +
          (((k : ℝ) ^ 2 + |γ| + (k : ℝ)) / (m : ℝ)) *
            (C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f) :=
        add_le_add
          (mul_le_mul h1ρ_le hfk_z
            (mul_nonneg (pow_nonneg (ditzianTotikWeight_nonneg 0 1 x) k) (abs_nonneg _))
            (div_nonneg (sq_nonneg _) hm_pos.le))
          (mul_le_mul hcoef2 hfk1_z
            (mul_nonneg (pow_nonneg (ditzianTotikWeight_nonneg 0 1 x) k) (abs_nonneg _))
            (div_nonneg (by positivity) hm_pos.le))
    _ ≤ C / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        have hpos_m : 0 ≤ 1 / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
          mul_nonneg (div_nonneg zero_le_one hm_pos.le) hnorm_nn
        dsimp only [C]
        have heq : ((k : ℝ) ^ 2 / (m : ℝ)) * (C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f) +
              (((k : ℝ) ^ 2 + |γ| + (k : ℝ)) / (m : ℝ)) *
                (C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f) +
              1 / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f =
            (1 + (k : ℝ) ^ 2 * C₀ + ((k : ℝ) ^ 2 + |γ| + (k : ℝ)) * C₁) / (m : ℝ) *
              ditzianTotikSobolevNorm 0 1 (k + 2) f := by
          field_simp [hm_pos.ne']
          ring
        linarith

/-! ### Pointwise and Left-Interval Jet Remainder Bounds -/

/-- Linearity of `iteratedDeriv` for $f - g$ at interior points $y \in (0, 1)$ when $f$ is $C^r$ on
$(0, 1)$ and $g$ is $C^r$ on $\mathbb{R}$. -/
theorem iteratedDeriv_sub_on_Ioo {r : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Ioo 0 1)) (hg : ContDiff ℝ r g) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv r (fun t ↦ f t - g t) y = iteratedDeriv r f y - iteratedDeriv r g y := by
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hy,
    ← iteratedDerivWithin_of_isOpen isOpen_Ioo hy,
    ← iteratedDerivWithin_of_isOpen isOpen_Ioo hy]
  exact iteratedDerivWithin_sub (hf := hf.contDiffWithinAt hy)
    (hg := hg.contDiffWithinAt) hy isOpen_Ioo.uniqueDiffOn

/-- Pointwise $k$-th derivative bound on $(0, 1)$ for $f - \mathcal{J}_{k + 1}(f, z)$ when
$f \in W_{k + 2}([0, 1])$. -/
theorem abs_iteratedDeriv_sub_jetTaylorPoly_le {k : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) {z y : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |iteratedDeriv k (fun t ↦ f t - jetTaylorPoly (k + 1) f z t) y| ≤
      ditzianTotikSeminorm 0 1 (k + 2) f * ((y - z) ^ 2 / (z * (1 - z))) *
        (1 / ditzianTotikWeight 0 1 z ^ k + 1 / ditzianTotikWeight 0 1 y ^ k) := by
  have hf_orig := hf
  rw [inDitzianTotikSobolev_def] at hf
  rcases hf with ⟨_, _, hf_cd, _⟩
  have hf_cdk1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo 0 1) := hf_cd
  have hf_cdk : ContDiffOn ℝ k f (Set.Ioo 0 1) :=
    hf_cdk1.of_le (Nat.cast_le.mpr (Nat.le_succ k))
  rw [iteratedDeriv_sub_on_Ioo hf_cdk (contDiff_jetTaylorPoly (k + 1) f z) hy,
    iteratedDeriv_jetTaylorPoly_succ]
  have hrew : iteratedDeriv k f y - (iteratedDeriv k f z + iteratedDeriv (k + 1) f z * (y - z)) =
      iteratedDeriv k f y - iteratedDeriv k f z - deriv (iteratedDeriv k f) z * (y - z) := by
    rw [iteratedDeriv_succ]
    ring
  rw [hrew]
  have hF_cd1 : ContDiffOn ℝ 1 (iteratedDeriv k f) (Set.Ioo 0 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨?_, by simp, ?_⟩
    · have hdw := hf_cdk1.differentiableOn_iteratedDerivWithin
        (Nat.cast_lt.mpr (Nat.lt_succ_self k)) isOpen_Ioo.uniqueDiffOn
      intro t ht
      have hda := (hdw t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
      have hev : iteratedDeriv k f =ᶠ[𝓝 t] iteratedDerivWithin k f (Set.Ioo 0 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
    · rw [← iteratedDeriv_succ, contDiffOn_zero]
      exact (hf_cdk1.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
        fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm
  have hψ_cont : ContinuousOn (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ (k + 2)) (Set.Ioo 0 1) := by
    refine continuousOn_const.div ?_ fun s hs ↦
      pow_ne_zero _ (ditzianTotikWeight_pos_of_mem_Ioo hs).ne'
    exact (((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).sqrt.pow (k + 2)).continuousOn
  have hmaj := abs_sub_deriv_le_taylorIntegralRem hz hy hF_cd1 hψ_cont
    (fun s _ ↦ div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) _))
    fun t ht ↦ by
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        Set.Icc_subset_Ioo (lt_min hz.1 hy.1) (max_lt hz.2 hy.2) ht
      have hinc := abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev hf_orig hz ht_oo
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      rw [hsub1, iteratedDeriv_succ] at hinc
      exact hinc
  have hrem := taylorIntegralRem_inv_weight_pow_succ_le k hz hy
  calc |iteratedDeriv k f y - iteratedDeriv k f z - deriv (iteratedDeriv k f) z * (y - z)|
      ≤ ditzianTotikSeminorm 0 1 (k + 2) f *
          taylorIntegralRem (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ (k + 2)) z y := hmaj
    _ ≤ ditzianTotikSeminorm 0 1 (k + 2) f *
          ((y - z) ^ 2 / (z * (1 - z)) *
            (1 / ditzianTotikWeight 0 1 z ^ k + 1 / ditzianTotikWeight 0 1 y ^ k)) :=
        mul_le_mul_of_nonneg_left hrem (ditzianTotikSeminorm_nonneg 0 1 (k + 2) f)
    _ = ditzianTotikSeminorm 0 1 (k + 2) f * ((y - z) ^ 2 / (z * (1 - z))) *
          (1 / ditzianTotikWeight 0 1 z ^ k + 1 / ditzianTotikWeight 0 1 y ^ k) := by ring

private lemma integral_rpow_half_sub_nat_le {m : ℕ} (hm : 2 ≤ m) {y z : ℝ} (hy : 0 < y)
    (hyz : y ≤ z) :
    ∫ s in y..z, s ^ ((1 : ℝ) / 2 - (m : ℝ)) ≤ 2 * y ^ ((1 : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) := by
  let p : ℝ := (1 : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)
  have hp_neg : p < 0 := by
    dsimp only [p]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith
  let F : ℝ → ℝ := fun s ↦ (1 / p) * s ^ p
  have hF_deriv : ∀ s ∈ Set.uIcc y z, HasDerivAt F (s ^ ((1 : ℝ) / 2 - (m : ℝ))) s := by
    intro s hs
    rw [Set.uIcc_of_le hyz] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hy hs.1
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs_pos.ne')).const_mul (1 / p)
    refine hd.congr_deriv ?_
    have hexp : p - 1 = (1 : ℝ) / 2 - (m : ℝ) := by
      dsimp only [p]
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      ring
    rw [hexp]
    field_simp [hp_neg.ne]
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2 - (m : ℝ))) volume y z := by
    refine ContinuousOn.intervalIntegrable_of_Icc hyz fun s hs ↦ ?_
    exact (Real.continuousAt_rpow_const s _
      (Or.inl (lt_of_lt_of_le hy hs.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp only [F]
  have hneg_p : (1 / 2 : ℝ) ≤ -p := by
    dsimp only [p]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith
  have hcoef_le : -(1 / p) ≤ 2 := by
    have hd := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hneg_p
    rw [div_neg] at hd
    linarith [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  have hfz_nonpos : (1 / p) * z ^ p ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (one_div_neg.mpr hp_neg).le
      (Real.rpow_nonneg (hy.le.trans hyz) p)
  have hfy_le : -(1 / p) * y ^ p ≤ 2 * y ^ p :=
    mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hy.le p)
  linarith

private lemma iter_bound_sub_jetTaylorPoly_gt_one {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ} {B z : ℝ}
    (hB : 0 ≤ B) (hz1 : z < 1) (hh_cd : ContDiffOn ℝ k h (Set.Ioo 0 1))
    (hh_zero : ∀ r ≤ k, iteratedDeriv r h z = 0)
    (hh_top : ∀ y ∈ Set.Ioc (0 : ℝ) z, |iteratedDeriv k h y| ≤ B * y ^ ((1 : ℝ) / 2 - (k : ℝ))) :
    ∀ j ≤ k - 1, ∀ y ∈ Set.Ioc (0 : ℝ) z,
      |iteratedDeriv (k - j) h y| ≤ (2 : ℝ) ^ j * B * y ^ ((1 : ℝ) / 2 - ((k - j : ℕ) : ℝ)) := by
  intro j hj
  induction j with
  | zero =>
      intro y hy
      simpa using hh_top y hy
  | succ j ih =>
      intro y hy
      have hj' : j ≤ k - 1 := Nat.le_of_succ_le hj
      let m : ℕ := k - j
      have hm2 : 2 ≤ m := by omega
      have hsub_eq : k - (j + 1) = m - 1 := by omega
      rw [hsub_eq]
      have hm_le : m ≤ k := Nat.sub_le k j
      have hm1_lt : m - 1 < k := by omega
      have hderiv_on : ∀ s ∈ Set.uIcc y z,
          HasDerivAt (iteratedDeriv (m - 1) h) (iteratedDeriv m h s) s := by
        intro s hs
        rw [Set.uIcc_of_le hy.2] at hs
        have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le hy.1 hs.1, lt_of_le_of_lt hs.2 hz1⟩
        have hdw := ((hh_cd.differentiableOn_iteratedDerivWithin
          (Nat.cast_lt.mpr hm1_lt) isOpen_Ioo.uniqueDiffOn) s hs_oo).differentiableAt
          (isOpen_Ioo.mem_nhds hs_oo)
        have hev : iteratedDeriv (m - 1) h =ᶠ[𝓝 s]
            iteratedDerivWithin (m - 1) h (Set.Ioo 0 1) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs_oo] with u hu
          exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
        have hd := (hdw.congr_of_eventuallyEq hev).hasDerivAt
        rwa [← iteratedDeriv_succ, show m - 1 + 1 = m by omega] at hd
      have hhm_cont : ContinuousOn (iteratedDeriv m h) (Set.Icc y z) := by
        have hw := (hh_cd.of_le (Nat.cast_le.mpr hm_le)).continuousOn_iteratedDerivWithin
          le_rfl isOpen_Ioo.uniqueDiffOn
        have h_oo : ContinuousOn (iteratedDeriv m h) (Set.Ioo 0 1) :=
          hw.congr fun u hu ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
        exact h_oo.mono (Set.Icc_subset_Ioo hy.1 hz1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
        (hhm_cont.intervalIntegrable_of_Icc hy.2)
      rw [hh_zero (m - 1) (by omega), zero_sub] at hftc
      have heq_int : iteratedDeriv (m - 1) h y = -∫ s in y..z, iteratedDeriv m h s := by linarith
      rw [heq_int, abs_neg, ← Real.norm_eq_abs]
      have hrhs_c : ContinuousOn
          (fun s : ℝ ↦ (2 : ℝ) ^ j * B * s ^ ((1 : ℝ) / 2 - (m : ℝ))) (Set.Icc y z) := by
        refine continuousOn_const.mul fun s hs ↦ ?_
        exact (Real.continuousAt_rpow_const s _
          (Or.inl (lt_of_lt_of_le hy.1 hs.1).ne')).continuousWithinAt
      have hmaj : ‖∫ s in y..z, iteratedDeriv m h s‖ ≤
          ∫ s in y..z, (2 : ℝ) ^ j * B * s ^ ((1 : ℝ) / 2 - (m : ℝ)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hy.2 ?_
          (hrhs_c.intervalIntegrable_of_Icc hy.2)
        filter_upwards with s hs
        rw [Real.norm_eq_abs]
        exact ih hj' s ⟨lt_of_lt_of_le hy.1 hs.1.le, hs.2⟩
      calc ‖∫ s in y..z, iteratedDeriv m h s‖
          ≤ ∫ s in y..z, (2 : ℝ) ^ j * B * s ^ ((1 : ℝ) / 2 - (m : ℝ)) := hmaj
        _ = ((2 : ℝ) ^ j * B) * ∫ s in y..z, s ^ ((1 : ℝ) / 2 - (m : ℝ)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((2 : ℝ) ^ j * B) * (2 * y ^ ((1 : ℝ) / 2 - ((m - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (integral_rpow_half_sub_nat_le hm2 hy.1 hy.2)
              (mul_nonneg (by positivity) hB)
        _ = (2 : ℝ) ^ (j + 1) * B * y ^ ((1 : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) := by
            rw [pow_succ']
            ring

/-- Left-interval Taylor jet remainder bound: for $k \ge 1$, $f \in W_{k + 2}([0, 1])$,
$z \in (0, 1 / 2]$, and $y \in [0, z]$,
$|f(y) - \mathcal{J}_{k + 1}(f, z)(y)| \le 4^{k + 1} |f|_{W_{k + 2}([0, 1])} z^{k / 2 + 1}$. -/
theorem abs_sub_jetTaylorPoly_le_on_Icc {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) {z y : ℝ}
    (hz : z ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hy : y ∈ Set.Icc (0 : ℝ) z) :
    |f y - jetTaylorPoly (k + 1) f z y| ≤
      (4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f * z ^ ((k : ℝ) / 2 + 1) := by
  let h : ℝ → ℝ := fun t ↦ f t - jetTaylorPoly (k + 1) f z t
  let B : ℝ := 4 * (2 : ℝ) ^ k * ditzianTotikSeminorm 0 1 (k + 2) f * z ^ (((k : ℝ) + 1) / 2)
  have hz_oo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (ditzianTotikSeminorm_nonneg 0 1 (k + 2) f))
      (Real.rpow_nonneg hz.1.le _)
  have hf_orig := hf
  rw [inDitzianTotikSobolev_def] at hf
  rcases hf with ⟨_, hf_cont, hf_cd, _⟩
  have hf_cdk1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo 0 1) := hf_cd
  have hh_cd : ContDiffOn ℝ k h (Set.Ioo 0 1) :=
    (hf_cdk1.of_le (Nat.cast_le.mpr (Nat.le_succ k))).sub
      (contDiff_jetTaylorPoly (k + 1) f z).contDiffOn
  have hh_zero : ∀ r ≤ k, iteratedDeriv r h z = 0 := fun r hr ↦ by
    rw [iteratedDeriv_sub_on_Ioo (hf_cdk1.of_le (Nat.cast_le.mpr (by omega : r ≤ k + 1)))
      (contDiff_jetTaylorPoly (k + 1) f z) hz_oo,
      iteratedDeriv_jetTaylorPoly_eval_self (by omega : r ≤ k + 1), sub_self]
  have hh_top : ∀ u ∈ Set.Ioc (0 : ℝ) z,
      |iteratedDeriv k h u| ≤ B * u ^ ((1 : ℝ) / 2 - (k : ℝ)) := by
    intro u hu
    have hu_oo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, lt_of_le_of_lt hu.2 hz_oo.2⟩
    have hpt := abs_iteratedDeriv_sub_jetTaylorPoly_le hf_orig hz_oo hu_oo
    have hquad_le : (u - z) ^ 2 / (z * (1 - z)) ≤ 2 * z := by
      have hz_den : 0 < z * (1 - z) := mul_pos hz.1 (by linarith [hz.2])
      rw [div_le_iff₀ hz_den]
      have h1 : (u - z) ^ 2 ≤ z ^ 2 := by nlinarith [hu.1, hu.2]
      have h2 : z ^ 2 ≤ 2 * z * (z * (1 - z)) := by
        have h3 : (1 : ℝ) ≤ 2 * (1 - z) := by linarith [hz.2]
        calc z ^ 2 = z ^ 2 * 1 := (mul_one _).symm
          _ ≤ z ^ 2 * (2 * (1 - z)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg z)
          _ = 2 * z * (z * (1 - z)) := by ring
      exact h1.trans h2
    have hwt_uz : ditzianTotikWeight 0 1 u ≤ ditzianTotikWeight 0 1 z := by
      rw [ditzianTotikWeight_def, ditzianTotikWeight_def, sub_zero, sub_zero]
      refine Real.sqrt_le_sqrt ?_
      have hdiff : z * (1 - z) - u * (1 - u) = (z - u) * (1 - z - u) := by ring
      nlinarith [hu.2, hz.2]
    have hinv_u : 1 / ditzianTotikWeight 0 1 z ^ k + 1 / ditzianTotikWeight 0 1 u ^ k ≤
        2 * (2 : ℝ) ^ k * u ^ (-(k : ℝ) / 2) := by
      have h1 : 1 / ditzianTotikWeight 0 1 z ^ k ≤ 1 / ditzianTotikWeight 0 1 u ^ k :=
        one_div_le_one_div_of_le (pow_pos (ditzianTotikWeight_pos_of_mem_Ioo hu_oo) k)
          (pow_le_pow_left₀ (ditzianTotikWeight_nonneg 0 1 u) hwt_uz k)
      have hwu : Real.sqrt (u / 2) ≤ ditzianTotikWeight 0 1 u := by
        rw [ditzianTotikWeight_def, sub_zero]
        exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2, hz.2])
      have h2 : 1 / ditzianTotikWeight 0 1 u ^ k ≤ (2 : ℝ) ^ k * u ^ (-(k : ℝ) / 2) := by
        have hp : 1 / ditzianTotikWeight 0 1 u ^ k ≤ 1 / (Real.sqrt (u / 2)) ^ k :=
          one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.mpr (by linarith [hu.1])) k)
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) hwu k)
        refine hp.trans ?_
        have hsr : (Real.sqrt (u / 2)) ^ k = u ^ ((k : ℝ) / 2) / (Real.sqrt 2) ^ k := by
          rw [Real.sqrt_div hu.1.le, div_pow, Real.sqrt_eq_rpow u,
            ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)), ← Real.rpow_mul hu.1.le]
          congr 2
          ring
        rw [hsr, one_div_div, div_eq_mul_inv, ← Real.rpow_neg hu.1.le, neg_div]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg 2)
            (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩) k)
          (Real.rpow_nonneg hu.1.le _)
      linarith
    have hpow_dom : z * u ^ (-(k : ℝ) / 2) ≤
        z ^ (((k : ℝ) + 1) / 2) * u ^ ((1 : ℝ) / 2 - (k : ℝ)) := by
      have hk1 : (0 : ℝ) ≤ ((k : ℝ) - 1) / 2 := by
        have h1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
        linarith
      have hu_split : u ^ (-(k : ℝ) / 2) =
          u ^ (((k : ℝ) - 1) / 2) * u ^ ((1 : ℝ) / 2 - (k : ℝ)) := by
        rw [← Real.rpow_add hu.1]
        congr 1
        ring
      have hz_split : z * z ^ (((k : ℝ) - 1) / 2) = z ^ (((k : ℝ) + 1) / 2) := by
        have hadd : (1 : ℝ) + ((k : ℝ) - 1) / 2 = ((k : ℝ) + 1) / 2 := by ring
        rw [← hadd, Real.rpow_add hz.1, Real.rpow_one]
      rw [hu_split, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.1.le hu.2 hk1) hz.1.le)
        (Real.rpow_nonneg hu.1.le _)).trans_eq ?_
      rw [hz_split]
    calc |iteratedDeriv k h u|
        ≤ ditzianTotikSeminorm 0 1 (k + 2) f * (2 * z) *
            (2 * (2 : ℝ) ^ k * u ^ (-(k : ℝ) / 2)) := by
          refine hpt.trans ?_
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hquad_le (ditzianTotikSeminorm_nonneg 0 1 (k + 2) f))
            hinv_u
            (add_nonneg (div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 z) k))
              (div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 u) k)))
            (mul_nonneg (ditzianTotikSeminorm_nonneg 0 1 (k + 2) f)
              (mul_nonneg zero_le_two hz.1.le))
      _ = 4 * (2 : ℝ) ^ k * ditzianTotikSeminorm 0 1 (k + 2) f *
            (z * u ^ (-(k : ℝ) / 2)) := by ring
      _ ≤ 4 * (2 : ℝ) ^ k * ditzianTotikSeminorm 0 1 (k + 2) f *
            (z ^ (((k : ℝ) + 1) / 2) * u ^ ((1 : ℝ) / 2 - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_dom
            (mul_nonneg (by positivity) (ditzianTotikSeminorm_nonneg 0 1 (k + 2) f))
      _ = B * u ^ ((1 : ℝ) / 2 - (k : ℝ)) := by
          dsimp only [B]
          ring
  have h1_bound : ∀ u ∈ Set.Ioc (0 : ℝ) z,
      |deriv h u| ≤ (2 : ℝ) ^ (k - 1) * B * u ^ (-(1 / 2 : ℝ)) := by
    intro u hu
    have hstep := iter_bound_sub_jetTaylorPoly_gt_one hk hB_nn hz_oo.2 hh_cd hh_zero hh_top
      (k - 1) le_rfl u hu
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hk1, iteratedDeriv_one] at hstep
    have hexp : (1 : ℝ) / 2 - ((1 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rwa [hexp] at hstep
  have hIoc_bound : ∀ u ∈ Set.Ioc (0 : ℝ) z,
      |h u| ≤ (4 : ℝ) ^ k * ditzianTotikSeminorm 0 1 (k + 2) f * 4 * z ^ ((k : ℝ) / 2 + 1) := by
    intro u hu
    have hderiv_on : ∀ s ∈ Set.uIcc u z, HasDerivAt h (deriv h s) s := by
      intro s hs
      rw [Set.uIcc_of_le hu.2] at hs
      have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hu.1 hs.1, lt_of_le_of_lt hs.2 hz_oo.2⟩
      exact (((hh_cd.of_le (Nat.one_le_cast.mpr hk)).differentiableOn one_ne_zero s
        hs_oo).differentiableAt (isOpen_Ioo.mem_nhds hs_oo)).hasDerivAt
    have hdh_cont : ContinuousOn (deriv h) (Set.Icc u z) := by
      have hw := (hh_cd.of_le (Nat.one_le_cast.mpr hk)).continuousOn_iteratedDerivWithin
        le_rfl isOpen_Ioo.uniqueDiffOn
      have h_oo : ContinuousOn (deriv h) (Set.Ioo 0 1) :=
        hw.congr fun s hs ↦ by rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hs, iteratedDeriv_one]
      exact h_oo.mono (Set.Icc_subset_Ioo hu.1 hz_oo.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
      (hdh_cont.intervalIntegrable_of_Icc hu.2)
    have hhz0 : h z = 0 := by simpa using hh_zero 0 (Nat.zero_le k)
    rw [hhz0, zero_sub] at hftc
    have heq_int : h u = -∫ s in u..z, deriv h s := by linarith
    rw [heq_int, abs_neg, ← Real.norm_eq_abs]
    have hrhs_c : ContinuousOn
        (fun s : ℝ ↦ (2 : ℝ) ^ (k - 1) * B * s ^ (-(1 / 2 : ℝ))) (Set.Icc u z) :=
      continuousOn_const.mul fun s hs ↦
        (Real.continuousAt_rpow_const s _
          (Or.inl (lt_of_lt_of_le hu.1 hs.1).ne')).continuousWithinAt
    have hmaj : ‖∫ s in u..z, deriv h s‖ ≤
        ∫ s in u..z, (2 : ℝ) ^ (k - 1) * B * s ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hu.2 ?_
        (hrhs_c.intervalIntegrable_of_Icc hu.2)
      filter_upwards with s hs
      rw [Real.norm_eq_abs]
      exact h1_bound s ⟨lt_of_lt_of_le hu.1 hs.1.le, hs.2⟩
    have hint_sqrt : ∫ s in u..z, s ^ (-(1 / 2 : ℝ)) ≤ 2 * z ^ (1 / 2 : ℝ) := by
      let F : ℝ → ℝ := fun s ↦ 2 * s ^ (1 / 2 : ℝ)
      have hFd : ∀ s ∈ Set.uIcc u z, HasDerivAt F (s ^ (-(1 / 2 : ℝ))) s := by
        intro s hs
        rw [Set.uIcc_of_le hu.2] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le hu.1 hs.1
        have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs_pos.ne')).const_mul 2
        refine hd.congr_deriv ?_
        have he : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [he]
        ring
      have hFi : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume u z :=
        ContinuousOn.intervalIntegrable_of_Icc hu.2 fun s hs ↦
          (Real.continuousAt_rpow_const s _
            (Or.inl (lt_of_lt_of_le hu.1 hs.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hFi]
      dsimp only [F]
      linarith [Real.rpow_nonneg hu.1.le (1 / 2 : ℝ)]
    have hpow2 : (2 : ℝ) ^ (k - 1) * 2 * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
      have hk_split : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      rw [hk_split, ← mul_pow]
      norm_num
    have hz_comb : z ^ (((k : ℝ) + 1) / 2) * z ^ (1 / 2 : ℝ) = z ^ ((k : ℝ) / 2 + 1) := by
      rw [← Real.rpow_add hz.1]
      congr 1
      ring
    calc ‖∫ s in u..z, deriv h s‖
        ≤ ((2 : ℝ) ^ (k - 1) * B) * ∫ s in u..z, s ^ (-(1 / 2 : ℝ)) :=
          hmaj.trans_eq (intervalIntegral.integral_const_mul _ _)
      _ ≤ ((2 : ℝ) ^ (k - 1) * B) * (2 * z ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_sqrt (mul_nonneg (by positivity) hB_nn)
      _ = ((2 : ℝ) ^ (k - 1) * 2 * (2 : ℝ) ^ k) * 4 * ditzianTotikSeminorm 0 1 (k + 2) f *
            (z ^ (((k : ℝ) + 1) / 2) * z ^ (1 / 2 : ℝ)) := by
          dsimp only [B]
          ring
      _ = (4 : ℝ) ^ k * ditzianTotikSeminorm 0 1 (k + 2) f * 4 * z ^ ((k : ℝ) / 2 + 1) := by
          rw [hpow2, hz_comb]
          ring
  have htarget_eq : (4 : ℝ) ^ k * ditzianTotikSeminorm 0 1 (k + 2) f * 4 *
        z ^ ((k : ℝ) / 2 + 1) =
      (4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f * z ^ ((k : ℝ) / 2 + 1) := by
    rw [pow_succ]
    ring
  by_cases hy0 : y = 0
  · subst hy0
    let v : ℕ → ℝ := fun n ↦ z / ((n : ℝ) + 2)
    have hv_ioc : ∀ n : ℕ, v n ∈ Set.Ioc (0 : ℝ) z := fun n ↦ by
      dsimp only [v]
      have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos hz.1 (by positivity), div_le_self hz.1.le hn2⟩
    have hv_tend : Tendsto v atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (z / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      dsimp only [v]
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hz.1 hn2_pos), div_lt_iff₀ hn2_pos]
      have h1 : z < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    have hh_cont : ContinuousOn (fun t ↦ |h t|) (Set.Icc 0 1) :=
      (hf_cont.sub (contDiff_jetTaylorPoly (m := 0) (k + 1) f z).continuous.continuousOn).abs
    have hv_within : Tendsto v atTop (𝓝[Set.Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv_tend, Eventually.of_forall fun n ↦
        ⟨(hv_ioc n).1.le, (hv_ioc n).2.trans (hz.2.trans (by norm_num))⟩⟩
    have hlim := (hh_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hv_within
    exact (le_of_tendsto hlim (Eventually.of_forall fun n ↦
      hIoc_bound (v n) (hv_ioc n))).trans_eq htarget_eq
  · exact (hIoc_bound y ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩).trans_eq htarget_eq

end Approximation
