module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.Analysis.OrthogonalPolynomials.MarkovCoeff

/-!
# Figiel's Rademacher Projection Inequality on the Boolean Hypercube

Level-$\ell$ and truncated degree-$\le d$ Rademacher projection $L^\infty$ bounds for bounded-degree
functions $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$, proved via the univariate noise
polynomial $P(\rho) = T_\rho f(x)$ and V. A. Markov's individual coefficient inequality
following `[EI22, Section 3]`:

1. **Spectral degree vanishing and noise polynomial representation**: vanishing of $f^{=\ell}$
   above the Walsh–Fourier degree of $f$, level-sum expansion of $f^{\le d}$, and the univariate
   polynomial `BooleanFunction.noisePoly` of degree at most $k$ whose $\ell$-th coefficient is
   $f^{=\ell}(x)$ and whose evaluation at $\rho \in \mathbb{R}$ equals $T_\rho f(x)$.
2. **Noise-operator $L^\infty$ contractivity**: pointwise and uniform sup-norm bounds
   $|T_\rho f(x)| \le \|f\|_\infty$ and $\|T_\rho f\|_\infty \le \|f\|_\infty$ for $|\rho| \le 1$.
3. **Figiel's Rademacher projection inequalities**: sharp Chebyshev-coefficient bounds
   $\|f^{=\ell}\|_\infty \le |\tilde{c}(k, \ell)|\,\|f\|_\infty$ and
   $\|f^{\le d}\|_\infty \le (\sum_{\ell = 0}^d |\tilde{c}(k, \ell)|)\,\|f\|_\infty$, together
   with the factorial bounds $k^\ell / \ell!$ and the $e\,k^d\,\|f\|_\infty$ upper bound when
   $d \le k$.
4. **Non-vacuity and sharpness witnesses**: exact attainment at $(k, \ell) = (1, 1)$ on
   `Fin 2 → Bool`, strict $L^\infty$ amplification $|H^{=1}(0)| = 11 / 9 > 1 \ge \|H\|_\infty$
   for a degree-$3$ Chebyshev witness on `Fin 6 → Bool`, and quantified refutation of
   `norm_fourierLevelProj_le` without the degree bound.

## Main declarations

- `BooleanFunction.HasFourierDegreeLE.fourierLevelProj_eq_zero`,
  `BooleanFunction.fourierLevelProj_eq_zero_of_card_lt`,
  `BooleanFunction.fourierTruncProj_eq_sum_fourierLevelProj`.
- `BooleanFunction.noisePoly`, `BooleanFunction.noisePoly_def`,
  `BooleanFunction.degree_noisePoly_le`, `BooleanFunction.coeff_noisePoly`,
  `BooleanFunction.eval_noisePoly`, `BooleanFunction.HasFourierDegreeLE.eval_noisePoly`.
- `BooleanFunction.abs_noiseOp_le_norm`, `BooleanFunction.norm_noiseOp_le`.
- `BooleanFunction.HasFourierDegreeLE.abs_fourierLevelProj_le`,
  `BooleanFunction.HasFourierDegreeLE.norm_fourierLevelProj_le`,
  `BooleanFunction.HasFourierDegreeLE.norm_fourierLevelProj_le_factorial`,
  `BooleanFunction.norm_fourierTruncProj_le_sum`,
  `BooleanFunction.HasFourierDegreeLE.norm_fourierTruncProj_le`,
  `BooleanFunction.HasFourierDegreeLE.norm_fourierTruncProj_le_sum_factorial`,
  `BooleanFunction.sum_pow_div_factorial_le_exp_mul`,
  `BooleanFunction.HasFourierDegreeLE.norm_fourierTruncProj_le_exp_mul`.
- `BooleanFunction.exists_figielProjection_attainment_fin_two`,
  `BooleanFunction.exists_strict_amplification_fourierLevelProj_fin_six`,
  `BooleanFunction.exists_hasFourierDegreeLE_three_not_norm_fourierLevelProj_le_two`,
  `BooleanFunction.not_forall_norm_fourierLevelProj_le_without_degree`,
  `BooleanFunction.not_forall_sum_pow_div_factorial_le_exp_mul_without_le`.

## References

* Alexandros Eskenazis, Haonan Zhang, *Approximation of polynomials from Walsh tail spaces*,
  arXiv:2311.09021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction Polynomial
open CommunicationComplexity (boolSign_false boolSign_not boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Spectral Degree Vanishing and Noise Polynomial Representation -/

section NoisePolynomial

variable {ι : Type*} [Fintype ι]

/-- If $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ has Walsh–Fourier degree at most $k$, then
every homogeneous level projection $f^{=l}$ with $k < l$ vanishes identically. -/
theorem HasFourierDegreeLE.fourierLevelProj_eq_zero {k l : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE k f) (hl : k < l) : fourierLevelProj l f = 0 := by
  ext x
  rw [fourierLevelProj_def, Pi.zero_apply]
  exact Finset.sum_eq_zero fun S hS ↦ by
    rw [hf S ((Finset.mem_powersetCard.mp hS).2 ▸ hl), zero_mul]

/-- Above the ambient dimension $|\iota|$, every homogeneous level projection $f^{=l}$ vanishes
identically. -/
theorem fourierLevelProj_eq_zero_of_card_lt {l : ℕ} (hl : Fintype.card ι < l) (f : Ω[ι] → ℝ) :
    fourierLevelProj l f = 0 := by
  ext x
  rw [fourierLevelProj_def, Pi.zero_apply]
  exact Finset.sum_eq_zero fun S hS ↦
    absurd ((Finset.mem_powersetCard.mp hS).2 ▸ S.card_le_univ) (not_le_of_gt hl)

/-- Level decomposition of the degree-$\le d$ truncated Walsh–Fourier projection:
$f^{\le d}(x) = \sum_{l = 0}^d f^{=l}(x)$. -/
theorem fourierTruncProj_eq_sum_fourierLevelProj (d : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fourierTruncProj d f x = ∑ l ∈ Finset.range (d + 1), fourierLevelProj l f x := by
  rw [fourierTruncProj_def, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ι ↦ S.card)
    (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [fourierLevelProj_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hld, h⟩⟩

/-- Univariate noise polynomial $P_{k, f, x}(X) := \sum_{l = 0}^k f^{=l}(x)\,X^l \in \mathbb{R}[X]$,
whose evaluation at $\rho$ reproduces $T_\rho f(x)$ whenever $\deg(f) \le k$. -/
def noisePoly (k : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ[X] :=
  ∑ l ∈ Finset.range (k + 1), Polynomial.C (fourierLevelProj l f x) * Polynomial.X ^ l

/-- Definitional unfolding of `BooleanFunction.noisePoly`. -/
lemma noisePoly_def (k : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    noisePoly k f x =
      ∑ l ∈ Finset.range (k + 1), Polynomial.C (fourierLevelProj l f x) * Polynomial.X ^ l :=
  rfl

/-- Degree bound `(noisePoly k f x).degree ≤ k`. -/
theorem degree_noisePoly_le (k : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    (noisePoly k f x).degree ≤ k := by
  rw [noisePoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun l hl ↦ ?_)
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_
  exact_mod_cast hlk

/-- Coefficient formula for `BooleanFunction.noisePoly`:
`(noisePoly k f x).coeff l = if l ≤ k then fourierLevelProj l f x else 0`. -/
@[simp, grind =]
theorem coeff_noisePoly (k l : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    (noisePoly k f x).coeff l = if l ≤ k then fourierLevelProj l f x else 0 := by
  rw [noisePoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hlk
  · rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hlk)) hnot)]
    simp
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [show l ≠ j from fun h ↦ hlk (h ▸ hjk)]

/-- Pointwise evaluation formula for `BooleanFunction.noisePoly`:
`(noisePoly k f x).eval ρ = ∑ l ∈ Finset.range (k + 1), ρ ^ l * fourierLevelProj l f x`. -/
@[simp, grind =]
theorem eval_noisePoly (k : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) (ρ : ℝ) :
    (noisePoly k f x).eval ρ =
      ∑ l ∈ Finset.range (k + 1), ρ ^ l * fourierLevelProj l f x := by
  rw [noisePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_comm]

/-- Polynomial representation of the noise operator for functions of bounded Walsh–Fourier degree:
if `HasFourierDegreeLE k f`, then `(noisePoly k f x).eval ρ = noiseOp ρ f x` for all
$\rho \in \mathbb{R}$. -/
theorem HasFourierDegreeLE.eval_noisePoly {k : ℕ} {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE k f)
    (x : Ω[ι]) (ρ : ℝ) :
    (noisePoly k f x).eval ρ = BooleanFunction.noiseOp ρ f x := by
  rw [BooleanFunction.eval_noisePoly, BooleanFunction.noiseOp_eq_sum_fourierLevelProj]
  let N : ℕ := max k (Fintype.card ι) + 1
  have h1 : (∑ l ∈ Finset.range (k + 1), ρ ^ l * fourierLevelProj l f x) =
      ∑ l ∈ Finset.range N, ρ ^ l * fourierLevelProj l f x :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left k _))) fun l _ hnot ↦ by
      rw [hf.fourierLevelProj_eq_zero (by simp only [Finset.mem_range] at hnot; omega),
        Pi.zero_apply, mul_zero]
  have h2 : (∑ l ∈ Finset.range (Fintype.card ι + 1), ρ ^ l * fourierLevelProj l f x) =
      ∑ l ∈ Finset.range N, ρ ^ l * fourierLevelProj l f x :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right k _))) fun l _ hnot ↦ by
      rw [fourierLevelProj_eq_zero_of_card_lt (by simp only [Finset.mem_range] at hnot; omega) f,
        Pi.zero_apply, mul_zero]
  exact h1.trans h2.symm

end NoisePolynomial

/-! ### Noise-Operator $L^\infty$ Contractivity -/

section NoiseLInfContractivity

variable {ι : Type*} [Fintype ι]

/-- Pointwise $L^\infty$ bound for the noise operator: for $|\rho| \le 1$,
$|T_\rho f(x)| \le \|f\|_\infty$. -/
theorem abs_noiseOp_le_norm {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    |noiseOp ρ f x| ≤ ‖f‖ := by
  rw [noiseOp_eq_sum_noiseKernel]
  calc |∑ y : Ω[ι], noiseKernel ρ x y * f y|
      ≤ ∑ y : Ω[ι], |noiseKernel ρ x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Ω[ι], noiseKernel ρ x y * |f y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y : Ω[ι], noiseKernel ρ x y * ‖f‖ := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (noiseKernel_nonneg hρ x y)
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm f y
    _ = ‖f‖ := by rw [← Finset.sum_mul, sum_noiseKernel_right, one_mul]

/-- **$L^\infty$ contractivity of the noise operator**: for $|\rho| \le 1$,
$\|T_\rho f\|_\infty \le \|f\|_\infty$. -/
theorem norm_noiseOp_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : Ω[ι] → ℝ) :
    ‖noiseOp ρ f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_noiseOp_le_norm hρ f x

end NoiseLInfContractivity

/-! ### Figiel's Rademacher Projection Inequalities -/

section FigielProjection

variable {ι : Type*} [Fintype ι]

/-- **Pointwise Figiel Rademacher projection inequality**: if $f$ has Walsh–Fourier degree at
most $k$, then for every $l \in \mathbb{N}$ and $x \in \{0, 1\}^\iota$,
$|f^{=l}(x)| \le |\tilde{c}(k, l)|\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.abs_fourierLevelProj_le {k : ℕ} (l : ℕ) {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE k f) (x : Ω[ι]) :
    |fourierLevelProj l f x| ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff k l| * ‖f‖ := by
  by_cases hlk : l ≤ k
  · have hcoeff : (noisePoly k f x).coeff l = fourierLevelProj l f x := by
      simp [hlk]
    have hPbnd : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, |(noisePoly k f x).eval ρ| ≤ ‖f‖ := fun ρ hρ ↦ by
      rw [hf.eval_noisePoly x ρ]
      exact abs_noiseOp_le_norm (abs_le.mpr (Set.mem_Icc.mp hρ)) f x
    rw [← hcoeff]
    exact Polynomial.Chebyshev.abs_coeff_le_chebyshevTildeCoeff hlk (degree_noisePoly_le k f x)
      (norm_nonneg f) hPbnd
  · have hlt : k < l := Nat.lt_of_not_ge hlk
    rw [hf.fourierLevelProj_eq_zero hlt, Pi.zero_apply, abs_zero]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg f)

/-- **Figiel's Rademacher projection inequality** for a single homogeneous level: if $f$ has
Walsh–Fourier degree at most $k$, then for every $l \in \mathbb{N}$,
$\|f^{=l}\|_\infty \le |\tilde{c}(k, l)|\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.norm_fourierLevelProj_le {k : ℕ} (l : ℕ) {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE k f) :
    ‖fourierLevelProj l f‖ ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff k l| * ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg f))).mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using hf.abs_fourierLevelProj_le l x

/-- **Factorial form of Figiel's level-$l$ projection bound**: if $f$ has Walsh–Fourier degree at
most $k$, then $\|f^{=l}\|_\infty \le \frac{k^l}{l!}\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.norm_fourierLevelProj_le_factorial {k : ℕ} (l : ℕ) {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE k f) :
    ‖fourierLevelProj l f‖ ≤ ((k : ℝ) ^ l / (l.factorial : ℝ)) * ‖f‖ :=
  (hf.norm_fourierLevelProj_le l).trans
    (mul_le_mul_of_nonneg_right (Polynomial.Chebyshev.abs_chebyshevTildeCoeff_le k l)
      (norm_nonneg f))

/-- Triangle bound for the truncated degree-$\le d$ projection:
$\|f^{\le d}\|_\infty \le \sum_{l = 0}^d \|f^{=l}\|_\infty$. -/
theorem norm_fourierTruncProj_le_sum (d : ℕ) (f : Ω[ι] → ℝ) :
    ‖fourierTruncProj d f‖ ≤ ∑ l ∈ Finset.range (d + 1), ‖fourierLevelProj l f‖ := by
  have hsum : fourierTruncProj d f = ∑ l ∈ Finset.range (d + 1), fourierLevelProj l f :=
    funext fun x ↦ (fourierTruncProj_eq_sum_fourierLevelProj d f x).trans
      (Finset.sum_apply x (Finset.range (d + 1)) fun l ↦ fourierLevelProj l f).symm
  rw [hsum]
  exact norm_sum_le _ _

/-- **Figiel's truncated Rademacher projection inequality**: if $f$ has Walsh–Fourier degree at
most $k$, then for every $d \in \mathbb{N}$,
$\|f^{\le d}\|_\infty \le \bigl(\sum_{l = 0}^d |\tilde{c}(k, l)|\bigr)\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.norm_fourierTruncProj_le {k : ℕ} (d : ℕ) {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE k f) :
    ‖fourierTruncProj d f‖ ≤
      (∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l|) * ‖f‖ := by
  calc ‖fourierTruncProj d f‖
      ≤ ∑ l ∈ Finset.range (d + 1), ‖fourierLevelProj l f‖ := norm_fourierTruncProj_le_sum d f
    _ ≤ ∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l| * ‖f‖ :=
        Finset.sum_le_sum fun l _ ↦ hf.norm_fourierLevelProj_le l
    _ = (∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l|) * ‖f‖ :=
        (Finset.sum_mul _ _ _).symm

/-- **Factorial form of Figiel's truncated projection bound**: if $f$ has Walsh–Fourier degree at
most $k$, then
$\|f^{\le d}\|_\infty \le \bigl(\sum_{l = 0}^d \frac{k^l}{l!}\bigr)\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.norm_fourierTruncProj_le_sum_factorial {k : ℕ} (d : ℕ) {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE k f) :
    ‖fourierTruncProj d f‖ ≤
      (∑ l ∈ Finset.range (d + 1), (k : ℝ) ^ l / (l.factorial : ℝ)) * ‖f‖ :=
  (hf.norm_fourierTruncProj_le d).trans
    (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun l _ ↦ Polynomial.Chebyshev.abs_chebyshevTildeCoeff_le k l)
      (norm_nonneg f))

end FigielProjection

section ExpFactorialBound

/-- Partial exponential–factorial bound: whenever $d \le k$,
$\sum_{l = 0}^d \frac{k^l}{l!} \le e\,k^d$. -/
theorem sum_pow_div_factorial_le_exp_mul {k d : ℕ} (hdk : d ≤ k) :
    ∑ l ∈ Finset.range (d + 1), (k : ℝ) ^ l / (l.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) ^ d := by
  have hpow : ∀ l ∈ Finset.range (d + 1), (k : ℝ) ^ l ≤ (k : ℝ) ^ d := fun l hl ↦ by
    have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 : d = 0 := Nat.le_zero.mp hdk
      have hl0 : l = 0 := Nat.le_zero.mp (hld.trans h0.le)
      subst h0 hl0
      exact le_rfl
    · exact pow_le_pow_right₀ (by exact_mod_cast hk_pos) hld
  calc ∑ l ∈ Finset.range (d + 1), (k : ℝ) ^ l / (l.factorial : ℝ)
      ≤ ∑ l ∈ Finset.range (d + 1), (k : ℝ) ^ d / (l.factorial : ℝ) :=
        Finset.sum_le_sum fun l hl ↦ div_le_div_of_nonneg_right (hpow l hl) (by positivity)
    _ = (∑ l ∈ Finset.range (d + 1), (1 : ℝ) ^ l / (l.factorial : ℝ)) * (k : ℝ) ^ d := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, one_div, inv_mul_eq_div]
    _ ≤ Real.exp 1 * (k : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg zero_le_one (d + 1)) (by positivity)

/-- **Exponential Figiel truncated projection bound**: if $d \le k$ and $f$ has Walsh–Fourier
degree at most $k$, then $\|f^{\le d}\|_\infty \le e\,k^d\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.norm_fourierTruncProj_le_exp_mul {ι : Type*} [Fintype ι] {k d : ℕ}
    (hdk : d ≤ k) {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE k f) :
    ‖fourierTruncProj d f‖ ≤ Real.exp 1 * (k : ℝ) ^ d * ‖f‖ :=
  (hf.norm_fourierTruncProj_le_sum_factorial d).trans
    (mul_le_mul_of_nonneg_right (sum_pow_div_factorial_le_exp_mul hdk) (norm_nonneg f))

end ExpFactorialBound

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype Ω[ι]) (f : Ω[ι] → ℝ) :
    @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₁ _)) f =
      @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₂ _))
        f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂
  rfl

private lemma hasFourierDegreeLE_sum {ι α : Type*} [Fintype ι] {d : ℕ}
    (s : Finset α) (g : α → Ω[ι] → ℝ) (hg : ∀ a ∈ s, HasFourierDegreeLE d (g a)) :
    HasFourierDegreeLE d (fun x ↦ ∑ a ∈ s, g a x) := fun S hS ↦ by
  rw [fourierCoeff_sum]
  exact Finset.sum_eq_zero fun a ha ↦ hg a ha S hS

private lemma fourierLevelProj_one_eq {ι : Type*} [Fintype ι] (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fourierLevelProj 1 f x = ∑ i : ι, fourierCoeff f {i} * σ (x i) := by
  classical
  rw [fourierLevelProj_def, Finset.powersetCard_one, Finset.sum_map]
  simp

private lemma fourierCoeff_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (f : Ω[ι'] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x : Ω[ι] ↦ f (x ∘ e)) S = fourierCoeff f (S.map e.symm.toEmbedding) := by
  let eΩ : Ω[ι] ≃ Ω[ι'] :=
    ⟨fun x ↦ x ∘ e, fun y ↦ y ∘ e.symm, fun x ↦ funext fun i ↦ by simp,
      fun y ↦ funext fun j ↦ by simp⟩
  have hcard : Fintype.card ι = Fintype.card ι' := Fintype.card_congr e.symm
  have hwalsh : ∀ x : Ω[ι], walshChar S x = walshChar (S.map e.symm.toEmbedding) (eΩ x) :=
    fun x ↦ by
      rw [walshChar_def, walshChar_def, Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [eΩ]
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, fourierCoeff_def, cubeInner_def,
    cubeExpect_def, hcard]
  congr 1
  calc ∑ x : Ω[ι], f (x ∘ e) * walshChar S x
      = ∑ x : Ω[ι], f (eΩ x) * walshChar (S.map e.symm.toEmbedding) (eΩ x) := by
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hwalsh x]; rfl
    _ = ∑ y : Ω[ι'], f y * walshChar (S.map e.symm.toEmbedding) y :=
        eΩ.sum_comp (fun y ↦ f y * walshChar (S.map e.symm.toEmbedding) y)

private lemma fourierLevelProj_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (l : ℕ) (f : Ω[ι'] → ℝ) (x : Ω[ι]) :
    fourierLevelProj l (fun y : Ω[ι] ↦ f (y ∘ e)) x = fourierLevelProj l f (x ∘ e) := by
  rw [fourierLevelProj_def, fourierLevelProj_def]
  simp_rw [fourierCoeff_comp_equiv e f]
  refine Finset.sum_bij (fun S _ ↦ S.map e.symm.toEmbedding)
    (fun S hS ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simpa using (Finset.mem_powersetCard.mp hS).2⟩)
    (fun S₁ _ S₂ _ h ↦ Finset.map_injective e.symm.toEmbedding h)
    (fun T hT ↦ ⟨T.map e.toEmbedding,
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simpa using (Finset.mem_powersetCard.mp hT).2⟩,
      by ext j; simp⟩)
    (fun S _ ↦ ?_)
  have hwalsh : walshChar S x = walshChar (S.map e.symm.toEmbedding) (x ∘ e) := by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [hwalsh]

private def chebyshevCubeSum (x : Ω[Fin 6]) : ℝ :=
  ∑ i : Fin 6, σ (x i)

private def chebyshevCubeWitness (x : Ω[Fin 6]) : ℝ :=
  (Polynomial.Chebyshev.T ℝ 3).eval (chebyshevCubeSum x / 6)

private lemma chebyshevT_three_eq :
    Polynomial.Chebyshev.T ℝ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
  have h := Polynomial.Chebyshev.T_add_two ℝ 1
  rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl,
    Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one] at h
  rw [h]
  ring

private lemma chebyshevCubeWitness_eq (x : Ω[Fin 6]) :
    chebyshevCubeWitness x =
      4 * (chebyshevCubeSum x / 6) ^ 3 - 3 * (chebyshevCubeSum x / 6) := by
  rw [chebyshevCubeWitness, chebyshevT_three_eq]
  simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X]

private lemma hasFourierDegreeLE_chebyshevCubeWitness :
    HasFourierDegreeLE 3 chebyshevCubeWitness := by
  have hsum : HasFourierDegreeLE 1 chebyshevCubeSum := by
    have hform : chebyshevCubeSum = fun x ↦ ∑ i : Fin 6, walshChar {i} x := by
      ext x
      simp [chebyshevCubeSum, walshChar_singleton]
    rw [hform]
    exact hasFourierDegreeLE_sum Finset.univ _ fun i _ ↦ hasFourierDegreeLE_walshChar (by simp)
  have hs : HasFourierDegreeLE 1 (fun x ↦ chebyshevCubeSum x / 6) := by
    simpa only [div_eq_mul_inv, mul_comm _ (6⁻¹ : ℝ)] using hsum.smul (6⁻¹ : ℝ)
  have hpow3 : HasFourierDegreeLE 3 (fun x ↦ (chebyshevCubeSum x / 6) ^ 3) := by
    simpa only [show ∀ x : Ω[Fin 6], (chebyshevCubeSum x / 6) ^ 3 =
      ((chebyshevCubeSum x / 6) * (chebyshevCubeSum x / 6)) * (chebyshevCubeSum x / 6)
      from fun _ ↦ by ring] using (hs.mul hs).mul hs
  have hfun : chebyshevCubeWitness =
      fun x ↦ 4 * (chebyshevCubeSum x / 6) ^ 3 - 3 * (chebyshevCubeSum x / 6) :=
    funext chebyshevCubeWitness_eq
  rw [hfun]
  exact (hpow3.smul 4).sub ((hs.smul 3).mono (by decide))

private lemma abs_chebyshevCubeWitness_le_one (x : Ω[Fin 6]) :
    |chebyshevCubeWitness x| ≤ 1 := by
  have hsum_abs : |chebyshevCubeSum x| ≤ 6 := by
    calc |∑ i : Fin 6, σ (x i)|
        ≤ ∑ i : Fin 6, |σ (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _ : Fin 6, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by simp
      _ = 6 := by simp
  have ht : |chebyshevCubeSum x / 6| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  rw [chebyshevCubeWitness_eq]
  set t : ℝ := chebyshevCubeSum x / 6
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_nonneg (by linarith : 0 ≤ 1 + t) (sq_nonneg (2 * t - 1))]
  · linarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (sq_nonneg (2 * t + 1))]

private lemma fourierCoeff_chebyshevCubeWitness_singleton (i : Fin 6) :
    fourierCoeff chebyshevCubeWitness {i} = -11 / 54 := by
  let A : Ω[Fin 6] → ℝ := fun x ↦ ∑ j ∈ Finset.univ.erase i, σ (x j)
  have hA_flip : ∀ x : Ω[Fin 6], A (flipCoord i x) = A x := fun x ↦ by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [flipCoord_of_ne x (Finset.ne_of_mem_erase hj)]
  have hodd : ∀ g : Ω[Fin 6] → ℝ, (∀ x, g (flipCoord i x) = g x) →
      cubeExpect (fun x ↦ g x * σ (x i)) = 0 := fun g hg ↦ by
    have hflip := cubeExpect_flipCoord i (fun x ↦ g x * σ (x i))
    simp only [hg, flipCoord_same, boolSign_not, mul_neg, cubeExpect_neg] at hflip
    linarith
  have hA_sq : cubeExpect (fun x ↦ A x ^ 2) = 5 := by
    have haff : (fun x : Ω[Fin 6] ↦ A x ^ 2) =
        fun x ↦ (0 + ∑ j : Fin 6, (if j = i then (0 : ℝ) else 1) * σ (x j)) ^ 2 :=
      funext fun x ↦ by
        dsimp [A]
        rw [zero_add]
        congr 1
        symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [haff, cubeExpect_affine_sq]
    have hsum : (∑ j : Fin 6, (if j = i then (0 : ℝ) else 1) ^ 2) = 5 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_pow two_ne_zero, zero_add]
      have hconst : ∑ j ∈ Finset.univ.erase i, (if j = i then (0 : ℝ) else (1 : ℝ)) ^ 2 =
          ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
      norm_num
    rw [hsum]
    norm_num
  have hsum_split : ∀ x : Ω[Fin 6], chebyshevCubeSum x = σ (x i) + A x := fun x ↦
    (Finset.add_sum_erase Finset.univ (fun j ↦ σ (x j)) (Finset.mem_univ i)).symm
  have hpt : (fun x : Ω[Fin 6] ↦ chebyshevCubeWitness x * walshChar {i} x) =
      fun x ↦ ((4 / 216 : ℝ) * (1 + 3 * A x ^ 2) - 3 / 6) +
        ((4 / 216 : ℝ) * (3 * A x + A x ^ 3) - (3 / 6 : ℝ) * A x) * σ (x i) :=
    funext fun x ↦ by
      rw [walshChar_singleton, chebyshevCubeWitness_eq, hsum_split]
      rcases boolSign_eq_one_or_neg_one (x i) with h | h <;> rw [h] <;> ring
  have hodd_term := hodd (fun x ↦ (4 / 216 : ℝ) * (3 * A x + A x ^ 3) - (3 / 6 : ℝ) * A x)
    (fun x ↦ by simp [hA_flip x])
  rw [fourierCoeff_def, cubeInner_def, hpt, cubeExpect_add, hodd_term, add_zero, cubeExpect_sub,
    cubeExpect_smul, cubeExpect_add, cubeExpect_const, cubeExpect_smul, cubeExpect_const, hA_sq]
  norm_num

private lemma abs_fourierLevelProj_one_chebyshevCubeWitness_false :
    |fourierLevelProj 1 chebyshevCubeWitness (fun _ ↦ false)| = 11 / 9 := by
  rw [fourierLevelProj_one_eq]
  simp_rw [fourierCoeff_chebyshevCubeWitness_singleton, boolSign_false, mul_one,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num

/-- **Attainment witness at `(k, l) = (1, 1)`**: on `Fin 2 → Bool`, `walshChar {0}` has degree
`≤ 1` and norm `1`, and attains exact equality in both `norm_fourierLevelProj_le` and
`norm_fourierLevelProj_le_factorial`. -/
theorem exists_figielProjection_attainment_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, HasFourierDegreeLE 1 f ∧ ‖f‖ = 1 ∧
      ‖fourierLevelProj 1 f‖ = 1 ∧
      ‖fourierLevelProj 1 f‖ = |Polynomial.Chebyshev.chebyshevTildeCoeff 1 1| * ‖f‖ ∧
      ‖fourierLevelProj 1 f‖ = ((1 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ)) * ‖f‖ := by
  let f : Ω[Fin 2] → ℝ := walshChar {0}
  have hdeg : HasFourierDegreeLE 1 f := hasFourierDegreeLE_walshChar (by simp)
  have hnorm_le : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
    simpa only [f, Real.norm_eq_abs, abs_walshChar] using le_rfl
  have hnorm_ge : 1 ≤ ‖f‖ := by
    simpa only [f, Real.norm_eq_abs, abs_walshChar] using norm_le_pi_norm f (fun _ ↦ false)
  have hnorm : ‖f‖ = 1 := le_antisymm hnorm_le hnorm_ge
  have hproj : fourierLevelProj 1 f = f := by
    ext x
    rw [fourierLevelProj_one_eq]
    simp_rw [show ∀ i : Fin 2, fourierCoeff f {i} = if i = 0 then 1 else 0 from fun i ↦ by
      dsimp [f]
      rw [fourierCoeff_walshChar]
      by_cases h : i = 0
      · subst h; simp
      · simp [h, show ({0} : Finset (Fin 2)) ≠ {i} from
          fun heq ↦ h (Finset.singleton_injective heq).symm]]
    simp [f, walshChar_singleton]
  have htilde : |Polynomial.Chebyshev.chebyshevTildeCoeff 1 1| = 1 := by
    rw [Polynomial.Chebyshev.chebyshevTildeCoeff_self 1]
    norm_num
  refine ⟨f, hdeg, hnorm, ?_, ?_, ?_⟩
  · rw [hproj, hnorm]
  · rw [hproj, hnorm, htilde, mul_one]
  · rw [hproj, hnorm]
    norm_num

private lemma norm_chebyshevCubeWitness_le_one : ‖chebyshevCubeWitness‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_chebyshevCubeWitness_le_one x

private lemma eleven_ninths_le_norm_fourierLevelProj_chebyshevCubeWitness :
    (11 / 9 : ℝ) ≤ ‖fourierLevelProj 1 chebyshevCubeWitness‖ := by
  rw [← abs_fourierLevelProj_one_chebyshevCubeWitness_false]
  simpa only [Real.norm_eq_abs] using
    norm_le_pi_norm (fourierLevelProj 1 chebyshevCubeWitness) (fun _ ↦ false)

/-- **Strict degree-3 amplification witness on `Fin 6 → Bool`**: the function
$H(x) = T_3\bigl(\frac{1}{6} \sum_{i = 0}^5 \sigma(x_i)\bigr)$ has Walsh–Fourier degree at most
$3$ and sup-norm $\|H\|_\infty \le 1$, yet $|H^{=1}(0)| = 11 / 9 > 1$, so $\|H^{=1}\|_\infty >
\|H\|_\infty$. -/
theorem exists_strict_amplification_fourierLevelProj_fin_six :
    ∃ H : Ω[Fin 6] → ℝ, HasFourierDegreeLE 3 H ∧ ‖H‖ ≤ 1 ∧
      |fourierLevelProj 1 H (fun _ ↦ false)| = 11 / 9 ∧
      ‖H‖ < ‖fourierLevelProj 1 H‖ := by
  refine ⟨chebyshevCubeWitness, hasFourierDegreeLE_chebyshevCubeWitness,
    norm_chebyshevCubeWitness_le_one, abs_fourierLevelProj_one_chebyshevCubeWitness_false, ?_⟩
  linarith [norm_chebyshevCubeWitness_le_one,
    eleven_ninths_le_norm_fourierLevelProj_chebyshevCubeWitness]

/-- **Degree-hypothesis sharpness witness**: on `Fin 6 → Bool`, the degree-3 Chebyshev function
$H(x) = T_3\bigl(\frac{1}{6} \sum_{i = 0}^5 \sigma(x_i)\bigr)$ has Walsh–Fourier degree at most
$3$ and sup-norm at most $1$, yet violates the degree-$2$ Figiel bound at level $1$. -/
theorem exists_hasFourierDegreeLE_three_not_norm_fourierLevelProj_le_two :
    ∃ H : Ω[Fin 6] → ℝ, HasFourierDegreeLE 3 H ∧ ‖H‖ ≤ 1 ∧
      ¬ ‖fourierLevelProj 1 H‖ ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff 2 1| * ‖H‖ := by
  have htilde : |Polynomial.Chebyshev.chebyshevTildeCoeff 2 1| = 1 := by
    rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd (by decide)]
    simp
  refine ⟨chebyshevCubeWitness, hasFourierDegreeLE_chebyshevCubeWitness,
    norm_chebyshevCubeWitness_le_one, fun hle ↦ ?_⟩
  rw [htilde, one_mul] at hle
  linarith [norm_chebyshevCubeWitness_le_one,
    eleven_ninths_le_norm_fourierLevelProj_chebyshevCubeWitness]

/-- **Quantified sharpness of the degree hypothesis**: `HasFourierDegreeLE k f` cannot be
dropped from `HasFourierDegreeLE.norm_fourierLevelProj_le`. -/
theorem not_forall_norm_fourierLevelProj_le_without_degree :
    ¬ ∀ {ι : Type*} [Fintype ι] (k l : ℕ) (f : Ω[ι] → ℝ),
      ‖fourierLevelProj l f‖ ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff k l| * ‖f‖ := by
  intro h
  let e : Fin 6 ≃ ULift (Fin 6) := Equiv.ulift.symm
  let H' : Ω[ULift (Fin 6)] → ℝ := fun y ↦ chebyshevCubeWitness (y ∘ e)
  have h21 := h (ι := ULift (Fin 6)) 2 1 H'
  have hnorm_H' : ‖H'‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ by
      simpa only [Real.norm_eq_abs, H'] using abs_chebyshevCubeWitness_le_one (y ∘ e)
  have hproj_eq : fourierLevelProj 1 H' (fun _ ↦ false) =
      fourierLevelProj 1 chebyshevCubeWitness (fun _ ↦ false) := by
    simpa only [H', Function.comp_def] using
      fourierLevelProj_comp_equiv e 1 chebyshevCubeWitness (fun _ ↦ false)
  have hproj_ge : (11 / 9 : ℝ) ≤ ‖fourierLevelProj 1 H'‖ := by
    rw [← abs_fourierLevelProj_one_chebyshevCubeWitness_false, ← hproj_eq]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fourierLevelProj 1 H') (fun _ ↦ false)
  have htilde : |Polynomial.Chebyshev.chebyshevTildeCoeff 2 1| = 1 := by
    rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd (by decide)]
    simp
  rw [htilde, one_mul] at h21
  rw [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype H',
    norm_eq_of_fintype instFintypeBoolCube Pi.instFintype (fourierLevelProj 1 H')] at h21
  linarith

/-- **Sharpness of `d ≤ k` in `sum_pow_div_factorial_le_exp_mul`**: at `k = 0, d = 1`,
the left-hand side equals `1` whereas `Real.exp 1 * (0 : ℝ) ^ 1 = 0`. -/
theorem not_forall_sum_pow_div_factorial_le_exp_mul_without_le :
    ¬ ∀ k d : ℕ,
      ∑ l ∈ Finset.range (d + 1), (k : ℝ) ^ l / (l.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) ^ d := by
  intro h
  have h01 := h 0 1
  simp [Finset.sum_range_succ] at h01
  norm_num at h01

end Witnesses

end BooleanFunction
