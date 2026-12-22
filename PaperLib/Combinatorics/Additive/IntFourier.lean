module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.Convolution

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Discrete Fourier Analysis on $\mathbb{Z}$, Additive Energies, and Integer Bohr Sets

This module develops standard Lean axioms Fourier-analytic, energy, and Bohr-set infrastructure for
finitely
supported functions $f : \mathbb{Z} \to \mathbb{C}$ (and $\mathbb{R}$) with frequencies in
$[0, 1) \simeq \mathbb{R}/\mathbb{Z}$:

1. **Periodicity and exponential orthogonality (`CircleMethod`)**: unit-period dilation invariance
   `CircleMethod.integral_periodic_int_mul`, basic exponential orthogonality
   `CircleMethod.integral_stdExp_int_mul`, discrete Fourier polynomials `CircleMethod.fourierSum`,
   supremum norms `CircleMethod.fourierSupNorm`, exact `Finset.Icc 1 N` sup-norm evaluation,
   Parseval's identity, fourth-moment energy identity/bound, and multilinear equation orthogonality.
2. **Weighted convolution, energy, and $L^2$-to-indicator extraction (`Finset`)**: weighted
   convolution `Finset.addConvFn`, weighted additive energy `Finset.addEnergyFn` (bridging to
   `Finset.addEnergy` and satisfying the Minkowski $L^4$ triangle inequality), linear equation sums
   `Finset.linEqProdSum`, `Finset.linEqWeightedSum`, `Finset.linEqSolCount`, multifold Hölder bounds
   on $[0, 1]$, and Cauchy–Schwarz heavy-level subset extraction.
3. **Integer Bohr sets and maximal well-spaced spectra (`Int`, `CircleMethod`)**: symmetric integer
   Bohr sets `Int.bohrFinset`, pigeonhole cardinality lower bounds, and finite-grid maximal
   well-spaced spectrum extraction `CircleMethod.exists_wellSpacedModOne_cover_Ico` matching
   `LargeSieve.IsWellSpacedModOne`.

## Main declarations

* `CircleMethod.integral_stdExp_int_mul`, `CircleMethod.integral_periodic_int_mul`: exponential
  orthogonality and nonzero integer dilation invariance for $1$-periodic integrals.
* `CircleMethod.fourierSum`, `CircleMethod.fourierSupNorm`,
  `CircleMethod.fourierSupNorm_indicator_Icc_one`: finite Fourier sums and suprema on $\mathbb{Z}$.
* `Finset.addConvFn`, `Finset.addEnergyFn`, `Finset.linEqProdSum`, `Finset.linEqWeightedSum`,
  `Finset.linEqSolCount`: weighted convolution, additive energy, and linear equation counts.
* `CircleMethod.integral_norm_fourierSum_sq`,
  `CircleMethod.integral_norm_fourierSum_pow_four_ofReal`,
  `CircleMethod.integral_norm_fourierSum_pow_four_le`, `CircleMethod.integral_prod_fourierSum`,
  `Finset.rpow_quarter_addEnergyFn_add_le`: Parseval, fourth-moment energy, Minkowski inequality,
  and multilinear orthogonality.
* `CircleMethod.integral_prod_le_prod_rpow_card`, `CircleMethod.integral_three_prod_le_fourth`:
  elementary multifold Hölder inequalities on $[0, 1]$.
* `Finset.exists_subset_card_ge_of_sum_ge_sum_sq_le`: heavy-level $L^2$-to-indicator extraction.
* `Int.bohrFinset`, `Int.card_bohrFinset_ge_pigeonhole`,
  `CircleMethod.exists_wellSpacedModOne_cover_Ico`: integer Bohr sets, pigeonhole bounds, and
  well-spaced spectrum extraction.

## References

* Sean Prendiville, *Solving equations in dense Sidon sets*, arXiv:2005.03484 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise Combinatorics.Additive

namespace CircleMethod

section Orthogonality

/-- Orthogonality of $e(k t)$ over $[0, 1]$ for $k \in \mathbb{Z}$. -/
theorem integral_stdExp_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, stdExp ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hk)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c⁻¹ * stdExp ((k : ℝ) * s)) (stdExp ((k : ℝ) * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have h3 := ((hasDerivAt_stdExp ((k : ℝ) * t)).scomp t h1).const_mul c⁻¹
      have hval : c⁻¹ * ((k : ℝ) • (2 * Real.pi * Complex.I * stdExp ((k : ℝ) * t))) =
          stdExp ((k : ℝ) * t) := by
        rw [Complex.real_smul, Complex.ofReal_intCast,
          show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * stdExp ((k : ℝ) * t)) =
            c * stdExp ((k : ℝ) * t) by dsimp [c]; ring,
          inv_mul_cancel_left₀ hc_ne]
      rwa [hval] at h3
    have hcont : Continuous fun t : ℝ ↦ stdExp ((k : ℝ) * t) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
      mul_one, mul_zero, stdExp_intCast, stdExp_zero, sub_self]

/-- Integrating a continuous $1$-periodic function composed with nonzero integer dilation
$t \mapsto a t$ over $[0, 1]$ equals the integral over $[0, 1]$. -/
theorem integral_periodic_int_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Function.Periodic g 1) (hg_cont : Continuous g)
    {a : ℤ} (ha : a ≠ 0) :
    ∫ t in (0 : ℝ)..1, g ((a : ℝ) * t) = ∫ t in (0 : ℝ)..1, g t := by
  have ha_real : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have h_int : ∀ t₁ t₂ : ℝ, IntervalIntegrable g MeasureTheory.volume t₁ t₂ :=
    fun t₁ t₂ ↦ hg_cont.intervalIntegrable t₁ t₂
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g (a : ℝ)
  rw [mul_zero, mul_one] at hscale
  have hper := hg.intervalIntegral_add_zsmul_eq a 0 h_int
  rw [zero_add, zero_add, zsmul_eq_mul, mul_one] at hper
  have hsmul : (a : ℝ) • ∫ t in (0 : ℝ)..1, g ((a : ℝ) * t) =
      (a : ℝ) • ∫ t in (0 : ℝ)..1, g t :=
    hscale.trans (hper.trans (Int.cast_smul_eq_zsmul ℝ a _).symm)
  exact smul_right_injective E ha_real hsmul

end Orthogonality

section FourierSum

/-- Finite discrete Fourier polynomial $\hat{f}_S(\alpha) = \sum_{n \in S} f(n) e(n\alpha)$
for $f : \mathbb{Z} \to \mathbb{C}$ and finite support $S \subset \mathbb{Z}$. -/
noncomputable def fourierSum (f : ℤ → ℂ) (S : Finset ℤ) (α : ℝ) : ℂ :=
  ∑ n ∈ S, f n * stdExp (n * α)

/-- Definitional unfolding of `CircleMethod.fourierSum`. -/
theorem fourierSum_def (f : ℤ → ℂ) (S : Finset ℤ) (α : ℝ) :
    fourierSum f S α = ∑ n ∈ S, f n * stdExp (n * α) := rfl

/-- The Fourier sum on the empty set is zero. -/
@[simp, grind =]
theorem fourierSum_empty (f : ℤ → ℂ) (α : ℝ) : fourierSum f ∅ α = 0 := by
  simp [fourierSum]

/-- Evaluation of `CircleMethod.fourierSum` at frequency $0$. -/
@[simp, grind =]
theorem fourierSum_zero_freq (f : ℤ → ℂ) (S : Finset ℤ) :
    fourierSum f S 0 = ∑ n ∈ S, f n := by
  simp [fourierSum]

/-- Evaluation of `CircleMethod.fourierSum` on a singleton support. -/
@[simp, grind =]
theorem fourierSum_singleton (f : ℤ → ℂ) (n : ℤ) (α : ℝ) :
    fourierSum f {n} α = f n * stdExp (n * α) := by
  simp [fourierSum]

/-- Congruence of `CircleMethod.fourierSum` on the finite support `S`. -/
theorem fourierSum_congr {f g : ℤ → ℂ} {S : Finset ℤ} (h : ∀ n ∈ S, f n = g n) (α : ℝ) :
    fourierSum f S α = fourierSum g S α :=
  Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

/-- Linearity in adding two functions on the same support. -/
theorem fourierSum_add (f g : ℤ → ℂ) (S : Finset ℤ) (α : ℝ) :
    fourierSum (fun n ↦ f n + g n) S α = fourierSum f S α + fourierSum g S α := by
  simp only [fourierSum, add_mul, Finset.sum_add_distrib]

/-- Homogeneity of `CircleMethod.fourierSum` under scalar multiplication. -/
@[simp]
theorem fourierSum_smul (c : ℂ) (f : ℤ → ℂ) (S : Finset ℤ) (α : ℝ) :
    fourierSum (fun n ↦ c * f n) S α = c * fourierSum f S α := by
  simp only [fourierSum, mul_assoc, ← Finset.mul_sum]

/-- Every `CircleMethod.fourierSum f S` is $1$-periodic in the frequency $\alpha$. -/
theorem fourierSum_periodic (f : ℤ → ℂ) (S : Finset ℤ) :
    Function.Periodic (fourierSum f S) 1 := by
  intro α
  simp only [fourierSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℝ) by ring, stdExp_add_intCast]

/-- Every `CircleMethod.fourierSum f S` is $1$-periodic modulo integers. -/
@[simp, grind =]
theorem fourierSum_add_intCast (f : ℤ → ℂ) (S : Finset ℤ) (α : ℝ) (m : ℤ) :
    fourierSum f S (α + m) = fourierSum f S α := by
  simp only [fourierSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + m) = (n : ℝ) * α + ((n * m : ℤ) : ℝ) by push_cast; ring,
    stdExp_add_intCast]

/-- Continuity of `CircleMethod.fourierSum f S`. -/
@[fun_prop]
theorem continuous_fourierSum (f : ℤ → ℂ) (S : Finset ℤ) :
    Continuous (fourierSum f S) := by
  rw [show fourierSum f S = fun α ↦ ∑ n ∈ S, f n * stdExp (n * α) from funext (fourierSum_def f S)]
  fun_prop

/-- Bridge between `CircleMethod.fourierSum` on an interval `Finset.Ioc M (M + N)` and
`CircleMethod.trigPoly`. -/
theorem fourierSum_Ioc_eq_trigPoly (f : ℤ → ℂ) (M : ℤ) (N : ℕ) (α : ℝ) :
    fourierSum f (Finset.Ioc M (M + N)) α = trigPoly f M N α := by
  rw [fourierSum_def, trigPoly_def]

/-- Bridge between `CircleMethod.fourierSum` on a subset $S \subseteq (M, M + N]$ and
`CircleMethod.trigPoly` of the indicator extension. -/
theorem fourierSum_eq_trigPoly_indicator {S : Finset ℤ} {M : ℤ} {N : ℕ}
    (hS : S ⊆ Finset.Ioc M (M + N)) (f : ℤ → ℂ) (α : ℝ) :
    fourierSum f S α = trigPoly (fun n ↦ if n ∈ S then f n else 0) M N α := by
  rw [fourierSum_def, trigPoly_def]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n
  exact ⟨fun hn ↦ Finset.mem_filter.mpr ⟨hS hn, hn⟩, fun hn ↦ (Finset.mem_filter.mp hn).2⟩

/-- Pointwise $\ell^1$ triangle bound on `CircleMethod.fourierSum`. -/
theorem norm_fourierSum_le (f : ℤ → ℂ) (S : Finset ℤ) (α : ℝ) :
    ‖fourierSum f S α‖ ≤ ∑ n ∈ S, ‖f n‖ := by
  rw [fourierSum_def]
  refine (norm_sum_le S _).trans_eq ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, norm_stdExp, mul_one]

/-- Supremum norm $\|\hat{f}_S\|_\infty = \sup_{\alpha \in \mathbb{R}} |\hat{f}_S(\alpha)|$ of a
finite discrete Fourier polynomial. -/
noncomputable def fourierSupNorm (f : ℤ → ℂ) (S : Finset ℤ) : ℝ :=
  sSup (Set.range fun α : ℝ ↦ ‖fourierSum f S α‖)

/-- Definitional unfolding of `CircleMethod.fourierSupNorm`. -/
theorem fourierSupNorm_def (f : ℤ → ℂ) (S : Finset ℤ) :
    fourierSupNorm f S = sSup (Set.range fun α : ℝ ↦ ‖fourierSum f S α‖) := rfl

/-- Boundedness above of the norm image of `CircleMethod.fourierSum`. -/
theorem bddAbove_range_norm_fourierSum (f : ℤ → ℂ) (S : Finset ℤ) :
    BddAbove (Set.range fun α : ℝ ↦ ‖fourierSum f S α‖) :=
  ⟨∑ n ∈ S, ‖f n‖, by rintro y ⟨α, rfl⟩; exact norm_fourierSum_le f S α⟩

/-- Every value of $\|\hat{f}_S(\alpha)\|$ is bounded by `CircleMethod.fourierSupNorm f S`. -/
theorem norm_fourierSum_le_fourierSupNorm (f : ℤ → ℂ) (S : Finset ℤ) (α : ℝ) :
    ‖fourierSum f S α‖ ≤ fourierSupNorm f S :=
  le_csSup (bddAbove_range_norm_fourierSum f S) ⟨α, rfl⟩

/-- Nonnegativity of `CircleMethod.fourierSupNorm`. -/
theorem fourierSupNorm_nonneg (f : ℤ → ℂ) (S : Finset ℤ) : 0 ≤ fourierSupNorm f S :=
  (norm_nonneg _).trans (norm_fourierSum_le_fourierSupNorm f S 0)

/-- Characterization of upper bounds on `CircleMethod.fourierSupNorm`. -/
theorem fourierSupNorm_le {f : ℤ → ℂ} {S : Finset ℤ} {B : ℝ}
    (h : ∀ α : ℝ, ‖fourierSum f S α‖ ≤ B) : fourierSupNorm f S ≤ B :=
  csSup_le (Set.range_nonempty _) (by rintro y ⟨α, rfl⟩; exact h α)

/-- The Fourier supremum norm on an empty support is zero. -/
@[simp, grind =]
theorem fourierSupNorm_empty (f : ℤ → ℂ) : fourierSupNorm f ∅ = 0 :=
  le_antisymm (fourierSupNorm_le fun _ ↦ by simp) (fourierSupNorm_nonneg f ∅)

/-- The Fourier supremum norm is bounded by the $\ell^1$ sum of norms. -/
theorem fourierSupNorm_le_sum_norm (f : ℤ → ℂ) (S : Finset ℤ) :
    fourierSupNorm f S ≤ ∑ n ∈ S, ‖f n‖ :=
  fourierSupNorm_le (norm_fourierSum_le f S)

/-- Exact evaluation $\|\hat{1}_{[N]}\|_\infty = N$ for every $N \in \mathbb{N}$ (including
$N = 0$). -/
theorem fourierSupNorm_indicator_Icc_one (N : ℕ) :
    fourierSupNorm (fun _ ↦ (1 : ℂ)) (Finset.Icc 1 (N : ℤ)) = (N : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine (fourierSupNorm_le_sum_norm _ _).trans_eq ?_
    simp [Int.card_Icc]
  · have h0 := norm_fourierSum_le_fourierSupNorm (fun _ ↦ (1 : ℂ)) (Finset.Icc 1 (N : ℤ)) 0
    simpa [Int.card_Icc] using h0

end FourierSum

end CircleMethod

namespace Finset

section ConvAndEnergy

/-- Weighted discrete convolution $(f * g)(n) = \sum_{x \in S,\, n - x \in T} f(x) g(n - x)$ on
finite supports $S, T \subset \mathbb{Z}$. -/
def addConvFn {R : Type*} [Semiring R] (f g : ℤ → R) (S T : Finset ℤ) (n : ℤ) : R :=
  ∑ x ∈ S, if n - x ∈ T then f x * g (n - x) else 0

/-- Definitional unfolding of `Finset.addConvFn`. -/
theorem addConvFn_def {R : Type*} [Semiring R] (f g : ℤ → R) (S T : Finset ℤ) (n : ℤ) :
    addConvFn f g S T n = ∑ x ∈ S, if n - x ∈ T then f x * g (n - x) else 0 := rfl

/-- Evaluation of `Finset.addConvFn` outside the sumset $S + T$ is zero. -/
theorem addConvFn_eq_zero_of_not_mem {R : Type*} [Semiring R] (f g : ℤ → R) {S T : Finset ℤ}
    {n : ℤ} (hn : n ∉ S + T) : addConvFn f g S T n = 0 := by
  rw [addConvFn_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  split_ifs with hy
  · exfalso
    apply hn
    simpa [add_sub_cancel] using Finset.add_mem_add hx hy
  · rfl

/-- Total mass identity $\sum_{n \in S + T} (f * g)(n) = (\sum_S f) (\sum_T g)$. -/
theorem sum_addConvFn {R : Type*} [Semiring R] (f g : ℤ → R) (S T : Finset ℤ) :
    ∑ n ∈ S + T, addConvFn f g S T n = (∑ x ∈ S, f x) * (∑ y ∈ T, g y) := by
  simp only [addConvFn_def]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum]
  trans ∑ y ∈ T, f x * g y
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun n _ ↦ n - x) (fun y _ ↦ x + y) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
    · intro y hy
      simp only [Finset.mem_filter, Finset.add_mem_add hx hy, add_sub_cancel_left, hy, and_self]
    · intro n _; simp
    · intro y _; simp
    · intro _ _; rfl
  · rfl

/-- For unit weights, `Finset.addConvFn` coincides with `Finset.addConvolution`. -/
theorem addConvFn_one_eq_addConvolution (A B : Finset ℤ) (n : ℤ) :
    addConvFn (fun _ ↦ (1 : ℕ)) (fun _ ↦ 1) A B n = A.addConvolution B n := by
  rw [addConvFn_def, ← Finset.card_add_eq, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (n - x)]
    · simp
    · intro y _ hy; simp [show x + y ≠ n by omega]
    · intro hnot; exact absurd h hnot
  · refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
    simp [show x + y ≠ n by intro heq; apply h; rw [← heq]; ring_nf; exact hy]

/-- Weighted additive energy $E(f; S) = \sum_{x,x',y,y' \in S,\; x - x' = y - y'}
f(x) f(x') f(y) f(y')$. -/
def addEnergyFn {R : Type*} [Semiring R] (f : ℤ → R) (S : Finset ℤ) : R :=
  ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ S, ∑ y' ∈ S, if x - x' = y - y' then f x * f x' * f y * f y' else 0

/-- Definitional unfolding of `Finset.addEnergyFn`. -/
theorem addEnergyFn_def {R : Type*} [Semiring R] (f : ℤ → R) (S : Finset ℤ) :
    addEnergyFn f S = ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ S, ∑ y' ∈ S,
      if x - x' = y - y' then f x * f x' * f y * f y' else 0 := rfl

/-- The weighted energy of the empty support vanishes. -/
@[simp, grind =]
theorem addEnergyFn_empty {R : Type*} [Semiring R] (f : ℤ → R) : addEnergyFn f ∅ = 0 := by
  simp [addEnergyFn]

/-- Nonnegativity of `Finset.addEnergyFn` for nonnegative real weights. -/
theorem addEnergyFn_nonneg {f : ℤ → ℝ} {S : Finset ℤ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ addEnergyFn f S := by
  rw [addEnergyFn_def]
  refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun x' hx' ↦
    Finset.sum_nonneg fun y hy ↦ Finset.sum_nonneg fun y' hy' ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hf x hx) (hf x' hx')) (hf y hy)) (hf y' hy')
  · exact le_rfl

/-- For unit weights on a finset $S \subset \mathbb{Z}$, `Finset.addEnergyFn` equals
`Finset.addEnergy S`. -/
theorem addEnergyFn_one_eq_addEnergy (S : Finset ℤ) :
    addEnergyFn (fun _ ↦ (1 : ℕ)) S = E[S] := by
  rw [addEnergyFn_def, addEnergy]
  trans #((((S ×ˢ S) ×ˢ S ×ˢ S).filter fun q : (ℤ × ℤ) × ℤ × ℤ ↦
      q.1.1 - q.1.2 = q.2.1 - q.2.2))
  · simp only [Finset.card_filter, Finset.sum_product, mul_one]
  · refine Finset.card_bij' (fun q _ ↦ ((q.1.1, q.1.2), q.2.2, q.2.1))
      (fun q _ ↦ ((q.1.1, q.1.2), q.2.2, q.2.1)) ?_ ?_ ?_ ?_
    · intro ⟨⟨x, x'⟩, y, y'⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.1.2⟩, hq.1.2.2, hq.1.2.1⟩, by omega⟩
    · intro ⟨⟨x, x'⟩, y', y⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.1.2⟩, hq.1.2.2, hq.1.2.1⟩, by omega⟩
    · rintro ⟨⟨x, x'⟩, y, y'⟩ _; rfl
    · rintro ⟨⟨x, x'⟩, y', y⟩ _; rfl

/-- Pointwise monotonicity of `Finset.addEnergyFn` for nonnegative real weights. -/
theorem addEnergyFn_mono {f g : ℤ → ℝ} {S : Finset ℤ} (hf : ∀ x ∈ S, 0 ≤ f x)
    (hfg : ∀ x ∈ S, f x ≤ g x) : addEnergyFn f S ≤ addEnergyFn g S := by
  rw [addEnergyFn_def, addEnergyFn_def]
  refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun x' hx' ↦
    Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun y' hy' ↦ ?_
  split_ifs
  · exact mul_le_mul (mul_le_mul (mul_le_mul (hfg x hx) (hfg x' hx') (hf x' hx')
      ((hf x hx).trans (hfg x hx))) (hfg y hy) (hf y hy)
      (mul_nonneg ((hf x hx).trans (hfg x hx)) ((hf x' hx').trans (hfg x' hx'))))
      (hfg y' hy') (hf y' hy')
      (mul_nonneg (mul_nonneg ((hf x hx).trans (hfg x hx)) ((hf x' hx').trans (hfg x' hx')))
        ((hf y hy).trans (hfg y hy)))
  · exact le_rfl

/-- Weighted multilinear sum $\sum_{x \in S^s,\, \sum a_i x_i = 0} \prod_i f_i(x_i)$. -/
def linEqProdSum {R : Type*} [CommSemiring R] {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ)
    (f : Fin s → ℤ → R) : R :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ S), if ∑ i, a i * x i = 0 then ∏ i, f i (x i) else 0

/-- Definitional unfolding of `Finset.linEqProdSum`. -/
theorem linEqProdSum_def {R : Type*} [CommSemiring R] {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ)
    (f : Fin s → ℤ → R) :
    linEqProdSum a S f =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ S),
        if ∑ i, a i * x i = 0 then ∏ i, f i (x i) else 0 := rfl

/-- Single-weight linear equation sum $\sum_{x \in S^s,\, \sum a_i x_i = 0} \prod_i f(x_i)$. -/
def linEqWeightedSum {R : Type*} [CommSemiring R] {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ)
    (f : ℤ → R) : R :=
  linEqProdSum a S (fun _ ↦ f)

/-- Definitional unfolding of `Finset.linEqWeightedSum`. -/
theorem linEqWeightedSum_def {R : Type*} [CommSemiring R] {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ)
    (f : ℤ → R) :
    linEqWeightedSum a S f = linEqProdSum a S (fun _ ↦ f) := rfl

/-- Unweighted count of solutions in $S^s$ to $\sum_{i=1}^s a_i x_i = 0$. -/
def linEqSolCount {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ) : ℕ :=
  #((Fintype.piFinset fun _ : Fin s ↦ S).filter fun x ↦ ∑ i, a i * x i = 0)

/-- Definitional unfolding of `Finset.linEqSolCount`. -/
theorem linEqSolCount_def {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ) :
    linEqSolCount a S =
      #((Fintype.piFinset fun _ : Fin s ↦ S).filter fun x ↦ ∑ i, a i * x i = 0) := rfl

/-- Solution count on the empty set is zero whenever $s > 0$. -/
theorem linEqSolCount_empty {s : ℕ} (hs : 0 < s) (a : Fin s → ℤ) : linEqSolCount a ∅ = 0 := by
  rw [linEqSolCount_def, Finset.filter_eq_empty_iff.mpr]
  · simp
  · intro x hx
    have h0 : x ⟨0, hs⟩ ∈ (∅ : Finset ℤ) := Fintype.mem_piFinset.mp hx ⟨0, hs⟩
    simp at h0

/-- Bridge between `Finset.linEqSolCount` and `Finset.linEqWeightedSum` for unit weights. -/
theorem linEqSolCount_eq_linEqWeightedSum_one {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ) :
    linEqSolCount a S = linEqWeightedSum a S (fun _ ↦ (1 : ℕ)) := by
  rw [linEqSolCount_def, linEqWeightedSum_def, linEqProdSum_def, Finset.card_filter]
  simp only [Finset.prod_const_one]

/-- Pointwise lower bound on `Finset.linEqWeightedSum` from an indicator subset $A \subseteq S$. -/
theorem mul_pow_linEqSolCount_le_linEqWeightedSum {s : ℕ} {a : Fin s → ℤ} {A S : Finset ℤ}
    {f : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hAS : A ⊆ S) (hf_nn : ∀ n ∈ S, 0 ≤ f n)
    (hfc : ∀ n ∈ A, c ≤ f n) :
    c ^ s * (linEqSolCount a A : ℝ) ≤ linEqWeightedSum a S f := by
  rw [linEqSolCount_eq_linEqWeightedSum_one, linEqWeightedSum_def, linEqProdSum_def,
    linEqWeightedSum_def, linEqProdSum_def]
  push_cast
  simp only [Finset.prod_const_one]
  rw [Finset.mul_sum]
  calc ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ A),
        c ^ s * (if ∑ i, a i * x i = 0 then (1 : ℝ) else 0)
      ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ A),
          if ∑ i, a i * x i = 0 then ∏ i, f (x i) else 0 := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hxA : ∀ i, x i ∈ A := Fintype.mem_piFinset.mp hx
        split_ifs
        · rw [mul_one]
          calc c ^ s = ∏ _i : Fin s, c := by simp [Finset.prod_const]
            _ ≤ ∏ i, f (x i) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hc) fun i _ ↦ hfc (x i) (hxA i)
        · simp
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ S),
          if ∑ i, a i * x i = 0 then ∏ i, f (x i) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ ↦ ?_
        · intro x hx
          exact Fintype.mem_piFinset.mpr fun i ↦ hAS (Fintype.mem_piFinset.mp hx i)
        · split_ifs
          · exact Finset.prod_nonneg fun i _ ↦ hf_nn (x i) (Fintype.mem_piFinset.mp hx i)
          · exact le_rfl

/-- Translation invariance of `Finset.linEqSolCount` when $\sum_{i=1}^s a_i = 0$. -/
theorem linEqSolCount_image_add_left {s : ℕ} {a : Fin s → ℤ} (ha_sum : ∑ i, a i = 0)
    (b : ℤ) (A : Finset ℤ) :
    linEqSolCount a (A.image (b + ·)) = linEqSolCount a A := by
  rw [linEqSolCount_def, linEqSolCount_def]
  refine Finset.card_bij' (fun (x : Fin s → ℤ) _ i ↦ x i - b)
    (fun (x : Fin s → ℤ) _ i ↦ b + x i) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image] at hx ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hx.1 i
      simpa [← hyx] using hy
    · have hsum : ∑ i, a i * (x i - b) = ∑ i, a i * x i - (∑ i, a i) * b := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsum, hx.2, ha_sum, zero_mul, sub_zero]
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image] at hx ⊢
    refine ⟨fun i ↦ ⟨x i, hx.1 i, rfl⟩, ?_⟩
    have hsum : ∑ i, a i * (b + x i) = (∑ i, a i) * b + ∑ i, a i * x i := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum, hx.2, ha_sum, zero_mul, zero_add]
  · intro x _; ext i; simp
  · intro x _; ext i; simp

/-- Translation of `Finset.Icc 1 N` maps onto `Finset.Ioc b (b + N)`. -/
theorem image_add_Icc_one_eq_Ioc (b : ℤ) (N : ℕ) :
    (Finset.Icc 1 (N : ℤ)).image (b + ·) = Finset.Ioc b (b + N) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc]
  exact ⟨fun ⟨y, ⟨hy1, hyN⟩, hyx⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨hx1, hxN⟩ ↦ ⟨x - b, ⟨by omega, by omega⟩, by omega⟩⟩

end ConvAndEnergy

end Finset

namespace CircleMethod

section FourierIdentities

/-- Multiplicativity of the discrete Fourier transform under `Finset.addConvFn`. -/
theorem fourierSum_addConvFn (f g : ℤ → ℂ) (S T : Finset ℤ) (α : ℝ) :
    fourierSum (Finset.addConvFn f g S T) (S + T) α = fourierSum f S α * fourierSum g T α := by
  rw [fourierSum_def, fourierSum_def, fourierSum_def]
  simp only [Finset.addConvFn_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum]
  trans ∑ y ∈ T, f x * g y * stdExp ((x + y : ℤ) * α)
  · simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun n _ ↦ n - x) (fun y _ ↦ x + y) ?_ ?_ ?_ ?_ ?_
    · intro n hn; exact (Finset.mem_filter.mp hn).2
    · intro y hy
      simp only [Finset.mem_filter, Finset.add_mem_add hx hy, add_sub_cancel_left, hy, and_self]
    · intro n _; simp
    · intro y _; simp
    · intro n _
      rw [show x + (n - x) = n by omega]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show ((x + y : ℤ) : ℝ) * α = (x : ℝ) * α + (y : ℝ) * α by push_cast; ring, stdExp_add]
    ring

/-- Parseval's identity for discrete Fourier sums on $[0, 1]$. -/
theorem integral_norm_fourierSum_sq (f : ℤ → ℂ) (S : Finset ℤ) :
    ∫ t in (0 : ℝ)..1, ‖fourierSum f S t‖ ^ 2 = ∑ n ∈ S, ‖f n‖ ^ 2 := by
  have hsq : (fun t : ℝ ↦ ‖fourierSum f S t‖ ^ 2) = fun t ↦
      Complex.reCLM (∑ n ∈ S, ∑ m ∈ S, f n * star (f m) * stdExp (((n - m : ℤ) : ℝ) * t)) :=
    funext fun t ↦ by
      have hexp : ((‖fourierSum f S t‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ S, ∑ m ∈ S, f n * star (f m) * stdExp (((n - m : ℤ) : ℝ) * t) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, fourierSum_def, star_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [star_mul, star_stdExp]
        calc (f n * stdExp ((n : ℝ) * t)) * (stdExp (-((m : ℝ) * t)) * star (f m))
            = f n * star (f m) * (stdExp ((n : ℝ) * t) * stdExp (-((m : ℝ) * t))) := by ring
          _ = f n * star (f m) * stdExp ((n : ℝ) * t + -((m : ℝ) * t)) := by rw [← stdExp_add]
          _ = f n * star (f m) * stdExp (((n - m : ℤ) : ℝ) * t) := by
              congr 2; push_cast; ring
      have hre := congrArg Complex.re hexp
      rwa [Complex.ofReal_re] at hre
  have hcont : Continuous fun t : ℝ ↦
      ∑ n ∈ S, ∑ m ∈ S, f n * star (f m) * stdExp (((n - m : ℤ) : ℝ) * t) := by fun_prop
  rw [hsq, Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
  have hint : ∫ t in (0 : ℝ)..1,
      (∑ n ∈ S, ∑ m ∈ S, f n * star (f m) * stdExp (((n - m : ℤ) : ℝ) * t)) =
      ∑ n ∈ S, ((‖f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · trans ∑ m ∈ S, f n * star (f m) * (if n - m = 0 then (1 : ℂ) else 0)
        · exact Finset.sum_congr rfl fun m _ ↦ by
            rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul]
        · rw [Finset.sum_eq_single n]
          · simp only [sub_self, ↓reduceIte, mul_one, Complex.star_def, Complex.mul_conj']
            norm_cast
          · intro m _ hmn; simp [sub_ne_zero.mpr (Ne.symm hmn)]
          · intro hnot; exact absurd hn hnot
      · intro m _
        exact (by fun_prop : Continuous fun t : ℝ ↦ f n * star (f m) *
          stdExp (((n - m : ℤ) : ℝ) * t)).intervalIntegrable 0 1
    · intro n _
      exact (by fun_prop : Continuous fun t : ℝ ↦ ∑ m ∈ S, f n * star (f m) *
        stdExp (((n - m : ℤ) : ℝ) * t)).intervalIntegrable 0 1
  rw [hint]
  change (∑ n ∈ S, ((‖f n‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Fourth-moment Fourier identity $\int_0^1 |\hat{f}_S(t)|^4 \, dt =
\sum_{x - x' = y - y'} f(x)\overline{f(x')}\overline{f(y)}f(y')$ (complex integral form). -/
private lemma integral_norm_fourierSum_pow_four_complex (f : ℤ → ℂ) (S : Finset ℤ) :
    ((∫ t in (0 : ℝ)..1, ‖fourierSum f S t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ S, ∑ y' ∈ S,
        if x - x' = y - y' then f x * star (f x') * star (f y) * f y' else 0 := by
  let F : ℝ → ℂ := fun t ↦
    ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ S, ∑ y' ∈ S,
      f x * star (f x') * star (f y) * f y' * stdExp (((x - x' - y + y' : ℤ) : ℝ) * t)
  have hnorm : ∀ t : ℝ, ((‖fourierSum f S t‖ ^ 4 : ℝ) : ℂ) = F t := fun t ↦ by
    have hpow4 : ((‖fourierSum f S t‖ ^ 4 : ℝ) : ℂ) =
        (fourierSum f S t * star (fourierSum f S t)) *
          (star (fourierSum f S t) * fourierSum f S t) := by
      have hsq : ((‖fourierSum f S t‖ ^ 2 : ℝ) : ℂ) =
          fourierSum f S t * star (fourierSum f S t) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
      calc ((‖fourierSum f S t‖ ^ 4 : ℝ) : ℂ)
          = ((‖fourierSum f S t‖ ^ 2 : ℝ) : ℂ) * ((‖fourierSum f S t‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = (fourierSum f S t * star (fourierSum f S t)) *
              (star (fourierSum f S t) * fourierSum f S t) := by
            rw [hsq, mul_comm (star _) (fourierSum f S t)]
    rw [hpow4]
    simp only [fourierSum_def, star_sum, star_mul, star_stdExp]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
    have hexp : stdExp ((x : ℝ) * t) * stdExp (-((x' : ℝ) * t)) *
          stdExp (-((y : ℝ) * t)) * stdExp ((y' : ℝ) * t) =
        stdExp (((x - x' - y + y' : ℤ) : ℝ) * t) := by
      rw [← stdExp_add, ← stdExp_add, ← stdExp_add]
      congr 1; push_cast; ring
    rw [← hexp]; ring
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hre : ∫ t in (0 : ℝ)..1, ‖fourierSum f S t‖ ^ 4 =
      Complex.reCLM (∫ t in (0 : ℝ)..1, F t) := by
    have hfun : (fun t : ℝ ↦ ‖fourierSum f S t‖ ^ 4) = fun t ↦ Complex.reCLM (F t) :=
      funext fun t ↦ by
        have h := congrArg Complex.re (hnorm t)
        rw [Complex.ofReal_re] at h
        exact h
    rw [hfun, Complex.reCLM.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 0 1)]
  have hintF : ∫ t in (0 : ℝ)..1, F t =
      ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ S, ∑ y' ∈ S,
        if x - x' = y - y' then f x * star (f x') * star (f y) * f y' else 0 := by
    dsimp [F]
    have hc4 : ∀ x x' y y' : ℤ, Continuous fun t : ℝ ↦
        f x * star (f x') * star (f y) * f y' * stdExp (((x - x' - y + y' : ℤ) : ℝ) * t) :=
      fun _ _ _ _ ↦ by fun_prop
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul]
            have hiff : x - x' - y + y' = 0 ↔ x - x' = y - y' := by omega
            simp only [hiff, mul_ite, mul_one, mul_zero]
          · intro y' _; exact (hc4 x x' y y').intervalIntegrable 0 1
        · intro y _
          exact (by fun_prop : Continuous fun t : ℝ ↦
            ∑ y' ∈ S, f x * star (f x') * star (f y) * f y' *
              stdExp (((x - x' - y + y' : ℤ) : ℝ) * t)).intervalIntegrable 0 1
      · intro x' _
        exact (by fun_prop : Continuous fun t : ℝ ↦
          ∑ y ∈ S, ∑ y' ∈ S, f x * star (f x') * star (f y) * f y' *
            stdExp (((x - x' - y + y' : ℤ) : ℝ) * t)).intervalIntegrable 0 1
    · intro x _
      exact (by fun_prop : Continuous fun t : ℝ ↦
        ∑ x' ∈ S, ∑ y ∈ S, ∑ y' ∈ S, f x * star (f x') * star (f y) * f y' *
          stdExp (((x - x' - y + y' : ℤ) : ℝ) * t)).intervalIntegrable 0 1
  have him_zero : (∫ t in (0 : ℝ)..1, F t).im = 0 := by
    have hfun : (fun t ↦ (F t).im) = fun _ ↦ 0 := funext fun t ↦ by
      rw [← hnorm t, Complex.ofReal_im]
    have := Complex.imCLM.intervalIntegral_comp_comm
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    change (∫ t in (0 : ℝ)..1, (F t).im) = (∫ t in (0 : ℝ)..1, F t).im at this
    rw [hfun, intervalIntegral.integral_zero] at this
    exact this.symm
  rw [← hintF]
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, hre]; rfl
  · rw [Complex.ofReal_im, him_zero]

/-- Fourth-moment Fourier energy identity for real-valued weights on $\mathbb{Z}$. -/
theorem integral_norm_fourierSum_pow_four_ofReal (f : ℤ → ℝ) (S : Finset ℤ) :
    ∫ t in (0 : ℝ)..1, ‖fourierSum (fun n ↦ (f n : ℂ)) S t‖ ^ 4 = Finset.addEnergyFn f S := by
  have hc := integral_norm_fourierSum_pow_four_complex (fun n ↦ (f n : ℂ)) S
  have hre := congrArg Complex.re hc
  rw [Complex.ofReal_re] at hre
  refine hre.trans ?_
  rw [Finset.addEnergyFn_def]
  simp only [Complex.re_sum, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  split_ifs <;> simp [← Complex.ofReal_mul]

/-- Fourth-moment energy domination: if $|f(n)| \le \nu(n)$ for all $n \in S$, then
$\int_0^1 |\hat{f}_S(t)|^4 \, dt \le E(\nu; S)$. -/
theorem integral_norm_fourierSum_pow_four_le {f : ℤ → ℂ} {ν : ℤ → ℝ} {S : Finset ℤ}
    (hf : ∀ n ∈ S, ‖f n‖ ≤ ν n) :
    ∫ t in (0 : ℝ)..1, ‖fourierSum f S t‖ ^ 4 ≤ Finset.addEnergyFn ν S := by
  have hc := integral_norm_fourierSum_pow_four_complex f S
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖fourierSum f S t‖ ^ 4 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  calc ∫ t in (0 : ℝ)..1, ‖fourierSum f S t‖ ^ 4
      = ‖((∫ t in (0 : ℝ)..1, ‖fourierSum f S t‖ ^ 4 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ = ‖∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ S, ∑ y' ∈ S,
          if x - x' = y - y' then f x * star (f x') * star (f y) * f y' else 0‖ := by rw [hc]
    _ ≤ Finset.addEnergyFn ν S := by
        rw [Finset.addEnergyFn_def]
        refine (norm_sum_le S _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
        refine (norm_sum_le S _).trans (Finset.sum_le_sum fun x' hx' ↦ ?_)
        refine (norm_sum_le S _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
        refine (norm_sum_le S _).trans (Finset.sum_le_sum fun y' hy' ↦ ?_)
        split_ifs
        · simp only [norm_mul, Complex.star_def, Complex.norm_conj]
          have hnn : ∀ u ∈ S, 0 ≤ ν u := fun u hu ↦ (norm_nonneg _).trans (hf u hu)
          exact mul_le_mul (mul_le_mul (mul_le_mul (hf x hx) (hf x' hx') (norm_nonneg _)
            (hnn x hx)) (hf y hy) (norm_nonneg _) (mul_nonneg (hnn x hx) (hnn x' hx')))
            (hf y' hy') (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hnn x hx) (hnn x' hx')) (hnn y hy))
        · simp

/-- Orthogonality integral for shifted products of Fourier sums:
$\int_0^1 e(t\alpha) \prod_{i=1}^s \hat{f}_{i,S}(a_i \alpha) \, d\alpha =
\sum_{x \in S^s,\, \sum a_i x_i + t = 0} \prod_{i=1}^s f_i(x_i)$. -/
theorem integral_prod_fourierSum {s : ℕ} (a : Fin s → ℤ) (S : Finset ℤ)
    (f : Fin s → ℤ → ℂ) (t : ℤ) :
    ∫ α in (0 : ℝ)..1, stdExp ((t : ℝ) * α) * ∏ i, fourierSum (f i) S (a i * α) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ S),
        if ∑ i, a i * x i + t = 0 then ∏ i, f i (x i) else 0 := by
  have hprod : ∀ α : ℝ,
      stdExp ((t : ℝ) * α) * ∏ i, fourierSum (f i) S (a i * α) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ S),
        (∏ i, f i (x i)) * stdExp (((∑ i, a i * x i + t : ℤ) : ℝ) * α) := fun α ↦ by
    simp_rw [fourierSum_def]
    rw [Finset.prod_univ_sum (fun _ : Fin s ↦ S)
      fun i n ↦ f i n * stdExp ((n : ℝ) * (a i * α)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    have hstd : stdExp ((t : ℝ) * α) * ∏ i, stdExp ((x i : ℝ) * (a i * α)) =
        stdExp (((∑ i, a i * x i + t : ℤ) : ℝ) * α) := by
      have hexp : ∀ n : ℕ, ∀ (g : Fin n → ℝ), ∏ i, stdExp (g i) = stdExp (∑ i, g i) := by
        intro n g
        induction n with
        | zero => simp
        | succ n ih => rw [Fin.prod_univ_succ, ih, ← stdExp_add, Fin.sum_univ_succ]
      rw [hexp, ← stdExp_add]
      congr 1; push_cast
      rw [add_mul, Finset.sum_mul, add_comm ((t : ℝ) * α)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_left_comm, hstd, mul_comm]
  simp_rw [hprod]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul]
    simp [mul_comm]
  · intro x _
    exact (by fun_prop : Continuous fun α : ℝ ↦
      (∏ i, f i (x i)) * stdExp (((∑ i, a i * x i + t : ℤ) : ℝ) * α)).intervalIntegrable 0 1

end FourierIdentities

section HolderAndMinkowski

/-- Generalized $m$-fold Hölder inequality on $[0, 1]$ for continuous nonnegative functions:
$\int_0^1 \prod_{j \in T} g_j(t) \, dt \le
\prod_{j \in T} (\int_0^1 g_j(t)^{|T|} \, dt)^{1/|T|}$ for nonempty $T$. -/
theorem integral_prod_le_prod_rpow_card {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (g : ι → ℝ → ℝ) (hg_nn : ∀ j ∈ T, ∀ t, 0 ≤ g j t)
    (hg_cont : ∀ j ∈ T, Continuous (g j)) :
    ∫ t in (0 : ℝ)..1, (∏ j ∈ T, g j t) ≤
      ∏ j ∈ T, (∫ t in (0 : ℝ)..1, (g j t) ^ T.card) ^ (1 / (T.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hw_sum : ∑ _j ∈ T, (1 / (T.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hm_pos.ne']
  let M : ι → ℝ := fun j ↦ ∫ t in (0 : ℝ)..1, (g j t) ^ T.card
  have hM_nn : ∀ j ∈ T, 0 ≤ M j := fun j hj ↦
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ pow_nonneg (hg_nn j hj t) T.card
  have hbound : ∀ η : ℝ, 0 < η →
      ∫ t in (0 : ℝ)..1, (∏ j ∈ T, g j t) ≤
        ∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ)) := fun η hη ↦ by
    have hpt : ∀ t : ℝ, ∏ j ∈ T, g j t ≤
        (∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ))) *
          ∑ j ∈ T, (1 / (T.card : ℝ)) * ((g j t) ^ T.card / (M j + η)) := fun t ↦ by
      have hpos : ∀ j ∈ T, 0 < M j + η := fun j hj ↦ add_pos_of_nonneg_of_pos (hM_nn j hj) hη
      have hgz : ∀ j ∈ T, 0 ≤ (g j t) ^ T.card / (M j + η) := fun j hj ↦
        div_nonneg (pow_nonneg (hg_nn j hj t) T.card) (hpos j hj).le
      have ham := Real.geom_mean_le_arith_mean_weighted T
        (fun _ ↦ 1 / (T.card : ℝ)) (fun j ↦ (g j t) ^ T.card / (M j + η))
        (fun _ _ ↦ by positivity) hw_sum hgz
      have hprod_id : (∏ j ∈ T, ((g j t) ^ T.card / (M j + η)) ^ (1 / (T.card : ℝ))) *
          ∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ)) = ∏ j ∈ T, g j t := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Real.div_rpow (pow_nonneg (hg_nn j hj t) T.card) (hpos j hj).le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hpos j hj) _).ne',
          ← Real.rpow_natCast (g j t) T.card, ← Real.rpow_mul (hg_nn j hj t),
          mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      have hP_nn : 0 ≤ ∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ)) :=
        Finset.prod_nonneg fun j hj ↦ Real.rpow_nonneg (hpos j hj).le _
      calc ∏ j ∈ T, g j t
          = (∏ j ∈ T, ((g j t) ^ T.card / (M j + η)) ^ (1 / (T.card : ℝ))) *
              ∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ)) := hprod_id.symm
        _ ≤ (∑ j ∈ T, (1 / (T.card : ℝ)) * ((g j t) ^ T.card / (M j + η))) *
              ∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ)) :=
            mul_le_mul_of_nonneg_right ham hP_nn
        _ = (∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ))) *
              ∑ j ∈ T, (1 / (T.card : ℝ)) * ((g j t) ^ T.card / (M j + η)) := mul_comm _ _
    have hcont_lhs : Continuous fun t ↦ ∏ j ∈ T, g j t :=
      continuous_finsetProd T fun j hj ↦ hg_cont j hj
    have hcont_rhs : Continuous fun t ↦ (∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ))) *
        ∑ j ∈ T, (1 / (T.card : ℝ)) * ((g j t) ^ T.card / (M j + η)) :=
      continuous_const.mul (continuous_finsetSum T fun j hj ↦
        continuous_const.mul (((hg_cont j hj).pow T.card).div_const _))
    have hint_le := intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) 0 1) fun t _ ↦ hpt t
    have hint_eval : ∫ t in (0 : ℝ)..1,
        (∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ))) *
          ∑ j ∈ T, (1 / (T.card : ℝ)) * ((g j t) ^ T.card / (M j + η)) ≤
        ∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · have hsum_le : ∑ j ∈ T, ∫ t in (0 : ℝ)..1,
            (1 / (T.card : ℝ)) * ((g j t) ^ T.card / (M j + η)) ≤ 1 := by
          trans ∑ j ∈ T, (1 / (T.card : ℝ)) * (M j / (M j + η))
          · refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
          · trans ∑ _j ∈ T, (1 / (T.card : ℝ))
            · refine Finset.sum_le_sum fun j hj ↦ ?_
              refine (mul_le_mul_of_nonneg_left
                ((div_le_one (add_pos_of_nonneg_of_pos (hM_nn j hj) hη)).mpr (by linarith))
                (div_nonneg zero_le_one hm_pos.le)).trans_eq (mul_one _)
            · exact hw_sum.le
        exact mul_le_of_le_one_right
          (Finset.prod_nonneg fun j hj ↦
            Real.rpow_nonneg (add_pos_of_nonneg_of_pos (hM_nn j hj) hη).le _) hsum_le
      · intro j hj
        exact (continuous_const.mul (((hg_cont j hj).pow T.card).div_const _)).intervalIntegrable
          0 1
    exact hint_le.trans hint_eval
  have htend : Filter.Tendsto (fun η : ℝ ↦ ∏ j ∈ T, (M j + η) ^ (1 / (T.card : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∏ j ∈ T, (M j + 0) ^ (1 / (T.card : ℝ)))) := by
    refine tendsto_finsetProd T fun j _ ↦ ?_
    exact ((Real.continuous_rpow_const (q := 1 / (T.card : ℝ))
      (by positivity)).continuousAt.tendsto.comp
      ((continuous_const.add continuous_id).continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
  simpa only [add_zero] using ge_of_tendsto htend
    ((eventually_mem_nhdsWithin).mono fun η hη ↦ hbound η hη)

/-- Three-factor $L^4$ Hölder bound on $[0, 1]$:
$\int_0^1 g_1 g_2 g_3 \le (\int_0^1 g_1^4)^{1/4} (\int_0^1 g_2^4)^{1/4} (\int_0^1 g_3^4)^{1/4}$. -/
theorem integral_three_prod_le_fourth (g₁ g₂ g₃ : ℝ → ℝ)
    (h1_nn : ∀ t, 0 ≤ g₁ t) (h2_nn : ∀ t, 0 ≤ g₂ t) (h3_nn : ∀ t, 0 ≤ g₃ t)
    (h1_cont : Continuous g₁) (h2_cont : Continuous g₂) (h3_cont : Continuous g₃) :
    ∫ t in (0 : ℝ)..1, g₁ t * g₂ t * g₃ t ≤
      (∫ t in (0 : ℝ)..1, g₁ t ^ 4) ^ (1 / 4 : ℝ) *
        (∫ t in (0 : ℝ)..1, g₂ t ^ 4) ^ (1 / 4 : ℝ) *
        (∫ t in (0 : ℝ)..1, g₃ t ^ 4) ^ (1 / 4 : ℝ) := by
  let g : Fin 4 → ℝ → ℝ := ![g₁, g₂, g₃, fun _ ↦ 1]
  have hgnn : ∀ j ∈ (Finset.univ : Finset (Fin 4)), ∀ t, 0 ≤ g j t := fun j _ t ↦ by
    fin_cases j <;> simp [g, h1_nn t, h2_nn t, h3_nn t]
  have hgcont : ∀ j ∈ (Finset.univ : Finset (Fin 4)), Continuous (g j) := fun j _ ↦ by
    fin_cases j <;> simp [g, h1_cont, h2_cont, h3_cont, continuous_const]
  have h := integral_prod_le_prod_rpow_card Finset.univ Finset.univ_nonempty g hgnn hgcont
  simp only [Finset.card_fin, Fin.prod_univ_four, g, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  simpa [Nat.cast_ofNat, ← mul_assoc] using h

end HolderAndMinkowski

end CircleMethod

namespace Finset

section MinkowskiAndExtraction

/-- Minkowski $L^4$ triangle inequality for weighted additive energy: for nonnegative real
functions $f, g : \mathbb{Z} \to \mathbb{R}$,
$E(f + g; S)^{1/4} \le E(f; S)^{1/4} + E(g; S)^{1/4}$. -/
theorem rpow_quarter_addEnergyFn_add_le {f g : ℤ → ℝ} {S : Finset ℤ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (hg : ∀ x ∈ S, 0 ≤ g x) :
    (addEnergyFn (fun x ↦ f x + g x) S) ^ (1 / 4 : ℝ) ≤
      (addEnergyFn f S) ^ (1 / 4 : ℝ) + (addEnergyFn g S) ^ (1 / 4 : ℝ) := by
  let u : ℝ → ℝ := fun t ↦ ‖CircleMethod.fourierSum (fun n ↦ (f n : ℂ)) S t‖
  let v : ℝ → ℝ := fun t ↦ ‖CircleMethod.fourierSum (fun n ↦ (g n : ℂ)) S t‖
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ norm_nonneg _
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ norm_nonneg _
  have hu_cont : Continuous u := (CircleMethod.continuous_fourierSum _ _).norm
  have hv_cont : Continuous v := (CircleMethod.continuous_fourierSum _ _).norm
  have hA_eq : ∫ t in (0 : ℝ)..1, u t ^ 4 = addEnergyFn f S :=
    CircleMethod.integral_norm_fourierSum_pow_four_ofReal f S
  have hB_eq : ∫ t in (0 : ℝ)..1, v t ^ 4 = addEnergyFn g S :=
    CircleMethod.integral_norm_fourierSum_pow_four_ofReal g S
  let A : ℝ := (addEnergyFn f S) ^ (1 / 4 : ℝ)
  let B : ℝ := (addEnergyFn g S) ^ (1 / 4 : ℝ)
  have hA4 : A ^ 4 = addEnergyFn f S := by
    rw [← Real.rpow_natCast A 4, ← Real.rpow_mul (addEnergyFn_nonneg hf)]
    norm_num
  have hB4 : B ^ 4 = addEnergyFn g S := by
    rw [← Real.rpow_natCast B 4, ← Real.rpow_mul (addEnergyFn_nonneg hg)]
    norm_num
  have hmix : ∀ k : ℕ, k ≤ 4 →
      ∫ t in (0 : ℝ)..1, (u t) ^ (4 - k) * (v t) ^ k ≤ A ^ (4 - k) * B ^ k := by
    intro k hk
    let fn : Fin 4 → ℝ → ℝ := fun i ↦ if i.val < 4 - k then u else v
    have hfn_nn : ∀ j ∈ (Finset.univ : Finset (Fin 4)), ∀ t, 0 ≤ fn j t := fun j _ t ↦ by
      dsimp [fn]; split_ifs <;> [exact hu_nn t; exact hv_nn t]
    have hfn_cont : ∀ j ∈ (Finset.univ : Finset (Fin 4)), Continuous (fn j) := fun j _ ↦ by
      dsimp [fn]; split_ifs <;> [exact hu_cont; exact hv_cont]
    have h_holder :=
      CircleMethod.integral_prod_le_prod_rpow_card Finset.univ Finset.univ_nonempty fn hfn_nn
        hfn_cont
    have hprod_pt : ∀ t, (∏ j : Fin 4, fn j t) = u t ^ (4 - k) * v t ^ k := fun t ↦ by
      have hfn_eq : (∏ j : Fin 4, fn j t) =
          ∏ j : Fin 4, if j.val < 4 - k then u t else v t := by
        dsimp [fn]; simp only [ite_apply]
      rw [hfn_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard : #{i : Fin 4 | i.val < 4 - k} = 4 - k := by
        interval_cases k <;> decide
      have hcard' : #{i : Fin 4 | ¬ i.val < 4 - k} = k := by
        interval_cases k <;> decide
      rw [hcard, hcard']
    have hprod_rhs : (∏ j : Fin 4,
          (∫ t in (0 : ℝ)..1, (fn j t) ^ 4) ^ (1 / (4 : ℝ))) = A ^ (4 - k) * B ^ k := by
      have hconst : ∀ j : Fin 4,
          (∫ t in (0 : ℝ)..1, (fn j t) ^ 4) ^ (1 / (4 : ℝ)) = if j.val < 4 - k then A else B := by
        intro j; dsimp [fn]; split_ifs <;> [exact congrArg (· ^ (1 / 4 : ℝ)) hA_eq;
          exact congrArg (· ^ (1 / 4 : ℝ)) hB_eq]
      have hconst_prod :
          (∏ j : Fin 4, (∫ t in (0 : ℝ)..1, (fn j t) ^ 4) ^ (1 / (4 : ℝ))) =
            ∏ j : Fin 4, if j.val < 4 - k then A else B := Finset.prod_congr rfl fun j _ ↦ hconst j
      rw [hconst_prod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard : #{i : Fin 4 | i.val < 4 - k} = 4 - k := by interval_cases k <;> decide
      have hcard' : #{i : Fin 4 | ¬ i.val < 4 - k} = k := by interval_cases k <;> decide
      rw [hcard, hcard']
    simp_rw [hprod_pt, Finset.card_univ, Fintype.card_fin] at h_holder
    rw [Nat.cast_ofNat] at h_holder
    exact h_holder.trans_eq hprod_rhs
  have hsum_fg : ∫ t in (0 : ℝ)..1,
      ‖CircleMethod.fourierSum (fun n ↦ ((f n + g n : ℝ) : ℂ)) S t‖ ^ 4 ≤
      ∫ t in (0 : ℝ)..1, (u t + v t) ^ 4 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((CircleMethod.continuous_fourierSum _ _).norm.pow 4 |>.intervalIntegrable 0 1)
      ((hu_cont.add hv_cont).pow 4 |>.intervalIntegrable 0 1) fun t _ ↦ ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    have hlin : CircleMethod.fourierSum (fun n ↦ ((f n + g n : ℝ) : ℂ)) S t =
        CircleMethod.fourierSum (fun n ↦ (f n : ℂ)) S t +
          CircleMethod.fourierSum (fun n ↦ (g n : ℂ)) S t := by
      simp_rw [Complex.ofReal_add]
      exact CircleMethod.fourierSum_add _ _ S t
    rw [hlin]
    exact norm_add_le _ _
  have hexpand : (fun t : ℝ ↦ (u t + v t) ^ 4) =
      fun t ↦ u t ^ 4 + 4 * (u t ^ 3 * v t ^ 1) + 6 * (u t ^ 2 * v t ^ 2) +
        4 * (u t ^ 1 * v t ^ 3) + v t ^ 4 := funext fun t ↦ by ring
  have hint_exp : ∫ t in (0 : ℝ)..1, (u t + v t) ^ 4 ≤ (A + B) ^ 4 := by
    rw [hexpand]
    have hc : ∀ k ≤ 4, Continuous fun t : ℝ ↦ (u t) ^ (4 - k) * (v t) ^ k := fun _ _ ↦ by fun_prop
    have hi0 := (hc 0 (by omega)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have hi1 := ((hc 1 (by omega)).const_mul 4).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have hi2 := ((hc 2 (by omega)).const_mul 6).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have hi3 := ((hc 3 (by omega)).const_mul 4).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have hi4 := (hc 4 (by omega)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    simp only [Nat.reduceSub, pow_zero, mul_one, one_mul] at hi0 hi1 hi2 hi3 hi4
    rw [intervalIntegral.integral_add (by
          exact (((hi0.add hi1).add hi2).add hi3)) hi4,
      intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have h0 := hmix 0 (by omega)
    have h1 := hmix 1 (by omega)
    have h2 := hmix 2 (by omega)
    have h3 := hmix 3 (by omega)
    have h4 := hmix 4 (by omega)
    simp only [Nat.reduceSub, pow_zero, mul_one, one_mul] at h0 h1 h2 h3 h4
    have hrhs : (A + B) ^ 4 = A ^ 4 + 4 * (A ^ 3 * B ^ 1) + 6 * (A ^ 2 * B ^ 2) +
        4 * (A ^ 1 * B ^ 3) + B ^ 4 := by ring
    linarith
  have hE_le : addEnergyFn (fun x ↦ f x + g x) S ≤ (A + B) ^ 4 := by
    rw [← CircleMethod.integral_norm_fourierSum_pow_four_ofReal]
    exact hsum_fg.trans hint_exp
  have hAB_nn : 0 ≤ A + B := add_nonneg (Real.rpow_nonneg (addEnergyFn_nonneg hf) _)
    (Real.rpow_nonneg (addEnergyFn_nonneg hg) _)
  calc (addEnergyFn (fun x ↦ f x + g x) S) ^ (1 / 4 : ℝ)
      ≤ ((A + B) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow
        (addEnergyFn_nonneg fun x hx ↦ add_nonneg (hf x hx) (hg x hx)) hE_le (by positivity)
    _ = A + B := by
        rw [← Real.rpow_natCast (A + B) 4, ← Real.rpow_mul hAB_nn]
        norm_num

/-- Level-set $L^2$-to-indicator extraction: if $f : \alpha \to \mathbb{R}$ on $I$ satisfies
$\sum_{n \in I} f(n) \ge \delta |I|$ and $\sum_{n \in I} f(n)^2 \le |I|$ with $\delta > 0$,
then $A = \{n \in I \mid \delta / 2 \le f(n)\}$ has cardinality at least $(\delta^2 / 4) |I|$. -/
theorem exists_subset_card_ge_of_sum_ge_sum_sq_le {α : Type*} (I : Finset α) {f : α → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hf1 : δ * #I ≤ ∑ n ∈ I, f n) (hf2 : ∑ n ∈ I, f n ^ 2 ≤ #I) :
    ∃ A ⊆ I, (∀ n ∈ A, δ / 2 ≤ f n) ∧ (δ ^ 2 / 4) * #I ≤ #A := by
  classical
  let A := I.filter fun n ↦ δ / 2 ≤ f n
  refine ⟨A, Finset.filter_subset _ I, fun n hn ↦ (Finset.mem_filter.mp hn).2, ?_⟩
  have hsub : A ⊆ I := Finset.filter_subset (fun n ↦ δ / 2 ≤ f n) I
  have hsplit : ∑ n ∈ I, f n = ∑ n ∈ A, f n + ∑ n ∈ I \ A, f n := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hlow : ∑ n ∈ I \ A, f n ≤ (δ / 2) * #I := by
    calc ∑ n ∈ I \ A, f n
        ≤ ∑ _n ∈ I \ A, (δ / 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hnI, hnA⟩ := Finset.mem_sdiff.mp hn
          simp only [A, Finset.mem_filter, hnI, true_and, not_le] at hnA
          exact hnA.le
      _ = (δ / 2) * #(I \ A) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (δ / 2) * #I :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
            (by positivity)
  have hcs : (∑ n ∈ A, f n) ^ 2 ≤ (#A : ℝ) * ∑ n ∈ A, f n ^ 2 := by
    simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) f
  have hA_sum_sq : ∑ n ∈ A, f n ^ 2 ≤ #I :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun _ _ _ ↦ sq_nonneg _).trans
      hf2
  have hhalf : (δ / 2) * #I ≤ ∑ n ∈ A, f n := by linarith
  have hsq : ((δ / 2) * #I) ^ 2 ≤ (#A : ℝ) * #I := by
    calc ((δ / 2) * #I) ^ 2
        ≤ (∑ n ∈ A, f n) ^ 2 := by gcongr
      _ ≤ (#A : ℝ) * ∑ n ∈ A, f n ^ 2 := hcs
      _ ≤ (#A : ℝ) * #I := by gcongr
  by_cases hI : (#I : ℝ) = 0
  · simp [hI]
  · have hI_pos : 0 < (#I : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hI)
    have hmul : (δ ^ 2 / 4 * #I) * #I ≤ (#A : ℝ) * #I := by nlinarith
    exact le_of_mul_le_mul_right hmul hI_pos

end MinkowskiAndExtraction

end Finset

namespace Int

section BohrSet

/-- Centered symmetric integer Bohr set
$B_W(\Gamma, \rho) = \{n \in [-W, W] : \|\alpha n\| \le \rho \ \forall \alpha \in \Gamma\}$. -/
noncomputable def bohrFinset (W : ℤ) (Γ : Finset ℝ) (ρ : ℝ) : Finset ℤ :=
  (Finset.Icc (-W) W).filter fun n : ℤ ↦ ∀ α ∈ Γ, Real.distInt (α * n) ≤ ρ

/-- Definitional unfolding of `Int.bohrFinset`. -/
theorem bohrFinset_def (W : ℤ) (Γ : Finset ℝ) (ρ : ℝ) :
    bohrFinset W Γ ρ =
      (Finset.Icc (-W) W).filter fun n : ℤ ↦ ∀ α ∈ Γ, Real.distInt (α * n) ≤ ρ := rfl

/-- Membership characterization for `Int.bohrFinset`. -/
@[simp, grind =]
theorem mem_bohrFinset_iff {W : ℤ} {Γ : Finset ℝ} {ρ : ℝ} {n : ℤ} :
    n ∈ bohrFinset W Γ ρ ↔ -W ≤ n ∧ n ≤ W ∧ ∀ α ∈ Γ, Real.distInt (α * n) ≤ ρ := by
  simp only [bohrFinset, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Zero belongs to `Int.bohrFinset W Γ ρ` whenever $W \ge 0$ and $\rho \ge 0$. -/
theorem zero_mem_bohrFinset {W : ℤ} (hW : 0 ≤ W) (Γ : Finset ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ∈ bohrFinset W Γ ρ := by
  simp only [mem_bohrFinset_iff, Left.neg_nonpos_iff, hW, mul_zero, Int.cast_zero,
    Real.distInt_zero, hρ, implies_true, and_self]

/-- Symmetry $-n \in B_W(\Gamma, \rho) \iff n \in B_W(\Gamma, \rho)$. -/
theorem neg_mem_bohrFinset_iff {W : ℤ} {Γ : Finset ℝ} {ρ : ℝ} {n : ℤ} :
    -n ∈ bohrFinset W Γ ρ ↔ n ∈ bohrFinset W Γ ρ := by
  simp only [mem_bohrFinset_iff, neg_le_neg_iff, Int.cast_neg, mul_neg, Real.distInt_neg]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, h3⟩⟩

/-- Nonemptiness and positive cardinality of `Int.bohrFinset W Γ ρ` when $W \ge 0$ and
$\rho \ge 0$. -/
theorem bohrFinset_nonempty {W : ℤ} (hW : 0 ≤ W) (Γ : Finset ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohrFinset W Γ ρ).Nonempty :=
  ⟨0, zero_mem_bohrFinset hW Γ hρ⟩

/-- Monotonicity of `Int.bohrFinset` in width, frequency set, and radius. -/
theorem bohrFinset_mono {W₁ W₂ : ℤ} {Γ₁ Γ₂ : Finset ℝ} {ρ₁ ρ₂ : ℝ}
    (hW : W₁ ≤ W₂) (hΓ : Γ₂ ⊆ Γ₁) (hρ : ρ₁ ≤ ρ₂) :
    bohrFinset W₁ Γ₁ ρ₁ ⊆ bohrFinset W₂ Γ₂ ρ₂ := by
  intro n hn
  rw [mem_bohrFinset_iff] at hn ⊢
  exact ⟨by omega, by omega, fun α hα ↦ (hn.2.2 α (hΓ hα)).trans hρ⟩

/-- Pigeonhole cardinality lower bound for integer Bohr sets: for $M \in \mathbb{N}$ and
$\rho > 0$, letting $K = \max(1, \lceil 1/\rho \rceil)$, we have
$M + 1 \le K^{|\Gamma|} \cdot |B_M(\Gamma, \rho)|$. -/
theorem card_bohrFinset_ge_pigeonhole (M : ℕ) (Γ : Finset ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((M + 1 : ℕ) : ℝ) ≤ (max 1 ⌈1 / ρ⌉₊ : ℝ) ^ #Γ * #(bohrFinset (M : ℤ) Γ ρ) := by
  let K : ℕ := max 1 ⌈1 / ρ⌉₊
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hK_inv : 1 / (K : ℝ) ≤ ρ := by
    have hK_ge : 1 / ρ ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈1 / ρ⌉₊)
    have h1 : 1 / (K : ℝ) ≤ 1 / (1 / ρ) :=
      one_div_le_one_div_of_le (one_div_pos.mpr hρ) hK_ge
    simpa using h1
  let box : ℕ → (Γ → Fin K) := fun k γ ↦
    ⟨Nat.floor (Int.fract ((γ.val : ℝ) * k) * K), by
      have hnonneg : 0 ≤ Int.fract ((γ.val : ℝ) * k) * K :=
        mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg K)
      have hlt : Int.fract ((γ.val : ℝ) * k) * K < K := by
        simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one ((γ.val : ℝ) * k))
          (Nat.cast_pos.mpr hK_pos)
      exact (Nat.floor_lt hnonneg).mpr hlt⟩
  let dom : Finset ℕ := Finset.range (M + 1)
  have hbox_mem : ∀ k ∈ dom, box k ∈ (Finset.univ : Finset (Γ → Fin K)) :=
    fun _ _ ↦ Finset.mem_univ _
  have hbox_card : Fintype.card (Γ → Fin K) = K ^ #Γ := by
    simp [Fintype.card_fin]
  have h_univ_ne : (Finset.univ : Finset (Γ → Fin K)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hK_pos⟩, Finset.mem_univ _⟩
  have hpig : ∃ y ∈ (Finset.univ : Finset (Γ → Fin K)),
      #(dom) ≤ (Finset.univ : Finset (Γ → Fin K)).card * #{k ∈ dom | box k = y} := by
    by_contra! hlt
    have hsum_lt : ∑ y ∈ (Finset.univ : Finset (Γ → Fin K)),
        (Finset.univ : Finset (Γ → Fin K)).card * #{k ∈ dom | box k = y} <
        ∑ _y ∈ (Finset.univ : Finset (Γ → Fin K)), #dom :=
      Finset.sum_lt_sum_of_nonempty h_univ_ne fun y hy ↦ hlt y hy
    rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter] at hsum_lt
    simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_const, smul_eq_mul,
      mul_comm] at hsum_lt
    exact hsum_lt.false
  obtain ⟨y, _, hy⟩ := hpig
  let F : Finset ℕ := dom.filter fun k ↦ box k = y
  have hF_nonempty : F.Nonempty := by
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hcard : #dom = M + 1 := Finset.card_range (M + 1)
    have hF0 : #F = 0 := by rw [hF_empty, Finset.card_empty]
    simp only [F] at hF0
    rw [hF0, mul_zero, hcard] at hy
    omega
  let k₀ : ℕ := F.min' hF_nonempty
  have hk₀_mem : k₀ ∈ F := F.min'_mem hF_nonempty
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ℤ) - k₀) F :=
    fun _ _ _ _ h ↦ Int.ofNat.inj (sub_left_inj.mp h)
  have hmaps : Set.MapsTo (fun k : ℕ ↦ (k : ℤ) - k₀) F (bohrFinset (M : ℤ) Γ ρ) := by
    intro k hk
    dsimp only
    have hk_dom : k ∈ dom := (Finset.mem_filter.mp hk).1
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_dom)
    have hk₀_le : k₀ ≤ k := F.min'_le k hk
    rw [Finset.mem_coe, mem_bohrFinset_iff]
    refine ⟨by omega, by omega, fun α hα ↦ ?_⟩
    have hbox_eq : box k ⟨α, hα⟩ = box k₀ ⟨α, hα⟩ := by
      have h1 := (Finset.mem_filter.mp hk).2
      have h2 := (Finset.mem_filter.mp hk₀_mem).2
      exact congrFun (h1.trans h2.symm) ⟨α, hα⟩
    have hfl_eq : Nat.floor (Int.fract (α * k) * K) = Nat.floor (Int.fract (α * k₀) * K) :=
      Fin.mk.inj hbox_eq
    let b : ℕ := Nat.floor (Int.fract (α * k) * K)
    have hK_posR : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hb1 : (b : ℝ) ≤ Int.fract (α * k) * K :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hK_posR.le)
    have hb2 : Int.fract (α * k) * K < b + 1 := Nat.lt_floor_add_one _
    have hb3 : (b : ℝ) ≤ Int.fract (α * k₀) * K := by
      dsimp [b]; rw [hfl_eq]; exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hK_posR.le)
    have hb4 : Int.fract (α * k₀) * K < b + 1 := by
      dsimp [b]; rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have hdiff_abs : |Int.fract (α * k) - Int.fract (α * k₀)| ≤ 1 / (K : ℝ) := by
      rw [abs_le]
      have h1 : Int.fract (α * k) * K - Int.fract (α * k₀) * K ≤ 1 := by linarith
      have h2 : -(1 : ℝ) ≤ Int.fract (α * k) * K - Int.fract (α * k₀) * K := by linarith
      constructor
      · rw [show -(1 / (K : ℝ)) = (-1) / K by ring, div_le_iff₀ hK_posR]
        linarith
      · rw [le_div_iff₀ hK_posR]
        linarith
    have hcast : α * ((k : ℤ) - k₀ : ℤ) =
        (Int.fract (α * k) - Int.fract (α * k₀)) + ((⌊α * k⌋ - ⌊α * k₀⌋ : ℤ) : ℝ) := by
      have h1 := Int.fract_add_floor (α * k)
      have h2 := Int.fract_add_floor (α * k₀)
      push_cast; linarith
    calc Real.distInt (α * ((k : ℤ) - k₀ : ℤ))
        = Real.distInt (Int.fract (α * k) - Int.fract (α * k₀)) := by
          rw [hcast, Real.distInt_add_intCast]
      _ ≤ |Int.fract (α * k) - Int.fract (α * k₀) - (0 : ℤ)| :=
          Real.distInt_le_abs_sub_int _ 0
      _ = |Int.fract (α * k) - Int.fract (α * k₀)| := by simp
      _ ≤ 1 / (K : ℝ) := hdiff_abs
      _ ≤ ρ := hK_inv
  have hcard_le : #F ≤ #(bohrFinset M Γ ρ) := Finset.card_le_card_of_injOn _ hmaps hinj
  have hy_nat : M + 1 ≤ K ^ #Γ * #(bohrFinset M Γ ρ) := by
    have hdom : #dom = M + 1 := Finset.card_range (M + 1)
    have hcardF : (Finset.univ : Finset (Γ → Fin K)).card = K ^ #Γ := by
      rw [Finset.card_univ, hbox_card]
    rw [hdom, hcardF] at hy
    exact hy.trans (Nat.mul_le_mul_left _ hcard_le)
  exact_mod_cast hy_nat

end BohrSet

end Int

namespace CircleMethod

section WellSpacedExtraction

/-- Finite-grid extraction of a well-spaced covering subset modulo $1$: given $N \ge 1$ and any
subset $S_{\mathrm{spec}} \subseteq [0, 1)$, there exists a finite subset
$\Gamma \subseteq S_{\mathrm{spec}}$ that is $\frac{3}{4N}$-well-spaced modulo $1$
(`LargeSieve.IsWellSpacedModOne`) and covers every point of $S_{\mathrm{spec}}$ within $1/N$ in
`Real.distInt`. -/
theorem exists_wellSpacedModOne_cover_Ico {N : ℕ} (hN : 1 ≤ N)
    (Sspec : Set ℝ) (hS : Sspec ⊆ Set.Ico 0 1) :
    ∃ Γ : Finset ℝ,
      (∀ γ ∈ Γ, γ ∈ Sspec) ∧
      LargeSieve.IsWellSpacedModOne (3 / (4 * (N : ℝ))) (fun i : Γ ↦ i.val) ∧
      (∀ α ∈ Sspec, ∃ γ ∈ Γ, Real.distInt (α - γ) ≤ 1 / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let d₀ : ℝ := 3 / (4 * (N : ℝ))
  let pickBin : ℕ → Option ℝ := fun k ↦
    if h : ∃ α ∈ Sspec, α ∈ Set.Ico ((k : ℝ) / (4 * N)) (((k + 1 : ℕ) : ℝ) / (4 * N)) then
      some h.choose
    else none
  let Q : List ℝ := (List.range (4 * N)).filterMap pickBin
  have hQ_mem : ∀ q ∈ Q, q ∈ Sspec := by
    intro q hq
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hq
    dsimp [pickBin] at hk
    split_ifs at hk with h
    · cases hk
      exact h.choose_spec.1
  have hQ_cover : ∀ α ∈ Sspec, ∃ q ∈ Q, Real.distInt (α - q) ≤ 1 / (4 * (N : ℝ)) := by
    intro α hα
    obtain ⟨hα0, hα1⟩ := hS hα
    let k : ℕ := ⌊α * (4 * N)⌋₊
    have hk_lt : k < 4 * N := by
      have hmul : α * (4 * N) < (4 * N : ℕ) := by
        simpa [one_mul, Nat.cast_mul, Nat.cast_ofNat] using
          mul_lt_mul_of_pos_right hα1 (by positivity : (0 : ℝ) < 4 * N)
      exact (Nat.floor_lt (mul_nonneg hα0 (by positivity))).mpr hmul
    have hk_in : α ∈ Set.Ico ((k : ℝ) / (4 * N)) (((k + 1 : ℕ) : ℝ) / (4 * N)) := by
      have h1 : (k : ℝ) ≤ α * (4 * N) := Nat.floor_le (mul_nonneg hα0 (by positivity))
      have h2 : α * (4 * N) < (k + 1 : ℕ) := by
        simpa using Nat.lt_floor_add_one (α * (4 * N))
      exact ⟨(div_le_iff₀ (by positivity)).mpr h1, (lt_div_iff₀ (by positivity)).mpr h2⟩
    have hex : ∃ β ∈ Sspec, β ∈ Set.Ico ((k : ℝ) / (4 * N)) (((k + 1 : ℕ) : ℝ) / (4 * N)) :=
      ⟨α, hα, hk_in⟩
    let q : ℝ := hex.choose
    have hq_spec := hex.choose_spec
    have hq_mem : q ∈ Q := by
      refine List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk_lt, ?_⟩
      simp only [pickBin, hex, ↓reduceDIte]
      rfl
    have hq_abs : |α - q| ≤ 1 / (4 * (N : ℝ)) := by
      obtain ⟨hq0, hq1⟩ := hq_spec.2
      obtain ⟨ha0, ha1⟩ := hk_in
      rw [abs_le]
      have hsub : (((k + 1 : ℕ) : ℝ) / (4 * N)) - ((k : ℝ) / (4 * N)) = 1 / (4 * N) := by
        push_cast; ring
      exact ⟨by linarith, by linarith⟩
    refine ⟨q, hq_mem, (Real.distInt_le_abs_sub_int _ 0).trans ?_⟩
    simpa using hq_abs
  have recStep : ∀ (L : List ℝ), (∀ q ∈ L, q ∈ Q) →
      ∃ acc : List ℝ,
        (∀ γ ∈ acc, γ ∈ Q) ∧
        (∀ γ₁ ∈ acc, ∀ γ₂ ∈ acc, γ₁ ≠ γ₂ → d₀ ≤ Real.distInt (γ₁ - γ₂)) ∧
        (∀ q ∈ L, ∃ γ ∈ acc, Real.distInt (q - γ) ≤ d₀) := by
    intro L hLQ
    induction L with
    | nil =>
      exact ⟨[], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    | cons a L ih =>
      obtain ⟨acc, haccQ, hacc_ws, hacc_cov⟩ :=
        ih fun q hq ↦ hLQ q (List.mem_cons_of_mem a hq)
      have haQ : a ∈ Q := hLQ a List.mem_cons_self
      by_cases hadd : ∀ γ ∈ acc, d₀ ≤ Real.distInt (a - γ)
      · refine ⟨a :: acc, ?_, ?_, ?_⟩
        · intro γ hγ
          rcases List.mem_cons.mp hγ with rfl | hγ_acc
          · exact haQ
          · exact haccQ γ hγ_acc
        · intro γ₁ hγ₁ γ₂ hγ₂ hne
          rcases List.mem_cons.mp hγ₁ with rfl | h1 <;>
            rcases List.mem_cons.mp hγ₂ with rfl | h2
          · exact absurd rfl hne
          · exact hadd γ₂ h2
          · rw [Real.distInt_sub_comm]; exact hadd γ₁ h1
          · exact hacc_ws γ₁ h1 γ₂ h2 hne
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqL
          · exact ⟨q, List.mem_cons_self, by rw [sub_self, Real.distInt_zero]; positivity⟩
          · obtain ⟨γ, hγ, hdist⟩ := hacc_cov q hqL
            exact ⟨γ, List.mem_cons_of_mem a hγ, hdist⟩
      · push Not at hadd
        obtain ⟨γ₀, hγ₀, hlt⟩ := hadd
        refine ⟨acc, haccQ, hacc_ws, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqL
        · exact ⟨γ₀, hγ₀, hlt.le⟩
        · exact hacc_cov q hqL
  obtain ⟨acc, haccQ, hacc_ws, hacc_cov⟩ := recStep Q fun _ h ↦ h
  refine ⟨acc.toFinset, fun γ hγ ↦ hQ_mem γ (haccQ γ (List.mem_toFinset.mp hγ)), ?_, ?_⟩
  · rw [LargeSieve.isWellSpacedModOne_iff]
    intro i j hij
    exact hacc_ws i.val (List.mem_toFinset.mp i.property) j.val (List.mem_toFinset.mp j.property)
      (fun heq ↦ hij (Subtype.ext heq))
  · intro α hα
    obtain ⟨q, hqQ, hαq⟩ := hQ_cover α hα
    obtain ⟨γ, hγ_acc, hqγ⟩ := hacc_cov q hqQ
    refine ⟨γ, List.mem_toFinset.mpr hγ_acc, ?_⟩
    calc Real.distInt (α - γ)
        ≤ Real.distInt (α - q) + Real.distInt (q - γ) := Real.distInt_sub_le α q γ
      _ ≤ 1 / (4 * (N : ℝ)) + 3 / (4 * (N : ℝ)) := add_le_add hαq hqγ
      _ = 1 / (N : ℝ) := by ring

end WellSpacedExtraction

end CircleMethod
