module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.BanachLocalTheory.DeregowskaLewandowska
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Grünbaum's Two-Dimensional Hilbert Projection Bound and the Chalmers–Lewicki Theorem

This module develops projection-constant bounds and extremal witnesses in low dimensions under
standard Lean axioms, culminating in the Chalmers–Lewicki two-dimensional maximal projection
constant theorem:

1. **Dimension-`≤ 1` projection constants**:
   Over `𝕜 ∈ {ℝ, ℂ}`, every subspace or normed space of dimension at most `1` has relative and
   absolute projection constant at most `1`, with exact equality `= 1` in dimension `1`.
2. **Grünbaum two-dimensional real Hilbert projection bound (`1960`)**:
   Using discrete `N`-point Fourier frames on the unit semicircle, Hahn–Banach coordinate functional
   extensions, polar angle representation, and `1`-Lipschitz Riemann-sum comparison against the
   `π`-periodic integral `∫_0^π |cos(t - α)| dt = 2`, every isometric copy of
   `EuclideanSpace ℝ (Fin 2)` in an arbitrary real normed space `X` has relative projection constant
   `≤ 4 / π`, and every real inner product space `E` of dimension `≤ 2` satisfies `λ_ℝ(E) ≤ 4 / π`.
3. **Zero-sum `ℓ_1^{n+1}(ℝ)` hyperplanes and dimension-`3` sharpness**:
   For every `n : ℕ`, the `n`-dimensional zero-sum hyperplane `H_n = ker(∑_{i=0}^n x_i)` inside
   `ℓ_1^{n+1}(ℝ)` has exact relative projection constant `2n / (n + 1)`. Specializing to `n = 2`
   gives a `2`-dimensional space with `λ_ℝ(H_2) ≥ 4 / 3`, while `n = 3` gives a `3`-dimensional
   space with `λ_ℝ(H_3) ≥ 3 / 2 > 4 / 3`, proving sharpness of `dim_ℝ E ≤ 2`.
4. **Chalmers–Lewicki maximal two-dimensional projection constant theorem and consequences**:
   Combining universal `ℓ_∞` reduction, the Chalmers–Lewicki / Foucart–Skrzypek Gram-sum trace
   characterization, and the Deręgowska–Lewandowska planar evaluation `maxProjConst 2 = 4 / 3`,
   `NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds` establishes `λ_ℝ(E) ≤ 4 / 3`
   for `dim_ℝ E ≤ 2`, yielding `λ_ℝ(M, X) ≤ 4 / 3`, existence of projections of norm `< c` for
   every `c > 4 / 3`, and exact attainment `λ_ℝ(H_2) = 4 / 3`.

## Main declarations

- `Submodule.relativeProjectionConstant_le_one_of_finrank_le_one`,
  `Submodule.relativeProjectionConstant_eq_one_of_finrank_eq_one`,
  `NormedSpace.projectionConstant_le_one_of_finrank_le_one`,
  `NormedSpace.projectionConstant_eq_one_of_finrank_eq_one`: dimension-`≤ 1` bounds and exact
  dimension-`1` evaluations.
- `Submodule.exists_retraction_range_euclidean_fin_two`,
  `Submodule.relativeProjectionConstant_le_four_div_pi_of_linearIsometry_euclidean_fin_two`,
  `NormedSpace.projectionConstant_le_four_div_pi_of_innerProductSpace_finrank_le_two`: Grünbaum's
  `4 / π` bound for isometric copies of `ℓ_2^2(ℝ)` and real inner product spaces of dimension
  `≤ 2`.
- `Submodule.exists_finrank_eq_and_relativeProjectionConstant_eq_two_mul_div_add_one`,
  `NormedSpace.exists_finrank_two_four_thirds_le_projectionConstant`,
  `NormedSpace.exists_finrank_three_three_halves_le_projectionConstant`,
  `NormedSpace.exists_finrank_three_four_thirds_lt_projectionConstant`: `ℓ_1^{n+1}(ℝ)` zero-sum
  hyperplane evaluations, `4 / 3` lower witness in dimension `2`, and `3 / 2 > 4 / 3` dimension-`3`
  counterexample.
- `NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds`: Chalmers–Lewicki theorem
  (`λ_ℝ(E) ≤ 4 / 3` for `Module.finrank ℝ E ≤ 2`).
- `Submodule.relativeProjectionConstant_le_four_thirds_of_finrank_le_two`,
  `Submodule.exists_projection_norm_lt_of_finrank_le_two`,
  `NormedSpace.exists_finrank_two_projectionConstant_eq_four_thirds`: relative projection bounds,
  existence of `< c` retractions for `c > 4 / 3`, and exact attainment `= 4 / 3` in dimension `2`.

## References

* Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, arXiv:2102.07609
  (2021) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Module Set
open scoped ENNReal NNReal RealInnerProductSpace

universe u v w

/-! ### Part 1: Dimension-`≤ 1` Bounds, Grünbaum's `4 / π` Bound, and `ℓ_1` Witnesses -/

section DimOne

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Over `𝕜 ∈ {ℝ, ℂ}`, every subspace `M` of dimension `Module.finrank 𝕜 M ≤ 1` has relative
projection constant at most `1`. -/
theorem Submodule.relativeProjectionConstant_le_one_of_finrank_le_one {X : Type w}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {M : Submodule 𝕜 X} [FiniteDimensional 𝕜 M]
    (h : Module.finrank 𝕜 M ≤ 1) :
    M.relativeProjectionConstant ≤ 1 :=
  M.relativeProjectionConstant_le_sqrt_finrank.trans
    (ENNReal.ofReal_le_one.2 (Real.sqrt_le_one.2 (by exact_mod_cast h)))

/-- Over `𝕜 ∈ {ℝ, ℂ}`, every `1`-dimensional subspace `M` has relative projection constant equal
to `1`. -/
theorem Submodule.relativeProjectionConstant_eq_one_of_finrank_eq_one {X : Type w}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {M : Submodule 𝕜 X} [FiniteDimensional 𝕜 M]
    (h : Module.finrank 𝕜 M = 1) :
    M.relativeProjectionConstant = 1 := by
  have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ h
  exact le_antisymm (M.relativeProjectionConstant_le_one_of_finrank_le_one h.le)
    M.one_le_relativeProjectionConstant

/-- Over `𝕜 ∈ {ℝ, ℂ}`, every finite-dimensional normed space `E` with `Module.finrank 𝕜 E ≤ 1` has
absolute projection constant at most `1`. -/
theorem NormedSpace.projectionConstant_le_one_of_finrank_le_one {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (h : Module.finrank 𝕜 E ≤ 1) :
    NormedSpace.projectionConstant 𝕜 E ≤ 1 :=
  (NormedSpace.projectionConstant_le_sqrt_finrank E).trans
    (ENNReal.ofReal_le_one.2 (Real.sqrt_le_one.2 (by exact_mod_cast h)))

/-- Over `𝕜 ∈ {ℝ, ℂ}`, every `1`-dimensional normed space `E` (`Module.finrank 𝕜 E = 1`) has
absolute projection constant equal to `1`. -/
theorem NormedSpace.projectionConstant_eq_one_of_finrank_eq_one {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (h : Module.finrank 𝕜 E = 1) :
    NormedSpace.projectionConstant 𝕜 E = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
  exact le_antisymm (NormedSpace.projectionConstant_le_one_of_finrank_le_one h.le)
    NormedSpace.one_le_projectionConstant

end DimOne

section GrunbaumHilbert

/-- Exact `N`-point discrete Fourier trigonometric sums `∑ cos(2 k π / N) = 0` and
`∑ sin(2 k π / N) = 0` for `2 ≤ N`. -/
private theorem sum_cos_and_sin_two_mul_pi_div_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    (∑ k : Fin N, Real.cos (2 * ((k : ℝ) * Real.pi / (N : ℝ))) = 0) ∧
      (∑ k : Fin N, Real.sin (2 * ((k : ℝ) * Real.pi / (N : ℝ))) = 0) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (N : ℂ))
  have hζ_pow : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul]
    have hmul : (N : ℂ) * (2 * ↑Real.pi * Complex.I / (N : ℂ)) = 2 * ↑Real.pi * Complex.I :=
      mul_div_cancel₀ _ hN_ne
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpiI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (2 * ↑Real.pi * Complex.I : ℂ) = ↑(n * (N : ℤ)) * (2 * ↑Real.pi * Complex.I) := by
      calc (2 * ↑Real.pi * Complex.I : ℂ)
          = (2 * ↑Real.pi * Complex.I / (N : ℂ)) * (N : ℂ) := (div_mul_cancel₀ _ hN_ne).symm
        _ = (↑n * (2 * ↑Real.pi * Complex.I)) * (N : ℂ) := by rw [hn]
        _ = ↑(n * (N : ℤ)) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    have hcast : ((1 : ℤ) : ℂ) = ((n * (N : ℤ) : ℤ) : ℂ) := by
      apply mul_right_cancel₀ hpiI
      simpa using hmul
    have hint : (1 : ℤ) = n * (N : ℤ) := Int.cast_injective hcast
    rcases le_or_gt n 0 with hn0 | hn0
    · have : n * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (by positivity)
      omega
    · have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
      have : (2 : ℤ) ≤ n * (N : ℤ) := by nlinarith
      omega
  have hgeom : ∑ k : Fin N, ζ ^ (k : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hterm : ∀ k : Fin N,
      ζ ^ (k : ℕ) = Complex.exp (↑(2 * ((k : ℝ) * Real.pi / (N : ℝ))) * Complex.I) := fun k ↦ by
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hsum_exp :
      ∑ k : Fin N, Complex.exp (↑(2 * ((k : ℝ) * Real.pi / (N : ℝ))) * Complex.I) = 0 := by
    simpa [hterm] using hgeom
  refine ⟨?_, ?_⟩
  · have hre := congrArg Complex.re hsum_exp
    rw [Complex.re_sum, Complex.zero_re] at hre
    exact (Finset.sum_congr rfl fun k _ ↦ (Complex.exp_ofReal_mul_I_re _).symm).trans hre
  · have him := congrArg Complex.im hsum_exp
    rw [Complex.im_sum, Complex.zero_im] at him
    exact (Finset.sum_congr rfl fun k _ ↦ (Complex.exp_ofReal_mul_I_im _).symm).trans him

/-- Exact discrete tight-frame reconstruction identity on `EuclideanSpace ℝ (Fin 2)` for `2 ≤ N`:
for `u_k = (cos(k π / N), sin(k π / N))`, `(2 / N) • ∑_{k=0}^{N-1} ⟪u_k, y⟫ • u_k = y`. -/
private theorem two_div_smul_sum_inner_smul_unitCircle {N : ℕ} (hN : 2 ≤ N)
    (y : EuclideanSpace ℝ (Fin 2)) :
    let u : Fin N → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / (N : ℝ)),
        Real.sin ((k : ℝ) * Real.pi / (N : ℝ))]
    (2 / (N : ℝ)) • ∑ k : Fin N, ⟪u k, y⟫ • u k = y := by
  intro u
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hcos2, hsin2⟩ := sum_cos_and_sin_two_mul_pi_div_eq_zero hN
  set θ : Fin N → ℝ := fun k ↦ (k : ℝ) * Real.pi / (N : ℝ)
  have hcos_sq : ∑ k : Fin N, Real.cos (θ k) ^ 2 = (N : ℝ) / 2 := by
    have hid : ∀ k : Fin N, Real.cos (θ k) ^ 2 = 1 / 2 + Real.cos (2 * θ k) / 2 := fun k ↦ by
      linarith [Real.cos_two_mul (θ k)]
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hcos2]
    simp [div_eq_mul_inv]
  have hsin_sq : ∑ k : Fin N, Real.sin (θ k) ^ 2 = (N : ℝ) / 2 := by
    have hid : ∀ k : Fin N, Real.sin (θ k) ^ 2 = 1 - Real.cos (θ k) ^ 2 := fun k ↦
      Real.sin_sq (θ k)
    simp_rw [hid, Finset.sum_sub_distrib, hcos_sq]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hcos_sin : ∑ k : Fin N, Real.cos (θ k) * Real.sin (θ k) = 0 := by
    have hid : ∀ k : Fin N, Real.cos (θ k) * Real.sin (θ k) = Real.sin (2 * θ k) / 2 := fun k ↦ by
      linarith [Real.sin_two_mul (θ k)]
    simp_rw [hid, ← Finset.sum_div]
    rw [hsin2, zero_div]
  have hinner : ∀ k : Fin N, ⟪u k, y⟫ = Real.cos (θ k) * y.ofLp 0 + Real.sin (θ k) * y.ofLp 1 :=
    fun k ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [u, θ, mul_comm]
  have h0 : ((2 / (N : ℝ)) • ∑ k : Fin N, ⟪u k, y⟫ • u k).ofLp 0 = y.ofLp 0 := by
    have hlhs : ((2 / (N : ℝ)) • ∑ k : Fin N, ⟪u k, y⟫ • u k).ofLp 0 =
        (2 / (N : ℝ)) * ∑ k : Fin N, ⟪u k, y⟫ * Real.cos (θ k) := by
      simp [u, θ]
    have hrew : (∑ k : Fin N, ⟪u k, y⟫ * Real.cos (θ k)) =
        y.ofLp 0 * (∑ k : Fin N, Real.cos (θ k) ^ 2) +
          y.ofLp 1 * (∑ k : Fin N, Real.cos (θ k) * Real.sin (θ k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinner k]
      ring
    rw [hlhs, hrew, hcos_sq, hcos_sin]
    field_simp
    ring
  have h1 : ((2 / (N : ℝ)) • ∑ k : Fin N, ⟪u k, y⟫ • u k).ofLp 1 = y.ofLp 1 := by
    have hlhs : ((2 / (N : ℝ)) • ∑ k : Fin N, ⟪u k, y⟫ • u k).ofLp 1 =
        (2 / (N : ℝ)) * ∑ k : Fin N, ⟪u k, y⟫ * Real.sin (θ k) := by
      simp [u, θ]
    have hrew : (∑ k : Fin N, ⟪u k, y⟫ * Real.sin (θ k)) =
        y.ofLp 0 * (∑ k : Fin N, Real.cos (θ k) * Real.sin (θ k)) +
          y.ofLp 1 * (∑ k : Fin N, Real.sin (θ k) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinner k]
      ring
    rw [hlhs, hrew, hcos_sin, hsin_sq]
    field_simp
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Polar representation of any nonzero planar vector `w : EuclideanSpace ℝ (Fin 2)` as
`‖w‖ • (cos α, sin α)`. -/
private theorem exists_angle_of_euclidean_fin_two (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ α : ℝ, w.ofLp 0 = ‖w‖ * Real.cos α ∧ w.ofLp 1 = ‖w‖ * Real.sin α := by
  by_cases hw : w = 0
  · refine ⟨0, ?_, ?_⟩ <;> simp [hw]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  set a : ℝ := w.ofLp 0 / ‖w‖
  set b : ℝ := w.ofLp 1 / ‖w‖
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hsq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = ‖w‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    dsimp [a, b]
    rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero 2 hw_pos.ne')]
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hcos : Real.cos (Real.arccos a) = a := Real.cos_arccos ha1 ha2
  have hsin : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨Real.arccos a, ?_, ?_⟩
    · rw [hcos]; exact (mul_div_cancel₀ _ hw_pos.ne').symm
    · rw [hsin, abs_of_nonneg hb]; exact (mul_div_cancel₀ _ hw_pos.ne').symm
  · refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, hcos]; exact (mul_div_cancel₀ _ hw_pos.ne').symm
    · rw [Real.sin_neg, hsin, abs_of_neg hb, neg_neg]
      exact (mul_div_cancel₀ _ hw_pos.ne').symm

/-- Exact evaluation `∫ t in 0..π, |cos(t - α)| = 2` for every phase shift `α : ℝ`. -/
private theorem intervalIntegral_abs_cos_sub_zero_pi (α : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, |Real.cos (t - α)|) = 2 := by
  have hper : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) Real.pi := fun u ↦ by
    simp [Real.cos_add_pi]
  calc (∫ t in (0 : ℝ)..Real.pi, |Real.cos (t - α)|)
      = ∫ u in (0 - α)..(Real.pi - α), |Real.cos u| :=
        intervalIntegral.integral_comp_sub_right (fun u ↦ |Real.cos u|) α
    _ = ∫ u in (-α)..(-α + Real.pi), |Real.cos u| := by
        rw [zero_sub, sub_eq_neg_add]
    _ = ∫ u in (-Real.pi / 2)..(-Real.pi / 2 + Real.pi), |Real.cos u| :=
        hper.intervalIntegral_add_eq (-α) (-Real.pi / 2)
    _ = ∫ u in (-Real.pi / 2)..(Real.pi / 2), |Real.cos u| := by
        congr 2; ring
    _ = ∫ u in (-Real.pi / 2)..(Real.pi / 2), Real.cos u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)] at hu
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩)
    _ = 2 := by
        rw [integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_two]
        norm_num

/-- Riemann-sum upper bound `(2 / N) * ∑_{k=0}^{N-1} |cos(k π / N - α)| ≤ 4 / π + 2 π / N` for
`1 ≤ N` and any phase `α : ℝ`. -/
private theorem two_div_mul_sum_abs_cos_le {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    (2 / (N : ℝ)) * ∑ k : Fin N, |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)| ≤
      4 / Real.pi + 2 * Real.pi / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  set h : ℝ := Real.pi / (N : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos hN_pos
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have ha_succ : ∀ k : ℕ, a (k + 1) = a k + h := fun k ↦ by
    dsimp [a]; push_cast; ring
  have hcont : Continuous (fun t : ℝ ↦ |Real.cos (t - α)|) := by fun_prop
  have hstep : ∀ k : ℕ,
      h * |Real.cos (a k - α)| ≤
        (∫ t in (a k)..(a (k + 1)), |Real.cos (t - α)|) + h ^ 2 := fun k ↦ by
    have hab : a k ≤ a (k + 1) := by rw [ha_succ]; linarith
    have hmono : ∀ t ∈ Set.Icc (a k) (a (k + 1)),
        |Real.cos (a k - α)| ≤ |Real.cos (t - α)| + h := by
      intro t ht
      have hdiff : |Real.cos (a k - α)| - |Real.cos (t - α)| ≤ h := by
        calc |Real.cos (a k - α)| - |Real.cos (t - α)|
            ≤ |(|Real.cos (a k - α)| - |Real.cos (t - α)|)| := le_abs_self _
          _ ≤ |Real.cos (a k - α) - Real.cos (t - α)| := abs_abs_sub_abs_le_abs_sub _ _
          _ ≤ |(a k - α) - (t - α)| := Real.abs_cos_sub_cos_le _ _
          _ = |a k - t| := by ring_nf
          _ = t - a k := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.1)]
          _ ≤ h := by linarith [ht.2, ha_succ k]
      linarith
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ |Real.cos (a k - α)|) volume (a k) (a (k + 1)) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ |Real.cos (t - α)|) volume (a k) (a (k + 1)) :=
      hcont.intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun _ : ℝ ↦ h) volume (a k) (a (k + 1)) :=
      intervalIntegrable_const
    have hij := intervalIntegral.integral_mono_on hab hint1 (hint2.add hint3) hmono
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint2 hint3,
      intervalIntegral.integral_const] at hij
    have hlen : a (k + 1) - a k = h := by linarith [ha_succ k]
    simpa [hlen, smul_eq_mul, sq] using hij
  have hsum_step :
      h * (∑ k : Fin N, |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)|) ≤
        (∫ t in (0 : ℝ)..Real.pi, |Real.cos (t - α)|) + (N : ℝ) * h ^ 2 := by
    have hfin_range : (∑ k : Fin N, |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)|) =
        ∑ k ∈ Finset.range N, |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)| :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)|) N
    rw [hfin_range, Finset.mul_sum]
    have h1 : (∑ k ∈ Finset.range N, h * |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)|) ≤
        ∑ k ∈ Finset.range N, ((∫ t in (a k)..(a (k + 1)), |Real.cos (t - α)|) + h ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa [a, h, mul_div_assoc] using hstep k
    rw [Finset.sum_add_distrib,
      intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hcont.intervalIntegrable _ _,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have ha0 : a 0 = 0 := by simp [a]
    have haN : a N = Real.pi := by
      dsimp [a, h]
      exact mul_div_cancel₀ _ hN_pos.ne'
    rwa [ha0, haN] at h1
  rw [intervalIntegral_abs_cos_sub_zero_pi] at hsum_step
  have hmul := mul_le_mul_of_nonneg_left hsum_step (by positivity : 0 ≤ 2 / Real.pi)
  have hlhs : (2 / Real.pi) * (h * ∑ k : Fin N, |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)|) =
      (2 / (N : ℝ)) * ∑ k : Fin N, |Real.cos ((k : ℝ) * Real.pi / (N : ℝ) - α)| := by
    dsimp [h]
    field_simp [Real.pi_ne_zero, hN_pos.ne']
  have hrhs : (2 / Real.pi) * (2 + (N : ℝ) * h ^ 2) = 4 / Real.pi + 2 * Real.pi / (N : ℝ) := by
    dsimp [h]
    field_simp [Real.pi_ne_zero, hN_pos.ne']
    ring
  linarith

/-- **Grünbaum's discrete Fourier retraction onto isometric copies of `ℓ_2^2(ℝ)`.** For every real
normed space `X`, every linear isometry `j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] X`, and every integer
`2 ≤ N`, there exists a continuous linear retraction `P : X →L[ℝ] LinearMap.range j.toLinearMap`
fixing `LinearMap.range j.toLinearMap` pointwise with operator norm
`‖P‖ ≤ 4 / Real.pi + 2 * Real.pi / N`. -/
theorem Submodule.exists_retraction_range_euclidean_fin_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] X) {N : ℕ} (hN : 2 ≤ N) :
    ∃ P : X →L[ℝ] LinearMap.range j.toLinearMap,
      (∀ y : LinearMap.range j.toLinearMap, P y = y) ∧
        ‖P‖ ≤ 4 / Real.pi + 2 * Real.pi / (N : ℝ) := by
  let M : Submodule ℝ X := LinearMap.range j.toLinearMap
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] M := j.equivRange
  let θ : Fin N → ℝ := fun k ↦ (k : ℝ) * Real.pi / (N : ℝ)
  let u : Fin N → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 ![Real.cos (θ k), Real.sin (θ k)]
  have hu_norm : ∀ k : Fin N, ‖u k‖ = 1 := fun k ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [u, Real.cos_sq_add_sin_sq]
  let f : Fin N → StrongDual ℝ M :=
    fun k ↦ (innerSL ℝ (u k)).comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hf_le : ∀ k : Fin N, ‖f k‖ ≤ 1 := fun k ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    change ‖⟪u k, e.symm y⟫‖ ≤ 1 * ‖y‖
    calc ‖⟪u k, e.symm y⟫‖
        ≤ ‖u k‖ * ‖e.symm y‖ := norm_inner_le_norm _ _
      _ = 1 * ‖y‖ := by rw [hu_norm k, e.symm.norm_map]
  choose φ hφ hφ_norm using fun k : Fin N ↦ exists_extension_norm_eq M (f k)
  have hφ_le : ∀ k : Fin N, ‖φ k‖ ≤ 1 := fun k ↦ (hφ_norm k).trans_le (hf_le k)
  let Q : X →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 / (N : ℝ)) • ∑ k : Fin N, (φ k).smulRight (u k)
  have hQ_apply : ∀ x : X, Q x = (2 / (N : ℝ)) • ∑ k : Fin N, (φ k x) • u k := fun x ↦ by
    simp [Q]
  let P : X →L[ℝ] M := e.toLinearIsometry.toContinuousLinearMap.comp Q
  have hP_retract : ∀ y : M, P y = y := fun y ↦ by
    change e (Q y) = y
    rw [hQ_apply y]
    have hsum : (∑ k : Fin N, (φ k y) • u k) = ∑ k : Fin N, ⟪u k, e.symm y⟫ • u k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hφ k y]; rfl
    rw [hsum]
    have hframe := two_div_smul_sum_inner_smul_unitCircle hN (e.symm y)
    dsimp only at hframe
    change e ((2 / (N : ℝ)) • ∑ k : Fin N, ⟪u k, e.symm y⟫ • u k) = y
    rw [hframe, e.apply_symm_apply]
  refine ⟨P, hP_retract, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hPx_norm : ‖P x‖ = ‖Q x‖ := e.norm_map (Q x)
  rw [hPx_norm]
  set w : EuclideanSpace ℝ (Fin 2) := Q x
  obtain ⟨α, hw0, hw1⟩ := exists_angle_of_euclidean_fin_two w
  let vα : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α, Real.sin α]
  have hw_inner : ‖w‖ = ⟪w, vα⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [vα, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
      hw0, hw1]
    calc ‖w‖ = ‖w‖ * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = _ := by ring
  have hQ_inner : ⟪w, vα⟫ = (2 / (N : ℝ)) * ∑ k : Fin N, (φ k x) * Real.cos (θ k - α) := by
    dsimp only [w]
    rw [hQ_apply x, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, vα, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
      Real.cos_sub]
    ring
  have hterm_le : ∀ k : Fin N,
      (φ k x) * Real.cos (θ k - α) ≤ |Real.cos (θ k - α)| * ‖x‖ := fun k ↦ by
    have hφx : |φ k x| ≤ ‖x‖ := by
      calc |φ k x| = ‖φ k x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ k‖ * ‖x‖ := (φ k).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hφ_le k) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    calc (φ k x) * Real.cos (θ k - α)
        ≤ |(φ k x) * Real.cos (θ k - α)| := le_abs_self _
      _ = |φ k x| * |Real.cos (θ k - α)| := abs_mul _ _
      _ ≤ ‖x‖ * |Real.cos (θ k - α)| :=
          mul_le_mul_of_nonneg_right hφx (abs_nonneg _)
      _ = |Real.cos (θ k - α)| * ‖x‖ := mul_comm _ _
  calc ‖w‖ = ⟪w, vα⟫ := hw_inner
    _ = (2 / (N : ℝ)) * ∑ k : Fin N, (φ k x) * Real.cos (θ k - α) := hQ_inner
    _ ≤ (2 / (N : ℝ)) * ∑ k : Fin N, |Real.cos (θ k - α)| * ‖x‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_le k) (by positivity)
    _ = ((2 / (N : ℝ)) * ∑ k : Fin N, |Real.cos (θ k - α)|) * ‖x‖ := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ (4 / Real.pi + 2 * Real.pi / (N : ℝ)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (two_div_mul_sum_abs_cos_le (by omega) α) (norm_nonneg x)

/-- **Grünbaum's two-dimensional Hilbert relative projection bound (`1960`).** Every isometric image
of `EuclideanSpace ℝ (Fin 2)` in a real normed space `X` has relative projection constant at most
`ENNReal.ofReal (4 / Real.pi)`. -/
theorem Submodule.relativeProjectionConstant_le_four_div_pi_of_linearIsometry_euclidean_fin_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] X) :
    (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤
      ENNReal.ofReal (4 / Real.pi) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  set N : ℕ := max 2 (⌈2 * Real.pi / (ε : ℝ)⌉₊ + 1)
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hN_gt : 2 * Real.pi / (ε : ℝ) < (N : ℝ) := by
    have hceil : 2 * Real.pi / (ε : ℝ) ≤ (⌈2 * Real.pi / (ε : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hmax : (⌈2 * Real.pi / (ε : ℝ)⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 2 (⌈2 * Real.pi / (ε : ℝ)⌉₊ + 1)
    linarith
  have herr : 2 * Real.pi / (N : ℝ) ≤ (ε : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_iff₀ hN_pos]
    have := (div_lt_iff₀ hε_real).1 hN_gt
    linarith
  obtain ⟨P, hP, hP_norm⟩ := Submodule.exists_retraction_range_euclidean_fin_two j hN2
  calc (LinearMap.range j.toLinearMap).relativeProjectionConstant
      ≤ ‖P‖ₑ := Submodule.relativeProjectionConstant_le_of_retraction P hP
    _ = ENNReal.ofReal ‖P‖ := (ofReal_norm P).symm
    _ ≤ ENNReal.ofReal (4 / Real.pi + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (hP_norm.trans (by linarith))
    _ = ENNReal.ofReal (4 / Real.pi) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-- **Grünbaum's absolute projection constant bound for real Hilbert spaces of dimension `≤ 2`.**
Every finite-dimensional real inner product space `E` with `Module.finrank ℝ E ≤ 2` satisfies
`NormedSpace.projectionConstant ℝ E ≤ ENNReal.ofReal (4 / Real.pi)`. -/
theorem NormedSpace.projectionConstant_le_four_div_pi_of_innerProductSpace_finrank_le_two
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E ≤ 2) :
    NormedSpace.projectionConstant ℝ E ≤ ENNReal.ofReal (4 / Real.pi) := by
  rcases (show Module.finrank ℝ E ≤ 1 ∨ Module.finrank ℝ E = 2 by omega) with h1 | h2
  · refine (NormedSpace.projectionConstant_le_one_of_finrank_le_one h1).trans ?_
    exact ENNReal.one_le_ofReal.2 ((one_le_div Real.pi_pos).2 Real.pi_le_four)
  · rw [NormedSpace.projectionConstant_le_iff]
    intro X _ _ j
    let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E :=
      ((stdOrthonormalBasis ℝ E).reindex (finCongr h2)).repr.symm
    have hrange : LinearMap.range (j.comp U.toLinearIsometry).toLinearMap =
        LinearMap.range j.toLinearMap := by
      ext x
      simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨U u, hu⟩, fun ⟨y, hy⟩ ↦ ⟨U.symm y, by simpa using hy⟩⟩
    rw [← hrange]
    exact Submodule.relativeProjectionConstant_le_four_div_pi_of_linearIsometry_euclidean_fin_two
      (j.comp U.toLinearIsometry)

end GrunbaumHilbert

section L1Hyperplanes

private def zeroSumLinearFunctional (n : ℕ) : PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ ∑ i : Fin (n + 1), x.ofLp i
    map_add' := fun x y ↦ Finset.sum_add_distrib
    map_smul' := fun r x ↦ by
      change ∑ i : Fin (n + 1), r * x.ofLp i = r * ∑ i : Fin (n + 1), x.ofLp i
      rw [Finset.mul_sum] }

private lemma relativeProjectionConstant_zeroSumHyperplane_le (n : ℕ) :
    (LinearMap.ker (zeroSumLinearFunctional n)).relativeProjectionConstant ≤
      ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 1)) := by
  let X := PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ)
  let φ := zeroSumLinearFunctional n
  let M : Submodule ℝ X := LinearMap.ker φ
  have hmem : ∀ u : X, u ∈ M ↔ ∑ i : Fin (n + 1), u.ofLp i = 0 := fun _ ↦ Iff.rfl
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let e : Fin (n + 1) → X := fun k ↦ WithLp.toLp 1 (Pi.single k (1 : ℝ))
  let c₀ : X := WithLp.toLp 1 (fun _ ↦ 1 / ((n : ℝ) + 1))
  let Q_lin : X →ₗ[ℝ] X := LinearMap.id - φ.smulRight c₀
  have hQ_ofLp : ∀ (x : X) (j : Fin (n + 1)),
      (Q_lin x).ofLp j = x.ofLp j - (∑ i : Fin (n + 1), x.ofLp i) / ((n : ℝ) + 1) :=
    fun x j ↦ by
      change x.ofLp j - (∑ i : Fin (n + 1), x.ofLp i) * (1 / ((n : ℝ) + 1)) = _
      ring
  have hQ_basis : ∀ k : Fin (n + 1), ‖Q_lin (e k)‖ = 2 * (n : ℝ) / ((n : ℝ) + 1) := fun k ↦ by
    rw [PiLp.norm_eq_of_L1]
    have hsum_ek : (∑ i : Fin (n + 1), (e k).ofLp i) = 1 := by simp [e, Pi.single_apply]
    have hcoord : ∀ j : Fin (n + 1),
        ‖(Q_lin (e k)).ofLp j‖ =
          if j = k then (n : ℝ) / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 1) := fun j ↦ by
      rw [Real.norm_eq_abs, hQ_ofLp (e k) j, hsum_ek]
      by_cases hjk : j = k
      · subst hjk
        simp only [e, Pi.single_eq_same, ↓reduceIte]
        have hsub : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
          field_simp [hn1_pos.ne']
          ring
        rw [hsub, abs_of_nonneg (by positivity)]
      · simp only [e, Pi.single_eq_of_ne hjk, zero_sub, abs_neg, hjk, ↓reduceIte]
        exact abs_of_nonneg (by positivity)
    simp_rw [hcoord]
    rw [Fintype.sum_eq_add_sum_compl k]
    simp only [↓reduceIte]
    have hcompl : ∑ x ∈ ({k}ᶜ : Finset (Fin (n + 1))),
        (if x = k then (n : ℝ) / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 1)) =
          (n : ℝ) * (1 / ((n : ℝ) + 1)) := by
      have hcongr : ∑ x ∈ ({k}ᶜ : Finset (Fin (n + 1))),
          (if x = k then (n : ℝ) / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 1)) =
            ∑ _ ∈ ({k}ᶜ : Finset (Fin (n + 1))), (1 / ((n : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_compl, Finset.mem_singleton] at hx
        simp [hx]
      rw [hcongr, Finset.sum_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hcompl]
    ring
  have hQ_bound : ∀ x : X, ‖Q_lin x‖ ≤ (2 * (n : ℝ) / ((n : ℝ) + 1)) * ‖x‖ := fun x ↦ by
    have hx_decomp : x = ∑ k : Fin (n + 1), x.ofLp k • e k := by
      apply (WithLp.linearEquiv 1 ℝ (Fin (n + 1) → ℝ)).injective
      ext j
      simp [map_sum, e, Pi.single_apply]
    calc ‖Q_lin x‖
        = ‖∑ k : Fin (n + 1), x.ofLp k • Q_lin (e k)‖ := by
          conv_lhs => rw [hx_decomp]
          rw [map_sum]
          simp [map_smul]
      _ ≤ ∑ k : Fin (n + 1), ‖x.ofLp k • Q_lin (e k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin (n + 1), ‖x.ofLp k‖ * (2 * (n : ℝ) / ((n : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, hQ_basis k]
      _ = (2 * (n : ℝ) / ((n : ℝ) + 1)) * ‖x‖ := by
          rw [← Finset.sum_mul, mul_comm, PiLp.norm_eq_of_L1]
  let Q : X →L[ℝ] X := Q_lin.mkContinuous (2 * (n : ℝ) / ((n : ℝ) + 1)) hQ_bound
  have hQ_mem : ∀ x : X, Q x ∈ M := fun x ↦ by
    rw [hmem]
    have hrew : (∑ j : Fin (n + 1), (Q x).ofLp j) =
        ∑ j : Fin (n + 1), (x.ofLp j - (∑ i : Fin (n + 1), x.ofLp i) / ((n : ℝ) + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ hQ_ofLp x j
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ hn1_pos.ne', sub_self]
  let P : X →L[ℝ] M := Q.codRestrict M hQ_mem
  have hP_retract : ∀ y : M, P y = y := fun y ↦ by
    apply Subtype.ext
    ext j
    have hy0 : ∑ i : Fin (n + 1), y.val.ofLp i = 0 := (hmem y.val).1 y.property
    have hj : (P y).val.ofLp j = y.val.ofLp j - (∑ i : Fin (n + 1), y.val.ofLp i) / ((n : ℝ) + 1) :=
      hQ_ofLp y.val j
    rw [hj, hy0, zero_div, sub_zero]
  have hP_norm : ‖P‖ ≤ 2 * (n : ℝ) / ((n : ℝ) + 1) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    exact hQ_bound x
  refine (Submodule.relativeProjectionConstant_le_of_retraction P hP_retract).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hP_norm

private lemma le_relativeProjectionConstant_zeroSumHyperplane (n : ℕ) :
    ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 1)) ≤
      (LinearMap.ker (zeroSumLinearFunctional n)).relativeProjectionConstant := by
  let X := PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ)
  let φ := zeroSumLinearFunctional n
  let M : Submodule ℝ X := LinearMap.ker φ
  have hmem : ∀ u : X, u ∈ M ↔ ∑ i : Fin (n + 1), u.ofLp i = 0 := fun _ ↦ Iff.rfl
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let e : Fin (n + 1) → X := fun i ↦ WithLp.toLp 1 (Pi.single i (1 : ℝ))
  have he_norm : ∀ i : Fin (n + 1), ‖e i‖ = 1 := fun i ↦ by
    rw [PiLp.norm_eq_of_L1]
    simp [e, Pi.single_apply, apply_ite abs]
  have hdiff_mem : ∀ i : Fin (n + 1), e 0 - e i ∈ M := fun i ↦ by
    rw [LinearMap.mem_ker, map_sub]
    have he_φ : ∀ k : Fin (n + 1), φ (e k) = 1 := fun k ↦ by
      change ∑ j : Fin (n + 1), (e k).ofLp j = 1
      simp [e, Pi.single_apply]
    rw [he_φ 0, he_φ i, sub_self]
  set u₀ : X := (P (e 0)).val
  have hu₀_sum : ∑ j : Fin (n + 1), u₀.ofLp j = 0 := (hmem u₀).1 (P (e 0)).property
  have hPe_eq : ∀ i : Fin (n + 1), (P (e i)).val = u₀ - e 0 + e i := fun i ↦ by
    have hfix := congrArg Subtype.val (hP ⟨e 0 - e i, hdiff_mem i⟩)
    rw [map_sub, Submodule.coe_sub] at hfix
    change u₀ - (P (e i)).val = e 0 - e i at hfix
    ext j
    have hj := congrArg (fun z : X ↦ z.ofLp j) hfix
    change u₀.ofLp j - (P (e i)).val.ofLp j = (e 0).ofLp j - (e i).ofLp j at hj
    change (P (e i)).val.ofLp j = u₀.ofLp j - (e 0).ofLp j + (e i).ofLp j
    linarith
  have hcol_lb : ∀ j : Fin (n + 1),
      (if j = 0 then (n : ℝ) else 1) + (1 - (n : ℝ)) * u₀.ofLp j ≤
        ∑ i : Fin (n + 1), |(P (e i)).val.ofLp j| := fun j ↦ by
    have hrew : ∀ i : Fin (n + 1),
        |(P (e i)).val.ofLp j| = |u₀.ofLp j - (e 0).ofLp j + (e i).ofLp j| := fun i ↦ by
      rw [hPe_eq i]; rfl
    simp_rw [hrew]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Fintype.sum_eq_add_sum_compl 0]
      simp only [↓reduceIte, e, Pi.single_eq_same]
      have h0_term : u₀.ofLp 0 ≤ |u₀.ofLp 0 - 1 + 1| := by
        simpa using le_abs_self (u₀.ofLp 0)
      have hcompl_lb : (n : ℝ) * (1 - u₀.ofLp 0) ≤
          ∑ i ∈ ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))),
            |u₀.ofLp 0 - 1 + (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) 0| := by
        have hcard : (({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))).card : ℝ) = (n : ℝ) := by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_compl, Finset.mem_singleton] at hi
        have hne : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
        rw [Pi.single_eq_of_ne hne, add_zero]
        linarith [neg_le_abs (u₀.ofLp 0 - 1)]
      linarith
    · rw [Fintype.sum_eq_add_sum_compl j]
      simp only [hj0, ↓reduceIte, e]
      rw [Pi.single_eq_of_ne hj0, Pi.single_eq_same, sub_zero]
      have hj_term : u₀.ofLp j + 1 ≤ |u₀.ofLp j + 1| := le_abs_self _
      have hcompl_lb : (n : ℝ) * (-u₀.ofLp j) ≤
          ∑ i ∈ ({j}ᶜ : Finset (Fin (n + 1))),
            |u₀.ofLp j + (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j| := by
        have hcard : (({j}ᶜ : Finset (Fin (n + 1))).card : ℝ) = (n : ℝ) := by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_compl, Finset.mem_singleton] at hi
        have hne : j ≠ i := Ne.symm hi
        rw [Pi.single_eq_of_ne hne, add_zero]
        exact neg_le_abs (u₀.ofLp j)
      linarith
  have htot_lb : 2 * (n : ℝ) ≤ ∑ i : Fin (n + 1), ‖(P (e i)).val‖ := by
    have hnorm_sum : (∑ i : Fin (n + 1), ‖(P (e i)).val‖) =
        ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), |(P (e i)).val.ofLp j| := by
      simp_rw [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
      exact Finset.sum_comm
    rw [hnorm_sum]
    calc 2 * (n : ℝ)
        = (∑ j : Fin (n + 1), if j = 0 then (n : ℝ) else 1) +
            (1 - (n : ℝ)) * ∑ j : Fin (n + 1), u₀.ofLp j := by
          rw [hu₀_sum, mul_zero, add_zero, Fintype.sum_eq_add_sum_compl 0]
          simp only [↓reduceIte]
          have hcompl : (∑ x ∈ ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))),
              (if x = 0 then (n : ℝ) else 1)) = (n : ℝ) := by
            have hcongr : (∑ x ∈ ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))),
                (if x = 0 then (n : ℝ) else 1)) =
                  ∑ _ ∈ ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [Finset.mem_compl, Finset.mem_singleton] at hx
              simp [hx]
            rw [hcongr, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
              Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          rw [hcompl]
          ring
      _ = ∑ j : Fin (n + 1),
            ((if j = 0 then (n : ℝ) else 1) + (1 - (n : ℝ)) * u₀.ofLp j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), |(P (e i)).val.ofLp j| :=
          Finset.sum_le_sum fun j _ ↦ hcol_lb j
  have htot_ub : (∑ i : Fin (n + 1), ‖(P (e i)).val‖) ≤ ((n : ℝ) + 1) * ‖P‖ := by
    have hterm : ∀ i : Fin (n + 1), ‖(P (e i)).val‖ ≤ ‖P‖ := fun i ↦ by
      simpa [he_norm i] using P.le_opNorm (e i)
    calc (∑ i : Fin (n + 1), ‖(P (e i)).val‖)
        ≤ ∑ _ : Fin (n + 1), ‖P‖ := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((n : ℝ) + 1) * ‖P‖ := by simp [nsmul_eq_mul]
  have hP_ge : 2 * (n : ℝ) / ((n : ℝ) + 1) ≤ ‖P‖ := by
    rw [div_le_iff₀ hn1_pos]
    linarith
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hP_ge

/-- **Exact relative projection constant of the zero-sum hyperplane in `ℓ_1^{n+1}(ℝ)` (`1960`).**
For every `n : ℕ`, the zero-sum hyperplane `H_n = ker(∑_{i=0}^n x_i)` inside
`PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ)` is finite-dimensional of dimension `n` and satisfies
`H_n.relativeProjectionConstant = ENNReal.ofReal (2 * n / (n + 1))`. -/
theorem Submodule.exists_finrank_eq_and_relativeProjectionConstant_eq_two_mul_div_add_one
    (n : ℕ) :
    ∃ M : Submodule ℝ (PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ)),
      FiniteDimensional ℝ M ∧ Module.finrank ℝ M = n ∧
        M.relativeProjectionConstant = ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 1)) := by
  let X := PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ)
  have : FiniteDimensional ℝ X :=
    (WithLp.linearEquiv 1 ℝ (Fin (n + 1) → ℝ)).symm.finiteDimensional
  let φ : X →ₗ[ℝ] ℝ := zeroSumLinearFunctional n
  let M : Submodule ℝ X := LinearMap.ker φ
  have hrange_top : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨WithLp.toLp 1 (Pi.single 0 r), ?_⟩
    change ∑ i : Fin (n + 1), (Pi.single (0 : Fin (n + 1)) r : Fin (n + 1) → ℝ) i = r
    simp [Pi.single_apply]
  have hdim_X : Module.finrank ℝ X = n + 1 := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin (n + 1) → ℝ)).finrank_eq, Module.finrank_fin_fun]
  have hdim_M : Module.finrank ℝ M = n := by
    have hrn : Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ M = Module.finrank ℝ X :=
      LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self, hdim_X] at hrn
    omega
  exact ⟨M, inferInstance, hdim_M, le_antisymm
    (relativeProjectionConstant_zeroSumHyperplane_le n)
    (le_relativeProjectionConstant_zeroSumHyperplane n)⟩

/-- **`2`-dimensional witness with projection constant `≥ 4 / 3`. (under standard Lean axioms)** The
  zero-sum hyperplane
`M₂ = ker(x₀ + x₁ + x₂) ≤ ℓ_1^3(ℝ)` has `Module.finrank ℝ M₂ = 2` and
`ENNReal.ofReal (4 / 3) ≤ NormedSpace.projectionConstant ℝ M₂`. -/
theorem NormedSpace.exists_finrank_two_four_thirds_le_projectionConstant :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E),
      Module.finrank ℝ E = 2 ∧ ENNReal.ofReal (4 / 3) ≤ NormedSpace.projectionConstant ℝ E := by
  obtain ⟨M₂, hfd, hdim, hrel⟩ :=
    Submodule.exists_finrank_eq_and_relativeProjectionConstant_eq_two_mul_div_add_one 2
  refine ⟨M₂, inferInstance, inferInstance, hfd, hdim, ?_⟩
  have hval : (2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1)) = 4 / 3 := by norm_num
  rw [hval] at hrel
  exact hrel.symm.trans_le M₂.relativeProjectionConstant_le_projectionConstant

/-- **`3`-dimensional witness with projection constant `≥ 3 / 2`. (under standard Lean axioms)** The
  zero-sum hyperplane
`M₃ = ker(x₀ + x₁ + x₂ + x₃) ≤ ℓ_1^4(ℝ)` has `Module.finrank ℝ M₃ = 3` and
`ENNReal.ofReal (3 / 2) ≤ NormedSpace.projectionConstant ℝ M₃`. -/
theorem NormedSpace.exists_finrank_three_three_halves_le_projectionConstant :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E),
      Module.finrank ℝ E = 3 ∧ ENNReal.ofReal (3 / 2) ≤ NormedSpace.projectionConstant ℝ E := by
  obtain ⟨M₃, hfd, hdim, hrel⟩ :=
    Submodule.exists_finrank_eq_and_relativeProjectionConstant_eq_two_mul_div_add_one 3
  refine ⟨M₃, inferInstance, inferInstance, hfd, hdim, ?_⟩
  have hval : (2 * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1)) = 3 / 2 := by norm_num
  rw [hval] at hrel
  exact hrel.symm.trans_le M₃.relativeProjectionConstant_le_projectionConstant

/-- **Sharpness of `Module.finrank ℝ E ≤ 2` for the `4 / 3` projection constant bound.** There
exists a `3`-dimensional real normed space `E` with
`ENNReal.ofReal (4 / 3) < NormedSpace.projectionConstant ℝ E`. -/
theorem NormedSpace.exists_finrank_three_four_thirds_lt_projectionConstant :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E),
      Module.finrank ℝ E = 3 ∧ ENNReal.ofReal (4 / 3) < NormedSpace.projectionConstant ℝ E := by
  obtain ⟨E, instG, instS, instFD, hdim, hge⟩ :=
    NormedSpace.exists_finrank_three_three_halves_le_projectionConstant
  refine ⟨E, instG, instS, instFD, hdim, lt_of_lt_of_le ?_ hge⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

end L1Hyperplanes

/-! ### Part 2: Chalmers–Lewicki Maximal Two-Dimensional Projection Constant Theorem -/

namespace NormedSpace

/-- **Chalmers–Lewicki Maximal Two-Dimensional Projection Constant Theorem (`2009/2010`).** Every
finite-dimensional real normed space `E` of dimension at most `2` (`Module.finrank ℝ E ≤ 2`) has
absolute projection constant at most `4 / 3`:
`NormedSpace.projectionConstant ℝ E ≤ ENNReal.ofReal (4 / 3)`.

References:
- B. L. Chalmers and G. Lewicki, *Two-dimensional real spaces have projection constants `≤ 4/3`*,
  Studia Math. 200 (2010), 103–129; and *Symmetric spaces with maximal projection constant*,
  J. Funct. Anal. 257 (2009), 553–592.
- G. Basso, *Computation of maximal projection constants*, J. Funct. Anal. 277 (2019), 3560–3585.
- K. Deręgowska and M. Lewandowska, *A simple proof of the Grünbaum conjecture*,
  J. Funct. Anal. 285 (2023), 110026.
- Conjectured by B. Grünbaum, *Projection constants*, Trans. Amer. Math. Soc. 95 (1960), 451–465. -/
theorem chalmers_lewicki_projectionConstant_le_four_thirds (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2) :
    NormedSpace.projectionConstant ℝ E ≤ ENNReal.ofReal (4 / 3) := by
  rcases (show Module.finrank ℝ E ≤ 1 ∨ Module.finrank ℝ E = 2 by omega) with h1 | h2
  · exact (projectionConstant_le_one_of_finrank_le_one h1).trans
      (ENNReal.one_le_ofReal.2 (by norm_num))
  · rw [← ENNReal.ofReal_toReal (projectionConstant_lt_top_of_finiteDimensional (𝕜 := ℝ) E).ne]
    exact ENNReal.ofReal_le_ofReal
      ((projectionConstant_toReal_le_maxProjConst h2).trans_eq maxProjConst_two)

end NormedSpace

namespace Submodule

/-- **Relative two-dimensional projection constant bound (`≤ 4 / 3`).** Every subspace `M` of a real
normed space `X` with `Module.finrank ℝ M ≤ 2` satisfies
`M.relativeProjectionConstant ≤ ENNReal.ofReal (4 / 3)`. -/
theorem relativeProjectionConstant_le_four_thirds_of_finrank_le_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (M : Submodule ℝ X) [FiniteDimensional ℝ M]
    (hdim : Module.finrank ℝ M ≤ 2) :
    M.relativeProjectionConstant ≤ ENNReal.ofReal (4 / 3) :=
  M.relativeProjectionConstant_le_projectionConstant.trans
    (NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds M hdim)

/-- **Existence of projections onto `≤ 2`-dimensional real subspaces (`‖P‖ < c` for `c > 4 / 3`).**
For every subspace `M` of a real normed space `X` with `Module.finrank ℝ M ≤ 2` and every real
constant `4 / 3 < c`, there exists a continuous linear retraction `P : X →L[ℝ] M` fixing `M`
pointwise with `‖P‖ < c`. -/
theorem exists_projection_norm_lt_of_finrank_le_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (M : Submodule ℝ X) [FiniteDimensional ℝ M]
    (hdim : Module.finrank ℝ M ≤ 2) {c : ℝ} (hc : 4 / 3 < c) :
    ∃ P : X →L[ℝ] M, (∀ y : M, P y = y) ∧ ‖P‖ < c := by
  have hc_pos : 0 < c := by linarith
  have hlt : M.relativeProjectionConstant < ENNReal.ofReal c :=
    (M.relativeProjectionConstant_le_four_thirds_of_finrank_le_two hdim).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hc_pos).2 hc)
  obtain ⟨P, hP, hP_norm⟩ := M.relativeProjectionConstant_lt_iff.1 hlt
  rw [← ofReal_norm] at hP_norm
  exact ⟨P, hP, (ENNReal.ofReal_lt_ofReal_iff hc_pos).1 hP_norm⟩

end Submodule

namespace NormedSpace

/-- **Sharpness and exact attainment of the `4 / 3` projection constant in dimension `2`.**
Combining `NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds` with the zero-sum
hyperplane in `ℓ_1^3(ℝ)` yields a `2`-dimensional real normed space `E` with
`NormedSpace.projectionConstant ℝ E = ENNReal.ofReal (4 / 3)`. -/
theorem exists_finrank_two_projectionConstant_eq_four_thirds :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E),
      Module.finrank ℝ E = 2 ∧ NormedSpace.projectionConstant ℝ E = ENNReal.ofReal (4 / 3) := by
  obtain ⟨E, instG, instS, instFD, hdim, hge⟩ :=
    exists_finrank_two_four_thirds_le_projectionConstant
  exact ⟨E, instG, instS, instFD, hdim,
    le_antisymm (chalmers_lewicki_projectionConstant_le_four_thirds E hdim.le) hge⟩

end NormedSpace
