module

public import PaperLib.Analysis.Semigroups.Observability.Basic
public import PaperLib.Analysis.Semigroups.Spectral

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Resolvent.Complex

/-!
# Hautus Observability Tests and the Russell–Weiss Criterion for Semigroups

This module develops the Hautus observability theory for complex-linear `C₀`-semigroups on complex
Hilbert spaces `X` (state) and `Y` (output), proved under standard Lean axioms:

* **Perturbed half-plane Hautus test from Lyapunov inequalities**:
  `exists_halfPlaneHautus_of_lyapunovIneq_add`,
  `satisfiesHalfPlaneHautusTest_of_lyapunovIneq_of_eq_add`, and
  `satisfiesHalfPlaneHautusTest_of_isExactObservableInfiniteTime_of_infiniteTimeAdmissible` derive
  the half-plane Hautus test for bounded perturbations `A₀ + G` from a Lyapunov inequality
  (or from infinite-time exact observability and admissibility).
* **Spectral-strip contradiction sequence**:
  `exists_hautus_counterexample_seq_of_halfPlaneHautusTest` isolates an approximate-eigenfunction
  sequence in a vertical strip `a ≤ Re s ≤ b < 0` with vanishing observation when a uniformly
  exponentially stable semigroup satisfies the half-plane Hautus test but fails the full Hautus
  test.
* **Russell–Weiss criterion**:
  `isApproxObservableInfiniteTime_of_isUniformlyExponentiallyStable_of_satisfiesHautusTest` proves
  that for a uniformly exponentially stable complex-linear `C₀`-semigroup with graph-bounded
  observation `C`, the Hautus test implies infinite-time approximate observability.
* **Witnesses and sharpness**:
  `not_satisfiesHautusTest_zero_observation`,
  `expShift_one_complex_approxObservable_via_hautus`, and
  `expShift_one_complex_halfPlaneHautus_zero_observation`.

## References

* Birgit Jacob, Hans Zwart, *Observability for port-Hamiltonian systems*, arXiv:2104.12364
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace ComplexConjugate

namespace SemigroupObservability

open TauCeti.Semigroups

/-! ### Section 1: Perturbed Half-Plane Hautus Test from Lyapunov Inequality -/

section LyapunovPerturbation

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

omit [CompleteSpace X] in
private lemma re_inner_selfAdjoint_add_le {L : X →L[ℂ] X}
    (hcoerc : ∀ v : X, 0 ≤ (⟪v, L v⟫_ℂ).re) (a b : X) :
    (⟪a + b, L (a + b)⟫_ℂ).re ≤ 2 * (⟪a, L a⟫_ℂ).re + 2 * (⟪b, L b⟫_ℂ).re := by
  have hpara : ⟪a + b, L (a + b)⟫_ℂ + ⟪a - b, L (a - b)⟫_ℂ =
      2 * ⟪a, L a⟫_ℂ + 2 * ⟪b, L b⟫_ℂ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hre := congrArg Complex.re hpara
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hre
  linarith [hcoerc (a - b)]

omit [CompleteSpace X] in
private lemma re_inner_selfAdjoint_le_norm {L : X →L[ℂ] X} (v : X) :
    (⟪v, L v⟫_ℂ).re ≤ ‖L‖ * ‖v‖ ^ 2 := by
  calc
    (⟪v, L v⟫_ℂ).re ≤ ‖⟪v, L v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖L v‖ := norm_inner_le_norm v (L v)
    _ ≤ ‖v‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg v)
    _ = ‖L‖ * ‖v‖ ^ 2 := by ring

omit [CompleteSpace X] in
private lemma inner_selfAdjoint_imag_smul_zero {L : X →L[ℂ] X} (ω : ℝ) (v : X) :
    ⟪v, L (((ω : ℂ) * Complex.I) • v)⟫_ℂ + ⟪((ω : ℂ) * Complex.I) • v, L v⟫_ℂ = 0 := by
  simp only [map_smul, inner_smul_right, inner_smul_left, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- A coercive Lyapunov inequality for `(A₀, C₀)` implies the half-plane Hautus test for every
bounded additive perturbation `A₀ + G` (`G : X →L[ℂ] X`). -/
theorem exists_halfPlaneHautus_of_lyapunovIneq_add
    (A₀ : X →ₗ.[ℂ] X) (C₀ : A₀.domain →ₗ[ℂ] Y) (L : X →L[ℂ] X) (δ : ℝ)
    (hL : SatisfiesLyapunovIneq A₀ C₀ L δ) (G : X →L[ℂ] X) :
    ∃ α > (0 : ℝ), ∃ m > (0 : ℝ), ∀ s : ℂ, s.re < -α → ∀ x : A₀.domain,
      m * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤
        ‖s • (x : X) - (A₀ x + G (x : X))‖ ^ 2 + |s.re| * ‖C₀ x‖ ^ 2 := by
  rw [satisfiesLyapunovIneq_iff] at hL
  rcases hL with ⟨hL_sa, hδ, hcoerc, hineq⟩
  have hnn : ∀ v : X, 0 ≤ (⟪v, L v⟫_ℂ).re := fun v ↦
    (mul_nonneg hδ.le (sq_nonneg ‖v‖)).trans (hcoerc v)
  let K : ℝ := max (2 * ‖L‖) 1
  have hK_ge_one : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge_one
  have hK_ge_2L : 2 * ‖L‖ ≤ K := le_max_left _ _
  let α : ℝ := Real.sqrt ((4 * ‖L‖ * ‖G‖ ^ 2 + 1) / δ)
  let m : ℝ := δ / (2 * K)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (by positivity) hδ)
  have hm_pos : 0 < m := div_pos hδ (by positivity)
  refine ⟨α, hα_pos, m, hm_pos, fun s hs x ↦ ?_⟩
  let r : ℝ := s.re
  let ω : ℝ := s.im
  let v : X := (x : X)
  let w : X := A₀ x
  have hr_neg : r < 0 := hs.trans (neg_lt_zero.mpr hα_pos)
  have hr_abs : |r| = -r := abs_of_neg hr_neg
  have hsplit_vec : s • v - w = (r : ℂ) • v - (w - ((ω : ℂ) * Complex.I) • v) := by
    have hs_eq : s = (r : ℂ) + (ω : ℂ) * Complex.I := (Complex.re_add_im s).symm
    conv_lhs => rw [hs_eq]
    rw [add_smul]
    abel
  let a : X := (r : ℂ) • v
  let b : X := w - ((ω : ℂ) * Complex.I) • v
  have hq_expand : (⟪s • v - w, L (s • v - w)⟫_ℂ).re =
      r ^ 2 * (⟪v, L v⟫_ℂ).re +
        (-r) * (⟪w, L v⟫_ℂ + ⟪L v, w⟫_ℂ).re + (⟪b, L b⟫_ℂ).re := by
    have hinner : ⟪a - b, L (a - b)⟫_ℂ =
        ⟪a, L a⟫_ℂ - (⟪a, L b⟫_ℂ + ⟪b, L a⟫_ℂ) + ⟪b, L b⟫_ℂ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    have ha : ⟪a, L a⟫_ℂ = ((r ^ 2 : ℝ) : ℂ) * ⟪v, L v⟫_ℂ := by
      simp only [a, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast
      ring
    have hcross : ⟪a, L b⟫_ℂ + ⟪b, L a⟫_ℂ = (r : ℂ) * (⟪w, L v⟫_ℂ + ⟪L v, w⟫_ℂ) := by
      have hsym : ⟪v, L w⟫_ℂ = ⟪L v, w⟫_ℂ := (hL_sa.isSymmetric v w).symm
      have hvb : ⟪v, L b⟫_ℂ + ⟪b, L v⟫_ℂ = ⟪w, L v⟫_ℂ + ⟪L v, w⟫_ℂ := by
        calc
          ⟪v, L (w - ((ω : ℂ) * Complex.I) • v)⟫_ℂ +
              ⟪w - ((ω : ℂ) * Complex.I) • v, L v⟫_ℂ
              = (⟪v, L w⟫_ℂ + ⟪w, L v⟫_ℂ) -
                  (⟪v, L (((ω : ℂ) * Complex.I) • v)⟫_ℂ +
                    ⟪((ω : ℂ) * Complex.I) • v, L v⟫_ℂ) := by
                  simp only [map_sub, inner_sub_left, inner_sub_right]
                  ring
          _ = ⟪w, L v⟫_ℂ + ⟪L v, w⟫_ℂ := by
                  rw [inner_selfAdjoint_imag_smul_zero ω v, sub_zero, hsym, add_comm]
      calc
        ⟪a, L b⟫_ℂ + ⟪b, L a⟫_ℂ = (r : ℂ) * (⟪v, L b⟫_ℂ + ⟪b, L v⟫_ℂ) := by
            simp only [a, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            ring
        _ = (r : ℂ) * (⟪w, L v⟫_ℂ + ⟪L v, w⟫_ℂ) := by rw [hvb]
    rw [hsplit_vec]
    change (⟪a - b, L (a - b)⟫_ℂ).re = _
    rw [hinner, ha, hcross]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hq_lower : δ * r ^ 2 * ‖v‖ ^ 2 - |r| * ‖C₀ x‖ ^ 2 ≤ (⟪s • v - w, L (s • v - w)⟫_ℂ).re := by
    have h1 : δ * r ^ 2 * ‖v‖ ^ 2 ≤ r ^ 2 * (⟪v, L v⟫_ℂ).re := by
      calc
        δ * r ^ 2 * ‖v‖ ^ 2 = r ^ 2 * (δ * ‖v‖ ^ 2) := by ring
        _ ≤ r ^ 2 * (⟪v, L v⟫_ℂ).re := mul_le_mul_of_nonneg_left (hcoerc v) (sq_nonneg r)
    have h2 : -(|r| * ‖C₀ x‖ ^ 2) ≤ (-r) * (⟪w, L v⟫_ℂ + ⟪L v, w⟫_ℂ).re := by
      rw [hr_abs]
      calc
        -((-r) * ‖C₀ x‖ ^ 2) = (-r) * (-(‖C₀ x‖ ^ 2)) := by ring
        _ ≤ (-r) * (⟪w, L v⟫_ℂ + ⟪L v, w⟫_ℂ).re :=
            mul_le_mul_of_nonneg_left (hineq x) (by linarith)
    linarith [hq_expand, hnn b]
  have hq_upper : (⟪s • v - w, L (s • v - w)⟫_ℂ).re ≤
      2 * ‖L‖ * ‖s • v - (w + G v)‖ ^ 2 + 2 * ‖L‖ * ‖G‖ ^ 2 * ‖v‖ ^ 2 := by
    have hsum : s • v - w = (s • v - (w + G v)) + G v := by abel
    have hG_norm : ‖G v‖ ^ 2 ≤ ‖G‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm v) 2
    calc
      (⟪s • v - w, L (s • v - w)⟫_ℂ).re
          = (⟪(s • v - (w + G v)) + G v, L ((s • v - (w + G v)) + G v)⟫_ℂ).re := by rw [hsum]
      _ ≤ 2 * (⟪s • v - (w + G v), L (s • v - (w + G v))⟫_ℂ).re + 2 * (⟪G v, L (G v)⟫_ℂ).re :=
          re_inner_selfAdjoint_add_le hnn _ _
      _ ≤ 2 * (‖L‖ * ‖s • v - (w + G v)‖ ^ 2) + 2 * (‖L‖ * ‖G v‖ ^ 2) := by
          gcongr <;> exact re_inner_selfAdjoint_le_norm _
      _ ≤ 2 * (‖L‖ * ‖s • v - (w + G v)‖ ^ 2) + 2 * (‖L‖ * (‖G‖ ^ 2 * ‖v‖ ^ 2)) := by
          gcongr
      _ = 2 * ‖L‖ * ‖s • v - (w + G v)‖ ^ 2 + 2 * ‖L‖ * ‖G‖ ^ 2 * ‖v‖ ^ 2 := by ring
  have hr_sq : 4 * ‖L‖ * ‖G‖ ^ 2 ≤ δ * r ^ 2 := by
    have hα_lt : α < -r := by linarith
    have hα_sq : α ^ 2 ≤ r ^ 2 := by
      have : α ^ 2 ≤ (-r) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_lt.le 2
      simpa only [neg_sq] using this
    have hsq_eq : α ^ 2 = (4 * ‖L‖ * ‖G‖ ^ 2 + 1) / δ :=
      Real.sq_sqrt (div_nonneg (by positivity) hδ.le)
    have hmul : 4 * ‖L‖ * ‖G‖ ^ 2 + 1 = δ * α ^ 2 := by
      rw [hsq_eq, mul_div_cancel₀ _ hδ.ne']
    nlinarith [mul_le_mul_of_nonneg_left hα_sq hδ.le]
  have hhalf_step : (δ / 2) * r ^ 2 * ‖v‖ ^ 2 ≤
      K * (‖s • v - (w + G v)‖ ^ 2 + |r| * ‖C₀ x‖ ^ 2) := by
    have hsub_le : (δ / 2) * r ^ 2 * ‖v‖ ^ 2 ≤
        (δ * r ^ 2 - 2 * ‖L‖ * ‖G‖ ^ 2) * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg ‖v‖]
    have hrhs_le : 2 * ‖L‖ * ‖s • v - (w + G v)‖ ^ 2 + |r| * ‖C₀ x‖ ^ 2 ≤
        K * (‖s • v - (w + G v)‖ ^ 2 + |r| * ‖C₀ x‖ ^ 2) := by
      nlinarith [sq_nonneg ‖s • v - (w + G v)‖, mul_nonneg (abs_nonneg r) (sq_nonneg ‖C₀ x‖)]
    linarith [hq_lower, hq_upper]
  calc
    m * s.re ^ 2 * ‖(x : X)‖ ^ 2
        = ((δ / 2) * r ^ 2 * ‖v‖ ^ 2) / K := by dsimp [m, r, v]; ring
    _ ≤ (K * (‖s • v - (w + G v)‖ ^ 2 + |r| * ‖C₀ x‖ ^ 2)) / K :=
        div_le_div_of_nonneg_right hhalf_step hK_pos.le
    _ = ‖s • (x : X) - (A₀ x + G (x : X))‖ ^ 2 + |s.re| * ‖C₀ x‖ ^ 2 := by
        rw [mul_div_cancel_left₀ _ hK_pos.ne']

/-- If `(A₀, C₀)` satisfies a coercive Lyapunov inequality and `(A, C)` agrees with `(A₀ + G, C₀)`
for a bounded perturbation `G : X →L[ℂ] X`, then `(S, C)` satisfies the half-plane Hautus test. -/
theorem satisfiesHalfPlaneHautusTest_of_lyapunovIneq_of_eq_add
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    {A₀ : X →ₗ.[ℂ] X} {C₀ : A₀.domain →ₗ[ℂ] Y} {L : X →L[ℂ] X} {δ : ℝ}
    (hdom : (S.complexGenerator hS).domain = A₀.domain) (G : X →L[ℂ] X)
    (hG : ∀ x : (S.complexGenerator hS).domain,
      S.complexGenerator hS x = A₀ ⟨(x : X), hdom ▸ x.property⟩ + G (x : X))
    (hC : ∀ x : (S.complexGenerator hS).domain,
      C x = C₀ ⟨(x : X), hdom ▸ x.property⟩)
    (hL : SatisfiesLyapunovIneq A₀ C₀ L δ) :
    SatisfiesHalfPlaneHautusTest S hS C := by
  obtain ⟨α, hα, m, hm, hbd⟩ := exists_halfPlaneHautus_of_lyapunovIneq_add A₀ C₀ L δ hL G
  refine (satisfiesHalfPlaneHautusTest_iff S hS C).mpr ⟨α, hα, m, hm, fun s hs x ↦ ?_⟩
  let x₀ : A₀.domain := ⟨(x : X), hdom ▸ x.property⟩
  simpa only [hG x, hC x] using hbd s hs x₀

/-- If `(S₀, C₀)` is infinite-time exactly observable and infinite-time admissible with `C₀`
graph-bounded and `Y` complete, then any bounded perturbation `A = A₀ + G` with observation `C₀`
satisfies the half-plane Hautus test. -/
theorem satisfiesHalfPlaneHautusTest_of_isExactObservableInfiniteTime_of_infiniteTimeAdmissible
    [CompleteSpace Y]
    {S₀ : StronglyContinuousSemigroup X} {hS₀ : S₀.IsComplexLinear}
    {C₀ : (S₀.complexGenerator hS₀).domain →ₗ[ℂ] Y}
    (hC₀ : IsGraphBounded (S₀.complexGenerator hS₀) C₀)
    (hexact₀ : IsExactObservableInfiniteTime S₀ hS₀ C₀)
    (hadm₀ : IsInfiniteTimeAdmissibleObservationOperator S₀ hS₀ C₀)
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hdom : (S.complexGenerator hS).domain = (S₀.complexGenerator hS₀).domain) (G : X →L[ℂ] X)
    (hG : ∀ x : (S.complexGenerator hS).domain,
      S.complexGenerator hS x = S₀.complexGenerator hS₀ ⟨(x : X), hdom ▸ x.property⟩ + G (x : X))
    (hC : ∀ x : (S.complexGenerator hS).domain,
      C x = C₀ ⟨(x : X), hdom ▸ x.property⟩) :
    SatisfiesHalfPlaneHautusTest S hS C := by
  obtain ⟨L, δ, hL⟩ := exists_satisfiesLyapunovEq_of_isExactObservableInfiniteTime hS₀ hC₀ hexact₀
    hadm₀
  exact satisfiesHalfPlaneHautusTest_of_lyapunovIneq_of_eq_add hdom G hG hC
    hL.satisfiesLyapunovIneq

end LyapunovPerturbation

/-! ### Section 2: Spectral-Strip Contradiction Sequence -/

section StripContradictionSequence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- If `S` is uniformly exponentially stable and `(S, C)` satisfies the half-plane Hautus test
but fails the full left-half-plane Hautus test, then there exists a sequence `(sₙ, xₙ)` with
`Re sₙ ∈ [a, b]` (`b < 0`), `‖xₙ‖ = 1`, `sₙ xₙ - A xₙ → 0`, and `C xₙ → 0`. -/
theorem exists_hautus_counterexample_seq_of_halfPlaneHautusTest
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hstab : S.IsUniformlyExponentiallyStable)
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hhalf : SatisfiesHalfPlaneHautusTest S hS C)
    (hnot : ¬ SatisfiesHautusTest S hS C) :
    ∃ a b : ℝ, a ≤ b ∧ b < 0 ∧
      ∃ (s : ℕ → ℂ) (x : ℕ → (S.complexGenerator hS).domain),
        (∀ n, (s n).re ∈ Set.Icc a b ∧ ‖(x n : X)‖ = 1) ∧
        Filter.Tendsto
          (fun n ↦ s n • (x n : X) - S.complexGenerator hS (x n))
          Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun n ↦ C (x n)) Filter.atTop (𝓝 0) := by
  obtain ⟨ω, hω, M, hb⟩ := (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S).mp
    hstab
  obtain ⟨α, hα, m, hm, hhalf_bd⟩ := (satisfiesHalfPlaneHautusTest_iff S hS C).mp hhalf
  let A := S.complexGenerator hS
  have hM_ge_one : 1 ≤ M := hb.one_le
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hstrip_bd : ∀ s : ℂ, -ω / 2 ≤ s.re → s.re < 0 → ∀ x : A.domain,
      (1 / M ^ 2) * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤ ‖s • (x : X) - A x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2 := by
    intro s hs_ge hs_lt x
    have hlam : -ω < s.re := by linarith
    have hs_res := S.mem_continuousResolventSet_complexGenerator hS hb hlam
    have hnorm_res : ‖LinearPMap.resolvent A s‖ ≤ M / (ω / 2) := by
      refine (S.norm_resolvent_complexGenerator_le hS hb hlam).trans ?_
      exact div_le_div_of_nonneg_left hM_pos.le (by positivity) (by linarith)
    have hx_le : ‖(x : X)‖ ≤ (2 * M / ω) * ‖s • (x : X) - A x‖ := by
      calc
        ‖(x : X)‖ = ‖LinearPMap.resolvent A s (s • (x : X) - A x)‖ := by
            rw [LinearPMap.resolvent_smul_sub_apply hs_res x]
        _ ≤ ‖LinearPMap.resolvent A s‖ * ‖s • (x : X) - A x‖ :=
            (LinearPMap.resolvent A s).le_opNorm _
        _ ≤ (M / (ω / 2)) * ‖s • (x : X) - A x‖ :=
            mul_le_mul_of_nonneg_right hnorm_res (norm_nonneg _)
        _ = (2 * M / ω) * ‖s • (x : X) - A x‖ := by ring
    have habs_le : |s.re| ≤ ω / 2 := by rw [abs_of_neg hs_lt]; linarith
    have hre_norm : |s.re| * ‖(x : X)‖ ≤ M * ‖s • (x : X) - A x‖ := by
      calc
        |s.re| * ‖(x : X)‖ ≤ (ω / 2) * ((2 * M / ω) * ‖s • (x : X) - A x‖) :=
            mul_le_mul habs_le hx_le (norm_nonneg _) (by positivity)
        _ = M * ‖s • (x : X) - A x‖ := by field_simp
    have hsq : s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤ M ^ 2 * ‖s • (x : X) - A x‖ ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (abs_nonneg s.re) (norm_nonneg _)) hre_norm 2
      simpa only [mul_pow, sq_abs] using this
    calc
      (1 / M ^ 2) * s.re ^ 2 * ‖(x : X)‖ ^ 2 = (s.re ^ 2 * ‖(x : X)‖ ^ 2) / M ^ 2 := by ring
      _ ≤ (M ^ 2 * ‖s • (x : X) - A x‖ ^ 2) / M ^ 2 :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = ‖s • (x : X) - A x‖ ^ 2 := by rw [mul_div_cancel_left₀ _ (by positivity)]
      _ ≤ ‖s • (x : X) - A x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  let m' : ℝ := min m (1 / M ^ 2)
  have hm'_pos : 0 < m' := lt_min hm (by positivity)
  let ε : ℕ → ℝ := fun n ↦ m' / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hm'_pos (by positivity)
  have hε_lt : ∀ n : ℕ, ε n < m' := fun n ↦
    div_lt_self hm'_pos (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  have hpick : ∀ n : ℕ, ∃ (s : ℂ) (x : A.domain),
      s.re ∈ Set.Icc (-α) (-ω / 2) ∧ ‖(x : X)‖ = 1 ∧
        ‖s • (x : X) - A x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2 < ε n * s.re ^ 2 := by
    intro n
    have hnot_m : ¬ ∀ s : ℂ, s.re < 0 → ∀ x : A.domain,
        ε n * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤ ‖s • (x : X) - A x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2 :=
      fun h ↦ hnot ((satisfiesHautusTest_iff S hS C).mpr ⟨ε n, hε_pos n, h⟩)
    push Not at hnot_m
    rcases hnot_m with ⟨s, hs_neg, x, hx_lt⟩
    have hx_ne : ‖(x : X)‖ ≠ 0 := by
      intro hz
      rw [hz, zero_pow two_ne_zero, mul_zero] at hx_lt
      linarith [sq_nonneg ‖s • (x : X) - A x‖, mul_nonneg (abs_nonneg s.re) (sq_nonneg ‖C x‖)]
    let r : ℝ := ‖(x : X)‖
    have hr_pos : 0 < r := (norm_nonneg (x : X)).lt_of_ne' hx_ne
    let y : A.domain := ((r : ℂ)⁻¹) • x
    have hy_norm : ‖(y : X)‖ = 1 := by
      simp only [y, Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hdiff_eq : s • (y : X) - A y = ((r : ℂ)⁻¹) • (s • (x : X) - A x) := by
      simp only [y, Submodule.coe_smul, LinearPMap.map_smul, smul_comm s ((r : ℂ)⁻¹), smul_sub]
    have hCy_eq : C y = ((r : ℂ)⁻¹) • C x := C.map_smul ((r : ℂ)⁻¹) x
    have hinv_norm : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, inv_pow]
    have hy_lt : ‖s • (y : X) - A y‖ ^ 2 + |s.re| * ‖C y‖ ^ 2 < ε n * s.re ^ 2 := by
      calc
        ‖s • (y : X) - A y‖ ^ 2 + |s.re| * ‖C y‖ ^ 2
            = (r ^ 2)⁻¹ * (‖s • (x : X) - A x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2) := by
              rw [hdiff_eq, hCy_eq, norm_smul, norm_smul, mul_pow, mul_pow, hinv_norm]
              ring
        _ < (r ^ 2)⁻¹ * (ε n * s.re ^ 2 * r ^ 2) :=
            mul_lt_mul_of_pos_left hx_lt (inv_pos.mpr (sq_pos_of_pos hr_pos))
        _ = ε n * s.re ^ 2 := by field_simp [hr_pos.ne']
    have hy_lt_m' :
        ‖s • (y : X) - A y‖ ^ 2 + |s.re| * ‖C y‖ ^ 2 < m' * s.re ^ 2 * ‖(y : X)‖ ^ 2 := by
      rw [hy_norm, one_pow, mul_one]
      exact hy_lt.trans (mul_lt_mul_of_pos_right (hε_lt n) (sq_pos_of_ne_zero hs_neg.ne))
    have hs_ge_negα : -α ≤ s.re := by
      by_contra! hlt
      have hbd := hhalf_bd s hlt y
      have h1 : m' * s.re ^ 2 * ‖(y : X)‖ ^ 2 ≤ m * s.re ^ 2 * ‖(y : X)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (sq_nonneg _)
      linarith
    have hs_lt_negω : s.re < -ω / 2 := by
      by_contra! hge
      have hbd := hstrip_bd s hge hs_neg y
      have h1 : m' * s.re ^ 2 * ‖(y : X)‖ ^ 2 ≤ (1 / M ^ 2) * s.re ^ 2 * ‖(y : X)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (sq_nonneg _)
      linarith
    exact ⟨s, y, ⟨hs_ge_negα, hs_lt_negω.le⟩, hy_norm, hy_lt⟩
  choose s x hx_mem hx_norm hx_lt using hpick
  have hab : -α ≤ -ω / 2 := (hx_mem 0).1.trans (hx_mem 0).2
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiff_tend : Tendsto (fun n ↦ s n • (x n : X) - A (x n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsq_tend : Tendsto (fun n ↦ ‖s n • (x n : X) - A (x n)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa only [zero_mul] using hε_tend.mul_const (α ^ 2))
      have hs_sq : (s n).re ^ 2 ≤ α ^ 2 := by
        have h1 := (hx_mem n).1
        have h2 := (hx_mem n).2
        nlinarith
      calc
        ‖s n • (x n : X) - A (x n)‖ ^ 2
            ≤ ‖s n • (x n : X) - A (x n)‖ ^ 2 + |(s n).re| * ‖C (x n)‖ ^ 2 :=
              le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        _ ≤ ε n * (s n).re ^ 2 := (hx_lt n).le
        _ ≤ ε n * α ^ 2 := mul_le_mul_of_nonneg_left hs_sq (hε_pos n).le
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hC_tend : Tendsto (fun n ↦ C (x n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsq_tend : Tendsto (fun n ↦ ‖C (x n)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa only [zero_mul, mul_zero] using (hε_tend.mul_const (α ^ 2)).const_mul (2 / ω))
      have hs_abs : ω / 2 ≤ |(s n).re| := by
        have h2 := (hx_mem n).2
        rw [abs_of_neg (by linarith : (s n).re < 0)]
        linarith
      have hs_sq : (s n).re ^ 2 ≤ α ^ 2 := by
        have h1 := (hx_mem n).1
        have h2 := (hx_mem n).2
        nlinarith
      have hmul : (ω / 2) * ‖C (x n)‖ ^ 2 ≤ ε n * α ^ 2 :=
        calc
          (ω / 2) * ‖C (x n)‖ ^ 2 ≤ |(s n).re| * ‖C (x n)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hs_abs (sq_nonneg _)
          _ ≤ ‖s n • (x n : X) - A (x n)‖ ^ 2 + |(s n).re| * ‖C (x n)‖ ^ 2 :=
              le_add_of_nonneg_left (sq_nonneg _)
          _ ≤ ε n * (s n).re ^ 2 := (hx_lt n).le
          _ ≤ ε n * α ^ 2 := mul_le_mul_of_nonneg_left hs_sq (hε_pos n).le
      calc
        ‖C (x n)‖ ^ 2 = (2 / ω) * ((ω / 2) * ‖C (x n)‖ ^ 2) := by field_simp
        _ ≤ (2 / ω) * (ε n * α ^ 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨-α, -ω / 2, hab, by linarith, s, x, fun n ↦ ⟨hx_mem n, hx_norm n⟩,
    hdiff_tend, hC_tend⟩

end StripContradictionSequence

/-! ### Section 3: Russell–Weiss Theorem -/

section RussellWeiss

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private noncomputable def resolventObsCLM
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) : X →L[ℂ] Y :=
  let A := S.complexGenerator hS
  have hC' := (isGraphBounded_iff (S.complexGenerator hS) C).mp hC
  let K : ℝ := hC'.choose
  have hK_nn : 0 ≤ K := hC'.choose_spec.1
  have hC_bd := hC'.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun y ↦ C ⟨A.resolvent z y, LinearPMap.resolvent_mem_domain hz y⟩
      map_add' := fun y₁ y₂ ↦ by
        have hsub : (⟨A.resolvent z (y₁ + y₂), LinearPMap.resolvent_mem_domain hz (y₁ + y₂)⟩ :
            A.domain) = ⟨A.resolvent z y₁, LinearPMap.resolvent_mem_domain hz y₁⟩ +
              ⟨A.resolvent z y₂, LinearPMap.resolvent_mem_domain hz y₂⟩ :=
          Subtype.ext (map_add (A.resolvent z) y₁ y₂)
        rw [hsub, C.map_add]
      map_smul' := fun c y ↦ by
        have hsub : (⟨A.resolvent z (c • y), LinearPMap.resolvent_mem_domain hz (c • y)⟩ :
            A.domain) = c • ⟨A.resolvent z y, LinearPMap.resolvent_mem_domain hz y⟩ :=
          Subtype.ext (map_smul (A.resolvent z) c y)
        rw [hsub, C.map_smul, RingHom.id_apply] }
    (K * ((1 + ‖z‖) * ‖A.resolvent z‖ + 1))
    (fun y ↦ by
      let u : A.domain := ⟨A.resolvent z y, LinearPMap.resolvent_mem_domain hz y⟩
      have hAu : A u = z • A.resolvent z y - y := LinearPMap.apply_resolvent hz y
      have h1 : ‖(u : X)‖ ≤ ‖A.resolvent z‖ * ‖y‖ := (A.resolvent z).le_opNorm y
      have h2 : ‖A u‖ ≤ (‖z‖ * ‖A.resolvent z‖ + 1) * ‖y‖ := by
        rw [hAu]
        calc
          ‖z • A.resolvent z y - y‖ ≤ ‖z • A.resolvent z y‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖z‖ * (‖A.resolvent z‖ * ‖y‖) + 1 * ‖y‖ := by
              rw [norm_smul, one_mul]
              exact add_le_add
                (mul_le_mul_of_nonneg_left ((A.resolvent z).le_opNorm y) (norm_nonneg z)) le_rfl
          _ = (‖z‖ * ‖A.resolvent z‖ + 1) * ‖y‖ := by ring
      calc
        ‖C u‖ ≤ K * (‖(u : X)‖ + ‖A u‖) := hC_bd u
        _ ≤ K * (‖A.resolvent z‖ * ‖y‖ + (‖z‖ * ‖A.resolvent z‖ + 1) * ‖y‖) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK_nn
        _ = (K * ((1 + ‖z‖) * ‖A.resolvent z‖ + 1)) * ‖y‖ := by ring)

omit [CompleteSpace X] in
private lemma resolventObsCLM_apply
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) (y : X) :
    resolventObsCLM hC hz y =
      C ⟨(S.complexGenerator hS).resolvent z y, LinearPMap.resolvent_mem_domain hz y⟩ := rfl

private lemma integrableOn_complex_resolvent_integrand
    (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {z : ℂ} (hz : ω < z.re) (v : X) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) • S.realOperator t v) (Ioi 0) := by
  have hpos : 0 < z.re - ω := by linarith
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  refine Integrable.mono'
    ((exp_neg_integrableOn_Ioi 0 hpos).integrable.const_mul (M * ‖v‖)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))).continuousOn.smul
      ((S.realOperator_continuousOn_Ici v).mono Ioi_subset_Ici_self)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    have hexp_norm : ‖Complex.exp (-(z * (t : ℂ)))‖ = Real.exp (-(z.re * t)) := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [norm_smul, hexp_norm]
    calc
      Real.exp (-(z.re * t)) * ‖S.realOperator t v‖
          ≤ Real.exp (-(z.re * t)) * (M * Real.exp (ω * t) * ‖v‖) := by
            gcongr
            exact ((S.realOperator t).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hb.bound t ht.le) (norm_nonneg v))
      _ = M * ‖v‖ * (Real.exp (-(z.re * t)) * Real.exp (ω * t)) := by ring
      _ = M * ‖v‖ * Real.exp (-(z.re - ω) * t) := by
            rw [← Real.exp_add]; congr 2; ring

private lemma unobservableSubmodule_resolvent_mem
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    {ε M : ℝ} (hε : 0 < ε) (hb : S.HasGrowthBound (-ε) M)
    {x₀ : (S.complexGenerator hS).domain}
    (hx₀ : ∀ t : ℝ, 0 ≤ t → C (orbitInDomain S hS x₀ t) = 0)
    {z : ℂ} (hz : -ε < z.re) :
    ∃ hmem : (S.complexGenerator hS).resolvent z (x₀ : X) ∈ (S.complexGenerator hS).domain,
      ∀ r : ℝ, 0 ≤ r →
        C (orbitInDomain S hS
          ⟨(S.complexGenerator hS).resolvent z (x₀ : X), hmem⟩ r) = 0 := by
  let A := S.complexGenerator hS
  have h0_res : (0 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb
      (by simpa only [Complex.zero_re] using neg_lt_zero.mpr hε)
  have hz_res : z ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb hz
  have hmem : A.resolvent z (x₀ : X) ∈ A.domain := LinearPMap.resolvent_mem_domain hz_res (x₀ : X)
  refine ⟨hmem, fun r hr ↦ ?_⟩
  let C0 : X →L[ℂ] Y := resolventObsCLM hC h0_res
  have hC_eq : ∀ u : A.domain, C u = -C0 (A u) := fun u ↦ by
    have hu :
        (⟨A.resolvent 0 (-(A u)), LinearPMap.resolvent_mem_domain h0_res _⟩ : A.domain) = u := by
      ext
      simpa only [zero_smul, zero_sub] using LinearPMap.resolvent_smul_sub_apply h0_res u
    rw [← map_neg C0, resolventObsCLM_apply, hu]
  let w : A.domain := orbitInDomain S hS ⟨A.resolvent z (x₀ : X), hmem⟩ r
  have hAw : A w = A.resolvent z (S.realOperator r (A x₀)) := by
    rw [complexGenerator_orbitInDomain]
    change S.realOperator r (A ⟨A.resolvent z (x₀ : X), hmem⟩) = _
    rw [← LinearPMap.resolvent_apply_comm hz_res x₀, S.realOperator_resolvent_comm hS hz_res]
  have hint : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(z * t)) • S.realOperator t (S.realOperator r (A x₀)))
      (Ioi 0) :=
    integrableOn_complex_resolvent_integrand S hb hz (S.realOperator r (A x₀))
  let y : Y := C0 (A w)
  let φ : X →L[ℂ] ℂ := (innerSL ℂ y).comp C0
  have hy_norm : ⟪y, y⟫_ℂ = 0 := by
    rw [← innerSL_apply_apply ℂ y y]
    change φ (A w) = 0
    rw [hAw, S.resolvent_complexGenerator_apply hS hb hz (S.realOperator r (A x₀))]
    rw [← φ.integral_comp_comm hint]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := (mem_Ioi.mp ht).le
    have hSr : S.realOperator t (S.realOperator r (A x₀)) =
        A (orbitInDomain S hS x₀ (t + r)) := by
      rw [← S.realOperator_add_apply t r ht_nn hr, complexGenerator_orbitInDomain]
    have hC0_term :
        C0 (Complex.exp (-(z * t)) • S.realOperator t (S.realOperator r (A x₀))) = 0 := by
      rw [map_smul, hSr]
      have hneg := congrArg Neg.neg (hC_eq (orbitInDomain S hS x₀ (t + r)))
      rw [neg_neg, hx₀ (t + r) (add_nonneg ht_nn hr), neg_zero] at hneg
      rw [← hneg, smul_zero]
    simp only [φ, ContinuousLinearMap.comp_apply, hC0_term, map_zero]
  have hy_zero : y = 0 := inner_self_eq_zero.mp hy_norm
  rw [hC_eq w]
  change -y = 0
  rw [hy_zero, neg_zero]

private lemma resolvent_extend_left_step
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (A_V : V →ₗ.[ℂ] V)
    {m : ℝ} (hm : 0 < m)
    (hres_bound : ∀ z : ℂ, z ∈ A_V.continuousResolventSet → z.re < 0 →
      ‖A_V.resolvent z‖ ≤ (Real.sqrt m * |z.re|)⁻¹)
    {ε : ℝ} (hε : 0 < ε)
    (hinit : ∀ z : ℂ, -ε < z.re → z ∈ A_V.continuousResolventSet) :
    A_V.continuousResolventSet = Set.univ := by
  let c : ℝ := min (Real.sqrt m) 1 / 4
  have hc_pos : 0 < c := div_pos (lt_min (Real.sqrt_pos.mpr hm) zero_lt_one) (by norm_num)
  have hc_le_quarter : c ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hc_le_sqrt : 4 * c ≤ Real.sqrt m := by
    have h := min_le_left (Real.sqrt m) 1
    linarith [show 4 * c = min (Real.sqrt m) 1 by dsimp [c]; ring]
  let r : ℕ → ℝ := fun k ↦ (ε / 2) * (1 + c) ^ k
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ mul_pos (half_pos hε) (pow_pos (by linarith) k)
  have hstep : ∀ k : ℕ, ∀ z : ℂ, -r k < z.re → z ∈ A_V.continuousResolventSet := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [r, pow_zero, mul_one] at hz
      exact hinit z (by linarith)
    | succ k ih =>
      intro z hz
      by_cases hk : -r k < z.re
      · exact ih z hk
      · have hz_le : z.re ≤ -r k := not_lt.mp hk
        have hr_succ : r (k + 1) = r k + c * r k := by
          dsimp [r]; rw [pow_succ]; ring
        let w : ℂ := ⟨z.re + c * r k, z.im⟩
        have hw_gt : -r k < w.re := by
          change -r k < z.re + c * r k
          linarith
        have hw_res : w ∈ A_V.continuousResolventSet := ih w hw_gt
        have hw_neg : w.re ≤ -(3 / 4) * r k := by
          change z.re + c * r k ≤ -(3 / 4) * r k
          nlinarith [hr_pos k]
        have hw_lt_zero : w.re < 0 := hw_neg.trans_lt (by linarith [hr_pos k])
        have hw_abs : (3 / 4) * r k ≤ |w.re| := by
          rw [abs_of_neg hw_lt_zero]
          linarith
        have hdiff : z - w = ((- (c * r k) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [w]
        have hnorm_diff : ‖z - w‖ = c * r k := by
          rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith [hr_pos k])]
          ring
        have hres_bd := hres_bound w hw_res hw_lt_zero
        have hinv_bd : (Real.sqrt m * |w.re|)⁻¹ ≤ (Real.sqrt m * ((3 / 4) * r k))⁻¹ :=
          inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hm) (by positivity [hr_pos k]))
            (mul_le_mul_of_nonneg_left hw_abs (Real.sqrt_nonneg m))
        have hmul_lt : ‖z - w‖ * ‖A_V.resolvent w‖ < 1 := by
          calc
            ‖z - w‖ * ‖A_V.resolvent w‖
                ≤ (c * r k) * (Real.sqrt m * ((3 / 4) * r k))⁻¹ := by
                  rw [hnorm_diff]
                  exact mul_le_mul_of_nonneg_left (hres_bd.trans hinv_bd)
                    (mul_nonneg hc_pos.le (hr_pos k).le)
            _ = (4 * c) / (3 * Real.sqrt m) := by
                  have hrne : r k ≠ 0 := (hr_pos k).ne'
                  have hsqne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
                  field_simp
            _ ≤ Real.sqrt m / (3 * Real.sqrt m) :=
                  div_le_div_of_nonneg_right hc_le_sqrt (by positivity)
            _ = 1 / 3 := by
                  have hsqne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
                  field_simp
            _ < 1 := by norm_num
        exact TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hw_res hmul_lt
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  have hr_top : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).const_mul_atTop (half_pos hε)
  obtain ⟨k, hk⟩ := (hr_top.eventually_gt_atTop (-z.re)).exists
  exact hstep k z (by linarith)

/-- **Russell–Weiss Theorem**: If `S` is a uniformly exponentially stable complex-linear
`C₀`-semigroup on a complex Hilbert space `X` and `C : D(A) →ₗ[ℂ] Y` is graph-bounded and
satisfies the left-half-plane Hautus test, then `(S, C)` is approximately observable in infinite
time. -/
theorem isApproxObservableInfiniteTime_of_isUniformlyExponentiallyStable_of_satisfiesHautusTest
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hstab : S.IsUniformlyExponentiallyStable)
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    (hhautus : SatisfiesHautusTest S hS C) :
    IsApproxObservableInfiniteTime S hS C := by
  rw [isApproxObservableInfiniteTime_iff_exists_ne_zero hC]
  intro x₀ hx₀_ne
  by_contra! hx₀_zero
  let A := S.complexGenerator hS
  obtain ⟨ε, hε, M, hb⟩ := (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S).mp
    hstab
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  obtain ⟨m, hm, hhautus_bd⟩ := (satisfiesHautusTest_iff S hS C).mp hhautus
  let V₀ : Submodule ℂ X :=
    { carrier := {x : X | ∃ hx : x ∈ A.domain,
        ∀ t : ℝ, 0 ≤ t → C (orbitInDomain S hS ⟨x, hx⟩ t) = 0}
      zero_mem' := ⟨A.domain.zero_mem, fun t _ ↦ by
        have h0 : (⟨(0 : X), A.domain.zero_mem⟩ : A.domain) = 0 := rfl
        rw [h0, orbitInDomain_zero_vec, C.map_zero]⟩
      add_mem' := fun {x y} ⟨hx, hCx⟩ ⟨hy, hCy⟩ ↦ ⟨A.domain.add_mem hx hy, fun t ht ↦ by
        have hadd : (⟨x + y, A.domain.add_mem hx hy⟩ : A.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hadd, orbitInDomain_add_vec, C.map_add, hCx t ht, hCy t ht, add_zero]⟩
      smul_mem' := fun c {x} ⟨hx, hCx⟩ ↦ ⟨A.domain.smul_mem c hx, fun t ht ↦ by
        have hsm : (⟨c • x, A.domain.smul_mem c hx⟩ : A.domain) = c • ⟨x, hx⟩ := rfl
        rw [hsm, orbitInDomain_smul_vec, C.map_smul, hCx t ht, smul_zero]⟩ }
  let V : Submodule ℂ X := V₀.topologicalClosure
  have hV_closed : IsClosed (V : Set X) := V₀.isClosed_topologicalClosure
  have : CompleteSpace ↥V := hV_closed.completeSpace_coe
  have hres_inv : ∀ z : ℂ, -ε < z.re → ∀ v ∈ V, A.resolvent z v ∈ V := by
    intro z hz
    have hV₀_sub : ∀ w ∈ V₀, A.resolvent z w ∈ (V : Set X) := by
      rintro w ⟨hw, hCw⟩
      obtain ⟨hmem, hC_orb⟩ := unobservableSubmodule_resolvent_mem hC hε hb hCw hz
      exact Submodule.le_topologicalClosure V₀ ⟨hmem, hC_orb⟩
    have hclos : A.resolvent z '' (V : Set X) ⊆ (V : Set X) := by
      calc
        A.resolvent z '' (V : Set X)
            = A.resolvent z '' closure (V₀ : Set X) := by rw [V₀.topologicalClosure_coe]
        _ ⊆ closure (A.resolvent z '' (V₀ : Set X)) :=
            image_closure_subset_closure_image (A.resolvent z).continuous
        _ ⊆ closure (V : Set X) := closure_mono (Set.image_subset_iff.mpr hV₀_sub)
        _ = (V : Set X) := hV_closed.closure_eq
    intro v hv
    exact hclos ⟨v, hv, rfl⟩
  have hgen_mem_V : ∀ u : A.domain, (u : X) ∈ V₀ → A u ∈ V := by
    rintro u ⟨hu, hCu⟩
    have hquot_mem : ∀ t ∈ Ioi (0 : ℝ),
        (1 / t) • (S.realOperator t (u : X) - (u : X)) ∈ (V : Set X) := fun t ht ↦ by
      have hSt : S.realOperator t (u : X) ∈ V₀ := by
        have hSt_mem : S.realOperator t (u : X) ∈ A.domain :=
          coe_orbitInDomain S hS ⟨(u : X), hu⟩ t ▸ (orbitInDomain S hS ⟨(u : X), hu⟩ t).property
        refine ⟨hSt_mem, fun s hs ↦ ?_⟩
        have horb : (⟨S.realOperator t (u : X), hSt_mem⟩ : A.domain) =
            orbitInDomain S hS ⟨(u : X), hu⟩ t :=
          Subtype.ext (coe_orbitInDomain S hS ⟨(u : X), hu⟩ t).symm
        rw [horb, ← orbitInDomain_time_add S hS ⟨(u : X), hu⟩ hs (mem_Ioi.mp ht).le]
        exact hCu (s + t) (add_nonneg hs (mem_Ioi.mp ht).le)
      have hsub : S.realOperator t (u : X) - (u : X) ∈ V :=
        V.sub_mem (Submodule.le_topologicalClosure V₀ hSt)
          (Submodule.le_topologicalClosure V₀ ⟨hu, hCu⟩)
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact V.smul_mem _ hsub
    have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t (u : X) - (u : X)))
        (𝓝[>] (0 : ℝ)) (𝓝 (A u)) := by
      have hu' : (u : X) ∈ S.domain := (S.mem_complexDomain_iff hS _).mp
        (S.complexGenerator_domain hS ▸ u.property)
      have ht := S.generator_tendsto ⟨(u : X), hu'⟩
      simpa only [A, S.complexGenerator_apply hS] using ht
    have hmem_clos : A u ∈ closure (V : Set X) :=
      mem_closure_of_tendsto htend (eventually_mem_nhdsWithin.mono fun t ht ↦ hquot_mem t ht)
    rwa [hV_closed.closure_eq] at hmem_clos
  let domV : Submodule ℂ ↥V :=
    { carrier := {v : ↥V | ∃ hv : (v : X) ∈ A.domain, A ⟨(v : X), hv⟩ ∈ V}
      zero_mem' := ⟨A.domain.zero_mem, by
        have h0 : (⟨((0 : ↥V) : X), A.domain.zero_mem⟩ : A.domain) = 0 := Subtype.ext rfl
        rw [congrArg A h0, A.map_zero]
        exact V.zero_mem⟩
      add_mem' := fun {u v} ⟨hu, hAu⟩ ⟨hv, hAv⟩ ↦
        ⟨(Submodule.coe_add u v).symm ▸ A.domain.add_mem hu hv, by
          have hadd :
              (⟨((u + v : ↥V) : X), (Submodule.coe_add u v).symm ▸ A.domain.add_mem hu hv⟩ :
                A.domain) = ⟨(u : X), hu⟩ + ⟨(v : X), hv⟩ :=
            Subtype.ext (Submodule.coe_add u v)
          rw [congrArg A hadd, A.map_add]
          exact V.add_mem hAu hAv⟩
      smul_mem' := fun c {v} ⟨hv, hAv⟩ ↦
        ⟨(Submodule.coe_smul c v).symm ▸ A.domain.smul_mem c hv, by
          have hsm :
              (⟨((c • v : ↥V) : X), (Submodule.coe_smul c v).symm ▸ A.domain.smul_mem c hv⟩ :
                A.domain) = c • ⟨(v : X), hv⟩ :=
            Subtype.ext (Submodule.coe_smul c v)
          rw [congrArg A hsm, A.map_smul]
          exact V.smul_mem c hAv⟩ }
  let A_V : ↥V →ₗ.[ℂ] ↥V :=
    { domain := domV
      toFun :=
        { toFun := fun v ↦ ⟨A ⟨((v : ↥V) : X), v.property.choose⟩, v.property.choose_spec⟩
          map_add' := fun u v ↦ by
            ext
            have hadd : (⟨(((u + v : domV) : ↥V) : X), (u + v).property.choose⟩ : A.domain) =
                ⟨((u : ↥V) : X), u.property.choose⟩ + ⟨((v : ↥V) : X), v.property.choose⟩ :=
              Subtype.ext rfl
            exact (congrArg A hadd).trans (A.map_add _ _)
          map_smul' := fun c v ↦ by
            ext
            have hsm : (⟨(((c • v : domV) : ↥V) : X), (c • v).property.choose⟩ : A.domain) =
                c • ⟨((v : ↥V) : X), v.property.choose⟩ := Subtype.ext rfl
            exact (congrArg A hsm).trans (A.map_smul c _) } }
  have hAV_coe : ∀ (v : A_V.domain) (hv : ((v : ↥V) : X) ∈ A.domain),
      ((A_V v : ↥V) : X) = A ⟨((v : ↥V) : X), hv⟩ := fun v hv ↦
    congrArg A (Subtype.ext rfl)
  have hAV_res_half : ∀ z : ℂ, -ε < z.re →
      z ∈ A_V.continuousResolventSet ∧ ‖A_V.resolvent z‖ ≤ M / (z.re + ε) := by
    intro z hz
    have hz_res := S.mem_continuousResolventSet_complexGenerator hS hb hz
    let R_V : ↥V →L[ℂ] ↥V := (A.resolvent z).restrict (hres_inv z hz)
    have hRV_mem : ∀ y : ↥V, R_V y ∈ A_V.domain := fun y ↦ by
      have hmem_eq : ((R_V y : ↥V) : X) = A.resolvent z (y : X) := rfl
      have hmem_dom : ((R_V y : ↥V) : X) ∈ A.domain :=
        hmem_eq ▸ LinearPMap.resolvent_mem_domain hz_res (y : X)
      refine ⟨hmem_dom, ?_⟩
      have hA_eq : A ⟨((R_V y : ↥V) : X), hmem_dom⟩ = z • A.resolvent z (y : X) - (y : X) := by
        have : (⟨((R_V y : ↥V) : X), hmem_dom⟩ : A.domain) =
            ⟨A.resolvent z (y : X), LinearPMap.resolvent_mem_domain hz_res (y : X)⟩ :=
          Subtype.ext hmem_eq
        rw [this, LinearPMap.apply_resolvent hz_res (y : X)]
      rw [hA_eq]
      exact V.sub_mem (V.smul_mem z (hres_inv z hz (y : X) y.property)) y.property
    have hRV_at : LinearPMap.IsResolventAt A_V z R_V := by
      refine ⟨hRV_mem, fun y ↦ ?_, fun v ↦ ?_⟩
      · ext
        rw [Submodule.coe_sub, Submodule.coe_smul,
          hAV_coe ⟨R_V y, hRV_mem y⟩ (LinearPMap.resolvent_mem_domain hz_res (y : X))]
        change z • A.resolvent z (y : X) - A ⟨A.resolvent z (y : X),
          LinearPMap.resolvent_mem_domain hz_res (y : X)⟩ = (y : X)
        exact LinearPMap.smul_sub_apply_resolvent hz_res (y : X)
      · ext
        rw [ContinuousLinearMap.coe_restrict_apply, Submodule.coe_sub, Submodule.coe_smul,
          hAV_coe v v.property.choose]
        exact LinearPMap.resolvent_smul_sub_apply hz_res ⟨((v : ↥V) : X), v.property.choose⟩
    have hRV_eq : A_V.resolvent z = R_V := LinearPMap.resolvent_eq_of_isResolventAt hRV_at
    refine ⟨hRV_at.mem_continuousResolventSet, ?_⟩
    rw [hRV_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM_pos.le (by linarith)) fun y ↦ ?_
    have hnorm_res := S.norm_resolvent_complexGenerator_le hS hb hz
    have hle : ‖A.resolvent z (y : X)‖ ≤ (M / (z.re + ε)) * ‖(y : X)‖ := by
      refine ((A.resolvent z).le_opNorm (y : X)).trans ?_
      exact mul_le_mul_of_nonneg_right (by simpa [sub_neg_eq_add] using hnorm_res)
        (norm_nonneg _)
    rw [← Submodule.norm_coe (R_V y)]
    simpa only [R_V, ContinuousLinearMap.coe_restrict_apply, Submodule.norm_coe] using hle
  have hC_domV : ∀ v : A_V.domain, C ⟨((v : ↥V) : X), v.property.choose⟩ = 0 := by
    intro v
    let u : A.domain := ⟨((v : ↥V) : X), v.property.choose⟩
    have hres_n : ∀ n : ℕ, (n : ℂ) ∈ A.continuousResolventSet := fun n ↦
      S.mem_continuousResolventSet_complexGenerator hS hb
        (by simp only [Complex.natCast_re]; linarith)
    have hCn_zero : ∀ n : ℕ,
        C ⟨A.resolvent (n : ℂ) (u : X),
          LinearPMap.resolvent_mem_domain (hres_n n) (u : X)⟩ = 0 :=
      fun n ↦ by
        let Cn : X →L[ℂ] Y := resolventObsCLM hC (hres_n n)
        have hV₀_zero : ∀ w ∈ (V₀ : Set X), Cn w = 0 := by
          rintro w ⟨hw, hCw⟩
          obtain ⟨hmem, hC_orb⟩ := unobservableSubmodule_resolvent_mem hC hε hb hCw
            (z := (n : ℂ)) (by simp only [Complex.natCast_re]; linarith)
          have h0 := hC_orb 0 le_rfl
          rw [orbitInDomain_zero] at h0
          dsimp only [Cn]
          rw [resolventObsCLM_apply]
          exact h0
        have hV_zero : (V : Set X) ⊆ Cn ⁻¹' {(0 : Y)} := by
          rw [V₀.topologicalClosure_coe]
          exact closure_minimal hV₀_zero (isClosed_singleton.preimage Cn.continuous)
        exact hV_zero (v : ↥V).property
    have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖A.resolvent (n : ℂ)‖) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ M / ((n : ℝ) + ε)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
      have hbd := S.norm_resolvent_complexGenerator_le hS hb (lambda := (n : ℂ))
        (by simp only [Complex.natCast_re]; linarith)
      rw [Complex.natCast_re, sub_neg_eq_add] at hbd
      exact hbd
    have hnorm_smul_bd : ∀ᶠ n : ℕ in atTop, ‖(n : ℂ) • A.resolvent (n : ℂ)‖ ≤ M :=
      Eventually.of_forall fun n ↦ by
        rw [norm_smul, Complex.norm_natCast]
        have h1 : ‖A.resolvent (n : ℂ)‖ ≤ M / ((n : ℝ) + ε) := by
          have hbd := S.norm_resolvent_complexGenerator_le hS hb (lambda := (n : ℂ))
            (by simp only [Complex.natCast_re]; linarith)
          rw [Complex.natCast_re, sub_neg_eq_add] at hbd
          exact hbd
        calc
          (n : ℝ) * ‖A.resolvent (n : ℂ)‖ ≤ (n : ℝ) * (M / ((n : ℝ) + ε)) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
          _ = M * ((n : ℝ) / ((n : ℝ) + ε)) := by ring
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ (by linarith) (by positivity)) hM_pos.le
          _ = M := mul_one M
    have hdense : Dense (A.domain : Set X) :=
      (congrArg SetLike.coe (S.complexGenerator_domain hS)).symm ▸ S.dense_complexDomain hS
    have hu_lim :
        Tendsto (fun n : ℕ ↦ (n : ℂ) • A.resolvent (n : ℂ) (u : X)) atTop (𝓝 (u : X)) :=
      LinearPMap.tendsto_smul_resolvent_apply_of_mem (Eventually.of_forall hres_n) hnorm_zero u
    have hAu_lim :
        Tendsto (fun n : ℕ ↦ (n : ℂ) • A.resolvent (n : ℂ) (A u)) atTop (𝓝 (A u)) :=
      LinearPMap.tendsto_smul_resolvent_apply (Eventually.of_forall hres_n) hnorm_zero
        hnorm_smul_bd hdense (A u)
    let u_n : ℕ → A.domain := fun n ↦
      (n : ℂ) •
        ⟨A.resolvent (n : ℂ) (u : X), LinearPMap.resolvent_mem_domain (hres_n n) (u : X)⟩
    have hCu_n_zero : ∀ n : ℕ, C (u_n n) = 0 := fun n ↦ by
      simp only [u_n, C.map_smul, hCn_zero n, smul_zero]
    have hCu_n_lim : Tendsto (fun n : ℕ ↦ C (u_n n)) atTop (𝓝 (C u)) := by
      obtain ⟨K, _, hK_bd⟩ := (isGraphBounded_iff (S.complexGenerator hS) C).mp hC
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero, mul_zero] using
          ((tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).add
            (tendsto_iff_norm_sub_tendsto_zero.mp hAu_lim)).const_mul K)
      rw [← C.map_sub]
      have hAu_n : (S.complexGenerator hS) (u_n n) =
          (n : ℂ) • (S.complexGenerator hS).resolvent (n : ℂ) (A u) := by
        dsimp only [u_n, A]
        rw [LinearPMap.map_smul, ← LinearPMap.resolvent_apply_comm (hres_n n) u]
      have hbd := hK_bd (u_n n - u)
      rw [Submodule.coe_sub, LinearPMap.map_sub, hAu_n] at hbd
      simpa only [A, u_n, Submodule.coe_smul] using hbd
    have hCu_n_const : Tendsto (fun n : ℕ ↦ C (u_n n)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ (hCu_n_zero n).symm
    exact tendsto_nhds_unique hCu_n_lim hCu_n_const
  have hAV_res_bound : ∀ z : ℂ, z ∈ A_V.continuousResolventSet → z.re < 0 →
      ‖A_V.resolvent z‖ ≤ (Real.sqrt m * |z.re|)⁻¹ := by
    intro z hz_res hz_neg
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    let v : A_V.domain := ⟨A_V.resolvent z y, LinearPMap.resolvent_mem_domain hz_res y⟩
    let u : A.domain := ⟨((v : ↥V) : X), v.property.choose⟩
    have hht := hhautus_bd z hz_neg u
    rw [hC_domV v, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hht
    have hdiff_eq : z • (u : X) - (S.complexGenerator hS) u =
        ((z • (v : ↥V) - A_V v : ↥V) : X) := by
      rw [Submodule.coe_sub, Submodule.coe_smul, hAV_coe v v.property.choose]
    have hsq_eq : m * z.re ^ 2 * ‖(v : ↥V)‖ ^ 2 ≤ ‖z • (v : ↥V) - A_V v‖ ^ 2 := by
      simpa only [u, hdiff_eq, Submodule.norm_coe] using hht
    have hsq_factor :
        (Real.sqrt m * |z.re| * ‖(v : ↥V)‖) ^ 2 ≤ ‖z • (v : ↥V) - A_V v‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hm.le, sq_abs]
      exact hsq_eq
    have hlin : Real.sqrt m * |z.re| * ‖(v : ↥V)‖ ≤ ‖z • (v : ↥V) - A_V v‖ := by
      have hrt := Real.sqrt_le_sqrt hsq_factor
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hrt
    have hv_eq : z • (v : ↥V) - A_V v = y := LinearPMap.smul_sub_apply_resolvent hz_res y
    have hlin' : Real.sqrt m * |z.re| * ‖A_V.resolvent z y‖ ≤ ‖y‖ := by
      simpa only [v, hv_eq] using hlin
    have hc_pos : 0 < Real.sqrt m * |z.re| :=
      mul_pos (Real.sqrt_pos.mpr hm) (abs_pos.mpr hz_neg.ne)
    exact (le_inv_mul_iff₀ hc_pos).mpr hlin'
  have hAV_univ : A_V.continuousResolventSet = Set.univ :=
    resolvent_extend_left_step A_V hm hAV_res_bound hε fun z hz ↦ (hAV_res_half z hz).1
  have hF_diff : Differentiable ℂ A_V.resolvent := by
    rw [← differentiableOn_univ, ← hAV_univ]
    exact (LinearPMap.analyticOnNhd_resolvent A_V).differentiableOn
  let B : ℝ := max (2 * M / ε) (2 / (Real.sqrt m * ε))
  have hF_bd : Bornology.IsBounded (Set.range A_V.resolvent) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : -ε / 2 ≤ z.re
    · have hbd := (hAV_res_half z (by linarith)).2
      refine hbd.trans (le_trans ?_ (le_max_left _ _))
      calc
        M / (z.re + ε) ≤ M / (ε / 2) :=
            div_le_div_of_nonneg_left hM_pos.le (half_pos hε) (by linarith)
        _ = 2 * M / ε := by ring
    · have hz_lt : z.re < -ε / 2 := not_le.mp hz
      have hz_neg : z.re < 0 := hz_lt.trans (by linarith)
      have hz_abs : ε / 2 < |z.re| := by rw [abs_of_neg hz_neg]; linarith
      have hbd := hAV_res_bound z (hAV_univ ▸ mem_univ z) hz_neg
      refine hbd.trans (le_trans ?_ (le_max_right _ _))
      calc
        (Real.sqrt m * |z.re|)⁻¹ ≤ (Real.sqrt m * (ε / 2))⁻¹ :=
            inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hm) (half_pos hε))
              (mul_le_mul_of_nonneg_left hz_abs.le (Real.sqrt_nonneg m))
        _ = 2 / (Real.sqrt m * ε) := by ring
  have hF_const : ∀ z : ℂ, A_V.resolvent 0 = A_V.resolvent z := fun z ↦
    Complex.liouville_theorem_aux hF_diff hF_bd 0 z
  have hF0_zero : A_V.resolvent 0 = 0 := by
    have hnorm_zero : ‖A_V.resolvent 0‖ ≤ 0 := by
      have hlim : Tendsto (fun r : ℝ ↦ M / (r + ε)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [hF_const (r : ℂ)]
      exact (hAV_res_half (r : ℂ) (by simp only [Complex.ofReal_re]; linarith)).2
    ext v
    have hv_le : ‖A_V.resolvent 0 v‖ ≤ 0 :=
      ((A_V.resolvent 0).le_opNorm v).trans
        (by simpa only [zero_mul] using mul_le_mul_of_nonneg_right hnorm_zero (norm_nonneg v))
    exact norm_le_zero_iff.mp hv_le
  have hx₀_V₀ : (x₀ : X) ∈ V₀ := ⟨x₀.property, hx₀_zero⟩
  let v₀ : ↥V := ⟨(x₀ : X), Submodule.le_topologicalClosure V₀ hx₀_V₀⟩
  have hv₀_dom : v₀ ∈ A_V.domain := ⟨x₀.property, hgen_mem_V x₀ hx₀_V₀⟩
  have hv₀_eq := LinearPMap.resolvent_smul_sub_apply
    (hAV_univ ▸ mem_univ (0 : ℂ)) ⟨v₀, hv₀_dom⟩
  rw [hF0_zero, zero_apply] at hv₀_eq
  exact hx₀_ne (congrArg Subtype.val hv₀_eq).symm

end RussellWeiss

/-! ### Section 4: Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- On any nontrivial complex Hilbert space `X`, the zero observation operator fails the
left-half-plane Hautus test for every uniformly exponentially stable complex-linear semigroup. -/
theorem not_satisfiesHautusTest_zero_observation {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hstab : S.IsUniformlyExponentiallyStable) :
    let C : (S.complexGenerator hS).domain →ₗ[ℂ] Y := 0
    ¬ SatisfiesHautusTest S hS C := by
  intro C hH
  have hobs :=
    isApproxObservableInfiniteTime_of_isUniformlyExponentiallyStable_of_satisfiesHautusTest
      hstab ((isGraphBounded_iff _ _).mpr ⟨0, le_rfl, fun x ↦ by simp [C]⟩) hH
  exact (not_observable_zero_observation S hS).1 hobs

/-- Positive witness: approximate observability of `t ↦ exp (-t) • id` on `ℂ` with `C = id`
derived from the Russell–Weiss Hautus criterion. -/
theorem expShift_one_complex_approxObservable_via_hautus :
    let S : StronglyContinuousSemigroup ℂ := (StronglyContinuousSemigroup.id ℂ).expShift 1
    ∃ hS : S.IsComplexLinear,
      IsApproxObservableInfiniteTime S hS (S.complexGenerator hS).domain.subtype := by
  obtain ⟨hS, _, hC, _, _, _, _, _, hhautus, _, _⟩ :=
    expShift_one_complex_observability_witness
  have hstab :
      ((StronglyContinuousSemigroup.id ℂ).expShift 1).IsUniformlyExponentiallyStable := by
    refine (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff _).mpr
      ⟨1, zero_lt_one, 1, ?_⟩
    have hb : (StronglyContinuousSemigroup.id ℂ).HasGrowthBound 0 1 :=
      StronglyContinuousSemigroup.id_hasGrowthBound
    simpa only [zero_sub] using hb.expShift (lambda := 1)
  exact ⟨hS,
    isApproxObservableInfiniteTime_of_isUniformlyExponentiallyStable_of_satisfiesHautusTest
      hstab hC hhautus⟩

/-- Sharpness witness: for `S(t) = e^{-t} I` on `ℂ` and `C = 0`, the half-plane Hautus test holds
(`α = 2`, `m = 1/4`) while the full left-half-plane Hautus test fails. -/
theorem expShift_one_complex_halfPlaneHautus_zero_observation :
    let S : StronglyContinuousSemigroup ℂ := (StronglyContinuousSemigroup.id ℂ).expShift 1
    ∃ hS : S.IsComplexLinear,
      let C : (S.complexGenerator hS).domain →ₗ[ℂ] ℂ := 0
      SatisfiesHalfPlaneHautusTest S hS C ∧ ¬ SatisfiesHautusTest S hS C := by
  let S : StronglyContinuousSemigroup ℂ := (StronglyContinuousSemigroup.id ℂ).expShift 1
  obtain ⟨hS, _⟩ := expShift_one_complex_observability_witness
  have hS_real : ∀ {t : ℝ}, 0 ≤ t → ∀ x : ℂ, S.realOperator t x = Real.exp (-t) • x :=
    fun {t} ht x ↦ by
      rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ 1 t ht,
        ← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
        StronglyContinuousSemigroup.id_apply_apply, one_mul]
  have hgen : ∀ x : (S.complexGenerator hS).domain,
      S.complexGenerator hS x = -(x : ℂ) := fun x ↦ by
    have hd : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s) • (x : ℂ)) (-(x : ℂ)) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.smul_const (x : ℂ)).hasDerivWithinAt
    have h0 := hd.congr (fun s hs ↦ hS_real (mem_Ici.mp hs) (x : ℂ)) (hS_real le_rfl (x : ℂ))
    rw [S.complexGenerator_apply hS]
    exact ((S.realOperator_hasDerivWithinAt_zero_iff (x : ℂ) (-(x : ℂ))).mp h0).2
  let C : (S.complexGenerator hS).domain →ₗ[ℂ] ℂ := 0
  have hhalf : SatisfiesHalfPlaneHautusTest S hS C := by
    refine (satisfiesHalfPlaneHautusTest_iff S hS C).mpr
      ⟨2, by norm_num, 1 / 4, by norm_num, fun s hs x ↦ ?_⟩
    rw [hgen x, sub_neg_eq_add,
      show s • (x : ℂ) + (x : ℂ) = (s + 1) • (x : ℂ) by rw [add_smul, one_smul]]
    change _ ≤ ‖(s + 1) • (x : ℂ)‖ ^ 2 + |s.re| * ‖(0 : ℂ)‖ ^ 2
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_smul, mul_pow,
      ← Complex.normSq_eq_norm_sq (s + 1), Complex.normSq_apply]
    have hre : (1 / 4 : ℝ) * s.re ^ 2 ≤
        (s + 1).re * (s + 1).re + (s + 1).im * (s + 1).im := by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      have hquad : 0 < (s.re + 2) * (3 * s.re + 2) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith [sq_nonneg s.im]
    refine (mul_le_mul_of_nonneg_right hre (sq_nonneg ‖(x : ℂ)‖)).trans_eq ?_
    ring
  have hstab : S.IsUniformlyExponentiallyStable := by
    refine (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S).mpr
      ⟨1, zero_lt_one, 1, ?_⟩
    simpa only [zero_sub] using
      (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 1)
  exact ⟨hS, hhalf, not_satisfiesHautusTest_zero_observation S hS hstab⟩

end Witnesses

end SemigroupObservability

end
