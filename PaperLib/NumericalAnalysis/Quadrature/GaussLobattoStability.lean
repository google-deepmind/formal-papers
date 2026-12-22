module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import PaperLib.NumericalAnalysis.Approximation.HpProjector
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Gauss–Lobatto–Legendre Logarithmic Lebesgue Stability and Gevrey Error Transfer

Sundermann's logarithmic Lebesgue constant bound `Λ_p(x) ≤ C_G (1 + ln p)` for
Gauss–Lobatto–Legendre (GLL) Lagrange interpolation on `[-1, 1]`, Melenk's `C⁰` and `C¹` stability
and polynomial quasi-optimality estimates via A. A. Markov's derivative inequality, abstract
exponential and Gevrey `C⁰`/`C¹` error-transfer theorems together with stretched-exponential
`W^{1,∞}([-1, 1])` convergence for Gevrey-`s` functions, and explicit low-degree (`p = 1, 2`)
nodes, Lebesgue sums, and interpolation witnesses.

## Main declarations

* **Sundermann logarithmic Lebesgue constant bound**: `Quadrature.gaussLobattoLebesgueConst`,
  `Quadrature.gaussLobattoLebesgueConst_pos`, `Quadrature.lebesgueSum_gaussLobattoNodes_le`, and
  `Quadrature.abs_eval_gaussLobattoInterp_le_log`.
* **Melenk `C⁰` and `C¹` stability**: `Quadrature.abs_sub_gaussLobattoInterp_le_of_poly`,
  `Quadrature.abs_sub_gaussLobattoInterp_le`,
  `Quadrature.abs_deriv_sub_gaussLobattoInterp_le_of_poly`, and
  `Quadrature.abs_deriv_sub_gaussLobattoInterp_le`.
* **Gevrey and exponential error transfer**: `Quadrature.exists_gevrey_gaussLobattoInterp_error`,
  `Quadrature.exists_gevrey_gaussLobattoInterp_error_of_deriv`,
  `Quadrature.exists_gevrey_gaussLobattoInterp_w1infty_within`, and
  `Quadrature.exists_gevrey_gaussLobattoInterp_w1infty`.
* **Low-degree (`p = 1, 2`) witnesses**: `Quadrature.gaussLobattoNodes_one_one`,
  `Quadrature.lebesgueSum_gaussLobattoNodes_one`, `Quadrature.gaussLobattoInterp_one_sq`,
  `Quadrature.gaussLobattoInterp_one_sq_ne`, `Quadrature.gaussLobattoNodes_two_one`,
  `Quadrature.gaussLobattoNodes_two_two`, `Quadrature.lebesgueSum_gaussLobattoNodes_two_le`,
  `Quadrature.lebesgueSum_gaussLobattoNodes_two_half`,
  `Quadrature.lebesgueSum_gaussLobattoNodes_two_neg_half`,
  `Quadrature.sSup_lebesgueSum_gaussLobattoNodes_two`, and `Quadrature.gaussLobattoInterp_two_sq`.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Real

namespace Quadrature

/-! ### Sundermann's logarithmic Lebesgue constant bound -/

/-- Sundermann's logarithmic Lebesgue stability constant `2 + 18 * √6` for
Gauss–Lobatto–Legendre Lagrange interpolation on `[-1, 1]`. -/
noncomputable def gaussLobattoLebesgueConst : ℝ := 2 + 18 * Real.sqrt 6

theorem gaussLobattoLebesgueConst_def :
    gaussLobattoLebesgueConst = 2 + 18 * Real.sqrt 6 := rfl

/-- `gaussLobattoLebesgueConst` is strictly positive. -/
theorem gaussLobattoLebesgueConst_pos : 0 < gaussLobattoLebesgueConst := by
  rw [gaussLobattoLebesgueConst_def]; positivity

private lemma sum_range_inv_succ_le_one_add_log {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range p, (1 / ((k : ℝ) + 1)) ≤ 1 + Real.log p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
    rw [Real.log_div hm1.ne' hm2.ne'] at hlog
    have hsub : ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -(1 / ((m : ℝ) + 2)) := by
      field_simp [hm2.ne']; ring
    rw [hsub] at hlog
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Finset.sum_range_succ]
    have hih := ih (by omega)
    push_cast at hih ⊢
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] at *
    linarith

private lemma sum_erase_inv_abs_sub_le {p : ℕ} (hp : 1 ≤ p) (m : Fin (p + 1)) :
    ∑ j ∈ Finset.univ.erase m, (1 / |(j : ℝ) - (m : ℝ)|) ≤ 2 * (1 + Real.log p) := by
  let S_lt : Finset (Fin (p + 1)) := Finset.univ.filter (· < m)
  let S_gt : Finset (Fin (p + 1)) := Finset.univ.filter (m < ·)
  have hunion : Finset.univ.erase m = S_lt ∪ S_gt := by
    ext j; simp only [S_lt, S_gt, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      Finset.mem_union, Finset.mem_filter]
    exact @ne_iff_lt_or_gt (Fin (p + 1)) _ j m
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun j h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hlt_le : ∑ j ∈ S_lt, (1 / |(j : ℝ) - (m : ℝ)|) ≤
      ∑ k ∈ Finset.range p, (1 / ((k : ℝ) + 1)) := by
    let f : Fin (p + 1) → ℕ := fun j ↦ m.val - 1 - j.val
    have hinj : Set.InjOn f S_lt := fun i hi j hj hij ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
      dsimp [f] at hij; omega)
    have hsub : S_lt.image f ⊆ Finset.range p := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; dsimp [f]; omega)
    calc ∑ j ∈ S_lt, (1 / |(j : ℝ) - (m : ℝ)|)
        = ∑ j ∈ S_lt, (1 / ((f j : ℝ) + 1)) := Finset.sum_congr rfl fun j hj ↦ by
            have hj' : j.val < m.val := (Finset.mem_filter.mp hj).2
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj'.le))]
            have hnat : m.val = (m.val - 1 - j.val) + 1 + j.val := by omega
            congr 1; dsimp [f]; conv_lhs => rw [hnat]
            push_cast; ring
      _ = ∑ k ∈ S_lt.image f, (1 / ((k : ℝ) + 1)) :=
          (Finset.sum_image (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) hinj).symm
      _ ≤ ∑ k ∈ Finset.range p, (1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hgt_le : ∑ j ∈ S_gt, (1 / |(j : ℝ) - (m : ℝ)|) ≤
      ∑ k ∈ Finset.range p, (1 / ((k : ℝ) + 1)) := by
    let g : Fin (p + 1) → ℕ := fun j ↦ j.val - m.val - 1
    have hinj : Set.InjOn g S_gt := fun i hi j hj hij ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
      dsimp [g] at hij; omega)
    have hsub : S_gt.image g ⊆ Finset.range p := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; dsimp [g]; omega)
    calc ∑ j ∈ S_gt, (1 / |(j : ℝ) - (m : ℝ)|)
        = ∑ j ∈ S_gt, (1 / ((g j : ℝ) + 1)) := Finset.sum_congr rfl fun j hj ↦ by
            have hj' : m.val < j.val := (Finset.mem_filter.mp hj).2
            rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj'.le))]
            have hnat : j.val = (j.val - m.val - 1) + 1 + m.val := by omega
            congr 1; dsimp [g]; conv_lhs => rw [hnat]
            push_cast; ring
      _ = ∑ k ∈ S_gt.image g, (1 / ((k : ℝ) + 1)) :=
          (Finset.sum_image (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) hinj).symm
      _ ≤ ∑ k ∈ Finset.range p, (1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [hunion, Finset.sum_union hdisj]
  linarith [sum_range_inv_succ_le_one_add_log hp]

private lemma sum_range_two_mul_add_one_div_two (p : ℕ) :
    ∑ k ∈ Finset.range p, (2 * (k : ℝ) + 1) / 2 = (p : ℝ) ^ 2 / 2 := by
  induction p with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma endpoint_basis_abs_le_one {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).eval x| ≤ 1 ∧
      |(Lagrange.basis Finset.univ (gaussLobattoNodes p) (Fin.last p)).eval x| ≤ 1 := by
  have hparseval : ∑ j : Fin (p + 1),
      ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x) ^ 2 /
        gaussLobattoWeights p j ≤ (p : ℝ) * ((p : ℝ) + 1) / 2 := by
    rw [sum_basis_sq_div_gaussLobattoWeights hp x]
    have hleg : ∀ k : ℕ, ((Polynomial.legendre k).eval x) ^ 2 ≤ 1 := fun k ↦ by
      have habs := Polynomial.abs_legendre_eval_le_one k hx
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum_le : ∑ k ∈ Finset.range p, (2 * (k : ℝ) + 1) / 2 *
        ((Polynomial.legendre k).eval x) ^ 2 ≤ (p : ℝ) ^ 2 / 2 := by
      rw [← sum_range_two_mul_add_one_div_two p]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_of_le_one_right (by positivity) (hleg k)
    have hp_le : (p : ℝ) / 2 * ((Polynomial.legendre p).eval x) ^ 2 ≤ (p : ℝ) / 2 :=
      mul_le_of_le_one_right (by positivity) (hleg p)
    linarith [show (p : ℝ) ^ 2 / 2 + (p : ℝ) / 2 = (p : ℝ) * ((p : ℝ) + 1) / 2 by ring]
  have hbound : ∀ j : Fin (p + 1), ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 = 1 →
      |(Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x| ≤ 1 := fun j hP2 ↦ by
    have hterm : ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x) ^ 2 /
        gaussLobattoWeights p j ≤ (p : ℝ) * ((p : ℝ) + 1) / 2 :=
      (Finset.single_le_sum
        (f := fun i : Fin (p + 1) ↦
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) i).eval x) ^ 2 /
            gaussLobattoWeights p i)
        (fun i _ ↦ div_nonneg (sq_nonneg _) (gaussLobattoWeights_pos hp i).le)
        (Finset.mem_univ j)).trans hparseval
    have hw : gaussLobattoWeights p j = 2 / ((p : ℝ) * ((p : ℝ) + 1)) := by
      rw [gaussLobattoWeights_eq hp j, hP2, mul_one]
    have hw_pos : 0 < gaussLobattoWeights p j := gaussLobattoWeights_pos hp j
    have hsq : ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x) ^ 2 ≤ 1 := by
      have h1 := (div_le_iff₀ hw_pos).mp hterm
      rw [hw] at h1
      have hne : (p : ℝ) * ((p : ℝ) + 1) ≠ 0 := by positivity
      calc ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x) ^ 2
          ≤ (p : ℝ) * ((p : ℝ) + 1) / 2 * (2 / ((p : ℝ) * ((p : ℝ) + 1))) := h1
        _ = 1 := by field_simp [hne]
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  refine ⟨hbound 0 ?_, hbound (Fin.last p) ?_⟩
  · rw [gaussLobattoNodes_zero, Polynomial.legendre_eval_neg_one, ← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [gaussLobattoNodes_last hp, Polynomial.legendre_eval_one, one_pow]

private lemma sin_mul_basis_sq_div_weight_le {p : ℕ} (hp : 1 ≤ p) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (m : Fin (p + 1)) :
    Real.sin θ * (((Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)) ^ 2 /
      gaussLobattoWeights p m) ≤ 2 * (p : ℝ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsingle : ((Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)) ^ 2 /
      gaussLobattoWeights p m ≤ ∑ j : Fin (p + 1),
        ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval (-Real.cos θ)) ^ 2 /
          gaussLobattoWeights p j :=
    Finset.single_le_sum
      (f := fun i : Fin (p + 1) ↦
        ((Lagrange.basis Finset.univ (gaussLobattoNodes p) i).eval (-Real.cos θ)) ^ 2 /
          gaussLobattoWeights p i)
      (fun i _ ↦ div_nonneg (sq_nonneg _) (gaussLobattoWeights_pos hp i).le)
      (Finset.mem_univ m)
  have hleg_sin : ∀ k : ℕ, 1 ≤ k →
      Real.sin θ * ((Polynomial.legendre k).eval (-Real.cos θ)) ^ 2 ≤ 1 / (k : ℝ) := fun k hk ↦ by
    have hsp := sqrt_sin_mul_abs_legendre_le hk hθ0 hθpi
    have hsq := pow_le_pow_left₀ (by positivity) hsp 2
    rw [mul_pow, Real.sq_sqrt hsin_pos.le, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
    rwa [Polynomial.legendre_eval_neg, mul_pow,
      show ((-1 : ℝ) ^ k) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]
  calc Real.sin θ * (((Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)) ^ 2 /
          gaussLobattoWeights p m)
      ≤ Real.sin θ * ∑ j : Fin (p + 1),
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval (-Real.cos θ)) ^ 2 /
            gaussLobattoWeights p j := mul_le_mul_of_nonneg_left hsingle hsin_pos.le
    _ = (∑ k ∈ Finset.range p, (2 * (k : ℝ) + 1) / 2 *
          (Real.sin θ * ((Polynomial.legendre k).eval (-Real.cos θ)) ^ 2)) +
        (p : ℝ) / 2 * (Real.sin θ * ((Polynomial.legendre p).eval (-Real.cos θ)) ^ 2) := by
          rw [sum_basis_sq_div_gaussLobattoWeights hp (-Real.cos θ), mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · ring
    _ ≤ (∑ k ∈ Finset.range p, (if k = 0 then (1 / 2 : ℝ) else 3 / 2)) + 1 / 2 := by
          gcongr with k hk
          · split_ifs with hk0
            · subst hk0; simp only [Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_zero,
                Polynomial.eval_one, one_pow, mul_one]
              linarith [Real.sin_le_one θ]
            · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
              have hk_pos : (0 : ℝ) < k := by positivity
              have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
              calc (2 * (k : ℝ) + 1) / 2 *
                      (Real.sin θ * ((Polynomial.legendre k).eval (-Real.cos θ)) ^ 2)
                  ≤ (2 * (k : ℝ) + 1) / 2 * (1 / (k : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hleg_sin k hk1) (by positivity)
                _ ≤ 3 / 2 := by
                    rw [mul_one_div, div_le_iff₀ hk_pos]; linarith
          · have hp_pos : (0 : ℝ) < p := by positivity
            calc (p : ℝ) / 2 * (Real.sin θ * ((Polynomial.legendre p).eval (-Real.cos θ)) ^ 2)
                ≤ (p : ℝ) / 2 * (1 / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hleg_sin p hp) (by positivity)
              _ = 1 / 2 := by field_simp [hp_pos.ne']
    _ ≤ 2 * (p : ℝ) := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
          rw [show n + 1 = 1 + n by omega, Finset.sum_range_add]
          simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, Nat.add_eq_zero_iff,
            one_ne_zero, false_and, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; linarith

private lemma interior_basis_decay {p : ℕ} (hp : 1 ≤ p) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    {j : Fin (p + 1)} (hj0 : j.val ≠ 0) (hjp : j.val ≠ p)
    (hne : -Real.cos θ ≠ gaussLobattoNodes p j) :
    |(Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval (-Real.cos θ)| ≤
      3 * Real.sqrt 6 * Real.pi /
        (2 * (p : ℝ) * |θ - Real.arccos (-gaussLobattoNodes p j)|) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set φ := Real.arccos (-gaussLobattoNodes p j)
  have hj_mem := gaussLobattoNodes_interior_mem_Ioo hp hj0 hjp
  have hcos_φ : Real.cos φ = -gaussLobattoNodes p j :=
    Real.cos_arccos (by linarith [hj_mem.2]) (by linarith [hj_mem.1])
  have hφ0 : 0 < φ := by
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith [hj_mem.2]) (by linarith [hj_mem.1]) le_rfl
  have hφpi : φ < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl (by linarith [hj_mem.2]) (by linarith [hj_mem.1])
  have hθφ_ne : θ ≠ φ := fun heq ↦ hne (by rw [heq, hcos_φ, neg_neg])
  have hdiff_pos : 0 < |θ - φ| := abs_sub_pos.mpr hθφ_ne
  have hdiff_lt_pi : |θ - φ| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
  have hsum_sin : 0 < Real.sin ((θ + φ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_diff_eq : |Real.cos θ - Real.cos φ| =
      2 * Real.sin ((θ + φ) / 2) * Real.sin (|θ - φ| / 2) := by
    have htrig : Real.cos θ - Real.cos φ =
        -2 * Real.sin ((θ + φ) / 2) * Real.sin ((θ - φ) / 2) := by
      have h1 := Real.cos_add ((θ + φ) / 2) ((θ - φ) / 2)
      have h2 := Real.cos_sub ((θ + φ) / 2) ((θ - φ) / 2)
      rw [show (θ + φ) / 2 + (θ - φ) / 2 = θ by ring] at h1
      rw [show (θ + φ) / 2 - (θ - φ) / 2 = φ by ring] at h2
      linarith
    have habs_sin : |Real.sin ((θ - φ) / 2)| = Real.sin (|θ - φ| / 2) := by
      rcases le_or_gt 0 (θ - φ) with hge | hlt
      · rw [abs_of_nonneg hge,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · have hnn : 0 ≤ Real.sin (-(θ - φ) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hneg_sin : Real.sin ((θ - φ) / 2) = -Real.sin (-(θ - φ) / 2) := by
          rw [show -(θ - φ) / 2 = -((θ - φ) / 2) by ring, Real.sin_neg, neg_neg]
        rw [abs_of_neg hlt, hneg_sin, abs_neg, abs_of_nonneg hnn]
    rw [htrig, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hsum_sin, habs_sin]
  have ham_gm : Real.sqrt (Real.sin θ) * Real.sqrt (Real.sin φ) ≤ Real.sin ((θ + φ) / 2) := by
    have h1 : 2 * (Real.sqrt (Real.sin θ) * Real.sqrt (Real.sin φ)) ≤
        Real.sin θ + Real.sin φ := by
      have hsq : 0 ≤ (Real.sqrt (Real.sin θ) - Real.sqrt (Real.sin φ)) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt hsin_θ.le, Real.sq_sqrt hsin_φ.le]
    have h2 : Real.sin θ + Real.sin φ =
        2 * Real.sin ((θ + φ) / 2) * Real.cos ((θ - φ) / 2) := by
      have ha := Real.sin_add ((θ + φ) / 2) ((θ - φ) / 2)
      have hb := Real.sin_sub ((θ + φ) / 2) ((θ - φ) / 2)
      rw [show (θ + φ) / 2 + (θ - φ) / 2 = θ by ring] at ha
      rw [show (θ + φ) / 2 - (θ - φ) / 2 = φ by ring] at hb
      linarith
    have h3 : Real.sin ((θ + φ) / 2) * Real.cos ((θ - φ) / 2) ≤ Real.sin ((θ + φ) / 2) :=
      mul_le_of_le_one_right hsum_sin.le (Real.cos_le_one _)
    linarith
  have hjordan : |θ - φ| / Real.pi ≤ Real.sin (|θ - φ| / 2) := by
    have h := Real.mul_le_sin (show 0 ≤ |θ - φ| / 2 by positivity)
      (show |θ - φ| / 2 ≤ Real.pi / 2 by linarith)
    calc |θ - φ| / Real.pi = 2 / Real.pi * (|θ - φ| / 2) := by ring
      _ ≤ Real.sin (|θ - φ| / 2) := h
  have hcos_lb : 2 * (Real.sqrt (Real.sin θ) * Real.sqrt (Real.sin φ)) * (|θ - φ| / Real.pi) ≤
      |Real.cos θ - Real.cos φ| := by
    rw [hcos_diff_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ham_gm zero_le_two) hjordan
      (by positivity) (by positivity)
  have hw_ub := (gaussLobattoWeights_interior_le hp hj0 hjp).2
  rw [gaussLobattoWeights_eq hp j] at hw_ub
  have hP_ne := legendre_ne_zero_gaussLobattoNodes hp j
  have hP_pos : 0 < |(Polynomial.legendre p).eval (gaussLobattoNodes p j)| :=
    abs_pos.mpr hP_ne
  have hP_lb : (p : ℝ) * Real.sqrt p ≤ Real.sqrt 6 * Real.sqrt (Real.sin φ) *
      ((p : ℝ) * ((p : ℝ) + 1) * |(Polynomial.legendre p).eval (gaussLobattoNodes p j)|) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hp_pos.le, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hsin_φ.le, mul_pow, sq_abs]
    have h1 : 2 * (p : ℝ) ≤ 12 * Real.sin φ *
        ((p : ℝ) * ((p : ℝ) + 1) * ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp_pos] at hw_ub
      linarith
    have h2 : 1 ≤ 6 * Real.sin φ * ((p : ℝ) + 1) *
        ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 := by nlinarith
    have h3 : (p : ℝ) ^ 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 * ((p : ℝ) + 1) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (p : ℝ) ^ 2 * ((p : ℝ) + 1) by positivity)
    nlinarith
  have hderiv_ub := sin_mul_sqrt_sin_mul_abs_deriv_legendre_le hp hθ0 hθpi
  have hderiv_parity : |(Polynomial.legendre p).derivative.eval (-Real.cos θ)| =
      |(Polynomial.legendre p).derivative.eval (Real.cos θ)| := by
    have hneg := congrArg (Polynomial.eval (Real.cos θ))
      (Polynomial.iterate_derivative_legendre_comp_neg p 1)
    simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hneg
    rw [hneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hnum_ub : (1 - (-Real.cos θ) ^ 2) *
      |(Polynomial.legendre p).derivative.eval (-Real.cos θ)| ≤
      3 * Real.sqrt p * Real.sqrt (Real.sin θ) := by
    have hsin_sq : Real.sin θ ^ 2 =
        Real.sqrt (Real.sin θ) * (Real.sin θ * Real.sqrt (Real.sin θ)) := by
      rw [mul_left_comm, ← sq, Real.sq_sqrt hsin_θ.le, sq]
    rw [neg_sq, show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      hderiv_parity, hsin_sq, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hderiv_ub (Real.sqrt_nonneg (Real.sin θ))]
  have h1m_nn : 0 ≤ 1 - (-Real.cos θ) ^ 2 := by
    rw [neg_sq]; linarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  rw [eval_basis_gaussLobattoNodes hp j hne, abs_div, abs_neg, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg h1m_nn, abs_of_pos (by positivity : 0 < (p : ℝ) * ((p : ℝ) + 1)),
    show |-Real.cos θ - gaussLobattoNodes p j| = |Real.cos θ - Real.cos φ| by
      have hsub : -Real.cos θ - gaussLobattoNodes p j = -(Real.cos θ - Real.cos φ) := by
        linarith [hcos_φ]
      rw [hsub, abs_neg]]
  have hden_lb : (p : ℝ) * Real.sqrt p / (Real.sqrt 6 * Real.sqrt (Real.sin φ)) *
      (2 * (Real.sqrt (Real.sin θ) * Real.sqrt (Real.sin φ)) * (|θ - φ| / Real.pi)) ≤
      (p : ℝ) * ((p : ℝ) + 1) * |(Polynomial.legendre p).eval (gaussLobattoNodes p j)| *
        |Real.cos θ - Real.cos φ| :=
    mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith)) hcos_lb
      (by positivity) (by positivity)
  calc (1 - (-Real.cos θ) ^ 2) * |(Polynomial.legendre p).derivative.eval (-Real.cos θ)| /
          ((p : ℝ) * ((p : ℝ) + 1) * |(Polynomial.legendre p).eval (gaussLobattoNodes p j)| *
            |Real.cos θ - Real.cos φ|)
      ≤ (3 * Real.sqrt p * Real.sqrt (Real.sin θ)) /
          ((p : ℝ) * Real.sqrt p / (Real.sqrt 6 * Real.sqrt (Real.sin φ)) *
            (2 * (Real.sqrt (Real.sin θ) * Real.sqrt (Real.sin φ)) * (|θ - φ| / Real.pi))) :=
        div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
    _ = 3 * Real.sqrt 6 * Real.pi / (2 * (p : ℝ) * |θ - φ|) := by
        field_simp [hp_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne',
          (Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hsin_θ).ne',
          (Real.sqrt_pos.mpr hsin_φ).ne', Real.pi_pos.ne', hdiff_pos.ne']

private lemma mul_sin_le_mul_sin_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) : a * Real.sin b ≤ b * Real.sin a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos ha
      Real.continuous_sin.continuousOn fun t _ ↦ Real.hasDerivAt_sin t
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
      Real.continuous_sin.continuousOn fun t _ ↦ Real.hasDerivAt_sin t
    rw [Real.sin_zero, sub_zero, sub_zero] at hslope₁
    have hcos_le : Real.cos c₂ ≤ Real.cos c₁ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hc₁.1.le (by linarith [hc₂.2, Real.pi_pos])
        (hc₁.2.trans hc₂.1).le
    rw [hslope₁, hslope₂, div_le_div_iff₀ (sub_pos.mpr hlt) ha] at hcos_le
    linarith

private lemma nearest_interior_basis_le {p : ℕ} (hp : 1 ≤ p) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) {m : Fin (p + 1)} (hm0 : m.val ≠ 0) (hmp : m.val ≠ p)
    (hne : -Real.cos θ ≠ gaussLobattoNodes p m) :
    |(Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)| ≤
      9 * Real.sqrt 6 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set φ := Real.arccos (-gaussLobattoNodes p m)
  by_cases hfar : Real.pi / (4 * ((p : ℝ) + 1 / 2)) ≤ |θ - φ|
  · calc |(Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)|
        ≤ 3 * Real.sqrt 6 * Real.pi / (2 * (p : ℝ) * |θ - φ|) :=
          interior_basis_decay hp hθ0 hθpi hm0 hmp hne
      _ ≤ 3 * Real.sqrt 6 * Real.pi /
            (2 * (p : ℝ) * (Real.pi / (4 * ((p : ℝ) + 1 / 2)))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hfar (by positivity))
      _ = 6 * Real.sqrt 6 * ((p : ℝ) + 1 / 2) / (p : ℝ) := by
          field_simp [hp_pos.ne', Real.pi_pos.ne', (by positivity : (p : ℝ) + 1 / 2 ≠ 0)]; ring
      _ ≤ 9 * Real.sqrt 6 := by
          rw [div_le_iff₀ hp_pos]; nlinarith [Real.sqrt_nonneg 6]
  · push Not at hfar
    have hgap0 := arccos_neg_gaussLobattoNodes_gap hp m 0
    have hgapP := arccos_neg_gaussLobattoNodes_gap hp (Fin.last p) m
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, gaussLobattoNodes_zero, neg_neg,
      Real.arccos_one, Fin.val_last, gaussLobattoNodes_last hp, Real.arccos_neg_one] at hgap0 hgapP
    have hφ_lo : Real.pi / ((p : ℝ) + 1 / 2) ≤ φ := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m.val by omega)
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.arccos_nonneg _)] at hgap0
      exact (le_mul_of_one_le_left (by positivity) h1).trans hgap0
    have hφ_hi : Real.pi / ((p : ℝ) + 1 / 2) ≤ Real.pi - φ := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) - (m : ℝ) := by
        have : ((m.val + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show m.val + 1 ≤ p by omega)
        push_cast at this; linarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr (Real.arccos_le_pi _))]
        at hgapP
      exact (le_mul_of_one_le_left (by positivity) h1).trans hgapP
    set α_m := min φ (Real.pi - φ)
    set α := min θ (Real.pi - θ)
    have hα_m_lo : Real.pi / ((p : ℝ) + 1 / 2) ≤ α_m := le_min hφ_lo hφ_hi
    have hα_m_pos : 0 < α_m := lt_of_lt_of_le (by positivity) hα_m_lo
    have hα_m_pi2 : α_m ≤ Real.pi / 2 := by
      rcases le_total φ (Real.pi / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have hα_pi2 : α ≤ Real.pi / 2 := by
      rcases le_total θ (Real.pi / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have hdiff_min : |α - α_m| ≤ |θ - φ| := by
      dsimp only [α, α_m]
      rcases le_total θ (Real.pi - θ) with h1 | h1 <;>
        rcases le_total φ (Real.pi - φ) with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, h1, h2]
      · exact le_rfl
      · rw [abs_le]; constructor <;> linarith [le_abs_self (θ - φ), neg_le_abs (θ - φ)]
      · rw [abs_le]; constructor <;> linarith [le_abs_self (θ - φ), neg_le_abs (θ - φ)]
      · rw [show Real.pi - θ - (Real.pi - φ) = -(θ - φ) by ring, abs_neg]
    have hα_gt : (3 / 4 : ℝ) * α_m < α := by
      have hlt : |α - α_m| < (1 / 4 : ℝ) * α_m :=
        hdiff_min.trans_lt (hfar.trans_le (by
          rw [show Real.pi / (4 * ((p : ℝ) + 1 / 2)) =
            (1 / 4 : ℝ) * (Real.pi / ((p : ℝ) + 1 / 2)) by
              field_simp [(by positivity : (p : ℝ) + 1 / 2 ≠ 0)]]
          gcongr))
      linarith [(abs_lt.mp hlt).1]
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_gt.le
    have hsin_α : Real.sin α = Real.sin θ := by
      rcases le_total θ (Real.pi - θ) with h | h
      · simp [α, min_eq_left h]
      · simp [α, min_eq_right h]
    have hsin_α_m : Real.sin α_m = Real.sin φ := by
      rcases le_total φ (Real.pi - φ) with h | h
      · simp [α_m, min_eq_left h]
      · simp [α_m, min_eq_right h]
    have hsin_ratio : (3 / 4 : ℝ) * Real.sin φ ≤ Real.sin θ := by
      rw [← hsin_α, ← hsin_α_m]
      have hsin_m_nn : 0 ≤ Real.sin α_m :=
        (Real.sin_pos_of_pos_of_lt_pi hα_m_pos (by linarith [Real.pi_pos])).le
      rcases le_or_gt α_m α with hle | hgt
      · exact (by linarith : (3 / 4 : ℝ) * Real.sin α_m ≤ Real.sin α_m).trans
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hα_pi2 hle)
      · have hmvt := mul_sin_le_mul_sin_of_le hα_pos hgt.le hα_m_pi2
        nlinarith [mul_le_mul_of_nonneg_right hα_gt.le hsin_m_nn]
    have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hw_m := (gaussLobattoWeights_interior_le hp hm0 hmp).2
    have hparseval := sin_mul_basis_sq_div_weight_le hp hθ0 hθpi m
    have hw_pos := gaussLobattoWeights_pos hp m
    have hsq_le : ((Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)) ^ 2 ≤
        32 := by
      have h1 : ((Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)) ^ 2 ≤
          gaussLobattoWeights p m * (2 * (p : ℝ) / Real.sin θ) := by
        rw [mul_div_assoc', le_div_iff₀ hsin_θ]
        have hmul := mul_le_mul_of_nonneg_right hparseval hw_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hw_pos.ne'] at hmul; linarith
      calc ((Lagrange.basis Finset.univ (gaussLobattoNodes p) m).eval (-Real.cos θ)) ^ 2
          ≤ gaussLobattoWeights p m * (2 * (p : ℝ) / Real.sin θ) := h1
        _ ≤ (12 * (Real.sin φ / (p : ℝ))) * (2 * (p : ℝ) / Real.sin θ) :=
            mul_le_mul_of_nonneg_right hw_m (by positivity)
        _ = 24 * Real.sin φ / Real.sin θ := by field_simp [hp_pos.ne', hsin_θ.ne']; ring
        _ ≤ 32 := by rw [div_le_iff₀ hsin_θ]; linarith
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]; linarith

/-- **Sundermann's Logarithmic Lebesgue Constant Bound**: for every `1 ≤ p` and every
`x ∈ [-1, 1]`, the Gauss–Lobatto–Legendre Lebesgue function satisfies
`Lagrange.lebesgueSum (gaussLobattoNodes p) x ≤ gaussLobattoLebesgueConst * (1 + Real.log p)`. -/
theorem lebesgueSum_gaussLobattoNodes_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueSum (gaussLobattoNodes p) x ≤
      gaussLobattoLebesgueConst * (1 + Real.log p) := by
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  by_cases hnode : ∃ j₀ : Fin (p + 1), x = gaussLobattoNodes p j₀
  · obtain ⟨j₀, rfl⟩ := hnode
    rw [Lagrange.lebesgueSum_apply, Finset.sum_eq_single j₀]
    · rw [Lagrange.eval_basis_self (injective_gaussLobattoNodes p).injOn (Finset.mem_univ j₀),
        abs_one, gaussLobattoLebesgueConst_def]
      nlinarith [Real.sqrt_nonneg 6]
    · intro j _ hj; rw [Lagrange.eval_basis_of_ne hj (Finset.mem_univ j₀), abs_zero]
    · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
  · push Not at hnode
    have hx_gt : -1 < x := lt_of_le_of_ne hx.1 fun h ↦
      hnode 0 (by rw [gaussLobattoNodes_zero]; exact h.symm)
    have hx_lt : x < 1 := lt_of_le_of_ne hx.2 fun h ↦
      hnode (Fin.last p) (by rw [gaussLobattoNodes_last hp]; exact h)
    set θ := Real.arccos (-x)
    have hcos_θ : -Real.cos θ = x := by rw [Real.cos_arccos (by linarith) (by linarith), neg_neg]
    have hθ0 : 0 < θ :=
      Real.arccos_one ▸ Real.arccos_lt_arccos (by linarith) (by linarith) le_rfl
    have hθpi : θ < Real.pi :=
      Real.arccos_neg_one ▸ Real.arccos_lt_arccos le_rfl (by linarith) (by linarith)
    let φ : Fin (p + 1) → ℝ := fun j ↦ Real.arccos (-gaussLobattoNodes p j)
    obtain ⟨m, -, hm_min⟩ := Finset.exists_min_image Finset.univ (fun j ↦ |θ - φ j|)
      Finset.univ_nonempty
    obtain ⟨hend0, hendP⟩ := endpoint_basis_abs_le_one hp hx
    have hpt : ∀ j : Fin (p + 1),
        |(Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x| ≤
          (if j = 0 then 1 else 0) + (if j = Fin.last p then 1 else 0) +
            (if j = m then 9 * Real.sqrt 6
              else 9 * Real.sqrt 6 / 2 * (1 / |(j : ℝ) - (m : ℝ)|)) := fun j ↦ by
      have h3_nn : 0 ≤ if j = m then 9 * Real.sqrt 6
          else 9 * Real.sqrt 6 / 2 * (1 / |(j : ℝ) - (m : ℝ)|) := by split_ifs <;> positivity
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte]
        have h2_nn : 0 ≤ (if (0 : Fin (p + 1)) = Fin.last p then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
      · by_cases hjp : j = Fin.last p
        · subst hjp; simp only [hj0, ↓reduceIte, zero_add]; linarith
        · simp only [hj0, hjp, ↓reduceIte, add_zero, zero_add]
          have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hjp' : j.val ≠ p := fun h ↦ hjp (Fin.ext h)
          split_ifs with hjm
          · subst hjm; rw [← hcos_θ]
            exact nearest_interior_basis_le hp hθ0 hθpi hj0' hjp' (by rw [hcos_θ]; exact hnode j)
          · have hdec := interior_basis_decay hp hθ0 hθpi hj0' hjp' (by rw [hcos_θ]; exact hnode j)
            rw [hcos_θ] at hdec
            have hgap := arccos_neg_gaussLobattoNodes_gap hp j m
            have htri : |φ j - φ m| ≤ 2 * |θ - φ j| := by
              have h1 := abs_sub_le (φ j) θ (φ m)
              rw [abs_sub_comm (φ j) θ] at h1
              linarith [hm_min j (Finset.mem_univ j)]
            have hθφ_lb : |(j : ℝ) - (m : ℝ)| * Real.pi / (2 * ((p : ℝ) + 1 / 2)) ≤ |θ - φ j| := by
              rw [div_le_iff₀ (by positivity)]
              have h2 : |(j : ℝ) - (m : ℝ)| * (Real.pi / ((p : ℝ) + 1 / 2)) =
                  |(j : ℝ) - (m : ℝ)| * Real.pi / ((p : ℝ) + 1 / 2) := by ring
              linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) + 1 / 2)).mp
                (h2 ▸ hgap.trans htri)]
            have hjm_pos : 0 < |(j : ℝ) - (m : ℝ)| :=
              abs_sub_pos.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hjm))
            have hp_pos : (0 : ℝ) < p := by positivity
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
            have hfrac_le : ((p : ℝ) + 1 / 2) / (p : ℝ) ≤ 3 / 2 := by
              rw [div_le_iff₀ hp_pos]; linarith
            calc |(Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x|
                ≤ 3 * Real.sqrt 6 * Real.pi / (2 * (p : ℝ) * |θ - φ j|) := hdec
              _ ≤ 3 * Real.sqrt 6 * Real.pi /
                    (2 * (p : ℝ) * (|(j : ℝ) - (m : ℝ)| * Real.pi /
                      (2 * ((p : ℝ) + 1 / 2)))) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left hθφ_lb (by positivity))
              _ = (3 * Real.sqrt 6 / |(j : ℝ) - (m : ℝ)|) * (((p : ℝ) + 1 / 2) / (p : ℝ)) := by
                  field_simp [hp_pos.ne', Real.pi_pos.ne', hjm_pos.ne',
                    (by positivity : (p : ℝ) + 1 / 2 ≠ 0)]
              _ ≤ (3 * Real.sqrt 6 / |(j : ℝ) - (m : ℝ)|) * (3 / 2) :=
                  mul_le_mul_of_nonneg_left hfrac_le (by positivity)
              _ = 9 * Real.sqrt 6 / 2 * (1 / |(j : ℝ) - (m : ℝ)|) := by ring
    rw [Lagrange.lebesgueSum_apply]
    calc ∑ j : Fin (p + 1), |(Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x|
        ≤ ∑ j : Fin (p + 1), ((if j = 0 then (1 : ℝ) else 0) +
            (if j = Fin.last p then 1 else 0) +
            (if j = m then 9 * Real.sqrt 6
              else 9 * Real.sqrt 6 / 2 * (1 / |(j : ℝ) - (m : ℝ)|))) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = 1 + 1 + (9 * Real.sqrt 6 +
            9 * Real.sqrt 6 / 2 * ∑ j ∈ Finset.univ.erase m, (1 / |(j : ℝ) - (m : ℝ)|)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          congr 1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      _ ≤ 2 + 9 * Real.sqrt 6 + 9 * Real.sqrt 6 * (1 + Real.log p) := by
          nlinarith [sum_erase_inv_abs_sub_le hp m, Real.sqrt_nonneg 6]
      _ ≤ gaussLobattoLebesgueConst * (1 + Real.log p) := by
          rw [gaussLobattoLebesgueConst_def]; nlinarith [Real.sqrt_nonneg 6]

/-- Logarithmic `L^∞` stability bound for Gauss–Lobatto–Legendre interpolation on `[-1, 1]`. -/
theorem abs_eval_gaussLobattoInterp_le_log {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℝ} {M : ℝ}
    (hu : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |u t| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(gaussLobattoInterp p u).eval x| ≤
      gaussLobattoLebesgueConst * (1 + Real.log p) * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu (-1) ⟨le_rfl, by norm_num⟩)
  exact (abs_eval_gaussLobattoInterp_le p hu x).trans
    (mul_le_mul_of_nonneg_right (lebesgueSum_gaussLobattoNodes_le hp hx) hM)

/-! ### Melenk `C⁰` and `C¹` stability of Gauss–Lobatto–Legendre interpolation -/

/-- Melenk `C⁰` polynomial quasi-optimality bound for Gauss–Lobatto–Legendre interpolation
on `[-1, 1]`. -/
theorem abs_sub_gaussLobattoInterp_le_of_poly {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℝ} {q : ℝ[X]}
    (hq : q.natDegree ≤ p) {E₀ : ℝ}
    (hE₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |u t - q.eval t| ≤ E₀) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |u x - (gaussLobattoInterp p u).eval x| ≤
      (1 + gaussLobattoLebesgueConst * (1 + Real.log p)) * E₀ := by
  have hr_eq : gaussLobattoInterp p (fun t ↦ u t - q.eval t) = gaussLobattoInterp p u - q := by
    rw [gaussLobattoInterp_sub, gaussLobattoInterp_poly hq]
  have hdecomp : u x - (gaussLobattoInterp p u).eval x =
      (u x - q.eval x) - (gaussLobattoInterp p (fun t ↦ u t - q.eval t)).eval x := by
    rw [hr_eq, Polynomial.eval_sub]; ring
  rw [hdecomp]
  have hr_bd := abs_eval_gaussLobattoInterp_le_log hp hE₀ hx
  have hu_bd := hE₀ x hx
  linarith [abs_sub (u x - q.eval x) ((gaussLobattoInterp p (fun t ↦ u t - q.eval t)).eval x)]

/-- Melenk `C⁰` stability bound for Gauss–Lobatto–Legendre interpolation on `[-1, 1]`. -/
theorem abs_sub_gaussLobattoInterp_le {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℝ} {M : ℝ}
    (hu : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |u t| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |u x - (gaussLobattoInterp p u).eval x| ≤
      (1 + gaussLobattoLebesgueConst) * (1 + Real.log p) * M := by
  have h0 := abs_sub_gaussLobattoInterp_le_of_poly hp (q := 0) (by simp)
    (fun t ht ↦ by simpa using hu t ht) hx
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu (-1) ⟨le_rfl, by norm_num⟩)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

/-- Melenk `C¹` polynomial quasi-optimality bound for Gauss–Lobatto–Legendre interpolation
on `[-1, 1]` via A. A. Markov's polynomial derivative inequality. -/
theorem abs_deriv_sub_gaussLobattoInterp_le_of_poly {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℝ} {q : ℝ[X]}
    (hq : q.natDegree ≤ p) {E₀ E₁ : ℝ}
    (hE₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |u t - q.eval t| ≤ E₀)
    (hE₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |derivWithin u (Set.Icc (-1 : ℝ) 1) t - q.derivative.eval t| ≤ E₁)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |derivWithin u (Set.Icc (-1 : ℝ) 1) x - (gaussLobattoInterp p u).derivative.eval x| ≤
      E₁ + gaussLobattoLebesgueConst * (1 + Real.log p) * (p : ℝ) ^ 2 * E₀ := by
  set r : ℝ[X] := gaussLobattoInterp p (fun t ↦ u t - q.eval t)
  have hr_eq : r = gaussLobattoInterp p u - q := by
    dsimp [r]; rw [gaussLobattoInterp_sub, gaussLobattoInterp_poly hq]
  have hdecomp : derivWithin u (Set.Icc (-1 : ℝ) 1) x -
      (gaussLobattoInterp p u).derivative.eval x =
      (derivWithin u (Set.Icc (-1 : ℝ) 1) x - q.derivative.eval x) - r.derivative.eval x := by
    rw [hr_eq, Polynomial.derivative_sub, Polynomial.eval_sub]; ring
  have hr_deg : r.natDegree ≤ p := natDegree_gaussLobattoInterp_le p _
  have hr_sup : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |r.eval t| ≤ gaussLobattoLebesgueConst * (1 + Real.log p) * E₀ :=
    fun _ ht ↦ abs_eval_gaussLobattoInterp_le_log hp hE₀ ht
  have hmarkov := Polynomial.abs_eval_derivative_le hr_deg hr_sup hx
  rw [hdecomp]
  have h1 := hE₁ x hx
  linarith [abs_sub (derivWithin u (Set.Icc (-1 : ℝ) 1) x - q.derivative.eval x)
    (r.derivative.eval x)]

/-- Melenk `C¹` stability bound for Gauss–Lobatto–Legendre interpolation on `[-1, 1]` via
A. A. Markov's polynomial derivative inequality. -/
theorem abs_deriv_sub_gaussLobattoInterp_le {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hu₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |u t| ≤ M₀)
    (hu₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |derivWithin u (Set.Icc (-1 : ℝ) 1) t| ≤ M₁)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |derivWithin u (Set.Icc (-1 : ℝ) 1) x - (gaussLobattoInterp p u).derivative.eval x| ≤
      M₁ + gaussLobattoLebesgueConst * (1 + Real.log p) * (p : ℝ) ^ 2 * M₀ :=
  abs_deriv_sub_gaussLobattoInterp_le_of_poly hp (q := 0) (by simp)
    (fun t ht ↦ by simpa using hu₀ t ht) (fun t ht ↦ by simpa using hu₁ t ht) hx

/-! ### Gevrey and exponential error transfer for Gauss–Lobatto–Legendre interpolation -/

private lemma poly_log_mul_exp_neg_le {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {p : ℕ} (hp : 1 ≤ p) :
    (2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst * (1 + Real.log p)) *
      Real.exp (-δ * (p : ℝ) ^ (1 / s)) ≤
      (2 + 2 * gaussLobattoLebesgueConst) * ((Nat.ceil (3 * s)).factorial : ℝ) /
        δ ^ Nat.ceil (3 * s) := by
  set k : ℕ := Nat.ceil (3 * s)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog : 1 + Real.log p ≤ (p : ℝ) := by linarith [Real.log_le_sub_one_of_pos hp_pos]
  have hCG_pos := gaussLobattoLebesgueConst_pos
  have hpoly : 2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst * (1 + Real.log p) ≤
      (2 + 2 * gaussLobattoLebesgueConst) * (p : ℝ) ^ 3 := by
    have h1 : (1 + (p : ℝ) ^ 2) * (1 + Real.log p) ≤ 2 * (p : ℝ) ^ 3 := by
      have hp2_ge : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      nlinarith [show (p : ℝ) ≤ (p : ℝ) ^ 3 by nlinarith,
        show (1 + (p : ℝ) ^ 2) * (p : ℝ) ≤ 2 * (p : ℝ) ^ 3 by nlinarith]
    nlinarith [mul_le_mul_of_nonneg_left h1 hCG_pos.le, (one_le_pow₀ hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 3)]
  have hrpow1 : 1 ≤ (p : ℝ) ^ (1 / s) := Real.one_le_rpow hp1 (by positivity)
  have hp3_le : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ (1 / s)) ^ k := by
    calc (p : ℝ) ^ 3 = (p : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast (p : ℝ) 3).symm
      _ = ((p : ℝ) ^ (1 / s)) ^ (3 * s) := by
          rw [← Real.rpow_mul hp_pos.le, show 1 / s * (3 * s) = 3 by field_simp [hs.ne']]
      _ ≤ ((p : ℝ) ^ (1 / s)) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hrpow1 (Nat.le_ceil (3 * s))
      _ = ((p : ℝ) ^ (1 / s)) ^ k := Real.rpow_natCast _ k
  set t : ℝ := δ * (p : ℝ) ^ (1 / s)
  have ht_pos : 0 < t := by positivity
  have htaylor : t ^ k / (k.factorial : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg ht_pos.le (k + 1))
  have hexp_inv : (p : ℝ) ^ 3 * Real.exp (-t) ≤ (k.factorial : ℝ) / δ ^ k := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos t) (pow_pos hδ k)]
    have htk : (p : ℝ) ^ 3 * δ ^ k ≤ t ^ k := by
      dsimp [t]; rw [mul_pow, mul_comm (δ ^ k)]
      exact mul_le_mul_of_nonneg_right hp3_le (by positivity)
    linarith [(div_le_iff₀ (by positivity)).mp htaylor]
  calc (2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst * (1 + Real.log p)) *
          Real.exp (-δ * (p : ℝ) ^ (1 / s))
      ≤ ((2 + 2 * gaussLobattoLebesgueConst) * (p : ℝ) ^ 3) * Real.exp (-t) := by
        dsimp [t]; rw [neg_mul]; exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = (2 + 2 * gaussLobattoLebesgueConst) * ((p : ℝ) ^ 3 * Real.exp (-t)) := by ring
    _ ≤ (2 + 2 * gaussLobattoLebesgueConst) * ((k.factorial : ℝ) / δ ^ k) :=
        mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = (2 + 2 * gaussLobattoLebesgueConst) * (k.factorial : ℝ) / δ ^ k := by ring

/-- Abstract Gevrey and exponential `C⁰` error-transfer theorem for Gauss–Lobatto–Legendre
interpolation on `[-1, 1]`. -/
theorem exists_gevrey_gaussLobattoInterp_error {s σ σ' : ℝ} (hs : 0 < s) (hσ' : σ' < σ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (C₀ : ℝ) (u : ℝ → ℝ),
        (∀ p : ℕ, 1 ≤ p → ∃ q : ℝ[X], q.natDegree ≤ p ∧
          ∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |u x - q.eval x| ≤ C₀ * Real.exp (-σ * (p : ℝ) ^ (1 / s))) →
        ∀ p : ℕ, 1 ≤ p → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          |u x - (gaussLobattoInterp p u).eval x| ≤
            C * C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s)) := by
  set δ : ℝ := σ - σ'
  have hδ : 0 < δ := sub_pos.mpr hσ'
  set k : ℕ := Nat.ceil (3 * s)
  refine ⟨(2 + 2 * gaussLobattoLebesgueConst) * (k.factorial : ℝ) / δ ^ k,
    by have := gaussLobattoLebesgueConst_pos; positivity, fun C₀ u happrox p hp x hx ↦ ?_⟩
  obtain ⟨q, hq_deg, hq_bd⟩ := happrox p hp
  have hC₀_nn : 0 ≤ C₀ := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hq_bd (-1) ⟨le_rfl, by norm_num⟩)) (Real.exp_pos _)
  have hc0 := abs_sub_gaussLobattoInterp_le_of_poly hp hq_deg hq_bd hx
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have hCG := gaussLobattoLebesgueConst_pos
  have hfac_le : 1 + gaussLobattoLebesgueConst * (1 + Real.log p) ≤
      2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst * (1 + Real.log p) := by
    linarith [show 0 ≤ (p : ℝ) ^ 2 * gaussLobattoLebesgueConst * (1 + Real.log p) by positivity]
  have hexp_split : Real.exp (-σ * (p : ℝ) ^ (1 / s)) =
      Real.exp (-δ * (p : ℝ) ^ (1 / s)) * Real.exp (-σ' * (p : ℝ) ^ (1 / s)) := by
    rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
  calc |u x - (gaussLobattoInterp p u).eval x|
      ≤ (2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst * (1 + Real.log p)) *
          (C₀ * Real.exp (-σ * (p : ℝ) ^ (1 / s))) :=
        hc0.trans (mul_le_mul_of_nonneg_right hfac_le (by positivity))
    _ = ((2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst * (1 + Real.log p)) *
          Real.exp (-δ * (p : ℝ) ^ (1 / s))) *
          (C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s))) := by rw [hexp_split]; ring
    _ ≤ ((2 + 2 * gaussLobattoLebesgueConst) * (k.factorial : ℝ) / δ ^ k) *
          (C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s))) :=
        mul_le_mul_of_nonneg_right (poly_log_mul_exp_neg_le hs hδ hp) (by positivity)
    _ = (2 + 2 * gaussLobattoLebesgueConst) * (k.factorial : ℝ) / δ ^ k *
          C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s)) := by ring

/-- Abstract Gevrey and exponential `C¹` (`W^{1,∞}`) error-transfer theorem for
Gauss–Lobatto–Legendre interpolation on `[-1, 1]`. -/
theorem exists_gevrey_gaussLobattoInterp_error_of_deriv {s σ σ' : ℝ} (hs : 0 < s)
    (hσ' : σ' < σ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (C₀ : ℝ) (u : ℝ → ℝ),
        (∀ p : ℕ, 1 ≤ p → ∃ q : ℝ[X], q.natDegree ≤ p ∧
          ∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |u x - q.eval x| ≤ C₀ * Real.exp (-σ * (p : ℝ) ^ (1 / s)) ∧
              |derivWithin u (Set.Icc (-1 : ℝ) 1) x - q.derivative.eval x| ≤
                C₀ * Real.exp (-σ * (p : ℝ) ^ (1 / s))) →
        ∀ p : ℕ, 1 ≤ p → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          |u x - (gaussLobattoInterp p u).eval x| +
            |derivWithin u (Set.Icc (-1 : ℝ) 1) x -
              (gaussLobattoInterp p u).derivative.eval x| ≤
            C * C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s)) := by
  set δ : ℝ := σ - σ'
  have hδ : 0 < δ := sub_pos.mpr hσ'
  set k : ℕ := Nat.ceil (3 * s)
  refine ⟨(2 + 2 * gaussLobattoLebesgueConst) * (k.factorial : ℝ) / δ ^ k,
    by have := gaussLobattoLebesgueConst_pos; positivity, fun C₀ u happrox p hp x hx ↦ ?_⟩
  obtain ⟨q, hq_deg, hq_bd⟩ := happrox p hp
  have hC₀_nn : 0 ≤ C₀ := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hq_bd (-1) ⟨le_rfl, by norm_num⟩).1) (Real.exp_pos _)
  have hc0 := abs_sub_gaussLobattoInterp_le_of_poly hp hq_deg (fun t ht ↦ (hq_bd t ht).1) hx
  have hc1 := abs_deriv_sub_gaussLobattoInterp_le_of_poly hp hq_deg
    (fun t ht ↦ (hq_bd t ht).1) (fun t ht ↦ (hq_bd t ht).2) hx
  have hexp_split : Real.exp (-σ * (p : ℝ) ^ (1 / s)) =
      Real.exp (-δ * (p : ℝ) ^ (1 / s)) * Real.exp (-σ' * (p : ℝ) ^ (1 / s)) := by
    rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
  calc |u x - (gaussLobattoInterp p u).eval x| +
          |derivWithin u (Set.Icc (-1 : ℝ) 1) x -
            (gaussLobattoInterp p u).derivative.eval x|
      ≤ ((2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst * (1 + Real.log p)) *
          Real.exp (-δ * (p : ℝ) ^ (1 / s))) *
          (C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s))) := by
        exact (by linarith : _ ≤ (2 + (1 + (p : ℝ) ^ 2) * gaussLobattoLebesgueConst *
          (1 + Real.log p)) * (C₀ * Real.exp (-σ * (p : ℝ) ^ (1 / s)))).trans_eq
          (by rw [hexp_split]; ring)
    _ ≤ ((2 + 2 * gaussLobattoLebesgueConst) * (k.factorial : ℝ) / δ ^ k) *
          (C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s))) :=
        mul_le_mul_of_nonneg_right (poly_log_mul_exp_neg_le hs hδ hp) (by positivity)
    _ = (2 + 2 * gaussLobattoLebesgueConst) * (k.factorial : ℝ) / δ ^ k *
          C₀ * Real.exp (-σ' * (p : ℝ) ^ (1 / s)) := by ring

/-- Stretched-exponential `W^{1,∞}([-1, 1])` convergence of Gauss–Lobatto–Legendre interpolation
for Gevrey-`s` functions on `[-1, 1]` (using `derivWithin u (Set.Icc (-1) 1)`). -/
theorem exists_gevrey_gaussLobattoInterp_w1infty_within {s γ : ℝ} (hs : 1 ≤ s) (hγ : 0 < γ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
      ∀ (C_u : ℝ), 0 ≤ C_u →
        ∀ (u : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) u (Set.Icc (-1 : ℝ) 1) →
          (∀ n : ℕ, Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv n u t) ^ 2) ≤
            C_u * γ ^ n * ((n.factorial : ℝ) ^ s)) →
          ∀ (p : ℕ), 1 ≤ p → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |u x - (gaussLobattoInterp p u).eval x| +
              |derivWithin u (Set.Icc (-1 : ℝ) 1) x -
                (gaussLobattoInterp p u).derivative.eval x| ≤
              C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
  obtain ⟨C₁, σ₀, hC₁, hσ₀, happrox⟩ := Approximation.exists_gevrey_poly_approx_within hs hγ
  obtain ⟨C₂, hC₂, htr⟩ := exists_gevrey_gaussLobattoInterp_error_of_deriv
    (lt_of_lt_of_le zero_lt_one hs) (half_lt_self hσ₀)
  refine ⟨C₂ * C₁, σ₀ / 2, mul_pos hC₂ hC₁, half_pos hσ₀, fun C_u hCu u hu hgev p hp x hx ↦ ?_⟩
  obtain ⟨P, hdeg, -, hbd⟩ := happrox C_u hCu u hu hgev
  have h := htr (C₁ * C_u) u (fun m _ ↦ ⟨P m, hdeg m, fun t ht ↦
    ⟨by linarith [hbd m t ht, abs_nonneg (derivWithin u (Set.Icc (-1 : ℝ) 1) t -
        (P m).derivative.eval t)],
     by linarith [hbd m t ht, abs_nonneg (u t - (P m).eval t)]⟩⟩) p hp x hx
  linarith

/-- Stretched-exponential `W^{1,∞}([-1, 1])` convergence of Gauss–Lobatto–Legendre interpolation
for Gevrey-`s` functions smooth at every point of `[-1, 1]` (using `deriv u`). -/
theorem exists_gevrey_gaussLobattoInterp_w1infty {s γ : ℝ} (hs : 1 ≤ s) (hγ : 0 < γ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
      ∀ (C_u : ℝ), 0 ≤ C_u →
        ∀ (u : ℝ → ℝ), (∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) u x) →
          (∀ n : ℕ, Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv n u t) ^ 2) ≤
            C_u * γ ^ n * ((n.factorial : ℝ) ^ s)) →
          ∀ (p : ℕ), 1 ≤ p → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |u x - (gaussLobattoInterp p u).eval x| +
              |deriv u x - (gaussLobattoInterp p u).derivative.eval x| ≤
              C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
  obtain ⟨C, σ, hC, hσ, hmain⟩ := exists_gevrey_gaussLobattoInterp_w1infty_within hs hγ
  refine ⟨C, σ, hC, hσ, fun C_u hCu u hu hgev p hp x hx ↦ ?_⟩
  have hdeq : derivWithin u (Set.Icc (-1 : ℝ) 1) x = deriv u x :=
    ((hu x hx).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) x hx)
  simpa only [hdeq] using hmain C_u hCu u (fun t ht ↦ (hu t ht).contDiffWithinAt) hgev p hp x hx

/-! ### Explicit low-degree (`p = 1, 2`) Gauss–Lobatto–Legendre witnesses -/

/-- At `p = 1`, the second Gauss–Lobatto–Legendre node on `[-1, 1]` is `1`. -/
@[simp, grind =]
theorem gaussLobattoNodes_one_one : gaussLobattoNodes 1 1 = 1 := gaussLobattoNodes_last le_rfl

/-- At `p = 1`, the Gauss–Lobatto–Legendre Lebesgue function equals `1` identically on `[-1, 1]`. -/
theorem lebesgueSum_gaussLobattoNodes_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueSum (gaussLobattoNodes 1) x = 1 := by
  rw [Lagrange.lebesgueSum_apply, Fin.sum_univ_two]
  have hb0 : (Lagrange.basis Finset.univ (gaussLobattoNodes 1) 0).eval x = (1 - x) / 2 := by
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      gaussLobattoNodes_zero, gaussLobattoNodes_one_one]; ring
  have hb1 : (Lagrange.basis Finset.univ (gaussLobattoNodes 1) 1).eval x = (1 + x) / 2 := by
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      gaussLobattoNodes_zero, gaussLobattoNodes_one_one]; ring
  rw [hb0, hb1, abs_of_nonneg (by linarith [hx.2]), abs_of_nonneg (by linarith [hx.1])]; ring

/-- Concrete interpolation witness at `p = 1`: `x ↦ x ^ 2` interpolates to the constant `1`. -/
theorem gaussLobattoInterp_one_sq : gaussLobattoInterp 1 (fun x ↦ x ^ 2) = 1 := by
  have hcongr : gaussLobattoInterp 1 (fun x ↦ x ^ 2) =
      gaussLobattoInterp 1 (fun x ↦ (1 : ℝ[X]).eval x) :=
    gaussLobattoInterp_congr 1 fun j ↦ by
      fin_cases j
      · simp only [Fin.zero_eta, gaussLobattoNodes_zero, Polynomial.eval_one]; norm_num
      · simp only [Fin.mk_one, gaussLobattoNodes_one_one, Polynomial.eval_one]; norm_num
  rw [hcongr, gaussLobattoInterp_poly (by simp)]

/-- Concrete non-reproduction witness at `p = 1`: degree-`1` GLL interpolation does not
reproduce `X ^ 2`. -/
theorem gaussLobattoInterp_one_sq_ne :
    gaussLobattoInterp 1 (fun x ↦ x ^ 2) ≠ Polynomial.X ^ 2 := by
  rw [gaussLobattoInterp_one_sq]; intro h
  have := congrArg (Polynomial.eval (0 : ℝ)) h; norm_num at this

/-- At `p = 2`, the interior Gauss–Lobatto–Legendre node on `[-1, 1]` is `0`. -/
@[simp, grind =]
theorem gaussLobattoNodes_two_one : gaussLobattoNodes 2 1 = 0 := by
  have h := eval_derivative_legendre_gaussLobattoNodes (p := 2) (by omega) (j := 1)
    (by decide) (by decide)
  rw [Polynomial.legendre_two] at h
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, sub_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  norm_num at h; exact h

/-- At `p = 2`, the final Gauss–Lobatto–Legendre node on `[-1, 1]` is `1`. -/
@[simp, grind =]
theorem gaussLobattoNodes_two_two : gaussLobattoNodes 2 2 = 1 := gaussLobattoNodes_last (by omega)

private lemma eval_basis_gaussLobattoNodes_two (x : ℝ) :
    (Lagrange.basis Finset.univ (gaussLobattoNodes 2) 0).eval x = x * (x - 1) / 2 ∧
      (Lagrange.basis Finset.univ (gaussLobattoNodes 2) 1).eval x = 1 - x ^ 2 ∧
      (Lagrange.basis Finset.univ (gaussLobattoNodes 2) 2).eval x = x * (x + 1) / 2 := by
  have hsim (i j k : Fin 3) (h1 : (Finset.univ : Finset (Fin 3)).erase i = {j, k}) (h2 : j ≠ k) :
      (Lagrange.basis Finset.univ (gaussLobattoNodes 2) i).eval x =
        (Lagrange.basisDivisor (gaussLobattoNodes 2 i) (gaussLobattoNodes 2 j)).eval x *
          (Lagrange.basisDivisor (gaussLobattoNodes 2 i) (gaussLobattoNodes 2 k)).eval x := by
    rw [Lagrange.basis, h1, Finset.prod_pair h2, Polynomial.eval_mul]
  refine ⟨(hsim 0 1 2 (by decide) (by decide)).trans ?_,
    (hsim 1 0 2 (by decide) (by decide)).trans ?_,
    (hsim 2 0 1 (by decide) (by decide)).trans ?_⟩ <;>
    (simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, gaussLobattoNodes_zero, gaussLobattoNodes_two_one,
      gaussLobattoNodes_two_two]; ring)

/-- At `p = 2`, the Gauss–Lobatto–Legendre Lebesgue function is bounded above by `5 / 4` on
`[-1, 1]`. -/
theorem lebesgueSum_gaussLobattoNodes_two_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueSum (gaussLobattoNodes 2) x ≤ 5 / 4 := by
  obtain ⟨hb0, hb1, hb2⟩ := eval_basis_gaussLobattoNodes_two x
  rw [Lagrange.lebesgueSum_apply, Fin.sum_univ_three, hb0, hb1, hb2]
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonpos (by nlinarith [hx.2] : x * (x - 1) / 2 ≤ 0), abs_of_nonneg h1,
      abs_of_nonneg (by nlinarith : 0 ≤ x * (x + 1) / 2)]
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [abs_of_nonneg (by nlinarith : 0 ≤ x * (x - 1) / 2), abs_of_nonneg h1,
      abs_of_nonpos (by nlinarith [hx.1] : x * (x + 1) / 2 ≤ 0)]
    nlinarith [sq_nonneg (x + 1 / 2)]

/-- At `p = 2` and `x = 1 / 2`, the Gauss–Lobatto–Legendre Lebesgue function attains `5 / 4`. -/
theorem lebesgueSum_gaussLobattoNodes_two_half :
    Lagrange.lebesgueSum (gaussLobattoNodes 2) (1 / 2) = 5 / 4 := by
  obtain ⟨hb0, hb1, hb2⟩ := eval_basis_gaussLobattoNodes_two (1 / 2)
  rw [Lagrange.lebesgueSum_apply, Fin.sum_univ_three, hb0, hb1, hb2]; norm_num

/-- At `p = 2` and `x = -1 / 2`, the Gauss–Lobatto–Legendre Lebesgue function attains `5 / 4`. -/
theorem lebesgueSum_gaussLobattoNodes_two_neg_half :
    Lagrange.lebesgueSum (gaussLobattoNodes 2) (-1 / 2) = 5 / 4 := by
  obtain ⟨hb0, hb1, hb2⟩ := eval_basis_gaussLobattoNodes_two (-1 / 2)
  rw [Lagrange.lebesgueSum_apply, Fin.sum_univ_three, hb0, hb1, hb2]; norm_num

/-- At `p = 2`, the supremum (Lebesgue constant) of the Gauss–Lobatto–Legendre Lebesgue function
over `[-1, 1]` is `5 / 4`. -/
theorem sSup_lebesgueSum_gaussLobattoNodes_two :
    sSup (Lagrange.lebesgueSum (gaussLobattoNodes 2) '' Set.Icc (-1 : ℝ) 1) = 5 / 4 := by
  refine le_antisymm (csSup_le ⟨Lagrange.lebesgueSum (gaussLobattoNodes 2) (1 / 2),
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ fun _ ⟨_, hx, h⟩ ↦
      h ▸ lebesgueSum_gaussLobattoNodes_two_le hx) ?_
  rw [← lebesgueSum_gaussLobattoNodes_two_half]
  exact le_csSup ⟨5 / 4, fun _ ⟨_, hx, h⟩ ↦ h ▸ lebesgueSum_gaussLobattoNodes_two_le hx⟩
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Concrete quadratic reproduction witness at `p = 2`: `gaussLobattoInterp 2` reproduces
`X ^ 2`. -/
theorem gaussLobattoInterp_two_sq :
    gaussLobattoInterp 2 (fun x ↦ x ^ 2) = Polynomial.X ^ 2 := by
  have h : (fun x : ℝ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval x) = fun x ↦ x ^ 2 := by ext x; simp
  rw [← h]; exact gaussLobattoInterp_poly (by simp)

end Quadrature
