module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral

/-!
# Lattice Heat Kernels, Dirichlet Kernels, and Laurent Generating Series

Laurent generating series for integer-order modified Bessel functions `Complex.besselI` and general
exponential Laurent series `exp (α z + β + γ / z)`, together with the real and complex lattice
heat kernels on `ℤ`, the half-line lattice Dirichlet kernel, and the antisymmetric lattice step
kernel, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.laurentExpCoeff`: `ℓ`-th Laurent coefficient of `z ↦ exp (α * z + β + γ / z)`.
* `PaperLib.Lattice.heatKernel`, `PaperLib.Lattice.complexHeatKernel`: real and complex lattice
  heat kernels on `ℤ`.
* `PaperLib.Lattice.dirichletKernel`, `PaperLib.Lattice.complexDirichletKernel`: real and complex
  half-line lattice Dirichlet kernels on `ℤ`.
* `PaperLib.Lattice.stepKernel`: antisymmetric lattice step kernel on `ℤ`.

## Main results

* `PaperLib.Complex.hasSum_besselI_mul_zpow`, `PaperLib.Complex.laurentExpCoeff_def`,
  `PaperLib.Complex.laurentExpCoeff_neg`, `PaperLib.Complex.hasSum_exp_add_div`,
  `PaperLib.Complex.norm_laurentExpCoeff_le`, `PaperLib.Complex.laurentExpCoeff_eq_besselI_left`,
  `PaperLib.Complex.laurentExpCoeff_eq_besselI_right`:
  modified Bessel Laurent generating series and explicit coefficients of `exp (α z + β + γ / z)`.
* `PaperLib.Real.besselI_nat_nonneg`, `PaperLib.Real.besselI_int_nonneg`,
  `PaperLib.Real.besselI_le_factorial`, `PaperLib.Real.besselI_nat_succ_succ_le`:
  nonnegativity, factorial decay, and two-step order monotonicity.
* `PaperLib.Lattice.hasDerivAt_heatKernel`, `PaperLib.Lattice.hasDerivAt_complexHeatKernel`,
  `PaperLib.Lattice.hasSum_heatKernel`, `PaperLib.Lattice.hasSum_complexHeatKernel`,
  `PaperLib.Lattice.heatKernel_eq_integral`, `PaperLib.Lattice.complexHeatKernel_eq_integral`,
  `PaperLib.Lattice.heatKernel_nonneg`, `PaperLib.Lattice.heatKernel_pos`,
  `PaperLib.Lattice.abs_heatKernel_le_factorial`, `PaperLib.Lattice.norm_complexHeatKernel_le`,
  `PaperLib.Lattice.norm_complexHeatKernel_le_factorial`,
  `PaperLib.Lattice.tendsto_heatKernel_atTop`:
  discrete heat equation, mass conservation, integrals, positivity, factorial bounds, and long-time
  decay.
* `PaperLib.Lattice.hasDerivAt_dirichletKernel`, `PaperLib.Lattice.dirichletKernel_eq_integral`,
  `PaperLib.Lattice.complexDirichletKernel_eq_integral`, `PaperLib.Lattice.dirichletKernel_nonneg`,
  `PaperLib.Lattice.hasSum_dirichletKernel_pos`, `PaperLib.Lattice.tsum_dirichletKernel_le_one`,
  `PaperLib.Lattice.tendsto_tsum_dirichletKernel_atTop`,
  `PaperLib.Lattice.tendsto_intervalIntegral_dirichletKernel_atTop`:
  sine-product integrals, nonnegativity, exact sum, decay, and Green's function integral
  `min x y / a`.
* `PaperLib.Lattice.stepKernel_pos_eq_finite_sum`, `PaperLib.Lattice.stepKernel_add_one_sub`,
  `PaperLib.Lattice.hasDerivAt_stepKernel`, `PaperLib.Lattice.stepKernel_zero_time`,
  `PaperLib.Lattice.stepKernel_antitoneOn_pos`, `PaperLib.Lattice.tendsto_stepKernel_atTop_time`,
  `PaperLib.Lattice.tendsto_stepKernel_atTop_space`:
  finite-sum reduction, discrete heat equation, monotonicity, and spatial/temporal limits.

## References

* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Mathematical Surveys
  and Monographs, American Mathematical Society, 1999 (`doi:10.1090/surv/072`).
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge University Press, 2000
  (`doi:10.1017/cbo9780511470967`).
* Á. Baricz, *Generalized Bessel Functions of the First Kind*, Lecture Notes in Mathematics,
  Springer Berlin Heidelberg, 2010 (`doi:10.1007/978-3-642-12230-9`).
* F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*, Springer Berlin Heidelberg, 1973
  (`doi:10.1007/978-3-642-65645-3`).
* J. Segura, *Bounds for ratios of modified Bessel functions and associated Turán-type
  inequalities*, Journal of Mathematical Analysis and Applications, 2011
  (`doi:10.1016/j.jmaa.2010.09.030`).
* Effie Papageorgiou, *Long-time asymptotics for the heat kernel and for heat equation solutions
  on homogeneous trees*, arXiv:2603.11232 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Laurent generating series in `Complex` -/

namespace PaperLib.Complex

open _root_.Complex

/-- **Laurent generating function** for integer-order modified Bessel functions:
for every `z : ℂ` and `t ≠ 0`, `∑_{ℓ ∈ ℤ} I_ℓ(z) t^ℓ = exp (z / 2 * (t + t⁻¹))`. -/
theorem hasSum_besselI_mul_zpow (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun ℓ : ℤ ↦ besselI (ℓ : ℂ) z * t ^ ℓ) (exp (z / 2 * (t + t⁻¹))) := by
  have h := hasSum_besselJ_mul_zpow (I * z) (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ht)
  rw [show I * z / 2 * (-I * t - (-I * t)⁻¹) = z / 2 * (t + t⁻¹) by
    rw [mul_inv, inv_neg, inv_I, neg_neg]; linear_combination -z / 2 * (t + t⁻¹) * I_sq] at h
  refine h.congr_fun fun ℓ ↦ ?_
  rw [besselI_int_eq_besselJ, mul_zpow,
    show (-I : ℂ) ^ ℓ = I ^ (-ℓ) by rw [zpow_neg, ← inv_zpow, inv_I]]; ring

/-- The `ℓ`-th Laurent coefficient of `z ↦ exp (α * z + β + γ / z)`. -/
def laurentExpCoeff (α β γ : ℂ) (ℓ : ℤ) : ℂ :=
  exp β * ∑' j : ℕ,
    if 0 ≤ ℓ then α ^ (ℓ.toNat + j) * γ ^ j / ((ℓ.toNat + j).factorial * j.factorial)
    else α ^ j * γ ^ ((-ℓ).toNat + j) / (j.factorial * ((-ℓ).toNat + j).factorial)

/-- Unfolds `PaperLib.Complex.laurentExpCoeff` to its defining series. -/
theorem laurentExpCoeff_def (α β γ : ℂ) (ℓ : ℤ) :
    laurentExpCoeff α β γ ℓ = exp β * ∑' j : ℕ,
      if 0 ≤ ℓ then α ^ (ℓ.toNat + j) * γ ^ j / ((ℓ.toNat + j).factorial * j.factorial)
      else α ^ j * γ ^ ((-ℓ).toNat + j) / (j.factorial * ((-ℓ).toNat + j).factorial) := by rfl

/-- Reflection symmetry `laurentExpCoeff α β γ (-ℓ) = laurentExpCoeff γ β α ℓ`. -/
theorem laurentExpCoeff_neg (α β γ : ℂ) (ℓ : ℤ) :
    laurentExpCoeff α β γ (-ℓ) = laurentExpCoeff γ β α ℓ := by
  rw [laurentExpCoeff_def, laurentExpCoeff_def]; congr 1; refine tsum_congr fun j ↦ ?_
  rcases lt_trichotomy ℓ 0 with hlt | rfl | hgt
  · simp only [show 0 ≤ -ℓ by omega, show ¬ (0 ≤ ℓ) by omega, ↓reduceIte]; ring
  · simp only [neg_zero, le_refl, ↓reduceIte, Int.toNat_zero, zero_add]; ring
  · simp only [show ¬ (0 ≤ -ℓ) by omega, show 0 ≤ ℓ by omega, ↓reduceIte, neg_neg]; ring

private lemma laurentExpCoeff_natCast (α β γ : ℂ) (m : ℕ) :
    laurentExpCoeff α β γ (m : ℤ) =
      exp β * ∑' j : ℕ, α ^ (m + j) * γ ^ j / ((m + j).factorial * j.factorial) := by
  simp [laurentExpCoeff_def]

private lemma norm_laurentExpCoeff_term_le (α γ : ℂ) (m j : ℕ) :
    ‖α ^ (m + j) * γ ^ j / (((m + j).factorial : ℂ) * (j.factorial : ℂ))‖ ≤
      (‖α‖ ^ m / (m.factorial : ℝ)) *
        ((‖α‖ ^ j / (j.factorial : ℝ)) * (‖γ‖ ^ j / (j.factorial : ℝ))) := by
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_mul, norm_natCast, norm_natCast, pow_add]
  have hfac : (m.factorial : ℝ) * (j.factorial : ℝ) ≤ ((m + j).factorial : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m j)
      rw [Nat.add_sub_cancel_left] at h
      have := Nat.choose_pos (Nat.le_add_right m j); nlinarith :
      m.factorial * j.factorial ≤ (m + j).factorial)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hfac (by positivity))).trans_eq (by ring)

private lemma summable_exp_diag (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Summable fun j : ℕ ↦ (u ^ j / (j.factorial : ℝ)) * (v ^ j / (j.factorial : ℝ)) := by
  refine (_root_.Real.summable_pow_div_factorial (u * v)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun j ↦ ?_
  rw [mul_pow, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos j))

private lemma summable_laurentExpCoeff_term (α γ : ℂ) (m : ℕ) :
    Summable fun j : ℕ ↦
      ‖α ^ (m + j) * γ ^ j / (((m + j).factorial : ℂ) * (j.factorial : ℂ))‖ :=
  ((summable_exp_diag ‖α‖ ‖γ‖ (norm_nonneg _) (norm_nonneg _)).mul_left
    (‖α‖ ^ m / (m.factorial : ℝ))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_laurentExpCoeff_term_le α γ m)

/-- **General exponential Laurent expansion**: for every `α, β, γ : ℂ` and `z ≠ 0`,
`∑_{ℓ ∈ ℤ} laurentExpCoeff α β γ ℓ * z^ℓ = exp (α * z + β + γ / z)`. -/
theorem hasSum_exp_add_div (α β γ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun ℓ : ℤ ↦ laurentExpCoeff α β γ ℓ * z ^ ℓ) (exp (α * z + β + γ / z)) := by
  let a : ℕ → ℂ := fun k ↦ (α * z) ^ k / k.factorial
  let b : ℕ → ℂ := fun j ↦ (γ / z) ^ j / j.factorial
  have ha : HasSum a (exp (α * z)) := by
    simpa [a, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (α * z)
  have hb : HasSum b (exp (γ / z)) := by
    simpa [b, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (γ / z)
  have hprod : HasSum (fun p : ℕ × ℕ ↦ exp β * (a p.1 * b p.2)) (exp (α * z + β + γ / z)) := by
    have ha' : Summable (fun k ↦ ‖a k‖) :=
      (_root_.Real.summable_pow_div_factorial ‖α * z‖).congr fun k ↦ by simp [a, norm_pow]
    have hb' : Summable (fun j ↦ ‖b j‖) :=
      (_root_.Real.summable_pow_div_factorial ‖γ / z‖).congr fun j ↦ by simp [b, norm_pow]
    convert (ha.mul hb (summable_mul_of_summable_norm ha' hb')).mul_left (exp β) using 1
    rw [← exp_add, ← exp_add]; congr 1; ring
  let fib : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - p.2
  refine ((Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hprod).sigma fun ℓ ↦ ?_
  have hterm (k j : ℕ) :
      a k * b j = (α ^ k * γ ^ j / (k.factorial * j.factorial)) * z ^ ((k : ℤ) - j) := by
    dsimp [a, b]; rw [div_mul_div_comm, mul_pow, div_pow, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg ℓ
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = (m : ℤ)} :=
      ⟨fun j ↦ ⟨(m + j, j), by dsimp [fib]; omega⟩, fun p ↦ p.val.2, fun _ ↦ rfl,
        fun ⟨⟨k, j⟩, hkj⟩ ↦ Subtype.ext <| Prod.ext
          (by have hk : (k : ℤ) - j = m := hkj; dsimp; omega) rfl⟩
    rw [← e.hasSum_iff, laurentExpCoeff_natCast]
    refine (((summable_laurentExpCoeff_term α γ m).of_norm.hasSum.mul_left
      (exp β)).mul_right (z ^ (m : ℤ))).congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]; dsimp [e]
    rw [hterm, show ((m + j : ℕ) : ℤ) - j = m by omega, mul_assoc]
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = -(m : ℤ)} :=
      ⟨fun j ↦ ⟨(j, m + j), by dsimp [fib]; omega⟩, fun p ↦ p.val.1, fun _ ↦ rfl,
        fun ⟨⟨k, j⟩, hkj⟩ ↦ Subtype.ext <| Prod.ext rfl
          (by have hk : (k : ℤ) - j = -m := hkj; dsimp; omega)⟩
    rw [← e.hasSum_iff, laurentExpCoeff_neg, laurentExpCoeff_natCast]
    refine (((summable_laurentExpCoeff_term γ α m).of_norm.hasSum.mul_left
      (exp β)).mul_right (z ^ (-(m : ℤ)))).congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]; dsimp [e]
    rw [hterm, show (j : ℤ) - (m + j : ℕ) = -(m : ℤ) by omega]; ring

/-- Factorial upper bound on `PaperLib.Complex.laurentExpCoeff`:
`‖laurentExpCoeff α β γ ℓ‖ ≤ exp β.re * exp (‖α‖ + ‖γ‖) * (max ‖α‖ ‖γ‖)^|ℓ| / |ℓ|!`. -/
theorem norm_laurentExpCoeff_le (α β γ : ℂ) (ℓ : ℤ) :
    ‖laurentExpCoeff α β γ ℓ‖ ≤
      _root_.Real.exp β.re * _root_.Real.exp (‖α‖ + ‖γ‖) * (max ‖α‖ ‖γ‖) ^ ℓ.natAbs /
        (ℓ.natAbs.factorial : ℝ) := by
  wlog! hℓ : 0 ≤ ℓ
  · specialize this γ β α (-ℓ) (by omega)
    rwa [← laurentExpCoeff_neg, neg_neg, add_comm ‖γ‖ ‖α‖, max_comm ‖γ‖ ‖α‖, Int.natAbs_neg] at this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hℓ
  rw [laurentExpCoeff_natCast, Int.natAbs_natCast, norm_mul, norm_exp]
  have hexp (u : ℝ) : HasSum (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) (_root_.Real.exp u) := by
    simpa [_root_.Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u
  have hdiag_sum := summable_exp_diag ‖α‖ ‖γ‖ (norm_nonneg _) (norm_nonneg _)
  have hdiag_le :
      ∑' j : ℕ, (‖α‖ ^ j / (j.factorial : ℝ)) * (‖γ‖ ^ j / (j.factorial : ℝ)) ≤
        _root_.Real.exp (‖α‖ + ‖γ‖) := by
    refine le_of_tendsto hdiag_sum.hasSum (Eventually.of_forall fun s ↦ ?_)
    calc ∑ j ∈ s, (‖α‖ ^ j / (j.factorial : ℝ)) * (‖γ‖ ^ j / (j.factorial : ℝ))
        ≤ ∑ j ∈ s, (∑ k ∈ s, ‖α‖ ^ k / (k.factorial : ℝ)) * (‖γ‖ ^ j / (j.factorial : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun k : ℕ ↦ ‖α‖ ^ k / (k.factorial : ℝ))
              (fun _ _ ↦ by positivity) hj) (by positivity)
      _ = (∑ k ∈ s, ‖α‖ ^ k / (k.factorial : ℝ)) * (∑ j ∈ s, ‖γ‖ ^ j / (j.factorial : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _root_.Real.exp ‖α‖ * _root_.Real.exp ‖γ‖ :=
          mul_le_mul (sum_le_hasSum s (fun _ _ ↦ by positivity) (hexp ‖α‖))
            (sum_le_hasSum s (fun _ _ ↦ by positivity) (hexp ‖γ‖))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (_root_.Real.exp_pos _).le
      _ = _root_.Real.exp (‖α‖ + ‖γ‖) := (_root_.Real.exp_add _ _).symm
  have hser :
      ‖∑' j : ℕ, α ^ (m + j) * γ ^ j / (((m + j).factorial : ℂ) * (j.factorial : ℂ))‖ ≤
        ((max ‖α‖ ‖γ‖) ^ m / (m.factorial : ℝ)) * _root_.Real.exp (‖α‖ + ‖γ‖) := by
    have h1 := (norm_tsum_le_tsum_norm (summable_laurentExpCoeff_term α γ m)).trans
      ((summable_laurentExpCoeff_term α γ m).tsum_le_tsum
        (norm_laurentExpCoeff_term_le α γ m) (hdiag_sum.mul_left _))
    rw [tsum_mul_left] at h1
    refine h1.trans (mul_le_mul ?_ hdiag_le (tsum_nonneg fun _ ↦ by positivity) (by positivity))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) m)
      (by positivity)
  exact (mul_le_mul_of_nonneg_left hser (_root_.Real.exp_pos _).le).trans_eq (by ring)

/-- Identification of `laurentExpCoeff α β γ ℓ` with `besselI` via the left ratio `α / w`,
where `w ^ 2 = α * γ` and `α ≠ 0`, `w ≠ 0`. -/
theorem laurentExpCoeff_eq_besselI_left {α : ℂ} (β : ℂ) {γ w : ℂ}
    (hα : α ≠ 0) (hw : w ≠ 0) (hw2 : w ^ 2 = α * γ) (ℓ : ℤ) :
    laurentExpCoeff α β γ ℓ = exp β * (α / w) ^ ℓ * besselI (ℓ : ℂ) (2 * w) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg ℓ
  · rw [laurentExpCoeff_natCast, Int.cast_natCast, zpow_natCast, mul_assoc]
    congr 1; refine ((summable_laurentExpCoeff_term α γ m).of_norm.hasSum).unique ?_
    refine ((hasSum_besselI_natCast m (2 * w)).mul_left ((α / w) ^ m)).congr_fun fun j ↦ ?_
    rw [mul_div_cancel_left₀ w two_ne_zero, pow_add α m j, pow_add w (2 * j) m, pow_mul, hw2,
      div_pow, mul_pow, add_comm j m]; field_simp [hw]
  · rw [laurentExpCoeff_neg, laurentExpCoeff_natCast, Int.cast_neg, besselI_neg_int,
      Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_div, mul_assoc]
    congr 1; refine ((summable_laurentExpCoeff_term γ α m).of_norm.hasSum).unique ?_
    refine ((hasSum_besselI_natCast m (2 * w)).mul_left ((w / α) ^ m)).congr_fun fun j ↦ ?_
    have hpow : w ^ m * w ^ (2 * j + m) = (w ^ 2) ^ (m + j) := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    rw [mul_div_cancel_left₀ w two_ne_zero, div_pow, div_mul_div_comm, hpow, hw2, mul_pow,
      pow_add α m j, add_comm j m]; field_simp [hα]

/-- Identification of `laurentExpCoeff α β γ ℓ` with `besselI` via the right ratio `w / γ`,
where `w ^ 2 = α * γ` and `γ ≠ 0`, `w ≠ 0`. -/
theorem laurentExpCoeff_eq_besselI_right {α : ℂ} (β : ℂ) {γ w : ℂ}
    (hγ : γ ≠ 0) (hw : w ≠ 0) (hw2 : w ^ 2 = α * γ) (ℓ : ℤ) :
    laurentExpCoeff α β γ ℓ = exp β * (w / γ) ^ ℓ * besselI (ℓ : ℂ) (2 * w) := by
  have h := laurentExpCoeff_eq_besselI_left β hγ hw (by rw [hw2, mul_comm]) (-ℓ)
  rw [laurentExpCoeff_neg] at h
  rw [h, Int.cast_neg, besselI_neg_int, zpow_neg, ← inv_zpow, inv_div]

end PaperLib.Complex

/-! ### Positivity, factorial bound, and order monotonicity for `Real.besselI` -/

namespace PaperLib.Real

open _root_.Real

/-- Nonnegativity `0 ≤ Real.besselI n x` for every natural order `n : ℕ` and `0 ≤ x`. -/
theorem besselI_nat_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI (n : ℝ) x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [besselI_zero]; split_ifs <;> positivity
  · exact (besselI_pos (by linarith [n.cast_nonneg (α := ℝ)]) hx_pos).le

/-- Nonnegativity `0 ≤ Real.besselI ℓ x` for every integer order `ℓ : ℤ` and `0 ≤ x`. -/
theorem besselI_int_nonneg (ℓ : ℤ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI (ℓ : ℝ) x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg ℓ
  · simpa using besselI_nat_nonneg m hx
  · rw [Int.cast_neg, besselI_neg_int]; simpa using besselI_nat_nonneg m hx

/-- Factorial upper bound `Real.besselI n x ≤ (x / 2)^n * exp ((x / 2)^2) / n!`
for every `n : ℕ` and `0 ≤ x`. -/
theorem besselI_le_factorial (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselI (n : ℝ) x ≤ (x / 2) ^ n * exp ((x / 2) ^ 2) / (n.factorial : ℝ) := by
  have hexp : HasSum (fun j : ℕ ↦ ((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) (exp ((x / 2) ^ 2)) := by
    simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((x / 2) ^ 2)
  have hle : besselI (n : ℝ) x ≤ (x / 2) ^ n / (n.factorial : ℝ) * exp ((x / 2) ^ 2) := by
    refine hasSum_le (fun j ↦ ?_) (hasSum_besselI_natCast n x)
      (hexp.mul_left ((x / 2) ^ n / (n.factorial : ℝ)))
    have hfac : (n.factorial : ℝ) ≤ ((j + n).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left n j))
    rw [pow_add, pow_mul]
    calc ((x / 2) ^ 2) ^ j * (x / 2) ^ n / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))
        ≤ ((x / 2) ^ 2) ^ j * (x / 2) ^ n / ((j.factorial : ℝ) * (n.factorial : ℝ)) := by gcongr
      _ = (x / 2) ^ n / (n.factorial : ℝ) * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by ring
  exact hle.trans_eq (by ring)

/-- Two-step order monotonicity `Real.besselI (n + 2) x ≤ Real.besselI n x`
for every `n : ℕ` and `0 ≤ x`. -/
theorem besselI_nat_succ_succ_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselI ((n + 2 : ℕ) : ℝ) x ≤ besselI (n : ℝ) x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [besselI_zero, besselI_zero]; simp only [hne, ↓reduceIte]; split_ifs <;> positivity
  · have hrec := two_mul_self_mul_besselI ((n + 1 : ℕ) : ℝ) x
    rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring,
      show ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) by push_cast; ring] at hrec
    have hnonneg : 0 ≤ x * (besselI (n : ℝ) x - besselI ((n + 2 : ℕ) : ℝ) x) := by
      rw [← hrec]; have hI := besselI_nat_nonneg (n + 1) hx_pos.le; positivity
    linarith [(mul_nonneg_iff_of_pos_left hx_pos).mp hnonneg]

end PaperLib.Real

/-! ### Real and complex lattice heat kernels -/

namespace PaperLib.Lattice

/-- The real lattice heat kernel on `ℤ`: `heatKernel a ℓ t = exp (-2 * a * t) * I_ℓ(2 * a * t)`. -/
def heatKernel (a : ℝ) (ℓ : ℤ) (t : ℝ) : ℝ :=
  _root_.Real.exp (-2 * a * t) * _root_.Real.besselI (ℓ : ℝ) (2 * a * t)

/-- The complex lattice heat kernel on `ℤ`:
`complexHeatKernel a ℓ t = exp (-2 * a * t) * I_ℓ(2 * a * t)`. -/
def complexHeatKernel (a : ℂ) (ℓ : ℤ) (t : ℂ) : ℂ :=
  _root_.Complex.exp (-2 * a * t) * _root_.Complex.besselI (ℓ : ℂ) (2 * a * t)

/-- Unfolds `PaperLib.Lattice.heatKernel`. -/
theorem heatKernel_def (a : ℝ) (ℓ : ℤ) (t : ℝ) :
    heatKernel a ℓ t = _root_.Real.exp (-2 * a * t) * _root_.Real.besselI (ℓ : ℝ) (2 * a * t) := by
  rfl

/-- Unfolds `PaperLib.Lattice.complexHeatKernel`. -/
theorem complexHeatKernel_def (a : ℂ) (ℓ : ℤ) (t : ℂ) :
    complexHeatKernel a ℓ t =
      _root_.Complex.exp (-2 * a * t) * _root_.Complex.besselI (ℓ : ℂ) (2 * a * t) := by rfl

@[simp, grind =]
theorem heatKernel_zero_time (a : ℝ) (ℓ : ℤ) : heatKernel a ℓ 0 = if ℓ = 0 then 1 else 0 := by
  simp [heatKernel_def]

@[simp, grind =]
theorem heatKernel_zero_param (ℓ : ℤ) (t : ℝ) : heatKernel 0 ℓ t = if ℓ = 0 then 1 else 0 := by
  simp [heatKernel_def]

@[simp, grind =]
theorem heatKernel_neg (a : ℝ) (ℓ : ℤ) (t : ℝ) : heatKernel a (-ℓ) t = heatKernel a ℓ t := by
  rw [heatKernel_def, heatKernel_def, Int.cast_neg, _root_.Real.besselI_neg_int]

@[simp, grind =]
theorem complexHeatKernel_zero_time (a : ℂ) (ℓ : ℤ) :
    complexHeatKernel a ℓ 0 = if ℓ = 0 then 1 else 0 := by
  simp [complexHeatKernel_def]

@[simp, grind =]
theorem complexHeatKernel_zero_param (ℓ : ℤ) (t : ℂ) :
    complexHeatKernel 0 ℓ t = if ℓ = 0 then 1 else 0 := by
  simp [complexHeatKernel_def]

@[simp, grind =]
theorem complexHeatKernel_neg (a : ℂ) (ℓ : ℤ) (t : ℂ) :
    complexHeatKernel a (-ℓ) t = complexHeatKernel a ℓ t := by
  rw [complexHeatKernel_def, complexHeatKernel_def, Int.cast_neg, _root_.Complex.besselI_neg_int]

/-- Compatibility of `complexHeatKernel` and `heatKernel` on real parameters. -/
theorem complexHeatKernel_ofReal (a : ℝ) (ℓ : ℤ) (t : ℝ) :
    complexHeatKernel (a : ℂ) ℓ (t : ℂ) = (heatKernel a ℓ t : ℂ) := by
  rw [complexHeatKernel_def, heatKernel_def, _root_.Complex.ofReal_mul, _root_.Complex.ofReal_exp,
    _root_.Real.ofReal_besselI_intCast]; push_cast; rfl

/-- Discrete heat equation for the real lattice heat kernel:
`∂_t K_ℓ(t) = a * (K_{ℓ - 1}(t) - 2 * K_ℓ(t) + K_{ℓ + 1}(t))`. -/
theorem hasDerivAt_heatKernel (a : ℝ) (ℓ : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ heatKernel a ℓ s)
      (a * (heatKernel a (ℓ - 1) t - 2 * heatKernel a ℓ t + heatKernel a (ℓ + 1) t)) t := by
  have hexp :=
    (_root_.Real.hasDerivAt_exp (-2 * a * t)).comp t ((hasDerivAt_id t).const_mul (-2 * a))
  have hbessel :=
    (_root_.Real.hasDerivAt_besselI_int ℓ (2 * a * t)).comp t ((hasDerivAt_id t).const_mul (2 * a))
  refine (hexp.mul hbessel).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [heatKernel_def, heatKernel_def, heatKernel_def, Int.cast_sub, Int.cast_add, Int.cast_one]
  ring

/-- Discrete heat equation for the complex lattice heat kernel:
`∂_t K_ℓ(t) = a * (K_{ℓ - 1}(t) - 2 * K_ℓ(t) + K_{ℓ + 1}(t))`. -/
theorem hasDerivAt_complexHeatKernel (a : ℂ) (ℓ : ℤ) (t : ℂ) :
    HasDerivAt (fun s ↦ complexHeatKernel a ℓ s)
      (a * (complexHeatKernel a (ℓ - 1) t - 2 * complexHeatKernel a ℓ t +
        complexHeatKernel a (ℓ + 1) t)) t := by
  have hexp :=
    (_root_.Complex.hasDerivAt_exp (-2 * a * t)).comp t ((hasDerivAt_id t).const_mul (-2 * a))
  have hbessel :=
    (_root_.Complex.hasDerivAt_besselI_int ℓ (2 * a * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * a))
  refine (hexp.mul hbessel).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [complexHeatKernel_def, complexHeatKernel_def, complexHeatKernel_def,
    Int.cast_sub, Int.cast_add, Int.cast_one]; ring

/-- Mass conservation for the complex lattice heat kernel: `∑_{ℓ ∈ ℤ} K_ℓ(t) = 1`. -/
theorem hasSum_complexHeatKernel (a t : ℂ) :
    HasSum (fun ℓ : ℤ ↦ complexHeatKernel a ℓ t) 1 := by
  have h := (Complex.hasSum_besselI_mul_zpow (2 * a * t) one_ne_zero).mul_left
    (_root_.Complex.exp (-2 * a * t))
  rw [← _root_.Complex.exp_add, show -2 * a * t + 2 * a * t / 2 * (1 + 1⁻¹) = 0 by ring,
    _root_.Complex.exp_zero] at h
  exact h.congr_fun fun ℓ ↦ by simp [complexHeatKernel_def]

@[simp]
theorem tsum_complexHeatKernel_eq_one (a t : ℂ) : ∑' ℓ : ℤ, complexHeatKernel a ℓ t = 1 :=
  (hasSum_complexHeatKernel a t).tsum_eq

/-- Mass conservation for the real lattice heat kernel: `∑_{ℓ ∈ ℤ} K_ℓ(t) = 1`. -/
theorem hasSum_heatKernel (a t : ℝ) : HasSum (fun ℓ : ℤ ↦ heatKernel a ℓ t) 1 := by
  rw [← _root_.Complex.hasSum_ofReal]
  simpa only [_root_.Complex.ofReal_one, complexHeatKernel_ofReal] using
    hasSum_complexHeatKernel (a : ℂ) (t : ℂ)

@[simp]
theorem tsum_heatKernel_eq_one (a t : ℝ) : ∑' ℓ : ℤ, heatKernel a ℓ t = 1 :=
  (hasSum_heatKernel a t).tsum_eq

/-- Parseval integral representation of the real lattice heat kernel on `[0, π]`. -/
theorem heatKernel_eq_integral (a : ℝ) (ℓ : ℤ) (t : ℝ) :
    heatKernel a ℓ t = (1 / _root_.Real.pi) *
      ∫ θ in (0 : ℝ).._root_.Real.pi,
        _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) * _root_.Real.cos (ℓ * θ) := by
  rw [heatKernel_def, _root_.Real.besselI_int_eq_integral, ← mul_assoc,
    mul_comm (_root_.Real.exp _), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← mul_assoc, ← _root_.Real.exp_add]; congr 2; ring

/-- Parseval integral representation of the complex lattice heat kernel on `[0, π]`. -/
theorem complexHeatKernel_eq_integral (a : ℂ) (ℓ : ℤ) (t : ℂ) :
    complexHeatKernel a ℓ t = (1 / (_root_.Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ).._root_.Real.pi,
        _root_.Complex.exp (-2 * a * t * (1 - _root_.Complex.cos θ)) *
          _root_.Complex.cos (ℓ * θ) := by
  rw [complexHeatKernel_def, _root_.Complex.besselI_int_eq_integral, ← mul_assoc,
    mul_comm (_root_.Complex.exp _), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← mul_assoc, ← _root_.Complex.exp_add]; congr 2; ring

/-- Nonnegativity `0 ≤ heatKernel a ℓ t` for `0 ≤ a` and `0 ≤ t`. -/
theorem heatKernel_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ℓ : ℤ) :
    0 ≤ heatKernel a ℓ t :=
  mul_nonneg (_root_.Real.exp_pos _).le (Real.besselI_int_nonneg ℓ (by positivity))

/-- Strict positivity `0 < heatKernel a ℓ t` for `0 < a` and `0 < t`. -/
theorem heatKernel_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ℓ : ℤ) :
    0 < heatKernel a ℓ t := by
  rw [heatKernel_def]; refine mul_pos (_root_.Real.exp_pos _) ?_
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg ℓ
  · rw [Int.cast_natCast]
    exact _root_.Real.besselI_pos (by linarith [m.cast_nonneg (α := ℝ)]) (by positivity)
  · rw [Int.cast_neg, _root_.Real.besselI_neg_int, Int.cast_natCast]
    exact _root_.Real.besselI_pos (by linarith [m.cast_nonneg (α := ℝ)]) (by positivity)

/-- Uniform exponential norm bound for the complex lattice heat kernel. -/
theorem norm_complexHeatKernel_le (a t : ℂ) (ℓ : ℤ) :
    ‖complexHeatKernel a ℓ t‖ ≤ _root_.Real.exp ((-2 * a * t).re + |(2 * a * t).re|) := by
  rw [complexHeatKernel_def, norm_mul, _root_.Complex.norm_exp, _root_.Real.exp_add]
  exact mul_le_mul_of_nonneg_left (_root_.Complex.norm_besselI_int_le_exp_abs_re ℓ (2 * a * t))
    (_root_.Real.exp_pos _).le

/-- Factorial decay bound for the complex lattice heat kernel. -/
theorem norm_complexHeatKernel_le_factorial (a t : ℂ) (ℓ : ℤ) :
    ‖complexHeatKernel a ℓ t‖ ≤
      _root_.Real.exp (-2 * a * t).re * ‖a * t‖ ^ ℓ.natAbs * _root_.Real.exp (‖a * t‖ ^ 2) /
        (ℓ.natAbs.factorial : ℝ) := by
  have hbessel (m : ℕ) (z : ℂ) :
      ‖_root_.Complex.besselI (m : ℂ) z‖ ≤
        (‖z‖ / 2) ^ m * _root_.Real.exp ((‖z‖ / 2) ^ 2) / (m.factorial : ℝ) := by
    have hdom : HasSum (fun j : ℕ ↦ ((‖z‖ / 2) ^ m / (m.factorial : ℝ)) *
        (((‖z‖ / 2) ^ 2) ^ j / (j.factorial : ℝ)))
        (((‖z‖ / 2) ^ m / (m.factorial : ℝ)) * _root_.Real.exp ((‖z‖ / 2) ^ 2)) := by
      simpa [_root_.Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp ((‖z‖ / 2) ^ 2)).mul_left
          ((‖z‖ / 2) ^ m / (m.factorial : ℝ))
    have hterm (j : ℕ) :
        ‖(z / 2) ^ (2 * j + m) / ((j.factorial : ℂ) * ((j + m).factorial : ℂ))‖ ≤
          ((‖z‖ / 2) ^ m / (m.factorial : ℝ)) * (((‖z‖ / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by
      rw [norm_div, norm_pow, norm_div, _root_.Complex.norm_ofNat, norm_mul,
        _root_.Complex.norm_natCast, _root_.Complex.norm_natCast, pow_add, pow_mul]
      have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hfac (by positivity))).trans_eq (by ring)
    have hsub := hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    rw [← (_root_.Complex.hasSum_besselI_natCast m z).tsum_eq]
    exact ((norm_tsum_le_tsum_norm hsub).trans
      ((hsub.tsum_le_tsum hterm hdom.summable).trans hdom.tsum_eq.le)).trans_eq (by ring)
  have hhalf : ‖(2 : ℂ) * a * t‖ / 2 = ‖a * t‖ := by
    rw [mul_assoc, norm_mul, _root_.Complex.norm_ofNat]; ring
  have hI : ‖_root_.Complex.besselI (ℓ : ℂ) (2 * a * t)‖ ≤
      ‖a * t‖ ^ ℓ.natAbs * _root_.Real.exp (‖a * t‖ ^ 2) / (ℓ.natAbs.factorial : ℝ) := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg ℓ
    · simpa only [Int.cast_natCast, Int.natAbs_natCast, hhalf] using hbessel m (2 * a * t)
    · rw [Int.cast_neg, _root_.Complex.besselI_neg_int, Int.natAbs_neg, Int.natAbs_natCast]
      simpa only [Int.cast_natCast, hhalf] using hbessel m (2 * a * t)
  rw [complexHeatKernel_def, norm_mul, _root_.Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_left hI (_root_.Real.exp_pos _).le).trans_eq (by ring)

/-- Factorial decay bound for the real lattice heat kernel. -/
theorem abs_heatKernel_le_factorial (a t : ℝ) (ℓ : ℤ) :
    |heatKernel a ℓ t| ≤
      _root_.Real.exp (-2 * a * t) * |a * t| ^ ℓ.natAbs * _root_.Real.exp ((a * t) ^ 2) /
        (ℓ.natAbs.factorial : ℝ) := by
  have h := norm_complexHeatKernel_le_factorial (a : ℂ) (t : ℂ) ℓ
  rw [complexHeatKernel_ofReal, _root_.Complex.norm_real, _root_.Real.norm_eq_abs,
    show (-2 * (a : ℂ) * (t : ℂ)).re = -2 * a * t by simp,
    show ‖(a : ℂ) * (t : ℂ)‖ = |a * t| by
      rw [← _root_.Complex.ofReal_mul, _root_.Complex.norm_real, _root_.Real.norm_eq_abs],
    sq_abs] at h
  exact h

/-- Long-time decay of the real lattice heat kernel: for `0 < a` and `ℓ : ℤ`,
`heatKernel a ℓ t → 0` as `t → ∞`. -/
theorem tendsto_heatKernel_atTop {a : ℝ} (ha : 0 < a) (ℓ : ℤ) :
    Tendsto (fun t : ℝ ↦ heatKernel a ℓ t) atTop (𝓝 0) := by
  have hint : Tendsto (fun t : ℝ ↦
      ∫ θ in (0 : ℝ).._root_.Real.pi,
        _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) * _root_.Real.cos (ℓ * θ))
      atTop (𝓝 (∫ _ in (0 : ℝ).._root_.Real.pi, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun θ : ℝ ↦
        _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) *
          _root_.Real.cos (ℓ * θ)).aestronglyMeasurable)
      ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      refine Eventually.of_forall fun θ _ ↦ ?_
      rw [_root_.Real.norm_eq_abs, abs_mul, abs_of_pos (_root_.Real.exp_pos _)]
      have hprod : 0 ≤ 2 * a * t * (1 - _root_.Real.cos θ) := by
        have := sub_nonneg.mpr (_root_.Real.cos_le_one θ); positivity
      exact (mul_le_mul (_root_.Real.exp_le_one_iff.mpr (by linarith))
        (_root_.Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [uIoc_of_le _root_.Real.pi_pos.le] at hθ
      have hcos_lt : _root_.Real.cos θ < 1 := by
        simpa using _root_.Real.strictAntiOn_cos (left_mem_Icc.mpr _root_.Real.pi_pos.le)
          ⟨hθ.1.le, hθ.2⟩ hθ.1
      have hexp :
          Tendsto (fun t : ℝ ↦ _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)))
            atTop (𝓝 0) :=
        (_root_.Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (r := -(2 * a * (1 - _root_.Real.cos θ))) (by nlinarith) tendsto_id)).congr fun t ↦ by
            dsimp only [Function.comp_apply, id_eq]; congr 1; ring
      simpa using hexp.mul_const (_root_.Real.cos (ℓ * θ))
  rw [intervalIntegral.integral_zero] at hint
  simpa only [mul_zero] using (hint.const_mul (1 / _root_.Real.pi)).congr fun t ↦
    (heatKernel_eq_integral a ℓ t).symm

/-! ### Lattice Dirichlet kernel -/

/-- The real half-line lattice Dirichlet kernel:
`dirichletKernel a x y t = heatKernel a (x - y) t - heatKernel a (x + y) t`. -/
def dirichletKernel (a : ℝ) (x y : ℤ) (t : ℝ) : ℝ :=
  heatKernel a (x - y) t - heatKernel a (x + y) t

/-- The complex half-line lattice Dirichlet kernel:
`complexDirichletKernel a x y t = complexHeatKernel a (x - y) t - complexHeatKernel a (x + y) t`. -/
def complexDirichletKernel (a : ℂ) (x y : ℤ) (t : ℂ) : ℂ :=
  complexHeatKernel a (x - y) t - complexHeatKernel a (x + y) t

/-- Unfolds `PaperLib.Lattice.dirichletKernel`. -/
theorem dirichletKernel_def (a : ℝ) (x y : ℤ) (t : ℝ) :
    dirichletKernel a x y t = heatKernel a (x - y) t - heatKernel a (x + y) t := by rfl

/-- Unfolds `PaperLib.Lattice.complexDirichletKernel`. -/
theorem complexDirichletKernel_def (a : ℂ) (x y : ℤ) (t : ℂ) :
    complexDirichletKernel a x y t =
      complexHeatKernel a (x - y) t - complexHeatKernel a (x + y) t := by rfl

/-- Compatibility of `complexDirichletKernel` and `dirichletKernel` on real parameters. -/
theorem complexDirichletKernel_ofReal (a : ℝ) (x y : ℤ) (t : ℝ) :
    complexDirichletKernel (a : ℂ) x y (t : ℂ) = (dirichletKernel a x y t : ℂ) := by
  simp [complexDirichletKernel_def, dirichletKernel_def, complexHeatKernel_ofReal]

@[simp, grind =]
theorem dirichletKernel_zero_left (a : ℝ) (y : ℤ) (t : ℝ) : dirichletKernel a 0 y t = 0 := by
  simp [dirichletKernel_def]

@[simp, grind =]
theorem dirichletKernel_zero_right (a : ℝ) (x : ℤ) (t : ℝ) : dirichletKernel a x 0 t = 0 := by
  simp [dirichletKernel_def]

/-- Symmetry of the lattice Dirichlet kernel in its spatial arguments. -/
theorem dirichletKernel_comm (a : ℝ) (x y : ℤ) (t : ℝ) :
    dirichletKernel a x y t = dirichletKernel a y x t := by
  rw [dirichletKernel_def, dirichletKernel_def, add_comm x y, ← heatKernel_neg a (x - y) t, neg_sub]

@[simp, grind =]
theorem dirichletKernel_neg_left (a : ℝ) (x y : ℤ) (t : ℝ) :
    dirichletKernel a (-x) y t = -dirichletKernel a x y t := by
  rw [dirichletKernel_def, dirichletKernel_def, show -x - y = -(x + y) by ring,
    show -x + y = -(x - y) by ring, heatKernel_neg, heatKernel_neg, neg_sub]

@[simp, grind =]
theorem dirichletKernel_neg_right (a : ℝ) (x y : ℤ) (t : ℝ) :
    dirichletKernel a x (-y) t = -dirichletKernel a x y t := by
  rw [dirichletKernel_comm, dirichletKernel_neg_left, dirichletKernel_comm]

/-- Initial condition of the lattice Dirichlet kernel at `t = 0`. -/
theorem dirichletKernel_zero_time (a : ℝ) (x y : ℤ) :
    dirichletKernel a x y 0 = (if x = y then 1 else 0) - (if x = -y then 1 else 0) := by
  simp [dirichletKernel_def, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Discrete heat equation for the lattice Dirichlet kernel in its first spatial variable. -/
theorem hasDerivAt_dirichletKernel (a : ℝ) (x y : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletKernel a x y s)
      (a * (dirichletKernel a (x - 1) y t - 2 * dirichletKernel a x y t +
        dirichletKernel a (x + 1) y t)) t := by
  refine ((hasDerivAt_heatKernel a (x - y) t).sub
    (hasDerivAt_heatKernel a (x + y) t)).congr_deriv ?_
  rw [dirichletKernel_def, dirichletKernel_def, dirichletKernel_def,
    show x - 1 - y = x - y - 1 by ring, show x - 1 + y = x + y - 1 by ring,
    show x + 1 - y = x - y + 1 by ring, show x + 1 + y = x + y + 1 by ring]; ring

@[simp, grind =]
theorem complexDirichletKernel_zero_left (a : ℂ) (y : ℤ) (t : ℂ) :
    complexDirichletKernel a 0 y t = 0 := by
  simp [complexDirichletKernel_def]

@[simp, grind =]
theorem complexDirichletKernel_zero_right (a : ℂ) (x : ℤ) (t : ℂ) :
    complexDirichletKernel a x 0 t = 0 := by
  simp [complexDirichletKernel_def]

/-- Symmetry of the complex lattice Dirichlet kernel in its spatial arguments. -/
theorem complexDirichletKernel_comm (a : ℂ) (x y : ℤ) (t : ℂ) :
    complexDirichletKernel a x y t = complexDirichletKernel a y x t := by
  rw [complexDirichletKernel_def, complexDirichletKernel_def, add_comm x y,
    ← complexHeatKernel_neg a (x - y) t, neg_sub]

@[simp, grind =]
theorem complexDirichletKernel_neg_left (a : ℂ) (x y : ℤ) (t : ℂ) :
    complexDirichletKernel a (-x) y t = -complexDirichletKernel a x y t := by
  rw [complexDirichletKernel_def, complexDirichletKernel_def, show -x - y = -(x + y) by ring,
    show -x + y = -(x - y) by ring, complexHeatKernel_neg, complexHeatKernel_neg, neg_sub]

@[simp, grind =]
theorem complexDirichletKernel_neg_right (a : ℂ) (x y : ℤ) (t : ℂ) :
    complexDirichletKernel a x (-y) t = -complexDirichletKernel a x y t := by
  rw [complexDirichletKernel_comm, complexDirichletKernel_neg_left, complexDirichletKernel_comm]

/-- Initial condition of the complex lattice Dirichlet kernel at `t = 0`. -/
theorem complexDirichletKernel_zero_time (a : ℂ) (x y : ℤ) :
    complexDirichletKernel a x y 0 = (if x = y then 1 else 0) - (if x = -y then 1 else 0) := by
  simp [complexDirichletKernel_def, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Discrete heat equation for the complex lattice Dirichlet kernel in its first spatial
variable. -/
theorem hasDerivAt_complexDirichletKernel (a : ℂ) (x y : ℤ) (t : ℂ) :
    HasDerivAt (fun s ↦ complexDirichletKernel a x y s)
      (a * (complexDirichletKernel a (x - 1) y t - 2 * complexDirichletKernel a x y t +
        complexDirichletKernel a (x + 1) y t)) t := by
  refine ((hasDerivAt_complexHeatKernel a (x - y) t).sub
    (hasDerivAt_complexHeatKernel a (x + y) t)).congr_deriv ?_
  rw [complexDirichletKernel_def, complexDirichletKernel_def, complexDirichletKernel_def,
    show x - 1 - y = x - y - 1 by ring, show x - 1 + y = x + y - 1 by ring,
    show x + 1 - y = x - y + 1 by ring, show x + 1 + y = x + y + 1 by ring]; ring

/-- Sine-product integral representation of the real lattice Dirichlet kernel on `[0, π]`. -/
theorem dirichletKernel_eq_integral (a : ℝ) (x y : ℤ) (t : ℝ) :
    dirichletKernel a x y t = (2 / _root_.Real.pi) *
      ∫ θ in (0 : ℝ).._root_.Real.pi,
        _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) * _root_.Real.sin (x * θ) *
          _root_.Real.sin (y * θ) := by
  have hi (k : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) *
        _root_.Real.cos (k * θ)) volume 0 _root_.Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) *
        _root_.Real.cos (k * θ)).intervalIntegrable 0 _root_.Real.pi
  rw [dirichletKernel_def, heatKernel_eq_integral, heatKernel_eq_integral, ← mul_sub,
    ← intervalIntegral.integral_sub (hi (x - y)) (hi (x + y)),
    show (2 / _root_.Real.pi) * ∫ θ in (0 : ℝ).._root_.Real.pi,
      _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) * _root_.Real.sin (x * θ) *
        _root_.Real.sin (y * θ) =
      (1 / _root_.Real.pi) * (2 * ∫ θ in (0 : ℝ).._root_.Real.pi,
        _root_.Real.exp (-2 * a * t * (1 - _root_.Real.cos θ)) * _root_.Real.sin (x * θ) *
          _root_.Real.sin (y * θ)) by ring,
    ← intervalIntegral.integral_const_mul (2 : ℝ)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, _root_.Real.cos_sub, _root_.Real.cos_add]; ring

/-- Sine-product integral representation of the complex lattice Dirichlet kernel on `[0, π]`. -/
theorem complexDirichletKernel_eq_integral (a : ℂ) (x y : ℤ) (t : ℂ) :
    complexDirichletKernel a x y t = (2 / (_root_.Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ).._root_.Real.pi,
        _root_.Complex.exp (-2 * a * t * (1 - _root_.Complex.cos θ)) *
          _root_.Complex.sin (x * θ) * _root_.Complex.sin (y * θ) := by
  have hi (k : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ _root_.Complex.exp (-2 * a * t * (1 - _root_.Complex.cos θ)) *
        _root_.Complex.cos (k * θ))
      volume 0 _root_.Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      _root_.Complex.exp (-2 * a * t * (1 - _root_.Complex.cos θ)) *
        _root_.Complex.cos (k * θ)).intervalIntegrable
      0 _root_.Real.pi
  rw [complexDirichletKernel_def, complexHeatKernel_eq_integral, complexHeatKernel_eq_integral,
    ← mul_sub, ← intervalIntegral.integral_sub (hi (x - y)) (hi (x + y)),
    show (2 / (_root_.Real.pi : ℂ)) * ∫ θ in (0 : ℝ).._root_.Real.pi,
      _root_.Complex.exp (-2 * a * t * (1 - _root_.Complex.cos θ)) * _root_.Complex.sin (x * θ) *
        _root_.Complex.sin (y * θ) =
      (1 / (_root_.Real.pi : ℂ)) * (2 * ∫ θ in (0 : ℝ).._root_.Real.pi,
        _root_.Complex.exp (-2 * a * t * (1 - _root_.Complex.cos θ)) * _root_.Complex.sin (x * θ) *
          _root_.Complex.sin (y * θ)) by ring,
    ← intervalIntegral.integral_const_mul (2 : ℂ)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, _root_.Complex.cos_sub, _root_.Complex.cos_add]
  ring

/-- Nonnegativity of the lattice Dirichlet kernel on the positive quadrant `0 ≤ x, 0 ≤ y`
for `0 ≤ a` and `0 ≤ t`. -/
theorem dirichletKernel_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ dirichletKernel a x y t := by
  rw [dirichletKernel_def, heatKernel_def, heatKernel_def, ← mul_sub]
  refine mul_nonneg (_root_.Real.exp_pos _).le (sub_nonneg.mpr ?_)
  have hbessel_abs (ℓ : ℤ) : _root_.Real.besselI (ℓ : ℝ) (2 * a * t) =
      _root_.Real.besselI (ℓ.natAbs : ℝ) (2 * a * t) := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg ℓ
    · simp
    · rw [Int.cast_neg, _root_.Real.besselI_neg_int, Int.natAbs_neg, Int.natAbs_natCast,
        Int.cast_natCast]
  have hstep (m k : ℕ) :
      _root_.Real.besselI ((m + 2 * k : ℕ) : ℝ) (2 * a * t) ≤
        _root_.Real.besselI (m : ℝ) (2 * a * t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + 2 * (k + 1) = m + 2 * k + 2 by omega]
      exact (Real.besselI_nat_succ_succ_le (m + 2 * k) (by positivity)).trans ih
  rw [hbessel_abs (x + y), hbessel_abs (x - y),
    show (x + y).natAbs = (x - y).natAbs + 2 * min x.toNat y.toNat by omega]
  exact hstep (x - y).natAbs (min x.toNat y.toNat)

private lemma sum_Ico_int_eq_sum_range (f : ℤ → ℝ) (c : ℤ) (k : ℕ) :
    ∑ ℓ ∈ Finset.Ico c (c + k), f ℓ = ∑ j ∈ Finset.range k, f (c + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIco : Finset.Ico c (c + ((k + 1 : ℕ) : ℤ)) = insert (c + k) (Finset.Ico c (c + k)) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

/-- Equality between the symmetric finite-interval sum of `heatKernel` and the half-line weighted
sum for `1 ≤ x`. -/
theorem sum_Ico_heatKernel_eq (a t : ℝ) {x : ℤ} (hx : 1 ≤ x) :
    ∑ ℓ ∈ Finset.Ico (-(x - 1)) (x + 1), heatKernel a ℓ t =
      heatKernel a 0 t +
        2 * ∑ j ∈ Finset.range (x.toNat - 1), heatKernel a (j + 1 : ℕ) t +
        heatKernel a x t := by
  set n : ℕ := x.toNat
  have hneg : ∑ ℓ ∈ Finset.Ico (-(x - 1)) 0, heatKernel a ℓ t =
      ∑ j ∈ Finset.range (n - 1), heatKernel a (j + 1 : ℕ) t := by
    rw [show (0 : ℤ) = -(x - 1) + ((n - 1 : ℕ) : ℤ) by omega, sum_Ico_int_eq_sum_range,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [← heatKernel_neg]; congr 1; omega
  have hpos : ∑ ℓ ∈ Finset.Ico 0 (x + 1), heatKernel a ℓ t =
      heatKernel a 0 t + (∑ j ∈ Finset.range (n - 1), heatKernel a (j + 1 : ℕ) t) +
        heatKernel a x t := by
    rw [show x + 1 = 0 + ((n + 1 : ℕ) : ℤ) by omega, sum_Ico_int_eq_sum_range,
      Finset.sum_range_succ, show n = (n - 1) + 1 by omega, Finset.sum_range_succ',
      show heatKernel a (0 + (((n - 1) + 1 : ℕ) : ℤ)) t = heatKernel a x t by congr 1; omega]
    simp [add_comm]
  rw [← Finset.Ico_union_Ico_eq_Ico (a := -(x - 1)) (b := 0) (c := x + 1) (by omega) (by omega),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), hneg, hpos]; ring

/-- Exact half-line sum of the lattice Dirichlet kernel for `1 ≤ x`. -/
theorem hasSum_dirichletKernel_pos (a : ℝ) {x : ℤ} (hx : 1 ≤ x) (t : ℝ) :
    HasSum (fun y : ℕ ↦ dirichletKernel a x (y + 1 : ℕ) t)
      (heatKernel a 0 t +
        2 * ∑ j ∈ Finset.range (x.toNat - 1), heatKernel a (j + 1 : ℕ) t +
        heatKernel a x t) := by
  set n : ℕ := x.toNat
  have hint := (hasSum_heatKernel a t).summable
  have hsub : Summable fun y : ℕ ↦ heatKernel a (x - (y + 1 : ℕ)) t :=
    hint.comp_injective fun _ _ h ↦ by omega
  have hadd : Summable fun y : ℕ ↦ heatKernel a (x + (y + 1 : ℕ)) t :=
    hint.comp_injective fun _ _ h ↦ by omega
  have hshift : Summable fun y : ℕ ↦ heatKernel a ((y + 1 : ℕ) : ℤ) t :=
    hint.comp_injective fun _ _ h ↦ by omega
  refine (hsub.sub hadd).hasSum_iff.mpr ?_
  rw [hsub.tsum_sub hadd, ← hsub.sum_add_tsum_nat_add n]
  have hfin1 : ∑ y ∈ Finset.range n, heatKernel a (x - (y + 1 : ℕ)) t =
      heatKernel a 0 t + ∑ j ∈ Finset.range (n - 1), heatKernel a (j + 1 : ℕ) t := by
    rw [← Finset.sum_range_reflect,
      Finset.sum_congr rfl fun j hj ↦ (by
        rw [Finset.mem_range] at hj; congr 1; omega :
        heatKernel a (x - (n - 1 - j + 1 : ℕ)) t = heatKernel a (j : ℤ) t),
      show n = (n - 1) + 1 by omega, Finset.sum_range_succ']; simp [add_comm]
  have htail1 : ∑' y : ℕ, heatKernel a (x - ((y + n : ℕ) + 1 : ℕ)) t =
      ∑' y : ℕ, heatKernel a ((y + 1 : ℕ) : ℤ) t :=
    tsum_congr fun y ↦ by
      rw [show x - ((y + n : ℕ) + 1 : ℕ) = -((y + 1 : ℕ) : ℤ) by omega, heatKernel_neg]
  have hfin2 : ∑ y ∈ Finset.range n, heatKernel a ((y + 1 : ℕ) : ℤ) t =
      (∑ j ∈ Finset.range (n - 1), heatKernel a (j + 1 : ℕ) t) + heatKernel a x t := by
    rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]; congr 2; omega
  have htail2 : ∑' y : ℕ, heatKernel a (((y + n : ℕ) + 1 : ℕ) : ℤ) t =
      ∑' y : ℕ, heatKernel a (x + (y + 1 : ℕ)) t :=
    tsum_congr fun y ↦ by congr 1; omega
  rw [hfin1, htail1, ← hshift.sum_add_tsum_nat_add n, hfin2, htail2]; ring

/-- Symmetric finite-interval sum representation of the half-line sum of the lattice Dirichlet
kernel for `1 ≤ x`. -/
theorem tsum_dirichletKernel_pos_eq_sum_Ico (a : ℝ) {x : ℤ} (hx : 1 ≤ x) (t : ℝ) :
    ∑' y : ℕ, dirichletKernel a x (y + 1 : ℕ) t =
      ∑ ℓ ∈ Finset.Ico (-(x - 1)) (x + 1), heatKernel a ℓ t := by
  rw [(hasSum_dirichletKernel_pos a hx t).tsum_eq, sum_Ico_heatKernel_eq a t hx]

/-- Sub-probability bound for the half-line sum of the lattice Dirichlet kernel:
`∑' y : ℕ, dirichletKernel a x (y + 1) t ≤ 1` for `0 ≤ a`, `0 ≤ t`, and `0 ≤ x`. -/
theorem tsum_dirichletKernel_le_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {x : ℤ} (hx : 0 ≤ x) :
    ∑' y : ℕ, dirichletKernel a x (y + 1 : ℕ) t ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [tsum_dirichletKernel_pos_eq_sum_Ico a hx_pos t]
    exact sum_le_hasSum _ (fun ℓ _ ↦ heatKernel_nonneg ha ht ℓ) (hasSum_heatKernel a t)

/-- Long-time decay of the half-line sum of the lattice Dirichlet kernel for `0 < a`. -/
theorem tendsto_tsum_dirichletKernel_atTop {a : ℝ} (ha : 0 < a) (x : ℤ) :
    Tendsto (fun t : ℝ ↦ ∑' y : ℕ, dirichletKernel a x (y + 1 : ℕ) t) atTop (𝓝 0) := by
  have hsum_range (m : ℕ) :
      Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range m, heatKernel a (j + 1 : ℕ) t) atTop (𝓝 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]; simpa using ih.add (tendsto_heatKernel_atTop ha (m + 1 : ℕ))
  have hpos_lim (y : ℤ) (hy : 1 ≤ y) :
      Tendsto (fun t : ℝ ↦ ∑' k : ℕ, dirichletKernel a y (k + 1 : ℕ) t) atTop (𝓝 0) := by
    simp_rw [(hasSum_dirichletKernel_pos a hy _).tsum_eq]
    simpa using ((tendsto_heatKernel_atTop ha 0).add
      ((hsum_range (y.toNat - 1)).const_mul 2)).add (tendsto_heatKernel_atTop ha y)
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · simp_rw [show ∀ t : ℝ, ∑' y : ℕ, dirichletKernel a x (y + 1 : ℕ) t =
      -(∑' y : ℕ, dirichletKernel a (-x) (y + 1 : ℕ) t) from fun t ↦ by
        rw [← tsum_neg]; exact tsum_congr fun y ↦ by rw [dirichletKernel_neg_left, neg_neg]]
    simpa using (hpos_lim (-x) (by omega)).neg
  · simp
  · exact hpos_lim x hx_pos

/-! ### Antisymmetric lattice step kernel -/

/-- The antisymmetric lattice step kernel:
`stepKernel a x t = ∑' k : ℕ, (heatKernel a (x + (k + 1)) t - heatKernel a (x - (k + 1)) t)`. -/
def stepKernel (a : ℝ) (x : ℤ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (heatKernel a (x + (k + 1 : ℕ)) t - heatKernel a (x - (k + 1 : ℕ)) t)

/-- Unfolds `PaperLib.Lattice.stepKernel`. -/
theorem stepKernel_def (a : ℝ) (x : ℤ) (t : ℝ) :
    stepKernel a x t =
      ∑' k : ℕ, (heatKernel a (x + (k + 1 : ℕ)) t - heatKernel a (x - (k + 1 : ℕ)) t) := by rfl

/-- Expresses `PaperLib.Lattice.stepKernel` as the negated half-line sum of
`PaperLib.Lattice.dirichletKernel`. -/
theorem stepKernel_eq_neg_tsum_dirichlet (a : ℝ) (x : ℤ) (t : ℝ) :
    stepKernel a x t = -(∑' k : ℕ, dirichletKernel a x (k + 1 : ℕ) t) := by
  rw [stepKernel_def, ← tsum_neg]; exact tsum_congr fun k ↦ by rw [dirichletKernel_def, neg_sub]

@[simp, grind =]
theorem stepKernel_zero_left (a : ℝ) (t : ℝ) : stepKernel a 0 t = 0 := by
  simp [stepKernel_eq_neg_tsum_dirichlet]

/-- Oddness of the lattice step kernel in its spatial argument. -/
theorem stepKernel_neg (a : ℝ) (x : ℤ) (t : ℝ) : stepKernel a (-x) t = -stepKernel a x t := by
  rw [stepKernel_eq_neg_tsum_dirichlet, stepKernel_eq_neg_tsum_dirichlet]
  simp [dirichletKernel_neg_left, tsum_neg]

/-- Finite-sum representation of `stepKernel a x t` for `1 ≤ x`. -/
theorem stepKernel_pos_eq_finite_sum (a : ℝ) {x : ℤ} (hx : 1 ≤ x) (t : ℝ) :
    stepKernel a x t =
      -(heatKernel a 0 t +
        2 * ∑ j ∈ Finset.range (x.toNat - 1), heatKernel a (j + 1 : ℕ) t +
        heatKernel a x t) := by
  rw [stepKernel_eq_neg_tsum_dirichlet, (hasSum_dirichletKernel_pos a hx t).tsum_eq]

/-- Symmetric finite-interval sum representation of `stepKernel a x t` for `1 ≤ x`. -/
theorem stepKernel_pos_eq_neg_sum_Ico (a : ℝ) {x : ℤ} (hx : 1 ≤ x) (t : ℝ) :
    stepKernel a x t = -(∑ ℓ ∈ Finset.Ico (-(x - 1)) (x + 1), heatKernel a ℓ t) := by
  rw [stepKernel_pos_eq_finite_sum a hx t, sum_Ico_heatKernel_eq a t hx]

/-- Spatial first difference of the lattice step kernel:
`stepKernel a (x + 1) t - stepKernel a x t = -(heatKernel a x t + heatKernel a (x + 1) t)`. -/
theorem stepKernel_add_one_sub (a : ℝ) (x : ℤ) (t : ℝ) :
    stepKernel a (x + 1) t - stepKernel a x t = -(heatKernel a x t + heatKernel a (x + 1) t) := by
  have hint := (hasSum_heatKernel a t).summable
  have hs_pos (c : ℤ) : Summable fun k : ℕ ↦ heatKernel a (c + (k + 1 : ℕ)) t :=
    hint.comp_injective fun _ _ h ↦ by omega
  have hs_neg (c : ℤ) : Summable fun k : ℕ ↦ heatKernel a (c - (k + 1 : ℕ)) t :=
    hint.comp_injective fun _ _ h ↦ by omega
  rw [stepKernel_def, stepKernel_def, (hs_pos (x + 1)).tsum_sub (hs_neg (x + 1)),
    (hs_pos x).tsum_sub (hs_neg x), (hs_pos x).tsum_eq_zero_add, (hs_neg (x + 1)).tsum_eq_zero_add]
  have hp : ∑' k : ℕ, heatKernel a (x + (k + 1 + 1 : ℕ)) t =
      ∑' k : ℕ, heatKernel a (x + 1 + (k + 1 : ℕ)) t := tsum_congr fun k ↦ by congr 1; omega
  have hn : ∑' k : ℕ, heatKernel a (x + 1 - (k + 1 + 1 : ℕ)) t =
      ∑' k : ℕ, heatKernel a (x - (k + 1 : ℕ)) t := tsum_congr fun k ↦ by congr 1; omega
  rw [hp, hn]; simp only [Nat.cast_add, Nat.cast_one, zero_add, add_sub_cancel_right]
  linarith

/-- Second spatial difference of the lattice step kernel in terms of `heatKernel`. -/
theorem stepKernel_second_diff (a : ℝ) (x : ℤ) (t : ℝ) :
    stepKernel a (x - 1) t - 2 * stepKernel a x t + stepKernel a (x + 1) t =
      heatKernel a (x - 1) t - heatKernel a (x + 1) t := by
  have h1 := stepKernel_add_one_sub a x t
  have h2 := stepKernel_add_one_sub a (x - 1) t
  rw [sub_add_cancel] at h2; linarith

/-- Discrete heat equation for the lattice step kernel:
`∂_t S_x(t) = a * (S_{x - 1}(t) - 2 * S_x(t) + S_{x + 1}(t))`. -/
theorem hasDerivAt_stepKernel (a : ℝ) (x : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ stepKernel a x s)
      (a * (stepKernel a (x - 1) t - 2 * stepKernel a x t + stepKernel a (x + 1) t)) t := by
  rw [stepKernel_second_diff]
  have hpos_deriv (y : ℤ) (hy : 1 ≤ y) :
      HasDerivAt (fun s ↦ stepKernel a y s)
        (a * (heatKernel a (y - 1) t - heatKernel a (y + 1) t)) t := by
    rw [show (fun s ↦ stepKernel a y s) =
        fun s ↦ -(∑ ℓ ∈ Finset.Ico (-(y - 1)) (y + 1), heatKernel a ℓ s) from
      funext fun s ↦ by rw [stepKernel_pos_eq_finite_sum a hy s, sum_Ico_heatKernel_eq a s hy]]
    refine (HasDerivAt.fun_sum fun ℓ _ ↦ hasDerivAt_heatKernel a ℓ t).neg.congr_deriv ?_
    rw [← Finset.mul_sum]
    set g : ℤ → ℝ := fun ℓ ↦ heatKernel a ℓ t - heatKernel a (ℓ - 1) t
    have hlen : -(y - 1) + ((2 * y).toNat : ℤ) = y + 1 := by omega
    have htele : ∑ ℓ ∈ Finset.Ico (-(y - 1)) (y + 1),
        (heatKernel a (ℓ - 1) t - 2 * heatKernel a ℓ t + heatKernel a (ℓ + 1) t) =
        heatKernel a (y + 1) t - heatKernel a (y - 1) t := by
      rw [← hlen, sum_Ico_int_eq_sum_range,
        Finset.sum_congr rfl fun (j : ℕ) _ ↦ (by
          dsimp [g]; rw [← add_assoc, add_sub_cancel_right]; ring :
          heatKernel a (-(y - 1) + j - 1) t - 2 * heatKernel a (-(y - 1) + j) t +
            heatKernel a (-(y - 1) + j + 1) t = g (-(y - 1) + (j + 1 : ℕ)) - g (-(y - 1) + j)),
        Finset.sum_range_sub (fun j : ℕ ↦ g (-(y - 1) + j)), hlen]
      dsimp [g]
      rw [add_zero, add_sub_cancel_right, show -(y - 1) - 1 = -y by ring,
        heatKernel_neg, heatKernel_neg]; ring
    rw [htele]; ring
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [show (fun s ↦ stepKernel a x s) = fun s ↦ -stepKernel a (-x) s from
      funext fun s ↦ by rw [stepKernel_neg, neg_neg]]
    refine (hpos_deriv (-x) (by omega)).neg.congr_deriv ?_
    rw [show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring,
      heatKernel_neg, heatKernel_neg]; ring
  · rw [show (fun s ↦ stepKernel a 0 s) = fun _ ↦ (0 : ℝ) from funext (stepKernel_zero_left a)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
  · exact hpos_deriv x hx_pos

/-- Time derivative of the lattice step kernel in terms of the boundary difference of
`heatKernel`. -/
theorem hasDerivAt_stepKernel_eq_heatKernel_sub (a : ℝ) (x : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ stepKernel a x s)
      (a * (heatKernel a (x - 1) t - heatKernel a (x + 1) t)) t := by
  simpa [stepKernel_second_diff] using hasDerivAt_stepKernel a x t

/-- Initial condition of the lattice step kernel at `t = 0`. -/
theorem stepKernel_zero_time (a : ℝ) (x : ℤ) :
    stepKernel a x 0 = if 0 < x then -1 else if x < 0 then 1 else 0 := by
  have hsum_zero (m : ℕ) : ∑ j ∈ Finset.range m, heatKernel a (j + 1 : ℕ) 0 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [Nat.cast_add_one_ne_zero]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [show x = -(-x) by ring, stepKernel_neg, stepKernel_pos_eq_finite_sum a (by omega) 0,
      hsum_zero]; simp [show ¬ (0 < x) by omega, hx_neg, show -x ≠ 0 by omega]
  · simp
  · rw [stepKernel_pos_eq_finite_sum a hx_pos 0, hsum_zero]
    simp [hx_pos, show x ≠ 0 by omega]

/-- Spatial antitonicity of the lattice step kernel on `{x : ℤ | 0 ≤ x}` for `0 ≤ a` and `0 ≤ t`. -/
theorem stepKernel_antitoneOn_pos {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    AntitoneOn (fun x : ℤ ↦ stepKernel a x t) (Set.Ici 0) := by
  intro x _ y _ hxy
  have hstep : ∀ k : ℕ, stepKernel a (x + k) t ≤ stepKernel a x t := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsub := stepKernel_add_one_sub a (x + k) t
      have h1 := heatKernel_nonneg ha ht (x + k)
      have h2 := heatKernel_nonneg ha ht (x + k + 1)
      rw [Nat.cast_succ, ← add_assoc]; linarith
  rw [← show x + ((y - x).toNat : ℤ) = y by omega]; exact hstep (y - x).toNat

/-- Long-time decay of the lattice step kernel: for `0 < a` and `x : ℤ`,
`stepKernel a x t → 0` as `t → ∞`. -/
theorem tendsto_stepKernel_atTop_time {a : ℝ} (ha : 0 < a) (x : ℤ) :
    Tendsto (fun t : ℝ ↦ stepKernel a x t) atTop (𝓝 0) := by
  simp_rw [stepKernel_eq_neg_tsum_dirichlet]
  simpa using (tendsto_tsum_dirichletKernel_atTop ha x).neg

/-- Far-field spatial limit of the lattice step kernel: `stepKernel a x t → -1` as `x → ∞`. -/
theorem tendsto_stepKernel_atTop_space (a t : ℝ) :
    Tendsto (fun x : ℤ ↦ stepKernel a x t) atTop (𝓝 (-1)) := by
  have hIco : Tendsto (fun x : ℤ ↦ Finset.Ico (-(x - 1)) (x + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro s; set M : ℕ := s.sup Int.natAbs
    refine ⟨max 1 ((M : ℤ) + 1), fun x hx z hz ↦ ?_⟩
    have := Finset.le_sup (f := Int.natAbs) hz
    have := (le_max_left 1 ((M : ℤ) + 1)).trans hx
    have := (le_max_right 1 ((M : ℤ) + 1)).trans hx
    rw [Finset.mem_Ico]; omega
  refine (((hasSum_heatKernel a t).comp hIco).neg).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℤ)] with x hx
  dsimp only [Function.comp_apply]
  rw [stepKernel_pos_eq_finite_sum a hx t, sum_Ico_heatKernel_eq a t hx]

/-- Half-line lattice Green's function identity: for `0 < a` and `0 ≤ x, 0 ≤ y`,
`∫_0^M dirichletKernel a x y r dr → min x y / a` as `M → ∞`. -/
theorem tendsto_intervalIntegral_dirichletKernel_atTop {a : ℝ} (ha : 0 < a) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun M : ℝ ↦ ∫ r in (0 : ℝ)..M, dirichletKernel a x y r)
      atTop (𝓝 ((min x y : ℝ) / a)) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [min_eq_right (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx)]
  have hcont (z : ℤ) : Continuous fun r : ℝ ↦ dirichletKernel a z y r :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_dirichletKernel a z y s).continuousAt
  have htend (z : ℤ) : Tendsto (fun M : ℝ ↦ dirichletKernel a z y M) atTop (𝓝 0) := by
    simpa [dirichletKernel_def] using
      (tendsto_heatKernel_atTop ha (z - y)).sub (tendsto_heatKernel_atTop ha (z + y))
  have h1 : Tendsto (fun M : ℝ ↦ ∫ r in (0 : ℝ)..M, dirichletKernel a 1 y r) atTop (𝓝 (1 / a)) := by
    have hderiv (r : ℝ) :
        HasDerivAt (fun s : ℝ ↦ stepKernel a y s / a) (dirichletKernel a 1 y r) r := by
      refine ((hasDerivAt_stepKernel a y r).div_const a).congr_deriv ?_
      rw [stepKernel_second_diff, mul_div_cancel_left₀ _ ha.ne', dirichletKernel_def,
        show (1 : ℤ) - y = -(y - 1) by ring, show (1 : ℤ) + y = y + 1 by ring, heatKernel_neg]
    simp_rw [show ∀ M : ℝ, ∫ r in (0 : ℝ)..M, dirichletKernel a 1 y r = (stepKernel a y M + 1) / a
      from fun M ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
          ((hcont 1).intervalIntegrable 0 M), stepKernel_zero_time]; simp [hy_pos]; ring]
    simpa using ((tendsto_stepKernel_atTop_time ha y).add
      (tendsto_const_nhds (x := (1 : ℝ)))).div_const a
  have hstep : ∀ p : ℕ,
      Tendsto (fun M : ℝ ↦ ∫ r in (0 : ℝ)..M, dirichletKernel a (p : ℤ) y r)
        atTop (𝓝 ((min (p : ℤ) y : ℝ) / a)) ∧
      Tendsto (fun M : ℝ ↦ ∫ r in (0 : ℝ)..M, dirichletKernel a ((p + 1 : ℕ) : ℤ) y r)
        atTop (𝓝 ((min ((p + 1 : ℕ) : ℤ) y : ℝ) / a)) := by
    intro p; induction p with
    | zero =>
      exact ⟨by simp [min_eq_left (show (0 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy)],
        by simpa [min_eq_left (show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy_pos)] using h1⟩
    | succ p ih =>
      refine ⟨ih.2, ?_⟩
      have hsolve (M : ℝ) :
          ∫ r in (0 : ℝ)..M, dirichletKernel a ((p + 2 : ℕ) : ℤ) y r =
            2 * (∫ r in (0 : ℝ)..M, dirichletKernel a ((p + 1 : ℕ) : ℤ) y r) -
              (∫ r in (0 : ℝ)..M, dirichletKernel a (p : ℤ) y r) +
              (dirichletKernel a ((p + 1 : ℕ) : ℤ) y M -
                dirichletKernel a ((p + 1 : ℕ) : ℤ) y 0) / a := by
        have hi0 := (hcont (p : ℤ)).intervalIntegrable (μ := volume) 0 M
        have hi1 := (hcont ((p + 1 : ℕ) : ℤ)).intervalIntegrable (μ := volume) 0 M
        have hi2 := (hcont ((p + 2 : ℕ) : ℤ)).intervalIntegrable (μ := volume) 0 M
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ by
            simpa only [show ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) by omega,
              show ((p + 1 : ℕ) : ℤ) + 1 = ((p + 2 : ℕ) : ℤ) by omega] using
              hasDerivAt_dirichletKernel a ((p + 1 : ℕ) : ℤ) y r)
          (((hi0.sub (hi1.const_mul 2)).add hi2).const_mul a)
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hi0.sub (hi1.const_mul 2)) hi2,
          intervalIntegral.integral_sub hi0 (hi1.const_mul 2),
          intervalIntegral.integral_const_mul] at hftc
        field_simp [ha.ne']; linarith
      simp_rw [hsolve]
      have hlim := ((ih.2.const_mul 2).sub ih.1).add
        (((htend ((p + 1 : ℕ) : ℤ)).sub
          (tendsto_const_nhds (x := dirichletKernel a ((p + 1 : ℕ) : ℤ) y 0))).div_const a)
      have hzero : dirichletKernel a ((p + 1 : ℕ) : ℤ) y 0 =
          if ((p + 1 : ℕ) : ℤ) = y then 1 else 0 := by
        rw [dirichletKernel_zero_time]
        simp only [show ((p + 1 : ℕ) : ℤ) ≠ -y by omega, ↓reduceIte, sub_zero]
      have hcast := congrArg (Int.cast (R := ℝ)) (show
        2 * min ((p + 1 : ℕ) : ℤ) y - min (p : ℤ) y - (if ((p + 1 : ℕ) : ℤ) = y then 1 else 0) =
          min ((p + 2 : ℕ) : ℤ) y by split_ifs <;> omega)
      rwa [show 2 * ((min ((p + 1 : ℕ) : ℤ) y : ℝ) / a) - (min (p : ℤ) y : ℝ) / a +
            (0 - dirichletKernel a ((p + 1 : ℕ) : ℤ) y 0) / a =
          (min ((p + 2 : ℕ) : ℤ) y : ℝ) / a by
        rw [hzero]; push_cast at hcast ⊢; linear_combination hcast / a] at hlim
  simpa [Int.toNat_of_nonneg hx] using (hstep x.toNat).1

end PaperLib.Lattice

end
