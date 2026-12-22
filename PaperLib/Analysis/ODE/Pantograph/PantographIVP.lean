module

public import PaperLib.Analysis.ODE.Pantograph.DeformedExp

/-!
# Global Uniqueness for the Pantograph and Autonomous Initial-Value Problems

Proves global uniqueness of globally differentiable solutions to the scalar pantograph
initial-value problem `y'(x) = y(p x), y(0) = 1` (for `‖p‖ ≤ 1`) and the autonomous linear
initial-value problem `y'(x) = p y(x), y(0) = 1` over both `ℂ` and `ℝ`.

## Main declarations

* `PaperLib.Pantograph.pantograph_ivp_complex_iff`: global characterization of `deformedExp p` as
  the unique complex-differentiable solution to `deriv y z = y (p * z)`, `y 0 = 1` for `‖p‖ ≤ 1`.
* `PaperLib.Pantograph.pantograph_ivp_real_iff`: global characterization of `realDeformedExp p` as
  the unique real-differentiable solution to `deriv y x = y (p * x)`, `y 0 = 1` for `|p| ≤ 1`.
* `PaperLib.Pantograph.autonomous_ivp_real_iff`, `PaperLib.Pantograph.autonomous_ivp_complex_iff`:
  global uniqueness for `deriv y x = p * y x`, `y 0 = 1` over `ℝ` and `ℂ`.

## References

* Asaf Shapira, Mykhaylo Tyomkyn, *Quasirandom Graphs and the Pantograph Equation*,
  arXiv:2101.08173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib.Pantograph

private lemma eq_zero_of_pantograph_zero {𝕜 : Type*} [RCLike 𝕜] {p : 𝕜} (hp : ‖p‖ ≤ 1)
    {u : 𝕜 → 𝕜} (hu : Differentiable 𝕜 u) (hderiv : ∀ z : 𝕜, deriv u z = u (p * z))
    (hu0 : u 0 = 0) : ∀ z : 𝕜, u z = 0 := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝕜) R).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hM_bound : ∀ w : 𝕜, ‖w‖ ≤ R → ‖u w‖ ≤ M := by
    intro w hw
    have hw_mem : w ∈ Metric.closedBall (0 : 𝕜) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact (hC w hw_mem).trans (le_max_left C 0)
  have hind : ∀ (n : ℕ) (w : 𝕜), ‖w‖ ≤ R → ‖u w‖ ≤ M * ‖w‖ ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      simpa using hM_bound w hw
    | succ n ih =>
      intro w hw
      let g : ℝ → 𝕜 := fun t ↦ u ((t : 𝕜) * w)
      let g' : ℝ → 𝕜 := fun t ↦ w * u (p * ((t : 𝕜) * w))
      let B : ℝ → ℝ := fun t ↦ M * (t ^ (n + 1) * ‖w‖ ^ (n + 1)) / ((n + 1).factorial : ℝ)
      let B' : ℝ → ℝ := fun t ↦ M * (t ^ n * ‖w‖ ^ (n + 1)) / (n.factorial : ℝ)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
        intro t
        have hofReal : HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := by
          simpa [RCLike.ofRealCLM_apply] using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
        have hlin : HasDerivAt (fun s : ℝ ↦ (s : 𝕜) * w) w t := by
          have h := hofReal.mul_const w
          rwa [one_mul] at h
        have hu_at : HasDerivAt u (u (p * ((t : 𝕜) * w))) ((t : 𝕜) * w) := by
          rw [← hderiv ((t : 𝕜) * w)]
          exact (hu ((t : 𝕜) * w)).hasDerivAt
        have hcomp : HasDerivAt (u ∘ fun s : ℝ ↦ (s : 𝕜) * w)
            (w • u (p * ((t : 𝕜) * w))) t :=
          HasDerivAt.scomp t hu_at hlin
        rw [smul_eq_mul] at hcomp
        exact hcomp
      have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
        intro t
        dsimp [B, B']
        have ht : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t :=
          hasDerivAt_pow (n + 1) t
        have h1 := (ht.mul_const (‖w‖ ^ (n + 1))).const_mul M
        have h2 := h1.div_const ((n + 1).factorial : ℝ)
        refine h2.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1, hfac]
      have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
        (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
      have h0_le : ‖g 0‖ ≤ B 0 := by
        simp [g, B, hu0]
      have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ B' t := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2.le
        have hptw : ‖p * ((t : 𝕜) * w)‖ ≤ R := by
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht0]
          calc
            ‖p‖ * (t * ‖w‖) ≤ 1 * (1 * R) := by
              gcongr
            _ = R := by ring
        have hih := ih (p * ((t : 𝕜) * w)) hptw
        have hnorm_ptw : ‖p * ((t : 𝕜) * w)‖ ≤ t * ‖w‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht0]
          calc
            ‖p‖ * (t * ‖w‖) ≤ 1 * (t * ‖w‖) := by gcongr
            _ = t * ‖w‖ := one_mul _
        dsimp [g', B']
        rw [norm_mul]
        calc
          ‖w‖ * ‖u (p * ((t : 𝕜) * w))‖
              ≤ ‖w‖ * (M * ‖p * ((t : 𝕜) * w)‖ ^ n / (n.factorial : ℝ)) := by gcongr
          _ ≤ ‖w‖ * (M * (t * ‖w‖) ^ n / (n.factorial : ℝ)) := by gcongr
          _ = M * (t ^ n * ‖w‖ ^ (n + 1)) / (n.factorial : ℝ) := by
                rw [mul_pow, pow_succ]
                ring
      have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary hg_cont
        (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) h0_le hB_deriv hbound
        (Set.right_mem_Icc.mpr zero_le_one)
      simpa [g, B] using h1
  have hzR : ‖z‖ ≤ R := by dsimp [R]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ M * (‖z‖ ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop ‖z‖).const_mul M
  have hnorm_le : ‖u z‖ ≤ 0 := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    simpa only [mul_div_assoc] using hind n z hzR
  exact norm_le_zero_iff.mp hnorm_le

/-- **Global uniqueness for the complex pantograph initial-value problem**: for `‖p‖ ≤ 1`, a
complex-differentiable function `y : ℂ → ℂ` satisfies `deriv y z = y (p * z)` for all `z : ℂ`
and `y 0 = 1` if and only if `y = deformedExp p`. -/
theorem pantograph_ivp_complex_iff {p : ℂ} (hp : ‖p‖ ≤ 1) {y : ℂ → ℂ} :
    (Differentiable ℂ y ∧ (∀ z : ℂ, deriv y z = y (p * z)) ∧ y 0 = 1) ↔ y = deformedExp p := by
  refine ⟨fun ⟨hy, hderiv, hy0⟩ ↦ ?_, ?_⟩
  · let u : ℂ → ℂ := fun z ↦ y z - deformedExp p z
    have hu_diff : Differentiable ℂ u := hy.sub (differentiable_deformedExp hp)
    have hu_deriv : ∀ z : ℂ, deriv u z = u (p * z) := by
      intro z
      have hd := (hy z).hasDerivAt.sub (hasDerivAt_deformedExp hp z)
      rw [hderiv z] at hd
      exact hd.deriv
    have hu0 : u 0 = 0 := by simp [u, hy0]
    ext z
    exact sub_eq_zero.mp (eq_zero_of_pantograph_zero hp hu_diff hu_deriv hu0 z)
  · rintro rfl
    exact ⟨differentiable_deformedExp hp, deriv_deformedExp hp, deformedExp_zero_right p⟩

/-- **Global uniqueness for the real pantograph initial-value problem**: for `|p| ≤ 1`, a
real-differentiable function `y : ℝ → ℝ` satisfies `deriv y x = y (p * x)` for all `x : ℝ`
and `y 0 = 1` if and only if `y = realDeformedExp p`. -/
theorem pantograph_ivp_real_iff {p : ℝ} (hp : |p| ≤ 1) {y : ℝ → ℝ} :
    (Differentiable ℝ y ∧ (∀ x : ℝ, deriv y x = y (p * x)) ∧ y 0 = 1) ↔
      y = realDeformedExp p := by
  refine ⟨fun ⟨hy, hderiv, hy0⟩ ↦ ?_, ?_⟩
  · let u : ℝ → ℝ := fun x ↦ y x - realDeformedExp p x
    have hu_diff : Differentiable ℝ u := hy.sub (differentiable_realDeformedExp hp)
    have hu_deriv : ∀ x : ℝ, deriv u x = u (p * x) := by
      intro x
      have hd := (hy x).hasDerivAt.sub (hasDerivAt_realDeformedExp hp x)
      rw [hderiv x] at hd
      exact hd.deriv
    have hu0 : u 0 = 0 := by simp [u, hy0]
    have hp_norm : ‖p‖ ≤ 1 := by rwa [Real.norm_eq_abs]
    ext x
    exact sub_eq_zero.mp (eq_zero_of_pantograph_zero hp_norm hu_diff hu_deriv hu0 x)
  · rintro rfl
    exact ⟨differentiable_realDeformedExp hp, deriv_realDeformedExp hp,
      realDeformedExp_zero_right p⟩

/-- **Global uniqueness for the real autonomous linear initial-value problem**: for any `p : ℝ`,
a differentiable function `y : ℝ → ℝ` satisfies `deriv y x = p * y x` for all `x : ℝ` and
`y 0 = 1` if and only if `y = fun x ↦ Real.exp (p * x)`. -/
theorem autonomous_ivp_real_iff (p : ℝ) {y : ℝ → ℝ} :
    (Differentiable ℝ y ∧ (∀ x : ℝ, deriv y x = p * y x) ∧ y 0 = 1) ↔
      y = fun x ↦ Real.exp (p * x) := by
  refine ⟨fun ⟨hy, hderiv, hy0⟩ ↦ ?_, ?_⟩
  · let h : ℝ → ℝ := fun x ↦ y x * Real.exp (-(p * x))
    have hh_deriv : ∀ x : ℝ, HasDerivAt h 0 x := by
      intro x
      have hy_at : HasDerivAt y (p * y x) x := by
        rw [← hderiv x]
        exact (hy x).hasDerivAt
      have hexp_at : HasDerivAt (fun t : ℝ ↦ Real.exp (-(p * t)))
          (Real.exp (-(p * x)) * (-p)) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -(p * t)) (-p) x := by
          have h1 := ((hasDerivAt_id x).const_mul p).neg
          rw [mul_one] at h1
          exact h1
        exact HasDerivAt.comp x (Real.hasDerivAt_exp (-(p * x))) hlin
      have hmul := hy_at.mul hexp_at
      refine hmul.congr_deriv ?_
      ring
    have hh_diff : Differentiable ℝ h := fun x ↦ (hh_deriv x).differentiableAt
    have hh_const : ∀ x : ℝ, h x = 1 := by
      intro x
      have heq := is_const_of_deriv_eq_zero hh_diff (fun t ↦ (hh_deriv t).deriv) x 0
      simpa [h, hy0] using heq
    ext x
    have hx := hh_const x
    dsimp [h] at hx
    calc
      y x = y x * Real.exp (-(p * x)) * Real.exp (p * x) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (p * x) := by rw [hx, one_mul]
  · rintro rfl
    have hhd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (p * t)) (p * Real.exp (p * x)) x := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ ↦ p * t) p x := by
        have h1 := (hasDerivAt_id x).const_mul p
        rw [mul_one] at h1
        exact h1
      have hcomp := HasDerivAt.comp x (Real.hasDerivAt_exp (p * x)) hlin
      exact hcomp.congr_deriv (mul_comm _ _)
    exact ⟨fun x ↦ (hhd x).differentiableAt, fun x ↦ (hhd x).deriv, by simp⟩

/-- **Global uniqueness for the complex autonomous linear initial-value problem**: for any
`p : ℂ`, a complex-differentiable function `y : ℂ → ℂ` satisfies `deriv y z = p * y z` for all
`z : ℂ` and `y 0 = 1` if and only if `y = fun z ↦ Complex.exp (p * z)`. -/
theorem autonomous_ivp_complex_iff (p : ℂ) {y : ℂ → ℂ} :
    (Differentiable ℂ y ∧ (∀ z : ℂ, deriv y z = p * y z) ∧ y 0 = 1) ↔
      y = fun z ↦ Complex.exp (p * z) := by
  refine ⟨fun ⟨hy, hderiv, hy0⟩ ↦ ?_, ?_⟩
  · let h : ℂ → ℂ := fun z ↦ y z * Complex.exp (-(p * z))
    have hh_deriv : ∀ z : ℂ, HasDerivAt h 0 z := by
      intro z
      have hy_at : HasDerivAt y (p * y z) z := by
        rw [← hderiv z]
        exact (hy z).hasDerivAt
      have hexp_at : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(p * w)))
          (Complex.exp (-(p * z)) * (-p)) z := by
        have hlin : HasDerivAt (fun w : ℂ ↦ -(p * w)) (-p) z := by
          have h1 := ((hasDerivAt_id z).const_mul p).neg
          rw [mul_one] at h1
          exact h1
        exact HasDerivAt.comp z (Complex.hasDerivAt_exp (-(p * z))) hlin
      have hmul := hy_at.mul hexp_at
      refine hmul.congr_deriv ?_
      ring
    have hh_diff : Differentiable ℂ h := fun z ↦ (hh_deriv z).differentiableAt
    have hh_const : ∀ z : ℂ, h z = 1 := by
      intro z
      have heq := is_const_of_deriv_eq_zero hh_diff (fun w ↦ (hh_deriv w).deriv) z 0
      simpa [h, hy0] using heq
    ext z
    have hz := hh_const z
    dsimp [h] at hz
    calc
      y z = y z * Complex.exp (-(p * z)) * Complex.exp (p * z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (p * z) := by rw [hz, one_mul]
  · rintro rfl
    have hhd : ∀ z : ℂ,
        HasDerivAt (fun w : ℂ ↦ Complex.exp (p * w)) (p * Complex.exp (p * z)) z := by
      intro z
      have hlin : HasDerivAt (fun w : ℂ ↦ p * w) p z := by
        have h1 := (hasDerivAt_id z).const_mul p
        rw [mul_one] at h1
        exact h1
      have hcomp := HasDerivAt.comp z (Complex.hasDerivAt_exp (p * z)) hlin
      exact hcomp.congr_deriv (mul_comm _ _)
    exact ⟨fun z ↦ (hhd z).differentiableAt, fun z ↦ (hhd z).deriv, by simp⟩

end PaperLib.Pantograph

namespace Pantograph

export PaperLib.Pantograph (pantograph_ivp_complex_iff pantograph_ivp_real_iff
  autonomous_ivp_real_iff autonomous_ivp_complex_iff)

end Pantograph
