module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity

import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Fully Nonlinear Parabolic Comparison Principles and Non-Vacuity Witnesses

Quantitative parabolic boundary excess estimate
(`sub_le_exp_mul_of_deriv_sub_le_parabolicBoundary`), fully nonlinear parabolic comparison
principle (`le_of_deriv_sub_nonlinear_le_parabolicBoundary`), and initial-boundary uniqueness
(`eqOn_of_deriv_sub_nonlinear_eq_parabolicBoundary`) under degenerate ellipticity and a one-sided
zeroth-order Lipschitz condition, together with nontrivial positive and negative witnesses for
`pucciAdmissibleSet`, `IsDegenerateEllipticOn`, `IsPucciUniformlyEllipticOn`,
`IsParabolicViscositySolutionOn`, and negative Pucci scaling.

## Main declarations

* `TauCeti.PDE.sub_le_exp_mul_of_deriv_sub_le_parabolicBoundary`: quantitative `exp (γ * t)`
  parabolic boundary excess bound under degenerate ellipticity and a one-sided zeroth-order
  Lipschitz bound.
* `TauCeti.PDE.le_of_deriv_sub_nonlinear_le_parabolicBoundary`: fully nonlinear parabolic
  comparison principle.
* `TauCeti.PDE.eqOn_of_deriv_sub_nonlinear_eq_parabolicBoundary`: uniqueness for the fully
  nonlinear parabolic initial-boundary value problem.
* `TauCeti.PDE.exists_mem_and_notMem_pucciAdmissibleSet`,
  `TauCeti.PDE.exists_isDegenerateEllipticOn_and_not_isDegenerateEllipticOn`,
  `TauCeti.PDE.exists_isPucciUniformlyEllipticOn_and_not_isPucciUniformlyEllipticOn`,
  `TauCeti.PDE.exists_isParabolicViscositySolutionOn_and_not_isParabolicViscositySolutionOn`,
  `TauCeti.PDE.pucciMax_smul_neg_one_ne_neg_mul_pucciMin`: nontrivial positive and negative
  witnesses.

## References

* Arunima Bhattacharya, Micah Warren, Daniel Weser, *A Liouville type theorem for ancient
  Lagrangian mean curvature flows*, arXiv:2407.12733 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Matrix Set
open scoped Gradient MatrixOrder

/-! ### Fully nonlinear parabolic comparison, excess growth, and uniqueness -/

section Comparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quantitative parabolic boundary excess bound for degenerate elliptic fully nonlinear operators:
if `K ⊆ EuclideanSpace ℝ ι` is compact, `F` is degenerate elliptic on `(0, T) ×ˢ interior K`
and satisfies the one-sided zeroth-order Lipschitz bound
`F t x r p M - F t x s p M ≤ γ * (r - s)` (`0 ≤ γ`, `s < r`, symmetric `M`), `u, v` are
continuous on `[0, T] ×ˢ K`, `C²` in space and differentiable in time on
`(0, T) ×ˢ interior K`, satisfy `∂ₜ u - F[u] ≤ ∂ₜ v - F[v]` on `(0, T) ×ˢ interior K`, and
`u - v ≤ M_bdry` (`0 ≤ M_bdry`) on `({0} ×ˢ K) ∪ ([0, T] ×ˢ frontier K)`, then
`u t x - v t x ≤ exp (γ * t) * M_bdry` for all `t ∈ [0, T]` and `x ∈ K`. -/
theorem sub_le_exp_mul_of_deriv_sub_le_parabolicBoundary
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {T : ℝ}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : IsDegenerateEllipticOn (Ioo 0 T ×ˢ interior K) F) {γ : ℝ} (hγ : 0 ≤ γ)
    (hlip : ∀ ⦃t x⦄, (t, x) ∈ Ioo 0 T ×ˢ interior K → ∀ ⦃r s : ℝ⦄, s < r →
      ∀ (p : EuclideanSpace ℝ ι) ⦃M : Matrix ι ι ℝ⦄, M.IsSymm →
        F t x r p M - F t x s p M ≤ γ * (r - s))
    {u v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → DifferentiableAt ℝ (u · x) t)
    (hv_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → DifferentiableAt ℝ (v · x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (u · x) t - F t x (u t x) (∇ (u t) x) (spatialHessianMatrix u t x) ≤
        deriv (v · x) t - F t x (v t x) (∇ (v t) x) (spatialHessianMatrix v t x))
    {M_bdry : ℝ} (hM_bdry : 0 ≤ M_bdry) (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x - v 0 x ≤ M_bdry)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x - v t x ≤ M_bdry) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x - v t x ≤ Real.exp (γ * t) * M_bdry := by
  rw [isDegenerateEllipticOn_iff] at hF
  intro t ht x hx
  set w : ℝ → EuclideanSpace ℝ ι → ℝ := fun s y ↦ Real.exp (-γ * s) * (u s y - v s y)
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ K) := by
    have hexp : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.exp (-γ * p.1))
        (Icc 0 T ×ˢ K) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    exact hexp.mul (hu_cont.sub hv_cont)
  have hw_diff : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ⦃y⦄, y ∈ interior K →
      DifferentiableAt ℝ (fun τ ↦ w τ y) s := fun s hs y hy ↦
    ((differentiableAt_id.const_mul (-γ)).exp).mul ((hu_diff hs hy).sub (hv_diff hs hy))
  have hw_le : w t x ≤ M_bdry := by
    refine TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary hK hw_cont hw_diff
      (fun t₀ ht₀ x₀ hx₀ hloc hgt ↦ ?_) (fun y hy ↦ ?_) (fun s hs y hy ↦ ?_) ht hx
    · have hexp_pos : 0 < Real.exp (-γ * t₀) := Real.exp_pos _
      have hloc_uv : IsLocalMax (fun y ↦ u t₀ y - v t₀ y) x₀ :=
        Filter.Eventually.mono hloc fun y hy ↦ le_of_mul_le_mul_left hy hexp_pos
      have huc := hu_cd ht₀ hx₀
      have hvc := hv_cd ht₀ hx₀
      obtain ⟨hgrad, hhess⟩ :=
        grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub huc hvc hloc_uv
      have huv_pos : v t₀ x₀ < u t₀ x₀ := by
        have hpos : 0 < Real.exp (-γ * t₀) * (u t₀ x₀ - v t₀ x₀) := hM_bdry.trans_lt hgt
        have hsub_pos : 0 < u t₀ x₀ - v t₀ x₀ := pos_of_mul_pos_right hpos hexp_pos.le
        linarith
      have hMu_symm := spatialHessianMatrix_isSymm huc
      have hMv_symm := spatialHessianMatrix_isSymm hvc
      have hell := hF ⟨ht₀, hx₀⟩ (u t₀ x₀) (∇ (v t₀) x₀) hMu_symm hMv_symm hhess
      have hlip0 := hlip ⟨ht₀, hx₀⟩ huv_pos (∇ (v t₀) x₀) hMv_symm
      have hpde0 := hpde ht₀ hx₀
      rw [hgrad] at hpde0
      have hdt_le : deriv (fun s ↦ u s x₀) t₀ - deriv (fun s ↦ v s x₀) t₀ ≤
          γ * (u t₀ x₀ - v t₀ x₀) := by linarith
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (-γ * s))
          (-γ * Real.exp (-γ * t₀)) t₀ := by
        simpa [mul_comm] using ((hasDerivAt_id t₀).const_mul (-γ)).exp
      have hd_uv : HasDerivAt (fun s ↦ u s x₀ - v s x₀)
          (deriv (fun s ↦ u s x₀) t₀ - deriv (fun s ↦ v s x₀) t₀) t₀ :=
        (hu_diff ht₀ hx₀).hasDerivAt.sub (hv_diff ht₀ hx₀).hasDerivAt
      have hd_w : deriv (fun s ↦ w s x₀) t₀ =
          Real.exp (-γ * t₀) *
            (deriv (fun s ↦ u s x₀) t₀ - deriv (fun s ↦ v s x₀) t₀ -
              γ * (u t₀ x₀ - v t₀ x₀)) := by
        have hw_deriv := (hd_exp.mul hd_uv).deriv
        simp only [w]
        rw [show (fun s ↦ Real.exp (-γ * s) * (u s x₀ - v s x₀)) =
          (fun s ↦ Real.exp (-γ * s)) * fun s ↦ u s x₀ - v s x₀ from rfl, hw_deriv]
        ring
      rw [hd_w]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
    · simpa [w] using hinit hy
    · have hexp_le : Real.exp (-γ * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hs.1]
      have hexp_nonneg : 0 ≤ Real.exp (-γ * s) := (Real.exp_pos _).le
      calc w s y = Real.exp (-γ * s) * (u s y - v s y) := rfl
        _ ≤ Real.exp (-γ * s) * M_bdry := mul_le_mul_of_nonneg_left (hlat hs hy) hexp_nonneg
        _ ≤ 1 * M_bdry := mul_le_mul_of_nonneg_right hexp_le hM_bdry
        _ = M_bdry := one_mul _
  have hexp_pos : 0 < Real.exp (γ * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hw_le hexp_pos.le
  calc u t x - v t x
      = Real.exp (γ * t) * (Real.exp (-γ * t) * (u t x - v t x)) := by
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : γ * t + -γ * t = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
    _ ≤ Real.exp (γ * t) * M_bdry := hmul

/-- Fully nonlinear parabolic comparison principle: under the hypotheses of
`TauCeti.PDE.sub_le_exp_mul_of_deriv_sub_le_parabolicBoundary`, if `u ≤ v` on
`({0} ×ˢ K) ∪ ([0, T] ×ˢ frontier K)`, then `u t x ≤ v t x` for all `t ∈ [0, T]` and `x ∈ K`. -/
theorem le_of_deriv_sub_nonlinear_le_parabolicBoundary
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {T : ℝ}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : IsDegenerateEllipticOn (Ioo 0 T ×ˢ interior K) F) {γ : ℝ} (hγ : 0 ≤ γ)
    (hlip : ∀ ⦃t x⦄, (t, x) ∈ Ioo 0 T ×ˢ interior K → ∀ ⦃r s : ℝ⦄, s < r →
      ∀ (p : EuclideanSpace ℝ ι) ⦃M : Matrix ι ι ℝ⦄, M.IsSymm →
        F t x r p M - F t x s p M ≤ γ * (r - s))
    {u v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → DifferentiableAt ℝ (u · x) t)
    (hv_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → DifferentiableAt ℝ (v · x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (u · x) t - F t x (u t x) (∇ (u t) x) (spatialHessianMatrix u t x) ≤
        deriv (v · x) t - F t x (v t x) (∇ (v t) x) (spatialHessianMatrix v t x))
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ v 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ v t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ v t x := by
  intro t ht x hx
  have h := sub_le_exp_mul_of_deriv_sub_le_parabolicBoundary hK hF hγ hlip hu_cont hv_cont
    hu_cd hv_cd hu_diff hv_diff hpde (M_bdry := 0) le_rfl
    (fun y hy ↦ sub_nonpos.mpr (hinit hy)) (fun s hs y hy ↦ sub_nonpos.mpr (hlat hs hy)) ht hx
  rw [mul_zero] at h
  exact sub_nonpos.mp h

/-- Uniqueness for the fully nonlinear parabolic initial-boundary value problem: under degenerate
ellipticity and the one-sided zeroth-order Lipschitz condition, two solutions agreeing on
`({0} ×ˢ K) ∪ ([0, T] ×ˢ frontier K)` agree everywhere on `[0, T] ×ˢ K`. -/
theorem eqOn_of_deriv_sub_nonlinear_eq_parabolicBoundary
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {T : ℝ}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : IsDegenerateEllipticOn (Ioo 0 T ×ˢ interior K) F) {γ : ℝ} (hγ : 0 ≤ γ)
    (hlip : ∀ ⦃t x⦄, (t, x) ∈ Ioo 0 T ×ˢ interior K → ∀ ⦃r s : ℝ⦄, s < r →
      ∀ (p : EuclideanSpace ℝ ι) ⦃M : Matrix ι ι ℝ⦄, M.IsSymm →
        F t x r p M - F t x s p M ≤ γ * (r - s))
    {u v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → DifferentiableAt ℝ (u · x) t)
    (hv_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → DifferentiableAt ℝ (v · x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (u · x) t - F t x (u t x) (∇ (u t) x) (spatialHessianMatrix u t x) =
        deriv (v · x) t - F t x (v t x) (∇ (v t) x) (spatialHessianMatrix v t x))
    (hinit : EqOn (u 0) (v 0) K)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → EqOn (u t) (v t) (frontier K)) :
    EqOn (Function.uncurry u) (Function.uncurry v) (Icc 0 T ×ˢ K) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  apply le_antisymm
  · exact le_of_deriv_sub_nonlinear_le_parabolicBoundary hK hF hγ hlip hu_cont hv_cont hu_cd hv_cd
      hu_diff hv_diff (fun s hs y hy ↦ (hpde hs hy).le) (fun y hy ↦ (hinit hy).le)
      (fun s hs y hy ↦ (hlat hs hy).le) ht hx
  · exact le_of_deriv_sub_nonlinear_le_parabolicBoundary hK hF hγ hlip hv_cont hu_cont hv_cd hu_cd
      hv_diff hu_diff (fun s hs y hy ↦ (hpde hs hy).ge) (fun y hy ↦ (hinit hy).ge)
      (fun s hs y hy ↦ (hlat hs hy).ge) ht hx

end Comparison

/-! ### Nontrivial positive and negative witnesses -/

section GeneralWitnesses

/-- Nontrivial positive and negative witnesses for `TauCeti.PDE.pucciAdmissibleSet`: on any
nonempty index type `ι` with decidable equality (so `Matrix ι ι ℝ` is nontrivial),
`1 ∈ pucciAdmissibleSet ι 1 2` while `0 ∉ pucciAdmissibleSet ι 1 2`. -/
theorem exists_mem_and_notMem_pucciAdmissibleSet {ι : Type*} [DecidableEq ι] [Nonempty ι] :
    (∃ A : Matrix ι ι ℝ, A ∈ pucciAdmissibleSet ι 1 2) ∧
      ∃ B : Matrix ι ι ℝ, B ∉ pucciAdmissibleSet ι 1 2 := by
  refine ⟨⟨1, ?_⟩, ⟨0, fun hmem ↦ ?_⟩⟩
  · have h := smul_one_mem_pucciAdmissibleSet (ι := ι) (lam := 1) (Lam := 2) (c := 1)
      le_rfl (by norm_num)
    rwa [one_smul] at h
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hlo := (mem_pucciAdmissibleSet_iff.mp hmem).2.1
    rw [Matrix.le_iff, zero_sub, one_smul] at hlo
    have hd : 0 ≤ (-1 : Matrix ι ι ℝ) i i := hlo.diag_nonneg (i := i)
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at hd
    norm_num at hd

/-- Nontrivial positive and negative witnesses for `TauCeti.PDE.IsDegenerateEllipticOn`: on any
nonempty index type `ι` with a chosen coordinate `i₀ : ι`, `(t, x, r, p, M) ↦ M i₀ i₀` is
degenerate elliptic on `Set.univ` while `(t, x, r, p, M) ↦ -M i₀ i₀` is not. -/
theorem exists_isDegenerateEllipticOn_and_not_isDegenerateEllipticOn
    {ι : Type*} [Nonempty ι] :
    (∃ F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
          Matrix ι ι ℝ → ℝ,
        IsDegenerateEllipticOn univ F) ∧
      ∃ G : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
          Matrix ι ι ℝ → ℝ,
        ¬IsDegenerateEllipticOn univ G := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨fun _ _ _ _ M ↦ M i₀ i₀, ?_⟩, ⟨fun _ _ _ _ M ↦ -M i₀ i₀, fun h ↦ ?_⟩⟩
  · rw [isDegenerateEllipticOn_iff]
    intro _ _ _ _ _ M N _ _ hle
    have hd := (Matrix.le_iff.mp hle).diag_nonneg (i := i₀)
    have hd' : 0 ≤ N i₀ i₀ - M i₀ i₀ := hd
    linarith
  · rw [isDegenerateEllipticOn_iff] at h
    have h01 : (0 : Matrix ι ι ℝ) ≤ 1 := by rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one
    have hle : -(0 : Matrix ι ι ℝ) i₀ i₀ ≤ -(1 : Matrix ι ι ℝ) i₀ i₀ :=
      h (mem_univ (0, 0)) 0 0 isSymm_zero isSymm_one h01
    rw [Matrix.zero_apply, Matrix.one_apply_eq] at hle
    norm_num at hle

end GeneralWitnesses

section Witnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Nontrivial positive and negative witnesses for `TauCeti.PDE.IsPucciUniformlyEllipticOn`: on any
nonempty finite index type `ι`, `pucciMax 1 2` is `(1, 2)`-uniformly elliptic on `Set.univ` while
the zero operator `(t, x, r, p, M) ↦ 0` is not. -/
theorem exists_isPucciUniformlyEllipticOn_and_not_isPucciUniformlyEllipticOn :
    (∃ F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
          Matrix ι ι ℝ → ℝ,
        IsPucciUniformlyEllipticOn univ F 1 2) ∧
      ∃ G : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
          Matrix ι ι ℝ → ℝ,
        ¬IsPucciUniformlyEllipticOn univ G 1 2 := by
  refine ⟨⟨fun _ _ _ _ M ↦ pucciMax 1 2 M,
      isPucciUniformlyEllipticOn_pucciMax (ι := ι) zero_lt_one (by norm_num)⟩,
    ⟨fun _ _ _ _ _ ↦ 0, fun h ↦ ?_⟩⟩
  obtain ⟨_, _, hbounds⟩ := isPucciUniformlyEllipticOn_iff.mp h
  have hle := (hbounds (mem_univ (0, 0)) 0 0 isSymm_one isSymm_zero).1
  have h01 : (0 : Matrix ι ι ℝ) ≤ 1 - 0 := by
    rw [sub_zero, Matrix.le_iff, sub_zero]; exact PosSemidef.one
  have hmin := (mul_trace_le_pucciMin_and_nonneg_of_nonneg (lam := 1) (Lam := 2)
    zero_le_one (by norm_num) h01).1
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp only [sub_zero, trace_one, one_mul] at hle hmin
  linarith

/-- Nontrivial positive and negative witnesses for `TauCeti.PDE.IsParabolicViscositySolutionOn`
for the Pucci parabolic equation `∂ₜ u - pucciMax 1 2 (D²ₓ u) = 0` on
`ℝ ×ˢ EuclideanSpace ℝ ι`: on any nonempty finite index type `ι`, the linear spatial profile
`u(t, x) = ⟪e_{i₀}, x⟫` is a viscosity solution non-vanishing at `t = 0`, whereas `v(t, x) = t` is
not a viscosity solution. -/
theorem exists_isParabolicViscositySolutionOn_and_not_isParabolicViscositySolutionOn :
    let F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
        Matrix ι ι ℝ → ℝ :=
      fun _ _ _ _ M ↦ pucciMax 1 2 M
    (∃ u : ℝ → EuclideanSpace ℝ ι → ℝ,
        (∃ x : EuclideanSpace ℝ ι, u 0 x ≠ 0) ∧
          IsParabolicViscositySolutionOn univ univ F u) ∧
      ∃ v : ℝ → EuclideanSpace ℝ ι → ℝ,
        ¬IsParabolicViscositySolutionOn univ univ F v := by
  intro F
  have hF : IsDegenerateEllipticOn (univ ×ˢ (univ : Set (EuclideanSpace ℝ ι))) F :=
    ((isPucciUniformlyEllipticOn_pucciMax (ι := ι) (lam := 1) (Lam := 2)
      zero_lt_one (by norm_num)).isDegenerateEllipticOn).mono (subset_univ _)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))
  refine ⟨⟨fun _ x ↦ L x, ⟨EuclideanSpace.single i₀ 1, ?_⟩, ?_⟩,
    ⟨fun t _ ↦ t, fun hsol ↦ ?_⟩⟩
  · simp [L]
  · rw [isParabolicViscositySolutionOn_iff_classical isOpen_univ isOpen_univ hF
      (fun _ _ x₀ _ ↦ differentiableAt_const (L x₀)) (fun _ _ _ _ ↦ L.contDiff.contDiffAt)]
    intro t₀ _ x₀ _
    have hu_hess : spatialHessianMatrix (fun _ x ↦ L x) t₀ x₀ = 0 := by
      ext i j
      have hf1 : fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ L x) = fun _ ↦ L :=
        funext fun _ ↦ L.fderiv
      simp [spatialHessianMatrix_apply, hf1, fderiv_const_apply]
    simp [F, hu_hess]
  · have hclass := (isParabolicViscositySolutionOn_iff_classical isOpen_univ isOpen_univ hF
      (fun _ _ _ _ ↦ differentiableAt_id) (fun _ _ _ _ ↦ contDiffAt_const)).mp hsol
      0 (mem_univ 0) 0 (mem_univ 0)
    have hdt : deriv (fun s : ℝ ↦ s) 0 = 1 := deriv_id 0
    have hv_hess : spatialHessianMatrix (fun t (_ : EuclideanSpace ℝ ι) ↦ t) 0 0 = 0 := by
      ext i j
      have hf1 : fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) = 0 :=
        funext fun _ ↦ fderiv_const_apply 0
      simp [spatialHessianMatrix_apply, hf1]
    have h1 : deriv (fun s : ℝ ↦ s) 0 =
        pucciMax 1 2 (spatialHessianMatrix (fun t (_ : EuclideanSpace ℝ ι) ↦ t) 0 0) := hclass
    rw [hdt, hv_hess, pucciMax_zero] at h1
    norm_num at h1

/-- Negative-scaling sign distinction for Pucci operators on any nonempty finite index type `ι`:
at `c = -1`, `M = 1`, `λ = Λ = 1`, `pucciMax 1 1 (c • M) = c * pucciMin 1 1 M = -card ι` differs
strictly from `(-c) * pucciMin 1 1 M = card ι`. -/
theorem pucciMax_smul_neg_one_ne_neg_mul_pucciMin :
    let c : ℝ := -1
    let M : Matrix ι ι ℝ := 1
    (1 : ℝ) ≤ 1 ∧ c ≤ 0 ∧ pucciMax 1 1 (c • M) ≠ (-c) * pucciMin 1 1 M := by
  refine ⟨le_rfl, by norm_num, ?_⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [pucciMax_same_eq_mul_trace, pucciMin_same_eq_mul_trace, trace_smul, trace_one, smul_eq_mul]
  intro h
  linarith

end Witnesses

end TauCeti.PDE
