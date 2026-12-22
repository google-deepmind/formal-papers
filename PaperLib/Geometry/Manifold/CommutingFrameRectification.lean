module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket

import PaperLib.Geometry.Manifold.CommutingFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Commuting Frame Rectification Theorem

Specializes the general commuting-frame straightening theory in
`PaperLib.Geometry.Manifold.CommutingFrame` to smooth (`C^∞`) vector-field frames on open subsets
of finite-dimensional coordinate spaces `ι → ℝ`, together with the constant-frame specialization
and sharp counterexamples when commutativity or linear independence is dropped.

## Main declarations

- `VectorField.exists_commutingFrameRectification`: the Commuting Frame Rectification Theorem
  (simultaneous flow-box theorem for commuting smooth frames on `ι → ℝ`).
- `VectorField.exists_commutingFrameRectification_const`: specialization to constant linearly
  independent frames on `ι → ℝ`.
- `VectorField.noncommutingFrame`: planar non-commuting smooth frame on `Fin 2 → ℝ`.
- `VectorField.not_exists_commutingFrameRectification_noncommuting`: counterexample showing that
  pairwise commutativity cannot be omitted.
- `VectorField.not_exists_commutingFrameRectification_dependent`: counterexample showing that
  pointwise linear independence cannot be omitted.

## References

- John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  vol. 218, Springer, 2012, Theorem 9.46, doi:10.1007/978-1-4419-9982-5.
- Frank W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics, vol. 94, Springer, 1983, doi:10.1007/978-1-4757-1799-0.
* Xu Haotian, Xinquan Shao, Liu Shuai, *Simple Verification and Implementation of Observer Error
  Dynamics Linearization: A Pascal's Triangle--Hessian Matrix Criterion*, arXiv:2608.18804
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace VectorField

universe u

/-- **Commuting Frame Rectification Theorem** (Frobenius simultaneous flow-box theorem).
Given an open subset `U` of `ι → ℝ`, a point `x₀ ∈ U`, and a family `τ` of smooth vector fields
on `U` that are pointwise linearly independent on `U` and commute pairwise under the Lie bracket
`VectorField.lieBracket ℝ (τ i) (τ j)` on `U`, there exists a smooth local diffeomorphism
`φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)` around `x₀` inside `U` rectifying every `τ i` to the
`i`-th standard coordinate vector field `Pi.single i 1`. -/
theorem exists_commutingFrameRectification
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    {τ : ι → (ι → ℝ) → (ι → ℝ)}
    (hτ_smooth : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (τ i) U)
    (hτ_indep : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ τ i x))
    (hτ_comm : ∀ i j, ∀ x ∈ U, VectorField.lieBracket ℝ (τ i) (τ j) x = 0) :
    ∃ φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ),
      x₀ ∈ φ.source ∧
      φ.source ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm φ.target ∧
      ∀ i, ∀ x ∈ φ.source, fderiv ℝ φ x (τ i x) = Pi.single i 1 := by
  obtain ⟨φ, hx₀_φ, -, hφ_sub, hφ_on, hφ_symm_on, hφ_deriv, -⟩ :=
    Manifold.exists_openPartialHomeomorph_fderiv_basis_of_mlieBracket_eq_zero
      (m := (⊤ : ℕ∞)) le_top (Pi.basisFun ℝ ι) hτ_smooth (hU.mem_nhds hx₀) (hτ_indep x₀ hx₀)
      (fun i j ↦ Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx ↦ by
        rw [congrFun (VectorField.mlieBracket_eq_lieBracket
          (𝕜 := ℝ) (F := ι → ℝ) (V := τ i) (W := τ j)) x]
        exact hτ_comm i j x hx)
  exact ⟨φ, hx₀_φ, hφ_sub.trans interior_subset, hφ_on, hφ_symm_on,
    fun i x hx ↦ (hφ_deriv x hx i).trans (Pi.basisFun_apply ℝ ι i)⟩

/-- Local rectification for a constant linearly independent frame `v : ι → (ι → ℝ)` on an open
neighborhood `U` of `x₀`. -/
theorem exists_commutingFrameRectification_const
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    {v : ι → (ι → ℝ)} (hv : LinearIndependent ℝ v) :
    ∃ φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ),
      x₀ ∈ φ.source ∧
      φ.source ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm φ.target ∧
      ∀ i, ∀ x ∈ φ.source, fderiv ℝ φ x (v i) = Pi.single i 1 :=
  exists_commutingFrameRectification hU hx₀ (fun _ ↦ contDiffOn_const) (fun _ _ ↦ hv)
    (fun _ _ _ _ ↦ by simp [VectorField.lieBracket_eq])

/-- Smooth linearly independent non-commuting frame on `ℝ²`:
`τ₀(x) = (1, 0)` and `τ₁(x) = (x₀, 1)`. -/
noncomputable def noncommutingFrame : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0, _ => ![1, 0]
  | 1, x => ![x 0, 1]

@[simp]
theorem noncommutingFrame_zero (x : Fin 2 → ℝ) :
    noncommutingFrame 0 x = ![1, 0] := by
  unfold noncommutingFrame
  rfl

@[simp]
theorem noncommutingFrame_one (x : Fin 2 → ℝ) :
    noncommutingFrame 1 x = ![x 0, 1] := by
  unfold noncommutingFrame
  rfl

/-- Sharpness counterexample: pairwise commutativity cannot be dropped from
`exists_commutingFrameRectification`. On `ℝ²`, the smooth linearly independent frame
`τ₀(x) = (1, 0)`, `τ₁(x) = (x₀, 1)` satisfies `[τ₀, τ₁] = (1, 0) ≠ 0`, and admits no local
rectifying diffeomorphism around the origin. -/
theorem not_exists_commutingFrameRectification_noncommuting :
    ¬ ∃ φ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ),
      (0 : Fin 2 → ℝ) ∈ φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source ∧
      ∀ i, ∀ x ∈ φ.source, fderiv ℝ φ x (noncommutingFrame i x) = Pi.single i 1 := by
  rintro ⟨φ, h0, hφ_smooth, hrect⟩
  have hinv : ∀ y ∈ φ.source, (fderiv ℝ φ y).IsInvertible := by
    intro y hy
    let L := fderiv ℝ φ y
    have hL0 : L ![1, 0] = ![1, 0] := by
      have h := hrect 0 y hy
      rw [noncommutingFrame_zero] at h
      refine h.trans ?_
      ext i; fin_cases i <;> simp
    have hL1 : L ![y 0, 1] = ![0, 1] := by
      have h := hrect 1 y hy
      rw [noncommutingFrame_one] at h
      refine h.trans ?_
      ext i; fin_cases i <;> simp
    let R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight (![1, 0]) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (![y 0, 1])
    have hLR : Function.RightInverse R L := fun v ↦ by
      change L (v 0 • ![1, 0] + v 1 • ![y 0, 1]) = v
      rw [map_add, map_smul, map_smul, hL0, hL1]
      ext i; fin_cases i <;> simp
    have hRL : Function.LeftInverse R L := fun v ↦ by
      have hv : v = (v 0 - v 1 * y 0) • ![1, 0] + v 1 • ![y 0, 1] := by
        ext i; fin_cases i <;> simp
      have hLv : L v = (v 0 - v 1 * y 0) • ![1, 0] + v 1 • ![0, 1] := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul, hL0, hL1]
      change (L v 0) • ![1, 0] + (L v 1) • ![y 0, 1] = v
      rw [hLv]
      ext i; fin_cases i <;> simp
    exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap L R
      (ContinuousLinearMap.ext hLR) (ContinuousLinearMap.ext hRL), rfl⟩
  have hbr :
      VectorField.mlieBracket (modelWithCornersSelf ℝ (Fin 2 → ℝ))
        (noncommutingFrame 0) (noncommutingFrame 1) 0 = 0 :=
    Manifold.mlieBracket_eq_zero_of_openPartialHomeomorph_fderiv_eq_const
      (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp) hφ_smooth hinv (hrect 0) (hrect 1) h0
  rw [congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := Fin 2 → ℝ)
    (V := noncommutingFrame 0) (W := noncommutingFrame 1)) 0,
    VectorField.lieBracket_eq] at hbr
  change fderiv ℝ (noncommutingFrame 1) 0 (noncommutingFrame 0 0) -
    fderiv ℝ (noncommutingFrame 0) 0 (noncommutingFrame 1 0) = (0 : Fin 2 → ℝ) at hbr
  have h0_eq : noncommutingFrame 0 = fun _ : Fin 2 → ℝ ↦ (![1, 0] : Fin 2 → ℝ) :=
    funext noncommutingFrame_zero
  have h1_eq : noncommutingFrame 1 =
      fun x : Fin 2 → ℝ ↦ x 0 • (![1, 0] : Fin 2 → ℝ) + ![0, 1] := by
    ext x i; fin_cases i <;> simp [noncommutingFrame_one]
  have hd1 : HasFDerivAt (noncommutingFrame 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight ![1, 0]) 0 := by
    rw [h1_eq]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.smul_const
      (![1, 0] : Fin 2 → ℝ)).add_const (![0, 1] : Fin 2 → ℝ)
  rw [hd1.fderiv, h0_eq, (hasFDerivAt_const (![1, 0] : Fin 2 → ℝ) 0).fderiv] at hbr
  have h00 := congrFun hbr 0
  simp at h00

/-- Sharpness counterexample: pointwise linear independence cannot be dropped from
`exists_commutingFrameRectification`. Two identical constant vector fields on `ℝ²` commute
everywhere, yet cannot be rectified simultaneously to distinct coordinate basis vectors. -/
theorem not_exists_commutingFrameRectification_dependent :
    ¬ ∃ φ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ),
      (0 : Fin 2 → ℝ) ∈ φ.source ∧
      ∀ i : Fin 2, ∀ x ∈ φ.source, fderiv ℝ φ x (![1, 0]) = Pi.single i 1 := by
  rintro ⟨φ, h0, hrect⟩
  have h1 := hrect 0 0 h0
  have h2 := hrect 1 0 h0
  have h12 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) = Pi.single 1 1 := h1.symm.trans h2
  have heval := congrFun h12 0
  simp at heval

end VectorField
