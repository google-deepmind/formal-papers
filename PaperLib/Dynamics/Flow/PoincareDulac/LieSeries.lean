module

public import PaperLib.Dynamics.Flow.PoincareDulac.FormalVectorField
public import PaperLib.RingTheory.MvPowerSeries.JetGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.Derivation.Basic

/-!
# Pullback, Formal Exponential Flows, and the Lie Series Theorem

Building on `PaperLib.Dynamics.Flow.PoincareDulac.FormalVectorField`, this module develops the
formal Jacobian calculus, pullback of formal vector fields along coordinate automorphisms, formal
exponential flows of vector fields vanishing to order at least `2`, the algebraic Hadamard
conjugation identity, and the formal Lie series theorem.

## Main declarations

- `PaperLib.Dynamics.FormalVectorField.jacobianMatrix`,
  `PaperLib.Dynamics.FormalVectorField.jacobianMatrix_substComp`,
  `PaperLib.Dynamics.FormalVectorField.isUnit_det_jacobianMatrix`,
  `PaperLib.Dynamics.FormalVectorField.jacobianMatrix_inv`: formal Jacobian matrix `Dφ`, the
  multivariate matrix chain rule, unconditional invertibility over `MvPowerSeries.CoordAuto`, and
  the inverse Jacobian formula `(Dφ)⁻¹ = (D(φ⁻¹)) ∘ φ`.
- `PaperLib.Dynamics.FormalVectorField.pullback`,
  `PaperLib.Dynamics.FormalVectorField.toDerivation_pullback`,
  `PaperLib.Dynamics.FormalVectorField.pullback_mul`,
  `PaperLib.Dynamics.FormalVectorField.pullback_lie`,
  `PaperLib.Dynamics.FormalVectorField.pullback_mem_vanishingSubmodule`,
  `PaperLib.Dynamics.FormalVectorField.pullback_sub_pullback_mem_vanishingSubmodule`: pullback
  `φ^* f = (Dφ)⁻¹ (f ∘ φ)`, derivation conjugation `D_{φ^* f} = Φ_φ ∘ D_f ∘ Φ_φ⁻¹`,
  contravariant functoriality and Lie-algebra automorphism laws, and vanishing-order preservation
  and perturbation bounds.
- `PaperLib.Dynamics.FormalVectorField.expDeriv`,
  `PaperLib.Dynamics.FormalVectorField.expFlow`,
  `PaperLib.Dynamics.FormalVectorField.substAlgEquiv_expFlow`,
  `PaperLib.Dynamics.FormalVectorField.expFlow_inv`,
  `PaperLib.Dynamics.FormalVectorField.expFlow_mem_congruenceSubgroup_one`: the formal exponential
  algebra automorphism `exp(D_b)` and time-`1` flow `exp(b)` for `b ∈ F^2` over a commutative
  `ℚ`-algebra `R`.
- `PaperLib.Dynamics.FormalVectorField.expAd`,
  `PaperLib.Dynamics.FormalVectorField.hadamard_ring`,
  `PaperLib.Dynamics.FormalVectorField.hadamard_derivation`,
  `PaperLib.Dynamics.FormalVectorField.pullback_expFlow_eq_expAd`: finite algebraic Hadamard
  conjugation and the formal Lie series theorem `exp(b)^* f = ∑_{k ≥ 0} (1/k!) (ad b)^k(f)`,
  together with leading-order truncation bounds and `Fin 2` sharpness witnesses over `ℚ`.

## References

- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
  Grundlehren der mathematischen Wissenschaften 250, Springer (1988),
  DOI `10.1007/978-1-4612-1037-5`.
- S.-N. Chow, C. Li, and D. Wang, *Normal Forms and Bifurcation of Planar Vector Fields*,
  Cambridge University Press (1994), DOI `10.1017/cbo9780511665639`.
- N. T. Zung, *Convergence versus integrability in Poincaré–Dulac normal form*,
  Math. Res. Lett. (2002), DOI `10.4310/mrl.2002.v9.n2.a8`.
* Tatjana Petek, Valery G. Romanovski, *Computation of Normal Forms for Systems with Many
  Parameters*, arXiv:2305.01739 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Dynamics

namespace FormalVectorField

/-! ### 1. Formal Jacobian matrix, chain rule, and pullback -/

section Helpers

private lemma le_order_sum_finset {σ R ι : Type*} [CommRing R] (s : Finset ι)
    (g : ι → MvPowerSeries σ R) {m : ℕ∞} (hg : ∀ i ∈ s, m ≤ (g i).order) :
    m ≤ (∑ i ∈ s, g i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MvPowerSeries.le_order_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma le_order_subst_of_constantCoeff_zero {σ τ R : Type*} [CommRing R] [Finite σ]
    {g : MvPowerSeries σ R} {p : ℕ} (hg : (p : ℕ∞) ≤ g.order)
    {a : σ → MvPowerSeries τ R} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) :
    (p : ℕ∞) ≤ (MvPowerSeries.subst a g).order := by
  have has := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
  rw [MvPowerSeries.coeff_subst has]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  by_cases hep : e.degree < p
  · rw [MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hep).trans_le hg), zero_smul]
  · rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le
      (Nat.cast_lt.mpr (by omega : d.degree < e.degree))
      (MvPowerSeries.degree_le_order_prod_pow ha e)), smul_zero]

private lemma sum_range_product_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → ℕ → M) (hf : ∀ p q : ℕ, N < p + q → f p q = 0) :
    ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), f p q =
      ∑ m ∈ Finset.range (N + 1), ∑ pq ∈ Finset.antidiagonal m, f pq.1 pq.2 := by
  classical
  let S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  rw [← Finset.sum_product']
  change ∑ x ∈ S, f x.1 x.2 = _
  have hfilter : ∑ x ∈ S, f x.1 x.2 = ∑ x ∈ S with x.1 + x.2 ≤ N, f x.1 x.2 := by
    have h0 : ∑ x ∈ S with ¬ x.1 + x.2 ≤ N, f x.1 x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hf x.1 x.2 (not_le.mp (Finset.mem_filter.mp hx).2)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ x.1 + x.2 ≤ N), h0, add_zero]
  rw [hfilter]; symm; rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ x.2) (fun pq ↦ ⟨pq.1 + pq.2, pq⟩)
    (fun x hm ↦ ?_) (fun pq hm ↦ ?_) (fun x hm ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hm
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2, rfl⟩
  · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hm
    exact Sigma.ext hm.2 (heq_of_eq rfl)

end Helpers

section JacobianMatrix

variable {σ τ υ R : Type*} [CommRing R]

/-- The formal Jacobian matrix `D f` of a power series family `f : σ → MvPowerSeries τ R`,
with `(i, j)`-entry `∂_j f_i`. -/
def jacobianMatrix (f : σ → MvPowerSeries τ R) : Matrix σ τ (MvPowerSeries τ R) :=
  Matrix.of fun i j ↦ MvPowerSeries.pderiv j (f i)

theorem jacobianMatrix_def (f : σ → MvPowerSeries τ R) :
    jacobianMatrix f = Matrix.of fun i j ↦ MvPowerSeries.pderiv j (f i) := by rfl

@[simp, grind =]
theorem jacobianMatrix_apply (f : σ → MvPowerSeries τ R) (i : σ) (j : τ) :
    jacobianMatrix f i j = MvPowerSeries.pderiv j (f i) := by rfl

/-- The formal Jacobian matrix of `MvPowerSeries.X` is `1`. -/
@[simp]
theorem jacobianMatrix_X [DecidableEq σ] :
    jacobianMatrix (MvPowerSeries.X : σ → MvPowerSeries σ R) = 1 :=
  Matrix.ext fun i j ↦ by
    rw [jacobianMatrix_apply, MvPowerSeries.pderiv_X, Matrix.one_apply, Pi.single_apply]

/-- Evaluating `jacobianMatrix f` at the origin recovers `MvPowerSeries.originJacobian f`. -/
theorem map_constantCoeff_jacobianMatrix (f : σ → MvPowerSeries τ R) :
    (jacobianMatrix f).map MvPowerSeries.constantCoeff = MvPowerSeries.originJacobian f :=
  Matrix.ext fun i j ↦ by simp [jacobianMatrix_apply, MvPowerSeries.originJacobian_apply]

/-- The constant coefficient of `det (jacobianMatrix f)` equals `det (originJacobian f)`. -/
theorem constantCoeff_det_jacobianMatrix [Fintype σ] [DecidableEq σ] (f : σ → MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (jacobianMatrix f).det = (MvPowerSeries.originJacobian f).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_constantCoeff_jacobianMatrix]

/-- **Formal matrix chain rule**: for constant-free `g : τ → MvPowerSeries υ R` over finite `τ`,
`jacobianMatrix (substComp f g) = (jacobianMatrix f).map (subst g) * jacobianMatrix g`. -/
theorem jacobianMatrix_substComp [Fintype τ] (f : σ → MvPowerSeries τ R)
    {g : τ → MvPowerSeries υ R} (hg : ∀ k, MvPowerSeries.constantCoeff (g k) = 0) :
    jacobianMatrix (MvPowerSeries.substComp f g) =
      (jacobianMatrix f).map (MvPowerSeries.subst g) * jacobianMatrix g := by
  refine Matrix.ext fun i j ↦ ?_
  rw [jacobianMatrix_apply, MvPowerSeries.substComp_apply,
    MvPowerSeries.pderiv_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hg), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.map_apply, jacobianMatrix_apply, jacobianMatrix_apply]

end JacobianMatrix

section JacobianInvertibility

variable {σ R : Type*} [CommRing R]

/-- Every formal map `f : σ → MvPowerSeries σ R` tangent to the identity
(`2 ≤ (f i - X i).order` for all `i`) is a formal coordinate automorphism. -/
theorem isFormalCoordAuto_of_two_le_order_sub_X [Finite σ] {f : σ → MvPowerSeries σ R}
    (hf : ∀ i : σ, ((2 : ℕ) : ℕ∞) ≤ (f i - MvPowerSeries.X i).order) :
    MvPowerSeries.IsFormalCoordAuto f := by
  classical
  cases nonempty_fintype σ
  have hf₀ : ∀ i : σ, MvPowerSeries.constantCoeff (f i) = 0 := fun i ↦ by
    have hc := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by norm_num) (hf i)) (d := 0)
    rwa [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_X,
      sub_zero] at hc
  have hJ : MvPowerSeries.originJacobian f = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hc := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by norm_num) (hf i))
      (d := Finsupp.single j 1)
    rwa [map_sub, ← MvPowerSeries.originJacobian_eq_coeff_single,
      ← MvPowerSeries.originJacobian_eq_coeff_single, MvPowerSeries.originJacobian_X,
      sub_eq_zero] at hc
  exact MvPowerSeries.isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨hf₀, by rw [hJ, Matrix.det_one]; exact isUnit_one⟩

variable [Fintype σ] [DecidableEq σ]

/-- The formal Jacobian determinant of any `φ : MvPowerSeries.CoordAuto σ R` is a unit in
`MvPowerSeries σ R`. -/
theorem isUnit_det_jacobianMatrix (φ : MvPowerSeries.CoordAuto σ R) :
    IsUnit (jacobianMatrix (φ : σ → MvPowerSeries σ R)).det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_det_jacobianMatrix]
  exact φ.isUnit_det_originJacobian

@[simp]
theorem jacobianMatrix_mul_inv (φ : MvPowerSeries.CoordAuto σ R) :
    jacobianMatrix (φ : σ → MvPowerSeries σ R) *
      (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_jacobianMatrix φ)

@[simp]
theorem inv_mul_jacobianMatrix (φ : MvPowerSeries.CoordAuto σ R) :
    (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹ *
      jacobianMatrix (φ : σ → MvPowerSeries σ R) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_jacobianMatrix φ)

/-- **Inverse Jacobian formula**: `(Dφ)⁻¹ = (D(φ⁻¹)) ∘ φ` for every formal coordinate
automorphism `φ`. -/
theorem jacobianMatrix_inv (φ : MvPowerSeries.CoordAuto σ R) :
    (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹ =
      (jacobianMatrix ((φ⁻¹ : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R)).map
        (MvPowerSeries.subst (φ : σ → MvPowerSeries σ R)) := by
  have hcomp : (jacobianMatrix ((φ⁻¹ : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R)).map
        (MvPowerSeries.subst (φ : σ → MvPowerSeries σ R)) *
      jacobianMatrix (φ : σ → MvPowerSeries σ R) = 1 := by
    rw [← jacobianMatrix_substComp _ φ.constantCoeff_apply,
      MvPowerSeries.CoordAuto.substComp_coe_inv_left, jacobianMatrix_X]
  rw [← Matrix.one_mul (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹, ← hcomp,
    Matrix.mul_assoc, jacobianMatrix_mul_inv, Matrix.mul_one]

end JacobianInvertibility

section Pullback

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The **pullback** `φ^* f = (Dφ)⁻¹ (f ∘ φ)` of a formal vector field `f` along a formal
coordinate automorphism `φ : MvPowerSeries.CoordAuto σ R`. -/
def pullback (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    FormalVectorField σ R :=
  ⟨Matrix.mulVec (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹
    (fun i ↦ MvPowerSeries.subst (φ : σ → MvPowerSeries σ R) (f.val i))⟩

theorem pullback_def (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    pullback φ f =
      ⟨Matrix.mulVec (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹
        (fun i ↦ MvPowerSeries.subst (φ : σ → MvPowerSeries σ R) (f.val i))⟩ := by rfl

@[simp, grind =]
theorem val_pullback (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    (pullback φ f).val =
      Matrix.mulVec (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹
        (fun i ↦ MvPowerSeries.subst (φ : σ → MvPowerSeries σ R) (f.val i)) := by rfl

theorem val_pullback_apply (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R)
    (i : σ) :
    (pullback φ f).val i =
      ∑ k : σ, (jacobianMatrix (φ : σ → MvPowerSeries σ R))⁻¹ i k *
        MvPowerSeries.subst (φ : σ → MvPowerSeries σ R) (f.val k) := by
  rfl

/-- **Derivation conjugation identity**: `D_{φ^* f} = Φ_φ ∘ D_f ∘ Φ_φ⁻¹`, where
`Φ_φ = MvPowerSeries.CoordAuto.substAlgEquiv φ`. -/
theorem toDerivation_pullback (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R)
    (h : MvPowerSeries σ R) :
    toDerivation (pullback φ f) h =
      MvPowerSeries.CoordAuto.substAlgEquiv φ
        (toDerivation f ((MvPowerSeries.CoordAuto.substAlgEquiv φ).symm h)) := by
  let Φ := MvPowerSeries.CoordAuto.substAlgEquiv φ
  let D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
    { toLinearMap := Φ.toLinearMap ∘ₗ (toDerivation f).toLinearMap ∘ₗ Φ.symm.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        change Φ (toDerivation f (Φ.symm (a * b))) =
          a * Φ (toDerivation f (Φ.symm b)) + b * Φ (toDerivation f (Φ.symm a))
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }
  have hderiv : toDerivation (pullback φ f) = D := by
    refine MvPowerSeries.derivation_ext fun i ↦ ?_
    change toDerivation (pullback φ f) (MvPowerSeries.X i) =
      Φ (toDerivation f (Φ.symm (MvPowerSeries.X i)))
    rw [toDerivation_X, val_pullback_apply]
    have hsymmX : Φ.symm (MvPowerSeries.X i) =
        ((φ⁻¹ : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) i := by
      rw [MvPowerSeries.CoordAuto.substAlgEquiv_symm_apply,
        MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
          (MvPowerSeries.CoordAuto.constantCoeff_inv φ))]
    rw [hsymmX, toDerivation_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, jacobianMatrix_inv, Matrix.map_apply, jacobianMatrix_apply]
    simp [Φ]
  exact DFunLike.congr_fun hderiv h

@[simp]
theorem pullback_one (f : FormalVectorField σ R) :
    pullback (1 : MvPowerSeries.CoordAuto σ R) f = f :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    rw [toDerivation_pullback, MvPowerSeries.CoordAuto.substAlgEquiv_one]; rfl)

/-- Pullback is contravariantly functorial: `(φ * ψ)^* f = ψ^* (φ^* f)`. -/
theorem pullback_mul (φ ψ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    pullback (φ * ψ) f = pullback ψ (pullback φ f) :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    rw [toDerivation_pullback, toDerivation_pullback, toDerivation_pullback,
      MvPowerSeries.CoordAuto.substAlgEquiv_mul]; rfl)

@[simp]
theorem pullback_inv_pullback (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    pullback φ⁻¹ (pullback φ f) = f := by rw [← pullback_mul, mul_inv_cancel, pullback_one]

@[simp]
theorem pullback_pullback_inv (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    pullback φ (pullback φ⁻¹ f) = f := by rw [← pullback_mul, inv_mul_cancel, pullback_one]

@[simp]
theorem pullback_zero (φ : MvPowerSeries.CoordAuto σ R) :
    pullback φ (0 : FormalVectorField σ R) = 0 :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    simp only [toDerivation_pullback, map_zero, FunLike.coe_zero, Pi.zero_apply])

@[simp]
theorem pullback_add (φ : MvPowerSeries.CoordAuto σ R) (u v : FormalVectorField σ R) :
    pullback φ (u + v) = pullback φ u + pullback φ v :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    rw [toDerivation_pullback, map_add, add_apply, map_add, map_add, add_apply,
      toDerivation_pullback, toDerivation_pullback])

@[simp]
theorem pullback_neg (φ : MvPowerSeries.CoordAuto σ R) (u : FormalVectorField σ R) :
    pullback φ (-u) = -pullback φ u :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    rw [toDerivation_pullback, map_neg, neg_apply, map_neg, map_neg, neg_apply,
      toDerivation_pullback])

@[simp]
theorem pullback_sub (φ : MvPowerSeries.CoordAuto σ R) (u v : FormalVectorField σ R) :
    pullback φ (u - v) = pullback φ u - pullback φ v :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    rw [toDerivation_pullback, map_sub, sub_apply, map_sub, map_sub, sub_apply,
      toDerivation_pullback, toDerivation_pullback])

@[simp]
theorem pullback_smul (φ : MvPowerSeries.CoordAuto σ R) (r : R) (u : FormalVectorField σ R) :
    pullback φ (r • u) = r • pullback φ u :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    rw [toDerivation_pullback, map_smul, smul_apply, map_smul, map_smul, smul_apply,
      toDerivation_pullback])

@[simp]
theorem pullback_sum {ι : Type*} (φ : MvPowerSeries.CoordAuto σ R) (s : Finset ι)
    (u : ι → FormalVectorField σ R) :
    pullback φ (∑ k ∈ s, u k) = ∑ k ∈ s, pullback φ (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pullback preserves the Lie bracket: `φ^* ⁅u, v⁆ = ⁅φ^* u, φ^* v⁆`. -/
@[simp]
theorem pullback_lie (φ : MvPowerSeries.CoordAuto σ R) (u v : FormalVectorField σ R) :
    pullback φ ⁅u, v⁆ = ⁅pullback φ u, pullback φ v⁆ :=
  toDerivation_injective (MvPowerSeries.derivation_ext fun i ↦ by
    rw [toDerivation_pullback, LieHom.map_lie, LieHom.map_lie, Derivation.commutator_apply,
      Derivation.commutator_apply, map_sub, toDerivation_pullback, toDerivation_pullback,
      toDerivation_pullback, toDerivation_pullback, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply])

/-- Pullback along `φ : MvPowerSeries.CoordAuto σ R` packaged as an `R`-Lie algebra automorphism
of `FormalVectorField σ R`. -/
def pullbackEquiv (φ : MvPowerSeries.CoordAuto σ R) :
    FormalVectorField σ R ≃ₗ⁅R⁆ FormalVectorField σ R where
  toFun := pullback φ
  invFun := pullback φ⁻¹
  left_inv f := pullback_inv_pullback φ f
  right_inv f := pullback_pullback_inv φ f
  map_add' u v := pullback_add φ u v
  map_smul' r u := pullback_smul φ r u
  map_lie' {u v} := pullback_lie φ u v

@[simp, grind =]
theorem pullbackEquiv_apply (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    pullbackEquiv φ f = pullback φ f := by rfl

@[simp, grind =]
theorem pullbackEquiv_symm_apply (φ : MvPowerSeries.CoordAuto σ R) (f : FormalVectorField σ R) :
    (pullbackEquiv φ).symm f = pullback φ⁻¹ f := by rfl

end Pullback

section PullbackFiltration

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- Every formal coordinate automorphism preserves the vanishing-order filtration `F^p`:
if `f ∈ F^p`, then `φ^* f ∈ F^p`. -/
theorem pullback_mem_vanishingSubmodule (φ : MvPowerSeries.CoordAuto σ R) {p : ℕ}
    {f : FormalVectorField σ R} (hf : f ∈ vanishingSubmodule σ R p) :
    pullback φ f ∈ vanishingSubmodule σ R p := mem_vanishingSubmodule_iff.mpr fun i ↦ by
  rw [val_pullback_apply]
  refine le_order_sum_finset Finset.univ _ fun k _ ↦ ?_
  exact le_add_self.trans ((add_le_add_right (le_order_subst_of_constantCoeff_zero
    (mem_vanishingSubmodule_iff.mp hf k) φ.constantCoeff_apply) _).trans
    MvPowerSeries.le_order_mul)

/-- **Perturbation bound for pullback**: if `φ₁, φ₂ : MvPowerSeries.CoordAuto σ R` agree to
order `m` (`∀ i, m ≤ (φ₁ i - φ₂ i).order`) and `f ∈ F^1`, then `φ₁^* f - φ₂^* f ∈ F^m`. -/
theorem pullback_sub_pullback_mem_vanishingSubmodule {φ₁ φ₂ : MvPowerSeries.CoordAuto σ R}
    {m : ℕ} (hφ : ∀ i : σ, (m : ℕ∞) ≤ (φ₁ i - φ₂ i).order)
    {f : FormalVectorField σ R} (hf : f ∈ vanishingSubmodule σ R 1) :
    pullback φ₁ f - pullback φ₂ f ∈ vanishingSubmodule σ R m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let J₁ := jacobianMatrix (φ₁ : σ → MvPowerSeries σ R)
  let J₂ := jacobianMatrix (φ₂ : σ → MvPowerSeries σ R)
  let v₁ : σ → MvPowerSeries σ R := fun k ↦ MvPowerSeries.subst (φ₁ : σ → MvPowerSeries σ R)
    (f.val k)
  let v₂ : σ → MvPowerSeries σ R := fun k ↦ MvPowerSeries.subst (φ₂ : σ → MvPowerSeries σ R)
    (f.val k)
  have hsum_m : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := by
    rw [← ENat.natCast_one, ← ENat.natCast_add]; exact congrArg Nat.cast (by omega)
  have hJdiff : ∀ a b : σ, ((m - 1 : ℕ) : ℕ∞) ≤ (J₂ a b - J₁ a b).order := fun a b ↦ by
    change ((m - 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.pderiv b (φ₂ a) -
      MvPowerSeries.pderiv b (φ₁ a)).order
    rw [← map_sub]; refine MvPowerSeries.le_order_pderiv ?_ b
    rw [show φ₂ a - φ₁ a = -(φ₁ a - φ₂ a) by abel, MvPowerSeries.order_neg]
    exact hsum_m ▸ hφ a
  have hJinv : J₁⁻¹ - J₂⁻¹ = J₁⁻¹ * (J₂ - J₁) * J₂⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, jacobianMatrix_mul_inv φ₂,
      Matrix.mul_one, inv_mul_jacobianMatrix φ₁, Matrix.one_mul]
  have hJinv_ord : ∀ i k : σ, ((m - 1 : ℕ) : ℕ∞) ≤ (J₁⁻¹ i k - J₂⁻¹ i k).order := fun i k ↦ by
    change ((m - 1 : ℕ) : ℕ∞) ≤ ((J₁⁻¹ - J₂⁻¹) i k).order
    rw [hJinv, Matrix.mul_apply]
    refine le_order_sum_finset Finset.univ _ fun b _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine le_order_sum_finset Finset.univ _ fun a _ ↦ ?_
    rw [Matrix.sub_apply]
    exact (le_add_self.trans ((add_le_add_right (hJdiff a b) _).trans
      MvPowerSeries.le_order_mul)).trans ((le_add_right le_rfl).trans MvPowerSeries.le_order_mul)
  have hv₁_ord : ∀ k : σ, (1 : ℕ∞) ≤ (v₁ k).order := fun k ↦ by
    simpa using le_order_subst_of_constantCoeff_zero
      (mem_vanishingSubmodule_iff.mp hf k) φ₁.constantCoeff_apply
  have hv_diff_ord : ∀ k : σ, (m : ℕ∞) ≤ (v₁ k - v₂ k).order := fun k ↦ by
    simpa [Nat.add_sub_cancel] using MvPowerSeries.le_order_subst_sub_subst
      (mem_vanishingSubmodule_iff.mp hf k)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero φ₁.constantCoeff_apply)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero φ₂.constantCoeff_apply)
      φ₁.constantCoeff_apply φ₂.constantCoeff_apply hφ
  refine mem_vanishingSubmodule_iff.mpr fun i ↦ ?_
  rw [val_sub, Pi.sub_apply, val_pullback_apply, val_pullback_apply, ← Finset.sum_sub_distrib]
  refine le_order_sum_finset Finset.univ _ fun k _ ↦ ?_
  rw [show J₁⁻¹ i k * v₁ k - J₂⁻¹ i k * v₂ k =
      (J₁⁻¹ i k - J₂⁻¹ i k) * v₁ k + J₂⁻¹ i k * (v₁ k - v₂ k) by ring]
  exact MvPowerSeries.le_order_add
    (hsum_m ▸ (add_le_add (hJinv_ord i k) (hv₁_ord k)).trans MvPowerSeries.le_order_mul)
    ((le_add_self.trans (add_le_add_right (hv_diff_ord k) _)).trans MvPowerSeries.le_order_mul)

/-- If `φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R k` and `f ∈ F^1`, then
`φ^* f - f ∈ F^{k + 1}`. -/
theorem pullback_sub_mem_vanishingSubmodule_of_mem_congruenceSubgroup {k : ℕ}
    {φ : MvPowerSeries.CoordAuto σ R} (hφ : φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R k)
    {f : FormalVectorField σ R} (hf : f ∈ vanishingSubmodule σ R 1) :
    pullback φ f - f ∈ vanishingSubmodule σ R (k + 1) := by
  have hord : ∀ i : σ, ((k + 1 : ℕ) : ℕ∞) ≤
      (φ i - ((1 : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) i).order := by
    rw [MvPowerSeries.CoordAuto.coe_one]
    exact MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order.mp hφ
  simpa using pullback_sub_pullback_mem_vanishingSubmodule hord hf

end PullbackFiltration

/-! ### 2. Formal exponential flows -/

section IteratedDerivationOrder

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- **Order growth for iterated derivations**: if `1 ≤ m` and `b ∈ F^m`, then
`k * (m - 1) + h.order ≤ ((toDerivation b)^[k] h).order`. -/
theorem le_order_iterate_toDerivation_of_pos {m : ℕ} (hm : 1 ≤ m)
    {b : FormalVectorField σ R} (hb : b ∈ vanishingSubmodule σ R m) (k : ℕ)
    (h : MvPowerSeries σ R) :
    ((k * (m - 1) : ℕ) : ℕ∞) + h.order ≤ ((toDerivation b)^[k] h).order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := le_order_toDerivation_apply_of_pos hm hb ((toDerivation b)^[k] h)
    have hadd : ((k + 1) * (m - 1) : ℕ) + h.order =
        ((m - 1 : ℕ) : ℕ∞) + (((k * (m - 1) : ℕ) : ℕ∞) + h.order) := by
      rw [Nat.succ_mul, Nat.cast_add]; abel
    exact hadd ▸ (add_le_add le_rfl ih).trans hstep

/-- For `b ∈ F^2`, `k + h.order ≤ ((toDerivation b)^[k] h).order`. -/
theorem le_order_iterate_toDerivation {b : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) (k : ℕ) (h : MvPowerSeries σ R) :
    (k : ℕ∞) + h.order ≤ ((toDerivation b)^[k] h).order := by
  simpa using le_order_iterate_toDerivation_of_pos (by omega : 1 ≤ 2) hb k h

/-- Natural-number version of `le_order_iterate_toDerivation`. -/
theorem nat_le_order_iterate_toDerivation {b : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) (k : ℕ) {p : ℕ} {h : MvPowerSeries σ R}
    (hh : (p : ℕ∞) ≤ h.order) :
    ((p + k : ℕ) : ℕ∞) ≤ ((toDerivation b)^[k] h).order := by
  rw [Nat.cast_add, add_comm (p : ℕ∞)]
  exact (add_le_add le_rfl hh).trans (le_order_iterate_toDerivation hb k h)

/-- For `b ∈ F^2` and `d.degree < k`, the `d`-th coefficient of `(toDerivation b)^[k] h`
vanishes. -/
theorem coeff_iterate_toDerivation_eq_zero_of_lt {b : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) {k : ℕ} {d : σ →₀ ℕ} (hdk : d.degree < k)
    (h : MvPowerSeries σ R) :
    MvPowerSeries.coeff d ((toDerivation b)^[k] h) = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hdk)
    ((le_add_right le_rfl).trans (le_order_iterate_toDerivation hb k h)))

private lemma iterate_toDerivation_zero (b : FormalVectorField σ R) (n : ℕ) :
    (toDerivation b)^[n] (0 : MvPowerSeries σ R) = 0 := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_toDerivation_add (b : FormalVectorField σ R) (k : ℕ)
    (g h : MvPowerSeries σ R) :
    (toDerivation b)^[k] (g + h) = (toDerivation b)^[k] g + (toDerivation b)^[k] h := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_toDerivation_sub (b : FormalVectorField σ R) (k : ℕ)
    (g h : MvPowerSeries σ R) :
    (toDerivation b)^[k] (g - h) = (toDerivation b)^[k] g - (toDerivation b)^[k] h := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private lemma iterate_toDerivation_smul {S : Type*} [SMul S (MvPowerSeries σ R)]
    [LinearMap.CompatibleSMul (MvPowerSeries σ R) (MvPowerSeries σ R) S R]
    (b : FormalVectorField σ R) (k : ℕ) (s : S) (h : MvPowerSeries σ R) :
    (toDerivation b)^[k] (s • h) = s • (toDerivation b)^[k] h := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, Derivation.map_smul_of_tower]

private lemma iterate_neg_toDerivation (b : FormalVectorField σ R) (q : ℕ)
    (h : MvPowerSeries σ R) :
    (toDerivation (-b))^[q] h = (-1 : ℤ) ^ q • (toDerivation b)^[q] h := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg, neg_apply,
      map_zsmul, pow_succ, mul_comm ((-1 : ℤ) ^ q), mul_smul, neg_one_zsmul]

end IteratedDerivationOrder

section ExpDerivAndFlow

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] [Fintype σ]

private lemma inv_factorial_mul_inv_factorial {p q m : ℕ} (hpq : p + q = m) :
    (p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹ = (m.factorial : ℚ)⁻¹ * (m.choose p : ℚ) := by
  have h1q : (m.choose p : ℚ) * (p.factorial : ℚ) * (q.factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast (by
      rw [show q = m - p by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : p ≤ m))
  have hp : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_one ((p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹), ← mul_inv_cancel₀ hm, ← mul_assoc,
    ← h1q, show (p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹ *
      ((m.choose p : ℚ) * (p.factorial : ℚ) * (q.factorial : ℚ)) =
      (m.choose p : ℚ) * ((p.factorial : ℚ) * (p.factorial : ℚ)⁻¹) *
        ((q.factorial : ℚ) * (q.factorial : ℚ)⁻¹) by ring,
    mul_inv_cancel₀ hp, mul_inv_cancel₀ hq, mul_one, mul_one, mul_comm]

private def expDerivFun (b : FormalVectorField σ R) (h : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun d ↦ ∑ k ∈ Finset.range (d.degree + 1),
    (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] h)

private lemma coeff_expDerivFun_eq_sum_of_le {b : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) (h : MvPowerSeries σ R) {d : σ →₀ ℕ} {N : ℕ}
    (hdN : d.degree ≤ N) :
    MvPowerSeries.coeff d (expDerivFun b h) =
      ∑ k ∈ Finset.range (N + 1),
        (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] h) := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdN)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [coeff_iterate_toDerivation_eq_zero_of_lt hb hk h, smul_zero]

private lemma expDerivFun_zero (b : FormalVectorField σ R) :
    expDerivFun b (0 : MvPowerSeries σ R) = 0 := by
  ext d; change ∑ k ∈ Finset.range (d.degree + 1), _ = 0; simp

private lemma expDerivFun_one (b : FormalVectorField σ R) :
    expDerivFun b (1 : MvPowerSeries σ R) = 1 := by
  ext d
  change ∑ k ∈ Finset.range (d.degree + 1),
      (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] 1) = _
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id_eq]
  have hzero : ∑ k ∈ Finset.range d.degree,
      ((k + 1).factorial : ℚ)⁻¹ •
        MvPowerSeries.coeff d ((toDerivation b)^[k + 1] (1 : MvPowerSeries σ R)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_toDerivation_zero,
        map_zero, smul_zero]
  rw [hzero, zero_add]

private lemma expDerivFun_add (b : FormalVectorField σ R) (g h : MvPowerSeries σ R) :
    expDerivFun b (g + h) = expDerivFun b g + expDerivFun b h := by
  ext d
  simp only [expDerivFun, MvPowerSeries.coeff_apply, map_add, iterate_toDerivation_add, smul_add,
    Finset.sum_add_distrib]

private lemma expDerivFun_smul (b : FormalVectorField σ R) (r : R) (h : MvPowerSeries σ R) :
    expDerivFun b (r • h) = r • expDerivFun b h := by
  ext d
  change ∑ k ∈ Finset.range (d.degree + 1),
      (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] (r • h)) =
    r * ∑ k ∈ Finset.range (d.degree + 1),
      (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] h)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iterate_toDerivation_smul, MvPowerSeries.coeff_smul, ← mul_smul_comm]

private lemma expDerivFun_mul {b : FormalVectorField σ R} (hb : b ∈ vanishingSubmodule σ R 2)
    (g h : MvPowerSeries σ R) :
    expDerivFun b (g * h) = expDerivFun b g * expDerivFun b h := by
  classical
  ext d; set N := d.degree
  change ∑ n ∈ Finset.range (N + 1),
      (n.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[n] (g * h)) =
    MvPowerSeries.coeff d (expDerivFun b g * expDerivFun b h)
  rw [MvPowerSeries.coeff_mul]
  have hdeg : ∀ uv ∈ Finset.antidiagonal d, uv.1.degree ≤ N ∧ uv.2.degree ≤ N := fun uv huv ↦ by
    have : uv.1.degree + uv.2.degree = N := by rw [← map_add, Finset.mem_antidiagonal.mp huv]
    omega
  have hrhs : ∑ uv ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff uv.1 (expDerivFun b g) *
          MvPowerSeries.coeff uv.2 (expDerivFun b h) =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ((p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹) •
          ∑ uv ∈ Finset.antidiagonal d,
            MvPowerSeries.coeff uv.1 ((toDerivation b)^[p] g) *
              MvPowerSeries.coeff uv.2 ((toDerivation b)^[q] h) := by
    have h1 : ∀ uv ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff uv.1 (expDerivFun b g) *
          MvPowerSeries.coeff uv.2 (expDerivFun b h) =
        ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          ((p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹) •
            (MvPowerSeries.coeff uv.1 ((toDerivation b)^[p] g) *
              MvPowerSeries.coeff uv.2 ((toDerivation b)^[q] h)) := fun uv huv ↦ by
      rw [coeff_expDerivFun_eq_sum_of_le hb g (hdeg uv huv).1,
        coeff_expDerivFun_eq_sum_of_le hb h (hdeg uv huv).2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Algebra.smul_def (R := ℚ), map_mul]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.smul_sum.symm
  rw [hrhs, sum_range_product_eq_sum_antidiagonal N _ fun p q hpq ↦ by
    have hc : ∑ uv ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff uv.1 ((toDerivation b)^[p] g) *
            MvPowerSeries.coeff uv.2 ((toDerivation b)^[q] h) = 0 := by
      rw [← MvPowerSeries.coeff_mul]
      refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hpq) ?_)
      rw [Nat.cast_add]
      exact (add_le_add ((le_add_right le_rfl).trans (le_order_iterate_toDerivation hb p g))
        ((le_add_right le_rfl).trans (le_order_iterate_toDerivation hb q h))).trans
        MvPowerSeries.le_order_mul
    rw [hc, smul_zero]]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Derivation.iterate_apply_mul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [map_nsmul, MvPowerSeries.coeff_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_factorial_mul_inv_factorial (Finset.mem_antidiagonal.mp hpq)]

private lemma expDerivFun_comp_neg {b : FormalVectorField σ R} (hb : b ∈ vanishingSubmodule σ R 2)
    (h : MvPowerSeries σ R) :
    expDerivFun b (expDerivFun (-b) h) = h := by
  have hb' : -b ∈ vanishingSubmodule σ R 2 := neg_mem hb
  ext d; set N := d.degree
  let u := expDerivFun (-b) h
  let uN : MvPowerSeries σ R := ∑ q ∈ Finset.range (N + 1),
    algebraMap ℚ R (q.factorial : ℚ)⁻¹ • ((toDerivation (-b))^[q] h)
  have hu_ord : ((N + 1 : ℕ) : ℕ∞) ≤ (u - uN).order := MvPowerSeries.nat_le_order fun e he ↦ by
    rw [map_sub, coeff_expDerivFun_eq_sum_of_le hb' h (Nat.lt_succ_iff.mp he), sub_eq_zero]
    simp only [uN, map_sum, MvPowerSeries.coeff_smul]
    exact Finset.sum_congr rfl fun q _ ↦ Algebra.smul_def (R := ℚ) _ _
  have htrunc : ∀ p : ℕ, MvPowerSeries.coeff d ((toDerivation b)^[p] u) =
      MvPowerSeries.coeff d ((toDerivation b)^[p] uN) := fun p ↦ by
    rw [← sub_eq_zero, ← map_sub, ← iterate_toDerivation_sub]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le
      (Nat.cast_lt.mpr (by omega : d.degree < N + 1 + p))
      (nat_le_order_iterate_toDerivation hb p hu_ord))
  change ∑ p ∈ Finset.range (N + 1),
      (p.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[p] u) = _
  have h1 : ∑ p ∈ Finset.range (N + 1),
        (p.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[p] u) =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ((-1 : ℤ) ^ q • ((p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹)) •
          MvPowerSeries.coeff d ((toDerivation b)^[p + q] h) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [htrunc p, show (toDerivation b)^[p] uN = ∑ q ∈ Finset.range (N + 1),
        algebraMap ℚ R (q.factorial : ℚ)⁻¹ • ((toDerivation b)^[p] ((toDerivation (-b))^[q] h)) from
      Derivation.iterate_sum_smul (toDerivation b) p (Finset.range (N + 1)) _ _,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [iterate_neg_toDerivation, iterate_toDerivation_smul, ← Function.iterate_add_apply,
      MvPowerSeries.coeff_smul, map_zsmul (MvPowerSeries.coeff d),
      ← Algebra.smul_def (R := ℚ), ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
      ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul]
    congr 1; ring
  rw [h1, sum_range_product_eq_sum_antidiagonal N _ fun p q hpq ↦ by
    rw [coeff_iterate_toDerivation_eq_zero_of_lt hb hpq h, smul_zero]]
  have hinner : ∀ m : ℕ, ∑ pq ∈ Finset.antidiagonal m,
        ((-1 : ℤ) ^ pq.2 • ((pq.1.factorial : ℚ)⁻¹ * (pq.2.factorial : ℚ)⁻¹)) •
          MvPowerSeries.coeff d ((toDerivation b)^[pq.1 + pq.2] h) =
      if m = 0 then MvPowerSeries.coeff d h else 0 := fun m ↦ by
    have hrew : ∀ pq ∈ Finset.antidiagonal m,
        ((-1 : ℤ) ^ pq.2 • ((pq.1.factorial : ℚ)⁻¹ * (pq.2.factorial : ℚ)⁻¹)) •
            MvPowerSeries.coeff d ((toDerivation b)^[pq.1 + pq.2] h) =
          ((-1 : ℤ) ^ pq.2 • ((m.factorial : ℚ)⁻¹ * (m.choose pq.1 : ℚ))) •
            MvPowerSeries.coeff d ((toDerivation b)^[m] h) := fun pq hpq ↦ by
      rw [Finset.mem_antidiagonal.mp hpq,
        inv_factorial_mul_inv_factorial (Finset.mem_antidiagonal.mp hpq)]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ (-1 : ℤ) ^ q • ((m.factorial : ℚ)⁻¹ * (m.choose p : ℚ)))]
    have halt : ∑ k ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (m - k) • ((m.factorial : ℚ)⁻¹ * (m.choose k : ℚ)) =
        (m.factorial : ℚ)⁻¹ * ((-1 : ℤ) ^ m *
          (∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ k * (m.choose k : ℤ)) : ℤ) : ℤ) := by
      simp_rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
      have hsign : ((-1 : ℚ) ^ (m - k)) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ k := by
        rw [← pow_add, show m + k = (m - k) + 2 * k by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one]
      rw [hsign]; ring
    rw [halt, Int.alternating_sum_range_choose]; split_ifs with hm <;> simp [hm]
  simp_rw [hinner]; simp

/-- The **formal exponential `R`-algebra automorphism** `exp(D_b)` associated to a formal vector
field `b ∈ F^2` over a commutative `ℚ`-algebra `R`. -/
def expDeriv (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R :=
  AlgEquiv.ofAlgHom
    { toFun := fun h d ↦ ∑ k ∈ Finset.range (d.degree + 1),
        (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] h)
      map_one' := by exact expDerivFun_one b
      map_mul' := by exact expDerivFun_mul hb
      map_zero' := by exact expDerivFun_zero b
      map_add' := by exact expDerivFun_add b
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (expDerivFun_smul b r 1).trans (by rw [expDerivFun_one]) }
    { toFun := fun h d ↦ ∑ k ∈ Finset.range (d.degree + 1),
        (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation (-b))^[k] h)
      map_one' := by exact expDerivFun_one (-b)
      map_mul' := by exact expDerivFun_mul (neg_mem hb)
      map_zero' := by exact expDerivFun_zero (-b)
      map_add' := by exact expDerivFun_add (-b)
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (expDerivFun_smul (-b) r 1).trans (by rw [expDerivFun_one]) }
    (by exact AlgHom.ext fun h ↦ expDerivFun_comp_neg hb h)
    (by
      refine AlgHom.ext fun h ↦ ?_
      have h2 := expDerivFun_comp_neg (neg_mem hb) h; rw [neg_neg] at h2; exact h2)

/-- Coefficient formula for `expDeriv b hb h`. -/
@[simp, grind =]
theorem coeff_expDeriv (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2)
    (h : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (expDeriv b hb h) =
      ∑ k ∈ Finset.range (d.degree + 1),
        (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] h) := by rfl

/-- Coefficient formula for `expDeriv b hb h` with an arbitrary upper bound `N ≥ d.degree`. -/
theorem coeff_expDeriv_eq_sum_of_le (b : FormalVectorField σ R)
    (hb : b ∈ vanishingSubmodule σ R 2) (h : MvPowerSeries σ R) {d : σ →₀ ℕ} {N : ℕ}
    (hdN : d.degree ≤ N) :
    MvPowerSeries.coeff d (expDeriv b hb h) =
      ∑ k ∈ Finset.range (N + 1),
        (k.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[k] h) :=
  coeff_expDerivFun_eq_sum_of_le hb h hdN

@[simp]
theorem expDeriv_symm (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    (expDeriv b hb).symm = expDeriv (-b) (neg_mem hb) := by
  exact AlgEquiv.ext fun _ ↦ rfl

@[grind =]
theorem expDeriv_symm_apply (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2)
    (h : MvPowerSeries σ R) :
    (expDeriv b hb).symm h = expDeriv (-b) (neg_mem hb) h := by rfl

@[simp]
theorem expDeriv_zero : expDeriv (0 : FormalVectorField σ R) (zero_mem _) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun h ↦ MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_expDeriv, AlgEquiv.coe_refl, id_eq, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id_eq]
  have h0 : ∀ n : ℕ, (toDerivation (0 : FormalVectorField σ R))^[n + 1] h = 0 := fun n ↦ by
    rw [Function.iterate_succ_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
    induction n with | zero => rfl | succ n ih => simpa using ih
  have hzero : ∑ k ∈ Finset.range d.degree, ((k + 1).factorial : ℚ)⁻¹ •
      MvPowerSeries.coeff d ((toDerivation (0 : FormalVectorField σ R))^[k + 1] h) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [h0 k, map_zero, smul_zero]
  rw [hzero, zero_add]

/-- `expDeriv b hb` preserves lower bounds on vanishing order. -/
theorem le_order_expDeriv (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2)
    {p : ℕ} {h : MvPowerSeries σ R} (hh : (p : ℕ∞) ≤ h.order) :
    (p : ℕ∞) ≤ (expDeriv b hb h).order := by
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_; rw [coeff_expDeriv]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hord : (p : ℕ∞) ≤ ((toDerivation b)^[k] h).order :=
    le_trans (by exact_mod_cast Nat.le_add_right p k) (nat_le_order_iterate_toDerivation hb k hh)
  rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hord), smul_zero]

/-- If `2 ≤ m`, `b ∈ F^m`, and `h` has order at least `p`, then `expDeriv b hb h - h`
has order at least `p + m - 1`. -/
theorem le_order_expDeriv_sub {m p : ℕ} (hm : 2 ≤ m) {b : FormalVectorField σ R}
    (hbm : b ∈ vanishingSubmodule σ R m) (hb2 : b ∈ vanishingSubmodule σ R 2)
    {h : MvPowerSeries σ R} (hh : (p : ℕ∞) ≤ h.order) :
    ((p + m - 1 : ℕ) : ℕ∞) ≤ (expDeriv b hb2 h - h).order := by
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
  rw [map_sub, coeff_expDeriv, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, Function.iterate_zero, id_eq, add_sub_cancel_right]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hord : (((k + 1) * (m - 1) + p : ℕ) : ℕ∞) ≤ ((toDerivation b)^[k + 1] h).order := by
    rw [Nat.cast_add]
    exact (add_le_add le_rfl hh).trans
      (le_order_iterate_toDerivation_of_pos (by omega : 1 ≤ m) hbm (k + 1) h)
  have hmul : m - 1 ≤ (k + 1) * (m - 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord), smul_zero]

/-- For `b ∈ F^m` (`2 ≤ m`), `expDeriv b hb2 (X i) - X i - b.val i` has order at least
`2 * m - 1`. -/
theorem le_order_expDeriv_X_sub {m : ℕ} (hm : 2 ≤ m) {b : FormalVectorField σ R}
    (hbm : b ∈ vanishingSubmodule σ R m) (hb2 : b ∈ vanishingSubmodule σ R 2) (i : σ) :
    ((2 * m - 1 : ℕ) : ℕ∞) ≤
      (expDeriv b hb2 (MvPowerSeries.X i) - MvPowerSeries.X i - b.val i).order := by
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
  rw [map_sub, map_sub, coeff_expDeriv]
  rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
  · simp only [hd0, zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, Function.iterate_zero, id_eq, sub_self, zero_sub, neg_eq_zero]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le
      (Nat.cast_lt.mpr (by omega : d.degree < m)) (mem_vanishingSubmodule_iff.mp hbm i))
  · rw [show d.degree + 1 = (d.degree - 1) + 2 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      Function.iterate_zero, Function.iterate_one, id_eq, toDerivation_X]
    have hzero : ∑ k ∈ Finset.range (d.degree - 1),
        ((k + 2).factorial : ℚ)⁻¹ •
          MvPowerSeries.coeff d ((toDerivation b)^[k + 2] (MvPowerSeries.X i)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hX : (1 : ℕ∞) ≤ (MvPowerSeries.X i : MvPowerSeries σ R).order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (MvPowerSeries.constantCoeff_X i)
      have hord := le_order_iterate_toDerivation_of_pos (by omega : 1 ≤ m) hbm (k + 2)
        (MvPowerSeries.X i)
      have hmul : 2 * (m - 1) ≤ (k + 2) * (m - 1) := by nlinarith
      have hlt_nat : d.degree < (k + 2) * (m - 1) + 1 := by
        have hm2 : 2 * (m - 1) = 2 * m - 2 := by omega
        omega
      rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hlt_nat)
        ((add_le_add le_rfl hX).trans hord)), smul_zero]
    rw [hzero, zero_add]; ring

/-- The **time-`1` formal exponential flow** `exp(b) : MvPowerSeries.CoordAuto σ R` of a formal
vector field `b ∈ F^2` over a commutative `ℚ`-algebra `R`. -/
def expFlow (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    MvPowerSeries.CoordAuto σ R :=
  ⟨fun i ↦ expDeriv b hb (MvPowerSeries.X i), by
    refine isFormalCoordAuto_of_two_le_order_sub_X fun i ↦ ?_
    have hdiff := le_order_expDeriv_X_sub (by omega : 2 ≤ 2) hb hb i
    have hsum : expDeriv b hb (MvPowerSeries.X i) - MvPowerSeries.X i =
        (expDeriv b hb (MvPowerSeries.X i) - MvPowerSeries.X i - b.val i) + b.val i := by ring
    exact hsum ▸ MvPowerSeries.le_order_add (le_trans (by norm_num) hdiff)
      (mem_vanishingSubmodule_iff.mp hb i)⟩

@[simp, grind =]
theorem expFlow_apply (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) (i : σ) :
    expFlow b hb i = expDeriv b hb (MvPowerSeries.X i) := by rfl

/-- The substitution algebra automorphism induced by `expFlow b hb` equals `expDeriv b hb`. -/
@[simp]
theorem substAlgEquiv_expFlow (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    MvPowerSeries.CoordAuto.substAlgEquiv (expFlow b hb) = expDeriv b hb := by
  refine AlgEquiv.ext fun h ↦ MvPowerSeries.ext fun d ↦ ?_
  set N := d.degree
  let P : MvPolynomial σ R := h.truncTotal (N + 1)
  let r : MvPowerSeries σ R := h - (P : MvPowerSeries σ R)
  have hpoly : ∀ Q : MvPolynomial σ R,
      MvPowerSeries.CoordAuto.substAlgEquiv (expFlow b hb) (Q : MvPowerSeries σ R) =
        expDeriv b hb (Q : MvPowerSeries σ R) := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.coe_C]
      change MvPowerSeries.CoordAuto.substAlgEquiv (expFlow b hb)
        (algebraMap R (MvPowerSeries σ R) c) = expDeriv b hb (algebraMap R (MvPowerSeries σ R) c)
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add p q hp hq => simp [MvPolynomial.coe_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hp]; congr 1
      rw [MvPowerSeries.CoordAuto.substAlgEquiv_apply,
        MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
          (expFlow b hb).constantCoeff_apply), expFlow_apply]
  have hr_ord : ((N + 1 : ℕ) : ℕ∞) ≤ r.order := MvPowerSeries.nat_le_order fun e he ↦ by
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left he, sub_self]
  have h1 : MvPowerSeries.coeff d (MvPowerSeries.CoordAuto.substAlgEquiv (expFlow b hb) r) = 0 := by
    rw [MvPowerSeries.CoordAuto.substAlgEquiv_apply]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self N))
      (le_order_subst_of_constantCoeff_zero hr_ord (expFlow b hb).constantCoeff_apply))
  have h2 : MvPowerSeries.coeff d (expDeriv b hb r) = 0 :=
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self N))
      (le_order_expDeriv b hb hr_ord))
  have hh : h = r + (P : MvPowerSeries σ R) := (sub_add_cancel h _).symm
  conv_lhs => rw [hh, map_add, map_add, h1, zero_add]
  conv_rhs => rw [hh, map_add, map_add, h2, zero_add]
  rw [hpoly P]

@[simp]
theorem expFlow_neg_mul (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    expFlow (-b) (neg_mem hb) * expFlow b hb = 1 :=
  DFunLike.ext _ _ fun i ↦ by
    rw [MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.CoordAuto.coe_one,
      MvPowerSeries.substComp_apply, expFlow_apply,
      ← MvPowerSeries.CoordAuto.substAlgEquiv_apply (expFlow b hb),
      substAlgEquiv_expFlow, ← expDeriv_symm_apply b hb, AlgEquiv.apply_symm_apply]

@[simp]
theorem expFlow_mul_neg (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    expFlow b hb * expFlow (-b) (neg_mem hb) = 1 :=
  DFunLike.ext _ _ fun i ↦ by
    rw [MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.CoordAuto.coe_one,
      MvPowerSeries.substComp_apply, expFlow_apply,
      ← MvPowerSeries.CoordAuto.substAlgEquiv_apply (expFlow (-b) (neg_mem hb)),
      substAlgEquiv_expFlow, ← expDeriv_symm_apply b hb, AlgEquiv.symm_apply_apply]

@[simp]
theorem expFlow_inv (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    (expFlow b hb)⁻¹ = expFlow (-b) (neg_mem hb) :=
  (eq_inv_of_mul_eq_one_left (expFlow_neg_mul b hb)).symm

@[simp]
theorem expFlow_zero : expFlow (0 : FormalVectorField σ R) (zero_mem _) = 1 :=
  DFunLike.ext _ _ fun i ↦ by
    rw [expFlow_apply, expDeriv_zero, AlgEquiv.coe_refl, id_eq, MvPowerSeries.CoordAuto.coe_one]

/-- When `b ∈ F^m` (`2 ≤ m`), `expFlow b hb` lies in the `(m - 1)`-th congruence subgroup. -/
theorem expFlow_mem_congruenceSubgroup {m : ℕ} (hm : 2 ≤ m) {b : FormalVectorField σ R}
    (hbm : b ∈ vanishingSubmodule σ R m) (hb2 : b ∈ vanishingSubmodule σ R 2) :
    expFlow b hb2 ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R (m - 1) := by
  rw [MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order]; intro i
  rw [expFlow_apply, show (m - 1 + 1 : ℕ) = m by omega]
  have hdiff := le_order_expDeriv_X_sub hm hbm hb2 i
  have hsum : expDeriv b hb2 (MvPowerSeries.X i) - MvPowerSeries.X i =
      (expDeriv b hb2 (MvPowerSeries.X i) - MvPowerSeries.X i - b.val i) + b.val i := by ring
  exact hsum ▸ MvPowerSeries.le_order_add
    (le_trans (Nat.cast_le.mpr (by omega : m ≤ 2 * m - 1)) hdiff)
    (mem_vanishingSubmodule_iff.mp hbm i)

/-- Every `expFlow b hb` is tangent to the identity (`∈ K_1(σ, R)`). -/
theorem expFlow_mem_congruenceSubgroup_one (b : FormalVectorField σ R)
    (hb : b ∈ vanishingSubmodule σ R 2) :
    expFlow b hb ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1 :=
  expFlow_mem_congruenceSubgroup (by omega : 2 ≤ 2) hb hb

/-- For `b ∈ F^m` (`2 ≤ m`), `expFlow b hb2 i - X i - b.val i` has order at least `2 * m - 1`. -/
theorem le_order_expFlow_sub_X_sub_val {m : ℕ} (hm : 2 ≤ m) {b : FormalVectorField σ R}
    (hbm : b ∈ vanishingSubmodule σ R m) (hb2 : b ∈ vanishingSubmodule σ R 2) (i : σ) :
    ((2 * m - 1 : ℕ) : ℕ∞) ≤ (expFlow b hb2 i - MvPowerSeries.X i - b.val i).order :=
  le_order_expDeriv_X_sub hm hbm hb2 i

end ExpDerivAndFlow

/-! ### 3. Formal Lie series theorem and Hadamard conjugation -/

section Hadamard

/-- **Finite algebraic Hadamard identity** in any associative ring `A`:
`∑_{p=0}^m (-1)^{m-p} choose(m, p) D^p E D^{m-p} = ad(D)^m(E)`. -/
theorem hadamard_ring {A : Type*} [Ring A] (D E : A) (m : ℕ) :
    ∑ p ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - p) * (m.choose p : ℤ)) • (D ^ p * E * D ^ (m - p)) =
      (fun X : A ↦ D * X - X * D)^[m] E := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    set T : ℕ → ℕ → A := fun p q ↦ D ^ p * E * D ^ q
    have hD : D * (∑ p ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - p) * (m.choose p : ℤ)) • T p (m - p)) =
        ∑ p ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - p) * (m.choose p : ℤ)) • T (p + 1) (m - p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_smul_comm]; congr 1; simp only [T, ← mul_assoc, pow_succ']
    have hSD : (∑ p ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - p) * (m.choose p : ℤ)) • T p (m - p)) * D =
        - ∑ p ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m + 1 - p) * (m.choose p : ℤ)) • T p (m + 1 - p) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_range] at hp
      rw [smul_mul_assoc, ← neg_smul, show m + 1 - p = (m - p) + 1 by omega, pow_succ (-1 : ℤ)]
      congr 1
      · ring
      · dsimp only [T]; rw [mul_assoc (D ^ p * E), ← pow_succ]
    rw [hD, hSD, sub_neg_eq_add, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, T]
    have hsplit : ∑ x ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m + 1 - (x + 1)) * ((m + 1).choose (x + 1) : ℤ)) •
            (D ^ (x + 1) * E * D ^ (m + 1 - (x + 1))) =
        (∑ x ∈ Finset.range (m + 1),
            ((-1 : ℤ) ^ (m - x) * (m.choose x : ℤ)) • (D ^ (x + 1) * E * D ^ (m - x))) +
          ∑ x ∈ Finset.range (m + 1),
            ((-1 : ℤ) ^ (m - x) * (m.choose (x + 1) : ℤ)) • (D ^ (x + 1) * E * D ^ (m - x)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show m + 1 - (x + 1) = m - x by omega, Nat.choose_succ_succ, Nat.cast_add, mul_add,
        add_smul, add_comm]
    rw [hsplit, add_assoc]; congr 1
    rw [Finset.sum_range_succ' (fun p ↦ ((-1 : ℤ) ^ (m + 1 - p) * (m.choose p : ℤ)) •
      (D ^ p * E * D ^ (m + 1 - p))) m]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]; congr 1
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [show m + 1 - (x + 1) = m - x by omega]

/-- **Finite algebraic Hadamard identity** in `Module.End R M`. -/
theorem hadamard_end {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (D E : Module.End R M) (m : ℕ) :
    ∑ p ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - p) * (m.choose p : ℤ)) • (D ^ p * E * D ^ (m - p)) =
      (fun X : Module.End R M ↦ D * X - X * D)^[m] E :=
  hadamard_ring D E m

/-- **Finite algebraic Hadamard identity** for `Derivation R A A` coerced to `Module.End R A`. -/
theorem hadamard_derivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D E : Derivation R A A) (m : ℕ) :
    ∑ p ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - p) * (m.choose p : ℤ)) •
        ((D : Module.End R A) ^ p * (E : Module.End R A) * (D : Module.End R A) ^ (m - p)) =
      ((((LieAlgebra.ad R (Derivation R A A) D)^[m]) E : Derivation R A A) : Module.End R A) := by
  rw [hadamard_end]
  induction m generalizing E with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, LieAlgebra.ad_apply]; rfl

end Hadamard

section LieSeries

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- **Iterated adjoint filtration**: if `1 ≤ m`, `b ∈ F^m`, and `f ∈ F^r`, then
`ad(b)^k(f) ∈ F^{r + k * (m - 1)}`. -/
theorem iterate_ad_mem_vanishingSubmodule {m r : ℕ} (hm : 1 ≤ m)
    {b f : FormalVectorField σ R} (hb : b ∈ vanishingSubmodule σ R m)
    (hf : f ∈ vanishingSubmodule σ R r) (k : ℕ) :
    ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f ∈
      vanishingSubmodule σ R (r + k * (m - 1)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply', LieAlgebra.ad_apply]
    have hmem := lie_mem_vanishingSubmodule_of_mem hb ih
    rwa [show m + (r + k * (m - 1)) - 1 = r + (k + 1) * (m - 1) by rw [Nat.succ_mul]; omega]
      at hmem

/-- For `b ∈ F^2`, `ad(b)^k(f) ∈ F^k`. -/
theorem iterate_ad_mem_vanishingSubmodule_of_two {b : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) (f : FormalVectorField σ R) (k : ℕ) :
    ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f ∈ vanishingSubmodule σ R k := by
  simpa using iterate_ad_mem_vanishingSubmodule (by omega : 1 ≤ 2) hb
    (by simp : f ∈ vanishingSubmodule σ R 0) k

/-- For `b ∈ F^2` and `d.degree < k`, the `(i, d)`-coefficient of `ad(b)^k(f)` vanishes. -/
theorem coeff_iterate_ad_eq_zero_of_lt {b : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) (f : FormalVectorField σ R) {k : ℕ} (i : σ)
    {d : σ →₀ ℕ} (hdk : d.degree < k) :
    coeff i d (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f) = 0 :=
  (mem_vanishingSubmodule_iff_coeff.mp (iterate_ad_mem_vanishingSubmodule_of_two hb f k)) i d hdk

private lemma iterate_ad_zero (b : FormalVectorField σ R) (k : ℕ) :
    ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) 0 = 0 := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_ad_add (b u v : FormalVectorField σ R) (k : ℕ) :
    ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) (u + v) =
      ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) u +
        ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_ad_smul (b : FormalVectorField σ R) (r : R) (u : FormalVectorField σ R)
    (k : ℕ) :
    ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) (r • u) =
      r • ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) u := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_smul]

/-- `toDerivation` intertwines iterated adjoint action on `FormalVectorField σ R` with iterated
adjoint action on `Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)`. -/
theorem toDerivation_iterate_ad (b f : FormalVectorField σ R) (m : ℕ) :
    toDerivation (((LieAlgebra.ad R (FormalVectorField σ R) b)^[m]) f) =
      ((LieAlgebra.ad R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
        (toDerivation b))^[m]) (toDerivation f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, LieHom.map_lie, ih]

/-- **Formal vector field Hadamard identity**:
`∑_{p=0}^m (-1)^{m-p} choose(m, p) D_b^p(D_f(D_b^{m-p}(h))) = D_{ad(b)^m(f)}(h)`. -/
theorem hadamard_formalVectorField (b f : FormalVectorField σ R) (m : ℕ)
    (h : MvPowerSeries σ R) :
    ∑ p ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - p) * (m.choose p : ℤ)) •
        ((toDerivation b)^[p] (toDerivation f ((toDerivation b)^[m - p] h))) =
      toDerivation (((LieAlgebra.ad R (FormalVectorField σ R) b)^[m]) f) h := by
  have hder := LinearMap.congr_fun (hadamard_derivation (toDerivation b) (toDerivation f) m) h
  rw [toDerivation_iterate_ad]
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    pow_apply_eq_iterate, Derivation.coeFn_coe] using hder

section ExpAd

variable [Algebra ℚ R]

/-- The **formal Lie exponential series**
`expAd b f hb = ∑_{k=0}^∞ (1/k!) ad(b)^k(f)` for `b ∈ F^2` over a commutative `ℚ`-algebra `R`. -/
def expAd (b f : FormalVectorField σ R) (_hb : b ∈ vanishingSubmodule σ R 2) :
    FormalVectorField σ R :=
  ⟨fun i d ↦ ∑ k ∈ Finset.range (d.degree + 1),
    (k.factorial : ℚ)⁻¹ • coeff i d (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f)⟩

@[simp, grind =]
theorem coeff_expAd (b f : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2)
    (i : σ) (d : σ →₀ ℕ) :
    coeff i d (expAd b f hb) =
      ∑ k ∈ Finset.range (d.degree + 1),
        (k.factorial : ℚ)⁻¹ • coeff i d (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f) := by
  rw [coeff_def]; rfl

theorem coeff_expAd_eq_sum_of_le (b f : FormalVectorField σ R)
    (hb : b ∈ vanishingSubmodule σ R 2) (i : σ) {d : σ →₀ ℕ} {N : ℕ} (hdN : d.degree ≤ N) :
    coeff i d (expAd b f hb) =
      ∑ k ∈ Finset.range (N + 1),
        (k.factorial : ℚ)⁻¹ • coeff i d (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f) := by
  rw [coeff_expAd]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdN)) fun k _ hk ↦ ?_
  rw [coeff_iterate_ad_eq_zero_of_lt hb f i (not_lt.mp (Finset.mem_range.not.mp hk)), smul_zero]

@[simp]
theorem expAd_zero_left (f : FormalVectorField σ R) :
    expAd (0 : FormalVectorField σ R) f (zero_mem _) = f := by
  refine ext_coeff fun i d ↦ ?_
  rw [coeff_expAd, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id_eq]
  have hzero : ∑ k ∈ Finset.range d.degree, ((k + 1).factorial : ℚ)⁻¹ •
      coeff i d (((LieAlgebra.ad R (FormalVectorField σ R) 0)^[k + 1]) f) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Function.iterate_succ_apply, LieAlgebra.ad_apply, zero_lie, iterate_ad_zero,
        coeff_zero, smul_zero]
  rw [hzero, zero_add]

@[simp]
theorem expAd_zero_right (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    expAd b (0 : FormalVectorField σ R) hb = 0 :=
  ext_coeff fun i d ↦ by
    rw [coeff_expAd, coeff_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [iterate_ad_zero, coeff_zero, smul_zero]

theorem expAd_add (b u v : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) :
    expAd b (u + v) hb = expAd b u hb + expAd b v hb :=
  ext_coeff fun i d ↦ by
    simp only [coeff_expAd, coeff_add, iterate_ad_add, smul_add, Finset.sum_add_distrib]

theorem expAd_smul (b : FormalVectorField σ R) (hb : b ∈ vanishingSubmodule σ R 2) (r : R)
    (u : FormalVectorField σ R) :
    expAd b (r • u) hb = r • expAd b u hb :=
  ext_coeff fun i d ↦ by
    simp only [coeff_expAd, coeff_smul, iterate_ad_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_smul_comm (k.factorial : ℚ)⁻¹ r _).symm

/-- If `f ∈ F^r` and `b ∈ F^2`, then `expAd b f hb ∈ F^r`. -/
theorem expAd_mem_vanishingSubmodule {b f : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) {r : ℕ} (hf : f ∈ vanishingSubmodule σ R r) :
    expAd b f hb ∈ vanishingSubmodule σ R r := by
  rw [mem_vanishingSubmodule_iff_coeff]; intro i d hd; rw [coeff_expAd]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [(mem_vanishingSubmodule_iff_coeff.mp
    (iterate_ad_mem_vanishingSubmodule (by omega : 1 ≤ 2) hb hf k)) i d (by omega), smul_zero]

/-- If `b ∈ F^m` (`2 ≤ m`) and `f ∈ F^r`, the remainder of `expAd b f hb` after degree `n`
terms belongs to `F^{r + n * (m - 1)}`. -/
theorem expAd_sub_sum_mem_vanishingSubmodule {m r : ℕ} (hm : 2 ≤ m)
    {b f : FormalVectorField σ R} (hbm : b ∈ vanishingSubmodule σ R m)
    (hb2 : b ∈ vanishingSubmodule σ R 2) (hf : f ∈ vanishingSubmodule σ R r) (n : ℕ) :
    expAd b f hb2 - ∑ k ∈ Finset.range n, algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f) ∈
      vanishingSubmodule σ R (r + n * (m - 1)) := by
  rw [mem_vanishingSubmodule_iff_coeff]; intro i d hd; rw [coeff_sub, coeff_sum]
  have hmatch : ∀ s : Finset ℕ, ∑ k ∈ s, (k.factorial : ℚ)⁻¹ • coeff i d
        (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f) =
      ∑ k ∈ s, coeff i d (algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f)) := fun s ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [coeff_smul, Algebra.smul_def (R := ℚ)]
  rcases lt_or_ge d.degree n with hdn | hnd
  · rw [coeff_expAd, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hdn), hmatch]
    have h2 : ∑ k ∈ Finset.Ico (d.degree + 1) n, coeff i d (algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [coeff_smul, coeff_iterate_ad_eq_zero_of_lt hb2 f i (Finset.mem_Ico.mp hk).1, mul_zero]
    rw [h2, add_zero, sub_self]
  · rw [coeff_expAd, ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ d.degree + 1), hmatch]
    have h2 : ∑ k ∈ Finset.Ico n (d.degree + 1), (k.factorial : ℚ)⁻¹ • coeff i d
        (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hmem := iterate_ad_mem_vanishingSubmodule (by omega : 1 ≤ m) hbm hf k
        have hmul : n * (m - 1) ≤ k * (m - 1) :=
          Nat.mul_le_mul_right _ (Finset.mem_Ico.mp hk).1
        rw [(mem_vanishingSubmodule_iff_coeff.mp hmem) i d (by omega), smul_zero]
    rw [h2, add_zero, sub_self]

/-- **Commutation of `expAd` with central elements**: if `⁅v, b⁆ = 0`, then
`⁅v, expAd b f hb⁆ = expAd b ⁅v, f⁆ hb`. -/
theorem bracket_expAd_of_lie_eq_zero {v b f : FormalVectorField σ R}
    (hb : b ∈ vanishingSubmodule σ R 2) (hvb : ⁅v, b⁆ = 0) :
    ⁅v, expAd b f hb⁆ = expAd b ⁅v, f⁆ hb := by
  refine ext_coeff fun i d ↦ ?_
  set N := d.degree + 1
  let s : FormalVectorField σ R := ∑ k ∈ Finset.range (N + 1),
    algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f)
  have hrem : expAd b f hb - s ∈ vanishingSubmodule σ R (N + 1) := by
    simpa [s] using expAd_sub_sum_mem_vanishingSubmodule (by omega : 2 ≤ 2) hb hb
      (by simp : f ∈ vanishingSubmodule σ R 0) (N + 1)
  have hlie_rem : ⁅v, expAd b f hb - s⁆ ∈ vanishingSubmodule σ R N := by
    have h := lie_mem_vanishingSubmodule_of_mem (by simp : v ∈ vanishingSubmodule σ R 0) hrem
    rwa [zero_add, Nat.add_sub_cancel] at h
  have hcoeff_rem : coeff i d ⁅v, expAd b f hb⁆ = coeff i d ⁅v, s⁆ := by
    rw [← sub_eq_zero, ← coeff_sub, ← lie_sub]
    exact (mem_vanishingSubmodule_iff_coeff.mp hlie_rem) i d (by omega : d.degree < N)
  have hcomm : ∀ k : ℕ, ⁅v, ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) f⁆ =
      ((LieAlgebra.ad R (FormalVectorField σ R) b)^[k]) ⁅v, f⁆ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, leibniz_lie, hvb, zero_lie, zero_add, ih]
  rw [hcoeff_rem, coeff_expAd_eq_sum_of_le b ⁅v, f⁆ hb i (by omega : d.degree ≤ N)]
  simp only [s, lie_sum, lie_smul, coeff_sum, coeff_smul, hcomm, Algebra.smul_def (R := ℚ)]

/-- **Formal Lie series theorem**: for `b ∈ F^2` over a commutative `ℚ`-algebra `R`,
`pullback (expFlow b hb) f = expAd b f hb`. -/
theorem pullback_expFlow_eq_expAd [DecidableEq σ] (b f : FormalVectorField σ R)
    (hb : b ∈ vanishingSubmodule σ R 2) :
    pullback (expFlow b hb) f = expAd b f hb := by
  have hb' : -b ∈ vanishingSubmodule σ R 2 := neg_mem hb
  refine ext_coeff fun i d ↦ ?_
  set N := d.degree
  have hval : (pullback (expFlow b hb) f).val i =
      expDeriv b hb (toDerivation f (expDeriv (-b) hb' (MvPowerSeries.X i))) := by
    rw [← toDerivation_X (pullback (expFlow b hb) f) i, toDerivation_pullback,
      substAlgEquiv_expFlow, expDeriv_symm_apply]
  rw [coeff_def, hval, coeff_expDeriv]
  let u := expDeriv (-b) hb' (MvPowerSeries.X i)
  let uN : MvPowerSeries σ R := ∑ q ∈ Finset.range (N + 1),
    algebraMap ℚ R (q.factorial : ℚ)⁻¹ • ((toDerivation (-b))^[q] (MvPowerSeries.X i))
  have hu_ord : ((N + 2 : ℕ) : ℕ∞) ≤ (u - uN).order := MvPowerSeries.nat_le_order fun e he ↦ by
    rw [map_sub, sub_eq_zero,
      coeff_expDeriv_eq_sum_of_le (-b) hb' (MvPowerSeries.X i) (Nat.lt_succ_iff.mp he),
      Finset.sum_range_succ]
    have hX : (1 : ℕ∞) ≤ (MvPowerSeries.X i : MvPowerSeries σ R).order :=
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (MvPowerSeries.constantCoeff_X i)
    rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr
      (by omega : e.degree < 1 + (N + 1))) (nat_le_order_iterate_toDerivation hb' (N + 1) hX)),
      smul_zero, add_zero]
    simp only [uN, map_sum, MvPowerSeries.coeff_smul]
    exact Finset.sum_congr rfl fun q _ ↦ Algebra.smul_def (R := ℚ) _ _
  have htrunc : ∀ p : ℕ, MvPowerSeries.coeff d ((toDerivation b)^[p] (toDerivation f u)) =
      MvPowerSeries.coeff d ((toDerivation b)^[p] (toDerivation f uN)) := fun p ↦ by
    rw [← sub_eq_zero, ← map_sub, ← iterate_toDerivation_sub, ← map_sub]
    have hfu : ((N + 1 : ℕ) : ℕ∞) ≤ (toDerivation f (u - uN)).order := by
      simpa using nat_le_order_toDerivation_apply (by simp : f ∈ vanishingSubmodule σ R 0) hu_ord
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le
      (Nat.cast_lt.mpr (by omega : d.degree < N + 1 + p))
      (nat_le_order_iterate_toDerivation hb p hfu))
  have h1 : ∑ p ∈ Finset.range (N + 1),
        (p.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d ((toDerivation b)^[p] (toDerivation f u)) =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ((-1 : ℤ) ^ q • ((p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹)) •
          MvPowerSeries.coeff d
            ((toDerivation b)^[p] (toDerivation f ((toDerivation b)^[q] (MvPowerSeries.X i)))) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [htrunc p, show toDerivation f uN = ∑ q ∈ Finset.range (N + 1),
        algebraMap ℚ R (q.factorial : ℚ)⁻¹ •
          (toDerivation f ((toDerivation (-b))^[q] (MvPowerSeries.X i))) from by
        simp only [uN, map_sum, Derivation.map_smul],
      Derivation.iterate_sum_smul (toDerivation b) p (Finset.range (N + 1)),
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [iterate_neg_toDerivation, map_zsmul (toDerivation f), iterate_toDerivation_smul,
      MvPowerSeries.coeff_smul, map_zsmul (MvPowerSeries.coeff d), ← Algebra.smul_def (R := ℚ),
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul]
    congr 1; ring
  rw [h1, sum_range_product_eq_sum_antidiagonal N _ fun p q hpq ↦ by
    have hX : (1 : ℕ∞) ≤ (MvPowerSeries.X i : MvPowerSeries σ R).order :=
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (MvPowerSeries.constantCoeff_X i)
    have hfq : (q : ℕ∞) ≤ (toDerivation f ((toDerivation b)^[q] (MvPowerSeries.X i))).order := by
      simpa using nat_le_order_toDerivation_apply (by simp : f ∈ vanishingSubmodule σ R 0)
        (nat_le_order_iterate_toDerivation hb q hX)
    rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le
      (Nat.cast_lt.mpr (by omega : d.degree < q + p))
      (nat_le_order_iterate_toDerivation hb p hfq)), smul_zero], coeff_expAd]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hadm := congrArg (MvPowerSeries.coeff d)
    (hadamard_formalVectorField b f m (MvPowerSeries.X i))
  rw [toDerivation_X] at hadm
  rw [coeff_def, ← hadm, map_sum, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ ((-1 : ℤ) ^ q • ((p.factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹)) •
        MvPowerSeries.coeff d
          ((toDerivation b)^[p] (toDerivation f ((toDerivation b)^[q] (MvPowerSeries.X i)))))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  rw [map_zsmul (MvPowerSeries.coeff d), ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul,
    inv_factorial_mul_inv_factorial (show p + (m - p) = m by omega),
    ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  congr 1; push_cast; ring

/-- **Leading-order Lie series truncation** (arbitrary `f ∈ F^r`): for `b ∈ F^m` (`2 ≤ m`) and
`f ∈ F^r`, `exp(b)^* f - (f + ⁅b, f⁆) ∈ F^{r + 2 * m - 2}`. -/
theorem pullback_expFlow_sub_add_lie_mem_vanishingSubmodule [DecidableEq σ] {m r : ℕ}
    (hm : 2 ≤ m) {b f : FormalVectorField σ R} (hbm : b ∈ vanishingSubmodule σ R m)
    (hb2 : b ∈ vanishingSubmodule σ R 2) (hf : f ∈ vanishingSubmodule σ R r) :
    pullback (expFlow b hb2) f - (f + ⁅b, f⁆) ∈ vanishingSubmodule σ R (r + 2 * m - 2) := by
  rw [pullback_expFlow_eq_expAd]
  have h := expAd_sub_sum_mem_vanishingSubmodule hm hbm hb2 hf 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, map_one, one_smul, one_smul, Function.iterate_zero,
    Function.iterate_one, id_eq, LieAlgebra.ad_apply] at h
  rwa [show r + 2 * (m - 1) = r + 2 * m - 2 by omega] at h

/-- **Leading-order Lie series truncation for `f ∈ F^1`**: for `b ∈ F^m` (`2 ≤ m`) and `f ∈ F^1`,
`exp(b)^* f - (f + ⁅b, f⁆) ∈ F^{2 * m - 1}`. -/
theorem pullback_expFlow_sub_add_lie_mem_vanishingSubmodule_of_mem_one [DecidableEq σ] {m : ℕ}
    (hm : 2 ≤ m) {b f : FormalVectorField σ R} (hbm : b ∈ vanishingSubmodule σ R m)
    (hb2 : b ∈ vanishingSubmodule σ R 2) (hf : f ∈ vanishingSubmodule σ R 1) :
    pullback (expFlow b hb2) f - (f + ⁅b, f⁆) ∈ vanishingSubmodule σ R (2 * m - 1) := by
  simpa only [show 1 + 2 * m - 2 = 2 * m - 1 by omega] using
    pullback_expFlow_sub_add_lie_mem_vanishingSubmodule hm hbm hb2 hf

/-- **First-order approximation of `exp(b)^* f`**: for `b ∈ F^m` (`2 ≤ m`) and `f ∈ F^1`,
`exp(b)^* f - f ∈ F^m`. -/
theorem pullback_expFlow_sub_mem_vanishingSubmodule_of_mem_one [DecidableEq σ] {m : ℕ}
    (hm : 2 ≤ m) {b f : FormalVectorField σ R} (hbm : b ∈ vanishingSubmodule σ R m)
    (hb2 : b ∈ vanishingSubmodule σ R 2) (hf : f ∈ vanishingSubmodule σ R 1) :
    pullback (expFlow b hb2) f - f ∈ vanishingSubmodule σ R m := by
  simpa only [show m - 1 + 1 = m by omega] using
    pullback_sub_mem_vanishingSubmodule_of_mem_congruenceSubgroup
      (expFlow_mem_congruenceSubgroup hm hbm hb2) hf

end ExpAd

end LieSeries

/-! ### 4. Concrete `Fin 2` witnesses and sharpness over `ℚ` -/

section Witnesses

private lemma coeff_monomial_single_zero_ne {i j : Fin 2} {n m : ℕ} (c : ℚ)
    (h : ¬ (i = j ∧ n = m)) :
    coeff j (Finsupp.single 0 m) (monomial i (Finsupp.single (0 : Fin 2) n) c) = 0 := by
  rw [coeff_monomial, ite_eq_right]; intro heq; apply h
  exact ⟨heq.1.symm, by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq.2.symm⟩

-- Concrete `Fin 2` Lie series witness over `ℚ`: for `b = X_0^2 ∂_0 ∈ F^2` and
-- `f = X_0^2 ∂_1 ∈ F^2`, the `X_0^3 ∂_1`-coefficient of `exp(b)^* f` is `2` and the
-- `X_0^4 ∂_1`-coefficient of `exp(b)^* f` is `3`.
example :
    let b : FormalVectorField (Fin 2) ℚ := monomial 0 (Finsupp.single 0 2) 1
    let f : FormalVectorField (Fin 2) ℚ := monomial 1 (Finsupp.single 0 2) 1
    have hb : b ∈ vanishingSubmodule (Fin 2) ℚ 2 := monomial_mem_vanishingSubmodule (by simp) 1
    coeff 1 (Finsupp.single 0 3) (pullback (expFlow b hb) f) = 2 ∧
      coeff 1 (Finsupp.single 0 4) (pullback (expFlow b hb) f) = 3 := by
  intro b f hb; rw [pullback_expFlow_eq_expAd]
  have hf2 : f ∈ vanishingSubmodule (Fin 2) ℚ 2 := monomial_mem_vanishingSubmodule (by simp) 1
  have had1 : ⁅b, f⁆ = monomial (1 : Fin 2) (Finsupp.single 0 3) (2 : ℚ) := by
    dsimp only [b, f]
    rw [lie_monomial_monomial]
    have h1 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 0 2 - Finsupp.single 0 1 =
        Finsupp.single 0 3 := by
      ext k; fin_cases k <;> simp
    have h2 : ((Finsupp.single (0 : Fin 2) 2 1 : ℕ) : ℚ) = 0 := by simp
    have h3 : (1 : ℚ) * 1 * ((Finsupp.single (0 : Fin 2) 2 0 : ℕ) : ℚ) = 2 := by simp
    rw [h1, h2, h3, mul_zero, monomial_zero, sub_zero]
  have had2 : ⁅b, ⁅b, f⁆⁆ = monomial (1 : Fin 2) (Finsupp.single 0 4) (6 : ℚ) := by
    rw [had1]; refine ext_coeff fun k e ↦ ?_
    dsimp only [b]; rw [lie_monomial_monomial,
      show Finsupp.single (0 : Fin 2) 2 + Finsupp.single 0 3 - Finsupp.single 0 1 =
        Finsupp.single 0 4 by ext x; fin_cases x <;> simp,
      coeff_sub, coeff_monomial, coeff_monomial, coeff_monomial]
    fin_cases k <;> by_cases hd : e = Finsupp.single 0 4 <;> simp [hd, eq_comm]; norm_num
  have had_lt : ∀ (k n : ℕ), n < 2 + k → coeff 1 (Finsupp.single 0 n)
      (((LieAlgebra.ad ℚ (FormalVectorField (Fin 2) ℚ) b)^[k]) f) = 0 := fun k n hlt ↦
    (mem_vanishingSubmodule_iff_coeff.mp
      (iterate_ad_mem_vanishingSubmodule (by omega : 1 ≤ 2) hb hf2 k))
      1 (Finsupp.single 0 n) (by simpa using hlt)
  refine ⟨?_, ?_⟩
  · rw [coeff_expAd_eq_sum_of_le b f hb 1 (by simp : (Finsupp.single (0 : Fin 2) 3).degree ≤ 3),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc3 := had_lt 3 3 (by decide)
    simp only [Function.iterate_zero, Function.iterate_succ_apply', id_eq, LieAlgebra.ad_apply]
      at hc3 ⊢
    rw [hc3, had2, had1, show coeff (1 : Fin 2) (Finsupp.single 0 3) f = 0 from
        coeff_monomial_single_zero_ne 1 (by decide),
      coeff_monomial_single_zero_ne 6 (by decide), coeff_monomial_same]; norm_num
  · rw [coeff_expAd_eq_sum_of_le b f hb 1 (by simp : (Finsupp.single (0 : Fin 2) 4).degree ≤ 4),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc3 := had_lt 3 4 (by decide); have hc4 := had_lt 4 4 (by decide)
    simp only [Function.iterate_zero, Function.iterate_succ_apply', id_eq, LieAlgebra.ad_apply]
      at hc3 hc4 ⊢
    rw [hc3, hc4, had2, had1, show coeff (1 : Fin 2) (Finsupp.single 0 4) f = 0 from
        coeff_monomial_single_zero_ne 1 (by decide),
      coeff_monomial_single_zero_ne 2 (by decide), coeff_monomial_same]; norm_num

/-- **Sharpness of `r + 2 * m - 2`** at `m = 2, r = 0`: for `b = X_0^2 ∂_0 ∈ F^2` and
`f = ∂_0 ∈ F^0`, `exp(b)^* f - (f + ⁅b, f⁆)` belongs to `F^2` and not to `F^3`. -/
theorem not_pullback_expFlow_sub_add_lie_mem_vanishingSubmodule_three :
    let b : FormalVectorField (Fin 2) ℚ := monomial 0 (Finsupp.single 0 2) 1
    let f : FormalVectorField (Fin 2) ℚ := monomial 0 0 1
    have hb : b ∈ vanishingSubmodule (Fin 2) ℚ 2 := monomial_mem_vanishingSubmodule (by simp) 1
    pullback (expFlow b hb) f - (f + ⁅b, f⁆) ∈ vanishingSubmodule (Fin 2) ℚ 2 ∧
      pullback (expFlow b hb) f - (f + ⁅b, f⁆) ∉ vanishingSubmodule (Fin 2) ℚ 3 := by
  intro b f hb
  have hmem2 : pullback (expFlow b hb) f - (f + ⁅b, f⁆) ∈ vanishingSubmodule (Fin 2) ℚ 2 := by
    simpa using pullback_expFlow_sub_add_lie_mem_vanishingSubmodule (by omega : 2 ≤ 2) hb hb
      (by simp : f ∈ vanishingSubmodule (Fin 2) ℚ 0)
  refine ⟨hmem2, ?_⟩
  intro hmem; rw [pullback_expFlow_eq_expAd] at hmem
  have hcoeff := (mem_vanishingSubmodule_iff_coeff.mp hmem) 0 (Finsupp.single 0 2) (by simp)
  have hf_eq : f = monomial 0 (Finsupp.single 0 0) 1 := by simp [f]
  have had1 : ⁅b, f⁆ = monomial (0 : Fin 2) (Finsupp.single 0 1) (-2 : ℚ) := by
    rw [hf_eq]; refine ext_coeff fun k e ↦ ?_
    dsimp only [b]; rw [lie_monomial_monomial,
      show Finsupp.single (0 : Fin 2) 2 + Finsupp.single 0 0 - Finsupp.single 0 1 =
        Finsupp.single 0 1 by ext x; fin_cases x <;> simp,
      coeff_sub, coeff_monomial, coeff_monomial, coeff_monomial]
    fin_cases k <;> by_cases hd : e = Finsupp.single 0 1 <;> simp [hd, eq_comm]
  have had2 : ⁅b, ⁅b, f⁆⁆ = monomial (0 : Fin 2) (Finsupp.single 0 2) (2 : ℚ) := by
    rw [had1]; refine ext_coeff fun k e ↦ ?_
    dsimp only [b]; rw [lie_monomial_monomial,
      show Finsupp.single (0 : Fin 2) 2 + Finsupp.single 0 1 - Finsupp.single 0 1 =
        Finsupp.single 0 2 by ext x; fin_cases x <;> simp,
      coeff_sub, coeff_monomial, coeff_monomial, coeff_monomial]
    fin_cases k <;> by_cases hd : e = Finsupp.single 0 2 <;> simp [hd, eq_comm]; norm_num
  have hval : coeff 0 (Finsupp.single 0 2) (expAd b f hb - (f + ⁅b, f⁆)) = 1 := by
    have hdeg : (Finsupp.single (0 : Fin 2) 2).degree = 2 := by simp
    rw [coeff_sub, coeff_add, coeff_expAd, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Function.iterate_zero, Function.iterate_succ_apply', id_eq, LieAlgebra.ad_apply,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, had2,
      coeff_monomial_same]
    rw [had1, hf_eq, coeff_monomial_single_zero_ne 1 (by decide),
      coeff_monomial_single_zero_ne (-2) (by decide)]; norm_num
  rw [hval] at hcoeff; exact one_ne_zero hcoeff

end Witnesses

end FormalVectorField

end PaperLib.Dynamics
