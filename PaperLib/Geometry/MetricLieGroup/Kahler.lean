/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MetricLieGroup.MetricFlow
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Kähler Metric Lie Algebras, Complex-Linear Normal Forms, and Nilpotent Rigidity

Linear-algebraic and Riemannian curvature theory of finite-dimensional real Kähler metric Lie
algebras, together with complex-linear normal forms for skew-symmetric and shifted-skew
endomorphisms and the Hano–Benson–Gordon rigidity theorem, all proved under standard Lean axioms.

## Main declarations

* `PaperLib.InnerProductSpace.exists_orthonormalBasis_complex_skew` and
  `PaperLib.InnerProductSpace.exists_orthonormalBasis_complex_skew_adjoint`: orthonormal normal
  form $(e_1, J e_1, \dots, e_n, J e_n)$ diagonalizing $J S$ when $[J, S] = 0$ and $S + S^t = 0$.
* `PaperLib.InnerProductSpace.exists_orthonormalBasis_complex_shifted_skew` and
  `PaperLib.InnerProductSpace.exists_orthonormalBasis_complex_shifted_skew_adjoint`: shifted normal
  form for arbitrary $c \in \mathbb{R}$ when $[J, D] = 0$ and $D + D^t = 2c\,\mathrm{Id}_V$.
* `PaperLib.LieAlgebra.IsKahlerLieAlgebra`, `PaperLib.LieAlgebra.isKahlerLieAlgebra_iff`,
  `PaperLib.LieAlgebra.IsKahlerLieAlgebra.inner_left`,
  `PaperLib.LieAlgebra.IsKahlerLieAlgebra.of_linearIsometryEquiv`,
  `PaperLib.LieAlgebra.IsKahlerLieAlgebra.exists_finrank_eq_two_mul`: definition and algebraic API
  of Kähler metric Lie algebras.
* `PaperLib.LieAlgebra.IsUnimodular.sum_metricLeviCivita_self_eq_zero`,
  `PaperLib.LieAlgebra.IsUnimodular.four_mul_metricRicci_self_eq`,
  `PaperLib.LieAlgebra.IsUnimodular.metricRicci_self_eq_of_mem_center`,
  `PaperLib.LieAlgebra.IsUnimodular.metricRicci_self_nonneg_of_mem_center`: Milnor's divergence and
  Ricci identity on unimodular metric Lie algebras, and nonnegativity along the center.
* `PaperLib.LieAlgebra.IsKahlerLieAlgebra.inner_lie_apply_center_eq_zero`,
  `PaperLib.LieAlgebra.IsKahlerLieAlgebra.metricCurvature_map_map`,
  `PaperLib.LieAlgebra.IsKahlerLieAlgebra.metricRicci_map_map`,
  `PaperLib.LieAlgebra.IsKahlerLieAlgebra.isLieAbelian_of_isNilpotent`: Kähler curvature/center
  symmetries and the **Hano–Benson–Gordon theorem** that every nilpotent Kähler metric Lie algebra
  is abelian.
* `PaperLib.LieAlgebra.Affine2Kahler`, `PaperLib.LieAlgebra.Abelian2Kahler`,
  `PaperLib.LieAlgebra.HeisenbergProdReal`: positive 2D Kähler witnesses (non-abelian solvable and
  abelian) and the 4D nilpotent almost complex non-Kähler witness $\mathfrak{h}_3 \oplus \mathbb{R}$
  admitting no Kähler structure for any inner product.

## References

* J.-I. Hano, *On Kaehlerian homogeneous spaces of unimodular Lie groups*, Amer. J. Math. 79
  (1957), 885–900. DOI: `10.2307/2372440`.
* J. Milnor, *Curvatures of left invariant metrics on Lie groups*, Adv. Math. 21 (1976), 293–329.
  DOI: `10.1016/S0001-8708(76)80002-3`.
* C. Benson and C. S. Gordon, *Kähler and symplectic structures on nilmanifolds*, Topology 27
  (1988), 513–518. DOI: `10.1016/0040-9383(88)90029-8`.
* A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3), Vol. 10,
  Springer-Verlag, Berlin, 1987. ISBN: `978-3-540-15279-8`.
* Mohamed Boucetta, *Kenmotsu LIe groups*, arXiv:2407.16506 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped RealInnerProductSpace ComplexOrder

noncomputable section

namespace PaperLib

/-! ### 1. Complexification and Skew-Symmetric Complex-Linear Normal Form -/

section ComplexificationHelpers

private def Complexified (V : Type*) [AddCommGroup V] [Module ℝ V] (_J : V →ₗ[ℝ] V) : Type _ := V

private def toComplexified {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V) (v : V) :
    Complexified V J := v

private def ofComplexified {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (x : Complexified V J) : V := x

private lemma toComplexified_injective {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V) :
    Function.Injective (toComplexified J) :=
  fun _ _ h ↦ h

private lemma ofComplexified_injective {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V) :
    Function.Injective (ofComplexified J) :=
  fun _ _ h ↦ h

private instance instAddCommGroupComplexified {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) : AddCommGroup (Complexified V J) :=
  inferInstanceAs (AddCommGroup V)

private lemma complexified_add {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (u v : Complexified V J) :
    ofComplexified J (u + v) = ofComplexified J u + ofComplexified J v :=
  rfl

private lemma complexified_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V) :
    ofComplexified J (0 : Complexified V J) = 0 :=
  rfl

private def complexifiedSMul {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (z : ℂ) (x : Complexified V J) : Complexified V J :=
  toComplexified J (z.re • ofComplexified J x + z.im • J (ofComplexified J x))

@[instance_reducible]
private def complexifiedModule {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (hJ_sq : ∀ v : V, J (J v) = -v) : Module ℂ (Complexified V J) where
  smul := complexifiedSMul J
  one_smul x := by
    apply ofComplexified_injective J
    change (1 : ℂ).re • ofComplexified J x + (1 : ℂ).im • J (ofComplexified J x) =
      ofComplexified J x
    simp
  mul_smul a b x := by
    apply ofComplexified_injective J
    change (a * b).re • ofComplexified J x + (a * b).im • J (ofComplexified J x) =
      a.re • (b.re • ofComplexified J x + b.im • J (ofComplexified J x)) +
      a.im • J (b.re • ofComplexified J x + b.im • J (ofComplexified J x))
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJ_sq, smul_add, smul_smul,
      smul_neg]
    module
  smul_zero a := by
    apply ofComplexified_injective J
    change a.re • (0 : V) + a.im • J 0 = 0
    simp
  smul_add a x y := by
    apply ofComplexified_injective J
    change a.re • (ofComplexified J x + ofComplexified J y) +
        a.im • J (ofComplexified J x + ofComplexified J y) =
      (a.re • ofComplexified J x + a.im • J (ofComplexified J x)) +
        (a.re • ofComplexified J y + a.im • J (ofComplexified J y))
    simp only [map_add, smul_add]
    abel
  add_smul a b x := by
    apply ofComplexified_injective J
    change (a + b).re • ofComplexified J x + (a + b).im • J (ofComplexified J x) =
      (a.re • ofComplexified J x + a.im • J (ofComplexified J x)) +
        (b.re • ofComplexified J x + b.im • J (ofComplexified J x))
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  zero_smul x := by
    apply ofComplexified_injective J
    change (0 : ℂ).re • ofComplexified J x + (0 : ℂ).im • J (ofComplexified J x) = 0
    simp

private lemma complexified_smul_real {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (hJ_sq : ∀ v : V, J (J v) = -v) (r : ℝ) (x : Complexified V J) :
    let _ := complexifiedModule J hJ_sq
    ofComplexified J ((r : ℂ) • x) = r • ofComplexified J x := by
  change (r : ℂ).re • ofComplexified J x + (r : ℂ).im • J (ofComplexified J x) =
    r • ofComplexified J x
  simp

private lemma complexified_smul_I {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (hJ_sq : ∀ v : V, J (J v) = -v) (x : Complexified V J) :
    let _ := complexifiedModule J hJ_sq
    ofComplexified J (Complex.I • x) = J (ofComplexified J x) := by
  change Complex.I.re • ofComplexified J x + Complex.I.im • J (ofComplexified J x) =
    J (ofComplexified J x)
  simp

@[instance_reducible]
private def complexifiedCore {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗ[ℝ] V) (hJ_sq : ∀ v : V, J (J v) = -v)
    (hJ_skew : ∀ u v : V, ⟪J u, v⟫ = -⟪u, J v⟫) :
    @InnerProductSpace.Core ℂ (Complexified V J) _ _ (complexifiedModule J hJ_sq) :=
  let _ := complexifiedModule J hJ_sq
  { inner := fun u v ↦ ⟨⟪ofComplexified J u, ofComplexified J v⟫,
      ⟪J (ofComplexified J u), ofComplexified J v⟫⟩
    conj_inner_symm := fun u v ↦ by
      apply Complex.ext
      · simp [real_inner_comm]
      · simp only [Complex.conj_im]
        rw [hJ_skew (ofComplexified J v), real_inner_comm (ofComplexified J v), neg_neg]
    re_inner_nonneg := fun u ↦ real_inner_self_nonneg
    definite := fun u h ↦ by
      apply ofComplexified_injective J
      have hre : ⟪ofComplexified J u, ofComplexified J u⟫ = 0 := congrArg Complex.re h
      exact inner_self_eq_zero.mp hre
    add_left := fun u v w ↦ by
      apply Complex.ext
      · simp [complexified_add, inner_add_left]
      · simp [complexified_add, map_add, inner_add_left]
    smul_left := fun u v r ↦ by
      have hsmul : ofComplexified J (r • u) =
          r.re • ofComplexified J u + r.im • J (ofComplexified J u) := rfl
      apply Complex.ext
      · change ⟪ofComplexified J (r • u), ofComplexified J v⟫ =
          ((starRingEnd ℂ r) * ⟨⟪ofComplexified J u, ofComplexified J v⟫,
            ⟪J (ofComplexified J u), ofComplexified J v⟫⟩).re
        rw [hsmul, inner_add_left, real_inner_smul_left, real_inner_smul_left, Complex.mul_re]
        simp [Complex.conj_re, Complex.conj_im]
      · change ⟪J (ofComplexified J (r • u)), ofComplexified J v⟫ =
          ((starRingEnd ℂ r) * ⟨⟪ofComplexified J u, ofComplexified J v⟫,
            ⟪J (ofComplexified J u), ofComplexified J v⟫⟩).im
        rw [hsmul, map_add, map_smul, map_smul, hJ_sq, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, inner_neg_left, Complex.mul_im]
        simp [Complex.conj_re, Complex.conj_im] }

private lemma real_finrank_eq_two_mul_complex_finrank {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : V →ₗ[ℝ] V)
    (hJ_sq : ∀ v : V, J (J v) = -v) :
    let _ := complexifiedModule J hJ_sq
    let _ : Module ℝ (Complexified V J) := RestrictScalars.module ℝ ℂ (Complexified V J)
    FiniteDimensional ℂ (Complexified V J) ∧
      Module.finrank ℝ V = 2 * Module.finrank ℂ (Complexified V J) := by
  let _ := complexifiedModule J hJ_sq
  let _ : Module ℝ (Complexified V J) := RestrictScalars.module ℝ ℂ (Complexified V J)
  let eR : Complexified V J ≃ₗ[ℝ] V :=
    { toFun := ofComplexified J
      invFun := toComplexified J
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        change ofComplexified J ((r : ℂ) • x) = r • ofComplexified J x
        exact complexified_smul_real J hJ_sq r x }
  have hfinR : FiniteDimensional ℝ (Complexified V J) := eR.symm.finiteDimensional
  have hfinC : FiniteDimensional ℂ (Complexified V J) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (Complexified V J)
  have hmul : Module.finrank ℝ (Complexified V J) =
      Module.finrank ℝ ℂ * Module.finrank ℂ (Complexified V J) :=
    (Module.finrank_mul_finrank ℝ ℂ (Complexified V J)).symm
  rw [eR.finrank_eq, Complex.finrank_real_complex] at hmul
  exact ⟨hfinC, hmul⟩

end ComplexificationHelpers

namespace InnerProductSpace

/-- **Skew-symmetric complex-linear normal form.** Let $V$ be a finite-dimensional real inner
product space of even dimension $2n$, $J \colon V \to V$ a skew-symmetric linear endomorphism with
$J^2 = -\mathrm{Id}_V$, and $S \colon V \to V$ a skew-symmetric linear endomorphism commuting with
$J$ ($\langle S u, v \rangle = -\langle u, S v \rangle$). Then there exist real scalars
$\lambda \colon \mathrm{Fin}\,n \to \mathbb{R}$ and an orthonormal basis
$e \colon \mathrm{OrthonormalBasis}\,(\mathrm{Fin}\,n \times \mathrm{Fin}\,2)\,\mathbb{R}\,V$
with $e(j, 1) = J(e(j, 0))$, $S(e(j, 0)) = -\lambda_j J(e(j, 0))$, and
$S(J(e(j, 0))) = \lambda_j e(j, 0)$ for every $j \in \mathrm{Fin}\,n$. -/
theorem exists_orthonormalBasis_complex_skew
    {V : Type*} [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n)
    {J S : V →ₗ[ℝ] V}
    (hJ_sq : ∀ v : V, J (J v) = -v)
    (hJ_skew : ∀ u v : V, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJS : ∀ v : V, J (S v) = S (J v))
    (hS_skew : ∀ u v : V, ⟪S u, v⟫ = -⟪u, S v⟫) :
    ∃ (lam : Fin n → ℝ) (e : OrthonormalBasis (Fin n × Fin 2) ℝ V),
      (∀ j : Fin n, e (j, 1) = J (e (j, 0))) ∧
      (∀ j : Fin n, S (e (j, 0)) = -(lam j • J (e (j, 0)))) ∧
      (∀ j : Fin n, S (J (e (j, 0))) = lam j • e (j, 0)) := by
  let _ := complexifiedModule J hJ_sq
  let core := complexifiedCore J hJ_sq hJ_skew
  let _ : NormedAddCommGroup (Complexified V J) := core.toNormedAddCommGroup
  let _ : _root_.InnerProductSpace ℂ (Complexified V J) :=
    _root_.InnerProductSpace.ofCore core.toCore
  have hfin_pair := real_finrank_eq_two_mul_complex_finrank J hJ_sq
  let _ : FiniteDimensional ℂ (Complexified V J) := hfin_pair.1
  have hn : Module.finrank ℂ (Complexified V J) = n := by
    have h2 : 2 * Module.finrank ℂ (Complexified V J) = 2 * n := hfin_pair.2.symm.trans hdim
    omega
  have hJ_orth (u v : V) : ⟪J u, J v⟫ = ⟪u, v⟫ := by
    rw [hJ_skew, hJ_sq, inner_neg_right, neg_neg]
  let T : Complexified V J →ₗ[ℂ] Complexified V J :=
    { toFun := fun u ↦ toComplexified J (J (S (ofComplexified J u)))
      map_add' := fun u v ↦ by
        apply ofComplexified_injective J
        change J (S (ofComplexified J u + ofComplexified J v)) =
          J (S (ofComplexified J u)) + J (S (ofComplexified J v))
        simp only [map_add]
      map_smul' := fun z u ↦ by
        apply ofComplexified_injective J
        have hz : ofComplexified J (z • u) =
            z.re • ofComplexified J u + z.im • J (ofComplexified J u) := rfl
        have hz2 (w : V) :
            ofComplexified J (z • toComplexified J w) = z.re • w + z.im • J w := rfl
        change J (S (ofComplexified J (z • u))) =
          ofComplexified J (z • toComplexified J (J (S (ofComplexified J u))))
        rw [hz, hz2]
        simp only [map_add, map_smul, ← hJS, hJ_sq] }
  have hTsymm : T.IsSymmetric := by
    intro u v
    apply Complex.ext
    · change ⟪J (S (ofComplexified J u)), ofComplexified J v⟫ =
        ⟪ofComplexified J u, J (S (ofComplexified J v))⟫
      rw [hJ_skew, hS_skew, ← hJS (ofComplexified J v), neg_neg]
    · change ⟪J (J (S (ofComplexified J u))), ofComplexified J v⟫ =
        ⟪J (ofComplexified J u), J (S (ofComplexified J v))⟫
      rw [hJ_sq, inner_neg_left, hS_skew, neg_neg, hJ_orth]
  let c : OrthonormalBasis (Fin n) ℂ (Complexified V J) := hTsymm.eigenvectorBasis hn
  let lam : Fin n → ℝ := hTsymm.eigenvalues hn
  let v : Fin n × Fin 2 → V := fun jk ↦
    if jk.2 = 0 then ofComplexified J (c jk.1) else J (ofComplexified J (c jk.1))
  have hc_re (i j : Fin n) :
      ⟪ofComplexified J (c i), ofComplexified J (c j)⟫ = if i = j then 1 else 0 := by
    have hc := c.inner_eq_ite i j
    have hre : ⟪ofComplexified J (c i), ofComplexified J (c j)⟫ = (inner ℂ (c i) (c j)).re := rfl
    rw [hre, hc]
    split_ifs <;> simp
  have hc_im (i j : Fin n) :
      ⟪J (ofComplexified J (c i)), ofComplexified J (c j)⟫ = 0 := by
    have hc := c.inner_eq_ite i j
    have him :
        ⟪J (ofComplexified J (c i)), ofComplexified J (c j)⟫ = (inner ℂ (c i) (c j)).im := rfl
    rw [him, hc]
    split_ifs <;> simp
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b
    · simp [v, hc_re]
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simpa [v, h01, h10] using
        (real_inner_comm (J (ofComplexified J (c j))) (ofComplexified J (c i))).trans (hc_im j i)
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [v, h10, hc_im]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [v, h10, hJ_orth, hc_re]
  have hcard : Fintype.card (Fin n × Fin 2) = Module.finrank ℝ V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdim, mul_comm]
  let bas : Module.Basis (Fin n × Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard
  have hbas : (bas : Fin n × Fin 2 → V) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard
  let e : OrthonormalBasis (Fin n × Fin 2) ℝ V := bas.toOrthonormalBasis (hbas.symm ▸ hv_orth)
  have he0 (j : Fin n) : e (j, 0) = ofComplexified J (c j) := by
    change (bas.toOrthonormalBasis (hbas.symm ▸ hv_orth)) (j, 0) = _
    rw [Module.Basis.coe_toOrthonormalBasis, hbas]
    simp [v]
  have he1 (j : Fin n) : e (j, 1) = J (e (j, 0)) := by
    change (bas.toOrthonormalBasis (hbas.symm ▸ hv_orth)) (j, 1) =
      J ((bas.toOrthonormalBasis (hbas.symm ▸ hv_orth)) (j, 0))
    rw [Module.Basis.coe_toOrthonormalBasis, hbas]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [v, h10]
  have hSe0 (j : Fin n) : S (e (j, 0)) = -(lam j • J (e (j, 0))) := by
    have heig := hTsymm.apply_eigenvectorBasis hn j
    have heigV : J (S (e (j, 0))) = lam j • e (j, 0) := by
      have hc0 := congrArg (ofComplexified J) heig
      rw [he0]
      refine hc0.trans ?_
      change ofComplexified J ((lam j : ℂ) • c j) = lam j • ofComplexified J (c j)
      exact complexified_smul_real J hJ_sq (lam j) (c j)
    have hneg := congrArg J heigV
    rw [hJ_sq, map_smul] at hneg
    rw [← hneg, neg_neg]
  have hSe1 (j : Fin n) : S (J (e (j, 0))) = lam j • e (j, 0) := by
    rw [← hJS (e (j, 0)), hSe0 j, map_neg, map_smul, hJ_sq, smul_neg, neg_neg]
  exact ⟨lam, e, he1, hSe0, hSe1⟩

/-- Adjoint-operator variant of `PaperLib.InnerProductSpace.exists_orthonormalBasis_complex_skew`,
assuming $S + S^\dagger = 0$. -/
theorem exists_orthonormalBasis_complex_skew_adjoint
    {V : Type*} [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n)
    {J S : V →ₗ[ℝ] V}
    (hJ_sq : ∀ v : V, J (J v) = -v)
    (hJ_skew : ∀ u v : V, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJS : ∀ v : V, J (S v) = S (J v))
    (hS_adj : S + LinearMap.adjoint S = 0) :
    ∃ (lam : Fin n → ℝ) (e : OrthonormalBasis (Fin n × Fin 2) ℝ V),
      (∀ j : Fin n, e (j, 1) = J (e (j, 0))) ∧
      (∀ j : Fin n, S (e (j, 0)) = -(lam j • J (e (j, 0)))) ∧
      (∀ j : Fin n, S (J (e (j, 0))) = lam j • e (j, 0)) := by
  have _ := FiniteDimensional.completeSpace ℝ V
  refine exists_orthonormalBasis_complex_skew hdim hJ_sq hJ_skew hJS fun u v ↦ ?_
  have h1 := congrArg (fun L : V →ₗ[ℝ] V ↦ ⟪L u, v⟫) hS_adj
  simp only [LinearMap.add_apply, LinearMap.zero_apply, inner_add_left,
    inner_zero_left, LinearMap.adjoint_inner_left] at h1
  rw [eq_neg_iff_add_eq_zero]
  exact h1

/-- Shifted skew-symmetric complex-linear normal form for arbitrary $c \in \mathbb{R}$,
assuming $\langle D u, v \rangle + \langle u, D v \rangle = 2 c \langle u, v \rangle$. -/
theorem exists_orthonormalBasis_complex_shifted_skew
    {V : Type*} [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n)
    {J D : V →ₗ[ℝ] V} {c : ℝ}
    (hJ_sq : ∀ v : V, J (J v) = -v)
    (hJ_skew : ∀ u v : V, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJD : ∀ v : V, J (D v) = D (J v))
    (hD_adj : ∀ u v : V, ⟪D u, v⟫ + ⟪u, D v⟫ = 2 * c * ⟪u, v⟫) :
    ∃ (lam : Fin n → ℝ) (e : OrthonormalBasis (Fin n × Fin 2) ℝ V),
      (∀ j : Fin n, e (j, 1) = J (e (j, 0))) ∧
      (∀ j : Fin n, D (e (j, 0)) = c • e (j, 0) - lam j • J (e (j, 0))) ∧
      (∀ j : Fin n, D (J (e (j, 0))) = c • J (e (j, 0)) + lam j • e (j, 0)) := by
  let S : V →ₗ[ℝ] V := D - c • LinearMap.id
  have hJS : ∀ v : V, J (S v) = S (J v) := fun v ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, hJD]
  have hS_skew : ∀ u v : V, ⟪S u, v⟫ = -⟪u, S v⟫ := fun u v ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linarith [hD_adj u v]
  obtain ⟨lam, e, he1, hSe0, hSe1⟩ :=
    exists_orthonormalBasis_complex_skew hdim hJ_sq hJ_skew hJS hS_skew
  refine ⟨lam, e, he1, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h0 := hSe0 j
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h0
    calc
      D (e (j, 0)) = (D (e (j, 0)) - c • e (j, 0)) + c • e (j, 0) := by abel
      _ = -(lam j • J (e (j, 0))) + c • e (j, 0) := by rw [h0]
      _ = c • e (j, 0) - lam j • J (e (j, 0)) := by abel
  · have h1 := hSe1 j
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
    calc
      D (J (e (j, 0))) = (D (J (e (j, 0))) - c • J (e (j, 0))) + c • J (e (j, 0)) := by abel
      _ = lam j • e (j, 0) + c • J (e (j, 0)) := by rw [h1]
      _ = c • J (e (j, 0)) + lam j • e (j, 0) := by abel

/-- Adjoint-operator variant of
`PaperLib.InnerProductSpace.exists_orthonormalBasis_complex_shifted_skew`, assuming
$D + D^\dagger = 2 c\,\mathrm{Id}_V$. -/
theorem exists_orthonormalBasis_complex_shifted_skew_adjoint
    {V : Type*} [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n)
    {J D : V →ₗ[ℝ] V} {c : ℝ}
    (hJ_sq : ∀ v : V, J (J v) = -v)
    (hJ_skew : ∀ u v : V, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJD : ∀ v : V, J (D v) = D (J v))
    (hD_adj : D + LinearMap.adjoint D = (2 * c) • LinearMap.id) :
    ∃ (lam : Fin n → ℝ) (e : OrthonormalBasis (Fin n × Fin 2) ℝ V),
      (∀ j : Fin n, e (j, 1) = J (e (j, 0))) ∧
      (∀ j : Fin n, D (e (j, 0)) = c • e (j, 0) - lam j • J (e (j, 0))) ∧
      (∀ j : Fin n, D (J (e (j, 0))) = c • J (e (j, 0)) + lam j • e (j, 0)) := by
  have _ := FiniteDimensional.completeSpace ℝ V
  refine exists_orthonormalBasis_complex_shifted_skew hdim hJ_sq hJ_skew hJD fun u v ↦ ?_
  have h1 := congrArg (fun L : V →ₗ[ℝ] V ↦ ⟪L u, v⟫) hD_adj
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
    real_inner_smul_left, LinearMap.adjoint_inner_left] at h1
  simpa only [real_inner_comm (D v) u] using h1

end InnerProductSpace

namespace LieAlgebra

open _root_.LieAlgebra

/-! ### 2. Kähler Metric Lie Algebras -/

section KahlerDef

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- A *Kähler metric Lie algebra* is a finite-dimensional real metric Lie algebra equipped with an
orthogonal complex structure $J \colon L \to L$ parallel for the algebraic Levi-Civita connection
($\nabla_X (J Y) = J(\nabla_X Y)$). -/
structure IsKahlerLieAlgebra (J : L →ₗ[ℝ] L) : Prop where
  /-- Almost complex property $J^2 = -\mathrm{Id}_L$. -/
  apply_apply : ∀ X : L, J (J X) = -X
  /-- Orthogonality $\langle J X, J Y \rangle = \langle X, Y \rangle$. -/
  inner_map_map : ∀ X Y : L, ⟪J X, J Y⟫ = ⟪X, Y⟫
  /-- Kähler parallelism $\nabla_X (J Y) = J(\nabla_X Y)$. -/
  metricLeviCivita_apply : ∀ X Y : L, metricLeviCivita X (J Y) = J (metricLeviCivita X Y)

/-- Equivalence characterization of `PaperLib.LieAlgebra.IsKahlerLieAlgebra`. -/
@[grind =]
theorem isKahlerLieAlgebra_iff {J : L →ₗ[ℝ] L} :
    IsKahlerLieAlgebra J ↔
      (∀ X : L, J (J X) = -X) ∧
        (∀ X Y : L, ⟪J X, J Y⟫ = ⟪X, Y⟫) ∧
        (∀ X Y : L, metricLeviCivita X (J Y) = J (metricLeviCivita X Y)) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsKahlerLieAlgebra

variable {J : L →ₗ[ℝ] L} (hJ : IsKahlerLieAlgebra J)
include hJ

/-- Skew-adjointness of $J$: $\langle J X, Y \rangle = -\langle X, J Y \rangle$. -/
theorem inner_left (X Y : L) : ⟪J X, Y⟫ = -⟪X, J Y⟫ := by
  have h := hJ.inner_map_map X (J Y)
  rw [hJ.apply_apply, inner_neg_right] at h
  linarith

/-- Symmetric skew-adjointness of $J$: $\langle X, J Y \rangle = -\langle J X, Y \rangle$. -/
theorem inner_right (X Y : L) : ⟪X, J Y⟫ = -⟪J X, Y⟫ := by
  rw [hJ.inner_left, neg_neg]

/-- Every vector is orthogonal to $J X$: $\langle J X, X \rangle = 0$. -/
theorem inner_self (X : L) : ⟪J X, X⟫ = 0 := by
  have h := hJ.inner_left X X
  rw [real_inner_comm X (J X)] at h ⊢
  linarith

/-- Orthogonal linear isometry equivalence induced by the Kähler complex structure $J$. -/
@[expose] def linearIsometryEquiv : L ≃ₗᵢ[ℝ] L :=
  ({ toFun := J
     invFun := -J
     left_inv := fun X ↦ by simp [hJ.apply_apply]
     right_inv := fun X ↦ by simp [hJ.apply_apply]
     map_add' := J.map_add
     map_smul' := J.map_smul } : L ≃ₗ[ℝ] L).isometryOfInner hJ.inner_map_map

/-- Application formula for `IsKahlerLieAlgebra.linearIsometryEquiv`. -/
@[simp, grind =]
theorem linearIsometryEquiv_apply (X : L) : hJ.linearIsometryEquiv X = J X := rfl

/-- Inverse application formula for `IsKahlerLieAlgebra.linearIsometryEquiv`. -/
@[simp, grind =]
theorem linearIsometryEquiv_symm_apply (X : L) : hJ.linearIsometryEquiv.symm X = -J X := rfl

omit hJ in
/-- Negating the complex structure of a Kähler metric Lie algebra yields a Kähler metric Lie
algebra. -/
theorem neg (hJ : IsKahlerLieAlgebra J) : IsKahlerLieAlgebra (-J) where
  apply_apply X := by simp [hJ.apply_apply]
  inner_map_map X Y := by simp [hJ.inner_map_map]
  metricLeviCivita_apply X Y := by simp [hJ.metricLeviCivita_apply]

omit hJ in
/-- Transport of `IsKahlerLieAlgebra` along an isometric Lie algebra equivalence. -/
theorem of_linearIsometryEquiv {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂)
    (he : ∀ X Y : L, e ⁅X, Y⁆ = ⁅e X, e Y⁆) (hJ : IsKahlerLieAlgebra J) :
    IsKahlerLieAlgebra
      ((e.toLinearEquiv : L →ₗ[ℝ] L₂).comp (J.comp (e.symm.toLinearEquiv : L₂ →ₗ[ℝ] L))) where
  apply_apply X := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
      hJ.apply_apply, map_neg, LinearIsometryEquiv.apply_symm_apply]
  inner_map_map X Y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, e.inner_map_map, hJ.inner_map_map,
      e.symm.inner_map_map]
  metricLeviCivita_apply X Y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    have hX : X = e (e.symm X) := (e.apply_symm_apply X).symm
    have hY : Y = e (e.symm Y) := (e.apply_symm_apply Y).symm
    conv_lhs => rw [hX]
    conv_rhs => rw [hX, hY]
    rw [← map_metricLeviCivita e he, ← map_metricLeviCivita e he, hJ.metricLeviCivita_apply,
      e.symm_apply_apply]

/-- Every finite-dimensional Kähler metric Lie algebra has even real dimension. -/
theorem exists_finrank_eq_two_mul : ∃ n : ℕ, Module.finrank ℝ L = 2 * n := by
  have h := (real_finrank_eq_two_mul_complex_finrank J hJ.apply_apply).2
  exact ⟨_, h⟩

end IsKahlerLieAlgebra

end KahlerDef

/-! ### 3. Unimodular Milnor Ricci Identity and Hano–Benson–Gordon Nilpotent Rigidity -/

section NilpotentKahler

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

namespace IsUnimodular

/-- On any unimodular metric Lie algebra, the divergence sum $\sum_i \nabla_{b_i} b_i$ vanishes in
every orthonormal basis $(b_i)_i$. -/
theorem sum_metricLeviCivita_self_eq_zero [IsUnimodular ℝ L] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ L) :
    ∑ i : ι, metricLeviCivita (b i) (b i) = 0 := by
  refine ext_inner_right ℝ fun W ↦ ?_
  rw [sum_inner, inner_zero_left]
  have hterm (i : ι) : ⟪metricLeviCivita (b i) (b i), W⟫ = ⟪b i, ad ℝ L W (b i)⟫ := by
    rw [← eulerArnoldDrift_def, inner_eulerArnoldDrift, ad_apply, real_inner_comm]
  simp_rw [hterm]
  rw [← LinearMap.trace_eq_sum_inner _ b, trace_ad_eq_zero]

/-- **Milnor's unimodular Ricci identity.** For a unimodular finite-dimensional metric Lie algebra
and any orthonormal basis $(b_i)_i$,
$4\,\mathrm{Ric}(U, U) = \sum_{i, j} \langle [b_i, b_j], U \rangle^2
  - \sum_{i, j} (\langle [U, b_i], b_j \rangle + \langle [U, b_j], b_i \rangle)^2$. -/
theorem four_mul_metricRicci_self_eq [IsUnimodular ℝ L] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ L) (U : L) :
    4 * metricRicci U U =
      (∑ i : ι, ∑ j : ι, ⟪⁅b i, b j⁆, U⟫ ^ 2) -
        ∑ i : ι, ∑ j : ι, (⟪⁅U, b i⁆, b j⟫ + ⟪⁅U, b j⁆, b i⟫) ^ 2 := by
  let A : ι → ι → ℝ := fun i j ↦ ⟪⁅b i, b j⁆, U⟫
  let B : ι → ι → ℝ := fun i j ↦ ⟪⁅U, b i⁆, b j⟫
  let S : ι → ι → ℝ := fun i j ↦ B i j + B j i
  have hA_skew (i j : ι) : A j i = -A i j := by
    simp only [A, ← lie_skew (b j) (b i), inner_neg_left]
  have hS_symm (i j : ι) : S j i = S i j := add_comm (B j i) (B i j)
  have h_nabla_bU (i j : ι) : 2 * ⟪metricLeviCivita (b i) U, b j⟫ = -S i j - A i j := by
    rw [two_mul_inner_metricLeviCivita, ← lie_skew (b i) U, inner_neg_left,
      ← lie_skew (b j) (b i), inner_neg_left]
    simp only [B, S, A]
    ring
  have h_nabla_Ub (i j : ι) :
      2 * ⟪metricLeviCivita U (b i), b j⟫ = 2 * B i j - S i j - A i j := by
    have htor : metricLeviCivita U (b i) = metricLeviCivita (b i) U + ⁅U, b i⁆ := by
      rw [← metricLeviCivita_sub_swap U (b i)]
      abel
    rw [htor, inner_add_left, mul_add, h_nabla_bU i j]
    simp only [B]
    ring
  have hsum_first : ∑ i : ι, ⟪b i, metricLeviCivita (b i) (metricLeviCivita U U)⟫ = 0 := by
    have hterm (i : ι) :
        ⟪b i, metricLeviCivita (b i) (metricLeviCivita U U)⟫ =
          -⟪metricLeviCivita (b i) (b i), metricLeviCivita U U⟫ := by
      linarith [inner_metricLeviCivita_add (b i) (b i) (metricLeviCivita U U)]
    simp_rw [hterm, Finset.sum_neg_distrib, ← sum_inner, sum_metricLeviCivita_self_eq_zero b,
      inner_zero_left, neg_zero]
  have hsum_second :
      -4 * ∑ i : ι, ⟪b i, metricLeviCivita U (metricLeviCivita (b i) U)⟫ =
        (∑ i : ι, ∑ j : ι, (S i j + A i j) ^ 2) -
          2 * ∑ i : ι, ∑ j : ι, B i j * (S i j + A i j) := by
    have hterm (i : ι) :
        -4 * ⟪b i, metricLeviCivita U (metricLeviCivita (b i) U)⟫ =
          (∑ j : ι, (S i j + A i j) ^ 2) - 2 * ∑ j : ι, B i j * (S i j + A i j) := by
      have hinn : ⟪b i, metricLeviCivita U (metricLeviCivita (b i) U)⟫ =
          -⟪metricLeviCivita U (b i), metricLeviCivita (b i) U⟫ := by
        linarith [inner_metricLeviCivita_add U (b i) (metricLeviCivita (b i) U)]
      rw [hinn, ← b.sum_inner_mul_inner (metricLeviCivita U (b i)) (metricLeviCivita (b i) U)]
      have hsub : -4 * -∑ j : ι, ⟪metricLeviCivita U (b i), b j⟫ *
            ⟪b j, metricLeviCivita (b i) U⟫ =
          ∑ j : ι, (2 * ⟪metricLeviCivita U (b i), b j⟫) *
            (2 * ⟪metricLeviCivita (b i) U, b j⟫) := by
        rw [neg_mul_neg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm (metricLeviCivita (b i) U) (b j)]
        ring
      rw [hsub]
      simp_rw [h_nabla_Ub, h_nabla_bU]
      have h_split (j : ι) :
          (2 * B i j - S i j - A i j) * (-S i j - A i j) =
            (S i j + A i j) ^ 2 - 2 * (B i j * (S i j + A i j)) := by ring
      simp_rw [h_split, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_third :
      -4 * ∑ i : ι, ⟪b i, metricLeviCivita ⁅b i, U⁆ U⟫ =
        2 * ∑ i : ι, ∑ j : ι, B i j * (-S i j + A i j) := by
    have hsum_left : ∀ (f : ι → L) (Y : L),
        metricLeviCivita (∑ j : ι, f j) Y = ∑ j : ι, metricLeviCivita (f j) Y := by
      intro f Y
      let φ : L →ₗ[ℝ] L :=
        { toFun := fun X ↦ metricLeviCivita X Y
          map_add' := fun _ _ ↦ metricLeviCivita_add_left _ _ Y
          map_smul' := fun _ _ ↦ metricLeviCivita_smul_left _ _ Y }
      exact map_sum φ f Finset.univ
    have hterm (i : ι) :
        -4 * ⟪b i, metricLeviCivita ⁅b i, U⁆ U⟫ =
          2 * ∑ j : ι, B i j * (-S i j + A i j) := by
      have hbr : ⁅b i, U⁆ = -∑ j : ι, B i j • b j := by
        rw [← lie_skew (b i) U]
        congr 1
        simpa only [B, real_inner_comm (b _)] using (b.sum_repr' ⁅U, b i⁆).symm
      rw [hbr, metricLeviCivita_neg_left, hsum_left]
      simp only [metricLeviCivita_smul_left, inner_neg_right, inner_sum, real_inner_smul_right,
        Finset.mul_sum]
      rw [neg_mul_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := h_nabla_bU j i
      rw [hS_symm i j, hA_skew i j] at hj
      calc
        4 * (B i j * ⟪b i, metricLeviCivita (b j) U⟫)
            = 2 * (B i j * (2 * ⟪metricLeviCivita (b j) U, b i⟫)) := by
              rw [real_inner_comm (b i)]; ring
        _ = 2 * (B i j * (-S i j + A i j)) := by rw [hj]; ring
    rw [Finset.mul_sum]
    simp_rw [hterm, ← Finset.mul_sum]
  have hRic : 4 * metricRicci U U =
      (-4 * ∑ i : ι, ⟪b i, metricLeviCivita U (metricLeviCivita (b i) U)⟫) +
        (-4 * ∑ i : ι, ⟪b i, metricLeviCivita ⁅b i, U⁆ U⟫) := by
    rw [metricRicci_eq_sum_inner b]
    simp only [metricCurvature_def, inner_sub_right, Finset.sum_sub_distrib, hsum_first, zero_sub]
    ring
  rw [hRic, hsum_second, hsum_third]
  have hSA_zero : ∑ i : ι, ∑ j : ι, S i j * A i j = 0 := by
    have h1 : ∑ i : ι, ∑ j : ι, S i j * A i j = -∑ i : ι, ∑ j : ι, S i j * A i j := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS_symm j i, hA_skew j i]
      ring
    linarith
  have hBS_eq : 2 * ∑ i : ι, ∑ j : ι, B i j * S i j = ∑ i : ι, ∑ j : ι, S i j ^ 2 := by
    have hswap : ∑ i : ι, ∑ j : ι, B i j * S i j = ∑ i : ι, ∑ j : ι, B j i * S i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp only [S, add_comm]
    have hadd : 2 * ∑ i : ι, ∑ j : ι, B i j * S i j =
        (∑ i : ι, ∑ j : ι, B i j * S i j) + ∑ i : ι, ∑ j : ι, B j i * S i j := by
      rw [two_mul, hswap]
    rw [hadd]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [S]; ring
  have h_exp : (∑ i : ι, ∑ j : ι, (S i j + A i j) ^ 2) =
      (∑ i : ι, ∑ j : ι, S i j ^ 2) + ∑ i : ι, ∑ j : ι, A i j ^ 2 := by
    have hid (i j : ι) : (S i j + A i j) ^ 2 = S i j ^ 2 + A i j ^ 2 + 2 * (S i j * A i j) := by
      ring
    simp only [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hSA_zero, mul_zero, add_zero]
  have h_comb :
      -2 * ∑ i : ι, ∑ j : ι, B i j * (S i j + A i j) +
          2 * ∑ i : ι, ∑ j : ι, B i j * (-S i j + A i j) =
        -2 * ∑ i : ι, ∑ j : ι, S i j ^ 2 := by
    have h1 (i j : ι) : B i j * (S i j + A i j) = B i j * S i j + B i j * A i j := by ring
    have h2 (i j : ι) : B i j * (-S i j + A i j) = -(B i j * S i j) + B i j * A i j := by ring
    simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith [hBS_eq]
  have hgoal :
      ((∑ i : ι, ∑ j : ι, (S i j + A i j) ^ 2) -
          2 * ∑ i : ι, ∑ j : ι, B i j * (S i j + A i j)) +
        2 * ∑ i : ι, ∑ j : ι, B i j * (-S i j + A i j) =
      (∑ i : ι, ∑ j : ι, A i j ^ 2) - ∑ i : ι, ∑ j : ι, S i j ^ 2 := by
    linarith [h_exp, h_comb]
  exact hgoal

/-- Along the center of a unimodular metric Lie algebra,
$\mathrm{Ric}(Z, Z) = \frac{1}{4}\sum_{i, j} \langle [b_i, b_j], Z \rangle^2$. -/
theorem metricRicci_self_eq_of_mem_center [IsUnimodular ℝ L] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ L) {Z : L} (hZ : Z ∈ center ℝ L) :
    metricRicci Z Z = (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, ⟪⁅b i, b j⁆, Z⟫ ^ 2 := by
  have hbr (X : L) : ⁅Z, X⁆ = 0 := by
    rw [← self_module_ker_eq_center, LieModule.mem_ker] at hZ
    exact hZ X
  have h4 := four_mul_metricRicci_self_eq b Z
  simp only [hbr, inner_zero_left, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, sub_zero] at h4
  linarith

/-- Nonnegativity of Ricci curvature along the center of a unimodular metric Lie algebra. -/
theorem metricRicci_self_nonneg_of_mem_center [IsUnimodular ℝ L] {Z : L} (hZ : Z ∈ center ℝ L) :
    0 ≤ metricRicci Z Z := by
  rw [metricRicci_self_eq_of_mem_center (stdOrthonormalBasis ℝ L) hZ]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end IsUnimodular

namespace IsKahlerLieAlgebra

variable {J : L →ₗ[ℝ] L} (hJ : IsKahlerLieAlgebra J)
include hJ

/-- On a Kähler metric Lie algebra, $[L, L]$ is orthogonal to $J(\mathfrak{z}(L))$:
$\langle [X, Y], J Z \rangle = 0$ for all $Z \in \mathfrak{z}(L)$ and $X, Y \in L$. -/
theorem inner_lie_apply_center_eq_zero {Z : L} (hZ : Z ∈ center ℝ L) (X Y : L) :
    ⟪⁅X, Y⁆, J Z⟫ = 0 := by
  rw [← self_module_ker_eq_center, LieModule.mem_ker] at hZ
  have hcyc (A B C : L) :
      ⟪J ⁅A, B⁆, C⟫ = -⟪J B, metricLeviCivita A C⟫ + ⟪J C, metricLeviCivita B A⟫ := by
    rw [← metricLeviCivita_sub_swap A B, map_sub, inner_sub_left, ← hJ.metricLeviCivita_apply,
      ← hJ.metricLeviCivita_apply,
      show ⟪metricLeviCivita A (J B), C⟫ = -⟪J B, metricLeviCivita A C⟫ by
        linarith [inner_metricLeviCivita_add A (J B) C],
      show ⟪metricLeviCivita B (J A), C⟫ = -⟪J C, metricLeviCivita B A⟫ by
        have h1 := inner_metricLeviCivita_add B (J A) C
        have h2 := hJ.inner_left A (metricLeviCivita B C)
        have h3 := inner_metricLeviCivita_add B A (J C)
        rw [← hJ.metricLeviCivita_apply B C] at h2
        rw [real_inner_comm (J C)] at h3
        linarith]
    ring
  have hsum : ⟪J ⁅X, Y⁆, Z⟫ + ⟪J ⁅Y, Z⁆, X⟫ + ⟪J ⁅Z, X⁆, Y⟫ = 0 := by
    rw [hcyc X Y Z, hcyc Y Z X, hcyc Z X Y]
    ring
  have hYZ : ⁅Y, Z⁆ = 0 := by rw [← lie_skew Y Z, hZ Y, neg_zero]
  have hZX : ⁅Z, X⁆ = 0 := hZ X
  rw [hYZ, hZX, map_zero, inner_zero_left, inner_zero_left, add_zero, add_zero] at hsum
  rw [hJ.inner_right, hsum, neg_zero]

/-- On a Kähler metric Lie algebra, the curvature operator commutes with $J$:
$R(X, Y)(J W) = J(R(X, Y) W)$. -/
theorem metricCurvature_apply (X Y W : L) :
    metricCurvature X Y (J W) = J (metricCurvature X Y W) := by
  simp only [metricCurvature_def, hJ.metricLeviCivita_apply, map_sub]

/-- On a Kähler metric Lie algebra, $R(J X, J Y) = R(X, Y)$. -/
theorem metricCurvature_map_map (X Y W : L) :
    metricCurvature (J X) (J Y) W = metricCurvature X Y W := by
  refine ext_inner_right ℝ fun V ↦ ?_
  calc
    ⟪metricCurvature (J X) (J Y) W, V⟫
        = ⟪metricCurvature W V (J X), J Y⟫ := inner_metricCurvature_swap_pairs (J X) (J Y) W V
    _ = ⟪J (metricCurvature W V X), J Y⟫ := by rw [hJ.metricCurvature_apply]
    _ = ⟪metricCurvature W V X, Y⟫ := hJ.inner_map_map _ _
    _ = ⟪metricCurvature X Y W, V⟫ := inner_metricCurvature_swap_pairs W V X Y

/-- On a Kähler metric Lie algebra, $\mathrm{Ric}(J X, J Y) = \mathrm{Ric}(X, Y)$. -/
theorem metricRicci_map_map (X Y : L) : metricRicci (J X) (J Y) = metricRicci X Y := by
  let b := stdOrthonormalBasis ℝ L
  let bJ : OrthonormalBasis (Fin (Module.finrank ℝ L)) ℝ L :=
    b.map hJ.linearIsometryEquiv
  rw [metricRicci_eq_sum_inner bJ, metricRicci_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbJ : bJ i = J (b i) := rfl
  rw [hbJ, hJ.metricCurvature_map_map, hJ.metricCurvature_apply, hJ.inner_map_map]

/-- On a nilpotent Kähler metric Lie algebra, the center is orthogonal to the derived ideal. -/
theorem derivedSeries_one_orthogonal_center_of_isNilpotent [LieRing.IsNilpotent L]
    {Z : L} (hZ : Z ∈ center ℝ L) (X Y : L) : ⟪⁅X, Y⁆, Z⟫ = 0 := by
  have _ : IsUnimodular ℝ L := isUnimodular_of_isNilpotent_of_isReduced ℝ L
  let b := stdOrthonormalBasis ℝ L
  have hJZ_le : metricRicci (J Z) (J Z) ≤ 0 := by
    have h4 := IsUnimodular.four_mul_metricRicci_self_eq b (J Z)
    have hA (i j : Fin (Module.finrank ℝ L)) : ⟪⁅b i, b j⁆, J Z⟫ = 0 :=
      hJ.inner_lie_apply_center_eq_zero hZ (b i) (b j)
    simp only [hA, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_sub] at h4
    have hnn : 0 ≤ ∑ i : Fin (Module.finrank ℝ L), ∑ j : Fin (Module.finrank ℝ L),
        (⟪⁅J Z, b i⁆, b j⟫ + ⟪⁅J Z, b j⁆, b i⟫) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hZ_eq := IsUnimodular.metricRicci_self_eq_of_mem_center b hZ
  have hRic_eq : metricRicci (J Z) (J Z) = metricRicci Z Z := hJ.metricRicci_map_map Z Z
  have hsum_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ L))),
      0 ≤ ∑ j : Fin (Module.finrank ℝ L), ⟪⁅b i, b j⁆, Z⟫ ^ 2 :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_zero : ∑ i : Fin (Module.finrank ℝ L), ∑ j : Fin (Module.finrank ℝ L),
      ⟪⁅b i, b j⁆, Z⟫ ^ 2 = 0 := by
    have hle : ∑ i : Fin (Module.finrank ℝ L), ∑ j : Fin (Module.finrank ℝ L),
        ⟪⁅b i, b j⁆, Z⟫ ^ 2 ≤ 0 := by linarith
    exact le_antisymm hle (Finset.sum_nonneg hsum_nonneg)
  have hb_zero (i j : Fin (Module.finrank ℝ L)) : ⟪⁅b i, b j⁆, Z⟫ = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp hsum_zero i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  rw [← b.sum_repr' X, ← b.sum_repr' Y, sum_lie]
  simp only [lie_sum, smul_lie, lie_smul, sum_inner, real_inner_smul_left, hb_zero, mul_zero,
    Finset.sum_const_zero]

/-- **Hano–Benson–Gordon theorem.** Every finite-dimensional nilpotent Kähler metric Lie algebra is
abelian. -/
theorem isLieAbelian_of_isNilpotent [LieRing.IsNilpotent L] : IsLieAbelian L := by
  have hdisj :
      Disjoint (LieModule.lowerCentralSeries ℝ L L 1) (LieModule.maxTrivSubmodule ℝ L L) := by
    rw [disjoint_iff]
    refine le_bot_iff.mp ?_
    intro Z ⟨hZd, hZc⟩
    have hZc' : Z ∈ center ℝ L := hZc
    have h1_eq : LieModule.lowerCentralSeries ℝ L L 1 = derivedSeries ℝ L 1 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    rw [h1_eq] at hZd
    have hW_mem : Z ∈ Submodule.span ℝ {⁅u, v⁆ | (u : L) (v : L)} := by
      rw [← coe_derivedSeries_one_eq ℝ L]
      exact hZd
    have horth : ∀ W ∈ Submodule.span ℝ {⁅u, v⁆ | (u : L) (v : L)}, ⟪W, Z⟫ = 0 := by
      intro W hW
      induction hW using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨a, b, rfl⟩ := hu
        exact hJ.derivedSeries_one_orthogonal_center_of_isNilpotent hZc' a b
      | zero => exact inner_zero_left Z
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c _ _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact (LieSubmodule.mem_bot Z).mpr (inner_self_eq_zero.mp (horth Z hW_mem))
  exact (LieModule.disjoint_lowerCentralSeries_maxTrivSubmodule_iff ℝ L L).mp hdisj

end IsKahlerLieAlgebra

end NilpotentKahler

/-! ### 4. Kähler and Nilpotent Non-Kähler Witnesses -/

section Witnesses

/-! #### 2D Non-Abelian Solvable Kähler Witness `Affine2Kahler` -/

/-- The two-dimensional non-abelian solvable metric Lie algebra $\mathfrak{aff}(1, \mathbb{R})$
on `EuclideanSpace ℝ (Fin 2)` with bracket $[e_0, e_1] = e_0$, serving as a non-nilpotent Kähler
witness. -/
@[expose] def Affine2Kahler : Type := EuclideanSpace ℝ (Fin 2)

namespace Affine2Kahler

/-- Underlying Euclidean coordinate vector of an element of `Affine2Kahler`. -/
@[expose] def toEuclidean (u : Affine2Kahler) : EuclideanSpace ℝ (Fin 2) := u

/-- Construct an element of `Affine2Kahler` from `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def ofEuclidean (u : EuclideanSpace ℝ (Fin 2)) : Affine2Kahler := u

/-- Cancellation `toEuclidean (ofEuclidean u) = u`. -/
@[simp] theorem toEuclidean_ofEuclidean (u : EuclideanSpace ℝ (Fin 2)) :
    (ofEuclidean u).toEuclidean = u := rfl

/-- Cancellation `ofEuclidean u.toEuclidean = u`. -/
@[simp] theorem ofEuclidean_toEuclidean (u : Affine2Kahler) :
    ofEuclidean u.toEuclidean = u := rfl

@[ext]
theorem ext {u v : Affine2Kahler} (h : ∀ i : Fin 2, u.toEuclidean i = v.toEuclidean i) :
    u = v :=
  PiLp.ext h

instance instNormedLieRing : PaperLib.NormedLieRing Affine2Kahler :=
  let instN : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)) := inferInstance
  let br (u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![u 0 * v 1 - u 1 * v 0, 0]
  { toNormedAddCommGroup := instN
    bracket := fun u v ↦ ofEuclidean (br u.toEuclidean v.toEuclidean)
    add_lie := fun u v w ↦ ext fun i ↦ by
      change (br (u.toEuclidean + v.toEuclidean) w.toEuclidean) i =
        (br u.toEuclidean w.toEuclidean) i + (br v.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_add := fun u v w ↦ ext fun i ↦ by
      change (br u.toEuclidean (v.toEuclidean + w.toEuclidean)) i =
        (br u.toEuclidean v.toEuclidean) i + (br u.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_self := fun u ↦ ext fun i ↦ by
      change (br u.toEuclidean u.toEuclidean) i = 0
      fin_cases i
      · dsimp [br]; ring
      · rfl
    leibniz_lie := fun u v w ↦ ext fun i ↦ by
      change (br u.toEuclidean (br v.toEuclidean w.toEuclidean)) i =
        (br (br u.toEuclidean v.toEuclidean) w.toEuclidean) i +
        (br v.toEuclidean (br u.toEuclidean w.toEuclidean)) i
      fin_cases i <;> · dsimp [br]; ring
    exists_norm_lie_le := by
      let B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearMap.mk₂ ℝ br
          (fun u v w ↦ PiLp.ext fun i ↦ by
            fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring)
          (fun c u v ↦ PiLp.ext fun i ↦ by
            fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul]; dsimp; ring)
          (fun u v w ↦ PiLp.ext fun i ↦ by
            fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring)
          (fun c u v ↦ PiLp.ext fun i ↦ by
            fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul]; dsimp; ring)
      obtain ⟨C, hC, h⟩ :=
        PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B
      exact ⟨C, hC, fun x y ↦ h x.toEuclidean y.toEuclidean⟩ }

instance instInnerProductLieAlgebra : InnerProductLieAlgebra ℝ Affine2Kahler :=
  let instIPS : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)) := inferInstance
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun c u v ↦ ext fun i ↦ by
      fin_cases i
      · change u.toEuclidean 0 * (c * v.toEuclidean 1) -
            u.toEuclidean 1 * (c * v.toEuclidean 0) =
          c * (u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0)
        ring
      · change (0 : ℝ) = c * 0; ring }

/-- `toEuclidean` sends `0` to `0`. -/
@[simp] theorem toEuclidean_zero : (0 : Affine2Kahler).toEuclidean = 0 := rfl

/-- `toEuclidean` preserves addition. -/
@[simp] theorem toEuclidean_add (u v : Affine2Kahler) :
    (u + v).toEuclidean = u.toEuclidean + v.toEuclidean := rfl

/-- `toEuclidean` preserves subtraction. -/
@[simp] theorem toEuclidean_sub (u v : Affine2Kahler) :
    (u - v).toEuclidean = u.toEuclidean - v.toEuclidean := rfl

/-- `toEuclidean` preserves negation. -/
@[simp] theorem toEuclidean_neg (u : Affine2Kahler) :
    (-u).toEuclidean = -u.toEuclidean := rfl

/-- `toEuclidean` preserves scalar multiplication. -/
@[simp] theorem toEuclidean_smul (c : ℝ) (u : Affine2Kahler) :
    (c • u).toEuclidean = c • u.toEuclidean := rfl

/-- First coordinate of the Lie bracket on `Affine2Kahler`. -/
@[simp] theorem toEuclidean_lie_zero (u v : Affine2Kahler) :
    (⁅u, v⁆ : Affine2Kahler).toEuclidean 0 =
      u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0 := rfl

/-- Second coordinate of the Lie bracket on `Affine2Kahler`. -/
@[simp] theorem toEuclidean_lie_one (u v : Affine2Kahler) :
    (⁅u, v⁆ : Affine2Kahler).toEuclidean 1 = 0 := rfl

/-- Inner product on `Affine2Kahler` coincides with the Euclidean inner product. -/
theorem inner_eq_toEuclidean (u v : Affine2Kahler) :
    ⟪u, v⟫ = ⟪u.toEuclidean, v.toEuclidean⟫ := rfl

/-- Linear isometry identifying `Affine2Kahler` with `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def euclideanEquiv : Affine2Kahler ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := toEuclidean, invFun := ofEuclidean, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Affine2Kahler ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).isometryOfInner fun _ _ ↦ rfl

/-- Evaluation of `Affine2Kahler.euclideanEquiv`. -/
@[simp] theorem euclideanEquiv_apply (u : Affine2Kahler) :
    euclideanEquiv u = u.toEuclidean := rfl

/-- Evaluation of `Affine2Kahler.euclideanEquiv.symm`. -/
@[simp] theorem euclideanEquiv_symm_apply (u : EuclideanSpace ℝ (Fin 2)) :
    euclideanEquiv.symm u = ofEuclidean u := rfl

instance instFiniteDimensional : FiniteDimensional ℝ Affine2Kahler :=
  euclideanEquiv.symm.toLinearEquiv.finiteDimensional

instance instNontrivial : Nontrivial Affine2Kahler :=
  inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 2)))

/-- The standard orthogonal complex structure $J(x_0, x_1) = (-x_1, x_0)$ on `Affine2Kahler`. -/
@[expose] def stdJ : Affine2Kahler →ₗ[ℝ] Affine2Kahler where
  toFun u := ofEuclidean (WithLp.toLp 2 ![-u.toEuclidean 1, u.toEuclidean 0])
  map_add' _ _ := ext fun i ↦ by fin_cases i <;> simp [add_comm]
  map_smul' _ _ := ext fun i ↦ by fin_cases i <;> simp

/-- First coordinate of `Affine2Kahler.stdJ`. -/
@[simp] theorem stdJ_apply_zero (u : Affine2Kahler) :
    (stdJ u).toEuclidean 0 = -u.toEuclidean 1 := rfl

/-- Second coordinate of `Affine2Kahler.stdJ`. -/
@[simp] theorem stdJ_apply_one (u : Affine2Kahler) :
    (stdJ u).toEuclidean 1 = u.toEuclidean 0 := rfl

private lemma metricLeviCivita_eq (u v : Affine2Kahler) :
    metricLeviCivita u v =
      ofEuclidean (WithLp.toLp 2 ![u.toEuclidean 0 * v.toEuclidean 1,
        -(u.toEuclidean 0 * v.toEuclidean 0)]) := by
  symm
  rw [eq_metricLeviCivita_iff]
  intro w
  simp only [inner_eq_toEuclidean, toEuclidean_ofEuclidean, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, toEuclidean_lie_zero, toEuclidean_lie_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `Affine2Kahler` equipped with `stdJ` is a Kähler metric Lie algebra. -/
theorem isKahlerLieAlgebra : IsKahlerLieAlgebra stdJ where
  apply_apply u := ext fun i ↦ by fin_cases i <;> simp
  inner_map_map u v := by
    simp only [inner_eq_toEuclidean, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, stdJ_apply_zero, stdJ_apply_one]
    ring
  metricLeviCivita_apply u v := by
    refine ext fun i ↦ ?_
    rw [metricLeviCivita_eq u (stdJ v), metricLeviCivita_eq u v]
    fin_cases i <;> simp

/-- `Affine2Kahler` is non-abelian. -/
theorem not_isLieAbelian : ¬ IsLieAbelian Affine2Kahler := by
  intro h
  let e₀ : Affine2Kahler := ofEuclidean (EuclideanSpace.single 0 1)
  let e₁ : Affine2Kahler := ofEuclidean (EuclideanSpace.single 1 1)
  have h0 := congrArg (fun x : Affine2Kahler ↦ x.toEuclidean 0) (h.trivial e₀ e₁)
  simp only [toEuclidean_lie_zero, toEuclidean_zero, PiLp.zero_apply, e₀, e₁,
    toEuclidean_ofEuclidean, EuclideanSpace.single, PiLp.single_apply] at h0
  norm_num at h0

/-- `Affine2Kahler` is not unimodular. -/
theorem not_isUnimodular : ¬ IsUnimodular ℝ Affine2Kahler := by
  intro h
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).map euclideanEquiv.symm
  have htr := trace_ad_eq_zero ℝ Affine2Kahler (b 1)
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two] at htr
  have hb (i j : Fin 2) : (b i).toEuclidean j = if j = i then 1 else 0 := by
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  have h0 : ⟪b 0, ad ℝ Affine2Kahler (b 1) (b 0)⟫ = -1 := by
    rw [ad_apply, inner_eq_toEuclidean, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, toEuclidean_lie_zero, toEuclidean_lie_one, hb]
    norm_num
  have h1 : ⟪b 1, ad ℝ Affine2Kahler (b 1) (b 1)⟫ = 0 := by
    rw [ad_apply, _root_.lie_self, inner_zero_right]
  linarith

/-- `Affine2Kahler` is not nilpotent (showing sharpness of nilpotency in Hano–Benson–Gordon). -/
theorem not_isNilpotent : ¬ LieRing.IsNilpotent Affine2Kahler :=
  fun _ ↦ not_isUnimodular (isUnimodular_of_isNilpotent_of_isReduced ℝ Affine2Kahler)

end Affine2Kahler

/-! #### 2D Abelian Kähler Witness `Abelian2Kahler` -/

/-- The two-dimensional abelian Kähler metric Lie algebra $\mathbb{R}^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def Abelian2Kahler : Type := EuclideanSpace ℝ (Fin 2)

namespace Abelian2Kahler

/-- Underlying Euclidean coordinate vector of an element of `Abelian2Kahler`. -/
@[expose] def toEuclidean (u : Abelian2Kahler) : EuclideanSpace ℝ (Fin 2) := u

/-- Construct an element of `Abelian2Kahler` from `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def ofEuclidean (u : EuclideanSpace ℝ (Fin 2)) : Abelian2Kahler := u

/-- Cancellation `toEuclidean (ofEuclidean u) = u`. -/
@[simp] theorem toEuclidean_ofEuclidean (u : EuclideanSpace ℝ (Fin 2)) :
    (ofEuclidean u).toEuclidean = u := rfl

/-- Cancellation `ofEuclidean u.toEuclidean = u`. -/
@[simp] theorem ofEuclidean_toEuclidean (u : Abelian2Kahler) :
    ofEuclidean u.toEuclidean = u := rfl

@[ext]
theorem ext {u v : Abelian2Kahler} (h : ∀ i : Fin 2, u.toEuclidean i = v.toEuclidean i) :
    u = v :=
  PiLp.ext h

instance instNormedLieRing : PaperLib.NormedLieRing Abelian2Kahler :=
  let instN : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)) := inferInstance
  { toNormedAddCommGroup := instN
    bracket := fun _ _ ↦ ofEuclidean 0
    add_lie := fun _ _ _ ↦ ext fun i ↦ by
      change (0 : EuclideanSpace ℝ (Fin 2)) i =
        ((0 : EuclideanSpace ℝ (Fin 2)) + 0) i
      simp
    lie_add := fun _ _ _ ↦ ext fun i ↦ by
      change (0 : EuclideanSpace ℝ (Fin 2)) i =
        ((0 : EuclideanSpace ℝ (Fin 2)) + 0) i
      simp
    lie_self := fun _ ↦ ext fun _ ↦ rfl
    leibniz_lie := fun _ _ _ ↦ ext fun i ↦ by
      change (0 : EuclideanSpace ℝ (Fin 2)) i =
        ((0 : EuclideanSpace ℝ (Fin 2)) + 0) i
      simp
    exists_norm_lie_le := ⟨1, one_pos, fun x y ↦ by
      change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤
        1 * ‖x.toEuclidean‖ * ‖y.toEuclidean‖
      simp only [norm_zero, one_mul]
      positivity⟩ }

instance instInnerProductLieAlgebra : InnerProductLieAlgebra ℝ Abelian2Kahler :=
  let instIPS : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)) := inferInstance
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun c _ _ ↦ ext fun i ↦ by
      change (0 : EuclideanSpace ℝ (Fin 2)) i =
        (c • (0 : EuclideanSpace ℝ (Fin 2))) i
      simp }

/-- `toEuclidean` sends `0` to `0`. -/
@[simp] theorem toEuclidean_zero : (0 : Abelian2Kahler).toEuclidean = 0 := rfl

/-- `toEuclidean` preserves addition. -/
@[simp] theorem toEuclidean_add (u v : Abelian2Kahler) :
    (u + v).toEuclidean = u.toEuclidean + v.toEuclidean := rfl

/-- `toEuclidean` preserves subtraction. -/
@[simp] theorem toEuclidean_sub (u v : Abelian2Kahler) :
    (u - v).toEuclidean = u.toEuclidean - v.toEuclidean := rfl

/-- `toEuclidean` preserves negation. -/
@[simp] theorem toEuclidean_neg (u : Abelian2Kahler) :
    (-u).toEuclidean = -u.toEuclidean := rfl

/-- `toEuclidean` preserves scalar multiplication. -/
@[simp] theorem toEuclidean_smul (c : ℝ) (u : Abelian2Kahler) :
    (c • u).toEuclidean = c • u.toEuclidean := rfl

/-- Inner product on `Abelian2Kahler` coincides with the Euclidean inner product. -/
theorem inner_eq_toEuclidean (u v : Abelian2Kahler) :
    ⟪u, v⟫ = ⟪u.toEuclidean, v.toEuclidean⟫ := rfl

instance instIsLieAbelian : IsLieAbelian Abelian2Kahler := ⟨fun _ _ ↦ rfl⟩

/-- Linear isometry identifying `Abelian2Kahler` with `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def euclideanEquiv : Abelian2Kahler ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := toEuclidean, invFun := ofEuclidean, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Abelian2Kahler ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).isometryOfInner fun _ _ ↦ rfl

/-- Evaluation of `Abelian2Kahler.euclideanEquiv`. -/
@[simp] theorem euclideanEquiv_apply (u : Abelian2Kahler) :
    euclideanEquiv u = u.toEuclidean := rfl

/-- Evaluation of `Abelian2Kahler.euclideanEquiv.symm`. -/
@[simp] theorem euclideanEquiv_symm_apply (u : EuclideanSpace ℝ (Fin 2)) :
    euclideanEquiv.symm u = ofEuclidean u := rfl

instance instFiniteDimensional : FiniteDimensional ℝ Abelian2Kahler :=
  euclideanEquiv.symm.toLinearEquiv.finiteDimensional

instance instNontrivial : Nontrivial Abelian2Kahler :=
  inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 2)))

/-- Standard orthogonal complex structure $J(x_0, x_1) = (-x_1, x_0)$ on `Abelian2Kahler`. -/
@[expose] def stdJ : Abelian2Kahler →ₗ[ℝ] Abelian2Kahler where
  toFun u := ofEuclidean (WithLp.toLp 2 ![-u.toEuclidean 1, u.toEuclidean 0])
  map_add' _ _ := ext fun i ↦ by fin_cases i <;> simp [add_comm]
  map_smul' _ _ := ext fun i ↦ by fin_cases i <;> simp

/-- First coordinate of `Abelian2Kahler.stdJ`. -/
@[simp] theorem stdJ_apply_zero (u : Abelian2Kahler) :
    (stdJ u).toEuclidean 0 = -u.toEuclidean 1 := rfl

/-- Second coordinate of `Abelian2Kahler.stdJ`. -/
@[simp] theorem stdJ_apply_one (u : Abelian2Kahler) :
    (stdJ u).toEuclidean 1 = u.toEuclidean 0 := rfl

/-- `Abelian2Kahler` equipped with `stdJ` is a Kähler metric Lie algebra. -/
theorem isKahlerLieAlgebra : IsKahlerLieAlgebra stdJ where
  apply_apply u := ext fun i ↦ by fin_cases i <;> simp
  inner_map_map u v := by
    simp only [inner_eq_toEuclidean, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, stdJ_apply_zero, stdJ_apply_one]
    ring
  metricLeviCivita_apply u v := by
    have h0 (x y : Abelian2Kahler) : metricLeviCivita x y = 0 := by
      symm
      rw [eq_metricLeviCivita_iff]
      intro z
      simp [trivial_lie_zero]
    rw [h0, h0, map_zero]

end Abelian2Kahler

/-! #### 4D Nilpotent Non-Kähler Witness `HeisenbergProdReal` -/

/-- The four-dimensional $2$-step nilpotent non-abelian Lie algebra
$\mathfrak{h}_3 \oplus \mathbb{R}$ on `EuclideanSpace ℝ (Fin 4)` with $[e_0, e_1] = e_2$, which
admits an almost complex structure $J_0^2 = -\mathrm{Id}$ yet admits no Kähler structure for any
inner product. -/
@[expose] def HeisenbergProdReal : Type := EuclideanSpace ℝ (Fin 4)

namespace HeisenbergProdReal

/-- Underlying Euclidean coordinate vector of an element of `HeisenbergProdReal`. -/
@[expose] def toEuclidean (u : HeisenbergProdReal) : EuclideanSpace ℝ (Fin 4) := u

/-- Construct an element of `HeisenbergProdReal` from `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] def ofEuclidean (u : EuclideanSpace ℝ (Fin 4)) : HeisenbergProdReal := u

/-- Cancellation `toEuclidean (ofEuclidean u) = u`. -/
@[simp] theorem toEuclidean_ofEuclidean (u : EuclideanSpace ℝ (Fin 4)) :
    (ofEuclidean u).toEuclidean = u := rfl

/-- Cancellation `ofEuclidean u.toEuclidean = u`. -/
@[simp] theorem ofEuclidean_toEuclidean (u : HeisenbergProdReal) :
    ofEuclidean u.toEuclidean = u := rfl

@[ext]
theorem ext {u v : HeisenbergProdReal} (h : ∀ i : Fin 4, u.toEuclidean i = v.toEuclidean i) :
    u = v :=
  PiLp.ext h

instance instAddCommGroup : AddCommGroup HeisenbergProdReal :=
  inferInstanceAs (AddCommGroup (EuclideanSpace ℝ (Fin 4)))

instance instModule : Module ℝ HeisenbergProdReal :=
  inferInstanceAs (Module ℝ (EuclideanSpace ℝ (Fin 4)))

/-- `toEuclidean` sends `0` to `0`. -/
@[simp] theorem toEuclidean_zero : (0 : HeisenbergProdReal).toEuclidean = 0 := rfl

/-- `toEuclidean` preserves addition. -/
@[simp] theorem toEuclidean_add (u v : HeisenbergProdReal) :
    (u + v).toEuclidean = u.toEuclidean + v.toEuclidean := rfl

/-- `toEuclidean` preserves subtraction. -/
@[simp] theorem toEuclidean_sub (u v : HeisenbergProdReal) :
    (u - v).toEuclidean = u.toEuclidean - v.toEuclidean := rfl

/-- `toEuclidean` preserves negation. -/
@[simp] theorem toEuclidean_neg (u : HeisenbergProdReal) :
    (-u).toEuclidean = -u.toEuclidean := rfl

/-- `toEuclidean` preserves scalar multiplication. -/
@[simp] theorem toEuclidean_smul (c : ℝ) (u : HeisenbergProdReal) :
    (c • u).toEuclidean = c • u.toEuclidean := rfl

instance instLieRing : LieRing HeisenbergProdReal :=
  let br (u v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![0, 0, u 0 * v 1 - u 1 * v 0, 0]
  { bracket := fun u v ↦ ofEuclidean (br u.toEuclidean v.toEuclidean)
    add_lie := fun u v w ↦ ext fun i ↦ by
      change (br (u.toEuclidean + v.toEuclidean) w.toEuclidean) i =
        (br u.toEuclidean w.toEuclidean) i + (br v.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_add := fun u v w ↦ ext fun i ↦ by
      change (br u.toEuclidean (v.toEuclidean + w.toEuclidean)) i =
        (br u.toEuclidean v.toEuclidean) i + (br u.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_self := fun u ↦ ext fun i ↦ by
      change (br u.toEuclidean u.toEuclidean) i = 0
      fin_cases i
      · rfl
      · rfl
      · dsimp [br]; ring
      · rfl
    leibniz_lie := fun u v w ↦ ext fun i ↦ by
      change (br u.toEuclidean (br v.toEuclidean w.toEuclidean)) i =
        (br (br u.toEuclidean v.toEuclidean) w.toEuclidean) i +
        (br v.toEuclidean (br u.toEuclidean w.toEuclidean)) i
      fin_cases i <;> · dsimp [br]; ring }

/-- Coordinate 0 of the Lie bracket on `HeisenbergProdReal`. -/
@[simp] theorem toEuclidean_lie_zero (u v : HeisenbergProdReal) :
    (⁅u, v⁆ : HeisenbergProdReal).toEuclidean 0 = 0 := rfl

/-- Coordinate 1 of the Lie bracket on `HeisenbergProdReal`. -/
@[simp] theorem toEuclidean_lie_one (u v : HeisenbergProdReal) :
    (⁅u, v⁆ : HeisenbergProdReal).toEuclidean 1 = 0 := rfl

/-- Coordinate 2 of the Lie bracket on `HeisenbergProdReal`. -/
@[simp] theorem toEuclidean_lie_two (u v : HeisenbergProdReal) :
    (⁅u, v⁆ : HeisenbergProdReal).toEuclidean 2 =
      u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0 := rfl

/-- Coordinate 3 of the Lie bracket on `HeisenbergProdReal`. -/
@[simp] theorem toEuclidean_lie_three (u v : HeisenbergProdReal) :
    (⁅u, v⁆ : HeisenbergProdReal).toEuclidean 3 = 0 := rfl

instance instLieAlgebra : _root_.LieAlgebra ℝ HeisenbergProdReal where
  lie_smul c u v := ext fun i ↦ by
    fin_cases i
    · simp
    · simp
    · simp; ring
    · simp

/-- `HeisenbergProdReal` is $2$-step nilpotent. -/
instance instIsNilpotent : LieRing.IsNilpotent HeisenbergProdReal := by
  refine LieModule.IsNilpotent.mk (R := ℝ) (M := HeisenbergProdReal) (k := 2) (eq_bot_iff.mpr ?_)
  have h1_coord : ∀ b ∈ LieModule.lowerCentralSeries ℝ HeisenbergProdReal HeisenbergProdReal 1,
      b.toEuclidean 0 = 0 ∧ b.toEuclidean 1 = 0 := by
    let S : Submodule ℝ HeisenbergProdReal :=
      { carrier := {x : HeisenbergProdReal | x.toEuclidean 0 = 0 ∧ x.toEuclidean 1 = 0}
        add_mem' := fun {x y} hx hy ↦
          ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c {x} hx ↦
          ⟨by simp [hx.1], by simp [hx.2]⟩ }
    have hle :
        (LieModule.lowerCentralSeries ℝ HeisenbergProdReal HeisenbergProdReal 1 :
            Submodule ℝ HeisenbergProdReal) ≤ S := by
      have h1 : LieModule.lowerCentralSeries ℝ HeisenbergProdReal HeisenbergProdReal 1 =
          derivedSeries ℝ HeisenbergProdReal 1 := by
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
          derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      rw [h1, coe_derivedSeries_one_eq ℝ HeisenbergProdReal, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      exact ⟨rfl, rfl⟩
    intro b hb
    exact hle hb
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro a _ b hb
  rw [LieSubmodule.mem_bot]
  have hbc := h1_coord b hb
  refine ext fun i ↦ ?_
  fin_cases i <;> simp [hbc.1, hbc.2]

instance instFiniteDimensional : FiniteDimensional ℝ HeisenbergProdReal :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))

instance instNontrivial : Nontrivial HeisenbergProdReal :=
  inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 4)))

/-- `HeisenbergProdReal` is non-abelian: $[e_0, e_1] = e_2 \ne 0$. -/
theorem not_isLieAbelian : ¬ IsLieAbelian HeisenbergProdReal := by
  intro h
  let e₀ : HeisenbergProdReal := ofEuclidean (EuclideanSpace.single 0 1)
  let e₁ : HeisenbergProdReal := ofEuclidean (EuclideanSpace.single 1 1)
  have h2 := congrArg (fun x : HeisenbergProdReal ↦ x.toEuclidean 2) (h.trivial e₀ e₁)
  simp only [toEuclidean_lie_two, toEuclidean_zero, PiLp.zero_apply, e₀, e₁,
    toEuclidean_ofEuclidean, EuclideanSpace.single, PiLp.single_apply] at h2
  norm_num at h2

/-- Standard almost complex structure $J_0(x_0, x_1, x_2, x_3) = (-x_1, x_0, -x_3, x_2)$ on
`HeisenbergProdReal`. -/
@[expose] def stdAlmostComplex : HeisenbergProdReal →ₗ[ℝ] HeisenbergProdReal where
  toFun u := ofEuclidean (WithLp.toLp 2
    ![-u.toEuclidean 1, u.toEuclidean 0, -u.toEuclidean 3, u.toEuclidean 2])
  map_add' _ _ := ext fun i ↦ by fin_cases i <;> simp [add_comm]
  map_smul' _ _ := ext fun i ↦ by fin_cases i <;> simp

/-- Coordinate 0 of `HeisenbergProdReal.stdAlmostComplex`. -/
@[simp] theorem stdAlmostComplex_apply_zero (u : HeisenbergProdReal) :
    (stdAlmostComplex u).toEuclidean 0 = -u.toEuclidean 1 := rfl

/-- Coordinate 1 of `HeisenbergProdReal.stdAlmostComplex`. -/
@[simp] theorem stdAlmostComplex_apply_one (u : HeisenbergProdReal) :
    (stdAlmostComplex u).toEuclidean 1 = u.toEuclidean 0 := rfl

/-- Coordinate 2 of `HeisenbergProdReal.stdAlmostComplex`. -/
@[simp] theorem stdAlmostComplex_apply_two (u : HeisenbergProdReal) :
    (stdAlmostComplex u).toEuclidean 2 = -u.toEuclidean 3 := rfl

/-- Coordinate 3 of `HeisenbergProdReal.stdAlmostComplex`. -/
@[simp] theorem stdAlmostComplex_apply_three (u : HeisenbergProdReal) :
    (stdAlmostComplex u).toEuclidean 3 = u.toEuclidean 2 := rfl

/-- $J_0^2 = -\mathrm{Id}$ on `HeisenbergProdReal`. -/
theorem stdAlmostComplex_sq (u : HeisenbergProdReal) :
    stdAlmostComplex (stdAlmostComplex u) = -u := by
  refine ext fun i ↦ ?_
  fin_cases i <;> simp

/-- For every inner-product form $g$ and every linear operator $J$ on
$\mathfrak{h}_3 \oplus \mathbb{R}$, the metric Lie algebra
$(\mathfrak{h}_3 \oplus \mathbb{R}, g, J)$ is not Kähler. -/
theorem not_isKahlerLieAlgebra (g : LinearMap.BilinForm ℝ HeisenbergProdReal)
    (hg : IsInnerProductForm g)
    (J : WithMetricForm HeisenbergProdReal g hg →ₗ[ℝ] WithMetricForm HeisenbergProdReal g hg) :
    ¬ IsKahlerLieAlgebra J := by
  intro hJ
  have _ : LieRing.IsNilpotent (WithMetricForm HeisenbergProdReal g hg) :=
    (withMetricFormEquiv g hg).nilpotent_iff_equiv_nilpotent.mpr inferInstance
  have hab : IsLieAbelian (WithMetricForm HeisenbergProdReal g hg) :=
    hJ.isLieAbelian_of_isNilpotent
  apply not_isLieAbelian
  refine ⟨fun u v ↦ ?_⟩
  have h0 := hab.trivial (toWithMetricForm g hg u) (toWithMetricForm g hg v)
  exact toWithMetricForm_injective g hg
    (by simpa only [toWithMetricForm_lie, toWithMetricForm_zero] using h0)

end HeisenbergProdReal

end Witnesses

end LieAlgebra

end PaperLib
