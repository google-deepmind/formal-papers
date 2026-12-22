module

public import PaperLib.Analysis.OperatorSystem.Basic

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Effros–Winkler Separation and Choi–Effros Realization for Abstract Operator Systems

This module develops the separation and Hilbert-space realization theorems for finite-dimensional
abstract operator systems (`OperatorSystemOrder`):
- **Effros–Winkler separation**: any matrix element `B ∉ C.cone t` outside a level cone of a
  finite-dimensional abstract operator system `C` can be separated from `C` by a finite-dimensional
  free spectrahedron `S ≥ C` (`OperatorSystemOrder.exists_freeSpectrahedron_separating`).
- **Outer free-spectrahedral approximation**: every finite-dimensional abstract operator system
  coincides levelwise with the intersection of all free spectrahedra containing it
  (`OperatorSystemOrder.sInf_freeSpectrahedra_eq`).
- **Choi–Effros realization**: every finite-dimensional abstract operator system equipped with an
  interior order unit `u ∈ interior C.levelOneCone` admits a concrete unital `⋆`-linear complete
  order embedding into bounded operators on a separable `ℓ²` Hilbert direct sum of
  finite-dimensional Euclidean spaces (`OperatorSystemOrder.exists_realization`).

## Main declarations

- `OperatorSystemOrder.exists_freeSpectrahedron_separating`: Effros–Winkler separation of points
  outside level cones by dominating free spectrahedra.
- `OperatorSystemOrder.sInf_freeSpectrahedra_eq`: levelwise characterization of any
  finite-dimensional abstract operator system as the intersection of dominating free spectrahedra.
- `OperatorSystemOrder.exists_realization`: Choi–Effros Hilbert-space realization theorem.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Kronecker Matrix
  OperatorSystemOrder Topology

namespace OperatorSystemOrder

/-! ### Section 1: Effros–Winkler Separation and Choi–Effros Realization -/

section EffrosWinkler

private def saRealPart {E : Type*} [AddCommGroup E] [Module ℂ E] [StarAddMonoid E]
    [StarModule ℂ E] (x : E) : selfAdjoint E :=
  ⟨(2⁻¹ : ℂ) • (x + star x), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, add_comm]; congr 1; simp⟩

private def saImagPart {E : Type*} [AddCommGroup E] [Module ℂ E] [StarAddMonoid E]
    [StarModule ℂ E] (x : E) : selfAdjoint E :=
  ⟨(-(2⁻¹ : ℂ) * Complex.I) • (x - star x), by
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = -(-(2⁻¹ : ℂ) * Complex.I) := by simp [Complex.conj_I]
    rw [selfAdjoint.mem_iff, star_smul, star_sub, star_star, hc, neg_smul, ← smul_neg, neg_sub]⟩

private lemma eq_saRealPart_add_I_smul_saImagPart {E : Type*} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (x : E) :
    x = (saRealPart x : E) + Complex.I • (saImagPart x : E) := by
  have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
    rw [show Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]; ring
  have hhalf (y : E) : (2⁻¹ : ℂ) • y + (2⁻¹ : ℂ) • y = y := by rw [← add_smul]; norm_num
  simp only [saRealPart, saImagPart, smul_add, smul_sub, smul_smul, hI]
  exact (hhalf x).symm.trans (by abel)

private lemma saParts_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [StarAddMonoid E]
    [StarModule ℂ E] (x : E) : (saRealPart x = 0 ∧ saImagPart x = 0) ↔ x = 0 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hx ↦ ⟨?_, ?_⟩⟩
  · rw [eq_saRealPart_add_I_smul_saImagPart x, h1, h2]; simp
  · subst hx; ext; simp [saRealPart]
  · subst hx; ext; simp [saImagPart]

private def complexifySelfAdjointFunctional {E : Type*} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (ψ₀ : selfAdjoint E →ₗ[ℝ] ℝ) : E →ₗ[ℂ] ℂ where
  toFun x := (ψ₀ (saRealPart x) : ℂ) + Complex.I * (ψ₀ (saImagPart x) : ℂ)
  map_add' x y := by
    have h1 : saRealPart (x + y) = saRealPart x + saRealPart y := by
      ext; simp [saRealPart, star_add, smul_add]; abel
    have h2 : saImagPart (x + y) = saImagPart x + saImagPart y := by
      ext; simp [saImagPart, star_add, smul_sub]; abel
    rw [h1, h2, map_add, map_add, Complex.ofReal_add, Complex.ofReal_add]; ring
  map_smul' c x := by
    have hreal (r : ℝ) (y : E) :
        (ψ₀ (saRealPart ((r : ℂ) • y)) : ℂ) + Complex.I * (ψ₀ (saImagPart ((r : ℂ) • y)) : ℂ) =
          (r : ℂ) * ((ψ₀ (saRealPart y) : ℂ) + Complex.I * (ψ₀ (saImagPart y) : ℂ)) := by
      have hr1 : saRealPart ((r : ℂ) • y) = r • saRealPart y := by
        ext; change (2⁻¹ : ℂ) • ((r : ℂ) • y + star ((r : ℂ) • y)) =
          (r : ℂ) • ((2⁻¹ : ℂ) • (y + star y))
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]
      have hr2 : saImagPart ((r : ℂ) • y) = r • saImagPart y := by
        ext; change (-(2⁻¹ : ℂ) * Complex.I) • ((r : ℂ) • y - star ((r : ℂ) • y)) =
          (r : ℂ) • ((-(2⁻¹ : ℂ) * Complex.I) • (y - star y))
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub, smul_comm]
      rw [hr1, hr2, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_mul]; ring
    have hI (y : E) :
        (ψ₀ (saRealPart (Complex.I • y)) : ℂ) + Complex.I * (ψ₀ (saImagPart (Complex.I • y)) : ℂ) =
          Complex.I * ((ψ₀ (saRealPart y) : ℂ) + Complex.I * (ψ₀ (saImagPart y) : ℂ)) := by
      have hi1 : saRealPart (Complex.I • y) = -saImagPart y := by
        ext; simp only [saRealPart, saImagPart, AddSubgroup.coe_neg, star_smul, Complex.star_def,
          Complex.conj_I, smul_add, smul_sub, smul_smul]
        have ha1 : (2⁻¹ : ℂ) * Complex.I = -(-(2⁻¹ : ℂ) * Complex.I) := by ring
        have ha2 : (2⁻¹ : ℂ) * (-Complex.I) = (-(2⁻¹ : ℂ) * Complex.I) := by ring
        rw [ha1, ha2, neg_smul, neg_sub, sub_eq_neg_add]
      have hi2 : saImagPart (Complex.I • y) = saRealPart y := by
        ext; simp only [saRealPart, saImagPart, star_smul, Complex.star_def, Complex.conj_I,
          smul_sub, smul_add, smul_smul]
        have hc1 : (-(2⁻¹ : ℂ) * Complex.I) * Complex.I = (2⁻¹ : ℂ) := by
          rw [mul_assoc, Complex.I_mul_I]; ring
        have hc2 : (-(2⁻¹ : ℂ) * Complex.I) * (-Complex.I) = -(2⁻¹ : ℂ) := by
          rw [mul_neg, mul_assoc, Complex.I_mul_I]; ring
        rw [hc1, hc2, neg_smul, sub_neg_eq_add]
      rw [hi1, hi2, map_neg, Complex.ofReal_neg]
      calc -(ψ₀ (saImagPart y) : ℂ) + Complex.I * (ψ₀ (saRealPart y) : ℂ)
          = Complex.I * (ψ₀ (saRealPart y) : ℂ) +
              (Complex.I * Complex.I) * (ψ₀ (saImagPart y) : ℂ) := by rw [Complex.I_mul_I]; ring
        _ = Complex.I * ((ψ₀ (saRealPart y) : ℂ) + Complex.I * (ψ₀ (saImagPart y) : ℂ)) := by ring
    have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
      simpa [mul_comm] using (Complex.re_add_im c).symm
    conv_lhs => rw [hc, add_smul, mul_smul]
    have h1 : saRealPart ((c.re : ℂ) • x + Complex.I • ((c.im : ℂ) • x)) =
        saRealPart ((c.re : ℂ) • x) + saRealPart (Complex.I • ((c.im : ℂ) • x)) := by
      ext; simp [saRealPart, star_add, smul_add]; abel
    have h2 : saImagPart ((c.re : ℂ) • x + Complex.I • ((c.im : ℂ) • x)) =
        saImagPart ((c.re : ℂ) • x) + saImagPart (Complex.I • ((c.im : ℂ) • x)) := by
      ext; simp [saImagPart, star_add, smul_sub]; abel
    rw [h1, h2, map_add, map_add, Complex.ofReal_add, Complex.ofReal_add]
    calc ((ψ₀ (saRealPart ((c.re : ℂ) • x)) : ℂ) +
            (ψ₀ (saRealPart (Complex.I • ((c.im : ℂ) • x))) : ℂ)) +
          Complex.I * ((ψ₀ (saImagPart ((c.re : ℂ) • x)) : ℂ) +
            (ψ₀ (saImagPart (Complex.I • ((c.im : ℂ) • x))) : ℂ))
        = ((ψ₀ (saRealPart ((c.re : ℂ) • x)) : ℂ) +
            Complex.I * (ψ₀ (saImagPart ((c.re : ℂ) • x)) : ℂ)) +
          ((ψ₀ (saRealPart (Complex.I • ((c.im : ℂ) • x))) : ℂ) +
            Complex.I * (ψ₀ (saImagPart (Complex.I • ((c.im : ℂ) • x))) : ℂ)) := by ring
      _ = c • ((ψ₀ (saRealPart x) : ℂ) + Complex.I * (ψ₀ (saImagPart x) : ℂ)) := by
          rw [hreal c.re x, hI ((c.im : ℂ) • x), hreal c.im x]
          simp only [smul_eq_mul]; conv_rhs => rw [hc]
          ring

private lemma complexifySelfAdjointFunctional_selfAdjoint {E : Type*} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (ψ₀ : selfAdjoint E →ₗ[ℝ] ℝ) (x : selfAdjoint E) :
    complexifySelfAdjointFunctional ψ₀ (x : E) = (ψ₀ x : ℂ) := by
  have h1 : saRealPart (x : E) = x := by
    ext; simp only [saRealPart, x.prop.star_eq, ← two_smul ℂ (x : E), smul_smul]; norm_num
  have h2 : saImagPart (x : E) = 0 := by ext; simp [saImagPart, x.prop.star_eq]
  simp [complexifySelfAdjointFunctional, h1, h2]

private lemma complexifySelfAdjointFunctional_star {E : Type*} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (ψ₀ : selfAdjoint E →ₗ[ℝ] ℝ) (x : E) :
    complexifySelfAdjointFunctional ψ₀ (star x) = star (complexifySelfAdjointFunctional ψ₀ x) := by
  have h1 : saRealPart (star x) = saRealPart x := by ext; simp [saRealPart, star_star, add_comm]
  have h2 : saImagPart (star x) = -saImagPart x := by
    ext; simp [saImagPart, star_star, smul_sub]
  simp [complexifySelfAdjointFunctional, h1, h2, Complex.conj_I]

private def stinespringMatrixMap {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    [StarModule ℂ V] {t : ℕ} (ψ₀ : selfAdjoint (Matrix (Fin t) (Fin t) V) →ₗ[ℝ] ℝ) :
    V →ₗ[ℂ] Matrix (Fin t) (Fin t) ℂ where
  toFun v := Matrix.of fun p q ↦ complexifySelfAdjointFunctional ψ₀ (Matrix.single p q v)
  map_add' _ _ := by ext p q; simp [Matrix.single_add, map_add]
  map_smul' c v := by
    ext p q
    have hsmul : Matrix.single p q (c • v) = c • Matrix.single p q v := by
      ext a b; by_cases ha : p = a <;> by_cases hb : q = b <;> simp [ha, hb]
    simp only [Matrix.of_apply, hsmul, map_smul, Matrix.smul_apply, RingHom.id_apply]

private lemma stinespringMatrixMap_star {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    [StarModule ℂ V] {t : ℕ} (ψ₀ : selfAdjoint (Matrix (Fin t) (Fin t) V) →ₗ[ℝ] ℝ) (v : V) :
    stinespringMatrixMap ψ₀ (star v) = (stinespringMatrixMap ψ₀ v)ᴴ := by
  ext p q
  have hsingle : Matrix.single p q (star v) = star (Matrix.single q p v) := by
    ext a b
    change Matrix.single p q (star v) a b = star (Matrix.single q p v b a)
    by_cases ha : p = a <;> by_cases hb : q = b <;> simp [ha, hb]
  simp only [stinespringMatrixMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.conjTranspose_apply, hsingle, complexifySelfAdjointFunctional_star]

private lemma stinespringMatrixMap_quad_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [StarAddMonoid V] [StarModule ℂ V] {t s : ℕ}
    (ψ₀ : selfAdjoint (Matrix (Fin t) (Fin t) V) →ₗ[ℝ] ℝ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (w : Fin s × Fin t → ℂ) :
    (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin t, ∑ j : Fin t,
        star (w (p, i)) * stinespringMatrixMap ψ₀ ((A : Matrix (Fin s) (Fin s) V) p q) i j *
          w (q, j)) =
      (ψ₀ (Matrix.hermCongr (Matrix.of fun p i ↦ w (p, i)) A) : ℂ) := by
  rw [← complexifySelfAdjointFunctional_selfAdjoint ψ₀]
  have hsingle_row {i a b : Fin t} (v : V) (hi : i ≠ a) (j : Fin t) :
      Matrix.single i j v a b = 0 := Matrix.single_apply_of_row_ne hi j b v
  have hsingle_col {j a b : Fin t} (v : V) (hj : j ≠ b) :
      Matrix.single a j v a b = 0 := Matrix.single_apply_of_col_ne a a hj v
  have hmat : (Matrix.hermCongr (Matrix.of fun p i ↦ w (p, i)) A : Matrix (Fin t) (Fin t) V) =
      ∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin t, ∑ j : Fin t,
        (star (w (p, i)) * w (q, j)) • Matrix.single i j ((A : Matrix (Fin s) (Fin s) V) p q) := by
    ext a b
    simp only [Matrix.hermCongr_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hsingle_row _ hi j, smul_zero])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
      Finset.sum_eq_single b (fun j _ hj ↦ by
        rw [hsingle_col _ hj, smul_zero])
        (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Matrix.single_apply_same]
  rw [hmat, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]; simp [stinespringMatrixMap]; ring

private def flatBlockMat {V : Type*} {s r : ℕ} (φ₀ : V → Matrix (Fin r) (Fin r) ℂ)
    (A : Matrix (Fin s) (Fin s) V) : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ :=
  Matrix.of fun pi qj ↦ φ₀ (A pi.1 qj.1) pi.2 qj.2

private lemma isHermitian_flatBlockMat {V : Type*} [AddCommGroup V] [StarAddMonoid V] {r : ℕ}
    (φ₀ : V → Matrix (Fin r) (Fin r) ℂ) (hstar : ∀ v, φ₀ (star v) = (φ₀ v)ᴴ) {s : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    (flatBlockMat φ₀ (A : Matrix (Fin s) (Fin s) V)).IsHermitian := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp only [Matrix.conjTranspose_apply, flatBlockMat, Matrix.of_apply]
  have hpq := Matrix.star_apply_of_selfAdjoint A q p
  have hst := congrFun (congrFun (hstar ((A : Matrix (Fin s) (Fin s) V) q p)) i) j
  rw [hpq, Matrix.conjTranspose_apply] at hst; exact hst.symm

private lemma star_dotProduct_flatBlockMat_mulVec {V : Type*} {s r : ℕ}
    (φ₀ : V → Matrix (Fin r) (Fin r) ℂ) (A : Matrix (Fin s) (Fin s) V)
    (w : Fin s × Fin r → ℂ) :
    star w ⬝ᵥ (flatBlockMat φ₀ A *ᵥ w) =
      ∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin r, ∑ j : Fin r,
        star (w (p, i)) * φ₀ (A p q) i j * w (q, j) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, flatBlockMat, Matrix.of_apply,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma flatBlockMat_posSemidef_of_quad {V : Type*} [AddCommGroup V] [Module ℂ V]
    [StarAddMonoid V] {r : ℕ} (φ₀ : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (hstar : ∀ v, φ₀ (star v) = (φ₀ v)ᴴ) {s : ℕ} (A : selfAdjoint (Matrix (Fin s) (Fin s) V))
    (hquad : ∀ w : Fin s × Fin r → ℂ,
      0 ≤ (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin r, ∑ j : Fin r,
        star (w (p, i)) * φ₀ ((A : Matrix (Fin s) (Fin s) V) p q) i j * w (q, j)).re ∧
        (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin r, ∑ j : Fin r,
          star (w (p, i)) * φ₀ ((A : Matrix (Fin s) (Fin s) V) p q) i j * w (q, j)).im = 0) :
    (flatBlockMat φ₀ (A : Matrix (Fin s) (Fin s) V)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_flatBlockMat φ₀ hstar A, fun w ↦ ?_⟩
  rw [star_dotProduct_flatBlockMat_mulVec]
  exact Complex.le_def.mpr ⟨(hquad w).1, (hquad w).2.symm⟩

private lemma exists_faithful_pos_matrix_map {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) :
    ∃ (m : ℕ) (φ_fid : V →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ),
      Function.Injective φ_fid ∧ (∀ v, φ_fid (star v) = (φ_fid v)ᴴ) ∧
        ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)), A ∈ C.cone s →
          (flatBlockMat φ_fid (A : Matrix (Fin s) (Fin s) V)).PosSemidef := by
  classical
  let _ : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let _ : FiniteDimensional ℝ (selfAdjoint V) :=
    FiniteDimensional.of_injective (selfAdjoint.submodule ℝ V).subtype Subtype.val_injective
  let d : ℕ := Module.finrank ℝ (selfAdjoint V)
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin d) ℝ (selfAdjoint V)) :=
    ⟨Module.finBasis ℝ (selfAdjoint V)⟩
  let eE : selfAdjoint V ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.toContinuousLinearEquiv (b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm)
  let KE : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    C.levelOneCone.comap eE.symm.toContinuousLinearMap
  have hKE_sal : KE.IsSalient :=
    C.isRegular_levelOneCone.isSalient.comap_of_injective eE.symm.injective
  have hdual_sol : (ProperCone.innerDual (KE : Set (EuclideanSpace ℝ (Fin d)))).IsSolid :=
    ProperCone.isSolid_innerDual_iff_isSalient.mpr hKE_sal
  let m : ℕ := Fintype.card (Fin d × Bool)
  obtain ⟨e⟩ : Nonempty (Fin m ≃ Fin d × Bool) := ⟨(Fintype.equivFin (Fin d × Bool)).symm⟩
  have hdecomp : ∀ k : Fin d, ∃ (y₁ y₂ : EuclideanSpace ℝ (Fin d)),
      y₁ ∈ ProperCone.innerDual (KE : Set _) ∧ y₂ ∈ ProperCone.innerDual (KE : Set _) ∧
        EuclideanSpace.single k (1 : ℝ) = y₁ - y₂ := fun k ↦ by
    obtain ⟨u, hu, w, hw, heq⟩ :=
      hdual_sol.exists_mem_interior_sub_mem (EuclideanSpace.single k (1 : ℝ))
    exact ⟨u, w, interior_subset hu, hw, heq⟩
  choose y₁ y₂ hy₁ hy₂ hb_eq using hdecomp
  let yFam : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦
    match e j with | (k, true) => y₁ k | (k, false) => y₂ k
  have hyFam_nonneg (j : Fin m) (x : selfAdjoint V) (hx : x ∈ C.levelOneCone) :
      0 ≤ inner ℝ (yFam j) (eE x) := by
    have hxE : eE x ∈ KE := by change eE.symm (eE x) ∈ C.levelOneCone; simpa using hx
    dsimp only [yFam]
    rcases e j with ⟨k, _ | _⟩
    · rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp (hy₂ k) hxE
    · rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp (hy₁ k) hxE
  let ψFam (j : Fin m) : selfAdjoint V →ₗ[ℝ] ℝ :=
    (innerSL ℝ (yFam j)).toLinearMap.comp eE.toLinearMap
  let F : Fin m → V →ₗ[ℂ] ℂ := fun j ↦ complexifySelfAdjointFunctional (ψFam j)
  let φ_fid : V →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun v ↦ Matrix.diagonal fun j ↦ F j v
      map_add' := fun _ _ ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_smul' := fun _ _ ↦ by ext i j; by_cases hij : i = j <;> simp [hij] }
  have hstar_fid : ∀ v, φ_fid (star v) = (φ_fid v)ᴴ := fun v ↦ by
    ext i j; simp only [φ_fid, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [F, complexifySelfAdjointFunctional_star]
    · simp [hij, Ne.symm hij]
  refine ⟨m, φ_fid, ?_, hstar_fid, fun s A hA ↦
    flatBlockMat_posSemidef_of_quad φ_fid hstar_fid A fun w ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro v hv
    have hx_zero (x : selfAdjoint V) (hx : ∀ j, ψFam j x = 0) : x = 0 := by
      refine eE.injective ((map_zero eE).symm ▸ (WithLp.ext_iff 2).mpr (funext fun k ↦ ?_))
      have hk : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (eE x) = 0 := by
        rw [hb_eq k, inner_sub_left]
        have h1 : inner ℝ (y₁ k) (eE x) = 0 := by
          simpa [ψFam, yFam, e.apply_symm_apply] using hx (e.symm (k, true))
        have h2 : inner ℝ (y₂ k) (eE x) = 0 := by
          simpa [ψFam, yFam, e.apply_symm_apply] using hx (e.symm (k, false))
        rw [h1, h2, sub_self]
      simpa [PiLp.inner_apply] using hk
    have hF0 (j : Fin m) : F j v = 0 := by simpa [φ_fid] using congrFun (congrFun hv j) j
    exact (saParts_eq_zero_iff v).mp
      ⟨hx_zero _ fun j ↦ by
         simpa [F, complexifySelfAdjointFunctional] using congrArg Complex.re (hF0 j),
       hx_zero _ fun j ↦ by
         simpa [F, complexifySelfAdjointFunctional] using congrArg Complex.im (hF0 j)⟩
  · have hsum_j : (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin m, ∑ j : Fin m,
        star (w (p, i)) * φ_fid ((A : Matrix (Fin s) (Fin s) V) p q) i j * w (q, j)) =
        ∑ j : Fin m, (ψFam j (Matrix.hermOneContinuousLinearEquiv
          (Matrix.hermCongr (Matrix.of fun p _ ↦ w (p, j)) A)) : ℂ) := by
      trans ∑ p : Fin s, ∑ q : Fin s, ∑ j : Fin m,
          star (w (p, j)) * F j ((A : Matrix (Fin s) (Fin s) V) p q) * w (q, j)
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [φ_fid, hij])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [φ_fid]
      · trans ∑ p : Fin s, ∑ j : Fin m, ∑ q : Fin s,
            star (w (p, j)) * F j ((A : Matrix (Fin s) (Fin s) V) p q) * w (q, j)
        · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : (Matrix.hermOneContinuousLinearEquiv
              (Matrix.hermCongr (Matrix.of fun p _ ↦ w (p, j)) A) : V) =
              ∑ p : Fin s, ∑ q : Fin s,
                (star (w (p, j)) * w (q, j)) • (A : Matrix (Fin s) (Fin s) V) p q := rfl
          have h2 := congrArg (complexifySelfAdjointFunctional (ψFam j)) h1
          rw [complexifySelfAdjointFunctional_selfAdjoint] at h2
          rw [h2, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [map_smul, smul_eq_mul]; simp only [F]; ring
    rw [hsum_j, Complex.re_sum, Complex.im_sum]
    exact ⟨Finset.sum_nonneg fun j _ ↦ by
        simpa [ψFam] using hyFam_nonneg j _ (C.hermCongr_mem hA (Matrix.of fun p _ ↦ w (p, j))),
      Finset.sum_eq_zero fun _ _ ↦ by simp⟩

/-- Positivity equivalence between a Euclidean operator pencil `v ↦ toEuclideanCLM (φ₁ v)` and the
flattened block matrix `flatBlockMat φ₂` when `φ₁` and `φ₂` are mutually congruent. -/
private lemma cstarMatrix_toEuclideanCLM_nonneg_iff_flatBlockMat {V : Type*} [AddCommGroup V]
    [Module ℂ V] [StarAddMonoid V] {r₁ r₂ : ℕ}
    (φ₁ : V →ₗ[ℂ] Matrix (Fin r₁) (Fin r₁) ℂ) (φ₂ : V →ₗ[ℂ] Matrix (Fin r₂) (Fin r₂) ℂ)
    (hstar₂ : ∀ v, φ₂ (star v) = (φ₂ v)ᴴ)
    (C₁ : Matrix (Fin r₂) (Fin r₁) ℂ) (C₂ : Matrix (Fin r₁) (Fin r₂) ℂ)
    (h₁₂ : ∀ v, φ₁ v = C₁ᴴ * φ₂ v * C₁) (h₂₁ : ∀ v, φ₂ v = C₂ᴴ * φ₁ v * C₂)
    (φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₁)))
    (hφ : ∀ v, φ v = Matrix.toEuclideanCLM (𝕜 := ℂ) (φ₁ v))
    (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    0 ≤ CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ) ↔
      (flatBlockMat φ₂ (A : Matrix (Fin s) (Fin s) V)).PosSemidef := by
  rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [isHermitian_flatBlockMat φ₂ hstar₂ A, true_and]
  have hquad_eq {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℂ) (M : V →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ)
      (N : V →ₗ[ℂ] Matrix (Fin a) (Fin a) ℂ) (hMN : ∀ v, M v = Kᴴ * N v * K)
      (w : Fin s × Fin b → ℂ) :
      (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin b, ∑ j : Fin b,
          star (w (p, i)) * M ((A : Matrix (Fin s) (Fin s) V) p q) i j * w (q, j)) =
        star (fun pk : Fin s × Fin a ↦ ∑ i : Fin b, K pk.2 i * w (pk.1, i)) ⬝ᵥ
          (flatBlockMat N (A : Matrix (Fin s) (Fin s) V) *ᵥ
            fun pk : Fin s × Fin a ↦ ∑ i : Fin b, K pk.2 i * w (pk.1, i)) := by
    have hRHS_exp : star (fun pk : Fin s × Fin a ↦ ∑ i : Fin b, K pk.2 i * w (pk.1, i)) ⬝ᵥ
        (flatBlockMat N (A : Matrix (Fin s) (Fin s) V) *ᵥ
          fun pk : Fin s × Fin a ↦ ∑ i : Fin b, K pk.2 i * w (pk.1, i)) =
        ∑ p : Fin s, ∑ k : Fin a, ∑ q : Fin s, ∑ l : Fin a, ∑ i : Fin b, ∑ j : Fin b,
          star (w (p, i)) * star (K k i) * N ((A : Matrix (Fin s) (Fin s) V) p q) k l *
            K l j * w (q, j) := by
      trans ∑ p : Fin s, ∑ k : Fin a, ∑ q : Fin s, ∑ l : Fin a, ∑ j : Fin b, ∑ i : Fin b,
          star (w (p, i)) * star (K k i) *
            (N ((A : Matrix (Fin s) (Fin s) V) p q) k l * (K l j * w (q, j)))
      · simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, flatBlockMat, Matrix.of_apply,
          Pi.star_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hLHS_exp : (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin b, ∑ j : Fin b,
          star (w (p, i)) * M ((A : Matrix (Fin s) (Fin s) V) p q) i j * w (q, j)) =
        ∑ p : Fin s, ∑ q : Fin s, ∑ k : Fin a, ∑ l : Fin a, ∑ i : Fin b, ∑ j : Fin b,
          star (w (p, i)) * star (K k i) * N ((A : Matrix (Fin s) (Fin s) V) p q) k l *
            K l j * w (q, j) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have h1 : (∑ i : Fin b, ∑ j : Fin b,
            star (w (p, i)) * M ((A : Matrix (Fin s) (Fin s) V) p q) i j * w (q, j)) =
          ∑ i : Fin b, ∑ j : Fin b, ∑ l : Fin a, ∑ k : Fin a,
            star (w (p, i)) * star (K k i) * N ((A : Matrix (Fin s) (Fin s) V) p q) k l *
              K l j * w (q, j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hMN ((A : Matrix (Fin s) (Fin s) V) p q)]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]
      trans ∑ i : Fin b, ∑ l : Fin a, ∑ k : Fin a, ∑ j : Fin b,
          star (w (p, i)) * star (K k i) * N ((A : Matrix (Fin s) (Fin s) V) p q) k l *
            K l j * w (q, j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        trans ∑ l : Fin a, ∑ k : Fin a, ∑ i : Fin b, ∑ j : Fin b,
            star (w (p, i)) * star (K k i) * N ((A : Matrix (Fin s) (Fin s) V) p q) k l *
              K l j * w (q, j)
        · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
    rw [hLHS_exp, hRHS_exp]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hξ_eq (ξ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℂ (Fin r₁))) :
      (∑ p : Fin s, ∑ q : Fin s,
        ⟪ξ.ofLp p,
          (CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ)) p q (ξ.ofLp q)⟫_ℂ) =
      ∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin r₁, ∑ j : Fin r₁,
        star ((ξ.ofLp p).ofLp i) *
          φ₁ ((A : Matrix (Fin s) (Fin s) V) p q) i j * (ξ.ofLp q).ofLp j := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    change ⟪ξ.ofLp p, φ ((A : Matrix (Fin s) (Fin s) V) p q) (ξ.ofLp q)⟫_ℂ = _
    rw [hφ]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun h w ↦ ?_, fun h ξ ↦ ?_⟩
  · rw [star_dotProduct_flatBlockMat_mulVec, hquad_eq C₂ φ₂ φ₁ h₂₁ w,
      star_dotProduct_flatBlockMat_mulVec]
    let ξw : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℂ (Fin r₁)) :=
      WithLp.toLp 2 fun p ↦ WithLp.toLp 2 fun i ↦ ∑ k : Fin r₂, C₂ i k * w (p, k)
    simpa only [hξ_eq ξw, ξw, WithLp.ofLp_toLp] using h ξw
  · rw [hξ_eq ξ, hquad_eq C₁ φ₁ φ₂ h₁₂ (fun pi ↦ (ξ.ofLp pi.1).ofLp pi.2)]; exact h _

/-- Given any `⋆`-linear map `φ_tot : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ` that is positive on a cone
`K ⊆ selfAdjoint V` and `u ∈ interior K`, compressing onto `(ker (φ_tot u))ᗮ` and conjugating by
`(P₁)^{-1/2}` produces a unital `⋆`-linear map preserving positivity at all matrix levels. -/
private lemma exists_unital_euclidean_of_interior_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    {Kcone : ProperCone ℝ (selfAdjoint V)} {u : selfAdjoint V}
    (hu : u ∈ interior (Kcone : Set (selfAdjoint V))) {r : ℕ}
    (φ_tot : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (hstar : ∀ v, φ_tot (star v) = (φ_tot v)ᴴ)
    (hM_psd : ∀ w ∈ Kcone, (φ_tot (w : V)).PosSemidef) :
    ∃ (r' : ℕ) (φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r') →L[ℂ] EuclideanSpace ℂ (Fin r'))),
      (∀ v, φ (star v) = star (φ v)) ∧ φ (u : V) = ContinuousLinearMap.id ℂ _ ∧
      ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)),
        0 ≤ CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ) ↔
          (flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V)).PosSemidef := by
  classical
  open scoped MatrixOrder in
  let P₀ : Matrix (Fin r) (Fin r) ℂ := φ_tot (u : V)
  have hP₀_psd : P₀.PosSemidef := hM_psd u (interior_subset hu)
  have h_ann (h : selfAdjoint V) {z : Fin r → ℂ} (hz : P₀ *ᵥ z = 0) :
      φ_tot (h : V) *ᵥ z = 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    let δ : ℝ := ε / (2 * (‖h‖ + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hnorm : ‖δ • h‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      have h1 : δ * ‖h‖ ≤ δ * (‖h‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      have h2 : δ * (‖h‖ + 1) = ε / 2 := by dsimp [δ]; field_simp
      linarith
    have hp : u + δ • h ∈ Kcone := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)
    have hm : u - δ • h ∈ Kcone := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)
    have h1 := (hM_psd (u + δ • h) hp).dotProduct_mulVec_nonneg z
    have h2 := (hM_psd (u - δ • h) hm).dotProduct_mulVec_nonneg z
    have hexp1 : star z ⬝ᵥ (φ_tot ((u + δ • h : selfAdjoint V) : V) *ᵥ z) =
        (δ : ℂ) * (star z ⬝ᵥ (φ_tot (h : V) *ᵥ z)) := by
      change star z ⬝ᵥ (φ_tot ((u : V) + (δ : ℂ) • (h : V)) *ᵥ z) = _
      rw [map_add, map_smul, Matrix.add_mulVec, hz, zero_add, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hexp2 : star z ⬝ᵥ (φ_tot ((u - δ • h : selfAdjoint V) : V) *ᵥ z) =
        -((δ : ℂ) * (star z ⬝ᵥ (φ_tot (h : V) *ᵥ z))) := by
      change star z ⬝ᵥ (φ_tot ((u : V) - (δ : ℂ) • (h : V)) *ᵥ z) = _
      rw [map_sub, map_smul, Matrix.sub_mulVec, hz, zero_sub, Matrix.smul_mulVec,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [hexp1] at h1; rw [hexp2] at h2
    have hq0 : (δ : ℂ) * (star z ⬝ᵥ (φ_tot (h : V) *ᵥ z)) = 0 := by
      refine Complex.ext ?_ (Complex.le_def.mp h1).2.symm
      have hr1 := (Complex.le_def.mp h1).1; have hr2 := (Complex.le_def.mp h2).1
      rw [Complex.zero_re] at hr1 hr2 ⊢; rw [Complex.neg_re] at hr2; linarith
    have hq_inner : star z ⬝ᵥ (φ_tot (h : V) *ᵥ z) = 0 :=
      (mul_eq_zero.mp hq0).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')
    have hsub_psd : (P₀ + (δ : ℂ) • φ_tot (h : V)).PosSemidef := by
      simpa [P₀, Complex.real_smul] using hM_psd (u + δ • h) hp
    have hvec0 := hsub_psd.dotProduct_mulVec_zero_iff.mp (by
      rw [Matrix.add_mulVec, hz, zero_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hq_inner, mul_zero])
    rw [Matrix.add_mulVec, hz, zero_add, Matrix.smul_mulVec] at hvec0
    exact (smul_eq_zero.mp hvec0).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')
  have hv_zero (v : V) {z : Fin r → ℂ} (hz : P₀ *ᵥ z = 0) : φ_tot v *ᵥ z = 0 := by
    rw [eq_saRealPart_add_I_smul_saImagPart v, map_add, map_smul, Matrix.add_mulVec,
      Matrix.smul_mulVec, h_ann (saRealPart v) hz, h_ann (saImagPart v) hz, smul_zero, add_zero]
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := LinearMap.ker (Matrix.toEuclideanLin P₀)
  let r' : ℕ := Module.finrank ℂ Kᗮ
  let b := stdOrthonormalBasis ℂ Kᗮ
  let Vm : Matrix (Fin r) (Fin r') ℂ :=
    Matrix.of fun k j ↦ ((b j : EuclideanSpace ℂ (Fin r)).ofLp k)
  have hVV_id : Vmᴴ * Vm = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vm, Matrix.of_apply, Matrix.one_apply]
    have hinner : (∑ x : Fin r, star ((b j₁ : EuclideanSpace ℂ (Fin r)).ofLp x) *
        (b j₂ : EuclideanSpace ℂ (Fin r)).ofLp x) =
        ⟪(b j₁ : EuclideanSpace ℂ (Fin r)), (b j₂ : EuclideanSpace ℂ (Fin r))⟫_ℂ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner]
    exact (Submodule.coe_inner Kᗮ (b j₁) (b j₂)).symm.trans
      (orthonormal_iff_ite.mp b.orthonormal j₁ j₂)
  have hVV_proj (x : Fin r → ℂ) :
      Vm *ᵥ (Vmᴴ *ᵥ x) = (Kᗮ.starProjection (WithLp.toLp 2 x)).ofLp := by
    have hexp : Kᗮ.starProjection (WithLp.toLp 2 x) =
        ∑ j : Fin r', ⟪(b j : EuclideanSpace ℂ (Fin r)), WithLp.toLp 2 x⟫_ℂ •
          (b j : EuclideanSpace ℂ (Fin r)) := by
      rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum,
        Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hexp]; ext k
    simp only [Matrix.mulVec, dotProduct, Vm, Matrix.of_apply, Matrix.conjTranspose_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hMQ (v : V) : φ_tot v * (Vm * Vmᴴ) = φ_tot v := Matrix.ext fun k l ↦ by
    have hdecomp := Submodule.starProjection_add_starProjection_orthogonal
      (K := K) (WithLp.toLp 2 (Pi.single l 1 : Fin r → ℂ))
    let x₀ := (K.starProjection (WithLp.toLp 2 (Pi.single l 1 : Fin r → ℂ))).ofLp
    have hx₀_ker : P₀ *ᵥ x₀ = 0 := congrArg WithLp.ofLp
      (Submodule.starProjection_apply_mem K (WithLp.toLp 2 (Pi.single l 1 : Fin r → ℂ)))
    have hx_eq : (Pi.single l 1 : Fin r → ℂ) = x₀ + Vm *ᵥ (Vmᴴ *ᵥ Pi.single l 1) := by
      rw [hVV_proj]; exact (congrArg WithLp.ofLp hdecomp).symm
    have hmv : (φ_tot v * (Vm * Vmᴴ)) *ᵥ (Pi.single l 1 : Fin r → ℂ) =
        φ_tot v *ᵥ Pi.single l 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      conv_rhs => rw [hx_eq, Matrix.mulVec_add, hv_zero v hx₀_ker, zero_add]
    simpa [Matrix.mulVec_single_one] using congrFun hmv k
  have hQM (v : V) : (Vm * Vmᴴ) * φ_tot v = φ_tot v := by
    have hct := congrArg Matrix.conjTranspose (hMQ (star v))
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hstar, Matrix.conjTranspose_conjTranspose] at hct
  let P₁ : Matrix (Fin r') (Fin r') ℂ := Vmᴴ * P₀ * Vm
  have hP₁_psd : P₁.PosSemidef := hP₀_psd.conjTranspose_mul_mul_same Vm
  have hP₁_pd : P₁.PosDef := hP₁_psd.posDef_iff_mulVec_injective.mpr fun z₁ z₂ hz ↦ by
    have hz0 : P₁ *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have hq0 : star (Vm *ᵥ (z₁ - z₂)) ⬝ᵥ (P₀ *ᵥ (Vm *ᵥ (z₁ - z₂))) = 0 := by
      have h1 : star (z₁ - z₂) ⬝ᵥ (P₁ *ᵥ (z₁ - z₂)) = 0 := by rw [hz0, dotProduct_zero]
      simpa only [P₁, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star] using h1
    have hker : WithLp.toLp 2 (Vm *ᵥ (z₁ - z₂)) ∈ K := by
      change WithLp.toLp 2 (P₀ *ᵥ (Vm *ᵥ (z₁ - z₂))) = 0
      rw [hP₀_psd.dotProduct_mulVec_zero_iff.mp hq0]; rfl
    have horth : WithLp.toLp 2 (Vm *ᵥ (z₁ - z₂)) ∈ Kᗮ := by
      have hspan : WithLp.toLp 2 (Vm *ᵥ (z₁ - z₂)) =
          ∑ j : Fin r', (z₁ - z₂) j • (b j : EuclideanSpace ℂ (Fin r)) := by
        apply (WithLp.ext_iff 2).mpr; ext k; simp [Matrix.mulVec, dotProduct, Vm, mul_comm]
      rw [hspan]; exact Submodule.sum_mem Kᗮ fun j _ ↦ Kᗮ.smul_mem ((z₁ - z₂) j) (b j).prop
    have hv0 : Vm *ᵥ (z₁ - z₂) = 0 := congrArg WithLp.ofLp
      ((Submodule.mem_bot ℂ).mp (K.inf_orthogonal_eq_bot ▸ Submodule.mem_inf.mpr ⟨hker, horth⟩))
    exact sub_eq_zero.mp <| by
      calc z₁ - z₂ = (Vmᴴ * Vm) *ᵥ (z₁ - z₂) := by rw [hVV_id, Matrix.one_mulVec]
        _ = Vmᴴ *ᵥ (Vm *ᵥ (z₁ - z₂)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  let R : Matrix (Fin r') (Fin r') ℂ := CFC.sqrt P₁
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P₁)
  have hRR : R * R = P₁ := CFC.sqrt_mul_sqrt_self P₁ hP₁_psd.nonneg
  have hR_pd : R.PosDef := hR_psd.posDef_iff_mulVec_injective.mpr fun x y hxy ↦
    hP₁_pd.mulVec_injective <| by rw [← hRR, ← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_mulVec]
  let S : Matrix (Fin r') (Fin r') ℂ := R⁻¹
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hS_herm : S.IsHermitian := hR_pd.inv.isHermitian
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit
  have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hR_det
  have hSR : S * R = 1 := Matrix.nonsing_inv_mul R hR_det
  let C₁ : Matrix (Fin r) (Fin r') ℂ := Vm * S
  let C₂ : Matrix (Fin r') (Fin r) ℂ := R * Vmᴴ
  let φ₁ : V →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ :=
    { toFun := fun v ↦ C₁ᴴ * φ_tot v * C₁
      map_add' := fun _ _ ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hφ_eq_C₂ (v : V) : φ_tot v = C₂ᴴ * φ₁ v * C₂ := by
    simp only [C₂, φ₁, LinearMap.coe_mk, AddHom.coe_mk, C₁, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR_herm.eq, hS_herm.eq]
    calc φ_tot v = ((Vm * Vmᴴ) * φ_tot v) * (Vm * Vmᴴ) := by rw [hQM v, hMQ v]
      _ = Vm * (Vmᴴ * φ_tot v * Vm) * Vmᴴ := by simp only [Matrix.mul_assoc]
      _ = Vm * (R * S) * (Vmᴴ * φ_tot v * Vm) * (S * R) * Vmᴴ := by
          rw [hRS, hSR, Matrix.mul_one, Matrix.mul_one]
      _ = (Vm * R) * (S * Vmᴴ * φ_tot v * (Vm * S)) * (R * Vmᴴ) := by simp only [Matrix.mul_assoc]
  let φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r') →L[ℂ] EuclideanSpace ℂ (Fin r')) :=
    { toFun := fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (φ₁ v)
      map_add' := fun _ _ ↦ by ext x; simp [map_add]
      map_smul' := fun _ _ ↦ by ext x; simp [map_smul] }
  have hφ_star (v : V) : φ (star v) = star (φ v) := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.ofLp_toEuclideanCLM, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, φ₁, hstar, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hct : star ((C₁ᴴ * φ_tot v * C₁) j i) = (C₁ᴴ * (φ_tot v)ᴴ * C₁) i j := by
      have h1 : (C₁ᴴ * φ_tot v * C₁)ᴴ = C₁ᴴ * (φ_tot v)ᴴ * C₁ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h1 i) j
    rw [hct]; ring
  have hφ_unital : φ (u : V) = ContinuousLinearMap.id ℂ _ := by
    ext x k
    have h1 : φ₁ (u : V) = 1 := by
      simp only [φ₁, LinearMap.coe_mk, AddHom.coe_mk, C₁, Matrix.conjTranspose_mul, hS_herm.eq]
      calc S * Vmᴴ * P₀ * (Vm * S) = S * P₁ * S := by simp only [P₁, Matrix.mul_assoc]
        _ = (S * R) * (R * S) := by rw [← hRR]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSR, hRS, Matrix.mul_one]
    simp [φ, h1]
  exact ⟨r', φ, hφ_star, hφ_unital,
    cstarMatrix_toEuclideanCLM_nonneg_iff_flatBlockMat φ₁ φ_tot hstar C₁ C₂ (fun _ ↦ rfl)
      hφ_eq_C₂ φ (fun _ ↦ rfl)⟩

private def flatBlockHermCLM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    {r : ℕ} (φ_tot : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (hstar : ∀ v, φ_tot (star v) = (φ_tot v)ᴴ)
    (s : ℕ) :
    selfAdjoint (Matrix (Fin s) (Fin s) V) →L[ℝ] Matrix.HermFrobenius (Fin s × Fin r) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let _ : FiniteDimensional ℝ (Matrix (Fin s) (Fin s) V) := Module.Finite.matrix
  let _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin s) (Fin s) V)) :=
    FiniteDimensional.of_injective (selfAdjoint.submodule ℝ (Matrix (Fin s) (Fin s) V)).subtype
      Subtype.val_injective
  exact LinearMap.toContinuousLinearMap
    { toFun A := Matrix.HermFrobenius.ofIsHermitian
        (flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V)) (by
          ext ⟨p, i⟩ ⟨q, j⟩
          simp only [Matrix.conjTranspose_apply, flatBlockMat, Matrix.of_apply]
          have hpq := Matrix.star_apply_of_selfAdjoint A q p
          have hst := congrFun (congrFun (hstar ((A : Matrix (Fin s) (Fin s) V) q p)) i) j
          rw [hpq, Matrix.conjTranspose_apply] at hst; exact hst.symm)
      map_add' A B := by
        ext ⟨p, i⟩ ⟨q, j⟩
        change φ_tot (((A : Matrix (Fin s) (Fin s) V) + (B : Matrix (Fin s) (Fin s) V)) p q) i j =
          φ_tot ((A : Matrix (Fin s) (Fin s) V) p q) i j +
            φ_tot ((B : Matrix (Fin s) (Fin s) V) p q) i j
        rw [Matrix.add_apply, map_add, Matrix.add_apply]
      map_smul' c A := by
        ext ⟨p, i⟩ ⟨q, j⟩
        have h1 : (((c • A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
            Matrix (Fin s) (Fin s) V) p q) =
            (c : ℂ) • (A : Matrix (Fin s) (Fin s) V) p q := by
          change c • (A : Matrix (Fin s) (Fin s) V) p q =
            (c : ℂ) • (A : Matrix (Fin s) (Fin s) V) p q
          exact (algebraMap_smul ℂ c ((A : Matrix (Fin s) (Fin s) V) p q)).symm
        change φ_tot (((c • A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
          Matrix (Fin s) (Fin s) V) p q) i j =
          c • φ_tot ((A : Matrix (Fin s) (Fin s) V) p q) i j
        rw [h1, map_smul, Matrix.smul_apply, smul_eq_mul, Complex.real_smul] }

private lemma toMatrix_flatBlockHermCLM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    {r : ℕ} (φ_tot : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (hstar : ∀ v, φ_tot (star v) = (φ_tot v)ᴴ)
    (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    (flatBlockHermCLM φ_tot hstar s A).toMatrix =
      flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V) := rfl

private def inducedOperatorSystem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V] [ContinuousStar V]
    (C : OperatorSystemOrder V) {r : ℕ} (φ_tot : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (hinj : Function.Injective φ_tot) (hstar : ∀ v, φ_tot (star v) = (φ_tot v)ᴴ)
    (hpos : ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)), A ∈ C.cone s →
      (flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V)).PosSemidef) :
    OperatorSystemOrder V where
  cone s := (ProperCone.hermPsdCone (Fin s × Fin r)).comap (flatBlockHermCLM φ_tot hstar s)
  isRegular' s := by
    refine ⟨?_, (C.isSolid s).mono fun X hX ↦ hpos s X hX⟩
    refine (ProperCone.isSalient_hermPsdCone (Fin s × Fin r)).comap_of_injective fun A₁ A₂ h12 ↦ ?_
    have h0 := congrArg Matrix.HermFrobenius.toMatrix h12
    ext p q
    exact hinj <| Matrix.ext fun i j ↦ by
      simpa [toMatrix_flatBlockHermCLM, flatBlockMat] using
        congrFun (congrFun h0 (p, i)) (q, j)
  hermCongr_mem' {s t A} hA W := by
    rw [ProperCone.mem_comap, ProperCone.mem_hermPsdCone_iff, toMatrix_flatBlockHermCLM] at hA ⊢
    have hconj : flatBlockMat φ_tot (Matrix.hermCongr W A : Matrix (Fin t) (Fin t) V) =
        (W ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ *
          flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V) *
          (W ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) := by
      ext ⟨p, i⟩ ⟨q, j⟩
      simp only [flatBlockMat, Matrix.of_apply, Matrix.hermCongr_apply, map_sum, map_smul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Finset.sum_mul]
      have hRHS : (∑ a : Fin s, ∑ l : Fin r, ∑ b : Fin s, ∑ m : Fin r,
          star (W b p * (if m = i then (1 : ℂ) else 0)) *
            φ_tot ((A : Matrix (Fin s) (Fin s) V) b a) m l *
            (W a q * (if l = j then (1 : ℂ) else 0))) =
          ∑ b : Fin s, ∑ a : Fin s,
            star (W b p) * W a q * φ_tot ((A : Matrix (Fin s) (Fin s) V) b a) i j := by
        have h1 : (∑ a : Fin s, ∑ l : Fin r, ∑ b : Fin s, ∑ m : Fin r,
            star (W b p * (if m = i then (1 : ℂ) else 0)) *
              φ_tot ((A : Matrix (Fin s) (Fin s) V) b a) m l *
              (W a q * (if l = j then (1 : ℂ) else 0))) =
            ∑ a : Fin s, ∑ b : Fin s,
              star (W b p) * φ_tot ((A : Matrix (Fin s) (Fin s) V) b a) i j * W a q := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_eq_single i]; · simp
            · intro m _ hm; simp [hm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro l _ hl
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hl]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      exact hRHS.symm
    rw [hconj]; exact hA.conjTranspose_mul_mul_same _

private lemma mem_inducedOperatorSystem_cone_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) {r : ℕ}
    (φ_tot : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (hinj : Function.Injective φ_tot)
    (hstar : ∀ v, φ_tot (star v) = (φ_tot v)ᴴ)
    (hpos : ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)), A ∈ C.cone s →
      (flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V)).PosSemidef)
    (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    A ∈ (inducedOperatorSystem C φ_tot hinj hstar hpos).cone s ↔
      (flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V)).PosSemidef := .rfl

private lemma exists_realization_induced_at {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) {u : selfAdjoint V}
    (hu : u ∈ interior (C.levelOneCone : Set (selfAdjoint V))) {r : ℕ}
    (φ_tot : V →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (hinj : Function.Injective φ_tot)
    (hstar : ∀ v, φ_tot (star v) = (φ_tot v)ᴴ)
    (hpos : ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)), A ∈ C.cone s →
      (flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V)).PosSemidef) :
    ∃ (r' : ℕ) (φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r') →L[ℂ] EuclideanSpace ℂ (Fin r'))),
      (inducedOperatorSystem C φ_tot hinj hstar hpos).IsRealization u φ := by
  let S := inducedOperatorSystem C φ_tot hinj hstar hpos
  have hsub : (C.levelOneCone : Set (selfAdjoint V)) ⊆ (S.levelOneCone : Set (selfAdjoint V)) :=
    fun x hx ↦ (mem_inducedOperatorSystem_cone_iff C φ_tot hinj hstar hpos 1 _).mpr (hpos 1 _ hx)
  have huS : u ∈ interior (S.levelOneCone : Set (selfAdjoint V)) := interior_mono hsub hu
  have hM_psd (w : selfAdjoint V) (hw : w ∈ S.levelOneCone) : (φ_tot (w : V)).PosSemidef := by
    let eqv : Fin r ≃ Fin 1 × Fin r :=
      { toFun k := (0, k), invFun := Prod.snd, left_inv _ := rfl,
        right_inv := fun ⟨p, _⟩ ↦ by fin_cases p; rfl }
    have hsub1 : φ_tot (w : V) =
        (flatBlockMat φ_tot (Matrix.hermOneContinuousLinearEquiv.symm w :
          Matrix (Fin 1) (Fin 1) V)).submatrix eqv eqv := by ext k l; rfl
    rw [hsub1, Matrix.posSemidef_submatrix_equiv]
    exact (mem_inducedOperatorSystem_cone_iff C φ_tot hinj hstar hpos 1 _).mp hw
  obtain ⟨r', φ, hφ_star, hφ_unital, hφ_iff⟩ :=
    exists_unital_euclidean_of_interior_pos huS φ_tot hstar hM_psd
  exact ⟨r', φ, hφ_star, huS, hφ_unital, fun s A ↦
    (mem_inducedOperatorSystem_cone_iff C φ_tot hinj hstar hpos s A).trans (hφ_iff s A).symm⟩

private lemma exists_separating_realization_compact {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) {u : selfAdjoint V}
    (hu : u ∈ interior (C.levelOneCone : Set (selfAdjoint V))) (t : ℕ)
    {K : Set (selfAdjoint (Matrix (Fin t) (Fin t) V))}
    (hK_conv : Convex ℝ K) (hK_cpct : IsCompact K)
    (hdisj : Disjoint (C.cone t : Set (selfAdjoint (Matrix (Fin t) (Fin t) V))) K) :
    ∃ (S : OperatorSystemOrder V) (r' : ℕ)
      (φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r') →L[ℂ] EuclideanSpace ℂ (Fin r'))),
      S.IsRealization u φ ∧ C ≤ S ∧ ∀ B ∈ K, B ∉ S.cone t := by
  classical
  let _ : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  open scoped Matrix.Norms.Elementwise in
  let _ : LocallyConvexSpace ℝ (selfAdjoint (Matrix (Fin t) (Fin t) V)) :=
    NormedSpace.toLocallyConvexSpace' ℝ
  obtain ⟨f, α, β, hf_lt, hαβ, hβ_lt⟩ :=
    geometric_hahn_banach_closed_compact (C.cone t).convex (C.cone t).isClosed hK_conv hK_cpct hdisj
  have hf_nonpos : ∀ X ∈ C.cone t, f X ≤ 0 := fun X hX ↦ by
    by_contra hpos; push Not at hpos
    let c : ℝ := (|α| + 1) / f X
    have hc : 0 < c := div_pos (by positivity) hpos
    have hlt := hf_lt (c • X) ((C.cone t).smul_mem hX hc.le)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    linarith [le_abs_self α]
  let ψ₀ : selfAdjoint (Matrix (Fin t) (Fin t) V) →ₗ[ℝ] ℝ := -f.toLinearMap
  have hψ₀_nonneg : ∀ X ∈ C.cone t, 0 ≤ ψ₀ X := fun X hX ↦ by
    change 0 ≤ -f X; linarith [hf_nonpos X hX]
  have hψ₀_neg_K : ∀ B ∈ K, ψ₀ B < 0 := fun B hB ↦ by
    have h0 := hf_lt 0 (C.cone t).zero_mem; rw [map_zero] at h0
    change -f B < 0; linarith [hβ_lt B hB]
  let φ₀ := stinespringMatrixMap ψ₀
  obtain ⟨m, φ_fid, hfid_inj, hfid_star, hfid_pos⟩ := exists_faithful_pos_matrix_map C
  let φ_tot : V →ₗ[ℂ] Matrix (Fin (t + m)) (Fin (t + m)) ℂ :=
    { toFun := fun v ↦
        (Matrix.fromBlocks (φ₀ v) 0 0 (φ_fid v)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      map_add' := fun _ _ ↦ by
        ext a b; simp only [map_add, Matrix.submatrix_apply, Matrix.add_apply]
        cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp
      map_smul' := fun _ _ ↦ by
        ext a b; simp only [map_smul, Matrix.submatrix_apply, Matrix.smul_apply, RingHom.id_apply]
        cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp }
  have htot_inj : Function.Injective φ_tot := by
    rw [injective_iff_map_eq_zero]; intro v hv
    refine hfid_inj ((map_zero φ_fid).symm ▸ Matrix.ext fun i j ↦ ?_)
    simpa [φ_tot] using
      congrFun (congrFun hv (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
  have htot_star : ∀ v, φ_tot (star v) = (φ_tot v)ᴴ := fun v ↦ by
    ext a b
    simp only [φ_tot, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply]
    cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b
    · simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (stinespringMatrixMap_star ψ₀ v) _) _
    · simp
    · simp
    · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hfid_star v) _) _
  have htot_pos : ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)), A ∈ C.cone s →
      (flatBlockMat φ_tot (A : Matrix (Fin s) (Fin s) V)).PosSemidef := fun s A hA ↦ by
    refine flatBlockMat_posSemidef_of_quad φ_tot htot_star A fun w ↦ ?_
    let w₀ : Fin s × Fin t → ℂ := fun pi ↦ w (pi.1, finSumFinEquiv (Sum.inl pi.2))
    let w₁ : Fin s × Fin m → ℂ := fun pj ↦ w (pj.1, finSumFinEquiv (Sum.inr pj.2))
    have hsplit : (∑ p : Fin s, ∑ q : Fin s, ∑ a : Fin (t + m), ∑ b : Fin (t + m),
          star (w (p, a)) * φ_tot ((A : Matrix (Fin s) (Fin s) V) p q) a b * w (q, b)) =
        (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin t, ∑ j : Fin t,
          star (w₀ (p, i)) * φ₀ ((A : Matrix (Fin s) (Fin s) V) p q) i j * w₀ (q, j)) +
        (∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin m, ∑ j : Fin m,
          star (w₁ (p, i)) * φ_fid ((A : Matrix (Fin s) (Fin s) V) p q) i j * w₁ (q, j)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp_rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_zero fun j : Fin m ↦ fun _ ↦ by simp [φ_tot], add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [φ_tot, w₀]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_zero fun j : Fin t ↦ fun _ ↦ by simp [φ_tot], zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [φ_tot, w₁]
    have hq₀ := stinespringMatrixMap_quad_eq ψ₀ A w₀
    have hq₁ := (hfid_pos s A hA).dotProduct_mulVec_nonneg w₁
    rw [star_dotProduct_flatBlockMat_mulVec] at hq₁
    obtain ⟨hq₁_re, hq₁_im⟩ := Complex.le_def.mp hq₁
    rw [hsplit, hq₀, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    exact ⟨add_nonneg (hψ₀_nonneg _ (C.hermCongr_mem hA _)) hq₁_re, hq₁_im.symm⟩
  obtain ⟨r', φ, hreal⟩ := exists_realization_induced_at C hu φ_tot htot_inj htot_star htot_pos
  refine ⟨inducedOperatorSystem C φ_tot htot_inj htot_star htot_pos, r', φ, hreal,
    fun s A hA ↦ (mem_inducedOperatorSystem_cone_iff C φ_tot htot_inj htot_star htot_pos s A).mpr
      (htot_pos s A hA), fun B hBK hBS ↦ ?_⟩
  let w : Fin t × Fin (t + m) → ℂ := fun pi ↦
    if finSumFinEquiv.symm pi.2 = Sum.inl pi.1 then 1 else 0
  have hBS_psd := (mem_inducedOperatorSystem_cone_iff C φ_tot htot_inj htot_star htot_pos t B).mp
    hBS
  have hq := hBS_psd.dotProduct_mulVec_nonneg w
  have hq_val :
      star w ⬝ᵥ (flatBlockMat φ_tot (B : Matrix (Fin t) (Fin t) V) *ᵥ w) = (ψ₀ B : ℂ) := by
    have hsum : star w ⬝ᵥ (flatBlockMat φ_tot (B : Matrix (Fin t) (Fin t) V) *ᵥ w) =
        ∑ p : Fin t, ∑ q : Fin t, φ₀ ((B : Matrix (Fin t) (Fin t) V) p q) p q := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, flatBlockMat, Matrix.of_apply,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inl p))]
      · rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inl q))]
        · simp [w, φ_tot]
        · intro b _ hb
          have hne : finSumFinEquiv.symm b ≠ Sum.inl q := fun h ↦
            hb (finSumFinEquiv.symm.injective (by simp [h]))
          simp [w, hne]
        · intro hq'; exact absurd (Finset.mem_univ _) hq'
      · intro a _ ha
        have hne : finSumFinEquiv.symm a ≠ Sum.inl p := fun h ↦
          ha (finSumFinEquiv.symm.injective (by simp [h]))
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [w, hne]
      · intro hp'; exact absurd (Finset.mem_univ _) hp'
    have hq₀ := stinespringMatrixMap_quad_eq ψ₀ B
      (fun pi : Fin t × Fin t ↦ if pi.1 = pi.2 then 1 else 0)
    have hq₀_lhs : (∑ p : Fin t, ∑ q : Fin t, ∑ i : Fin t, ∑ j : Fin t,
        star (if p = i then (1 : ℂ) else 0) *
          stinespringMatrixMap ψ₀ ((B : Matrix (Fin t) (Fin t) V) p q) i j *
          (if q = j then 1 else 0)) =
        ∑ p : Fin t, ∑ q : Fin t, φ₀ ((B : Matrix (Fin t) (Fin t) V) p q) p q := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]; · simp [φ₀]
        · intro j _ hj; simp [hj.symm]
        · intro hq'; exact absurd (Finset.mem_univ q) hq'
      · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm]
      · intro hp'; exact absurd (Finset.mem_univ p) hp'
    have hmat1 : (Matrix.of fun p i : Fin t ↦ if p = i then (1 : ℂ) else 0) = 1 := by
      ext p i; simp [Matrix.one_apply]
    rw [hsum, ← hq₀_lhs, hq₀, hmat1, Matrix.hermCongr_one, ContinuousLinearMap.id_apply]
  rw [hq_val, Complex.le_def, Complex.zero_re, Complex.ofReal_re] at hq
  linarith [hψ₀_neg_K B hBK, hq.1]

/-- **Effros–Winkler separation theorem**: for any abstract operator system `C` on a
finite-dimensional complex `⋆`-inner product space `V` and any `B ∉ C.cone t`, there exists a
free spectrahedron `S` dominating `C` such that `B ∉ S.cone t`. -/
theorem exists_freeSpectrahedron_separating {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) (t : ℕ)
    (B : selfAdjoint (Matrix (Fin t) (Fin t) V)) (hB : B ∉ C.cone t) :
    ∃ S : OperatorSystemOrder V, S.IsFreeSpectrahedron ∧ C ≤ S ∧ B ∉ S.cone t := by
  obtain ⟨u, hu⟩ := C.isRegular_levelOneCone.isSolid
  obtain ⟨S, r', φ, hreal, hCS, hnot⟩ := exists_separating_realization_compact C hu t
    (convex_singleton B) isCompact_singleton (Set.disjoint_singleton_right.mpr hB)
  exact ⟨S, ⟨u, r', φ, hreal⟩, hCS, hnot B rfl⟩

/-- Every finite-dimensional abstract operator system equals the levelwise intersection of all
free spectrahedra containing it. -/
theorem sInf_freeSpectrahedra_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) (s : ℕ)
    (B : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    B ∈ C.cone s ↔
      ∀ S : OperatorSystemOrder V, S.IsFreeSpectrahedron → C ≤ S → B ∈ S.cone s := by
  refine ⟨fun hB S _ hCS ↦ hCS s hB, fun hall ↦ ?_⟩
  by_contra hB
  obtain ⟨S, hS, hCS, hnot⟩ := exists_freeSpectrahedron_separating C s B hB
  exact hnot (hall S hS hCS)

/-- **Choi–Effros realization theorem**: every finite-dimensional abstract operator system `C`
with interior order unit `u ∈ interior C.levelOneCone` admits a concrete unital `⋆`-linear
complete order embedding `φ : V →ₗ[ℂ] (H →L[ℂ] H)` into bounded operators on a separable complex
Hilbert space `H = lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin _)) 2`. -/
theorem exists_realization {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) {u : selfAdjoint V}
    (hu : u ∈ interior (C.levelOneCone : Set (selfAdjoint V))) :
    ∃ (r : ℕ → ℕ)
      (φ : V →ₗ[ℂ]
        (lp (fun n : ℕ ↦ EuclideanSpace ℂ (Fin (r n))) 2 →L[ℂ]
          lp (fun n : ℕ ↦ EuclideanSpace ℂ (Fin (r n))) 2)),
      C.IsRealization u φ := by
  classical
  let _ : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  open scoped MatrixOrder Matrix.Norms.Elementwise in
  have hfd_sa (s : ℕ) : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin s) (Fin s) V)) :=
    let _ : FiniteDimensional ℝ (Matrix (Fin s) (Fin s) V) := Module.Finite.matrix
    FiniteDimensional.of_injective (selfAdjoint.submodule ℝ (Matrix (Fin s) (Fin s) V)).subtype
      Subtype.val_injective
  have hsep_s (s : ℕ) : ∃ D : Set (selfAdjoint (Matrix (Fin s) (Fin s) V)),
      D.Countable ∧ D ⊆ (C.cone s : Set (selfAdjoint (Matrix (Fin s) (Fin s) V)))ᶜ ∧
        (C.cone s : Set (selfAdjoint (Matrix (Fin s) (Fin s) V)))ᶜ ⊆ closure D := by
    let _ := hfd_sa s
    let _ : ProperSpace (selfAdjoint (Matrix (Fin s) (Fin s) V)) := FiniteDimensional.proper ℝ _
    let _ : SecondCountableTopology (selfAdjoint (Matrix (Fin s) (Fin s) V)) :=
      secondCountable_of_proper
    let _ : TopologicalSpace.SeparableSpace (selfAdjoint (Matrix (Fin s) (Fin s) V)) :=
      inferInstance
    obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ :=
      TopologicalSpace.exists_countable_dense (selfAdjoint (Matrix (Fin s) (Fin s) V))
    let U : Set (selfAdjoint (Matrix (Fin s) (Fin s) V)) := (C.cone s : Set _)ᶜ
    refine ⟨D₀ ∩ U, hD₀_cnt.mono Set.inter_subset_left, Set.inter_subset_right, fun x hx ↦ ?_⟩
    rw [mem_closure_iff_nhds]; intro N hN
    obtain ⟨y, hyD₀, hyN, hyU⟩ := hD₀_dense.inter_nhds_nonempty
      (Filter.inter_mem hN ((C.cone s).isClosed.isOpen_compl.mem_nhds hx))
    exact ⟨y, hyN, hyD₀, hyU⟩
  choose D_s hD_cnt _ hD_dense using hsep_s
  let Pair := Σ s : ℕ, selfAdjoint (Matrix (Fin s) (Fin s) V)
  let Triples : Set (Pair × ℚ) :=
    {p | p.1.2 ∈ D_s p.1.1 ∧ 0 < (p.2 : ℝ) ∧
      Disjoint (C.cone p.1.1 : Set (selfAdjoint (Matrix (Fin p.1.1) (Fin p.1.1) V)))
        (Metric.closedBall p.1.2 (p.2 : ℝ))}
  have hTriples_cnt : Triples.Countable := by
    have hsub : Triples ⊆ (⋃ s : ℕ, (fun B ↦ (⟨s, B⟩ : Pair)) '' D_s s) ×ˢ Set.univ := by
      rintro ⟨⟨s, B⟩, q⟩ ⟨hBD, _, _⟩
      exact ⟨Set.mem_iUnion.mpr ⟨s, B, hBD, rfl⟩, trivial⟩
    exact ((Set.countable_iUnion fun s ↦ (hD_cnt s).image _).prod Set.countable_univ).mono hsub
  rcases Triples.eq_empty_or_nonempty with hemp | hTriples_ne
  · have hall_mem (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) : A ∈ C.cone s := by
      by_contra hA
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (C.cone s).isClosed.isOpen_compl A hA
      obtain ⟨B₁, hB₁_mem, hB₁_dist⟩ :=
        Metric.mem_closure_iff.mp (hD_dense s hA) (δ / 4) (by linarith)
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
      have hmem_T : ((⟨s, B₁⟩ : Pair), q) ∈ Triples :=
        ⟨hB₁_mem, lt_trans (by linarith) hq_gt, Set.disjoint_left.mpr fun X hXC hXB ↦
          hball (Metric.mem_ball.mpr <| by
            have := dist_triangle X B₁ A
            have := Metric.mem_closedBall.mp hXB
            have := dist_comm B₁ A
            linarith) hXC⟩
      rw [hemp] at hmem_T; exact hmem_T
    refine ⟨fun _ ↦ 0, 0, fun _ ↦ by simp, hu, ?_, fun s A ↦ ?_⟩
    · ext x n i; exact i.elim0
    · refine ⟨fun _ ↦ ?_, fun _ ↦ hall_mem s A⟩
      rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ; simp
  · obtain ⟨enum, henum_surj⟩ := hTriples_cnt.exists_surjective hTriples_ne
    have hstep (n : ℕ) : ∃ (rn : ℕ)
        (φn : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin rn) →L[ℂ] EuclideanSpace ℂ (Fin rn))),
        (∀ v, φn (star v) = star (φn v)) ∧ φn (u : V) = ContinuousLinearMap.id ℂ _ ∧
        (∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)), A ∈ C.cone s →
          0 ≤ CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φn)) ∧
        (∀ X ∈ Metric.closedBall (enum n).val.1.2 ((enum n).val.2 : ℝ),
          ¬ (0 ≤ CStarMatrix.ofMatrix
            ((X : Matrix (Fin (enum n).val.1.1) (Fin (enum n).val.1.1) V).map φn))) := by
      let p := (enum n).val
      obtain ⟨_, _, hdisj⟩ := (enum n).property
      have hsub_step {t₀ : ℕ} {B₀ : selfAdjoint (Matrix (Fin t₀) (Fin t₀) V)} {q₀ : ℚ}
          (hdisj₀ : Disjoint (C.cone t₀ : Set _) (Metric.closedBall B₀ (q₀ : ℝ))) :
          ∃ (rn : ℕ)
            (φn : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin rn) →L[ℂ] EuclideanSpace ℂ (Fin rn))),
            (∀ v, φn (star v) = star (φn v)) ∧ φn (u : V) = ContinuousLinearMap.id ℂ _ ∧
            (∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)), A ∈ C.cone s →
              0 ≤ CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φn)) ∧
            (∀ X ∈ Metric.closedBall B₀ (q₀ : ℝ),
              ¬ (0 ≤ CStarMatrix.ofMatrix
                ((X : Matrix (Fin t₀) (Fin t₀) V).map φn))) := by
        let _ := hfd_sa t₀
        let _ : ProperSpace (selfAdjoint (Matrix (Fin t₀) (Fin t₀) V)) :=
          FiniteDimensional.proper ℝ _
        obtain ⟨S, rS, φn, ⟨hφn_star, _, hφn_unital, hS_cone⟩, hCS, hS_not⟩ :=
          exists_separating_realization_compact C hu t₀ (convex_closedBall _ _)
            (ProperSpace.isCompact_closedBall _ _) hdisj₀
        exact ⟨rS, φn, hφn_star, hφn_unital, fun s A hA ↦ (hS_cone s A).mp (hCS s hA),
          fun X hXB hpos_X ↦ hS_not X hXB ((hS_cone _ X).mpr hpos_X)⟩
      exact hsub_step hdisj
    choose r φn hφn_star hφn_unital hφn_pos hφn_sep using hstep
    let E_fib (n : ℕ) := EuclideanSpace ℂ (Fin (r n))
    let H := lp E_fib 2
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    have hnorm_bound (v : V) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖φn n v‖ ≤ K := by
      let h₁ := saRealPart v; let h₂ := saImagPart v
      let M₁ : ℝ := 2 * ‖h₁‖ / ε₀ + 1; let M₂ : ℝ := 2 * ‖h₂‖ / ε₀ + 1
      have hM₁ : 0 < M₁ := by positivity
      have hM₂ : 0 < M₂ := by positivity
      have hbound_sa (h : selfAdjoint V) (M : ℝ) (hM : 0 < M) (hnorm : ‖h‖ / M < ε₀) (n : ℕ) :
          ‖φn n (h : V)‖ ≤ M := by
        have hp : u + M⁻¹ • h ∈ C.levelOneCone := hball₀ (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_eq_div]; exact hnorm)
        have hm : u - M⁻¹ • h ∈ C.levelOneCone := hball₀ (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_eq_div]; exact hnorm)
        have h1 := CStarMatrix.nonneg_diag_of_nonneg
          (hφn_pos n 1 (Matrix.hermOneContinuousLinearEquiv.symm (u + M⁻¹ • h)) hp) 0
        have h2 := CStarMatrix.nonneg_diag_of_nonneg
          (hφn_pos n 1 (Matrix.hermOneContinuousLinearEquiv.symm (u - M⁻¹ • h)) hm) 0
        change 0 ≤ φn n ((u : V) + ((M⁻¹ : ℝ) : ℂ) • (h : V)) at h1
        change 0 ≤ φn n ((u : V) - ((M⁻¹ : ℝ) : ℂ) • (h : V)) at h2
        simp only [map_add, map_sub, map_smul, hφn_unital n] at h1 h2
        have h1' : ((M⁻¹ : ℝ) : ℂ) • φn n (h : V) ≤ ContinuousLinearMap.id ℂ (E_fib n) := by
          rw [← sub_nonneg]; simpa using h2
        have h2' : -ContinuousLinearMap.id ℂ (E_fib n) ≤ ((M⁻¹ : ℝ) : ℂ) • φn n (h : V) := by
          rw [← sub_nonneg, sub_neg_eq_add, add_comm]; simpa using h1
        have hsa : IsSelfAdjoint (((M⁻¹ : ℝ) : ℂ) • φn n (h : V)) := by
          rw [IsSelfAdjoint, star_smul, RCLike.star_def, Complex.conj_ofReal, ← hφn_star n,
            h.prop.star_eq]
        have hle_one : ‖((M⁻¹ : ℝ) : ℂ) • φn n (h : V)‖ ≤ 1 :=
          (hsa.norm_le_max_of_le_of_le h2' h1').trans
            (by rw [norm_neg, max_self]; exact ContinuousLinearMap.norm_id_le)
        rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le),
          inv_mul_le_iff₀ hM, mul_one] at hle_one
      refine ⟨M₁ + M₂, by positivity, fun n ↦ ?_⟩
      rw [eq_saRealPart_add_I_smul_saImagPart v, map_add, map_smul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact hbound_sa h₁ M₁ hM₁ (by
          rw [div_lt_iff₀ hM₁]; dsimp [M₁]
          have : 2 * ‖(h₁ : V)‖ / ε₀ * ε₀ = 2 * ‖(h₁ : V)‖ := div_mul_cancel₀ _ hε₀.ne'
          change ‖(h₁ : V)‖ < ε₀ * (2 * ‖(h₁ : V)‖ / ε₀ + 1); nlinarith [norm_nonneg (h₁ : V)]) n
      · rw [norm_smul, Complex.norm_I, one_mul]
        exact hbound_sa h₂ M₂ hM₂ (by
          rw [div_lt_iff₀ hM₂]; dsimp [M₂]
          have : 2 * ‖(h₂ : V)‖ / ε₀ * ε₀ = 2 * ‖(h₂ : V)‖ := div_mul_cancel₀ _ hε₀.ne'
          change ‖(h₂ : V)‖ < ε₀ * (2 * ‖(h₂ : V)‖ / ε₀ + 1); nlinarith [norm_nonneg (h₂ : V)]) n
    choose Kv hKv_nonneg hKv_le using hnorm_bound
    let φ : V →ₗ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun v ↦ lp.mapCLM 2 (fun n ↦ φn n v) (hKv_nonneg v) (hKv_le v)
        map_add' := fun u w ↦
          (lp.mapCLM_congr (funext fun n ↦ map_add (φn n) u w)
            (hKv_nonneg (u + w)) (hKv_le (u + w)) (hKv_nonneg (u + w))
            (by simpa [map_add] using hKv_le (u + w))).trans
          (lp.mapCLM_add (p := 2) (fun n ↦ φn n u) (fun n ↦ φn n w)
            (hKv_nonneg u) (hKv_le u) (hKv_nonneg w) (hKv_le w)
            (hKv_nonneg (u + w)) (by simpa [map_add] using hKv_le (u + w)))
        map_smul' := fun c v ↦
          (lp.mapCLM_congr (funext fun n ↦ map_smul (φn n) c v)
            (hKv_nonneg (c • v)) (hKv_le (c • v)) (hKv_nonneg (c • v))
            (by simpa [map_smul] using hKv_le (c • v))).trans
          (lp.mapCLM_smul (p := 2) c (fun n ↦ φn n v)
            (hKv_nonneg v) (hKv_le v) (hKv_nonneg (c • v))
            (by simpa [map_smul] using hKv_le (c • v))) }
    refine ⟨r, φ, fun v ↦ ?_, hu, ?_, fun s A ↦ ?_⟩
    · change lp.mapCLM 2 (fun n ↦ φn n (star v)) (hKv_nonneg (star v)) (hKv_le (star v)) =
        star (lp.mapCLM 2 (fun n ↦ φn n v) (hKv_nonneg v) (hKv_le v))
      have hstar_le : ∀ n : ℕ, ‖star (φn n v)‖ ≤ Kv (star v) :=
        fun n ↦ hφn_star n v ▸ hKv_le (star v) n
      rw [lp.star_mapCLM (fun n ↦ φn n v) (hKv_nonneg v) (hKv_le v) (hKv_nonneg (star v))
        hstar_le]
      exact lp.mapCLM_congr (funext fun n ↦ hφn_star n v)
        (hKv_nonneg (star v)) (hKv_le (star v)) (hKv_nonneg (star v)) hstar_le
    · change lp.mapCLM 2 (fun n ↦ φn n (u : V)) (hKv_nonneg (u : V)) (hKv_le (u : V)) =
        ContinuousLinearMap.id ℂ H
      rw [lp.mapCLM_congr (funext fun n ↦ hφn_unital n)
        (hKv_nonneg (u : V)) (hKv_le (u : V)) zero_le_one
        (fun _ ↦ ContinuousLinearMap.norm_id_le)]
      exact lp.mapCLM_id zero_le_one (fun _ ↦ ContinuousLinearMap.norm_id_le)
    · refine ⟨fun hA ↦ ?_, fun hpos_A ↦ ?_⟩
      · rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ
        have hterm (n : ℕ) :
            0 ≤ ∑ p : Fin s, ∑ q : Fin s,
              ⟪(ξ.ofLp p) n, φn n ((A : Matrix (Fin s) (Fin s) V) p q) ((ξ.ofLp q) n)⟫_ℂ :=
          (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp (hφn_pos n s A hA)
            (WithLp.toLp 2 fun p ↦ (ξ.ofLp p) n)
        have hsum_q (p : Fin s) :
            Summable fun n : ℕ ↦ ∑ q : Fin s,
              ⟪(ξ.ofLp p) n, φn n ((A : Matrix (Fin s) (Fin s) V) p q) ((ξ.ofLp q) n)⟫_ℂ :=
          summable_sum fun q _ ↦
            lp.summable_inner (ξ.ofLp p) (φ ((A : Matrix (Fin s) (Fin s) V) p q) (ξ.ofLp q))
        have hsum_all : Summable fun n : ℕ ↦ ∑ p : Fin s, ∑ q : Fin s,
            ⟪(ξ.ofLp p) n, φn n ((A : Matrix (Fin s) (Fin s) V) p q) ((ξ.ofLp q) n)⟫_ℂ :=
          summable_sum fun p _ ↦ hsum_q p
        have hsum_eq : (∑ p : Fin s, ∑ q : Fin s,
            ⟪ξ.ofLp p,
              (CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ)) p q (ξ.ofLp q)⟫_ℂ) =
            ∑' n : ℕ, ∑ p : Fin s, ∑ q : Fin s,
              ⟪(ξ.ofLp p) n, φn n ((A : Matrix (Fin s) (Fin s) V) p q) ((ξ.ofLp q) n)⟫_ℂ := by
          have h1 (p q : Fin s) :
              ⟪ξ.ofLp p,
                (CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ)) p q (ξ.ofLp q)⟫_ℂ =
              ∑' n : ℕ,
                ⟪(ξ.ofLp p) n, φn n ((A : Matrix (Fin s) (Fin s) V) p q) ((ξ.ofLp q) n)⟫_ℂ := by
            change ⟪ξ.ofLp p, φ ((A : Matrix (Fin s) (Fin s) V) p q) (ξ.ofLp q)⟫_ℂ = _
            rw [lp.inner_eq_tsum]; rfl
          simp_rw [h1]; rw [Summable.tsum_finsetSum fun p _ ↦ hsum_q p]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          symm
          exact Summable.tsum_finsetSum fun q _ ↦
            lp.summable_inner (ξ.ofLp p) (φ ((A : Matrix (Fin s) (Fin s) V) p q) (ξ.ofLp q))
        rw [hsum_eq, Complex.le_def, Complex.re_tsum hsum_all, Complex.im_tsum hsum_all,
          Complex.zero_re, Complex.zero_im]
        refine ⟨tsum_nonneg fun n ↦ (Complex.le_def.mp (hterm n)).1, ?_⟩
        have him0 : (fun n : ℕ ↦ (∑ p : Fin s, ∑ q : Fin s,
            ⟪(ξ.ofLp p) n, φn n ((A : Matrix (Fin s) (Fin s) V) p q) ((ξ.ofLp q) n)⟫_ℂ).im) =
            fun _ ↦ 0 := funext fun n ↦ (Complex.le_def.mp (hterm n)).2.symm
        rw [him0, tsum_zero]
      · by_contra hA
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (C.cone s).isClosed.isOpen_compl A hA
        obtain ⟨B₁, hB₁_mem, hB₁_dist⟩ :=
          Metric.mem_closure_iff.mp (hD_dense s hA) (δ / 4) (by linarith)
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
        have hmem_T : ((⟨s, B₁⟩ : Pair), q) ∈ Triples :=
          ⟨hB₁_mem, lt_trans (by linarith) hq_gt, Set.disjoint_left.mpr fun X hXC hXB ↦
            hball (Metric.mem_ball.mpr <| by
              have := dist_triangle X B₁ A
              have := Metric.mem_closedBall.mp hXB
              have := dist_comm B₁ A
              linarith) hXC⟩
        obtain ⟨n, hn⟩ := henum_surj ⟨((⟨s, B₁⟩ : Pair), q), hmem_T⟩
        have hn_eq : (enum n).val = ((⟨s, B₁⟩ : Pair), q) := congrArg Subtype.val hn
        have hsep_n := hφn_sep n
        revert hsep_n
        generalize (enum n).val = pq at hn_eq ⊢
        rcases pq with ⟨⟨s₀, B₀⟩, q₀⟩
        cases hn_eq
        intro hsep_n
        apply hsep_n A (Metric.mem_closedBall.mpr (hB₁_dist.trans hq_gt).le)
        rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξn
        convert (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp hpos_A
          (WithLp.toLp 2 fun p ↦ lp.single 2 n (ξn.ofLp p)) using 1
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
        let vpq := (A : Matrix (Fin s) (Fin s) V) p q'
        change ⟪ξn.ofLp p, φn n vpq (ξn.ofLp q')⟫_ℂ =
          ⟪lp.single 2 n (ξn.ofLp p),
            lp.mapCLM 2 (fun m ↦ φn m vpq) (hKv_nonneg vpq) (hKv_le vpq)
              (lp.single 2 n (ξn.ofLp q'))⟫_ℂ
        rw [lp.mapCLM_single, lp.inner_eq_tsum, tsum_eq_single n]
        · simp
        · intro m hm; simp [lp.single_apply, hm]

end EffrosWinkler

end OperatorSystemOrder

end
