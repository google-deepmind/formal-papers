module

public import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Trace.Pi

/-!
# Zero-Dimensional Ideals: Stickelberger's Theorem and Univariate Eliminants

This module develops the structure and elimination theory of zero-dimensional polynomial ideals
`I ⊆ MvPolynomial σ K` (finite-dimensional quotients `MvPolynomial σ K ⧸ I`) over a base field `K`
and an algebraically closed extension `Ω / K`:

1. **Base change**: `MvPolynomial.baseChangeQuotientEquiv` identifying
   `Ω ⊗[K] (MvPolynomial σ K ⧸ I)` with
   `MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))`,
   plus invariance of `zeroLocus`, `Module.finrank`, `charpoly`, and `Algebra.trace`.
2. **Local nilpotent-flag invariants**: for a finite-dimensional `Ω`-algebra `A` with an
   `Ω`-algebra character `ε : A →ₐ[Ω] Ω` whose kernel is nilpotent,
   `(Algebra.lmul Ω A a).charpoly = (X - C (ε a)) ^ finrank Ω A` and
   `Algebra.trace Ω A a = (finrank Ω A : Ω) * ε a`.
3. **Artinian decomposition and multiplicities**: `MvPolynomial.zeroLocusEquivMaximalSpectrum`,
   local factors `MvPolynomial.localFactor` with nilpotent-kernel evaluations
   `MvPolynomial.localFactorEval`, `MvPolynomial.pointMultiplicity`,
   `MvPolynomial.artinianProdEquiv`, and `MvPolynomial.sum_pointMultiplicity_eq_finrank`.
4. **Stickelberger's theorem**: `MvPolynomial.charpoly_lmul_eq_prod`,
   `MvPolynomial.rootMultiplicity_charpoly_lmul_eq_sum`,
   `MvPolynomial.isRoot_map_charpoly_lmul_iff`,
   `MvPolynomial.mem_eigenvalues_charpoly_lmul_iff`, `MvPolynomial.hasEigenvalue_lmul_map_iff`,
   `MvPolynomial.algebraMap_trace_lmul_eq_sum`, and unit multiplicities for radical ideals in
   characteristic zero (`MvPolynomial.pointMultiplicity_eq_one_of_isRadical`).
5. **Univariate eliminants, Galois groups, and separating linear forms**: `MvPolynomial.eliminant`,
   coordinate contractions `MvPolynomial.span_eliminant_X_eq_comap`, equal-degree isomorphism
   `MvPolynomial.adjoinRootEliminantEquiv`, automorphism and Galois group isomorphisms
   `MvPolynomial.autQuotientEquivAutAdjoinRoot`, `MvPolynomial.autQuotientEquivGalEliminant`,
   `MvPolynomial.autQuotientEquivGalEliminantOfSplits`, and
   `MvPolynomial.exists_separating_linearForm`.
6. **Non-vacuity witness**: a non-radical ideal in `ℚ[X₀, X₁]` exhibiting multiplicity `2` in
   Stickelberger's theorem and matching the univariate eliminant.

## Main declarations

- `MvPolynomial.baseChangeQuotientEquiv`: scalar-extension isomorphism for polynomial quotients.
- `Algebra.charpoly_lmul_of_isNilpotent_ker`, `Algebra.trace_of_isNilpotent_ker`: local Artinian
  characteristic polynomial and trace formulas.
- `MvPolynomial.zeroLocusEquivMaximalSpectrum`, `MvPolynomial.artinianProdEquiv`,
  `MvPolynomial.pointMultiplicity`, `MvPolynomial.sum_pointMultiplicity_eq_finrank`: Artinian
  Chinese-remainder decomposition and algebraic multiplicities.
- `MvPolynomial.charpoly_lmul_eq_prod`, `MvPolynomial.rootMultiplicity_charpoly_lmul_eq_sum`,
  `MvPolynomial.hasEigenvalue_lmul_map_iff`, `MvPolynomial.algebraMap_trace_lmul_eq_sum`,
  `MvPolynomial.pointMultiplicity_eq_one_of_isRadical`: Stickelberger's theorem.
- `MvPolynomial.eliminant`, `MvPolynomial.span_eliminant_X_eq_comap`,
  `MvPolynomial.adjoinRootEliminantEquiv`, `MvPolynomial.autQuotientEquivGalEliminant`,
  `MvPolynomial.autQuotientEquivGalEliminantOfSplits`,
  `MvPolynomial.exists_separating_linearForm`: univariate elimination, Galois groups, and
  separating linear forms.

## References

* Jordy Lopez Garcia, Kelly Maluccio, Frank Sottile, Thomas Yahl, *Real solutions to systems of
  polynomial equations in Macaulay2*, arXiv:2208.05576 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

noncomputable section

/-! ### 1. Base Change of Multivariate Polynomial Quotients -/

namespace MvPolynomial

section BaseChangeCommRing

variable {K Ω σ : Type*} [CommRing K] [CommRing Ω] [Algebra K Ω]

private lemma map_includeRight_map_algebraTensorAlgEquiv (I : Ideal (MvPolynomial σ K)) :
    I.map (MvPolynomial.map (algebraMap K Ω)) =
      (I.map (Algebra.TensorProduct.includeRightRingHom (R := K) (A := Ω)
        (B := MvPolynomial σ K))).map
        (algebraTensorAlgEquiv (σ := σ) K Ω : (Ω ⊗[K] MvPolynomial σ K) →+* MvPolynomial σ Ω) := by
  have heq : ∀ p : MvPolynomial σ K,
      (algebraTensorAlgEquiv (σ := σ) K Ω)
        (Algebra.TensorProduct.includeRightRingHom (R := K) (A := Ω) (B := MvPolynomial σ K) p) =
        MvPolynomial.map (algebraMap K Ω) p := fun p ↦ by
    change (algebraTensorAlgEquiv (σ := σ) K Ω) (1 ⊗ₜ[K] p) = _
    rw [algebraTensorAlgEquiv_tmul, one_smul]
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, ← heq p]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hp)
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, Ideal.mem_comap]
    change (algebraTensorAlgEquiv (σ := σ) K Ω)
      (Algebra.TensorProduct.includeRightRingHom (R := K) (A := Ω) (B := MvPolynomial σ K) p) ∈ _
    rw [heq p]
    exact Ideal.mem_map_of_mem _ hp

variable (Ω) in
/-- **Base change of multivariate polynomial quotients**: for any `K`-algebra `Ω` and ideal
`I ⊆ MvPolynomial σ K`, scalar extension `Ω ⊗[K] (MvPolynomial σ K ⧸ I)` is canonically isomorphic
as an `Ω`-algebra to `MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))`. -/
def baseChangeQuotientEquiv (I : Ideal (MvPolynomial σ K)) :
    (Ω ⊗[K] (MvPolynomial σ K ⧸ I)) ≃ₐ[Ω]
      (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))) :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := K) Ω (MvPolynomial σ K) Ω I).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv K Ω)
      (map_includeRight_map_algebraTensorAlgEquiv I))

/-- Evaluating `baseChangeQuotientEquiv Ω I` on a pure tensor `c ⊗ₜ Ideal.Quotient.mk I p`. -/
@[simp]
theorem baseChangeQuotientEquiv_apply_tmul (I : Ideal (MvPolynomial σ K)) (c : Ω)
    (p : MvPolynomial σ K) :
    baseChangeQuotientEquiv Ω I (c ⊗ₜ[K] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap K Ω)))
        (c • MvPolynomial.map (algebraMap K Ω) p) := by
  unfold baseChangeQuotientEquiv
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul,
    Ideal.quotientEquivAlg_mk, algebraTensorAlgEquiv_tmul]

/-- Evaluating `baseChangeQuotientEquiv Ω I` on `1 ⊗ₜ Ideal.Quotient.mk I p`. -/
theorem baseChangeQuotientEquiv_apply_one_tmul (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    baseChangeQuotientEquiv Ω I (1 ⊗ₜ[K] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap K Ω)))
        (MvPolynomial.map (algebraMap K Ω) p) := by
  rw [baseChangeQuotientEquiv_apply_tmul, one_smul]

/-- The inverse of `baseChangeQuotientEquiv Ω I` sends `mk _ (p.map (algebraMap K Ω))` to
`1 ⊗ₜ mk I p`. -/
@[simp]
theorem baseChangeQuotientEquiv_symm_apply_mk_map (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    (baseChangeQuotientEquiv Ω I).symm
        (Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap K Ω)))
          (MvPolynomial.map (algebraMap K Ω) p)) =
      1 ⊗ₜ[K] Ideal.Quotient.mk I p := by
  apply (baseChangeQuotientEquiv Ω I).injective
  rw [AlgEquiv.apply_symm_apply, baseChangeQuotientEquiv_apply_one_tmul]

/-- The inverse of `baseChangeQuotientEquiv Ω I` sends `mk _ (X s)` to `1 ⊗ₜ mk I (X s)`. -/
@[simp]
theorem baseChangeQuotientEquiv_symm_apply_mk_X (I : Ideal (MvPolynomial σ K)) (s : σ) :
    (baseChangeQuotientEquiv Ω I).symm
        (Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap K Ω))) (X s)) =
      1 ⊗ₜ[K] Ideal.Quotient.mk I (X s) := by
  simpa only [map_X] using baseChangeQuotientEquiv_symm_apply_mk_map (Ω := Ω) I (X s)

/-- The inverse of `baseChangeQuotientEquiv Ω I` sends `mk _ (C c)` to `c ⊗ₜ 1`. -/
@[simp]
theorem baseChangeQuotientEquiv_symm_apply_mk_C (I : Ideal (MvPolynomial σ K)) (c : Ω) :
    (baseChangeQuotientEquiv Ω I).symm
        (Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap K Ω))) (C c)) =
      c ⊗ₜ[K] (1 : MvPolynomial σ K ⧸ I) := by
  apply (baseChangeQuotientEquiv Ω I).injective
  rw [AlgEquiv.apply_symm_apply]
  change _ = baseChangeQuotientEquiv Ω I (c ⊗ₜ[K] Ideal.Quotient.mk I 1)
  rw [baseChangeQuotientEquiv_apply_tmul, map_one, smul_eq_C_mul, mul_one]

end BaseChangeCommRing

section BaseChangeField

variable {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Extending an ideal `I ⊆ MvPolynomial σ K` along `algebraMap K Ω` preserves its `Ω`-zero locus.
-/
@[simp]
theorem zeroLocus_map_algebraMap (I : Ideal (MvPolynomial σ K)) :
    zeroLocus Ω (I.map (MvPolynomial.map (algebraMap K Ω))) = zeroLocus Ω I := by
  ext z
  simp only [mem_zeroLocus_iff]
  refine ⟨fun h p hp ↦ ?_, fun h q hq ↦ ?_⟩
  · have hz := h (p.map (algebraMap K Ω)) (Ideal.mem_map_of_mem _ hp)
    rw [aeval_eq_eval, eval_map, ← aeval_def] at hz
    exact hz
  · have hle : I.map (MvPolynomial.map (algebraMap K Ω)) ≤
        RingHom.ker (aeval (R := Ω) z).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_eq_eval, eval_map, ← aeval_def]
      exact h p hp
    exact hle hq

/-- Scalar extension of a finite-dimensional quotient `MvPolynomial σ K ⧸ I` to a field extension
`Ω / K` remains finite-dimensional over `Ω`. -/
theorem finiteDimensional_quotient_map_algebraMap (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] :
    FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))) :=
  Module.Finite.equiv (baseChangeQuotientEquiv Ω I).toLinearEquiv

/-- Scalar extension preserves `Module.finrank` of multivariate polynomial quotients. -/
theorem finrank_quotient_map_algebraMap (I : Ideal (MvPolynomial σ K)) :
    Module.finrank Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))) =
      Module.finrank K (MvPolynomial σ K ⧸ I) := by
  rw [← (baseChangeQuotientEquiv Ω I).toLinearEquiv.finrank_eq, Module.finrank_baseChange]

private lemma conj_baseChange_lmul_eq_lmul_map (I : Ideal (MvPolynomial σ K))
    (f : MvPolynomial σ K) :
    (baseChangeQuotientEquiv Ω I).toLinearEquiv.conj
        ((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).baseChange Ω) =
      Algebra.lmul Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω)))
        (Ideal.Quotient.mk _ (f.map (algebraMap K Ω))) := by
  let e := baseChangeQuotientEquiv Ω I
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  change e (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).baseChange Ω)
      (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | tmul c a =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [LinearMap.baseChange_tmul]
    change e (c ⊗ₜ[K] (Ideal.Quotient.mk I f * Ideal.Quotient.mk I p)) =
      Ideal.Quotient.mk _ (f.map (algebraMap K Ω)) * e (c ⊗ₜ[K] Ideal.Quotient.mk I p)
    rw [← map_mul, baseChangeQuotientEquiv_apply_tmul, baseChangeQuotientEquiv_apply_tmul,
      ← map_mul, smul_eq_C_mul, smul_eq_C_mul]
    exact congrArg (Ideal.Quotient.mk _) (by rw [map_mul, mul_left_comm])

/-- **Base-change invariance of `charpoly`**: extending scalars from `K` to `Ω` maps
`(Algebra.lmul K (MvPolynomial σ K ⧸ I) (mk I f)).charpoly` along `algebraMap K Ω`. -/
theorem charpoly_lmul_map_algebraMap (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    [FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω)))]
    (f : MvPolynomial σ K) :
    (Algebra.lmul Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω)))
        (Ideal.Quotient.mk _ (f.map (algebraMap K Ω)))).charpoly =
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly.map
        (algebraMap K Ω) := by
  rw [← conj_baseChange_lmul_eq_lmul_map (Ω := Ω) I f, LinearEquiv.charpoly_conj,
    LinearMap.charpoly_baseChange]

/-- **Base-change invariance of `Algebra.trace`**: extending scalars from `K` to `Ω` commutes with
the regular trace on a finite-dimensional quotient `MvPolynomial σ K ⧸ I`. -/
theorem algebraMap_trace_lmul_eq_trace_map (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    algebraMap K Ω (Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)) =
      Algebra.trace Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω)))
        (Ideal.Quotient.mk _ (f.map (algebraMap K Ω))) := by
  rw [Algebra.trace_apply, Algebra.trace_apply, ← conj_baseChange_lmul_eq_lmul_map (Ω := Ω) I f,
    LinearMap.trace_conj', LinearMap.trace_baseChange]

end BaseChangeField

end MvPolynomial

/-! ### 2. Local Nilpotent-Flag Characteristic Polynomial and Trace -/

namespace Algebra

section NilpotentFlag

variable {Ω A : Type*} [Field Ω] [CommRing A] [Algebra Ω A]

private lemma isNilpotent_sub_of_ker {ε : A →ₐ[Ω] Ω}
    (hker : IsNilpotent (RingHom.ker ε.toRingHom)) (a : A) :
    IsNilpotent (a - algebraMap Ω A (ε a)) := by
  obtain ⟨k, hk⟩ := hker
  refine ⟨k, ?_⟩
  have hmem : a - algebraMap Ω A (ε a) ∈ RingHom.ker ε.toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hpow : (a - algebraMap Ω A (ε a)) ^ k ∈ (RingHom.ker ε.toRingHom) ^ k :=
    Ideal.pow_mem_pow hmem k
  rwa [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow

variable [FiniteDimensional Ω A]

/-- If `a - algebraMap Ω A c` is nilpotent in a finite-dimensional commutative `Ω`-algebra `A`,
then `(Algebra.lmul Ω A a).charpoly = (X - C c) ^ Module.finrank Ω A`. -/
theorem charpoly_lmul_of_isNilpotent_sub (a : A) (c : Ω)
    (hn : IsNilpotent (a - algebraMap Ω A c)) :
    (Algebra.lmul Ω A a).charpoly = (Polynomial.X - Polynomial.C c) ^ Module.finrank Ω A := by
  refine LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul _ _ ?_
  convert hn.map (Algebra.lmul Ω A) using 1
  ext x
  simp [Algebra.smul_def]

/-- If `a - algebraMap Ω A c` is nilpotent in a finite-dimensional commutative `Ω`-algebra `A`,
then `Algebra.trace Ω A a = (Module.finrank Ω A : Ω) * c`. -/
theorem trace_of_isNilpotent_sub (a : A) (c : Ω) (hn : IsNilpotent (a - algebraMap Ω A c)) :
    Algebra.trace Ω A a = (Module.finrank Ω A : Ω) * c := by
  have h0 : LinearMap.trace Ω A (Algebra.lmul Ω A (a - algebraMap Ω A c)) = 0 :=
    IsReduced.eq_zero _ (LinearMap.isNilpotent_trace_of_isNilpotent (hn.map (Algebra.lmul Ω A)))
  rw [map_sub, map_sub, sub_eq_zero] at h0
  rw [Algebra.trace_apply, h0, Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul,
    Module.End.one_eq_id, LinearMap.trace_id, smul_eq_mul, mul_comm]

/-- **Local nilpotent-flag characteristic polynomial**: for any finite-dimensional commutative
`Ω`-algebra `A` and `ε : A →ₐ[Ω] Ω` with nilpotent kernel,
`(Algebra.lmul Ω A a).charpoly = (X - C (ε a)) ^ Module.finrank Ω A`. -/
theorem charpoly_lmul_of_isNilpotent_ker (ε : A →ₐ[Ω] Ω)
    (hker : IsNilpotent (RingHom.ker ε.toRingHom)) (a : A) :
    (Algebra.lmul Ω A a).charpoly = (Polynomial.X - Polynomial.C (ε a)) ^ Module.finrank Ω A :=
  charpoly_lmul_of_isNilpotent_sub a (ε a) (isNilpotent_sub_of_ker hker a)

/-- **Local nilpotent-flag trace**: for any finite-dimensional commutative `Ω`-algebra `A` and
`ε : A →ₐ[Ω] Ω` with nilpotent kernel, `Algebra.trace Ω A a = (Module.finrank Ω A : Ω) * ε a`. -/
theorem trace_of_isNilpotent_ker (ε : A →ₐ[Ω] Ω)
    (hker : IsNilpotent (RingHom.ker ε.toRingHom)) (a : A) :
    Algebra.trace Ω A a = (Module.finrank Ω A : Ω) * ε a :=
  trace_of_isNilpotent_sub a (ε a) (isNilpotent_sub_of_ker hker a)

end NilpotentFlag

end Algebra

/-! ### 3. Zero-Dimensional Artinian Decomposition and Local Multiplicity -/

namespace MvPolynomial

section ArtinianHelpers

variable {Ω σ : Type*} [Field Ω]

private lemma ker_zeroLocusEquivAlgHom_symm_isMaximal (I : Ideal (MvPolynomial σ Ω))
    (z : zeroLocus Ω I) :
    (RingHom.ker ((zeroLocusEquivAlgHom Ω I).symm z).toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨algebraMap Ω (MvPolynomial σ Ω ⧸ I) c, by simp⟩

private lemma comap_mk_isMaximal (I : Ideal (MvPolynomial σ Ω))
    (M : MaximalSpectrum (MvPolynomial σ Ω ⧸ I)) :
    (M.asIdeal.comap (Ideal.Quotient.mk I)).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

private lemma nilradical_pow_finrank_succ_eq_bot {A : Type*} [CommRing A] [Algebra Ω A]
    [FiniteDimensional Ω A] :
    nilradical A ^ (Module.finrank Ω A + 1) = ⊥ := by
  have _ : IsArtinianRing A := IsArtinianRing.of_finite Ω A
  have hle : nilradical A ≤ Ring.jacobson A :=
    nilradical_eq_sInf A ▸ le_sInf fun _I hI ↦ sInf_le (Ideal.IsMaximal.isPrime ⟨hI⟩)
  obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hnilN : nilradical A ^ N = ⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_right_mono hle N).trans_eq (hN.trans Ideal.zero_eq_bot))
  have hstab : ∀ k : ℕ, nilradical A ^ k = nilradical A ^ (k + 1) → nilradical A ^ k = ⊥ := by
    intro k hk
    have hconst : ∀ m : ℕ, nilradical A ^ (k + m) = nilradical A ^ k := fun m ↦ by
      induction m with
      | zero => simp
      | succ j ihj => rw [← add_assoc, pow_succ, ihj, ← pow_succ, ← hk]
    rw [← hconst N]
    exact eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_add_left N k)).trans_eq hnilN)
  have hex : ∃ k ≤ Module.finrank Ω A, nilradical A ^ k = nilradical A ^ (k + 1) := by
    by_contra hnone
    push Not at hnone
    have hbound : ∀ k ≤ Module.finrank Ω A + 1,
        Module.finrank Ω ((nilradical A ^ k : Ideal A).restrictScalars Ω) + k ≤
          Module.finrank Ω A := by
      intro k
      induction k with
      | zero => intro _; simp [Submodule.finrank_le]
      | succ j ihj =>
        intro hj
        have h1 := ihj (Nat.le_of_succ_le hj)
        have hlt_id : nilradical A ^ (j + 1) < nilradical A ^ j :=
          lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ j))
            (hnone j (Nat.lt_succ_iff.mp hj)).symm
        have hlt : ((nilradical A ^ (j + 1) : Ideal A).restrictScalars Ω) <
            ((nilradical A ^ j : Ideal A).restrictScalars Ω) := hlt_id
        have h2 := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    have := hbound (Module.finrank Ω A + 1) le_rfl
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hex
  exact eq_bot_iff.mpr
    ((Ideal.pow_le_pow_right (Nat.le_succ_of_le hk_le)).trans_eq (hstab k hk_eq))

end ArtinianHelpers

section ArtinianDecomposition

variable {Ω σ : Type*} [Field Ω] [IsAlgClosed Ω] [Finite σ]

/-- **Point-to-maximal-spectrum bijection**: over an algebraically closed field `Ω` and finite `σ`,
points `z ∈ zeroLocus Ω I` correspond bijectively to maximal ideals of `MvPolynomial σ Ω ⧸ I`. -/
def zeroLocusEquivMaximalSpectrum (I : Ideal (MvPolynomial σ Ω)) :
    zeroLocus Ω I ≃ MaximalSpectrum (MvPolynomial σ Ω ⧸ I) where
  toFun z := ⟨RingHom.ker ((zeroLocusEquivAlgHom Ω I).symm z).toRingHom,
    ker_zeroLocusEquivAlgHom_symm_isMaximal I z⟩
  invFun M :=
    let P : MaximalSpectrum (MvPolynomial σ Ω) :=
      ⟨M.asIdeal.comap (Ideal.Quotient.mk I), comap_mk_isMaximal I M⟩
    ⟨(maximalSpectrumEquiv Ω σ).symm P, fun p hp ↦ by
      rw [aeval_eq_eval, ← mem_asIdeal_iff_eval_symm_eq_zero P p]
      change Ideal.Quotient.mk I p ∈ M.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact M.asIdeal.zero_mem⟩
  left_inv z := by
    apply Subtype.ext
    rw [maximalSpectrumEquiv_symm_apply_eq_iff]
    ext p
    simp [Ideal.mem_comap, aeval_eq_eval]
  right_inv M := by
    apply MaximalSpectrum.ext
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      zeroLocusEquivAlgHom_symm_apply_mk, aeval_eq_eval]
    exact (mem_asIdeal_iff_eval_symm_eq_zero
      ⟨M.asIdeal.comap (Ideal.Quotient.mk I), comap_mk_isMaximal I M⟩ p).symm

/-- An element `a` lies in `(zeroLocusEquivMaximalSpectrum I z).asIdeal` iff evaluation at `z`
annihilates `a`. -/
@[simp]
theorem mem_zeroLocusEquivMaximalSpectrum_asIdeal_iff (I : Ideal (MvPolynomial σ Ω))
    (z : zeroLocus Ω I) (a : MvPolynomial σ Ω ⧸ I) :
    a ∈ (zeroLocusEquivMaximalSpectrum I z).asIdeal ↔ (zeroLocusEquivAlgHom Ω I).symm z a = 0 := by
  rfl

/-- `Ideal.Quotient.mk I p` lies in `(zeroLocusEquivMaximalSpectrum I z).asIdeal` iff
`eval z.1 p = 0`. -/
theorem mk_mem_zeroLocusEquivMaximalSpectrum_asIdeal_iff (I : Ideal (MvPolynomial σ Ω))
    (z : zeroLocus Ω I) (p : MvPolynomial σ Ω) :
    Ideal.Quotient.mk I p ∈ (zeroLocusEquivMaximalSpectrum I z).asIdeal ↔ eval z.val p = 0 := by
  simp [aeval_eq_eval]

/-- Membership of `Ideal.Quotient.mk I p` in a maximal ideal `M` is equivalent to vanishing of `p`
at `(zeroLocusEquivMaximalSpectrum I).symm M`. -/
theorem zeroLocusEquivMaximalSpectrum_symm_mem_iff (I : Ideal (MvPolynomial σ Ω))
    (M : MaximalSpectrum (MvPolynomial σ Ω ⧸ I)) (p : MvPolynomial σ Ω) :
    Ideal.Quotient.mk I p ∈ M.asIdeal ↔
      eval ((zeroLocusEquivMaximalSpectrum I).symm M).val p = 0 := by
  rw [← mk_mem_zeroLocusEquivMaximalSpectrum_asIdeal_iff I
    ((zeroLocusEquivMaximalSpectrum I).symm M) p, Equiv.apply_symm_apply]

/-- The local Artinian factor of `MvPolynomial σ Ω ⧸ I` at `z ∈ zeroLocus Ω I`. -/
abbrev localFactor (I : Ideal (MvPolynomial σ Ω)) (z : zeroLocus Ω I) : Type _ :=
  (MvPolynomial σ Ω ⧸ I) ⧸
    (zeroLocusEquivMaximalSpectrum I z).asIdeal ^ (Module.finrank Ω (MvPolynomial σ Ω ⧸ I) + 1)

/-- The canonical residue evaluation `localFactor I z →ₐ[Ω] Ω` factoring evaluation at `z`. -/
def localFactorEval (I : Ideal (MvPolynomial σ Ω)) (z : zeroLocus Ω I) :
    localFactor I z →ₐ[Ω] Ω :=
  Ideal.Quotient.liftₐ _ ((zeroLocusEquivAlgHom Ω I).symm z) fun a ha ↦
    (mem_zeroLocusEquivMaximalSpectrum_asIdeal_iff I z a).mp
      (Ideal.pow_le_self (Nat.succ_ne_zero _) ha)

/-- Evaluating `localFactorEval I z` on a quotient class recovers
`(zeroLocusEquivAlgHom Ω I).symm z`. -/
@[simp]
theorem localFactorEval_mk (I : Ideal (MvPolynomial σ Ω)) (z : zeroLocus Ω I)
    (a : MvPolynomial σ Ω ⧸ I) :
    localFactorEval I z (Ideal.Quotient.mk _ a) = (zeroLocusEquivAlgHom Ω I).symm z a := by
  rfl

/-- The kernel of `localFactorEval I z` is nilpotent. -/
theorem isNilpotent_ker_localFactorEval (I : Ideal (MvPolynomial σ Ω)) (z : zeroLocus Ω I) :
    IsNilpotent (RingHom.ker (localFactorEval I z).toRingHom) := by
  let d := Module.finrank Ω (MvPolynomial σ Ω ⧸ I)
  let m := (zeroLocusEquivMaximalSpectrum I z).asIdeal
  refine ⟨d + 1, ?_⟩
  have hker : RingHom.ker (localFactorEval I z).toRingHom =
      m.map (Ideal.Quotient.mk (m ^ (d + 1))) := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, localFactorEval_mk,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, ?_⟩
    rintro ⟨b, hb, hba⟩
    have hsubm : b - a ∈ m := Ideal.pow_le_self (Nat.succ_ne_zero d) (Ideal.Quotient.eq.mp hba)
    have ha : a ∈ m := by simpa only [sub_sub_cancel] using m.sub_mem hb hsubm
    exact (mem_zeroLocusEquivMaximalSpectrum_asIdeal_iff I z a).mp ha
  rw [hker, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]

/-- **Algebraic multiplicity of a point**: for `z ∈ zeroLocus Ω I` and finite-dimensional
`MvPolynomial σ Ω ⧸ I`, the `Ω`-dimension of `localFactor I z`; and `0` otherwise. -/
def pointMultiplicity (I : Ideal (MvPolynomial σ Ω)) (z : σ → Ω) : ℕ :=
  let _ := Classical.propDecidable (z ∈ zeroLocus Ω I ∧ FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I))
  if hz : z ∈ zeroLocus Ω I ∧ FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I) then
    Module.finrank Ω (localFactor I ⟨z, hz.1⟩)
  else 0

/-- For a finite-dimensional quotient and `z : zeroLocus Ω I`, `pointMultiplicity I z` equals
`Module.finrank Ω (localFactor I z)`. -/
theorem pointMultiplicity_eq_finrank_localFactor (I : Ideal (MvPolynomial σ Ω))
    [hfd : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I)] (z : zeroLocus Ω I) :
    pointMultiplicity I z.val = Module.finrank Ω (localFactor I z) := by
  unfold pointMultiplicity
  rw [dite_eq_left]
  exact ⟨z.property, hfd⟩

/-- Every point `z ∈ zeroLocus Ω I` of a finite-dimensional quotient has strictly positive
multiplicity. -/
theorem pointMultiplicity_pos_of_mem (I : Ideal (MvPolynomial σ Ω))
    [FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I)] {z : σ → Ω} (hz : z ∈ zeroLocus Ω I) :
    0 < pointMultiplicity I z := by
  rw [pointMultiplicity_eq_finrank_localFactor I ⟨z, hz⟩]
  have _ : Nontrivial (localFactor I ⟨z, hz⟩) :=
    RingHom.domain_nontrivial (localFactorEval I ⟨z, hz⟩).toRingHom
  exact Module.finrank_pos

/-- Points outside `zeroLocus Ω I` have multiplicity `0`. -/
theorem pointMultiplicity_eq_zero_of_notMem (I : Ideal (MvPolynomial σ Ω))
    {z : σ → Ω} (hz : z ∉ zeroLocus Ω I) :
    pointMultiplicity I z = 0 := by
  unfold pointMultiplicity
  rw [dite_eq_right]
  intro h
  exact hz h.1

/-- **Artinian Chinese-remainder decomposition**: for a finite-dimensional quotient
`MvPolynomial σ Ω ⧸ I` over an algebraically closed field `Ω`, the canonical product map
`MvPolynomial σ Ω ⧸ I → ∀ z : zeroLocus Ω I, localFactor I z` is an `Ω`-algebra isomorphism. -/
def artinianProdEquiv (I : Ideal (MvPolynomial σ Ω))
    [FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I)] :
    (MvPolynomial σ Ω ⧸ I) ≃ₐ[Ω] ∀ z : zeroLocus Ω I, localFactor I z := by
  let R := MvPolynomial σ Ω ⧸ I
  let d := Module.finrank Ω R
  have _ : IsArtinianRing R := IsArtinianRing.of_finite Ω R
  have hnil : nilradical R ^ (d + 1) = ⊥ := nilradical_pow_finrank_succ_eq_bot
  let eMax : zeroLocus Ω I ≃ MaximalSpectrum R := zeroLocusEquivMaximalSpectrum I
  let ψ : R ≃ₐ[R] ∀ M : MaximalSpectrum R, R ⧸ M.asIdeal ^ (d + 1) :=
    (AlgEquiv.quotientBot R R).symm.trans
      ((Ideal.quotientEquivAlgOfEq R hnil.symm).trans
        (IsArtinianRing.quotNilradicalPowEquivPi R (d + 1)))
  let φ : R →ₐ[Ω] ∀ z : zeroLocus Ω I, localFactor I z :=
    AlgHom.pi fun z ↦ Ideal.Quotient.mkₐ Ω ((eMax z).asIdeal ^ (d + 1))
  have hφψ : ∀ (a : R) (z : zeroLocus Ω I), φ a z = ψ a (eMax z) := fun a z ↦ rfl
  refine AlgEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro a b hab
    apply ψ.injective
    funext M
    have hM := congrFun hab (eMax.symm M)
    rw [hφψ, hφψ] at hM
    have hstep : ∀ (N₁ N₂ : MaximalSpectrum R), N₁ = N₂ → ψ a N₁ = ψ b N₁ → ψ a N₂ = ψ b N₂ := by
      rintro N₁ _ rfl h
      exact h
    exact hstep _ M (eMax.apply_symm_apply M) hM
  · intro g
    let h : ∀ M : MaximalSpectrum R, R ⧸ M.asIdeal ^ (d + 1) := fun M ↦
      Ideal.quotientEquivAlgOfEq Ω
        (congrArg (fun N : MaximalSpectrum R ↦ N.asIdeal ^ (d + 1)) (eMax.apply_symm_apply M))
        (g (eMax.symm M))
    have htransport : ∀ (z₁ z₂ : zeroLocus Ω I) (_ : z₁ = z₂)
        (heq : (eMax z₁).asIdeal ^ (d + 1) = (eMax z₂).asIdeal ^ (d + 1)),
        Ideal.quotientEquivAlgOfEq Ω heq (g z₁) = g z₂ := by
      rintro z₁ _ rfl heq
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g z₁)
      rw [← ha]
      exact Ideal.quotientEquivAlgOfEq_mk Ω heq a
    refine ⟨ψ.symm h, funext fun z ↦ ?_⟩
    rw [hφψ, ψ.apply_symm_apply]
    exact htransport (eMax.symm (eMax z)) z (eMax.symm_apply_apply z) _

/-- Applying `artinianProdEquiv I` to `a` at coordinate `z` gives the canonical quotient class. -/
@[simp]
theorem artinianProdEquiv_apply (I : Ideal (MvPolynomial σ Ω))
    [FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I)] (a : MvPolynomial σ Ω ⧸ I) (z : zeroLocus Ω I) :
    artinianProdEquiv I a z = Ideal.Quotient.mk _ a := by
  rfl

/-- The sum of `pointMultiplicity I z` over all `z ∈ zeroLocus Ω I` equals
`Module.finrank Ω (MvPolynomial σ Ω ⧸ I)`. -/
theorem sum_pointMultiplicity_eq_finrank (I : Ideal (MvPolynomial σ Ω))
    [FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I)] :
    ∑ z ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset, pointMultiplicity I z =
      Module.finrank Ω (MvPolynomial σ Ω ⧸ I) := by
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  let _ : Fintype (zeroLocus Ω I) := hfin.fintype
  rw [(artinianProdEquiv I).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype,
    ← Finset.sum_coe_sort hfin.toFinset (pointMultiplicity I)]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z ↦ hfin.mem_toFinset) _ _ fun z ↦ ?_
  exact pointMultiplicity_eq_finrank_localFactor I ⟨z.val, hfin.mem_toFinset.mp z.property⟩

end ArtinianDecomposition

/-! ### 4. Stickelberger's Theorem -/

section RootMultHelper

private lemma rootMultiplicity_prod_X_sub_C_pow {Ω α : Type*} [Field Ω] [DecidableEq Ω]
    (s : Finset α) (g : α → Ω) (m : α → ℕ) (lam : Ω) :
    (∏ z ∈ s, (Polynomial.X - Polynomial.C (g z)) ^ m z).rootMultiplicity lam =
      ∑ z ∈ s with g z = lam, m z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hmul_ne : (Polynomial.X - Polynomial.C (g a)) ^ m a *
        (∏ z ∈ t, (Polynomial.X - Polynomial.C (g z)) ^ m z) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun z _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    rw [Finset.prod_insert hat, Polynomial.rootMultiplicity_mul hmul_ne, ih]
    by_cases hga : g a = lam
    · subst hga
      rw [Polynomial.rootMultiplicity_X_sub_C_pow, Finset.filter_insert]
      simp [hat]
    · have hzero : ((Polynomial.X - Polynomial.C (g a)) ^ m a).rootMultiplicity lam = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_eq_zero, Ne.symm hga])
      rw [hzero, zero_add, Finset.filter_insert]
      simp [hga]

end RootMultHelper

section Stickelberger

variable {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Finite σ]

private lemma conj_artinianProdEquiv_lmul (I : Ideal (MvPolynomial σ Ω))
    [FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I)] (g : MvPolynomial σ Ω) :
    (artinianProdEquiv I).toLinearEquiv.conj
        (Algebra.lmul Ω (MvPolynomial σ Ω ⧸ I) (Ideal.Quotient.mk I g)) =
      LinearMap.piMap fun z : zeroLocus Ω I ↦
        Algebra.lmul Ω (localFactor I z) (Ideal.Quotient.mk _ (Ideal.Quotient.mk I g)) := by
  let e := artinianProdEquiv I
  refine LinearMap.ext fun y ↦ funext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  change e (Ideal.Quotient.mk I g * e.symm (e x)) z =
    Ideal.Quotient.mk _ (Ideal.Quotient.mk I g) * e x z
  rw [e.symm_apply_apply, map_mul]
  rfl

/-- **Stickelberger's theorem (characteristic polynomial form)**: for a zero-dimensional ideal
`I ⊆ MvPolynomial σ K` and an algebraically closed extension `Ω / K`, the characteristic polynomial
of left multiplication by `f` on `MvPolynomial σ K ⧸ I` factors over `Ω` into linear powers
weighted by `pointMultiplicity`. -/
theorem charpoly_lmul_eq_prod (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    ((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
        (algebraMap K Ω) =
      ∏ z ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset,
        (Polynomial.X - Polynomial.C (eval z (f.map (algebraMap K Ω)))) ^
          pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z := by
  let IΩ := I.map (MvPolynomial.map (algebraMap K Ω))
  let fΩ := f.map (algebraMap K Ω)
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ IΩ) :=
    finiteDimensional_quotient_map_algebraMap I
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  let hfinΩ := finite_zeroLocus_of_finiteDimensional (K := Ω) IΩ
  let _ : Fintype (zeroLocus Ω IΩ) := hfinΩ.fintype
  rw [← charpoly_lmul_map_algebraMap (Ω := Ω) I f,
    ← (artinianProdEquiv IΩ).toLinearEquiv.charpoly_conj,
    conj_artinianProdEquiv_lmul IΩ fΩ, LinearMap.charpoly_piMap]
  have hfin_eq : hfinΩ.toFinset = hfin.toFinset := by ext z; simp [IΩ]
  rw [← hfin_eq, ← Finset.prod_coe_sort hfinΩ.toFinset]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun z ↦ hfinΩ.mem_toFinset.symm) _ _ fun z ↦ ?_
  simp only [Equiv.subtypeEquivRight_apply_coe]
  rw [Algebra.charpoly_lmul_of_isNilpotent_ker (localFactorEval IΩ z)
      (isNilpotent_ker_localFactorEval IΩ z),
    localFactorEval_mk, zeroLocusEquivAlgHom_symm_apply_mk, aeval_eq_eval,
    pointMultiplicity_eq_finrank_localFactor IΩ z]

/-- **Stickelberger eigenvalue multiplicity**: the multiplicity of `lam : Ω` as a root of the
characteristic polynomial of left multiplication by `f` equals the sum of `pointMultiplicity` over
all `z ∈ zeroLocus Ω I` with `eval z (f.map (algebraMap K Ω)) = lam`. -/
theorem rootMultiplicity_charpoly_lmul_eq_sum [DecidableEq Ω] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) (lam : Ω) :
    (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
        (algebraMap K Ω)).rootMultiplicity lam =
      ∑ z ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset with
        eval z (f.map (algebraMap K Ω)) = lam,
        pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z := by
  rw [charpoly_lmul_eq_prod I f, rootMultiplicity_prod_X_sub_C_pow]

/-- **Stickelberger root criterion**: `lam : Ω` is a root of the characteristic polynomial of left
multiplication by `f` iff `lam = eval z (f.map (algebraMap K Ω))` for some `z ∈ zeroLocus Ω I`. -/
theorem isRoot_map_charpoly_lmul_iff (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) (lam : Ω) :
    (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
        (algebraMap K Ω)).IsRoot lam ↔
      ∃ z ∈ zeroLocus Ω I, eval z (f.map (algebraMap K Ω)) = lam := by
  classical
  have hne : (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
      (algebraMap K Ω)) ≠ 0 :=
    ((LinearMap.charpoly_monic _).map (algebraMap K Ω)).ne_zero
  rw [← Polynomial.rootMultiplicity_pos hne, rootMultiplicity_charpoly_lmul_eq_sum I f lam,
    Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))) :=
    finiteDimensional_quotient_map_algebraMap I
  constructor
  · rintro ⟨z, hz, _⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz
    exact ⟨z, hz.1, hz.2⟩
  · rintro ⟨z, hz, hval⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hz, hval⟩,
      pointMultiplicity_pos_of_mem _ (by simpa [zeroLocus_map_algebraMap] using hz)⟩

/-- **Stickelberger eigenvalue spectrum (root-set form)**: `lam : Ω` lies in the `Ω`-root set of
`(Algebra.lmul K (MvPolynomial σ K ⧸ I) (mk I f)).charpoly` iff
`lam = eval z (f.map (algebraMap K Ω))` for some `z ∈ zeroLocus Ω I`. -/
theorem mem_eigenvalues_charpoly_lmul_iff (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) (lam : Ω) :
    lam ∈ ((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).rootSet Ω ↔
      ∃ z ∈ zeroLocus Ω I, eval z (f.map (algebraMap K Ω)) = lam := by
  rw [Polynomial.mem_rootSet_of_ne (LinearMap.charpoly_monic _).ne_zero, Polynomial.aeval_def,
    ← Polynomial.eval_map, ← Polynomial.IsRoot.def, isRoot_map_charpoly_lmul_iff]

/-- **Stickelberger eigenvalue spectrum (`HasEigenvalue` form)**: `lam : Ω` is an eigenvalue of
left multiplication by `f.map (algebraMap K Ω)` on `MvPolynomial σ Ω ⧸ I_Ω` iff
`lam = eval z (f.map (algebraMap K Ω))` for some `z ∈ zeroLocus Ω I`. -/
theorem hasEigenvalue_lmul_map_iff (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) (lam : Ω) :
    Module.End.HasEigenvalue
        (Algebra.lmul Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω)))
          (Ideal.Quotient.mk _ (f.map (algebraMap K Ω)))) lam ↔
      ∃ z ∈ zeroLocus Ω I, eval z (f.map (algebraMap K Ω)) = lam := by
  let IΩ := I.map (MvPolynomial.map (algebraMap K Ω))
  let fΩ := f.map (algebraMap K Ω)
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ IΩ) :=
    finiteDimensional_quotient_map_algebraMap I
  let T : Module.End Ω (MvPolynomial σ Ω ⧸ IΩ) := Algebra.lmul Ω _ (Ideal.Quotient.mk IΩ fΩ)
  rw [Module.End.hasEigenvalue_iff_isRoot, ← isRoot_map_charpoly_lmul_iff I f lam,
    ← charpoly_lmul_map_algebraMap I f]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, hq⟩ := LinearMap.minpoly_dvd_charpoly T
    rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, h.eq_zero, zero_mul]
  · obtain ⟨q, hq⟩ := LinearMap.charpoly_dvd_minpoly_pow T
    have hT : T.charpoly.eval lam = 0 := h.eq_zero
    have hpow : (minpoly Ω T ^ Module.finrank Ω (MvPolynomial σ Ω ⧸ IΩ)).eval lam = 0 := by
      have := congrArg (Polynomial.eval lam) hq
      rw [Polynomial.eval_mul, hT, zero_mul] at this
      exact this
    rw [Polynomial.eval_pow] at hpow
    exact eq_zero_of_pow_eq_zero hpow

/-- **Stickelberger's trace formula**: the trace of left multiplication by `f` equals the
multiplicity-weighted sum of `eval z (f.map (algebraMap K Ω))` over `z ∈ zeroLocus Ω I`. -/
theorem algebraMap_trace_lmul_eq_sum (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    algebraMap K Ω (Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)) =
      ∑ z ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset,
        (pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z : Ω) *
          eval z (f.map (algebraMap K Ω)) := by
  let IΩ := I.map (MvPolynomial.map (algebraMap K Ω))
  let fΩ := f.map (algebraMap K Ω)
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ IΩ) :=
    finiteDimensional_quotient_map_algebraMap I
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  let hfinΩ := finite_zeroLocus_of_finiteDimensional (K := Ω) IΩ
  let _ : Fintype (zeroLocus Ω IΩ) := hfinΩ.fintype
  rw [algebraMap_trace_lmul_eq_trace_map (Ω := Ω) I f, Algebra.trace_apply,
    ← LinearMap.trace_conj' _ (artinianProdEquiv IΩ).toLinearEquiv,
    conj_artinianProdEquiv_lmul IΩ fΩ, LinearMap.trace_piMap]
  have hfin_eq : hfinΩ.toFinset = hfin.toFinset := by ext z; simp [IΩ]
  rw [← hfin_eq, ← Finset.sum_coe_sort hfinΩ.toFinset]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z ↦ hfinΩ.mem_toFinset.symm) _ _ fun z ↦ ?_
  simp only [Equiv.subtypeEquivRight_apply_coe]
  rw [← Algebra.trace_apply,
    Algebra.trace_of_isNilpotent_ker (localFactorEval IΩ z)
      (isNilpotent_ker_localFactorEval IΩ z),
    localFactorEval_mk, zeroLocusEquivAlgHom_symm_apply_mk, aeval_eq_eval,
    pointMultiplicity_eq_finrank_localFactor IΩ z]

private def piAlgHomEquivSigma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)] :
    ((∀ i, A i) →ₐ[K] Ω) ≃ Σ i, (A i →ₐ[K] Ω) := by
  have hmul_s : ∀ (i : ι) (a b : A i),
      Pi.single (M := A) i a * Pi.single (M := A) i b = Pi.single i (a * b) := fun i a b ↦ by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hmul_ne : ∀ {i j : ι}, i ≠ j →
      Pi.single (M := A) i 1 * Pi.single (M := A) j 1 = 0 := fun {i j} hij ↦ by
    ext k
    by_cases hk : k = i
    · subst hk; simp [hij]
    · simp [hk]
  have hex : ∀ φ : (∀ i, A i) →ₐ[K] Ω,
      ∃ i, φ (Pi.single i (1 : A i)) = 1 ∧ ∀ j ≠ i, φ (Pi.single j (1 : A j)) = 0 := by
    intro φ
    have hsum : ∑ i : ι, φ (Pi.single i (1 : A i)) = 1 := by
      rw [← map_sum, show (∑ i : ι, Pi.single i (1 : A i)) = (1 : ∀ i, A i) by
        ext j; simp [Finset.sum_apply], map_one]
    have hne : ∃ i, φ (Pi.single i (1 : A i)) ≠ 0 := by
      by_contra h0; push Not at h0
      rw [Finset.sum_eq_zero fun i _ ↦ h0 i] at hsum; exact zero_ne_one hsum
    obtain ⟨i, hi⟩ := hne
    have hi1 : φ (Pi.single i (1 : A i)) = 1 := by
      have hid : φ (Pi.single i (1 : A i)) * φ (Pi.single i (1 : A i)) =
          φ (Pi.single i (1 : A i)) := by rw [← map_mul, hmul_s, mul_one]
      exact mul_left_cancel₀ hi (hid.trans (mul_one _).symm)
    refine ⟨i, hi1, fun j hji ↦ ?_⟩
    have h0 : φ (Pi.single i (1 : A i)) * φ (Pi.single j (1 : A j)) = 0 := by
      rw [← map_mul, hmul_ne hji.symm, map_zero]
    rwa [hi1, one_mul] at h0
  refine
    { toFun := fun φ ↦
        let i := (hex φ).choose
        let hi := (hex φ).choose_spec.1
        ⟨i,
          { toFun := fun a ↦ φ (Pi.single i a)
            map_one' := hi
            map_mul' := fun a b ↦ by rw [← map_mul, hmul_s]
            map_zero' := by simp
            map_add' := fun a b ↦ by rw [← map_add, Pi.single_add]
            commutes' := fun c ↦ by
              have hsc : Pi.single (M := A) i (algebraMap K (A i) c) =
                  c • Pi.single (M := A) i 1 := by
                ext j
                by_cases hj : j = i
                · subst hj; simp [Algebra.algebraMap_eq_smul_one]
                · simp [hj]
              rw [hsc, map_smul, hi, Algebra.algebraMap_eq_smul_one] }⟩
      invFun := fun ⟨i, ψ⟩ ↦ ψ.comp (Pi.evalAlgHom K A i)
      left_inv := fun φ ↦ AlgHom.ext fun x ↦ by
        let i := (hex φ).choose
        let h0 := (hex φ).choose_spec.2
        have hx : x = ∑ j : ι, Pi.single j (x j) := by
          ext j; simp [Finset.sum_apply]
        change φ (Pi.single i (x i)) = φ x
        conv_rhs => rw [hx, map_sum]
        symm
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)
        rw [show Pi.single (M := A) j (x j) = Pi.single j (x j) * Pi.single j 1 by
          rw [hmul_s, mul_one], map_mul, h0 j hji, mul_zero]
      right_inv := fun ⟨i, ψ⟩ ↦ by
        let φ : (∀ k, A k) →ₐ[K] Ω := ψ.comp (Pi.evalAlgHom K A i)
        have hspec : (hex φ).choose = i := by
          by_contra hne
          have h1 := (hex φ).choose_spec.1
          change ψ (Pi.single (M := A) (hex φ).choose 1 i) = 1 at h1
          rw [Pi.single_eq_of_ne (Ne.symm hne), map_zero] at h1
          exact zero_ne_one h1
        have hmk : ∀ (k : ι) (hk : k = i) (h1 : φ (Pi.single k (1 : A k)) = 1),
            (⟨k,
              { toFun := fun a ↦ φ (Pi.single k a)
                map_one' := h1
                map_mul' := fun a b ↦ by rw [← map_mul, hmul_s]
                map_zero' := by simp
                map_add' := fun a b ↦ by rw [← map_add, Pi.single_add]
                commutes' := fun c ↦ by
                  have hsc : Pi.single (M := A) k (algebraMap K (A k) c) =
                      c • Pi.single (M := A) k 1 := by
                    ext m
                    by_cases hm : m = k
                    · subst hm; simp [Algebra.algebraMap_eq_smul_one]
                    · simp [hm]
                  rw [hsc, map_smul, h1, Algebra.algebraMap_eq_smul_one] }⟩ :
                Σ k, (A k →ₐ[K] Ω)) =
              ⟨i, ψ⟩ := by
          rintro _ rfl _
          congr 1
          ext a
          simp [φ]
        exact hmk _ hspec _ }

/-- Over a field `K` of characteristic zero, every point of a finite-dimensional radical ideal
`I ⊆ MvPolynomial σ K` has algebraic multiplicity `1` after base change to `Ω`. -/
theorem pointMultiplicity_eq_one_of_isRadical [CharZero K] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (hI : I.IsRadical) {z : σ → Ω}
    (hz : z ∈ zeroLocus Ω I) :
    pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z = 1 := by
  classical
  let R := MvPolynomial σ K ⧸ I
  let IΩ := I.map (MvPolynomial.map (algebraMap K Ω))
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ IΩ) :=
    finiteDimensional_quotient_map_algebraMap I
  have _ : IsReduced R := ⟨fun x ⟨n, hn⟩ ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI ⟨n, hn⟩)⟩
  have _ : IsArtinianRing R := IsArtinianRing.of_finite K R
  let ePi : R ≃ₐ[K] ∀ M : MaximalSpectrum R, R ⧸ M.asIdeal :=
    (IsArtinianRing.equivPi R).restrictScalars K
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  have hcard_hom : Nat.card (R →ₐ[K] Ω) = Module.finrank K R := by
    have heq1 : (R →ₐ[K] Ω) ≃ ((∀ M : MaximalSpectrum R, R ⧸ M.asIdeal) →ₐ[K] Ω) :=
      { toFun := fun φ ↦ φ.comp ePi.symm.toAlgHom
        invFun := fun ψ ↦ ψ.comp ePi.toAlgHom
        left_inv := fun φ ↦ AlgHom.ext fun x ↦ by simp
        right_inv := fun ψ ↦ AlgHom.ext fun x ↦ by simp }
    rw [Nat.card_congr
        (heq1.trans (piAlgHomEquivSigma (fun M : MaximalSpectrum R ↦ R ⧸ M.asIdeal))),
      Nat.card_sigma, ePi.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    let _ : Field (R ⧸ M.asIdeal) := Ideal.Quotient.field M.asIdeal
    have _ : FiniteDimensional K (R ⧸ M.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K M.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have _ : Algebra.IsSeparable K (R ⧸ M.asIdeal) := inferInstance
    rw [Nat.card_eq_fintype_card, AlgHom.card K (R ⧸ M.asIdeal) Ω]
  have hcard_Z : hfin.toFinset.card = Module.finrank K R := by
    rw [← hcard_hom, Nat.card_congr (zeroLocusEquivAlgHom Ω I), Nat.card_coe_set_eq,
      ← Set.ncard_coe_finset, hfin.coe_toFinset]
  have hsum : ∑ w ∈ hfin.toFinset, pointMultiplicity IΩ w = ∑ _w ∈ hfin.toFinset, 1 := by
    have hfin_eq :
        (finite_zeroLocus_of_finiteDimensional (K := Ω) IΩ).toFinset = hfin.toFinset := by
      ext w; simp [IΩ]
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_Z,
      ← finrank_quotient_map_algebraMap (Ω := Ω) I,
      ← sum_pointMultiplicity_eq_finrank IΩ, hfin_eq]
  have hge : ∀ w ∈ hfin.toFinset, 1 ≤ pointMultiplicity IΩ w := fun w hw ↦
    pointMultiplicity_pos_of_mem IΩ (by simpa [IΩ, hfin] using hw)
  by_contra hne
  have hgt : 1 < pointMultiplicity IΩ z :=
    lt_of_le_of_ne (hge z (hfin.mem_toFinset.mpr hz)) (Ne.symm hne)
  have hstrict := Finset.sum_lt_sum hge ⟨z, hfin.mem_toFinset.mpr hz, hgt⟩
  omega

end Stickelberger

/-! ### 5. Univariate Eliminant, Galois Group, and Separating Linear Forms -/

section EliminantAndGalois

variable {K σ : Type*} [Field K]

/-- The **univariate eliminant** of `f` modulo `I`, defined as `minpoly K (Ideal.Quotient.mk I f)`.
-/
def eliminant (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) : Polynomial K :=
  minpoly K (Ideal.Quotient.mk I f)

/-- Definitional expansion of `MvPolynomial.eliminant`. -/
theorem eliminant_def (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    eliminant I f = minpoly K (Ideal.Quotient.mk I f) := by
  rfl

/-- `eliminant I f` annihilates `Ideal.Quotient.mk I f`. -/
@[simp]
theorem aeval_mk_eliminant (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    Polynomial.aeval (Ideal.Quotient.mk I f) (eliminant I f) = 0 :=
  minpoly.aeval K (Ideal.Quotient.mk I f)

/-- The kernel of `Polynomial.aeval (Ideal.Quotient.mk I f)` equals `Ideal.span {eliminant I f}`.
-/
theorem ker_aeval_mk_eq_span_eliminant (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    RingHom.ker (Polynomial.aeval (Ideal.Quotient.mk I f) :
        Polynomial K →ₐ[K] MvPolynomial σ K ⧸ I).toRingHom =
      Ideal.span {eliminant I f} := by
  ext p
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton,
    eliminant_def, minpoly.dvd_iff]

/-- The ideal generated by `eliminant I f` equals the contraction of `I` along `Polynomial.aeval f`.
-/
theorem span_eliminant_eq_comap (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    Ideal.span {eliminant I f} =
      I.comap (Polynomial.aeval f : Polynomial K →ₐ[K] MvPolynomial σ K).toRingHom := by
  have hcomp : (Ideal.Quotient.mkₐ K I).comp (Polynomial.aeval f) =
      Polynomial.aeval (Ideal.Quotient.mk I f) := by
    apply Polynomial.algHom_ext; simp
  rw [← ker_aeval_mk_eq_span_eliminant]
  ext p
  rw [RingHom.mem_ker, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, RingHom.coe_coe, ← Ideal.Quotient.eq_zero_iff_mem]
  change Polynomial.aeval (Ideal.Quotient.mk I f) p = 0 ↔
    ((Ideal.Quotient.mkₐ K I).comp (Polynomial.aeval f)) p = 0
  rw [hcomp]

/-- **Coordinate elimination ideal**: `Ideal.span {eliminant I (X i)}` equals `I ∩ K[X_i]`. -/
theorem span_eliminant_X_eq_comap (I : Ideal (MvPolynomial σ K)) (i : σ) :
    Ideal.span {eliminant I (X i)} =
      I.comap (Polynomial.aeval (X i) : Polynomial K →ₐ[K] MvPolynomial σ K).toRingHom :=
  span_eliminant_eq_comap I (X i)

section FiniteDimEliminant

variable (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]

/-- When `MvPolynomial σ K ⧸ I` is finite-dimensional over `K`, `eliminant I f` is monic. -/
theorem monic_eliminant (f : MvPolynomial σ K) : (eliminant I f).Monic :=
  minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) (Ideal.Quotient.mk I f))

/-- When `MvPolynomial σ K ⧸ I` is finite-dimensional over `K`, `eliminant I f` is nonzero. -/
theorem eliminant_ne_zero (f : MvPolynomial σ K) : eliminant I f ≠ 0 :=
  minpoly.ne_zero_of_finite K _

/-- `eliminant I f` divides the characteristic polynomial of left multiplication by `f`. -/
theorem eliminant_dvd_charpoly_lmul (f : MvPolynomial σ K) :
    eliminant I f ∣ (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly :=
  minpoly.dvd K _ (Algebra.aeval_self_charpoly_lmul _)

/-- The characteristic polynomial of left multiplication by `f` divides
`eliminant I f ^ Module.finrank K (MvPolynomial σ K ⧸ I)`. -/
theorem charpoly_lmul_dvd_eliminant_pow (f : MvPolynomial σ K) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly ∣
      eliminant I f ^ Module.finrank K (MvPolynomial σ K ⧸ I) := by
  have heq : (Algebra.lmul K (MvPolynomial σ K ⧸ I)).comp
      (Polynomial.aeval (Ideal.Quotient.mk I f)) =
      Polynomial.aeval (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)) := by
    apply Polynomial.algHom_ext; simp
  have hmin : minpoly K (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)) =
      eliminant I f := by
    apply minpoly.unique _ _ (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) _))
    · have h0 := minpoly.aeval K (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f))
      rw [← heq, AlgHom.comp_apply] at h0
      have h1 := congrArg (fun T : Module.End K (MvPolynomial σ K ⧸ I) ↦ T 1) h0
      simpa using h1
    · intro q hqm hq
      apply minpoly.min K _ hqm
      rw [← heq, AlgHom.comp_apply, hq, map_zero]
  rw [← hmin]
  exact LinearMap.charpoly_dvd_minpoly_pow _

/-- Every root of `eliminant I f` in a `K`-algebra `E` is also a root of the characteristic
polynomial of left multiplication by `f`. -/
theorem charpoly_lmul_eq_zero_of_eliminant {E : Type*} [CommRing E] [Algebra K E]
    (f : MvPolynomial σ K) {t : E} (ht : Polynomial.aeval t (eliminant I f) = 0) :
    Polynomial.aeval t
        (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0 := by
  obtain ⟨q, hq⟩ := eliminant_dvd_charpoly_lmul I f
  rw [hq, map_mul, ht, zero_mul]

/-- Over any `K`-algebra domain `E`, the roots of the characteristic polynomial of left
multiplication by `f` coincide with the roots of `eliminant I f`. -/
theorem aeval_charpoly_lmul_eq_zero_iff_eliminant {E : Type*} [CommRing E] [IsDomain E]
    [Algebra K E] (f : MvPolynomial σ K) (t : E) :
    Polynomial.aeval t
        (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0 ↔
      Polynomial.aeval t (eliminant I f) = 0 := by
  refine ⟨fun h ↦ ?_, charpoly_lmul_eq_zero_of_eliminant I f⟩
  obtain ⟨q, hq⟩ := charpoly_lmul_dvd_eliminant_pow I f
  have hpow : Polynomial.aeval t (eliminant I f) ^
      Module.finrank K (MvPolynomial σ K ⧸ I) = 0 := by
    rw [← map_pow, hq, map_mul, h, zero_mul]
  exact eq_zero_of_pow_eq_zero hpow

/-- **Equal-degree eliminant isomorphism**: when `(eliminant I f).natDegree` equals
`Module.finrank K (MvPolynomial σ K ⧸ I)`,
`AdjoinRoot (eliminant I f) ≃ₐ[K] (MvPolynomial σ K ⧸ I)`. -/
def adjoinRootEliminantEquiv (f : MvPolynomial σ K)
    (hdeg : (eliminant I f).natDegree = Module.finrank K (MvPolynomial σ K ⧸ I)) :
    AdjoinRoot (eliminant I f) ≃ₐ[K] (MvPolynomial σ K ⧸ I) := by
  let g := eliminant I f
  let φ : AdjoinRoot g →ₐ[K] (MvPolynomial σ K ⧸ I) :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId K (MvPolynomial σ K ⧸ I)) (Ideal.Quotient.mk I f)
      (by simpa [Polynomial.aeval_def] using aeval_mk_eliminant I f)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    have hp : Polynomial.aeval (Ideal.Quotient.mk I f) p = 0 := by
      simpa [φ, AdjoinRoot.liftAlgHom_mk, Polynomial.aeval_def] using hx
    exact AdjoinRoot.mk_eq_zero.mpr (minpoly.dvd K _ hp)
  have hfin : Module.finrank K (AdjoinRoot g) = Module.finrank K (MvPolynomial σ K ⧸ I) := by
    rw [(AdjoinRoot.powerBasis (eliminant_ne_zero I f)).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have _ : FiniteDimensional K (AdjoinRoot g) :=
    (AdjoinRoot.powerBasis (eliminant_ne_zero I f)).finite
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap) hfin).mp hinj⟩
  exact AlgEquiv.ofBijective φ hbij

/-- `adjoinRootEliminantEquiv` sends `AdjoinRoot.root (eliminant I f)` to `Ideal.Quotient.mk I f`.
-/
@[simp]
theorem adjoinRootEliminantEquiv_apply_root (f : MvPolynomial σ K)
    (hdeg : (eliminant I f).natDegree = Module.finrank K (MvPolynomial σ K ⧸ I)) :
    adjoinRootEliminantEquiv I f hdeg (AdjoinRoot.root (eliminant I f)) =
      Ideal.Quotient.mk I f := by
  exact AdjoinRoot.liftAlgHom_root (eliminant I f) (Algebra.ofId K (MvPolynomial σ K ⧸ I))
    (Ideal.Quotient.mk I f) (by simpa [Polynomial.aeval_def] using aeval_mk_eliminant I f)

/-- `adjoinRootEliminantEquiv` sends `AdjoinRoot.mk (eliminant I f) p` to
`Polynomial.aeval (Ideal.Quotient.mk I f) p`. -/
@[simp]
theorem adjoinRootEliminantEquiv_apply_mk (f : MvPolynomial σ K)
    (hdeg : (eliminant I f).natDegree = Module.finrank K (MvPolynomial σ K ⧸ I))
    (p : Polynomial K) :
    adjoinRootEliminantEquiv I f hdeg (AdjoinRoot.mk (eliminant I f) p) =
      Polynomial.aeval (Ideal.Quotient.mk I f) p := by
  rw [Polynomial.aeval_def]
  exact AdjoinRoot.liftAlgHom_mk (eliminant I f) (Algebra.ofId K (MvPolynomial σ K ⧸ I))
    (Ideal.Quotient.mk I f) (by simpa [Polynomial.aeval_def] using aeval_mk_eliminant I f) p

/-- Automorphism group isomorphism `(MvPolynomial σ K ⧸ I ≃ₐ[K] MvPolynomial σ K ⧸ I) ≃*
(AdjoinRoot (eliminant I f) ≃ₐ[K] AdjoinRoot (eliminant I f))` under the equal-degree condition. -/
def autQuotientEquivAutAdjoinRoot (f : MvPolynomial σ K)
    (hdeg : (eliminant I f).natDegree = Module.finrank K (MvPolynomial σ K ⧸ I)) :
    ((MvPolynomial σ K ⧸ I) ≃ₐ[K] (MvPolynomial σ K ⧸ I)) ≃*
      (AdjoinRoot (eliminant I f) ≃ₐ[K] AdjoinRoot (eliminant I f)) :=
  (adjoinRootEliminantEquiv I f hdeg).symm.autCongr

/-- **Galois group identification (normal `AdjoinRoot` form)**: when `eliminant I f` is irreducible
of degree `Module.finrank K (MvPolynomial σ K ⧸ I)` and `AdjoinRoot (eliminant I f)` is normal over
`K`, the `K`-algebra automorphism group of `MvPolynomial σ K ⧸ I` is isomorphic to
`(eliminant I f).Gal`. -/
def autQuotientEquivGalEliminant (f : MvPolynomial σ K)
    [Fact (Irreducible (eliminant I f))]
    [hnorm : Normal K (AdjoinRoot (eliminant I f))]
    (hdeg : (eliminant I f).natDegree = Module.finrank K (MvPolynomial σ K ⧸ I)) :
    ((MvPolynomial σ K ⧸ I) ≃ₐ[K] (MvPolynomial σ K ⧸ I)) ≃* (eliminant I f).Gal := by
  let g := eliminant I f
  have hmin : minpoly K (AdjoinRoot.root g) = g := by
    rw [AdjoinRoot.minpoly_root (eliminant_ne_zero I f), (monic_eliminant I f).leadingCoeff,
      inv_one, map_one, mul_one]
  have hsplit : (g.map (algebraMap K (AdjoinRoot g))).Splits := by
    have hs := hnorm.splits (AdjoinRoot.root g)
    rwa [hmin] at hs
  have hroot_mem : AdjoinRoot.root g ∈ g.rootSet (AdjoinRoot g) := by
    rw [Polynomial.mem_rootSet_of_ne (eliminant_ne_zero I f), AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self]
  have htop : Algebra.adjoin K (g.rootSet (AdjoinRoot g)) = ⊤ := by
    rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top (f := g)]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot_mem)
  have _ : Polynomial.IsSplittingField K (AdjoinRoot g) g :=
    { splits' := hsplit, adjoin_rootSet' := htop }
  exact ((adjoinRootEliminantEquiv I f hdeg).symm.trans
    (Polynomial.IsSplittingField.algEquiv _ g)).autCongr

/-- **Galois group identification (maximal-ideal splitting form)**: when `I` is maximal,
`(eliminant I f).natDegree = Module.finrank K (MvPolynomial σ K ⧸ I)`, and `eliminant I f` splits
over `MvPolynomial σ K ⧸ I`, the `K`-algebra automorphism group of `MvPolynomial σ K ⧸ I` is
isomorphic to `(eliminant I f).Gal`. -/
def autQuotientEquivGalEliminantOfSplits [I.IsMaximal] (f : MvPolynomial σ K)
    (hdeg : (eliminant I f).natDegree = Module.finrank K (MvPolynomial σ K ⧸ I))
    (hsplit : ((eliminant I f).map (algebraMap K (MvPolynomial σ K ⧸ I))).Splits) :
    ((MvPolynomial σ K ⧸ I) ≃ₐ[K] (MvPolynomial σ K ⧸ I)) ≃* (eliminant I f).Gal := by
  let _ : Field (MvPolynomial σ K ⧸ I) := Ideal.Quotient.field I
  let e := adjoinRootEliminantEquiv I f hdeg
  have hroot_mem : Ideal.Quotient.mk I f ∈ (eliminant I f).rootSet (MvPolynomial σ K ⧸ I) := by
    rw [Polynomial.mem_rootSet_of_ne (eliminant_ne_zero I f)]
    exact aeval_mk_eliminant I f
  have htop : Algebra.adjoin K ((eliminant I f).rootSet (MvPolynomial σ K ⧸ I)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    have hy : y ∈ Algebra.adjoin K ({AdjoinRoot.root (eliminant I f)} : Set _) := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    have hmem : e y ∈ (Algebra.adjoin K ({AdjoinRoot.root (eliminant I f)} : Set _)).map
        e.toAlgHom := Subalgebra.mem_map.mpr ⟨y, hy, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton] at hmem
    have heval : e.toAlgHom (AdjoinRoot.root (eliminant I f)) = Ideal.Quotient.mk I f :=
      adjoinRootEliminantEquiv_apply_root I f hdeg
    rw [heval] at hmem
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot_mem) hmem
  have _ : Polynomial.IsSplittingField K (MvPolynomial σ K ⧸ I) (eliminant I f) :=
    { splits' := hsplit, adjoin_rootSet' := htop }
  exact (Polynomial.IsSplittingField.algEquiv (MvPolynomial σ K ⧸ I) (eliminant I f)).autCongr

end FiniteDimEliminant

section SeparatingLinearForm

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

private lemma exists_notMem_finset_submodules {V : Type*} [Infinite K] [AddCommGroup V]
    [Module K V] (s : Finset (Submodule K V)) (hs : ∀ W ∈ s, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ s, v ∉ W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W t hWt ih =>
    have hW : W ≠ ⊤ := hs W (Finset.mem_insert_self W t)
    obtain ⟨u, hu⟩ := ih fun U hU ↦ hs U (Finset.mem_insert_of_mem hU)
    by_cases huW : u ∉ W
    · exact ⟨u, fun U hU ↦ (Finset.mem_insert.mp hU).elim (· ▸ huW) (hu U)⟩
    · push Not at huW
      have hexw : ∃ w : V, w ∉ W := by
        by_contra hall; push Not at hall
        exact hW (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨w, hw⟩ := hexw
      have hbad_fin : ({a : K | a = 0 ∨ ∃ U ∈ t, u + a • w ∈ U}).Finite := by
        change (({0} : Set K) ∪ {a : K | ∃ U ∈ t, u + a • w ∈ U}).Finite
        refine (Set.finite_singleton (0 : K)).union ?_
        have hsub : {a : K | ∃ U ∈ t, u + a • w ∈ U} =
            ⋃ U ∈ (t : Set (Submodule K V)), {a : K | u + a • w ∈ U} := by ext a; simp
        rw [hsub]
        refine t.finite_toSet.biUnion fun U hU ↦ Set.Subsingleton.finite fun a₁ ha₁ a₂ ha₂ ↦ ?_
        by_contra hne
        have hdiff : (a₁ - a₂) • w ∈ U := by
          simpa [sub_smul] using U.sub_mem ha₁ ha₂
        have hwU : w ∈ U := by
          simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using
            U.smul_mem (a₁ - a₂)⁻¹ hdiff
        exact hu U hU (by simpa using U.sub_mem ha₁ (U.smul_mem a₁ hwU))
      obtain ⟨a, ha⟩ := hbad_fin.infinite_compl.nonempty
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at ha
      refine ⟨u + a • w, fun U hU ↦ ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUt
      · intro hmem
        have haw : a • w ∈ U := by simpa using U.sub_mem hmem huW
        have hwU : w ∈ U := by simpa [smul_smul, inv_mul_cancel₀ ha.1] using U.smul_mem a⁻¹ haw
        exact hw hwU
      · exact fun hmem ↦ ha.2 ⟨U, hUt, hmem⟩

/-- **Existence of a separating linear form**: over an infinite field `K` and finite variable type
`σ`, for any zero-dimensional ideal `I ⊆ MvPolynomial σ K` there exists a linear form
`∑ i, C (c i) * X i` injective on `zeroLocus Ω I`. -/
theorem exists_separating_linearForm [Infinite K] [Fintype σ] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] :
    ∃ c : σ → K,
      Set.InjOn
        (fun z : σ → Ω ↦ eval z ((∑ i : σ, C (c i) * X i).map (algebraMap K Ω)))
        (zeroLocus Ω I) := by
  classical
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  let pairs := hfin.toFinset.offDiag
  let kerPair : (σ → Ω) × (σ → Ω) → Submodule K (σ → K) := fun p ↦
    LinearMap.ker
      ({ toFun := fun c : σ → K ↦ ∑ i : σ, algebraMap K Ω (c i) * (p.1 i - p.2 i)
         map_add' := fun c₁ c₂ ↦ by
           simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
         map_smul' := fun a c ↦ by
           simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
             Algebra.smul_def, mul_assoc, ← Finset.mul_sum] } : (σ → K) →ₗ[K] Ω)
  have hproper : ∀ W ∈ pairs.image kerPair, W ≠ ⊤ := by
    intro W hW
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Finset.mem_offDiag.mp hp).2.2
    intro htop
    have hmem : Pi.single (M := fun _ : σ ↦ K) i₀ (1 : K) ∈ kerPair p :=
      htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change ∑ i : σ, algebraMap K Ω (Pi.single (M := fun _ : σ ↦ K) i₀ (1 : K) i) *
      (p.1 i - p.2 i) = 0 at hmem
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hmem
    simp [sub_eq_zero, hi₀] at hmem
  obtain ⟨c, hc⟩ := exists_notMem_finset_submodules (pairs.image kerPair) hproper
  refine ⟨c, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  by_contra hne
  have hpair : (z₁, z₂) ∈ pairs :=
    Finset.mem_offDiag.mpr ⟨hfin.mem_toFinset.mpr hz₁, hfin.mem_toFinset.mpr hz₂, hne⟩
  apply hc _ (Finset.mem_image_of_mem kerPair hpair)
  rw [LinearMap.mem_ker]
  change ∑ i : σ, algebraMap K Ω (c i) * (z₁ i - z₂ i) = 0
  dsimp only at heq
  simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X] at heq
  calc ∑ i : σ, algebraMap K Ω (c i) * (z₁ i - z₂ i)
      = (∑ i : σ, algebraMap K Ω (c i) * z₁ i) - (∑ i : σ, algebraMap K Ω (c i) * z₂ i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := sub_eq_zero.mpr heq

end SeparatingLinearForm

end EliminantAndGalois

/-! ### 6. Concrete Non-Vacuity Witness -/

section Witnesses

private def fin2EliminantQuotientEquiv (p b : Polynomial ℚ) :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p, X 1 - Polynomial.aeval (X 0) b}
    (MvPolynomial (Fin 2) ℚ ⧸ I) ≃ₐ[ℚ] AdjoinRoot p := by
  intro I
  let r := AdjoinRoot.root p
  let Φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AdjoinRoot p := aeval ![r, Polynomial.aeval r b]
  have hcompΦ : Φ.comp (Polynomial.aeval (X (0 : Fin 2))) = Polynomial.aeval r := by
    apply Polynomial.algHom_ext; simp [Φ]
  have hIΦ : ∀ q ∈ I, Φ q = 0 := fun q hq ↦ (Ideal.span_le.mpr (by
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change (Φ.comp (Polynomial.aeval (X (0 : Fin 2)))) p = 0
      rw [hcompΦ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
      change Φ (X 1) - (Φ.comp (Polynomial.aeval (X (0 : Fin 2)))) b = 0
      rw [hcompΦ]; simp [Φ]) : I ≤ RingHom.ker Φ.toRingHom) hq
  let φ : (MvPolynomial (Fin 2) ℚ ⧸ I) →ₐ[ℚ] AdjoinRoot p := Ideal.Quotient.liftₐ I Φ hIΦ
  have hφ_mk : ∀ q : MvPolynomial (Fin 2) ℚ, φ (Ideal.Quotient.mk I q) = Φ q := fun _ ↦ rfl
  have hcompQ : (Ideal.Quotient.mkₐ ℚ I).comp (Polynomial.aeval (X (0 : Fin 2))) =
      Polynomial.aeval (Ideal.Quotient.mk I (X 0)) := by apply Polynomial.algHom_ext; simp
  have hpI : Polynomial.aeval (Ideal.Quotient.mk I (X (0 : Fin 2))) p = 0 := by
    rw [← hcompQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  let ψ : AdjoinRoot p →ₐ[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ I) :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ _) (Ideal.Quotient.mk I (X 0))
      (by simpa [Polynomial.aeval_def] using hpI)
  have hX1 : Ideal.Quotient.mk I (X 1) = Polynomial.aeval (Ideal.Quotient.mk I (X 0)) b := by
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp) :
      X 1 - Polynomial.aeval (X (0 : Fin 2)) b ∈ I)
    rw [map_sub, sub_eq_zero] at h0
    simpa only [← hcompQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using h0
  refine AlgEquiv.ofAlgHom φ ψ (by
    apply AdjoinRoot.algHom_ext
    change φ (ψ r) = r
    rw [show ψ r = Ideal.Quotient.mk I (X 0) from AdjoinRoot.liftAlgHom_root _ _ _ _, hφ_mk]
    simp [Φ, r]) ?_
  apply Ideal.Quotient.algHom_ext; ext i; fin_cases i
  · change ψ (φ (Ideal.Quotient.mk I (X 0))) = Ideal.Quotient.mk I (X 0)
    rw [hφ_mk, show Φ (X 0) = r by simp [Φ, r]]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  · have hcompψ : ψ.comp (Polynomial.aeval r) =
        Polynomial.aeval (Ideal.Quotient.mk I (X (0 : Fin 2))) := by
      apply Polynomial.algHom_ext
      simp [ψ, r]
    change ψ (φ (Ideal.Quotient.mk I (X 1))) = Ideal.Quotient.mk I (X 1)
    rw [hφ_mk, show Φ (X 1) = Polynomial.aeval r b by simp [Φ], hX1]
    exact AlgHom.congr_fun hcompψ b

private lemma fin2EliminantQuotientEquiv_mk_X_zero (p b : Polynomial ℚ) :
    fin2EliminantQuotientEquiv p b (Ideal.Quotient.mk _ (X (0 : Fin 2))) = AdjoinRoot.root p := by
  unfold fin2EliminantQuotientEquiv
  change aeval ![AdjoinRoot.root p, Polynomial.aeval (AdjoinRoot.root p) b] (X (0 : Fin 2)) =
    AdjoinRoot.root p
  simp

/-- **Non-radical Stickelberger and eliminant witness over `ℚ[X₀, X₁]`**:
`I = (X₀ ^ 2, X₁ - 1)` is non-radical of `ℚ`-dimension `2`, with unique point `![0, 1]` of
multiplicity `2`, characteristic polynomial `X ^ 2` for `f = X₀`, and equal-degree univariate
eliminant `eliminant I (X 0) = X ^ 2`. -/
theorem rat_fin2_nonRadical_stickelberger_eliminant_witness (Ω : Type*) [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosed Ω] :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 1 - 1}
    let _ : FiniteDimensional ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) := by
      have hI : I = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) (Polynomial.X ^ 2 : Polynomial ℚ),
          X 1 - Polynomial.aeval (X 0) (1 : Polynomial ℚ)} := by simp [I]
      have _ : FiniteDimensional ℚ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)) :=
        (AdjoinRoot.powerBasis (pow_ne_zero 2 Polynomial.X_ne_zero)).finite
      exact Module.Finite.equiv
        (((Ideal.quotientEquivAlgOfEq ℚ hI).trans (fin2EliminantQuotientEquiv _ 1)).symm
          |>.toLinearEquiv)
    ¬ I.IsRadical ∧
      Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) = 2 ∧
      zeroLocus Ω I = {![(0 : Ω), 1]} ∧
      pointMultiplicity (I.map (MvPolynomial.map (algebraMap ℚ Ω))) ![(0 : Ω), 1] = 2 ∧
      (Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) (Ideal.Quotient.mk I (X 0))).charpoly =
        Polynomial.X ^ 2 ∧
      eliminant I (X 0) = Polynomial.X ^ 2 := by
  intro I hfd
  let p : Polynomial ℚ := Polynomial.X ^ 2
  have hp : p ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hI : I = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p,
      X 1 - Polynomial.aeval (X 0) (1 : Polynomial ℚ)} := by simp [I, p]
  let e : (MvPolynomial (Fin 2) ℚ ⧸ I) ≃ₐ[ℚ] AdjoinRoot p :=
    (Ideal.quotientEquivAlgOfEq ℚ hI).trans (fin2EliminantQuotientEquiv p 1)
  have he_X0 : e (Ideal.Quotient.mk I (X 0)) = AdjoinRoot.root p := by
    simp only [e, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      fin2EliminantQuotientEquiv_mk_X_zero]
  have hfin : Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) = 2 := by
    rw [e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp).finrank,
      AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]
  have hZ : zeroLocus Ω I = {![(0 : Ω), 1]} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_insert_iff, forall_eq_or_imp, forall_eq, map_pow, aeval_X, map_sub, map_one,
      sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h0, h1],
      fun hx ↦ by subst hx; simp⟩
  have hnotrad : ¬ I.IsRadical := by
    intro hrad
    have h0 : Ideal.Quotient.mk I (X (0 : Fin 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hrad ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩)
    have hr0 : AdjoinRoot.root p = 0 := by
      have := congrArg e h0
      rw [map_zero, he_X0] at this
      exact this
    have hdeg := Polynomial.natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hr0) Polynomial.X_ne_zero
    simp [p] at hdeg
  have hset : (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset = {![(0 : Ω), 1]} := by
    ext x; simp [hZ]
  have hmult : pointMultiplicity (I.map (MvPolynomial.map (algebraMap ℚ Ω))) ![(0 : Ω), 1] = 2 := by
    have _ : FiniteDimensional Ω (MvPolynomial (Fin 2) Ω ⧸
        I.map (MvPolynomial.map (algebraMap ℚ Ω))) := finiteDimensional_quotient_map_algebraMap I
    have hsum := sum_pointMultiplicity_eq_finrank (I.map (MvPolynomial.map (algebraMap ℚ Ω)))
    rw [finrank_quotient_map_algebraMap, hfin] at hsum
    have hsetΩ : (finite_zeroLocus_of_finiteDimensional (K := Ω)
        (I.map (MvPolynomial.map (algebraMap ℚ Ω)))).toFinset = {![(0 : Ω), 1]} := by
      ext x; simp [hZ]
    rw [hsetΩ, Finset.sum_singleton] at hsum
    exact hsum
  have hchar : (Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) (Ideal.Quotient.mk I (X 0))).charpoly =
      Polynomial.X ^ 2 := by
    apply Polynomial.map_injective (algebraMap ℚ Ω) (algebraMap ℚ Ω).injective
    rw [charpoly_lmul_eq_prod (Ω := Ω) I (X 0), hset]
    simp [hmult]
  have helim : eliminant I (X 0) = Polynomial.X ^ 2 := by
    rw [eliminant_def, ← minpoly.algEquiv_eq e (Ideal.Quotient.mk I (X 0)), he_X0,
      AdjoinRoot.minpoly_root hp, (Polynomial.monic_X_pow 2).leadingCoeff, inv_one, map_one,
      mul_one]
  exact ⟨hnotrad, hfin, hZ, hmult, hchar, helim⟩

end Witnesses

end MvPolynomial

end
