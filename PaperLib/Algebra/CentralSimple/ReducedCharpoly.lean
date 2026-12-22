module

public import PaperLib.Algebra.Quaternion.Basic
public import PaperLib.FieldTheory.Minpoly.Charpoly
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.MulOpposite
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.Algebra.Central.Quaternion

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.Algebra.CentralSimple.Centralizer.Simple
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CentralSimple.Subfield

/-!
# Reduced Characteristic Polynomial, Reduced Trace, and Reduced Norm

For a finite-dimensional central simple `K`-algebra `A` of degree `d = TauCeti.Algebra.deg K A ≥ 1`,
splitting `A` over `SeparableClosure K` and applying Skolem–Noether + Galois descent produces the
canonical reduced characteristic polynomial, reduced trace, and reduced norm over `K`, agreeing with
every splitting over every field extension `F / K`.

## Main declarations

* `Matrix.charpoly_algEquiv`, `Matrix.charpoly_one_kronecker`:
  automorphism and Kronecker invariance of matrix invariants.
* `TauCeti.Algebra.reducedCharpoly`, `TauCeti.Algebra.reducedTrace`, `TauCeti.Algebra.reducedNorm`,
  `TauCeti.Algebra.reducedNormUnits`: reduced invariants and universal splitting characterizations.
* `TauCeti.Algebra.aeval_self_reducedCharpoly`, `TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero`,
  `TauCeti.Algebra.charpoly_mulLeft_eq_reducedCharpoly_pow_deg`,
  `TauCeti.Algebra.finrank_dvd_deg_of_algHom`, `TauCeti.Algebra.reducedCharpoly_algHom_subfield`:
  Cayley–Hamilton, invertibility, regular representation, and subfield restriction.

## References

* Mohammadreza Doostmohammadian, Muhammad I. Qureshi, Mohammad Hossein Khalesi, Hamid R. Rabiee,
  Usman A. Khan, *Log-Scale Quantization in Distributed First-Order Methods: Gradient-based
  Learning from Distributed Data*, arXiv:2406.00621 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Matrix IntermediateField
open scoped TensorProduct Kronecker _root_.Quaternion IsMulCommutative

namespace Matrix

section AutomorphismInvariance
variable {E ι : Type*} [Field E] [Fintype ι]

/-- Every `E`-algebra automorphism of `Matrix ι ι E` over a field `E` preserves `charpoly`. -/
@[simp] theorem charpoly_algEquiv [DecidableEq ι] (ψ : Matrix ι ι E ≃ₐ[E] Matrix ι ι E)
    (M : Matrix ι ι E) : (ψ M).charpoly = M.charpoly := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · let r := Matrix.reindexAlgEquiv E E (Fintype.equivFin ι)
    have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
    let ψ' := r.symm.trans (ψ.trans r)
    obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv E ψ'
    have hchar : (r (ψ M)).charpoly = (r M).charpoly := by
      rw [show r (ψ M) = ψ' (r M) by simp [ψ'], hu (r M), Matrix.charpoly_mul_comm,
        ← mul_assoc, u.inv_mul, one_mul]
    rwa [Matrix.coe_reindexAlgEquiv, Matrix.charpoly_reindex, Matrix.charpoly_reindex] at hchar

/-- Every `E`-algebra automorphism of `Matrix ι ι E` over a field `E` preserves `trace`. -/
theorem trace_algEquiv (ψ : Matrix ι ι E ≃ₐ[E] Matrix ι ι E) (M : Matrix ι ι E) :
    (ψ M).trace = M.trace := by
  classical
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff,
    Matrix.charpoly_algEquiv]

/-- Every `E`-algebra automorphism of `Matrix ι ι E` over a field `E` preserves `det`. -/
theorem det_algEquiv [DecidableEq ι] (ψ : Matrix ι ι E ≃ₐ[E] Matrix ι ι E) (M : Matrix ι ι E) :
    (ψ M).det = M.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
    Matrix.charpoly_algEquiv]

/-- Any two `E`-algebra isomorphisms `B ≃ₐ[E] Matrix ι ι E` induce the same `charpoly`. -/
theorem charpoly_algEquiv_eq [DecidableEq ι] {B : Type*} [Ring B] [Algebra E B]
    (Φ₁ Φ₂ : B ≃ₐ[E] Matrix ι ι E) (z : B) : (Φ₁ z).charpoly = (Φ₂ z).charpoly := by
  simpa using Matrix.charpoly_algEquiv (Φ₂.symm.trans Φ₁) (Φ₂ z)

/-- Any two `E`-algebra isomorphisms `B ≃ₐ[E] Matrix ι ι E` induce the same `trace`. -/
theorem trace_algEquiv_eq {B : Type*} [Ring B] [Algebra E B] (Φ₁ Φ₂ : B ≃ₐ[E] Matrix ι ι E)
    (z : B) : (Φ₁ z).trace = (Φ₂ z).trace := by
  simpa using Matrix.trace_algEquiv (Φ₂.symm.trans Φ₁) (Φ₂ z)

/-- Any two `E`-algebra isomorphisms `B ≃ₐ[E] Matrix ι ι E` induce the same `det`. -/
theorem det_algEquiv_eq [DecidableEq ι] {B : Type*} [Ring B] [Algebra E B]
    (Φ₁ Φ₂ : B ≃ₐ[E] Matrix ι ι E) (z : B) : (Φ₁ z).det = (Φ₂ z).det := by
  simpa using Matrix.det_algEquiv (Φ₂.symm.trans Φ₁) (Φ₂ z)

end AutomorphismInvariance

section KroneckerInvariance

/-- The characteristic polynomial of `(1 : Matrix m m R) ⊗ₖ M` is `M.charpoly ^ Fintype.card m`. -/
@[simp] theorem charpoly_one_kronecker {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (M : Matrix n n R) :
    ((1 : Matrix m m R) ⊗ₖ M).charpoly = M.charpoly ^ Fintype.card m := by
  rw [Matrix.one_kronecker, Matrix.charpoly_reindex, Matrix.charpoly_blockDiagonal,
    Finset.prod_const, Finset.card_univ]

/-- The characteristic polynomial of `M ⊗ₖ (1 : Matrix m m R)` is `M.charpoly ^ Fintype.card m`. -/
@[simp] theorem charpoly_kronecker_one {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (M : Matrix n n R) :
    (M ⊗ₖ (1 : Matrix m m R)).charpoly = M.charpoly ^ Fintype.card m := by
  rw [Matrix.kronecker_one, Matrix.charpoly_blockDiagonal, Finset.prod_const, Finset.card_univ]

/-- The trace of `(1 : Matrix m m R) ⊗ₖ M` is `Fintype.card m • M.trace`. -/
@[simp] theorem trace_one_kronecker {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Semiring R] (M : Matrix n n R) : ((1 : Matrix m m R) ⊗ₖ M).trace = Fintype.card m • M.trace :=
  by rw [Matrix.trace_kronecker, Matrix.trace_one, nsmul_eq_mul]

/-- The trace of `M ⊗ₖ (1 : Matrix m m R)` is `Fintype.card m • M.trace`. -/
@[simp] theorem trace_kronecker_one {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [CommSemiring R] (M : Matrix n n R) :
    (M ⊗ₖ (1 : Matrix m m R)).trace = Fintype.card m • M.trace := by
  rw [Matrix.trace_kronecker, Matrix.trace_one, mul_comm, nsmul_eq_mul]

/-- The determinant of `(1 : Matrix m m R) ⊗ₖ M` is `M.det ^ Fintype.card m`. -/
@[simp] theorem det_one_kronecker {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (M : Matrix n n R) :
    ((1 : Matrix m m R) ⊗ₖ M).det = M.det ^ Fintype.card m := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]

/-- The determinant of `M ⊗ₖ (1 : Matrix m m R)` is `M.det ^ Fintype.card m`. -/
@[simp] theorem det_kronecker_one {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (M : Matrix n n R) :
    (M ⊗ₖ (1 : Matrix m m R)).det = M.det ^ Fintype.card m := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]

end KroneckerInvariance
end Matrix

namespace TauCeti.Algebra

section Construction

private noncomputable def sepClosureSplitting (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
  Classical.choice (IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K
    (SeparableClosure K) A)

private noncomputable def extendSplitting {K L Ω A : Type*} [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Ring A] [Algebra K A] {n : ℕ}
    (Φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) : Ω ⊗[K] A ≃ₐ[Ω] Matrix (Fin n) (Fin n) Ω :=
  (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := Ω) (A₁ := Ω)) Φ).trans <|
      matrixBaseChangeAlgEquiv L Ω (Fin n)

private theorem extendSplitting_tmul_one {K L Ω A : Type*} [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Ring A] [Algebra K A] {n : ℕ}
    (Φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : A) :
    extendSplitting (Ω := Ω) Φ (1 ⊗ₜ a) = (Φ (1 ⊗ₜ a)).map (algebraMap L Ω) := by
  simp only [extendSplitting, AlgEquiv.trans_apply,
    TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, matrixBaseChangeAlgEquiv_tmul, map_one, one_smul]

private theorem exists_charpoly_of_isGalois {K E A : Type*} [Field K] [Field E] [Algebra K E]
    [IsGalois K E] [Ring A] [Algebra K A] {n : ℕ}
    (Φ : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    ∃ p : K[X], p.map (algebraMap K E) = (Φ (1 ⊗ₜ a)).charpoly := by
  set Q : E[X] := (Φ (1 ⊗ₜ a)).charpoly
  refine (Polynomial.mem_lifts Q).mp <| (Polynomial.lifts_iff_coeff_lifts Q).mpr fun i ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (Q.coeff i)).mpr fun σ ↦ ?_
  let σM := σ.toRingEquiv.mapMatrix (m := Fin n)
  let σT := Algebra.TensorProduct.congr σ.symm (AlgEquiv.refl (R := K) (A₁ := A))
  let ψ : Matrix (Fin n) (Fin n) E ≃ₐ[E] Matrix (Fin n) (Fin n) E :=
    AlgEquiv.ofCommutes
      (e := Φ.symm.toRingEquiv.trans (σT.toRingEquiv.trans (Φ.toRingEquiv.trans σM))) fun e ↦ by
      have h1 : Φ.symm (algebraMap E (Matrix (Fin n) (Fin n) E) e) = e ⊗ₜ[K] 1 := by
        rw [Φ.symm.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
      have h3 : Φ ((σ.symm e) ⊗ₜ[K] 1) = algebraMap E (Matrix (Fin n) (Fin n) E) (σ.symm e) := by
        rw [← Φ.commutes (σ.symm e), Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_self_apply]
      change σM (Φ (σT (Φ.symm (algebraMap E _ e)))) = _
      rw [h1, show σT (e ⊗ₜ[K] 1) = (σ.symm e) ⊗ₜ[K] 1 by simp [σT], h3]
      ext r s
      simp only [σM, RingEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
        AlgEquiv.coe_toRingEquiv]
      split_ifs <;> [exact σ.apply_symm_apply e; exact map_zero σ]
  have hψa : ψ (Φ (1 ⊗ₜ a)) = (Φ (1 ⊗ₜ a)).map σ.toRingHom := by
    change σM (Φ (σT (Φ.symm (Φ (1 ⊗ₜ a))))) = _
    rw [Φ.symm_apply_apply, show σT (1 ⊗ₜ a) = 1 ⊗ₜ a by simp [σT]]; rfl
  simpa [Polynomial.coeff_map] using congrArg (fun p : E[X] ↦ p.coeff i)
    (by rw [← Matrix.charpoly_map, ← hψa, Matrix.charpoly_algEquiv] : Q.map σ.toRingHom = Q)

private theorem charpoly_map_eq_of_tower {K L F Ω A : Type*} [Field K] [Field L] [Algebra K L]
    [Field F] [Algebra K F] [Field Ω] [Algebra K Ω] [Algebra L Ω] [Algebra F Ω]
    [IsScalarTower K L Ω] [IsScalarTower K F Ω] [Ring A] [Algebra K A] {n : ℕ}
    (Φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {p : K[X]} {a : A} (hp : p.map (algebraMap K L) = (Φ (1 ⊗ₜ a)).charpoly) :
    p.map (algebraMap K F) = (Ψ (1 ⊗ₜ a)).charpoly := by
  have hΩeq := Matrix.charpoly_algEquiv_eq (extendSplitting (Ω := Ω) Φ)
    (extendSplitting (Ω := Ω) Ψ) (1 ⊗ₜ a)
  rw [extendSplitting_tmul_one, extendSplitting_tmul_one, Matrix.charpoly_map, Matrix.charpoly_map,
    ← hp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L Ω,
    IsScalarTower.algebraMap_eq K F Ω, ← Polynomial.map_map] at hΩeq
  exact Polynomial.map_injective (algebraMap F Ω) (RingHom.injective _) hΩeq

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **Reduced characteristic polynomial** $\mathrm{Prd}_{A/K, a}(X) \in K[X]$ of `a : A`. -/
noncomputable def reducedCharpoly (a : A) : K[X] :=
  (exists_charpoly_of_isGalois (sepClosureSplitting K A) a).choose

private theorem map_reducedCharpoly_sepClosure (a : A) :
    (reducedCharpoly K a).map (algebraMap K (SeparableClosure K)) =
      (sepClosureSplitting K A (1 ⊗ₜ a)).charpoly :=
  (exists_charpoly_of_isGalois (sepClosureSplitting K A) a).choose_spec

/-- **Universal splitting characterization of `reducedCharpoly`.** -/
theorem map_reducedCharpoly_eq_charpoly {F : Type*} [Field F] [Algebra K F] {n : ℕ}
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F) (a : A) :
    (reducedCharpoly K a).map (algebraMap K F) = (Ψ (1 ⊗ₜ a)).charpoly := by
  have hn : deg K A = n := deg_eq_of_finrank_eq_sq (finrank_eq_sq_of_algEquiv_matrix K A F Ψ)
  have hp := map_reducedCharpoly_sepClosure K a
  let Φ := sepClosureSplitting K A
  subst hn
  let ιE : SeparableClosure K →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  let _ : _root_.Algebra (SeparableClosure K) (AlgebraicClosure F) := ιE.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (AlgebraicClosure F) := IsScalarTower.of_algHom ιE
  exact charpoly_map_eq_of_tower (Ω := AlgebraicClosure F) Φ Ψ hp

/-- Specialization of `map_reducedCharpoly_eq_charpoly` at `n = deg K A`. -/
theorem map_reducedCharpoly_eq_charpoly_deg {F : Type*} [Field F] [Algebra K F]
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin (deg K A)) (Fin (deg K A)) F) (a : A) :
    (reducedCharpoly K a).map (algebraMap K F) = (Ψ (1 ⊗ₜ a)).charpoly :=
  map_reducedCharpoly_eq_charpoly K Ψ a

/-- Uniqueness of `reducedCharpoly K a` via any splitting `Ψ`. -/
theorem reducedCharpoly_eq_of_map_eq_charpoly {F : Type*} [Field F] [Algebra K F] {n : ℕ}
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F) {a : A} {p : K[X]}
    (hp : p.map (algebraMap K F) = (Ψ (1 ⊗ₜ a)).charpoly) : reducedCharpoly K a = p :=
  Polynomial.map_injective (algebraMap K F) (RingHom.injective _) <|
    (map_reducedCharpoly_eq_charpoly K Ψ a).trans hp.symm

/-- The reduced characteristic polynomial of any element of `A` is monic. -/
theorem monic_reducedCharpoly (a : A) : (reducedCharpoly K a).Monic := by
  have h := Matrix.charpoly_monic (sepClosureSplitting K A (1 ⊗ₜ a))
  rw [← map_reducedCharpoly_sepClosure K a] at h
  exact Polynomial.monic_of_injective (RingHom.injective (algebraMap K (SeparableClosure K))) h

/-- The natural degree of `reducedCharpoly K a` equals `deg K A`. -/
@[simp, grind =] theorem natDegree_reducedCharpoly (a : A) :
    (reducedCharpoly K a).natDegree = deg K A := by
  have h := Matrix.charpoly_natDegree_eq_dim (sepClosureSplitting K A (1 ⊗ₜ a))
  rwa [← map_reducedCharpoly_sepClosure K a, (monic_reducedCharpoly K a).natDegree_map,
    Fintype.card_fin] at h

/-- The polynomial degree of `reducedCharpoly K a` equals `deg K A`. -/
@[simp, grind =]
theorem degree_reducedCharpoly (a : A) : (reducedCharpoly K a).degree = deg K A := by
  rw [Polynomial.degree_eq_natDegree (monic_reducedCharpoly K a).ne_zero, natDegree_reducedCharpoly]

private theorem sepClosure_trace_aux (a : A) :
    algebraMap K (SeparableClosure K) (-(reducedCharpoly K a).coeff (deg K A - 1)) =
      (sepClosureSplitting K A (1 ⊗ₜ a)).trace := by
  have : Nonempty (Fin (deg K A)) := ⟨⟨0, deg_pos K A⟩⟩
  rw [map_neg, ← Polynomial.coeff_map, map_reducedCharpoly_sepClosure,
    Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]

variable (A) in
/-- **Reduced trace** $\mathrm{Trd}_{A/K} \colon A \toₗ[K] K$. -/
noncomputable def reducedTrace : A →ₗ[K] K where
  toFun a := -(reducedCharpoly K a).coeff (deg K A - 1)
  map_add' a b := (RingHom.injective (algebraMap K (SeparableClosure K))) <| by
    rw [map_add, sepClosure_trace_aux, sepClosure_trace_aux, sepClosure_trace_aux,
      TensorProduct.tmul_add, map_add, Matrix.trace_add]
  map_smul' k a := (RingHom.injective (algebraMap K (SeparableClosure K))) <| by
    simp only [RingHom.id_apply, smul_eq_mul, map_mul, sepClosure_trace_aux]
    have hsmul : ((1 : SeparableClosure K) ⊗ₜ[K] (k • a)) =
        algebraMap K (SeparableClosure K) k • ((1 : SeparableClosure K) ⊗ₜ[K] a) := by
      rw [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, smul_one_smul]
    rw [hsmul, map_smul, Matrix.trace_smul, smul_eq_mul]

/-- Definitional formula for `TauCeti.Algebra.reducedTrace`. -/
theorem reducedTrace_def (a : A) :
    reducedTrace K A a = -(reducedCharpoly K a).coeff (deg K A - 1) := (rfl)

/-- **Universal splitting characterization of `reducedTrace`.** -/
theorem algebraMap_reducedTrace_eq_trace {F : Type*} [Field F] [Algebra K F] {n : ℕ}
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F) (a : A) :
    algebraMap K F (reducedTrace K A a) = (Ψ (1 ⊗ₜ a)).trace := by
  have hn : deg K A = n := deg_eq_of_finrank_eq_sq (finrank_eq_sq_of_algEquiv_matrix K A F Ψ)
  subst hn
  have : Nonempty (Fin (deg K A)) := ⟨⟨0, deg_pos K A⟩⟩
  rw [reducedTrace_def, map_neg, ← Polynomial.coeff_map, map_reducedCharpoly_eq_charpoly K Ψ a,
    Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]

/-- The degree `(deg K A - 1)` coefficient of `reducedCharpoly K a` is `-reducedTrace K A a`. -/
@[simp, grind =] theorem coeff_reducedCharpoly_deg_sub_one (a : A) :
    (reducedCharpoly K a).coeff (deg K A - 1) = -reducedTrace K A a := by
  rw [reducedTrace_def, neg_neg]

/-- `reducedTrace K A a` equals the negated subleading coefficient
`-(reducedCharpoly K a).nextCoeff`. -/
theorem reducedTrace_eq_neg_nextCoeff_reducedCharpoly (a : A) :
    reducedTrace K A a = -(reducedCharpoly K a).nextCoeff := by
  rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [natDegree_reducedCharpoly]; exact deg_pos K A),
    natDegree_reducedCharpoly, reducedTrace_def]

private theorem sepClosure_det_aux (a : A) :
    algebraMap K (SeparableClosure K) ((-1 : K) ^ deg K A * (reducedCharpoly K a).coeff 0) =
      (sepClosureSplitting K A (1 ⊗ₜ a)).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← map_reducedCharpoly_sepClosure K a,
    Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one]

variable (A) in
/-- **Reduced norm** $\mathrm{Nrd}_{A/K} \colon A \to*₀ K$. -/
noncomputable def reducedNorm : A →*₀ K where
  toFun a := (-1 : K) ^ deg K A * (reducedCharpoly K a).coeff 0
  map_zero' := (RingHom.injective (algebraMap K (SeparableClosure K))) <| by
    have : Nonempty (Fin (deg K A)) := ⟨⟨0, deg_pos K A⟩⟩
    rw [sepClosure_det_aux, map_zero, TensorProduct.tmul_zero, map_zero, Matrix.det_zero]
  map_one' := (RingHom.injective (algebraMap K (SeparableClosure K))) <| by
    rw [sepClosure_det_aux, map_one, ← Algebra.TensorProduct.one_def, map_one, Matrix.det_one]
  map_mul' a b := (RingHom.injective (algebraMap K (SeparableClosure K))) <| by
    have hmul : ((1 : SeparableClosure K) ⊗ₜ[K] (a * b)) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by simp
    rw [map_mul (algebraMap K (SeparableClosure K)) (_ * _) (_ * _), sepClosure_det_aux K (a * b),
      sepClosure_det_aux K a, sepClosure_det_aux K b, hmul, map_mul, Matrix.det_mul]

/-- Definitional formula for `TauCeti.Algebra.reducedNorm`. -/
theorem reducedNorm_def (a : A) :
    reducedNorm K A a = (-1 : K) ^ deg K A * (reducedCharpoly K a).coeff 0 := (rfl)

/-- **Universal splitting characterization of `reducedNorm`.** -/
theorem algebraMap_reducedNorm_eq_det {F : Type*} [Field F] [Algebra K F] {n : ℕ}
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F) (a : A) :
    algebraMap K F (reducedNorm K A a) = (Ψ (1 ⊗ₜ a)).det := by
  have hn : deg K A = n := deg_eq_of_finrank_eq_sq (finrank_eq_sq_of_algEquiv_matrix K A F Ψ)
  subst hn
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
    ← map_reducedCharpoly_eq_charpoly K Ψ a, Polynomial.coeff_map, reducedNorm_def,
    map_mul, map_pow, map_neg, map_one]

/-- Constant-term formula for `(reducedCharpoly K a).coeff 0`. -/
@[simp, grind =] theorem coeff_reducedCharpoly_zero (a : A) :
    (reducedCharpoly K a).coeff 0 = (-1 : K) ^ deg K A * reducedNorm K A a := by
  rw [reducedNorm_def, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

variable (A) in
/-- Restriction of `reducedNorm K A` to the multiplicative unit group homomorphism `Aˣ →* Kˣ`. -/
noncomputable def reducedNormUnits : Aˣ →* Kˣ := Units.map (reducedNorm K A).toMonoidHom

/-- Definitional formula for `TauCeti.Algebra.reducedNormUnits`. -/
theorem reducedNormUnits_def :
    reducedNormUnits K A = Units.map (reducedNorm K A).toMonoidHom := (rfl)

/-- Coercing `reducedNormUnits K A u` to `K` recovers `reducedNorm K A (u : A)`. -/
@[simp, grind =] theorem val_reducedNormUnits (u : Aˣ) :
    (reducedNormUnits K A u : K) = reducedNorm K A (u : A) := by
  rw [reducedNormUnits_def]; rfl

end Construction

section Properties

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- Product symmetry of `reducedTrace`: `reducedTrace K A (a * b) = reducedTrace K A (b * a)`. -/
theorem reducedTrace_mul_comm (a b : A) :
    reducedTrace K A (a * b) = reducedTrace K A (b * a) := by
  let Φ := sepClosureSplitting K A
  apply (RingHom.injective (algebraMap K (SeparableClosure K)))
  rw [algebraMap_reducedTrace_eq_trace K Φ, algebraMap_reducedTrace_eq_trace K Φ,
    show ((1 : SeparableClosure K) ⊗ₜ[K] (a * b)) = (1 ⊗ₜ a) * (1 ⊗ₜ b) by simp,
    show ((1 : SeparableClosure K) ⊗ₜ[K] (b * a)) = (1 ⊗ₜ b) * (1 ⊗ₜ a) by simp,
    map_mul, map_mul, Matrix.trace_mul_comm]

/-- On scalar multiples of `1`, `reducedCharpoly K (algebraMap K A k) = (X - C k) ^ deg K A`. -/
@[simp, grind =] theorem reducedCharpoly_algebraMap (k : K) :
    reducedCharpoly K (algebraMap K A k) = (X - C k) ^ deg K A := by
  apply reducedCharpoly_eq_of_map_eq_charpoly K (sepClosureSplitting K A)
  have htmul : ((1 : SeparableClosure K) ⊗ₜ[K] algebraMap K A k) =
      (algebraMap K (SeparableClosure K) k) ⊗ₜ[K] (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  rw [htmul, ← Algebra.algebraMap_self_apply (R := SeparableClosure K) (algebraMap K _ k),
    ← Algebra.TensorProduct.algebraMap_apply, (sepClosureSplitting K A).commutes,
    Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, Matrix.charpoly_diagonal]; simp

/-- The reduced characteristic polynomial of `0 : A` is `X ^ deg K A`. -/
@[simp, grind =] theorem reducedCharpoly_zero : reducedCharpoly K (0 : A) = X ^ deg K A := by
  simpa using reducedCharpoly_algebraMap K (A := A) 0

/-- The reduced characteristic polynomial of `1 : A` is `(X - 1) ^ deg K A`. -/
@[simp, grind =] theorem reducedCharpoly_one : reducedCharpoly K (1 : A) = (X - 1) ^ deg K A := by
  simpa using reducedCharpoly_algebraMap K (A := A) 1

/-- On scalar elements `algebraMap K A k`, the reduced trace equals `deg K A • k`. -/
@[simp, grind =] theorem reducedTrace_algebraMap (k : K) :
    reducedTrace K A (algebraMap K A k) = deg K A • k := by
  rw [reducedTrace_eq_neg_nextCoeff_reducedCharpoly, reducedCharpoly_algebraMap,
    (monic_X_sub_C k).nextCoeff_pow, nextCoeff_X_sub_C, smul_neg, neg_neg]

/-- The reduced trace of `1 : A` equals `(deg K A : K)`. -/
@[simp, grind =] theorem reducedTrace_one : reducedTrace K A 1 = deg K A := by
  simpa using reducedTrace_algebraMap K (A := A) 1

/-- On scalar elements `algebraMap K A k`, the reduced norm equals `k ^ deg K A`. -/
@[simp, grind =] theorem reducedNorm_algebraMap (k : K) :
    reducedNorm K A (algebraMap K A k) = k ^ deg K A := by
  rw [reducedNorm_def, reducedCharpoly_algebraMap, Polynomial.coeff_zero_eq_eval_zero,
    eval_pow, eval_sub, eval_X, eval_C, zero_sub, ← mul_pow, neg_one_mul, neg_neg]

/-- The reduced norm is homogeneous of degree `deg K A` under `K`-scalar multiplication. -/
@[simp, grind =] theorem reducedNorm_smul (k : K) (a : A) :
    reducedNorm K A (k • a) = k ^ deg K A * reducedNorm K A a := by
  rw [Algebra.smul_def, map_mul, reducedNorm_algebraMap]

/-- Every `K`-algebra isomorphism `f : A ≃ₐ[K] B` preserves `reducedCharpoly`. -/
@[simp] theorem reducedCharpoly_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedCharpoly K (f a) = reducedCharpoly K a := by
  let ΦB := sepClosureSplitting K B
  let ΦA := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := SeparableClosure K)
    (A₁ := SeparableClosure K)) f).trans ΦB
  exact (reducedCharpoly_eq_of_map_eq_charpoly K ΦA <| by
    rw [map_reducedCharpoly_eq_charpoly K ΦB (f a)]; simp [ΦA]).symm

/-- Every `K`-algebra isomorphism `f : A ≃ₐ[K] B` preserves `reducedTrace`. -/
@[simp] theorem reducedTrace_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedTrace K B (f a) = reducedTrace K A a := by
  rw [reducedTrace_def, reducedTrace_def, deg_eq_of_algEquiv f, reducedCharpoly_algEquiv]

/-- Every `K`-algebra isomorphism `f : A ≃ₐ[K] B` preserves `reducedNorm`. -/
@[simp] theorem reducedNorm_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedNorm K B (f a) = reducedNorm K A a := by
  rw [reducedNorm_def, reducedNorm_def, deg_eq_of_algEquiv f, reducedCharpoly_algEquiv]

/-- Conjugation by a unit `u : Aˣ` preserves `reducedCharpoly`. -/
@[simp] theorem reducedCharpoly_conj (u : Aˣ) (a : A) :
    reducedCharpoly K ((u : A) * a * (↑u⁻¹ : A)) = reducedCharpoly K a :=
  reducedCharpoly_algEquiv K (AlgEquiv.ofCommutes
    (e := { toFun := fun x ↦ (u : A) * x * (↑u⁻¹ : A), invFun := fun x ↦ (↑u⁻¹ : A) * x * (u : A)
            left_inv := fun x ↦ by simp [mul_assoc], right_inv := fun x ↦ by simp [mul_assoc]
            map_mul' := fun x y ↦ by simp [mul_assoc]
            map_add' := fun x y ↦ by simp [mul_add, add_mul] })
    fun k ↦ by
      change (u : A) * algebraMap K A k * (↑u⁻¹ : A) = algebraMap K A k
      rw [← Algebra.commutes k (u : A), mul_assoc, u.mul_inv, mul_one]) a

/-- Conjugation by a unit `u : Aˣ` preserves `reducedTrace`. -/
@[simp] theorem reducedTrace_conj (u : Aˣ) (a : A) :
    reducedTrace K A ((u : A) * a * (↑u⁻¹ : A)) = reducedTrace K A a := by
  rw [reducedTrace_mul_comm, ← mul_assoc, u.inv_mul, one_mul]

/-- Conjugation by a unit `u : Aˣ` preserves `reducedNorm`. -/
@[simp] theorem reducedNorm_conj (u : Aˣ) (a : A) :
    reducedNorm K A ((u : A) * a * (↑u⁻¹ : A)) = reducedNorm K A a := by
  rw [reducedNorm_def, reducedNorm_def, reducedCharpoly_conj]

/-- Passing to the opposite algebra `Aᵐᵒᵖ` preserves `reducedCharpoly`. -/
@[simp] theorem reducedCharpoly_op (a : A) :
    reducedCharpoly K (MulOpposite.op a) = reducedCharpoly K a := by
  let Φ := sepClosureSplitting K A
  let transOp :
      (Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K))ᵐᵒᵖ ≃ₐ[SeparableClosure K]
        Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
    AlgEquiv.ofCommutes (e :=
      { toFun := fun M ↦ (MulOpposite.unop M)ᵀ, invFun := fun M ↦ MulOpposite.op Mᵀ
        left_inv := fun M ↦ by simp, right_inv := fun M ↦ by simp
        map_mul' := fun M N ↦ by simp [Matrix.transpose_mul]
        map_add' := fun M N ↦ by simp [Matrix.transpose_add] }) fun e ↦ by
      ext i j; simp [Matrix.algebraMap_matrix_apply, eq_comm]
  let Φop := (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv K (SeparableClosure K) A).trans <|
    Φ.op.trans transOp
  refine reducedCharpoly_eq_of_map_eq_charpoly K Φop ?_
  rw [map_reducedCharpoly_sepClosure, show Φop (1 ⊗ₜ MulOpposite.op a) = (Φ (1 ⊗ₜ a))ᵀ by
    simp [Φop, transOp], Matrix.charpoly_transpose]

/-- Passing to the opposite algebra `Aᵐᵒᵖ` preserves `reducedTrace`. -/
@[simp] theorem reducedTrace_op (a : A) :
    reducedTrace K Aᵐᵒᵖ (MulOpposite.op a) = reducedTrace K A a := by
  rw [reducedTrace_def, reducedTrace_def,
    deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K (M := A)).symm.finrank_eq, reducedCharpoly_op]

/-- Passing to the opposite algebra `Aᵐᵒᵖ` preserves `reducedNorm`. -/
@[simp] theorem reducedNorm_op (a : A) :
    reducedNorm K Aᵐᵒᵖ (MulOpposite.op a) = reducedNorm K A a := by
  rw [reducedNorm_def, reducedNorm_def,
    deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K (M := A)).symm.finrank_eq, reducedCharpoly_op]

/-- **Base change compatibility of `reducedCharpoly`.** -/
@[simp] theorem reducedCharpoly_includeRight (F : Type*) [Field F] [Algebra K F] (a : A) :
    reducedCharpoly F ((1 : F) ⊗ₜ[K] a) = (reducedCharpoly K a).map (algebraMap K F) := by
  obtain ⟨ΨA⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K
    (AlgebraicClosure F) A
  let ΨF := (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K F A (AlgebraicClosure F)).trans
    ΨA
  refine reducedCharpoly_eq_of_map_eq_charpoly F ΨF ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K F (AlgebraicClosure F),
    map_reducedCharpoly_eq_charpoly K ΨA a,
    show ΨF ((1 : AlgebraicClosure F) ⊗ₜ[F] ((1 : F) ⊗ₜ[K] a)) = ΨA (1 ⊗ₜ a) by simp [ΨF]]

/-- **Base change compatibility of `reducedTrace`.** -/
@[simp] theorem reducedTrace_includeRight (F : Type*) [Field F] [Algebra K F] (a : A) :
    reducedTrace F (F ⊗[K] A) ((1 : F) ⊗ₜ[K] a) = algebraMap K F (reducedTrace K A a) := by
  rw [reducedTrace_def, reducedTrace_def, deg_baseChange, reducedCharpoly_includeRight,
    Polynomial.coeff_map, map_neg]

/-- **Base change compatibility of `reducedNorm`.** -/
@[simp] theorem reducedNorm_includeRight (F : Type*) [Field F] [Algebra K F] (a : A) :
    reducedNorm F (F ⊗[K] A) ((1 : F) ⊗ₜ[K] a) = algebraMap K F (reducedNorm K A a) := by
  rw [reducedNorm_def, reducedNorm_def, deg_baseChange, reducedCharpoly_includeRight,
    Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one]

/-- On `Matrix (Fin n) (Fin n) K` (`n ≥ 1`), `reducedCharpoly` recovers `Matrix.charpoly`. -/
@[simp] theorem reducedCharpoly_matrix {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) K) :
    reducedCharpoly K M = M.charpoly :=
  reducedCharpoly_eq_of_map_eq_charpoly K (Algebra.TensorProduct.lid K (Matrix (Fin n) (Fin n) K))
    (by simp)

/-- On `Matrix (Fin n) (Fin n) K` (`n ≥ 1`), `reducedTrace` recovers `Matrix.trace`. -/
@[simp] theorem reducedTrace_matrix {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) K) :
    reducedTrace K (Matrix (Fin n) (Fin n) K) M = M.trace := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  rw [reducedTrace_def, deg_matrix, deg_self, mul_one, reducedCharpoly_matrix,
    Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]

/-- On `Matrix (Fin n) (Fin n) K` (`n ≥ 1`), `reducedNorm` recovers `Matrix.det`. -/
@[simp] theorem reducedNorm_matrix {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) K) :
    reducedNorm K (Matrix (Fin n) (Fin n) K) M = M.det := by
  rw [reducedNorm_def, deg_matrix, deg_self, mul_one, reducedCharpoly_matrix,
    Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]

/-- On central simple `ℍ[K,c₁,c₂,c₃]`, `reducedCharpoly` matches `QuaternionAlgebra`. -/
@[simp] theorem reducedCharpoly_quaternionAlgebra {c₁ c₂ c₃ : K} [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]]
    [IsSimpleRing ℍ[K,c₁,c₂,c₃]] (x : ℍ[K,c₁,c₂,c₃]) :
    reducedCharpoly K x = QuaternionAlgebra.reducedCharpoly c₁ c₂ c₃ x := by
  let Ω := AlgebraicClosure K
  let eBase := TauCeti.QuaternionAlgebra.baseChange K Ω c₁ c₂ c₃
  have : Algebra.IsCentral Ω ℍ[Ω, algebraMap K Ω c₁, algebraMap K Ω c₂, algebraMap K Ω c₃] :=
    Algebra.IsCentral.of_algEquiv Ω (Ω ⊗[K] ℍ[K,c₁,c₂,c₃]) _ eBase
  have : IsSimpleRing ℍ[Ω, algebraMap K Ω c₁, algebraMap K Ω c₂, algebraMap K Ω c₃] :=
    IsSimpleRing.of_ringEquiv eBase.toRingEquiv inferInstance
  obtain ⟨n, ⟨eMat⟩⟩ := (isSplittingField_self_iff Ω
    ℍ[Ω, algebraMap K Ω c₁, algebraMap K Ω c₂, algebraMap K Ω c₃]).mp
    (isSplittingField_of_isSepClosed Ω _ Ω)
  have hn : n = 2 := by
    have h := deg_eq_mul_deg_of_algEquiv_matrix eMat
    rw [deg_eq_of_finrank_eq_sq (n := 2)
      (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num), deg_self, mul_one] at h
    exact h.symm
  subst hn
  let Ψ := eBase.trans eMat
  refine reducedCharpoly_eq_of_map_eq_charpoly K Ψ ?_
  rw [show Ψ (1 ⊗ₜ x) = eMat (TauCeti.QuaternionAlgebra.map c₁ c₂ c₃ (algebraMap K Ω)
      rfl rfl rfl x) by simp [Ψ, eBase], QuaternionAlgebra.charpoly_algEquiv_matrix,
    QuaternionAlgebra.reducedCharpoly_def, QuaternionAlgebra.reducedCharpoly_def,
    QuaternionAlgebra.reducedTrace_map, QuaternionAlgebra.normForm_map]; simp

/-- On central simple `ℍ[K,c₁,c₂,c₃]`, `reducedTrace` equals `QuaternionAlgebra.reducedTrace`. -/
@[simp] theorem reducedTrace_quaternionAlgebra {c₁ c₂ c₃ : K} [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]]
    [IsSimpleRing ℍ[K,c₁,c₂,c₃]] (x : ℍ[K,c₁,c₂,c₃]) :
    reducedTrace K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.reducedTrace c₁ c₂ c₃ x := by
  rw [reducedTrace_def, deg_eq_of_finrank_eq_sq (n := 2)
      (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num),
    reducedCharpoly_quaternionAlgebra, QuaternionAlgebra.coeff_reducedCharpoly_one, neg_neg]

/-- On central simple `ℍ[K,c₁,c₂,c₃]`, `reducedNorm` equals `QuaternionAlgebra.normForm`. -/
@[simp] theorem reducedNorm_quaternionAlgebra {c₁ c₂ c₃ : K} [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]]
    [IsSimpleRing ℍ[K,c₁,c₂,c₃]] (x : ℍ[K,c₁,c₂,c₃]) :
    reducedNorm K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.normForm c₁ c₂ c₃ x := by
  rw [reducedNorm_def, deg_eq_of_finrank_eq_sq (n := 2)
      (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num),
    reducedCharpoly_quaternionAlgebra, QuaternionAlgebra.coeff_reducedCharpoly_zero]; ring

end Properties

section RegularAndSubfields

private theorem monic_eq_of_pow_eq {K : Type*} [Field K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    {d : ℕ} (hd : 0 < d) (h : p ^ d = q ^ d) : p = q := by
  classical
  let Ω := AlgebraicClosure K
  have hroots := congrArg Polynomial.roots <|
    show (p.map (algebraMap K Ω)) ^ d = (q.map (algebraMap K Ω)) ^ d by
      rw [← Polynomial.map_pow, ← Polynomial.map_pow, h]
  rw [Polynomial.roots_pow, Polynomial.roots_pow] at hroots
  have hroots_eq : (p.map (algebraMap K Ω)).roots = (q.map (algebraMap K Ω)).roots :=
    Multiset.ext.mpr fun z ↦ Nat.eq_of_mul_eq_mul_left hd <| by
      simpa [Multiset.count_nsmul] using congrArg (Multiset.count z) hroots
  exact Polynomial.map_injective (algebraMap K Ω) (RingHom.injective _) <| by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map _),
      (IsAlgClosed.splits _).eq_prod_roots_of_monic (hq.map _), hroots_eq]

private theorem charpoly_mulLeft_matrix {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (LinearMap.mulLeft R M).charpoly = M.charpoly ^ n := by
  have hrepr : ∀ (X : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n),
      (Matrix.stdBasis R (Fin n) (Fin n)).repr X p = X p.1 p.2 := fun X p ↦ by
    simp [Matrix.stdBasis]
  have hmat : LinearMap.toMatrix (Matrix.stdBasis R (Fin n) (Fin n))
      (Matrix.stdBasis R (Fin n) (Fin n)) (LinearMap.mulLeft R M) =
      M ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, LinearMap.mulLeft_apply, hrepr,
      Matrix.kronecker_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [← LinearMap.charpoly_toMatrix (LinearMap.mulLeft R M) (Matrix.stdBasis R (Fin n) (Fin n)),
    hmat, Matrix.charpoly_kronecker_one, Fintype.card_fin]

private theorem charpoly_mulLeft_subfield_aux {K L A : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Ring A] [Algebra K A] [FiniteDimensional K A] (ι : L →ₐ[K] A)
    (x : L) : (LinearMap.mulLeft K (ι x)).charpoly =
      (LinearMap.mulLeft K x).charpoly ^ (Module.finrank K A / Module.finrank K L) := by
  let _ : Module L A := Module.compHom A ι.toRingHom
  have : IsScalarTower K L A := IsScalarTower.of_algebraMap_smul fun k a ↦ by
    change ι (algebraMap K L k) * a = k • a; rw [ι.commutes, Algebra.smul_def]
  have : FiniteDimensional L A := Module.Finite.of_restrictScalars_finite K L A
  let bL := Module.finBasis K L
  let cA := Module.finBasis L A
  have hmat : LinearMap.toMatrix (bL.smulTower cA) (bL.smulTower cA) (LinearMap.mulLeft K (ι x)) =
      (LinearMap.toMatrix bL bL (LinearMap.mulLeft K x)) ⊗ₖ
        (1 : Matrix (Fin (Module.finrank L A)) (Fin (Module.finrank L A)) K) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Module.Basis.smulTower_apply, LinearMap.mulLeft_apply]
    change ((bL.smulTower cA).repr (ι x * (ι (bL i₂) * cA j₂))) (i₁, j₁) = _
    rw [← mul_assoc, ← map_mul]
    change ((bL.smulTower cA).repr ((x * bL i₂) • cA j₂)) (i₁, j₁) = _
    rw [Module.Basis.smulTower_repr, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Matrix.kronecker_apply, Matrix.one_apply, LinearMap.toMatrix_apply,
      LinearMap.mulLeft_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj]
  rw [← LinearMap.charpoly_toMatrix (LinearMap.mulLeft K (ι x)) (bL.smulTower cA), hmat,
    Matrix.charpoly_kronecker_one, Fintype.card_fin,
    LinearMap.charpoly_toMatrix (LinearMap.mulLeft K x) bL,
    ← Module.finrank_mul_finrank K L A, Nat.mul_div_cancel_left _ Module.finrank_pos]

private theorem charpoly_mulLeft_eq_minpoly_pow {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (x : L) : (LinearMap.mulLeft K x).charpoly =
      (minpoly K x) ^ (Module.finrank K L / (minpoly K x).natDegree) := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let pb := adjoin.powerBasis hx
  have hval : K⟮x⟯.val pb.gen = x := by rw [adjoin.powerBasis_gen]; rfl
  have hpb : (LinearMap.mulLeft K pb.gen).charpoly = minpoly K x := by
    rw [← LinearMap.charpoly_toMatrix (LinearMap.mulLeft K pb.gen) pb.basis,
      show LinearMap.toMatrix pb.basis pb.basis (LinearMap.mulLeft K pb.gen) =
        _root_.Algebra.leftMulMatrix pb.basis pb.gen by rw [← _root_.Algebra.toMatrix_lmul_eq],
      charpoly_leftMulMatrix pb, adjoin.powerBasis_gen, minpoly_gen]
  rw [← hval, charpoly_mulLeft_subfield_aux K⟮x⟯.val pb.gen, hpb, hval, adjoin.finrank hx]

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **Regular representation characteristic polynomial.** -/
theorem charpoly_mulLeft_eq_reducedCharpoly_pow_deg (a : A) :
    (LinearMap.mulLeft K a).charpoly = (reducedCharpoly K a) ^ deg K A := by
  let E := SeparableClosure K
  let Φ := sepClosureSplitting K A
  apply Polynomial.map_injective (algebraMap K E) (RingHom.injective _)
  rw [← LinearMap.charpoly_baseChange (LinearMap.mulLeft K a) E, Polynomial.map_pow,
    map_reducedCharpoly_sepClosure]
  have hconj : Φ.toLinearEquiv.conj ((LinearMap.mulLeft K a).baseChange E) =
      LinearMap.mulLeft E (Φ (1 ⊗ₜ a)) := LinearMap.ext fun M ↦ by
    obtain ⟨z, rfl⟩ := Φ.surjective M
    change Φ ((LinearMap.mulLeft K a).baseChange E (Φ.symm (Φ z))) =
      LinearMap.mulLeft E (Φ (1 ⊗ₜ a)) (Φ z)
    rw [Φ.symm_apply_apply]
    have hz : (LinearMap.mulLeft K a).baseChange E z = ((1 : E) ⊗ₜ[K] a) * z := by
      induction z using TensorProduct.inductionOn with
      | tmul e x =>
        rw [LinearMap.baseChange_tmul, LinearMap.mulLeft_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add x y hx hy => rw [map_add, mul_add, hx, hy]
    rw [hz, map_mul, LinearMap.mulLeft_apply]
  rw [← Φ.toLinearEquiv.charpoly_conj ((LinearMap.mulLeft K a).baseChange E), hconj,
    charpoly_mulLeft_matrix]

/-- Regular-representation characteristic polynomial of `Algebra.lmul K A a`. -/
theorem charpoly_lmul_eq_reducedCharpoly_pow_deg (a : A) :
    (Algebra.lmul K A a).charpoly = (reducedCharpoly K a) ^ deg K A := by
  rw [show (Algebra.lmul K A a : A →ₗ[K] A) = LinearMap.mulLeft K a from LinearMap.ext fun _ ↦ rfl,
    charpoly_mulLeft_eq_reducedCharpoly_pow_deg]

/-- **Regular representation trace.** -/
theorem trace_mulLeft_eq_deg_smul_reducedTrace (a : A) :
    LinearMap.trace K A (LinearMap.mulLeft K a) = deg K A • reducedTrace K A a := by
  rw [LinearMap.trace_eq_matrix_trace K (Module.finBasis K A),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix,
    charpoly_mulLeft_eq_reducedCharpoly_pow_deg, (monic_reducedCharpoly K a).nextCoeff_pow,
    reducedTrace_eq_neg_nextCoeff_reducedCharpoly, smul_neg]

/-- Regular-representation trace of `Algebra.lmul K A a`. -/
theorem trace_lmul_eq_deg_smul_reducedTrace (a : A) :
    LinearMap.trace K A (Algebra.lmul K A a) = deg K A • reducedTrace K A a := by
  rw [show (Algebra.lmul K A a : A →ₗ[K] A) = LinearMap.mulLeft K a from LinearMap.ext fun _ ↦ rfl,
    trace_mulLeft_eq_deg_smul_reducedTrace]

/-- **Regular representation norm.** `Algebra.norm K a = (reducedNorm K A a) ^ deg K A`. -/
theorem norm_eq_reducedNorm_pow_deg (a : A) :
    _root_.Algebra.norm K a = (reducedNorm K A a) ^ deg K A := by
  rw [_root_.Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff,
    charpoly_lmul_eq_reducedCharpoly_pow_deg, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, coeff_reducedCharpoly_zero,
    mul_pow, ← pow_mul, ← deg_sq K A, sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- Regular-representation determinant of `LinearMap.mulLeft K a`. -/
theorem det_mulLeft_eq_reducedNorm_pow_deg (a : A) :
    LinearMap.det (LinearMap.mulLeft K a) = (reducedNorm K A a) ^ deg K A :=
  norm_eq_reducedNorm_pow_deg K a

/-- **Subfield degree divisibility.** `[L : K] ∣ deg K A` for any `ι : L →ₐ[K] A`. -/
theorem finrank_dvd_deg_of_algHom {L : Type*} [Field L] [Algebra K L] (ι : L →ₐ[K] A) :
    Module.finrank K L ∣ deg K A := by
  have hι : Function.Injective ι := ι.toRingHom.injective
  have : FiniteDimensional K L := FiniteDimensional.of_injective ι.toLinearMap hι
  let B : Subalgebra K A := ι.range
  let eL : L ≃ₐ[K] B := AlgEquiv.ofInjective ι hι
  have hBfield : IsField B := eL.symm.toMulEquiv.isField (Field.toIsField L)
  let _ : Field B := hBfield.toField
  let C := Subalgebra.centralizer K (B : Set A)
  have : IsSimpleRing C := B.isSimpleRing_centralizer_of_isSimpleRing_tensorProduct
  have : Algebra.IsCentral B C := B.isCentral_centralizer
  have : FiniteDimensional K C :=
    FiniteDimensional.of_injective C.val.toLinearMap Subtype.val_injective
  have : FiniteDimensional B C := Module.Finite.of_restrictScalars_finite K B C
  have hsq : (Module.finrank K L * deg B C) ^ 2 = deg K A ^ 2 := by
    calc (Module.finrank K L * deg B C) ^ 2
        = Module.finrank K B * (Module.finrank K B * deg B C ^ 2) := by
          rw [eL.symm.toLinearEquiv.finrank_eq]; ring
      _ = Module.finrank K B * Module.finrank K C := by
          rw [deg_sq B C, Module.finrank_mul_finrank K B C]
      _ = deg K A ^ 2 := by
          rw [TauCeti.finrank_mul_finrank_centralizer_of_isField B hBfield, deg_sq K A]
  exact ⟨deg B C, (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq).symm⟩

/-- **Subfield restriction of `reducedCharpoly` (characteristic-polynomial form).** -/
theorem reducedCharpoly_algHom_subfield {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (ι : L →ₐ[K] A) (x : L) : reducedCharpoly K (ι x) =
      (LinearMap.mulLeft K x).charpoly ^ (deg K A / Module.finrank K L) := by
  obtain ⟨m, hm⟩ := finrank_dvd_deg_of_algHom K ι
  have hdiv_deg : deg K A / Module.finrank K L = m := by
    rw [hm, Nat.mul_div_cancel_left _ Module.finrank_pos]
  have hdiv_finrank : Module.finrank K A / Module.finrank K L = m * deg K A := by
    rw [show Module.finrank K A = Module.finrank K L * (m * deg K A) by
      rw [← deg_sq K A, sq, ← mul_assoc, ← hm], Nat.mul_div_cancel_left _ Module.finrank_pos]
  rw [hdiv_deg]
  apply monic_eq_of_pow_eq (monic_reducedCharpoly K (ι x))
    ((LinearMap.charpoly_monic (LinearMap.mulLeft K x)).pow m) (deg_pos K A)
  rw [← charpoly_mulLeft_eq_reducedCharpoly_pow_deg, charpoly_mulLeft_subfield_aux ι x,
    hdiv_finrank, pow_mul]

/-- **Subfield restriction of `reducedCharpoly` (unconditional `minpoly` form).** -/
theorem reducedCharpoly_algHom_subfield_minpoly {L : Type*} [Field L] [Algebra K L]
    (ι : L →ₐ[K] A) (x : L) :
    reducedCharpoly K (ι x) = (minpoly K x) ^ (deg K A / (minpoly K x).natDegree) := by
  have : FiniteDimensional K L :=
    FiniteDimensional.of_injective ι.toLinearMap ι.toRingHom.injective
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨m, hm⟩ := finrank_dvd_deg_of_algHom K ι
  obtain ⟨r, hr⟩ : (minpoly K x).natDegree ∣ Module.finrank K L := by
    rw [← adjoin.finrank hx]
    exact ⟨Module.finrank K⟮x⟯ L, (Module.finrank_mul_finrank K K⟮x⟯ L).symm⟩
  rw [reducedCharpoly_algHom_subfield K ι x, hm, Nat.mul_div_cancel_left _ Module.finrank_pos,
    charpoly_mulLeft_eq_minpoly_pow, ← pow_mul, hr,
    Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx), mul_assoc,
    Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx)]

/-- **Subfield restriction of `reducedTrace`.** -/
theorem reducedTrace_algHom_subfield {L : Type*} [Field L] [Algebra K L] (ι : L →ₐ[K] A) (x : L) :
    reducedTrace K A (ι x) = (deg K A / Module.finrank K L) • _root_.Algebra.trace K L x := by
  have : FiniteDimensional K L :=
    FiniteDimensional.of_injective ι.toLinearMap ι.toRingHom.injective
  let b := Module.finBasis K L
  have htr : _root_.Algebra.trace K L x = -(LinearMap.mulLeft K x).charpoly.nextCoeff := by
    rw [_root_.Algebra.trace_eq_matrix_trace b, Matrix.trace_eq_neg_charpoly_nextCoeff,
      show _root_.Algebra.leftMulMatrix b x = LinearMap.toMatrix b b (LinearMap.mulLeft K x) by
        rw [← _root_.Algebra.toMatrix_lmul_eq], LinearMap.charpoly_toMatrix]
  rw [reducedTrace_eq_neg_nextCoeff_reducedCharpoly, reducedCharpoly_algHom_subfield K ι x,
    (LinearMap.charpoly_monic (LinearMap.mulLeft K x)).nextCoeff_pow, htr, smul_neg]

/-- **Subfield restriction of `reducedNorm`.** -/
theorem reducedNorm_algHom_subfield {L : Type*} [Field L] [Algebra K L] (ι : L →ₐ[K] A) (x : L) :
    reducedNorm K A (ι x) = (_root_.Algebra.norm K x) ^ (deg K A / Module.finrank K L) := by
  have : FiniteDimensional K L :=
    FiniteDimensional.of_injective ι.toLinearMap ι.toRingHom.injective
  obtain ⟨m, hm⟩ := finrank_dvd_deg_of_algHom K ι
  have hdiv : deg K A / Module.finrank K L = m := by
    rw [hm, Nat.mul_div_cancel_left _ Module.finrank_pos]
  have hc0 :
      (reducedCharpoly K (ι x)).coeff 0 = ((LinearMap.mulLeft K x).charpoly.coeff 0) ^ m := by
    rw [reducedCharpoly_algHom_subfield K ι x, hdiv, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]
  rw [hdiv, reducedNorm_def, hc0, _root_.Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff,
    show (_root_.Algebra.lmul K L x : L →ₗ[K] L) = LinearMap.mulLeft K x from
      LinearMap.ext fun _ ↦ rfl, mul_pow, ← pow_mul, ← hm]

/-- **Maximal subfield specialization of `reducedCharpoly`** (`Module.finrank K L = deg K A`). -/
theorem reducedCharpoly_algHom_maximalSubfield {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (ι : L →ₐ[K] A) (hdeg : Module.finrank K L = deg K A) (x : L) :
    reducedCharpoly K (ι x) = (LinearMap.mulLeft K x).charpoly := by
  rw [reducedCharpoly_algHom_subfield K ι x, hdeg, Nat.div_self (deg_pos K A), pow_one]

/-- **Maximal subfield specialization of `reducedTrace`** (`Module.finrank K L = deg K A`). -/
theorem reducedTrace_algHom_maximalSubfield {L : Type*} [Field L] [Algebra K L] (ι : L →ₐ[K] A)
    (hdeg : Module.finrank K L = deg K A) (x : L) :
    reducedTrace K A (ι x) = _root_.Algebra.trace K L x := by
  rw [reducedTrace_algHom_subfield, hdeg, Nat.div_self (deg_pos K A), one_smul]

/-- **Maximal subfield specialization of `reducedNorm`** (`Module.finrank K L = deg K A`). -/
theorem reducedNorm_algHom_maximalSubfield {L : Type*} [Field L] [Algebra K L] (ι : L →ₐ[K] A)
    (hdeg : Module.finrank K L = deg K A) (x : L) :
    reducedNorm K A (ι x) = _root_.Algebra.norm K x := by
  rw [reducedNorm_algHom_subfield, hdeg, Nat.div_self (deg_pos K A), pow_one]

end RegularAndSubfields

section CayleyHamilton

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **Reduced Cayley–Hamilton theorem.** Every `a : A` annihilates `reducedCharpoly K a`. -/
@[simp] theorem aeval_self_reducedCharpoly (a : A) : Polynomial.aeval a (reducedCharpoly K a) = 0 :=
  by
  let Φ := sepClosureSplitting K A
  have : Nonempty (Fin (deg K A)) := ⟨⟨0, deg_pos K A⟩⟩
  let ιA : A →ₐ[K] Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
    (Φ.restrictScalars K).toAlgHom.comp Algebra.TensorProduct.includeRight
  have hinj : Function.Injective ιA := ιA.toRingHom.injective
  apply hinj
  rw [map_zero, ← Polynomial.aeval_algHom_apply]
  have hmap : Polynomial.aeval (ιA a) (reducedCharpoly K a) =
      Polynomial.aeval (Φ (1 ⊗ₜ a)) ((reducedCharpoly K a).map
        (algebraMap K (SeparableClosure K))) := by rw [Polynomial.aeval_map_algebraMap]; rfl
  rw [hmap, map_reducedCharpoly_sepClosure, Matrix.aeval_self_charpoly]

/-- The minimal polynomial `minpoly K a` divides `reducedCharpoly K a`. -/
theorem minpoly_dvd_reducedCharpoly (a : A) : minpoly K a ∣ reducedCharpoly K a :=
  minpoly.dvd K a (aeval_self_reducedCharpoly K a)

/-- Over any extension `F / K`, `reducedCharpoly K a` and `minpoly K a` share the same roots. -/
theorem isRoot_reducedCharpoly_iff_isRoot_minpoly {F : Type*} [Field F] [Algebra K F]
    (a : A) (μ : F) :
    ((reducedCharpoly K a).map (algebraMap K F)).IsRoot μ ↔
      ((minpoly K a).map (algebraMap K F)).IsRoot μ := by
  refine ⟨fun hprd ↦ ?_, fun hmin ↦ ?_⟩
  · let g : Module.End F (F ⊗[K] A) := Algebra.lmul F (F ⊗[K] A) ((1 : F) ⊗ₜ[K] a)
    have hg_char : g.charpoly.IsRoot μ := by
      rw [show g = Algebra.lmul F (F ⊗[K] A) ((1 : F) ⊗ₜ[K] a) from rfl,
        charpoly_lmul_eq_reducedCharpoly_pow_deg F ((1 : F) ⊗ₜ[K] a),
        reducedCharpoly_includeRight, deg_baseChange]
      exact hprd.dvd (dvd_pow_self _ (deg_ne_zero K A))
    have hg_min : (minpoly F g).IsRoot μ :=
      Module.End.hasEigenvalue_iff_isRoot.mp (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
        ((Module.End.mem_spectrum_iff_isRoot_charpoly g μ).mpr hg_char))
    refine hg_min.dvd (minpoly.dvd F g ?_)
    let φ : A →ₐ[K] Module.End F (F ⊗[K] A) :=
      ((Algebra.lmul F (F ⊗[K] A)).restrictScalars K).comp Algebra.TensorProduct.includeRight
    change Polynomial.aeval (φ a) ((minpoly K a).map (algebraMap K F)) = 0
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  · obtain ⟨q, hq⟩ := minpoly_dvd_reducedCharpoly K a
    rw [hq, Polynomial.map_mul]; exact hmin.dvd (dvd_mul_right _ _)

/-- Over the base field `K`, `reducedCharpoly K a` and `minpoly K a` share the same roots. -/
theorem isRoot_reducedCharpoly_iff_isRoot_minpoly_base (a : A) (μ : K) :
    (reducedCharpoly K a).IsRoot μ ↔ (minpoly K a).IsRoot μ := by
  simpa using isRoot_reducedCharpoly_iff_isRoot_minpoly K (F := K) a μ

/-- **Invertibility criterion via the reduced norm.** `IsUnit a ↔ reducedNorm K A a ≠ 0`. -/
theorem isUnit_iff_reducedNorm_ne_zero (a : A) : IsUnit a ↔ reducedNorm K A a ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ Units.ne_zero (reducedNormUnits K A u), fun hne ↦ ?_⟩
  have hc0 : (reducedCharpoly K a).coeff 0 ≠ 0 := fun h0 ↦
    hne (by rw [reducedNorm_def, h0, mul_zero])
  set p := reducedCharpoly K a
  have haeval : Polynomial.aeval a p = 0 := aeval_self_reducedCharpoly K a
  rw [← Polynomial.X_mul_divX_add p, map_add, map_mul, aeval_X, aeval_C] at haeval
  let inv_cand : A := (-((p.coeff 0)⁻¹)) • Polynomial.aeval a p.divX
  have hright : a * inv_cand = 1 := by
    rw [show inv_cand = (-((p.coeff 0)⁻¹)) • Polynomial.aeval a p.divX from rfl,
      Algebra.mul_smul_comm, show a * Polynomial.aeval a p.divX = -(p.coeff 0 • (1 : A)) by
        rw [← Algebra.algebraMap_eq_smul_one]; exact eq_neg_of_add_eq_zero_left haeval,
      smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  exact (Units.mkOfMulEqOne a inv_cand hright).isUnit

end CayleyHamilton

section Witnesses

/-- Active `[Nontrivial]` witness on `ℍ[ℝ]` separating `Algebra.norm` from `reducedNorm`. -/
theorem exists_nontrivial_reducedInvariants_quaternion_real :
    ∃ q : ℍ[ℝ], reducedCharpoly ℝ q = X ^ 2 - C 2 * X + C 2 ∧
      reducedTrace ℝ ℍ[ℝ] q = 2 ∧ reducedNorm ℝ ℍ[ℝ] q = 2 ∧ IsUnit q ∧
      _root_.Algebra.norm ℝ q = 4 ∧ _root_.Algebra.norm ℝ q ≠ reducedNorm ℝ ℍ[ℝ] q := by
  have htr : QuaternionAlgebra.reducedTrace (-1 : ℝ) 0 (-1 : ℝ) ⟨1, 1, 0, 0⟩ = 2 := by
    norm_num [QuaternionAlgebra.reducedTrace_apply]
  have hnm : QuaternionAlgebra.normForm (-1 : ℝ) 0 (-1 : ℝ) ⟨1, 1, 0, 0⟩ = 2 := by
    norm_num [QuaternionAlgebra.normForm_apply_coordinates]
  refine ⟨⟨1, 1, 0, 0⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reducedCharpoly_quaternionAlgebra, QuaternionAlgebra.reducedCharpoly_def, htr, hnm]
  · rw [reducedTrace_quaternionAlgebra]; exact htr
  · rw [reducedNorm_quaternionAlgebra]; exact hnm
  · rw [isUnit_iff_reducedNorm_ne_zero ℝ, reducedNorm_quaternionAlgebra, hnm]; norm_num
  · rw [_root_.Algebra.norm_quaternionAlgebra_apply, hnm]; norm_num
  · rw [_root_.Algebra.norm_quaternionAlgebra_apply, reducedNorm_quaternionAlgebra, hnm]; norm_num

/-- Active `[Nontrivial]` split witnesses on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem exists_nontrivial_reducedInvariants_matrix_rat :
    (∃ U : Matrix (Fin 2) (Fin 2) ℚ, IsUnit U ∧ reducedNorm ℚ (Matrix (Fin 2) (Fin 2) ℚ) U = 1) ∧
    (∃ N : Matrix (Fin 2) (Fin 2) ℚ, N ≠ 0 ∧ ¬ IsUnit N ∧
      reducedNorm ℚ (Matrix (Fin 2) (Fin 2) ℚ) N = 0 ∧
      reducedTrace ℚ (Matrix (Fin 2) (Fin 2) ℚ) N = 0 ∧ reducedCharpoly ℚ N = X ^ 2) ∧
    (minpoly ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ) ≠
      reducedCharpoly ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨⟨1, isUnit_one, by rw [map_one]⟩, ⟨Matrix.single 0 1 1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h; simp at h01
  · rw [isUnit_iff_reducedNorm_ne_zero ℚ, reducedNorm_matrix, not_not, Matrix.det_fin_two]; simp
  · rw [reducedNorm_matrix, Matrix.det_fin_two]; simp
  · rw [reducedTrace_matrix, Matrix.trace_fin_two]; simp
  · simp [reducedCharpoly_matrix, Matrix.charpoly_fin_two, Matrix.det_fin_two]
  · rw [minpoly.one, reducedCharpoly_one, deg_matrix, deg_self, mul_one]; intro h
    have hdeg := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_pow, show ((X : ℚ[X]) - 1).natDegree = 1 from
      Polynomial.natDegree_X_sub_C (1 : ℚ)] at hdeg; norm_num at hdeg

end Witnesses
end TauCeti.Algebra
