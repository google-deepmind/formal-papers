module

public import PaperLib.Algebra.Multicomplex.Idempotent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Star-Ring Structure, Euclidean Inner Product, and Matrix Splitting on Multicomplex Algebras

This module equips `Multicomplex R n` with its canonical `StarRing` structure induced by the
total conjugation `Multicomplex.totalConj`, upgrades `Multicomplex.canonComplexEquiv` to a
`StarAlgEquiv`, endows `Multicomplex ℝ n` with the canonical Euclidean inner product, norm,
Borel measurable space, and continuous multiplication/involution structures induced by
`Multicomplex.standardBasis`, establishes the Parseval identity relating the Euclidean norm to
the canonical `ℂ`-projections `Multicomplex.projℂ`, and provides the matrix-splitting unit and
inverse criteria over `Multicomplex ℝ (n + 1)`.

## Main declarations

- `Multicomplex.instStarRing`, `Multicomplex.instStarModule`,
  `Multicomplex.instStarModuleComplex`: `StarRing` and `StarModule` instances on
  `Multicomplex R n` via `totalConj`.
- `Multicomplex.canonComplexStarEquiv`: `ℂ`-star-algebra equivalence
  `Multicomplex ℝ (n + 1) ≃⋆ₐ[ℂ] (Fin (2 ^ n) → ℂ)`.
- `Multicomplex.instNormedAddCommGroup`, `Multicomplex.instInnerProductSpace`,
  `Multicomplex.euclideanEquiv`, `Multicomplex.instMeasurableSpace`,
  `Multicomplex.instBorelSpace`, `Multicomplex.instContinuousMul`,
  `Multicomplex.instContinuousStar`: canonical Euclidean inner product, Borel measurable, and
  topological algebra structures on `Multicomplex ℝ n`.
- `Multicomplex.norm_sq_eq_sum_standardBasis`, `Multicomplex.norm_sq_mkSucc`,
  `Multicomplex.norm_sq_eq_inv_two_pow_sum_projℂ`: standard-basis Euclidean norm formula and
  Parseval identity over `projℂ`.
- `Multicomplex.matrixMapProjℂ`, `Multicomplex.isUnit_matrix_iff_forall_projℂ`,
  `Multicomplex.matrixMapProjℂ_inv`, `Multicomplex.isUnit_matrix_of_forall_posDef_projℂ`:
  entrywise `projℂ` matrix splitting, unit criterion, inverse splitting, and positive-definite
  invertibility criterion.
- `Multicomplex.bicomplex_star_euclidean_witness`: non-degenerate bicomplex witness verifying
  the star-ring, Parseval, and matrix-unit properties in `Multicomplex ℝ 2`.

## References

* Rosa M. Fernández-Alcalá, José D. Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, *An
  Optimal Linear Fusion Estimation Algorithm of Reduced Dimension for T-Proper Systems with
  Multiple Packet Dropouts*, arXiv:2410.14378 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

universe u

namespace Multicomplex

section StarStructure

variable {R : Type u} [CommRing R]

/-- Canonical star-ring structure on `Multicomplex R n` given by total conjugation
`Multicomplex.totalConj R n`. -/
instance instStarRing (n : ℕ) : StarRing (Multicomplex R n) where
  star := totalConj R n
  star_involutive := totalConj_involutive n
  star_mul x y := by
    rw [map_mul, mul_comm]
  star_add x y := map_add (totalConj R n) x y

/-- Characterization of `star` on `Multicomplex R n` as `totalConj R n`. -/
theorem star_eq_totalConj (n : ℕ) (x : Multicomplex R n) :
    star x = totalConj R n x := rfl

/-- Total conjugation preserves scalar multiplication by a trivial-star base ring `R`. -/
instance instStarModule (n : ℕ) [Star R] [TrivialStar R] :
    StarModule R (Multicomplex R n) where
  star_smul r x := by
    rw [star_eq_totalConj, map_smul, star_trivial, star_eq_totalConj]

/-- Total conjugation is conjugate-linear over `ℂ` on `Multicomplex ℝ (n + 1)`. -/
instance instStarModuleComplex (n : ℕ) :
    StarModule ℂ (Multicomplex ℝ (n + 1)) where
  star_smul z x := totalConj_complex_smul n z x

/-- `star` fixes elements embedded from the base ring `R`. -/
@[simp]
theorem star_algebraMap (n : ℕ) (r : R) :
    star (algebraMap R (Multicomplex R n) r) = algebraMap R (Multicomplex R n) r :=
  AlgEquiv.commutes (totalConj R n) r

/-- `star` negates every principal imaginary unit. -/
@[simp]
theorem star_unit (n : ℕ) (k : Fin n) :
    star (unit R n k) = -unit R n k :=
  totalConj_unit n k

/-- Action of `star` on composite basis units `prodUnit`. -/
@[simp]
theorem star_prodUnit (n : ℕ) (s : Finset (Fin n)) :
    star (prodUnit R n s) = (-1 : R) ^ s.card • prodUnit R n s :=
  totalConj_prodUnit n s

/-- `star` fixes every canonical idempotent when `2` is invertible. -/
@[simp]
theorem star_canonIdem [Invertible (2 : R)] (n : ℕ) (k : Fin (2 ^ n)) :
    star (canonIdem R n k) = canonIdem R n k :=
  totalConj_canonIdem n k

/-- `star` commutes with every coordinate conjugation `conj R n j`. -/
theorem star_conj_comm (n : ℕ) (j : Fin n) (x : Multicomplex R n) :
    star (conj R n j x) = conj R n j (star x) := by
  change totalConj R n (conj R n j x) = conj R n j (totalConj R n x)
  have hcomm :
      (⟨totalConj R n, totalConj_mem_conjGroup n⟩ : conjGroup R n) *
          ⟨conj R n j, conj_mem_conjGroup n j⟩ =
        ⟨conj R n j, conj_mem_conjGroup n j⟩ *
          ⟨totalConj R n, totalConj_mem_conjGroup n⟩ :=
    mul_comm _ _
  have hval := congrArg (fun g : conjGroup R n ↦ (g : Multicomplex R n ≃ₐ[R] Multicomplex R n) x)
    hcomm
  simpa using hval

/-- `projℂ` intertwines `star` on `Multicomplex ℝ (n + 1)` with complex conjugation. -/
@[simp]
theorem projℂ_star (n : ℕ) (k : Fin (2 ^ n)) (x : Multicomplex ℝ (n + 1)) :
    projℂ n k (star x) = star (projℂ n k x) :=
  projℂ_totalConj n k x

/-- `projℂ` preserves real scalar multiplication. -/
@[simp]
theorem projℂ_real_smul (n : ℕ) (k : Fin (2 ^ n)) (r : ℝ) (x : Multicomplex ℝ (n + 1)) :
    projℂ n k (r • x) = r • projℂ n k x :=
  map_smul ((projℂ n k).restrictScalars ℝ) r x

/-- Canonical `ℂ`-star-algebra equivalence `Multicomplex ℝ (n + 1) ≃⋆ₐ[ℂ] (Fin (2 ^ n) → ℂ)`. -/
noncomputable def canonComplexStarEquiv (n : ℕ) :
    Multicomplex ℝ (n + 1) ≃⋆ₐ[ℂ] (Fin (2 ^ n) → ℂ) :=
  { canonComplexEquiv n with
    map_smul' := fun z x ↦ map_smul (canonComplexEquiv n) z x
    map_star' := fun x ↦ by
      funext k
      exact projℂ_totalConj n k x }

/-- Evaluation of `canonComplexStarEquiv` at coordinate `k` agrees with `projℂ`. -/
@[simp]
theorem canonComplexStarEquiv_apply (n : ℕ) (x : Multicomplex ℝ (n + 1)) (k : Fin (2 ^ n)) :
    canonComplexStarEquiv n x k = projℂ n k x := rfl

end StarStructure

section EuclideanStructure

/-- Inner-product core on `Multicomplex ℝ n` making `standardBasis ℝ n` orthonormal. -/
@[instance_reducible]
noncomputable def euclideanInnerCore (n : ℕ) : InnerProductSpace.Core ℝ (Multicomplex ℝ n) where
  inner x y := ∑ s : Finset (Fin n), (standardBasis ℝ n).repr x s * (standardBasis ℝ n).repr y s
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _
  definite x hx := by
    have hzero : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))),
        (standardBasis ℝ n).repr x s * (standardBasis ℝ n).repr x s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_self_nonneg _).mp hx
    apply (standardBasis ℝ n).repr.injective
    ext s
    have hs := hzero s (Finset.mem_univ s)
    simp [mul_self_eq_zero.mp hs]
  add_left x y z := by
    simp [map_add, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    simp [map_smul, mul_assoc, Finset.mul_sum]

/-- Canonical Euclidean `NormedAddCommGroup` structure on `Multicomplex ℝ n`. -/
noncomputable instance instNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Multicomplex ℝ n) :=
  (euclideanInnerCore n).toNormedAddCommGroup

/-- Canonical Euclidean `InnerProductSpace ℝ` structure on `Multicomplex ℝ n`. -/
noncomputable instance instInnerProductSpace (n : ℕ) :
    InnerProductSpace ℝ (Multicomplex ℝ n) :=
  InnerProductSpace.ofCore (euclideanInnerCore n).toCore

/-- Explicit standard-basis formula for the Euclidean inner product on `Multicomplex ℝ n`. -/
theorem inner_eq_sum_standardBasis (n : ℕ) (x y : Multicomplex ℝ n) :
    inner ℝ x y =
      ∑ s : Finset (Fin n), (standardBasis ℝ n).repr x s * (standardBasis ℝ n).repr y s := rfl

/-- Explicit standard-basis formula for the squared Euclidean norm on `Multicomplex ℝ n`. -/
theorem norm_sq_eq_sum_standardBasis (n : ℕ) (x : Multicomplex ℝ n) :
    ‖x‖ ^ 2 = ∑ s : Finset (Fin n), ((standardBasis ℝ n).repr x s) ^ 2 := by
  have h : ‖x‖ ^ 2 = inner ℝ x x := by simp
  rw [h, inner_eq_sum_standardBasis]
  exact Finset.sum_congr rfl fun s _ ↦ (sq _).symm

/-- Linear isometry equivalence between `Multicomplex ℝ n` and
`EuclideanSpace ℝ (Finset (Fin n))` induced by `standardBasis ℝ n`. -/
noncomputable def euclideanEquiv (n : ℕ) :
    Multicomplex ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  { (standardBasis ℝ n).equivFun.trans (WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).symm with
    norm_map' := fun x ↦ by
      change ‖(WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).symm
        ((standardBasis ℝ n).equivFun x)‖ = ‖x‖
      have hsq :
          ‖((WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).symm
              ((standardBasis ℝ n).equivFun x))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, norm_sq_eq_sum_standardBasis]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [Real.norm_eq_abs, Module.Basis.equivFun_apply]
      nlinarith [norm_nonneg x,
        norm_nonneg ((WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).symm
          ((standardBasis ℝ n).equivFun x))] }

/-- Coordinate evaluation of `euclideanEquiv`. -/
@[simp]
theorem euclideanEquiv_apply (n : ℕ) (x : Multicomplex ℝ n) (s : Finset (Fin n)) :
    euclideanEquiv n x s = (standardBasis ℝ n).repr x s := rfl

/-- Canonical Borel measurable space on `Multicomplex ℝ n`. -/
noncomputable instance instMeasurableSpace (n : ℕ) : MeasurableSpace (Multicomplex ℝ n) :=
  borel (Multicomplex ℝ n)

/-- `Multicomplex ℝ n` is a Borel measurable space. -/
instance instBorelSpace (n : ℕ) : BorelSpace (Multicomplex ℝ n) :=
  ⟨rfl⟩

/-- Multiplication on `Multicomplex ℝ n` is continuous. -/
instance instContinuousMul (n : ℕ) : ContinuousMul (Multicomplex ℝ n) := by
  constructor
  let e : (Multicomplex ℝ n →ₗ[ℝ] Multicomplex ℝ n) ≃ₗ[ℝ]
      (Multicomplex ℝ n →L[ℝ] Multicomplex ℝ n) :=
    LinearMap.toContinuousLinearMap
  let f : Multicomplex ℝ n →L[ℝ] Multicomplex ℝ n →L[ℝ] Multicomplex ℝ n :=
    (e.toLinearMap.comp (LinearMap.mul ℝ (Multicomplex ℝ n))).toContinuousLinearMap
  exact f.isBoundedBilinearMap.continuous

/-- Star involution (`totalConj`) on `Multicomplex ℝ n` is continuous. -/
instance instContinuousStar (n : ℕ) : ContinuousStar (Multicomplex ℝ n) := by
  constructor
  exact (totalConj ℝ n).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

/-- Every coordinate conjugation `conj ℝ n j` is continuous. -/
theorem continuous_conj (n : ℕ) (j : Fin n) : Continuous (conj ℝ n j) :=
  (conj ℝ n j).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

/-- Every projection `projℂ n k` is continuous. -/
theorem continuous_projℂ (n : ℕ) (k : Fin (2 ^ n)) : Continuous (projℂ n k) :=
  (projℂ n k).toLinearMap.restrictScalars ℝ |>.continuous_of_finiteDimensional

end EuclideanStructure

section Parseval

private lemma mkSucc_eq_add_omegaSucc_mul (n : ℕ) (a b : Multicomplex ℝ n) :
    mkSucc a b = stepHom ℝ n a + omegaSucc ℝ n * stepHom ℝ n b := by
  apply (equivSucc ℝ n).injective
  rw [mkSucc_def, AlgEquiv.apply_symm_apply, map_add, map_mul, stepHom_apply, stepHom_apply,
    equivSucc_mkSucc, equivSucc_mkSucc, equivSucc_omegaSucc]
  ext <;> simp

private lemma repr_stepHom_castSucc (n : ℕ) (a : Multicomplex ℝ n) (s : Finset (Fin n)) :
    (standardBasis ℝ (n + 1)).repr (stepHom ℝ n a) (s.map Fin.castSuccEmb) =
      (standardBasis ℝ n).repr a s := by
  have ha : a = ∑ t : Finset (Fin n), (standardBasis ℝ n).repr a t • prodUnit ℝ n t := by
    simpa [standardBasis_apply] using ((standardBasis ℝ n).sum_repr a).symm
  conv_lhs => rw [ha]
  rw [map_sum, map_sum, sum_apply]
  rw [Finset.sum_eq_single s]
  · rw [map_smul, map_smul, smul_apply, ← prodUnit_castSucc, ← standardBasis_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro t _ hts
    rw [map_smul, map_smul, smul_apply, ← prodUnit_castSucc, ← standardBasis_apply,
      Module.Basis.repr_self]
    have hne : t.map Fin.castSuccEmb ≠ s.map Fin.castSuccEmb := by
      intro h
      exact hts ((Finset.map_injective Fin.castSuccEmb) h)
    rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

private lemma repr_omegaSucc_mul_stepHom_castSucc (n : ℕ) (b : Multicomplex ℝ n)
    (s : Finset (Fin n)) :
    (standardBasis ℝ (n + 1)).repr (omegaSucc ℝ n * stepHom ℝ n b) (s.map Fin.castSuccEmb) = 0 := by
  have hb : b = ∑ t : Finset (Fin n), (standardBasis ℝ n).repr b t • prodUnit ℝ n t := by
    simpa [standardBasis_apply] using ((standardBasis ℝ n).sum_repr b).symm
  conv_lhs => rw [hb]
  rw [map_sum, Finset.mul_sum, map_sum, sum_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [map_smul, mul_smul_comm, map_smul, smul_apply, ← prodUnit_insert_last,
    ← standardBasis_apply, Module.Basis.repr_self]
  have hne : insert (Fin.last n) (t.map Fin.castSuccEmb) ≠ s.map Fin.castSuccEmb := by
    intro h
    have hmem : Fin.last n ∈ s.map Fin.castSuccEmb := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_map.mp hmem with ⟨k, _, hk⟩
    exact Fin.castSucc_ne_last k hk
  rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]

private lemma repr_stepHom_insert_last (n : ℕ) (a : Multicomplex ℝ n) (s : Finset (Fin n)) :
    (standardBasis ℝ (n + 1)).repr (stepHom ℝ n a)
        (insert (Fin.last n) (s.map Fin.castSuccEmb)) = 0 := by
  have ha : a = ∑ t : Finset (Fin n), (standardBasis ℝ n).repr a t • prodUnit ℝ n t := by
    simpa [standardBasis_apply] using ((standardBasis ℝ n).sum_repr a).symm
  conv_lhs => rw [ha]
  rw [map_sum, map_sum, sum_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [map_smul, map_smul, smul_apply, ← prodUnit_castSucc, ← standardBasis_apply,
    Module.Basis.repr_self]
  have hne : t.map Fin.castSuccEmb ≠ insert (Fin.last n) (s.map Fin.castSuccEmb) := by
    intro h
    have hmem : Fin.last n ∈ t.map Fin.castSuccEmb := h.symm ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_map.mp hmem with ⟨k, _, hk⟩
    exact Fin.castSucc_ne_last k hk
  rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]

private lemma repr_omegaSucc_mul_stepHom_insert_last (n : ℕ) (b : Multicomplex ℝ n)
    (s : Finset (Fin n)) :
    (standardBasis ℝ (n + 1)).repr (omegaSucc ℝ n * stepHom ℝ n b)
        (insert (Fin.last n) (s.map Fin.castSuccEmb)) =
      (standardBasis ℝ n).repr b s := by
  have hb : b = ∑ t : Finset (Fin n), (standardBasis ℝ n).repr b t • prodUnit ℝ n t := by
    simpa [standardBasis_apply] using ((standardBasis ℝ n).sum_repr b).symm
  conv_lhs => rw [hb]
  rw [map_sum, Finset.mul_sum, map_sum, sum_apply]
  rw [Finset.sum_eq_single s]
  · rw [map_smul, mul_smul_comm, map_smul, smul_apply, ← prodUnit_insert_last,
      ← standardBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro t _ hts
    rw [map_smul, mul_smul_comm, map_smul, smul_apply, ← prodUnit_insert_last,
      ← standardBasis_apply, Module.Basis.repr_self]
    have hne : insert (Fin.last n) (t.map Fin.castSuccEmb) ≠
        insert (Fin.last n) (s.map Fin.castSuccEmb) := by
      intro h
      have hnot_t : Fin.last n ∉ t.map Fin.castSuccEmb := by
        intro hm
        rcases Finset.mem_map.mp hm with ⟨k, _, hk⟩
        exact Fin.castSucc_ne_last k hk
      have hnot_s : Fin.last n ∉ s.map Fin.castSuccEmb := by
        intro hm
        rcases Finset.mem_map.mp hm with ⟨k, _, hk⟩
        exact Fin.castSucc_ne_last k hk
      have heq := congrArg (fun u ↦ u.erase (Fin.last n)) h
      rw [Finset.erase_insert hnot_t, Finset.erase_insert hnot_s] at heq
      exact hts (Finset.map_injective Fin.castSuccEmb heq)
    rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

private lemma repr_mkSucc_castSucc (n : ℕ) (a b : Multicomplex ℝ n) (s : Finset (Fin n)) :
    (standardBasis ℝ (n + 1)).repr (mkSucc a b) (s.map Fin.castSuccEmb) =
      (standardBasis ℝ n).repr a s := by
  rw [mkSucc_eq_add_omegaSucc_mul, map_add, add_apply,
    repr_stepHom_castSucc, repr_omegaSucc_mul_stepHom_castSucc, add_zero]

private lemma repr_mkSucc_insert_last (n : ℕ) (a b : Multicomplex ℝ n) (s : Finset (Fin n)) :
    (standardBasis ℝ (n + 1)).repr (mkSucc a b)
        (insert (Fin.last n) (s.map Fin.castSuccEmb)) =
      (standardBasis ℝ n).repr b s := by
  rw [mkSucc_eq_add_omegaSucc_mul, map_add, add_apply,
    repr_stepHom_insert_last, repr_omegaSucc_mul_stepHom_insert_last, zero_add]

/-- Squared Euclidean norm of `mkSucc a b` equals `‖a‖ ^ 2 + ‖b‖ ^ 2`. -/
theorem norm_sq_mkSucc (n : ℕ) (a b : Multicomplex ℝ n) :
    ‖mkSucc a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_sum_standardBasis, norm_sq_eq_sum_standardBasis, norm_sq_eq_sum_standardBasis]
  rw [← Equiv.sum_comp (finsetSuccEquiv n).symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ((standardBasis ℝ (n + 1)).repr (mkSucc a b) (s.map Fin.castSuccEmb)) ^ 2 = _
    rw [repr_mkSucc_castSucc]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ((standardBasis ℝ (n + 1)).repr (mkSucc a b)
      (insert (Fin.last n) (s.map Fin.castSuccEmb))) ^ 2 = _
    rw [repr_mkSucc_insert_last]

/-- Multiplication by `omegaSucc ℝ n` preserves the Euclidean norm on `Multicomplex ℝ (n + 1)`. -/
theorem norm_sq_omegaSucc_mul (n : ℕ) (x : Multicomplex ℝ (n + 1)) :
    ‖omegaSucc ℝ n * x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx : x = mkSucc x.reSucc x.imSucc := (mkSucc_reSucc_imSucc x).symm
  have hmul : omegaSucc ℝ n * x = mkSucc (-x.imSucc) x.reSucc := by
    conv_lhs => rw [hx]
    apply (equivSucc ℝ n).injective
    rw [map_mul, mkSucc_def, mkSucc_def, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      equivSucc_omegaSucc]
    ext <;> simp
  rw [hmul, norm_sq_mkSucc, norm_neg, add_comm]
  conv_rhs => rw [hx, norm_sq_mkSucc]

/-- Parseval identity: the squared Euclidean norm on `Multicomplex ℝ (n + 1)` equals
`(2 : ℝ)⁻¹ ^ n` times the sum of squared moduli of the `2 ^ n` canonical `ℂ`-projections. -/
theorem norm_sq_eq_inv_two_pow_sum_projℂ :
    ∀ (n : ℕ) (x : Multicomplex ℝ (n + 1)),
      ‖x‖ ^ 2 = (2 : ℝ)⁻¹ ^ n * ∑ k : Fin (2 ^ n), ‖projℂ n k x‖ ^ 2
  | 0, x => by
    have hx : x = mkSucc x.reSucc x.imSucc := (mkSucc_reSucc_imSucc x).symm
    have h0 : ‖x‖ ^ 2 = (equivZero ℝ x.reSucc) ^ 2 + (equivZero ℝ x.imSucc) ^ 2 := by
      conv_lhs => rw [hx, norm_sq_mkSucc]
      rw [norm_sq_eq_sum_standardBasis, norm_sq_eq_sum_standardBasis]
      have hrep : ∀ y : Multicomplex ℝ 0,
          (standardBasis ℝ 0).repr y default = equivZero ℝ y := fun y ↦ by
        have hy : y = equivZero ℝ y • (1 : Multicomplex ℝ 0) := by
          apply (equivZero ℝ).injective
          simp
        conv_lhs => rw [hy]
        change (standardBasis ℝ 0).repr (equivZero ℝ y • (1 : Multicomplex ℝ 0)) ∅ = equivZero ℝ y
        rw [map_smul, ← prodUnit_empty, ← standardBasis_apply, Module.Basis.repr_self]
        simp
      rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, hrep, hrep]
    have hproj : projℂ 0 0 x = equivComplex x := by
      change equivComplex (canonAlgEquiv ℝ 0 x 0) = equivComplex x
      rw [canonAlgEquiv_zero_apply]
    rw [h0, pow_zero, one_mul]
    change (equivZero ℝ x.reSucc) ^ 2 + (equivZero ℝ x.imSucc) ^ 2 =
      ∑ k : Fin 1, ‖projℂ 0 k x‖ ^ 2
    rw [Fin.sum_univ_one, hproj, Complex.sq_norm, Complex.normSq_apply,
      equivComplex_apply_re, equivComplex_apply_im]
    ring
  | n + 1, x => by
    have hsplit : ∑ k : Fin (2 ^ (n + 1)), ‖projℂ (n + 1) k x‖ ^ 2 =
        (∑ j : Fin (2 ^ n), ‖projℂ n j (stdEquivProd ℝ n x).1‖ ^ 2) +
        (∑ j : Fin (2 ^ n), ‖projℂ n j (stdEquivProd ℝ n x).2‖ ^ 2) := by
      rw [← Equiv.sum_comp (finTwoPowEquiv n), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h : projℂ (n + 1) (finTwoPowEquiv n (Sum.inl j)) x =
            projℂ n j (stdEquivProd ℝ n x).1 := by
          change equivComplex (canonAlgEquiv ℝ (n + 1) x (finTwoPowEquiv n (Sum.inl j))) =
            equivComplex (canonAlgEquiv ℝ n (stdEquivProd ℝ n x).1 j)
          rw [canonAlgEquiv_succ_inl]
        rw [h]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h : projℂ (n + 1) (finTwoPowEquiv n (Sum.inr j)) x =
            projℂ n j (stdEquivProd ℝ n x).2 := by
          change equivComplex (canonAlgEquiv ℝ (n + 1) x (finTwoPowEquiv n (Sum.inr j))) =
            equivComplex (canonAlgEquiv ℝ n (stdEquivProd ℝ n x).2 j)
          rw [canonAlgEquiv_succ_inr]
        rw [h]
    have ih1 := norm_sq_eq_inv_two_pow_sum_projℂ n (stdEquivProd ℝ n x).1
    have ih2 := norm_sq_eq_inv_two_pow_sum_projℂ n (stdEquivProd ℝ n x).2
    have hpar : ‖(stdEquivProd ℝ n x).1‖ ^ 2 + ‖(stdEquivProd ℝ n x).2‖ ^ 2 =
        2 * (‖x.reSucc‖ ^ 2 + ‖omegaSucc ℝ n * x.imSucc‖ ^ 2) := by
      rw [stdEquivProd_apply]
      have hp := parallelogram_law_with_norm ℝ x.reSucc (omegaSucc ℝ n * x.imSucc)
      linarith [sq_abs ‖x.reSucc + omegaSucc ℝ n * x.imSucc‖,
        sq_abs ‖x.reSucc - omegaSucc ℝ n * x.imSucc‖,
        sq_abs ‖x.reSucc‖, sq_abs ‖omegaSucc ℝ n * x.imSucc‖]
    have hx : x = mkSucc x.reSucc x.imSucc := (mkSucc_reSucc_imSucc x).symm
    have hnorm : ‖x‖ ^ 2 = ‖x.reSucc‖ ^ 2 + ‖x.imSucc‖ ^ 2 := by
      conv_lhs => rw [hx, norm_sq_mkSucc]
    rw [hsplit, mul_add]
    conv_rhs => rw [pow_succ', mul_assoc, mul_assoc, ← ih1, ← ih2, ← mul_add, hpar,
      norm_sq_omegaSucc_mul, ← hnorm]
    ring

end Parseval

section MatrixSplitting

variable {ι κ : Type*}

/-- Entrywise application of the `k`-th canonical `ℂ`-projection `projℂ n k` to a matrix over
`Multicomplex ℝ (n + 1)`. -/
noncomputable def matrixMapProjℂ (n : ℕ) (k : Fin (2 ^ n))
    (M : Matrix ι κ (Multicomplex ℝ (n + 1))) : Matrix ι κ ℂ :=
  M.map (projℂ n k)

/-- Unfolding lemma for `matrixMapProjℂ`. -/
lemma matrixMapProjℂ_def (n : ℕ) (k : Fin (2 ^ n))
    (M : Matrix ι κ (Multicomplex ℝ (n + 1))) :
    matrixMapProjℂ n k M = M.map (projℂ n k) := rfl

/-- Entrywise evaluation of `matrixMapProjℂ`. -/
@[simp]
lemma matrixMapProjℂ_apply (n : ℕ) (k : Fin (2 ^ n))
    (M : Matrix ι κ (Multicomplex ℝ (n + 1))) (i : ι) (j : κ) :
    matrixMapProjℂ n k M i j = projℂ n k (M i j) := rfl

/-- `matrixMapProjℂ` preserves zero matrices. -/
@[simp]
lemma matrixMapProjℂ_zero (n : ℕ) (k : Fin (2 ^ n)) :
    matrixMapProjℂ n k (0 : Matrix ι κ (Multicomplex ℝ (n + 1))) = 0 := by
  ext i j; simp

/-- `matrixMapProjℂ` preserves matrix addition. -/
@[simp]
lemma matrixMapProjℂ_add (n : ℕ) (k : Fin (2 ^ n))
    (A B : Matrix ι κ (Multicomplex ℝ (n + 1))) :
    matrixMapProjℂ n k (A + B) = matrixMapProjℂ n k A + matrixMapProjℂ n k B := by
  ext i j; simp

/-- `matrixMapProjℂ` preserves matrix negation. -/
@[simp]
lemma matrixMapProjℂ_neg (n : ℕ) (k : Fin (2 ^ n))
    (A : Matrix ι κ (Multicomplex ℝ (n + 1))) :
    matrixMapProjℂ n k (-A) = -matrixMapProjℂ n k A := by
  ext i j; simp

/-- `matrixMapProjℂ` preserves matrix subtraction. -/
@[simp]
lemma matrixMapProjℂ_sub (n : ℕ) (k : Fin (2 ^ n))
    (A B : Matrix ι κ (Multicomplex ℝ (n + 1))) :
    matrixMapProjℂ n k (A - B) = matrixMapProjℂ n k A - matrixMapProjℂ n k B := by
  ext i j; simp

/-- `matrixMapProjℂ` preserves identity matrices. -/
@[simp]
lemma matrixMapProjℂ_one [DecidableEq ι] (n : ℕ) (k : Fin (2 ^ n)) :
    matrixMapProjℂ n k (1 : Matrix ι ι (Multicomplex ℝ (n + 1))) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `matrixMapProjℂ` preserves matrix multiplication. -/
@[simp]
lemma matrixMapProjℂ_mul {μ : Type*} [Fintype κ] (n : ℕ) (k : Fin (2 ^ n))
    (A : Matrix ι κ (Multicomplex ℝ (n + 1))) (B : Matrix κ μ (Multicomplex ℝ (n + 1))) :
    matrixMapProjℂ n k (A * B) = matrixMapProjℂ n k A * matrixMapProjℂ n k B := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- `matrixMapProjℂ` commutes with conjugate transpose. -/
@[simp]
lemma matrixMapProjℂ_conjTranspose (n : ℕ) (k : Fin (2 ^ n))
    (A : Matrix ι κ (Multicomplex ℝ (n + 1))) :
    matrixMapProjℂ n k Aᴴ = (matrixMapProjℂ n k A)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- `matrixMapProjℂ` preserves determinants. -/
theorem matrixMapProjℂ_det [Fintype ι] [DecidableEq ι] (n : ℕ) (k : Fin (2 ^ n))
    (M : Matrix ι ι (Multicomplex ℝ (n + 1))) :
    (matrixMapProjℂ n k M).det = projℂ n k M.det := by
  simpa [matrixMapProjℂ] using ((projℂ n k).toRingHom.map_det M).symm

/-- Two matrices over `Multicomplex ℝ (n + 1)` are equal iff all their `projℂ` images agree. -/
theorem matrix_ext_iff_forall_projℂ (n : ℕ)
    (A B : Matrix ι κ (Multicomplex ℝ (n + 1))) :
    A = B ↔ ∀ k : Fin (2 ^ n), matrixMapProjℂ n k A = matrixMapProjℂ n k B := by
  constructor
  · intro h k; rw [h]
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    apply (canonComplexEquiv n).injective
    funext k
    have hk := congrFun (congrFun (h k) i) j
    simpa [matrixMapProjℂ, projℂ_apply] using hk

/-- A square matrix over `Multicomplex ℝ (n + 1)` is a unit iff every `projℂ n k` projection is
a unit in `Matrix ι ι ℂ`. -/
theorem isUnit_matrix_iff_forall_projℂ [Fintype ι] [DecidableEq ι] (n : ℕ)
    (M : Matrix ι ι (Multicomplex ℝ (n + 1))) :
    IsUnit M ↔ ∀ k : Fin (2 ^ n), IsUnit (matrixMapProjℂ n k M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_forall_projℂ_ne_zero]
  refine forall_congr' fun k ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, matrixMapProjℂ_det, isUnit_iff_ne_zero]

/-- For an invertible matrix `M` over `Multicomplex ℝ (n + 1)`, `matrixMapProjℂ` commutes with
matrix inversion. -/
theorem matrixMapProjℂ_inv [Fintype ι] [DecidableEq ι] (n : ℕ) (k : Fin (2 ^ n))
    {M : Matrix ι ι (Multicomplex ℝ (n + 1))} (hM : IsUnit M) :
    matrixMapProjℂ n k M⁻¹ = (matrixMapProjℂ n k M)⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hmk : IsUnit (matrixMapProjℂ n k M) := (isUnit_matrix_iff_forall_projℂ n M).mp hM k
  have hdetk : IsUnit (matrixMapProjℂ n k M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hmk
  have h1 : matrixMapProjℂ n k M * matrixMapProjℂ n k M⁻¹ = 1 := by
    rw [← matrixMapProjℂ_mul, hmul, matrixMapProjℂ_one]
  calc
    matrixMapProjℂ n k M⁻¹ = 1 * matrixMapProjℂ n k M⁻¹ := (Matrix.one_mul _).symm
    _ = ((matrixMapProjℂ n k M)⁻¹ * matrixMapProjℂ n k M) * matrixMapProjℂ n k M⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hdetk]
    _ = (matrixMapProjℂ n k M)⁻¹ * (matrixMapProjℂ n k M * matrixMapProjℂ n k M⁻¹) :=
      Matrix.mul_assoc _ _ _
    _ = (matrixMapProjℂ n k M)⁻¹ := by rw [h1, Matrix.mul_one]

/-- If every `projℂ n k` projection of `M` is Hermitian positive definite over `ℂ`, then `M` is
a unit in `Matrix ι ι (Multicomplex ℝ (n + 1))`. -/
theorem isUnit_matrix_of_forall_posDef_projℂ [Fintype ι] [DecidableEq ι] (n : ℕ)
    {M : Matrix ι ι (Multicomplex ℝ (n + 1))}
    (hpd : ∀ k : Fin (2 ^ n), (matrixMapProjℂ n k M).PosDef) :
    IsUnit M := by
  rw [isUnit_matrix_iff_forall_projℂ]
  intro k
  exact (hpd k).isUnit

end MatrixSplitting

section Witness

private lemma projℂ_bicomplex_unit0 (k : Fin 2) :
    projℂ 1 k (unit ℝ 2 0) = Complex.I := by
  rw [← complexToMulticomplex_I 1, projℂ_complexToMulticomplex]

private lemma canonIdem_one_zero_eq_stdGamma :
    canonIdem ℝ 1 0 = stdGamma ℝ 0 := by
  have h := canonIdem_succ_inl (R := ℝ) 0 0
  rw [finTwoPowEquiv_inl_zero, canonIdem_zero, map_one, one_mul] at h
  exact h

private lemma projℂ_bicomplex_unit1_zero :
    projℂ 1 0 (unit ℝ 2 1) = -Complex.I := by
  have h1 : projℂ 1 0 (stdGamma ℝ 0) = 1 := by
    rw [← canonIdem_one_zero_eq_stdGamma, projℂ_canonIdem]; simp
  have hdef : stdGamma ℝ 0 = (2 : ℝ)⁻¹ • (1 + unit ℝ 2 0 * unit ℝ 2 1) := by
    rw [stdGamma_def, invOf_eq_inv]; rfl
  rw [hdef, projℂ_real_smul, map_add, map_one, map_mul, projℂ_bicomplex_unit0,
    Complex.real_smul] at h1
  have hprod : Complex.I * projℂ 1 0 (unit ℝ 2 1) = 1 := by
    have h2 : (2 : ℂ) * ((↑(2 : ℝ)⁻¹ : ℂ) * (1 + Complex.I * projℂ 1 0 (unit ℝ 2 1))) = 2 * 1 :=
      congrArg (2 * ·) h1
    have hinv : (2 : ℂ) * (↑(2 : ℝ)⁻¹ : ℂ) = 1 := by norm_num
    rw [← mul_assoc, hinv, one_mul] at h2
    linear_combination h2
  have hmul := congrArg (-Complex.I * ·) hprod
  simpa [← mul_assoc] using hmul

private lemma projℂ_bicomplex_unit1_one :
    projℂ 1 1 (unit ℝ 2 1) = Complex.I := by
  have h0 : projℂ 1 1 (stdGamma ℝ 0) = 0 := by
    rw [← canonIdem_one_zero_eq_stdGamma, projℂ_canonIdem]; simp
  have hdef : stdGamma ℝ 0 = (2 : ℝ)⁻¹ • (1 + unit ℝ 2 0 * unit ℝ 2 1) := by
    rw [stdGamma_def, invOf_eq_inv]; rfl
  rw [hdef, projℂ_real_smul, map_add, map_one, map_mul, projℂ_bicomplex_unit0,
    Complex.real_smul] at h0
  have hprod : Complex.I * projℂ 1 1 (unit ℝ 2 1) = -1 := by
    have h2 : (2 : ℂ) * ((↑(2 : ℝ)⁻¹ : ℂ) * (1 + Complex.I * projℂ 1 1 (unit ℝ 2 1))) = 2 * 0 :=
      congrArg (2 * ·) h0
    have hinv : (2 : ℂ) * (↑(2 : ℝ)⁻¹ : ℂ) = 1 := by norm_num
    rw [← mul_assoc, hinv, one_mul] at h2
    linear_combination h2
  have hmul := congrArg (-Complex.I * ·) hprod
  simpa [← mul_assoc] using hmul

/-- Concrete non-degenerate bicomplex witness verifying the star-ring involution, Parseval
identity, and matrix-unit splitting in `Multicomplex ℝ 2`. -/
theorem bicomplex_star_euclidean_witness :
    let e₀ : Multicomplex ℝ 2 := unit ℝ 2 0
    let e₁ : Multicomplex ℝ 2 := unit ℝ 2 1
    let x : Multicomplex ℝ 2 := 1 + (2 : ℝ) • e₀ + (3 : ℝ) • e₁
    star x = 1 - (2 : ℝ) • e₀ - (3 : ℝ) • e₁ ∧
      ‖x‖ ^ 2 = 14 ∧
      IsUnit (Matrix.of ![![x, 0], ![0, star x]]) := by
  intro e₀ e₁ x
  have hstar : star x = 1 - (2 : ℝ) • e₀ - (3 : ℝ) • e₁ := by
    simp only [x, e₀, e₁, star_add, star_one, star_smul, star_trivial, star_unit]
    module
  have hp0 : projℂ 1 0 x = Complex.mk 1 (-1) := by
    simp only [x, e₀, e₁, map_add, map_one, projℂ_real_smul,
      projℂ_bicomplex_unit0, projℂ_bicomplex_unit1_zero]
    apply Complex.ext
    · simp
    · simp; norm_num
  have hp1 : projℂ 1 1 x = Complex.mk 1 5 := by
    simp only [x, e₀, e₁, map_add, map_one, projℂ_real_smul,
      projℂ_bicomplex_unit0, projℂ_bicomplex_unit1_one]
    apply Complex.ext
    · simp
    · simp; norm_num
  have hnorm : ‖x‖ ^ 2 = 14 := by
    rw [norm_sq_eq_inv_two_pow_sum_projℂ]
    change (2 : ℝ)⁻¹ ^ 1 * ∑ k : Fin 2, ‖projℂ 1 k x‖ ^ 2 = 14
    rw [Fin.sum_univ_two, hp0, hp1]
    simp only [Complex.sq_norm, Complex.normSq_mk]
    norm_num
  have hunit : IsUnit (Matrix.of ![![x, 0], ![0, star x]]) := by
    rw [isUnit_matrix_iff_forall_projℂ]
    intro k
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [matrixMapProjℂ_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, mul_zero, sub_zero, projℂ_star]
    have hne : projℂ 1 k x ≠ 0 := by
      fin_cases k
      · change projℂ 1 0 x ≠ 0
        rw [hp0]
        intro h0
        have := congrArg Complex.re h0
        norm_num at this
      · change projℂ 1 1 x ≠ 0
        rw [hp1]
        intro h0
        have := congrArg Complex.re h0
        norm_num at this
    exact mul_ne_zero hne (star_ne_zero.mpr hne)
  exact ⟨hstar, hnorm, hunit⟩

end Witness

end Multicomplex
