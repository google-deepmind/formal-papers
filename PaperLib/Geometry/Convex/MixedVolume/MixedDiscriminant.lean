module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Mixed Discriminants of Matrices and Endomorphisms

This module develops the theory of **mixed discriminants** for real `m × m` matrices and for
endomorphisms of finite-dimensional real vector spaces and inner product spaces, together with
the zonal block-matrix identities used in the zonal transform and ellipsoid regularization of
mixed volumes.

For an `m`-tuple `A : Fin m → Matrix (Fin m) (Fin m) ℝ`, the mixed discriminant is defined by
the polarization formula
$$D(A_1, \dots, A_m) = \frac{1}{m!} \sum_{I \subseteq \{1, \dots, m\}} (-1)^{m - |I|}
  \det\left(\sum_{i \in I} A_i\right).$$

## Main declarations

- `Matrix.mixedDiscriminant`: mixed discriminant of an `m`-tuple of real `m × m` matrices.
- `Matrix.mixedDiscriminant_eq_sum_perm`: Leibniz-formula expansion over pairs of permutations.
- `Matrix.det_sum_smul_eq_sum_mixedDiscriminant`: multinomial determinant expansion
  `det (∑ r, t r • A r) = ∑ j, mixedDiscriminant (A ∘ j) * ∏ i, t (j i)`.
- `Matrix.mixedDiscriminant_comp_perm`: permutation symmetry in the matrix tuple.
- `Matrix.mixedDiscriminant_update_linear`: multilinearity in each matrix argument.
- `Matrix.mixedDiscriminant_conj`, `Matrix.mixedDiscriminant_orthogonal_conj`: similarity and
  orthogonal conjugation invariance.
- `Matrix.mixedDiscriminant_update_one`: trace specialization `(1 / m) * A.trace`.
- `Matrix.mixedDiscriminant_nonneg_of_posSemidef`, `Matrix.mixedDiscriminant_pos_of_posDef`:
  nonnegativity for positive semidefinite tuples and strict positivity for positive definite tuples.
- `Matrix.zonalFMat`, `Matrix.zonalGMat0`, `Matrix.zonalGMat`, `Matrix.zonalPMat`,
  `Matrix.zonalDMat`, `Matrix.zonalEllipsoidDMat`, `Matrix.zonalTuple`,
  `Matrix.zonalTupleWithSingle`: zonal diagonal matrices and tuple constructors.
- `Matrix.mixedDiscriminant_zonalTuple_eq`: exact zonal block-matrix mixed discriminant identity.
- `Matrix.mixedDiscriminant_zonalTuple_ellipsoid`: ellipsoid regularization decomposition.
- `LinearMap.mixedDiscriminant`: coordinate-free mixed discriminant of endomorphisms on a
  finite-dimensional real vector space.
- `LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant`: basis invariance of the
  endomorphism mixed discriminant.
- `LinearMap.mixedDiscriminant_nonneg_of_isPositive`,
  `LinearMap.mixedDiscriminant_pos_of_isSymmetric_pos`: positivity on inner product spaces.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace

namespace Matrix

/-! ### Definition and Leibniz representation -/

/-- The mixed discriminant of an `m`-tuple of real `m × m` matrices, defined via the polarization
formula `(1 / m!) * ∑ I, (-1)^(m - |I|) * det (∑ i ∈ I, A i)`. -/
def mixedDiscriminant {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (1 / (m.factorial : ℝ)) *
    ∑ I : Finset (Fin m), (-1 : ℝ) ^ (m - I.card) * (∑ i ∈ I, A i).det

theorem mixedDiscriminant_def {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant A =
      (1 / (m.factorial : ℝ)) *
        ∑ I : Finset (Fin m), (-1 : ℝ) ^ (m - I.card) * (∑ i ∈ I, A i).det :=
  rfl

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hneg :
          ∑ t ∈ s.powerset, (-1 : ℝ) ^ (insert a t).card =
            -(∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp ht h)), pow_succ]
        ring
      rw [hneg, add_neg_cancel,
        ite_eq_right_iff.mpr (fun h ↦ ((Finset.insert_nonempty a s).ne_empty h).elim)]
    · intro x hx y hy hxy
      have hx' : a ∉ x := fun h ↦ ha (Finset.mem_powerset.mp hx h)
      have hy' : a ∉ y := fun h ↦ ha (Finset.mem_powerset.mp hy h)
      simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using congrArg (·.erase a) hxy
    · rw [Finset.disjoint_left]
      intro t ht ht'
      rcases Finset.mem_image.mp ht' with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

private lemma sum_filter_subset_neg_one_pow_sub {m : ℕ} (S : Finset (Fin m)) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ S ⊆ I),
        (-1 : ℝ) ^ (m - I.card) =
      if S = Finset.univ then 1 else 0 := by
  have hbij :
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ S ⊆ I),
          (-1 : ℝ) ^ (m - I.card) =
        ∑ J ∈ Sᶜ.powerset, (-1 : ℝ) ^ J.card := by
    refine Finset.sum_bij (fun I _ ↦ Iᶜ) ?_ (fun _ _ _ _ h ↦ compl_injective h) ?_ ?_
    · intro I hI
      rw [Finset.mem_powerset, Finset.compl_subset_compl]
      exact (Finset.mem_filter.mp hI).2
    · intro J hJ
      refine ⟨Jᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, compl_compl J⟩
      simpa [compl_compl] using Finset.compl_subset_compl.mpr (Finset.mem_powerset.mp hJ)
    · intro I _
      simpa [Fintype.card_fin] using congrArg ((-1 : ℝ) ^ ·) (Finset.card_compl I).symm
  rw [hbij, sum_powerset_neg_one_pow_card]
  by_cases hS : S = Finset.univ
  · simp [hS]
  · simp [hS, show Sᶜ ≠ ∅ from fun h ↦ hS (by simpa using congrArg compl h)]

/-- Leibniz-formula representation of the mixed discriminant as a normalized double sum over
permutations. -/
theorem mixedDiscriminant_eq_sum_perm {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant A =
      (1 / (m.factorial : ℝ)) *
        ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (τ i) (σ i) i := by
  rw [mixedDiscriminant_def]
  congr 1
  have hdet : ∀ I : Finset (Fin m),
      (∑ i ∈ I, A i).det =
        ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ f ∈ (Finset.univ : Finset (Fin m → Fin m)).filter (fun f ↦ ∀ i, f i ∈ I),
              ∏ i : Fin m, A (f i) (σ i) i := by
    intro I
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    have hprod_eq :
        ∏ i : Fin m, (∑ r ∈ I, A r) (σ i) i =
          ∏ i : Fin m, ∑ r : {r : Fin m // r ∈ I}, A r.val (σ i) i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Matrix.sum_apply, ← Finset.sum_coe_sort I]
    rw [hprod_eq, Fintype.prod_sum]
    refine Finset.sum_bij (fun x _ i ↦ (x i).val)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (x i).property⟩)
      (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
      (fun f hf ↦ ⟨fun i ↦ ⟨f i, (Finset.mem_filter.mp hf).2 i⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  calc
    ∑ I : Finset (Fin m), (-1 : ℝ) ^ (m - I.card) * (∑ i ∈ I, A i).det
        = ∑ I : Finset (Fin m), ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℝ) *
              ∑ f ∈ (Finset.univ : Finset (Fin m → Fin m)).filter (fun f ↦ ∀ i, f i ∈ I),
                (-1 : ℝ) ^ (m - I.card) * ∏ i : Fin m, A (f i) (σ i) i := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [hdet I, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ ↦ by ring
    _ = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∑ I : Finset (Fin m),
            ∑ f ∈ (Finset.univ : Finset (Fin m → Fin m)).filter (fun f ↦ ∀ i, f i ∈ I),
              (-1 : ℝ) ^ (m - I.card) * ∏ i : Fin m, A (f i) (σ i) i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, A (τ i) (σ i) i := by
          refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
          have hcomm :
              ∑ I : Finset (Fin m),
                  ∑ f ∈ (Finset.univ : Finset (Fin m → Fin m)).filter (fun f ↦ ∀ i, f i ∈ I),
                    (-1 : ℝ) ^ (m - I.card) * ∏ i : Fin m, A (f i) (σ i) i =
                ∑ f : Fin m → Fin m,
                  (∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter
                      (fun I ↦ Finset.univ.image f ⊆ I), (-1 : ℝ) ^ (m - I.card)) *
                    ∏ i : Fin m, A (f i) (σ i) i := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            have hiff : (∀ i : Fin m, f i ∈ I) ↔ Finset.univ.image f ⊆ I := by
              simp [Finset.image_subset_iff]
            simp only [hiff, ite_mul, zero_mul]
          rw [hcomm]
          simp_rw [sum_filter_subset_neg_one_pow_sub]
          have hbij :
              ∑ f : Fin m → Fin m,
                  (if Finset.univ.image f = Finset.univ then (1 : ℝ) else 0) *
                    ∏ i : Fin m, A (f i) (σ i) i =
                ∑ f ∈ (Finset.univ : Finset (Fin m → Fin m)).filter Function.Bijective,
                  ∏ i : Fin m, A (f i) (σ i) i := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            have hiff : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
              rw [Fintype.bijective_iff_surjective_and_card]
              refine ⟨fun h ↦ ⟨fun y ↦ ?_, rfl⟩, fun ⟨hs, _⟩ ↦ by ext y; simpa using hs y⟩
              rcases Finset.mem_image.mp (h.symm ▸ Finset.mem_univ y) with ⟨x, _, rfl⟩
              exact ⟨x, rfl⟩
            simp only [hiff, ite_mul, one_mul, zero_mul]
          rw [hbij]
          refine Finset.sum_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ funext fun i ↦ congrArg (fun e : Equiv.Perm _ ↦ e i) h)
            (fun τ _ ↦ ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩,
              by ext i; rfl⟩)
            (fun _ _ ↦ rfl)
    _ = ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (τ i) (σ i) i := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-! ### Multinomial expansion, symmetry, and multilinearity -/

/-- Multinomial determinant expansion in terms of mixed discriminants:
`det (∑ r, t r • A r) = ∑ j, mixedDiscriminant (A ∘ j) * ∏ i, t (j i)`. -/
theorem det_sum_smul_eq_sum_mixedDiscriminant {m k : ℕ} (t : Fin k → ℝ)
    (A : Fin k → Matrix (Fin m) (Fin m) ℝ) :
    (∑ r : Fin k, t r • A r).det =
      ∑ j : Fin m → Fin k, mixedDiscriminant (A ∘ j) * ∏ i : Fin m, t (j i) := by
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  apply mul_left_cancel₀ hm_ne
  have hdet :
      (∑ r : Fin k, t r • A r).det =
        ∑ j : Fin m → Fin k,
          (∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (j i) (σ i) i) *
            ∏ i : Fin m, t (j i) := by
    rw [Matrix.det_apply]
    have hstep :
        ∑ σ : Equiv.Perm (Fin m),
            Equiv.Perm.sign σ • ∏ i : Fin m, (∑ r : Fin k, t r • A r) (σ i) i =
          ∑ σ : Equiv.Perm (Fin m), ∑ j : Fin m → Fin k,
            ((Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (j i) (σ i) i) *
              ∏ i : Fin m, t (j i) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      have hprod :
          ∏ i : Fin m, (∑ r : Fin k, t r • A r) (σ i) i =
            ∏ i : Fin m, ∑ r : Fin k, t r * A r (σ i) i :=
        Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.sum_apply]
      rw [hprod, Fintype.prod_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.prod_mul_distrib]; ring
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  have havg :
      (m.factorial : ℝ) * (∑ r : Fin k, t r • A r).det =
        ∑ τ : Equiv.Perm (Fin m), ∑ j : Fin m → Fin k,
          (∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (j (τ i)) (σ i) i) *
            ∏ i : Fin m, t (j i) := by
    have hconst : (m.factorial : ℝ) * (∑ r : Fin k, t r • A r).det =
        ∑ _τ : Equiv.Perm (Fin m), (∑ r : Fin k, t r • A r).det := by simp [Fintype.card_perm]
    rw [hconst]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hdet]
    let e : (Fin m → Fin k) ≃ (Fin m → Fin k) :=
      { toFun := (· ∘ τ), invFun := (· ∘ τ.symm),
        left_inv := fun j ↦ by ext i; simp, right_inv := fun j ↦ by ext i; simp }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (j (τ i)) (σ i) i) * ∏ i : Fin m, t (j (τ i)) = _
    rw [Equiv.prod_comp τ (fun i ↦ t (j i))]
  rw [havg, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, mixedDiscriminant_eq_sum_perm]
  field_simp [hm_ne]
  exact mul_comm _ _

/-- The mixed discriminant of a constant matrix tuple equals its determinant. -/
@[simp]
theorem mixedDiscriminant_const {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (fun _ ↦ A) = A.det := by
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [mixedDiscriminant_eq_sum_perm]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul, Matrix.det_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]

/-- The mixed discriminant of the identity tuple is `1`. -/
theorem mixedDiscriminant_one {m : ℕ} :
    mixedDiscriminant (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
  rw [mixedDiscriminant_const, Matrix.det_one]

/-- The mixed discriminant is symmetric under permutations of the matrix tuple. -/
theorem mixedDiscriminant_comp_perm {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) :
    mixedDiscriminant (A ∘ σ) = mixedDiscriminant A := by
  rw [mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ ↦ ∑ ρ : Equiv.Perm (Fin m), (Equiv.Perm.sign ρ : ℝ) * ∏ i : Fin m, A (τ i) (ρ i) i)

private lemma prod_update_erase {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (M : Matrix (Fin m) (Fin m) ℝ) (τ σ : Equiv.Perm (Fin m)) :
    ∏ k : Fin m, (Function.update A i M (τ k)) (σ k) k =
      M (σ (τ.symm i)) (τ.symm i) *
        ∏ k ∈ Finset.univ.erase (τ.symm i), A (τ k) (σ k) k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (τ.symm i)),
    τ.apply_symm_apply, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hne : τ k ≠ i := fun h ↦
    (Finset.ne_of_mem_erase hk) (τ.injective (h.trans (τ.apply_symm_apply i).symm))
  simp [Function.update_of_ne hne]

/-- Additivity of the mixed discriminant in a single matrix argument. -/
theorem mixedDiscriminant_update_add {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (B C : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (Function.update A i (B + C)) =
      mixedDiscriminant (Function.update A i B) + mixedDiscriminant (Function.update A i C) := by
  rw [mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [prod_update_erase, prod_update_erase, prod_update_erase, Matrix.add_apply]; ring

/-- Homogeneity of the mixed discriminant in a single matrix argument. -/
theorem mixedDiscriminant_update_smul {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (c : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (Function.update A i (c • B)) =
      c * mixedDiscriminant (Function.update A i B) := by
  rw [mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm,
    ← mul_assoc, mul_comm c (1 / (m.factorial : ℝ)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [prod_update_erase, prod_update_erase, Matrix.smul_apply, smul_eq_mul]; ring

/-- Multilinearity of the mixed discriminant in a single matrix argument. -/
theorem mixedDiscriminant_update_linear {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (c d : ℝ) (B C : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (Function.update A i (c • B + d • C)) =
      c * mixedDiscriminant (Function.update A i B) +
        d * mixedDiscriminant (Function.update A i C) := by
  rw [mixedDiscriminant_update_add, mixedDiscriminant_update_smul, mixedDiscriminant_update_smul]

/-- Replacing any argument of `mixedDiscriminant` by `0` yields `0`. -/
@[simp]
theorem mixedDiscriminant_update_zero {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    mixedDiscriminant (Function.update A i 0) = 0 := by
  simpa using mixedDiscriminant_update_smul A i 0 (0 : Matrix (Fin m) (Fin m) ℝ)

/-- Finite-sum multilinearity of the mixed discriminant in a single matrix argument. -/
theorem mixedDiscriminant_update_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (A : Fin m → Matrix (Fin m) (Fin m) ℝ) (i : Fin m)
    (B : ι → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (Function.update A i (∑ j ∈ s, B j)) =
      ∑ j ∈ s, mixedDiscriminant (Function.update A i (B j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mixedDiscriminant_update_add, ih]

/-! ### Similarity, congruence, transpose, and trace identities -/

/-- Multiplying every matrix in the tuple on the left by `P` and on the right by `Q` scales the
mixed discriminant by `P.det * Q.det`. -/
theorem mixedDiscriminant_mul_left_right {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (P Q : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (fun i ↦ P * A i * Q) = P.det * Q.det * mixedDiscriminant A := by
  rw [mixedDiscriminant_def, mixedDiscriminant_def]
  have hsum :
      ∑ I : Finset (Fin m), (-1 : ℝ) ^ (m - I.card) * (∑ i ∈ I, P * A i * Q).det =
        P.det * Q.det *
          ∑ I : Finset (Fin m), (-1 : ℝ) ^ (m - I.card) * (∑ i ∈ I, A i).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hI : ∑ i ∈ I, P * A i * Q = P * (∑ i ∈ I, A i) * Q := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [hI, Matrix.det_mul, Matrix.det_mul]; ring
  rw [hsum]; ring

/-- Similarity invariance of the mixed discriminant under conjugation by an invertible matrix. -/
theorem mixedDiscriminant_conj {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : IsUnit P.det) :
    mixedDiscriminant (fun i ↦ P * A i * P⁻¹) = mixedDiscriminant A := by
  rw [mixedDiscriminant_mul_left_right, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    mul_inv_cancel₀ hP.ne_zero, one_mul]

/-- Orthogonal conjugation invariance of the mixed discriminant. -/
theorem mixedDiscriminant_orthogonal_conj {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    mixedDiscriminant (fun i ↦ P * A i * Pᵀ) = mixedDiscriminant A := by
  have hPP : P * Pᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.2
  rw [mixedDiscriminant_mul_left_right, ← Matrix.det_mul, hPP, Matrix.det_one, one_mul]

/-- Transpose invariance of the mixed discriminant. -/
theorem mixedDiscriminant_transpose {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (fun i ↦ (A i)ᵀ) = mixedDiscriminant A := by
  rw [mixedDiscriminant_def, mixedDiscriminant_def]
  congr 1
  exact Finset.sum_congr rfl fun I _ ↦ by rw [← Matrix.transpose_sum, Matrix.det_transpose]

/-- Simultaneously permuting rows and columns of every matrix leaves the mixed discriminant
unchanged. -/
theorem mixedDiscriminant_submatrix_equiv {m : ℕ} (A : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (e : Equiv.Perm (Fin m)) :
    mixedDiscriminant (fun i ↦ (A i).submatrix e e) = mixedDiscriminant A := by
  rw [mixedDiscriminant_def, mixedDiscriminant_def]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsub : ∑ i ∈ I, (A i).submatrix e e = (∑ i ∈ I, A i).submatrix e e := by
    ext r c; simp [Matrix.sum_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- The mixed discriminant of diagonal matrices equals the normalized permanent of their diagonal
entries. -/
theorem mixedDiscriminant_diagonal {m : ℕ} (d : Fin m → Fin m → ℝ) :
    mixedDiscriminant (fun i ↦ Matrix.diagonal (d i)) =
      (1 / (m.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, d (τ i) i := by
  rw [mixedDiscriminant_eq_sum_perm]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ _ hσ
    have hex : ∃ i : Fin m, σ i ≠ i := by by_contra h; push Not at h; exact hσ (Equiv.ext h)
    rcases hex with ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.diagonal_apply_ne _ hi]), mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Inserting a matrix `A` into a single slot of the all-identity tuple yields
`(1 / m) * A.trace`. -/
theorem mixedDiscriminant_update_one {m : ℕ} (i : Fin m) (A : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (Function.update (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) i A) =
      (1 / (m : ℝ)) * A.trace := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [mixedDiscriminant_eq_sum_perm]
  have hinner : ∀ τ : Equiv.Perm (Fin m),
      ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin m,
              (Function.update (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) i A (τ k)) (σ k) k =
        A (τ.symm i) (τ.symm i) := by
    intro τ
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · rw [map_one, Units.val_one, Int.cast_one, one_mul, prod_update_erase,
        Finset.prod_eq_one (fun k _ ↦ by rw [Equiv.Perm.one_apply, Matrix.one_apply_eq]),
        mul_one, Equiv.Perm.one_apply]
    · intro σ _ hσ
      have hex : ∃ k : Fin m, k ≠ τ.symm i ∧ σ k ≠ k := by
        by_contra h; push Not at h
        refine hσ (Equiv.ext fun k ↦ ?_)
        by_cases hk : k = τ.symm i
        · subst hk; by_contra hne; exact hne (σ.injective (h (σ (τ.symm i)) hne))
        · exact h k hk
      rcases hex with ⟨k, hkj, hσk⟩
      have hτk : τ k ≠ i := fun h ↦ hkj (τ.injective (h.trans (τ.apply_symm_apply i).symm))
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (by simp [Function.update_of_ne hτk, Matrix.one_apply_ne hσk]), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  have hinv :
      ∑ τ : Equiv.Perm (Fin m), A (τ.symm i) (τ.symm i) =
        ∑ τ : Equiv.Perm (Fin m), A (τ i) (τ i) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun τ ↦ A (τ i) (τ i))
  rw [hinv]
  have hindep : ∀ k : Fin m,
      ∑ τ : Equiv.Perm (Fin m), A (τ k) (τ k) = ∑ τ : Equiv.Perm (Fin m), A (τ i) (τ i) :=
    fun k ↦ by simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap k i)) (fun τ ↦ A (τ i) (τ i))
  have hmul :
      (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), A (τ i) (τ i) = (m.factorial : ℝ) * A.trace := by
    calc
      (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), A (τ i) (τ i)
          = ∑ _k : Fin m, ∑ τ : Equiv.Perm (Fin m), A (τ i) (τ i) := by simp [Fintype.card_fin]
      _ = ∑ k : Fin m, ∑ τ : Equiv.Perm (Fin m), A (τ k) (τ k) :=
            Finset.sum_congr rfl fun k _ ↦ (hindep k).symm
      _ = ∑ τ : Equiv.Perm (Fin m), ∑ k : Fin m, A (τ k) (τ k) := Finset.sum_comm
      _ = ∑ _τ : Equiv.Perm (Fin m), A.trace :=
            Finset.sum_congr rfl fun τ _ ↦ by
              simpa [Matrix.trace, Matrix.diag] using Equiv.sum_comp τ (fun k ↦ A k k)
      _ = (m.factorial : ℝ) * A.trace := by simp [Fintype.card_perm]
  apply mul_left_cancel₀ hm_ne
  calc
    (m : ℝ) * ((1 / (m.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin m), A (τ i) (τ i))
        = (1 / (m.factorial : ℝ)) * ((m : ℝ) * ∑ τ : Equiv.Perm (Fin m), A (τ i) (τ i)) := by ring
    _ = (1 / (m.factorial : ℝ)) * ((m.factorial : ℝ) * A.trace) := by rw [hmul]
    _ = (m : ℝ) * ((1 / (m : ℝ)) * A.trace) := by field_simp [hm_fac_ne, hm_ne]

/-! ### Cofactor expansion and positivity for PSD / PD matrices -/

/-- Cofactor expansion of a mixed discriminant when the first matrix is the rank-one matrix
`Matrix.single 0 0 1`. -/
theorem mixedDiscriminant_update_single_zero {m : ℕ}
    (A : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    mixedDiscriminant (Function.update A 0 (Matrix.single 0 0 1)) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        mixedDiscriminant (fun i : Fin m ↦ (A i.succ).submatrix Fin.succ Fin.succ) := by
  rw [mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm]
  have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, ← mul_assoc, one_div_mul_one_div]
  congr 1
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [Equiv.Perm.decomposeFin.symm_sign]
      simp only [↓reduceIte, one_mul]
      congr 1
      rw [Fin.prod_univ_succ]
      simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
        Equiv.swap_self, Equiv.refl_apply, Function.update_self, Matrix.single_apply_same, one_mul]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.submatrix_apply]
    · intro p _ hp
      refine Finset.sum_eq_zero fun σ' _ ↦ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by
        simp [Equiv.Perm.decomposeFin_symm_apply_zero, Matrix.single_apply_of_row_ne (Ne.symm hp)]),
        mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro q _ hq
    refine Finset.sum_eq_zero fun τ' _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
    let k : Fin (m + 1) := (Equiv.Perm.decomposeFin.symm (q, τ')).symm 0
    have hk_ne : k ≠ 0 := fun h0 ↦ by
      have h0' := congrArg (Equiv.Perm.decomposeFin.symm (q, τ')) h0
      rw [Equiv.apply_symm_apply, Equiv.Perm.decomposeFin_symm_apply_zero] at h0'
      exact hq h0'.symm
    have hzero :
        ∏ i : Fin (m + 1),
            (Function.update A 0 (Matrix.single 0 0 1)
              (Equiv.Perm.decomposeFin.symm (q, τ') i)) (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [Equiv.apply_symm_apply, Function.update_self]
      exact Matrix.single_apply_of_col_ne _ _ (Ne.symm hk_ne) _
    rw [hzero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mixedDiscriminant_update_single {m : ℕ}
    (A : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) :
    mixedDiscriminant (Function.update A 0 (Matrix.single j j 1)) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        mixedDiscriminant
          (fun i : Fin m ↦
            (A i.succ).submatrix (Equiv.swap 0 j ∘ Fin.succ) (Equiv.swap 0 j ∘ Fin.succ)) := by
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  rw [← mixedDiscriminant_submatrix_equiv _ e]
  have hfun :
      (fun i ↦ (Function.update A 0 (Matrix.single j j 1) i).submatrix e e) =
        Function.update (fun i ↦ (A i).submatrix e e) 0 (Matrix.single 0 0 1) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [Function.update_self]
      have hsw : ∀ x : Fin (m + 1), j = Equiv.swap 0 j x ↔ x = 0 := fun x ↦
        ⟨fun h ↦ by simpa using congrArg (Equiv.swap 0 j) h.symm, fun h ↦ by simp [h]⟩
      ext r c; simp only [e, Matrix.single, Matrix.submatrix_apply, Matrix.of_apply, hsw]; grind
    · simp [Function.update_of_ne hi]
  rw [hfun, mixedDiscriminant_update_single_zero]; rfl

private lemma diagonal_eq_sum_single {m : ℕ} (d : Fin m → ℝ) :
    Matrix.diagonal d = ∑ j : Fin m, d j • Matrix.single j j (1 : ℝ) := by
  ext r c
  simp only [Matrix.diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hrc, ↓reduceIte]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    by_cases hj : j = r
    · subst hj; simp [hrc]
    · simp [hj]

private lemma mixedDiscriminant_eq_sum_eigenvalues {m : ℕ}
    (A : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (h0 : (A 0).IsHermitian) :
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := h0.eigenvectorUnitary
    mixedDiscriminant A =
      ∑ j : Fin (m + 1),
        h0.eigenvalues j *
          ((1 / ((m + 1 : ℕ) : ℝ)) *
            mixedDiscriminant (fun i : Fin m ↦
              (Uᵀ * A i.succ * U).submatrix (Equiv.swap 0 j ∘ Fin.succ)
                (Equiv.swap 0 j ∘ Fin.succ))) := by
  intro U
  have hU_orth : Uᵀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    ⟨by simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self h0.eigenvectorUnitary,
     by simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self h0.eigenvectorUnitary⟩
  let B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i ↦ Uᵀ * A i * U
  have hB_eq : mixedDiscriminant B = mixedDiscriminant A := by
    simpa [B] using mixedDiscriminant_orthogonal_conj A hU_orth
  have hB0 : B 0 = Matrix.diagonal h0.eigenvalues := by
    simpa [B, U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      h0.conjStarAlgAut_star_eigenvectorUnitary
  rw [← hB_eq, ← Function.update_eq_self 0 B, hB0, diagonal_eq_sum_single,
    mixedDiscriminant_update_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mixedDiscriminant_update_smul, mixedDiscriminant_update_single]

/-- The mixed discriminant of positive semidefinite real matrices is nonnegative. -/
theorem mixedDiscriminant_nonneg_of_posSemidef {m : ℕ}
    {A : Fin m → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i, (A i).PosSemidef) :
    0 ≤ mixedDiscriminant A := by
  induction m with
  | zero =>
    have hconst : A = fun _ ↦ (1 : Matrix (Fin 0) (Fin 0) ℝ) := funext fun i ↦ i.elim0
    rw [hconst, mixedDiscriminant_one]; exact zero_le_one
  | succ m ih =>
    rw [mixedDiscriminant_eq_sum_eigenvalues A (hA 0).isHermitian]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hA 0).eigenvalues_nonneg j)
      (mul_nonneg (by positivity) (ih fun i ↦ ?_))
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (hA 0).isHermitian.eigenvectorUnitary
    have hB : (Uᵀ * A i.succ * U).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA i.succ).conjTranspose_mul_mul_same U
    exact hB.submatrix _

/-- The mixed discriminant of positive definite real matrices is strictly positive. -/
theorem mixedDiscriminant_pos_of_posDef {m : ℕ}
    {A : Fin m → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i, (A i).PosDef) :
    0 < mixedDiscriminant A := by
  induction m with
  | zero =>
    have hconst : A = fun _ ↦ (1 : Matrix (Fin 0) (Fin 0) ℝ) := funext fun i ↦ i.elim0
    rw [hconst, mixedDiscriminant_one]; exact zero_lt_one
  | succ m ih =>
    rw [mixedDiscriminant_eq_sum_eigenvalues A (hA 0).isHermitian]
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (hA 0).isHermitian.eigenvectorUnitary
    have hU_inj : Function.Injective U.mulVec :=
      Matrix.mulVec_injective_of_isUnit
        (Unitary.isUnit_coe (U := (hA 0).isHermitian.eigenvectorUnitary))
    refine Finset.sum_pos (fun j _ ↦ mul_pos ((hA 0).eigenvalues_pos j)
      (mul_pos (by positivity) (ih fun i ↦ ?_))) Finset.univ_nonempty
    have hB : (Uᵀ * A i.succ * U).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA i.succ).conjTranspose_mul_mul_same hU_inj
    exact hB.submatrix ((Equiv.swap (0 : Fin (m + 1)) j).injective.comp (Fin.succ_injective m))

/-! ### Zonal block-matrix mixed discriminant identities -/

/-- The diagonal matrix `diag(a + b, a, ..., a)` appearing in the zonal mixed discriminant
identity. -/
def zonalFMat (m : ℕ) (a b : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then a + b else a)

theorem zonalFMat_def (m : ℕ) (a b : ℝ) :
    zonalFMat m a b = Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then a + b else a) := rfl

@[simp]
theorem zonalFMat_apply (m : ℕ) (a b : ℝ) (i j : Fin m) :
    zonalFMat m a b i j = if i = j then (if i.val = 0 then a + b else a) else 0 := by
  simp [zonalFMat, Matrix.diagonal]

/-- The unscaled diagonal matrix `diag((k + 1) a + b, a, ..., a)` appearing in the zonal mixed
discriminant identity and ellipsoid regularization. -/
def zonalGMat0 (m k : ℕ) (a b : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then ((k : ℝ) + 1) * a + b else a)

theorem zonalGMat0_def (m k : ℕ) (a b : ℝ) :
    zonalGMat0 m k a b =
      Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then ((k : ℝ) + 1) * a + b else a) := rfl

@[simp]
theorem zonalGMat0_apply (m k : ℕ) (a b : ℝ) (i j : Fin m) :
    zonalGMat0 m k a b i j =
      if i = j then (if i.val = 0 then ((k : ℝ) + 1) * a + b else a) else 0 := by
  simp [zonalGMat0, Matrix.diagonal]

/-- The scaled diagonal matrix `r ^ k • diag((k + 1) a + b, a, ..., a)` appearing in the zonal
mixed discriminant identity. -/
def zonalGMat (m k : ℕ) (a b r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  r ^ k • zonalGMat0 m k a b

theorem zonalGMat_def (m k : ℕ) (a b r : ℝ) :
    zonalGMat m k a b r =
      r ^ k • Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then ((k : ℝ) + 1) * a + b else a) :=
  rfl

@[simp]
theorem zonalGMat_apply (m k : ℕ) (a b r : ℝ) (i j : Fin m) :
    zonalGMat m k a b r i j =
      r ^ k * if i = j then (if i.val = 0 then ((k : ℝ) + 1) * a + b else a) else 0 := by
  simp [zonalGMat]

/-- The orthogonal projection matrix `diag(0, 1, ..., 1)` onto the last `m - 1` coordinates. -/
def zonalPMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then (0 : ℝ) else 1)

theorem zonalPMat_def (m : ℕ) :
    zonalPMat m = Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then (0 : ℝ) else 1) := rfl

@[simp]
theorem zonalPMat_apply (m : ℕ) (i j : Fin m) :
    zonalPMat m i j = if i = j then (if i.val = 0 then (0 : ℝ) else 1) else 0 := by
  simp [zonalPMat, Matrix.diagonal]

/-- The scaled projection matrix `r⁻¹ • diag(0, 1, ..., 1)`. -/
def zonalDMat (m : ℕ) (r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  r⁻¹ • zonalPMat m

theorem zonalDMat_def (m : ℕ) (r : ℝ) :
    zonalDMat m r = r⁻¹ • Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then (0 : ℝ) else 1) :=
  rfl

@[simp]
theorem zonalDMat_apply (m : ℕ) (r : ℝ) (i j : Fin m) :
    zonalDMat m r i j = r⁻¹ * if i = j then (if i.val = 0 then (0 : ℝ) else 1) else 0 := by
  simp [zonalDMat]

/-- The regularized diagonal matrix `diag(ε² / ρ³, ρ⁻¹, ..., ρ⁻¹)` with `ρ = √(r² + ε²)`. -/
def zonalEllipsoidDMat (m : ℕ) (r ε : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let ρ := Real.sqrt (r ^ 2 + ε ^ 2)
  Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then ε ^ 2 / ρ ^ 3 else ρ⁻¹)

theorem zonalEllipsoidDMat_def (m : ℕ) (r ε : ℝ) :
    zonalEllipsoidDMat m r ε =
      let ρ := Real.sqrt (r ^ 2 + ε ^ 2)
      Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then ε ^ 2 / ρ ^ 3 else ρ⁻¹) := rfl

@[simp]
theorem zonalEllipsoidDMat_apply (m : ℕ) (r ε : ℝ) (i j : Fin m) :
    zonalEllipsoidDMat m r ε i j =
      if i = j then
        (if i.val = 0 then ε ^ 2 / Real.sqrt (r ^ 2 + ε ^ 2) ^ 3
          else (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹)
      else 0 := by
  simp [zonalEllipsoidDMat, Matrix.diagonal]

/-- The `m`-tuple placing `M₁` in slot `0`, `M₂` in slots `1, ..., k`, and `A` in slots
`k + 1, ..., m - 1`. -/
def zonalTuple (m k : ℕ) (M₁ M₂ A : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → Matrix (Fin m) (Fin m) ℝ :=
  fun i ↦ if i.val = 0 then M₁ else if i.val ≤ k then M₂ else A

theorem zonalTuple_def (m k : ℕ) (M₁ M₂ A : Matrix (Fin m) (Fin m) ℝ) :
    zonalTuple m k M₁ M₂ A =
      fun i ↦ if i.val = 0 then M₁ else if i.val ≤ k then M₂ else A := rfl

@[simp]
theorem zonalTuple_apply (m k : ℕ) (M₁ M₂ A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    zonalTuple m k M₁ M₂ A i = if i.val = 0 then M₁ else if i.val ≤ k then M₂ else A := rfl

/-- The `m`-tuple placing `M₁` in slot `0`, `M₂` in slot `1`, `M₃` in slots `2, ..., k`, and `A`
in slots `k + 1, ..., m - 1`. -/
def zonalTupleWithSingle (m k : ℕ) (M₁ M₂ M₃ A : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → Matrix (Fin m) (Fin m) ℝ :=
  fun i ↦ if i.val = 0 then M₁ else if i.val = 1 then M₂ else if i.val ≤ k then M₃ else A

theorem zonalTupleWithSingle_def (m k : ℕ) (M₁ M₂ M₃ A : Matrix (Fin m) (Fin m) ℝ) :
    zonalTupleWithSingle m k M₁ M₂ M₃ A =
      fun i ↦ if i.val = 0 then M₁ else if i.val = 1 then M₂ else if i.val ≤ k then M₃ else A :=
  rfl

@[simp]
theorem zonalTupleWithSingle_apply (m k : ℕ) (M₁ M₂ M₃ A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    zonalTupleWithSingle m k M₁ M₂ M₃ A i =
      if i.val = 0 then M₁ else if i.val = 1 then M₂ else if i.val ≤ k then M₃ else A := rfl

/-- If two distinct slots of a matrix tuple both hold the same rank-one matrix
`Matrix.single j j 1`, then the mixed discriminant vanishes. -/
theorem mixedDiscriminant_eq_zero_of_two_single {m : ℕ}
    {A : Fin m → Matrix (Fin m) (Fin m) ℝ} {i₁ i₂ j : Fin m}
    (hi : i₁ ≠ i₂) (h₁ : A i₁ = Matrix.single j j 1) (h₂ : A i₂ = Matrix.single j j 1) :
    mixedDiscriminant A = 0 := by
  rw [mixedDiscriminant_eq_sum_perm]
  suffices h : ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A (τ k) (σ k) k = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  have hcol : τ.symm i₁ ≠ j ∨ τ.symm i₂ ≠ j := by
    by_contra h; push Not at h; exact hi (τ.symm.injective (h.1.trans h.2.symm))
  have hprod : ∏ k : Fin m, A (τ k) (σ k) k = 0 := by
    rcases hcol with hk | hk
    · refine Finset.prod_eq_zero (Finset.mem_univ (τ.symm i₁)) ?_
      rw [τ.apply_symm_apply, h₁]; exact Matrix.single_apply_of_col_ne _ _ (Ne.symm hk) _
    · refine Finset.prod_eq_zero (Finset.mem_univ (τ.symm i₂)) ?_
      rw [τ.apply_symm_apply, h₂]; exact Matrix.single_apply_of_col_ne _ _ (Ne.symm hk) _
  rw [hprod, mul_zero]

private lemma diagonal_split_zero {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then x else y) =
      x • Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1 + y • zonalPMat m := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext hi; subst hi0; simp [Matrix.single]
    · simp [Matrix.single, hi, show ⟨0, hm⟩ ≠ i from fun h ↦ hi (congrArg Fin.val h.symm)]
  · simp [Matrix.single, hij, show ¬(⟨0, hm⟩ = i ∧ ⟨0, hm⟩ = j) from fun ⟨h1, h2⟩ ↦
      hij (h1.symm.trans h2)]

private lemma zonalTuple_update_zero {m k : ℕ} (hm : 1 ≤ m) (M₁ M₂ A : Matrix (Fin m) (Fin m) ℝ) :
    zonalTuple m k M₁ M₂ A = Function.update (zonalTuple m k 0 M₂ A) ⟨0, hm⟩ M₁ := by
  funext i; by_cases hi : i = ⟨0, hm⟩
  · subst hi; simp [zonalTuple]
  · simp [zonalTuple, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h), Function.update_of_ne hi]

private lemma zonalTupleWithSingle_update_zero {m k : ℕ} (hm : 1 ≤ m)
    (M₁ M₂ M₃ A : Matrix (Fin m) (Fin m) ℝ) :
    zonalTupleWithSingle m k M₁ M₂ M₃ A =
      Function.update (zonalTupleWithSingle m k 0 M₂ M₃ A) ⟨0, hm⟩ M₁ := by
  funext i; by_cases hi : i = ⟨0, hm⟩
  · subst hi; simp [zonalTupleWithSingle]
  · simp [zonalTupleWithSingle, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h),
      Function.update_of_ne hi]

private lemma mixedDiscriminant_ite_smul {m : ℕ} (S : Finset (Fin m)) (c : ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (M : Fin m → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (fun i ↦ if i ∈ S then c • B else M i) =
      c ^ S.card * mixedDiscriminant (fun i ↦ if i ∈ S then B else M i) := by
  induction S using Finset.induction_on generalizing M with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    have h1 : (fun i ↦ if i ∈ insert a s then c • B else M i) =
        Function.update (fun i ↦ if i ∈ s then c • B else M i) a (c • B) := by
      funext i; by_cases hi : i = a <;> simp [hi]
    have h2 : (fun i ↦ if i ∈ insert a s then B else M i) =
        Function.update (fun i ↦ if i ∈ s then B else M i) a B := by
      funext i; by_cases hi : i = a <;> simp [hi]
    rw [h1, h2, mixedDiscriminant_update_smul, mul_assoc]
    congr 1
    have h3 : Function.update (fun i ↦ if i ∈ s then c • B else M i) a B =
        fun i ↦ if i ∈ s then c • B else Function.update M a B i := by
      funext i; by_cases hi : i = a; · subst hi; simp [ha]
      · simp [Function.update_of_ne hi]
    have h4 : Function.update (fun i ↦ if i ∈ s then B else M i) a B =
        fun i ↦ if i ∈ s then B else Function.update M a B i := by
      funext i; by_cases hi : i = a; · subst hi; simp [ha]
      · simp [Function.update_of_ne hi]
    rw [h3, h4]; exact ih (Function.update M a B)

private lemma mixedDiscriminant_ite_add_single {m : ℕ} (S : Finset (Fin m))
    (c₁ c₂ : ℝ) (j : Fin m) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (M : Fin m → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (fun i ↦ if i ∈ S then c₁ • Matrix.single j j 1 + c₂ • B₂ else M i) =
      c₂ ^ S.card * mixedDiscriminant (fun i ↦ if i ∈ S then B₂ else M i) +
        ∑ a ∈ S, c₁ * c₂ ^ (S.card - 1) *
          mixedDiscriminant
            (Function.update (fun i ↦ if i ∈ S then B₂ else M i) a (Matrix.single j j 1)) := by
  induction S using Finset.induction_on generalizing M with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : (fun i ↦ if i ∈ insert a s then c₁ • Matrix.single j j 1 + c₂ • B₂ else M i) =
        Function.update (fun i ↦ if i ∈ s then c₁ • Matrix.single j j 1 + c₂ • B₂ else M i) a
          (c₁ • Matrix.single j j 1 + c₂ • B₂) := by
      funext i; by_cases hi : i = a <;> simp [hi]
    rw [hsplit, mixedDiscriminant_update_linear]
    have hupd_eq : ∀ X : Matrix (Fin m) (Fin m) ℝ,
        Function.update (fun i ↦ if i ∈ s then c₁ • Matrix.single j j 1 + c₂ • B₂ else M i) a X =
          fun i ↦ if i ∈ s then c₁ • Matrix.single j j 1 + c₂ • B₂
            else Function.update M a X i := by
      intro X; funext i; by_cases hi : i = a; · subst hi; simp [ha]
      · simp [Function.update_of_ne hi]
    rw [hupd_eq _, hupd_eq _,
      ih (Function.update M a (Matrix.single j j 1)), ih (Function.update M a B₂)]
    have hzero_sum :
        ∑ b ∈ s, c₁ * c₂ ^ (s.card - 1) *
            mixedDiscriminant (Function.update
              (fun i ↦ if i ∈ s then B₂ else Function.update M a (Matrix.single j j 1) i)
              b (Matrix.single j j 1)) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
      rw [mixedDiscriminant_eq_zero_of_two_single (i₁ := b) (i₂ := a) (j := j) hba (by simp)
        (by simp [Function.update_of_ne hba.symm, ha]), mul_zero]
    rw [hzero_sum, add_zero, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    have ha_term : (fun i ↦ if i ∈ s then B₂ else Function.update M a (Matrix.single j j 1) i) =
        Function.update (fun i ↦ if i ∈ insert a s then B₂ else M i) a (Matrix.single j j 1) := by
      funext i; by_cases hi : i = a; · subst hi; simp [ha]
      · simp [hi]
    have hB2_term : (fun i ↦ if i ∈ s then B₂ else Function.update M a B₂ i) =
        fun i ↦ if i ∈ insert a s then B₂ else M i := by
      funext i; by_cases hi : i = a; · subst hi; simp [ha]
      · simp [hi]
    have hc2 :
        c₂ * (c₂ ^ s.card * mixedDiscriminant (fun i ↦ if i ∈ insert a s then B₂ else M i)) =
          c₂ ^ (s.card + 1) * mixedDiscriminant (fun i ↦ if i ∈ insert a s then B₂ else M i) := by
      rw [← mul_assoc, ← pow_succ']
    rw [ha_term, hB2_term, mul_add, hc2, Finset.mul_sum]
    have hs_terms :
        ∑ b ∈ s, c₂ * (c₁ * c₂ ^ (s.card - 1) *
            mixedDiscriminant (Function.update (fun i ↦ if i ∈ insert a s then B₂ else M i) b
              (Matrix.single j j 1))) =
          ∑ b ∈ s, c₁ * c₂ ^ s.card *
            mixedDiscriminant (Function.update (fun i ↦ if i ∈ insert a s then B₂ else M i) b
              (Matrix.single j j 1)) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hpow : c₂ * c₂ ^ (s.card - 1) = c₂ ^ s.card := by
        rw [← pow_succ', Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨b, hb⟩)]
      rw [← mul_assoc, mul_left_comm c₂ c₁, hpow]
    rw [hs_terms]; simp only [Nat.add_sub_cancel]; ring

private lemma zonal_slot_set_card {m k : ℕ} (hk : k ≤ m - 1) :
    ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val ≠ 0 ∧ i.val ≤ k)).card = k := by
  let s := (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val ≠ 0 ∧ i.val ≤ k)
  have hcard : s.card = (Finset.Icc 1 k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨h0, hle⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hle⟩
    · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnk⟩
      refine ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.ne_of_gt hn1, hnk⟩, rfl⟩
  rw [hcard, Nat.card_Icc]; omega

private lemma zonalTuple_eq_ite {m k : ℕ} (M₁ M₂ A : Matrix (Fin m) (Fin m) ℝ) :
    zonalTuple m k M₁ M₂ A =
      fun i ↦
        if i ∈ (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val ≠ 0 ∧ i.val ≤ k)
        then M₂ else if i.val = 0 then M₁ else A := by
  funext i; by_cases h0 : i.val = 0 <;> by_cases hk : i.val ≤ k <;> simp [zonalTuple, h0, hk]

private lemma mixedDiscriminant_zonalTuple_update_single {m k : ℕ}
    (M₁ M₂ M₃ A : Matrix (Fin m) (Fin m) ℝ) {a : Fin m} (ha0 : a.val ≠ 0) (hak : a.val ≤ k) :
    mixedDiscriminant (Function.update (zonalTuple m k M₁ M₃ A) a M₂) =
      mixedDiscriminant (zonalTupleWithSingle m k M₁ M₂ M₃ A) := by
  have h1m : 1 < m := by omega
  have hk1 : 1 ≤ k := by omega
  let i1 : Fin m := ⟨1, h1m⟩
  have hperm :
      Function.update (zonalTuple m k M₁ M₃ A) a M₂ ∘ Equiv.swap a i1 =
        zonalTupleWithSingle m k M₁ M₂ M₃ A := by
    funext i; simp only [Function.comp_apply]
    by_cases hia : i = a
    · rw [hia, Equiv.swap_apply_left]
      by_cases h1 : a = i1
      · subst h1; simp [zonalTupleWithSingle, i1]
      · have ha1 : a.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        rw [Function.update_of_ne (Ne.symm h1)]
        simp [zonalTuple, zonalTupleWithSingle, ha0, ha1, hak, hk1, i1]
    · by_cases hi1 : i = i1
      · subst hi1; rw [Equiv.swap_apply_right, Function.update_self]
        simp [zonalTupleWithSingle, i1]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hi1, Function.update_of_ne hia]
        simp [zonalTuple, zonalTupleWithSingle, show i.val ≠ 1 from fun h ↦ hi1 (Fin.ext h)]
  rw [← mixedDiscriminant_comp_perm _ (Equiv.swap a i1), hperm]

private lemma mixedDiscriminant_zonalTuple_add_single {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m - 1)
    (c₁ c₂ : ℝ) (M₁ M₃ A : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (zonalTuple m k M₁ (c₁ • Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1 + c₂ • M₃) A) =
      c₂ ^ k * mixedDiscriminant (zonalTuple m k M₁ M₃ A) +
        (k : ℝ) * (c₁ * c₂ ^ (k - 1)) *
          mixedDiscriminant
            (zonalTupleWithSingle m k M₁ (Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1) M₃ A) := by
  let S : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val ≠ 0 ∧ i.val ≤ k)
  have hS_card : S.card = k := zonal_slot_set_card hk
  rw [zonalTuple_eq_ite,
    mixedDiscriminant_ite_add_single S c₁ c₂ ⟨0, hm⟩ M₃ (fun i ↦ if i.val = 0 then M₁ else A),
    hS_card, ← zonalTuple_eq_ite M₁ M₃ A]
  congr 1
  have hsum :
      ∑ a ∈ S, c₁ * c₂ ^ (k - 1) *
          mixedDiscriminant
            (Function.update (zonalTuple m k M₁ M₃ A) a (Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1)) =
        ∑ _a ∈ S, c₁ * c₂ ^ (k - 1) *
          mixedDiscriminant
            (zonalTupleWithSingle m k M₁ (Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1) M₃ A) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases (Finset.mem_filter.mp ha).2 with ⟨ha0, hak⟩
    rw [mixedDiscriminant_zonalTuple_update_single M₁ _ M₃ A ha0 hak]
  rw [hsum, Finset.sum_const, hS_card, nsmul_eq_mul]; ring

/-- Unscaled zonal block-matrix mixed discriminant identity (valid for all `a, b : ℝ` without
scaling parameter `r`). -/
theorem mixedDiscriminant_zonalTuple_base {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m - 1)
    (a b : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (zonalTuple m k (zonalFMat m a b) 1 A) =
      mixedDiscriminant (zonalTuple m k (zonalGMat0 m k a b) (zonalPMat m) A) := by
  let e0 : Matrix (Fin m) (Fin m) ℝ := Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) = (1 : ℝ) • e0 + (1 : ℝ) • zonalPMat m := by
    have hdiag : (1 : Matrix (Fin m) (Fin m) ℝ) =
        Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then (1 : ℝ) else 1) := by
      simp [Matrix.diagonal_one]
    rw [hdiag, diagonal_split_zero hm 1 1]
  rw [h1, mixedDiscriminant_zonalTuple_add_single hm hk 1 1 (zonalFMat m a b) (zonalPMat m) A]
  simp only [one_pow, one_mul, mul_one]
  rw [zonalTuple_update_zero hm (zonalFMat m a b),
    zonalTuple_update_zero hm (zonalGMat0 m k a b),
    zonalTupleWithSingle_update_zero hm (zonalFMat m a b),
    zonalFMat_def, zonalGMat0_def, diagonal_split_zero hm (a + b) a,
    diagonal_split_zero hm (((k : ℝ) + 1) * a + b) a,
    mixedDiscriminant_update_linear, mixedDiscriminant_update_linear,
    mixedDiscriminant_update_linear,
    ← zonalTuple_update_zero hm e0 (zonalPMat m),
    ← zonalTuple_update_zero hm (zonalPMat m) (zonalPMat m)]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have h1m : 1 < m := by omega
    let i0 : Fin m := ⟨0, hm⟩
    let i1 : Fin m := ⟨1, h1m⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    have htwo :
        mixedDiscriminant
            (Function.update (zonalTupleWithSingle m k 0 e0 (zonalPMat m) A) i0 e0) = 0 :=
      mixedDiscriminant_eq_zero_of_two_single (i₁ := i0) (i₂ := i1) (j := i0) hi01
        (by simp [e0, i0]) (by simp [zonalTupleWithSingle, e0, i0, i1])
    have hswap :
        mixedDiscriminant
            (Function.update (zonalTupleWithSingle m k 0 e0 (zonalPMat m) A) i0 (zonalPMat m)) =
          mixedDiscriminant (zonalTuple m k e0 (zonalPMat m) A) := by
      have hcomp :
          Function.update (zonalTupleWithSingle m k 0 e0 (zonalPMat m) A) i0 (zonalPMat m) ∘
              Equiv.swap i0 i1 =
            zonalTuple m k e0 (zonalPMat m) A := by
        funext i; simp only [Function.comp_apply]
        by_cases h0 : i = i0
        · subst h0; rw [Equiv.swap_apply_left, Function.update_of_ne hi01.symm]
          simp [zonalTupleWithSingle, zonalTuple, i0, i1]
        · by_cases h1' : i = i1
          · subst h1'; rw [Equiv.swap_apply_right, Function.update_self]
            simp [zonalTuple, i1, hk0]
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1', Function.update_of_ne h0]
            simp [zonalTupleWithSingle, zonalTuple,
              show i.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
              show i.val ≠ 1 from fun h ↦ h1' (Fin.ext h)]
      rw [← mixedDiscriminant_comp_perm _ (Equiv.swap i0 i1), hcomp]
    rw [htwo, hswap]; ring

/-- Exact zonal block-matrix mixed discriminant identity: for `1 ≤ m`, `k ≤ m - 1`, `r > 0`, and
any `A : Matrix (Fin m) (Fin m) ℝ`,
`D(zonalFMat m a b, I, ..., I, A, ..., A) = D(zonalGMat m k a b r, zonalDMat m r, ..., A)`. -/
theorem mixedDiscriminant_zonalTuple_eq {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m - 1)
    {a b r : ℝ} (hr : 0 < r) (A : Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (zonalTuple m k (zonalFMat m a b) 1 A) =
      mixedDiscriminant (zonalTuple m k (zonalGMat m k a b r) (zonalDMat m r) A) := by
  let S : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val ≠ 0 ∧ i.val ≤ k)
  rw [zonalTuple_eq_ite (zonalGMat m k a b r) (zonalDMat m r) A]
  change mixedDiscriminant (zonalTuple m k (zonalFMat m a b) 1 A) =
    mixedDiscriminant (fun i ↦ if i ∈ S then r⁻¹ • zonalPMat m else
      if i.val = 0 then zonalGMat m k a b r else A)
  rw [mixedDiscriminant_ite_smul S r⁻¹ (zonalPMat m), zonal_slot_set_card hk,
    ← zonalTuple_eq_ite (zonalGMat m k a b r) (zonalPMat m) A,
    zonalTuple_update_zero hm (zonalGMat m k a b r)]
  change mixedDiscriminant (zonalTuple m k (zonalFMat m a b) 1 A) =
    r⁻¹ ^ k * mixedDiscriminant
      (Function.update (zonalTuple m k 0 (zonalPMat m) A) ⟨0, hm⟩ (r ^ k • zonalGMat0 m k a b))
  rw [mixedDiscriminant_update_smul, ← zonalTuple_update_zero hm (zonalGMat0 m k a b),
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]
  exact mixedDiscriminant_zonalTuple_base hm hk a b A

/-- Ellipsoid regularization decomposition for the zonal mixed discriminant: expanding the `k`
copies of `zonalEllipsoidDMat m r ε = (ε² / ρ³) • E₀₀ + ρ⁻¹ • P_W` (`ρ = √(r² + ε²)`) isolates
the limiting zonal term `(r / ρ)^k * D(F, I, ..., A)` and a single rank-one perturbation term
proportional to `k * (r^k * ε² / ρ^(k + 2))`. -/
theorem mixedDiscriminant_zonalTuple_ellipsoid {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m - 1)
    {a b r ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin m) (Fin m) ℝ) :
    let ρ := Real.sqrt (r ^ 2 + ε ^ 2)
    mixedDiscriminant (zonalTuple m k (zonalGMat m k a b r) (zonalEllipsoidDMat m r ε) A) =
      (r / ρ) ^ k * mixedDiscriminant (zonalTuple m k (zonalFMat m a b) 1 A) +
        (k : ℝ) * (r ^ k * ε ^ 2 / ρ ^ (k + 2)) *
          mixedDiscriminant
            (zonalTupleWithSingle m k (zonalGMat0 m k a b)
              (Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1) (zonalPMat m) A) := by
  intro ρ
  have hρ_ne : ρ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hD : zonalEllipsoidDMat m r ε =
      (ε ^ 2 / ρ ^ 3) • Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1 + ρ⁻¹ • zonalPMat m :=
    diagonal_split_zero hm (ε ^ 2 / ρ ^ 3) ρ⁻¹
  rw [hD, mixedDiscriminant_zonalTuple_add_single hm hk (ε ^ 2 / ρ ^ 3) ρ⁻¹
    (zonalGMat m k a b r) (zonalPMat m) A,
    zonalTuple_update_zero hm (zonalGMat m k a b r),
    zonalTupleWithSingle_update_zero hm (zonalGMat m k a b r)]
  change ρ⁻¹ ^ k * mixedDiscriminant
        (Function.update (zonalTuple m k 0 (zonalPMat m) A) ⟨0, hm⟩
          (r ^ k • zonalGMat0 m k a b)) +
      (k : ℝ) * (ε ^ 2 / ρ ^ 3 * ρ⁻¹ ^ (k - 1)) * mixedDiscriminant
        (Function.update
          (zonalTupleWithSingle m k 0 (Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1) (zonalPMat m) A)
          ⟨0, hm⟩ (r ^ k • zonalGMat0 m k a b)) = _
  rw [mixedDiscriminant_update_smul, mixedDiscriminant_update_smul,
    ← zonalTuple_update_zero hm (zonalGMat0 m k a b),
    ← zonalTupleWithSingle_update_zero hm (zonalGMat0 m k a b),
    ← mixedDiscriminant_zonalTuple_base hm hk a b A]
  have hc1 : ρ⁻¹ ^ k * r ^ k = (r / ρ) ^ k := by rw [div_eq_mul_inv, mul_pow, mul_comm]
  rw [← mul_assoc, hc1]
  congr 1
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hexp : 3 + (k - 1) = k + 2 := by omega
    have hc2 : (k : ℝ) * (ε ^ 2 / ρ ^ 3 * ρ⁻¹ ^ (k - 1)) * r ^ k =
        (k : ℝ) * (r ^ k * ε ^ 2 / ρ ^ (k + 2)) := by
      rw [inv_pow, ← hexp, pow_add]; field_simp [hρ_ne]
    rw [← mul_assoc, hc2]

/-! ### Explicit `2 × 2` formula and nontrivial witnesses -/

/-- Explicit bilinear formula for the mixed discriminant of two `2 × 2` real matrices. -/
theorem mixedDiscriminant_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDiscriminant (fun i : Fin 2 ↦ if i = 0 then A else B) =
      (1 / 2 : ℝ) * (A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1) := by
  rw [mixedDiscriminant_def]
  have hsets : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hsets]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hpair : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Finset.card_empty, Finset.card_singleton, hpair, Finset.sum_empty,
    Finset.sum_singleton, Finset.sum_pair h01, ↓reduceIte, h01.symm, Matrix.det_zero,
    Matrix.det_fin_two, Matrix.add_apply]
  norm_num; ring

/-- Nontrivial positive witness on `Fin 2`: a pair of distinct positive definite diagonal
matrices has strictly positive mixed discriminant `5 / 2`. -/
theorem mixedDiscriminant_fin_two_posDef_witness :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (A i).PosDef) ∧ mixedDiscriminant A = 5 / 2 := by
  refine ⟨fun i ↦ if i = 0 then Matrix.diagonal ![2, 1] else Matrix.diagonal ![1, 2], ?_, ?_⟩
  · intro i; fin_cases i
    · exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
    · exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
  · rw [mixedDiscriminant_fin_two]; simp; norm_num

/-- Nontrivial negative witness on `Fin 2`: dropping positive semidefiniteness allows a negative
mixed discriminant (`-1`). -/
theorem mixedDiscriminant_fin_two_neg_witness :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, mixedDiscriminant A = -1 := by
  refine ⟨fun i ↦ if i = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else -1, ?_⟩
  rw [mixedDiscriminant_fin_two]; norm_num

end Matrix

/-! ### Coordinate-free endomorphism mixed discriminant -/

namespace LinearMap

section VectorSpace

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The coordinate-free mixed discriminant of a `dim W`-tuple of endomorphisms of a
real vector space `W`, defined by the polarization formula
`(1 / (dim W)!) * ∑ I, (-1)^(dim W - |I|) * LinearMap.det (∑ i ∈ I, T i)`. -/
def mixedDiscriminant (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W) : ℝ :=
  (1 / ((Module.finrank ℝ W).factorial : ℝ)) *
    ∑ I : Finset (Fin (Module.finrank ℝ W)),
      (-1 : ℝ) ^ (Module.finrank ℝ W - I.card) * LinearMap.det (∑ i ∈ I, T i)

theorem mixedDiscriminant_def (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant T =
      (1 / ((Module.finrank ℝ W).factorial : ℝ)) *
        ∑ I : Finset (Fin (Module.finrank ℝ W)),
          (-1 : ℝ) ^ (Module.finrank ℝ W - I.card) * LinearMap.det (∑ i ∈ I, T i) :=
  rfl

/-- For any basis `b` of `W` indexed by `Fin (finrank ℝ W)`, the endomorphism mixed discriminant
equals the matrix mixed discriminant of the representing matrices in basis `b`. -/
theorem mixedDiscriminant_eq_matrix_mixedDiscriminant
    (b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W)
    (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant T =
      Matrix.mixedDiscriminant (fun i ↦ LinearMap.toMatrix b b (T i)) := by
  rw [LinearMap.mixedDiscriminant_def, Matrix.mixedDiscriminant_def]
  congr 1
  exact Finset.sum_congr rfl fun I _ ↦ by rw [← map_sum, LinearMap.det_toMatrix]

private lemma toMatrix_comp_update (b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W)
    (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W)
    (i : Fin (Module.finrank ℝ W)) (S : W →ₗ[ℝ] W) :
    (fun j ↦ LinearMap.toMatrix b b (Function.update T i S j)) =
      Function.update (fun j ↦ LinearMap.toMatrix b b (T j)) i (LinearMap.toMatrix b b S) := by
  funext j; by_cases hj : j = i; · subst hj; simp
  · simp [Function.update_of_ne hj]

variable [FiniteDimensional ℝ W]

/-- Permutation symmetry of the endomorphism mixed discriminant. -/
theorem mixedDiscriminant_comp_perm (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W)
    (σ : Equiv.Perm (Fin (Module.finrank ℝ W))) :
    LinearMap.mixedDiscriminant (T ∘ σ) = LinearMap.mixedDiscriminant T := by
  let b := Module.finBasis ℝ W
  rw [mixedDiscriminant_eq_matrix_mixedDiscriminant b,
    mixedDiscriminant_eq_matrix_mixedDiscriminant b]
  exact Matrix.mixedDiscriminant_comp_perm (fun i ↦ LinearMap.toMatrix b b (T i)) σ

/-- Additivity of the endomorphism mixed discriminant in a single argument. -/
theorem mixedDiscriminant_update_add (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W)
    (i : Fin (Module.finrank ℝ W)) (S₁ S₂ : W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant (Function.update T i (S₁ + S₂)) =
      LinearMap.mixedDiscriminant (Function.update T i S₁) +
        LinearMap.mixedDiscriminant (Function.update T i S₂) := by
  let b := Module.finBasis ℝ W
  rw [mixedDiscriminant_eq_matrix_mixedDiscriminant b,
    mixedDiscriminant_eq_matrix_mixedDiscriminant b,
    mixedDiscriminant_eq_matrix_mixedDiscriminant b,
    toMatrix_comp_update, toMatrix_comp_update, toMatrix_comp_update, map_add,
    Matrix.mixedDiscriminant_update_add]

/-- Homogeneity of the endomorphism mixed discriminant in a single argument. -/
theorem mixedDiscriminant_update_smul (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W)
    (i : Fin (Module.finrank ℝ W)) (c : ℝ) (S : W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant (Function.update T i (c • S)) =
      c * LinearMap.mixedDiscriminant (Function.update T i S) := by
  let b := Module.finBasis ℝ W
  rw [mixedDiscriminant_eq_matrix_mixedDiscriminant b,
    mixedDiscriminant_eq_matrix_mixedDiscriminant b,
    toMatrix_comp_update, toMatrix_comp_update, map_smul,
    Matrix.mixedDiscriminant_update_smul]

/-- Multilinearity of the endomorphism mixed discriminant in a single argument. -/
theorem mixedDiscriminant_update_linear (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W)
    (i : Fin (Module.finrank ℝ W)) (c d : ℝ) (S₁ S₂ : W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant (Function.update T i (c • S₁ + d • S₂)) =
      c * LinearMap.mixedDiscriminant (Function.update T i S₁) +
        d * LinearMap.mixedDiscriminant (Function.update T i S₂) := by
  rw [mixedDiscriminant_update_add, mixedDiscriminant_update_smul, mixedDiscriminant_update_smul]

/-- Replacing any argument of `LinearMap.mixedDiscriminant` by `0` yields `0`. -/
@[simp]
theorem mixedDiscriminant_update_zero (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W)
    (i : Fin (Module.finrank ℝ W)) :
    LinearMap.mixedDiscriminant (Function.update T i 0) = 0 := by
  simpa using mixedDiscriminant_update_smul T i 0 (0 : W →ₗ[ℝ] W)

/-- The mixed discriminant of a constant endomorphism tuple equals `LinearMap.det T`. -/
@[simp]
theorem mixedDiscriminant_const (T : W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant (fun _ ↦ T) = LinearMap.det T := by
  let b := Module.finBasis ℝ W
  rw [mixedDiscriminant_eq_matrix_mixedDiscriminant b, Matrix.mixedDiscriminant_const,
    LinearMap.det_toMatrix]

/-- The mixed discriminant of the identity endomorphism tuple is `1`. -/
theorem mixedDiscriminant_id :
    LinearMap.mixedDiscriminant (fun _ ↦ (LinearMap.id : W →ₗ[ℝ] W)) = 1 := by
  rw [mixedDiscriminant_const, LinearMap.det_id]

/-- Inserting an endomorphism `T` into a single slot of the all-identity tuple yields
`(1 / finrank ℝ W) * LinearMap.trace ℝ W T`. -/
theorem mixedDiscriminant_update_id (i : Fin (Module.finrank ℝ W)) (T : W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant (Function.update (fun _ ↦ (LinearMap.id : W →ₗ[ℝ] W)) i T) =
      (1 / (Module.finrank ℝ W : ℝ)) * LinearMap.trace ℝ W T := by
  let b := Module.finBasis ℝ W
  rw [mixedDiscriminant_eq_matrix_mixedDiscriminant b, toMatrix_comp_update]
  simp only [LinearMap.toMatrix_id]
  rw [Matrix.mixedDiscriminant_update_one, LinearMap.trace_eq_matrix_trace ℝ b]

end VectorSpace

section InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Evaluation of `LinearMap.mixedDiscriminant` in the canonical orthonormal basis
`stdOrthonormalBasis ℝ W`. -/
theorem mixedDiscriminant_eq_stdOrthonormalBasis
    (T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant T =
      Matrix.mixedDiscriminant (fun i ↦ LinearMap.toMatrix
        (stdOrthonormalBasis ℝ W).toBasis (stdOrthonormalBasis ℝ W).toBasis (T i)) :=
  mixedDiscriminant_eq_matrix_mixedDiscriminant (stdOrthonormalBasis ℝ W).toBasis T

/-- The mixed discriminant of positive (symmetric positive semidefinite) endomorphisms on a
finite-dimensional real inner product space is nonnegative. -/
theorem mixedDiscriminant_nonneg_of_isPositive
    {T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W} (hT : ∀ i, (T i).IsPositive) :
    0 ≤ LinearMap.mixedDiscriminant T := by
  rw [mixedDiscriminant_eq_stdOrthonormalBasis]
  exact Matrix.mixedDiscriminant_nonneg_of_posSemidef fun i ↦
    (LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℝ W)).mpr (hT i)

/-- The mixed discriminant of symmetric strictly positive definite endomorphisms on a
finite-dimensional real inner product space is strictly positive. -/
theorem mixedDiscriminant_pos_of_isSymmetric_pos
    {T : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W}
    (h_sym : ∀ i, (T i).IsSymmetric)
    (h_pos : ∀ i, ∀ v : W, v ≠ 0 → 0 < inner ℝ (T i v) v) :
    0 < LinearMap.mixedDiscriminant T := by
  let b := stdOrthonormalBasis ℝ W
  rw [mixedDiscriminant_eq_stdOrthonormalBasis]
  refine Matrix.mixedDiscriminant_pos_of_posDef fun i ↦ ?_
  have hpos_i : (T i).IsPositive := ⟨h_sym i, fun v ↦ by
    by_cases hv : v = 0; · simp [hv]
    · exact (h_pos i v hv).le⟩
  have hpsd : (LinearMap.toMatrix b.toBasis b.toBasis (T i)).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff b).mpr hpos_i
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  let v : W := b.repr.symm (WithLp.toLp 2 x)
  have hv : v ≠ 0 := fun h0 ↦ hx (by
    have h1 := congrArg (fun w ↦ WithLp.ofLp (b.repr w)) h0
    simpa [v] using h1)
  have hbv : (b.toBasis.repr v : Fin (Module.finrank ℝ W) → ℝ) = x := by
    funext j
    rw [OrthonormalBasis.coe_toBasis_repr_apply, b.repr.apply_symm_apply]
  have hmul :
      LinearMap.toMatrix b.toBasis b.toBasis (T i) *ᵥ x =
        (b.toBasis.repr (T i v) : Fin (Module.finrank ℝ W) → ℝ) := by
    simpa [hbv] using LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (T i) v
  have hinner :
      star x ⬝ᵥ (LinearMap.toMatrix b.toBasis b.toBasis (T i) *ᵥ x) = inner ℝ (T i v) v := by
    rw [hmul, star_trivial, ← b.repr.inner_map_map (T i v) v,
      EuclideanSpace.inner_eq_star_dotProduct, b.repr.apply_symm_apply]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [OrthonormalBasis.coe_toBasis_repr_apply, mul_comm]
  rw [hinner]
  exact h_pos i v hv

end InnerProduct

end LinearMap
