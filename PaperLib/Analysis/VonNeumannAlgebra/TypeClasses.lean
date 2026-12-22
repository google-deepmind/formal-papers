module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Order.Zorn
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Von Neumann Algebra Type Classes, Center-Valued Determinants, and Projection Suprema

Foundations (under standard Lean axioms) for Murray--von Neumann type classification predicates on
concrete von Neumann algebras (`IsFinite`, `IsTypeIn`, `IsTypeII1`, `IsProperlyInfinite`,
`HasNoTypeIOddSummand`, `HasNoTypeIFiniteSummand`), the commutative center and center-valued matrix
determinant `centerMatrixDet`, normal faithful center-valued traces `IsCenterValuedTrace`,
projection lattice suprema `projSupSet`, and existence of maximal abelian self-adjoint subalgebras
containing any abelian von Neumann subalgebra.

## Main declarations

* Commutative center and center-valued matrix determinant:
  `VonNeumannAlgebra.center_isAbelian`, `VonNeumannAlgebra.mul_comm_center`,
  `VonNeumannAlgebra.centerCommRing`, `VonNeumannAlgebra.centerMatrixDet`,
  `VonNeumannAlgebra.continuous_centerMatrixDet`, `VonNeumannAlgebra.centerMatrixDet_conj_unitary`.
* Type classification predicates and center-valued traces:
  `PaperLib.Analysis.VonNeumannAlgebra.IsFinite`, `VonNeumannAlgebra.IsTypeIn`,
  `VonNeumannAlgebra.IsTypeII1`,
  `VonNeumannAlgebra.IsProperlyInfinite`, `VonNeumannAlgebra.HasNoTypeIOddSummand`,
  `VonNeumannAlgebra.HasNoTypeIFiniteSummand`, `VonNeumannAlgebra.IsCenterValuedTrace`,
  `VonNeumannAlgebra.isTypeII1_cornerVonNeumannAlgebra`,
  `VonNeumannAlgebra.IsTypeII1.hasNoTypeIFiniteSummand`,
  `VonNeumannAlgebra.IsTypeIn.exists_halving_of_even`.
* Projection suprema and MASAs:
  `VonNeumannAlgebra.projSupSubmodule`, `VonNeumannAlgebra.projSupSet`,
  `VonNeumannAlgebra.isStarProjection_projSupSet`, `VonNeumannAlgebra.projLe_projSupSet`,
  `VonNeumannAlgebra.projSupSet_projLe`,
  `VonNeumannAlgebra.exists_proj_apply_dist_lt_of_directedOn`,
  `VonNeumannAlgebra.exists_masa_ge_of_isAbelian`.

## References

* B V Rajarama Bhat, Soumyashant Nayak, P Shankar, *On products of symmetries in von Neumann
  algebras*, arXiv:2204.00009 (2022) (source licensed under CC BY 4.0).
-/

open scoped ComplexOrder ENNReal InnerProductSpace Matrix
open TauCeti

namespace VonNeumannAlgebra

public section

/-! ### Section 1: Commutative Center and Center-Valued Matrix Determinant -/

section CenterDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The center `M.center` of any concrete von Neumann algebra is abelian. -/
theorem center_isAbelian (M : VonNeumannAlgebra H) : M.center.IsAbelian := by
  rw [isAbelian_iff]
  intro x hx
  rw [mem_commutant_iff]
  intro y hy
  exact (mul_comm_of_mem_center hx (M.center_le hy)).symm

/-- Multiplication in `M.center` is commutative. -/
theorem mul_comm_center {M : VonNeumannAlgebra H} (x y : M.center) : x * y = y * x :=
  Subtype.ext (mul_comm_of_mem_center x.property (M.center_le y.property))

/-- The commutative ring structure on the center `M.center`, packaged as an explicit definition
rather than a global orphan instance. -/
@[expose, instance_reducible] noncomputable def centerCommRing (M : VonNeumannAlgebra H) :
    CommRing M.center :=
  { (inferInstance : Ring M.center) with
    mul_comm := fun x y ↦ mul_comm_center x y }

/-- The determinant of an $n \times n$ matrix over the commutative center `M.center`. -/
noncomputable def centerMatrixDet {n : ℕ} (M : VonNeumannAlgebra H)
    (A : CStarMatrix (Fin n) (Fin n) M.center) : M.center :=
  @Matrix.det (Fin n) _ _ M.center (centerCommRing M) (CStarMatrix.ofMatrix.symm A)

/-- Definitional unfolding of `VonNeumannAlgebra.centerMatrixDet`. -/
theorem centerMatrixDet_def {n : ℕ} (M : VonNeumannAlgebra H)
    (A : CStarMatrix (Fin n) (Fin n) M.center) :
    centerMatrixDet M A =
      @Matrix.det (Fin n) _ _ M.center (centerCommRing M) (CStarMatrix.ofMatrix.symm A) := by
  rw [centerMatrixDet]

private lemma ofMatrix_symm_one {n : ℕ} {A : Type*} [Zero A] [One A] :
    CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin n) (Fin n) A) =
      (1 : Matrix (Fin n) (Fin n) A) := by
  ext i j
  change (1 : CStarMatrix (Fin n) (Fin n) A) i j = (1 : Matrix (Fin n) (Fin n) A) i j
  simp [CStarMatrix.one_apply, Matrix.one_apply]

/-- The center-valued matrix determinant of the identity matrix is `1`. -/
@[simp, grind =] theorem centerMatrixDet_one (M : VonNeumannAlgebra H) (n : ℕ) :
    centerMatrixDet M (1 : CStarMatrix (Fin n) (Fin n) M.center) = 1 := by
  let _ : CommRing M.center := centerCommRing M
  rw [centerMatrixDet_def, ofMatrix_symm_one, Matrix.det_one]

/-- The center-valued matrix determinant is multiplicative. -/
@[simp, grind =] theorem centerMatrixDet_mul {n : ℕ} (M : VonNeumannAlgebra H)
    (A B : CStarMatrix (Fin n) (Fin n) M.center) :
    centerMatrixDet M (A * B) = centerMatrixDet M A * centerMatrixDet M B := by
  let _ : CommRing M.center := centerCommRing M
  rw [centerMatrixDet_def, centerMatrixDet_def, centerMatrixDet_def,
    CStarMatrix.ofMatrix_symm_mul, Matrix.det_mul]

/-- The center-valued matrix determinant commutes with the $*$-involution. -/
@[simp, grind =] theorem centerMatrixDet_star {n : ℕ} (M : VonNeumannAlgebra H)
    (A : CStarMatrix (Fin n) (Fin n) M.center) :
    centerMatrixDet M (star A) = star (centerMatrixDet M A) := by
  have hstar_mul : ∀ x y : M.center, star (x * y) = star x * star y := fun x y ↦ by
    rw [star_mul, mul_comm_center]
  have hstar_add : ∀ x y : M.center, star (x + y) = star x + star y := fun x y ↦ star_add x y
  let _ : CommRing M.center := centerCommRing M
  let starHom : M.center →+* M.center :=
    { toFun := star
      map_one' := star_one _
      map_mul' := hstar_mul
      map_zero' := star_zero _
      map_add' := hstar_add }
  rw [centerMatrixDet_def, centerMatrixDet_def, CStarMatrix.ofMatrix_symm_star]
  change ((CStarMatrix.ofMatrix.symm A)ᵀ.map starHom).det =
    starHom (CStarMatrix.ofMatrix.symm A).det
  have hmap : ((CStarMatrix.ofMatrix.symm A)ᵀ.map starHom).det =
      starHom (CStarMatrix.ofMatrix.symm A)ᵀ.det :=
    (RingHom.map_det starHom (CStarMatrix.ofMatrix.symm A)ᵀ).symm
  rw [hmap, Matrix.det_transpose]

private lemma list_ofFn_prod_eq_finset_prod {R : Type*} [CommMonoid R] {n : ℕ} (d : Fin n → R) :
    (List.ofFn d).prod = ∏ i : Fin n, d i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

/-- The center-valued matrix determinant of a diagonal matrix is the ordered product of its
diagonal entries. -/
@[simp, grind =] theorem centerMatrixDet_diagonal {n : ℕ} (M : VonNeumannAlgebra H)
    (d : Fin n → M.center) :
    centerMatrixDet M (CStarMatrix.ofMatrix (Matrix.diagonal d)) = (List.ofFn d).prod := by
  let _ : CommRing M.center := centerCommRing M
  rw [centerMatrixDet_def, Equiv.symm_apply_apply, Matrix.det_diagonal,
    ← list_ofFn_prod_eq_finset_prod]

/-- Left multiplication by a central scalar matrix multiplies the determinant by $z^n$. -/
theorem centerMatrixDet_diagonal_const_mul {n : ℕ} (M : VonNeumannAlgebra H) (z : M.center)
    (A : CStarMatrix (Fin n) (Fin n) M.center) :
    centerMatrixDet M (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ z) * A) =
      z ^ n * centerMatrixDet M A := by
  rw [centerMatrixDet_mul, centerMatrixDet_diagonal]
  have hprod : ∀ m : ℕ, (List.ofFn fun _ : Fin m ↦ z).prod = z ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [List.ofFn_succ, List.prod_cons, ih, pow_succ']
  rw [hprod n]

/-- Scalar homogeneity of the center-valued matrix determinant. -/
theorem centerMatrixDet_smul {n : ℕ} (M : VonNeumannAlgebra H) (c : ℂ)
    (A : CStarMatrix (Fin n) (Fin n) M.center) :
    centerMatrixDet M (c • A) = (c ^ n) • centerMatrixDet M A := by
  have hsmul : c • A =
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ c • (1 : M.center)) * A := by
    ext i j
    rw [CStarMatrix.smul_apply, CStarMatrix.mul_apply]
    simp [Matrix.diagonal_apply]
  rw [hsmul, centerMatrixDet_diagonal_const_mul]
  have hpow : (c • (1 : M.center)) ^ n = c ^ n • (1 : M.center) := by
    rw [smul_pow, one_pow]
  rw [hpow, smul_mul_assoc, one_mul]

/-- The center-valued matrix determinant is invariant under unitary conjugation. -/
theorem centerMatrixDet_conj_unitary {n : ℕ} (M : VonNeumannAlgebra H)
    {U : CStarMatrix (Fin n) (Fin n) M.center}
    (hU : U ∈ unitary (CStarMatrix (Fin n) (Fin n) M.center))
    (A : CStarMatrix (Fin n) (Fin n) M.center) :
    centerMatrixDet M (U * A * star U) = centerMatrixDet M A := by
  rw [centerMatrixDet_mul, centerMatrixDet_mul, mul_assoc,
    mul_comm_center (centerMatrixDet M A), ← mul_assoc, ← centerMatrixDet_mul,
    (Unitary.mem_iff.mp hU).2, centerMatrixDet_one, one_mul]

/-- The center-valued matrix determinant maps unitary matrices into unitaries of `M.center`. -/
theorem centerMatrixDet_mem_unitary {n : ℕ} (M : VonNeumannAlgebra H)
    {U : CStarMatrix (Fin n) (Fin n) M.center}
    (hU : U ∈ unitary (CStarMatrix (Fin n) (Fin n) M.center)) :
    centerMatrixDet M U ∈ unitary M.center := by
  rw [Unitary.mem_iff] at hU ⊢
  constructor
  · rw [← centerMatrixDet_star, ← centerMatrixDet_mul, hU.1, centerMatrixDet_one]
  · rw [← centerMatrixDet_star, ← centerMatrixDet_mul, hU.2, centerMatrixDet_one]

/-- The center-valued matrix determinant is norm-continuous. -/
theorem continuous_centerMatrixDet {n : ℕ} (M : VonNeumannAlgebra H) :
    Continuous (centerMatrixDet (n := n) M) := by
  let _ : CommRing M.center := centerCommRing M
  have hdet : Continuous (Matrix.det : Matrix (Fin n) (Fin n) M.center → M.center) := by
    have hfun : (Matrix.det : Matrix (Fin n) (Fin n) M.center → M.center) =
        fun A ↦ ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i :=
      funext fun A ↦ Matrix.det_apply A
    rw [hfun]
    fun_prop
  have heq : centerMatrixDet (n := n) M =
      Matrix.det ∘ (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := M.center)).symm := by
    ext A
    rw [Function.comp_apply, centerMatrixDet_def]
    have hcoe : CStarMatrix.ofMatrix.symm A =
        (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := M.center)).symm A := by
      apply CStarMatrix.ofMatrix.injective
      rw [Equiv.apply_symm_apply, CStarMatrix.ofMatrix_eq_ofMatrixL,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hcoe]
  rw [heq]
  exact hdet.comp (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := M.center)).symm.continuous

end CenterDet

/-! ### Section 2: Type Classification Predicates and Center-Valued Traces -/

section TypePredicates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra `M` is **finite** if its identity projection `1 : M` is
Murray--von Neumann finite. -/
def _root_.PaperLib.Analysis.VonNeumannAlgebra.IsFinite (M : VonNeumannAlgebra H) : Prop :=
  StarProjection.IsProjectionFinite M

/-- Definitional unfolding of `PaperLib.Analysis.VonNeumannAlgebra.IsFinite`. -/
theorem _root_.PaperLib.Analysis.VonNeumannAlgebra.isFinite_def (M : VonNeumannAlgebra H) :
    (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) = StarProjection.IsProjectionFinite M := by
  rw [PaperLib.Analysis.VonNeumannAlgebra.IsFinite]

/-- Characterization of finiteness in terms of `StarProjection.IsFiniteProjection (1 : M)`. -/
@[grind =] theorem isFinite_iff {M : VonNeumannAlgebra H} :
    (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) ↔ StarProjection.IsFiniteProjection (1 : M) :=
      by
  rw [PaperLib.Analysis.VonNeumannAlgebra.isFinite_def]
  exact StarProjection.isProjectionFinite_iff

/-- Every $*$-projection in a finite von Neumann algebra is Murray--von Neumann finite. -/
theorem _root_.PaperLib.Analysis.VonNeumannAlgebra.IsFinite.isFiniteProjection
  {M : VonNeumannAlgebra H} (hM : (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M)) {p : M}
    (hp : IsStarProjection p) : StarProjection.IsFiniteProjection p := by
  rw [StarProjection.isFiniteProjection_iff]
  refine ⟨hp, fun q hq hqp heq ↦ ?_⟩
  have hp1 : StarProjection.ProjLe p (1 : M) := by rw [StarProjection.projLe_iff, mul_one]
  have hr : IsStarProjection (1 - p) := hp1.isStarProjection_sub hp (.one M)
  have hpr : p * (1 - p) = 0 := hp1.mul_sub hp
  have hqr : q * (1 - p) = 0 := by
    rw [mul_sub, mul_one, StarProjection.projLe_iff.mp hqp, sub_self]
  have h1 : StarProjection.MurrayVonNeumannEquiv (p + (1 - p)) (q + (1 - p)) :=
    heq.add hp hr hq hr hpr hqr (StarProjection.murrayVonNeumannEquiv_refl hr)
  rw [add_sub_cancel] at h1
  have hqr_star : (1 - p) * q = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hq hr hqr
  have hq_add : IsStarProjection (q + (1 - p)) := by
    refine ⟨?_, hq.isSelfAdjoint.add hr.isSelfAdjoint⟩
    rw [IsIdempotentElem, add_mul, mul_add, mul_add, hq.isIdempotentElem.eq,
      hr.isIdempotentElem.eq, hqr, hqr_star, add_zero, zero_add]
  have hq_le : StarProjection.ProjLe (q + (1 - p)) (1 : M) := by
    rw [StarProjection.projLe_iff, mul_one]
  have hsum : q + (1 - p) = 1 :=
    (isFinite_iff.mp hM).eq_of_projLe_of_equiv hq_add hq_le h1
  calc q = (q + (1 - p)) - (1 - p) := by abel
    _ = 1 - (1 - p) := by rw [hsum]
    _ = p := by abel

/-- Every abelian concrete von Neumann algebra is finite. -/
theorem isFinite_of_isAbelian {M : VonNeumannAlgebra H} (hM : M.IsAbelian) :
  (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) := by
  rw [isFinite_iff, StarProjection.isFiniteProjection_iff]
  refine ⟨.one M, fun q _ _ ⟨v, hv1, hv2⟩ ↦ ?_⟩
  rw [← hv2, ← hv1]
  exact Subtype.ext (hM.comm v.property (star_mem v.property))

/-- Every corner of a finite von Neumann algebra is finite. -/
theorem _root_.PaperLib.Analysis.VonNeumannAlgebra.IsFinite.cornerVonNeumannAlgebra
  {M : VonNeumannAlgebra H} (hM : (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M)) {p : M}
    (hp : IsStarProjection p) :
    (PaperLib.Analysis.VonNeumannAlgebra.IsFinite (cornerVonNeumannAlgebra M p.property
      (isStarProjection_coe hp))) := by
  rw [isFinite_iff, StarProjection.isFiniteProjection_iff]
  refine ⟨.one _, fun q hq _ heq ↦ ?_⟩
  let emb := cornerEmbed M p.property (isStarProjection_coe hp)
  have hemb_one : emb 1 = p := Subtype.ext (liftCornerOp_one (isStarProjection_coe hp))
  have hq' : IsStarProjection (emb q) := ⟨by
      rw [IsIdempotentElem, ← map_mul, hq.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, ← map_star, hq.isSelfAdjoint.star_eq]⟩
  have hqp' : StarProjection.ProjLe (emb q) p := by
    rw [StarProjection.projLe_iff]
    calc emb q * p = emb q * emb 1 := congrArg (emb q * ·) hemb_one.symm
      _ = emb (q * 1) := (map_mul emb q 1).symm
      _ = emb q := by rw [mul_one]
  have heq' : StarProjection.MurrayVonNeumannEquiv p (emb q) := by
    have h1 := heq.map emb
    rwa [hemb_one] at h1
  have hEq : emb q = emb 1 := by
    rw [hemb_one]
    exact (hM.isFiniteProjection hp).eq_of_projLe_of_equiv hq' hqp' heq'
  exact cornerEmbed_injective M p.property (isStarProjection_coe hp) hEq

/-- A concrete von Neumann algebra `M` is **Type $\mathrm{I}_n$** ($n \ge 1$) if it is nontrivial
and its identity decomposes as the sum of $n$ pairwise orthogonal, pairwise Murray--von Neumann
equivalent abelian projections. -/
def IsTypeIn (M : VonNeumannAlgebra H) (n : ℕ) : Prop :=
  1 ≤ n ∧ Nontrivial M ∧ ∃ e : Fin n → M,
    (∀ i, StarProjection.IsAbelianProjection (e i)) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∀ i j, StarProjection.MurrayVonNeumannEquiv (e i) (e j)) ∧
    (∑ i : Fin n, e i = 1)

/-- Definitional unfolding of `VonNeumannAlgebra.IsTypeIn`. -/
theorem isTypeIn_def (M : VonNeumannAlgebra H) (n : ℕ) :
    IsTypeIn M n =
      (1 ≤ n ∧ Nontrivial M ∧ ∃ e : Fin n → M,
        (∀ i, StarProjection.IsAbelianProjection (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i j, StarProjection.MurrayVonNeumannEquiv (e i) (e j)) ∧
        (∑ i : Fin n, e i = 1)) := by
  rw [IsTypeIn]

/-- Characterization of `VonNeumannAlgebra.IsTypeIn`. -/
@[grind =] theorem isTypeIn_iff {M : VonNeumannAlgebra H} {n : ℕ} :
    IsTypeIn M n ↔
      1 ≤ n ∧ Nontrivial M ∧ ∃ e : Fin n → M,
        (∀ i, StarProjection.IsAbelianProjection (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i j, StarProjection.MurrayVonNeumannEquiv (e i) (e j)) ∧
        (∑ i : Fin n, e i = 1) := by
  rw [isTypeIn_def]

/-- Every Type $\mathrm{I}_n$ von Neumann algebra has $1 \le n$. -/
theorem IsTypeIn.one_le {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) : 1 ≤ n :=
  (isTypeIn_iff.mp hM).1

/-- Every Type $\mathrm{I}_n$ von Neumann algebra has $0 < n$. -/
theorem IsTypeIn.pos {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) : 0 < n :=
  (isTypeIn_iff.mp hM).1

/-- Every Type $\mathrm{I}_n$ von Neumann algebra is nontrivial. -/
theorem IsTypeIn.nontrivial {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) :
    Nontrivial M := (isTypeIn_iff.mp hM).2.1

/-- No von Neumann algebra is Type $\mathrm{I}_0$. -/
theorem not_isTypeIn_zero (M : VonNeumannAlgebra H) : ¬ IsTypeIn M 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le

/-- Every Type $\mathrm{I}_{2k}$ von Neumann algebra ($k \ge 1$) splits its identity into two
mutually orthogonal, Murray--von Neumann equivalent projections. -/
theorem IsTypeIn.exists_halving_of_even {M : VonNeumannAlgebra H} {k : ℕ}
    (hM : IsTypeIn M (2 * k)) :
    ∃ E₁ E₂ : M, IsStarProjection E₁ ∧ IsStarProjection E₂ ∧ E₁ * E₂ = 0 ∧
      StarProjection.MurrayVonNeumannEquiv E₁ E₂ ∧ E₁ + E₂ = 1 := by
  obtain ⟨_, _, e, hab, horth, heq, hsum⟩ := isTypeIn_iff.mp hM
  let i₁ : Fin k → Fin (2 * k) := fun j ↦ ⟨j.val, by omega⟩
  let i₂ : Fin k → Fin (2 * k) := fun j ↦ ⟨k + j.val, by omega⟩
  let E₁ : M := ∑ j : Fin k, e (i₁ j)
  let E₂ : M := ∑ j : Fin k, e (i₂ j)
  have hproj : ∀ i, IsStarProjection (e i) := fun i ↦ (hab i).isStarProjection
  have hE₁ : IsStarProjection E₁ := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact (hproj (i₁ j)).isIdempotentElem.eq
      · intro l _ hlj
        refine horth (i₁ j) (i₁ l) fun h ↦ hlj (Fin.ext ?_)
        have hv := congrArg Fin.val h
        dsimp [i₁] at hv
        exact hv.symm
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hproj (i₁ j)).isSelfAdjoint.star_eq
  have hE₂ : IsStarProjection E₂ := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact (hproj (i₂ j)).isIdempotentElem.eq
      · intro l _ hlj
        refine horth (i₂ j) (i₂ l) fun h ↦ hlj (Fin.ext ?_)
        have hv := congrArg Fin.val h
        dsimp [i₂] at hv
        omega
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hproj (i₂ j)).isSelfAdjoint.star_eq
  have hE₁₂ : E₁ * E₂ = 0 := by
    dsimp only [E₁, E₂]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ ↦ horth (i₁ j) (i₂ l) fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  let w : Fin k → M := fun j ↦ (heq (i₁ j) (i₂ j)).normalizedWitness
  have hw_star : ∀ j, star (w j) * w j = e (i₁ j) := fun j ↦
    (heq (i₁ j) (i₂ j)).star_normalizedWitness_mul_self (hproj (i₁ j)) (hproj (i₂ j))
  have hw_mul : ∀ j, w j * star (w j) = e (i₂ j) := fun j ↦
    (heq (i₁ j) (i₂ j)).normalizedWitness_mul_star_self (hproj (i₁ j)) (hproj (i₂ j))
  have hw_left : ∀ j, e (i₂ j) * w j = w j := fun j ↦
    (heq (i₁ j) (i₂ j)).left_mul_normalizedWitness (hproj (i₂ j))
  have hw_right : ∀ j, w j * e (i₁ j) = w j := fun j ↦
    (heq (i₁ j) (i₂ j)).normalizedWitness_mul_right (hproj (i₁ j))
  have hE_eq : StarProjection.MurrayVonNeumannEquiv E₁ E₂ := by
    rw [StarProjection.murrayVonNeumannEquiv_iff]
    refine ⟨∑ j : Fin k, w j, ?_, ?_⟩
    · rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact hw_star j
      · intro l _ hlj
        have hst : star (w j) * e (i₂ j) = star (w j) := by
          have := congrArg star (hw_left j)
          simpa [star_mul, (hproj (i₂ j)).isSelfAdjoint.star_eq] using this
        calc star (w j) * w l
            = (star (w j) * e (i₂ j)) * (e (i₂ l) * w l) := by rw [hst, hw_left l]
          _ = star (w j) * (e (i₂ j) * e (i₂ l)) * w l := by simp [mul_assoc]
          _ = 0 := by
              rw [horth (i₂ j) (i₂ l) fun h ↦ hlj (Fin.ext (by
                have hv := congrArg Fin.val h; dsimp [i₂] at hv; omega)),
                mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact hw_mul j
      · intro l _ hlj
        have hst : e (i₁ l) * star (w l) = star (w l) := by
          have := congrArg star (hw_right l)
          simpa [star_mul, (hproj (i₁ l)).isSelfAdjoint.star_eq] using this
        calc w j * star (w l)
            = (w j * e (i₁ j)) * (e (i₁ l) * star (w l)) := by rw [hw_right j, hst]
          _ = w j * (e (i₁ j) * e (i₁ l)) * star (w l) := by simp [mul_assoc]
          _ = 0 := by
              rw [horth (i₁ j) (i₁ l) fun h ↦ hlj (Fin.ext (by
                have hv := congrArg Fin.val h; dsimp [i₁] at hv; omega)),
                mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
  have hE_sum : E₁ + E₂ = 1 := by
    rw [← hsum]
    have hsplit : ∑ i : Fin (2 * k), e i =
        (∑ j : Fin k, e (i₁ j)) + (∑ j : Fin k, e (i₂ j)) := by
      let fEquiv : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
        (finCongr (two_mul k)).trans finSumFinEquiv.symm
      rw [← Equiv.sum_comp fEquiv.symm, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      · congr 1
      · congr 1
    exact hsplit.symm
  exact ⟨E₁, E₂, hE₁, hE₂, hE₁₂, hE_eq, hE_sum⟩

/-- A concrete von Neumann algebra `M` is **Type $\mathrm{II}_1$** if it is nontrivial, finite,
and contains no nonzero abelian projections. -/
def IsTypeII1 (M : VonNeumannAlgebra H) : Prop :=
  Nontrivial M ∧ (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) ∧ ∀ p : M,
    StarProjection.IsAbelianProjection p → p = 0

/-- Definitional unfolding of `VonNeumannAlgebra.IsTypeII1`. -/
theorem isTypeII1_def (M : VonNeumannAlgebra H) :
    M.IsTypeII1 =
      (Nontrivial M ∧ (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) ∧ ∀ p : M,
        StarProjection.IsAbelianProjection p → p = 0) := by
  rw [IsTypeII1]

/-- Characterization of `VonNeumannAlgebra.IsTypeII1`. -/
@[grind =] theorem isTypeII1_iff {M : VonNeumannAlgebra H} :
    M.IsTypeII1 ↔
      Nontrivial M ∧ (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) ∧ ∀ p : M,
        StarProjection.IsAbelianProjection p → p = 0 := by
  rw [isTypeII1_def]

/-- Every Type $\mathrm{II}_1$ von Neumann algebra is nontrivial. -/
theorem IsTypeII1.nontrivial {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) : Nontrivial M :=
  (isTypeII1_iff.mp hM).1

/-- Every Type $\mathrm{II}_1$ von Neumann algebra is finite. -/
theorem IsTypeII1.isFinite {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) :
  (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) :=
  (isTypeII1_iff.mp hM).2.1

/-- Every abelian projection in a Type $\mathrm{II}_1$ von Neumann algebra is zero. -/
theorem IsTypeII1.eq_zero_of_isAbelianProjection {M : VonNeumannAlgebra H} (hM : M.IsTypeII1)
    {p : M} (hp : StarProjection.IsAbelianProjection p) : p = 0 :=
  (isTypeII1_iff.mp hM).2.2 p hp

/-- A concrete von Neumann algebra `M` is **properly infinite** if it is nontrivial and every
nonzero central projection of `M` is Murray--von Neumann infinite. -/
def IsProperlyInfinite (M : VonNeumannAlgebra H) : Prop :=
  Nontrivial M ∧ ∀ z : M, StarProjection.IsCentralStarProjection z → z ≠ 0 →
    StarProjection.IsInfiniteProjection z

/-- Definitional unfolding of `VonNeumannAlgebra.IsProperlyInfinite`. -/
theorem isProperlyInfinite_def (M : VonNeumannAlgebra H) :
    M.IsProperlyInfinite =
      (Nontrivial M ∧ ∀ z : M, StarProjection.IsCentralStarProjection z → z ≠ 0 →
        StarProjection.IsInfiniteProjection z) := by
  rw [IsProperlyInfinite]

/-- Characterization of `VonNeumannAlgebra.IsProperlyInfinite`. -/
@[grind =] theorem isProperlyInfinite_iff {M : VonNeumannAlgebra H} :
    M.IsProperlyInfinite ↔
      Nontrivial M ∧ ∀ z : M, StarProjection.IsCentralStarProjection z → z ≠ 0 →
        StarProjection.IsInfiniteProjection z := by
  rw [isProperlyInfinite_def]

/-- Every properly infinite von Neumann algebra is nontrivial. -/
theorem IsProperlyInfinite.nontrivial {M : VonNeumannAlgebra H} (hM : M.IsProperlyInfinite) :
    Nontrivial M := (isProperlyInfinite_iff.mp hM).1

/-- Every nonzero central projection in a properly infinite von Neumann algebra is infinite. -/
theorem IsProperlyInfinite.isInfiniteProjection_of_central {M : VonNeumannAlgebra H}
    (hM : M.IsProperlyInfinite) {z : M} (hz : StarProjection.IsCentralStarProjection z)
    (hz0 : z ≠ 0) : StarProjection.IsInfiniteProjection z :=
  (isProperlyInfinite_iff.mp hM).2 z hz hz0

/-- The identity projection of a properly infinite von Neumann algebra is infinite. -/
theorem IsProperlyInfinite.isInfiniteProjection_one {M : VonNeumannAlgebra H}
    (hM : M.IsProperlyInfinite) : StarProjection.IsInfiniteProjection (1 : M) := by
  have _ : Nontrivial M := hM.nontrivial
  exact hM.isInfiniteProjection_of_central StarProjection.isCentralStarProjection_one one_ne_zero

/-- A properly infinite von Neumann algebra is not finite. -/
theorem IsProperlyInfinite.not_isFinite {M : VonNeumannAlgebra H} (hM : M.IsProperlyInfinite) :
    ¬ (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) := fun hfin ↦
  hM.isInfiniteProjection_one.not_isFiniteProjection (isFinite_iff.mp hfin)

/-- A concrete von Neumann algebra `M` has **no odd Type $\mathrm{I}$ direct summand** if no
nonzero central corner $z M$ is of Type $\mathrm{I}_{2k+1}$. -/
def HasNoTypeIOddSummand (M : VonNeumannAlgebra H) : Prop :=
  ∀ (z : M) (hz : StarProjection.IsCentralStarProjection z), z ≠ 0 → ∀ k : ℕ,
    ¬ IsTypeIn (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection))
        (2 * k + 1)

/-- Definitional unfolding of `VonNeumannAlgebra.HasNoTypeIOddSummand`. -/
theorem hasNoTypeIOddSummand_def (M : VonNeumannAlgebra H) :
    M.HasNoTypeIOddSummand =
      (∀ (z : M) (hz : StarProjection.IsCentralStarProjection z), z ≠ 0 → ∀ k : ℕ,
        ¬ IsTypeIn (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection))
            (2 * k + 1)) := by
  rw [HasNoTypeIOddSummand]

/-- Characterization of `VonNeumannAlgebra.HasNoTypeIOddSummand`. -/
@[grind =] theorem hasNoTypeIOddSummand_iff {M : VonNeumannAlgebra H} :
    M.HasNoTypeIOddSummand ↔
      ∀ (z : M) (hz : StarProjection.IsCentralStarProjection z), z ≠ 0 → ∀ k : ℕ,
        ¬ IsTypeIn (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection))
            (2 * k + 1) := by
  rw [hasNoTypeIOddSummand_def]

/-- A concrete von Neumann algebra `M` has **no finite Type $\mathrm{I}$ direct summand** if no
nonzero central corner $z M$ is of Type $\mathrm{I}_n$ for any $n \in \mathbb{N}$. -/
def HasNoTypeIFiniteSummand (M : VonNeumannAlgebra H) : Prop :=
  ∀ (z : M) (hz : StarProjection.IsCentralStarProjection z), z ≠ 0 → ∀ n : ℕ,
    ¬ IsTypeIn
      (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)) n

/-- Definitional unfolding of `VonNeumannAlgebra.HasNoTypeIFiniteSummand`. -/
theorem hasNoTypeIFiniteSummand_def (M : VonNeumannAlgebra H) :
    M.HasNoTypeIFiniteSummand =
      (∀ (z : M) (hz : StarProjection.IsCentralStarProjection z), z ≠ 0 → ∀ n : ℕ,
        ¬ IsTypeIn
          (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)) n) := by
  rw [HasNoTypeIFiniteSummand]

/-- Characterization of `VonNeumannAlgebra.HasNoTypeIFiniteSummand`. -/
@[grind =] theorem hasNoTypeIFiniteSummand_iff {M : VonNeumannAlgebra H} :
    M.HasNoTypeIFiniteSummand ↔
      ∀ (z : M) (hz : StarProjection.IsCentralStarProjection z), z ≠ 0 → ∀ n : ℕ,
        ¬ IsTypeIn
          (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)) n := by
  rw [hasNoTypeIFiniteSummand_def]

/-- Having no finite Type $\mathrm{I}$ summand implies having no odd Type $\mathrm{I}$ summand. -/
theorem HasNoTypeIFiniteSummand.hasNoTypeIOddSummand {M : VonNeumannAlgebra H}
    (hM : M.HasNoTypeIFiniteSummand) : M.HasNoTypeIOddSummand :=
  hasNoTypeIOddSummand_iff.mpr fun z hz hz0 k ↦
    hasNoTypeIFiniteSummand_iff.mp hM z hz hz0 (2 * k + 1)

private lemma cornerEmbed_mul_compressOp {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (q : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp))
    (a : M) :
    cornerEmbed M p.property (isStarProjection_coe hp) q * a *
        cornerEmbed M p.property (isStarProjection_coe hp) q =
      cornerEmbed M p.property (isStarProjection_coe hp)
        (q * ⟨compressOp p.val a.val,
          compressOp_mem_cornerVonNeumannAlgebra p.property
              (isStarProjection_coe hp) a.property⟩ * q) := by
  have hp' := isStarProjection_coe hp
  have hlr := mul_liftCornerOp_eq hp' q.val
  apply Subtype.ext
  change liftCornerOp p.val q.val * a.val * liftCornerOp p.val q.val =
    liftCornerOp p.val (q.val * compressOp p.val a.val * q.val)
  rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp']
  calc liftCornerOp p.val q.val * a.val * liftCornerOp p.val q.val
      = (liftCornerOp p.val q.val * p.val) * a.val * (p.val * liftCornerOp p.val q.val) := by
        rw [hlr.1, hlr.2]
    _ = liftCornerOp p.val q.val * (p.val * a.val * p.val) * liftCornerOp p.val q.val := by
        simp only [mul_assoc]

/-- Every nonzero corner of a Type $\mathrm{II}_1$ von Neumann algebra is Type $\mathrm{II}_1$. -/
theorem isTypeII1_cornerVonNeumannAlgebra {M : VonNeumannAlgebra H} (hM : M.IsTypeII1)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    (cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)).IsTypeII1 := by
  let emb := cornerEmbed M p.property (isStarProjection_coe hp)
  have hemb_one : emb 1 = p := Subtype.ext (liftCornerOp_one (isStarProjection_coe hp))
  rw [isTypeII1_iff]
  refine ⟨nontrivial_iff.mpr ⟨1, 0, fun h ↦ hp0 (by rw [← hemb_one, h, map_zero])⟩,
    hM.isFinite.cornerVonNeumannAlgebra hp, fun q hq ↦ ?_⟩
  have hq'_ab : StarProjection.IsAbelianProjection (emb q) := by
    rw [StarProjection.isAbelianProjection_iff]
    refine ⟨⟨by rw [IsIdempotentElem, ← map_mul, hq.isStarProjection.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, hq.isStarProjection.isSelfAdjoint.star_eq]⟩,
      fun x y ↦ ?_⟩
    let cx : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) :=
      ⟨compressOp p.val x.val, compressOp_mem_cornerVonNeumannAlgebra p.property
          (isStarProjection_coe hp) x.property⟩
    let cy : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) :=
      ⟨compressOp p.val y.val, compressOp_mem_cornerVonNeumannAlgebra p.property
          (isStarProjection_coe hp) y.property⟩
    have hcomm := congrArg (cornerEmbed M p.property (isStarProjection_coe hp))
        (hq.corner_mul_comm cx cy)
    rw [cornerEmbed_mul_compressOp hp q x, cornerEmbed_mul_compressOp hp q y,
      ← map_mul, ← map_mul]
    exact hcomm
  exact cornerEmbed_injective M p.property (isStarProjection_coe hp)
    (by rw [map_zero]; exact hM.eq_zero_of_isAbelianProjection hq'_ab)


/-- Every Type $\mathrm{II}_1$ von Neumann algebra has no finite Type $\mathrm{I}$ direct
summand. -/
theorem IsTypeII1.hasNoTypeIFiniteSummand {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) :
    M.HasNoTypeIFiniteSummand := by
  rw [hasNoTypeIFiniteSummand_iff]
  intro z hz hz0 n hIn
  have hII1 := isTypeII1_cornerVonNeumannAlgebra hM hz.isStarProjection hz0
  obtain ⟨_, hnt, e, hab, _, _, hsum⟩ := isTypeIn_iff.mp hIn
  have hall0 : ∀ i : Fin n, e i = 0 := fun i ↦ hII1.eq_zero_of_isAbelianProjection (hab i)
  have h01 :
      (0 : cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)) =
          1 := by
    rw [← hsum]; simp [hall0]
  have _ := hnt
  exact zero_ne_one h01

/-- A linear map $\tau : M \to Z(M)$ is a **normal faithful center-valued trace** if it is unital,
positive, faithful on $x^* x$, tracial, $Z(M)$-modular, contractive, $*$-preserving, and normal
(order-continuous on directed families of projections). -/
def IsCenterValuedTrace (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] M.center) : Prop :=
  τ 1 = 1 ∧
  (∀ x : M, 0 ≤ x → 0 ≤ τ x) ∧
  (∀ x : M, τ (star x * x) = 0 → x = 0) ∧
  (∀ x y : M, τ (x * y) = τ (y * x)) ∧
  (∀ (z : M.center) (x : M), τ (⟨z.val, M.center_le z.property⟩ * x) = z * τ x) ∧
  (∀ x : M, ‖τ x‖ ≤ ‖x‖) ∧
  (∀ x : M, τ (star x) = star (τ x)) ∧
  (∀ (S : Set M) (q₀ : M) (c : M.center), S.Nonempty → (∀ q ∈ S, IsStarProjection q) →
    DirectedOn StarProjection.ProjLe S → IsStarProjection q₀ →
    (∀ q ∈ S, StarProjection.ProjLe q q₀) →
    (∀ r : M, IsStarProjection r → (∀ q ∈ S, StarProjection.ProjLe q r) →
      StarProjection.ProjLe q₀ r) →
    (∀ q ∈ S, τ q ≤ c) → τ q₀ ≤ c)

/-- Definitional unfolding of `VonNeumannAlgebra.IsCenterValuedTrace`. -/
theorem isCenterValuedTrace_def (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] M.center) :
    IsCenterValuedTrace M τ =
      (τ 1 = 1 ∧
        (∀ x : M, 0 ≤ x → 0 ≤ τ x) ∧
        (∀ x : M, τ (star x * x) = 0 → x = 0) ∧
        (∀ x y : M, τ (x * y) = τ (y * x)) ∧
        (∀ (z : M.center) (x : M), τ (⟨z.val, M.center_le z.property⟩ * x) = z * τ x) ∧
        (∀ x : M, ‖τ x‖ ≤ ‖x‖) ∧
        (∀ x : M, τ (star x) = star (τ x)) ∧
        (∀ (S : Set M) (q₀ : M) (c : M.center), S.Nonempty → (∀ q ∈ S, IsStarProjection q) →
          DirectedOn StarProjection.ProjLe S → IsStarProjection q₀ →
          (∀ q ∈ S, StarProjection.ProjLe q q₀) →
          (∀ r : M, IsStarProjection r → (∀ q ∈ S, StarProjection.ProjLe q r) →
            StarProjection.ProjLe q₀ r) →
          (∀ q ∈ S, τ q ≤ c) → τ q₀ ≤ c)) := by
  rw [IsCenterValuedTrace]

/-- Characterization of `VonNeumannAlgebra.IsCenterValuedTrace`. -/
@[grind =] theorem isCenterValuedTrace_iff {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center} :
    IsCenterValuedTrace M τ ↔
      τ 1 = 1 ∧
      (∀ x : M, 0 ≤ x → 0 ≤ τ x) ∧
      (∀ x : M, τ (star x * x) = 0 → x = 0) ∧
      (∀ x y : M, τ (x * y) = τ (y * x)) ∧
      (∀ (z : M.center) (x : M), τ (⟨z.val, M.center_le z.property⟩ * x) = z * τ x) ∧
      (∀ x : M, ‖τ x‖ ≤ ‖x‖) ∧
      (∀ x : M, τ (star x) = star (τ x)) ∧
      (∀ (S : Set M) (q₀ : M) (c : M.center), S.Nonempty → (∀ q ∈ S, IsStarProjection q) →
        DirectedOn StarProjection.ProjLe S → IsStarProjection q₀ →
        (∀ q ∈ S, StarProjection.ProjLe q q₀) →
        (∀ r : M, IsStarProjection r → (∀ q ∈ S, StarProjection.ProjLe q r) →
          StarProjection.ProjLe q₀ r) →
        (∀ q ∈ S, τ q ≤ c) → τ q₀ ≤ c) := by
  rw [isCenterValuedTrace_def]

/-- A center-valued trace maps `1` to `1`. -/
theorem IsCenterValuedTrace.map_one {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) : τ 1 = 1 := (isCenterValuedTrace_iff.mp hτ).1

/-- A center-valued trace maps positive elements to positive central elements. -/
theorem IsCenterValuedTrace.map_nonneg {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) {x : M} (hx : 0 ≤ x) : 0 ≤ τ x :=
  (isCenterValuedTrace_iff.mp hτ).2.1 x hx

/-- A center-valued trace is order-preserving. -/
theorem IsCenterValuedTrace.map_mono {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) {x y : M} (hxy : x ≤ y) : τ x ≤ τ y := by
  have hsub : 0 ≤ τ (y - x) := hτ.map_nonneg (sub_nonneg.mpr hxy)
  rw [map_sub] at hsub
  exact sub_nonneg.mp hsub

/-- A center-valued trace is faithful on $x^* x$. -/
theorem IsCenterValuedTrace.eq_zero_of_map_star_mul_self {M : VonNeumannAlgebra H}
    {τ : M →ₗ[ℂ] M.center} (hτ : IsCenterValuedTrace M τ) {x : M} (hx : τ (star x * x) = 0) :
    x = 0 := (isCenterValuedTrace_iff.mp hτ).2.2.1 x hx

/-- A center-valued trace satisfies $\tau(xy) = \tau(yx)$. -/
theorem IsCenterValuedTrace.map_mul_comm {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) (x y : M) : τ (x * y) = τ (y * x) :=
  (isCenterValuedTrace_iff.mp hτ).2.2.2.1 x y

/-- A center-valued trace is left $Z(M)$-linear. -/
theorem IsCenterValuedTrace.map_center_mul {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) (z : M.center) (x : M) :
    τ (⟨z.val, M.center_le z.property⟩ * x) = z * τ x :=
  (isCenterValuedTrace_iff.mp hτ).2.2.2.2.1 z x

/-- A center-valued trace is contractive. -/
theorem IsCenterValuedTrace.norm_map_le {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) (x : M) : ‖τ x‖ ≤ ‖x‖ :=
  (isCenterValuedTrace_iff.mp hτ).2.2.2.2.2.1 x

/-- A center-valued trace preserves the $*$-involution. -/
theorem IsCenterValuedTrace.map_star {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) (x : M) : τ (star x) = star (τ x) :=
  (isCenterValuedTrace_iff.mp hτ).2.2.2.2.2.2.1 x

/-- Normality (directed supremum upper-bound preservation) of a center-valued trace. -/
theorem IsCenterValuedTrace.map_sup_le {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) {S : Set M} {q₀ : M} {c : M.center}
    (hSne : S.Nonempty) (hSproj : ∀ q ∈ S, IsStarProjection q)
    (hSdir : DirectedOn StarProjection.ProjLe S) (hq₀ : IsStarProjection q₀)
    (hub : ∀ q ∈ S, StarProjection.ProjLe q q₀)
    (hlub : ∀ r : M, IsStarProjection r → (∀ q ∈ S, StarProjection.ProjLe q r) →
      StarProjection.ProjLe q₀ r)
    (hbound : ∀ q ∈ S, τ q ≤ c) : τ q₀ ≤ c :=
  (isCenterValuedTrace_iff.mp hτ).2.2.2.2.2.2.2 S q₀ c hSne hSproj hSdir hq₀ hub hlub hbound

/-- A center-valued trace is invariant under unitary conjugation. -/
theorem IsCenterValuedTrace.map_conj_unitary {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) {u : M} (hu : u ∈ unitary M) (x : M) :
    τ (u * x * star u) = τ x := by
  rw [hτ.map_mul_comm (u * x) (star u), ← mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]

/-- A center-valued trace assigns equal values to Murray--von Neumann equivalent projections. -/
theorem IsCenterValuedTrace.map_eq_of_murrayVonNeumannEquiv {M : VonNeumannAlgebra H}
    {τ : M →ₗ[ℂ] M.center} (hτ : IsCenterValuedTrace M τ) {p q : M}
    (h : StarProjection.MurrayVonNeumannEquiv p q) : τ p = τ q := by
  obtain ⟨v, hvp, hvq⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp h
  rw [← hvp, ← hvq, hτ.map_mul_comm]

/-- A center-valued trace acts as the identity on the center `M.center`. -/
theorem IsCenterValuedTrace.eq_self_of_mem_center {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) (z : M.center) :
    τ ⟨z.val, M.center_le z.property⟩ = z := by
  have h1 : (⟨z.val, M.center_le z.property⟩ : M) = ⟨z.val, M.center_le z.property⟩ * 1 :=
      (mul_one _).symm
  rw [h1, hτ.map_center_mul, hτ.map_one, mul_one]

/-- Every $*$-projection has nonnegative center-valued trace. -/
theorem IsCenterValuedTrace.isStarProjection_map_nonneg {M : VonNeumannAlgebra H}
    {τ : M →ₗ[ℂ] M.center} (hτ : IsCenterValuedTrace M τ) {p : M} (hp : IsStarProjection p) :
    0 ≤ τ p := by
  have hpp : p = star p * p := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  rw [hpp]
  exact hτ.map_nonneg (star_mul_self_nonneg p)

/-- If $q \le p$ are $*$-projections, then $\tau(q) \le \tau(p)$. -/
theorem IsCenterValuedTrace.map_le_of_projLe {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) {q p : M} (hq : IsStarProjection q) (hp : IsStarProjection p)
    (hqp : StarProjection.ProjLe q p) : τ q ≤ τ p := by
  have hsub : IsStarProjection (p - q) := hqp.isStarProjection_sub hq hp
  have hnn : 0 ≤ τ (p - q) := hτ.isStarProjection_map_nonneg hsub
  rw [map_sub] at hnn
  exact sub_nonneg.mp hnn

/-- Any concrete von Neumann algebra admitting a faithful center-valued trace is finite. -/
theorem IsCenterValuedTrace.isFinite {M : VonNeumannAlgebra H} {τ : M →ₗ[ℂ] M.center}
    (hτ : IsCenterValuedTrace M τ) : (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) := by
  rw [isFinite_iff, StarProjection.isFiniteProjection_iff]
  refine ⟨.one M, fun q hq hq1 heq ↦ ?_⟩
  have hr : IsStarProjection (1 - q) := hq1.isStarProjection_sub hq (.one M)
  have hrr : star (1 - q) * (1 - q) = 1 - q := by
    rw [hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq]
  have h0 : τ (star (1 - q) * (1 - q)) = 0 := by
    rw [hrr, map_sub, hτ.map_eq_of_murrayVonNeumannEquiv heq, sub_self]
  have hsub : 1 - q = 0 := hτ.eq_zero_of_map_star_mul_self h0
  exact (sub_eq_zero.mp hsub).symm

end TypePredicates

/-! ### Section 3: Projection Lattice Suprema and Maximal Abelian Subalgebras -/

section ProjSupAndMasa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed linear span of the ranges of all operators in a set `S : Set M`. -/
def projSupSubmodule {M : VonNeumannAlgebra H} (S : Set M) : Submodule ℂ H :=
  (⨆ q ∈ S, LinearMap.range (q : H →L[ℂ] H).toLinearMap).topologicalClosure

/-- Completeness of `projSupSubmodule S`. -/
instance instCompleteSpaceProjSupSubmodule {M : VonNeumannAlgebra H} (S : Set M) :
    CompleteSpace (projSupSubmodule S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Orthogonal projection instance on `projSupSubmodule S`. -/
instance instHasOrthogonalProjectionProjSupSubmodule {M : VonNeumannAlgebra H} (S : Set M) :
    (projSupSubmodule S).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (projSupSubmodule S)

private lemma projSupSubmodule_starProjection_mem {M : VonNeumannAlgebra H} {S : Set M} :
    (projSupSubmodule S).starProjection ∈ M := by
  suffices h : (projSupSubmodule S).starProjection ∈ M.commutant.commutant by
    rwa [M.commutant_commutant] at h
  rw [mem_commutant_iff]
  intro B hB
  have hinv : ∀ C : H →L[ℂ] H, C ∈ M.commutant →
      ∀ x ∈ projSupSubmodule S, C x ∈ projSupSubmodule S := by
    intro C hC x hx
    have hpre : (⨆ q ∈ S, LinearMap.range (q : H →L[ℂ] H).toLinearMap) ≤
        (projSupSubmodule S).comap C.toLinearMap := by
      refine iSup₂_le fun q hq ↦ ?_
      rintro _ ⟨v, rfl⟩
      change C ((q : H →L[ℂ] H) v) ∈ projSupSubmodule S
      have hcomm : C * (q : H →L[ℂ] H) = (q : H →L[ℂ] H) * C :=
        (mem_commutant_iff.mp hC q.val q.property).symm
      have hCv : C ((q : H →L[ℂ] H) v) = (q : H →L[ℂ] H) (C v) :=
        congrArg (fun T : H →L[ℂ] H ↦ T v) hcomm
      rw [hCv]
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq ⟨C v, rfl⟩))
    have hclosed : IsClosed (((projSupSubmodule S).comap C.toLinearMap : Submodule ℂ H) : Set H) :=
      (Submodule.isClosed_topologicalClosure _).preimage C.continuous
    exact (Submodule.topologicalClosure_minimal _ hpre hclosed) hx
  have hBinv : ∀ x ∈ projSupSubmodule S, B x ∈ projSupSubmodule S := hinv B hB
  have hBsinv : ∀ x ∈ projSupSubmodule S, star B x ∈ projSupSubmodule S :=
    hinv (star B) (star_mem hB)
  have hproj : IsStarProjection (projSupSubmodule S).starProjection :=
    isStarProjection_starProjection
  have hcomm : Commute B (projSupSubmodule S).starProjection := by
    rw [Commute, SemiconjBy]
    ext v
    have h1 : B ((projSupSubmodule S).starProjection v) =
        (projSupSubmodule S).starProjection (B ((projSupSubmodule S).starProjection v)) :=
      ((Submodule.starProjection_eq_self_iff (K := projSupSubmodule S)).mpr
        (hBinv _ (Submodule.starProjection_apply_mem (projSupSubmodule S) v))).symm
    have h2 : (projSupSubmodule S).starProjection (B (v - (projSupSubmodule S).starProjection v)) =
        0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      intro w hw
      have hw' : star B w ∈ projSupSubmodule S := hBsinv w hw
      have horth : ⟪star B w, v - (projSupSubmodule S).starProjection v⟫_ℂ = 0 := by
        have hmem : v - (projSupSubmodule S).starProjection v ∈ (projSupSubmodule S)ᗮ := by
          rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub]
          have hidem : (projSupSubmodule S).starProjection
              ((projSupSubmodule S).starProjection v) = (projSupSubmodule S).starProjection v :=
            congrArg (fun T : H →L[ℂ] H ↦ T v) hproj.isIdempotentElem.eq
          rw [hidem, sub_self]
        have h0 := (Submodule.mem_orthogonal' _ _).mp hmem (star B w) hw'
        rw [← inner_conj_symm, h0, map_zero]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at horth
      exact horth
    change B ((projSupSubmodule S).starProjection v) = (projSupSubmodule S).starProjection (B v)
    calc B ((projSupSubmodule S).starProjection v)
        = (projSupSubmodule S).starProjection (B ((projSupSubmodule S).starProjection v)) := h1
      _ = (projSupSubmodule S).starProjection (B ((projSupSubmodule S).starProjection v)) +
            (projSupSubmodule S).starProjection
              (B (v - (projSupSubmodule S).starProjection v)) := by rw [h2, add_zero]
      _ = (projSupSubmodule S).starProjection
            (B ((projSupSubmodule S).starProjection v +
              (v - (projSupSubmodule S).starProjection v))) := by rw [← map_add, ← map_add]
      _ = (projSupSubmodule S).starProjection (B v) := by rw [add_sub_cancel]
  exact hcomm.eq

/-- The lattice supremum projection $\bigvee_{q \in S} q \in M$ of an arbitrary set `S : Set M`
of $*$-projections in `M`, realized as the orthogonal projection onto `projSupSubmodule S`. -/
noncomputable def projSupSet {M : VonNeumannAlgebra H} (S : Set M) : M :=
  ⟨(projSupSubmodule S).starProjection, projSupSubmodule_starProjection_mem⟩

/-- Definitional unfolding of `VonNeumannAlgebra.projSupSet`. -/
theorem projSupSet_def {M : VonNeumannAlgebra H} (S : Set M) :
    (projSupSet S : H →L[ℂ] H) = (projSupSubmodule S).starProjection := by
  rw [projSupSet]

/-- `projSupSet S` is a $*$-projection in `M`. -/
theorem isStarProjection_projSupSet {M : VonNeumannAlgebra H} (S : Set M) :
    IsStarProjection (projSupSet S) := by
  have hp : IsStarProjection (projSupSubmodule S).starProjection := isStarProjection_starProjection
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · change (projSupSubmodule S).starProjection * (projSupSubmodule S).starProjection =
      (projSupSubmodule S).starProjection
    exact hp.isIdempotentElem.eq
  · change star (projSupSubmodule S).starProjection = (projSupSubmodule S).starProjection
    exact hp.isSelfAdjoint.star_eq

/-- Every $*$-projection `q ∈ S` lies below `projSupSet S`. -/
theorem projLe_projSupSet {M : VonNeumannAlgebra H} {S : Set M} {q : M} (hqS : q ∈ S)
    (hq : IsStarProjection q) : StarProjection.ProjLe q (projSupSet S) := by
  have hmul : projSupSet S * q = q := by
    apply Subtype.ext; ext x
    change (projSupSubmodule S).starProjection ((q : H →L[ℂ] H) x) = (q : H →L[ℂ] H) x
    exact (Submodule.starProjection_eq_self_iff (K := projSupSubmodule S)).mpr
      (Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hqS ⟨x, rfl⟩)))
  rw [StarProjection.projLe_iff]
  have hst := congrArg star hmul
  simpa [star_mul, hq.isSelfAdjoint.star_eq,
    (isStarProjection_projSupSet S).isSelfAdjoint.star_eq] using hst

/-- `projSupSet S` is the least upper bound of `S` among $*$-projections in `M`. -/
theorem projSupSet_projLe {M : VonNeumannAlgebra H} {S : Set M} {r : M}
    (hSproj : ∀ q ∈ S, IsStarProjection q) (hr : IsStarProjection r)
    (hub : ∀ q ∈ S, StarProjection.ProjLe q r) :
    StarProjection.ProjLe (projSupSet S) r := by
  have hrange_le : projSupSubmodule S ≤ LinearMap.range (r : H →L[ℂ] H).toLinearMap := by
    have hpre : (⨆ q ∈ S, LinearMap.range (q : H →L[ℂ] H).toLinearMap) ≤
        LinearMap.range (r : H →L[ℂ] H).toLinearMap := by
      refine iSup₂_le fun q hqS ↦ ?_
      rintro _ ⟨x, rfl⟩
      have hrq : r * q = q := (hub q hqS).mul_eq_right (hSproj q hqS) hr
      exact ⟨(q : H →L[ℂ] H) x, congrArg (fun T : M ↦ (T : H →L[ℂ] H) x) hrq⟩
    have hclosed : IsClosed (LinearMap.range (r : H →L[ℂ] H).toLinearMap : Set H) := by
      have heq : (LinearMap.range (r : H →L[ℂ] H).toLinearMap : Set H) =
          (LinearMap.ker (1 - (r : H →L[ℂ] H)).toLinearMap : Set H) := by
        ext v
        simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero]
        constructor
        · rintro ⟨x, rfl⟩
          have hr2 : (r : H →L[ℂ] H) ((r : H →L[ℂ] H) x) = (r : H →L[ℂ] H) x :=
            congrArg (fun T : M ↦ (T : H →L[ℂ] H) x) hr.isIdempotentElem.eq
          exact hr2.symm
        · intro hv; exact ⟨v, hv.symm⟩
      rw [heq]
      exact (isClosed_singleton (x := (0 : H))).preimage (1 - (r : H →L[ℂ] H)).continuous
    exact Submodule.topologicalClosure_minimal _ hpre hclosed
  have hmul : r * projSupSet S = projSupSet S := by
    apply Subtype.ext; ext x
    obtain ⟨y, hy⟩ := hrange_le (Submodule.starProjection_apply_mem (projSupSubmodule S) x)
    change (r : H →L[ℂ] H) ((projSupSubmodule S).starProjection x) =
      (projSupSubmodule S).starProjection x
    rw [← hy]
    exact congrArg (fun T : M ↦ (T : H →L[ℂ] H) y) hr.isIdempotentElem.eq
  rw [StarProjection.projLe_iff]
  have hst := congrArg star hmul
  simpa [star_mul, hr.isSelfAdjoint.star_eq,
    (isStarProjection_projSupSet S).isSelfAdjoint.star_eq] using hst

/-- Strong-operator approximation of `projSupSet S` by elements of a nonempty `ProjLe`-directed
set `S` of $*$-projections: for every vector `ξ : H` and `ε > 0`, there is `q₀ ∈ S` such that
`‖(projSupSet S) ξ - q ξ‖ < ε` for every `q ∈ S` with `ProjLe q₀ q`. -/
theorem exists_proj_apply_dist_lt_of_directedOn {M : VonNeumannAlgebra H} {S : Set M}
    (hSne : S.Nonempty) (hSproj : ∀ q ∈ S, IsStarProjection q)
    (hSdir : DirectedOn StarProjection.ProjLe S) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ ∈ S, ∀ q ∈ S, StarProjection.ProjLe q₀ q →
      ‖((projSupSet S : M) : H →L[ℂ] H) ξ - (q : H →L[ℂ] H) ξ‖ < ε := by
  have hmem : ((projSupSet S : M) : H →L[ℂ] H) ξ ∈
      closure ((⨆ q ∈ S, LinearMap.range (q : H →L[ℂ] H).toLinearMap : Submodule ℂ H) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact Submodule.starProjection_apply_mem (projSupSubmodule S) ξ
  obtain ⟨v, hv, hv_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  have hv_in_single : ∃ q₀ ∈ S, v ∈ LinearMap.range (q₀ : H →L[ℂ] H).toLinearMap := by
    let U : Set H := ⋃ q ∈ S, (LinearMap.range (q : H →L[ℂ] H).toLinearMap : Set H)
    have hU_sub : ∃ K : Submodule ℂ H, (K : Set H) = U := by
      refine ⟨{
        carrier := U
        add_mem' := fun {a b} ha hb ↦ by
          simp only [U, Set.mem_iUnion, SetLike.mem_coe] at ha hb ⊢
          obtain ⟨q₁, hq₁, ha₁⟩ := ha
          obtain ⟨q₂, hq₂, hb₂⟩ := hb
          obtain ⟨q₃, hq₃, h13, h23⟩ := hSdir q₁ hq₁ q₂ hq₂
          refine ⟨q₃, hq₃, Submodule.add_mem _ ?_ ?_⟩
          · obtain ⟨x, rfl⟩ := ha₁
            exact ⟨(q₁ : H →L[ℂ] H) x,
              congrArg (fun T : M ↦ (T : H →L[ℂ] H) x)
                (h13.mul_eq_right (hSproj q₁ hq₁) (hSproj q₃ hq₃))⟩
          · obtain ⟨x, rfl⟩ := hb₂
            exact ⟨(q₂ : H →L[ℂ] H) x,
              congrArg (fun T : M ↦ (T : H →L[ℂ] H) x)
                (h23.mul_eq_right (hSproj q₂ hq₂) (hSproj q₃ hq₃))⟩
        zero_mem' := by
          obtain ⟨q₁, hq₁⟩ := hSne
          exact Set.mem_iUnion₂.mpr ⟨q₁, hq₁, Submodule.zero_mem _⟩
        smul_mem' := fun c {a} ha ↦ by
          simp only [U, Set.mem_iUnion, SetLike.mem_coe] at ha ⊢
          obtain ⟨q₁, hq₁, ha₁⟩ := ha
          exact ⟨q₁, hq₁, Submodule.smul_mem _ c ha₁⟩ }, rfl⟩
    obtain ⟨K, hK⟩ := hU_sub
    have hle : (⨆ q ∈ S, LinearMap.range (q : H →L[ℂ] H).toLinearMap) ≤ K := by
      refine iSup₂_le fun q hq x hx ↦ ?_
      change x ∈ (K : Set H)
      rw [hK]
      exact Set.mem_iUnion₂.mpr ⟨q, hq, hx⟩
    have hvK : v ∈ (K : Set H) := hle hv
    rw [hK] at hvK
    simpa [U] using hvK
  obtain ⟨q₀, hq₀S, x₀, hx₀⟩ := hv_in_single
  refine ⟨q₀, hq₀S, fun q hqS hq₀q ↦ ?_⟩
  have hqv : (q : H →L[ℂ] H) v = v := by
    rw [← hx₀]
    have hqq₀ : q * q₀ = q₀ := hq₀q.mul_eq_right (hSproj q₀ hq₀S) (hSproj q hqS)
    exact congrArg (fun T : M ↦ (T : H →L[ℂ] H) x₀) hqq₀
  have hpv : ((projSupSet S : M) : H →L[ℂ] H) v = v := by
    rw [← hx₀]
    have hpq₀ : projSupSet S * q₀ = q₀ :=
      (projLe_projSupSet hq₀S (hSproj q₀ hq₀S)).mul_eq_right
        (hSproj q₀ hq₀S) (isStarProjection_projSupSet S)
    exact congrArg (fun T : M ↦ (T : H →L[ℂ] H) x₀) hpq₀
  have hdiff : ((projSupSet S : M) : H →L[ℂ] H) ξ - (q : H →L[ℂ] H) ξ =
      ((projSupSet S - q : M) : H →L[ℂ] H) (((projSupSet S : M) : H →L[ℂ] H) ξ - v) := by
    have hqp : StarProjection.ProjLe q (projSupSet S) := projLe_projSupSet hqS (hSproj q hqS)
    have hqp_mul : q * projSupSet S = q := StarProjection.projLe_iff.mp hqp
    have hp2 : projSupSet S * projSupSet S = projSupSet S :=
      (isStarProjection_projSupSet S).isIdempotentElem.eq
    change ((projSupSet S : M) : H →L[ℂ] H) ξ - (q : H →L[ℂ] H) ξ =
      ((projSupSet S : M) : H →L[ℂ] H) (((projSupSet S : M) : H →L[ℂ] H) ξ - v) -
        (q : H →L[ℂ] H) (((projSupSet S : M) : H →L[ℂ] H) ξ - v)
    rw [map_sub, map_sub, hpv, hqv]
    have h1 : ((projSupSet S : M) : H →L[ℂ] H) (((projSupSet S : M) : H →L[ℂ] H) ξ) =
        ((projSupSet S : M) : H →L[ℂ] H) ξ :=
      congrArg (fun T : M ↦ (T : H →L[ℂ] H) ξ) hp2
    have h2 : (q : H →L[ℂ] H) (((projSupSet S : M) : H →L[ℂ] H) ξ) = (q : H →L[ℂ] H) ξ :=
      congrArg (fun T : M ↦ (T : H →L[ℂ] H) ξ) hqp_mul
    rw [h1, h2]; abel
  have hpq_proj : IsStarProjection (projSupSet S - q) :=
    (projLe_projSupSet hqS (hSproj q hqS)).isStarProjection_sub (hSproj q hqS)
      (isStarProjection_projSupSet S)
  have hnorm_le_one : ‖((projSupSet S - q : M) : H →L[ℂ] H)‖ ≤ 1 := by
    have hsq : ‖projSupSet S - q‖ * ‖projSupSet S - q‖ = ‖projSupSet S - q‖ := by
      calc ‖projSupSet S - q‖ * ‖projSupSet S - q‖
          = ‖star (projSupSet S - q) * (projSupSet S - q)‖ :=
            (CStarRing.norm_star_mul_self (x := projSupSet S - q)).symm
        _ = ‖(projSupSet S - q) * (projSupSet S - q)‖ := by rw [hpq_proj.isSelfAdjoint.star_eq]
        _ = ‖projSupSet S - q‖ := by rw [hpq_proj.isIdempotentElem.eq]
    change ‖projSupSet S - q‖ ≤ 1
    nlinarith [norm_nonneg (projSupSet S - q)]
  rw [hdiff]
  calc ‖((projSupSet S - q : M) : H →L[ℂ] H) (((projSupSet S : M) : H →L[ℂ] H) ξ - v)‖
      ≤ ‖((projSupSet S - q : M) : H →L[ℂ] H)‖ * ‖((projSupSet S : M) : H →L[ℂ] H) ξ - v‖ :=
        ((projSupSet S - q : M) : H →L[ℂ] H).le_opNorm _
    _ ≤ 1 * ‖((projSupSet S : M) : H →L[ℂ] H) ξ - v‖ :=
        mul_le_mul_of_nonneg_right hnorm_le_one (norm_nonneg _)
    _ = dist (((projSupSet S : M) : H →L[ℂ] H) ξ) v := by rw [one_mul, dist_eq_norm]
    _ < ε := hv_dist

/-- Every abelian von Neumann subalgebra `A₀ ≤ M` is contained in a maximal abelian self-adjoint
subalgebra (MASA) `A` of `M`. -/
theorem exists_masa_ge_of_isAbelian {M A₀ : VonNeumannAlgebra H} (hA₀M : A₀ ≤ M)
    (hA₀ : A₀.IsAbelian) :
    ∃ A : VonNeumannAlgebra H, A₀ ≤ A ∧ IsMaximalAbelianSubalgebra M A := by
  let S : Set (VonNeumannAlgebra H) := { B | A₀ ≤ B ∧ B ≤ M ∧ B.IsAbelian }
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ B₀ ∈ c, ∃ ub ∈ S, ∀ B ∈ c, B ≤ ub := by
    intro c hcS hch B₀ hB₀c
    let U : Set (H →L[ℂ] H) := ⋃ B ∈ c, (B : Set (H →L[ℂ] H))
    let ub : VonNeumannAlgebra H := adjoin U
    have hU_le_M : U ⊆ (M : Set (H →L[ℂ] H)) := by
      rintro x hx
      obtain ⟨B, hBc, hxB⟩ := Set.mem_iUnion₂.mp hx
      exact (hcS hBc).2.1 hxB
    have hub_le_M : ub ≤ M := adjoin_le_iff.mpr hU_le_M
    have hB_le_ub : ∀ B ∈ c, B ≤ ub := fun B hBc x hx ↦
      subset_adjoin U (Set.mem_iUnion₂.mpr ⟨B, hBc, hx⟩)
    have hA₀_le_ub : A₀ ≤ ub := (hcS hB₀c).1.trans (hB_le_ub B₀ hB₀c)
    have hub_ab : ub.IsAbelian := by
      rw [isAbelian_iff]
      have hU_comm : U ⊆ (ub.commutant : Set (H →L[ℂ] H)) := by
        intro x hx
        obtain ⟨B₁, hB₁c, hxB₁⟩ := Set.mem_iUnion₂.mp hx
        have hB₁_le_U' : U ⊆ (B₁.commutant : Set (H →L[ℂ] H)) := by
          intro y hy
          obtain ⟨B₂, hB₂c, hyB₂⟩ := Set.mem_iUnion₂.mp hy
          change y ∈ B₁.commutant
          rw [mem_commutant_iff]
          intro z hz
          rcases hch.total hB₁c hB₂c with h12 | h21
          · exact ((hcS hB₂c).2.2.comm hyB₂ (h12 hz)).symm
          · exact ((hcS hB₁c).2.2.comm (h21 hyB₂) hz).symm
        have hub_le_B₁' : ub ≤ B₁.commutant := adjoin_le_iff.mpr hB₁_le_U'
        exact (commutant_le_commutant hub_le_B₁') (by rw [B₁.commutant_commutant]; exact hxB₁)
      exact adjoin_le_iff.mpr hU_comm
    exact ⟨ub, ⟨hA₀_le_ub, hub_le_M, hub_ab⟩, hB_le_ub⟩
  obtain ⟨A, hA₀A, hmax⟩ := zorn_le_nonempty₀ S hchain A₀ ⟨le_rfl, hA₀M, hA₀⟩
  have hAS : A ∈ S := hmax.prop
  refine ⟨A, hA₀A, isMaximalAbelianSubalgebra_iff.mpr ⟨hAS.2.1, le_antisymm ?_ ?_⟩⟩
  · intro x hx
    have hxM : x ∈ M := (mem_relCommutant_iff.mp hx).1
    have hxA' : x ∈ A.commutant := (mem_relCommutant_iff.mp hx).2
    let x₁ : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (x + star x)
    let x₂ : H →L[ℂ] H := ((-(2 : ℂ)⁻¹ * Complex.I)) • (x - star x)
    have hsplit : x = x₁ + Complex.I • x₂ := by
      dsimp only [x₁, x₂]
      rw [smul_smul]
      have hI : Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
        calc Complex.I * (-(2 : ℂ)⁻¹ * Complex.I)
            = -(2 : ℂ)⁻¹ * (Complex.I * Complex.I) := by ring
          _ = -(2 : ℂ)⁻¹ * (-1) := by rw [Complex.I_mul_I]
          _ = (2 : ℂ)⁻¹ := by ring
      rw [hI, ← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
      norm_num
    have hsa_mem : ∀ y : H →L[ℂ] H, y ∈ M → y ∈ A.commutant → IsSelfAdjoint y → y ∈ A := by
      intro y hyM hyA' hysa
      let B : VonNeumannAlgebra H := A ⊔ adjoin {y}
      have hAB : A ≤ B := le_sup_left
      have hyB : y ∈ B := (le_sup_right : adjoin {y} ≤ B) (subset_adjoin _ rfl)
      have hBM : B ≤ M := sup_le hAS.2.1 (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyM))
      have hy_comm_self : y ∈ (adjoin {y}).commutant := by
        rw [← SetLike.mem_coe, coe_commutant_adjoin]
        rintro z (rfl | hz)
        · rfl
        · have hstar_eq : star z = y := hz
          have hzy : z = y := by rw [← star_star z, hstar_eq, hysa.star_eq]
          rw [hzy]
      have hBab : B.IsAbelian := by
        rw [isAbelian_iff, commutant_sup]
        have hyA'_le : adjoin {y} ≤ A.commutant :=
          adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyA')
        exact le_inf (sup_le (isAbelian_iff.mp hAS.2.2) hyA'_le)
          (sup_le (le_commutant_comm.mp hyA'_le)
            (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy_comm_self)))
      have hBA : B ≤ A := hmax.le_of_ge ⟨hAS.1.trans hAB, hBM, hBab⟩ hAB
      exact hBA hyB
    have hx₁M : x₁ ∈ M := SMulMemClass.smul_mem _ (add_mem hxM (star_mem hxM))
    have hx₂M : x₂ ∈ M := SMulMemClass.smul_mem _ (sub_mem hxM (star_mem hxM))
    have hx₁A' : x₁ ∈ A.commutant := SMulMemClass.smul_mem _ (add_mem hxA' (star_mem hxA'))
    have hx₂A' : x₂ ∈ A.commutant := SMulMemClass.smul_mem _ (sub_mem hxA' (star_mem hxA'))
    have hx₁_sa : IsSelfAdjoint x₁ := by
      rw [IsSelfAdjoint]; dsimp only [x₁]; rw [star_smul, star_add, star_star, add_comm]; simp
    have hx₂_sa : IsSelfAdjoint x₂ := by
      rw [IsSelfAdjoint]; dsimp only [x₂]
      rw [star_smul, star_sub, star_star, ← neg_sub x (star x), smul_neg]
      simp
    rw [hsplit]
    exact add_mem (hsa_mem x₁ hx₁M hx₁A' hx₁_sa)
      (SMulMemClass.smul_mem _ (hsa_mem x₂ hx₂M hx₂A' hx₂_sa))
  · exact le_inf hAS.2.1 (isAbelian_iff.mp hAS.2.2)

end ProjSupAndMasa

end

end VonNeumannAlgebra
