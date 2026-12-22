module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.Primitive
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Lattice
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Matrix Coalgebras, Divided Power Coalgebras, and Trigonometric Coalgebras

This module constructs the three coordinate coalgebra models over commutative semirings and
commutative rings, proves their coalgebra axioms and cocommutativity criteria, and identifies their
convolution dual algebras (`TauCeti.ConvolutionDual`) and group-like / skew-primitive /
subcoalgebra structures:

1. **Matrix coalgebra (`Coalgebra.MatrixCoalgebra n R`)**: isolates the matrix coalgebra structure
   `Δ(e_{i, j}) = ∑ k, e_{i, k} ⊗ e_{k, j}`, `ε(A) = Matrix.trace A` from `Pi.instCoalgebraStruct`
   on `Matrix n n R`, proves `IsCocomm ↔ Subsingleton n ∨ Subsingleton R`, and builds
   `MatrixCoalgebra.convDualAlgEquiv : TauCeti.ConvolutionDual R (MatrixCoalgebra n R) ≃ₐ[R]
   Matrix n n R`.
2. **Divided power coalgebra (`Coalgebra.DividedPower R`)**: isolates the divided-power coalgebra
   `Δ(x^{(n)}) = ∑_{k = 0}^n x^{(k)} ⊗ x^{(n - k)}`, `ε(x^{(n)}) = δ_{n, 0}` from
   `Finsupp.instCoalgebra` on `ℕ →₀ R`, constructs its coaugmentation `coaugCoalgHom`, group-like
   element `x^{(0)}`, skew-primitive generator `x^{(1)}`, exhausting truncation subcoalgebras
   `truncSubcoalgebra R N`, and `DividedPower.convDualAlgEquiv : TauCeti.ConvolutionDual R
   (DividedPower R) ≃ₐ[R] PowerSeries R`.
3. **Trigonometric coalgebra (`Coalgebra.TrigCoalgebra R`)**: free rank-`2` cocommutative
   `R`-coalgebra on `cosGen R` ($c$) and `sinGen R` ($s$) with `Δ(c) = c ⊗ c - s ⊗ s`,
   `Δ(s) = s ⊗ c + c ⊗ s`, `ε(c) = 1`, `ε(s) = 0`, group-like elements `c ± i • s` when
   `i ^ 2 = -1`, and simplicity (`D = ⊥ ∨ D = ⊤`) over `ℝ`.

## Main declarations

- `Coalgebra.MatrixCoalgebra`, `Coalgebra.MatrixCoalgebra.ofMatrix`,
  `Coalgebra.MatrixCoalgebra.stdBasis`, `Coalgebra.MatrixCoalgebra.basis`,
  `Coalgebra.MatrixCoalgebra.finrank_matrixCoalgebra`, `Coalgebra.MatrixCoalgebra.instCoalgebra`,
  `Coalgebra.MatrixCoalgebra.isCocomm_iff`, `Coalgebra.MatrixCoalgebra.isCocomm_iff_card_le_one`,
  `Coalgebra.MatrixCoalgebra.not_isCocomm_fin_two`,
  `Coalgebra.MatrixCoalgebra.convDualAlgEquiv`: matrix coalgebra, cocommutativity, and dual matrix
  algebra isomorphism.
- `Coalgebra.DividedPower`, `Coalgebra.DividedPower.ofFinsupp`, `Coalgebra.DividedPower.dpBasis`,
  `Coalgebra.DividedPower.coeff`, `Coalgebra.DividedPower.basis`,
  `Coalgebra.DividedPower.instCoalgebra`, `Coalgebra.DividedPower.instIsCocomm`,
  `Coalgebra.DividedPower.coaugCoalgHom`, `Coalgebra.DividedPower.isGroupLikeElem_dpBasis_zero`,
  `Coalgebra.DividedPower.dpBasisZeroGroupLike`,
  `Coalgebra.DividedPower.isSkewPrimitiveElem_dpBasis_one`,
  `Coalgebra.DividedPower.truncSubcoalgebra`, `Coalgebra.DividedPower.iSup_truncSubcoalgebra`,
  `Coalgebra.DividedPower.iUnion_truncSubcoalgebra`,
  `Coalgebra.DividedPower.convDualAlgEquiv`: divided power coalgebra, truncation filtration, and
  formal power series convolution dual isomorphism.
- `Coalgebra.TrigCoalgebra`, `Coalgebra.TrigCoalgebra.cosGen`, `Coalgebra.TrigCoalgebra.sinGen`,
  `Coalgebra.TrigCoalgebra.basis`, `Coalgebra.TrigCoalgebra.finrank_trigCoalgebra`,
  `Coalgebra.TrigCoalgebra.instCoalgebra`, `Coalgebra.TrigCoalgebra.instIsCocomm`,
  `Coalgebra.TrigCoalgebra.isGroupLikeElem_cosGen_add_smul_sinGen`,
  `Coalgebra.TrigCoalgebra.isGroupLikeElem_cosGen_sub_smul_sinGen`,
  `Coalgebra.TrigCoalgebra.not_isGroupLikeElem_trigCoalgebra_real`,
  `Coalgebra.TrigCoalgebra.instIsEmptyGroupLikeTrigCoalgebraReal`,
  `Coalgebra.TrigCoalgebra.finrank_subcoalgebra_ne_one_trigCoalgebra_real`,
  `Coalgebra.TrigCoalgebra.eq_bot_or_eq_top_subcoalgebra_trigCoalgebra_real`: trigonometric
  coalgebra, group-like elements, and simplicity over `ℝ`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

/-! ### 1. Matrix Coalgebras -/

/-- Dedicated carrier for the matrix coalgebra $M_n^c(R)$ on $n \times n$ matrices over $R$,
isolating $\Delta(e_{i, j}) = \sum_k e_{i, k} \otimes e_{k, j}$ and $\varepsilon(A) =
\mathrm{tr}(A)$ from Mathlib's pointwise diagonal `Pi.instCoalgebraStruct` on `Matrix n n R`. -/
@[ext]
structure MatrixCoalgebra (n R : Type*) where
  /-- Underlying $n \times n$ matrix of an element of `MatrixCoalgebra n R`. -/
  toMatrix : Matrix n n R

namespace MatrixCoalgebra

section SMul
variable {n R S : Type*} [SMul S R]

/-- Entrywise scalar multiplication on `Coalgebra.MatrixCoalgebra n R`. -/
instance instSMul : SMul S (MatrixCoalgebra n R) := ⟨fun s A ↦ ⟨s • A.toMatrix⟩⟩

/-- Underlying matrix of a scalar multiple in `Coalgebra.MatrixCoalgebra n R`. -/
@[simp, grind =] theorem smul_toMatrix (s : S) (A : MatrixCoalgebra n R) :
    (s • A).toMatrix = s • A.toMatrix := (rfl)

end SMul

section Semiring
variable {n R : Type*} [Semiring R]

/-- Zero matrix in `Coalgebra.MatrixCoalgebra n R`. -/
instance instZero : Zero (MatrixCoalgebra n R) := ⟨⟨0⟩⟩

/-- Matrix addition on `Coalgebra.MatrixCoalgebra n R`. -/
instance instAdd : Add (MatrixCoalgebra n R) := ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩

/-- Underlying matrix of `0 : Coalgebra.MatrixCoalgebra n R`. -/
@[simp, grind =] theorem zero_toMatrix : (0 : MatrixCoalgebra n R).toMatrix = 0 := (rfl)

/-- Underlying matrix of a sum in `Coalgebra.MatrixCoalgebra n R`. -/
@[simp, grind =] theorem add_toMatrix (A B : MatrixCoalgebra n R) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := (rfl)

/-- Additive commutative monoid structure on `Coalgebra.MatrixCoalgebra n R`. -/
instance instAddCommMonoid : AddCommMonoid (MatrixCoalgebra n R) :=
  Function.Injective.addCommMonoid toMatrix (fun _ _ ↦ MatrixCoalgebra.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Coalgebra.MatrixCoalgebra n R`. -/
instance instModule : Module R (MatrixCoalgebra n R) :=
  Function.Injective.module R ⟨⟨toMatrix, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ MatrixCoalgebra.ext) (fun _ _ ↦ rfl)

variable (n R) in
/-- Canonical `R`-linear equivalence `Matrix n n R ≃ₗ[R] MatrixCoalgebra n R`. -/
def ofMatrix : Matrix n n R ≃ₗ[R] MatrixCoalgebra n R where
  toFun M := ⟨M⟩
  invFun := toMatrix
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv _ := (rfl)
  right_inv _ := (rfl)

/-- Definitional unfolding of `Coalgebra.MatrixCoalgebra.ofMatrix`. -/
theorem ofMatrix_def (M : Matrix n n R) : ofMatrix n R M = ⟨M⟩ := (rfl)

/-- Underlying matrix of `ofMatrix n R M` is `M`. -/
@[simp, grind =] theorem toMatrix_ofMatrix (M : Matrix n n R) : (ofMatrix n R M).toMatrix = M :=
  (rfl)

/-- Inverse of `ofMatrix n R` extracts the underlying matrix `toMatrix`. -/
@[simp, grind =] theorem ofMatrix_symm_apply (A : MatrixCoalgebra n R) :
    (ofMatrix n R).symm A = A.toMatrix := (rfl)

/-- Wrapping `A.toMatrix` via `ofMatrix n R` recovers `A`. -/
@[simp, grind =] theorem ofMatrix_toMatrix (A : MatrixCoalgebra n R) :
    ofMatrix n R A.toMatrix = A := (rfl)

/-- Underlying matrix of a finite sum in `Coalgebra.MatrixCoalgebra n R`. -/
@[simp, grind =] theorem sum_toMatrix {ι : Type*} (s : Finset ι) (f : ι → MatrixCoalgebra n R) :
    (∑ x ∈ s, f x).toMatrix = ∑ x ∈ s, (f x).toMatrix :=
  map_sum (ofMatrix n R).symm f s

/-- Over a nontrivial semiring `R` and nonempty index type `n`, `MatrixCoalgebra n R` is
nontrivial. -/
instance instNontrivial [Nonempty n] [Nontrivial R] : Nontrivial (MatrixCoalgebra n R) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact ⟨⟨ofMatrix n R (Matrix.of fun _ _ ↦ 1), 0,
    fun h ↦ one_ne_zero (congrFun (congrFun (congrArg toMatrix h) i) i)⟩⟩

end Semiring

section Ring
variable {n R : Type*} [Ring R]

/-- Entrywise negation on `Coalgebra.MatrixCoalgebra n R`. -/
instance instNeg : Neg (MatrixCoalgebra n R) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩

/-- Entrywise subtraction on `Coalgebra.MatrixCoalgebra n R`. -/
instance instSub : Sub (MatrixCoalgebra n R) := ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩

/-- Underlying matrix of a negation in `Coalgebra.MatrixCoalgebra n R`. -/
@[simp, grind =] theorem neg_toMatrix (A : MatrixCoalgebra n R) : (-A).toMatrix = -A.toMatrix :=
  (rfl)

/-- Underlying matrix of a difference in `Coalgebra.MatrixCoalgebra n R`. -/
@[simp, grind =] theorem sub_toMatrix (A B : MatrixCoalgebra n R) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := (rfl)

/-- Additive commutative group structure on `Coalgebra.MatrixCoalgebra n R` over a ring `R`. -/
instance instAddCommGroup : AddCommGroup (MatrixCoalgebra n R) :=
  Function.Injective.addCommGroup toMatrix (fun _ _ ↦ MatrixCoalgebra.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Ring

/-- Standard matrix-unit basis element $e_{i, j}$ (`Matrix.single i j 1`) in
`Coalgebra.MatrixCoalgebra n R`. -/
def stdBasis (R : Type*) [CommSemiring R] {n : Type*} [DecidableEq n] (i j : n) :
    MatrixCoalgebra n R :=
  ofMatrix n R (Matrix.single i j 1)

/-- Definitional unfolding of `Coalgebra.MatrixCoalgebra.stdBasis`. -/
theorem stdBasis_def (R : Type*) [CommSemiring R] {n : Type*} [DecidableEq n] (i j : n) :
    stdBasis R i j = ofMatrix n R (Matrix.single i j 1) := (rfl)

/-- Underlying matrix of the matrix-unit generator `stdBasis R i j`. -/
@[simp, grind =] theorem toMatrix_stdBasis (R : Type*) [CommSemiring R] {n : Type*} [DecidableEq n]
    (i j : n) : (stdBasis R i j).toMatrix = Matrix.single i j 1 := (rfl)

/-- Standard `n × n`-indexed `R`-basis `{e_{i, j}}` of `Coalgebra.MatrixCoalgebra n R`. -/
noncomputable def basis (n R : Type*) [CommSemiring R] [Fintype n] :
    Module.Basis (n × n) R (MatrixCoalgebra n R) :=
  (Matrix.stdBasis R n n).map (ofMatrix n R)

/-- Definitional unfolding of `Coalgebra.MatrixCoalgebra.basis`. -/
theorem basis_def (n R : Type*) [CommSemiring R] [Fintype n] :
    basis n R = (Matrix.stdBasis R n n).map (ofMatrix n R) := (rfl)

/-- Evaluation of `Coalgebra.MatrixCoalgebra.basis n R` on a pair `p = (i, j)` gives `stdBasis`. -/
@[simp, grind =] theorem basis_apply {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (p : n × n) : basis n R p = stdBasis R p.1 p.2 := by
  rw [basis_def, Module.Basis.map_apply, Matrix.stdBasis_eq_single, stdBasis_def]

/-- Every element of `Coalgebra.MatrixCoalgebra n R` expands in the standard matrix-unit basis as
`∑ i, ∑ j, A.toMatrix i j • stdBasis R i j`. -/
theorem sum_smul_stdBasis {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A : MatrixCoalgebra n R) : (∑ i : n, ∑ j : n, A.toMatrix i j • stdBasis R i j) = A := by
  ext i j
  simp only [sum_toMatrix, smul_toMatrix, toMatrix_stdBasis, Matrix.smul_single, smul_eq_mul,
    mul_one]
  exact congrFun (congrFun (Matrix.matrix_eq_sum_single A.toMatrix).symm i) j

/-- Coordinates of `A : MatrixCoalgebra n R` in `MatrixCoalgebra.basis n R` are its matrix entries.
-/
@[simp, grind =]
theorem basis_repr_apply {n R : Type*} [CommSemiring R] [Fintype n]
    (A : MatrixCoalgebra n R) (p : n × n) : (basis n R).repr A p = A.toMatrix p.1 p.2 := by
  classical
  have hA : ∑ q : n × n, A.toMatrix q.1 q.2 • basis n R q = A := by
    rw [Fintype.sum_prod_type]; simpa only [basis_apply] using sum_smul_stdBasis A
  conv_lhs => rw [← hA]
  rw [map_sum]
  change (FunLike.evalLinearMap R (n × n →₀ R) p)
    (∑ q : n × n, (basis n R).repr (A.toMatrix q.1 q.2 • basis n R q)) = _
  rw [map_sum]
  simp only [FunLike.evalLinearMap_apply, map_smul, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- `Coalgebra.MatrixCoalgebra n R` is a free `R`-module for any finite index type `n`. -/
instance instModuleFree (n R : Type*) [CommSemiring R] [Finite n] :
    Module.Free R (MatrixCoalgebra n R) := by
  classical
  cases nonempty_fintype n
  exact Module.Free.of_basis (basis n R)

/-- `Coalgebra.MatrixCoalgebra n R` is a finitely generated `R`-module for any finite index type
`n`. -/
instance instModuleFinite (n R : Type*) [CommSemiring R] [Finite n] :
    Module.Finite R (MatrixCoalgebra n R) := by
  classical
  cases nonempty_fintype n
  exact Module.Finite.of_basis (basis n R)

/-- Under `StrongRankCondition R`, the finite rank of `MatrixCoalgebra n R` is `|n| ^ 2`. -/
theorem finrank_matrixCoalgebra (n R : Type*) [CommSemiring R] [StrongRankCondition R]
    [Fintype n] : Module.finrank R (MatrixCoalgebra n R) = Fintype.card n ^ 2 := by
  classical rw [Module.finrank_eq_card_basis (basis n R), Fintype.card_prod, sq]

/-- Two `R`-linear maps out of `MatrixCoalgebra n R` are equal if they agree on all matrix units
`stdBasis R i j`. -/
theorem linearMap_ext {n R M : Type*} [CommSemiring R] [Finite n] [DecidableEq n]
    [AddCommMonoid M] [Module R M] {f g : MatrixCoalgebra n R →ₗ[R] M}
    (h : ∀ i j : n, f (stdBasis R i j) = g (stdBasis R i j)) : f = g := by
  cases nonempty_fintype n
  exact (basis n R).ext fun ⟨i, j⟩ ↦ by simpa using h i j

section Coalgebra
variable {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- `CoalgebraStruct` instance on `Coalgebra.MatrixCoalgebra n R` with comultiplication
$A \mapsto \sum_{i, k, j} A_{i, j} \, e_{i, k} \otimes e_{k, j}$ and counit $\mathrm{tr}(A)$. -/
instance instCoalgebraStruct : CoalgebraStruct R (MatrixCoalgebra n R) where
  comul :=
    { toFun := fun A ↦
        ∑ i : n, ∑ k : n, ∑ j : n, A.toMatrix i j • (stdBasis R i k ⊗ₜ[R] stdBasis R k j)
      map_add' := fun _ _ ↦ by
        simp only [add_toMatrix, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [smul_toMatrix, Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
          Finset.smul_sum] }
  counit := ⟨⟨fun A ↦ Matrix.trace A.toMatrix, fun A B ↦ Matrix.trace_add A.toMatrix B.toMatrix⟩,
    fun r A ↦ Matrix.trace_smul r A.toMatrix⟩

/-- The counit of `A : Coalgebra.MatrixCoalgebra n R` is `Matrix.trace A.toMatrix`. -/
theorem counit_apply (A : MatrixCoalgebra n R) :
    Coalgebra.counit (R := R) A = Matrix.trace A.toMatrix := (rfl)

/-- The counit of `ofMatrix n R M` is `Matrix.trace M`. -/
@[simp, grind =] theorem counit_ofMatrix (M : Matrix n n R) :
    Coalgebra.counit (R := R) (ofMatrix n R M) = Matrix.trace M := (rfl)

/-- Comultiplication formula on an arbitrary element `A : Coalgebra.MatrixCoalgebra n R`. -/
theorem comul_apply (A : MatrixCoalgebra n R) : Coalgebra.comul (R := R) A =
    ∑ i : n, ∑ k : n, ∑ j : n, A.toMatrix i j • (stdBasis R i k ⊗ₜ[R] stdBasis R k j) := (rfl)

/-- Comultiplication formula on `ofMatrix n R M`. -/
@[simp, grind =] theorem comul_ofMatrix (M : Matrix n n R) :
    Coalgebra.comul (R := R) (ofMatrix n R M) =
      ∑ i : n, ∑ k : n, ∑ j : n, M i j • (stdBasis R i k ⊗ₜ[R] stdBasis R k j) := (rfl)

/-- Comultiplication on a matrix-unit generator: $\Delta(e_{i, j}) = \sum_k e_{i, k} \otimes
e_{k, j}$. -/
@[simp, grind =]
theorem comul_stdBasis (i j : n) :
    Coalgebra.comul (R := R) (stdBasis R i j) =
      ∑ k : n, stdBasis R i k ⊗ₜ[R] stdBasis R k j := by
  rw [comul_apply, toMatrix_stdBasis]
  simp only [Matrix.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single j] <;>
      [simp; (intro j' _ hj'; simp [hj'.symm]); (intro hj; exact absurd (Finset.mem_univ j) hj)]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Counit on a matrix-unit generator: $\varepsilon(e_{i, j}) = \delta_{i, j}$. -/
@[simp, grind =]
theorem counit_stdBasis (i j : n) :
    Coalgebra.counit (R := R) (stdBasis R i j) = if i = j then 1 else 0 := by
  rw [counit_apply, toMatrix_stdBasis]
  by_cases h : i = j <;> [subst h; skip] <;> simp [*]

/-- Coassociative, counital `R`-coalgebra structure on `Coalgebra.MatrixCoalgebra n R`. -/
instance instCoalgebra : Coalgebra R (MatrixCoalgebra n R) where
  coassoc := linearMap_ext fun i j ↦ by
    simp only [LinearMap.comp_apply, comul_stdBasis, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, comul_stdBasis, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      LinearEquiv.coe_toLinearMap]
    simp only [_root_.TensorProduct.assoc_tmul]; exact Finset.sum_comm
  rTensor_counit_comp_comul := linearMap_ext fun i j ↦ by
    simp only [LinearMap.comp_apply, comul_stdBasis, map_sum, LinearMap.rTensor_tmul,
      counit_stdBasis, TensorProduct.ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      TensorProduct.mk_apply]
  lTensor_counit_comp_comul := linearMap_ext fun i j ↦ by
    simp only [LinearMap.comp_apply, comul_stdBasis, map_sum, LinearMap.lTensor_tmul,
      counit_stdBasis, TensorProduct.tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      LinearMap.flip_apply, TensorProduct.mk_apply]

/-- The matrix coalgebra $M_n^c(R)$ is cocommutative if and only if $n$ has at most one element or
$R$ is trivial. -/
theorem isCocomm_iff :
    Coalgebra.IsCocomm R (MatrixCoalgebra n R) ↔ Subsingleton n ∨ Subsingleton R := by
  constructor
  · intro h
    by_contra! hnot
    obtain ⟨hn, hR⟩ := hnot
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    have hcomm := Coalgebra.comm_comul R (stdBasis R i j)
    rw [comul_stdBasis, map_sum] at hcomm
    let b2 := (basis n R).tensorProduct (basis n R)
    have hcoord := congrArg
      (fun z ↦ FunLike.evalLinearMap R ((n × n) × (n × n) →₀ R) ((i, i), (i, j)) (b2.repr z))
      hcomm
    simp only [map_sum, FunLike.evalLinearMap_apply, TensorProduct.comm_tmul] at hcoord
    have hb (p q : n) : stdBasis R p q = basis n R (p, q) := (basis_apply (p, q)).symm
    simp_rw [hb] at hcoord
    simp only [b2, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, Prod.mk.injEq, mul_ite, mul_one, mul_zero] at hcoord
    have hlhs : (∑ k : n,
        if i = k ∧ i = j then if True ∧ j = k then (1 : R) else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hij]
    have hrhs : (∑ k : n,
        if True ∧ i = k then if i = k ∧ True then (1 : R) else 0 else 0) = 1 := by
      rw [Finset.sum_eq_single i] <;>
        [simp; (intro k _ hki; simp [hki.symm]); (intro hi; exact absurd (Finset.mem_univ i) hi)]
    rw [hlhs, hrhs] at hcoord
    exact zero_ne_one hcoord
  · rintro (hn | hR)
    · refine ⟨linearMap_ext fun i j ↦ ?_⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, comul_stdBasis, map_sum,
        TensorProduct.comm_tmul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Subsingleton.elim i k, Subsingleton.elim k j]
    · have : Subsingleton (MatrixCoalgebra n R ⊗[R] MatrixCoalgebra n R) := Module.subsingleton R _
      exact ⟨LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- Cardinality form of cocommutativity for `Coalgebra.MatrixCoalgebra n R`: $M_n^c(R)$ is
cocommutative if and only if $|n| \le 1$ or $R$ is trivial. -/
theorem isCocomm_iff_card_le_one :
    Coalgebra.IsCocomm R (MatrixCoalgebra n R) ↔ Fintype.card n ≤ 1 ∨ Subsingleton R := by
  rw [isCocomm_iff, Fintype.card_le_one_iff_subsingleton]

end Coalgebra

/-- Over any nontrivial commutative semiring `R`, the $2 \times 2$ matrix coalgebra
`MatrixCoalgebra (Fin 2) R` is not cocommutative. -/
theorem not_isCocomm_fin_two {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ Coalgebra.IsCocomm R (MatrixCoalgebra (Fin 2) R) := by
  rw [isCocomm_iff_card_le_one]
  rintro (hcard | hsub)
  · exact absurd hcard (by decide)
  · exact not_subsingleton R hsub

private lemma sum_stdBasis_mul {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (i j : n) :
    (∑ i' : n, ∑ j' : n, (stdBasis R i j).toMatrix i' j' * M i' j') = M i j := by
  simp only [toMatrix_stdBasis, Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;>
      [simp; (intro j' _ hj'; simp [hj'.symm]); (intro hj; exact absurd (Finset.mem_univ j) hj)]
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Canonical `R`-algebra isomorphism between `TauCeti.ConvolutionDual R (MatrixCoalgebra n R)` and
the matrix algebra `Matrix n n R`, sending $\varphi \mapsto (\varphi(e_{i, j}))_{i, j \in n}$. -/
noncomputable def convDualAlgEquiv (n R : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] :
    TauCeti.ConvolutionDual R (MatrixCoalgebra n R) ≃ₐ[R] Matrix n n R :=
  AlgEquiv.ofAlgHom
    { toFun := fun φ ↦ Matrix.of fun i j ↦ φ.ofConv (stdBasis R i j)
      map_one' := by
        ext i j; rw [Matrix.of_apply, LinearMap.convOne_apply, counit_stdBasis,
          Algebra.algebraMap_self_apply, Matrix.one_apply]
      map_mul' := fun φ ψ ↦ by ext i j; simp [LinearMap.convMul_apply, comul_stdBasis,
        Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun φ ψ ↦ by ext i j; simp
      commutes' := fun r ↦ by
        ext i j; rw [Matrix.of_apply, LinearMap.convAlgebraMap_apply, counit_stdBasis,
          Algebra.algebraMap_self_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero] }
    { toFun := fun M ↦ WithConv.toConv
        { toFun := fun A ↦ ∑ i : n, ∑ j : n, A.toMatrix i j * M i j
          map_add' := fun A B ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r A ↦ by simp [mul_assoc, Finset.mul_sum] }
      map_one' := WithConv.ofConv_injective <| linearMap_ext fun i j ↦ by
        change (∑ i' : n, ∑ j' : n, (stdBasis R i j).toMatrix i' j' * (1 : Matrix n n R) i' j') = _
        rw [sum_stdBasis_mul, Matrix.one_apply, LinearMap.convOne_apply, counit_stdBasis,
          Algebra.algebraMap_self_apply]
      map_mul' := fun M N ↦ WithConv.ofConv_injective <| linearMap_ext fun i j ↦ by
        change (∑ i' : n, ∑ j' : n, (stdBasis R i j).toMatrix i' j' * (M * N) i' j') = _
        rw [sum_stdBasis_mul, Matrix.mul_apply]
        simp only [LinearMap.convMul_apply, comul_stdBasis, map_sum, _root_.TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← sum_stdBasis_mul M i k, ← sum_stdBasis_mul N k j]; rfl
      map_zero' := WithConv.ofConv_injective <| by ext A; simp
      map_add' := fun M N ↦ WithConv.ofConv_injective <| by
        ext A; simp [mul_add, Finset.sum_add_distrib]
      commutes' := fun r ↦ WithConv.ofConv_injective <| linearMap_ext fun i j ↦ by
        change (∑ i' : n, ∑ j' : n,
          (stdBasis R i j).toMatrix i' j' * (algebraMap R (Matrix n n R) r) i' j') = _
        rw [sum_stdBasis_mul, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          LinearMap.convAlgebraMap_apply, counit_stdBasis, Algebra.algebraMap_self_apply] }
    (AlgHom.ext fun M ↦ by ext i j; exact sum_stdBasis_mul M i j)
    (AlgHom.ext fun φ ↦ WithConv.ofConv_injective <|
      linearMap_ext fun i j ↦ by
        simpa using sum_stdBasis_mul (Matrix.of fun p q ↦ φ.ofConv (stdBasis R p q)) i j)

/-- Definitional formula for `Coalgebra.MatrixCoalgebra.convDualAlgEquiv`. -/
theorem convDualAlgEquiv_def {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (φ : TauCeti.ConvolutionDual R (MatrixCoalgebra n R)) :
    convDualAlgEquiv n R φ = Matrix.of fun i j ↦ φ.ofConv (stdBasis R i j) := (rfl)

/-- The `(i, j)`-entry of `convDualAlgEquiv n R φ` is `φ.ofConv (stdBasis R i j)`. -/
@[simp, grind =] theorem convDualAlgEquiv_apply {n R : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] (φ : TauCeti.ConvolutionDual R (MatrixCoalgebra n R)) (i j : n) :
    convDualAlgEquiv n R φ i j = φ.ofConv (stdBasis R i j) := (rfl)

/-- Evaluating `(convDualAlgEquiv n R).symm M` on `stdBasis R i j` recovers `M i j`. -/
@[simp, grind =] theorem convDualAlgEquiv_symm_apply_stdBasis {n R : Type*} [CommSemiring R]
    [Fintype n] [DecidableEq n] (M : Matrix n n R) (i j : n) :
    ((convDualAlgEquiv n R).symm M).ofConv (stdBasis R i j) = M i j := by
  rw [← convDualAlgEquiv_apply, AlgEquiv.apply_symm_apply]

end MatrixCoalgebra

/-! ### 2. Divided Power Coalgebras -/

/-- Dedicated carrier for the one-variable divided power coalgebra $\Gamma_R(x) = R^{(\mathbb{N})}$
over a semiring `R`, isolating $\Delta(x^{(n)}) = \sum_{k = 0}^n x^{(k)} \otimes x^{(n - k)}$ from
Mathlib's diagonal `Finsupp.instCoalgebra` on `ℕ →₀ R`. -/
@[ext]
structure DividedPower (R : Type*) [Semiring R] where
  /-- Underlying finitely supported coefficient sequence `ℕ →₀ R`. -/
  toFinsupp : ℕ →₀ R

namespace DividedPower

section Semiring
variable {R : Type*} [Semiring R]

/-- Zero element of `Coalgebra.DividedPower R`. -/
instance instZero : Zero (DividedPower R) := ⟨⟨0⟩⟩

/-- Addition on `Coalgebra.DividedPower R`. -/
noncomputable instance instAdd : Add (DividedPower R) :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩

/-- Scalar multiplication on `Coalgebra.DividedPower R`. -/
noncomputable instance instSMul {S : Type*} [SMulZeroClass S R] : SMul S (DividedPower R) :=
  ⟨fun s f ↦ ⟨s • f.toFinsupp⟩⟩

/-- Underlying finitely supported sequence of `0 : Coalgebra.DividedPower R`. -/
@[simp, grind =] theorem zero_toFinsupp : (0 : DividedPower R).toFinsupp = 0 := (rfl)

/-- Underlying finitely supported sequence of a sum in `Coalgebra.DividedPower R`. -/
@[simp, grind =] theorem add_toFinsupp (f g : DividedPower R) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := (rfl)

/-- Underlying finitely supported sequence of a scalar multiple in `Coalgebra.DividedPower R`. -/
@[simp, grind =] theorem smul_toFinsupp {S : Type*} [SMulZeroClass S R] (s : S)
    (f : DividedPower R) : (s • f).toFinsupp = s • f.toFinsupp := (rfl)

/-- Additive commutative monoid structure on `Coalgebra.DividedPower R`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (DividedPower R) :=
  Function.Injective.addCommMonoid toFinsupp (fun _ _ ↦ DividedPower.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Coalgebra.DividedPower R`. -/
noncomputable instance instModule : Module R (DividedPower R) :=
  Function.Injective.module R ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ DividedPower.ext) (fun _ _ ↦ rfl)

variable (R) in
/-- Canonical `R`-linear equivalence `(ℕ →₀ R) ≃ₗ[R] DividedPower R`. -/
noncomputable def ofFinsupp : (ℕ →₀ R) ≃ₗ[R] DividedPower R where
  toFun f := ⟨f⟩
  invFun := toFinsupp
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv _ := (rfl)
  right_inv _ := (rfl)

/-- Definitional unfolding of `Coalgebra.DividedPower.ofFinsupp`. -/
theorem ofFinsupp_def (f : ℕ →₀ R) : ofFinsupp R f = ⟨f⟩ := (rfl)

/-- Underlying finitely supported sequence of `ofFinsupp R f` is `f`. -/
@[simp, grind =] theorem toFinsupp_ofFinsupp (f : ℕ →₀ R) : (ofFinsupp R f).toFinsupp = f := (rfl)

/-- Inverse of `ofFinsupp R` extracts the underlying sequence `toFinsupp`. -/
@[simp, grind =] theorem ofFinsupp_symm_apply (f : DividedPower R) :
    (ofFinsupp R).symm f = f.toFinsupp := (rfl)

/-- Wrapping `f.toFinsupp` via `ofFinsupp R` recovers `f`. -/
@[simp, grind =] theorem ofFinsupp_toFinsupp (f : DividedPower R) :
    ofFinsupp R f.toFinsupp = f := (rfl)

/-- Over any nontrivial semiring `R`, `Coalgebra.DividedPower R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (DividedPower R) :=
  ⟨⟨ofFinsupp R (Finsupp.single 0 1), 0, fun h ↦ by
    simpa using congrArg (fun x : DividedPower R ↦ x.toFinsupp 0) h⟩⟩

end Semiring

section Ring
variable {R : Type*} [Ring R]

/-- Negation on `Coalgebra.DividedPower R` over a ring `R`. -/
noncomputable instance instNeg : Neg (DividedPower R) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩

/-- Subtraction on `Coalgebra.DividedPower R` over a ring `R`. -/
noncomputable instance instSub : Sub (DividedPower R) :=
  ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

/-- Underlying finitely supported sequence of a negation in `Coalgebra.DividedPower R`. -/
@[simp, grind =] theorem neg_toFinsupp (f : DividedPower R) : (-f).toFinsupp = -f.toFinsupp := (rfl)

/-- Underlying finitely supported sequence of a difference in `Coalgebra.DividedPower R`. -/
@[simp, grind =] theorem sub_toFinsupp (f g : DividedPower R) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := (rfl)

/-- Additive commutative group structure on `Coalgebra.DividedPower R` over a ring `R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (DividedPower R) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ ↦ DividedPower.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Ring

/-- `n`-th divided power basis element $x^{(n)} := \delta_n$ in `Coalgebra.DividedPower R`. -/
noncomputable def dpBasis (R : Type*) [CommSemiring R] (n : ℕ) : DividedPower R :=
  ofFinsupp R (Finsupp.single n 1)

/-- Definitional unfolding of `Coalgebra.DividedPower.dpBasis`. -/
theorem dpBasis_def (R : Type*) [CommSemiring R] (n : ℕ) :
    dpBasis R n = ofFinsupp R (Finsupp.single n 1) := (rfl)

/-- Underlying finitely supported sequence of `dpBasis R n` is `Finsupp.single n 1`. -/
@[simp, grind =] theorem toFinsupp_dpBasis (R : Type*) [CommSemiring R] (n : ℕ) :
    (dpBasis R n).toFinsupp = Finsupp.single n 1 := (rfl)

/-- `n`-th coordinate `R`-linear functional on `Coalgebra.DividedPower R`. -/
noncomputable def coeff (R : Type*) [CommSemiring R] (n : ℕ) : DividedPower R →ₗ[R] R :=
  FunLike.evalLinearMap R (ℕ →₀ R) n ∘ₗ (ofFinsupp R).symm.toLinearMap

/-- Definitional unfolding of `Coalgebra.DividedPower.coeff`. -/
theorem coeff_def (R : Type*) [CommSemiring R] (n : ℕ) :
    coeff R n = FunLike.evalLinearMap R (ℕ →₀ R) n ∘ₗ (ofFinsupp R).symm.toLinearMap := (rfl)

/-- Evaluating `coeff R n f` extracts `f.toFinsupp n`. -/
@[simp, grind =] theorem coeff_apply {R : Type*} [CommSemiring R] (n : ℕ) (f : DividedPower R) :
    coeff R n f = f.toFinsupp n := (rfl)

/-- Evaluating `coeff R m` on `dpBasis R n` yields Kronecker `δ_{n, m}`. -/
@[grind =] theorem coeff_dpBasis {R : Type*} [CommSemiring R] (m n : ℕ) :
    coeff R m (dpBasis R n) = if n = m then 1 else 0 := by
  simp only [coeff_apply, toFinsupp_dpBasis, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Canonical `ℕ`-indexed divided-power basis $\{x^{(n)}\}_{n \in \mathbb{N}}$ of
`Coalgebra.DividedPower R`. -/
noncomputable def basis (R : Type*) [CommSemiring R] : Module.Basis ℕ R (DividedPower R) :=
  Finsupp.basisSingleOne.map (ofFinsupp R)

/-- Definitional unfolding of `Coalgebra.DividedPower.basis`. -/
theorem basis_def (R : Type*) [CommSemiring R] :
    basis R = Finsupp.basisSingleOne.map (ofFinsupp R) := (rfl)

/-- Evaluation of `Coalgebra.DividedPower.basis R` at `n` gives `dpBasis R n`. -/
@[simp, grind =] theorem basis_apply {R : Type*} [CommSemiring R] (n : ℕ) :
    basis R n = dpBasis R n := by simp [basis_def, dpBasis_def]

/-- Coordinates of `f : DividedPower R` in `DividedPower.basis R` are `coeff R n f`. -/
@[simp, grind =] theorem basis_repr_apply {R : Type*} [CommSemiring R] (f : DividedPower R)
    (n : ℕ) : (basis R).repr f n = coeff R n f := (rfl)

/-- `Coalgebra.DividedPower R` is a free `R`-module. -/
instance instModuleFree (R : Type*) [CommSemiring R] : Module.Free R (DividedPower R) :=
  Module.Free.of_basis (basis R)

section Coalgebra
variable {R : Type*} [CommSemiring R]

/-- `CoalgebraStruct` instance on `Coalgebra.DividedPower R` with divided-power comultiplication
$x^{(n)} \mapsto \sum_{k = 0}^n x^{(k)} \otimes x^{(n - k)}$ and counit $\mathrm{coeff}_0$. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (DividedPower R) where
  comul := (basis R).constr R fun n ↦
    ∑ k ∈ Finset.range (n + 1), dpBasis R k ⊗ₜ[R] dpBasis R (n - k)
  counit := coeff R 0

/-- The counit of `Coalgebra.DividedPower R` extracts the degree-`0` coefficient. -/
theorem counit_eq_coeff_zero (f : DividedPower R) :
    Coalgebra.counit (R := R) f = coeff R 0 f := (rfl)

/-- Comultiplication on a divided-power generator:
$\Delta(x^{(n)}) = \sum_{k = 0}^n x^{(k)} \otimes x^{(n - k)}$. -/
@[simp, grind =]
theorem comul_dpBasis (n : ℕ) :
    Coalgebra.comul (R := R) (dpBasis R n) =
      ∑ k ∈ Finset.range (n + 1), dpBasis R k ⊗ₜ[R] dpBasis R (n - k) := by
  change (basis R).constr R
    (fun m ↦ ∑ k ∈ Finset.range (m + 1), dpBasis R k ⊗ₜ[R] dpBasis R (m - k)) (dpBasis R n) = _
  rw [← basis_apply, Module.Basis.constr_basis]

/-- Antidiagonal-sum form of the divided-power comultiplication:
$\Delta(x^{(n)}) = \sum_{p \in \mathrm{antidiagonal}(n)} x^{(p_1)} \otimes x^{(p_2)}$. -/
theorem comul_dpBasis_eq_sum_antidiagonal (n : ℕ) :
    Coalgebra.comul (R := R) (dpBasis R n) =
      ∑ p ∈ Finset.antidiagonal n, dpBasis R p.1 ⊗ₜ[R] dpBasis R p.2 := by
  rw [comul_dpBasis]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ dpBasis R k ⊗ₜ[R] dpBasis R l) n).symm

/-- Counit on a divided-power generator: $\varepsilon(x^{(n)}) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem counit_dpBasis (n : ℕ) :
    Coalgebra.counit (R := R) (dpBasis R n) = if n = 0 then 1 else 0 := by
  rw [counit_eq_coeff_zero, coeff_dpBasis]

/-- Coassociative, counital `R`-coalgebra structure on `Coalgebra.DividedPower R`. -/
noncomputable instance instCoalgebra : Coalgebra R (DividedPower R) where
  coassoc := (basis R).ext fun n ↦ by
    simp only [LinearMap.comp_apply, basis_apply, comul_dpBasis, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, comul_dpBasis, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      LinearEquiv.coe_toLinearMap]
    simp only [_root_.TensorProduct.assoc_tmul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, a⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
    · rintro ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      obtain rfl : a₁ = a₂ := congrArg Sigma.fst heq
      have hsnd : k₁ - a₁ = k₂ - a₁ := by simpa using congrArg Sigma.snd heq
      obtain rfl : k₁ = k₂ := by omega
      rfl
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      exact ⟨⟨a + b, a⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by ext <;> simp⟩
    · rintro ⟨k, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      have hsub : n - a - (k - a) = n - k := by omega
      dsimp only; rw [hsub]
  rTensor_counit_comp_comul := (basis R).ext fun n ↦ by
    simp only [LinearMap.comp_apply, basis_apply, comul_dpBasis, map_sum, LinearMap.rTensor_tmul,
      counit_dpBasis, TensorProduct.ite_tmul, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single 0] <;> [simp; (intro k _ hk; simp [hk]); simp]
  lTensor_counit_comp_comul := (basis R).ext fun n ↦ by
    simp only [LinearMap.comp_apply, basis_apply, comul_dpBasis, map_sum, LinearMap.lTensor_tmul,
      counit_dpBasis, TensorProduct.tmul_ite, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk _; have hsub : n - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
      simp [hsub]
    · simp

/-- The divided power coalgebra $\Gamma_R(x)$ is cocommutative over any commutative semiring `R`. -/
instance instIsCocomm : Coalgebra.IsCocomm R (DividedPower R) where
  comm_comp_comul := (basis R).ext fun n ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, basis_apply,
      comul_dpBasis_eq_sum_antidiagonal, map_sum, TensorProduct.comm_tmul]
    exact Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ dpBasis R p.1 ⊗ₜ[R] dpBasis R p.2)

/-- The degree-`0` divided-power basis element $x^{(0)}$ is group-like in `DividedPower R`. -/
theorem isGroupLikeElem_dpBasis_zero : IsGroupLikeElem R (dpBasis R 0) where
  counit_eq_one := by simp
  comul_eq_tmul_self := by simp

/-- The degree-`1` divided-power generator $x^{(1)}$ is $(x^{(0)}, x^{(0)})$-skew-primitive:
$\varepsilon(x^{(1)}) = 0$ and $\Delta(x^{(1)}) = x^{(0)} \otimes x^{(1)} +
x^{(1)} \otimes x^{(0)}$. -/
theorem isSkewPrimitiveElem_dpBasis_one :
    Coalgebra.IsSkewPrimitiveElem R (dpBasis R 0) (dpBasis R 0) (dpBasis R 1) where
  counit_eq_zero := by simp
  comul_eq_tmul_add_tmul := by rw [comul_dpBasis, Finset.sum_range_succ, Finset.sum_range_one]

end Coalgebra

/-- Coaugmentation `R`-coalgebra homomorphism $\eta : R \to \Gamma_R(x)$ sending
$r \mapsto r \cdot x^{(0)}$. -/
noncomputable def coaugCoalgHom (R : Type*) [CommSemiring R] : R →ₗc[R] DividedPower R where
  toLinearMap := LinearMap.toSpanSingleton R (DividedPower R) (dpBasis R 0)
  counit_comp := by ext; simp
  map_comp_comul := by ext; simp

/-- Evaluation of `Coalgebra.DividedPower.coaugCoalgHom R` at `r : R`. -/
@[simp, grind =] theorem coaugCoalgHom_apply {R : Type*} [CommSemiring R] (r : R) :
    coaugCoalgHom R r = r • dpBasis R 0 := (rfl)

/-- Bundled group-like element $x^{(0)} \in G(\Gamma_R(x))$. -/
noncomputable def dpBasisZeroGroupLike (R : Type*) [CommSemiring R] :
    GroupLike R (DividedPower R) :=
  ⟨dpBasis R 0, isGroupLikeElem_dpBasis_zero⟩

/-- Definitional unfolding of `Coalgebra.DividedPower.dpBasisZeroGroupLike`. -/
theorem dpBasisZeroGroupLike_def (R : Type*) [CommSemiring R] :
    dpBasisZeroGroupLike R = ⟨dpBasis R 0, isGroupLikeElem_dpBasis_zero⟩ := (rfl)

/-- Underlying element of `dpBasisZeroGroupLike R` is `dpBasis R 0`. -/
@[simp, grind =] theorem val_dpBasisZeroGroupLike {R : Type*} [CommSemiring R] :
    (dpBasisZeroGroupLike R : DividedPower R) = dpBasis R 0 := (rfl)

/-- Degree-`N` truncation subcoalgebra $\Gamma_R^{\le N}(x) = \mathrm{span}_R\{x^{(0)}, \dots,
x^{(N)}\}$ of `Coalgebra.DividedPower R`. -/
noncomputable def truncSubcoalgebra (R : Type*) [CommSemiring R] (N : ℕ) :
    TauCeti.Subcoalgebra R (DividedPower R) :=
  let D : Submodule R (DividedPower R) := Submodule.span R (dpBasis R '' (Finset.Iic N : Set ℕ))
  TauCeti.Subcoalgebra.ofSubmodule D fun f hf ↦ by
    refine Submodule.span_induction
      (p := fun f _ ↦
        Coalgebra.comul (R := R) f ∈
          LinearMap.range (_root_.TensorProduct.map D.subtype D.subtype)) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, hn, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Iic] at hn
      rw [comul_dpBasis]
      refine sum_mem fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hkD : dpBasis R k ∈ D :=
        Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)), rfl⟩
      have hnkD : dpBasis R (n - k) ∈ D :=
        Submodule.subset_span ⟨n - k, Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)), rfl⟩
      exact ⟨⟨dpBasis R k, hkD⟩ ⊗ₜ[R] ⟨dpBasis R (n - k), hnkD⟩, rfl⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨tx, htx⟩ ⟨ty, hty⟩; exact ⟨tx + ty, by rw [map_add, htx, hty, map_add]⟩
    · rintro r x _ ⟨tx, htx⟩; exact ⟨r • tx, by rw [map_smul, htx, map_smul]⟩

section Truncation
variable {R : Type*} [CommSemiring R]

/-- Underlying `R`-submodule of `Coalgebra.DividedPower.truncSubcoalgebra R N`. -/
theorem truncSubcoalgebra_toSubmodule (N : ℕ) :
    (truncSubcoalgebra R N).toSubmodule =
      Submodule.span R (dpBasis R '' (Finset.Iic N : Set ℕ)) := (rfl)

/-- An element of `DividedPower R` belongs to $\Gamma_R^{\le N}(x)$ if and only if all of its
coefficients in degrees strictly above `N` vanish. -/
@[simp, grind =]
theorem mem_truncSubcoalgebra (N : ℕ) (f : DividedPower R) :
    f ∈ truncSubcoalgebra R N ↔ ∀ m > N, coeff R m f = 0 := by
  rw [← TauCeti.Subcoalgebra.mem_toSubmodule, truncSubcoalgebra_toSubmodule]
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun f _ ↦ ∀ m > N, coeff R m f = 0) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, hn, rfl⟩ m hm
      rw [Finset.mem_coe, Finset.mem_Iic] at hn
      rw [coeff_dpBasis, ite_eq_right_iff]; intro; omega
    · intro _ _; simp
    · intro x y _ _ hx hy m hm; rw [map_add, hx m hm, hy m hm, add_zero]
    · intro r x _ hx m hm; rw [map_smul, hx m hm, smul_zero]
  · intro hf
    have hsum : ∑ n ∈ f.toFinsupp.support, f.toFinsupp n • dpBasis R n = f := by
      have hlc : (Finsupp.linearCombination R (basis R)) ((basis R).repr f) = f :=
        (basis R).linearCombination_repr f
      rw [Finsupp.linearCombination_apply] at hlc
      have hrepr : (basis R).repr f = f.toFinsupp := by ext k; exact basis_repr_apply f k
      rw [hrepr, Finsupp.sum] at hlc
      simpa only [basis_apply] using hlc
    rw [← hsum]
    refine sum_mem fun n _ ↦ ?_
    by_cases hnN : n ≤ N
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨n, Finset.mem_coe.mpr (Finset.mem_Iic.mpr hnN), rfl⟩)
    · have hzero : f.toFinsupp n = 0 := by simpa only [coeff_apply] using hf n (by omega)
      rw [hzero, zero_smul]; exact zero_mem _

/-- Over a nontrivial commutative semiring `R`, $x^{(n)} \in \Gamma_R^{\le N}(x)$ if and only if
$n \le N$. -/
@[grind =]
theorem dpBasis_mem_truncSubcoalgebra_iff [Nontrivial R] (N n : ℕ) :
    dpBasis R n ∈ truncSubcoalgebra R N ↔ n ≤ N := by
  rw [mem_truncSubcoalgebra]
  refine ⟨fun h ↦ ?_, fun hn m hm ↦ ?_⟩
  · by_contra hn
    have h1 := h n (by omega)
    simp only [coeff_dpBasis, ↓reduceIte] at h1
    exact one_ne_zero h1
  · rw [coeff_dpBasis, ite_eq_right_iff]; intro; omega

/-- The truncation filtration $N \mapsto \Gamma_R^{\le N}(x)$ is monotone. -/
theorem truncSubcoalgebra_mono : Monotone (truncSubcoalgebra R) :=
  fun _ _ hMN _ hf ↦ (mem_truncSubcoalgebra _ _).mpr fun m hm ↦
    (mem_truncSubcoalgebra _ _).mp hf m (lt_of_le_of_lt hMN hm)

/-- Each truncation subcoalgebra $\Gamma_R^{\le N}(x)$ is finitely generated as an `R`-module. -/
instance instModuleFiniteTruncSubcoalgebra (N : ℕ) :
    Module.Finite R (truncSubcoalgebra R N).toSubmodule :=
  Module.Finite.span_of_finite R ((Finset.finite_toSet (Finset.Iic N)).image (dpBasis R))

/-- The supremum of all truncation subcoalgebras $\Gamma_R^{\le N}(x)$ is the whole divided power
coalgebra $\Gamma_R(x)$. -/
theorem iSup_truncSubcoalgebra : (⨆ N : ℕ, truncSubcoalgebra R N) = ⊤ := by
  ext f
  simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
  rw [TauCeti.Subcoalgebra.mem_iSup_of_directed truncSubcoalgebra_mono.directed_le]
  refine ⟨f.toFinsupp.support.sup id, (mem_truncSubcoalgebra _ _).mpr fun m hm ↦ ?_⟩
  by_contra hne
  have hne' : f.toFinsupp m ≠ 0 := by simpa only [coeff_apply] using hne
  have hle : m ≤ f.toFinsupp.support.sup id :=
    Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne')
  omega

/-- Set-theoretic exhaustion $\Gamma_R(x) = \bigcup_{N \in \mathbb{N}} \Gamma_R^{\le N}(x)$. -/
theorem iUnion_truncSubcoalgebra :
    (⋃ N : ℕ, (truncSubcoalgebra R N : Set (DividedPower R))) = Set.univ := by
  rw [← TauCeti.Subcoalgebra.coe_iSup_of_directed truncSubcoalgebra_mono.directed_le,
    iSup_truncSubcoalgebra]
  rfl

end Truncation

/-- Canonical `R`-algebra isomorphism between `TauCeti.ConvolutionDual R (DividedPower R)` and
`PowerSeries R`, sending $\varphi \mapsto \sum_{n = 0}^\infty \varphi(x^{(n)}) T^n$. -/
noncomputable def convDualAlgEquiv (R : Type*) [CommSemiring R] :
    TauCeti.ConvolutionDual R (DividedPower R) ≃ₐ[R] PowerSeries R where
  toFun φ := PowerSeries.mk fun n ↦ φ.ofConv (dpBasis R n)
  invFun F := WithConv.toConv ((basis R).constr R fun n ↦ PowerSeries.coeff n F)
  left_inv φ := WithConv.ofConv_injective <| (basis R).ext fun n ↦ by
    change (basis R).constr R (fun m ↦ PowerSeries.coeff m
      (PowerSeries.mk fun k ↦ φ.ofConv (dpBasis R k))) (basis R n) = φ.ofConv (basis R n)
    rw [Module.Basis.constr_basis, PowerSeries.coeff_mk, basis_apply]
  right_inv F := by
    ext n; rw [PowerSeries.coeff_mk]
    change (basis R).constr R (fun m ↦ PowerSeries.coeff m F) (dpBasis R n) = PowerSeries.coeff n F
    rw [← basis_apply, Module.Basis.constr_basis]
  map_mul' φ ψ := by
    ext n
    rw [PowerSeries.coeff_mk, LinearMap.convMul_apply, comul_dpBasis_eq_sum_antidiagonal,
      PowerSeries.coeff_mul]
    simp
  map_add' φ ψ := by ext n; simp
  map_smul' r φ := by
    ext n
    simp

/-- Definitional formula for `Coalgebra.DividedPower.convDualAlgEquiv`. -/
theorem convDualAlgEquiv_def {R : Type*} [CommSemiring R]
    (φ : TauCeti.ConvolutionDual R (DividedPower R)) :
    convDualAlgEquiv R φ = PowerSeries.mk fun n ↦ φ.ofConv (dpBasis R n) := (rfl)

/-- The `n`-th power-series coefficient of `convDualAlgEquiv R φ` is `φ.ofConv (dpBasis R n)`. -/
@[simp, grind =] theorem coeff_convDualAlgEquiv {R : Type*} [CommSemiring R]
    (φ : TauCeti.ConvolutionDual R (DividedPower R)) (n : ℕ) :
    PowerSeries.coeff n (convDualAlgEquiv R φ) = φ.ofConv (dpBasis R n) := by
  rw [convDualAlgEquiv_def, PowerSeries.coeff_mk]

/-- Evaluating `(convDualAlgEquiv R).symm F` on `dpBasis R n` recovers `PowerSeries.coeff n F`. -/
@[simp, grind =] theorem convDualAlgEquiv_symm_apply_dpBasis {R : Type*} [CommSemiring R]
    (F : PowerSeries R) (n : ℕ) :
    ((convDualAlgEquiv R).symm F).ofConv (dpBasis R n) = PowerSeries.coeff n F := by
  rw [← coeff_convDualAlgEquiv, AlgEquiv.apply_symm_apply]

end DividedPower

/-! ### 3. Trigonometric Coalgebras -/

/-- Dedicated carrier for the trigonometric coalgebra $\mathrm{Trig}_R = R \cdot c \oplus R \cdot s$
with cosine coordinate `cosCoeff` and sine coordinate `sinCoeff`, isolating
$\Delta(c) = c \otimes c - s \otimes s$ and $\Delta(s) = s \otimes c + c \otimes s$ from Mathlib's
direct-product `Prod.instCoalgebra` on `R × R`. -/
@[ext]
structure TrigCoalgebra (R : Type*) where
  /-- Coefficient of the cosine generator $c$. -/
  cosCoeff : R
  /-- Coefficient of the sine generator $s$. -/
  sinCoeff : R

namespace TrigCoalgebra

section SMul
variable {R S : Type*} [SMul S R]

/-- Coordinatewise scalar multiplication on `Coalgebra.TrigCoalgebra R`. -/
instance instSMul : SMul S (TrigCoalgebra R) :=
  ⟨fun s u ↦ ⟨s • u.cosCoeff, s • u.sinCoeff⟩⟩

/-- Cosine coordinate of a scalar multiple in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem smul_cosCoeff (s : S) (u : TrigCoalgebra R) :
    (s • u).cosCoeff = s • u.cosCoeff := (rfl)

/-- Sine coordinate of a scalar multiple in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem smul_sinCoeff (s : S) (u : TrigCoalgebra R) :
    (s • u).sinCoeff = s • u.sinCoeff := (rfl)

end SMul

section CommRing
variable {R : Type*} [CommRing R]

/-- Zero element of `Coalgebra.TrigCoalgebra R`. -/
instance instZero : Zero (TrigCoalgebra R) := ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition on `Coalgebra.TrigCoalgebra R`. -/
instance instAdd : Add (TrigCoalgebra R) :=
  ⟨fun u v ↦ ⟨u.cosCoeff + v.cosCoeff, u.sinCoeff + v.sinCoeff⟩⟩

/-- Coordinatewise negation on `Coalgebra.TrigCoalgebra R`. -/
instance instNeg : Neg (TrigCoalgebra R) := ⟨fun u ↦ ⟨-u.cosCoeff, -u.sinCoeff⟩⟩

/-- Coordinatewise subtraction on `Coalgebra.TrigCoalgebra R`. -/
instance instSub : Sub (TrigCoalgebra R) :=
  ⟨fun u v ↦ ⟨u.cosCoeff - v.cosCoeff, u.sinCoeff - v.sinCoeff⟩⟩

/-- Cosine coordinate of `0 : Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem zero_cosCoeff : (0 : TrigCoalgebra R).cosCoeff = 0 := (rfl)

/-- Sine coordinate of `0 : Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem zero_sinCoeff : (0 : TrigCoalgebra R).sinCoeff = 0 := (rfl)

/-- Cosine coordinate of a sum in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem add_cosCoeff (u v : TrigCoalgebra R) :
    (u + v).cosCoeff = u.cosCoeff + v.cosCoeff := (rfl)

/-- Sine coordinate of a sum in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem add_sinCoeff (u v : TrigCoalgebra R) :
    (u + v).sinCoeff = u.sinCoeff + v.sinCoeff := (rfl)

/-- Cosine coordinate of a negation in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem neg_cosCoeff (u : TrigCoalgebra R) : (-u).cosCoeff = -u.cosCoeff := (rfl)

/-- Sine coordinate of a negation in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem neg_sinCoeff (u : TrigCoalgebra R) : (-u).sinCoeff = -u.sinCoeff := (rfl)

/-- Cosine coordinate of a difference in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem sub_cosCoeff (u v : TrigCoalgebra R) :
    (u - v).cosCoeff = u.cosCoeff - v.cosCoeff := (rfl)

/-- Sine coordinate of a difference in `Coalgebra.TrigCoalgebra R`. -/
@[simp, grind =] theorem sub_sinCoeff (u v : TrigCoalgebra R) :
    (u - v).sinCoeff = u.sinCoeff - v.sinCoeff := (rfl)

/-- Additive commutative group structure on `Coalgebra.TrigCoalgebra R`. -/
instance instAddCommGroup : AddCommGroup (TrigCoalgebra R) :=
  Function.Injective.addCommGroup (fun u : TrigCoalgebra R ↦ (u.cosCoeff, u.sinCoeff))
    (fun _ _ h ↦ TrigCoalgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Coalgebra.TrigCoalgebra R`. -/
instance instModule : Module R (TrigCoalgebra R) :=
  Function.Injective.module R
    ⟨⟨fun u : TrigCoalgebra R ↦ (u.cosCoeff, u.sinCoeff), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TrigCoalgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

end CommRing

/-- Cosine basis generator $c := (1, 0)$ of `Coalgebra.TrigCoalgebra R`. -/
def cosGen (R : Type*) [CommRing R] : TrigCoalgebra R := ⟨1, 0⟩

/-- Sine basis generator $s := (0, 1)$ of `Coalgebra.TrigCoalgebra R`. -/
def sinGen (R : Type*) [CommRing R] : TrigCoalgebra R := ⟨0, 1⟩

/-- Definitional unfolding of `Coalgebra.TrigCoalgebra.cosGen`. -/
theorem cosGen_def (R : Type*) [CommRing R] : cosGen R = ⟨1, 0⟩ := (rfl)

/-- Definitional unfolding of `Coalgebra.TrigCoalgebra.sinGen`. -/
theorem sinGen_def (R : Type*) [CommRing R] : sinGen R = ⟨0, 1⟩ := (rfl)

/-- Cosine coordinate of `cosGen R` is `1`. -/
@[simp, grind =] theorem cosGen_cosCoeff {R : Type*} [CommRing R] : (cosGen R).cosCoeff = 1 := (rfl)

/-- Sine coordinate of `cosGen R` is `0`. -/
@[simp, grind =] theorem cosGen_sinCoeff {R : Type*} [CommRing R] : (cosGen R).sinCoeff = 0 := (rfl)

/-- Cosine coordinate of `sinGen R` is `0`. -/
@[simp, grind =] theorem sinGen_cosCoeff {R : Type*} [CommRing R] : (sinGen R).cosCoeff = 0 := (rfl)

/-- Sine coordinate of `sinGen R` is `1`. -/
@[simp, grind =] theorem sinGen_sinCoeff {R : Type*} [CommRing R] : (sinGen R).sinCoeff = 1 := (rfl)

/-- Over any nontrivial commutative ring `R`, `Coalgebra.TrigCoalgebra R` is nontrivial. -/
instance instNontrivial {R : Type*} [CommRing R] [Nontrivial R] : Nontrivial (TrigCoalgebra R) :=
  ⟨⟨cosGen R, 0, fun h ↦ one_ne_zero (congrArg cosCoeff h)⟩⟩

/-- Every element of `Coalgebra.TrigCoalgebra R` decomposes uniquely along `cosGen R` and
`sinGen R`. -/
theorem decomp {R : Type*} [CommRing R] (u : TrigCoalgebra R) :
    u.cosCoeff • cosGen R + u.sinCoeff • sinGen R = u := by ext <;> simp

/-- Coordinate `R`-linear equivalence `TrigCoalgebra R ≃ₗ[R] (Fin 2 → R)` sending
`u ↦ (u.cosCoeff, u.sinCoeff)` via `Fin.cases`. -/
def finEquiv (R : Type*) [CommRing R] : TrigCoalgebra R ≃ₗ[R] (Fin 2 → R) where
  toFun u := Fin.cases u.cosCoeff (fun _ ↦ u.sinCoeff)
  invFun f := ⟨f 0, f 1⟩
  map_add' _ _ := by ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> rfl
  map_smul' _ _ := by ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> rfl
  left_inv _ := (rfl)
  right_inv f := by ext k; refine Fin.cases rfl (fun i ↦ ?_) k; cases Subsingleton.elim i 0; rfl

/-- Definitional unfolding of `Coalgebra.TrigCoalgebra.finEquiv`. -/
theorem finEquiv_def {R : Type*} [CommRing R] (u : TrigCoalgebra R) :
    finEquiv R u = Fin.cases u.cosCoeff (fun _ ↦ u.sinCoeff) := (rfl)

/-- Coordinate `0` of `finEquiv R u` is `u.cosCoeff`. -/
@[simp, grind =] theorem finEquiv_apply_zero {R : Type*} [CommRing R] (u : TrigCoalgebra R) :
    finEquiv R u 0 = u.cosCoeff := (rfl)

/-- Coordinate `1` of `finEquiv R u` is `u.sinCoeff`. -/
@[simp, grind =] theorem finEquiv_apply_one {R : Type*} [CommRing R] (u : TrigCoalgebra R) :
    finEquiv R u 1 = u.sinCoeff := (rfl)

/-- Inverse of `finEquiv R` constructs `⟨f 0, f 1⟩`. -/
@[simp, grind =] theorem finEquiv_symm_apply {R : Type*} [CommRing R] (f : Fin 2 → R) :
    (finEquiv R).symm f = ⟨f 0, f 1⟩ := (rfl)

/-- Ordered `Fin 2`-indexed `R`-basis `(cosGen R, sinGen R)` of `Coalgebra.TrigCoalgebra R`. -/
noncomputable def basis (R : Type*) [CommRing R] : Module.Basis (Fin 2) R (TrigCoalgebra R) :=
  Module.Basis.ofRepr ((finEquiv R).trans (Finsupp.linearEquivFunOnFinite R R (Fin 2)).symm)

/-- Definitional unfolding of `Coalgebra.TrigCoalgebra.basis`. -/
theorem basis_def (R : Type*) [CommRing R] : basis R =
    Module.Basis.ofRepr ((finEquiv R).trans (Finsupp.linearEquivFunOnFinite R R (Fin 2)).symm) :=
  (rfl)

/-- Coordinate `0` of `u : TrigCoalgebra R` in `TrigCoalgebra.basis R` is `u.cosCoeff`. -/
@[simp, grind =] theorem basis_repr_zero {R : Type*} [CommRing R] (u : TrigCoalgebra R) :
    (basis R).repr u 0 = u.cosCoeff := by simp [basis_def]

/-- Coordinate `1` of `u : TrigCoalgebra R` in `TrigCoalgebra.basis R` is `u.sinCoeff`. -/
@[simp, grind =] theorem basis_repr_one {R : Type*} [CommRing R] (u : TrigCoalgebra R) :
    (basis R).repr u 1 = u.sinCoeff := by simp [basis_def]

/-- Basis element `0` of `TrigCoalgebra.basis R` is `cosGen R`. -/
@[simp, grind =]
theorem basis_zero {R : Type*} [CommRing R] : basis R 0 = cosGen R := by
  apply (basis R).repr.injective; ext k; refine Fin.cases (by simp) (fun i ↦ ?_) k
  cases Subsingleton.elim i 0
  change (Finsupp.single (0 : Fin 2) (1 : R)) 1 = (basis R).repr (cosGen R) 1; simp

/-- Basis element `1` of `TrigCoalgebra.basis R` is `sinGen R`. -/
@[simp, grind =]
theorem basis_one {R : Type*} [CommRing R] : basis R 1 = sinGen R := by
  apply (basis R).repr.injective; ext k; refine Fin.cases (by simp) (fun i ↦ ?_) k
  cases Subsingleton.elim i 0
  change (Finsupp.single (1 : Fin 2) (1 : R)) 1 = (basis R).repr (sinGen R) 1; simp

/-- `Coalgebra.TrigCoalgebra R` is a free `R`-module. -/
instance instModuleFree (R : Type*) [CommRing R] : Module.Free R (TrigCoalgebra R) :=
  Module.Free.of_basis (basis R)

/-- `Coalgebra.TrigCoalgebra R` is a finitely generated `R`-module. -/
instance instModuleFinite (R : Type*) [CommRing R] : Module.Finite R (TrigCoalgebra R) :=
  Module.Finite.of_basis (basis R)

/-- Over any nontrivial commutative ring `R`, the trigonometric coalgebra `TrigCoalgebra R` is free
of finite rank `2`. -/
theorem finrank_trigCoalgebra (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (TrigCoalgebra R) = 2 := by
  rw [Module.finrank_eq_card_basis (basis R), Fintype.card_fin]

section Coalgebra
variable {R : Type*} [CommRing R]

/-- Two `R`-linear maps out of `TrigCoalgebra R` coincide whenever they agree on `cosGen R` and
`sinGen R`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TrigCoalgebra R →ₗ[R] M}
    (hc : f (cosGen R) = g (cosGen R)) (hs : f (sinGen R) = g (sinGen R)) : f = g := by
  refine (basis R).ext fun k ↦ Fin.cases (by simpa using hc) (fun i ↦ ?_) k
  cases Subsingleton.elim i 0; exact basis_one (R := R) ▸ hs

/-- `CoalgebraStruct` instance on `Coalgebra.TrigCoalgebra R` with
$\Delta(c) = c \otimes c - s \otimes s$, $\Delta(s) = s \otimes c + c \otimes s$, and
$\varepsilon(u) = u.\mathrm{cosCoeff}$. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (TrigCoalgebra R) where
  comul := (basis R).constr R (Fin.cases (cosGen R ⊗ₜ[R] cosGen R - sinGen R ⊗ₜ[R] sinGen R)
    (fun _ ↦ sinGen R ⊗ₜ[R] cosGen R + cosGen R ⊗ₜ[R] sinGen R))
  counit := { toFun := cosCoeff, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The counit of `u : Coalgebra.TrigCoalgebra R` is its cosine coordinate `u.cosCoeff`. -/
@[simp, grind =] theorem counit_apply (u : TrigCoalgebra R) :
    Coalgebra.counit (R := R) u = u.cosCoeff := (rfl)

/-- The counit of the cosine generator `cosGen R` is `1`. -/
@[grind =] theorem counit_cosGen : Coalgebra.counit (R := R) (cosGen R) = 1 := (rfl)

/-- The counit of the sine generator `sinGen R` is `0`. -/
@[grind =] theorem counit_sinGen : Coalgebra.counit (R := R) (sinGen R) = 0 := (rfl)

/-- Comultiplication on the cosine generator: $\Delta(c) = c \otimes c - s \otimes s$. -/
@[simp, grind =]
theorem comul_cosGen :
    Coalgebra.comul (R := R) (cosGen R) =
      cosGen R ⊗ₜ[R] cosGen R - sinGen R ⊗ₜ[R] sinGen R := by
  change (basis R).constr R
    (Fin.cases (cosGen R ⊗ₜ[R] cosGen R - sinGen R ⊗ₜ[R] sinGen R)
      (fun _ ↦ sinGen R ⊗ₜ[R] cosGen R + cosGen R ⊗ₜ[R] sinGen R)) (cosGen R) = _
  rw [← basis_zero, Module.Basis.constr_basis, Fin.cases_zero, basis_zero]

/-- Comultiplication on the sine generator: $\Delta(s) = s \otimes c + c \otimes s$. -/
@[simp, grind =]
theorem comul_sinGen :
    Coalgebra.comul (R := R) (sinGen R) =
      sinGen R ⊗ₜ[R] cosGen R + cosGen R ⊗ₜ[R] sinGen R := by
  change (basis R).constr R
    (Fin.cases (cosGen R ⊗ₜ[R] cosGen R - sinGen R ⊗ₜ[R] sinGen R)
      (fun _ ↦ sinGen R ⊗ₜ[R] cosGen R + cosGen R ⊗ₜ[R] sinGen R)) (sinGen R) = _
  rw [← basis_one, Module.Basis.constr_basis]
  rfl

/-- Coassociative, counital `R`-coalgebra structure on `Coalgebra.TrigCoalgebra R`. -/
noncomputable instance instCoalgebra : Coalgebra R (TrigCoalgebra R) where
  coassoc := linearMap_ext
    (by
      simp only [LinearMap.comp_apply, comul_cosGen, map_sub, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, comul_cosGen, comul_sinGen, TensorProduct.sub_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_add,
        LinearEquiv.coe_toLinearMap, map_add]
      simp only [_root_.TensorProduct.assoc_tmul]; abel)
    (by
      simp only [LinearMap.comp_apply, comul_sinGen, map_add, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, comul_cosGen, comul_sinGen, TensorProduct.sub_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_add,
        LinearEquiv.coe_toLinearMap, map_sub]
      simp only [_root_.TensorProduct.assoc_tmul]; abel)
  rTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;> simp [LinearMap.comp_apply, comul_cosGen, comul_sinGen]
  lTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;> simp [LinearMap.comp_apply, comul_cosGen, comul_sinGen]

/-- The trigonometric coalgebra $\mathrm{Trig}_R$ is cocommutative over any commutative ring `R`. -/
instance instIsCocomm : Coalgebra.IsCocomm R (TrigCoalgebra R) where
  comm_comp_comul := by
    refine linearMap_ext (by simp [LinearMap.comp_apply, comul_cosGen]) ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, comul_sinGen, map_add,
      TensorProduct.comm_tmul]
    exact add_comm _ _

/-- Whenever $i \in R$ satisfies $i^2 = -1$, the element $g_+ := c + i s$ is group-like in
`Coalgebra.TrigCoalgebra R`. -/
theorem isGroupLikeElem_cosGen_add_smul_sinGen {i : R} (hi : i ^ 2 = -1) :
    IsGroupLikeElem R (cosGen R + i • sinGen R) where
  counit_eq_one := by simp
  comul_eq_tmul_self := by
    have hii : i * i = -1 := by simpa [sq] using hi
    simp only [map_add, map_smul, comul_cosGen, comul_sinGen, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add,
      smul_smul, hii, neg_smul, one_smul, TensorProduct.neg_tmul]
    abel

/-- Whenever $i \in R$ satisfies $i^2 = -1$, the element $g_- := c - i s$ is group-like in
`Coalgebra.TrigCoalgebra R`. -/
theorem isGroupLikeElem_cosGen_sub_smul_sinGen {i : R} (hi : i ^ 2 = -1) :
    IsGroupLikeElem R (cosGen R - i • sinGen R) := by
  have hi' : (-i) ^ 2 = -1 := by rw [neg_sq]; exact hi
  simpa [sub_eq_add_neg, neg_smul] using isGroupLikeElem_cosGen_add_smul_sinGen hi'

end Coalgebra

section Real

/-- Over the real numbers $\mathbb{R}$, `TrigCoalgebra ℝ` has no group-like elements. -/
theorem not_isGroupLikeElem_trigCoalgebra_real (x : TrigCoalgebra ℝ) :
    ¬ IsGroupLikeElem ℝ x := by
  intro hx
  have hcounit : x.cosCoeff = 1 := by simpa using hx.counit_eq_one
  have hcomul := hx.comul_eq_tmul_self
  rw [← decomp x, hcounit, one_smul] at hcomul
  simp only [map_add, map_smul, comul_cosGen, comul_sinGen, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add,
    smul_smul] at hcomul
  let b2 := (basis ℝ).tensorProduct (basis ℝ)
  have h00 := congrArg (fun z ↦ b2.repr z (0, 0)) hcomul
  have h11 := congrArg (fun z ↦ b2.repr z (1, 1)) hcomul
  simp only [b2, map_add, map_sub, map_smul, add_apply, sub_apply,
    smul_apply, smul_eq_mul, ← basis_zero, ← basis_one,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self,
    Finsupp.single_apply] at h00 h11
  norm_num at h00 h11; nlinarith

/-- The type of group-like elements `GroupLike ℝ (TrigCoalgebra ℝ)` is empty. -/
instance instIsEmptyGroupLikeTrigCoalgebraReal : IsEmpty (GroupLike ℝ (TrigCoalgebra ℝ)) :=
  ⟨fun g ↦ not_isGroupLikeElem_trigCoalgebra_real g.val g.isGroupLikeElem_val⟩

/-- Over $\mathbb{R}$, `TrigCoalgebra ℝ` has no `1`-dimensional subcoalgebras: every
`1`-dimensional subcoalgebra over a field is spanned by a group-like element, whereas
`GroupLike ℝ (TrigCoalgebra ℝ)` is empty. -/
theorem finrank_subcoalgebra_ne_one_trigCoalgebra_real
    (D : TauCeti.Subcoalgebra ℝ (TrigCoalgebra ℝ)) :
    Module.finrank ℝ D.toSubmodule ≠ 1 := by
  intro h1
  have hne : D.toSubmodule ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at h1; exact zero_ne_one h1
  obtain ⟨v, hvD, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let bD : Module.Basis Unit ℝ D.toSubmodule :=
    FiniteDimensional.basisSingleton Unit h1 ⟨v, hvD⟩ fun h ↦ hv0 (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := D.comul_mem hvD
  change (_root_.TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype) t =
    Coalgebra.comul (R := ℝ) v at ht
  let bD2 := bD.tensorProduct bD
  let c : ℝ := bD2.repr t ((), ())
  have ht_eq : t = c • (bD () ⊗ₜ[ℝ] bD ()) :=
    bD2.repr.injective (by ext ⟨u₁, u₂⟩; simp [c, bD2])
  have hcomul_v : Coalgebra.comul (R := ℝ) v = c • (v ⊗ₜ[ℝ] v) := by
    rw [← ht, ht_eq, map_smul, _root_.TensorProduct.map_tmul]
    have hbD : D.toSubmodule.subtype (bD ()) = v := by
      rw [FiniteDimensional.basisSingleton_apply]; rfl
    rw [hbD]
  have hcounit_v : v = (c * v.cosCoeff) • v := by
    have hl := congrArg (TensorProduct.lid ℝ (TrigCoalgebra ℝ))
      (Coalgebra.rTensor_counit_comul (R := ℝ) v)
    rw [hcomul_v] at hl; simpa [mul_smul] using hl.symm
  refine not_isGroupLikeElem_trigCoalgebra_real (c • v) ⟨?_, ?_⟩
  · have h1'' : (1 - c * v.cosCoeff) • v = 0 := by
      rw [sub_smul, one_smul, ← hcounit_v, sub_self]
    rcases smul_eq_zero.mp h1'' with hsub | rfl
    · simp only [counit_apply, smul_cosCoeff, smul_eq_mul]; linarith [sub_eq_zero.mp hsub]
    · exact absurd rfl hv0
  · simp [hcomul_v, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

/-- Simplicity of the real trigonometric coalgebra: every subcoalgebra of `TrigCoalgebra ℝ` is
either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_subcoalgebra_trigCoalgebra_real
    (D : TauCeti.Subcoalgebra ℝ (TrigCoalgebra ℝ)) :
    D = ⊥ ∨ D = ⊤ := by
  have hle : Module.finrank ℝ D.toSubmodule ≤ 2 := by
    simpa [finrank_trigCoalgebra ℝ] using D.toSubmodule.finrank_le
  have hne1 := finrank_subcoalgebra_ne_one_trigCoalgebra_real D
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ D.toSubmodule) with h0 | hpos
  · left
    have hbot : D.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp h0
    ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, hbot, Submodule.mem_bot,
      TauCeti.Subcoalgebra.mem_bot]
  · right
    have h2 : Module.finrank ℝ D.toSubmodule = 2 := by omega
    have htop : D.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h2.trans (finrank_trigCoalgebra ℝ).symm)
    ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, htop]; simp

end Real

end TrigCoalgebra

end Coalgebra
