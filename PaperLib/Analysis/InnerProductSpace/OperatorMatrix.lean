module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Operator-Valued Matrix Representations on Hilbert Direct Sums

Given an arbitrary index type `ι` and a Hilbert space `H` over `𝕜` (`RCLike 𝕜`), every bounded
linear operator `A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2` on the Hilbert direct sum
`ℓ²(ι, H)` is uniquely represented by its operator-valued matrix
`opMatrix A k l := evalLpCLM k ∘L A ∘L singleLpCLM l : H →L[𝕜] H`.

This module develops the canonical calculus of operator-valued matrices on `lp (fun _ : ι ↦ H) 2`:

* **Coordinate embeddings and projections**: `singleLpCLM` and `evalLpCLM`, constructed without
  requiring `[DecidableEq ι]` on callers.
* **Operator-matrix representation and uniqueness**: `opMatrix`, norm domination
  `‖opMatrix A k l‖ ≤ ‖A‖`, algebraic linearity laws, strong-operator reconstruction
  `HasSum (fun l ↦ opMatrix A k l (f l)) ((A f) k)`, and uniqueness (`eq_of_opMatrix_eq`,
  `eq_opMatrix_of_hasSum`).
* **Full-domain matrix boundedness criterion**: every operator matrix `M : ι → ι → (H →L[𝕜] H)`
  whose coordinate series `∑' l, M k l (f l)` converges for all `f ∈ ℓ²(ι, H)` and `k : ι`
  and defines a vector in `ℓ²(ι, H)` (`IsFullDomainOpMatrix M`) arises from a unique bounded
  operator `opMatrixCLM M hM`, proved via the Banach–Steinhaus uniform boundedness principle and
  the closed graph theorem.
* **Composition, adjoints, and diagonal operators**: unconditional pointwise SOT composition
  `HasSum (fun n ↦ opMatrix A k n (opMatrix B n l v)) (opMatrix (A ∘L B) k l v)`, operator-norm
  composition when summable, adjoint matrix symmetry `opMatrix A† k l = (opMatrix A l k)†`,
  and bounded/unitary diagonal multiplication operators `diagLpCLM`.
* **Sharpness counterexample**: an explicit pair of norm-`1` operators on `ℓ²(ℕ, ℓ²(ℕ, ℂ))`
  satisfying `opMatrix (A ∘L B) 0 0 = 1` while `‖opMatrix A 0 n ∘L opMatrix B n 0‖ = 1` for
  every `n : ℕ`, showing that the matrix-product series need not converge in operator norm.

## Main declarations

* `InnerProductSpace.singleLpCLM`, `InnerProductSpace.evalLpCLM`: coordinate inclusion and
  evaluation maps on `lp (fun _ : ι ↦ H) 2`.
* `InnerProductSpace.opMatrix`: canonical `(H →L[𝕜] H)`-valued matrix of a bounded operator on
  `lp (fun _ : ι ↦ H) 2`.
* `InnerProductSpace.hasSum_opMatrix_apply`, `InnerProductSpace.apply_eq_tsum_opMatrix`,
  `InnerProductSpace.eq_of_opMatrix_eq`, `InnerProductSpace.eq_opMatrix_of_hasSum`:
  strong-operator action reconstruction and injectivity/uniqueness of `opMatrix`.
* `InnerProductSpace.IsFullDomainOpMatrix`, `InnerProductSpace.opMatrixCLM`,
  `InnerProductSpace.isFullDomainOpMatrix_iff_exists_clm`: full-domain boundedness criterion
  recovering a bounded operator from an everywhere-convergent matrix on `ℓ²(ι, H)`.
* `InnerProductSpace.hasSum_opMatrix_mul_apply`,
  `InnerProductSpace.hasSum_opMatrix_mul_of_summable`,
  `InnerProductSpace.hasSum_opMatrix_mul_of_norm_summable`,
  `InnerProductSpace.opMatrix_adjoint`: SOT and norm matrix composition and adjoint identity.
* `InnerProductSpace.diagLpCLM`, `InnerProductSpace.opMatrix_diagLpCLM`,
  `InnerProductSpace.diagLpCLM_adjoint`, `InnerProductSpace.isUnit_diagLpCLM`: bounded scalar
  diagonal multiplication operators and unitary invertibility.
* `InnerProductSpace.exists_opMatrix_comp_not_summable`: sharpness counterexample separating
  SOT matrix multiplication from operator-norm summability.

## References

* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter
open scoped ENNReal InnerProduct InnerProductSpace Topology lp

namespace InnerProductSpace

/-! ### Coordinate Embeddings, Projections, and Operator Matrices -/

section Basic

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The canonical continuous linear inclusion of `H` into the `i`-th coordinate of
`lp (fun _ : ι ↦ H) 2`, defined without requiring a `[DecidableEq ι]` instance on callers. -/
def singleLpCLM (i : ι) : H →L[𝕜] lp (fun _ : ι ↦ H) 2 := by
  classical
  exact lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2 i

/-- The canonical continuous linear projection from `lp (fun _ : ι ↦ H) 2` onto its `i`-th
coordinate `H`. -/
def evalLpCLM (i : ι) : lp (fun _ : ι ↦ H) 2 →L[𝕜] H :=
  lp.evalCLM 𝕜 (fun _ : ι ↦ H) 2 i

/-- Definitional unfolding lemma for `singleLpCLM`. -/
theorem singleLpCLM_def [DecidableEq ι] (i : ι) :
    singleLpCLM (𝕜 := 𝕜) (H := H) i = lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2 i := by
  ext v j
  classical
  simp [singleLpCLM, lp.single_apply, Pi.single_apply]

/-- Definitional unfolding lemma for `evalLpCLM`. -/
theorem evalLpCLM_def (i : ι) :
    evalLpCLM (𝕜 := 𝕜) (H := H) i = lp.evalCLM 𝕜 (fun _ : ι ↦ H) 2 i := by
  rw [evalLpCLM]

@[simp, grind =]
theorem evalLpCLM_apply (i : ι) (f : lp (fun _ : ι ↦ H) 2) :
    evalLpCLM (𝕜 := 𝕜) (H := H) i f = f i := by
  rw [evalLpCLM_def]
  exact lp.evalCLM_apply i f

@[simp, grind =]
theorem singleLpCLM_apply [DecidableEq ι] (i : ι) (v : H) :
    singleLpCLM (𝕜 := 𝕜) (H := H) i v = lp.single 2 i v := by
  rw [singleLpCLM_def]
  exact lp.singleContinuousLinearMap_apply (E := fun _ : ι ↦ H) i v

/-- Evaluating `singleLpCLM i v` at index `i` recovers `v`. -/
@[simp, grind =]
theorem singleLpCLM_apply_self (i : ι) (v : H) :
    (singleLpCLM (𝕜 := 𝕜) (H := H) i v) i = v := by
  classical
  rw [singleLpCLM_apply, lp.single_apply_self]

/-- Evaluating `singleLpCLM i v` at index `j ≠ i` yields `0`. -/
theorem singleLpCLM_apply_ne {i j : ι} (hij : j ≠ i) (v : H) :
    (singleLpCLM (𝕜 := 𝕜) (H := H) i v) j = 0 := by
  classical
  rw [singleLpCLM_apply, lp.single_apply_ne (E := fun _ : ι ↦ H) 2 i v hij]

/-- `singleLpCLM i` preserves norms pointwise. -/
@[simp, grind =]
theorem norm_singleLpCLM_apply (i : ι) (v : H) :
    ‖singleLpCLM (𝕜 := 𝕜) (H := H) i v‖ = ‖v‖ := by
  classical
  simpa only [singleLpCLM_apply] using lp.norm_single (E := fun _ : ι ↦ H) (by norm_num) i v

/-- `singleLpCLM i` is an isometry. -/
theorem isometry_singleLpCLM (i : ι) : Isometry (singleLpCLM (𝕜 := 𝕜) (H := H) i) :=
  AddMonoidHomClass.isometry_of_norm (singleLpCLM (𝕜 := 𝕜) (H := H) i).toAddMonoidHom
    (norm_singleLpCLM_apply (𝕜 := 𝕜) (H := H) i)

/-- The operator norm of `singleLpCLM i` is at most `1`. -/
theorem norm_singleLpCLM_le (i : ι) : ‖singleLpCLM (𝕜 := 𝕜) (H := H) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound (singleLpCLM (𝕜 := 𝕜) (H := H) i) zero_le_one fun v ↦ by
    rw [norm_singleLpCLM_apply, one_mul]

/-- The operator norm of `evalLpCLM i` is at most `1`. -/
theorem norm_evalLpCLM_le (i : ι) : ‖evalLpCLM (𝕜 := 𝕜) (H := H) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound (evalLpCLM (𝕜 := 𝕜) (H := H) i) zero_le_one fun f ↦ by
    rw [evalLpCLM_apply, one_mul]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f i

/-- Composing `evalLpCLM i` after `singleLpCLM i` gives the identity on `H`. -/
@[simp, grind =]
theorem evalLpCLM_comp_singleLpCLM_self (i : ι) :
    evalLpCLM (𝕜 := 𝕜) (H := H) i ∘L singleLpCLM (𝕜 := 𝕜) (H := H) i =
      ContinuousLinearMap.id 𝕜 H := by
  ext v
  simp

/-- Composing `evalLpCLM j` after `singleLpCLM i` vanishes whenever `j ≠ i`. -/
theorem evalLpCLM_comp_singleLpCLM_ne {i j : ι} (hij : j ≠ i) :
    evalLpCLM (𝕜 := 𝕜) (H := H) j ∘L singleLpCLM (𝕜 := 𝕜) (H := H) i = 0 := by
  ext v
  simp [singleLpCLM_apply_ne (𝕜 := 𝕜) hij v]

/-- Inner product against a single-coordinate vector on the left. -/
theorem inner_singleLpCLM_left (i : ι) (v : H) (f : lp (fun _ : ι ↦ H) 2) :
    ⟪singleLpCLM (𝕜 := 𝕜) (H := H) i v, f⟫_𝕜 = ⟪v, f i⟫_𝕜 := by
  classical
  simpa only [singleLpCLM_apply] using lp.inner_single_left (𝕜 := 𝕜) i v f

/-- Inner product against a single-coordinate vector on the right. -/
theorem inner_singleLpCLM_right (i : ι) (v : H) (f : lp (fun _ : ι ↦ H) 2) :
    ⟪f, singleLpCLM (𝕜 := 𝕜) (H := H) i v⟫_𝕜 = ⟪f i, v⟫_𝕜 := by
  classical
  simpa only [singleLpCLM_apply] using lp.inner_single_right (𝕜 := 𝕜) i v f

/-- Every `f : lp (fun _ : ι ↦ H) 2` is the unconditional sum of its single-coordinate pieces. -/
theorem hasSum_singleLpCLM (f : lp (fun _ : ι ↦ H) 2) :
    HasSum (fun l : ι ↦ singleLpCLM (𝕜 := 𝕜) (H := H) l (f l)) f := by
  classical
  simpa only [singleLpCLM_apply] using
    lp.hasSum_single (E := fun _ : ι ↦ H) (p := 2) ENNReal.ofNat_ne_top f

/-- The canonical `(H →L[𝕜] H)`-valued operator matrix entry `(k, l)` of a bounded operator
`A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2`. -/
def opMatrix (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) : H →L[𝕜] H :=
  evalLpCLM k ∘L A ∘L singleLpCLM l

/-- Definitional unfolding lemma for `opMatrix`. -/
theorem opMatrix_def (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    opMatrix A k l = evalLpCLM k ∘L A ∘L singleLpCLM l := by
  rw [opMatrix]

@[simp, grind =]
theorem opMatrix_apply (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (k l : ι) (v : H) :
    opMatrix A k l v = (A (singleLpCLM (𝕜 := 𝕜) l v)) k := by
  rw [opMatrix_def]
  simp

/-- Every operator matrix entry has operator norm at most `‖A‖`. -/
theorem norm_opMatrix_le (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    ‖opMatrix A k l‖ ≤ ‖A‖ := by
  rw [opMatrix_def]
  calc
    ‖evalLpCLM (𝕜 := 𝕜) k ∘L A ∘L singleLpCLM (𝕜 := 𝕜) l‖
        ≤ ‖evalLpCLM (𝕜 := 𝕜) (H := H) k‖ * ‖A ∘L singleLpCLM (𝕜 := 𝕜) l‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * ‖singleLpCLM (𝕜 := 𝕜) (H := H) l‖) := by
      gcongr
      · exact norm_evalLpCLM_le k
      · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * 1) := by
      gcongr
      exact norm_singleLpCLM_le l
    _ = ‖A‖ := by ring

@[simp, grind =]
theorem opMatrix_zero (k l : ι) :
    opMatrix (0 : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) k l = 0 := by
  ext v
  simp

/-- Diagonal entries of the identity operator matrix equal `1`. -/
theorem opMatrix_one_self (k : ι) :
    opMatrix (1 : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) k k = 1 := by
  ext v
  simp

/-- Off-diagonal entries of the identity operator matrix vanish. -/
theorem opMatrix_one_ne {k l : ι} (hkl : k ≠ l) :
    opMatrix (1 : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) k l = 0 := by
  ext v
  simp [singleLpCLM_apply_ne (𝕜 := 𝕜) hkl v]

@[simp, grind =]
theorem opMatrix_one [DecidableEq ι] (k l : ι) :
    opMatrix (1 : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) k l =
      if k = l then 1 else 0 := by
  split_ifs with h
  · subst h
    exact opMatrix_one_self k
  · exact opMatrix_one_ne h

@[simp, grind =]
theorem opMatrix_add (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    opMatrix (A + B) k l = opMatrix A k l + opMatrix B k l := by
  ext v
  simp

@[simp, grind =]
theorem opMatrix_smul (c : 𝕜) (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (k l : ι) :
    opMatrix (c • A) k l = c • opMatrix A k l := by
  ext v
  simp

@[simp, grind =]
theorem opMatrix_neg (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    opMatrix (-A) k l = -opMatrix A k l := by
  ext v
  simp

@[simp, grind =]
theorem opMatrix_sub (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    opMatrix (A - B) k l = opMatrix A k l - opMatrix B k l := by
  ext v
  simp

/-! ### Action Reconstruction and Uniqueness -/

/-- For every bounded operator `A` on `lp (fun _ : ι ↦ H) 2`, vector `f`, and coordinate `k`,
the matrix action series `∑_l (opMatrix A k l) (f l)` converges unconditionally to `(A f) k`. -/
theorem hasSum_opMatrix_apply (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (f : lp (fun _ : ι ↦ H) 2) (k : ι) :
    HasSum (fun l : ι ↦ opMatrix A k l (f l)) ((A f) k) := by
  refine ((hasSum_singleLpCLM (𝕜 := 𝕜) f).map (evalLpCLM k ∘L A)
    (evalLpCLM k ∘L A).continuous).congr_fun fun l ↦ ?_
  simp

/-- The matrix action series `fun l ↦ opMatrix A k l (f l)` is summable for all `A`, `f`, `k`. -/
theorem summable_opMatrix_apply (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (f : lp (fun _ : ι ↦ H) 2) (k : ι) :
    Summable fun l : ι ↦ opMatrix A k l (f l) :=
  (hasSum_opMatrix_apply A f k).summable

/-- Coordinate action reconstruction: `(A f) k = ∑' l, opMatrix A k l (f l)`. -/
theorem apply_eq_tsum_opMatrix (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (f : lp (fun _ : ι ↦ H) 2) (k : ι) :
    (A f) k = ∑' l : ι, opMatrix A k l (f l) :=
  (hasSum_opMatrix_apply A f k).tsum_eq.symm

/-- Two bounded operators on `lp (fun _ : ι ↦ H) 2` with identical operator matrices agree. -/
theorem eq_of_opMatrix_eq {A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2}
    (h : opMatrix A = opMatrix B) : A = B := by
  ext f k
  rw [apply_eq_tsum_opMatrix A f k, apply_eq_tsum_opMatrix B f k, h]

/-- The operator-matrix map `opMatrix` is injective. -/
theorem opMatrix_injective :
    Function.Injective
      (opMatrix : (lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) → ι → ι → (H →L[𝕜] H)) :=
  fun _ _ h ↦ eq_of_opMatrix_eq h

/-- Uniqueness of operator-matrix representation: any matrix `M` satisfying
`HasSum (fun l ↦ M k l (f l)) ((A f) k)` for all `f` and `k` equals `opMatrix A`. -/
theorem eq_opMatrix_of_hasSum (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (M : ι → ι → (H →L[𝕜] H))
    (hM : ∀ (f : lp (fun _ : ι ↦ H) 2) (k : ι), HasSum (fun l : ι ↦ M k l (f l)) ((A f) k)) :
    M = opMatrix A := by
  classical
  ext k l v
  have hsingle : HasSum (fun m : ι ↦ M k m ((singleLpCLM (𝕜 := 𝕜) l v) m)) (M k l v) := by
    refine (hasSum_ite_eq l (M k l v)).congr_fun fun m ↦ ?_
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  exact hsingle.unique (hM (singleLpCLM (𝕜 := 𝕜) l v) k)

/-- Series (`tsum`) version of `eq_opMatrix_of_hasSum`. -/
theorem eq_opMatrix_of_tsum (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (M : ι → ι → (H →L[𝕜] H))
    (hsum : ∀ (f : lp (fun _ : ι ↦ H) 2) (k : ι), Summable fun l : ι ↦ M k l (f l))
    (hM : ∀ (f : lp (fun _ : ι ↦ H) 2) (k : ι), (A f) k = ∑' l : ι, M k l (f l)) :
    M = opMatrix A :=
  eq_opMatrix_of_hasSum A M fun f k ↦ (hM f k).symm ▸ (hsum f k).hasSum

end Basic

/-! ### Full-Domain Matrix Boundedness Criterion -/

section FullDomain

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An operator matrix `M : ι → ι → (H →L[𝕜] H)` is *full-domain* on `lp (fun _ : ι ↦ H) 2`
if for every `f ∈ ℓ²(ι, H)`, each row series `∑' l, M k l (f l)` converges in `H` and the
resulting coordinate sequence lies in `ℓ²(ι, H)`. -/
def IsFullDomainOpMatrix (M : ι → ι → (H →L[𝕜] H)) : Prop :=
  ∀ f : lp (fun _ : ι ↦ H) 2,
    (∀ k : ι, Summable fun l : ι ↦ M k l (f l)) ∧
      Memℓp (fun k : ι ↦ ∑' l : ι, M k l (f l)) 2

/-- Definitional unfolding lemma for `IsFullDomainOpMatrix`. -/
theorem isFullDomainOpMatrix_def (M : ι → ι → (H →L[𝕜] H)) :
    IsFullDomainOpMatrix M ↔
      ∀ f : lp (fun _ : ι ↦ H) 2,
        (∀ k : ι, Summable fun l : ι ↦ M k l (f l)) ∧
          Memℓp (fun k : ι ↦ ∑' l : ι, M k l (f l)) 2 :=
  Iff.rfl

@[simp, grind =]
theorem isFullDomainOpMatrix_iff {M : ι → ι → (H →L[𝕜] H)} :
    IsFullDomainOpMatrix M ↔
      ∀ f : lp (fun _ : ι ↦ H) 2,
        (∀ k : ι, Summable fun l : ι ↦ M k l (f l)) ∧
          Memℓp (fun k : ι ↦ ∑' l : ι, M k l (f l)) 2 :=
  Iff.rfl

/-- Rowwise summability extracted from `IsFullDomainOpMatrix`. -/
theorem IsFullDomainOpMatrix.summable {M : ι → ι → (H →L[𝕜] H)} (hM : IsFullDomainOpMatrix M)
    (f : lp (fun _ : ι ↦ H) 2) (k : ι) :
    Summable fun l : ι ↦ M k l (f l) :=
  (hM f).1 k

/-- Output `ℓ²` membership extracted from `IsFullDomainOpMatrix`. -/
theorem IsFullDomainOpMatrix.memℓp {M : ι → ι → (H →L[𝕜] H)} (hM : IsFullDomainOpMatrix M)
    (f : lp (fun _ : ι ↦ H) 2) :
    Memℓp (fun k : ι ↦ ∑' l : ι, M k l (f l)) 2 :=
  (hM f).2

/-- The operator matrix of every bounded operator is full-domain. -/
theorem IsFullDomainOpMatrix.of_clm (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) :
    IsFullDomainOpMatrix (opMatrix A) := by
  intro f
  refine ⟨fun k ↦ summable_opMatrix_apply A f k, ?_⟩
  simpa only [← apply_eq_tsum_opMatrix A f] using lp.memℓp (A f)

/-- Finite partial row sums `f ↦ ∑ l ∈ F, M k l (f l)` as continuous linear maps. -/
private def partialRowSum (M : ι → ι → (H →L[𝕜] H)) (k : ι) (F : Finset ι) :
    lp (fun _ : ι ↦ H) 2 →L[𝕜] H :=
  ∑ l ∈ F, (M k l).comp (evalLpCLM l)

private lemma partialRowSum_apply (M : ι → ι → (H →L[𝕜] H)) (k : ι) (F : Finset ι)
    (f : lp (fun _ : ι ↦ H) 2) :
    partialRowSum M k F f = ∑ l ∈ F, M k l (f l) := by
  simp [partialRowSum]

variable [CompleteSpace H]

/-- Each row `f ↦ ∑' l, M k l (f l)` of a full-domain operator matrix is continuous and linear,
established by the Banach–Steinhaus uniform boundedness principle. -/
private def rowSumCLM (M : ι → ι → (H →L[𝕜] H)) (hM : IsFullDomainOpMatrix M) (k : ι) :
    lp (fun _ : ι ↦ H) 2 →L[𝕜] H := by
  classical
  let rowLM : lp (fun _ : ι ↦ H) 2 →ₗ[𝕜] H :=
    { toFun := fun f ↦ ∑' l : ι, M k l (f l)
      map_add' := fun f g ↦ by
        simpa only [FunLike.coe_add, Pi.add_apply, map_add] using
          (hM.summable f k).tsum_add (hM.summable g k)
      map_smul' := fun c f ↦ by
        simpa only [FunLike.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply] using
          (hM.summable f k).tsum_const_smul c }
  have hbound : ∃ C : ℝ, ∀ F : Finset ι, ‖partialRowSum M k F‖ ≤ C := by
    refine banach_steinhaus fun f ↦ ?_
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.mp (hM.summable f k) 1 zero_lt_one
    refine ⟨(∑ l ∈ F₀, ‖M k l (f l)‖) + 1, fun F ↦ ?_⟩
    rw [partialRowSum_apply]
    have hsplit : ∑ l ∈ F, M k l (f l) =
        ∑ l ∈ F ∩ F₀, M k l (f l) + ∑ l ∈ F \ F₀, M k l (f l) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F F₀).symm,
        Finset.union_comm, Finset.sdiff_union_inter]
    rw [hsplit]
    have h1 : ‖∑ l ∈ F ∩ F₀, M k l (f l)‖ ≤ ∑ l ∈ F₀, ‖M k l (f l)‖ :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ ↦ norm_nonneg _)
    have h2 : ‖∑ l ∈ F \ F₀, M k l (f l)‖ ≤ 1 :=
      (hF₀ (F \ F₀) Finset.sdiff_disjoint).le
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  let C : ℝ := max (Classical.choose hbound) 0
  have hC : ∀ F : Finset ι, ‖partialRowSum M k F‖ ≤ C :=
    fun F ↦ (Classical.choose_spec hbound F).trans (le_max_left _ _)
  exact rowLM.mkContinuous C fun f ↦ by
    have ht : Tendsto (fun F : Finset ι ↦ ‖partialRowSum M k F f‖)
        (SummationFilter.unconditional ι).filter (𝓝 ‖∑' l : ι, M k l (f l)‖) := by
      simpa only [partialRowSum_apply] using (hM.summable f k).hasSum.norm
    refine le_of_tendsto ht (Eventually.of_forall fun F ↦ ?_)
    exact (partialRowSum M k F).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right (hC F) (norm_nonneg f))

private lemma rowSumCLM_apply (M : ι → ι → (H →L[𝕜] H)) (hM : IsFullDomainOpMatrix M) (k : ι)
    (f : lp (fun _ : ι ↦ H) 2) :
    rowSumCLM M hM k f = ∑' l : ι, M k l (f l) :=
  rfl

/-- Assemble a full-domain operator matrix `M` into a bounded linear operator on
`lp (fun _ : ι ↦ H) 2` via Banach–Steinhaus (per row) and the closed graph theorem. -/
def opMatrixCLM (M : ι → ι → (H →L[𝕜] H)) (hM : IsFullDomainOpMatrix M) :
    lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2 :=
  let T : lp (fun _ : ι ↦ H) 2 →ₗ[𝕜] lp (fun _ : ι ↦ H) 2 :=
    { toFun := fun f ↦ ⟨fun k ↦ ∑' l : ι, M k l (f l), hM.memℓp f⟩
      map_add' := fun f g ↦ by
        ext k
        simpa only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, map_add] using
          (hM.summable f k).tsum_add (hM.summable g k)
      map_smul' := fun c f ↦ by
        ext k
        simpa only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply] using
          (hM.summable f k).tsum_const_smul c }
  ContinuousLinearMap.ofSeqClosedGraph (g := T) fun u x y hu hTu ↦ by
    ext k
    have hyk : Tendsto (fun n : ℕ ↦ (T (u n)) k) atTop (𝓝 (y k)) :=
      (evalLpCLM (𝕜 := 𝕜) (H := H) k).continuous.tendsto y |>.comp hTu
    have hxk : Tendsto (fun n : ℕ ↦ rowSumCLM M hM k (u n)) atTop (𝓝 (rowSumCLM M hM k x)) :=
      (rowSumCLM M hM k).continuous.tendsto x |>.comp hu
    exact tendsto_nhds_unique hyk hxk

/-- Coordinate evaluation formula for `opMatrixCLM`. -/
@[simp, grind =]
theorem opMatrixCLM_apply_apply (M : ι → ι → (H →L[𝕜] H)) (hM : IsFullDomainOpMatrix M)
    (f : lp (fun _ : ι ↦ H) 2) (k : ι) :
    opMatrixCLM M hM f k = ∑' l : ι, M k l (f l) := by
  rw [opMatrixCLM]
  rfl

/-- Series characterization of `opMatrixCLM M hM f k`. -/
theorem hasSum_opMatrixCLM_apply (M : ι → ι → (H →L[𝕜] H)) (hM : IsFullDomainOpMatrix M)
    (f : lp (fun _ : ι ↦ H) 2) (k : ι) :
    HasSum (fun l : ι ↦ M k l (f l)) (opMatrixCLM M hM f k) := by
  rw [opMatrixCLM_apply_apply]
  exact (hM.summable f k).hasSum

/-- The operator matrix of `opMatrixCLM M hM` equals `M`. -/
@[simp, grind =]
theorem opMatrix_opMatrixCLM (M : ι → ι → (H →L[𝕜] H)) (hM : IsFullDomainOpMatrix M) :
    opMatrix (opMatrixCLM M hM) = M :=
  (eq_opMatrix_of_hasSum (opMatrixCLM M hM) M fun f k ↦
    hasSum_opMatrixCLM_apply M hM f k).symm

/-- Reconstructing an operator from its own operator matrix returns the original operator. -/
theorem opMatrixCLM_opMatrix (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) :
    opMatrixCLM (opMatrix A) (IsFullDomainOpMatrix.of_clm A) = A :=
  eq_of_opMatrix_eq (opMatrix_opMatrixCLM (opMatrix A) (IsFullDomainOpMatrix.of_clm A))

/-- **Full-domain matrix boundedness criterion**: if `M` is full-domain on `lp (fun _ : ι ↦ H) 2`,
then there exists a bounded operator `A` realizing `M` and acting by `∑' l, M k l (f l)`. -/
theorem IsFullDomainOpMatrix.exists_clm {M : ι → ι → (H →L[𝕜] H)}
    (hM : IsFullDomainOpMatrix M) :
    ∃ A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2,
      opMatrix A = M ∧ ∀ f k, HasSum (fun l : ι ↦ M k l (f l)) ((A f) k) :=
  ⟨opMatrixCLM M hM, opMatrix_opMatrixCLM M hM, hasSum_opMatrixCLM_apply M hM⟩

/-- Equivalence between full-domain operator matrices and operator matrices of bounded
operators on `lp (fun _ : ι ↦ H) 2`. -/
theorem isFullDomainOpMatrix_iff_exists_clm (M : ι → ι → (H →L[𝕜] H)) :
    IsFullDomainOpMatrix M ↔
      ∃ A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2, opMatrix A = M :=
  ⟨fun hM ↦ ⟨opMatrixCLM M hM, opMatrix_opMatrixCLM M hM⟩,
    fun ⟨A, hA⟩ ↦ hA ▸ IsFullDomainOpMatrix.of_clm A⟩

end FullDomain

/-! ### Composition, Adjoints, and Diagonal Multiplication Operators -/

section CompositionAndAdjoint

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Strong operator topology matrix multiplication**: for arbitrary bounded operators `A`
and `B`, the product series `∑_n opMatrix A k n (opMatrix B n l v)` converges unconditionally to
`opMatrix (A ∘L B) k l v` for every `k, l : ι` and `v : H`. -/
theorem hasSum_opMatrix_mul_apply
    (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) (v : H) :
    HasSum (fun n : ι ↦ opMatrix A k n (opMatrix B n l v)) (opMatrix (A ∘L B) k l v) :=
  hasSum_opMatrix_apply A (B (singleLpCLM (𝕜 := 𝕜) l v)) k

/-- Pointwise `tsum` formula for the operator matrix of a composition `A ∘L B`. -/
theorem opMatrix_comp_apply
    (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) (v : H) :
    opMatrix (A ∘L B) k l v = ∑' n : ι, opMatrix A k n (opMatrix B n l v) :=
  (hasSum_opMatrix_mul_apply A B k l v).tsum_eq.symm

/-- Pointwise `tsum` formula for the operator matrix of a ring product `A * B`. -/
theorem opMatrix_mul_apply
    (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) (v : H) :
    opMatrix (A * B) k l v = ∑' n : ι, opMatrix A k n (opMatrix B n l v) :=
  opMatrix_comp_apply A B k l v

/-- When the operator product series `fun n ↦ opMatrix A k n ∘L opMatrix B n l` is summable in
operator norm, its sum equals `opMatrix (A ∘L B) k l`. -/
theorem hasSum_opMatrix_mul_of_summable
    (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι)
    (hsum : Summable fun n : ι ↦ opMatrix A k n ∘L opMatrix B n l) :
    HasSum (fun n : ι ↦ opMatrix A k n ∘L opMatrix B n l) (opMatrix (A ∘L B) k l) := by
  have hT : opMatrix (A ∘L B) k l = ∑' n : ι, opMatrix A k n ∘L opMatrix B n l := by
    ext v
    have heval : HasSum (fun n : ι ↦ (opMatrix A k n ∘L opMatrix B n l) v)
        ((∑' n : ι, opMatrix A k n ∘L opMatrix B n l) v) :=
      hsum.hasSum.map (ContinuousLinearMap.apply 𝕜 H v)
        (ContinuousLinearMap.apply 𝕜 H v).continuous
    exact (hasSum_opMatrix_mul_apply A B k l v).unique heval
  rw [hT]
  exact hsum.hasSum

/-- Operator-norm `tsum` formula for `opMatrix (A ∘L B) k l` under operator-norm summability. -/
theorem opMatrix_comp_eq_tsum_of_summable
    (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι)
    (hsum : Summable fun n : ι ↦ opMatrix A k n ∘L opMatrix B n l) :
    opMatrix (A ∘L B) k l = ∑' n : ι, opMatrix A k n ∘L opMatrix B n l :=
  (hasSum_opMatrix_mul_of_summable A B k l hsum).tsum_eq.symm

variable [CompleteSpace H]

/-- Operator-norm matrix multiplication when the product norms
`‖opMatrix A k n‖ * ‖opMatrix B n l‖` are summable over `n : ι`. -/
theorem hasSum_opMatrix_mul_of_norm_summable
    (A B : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι)
    (hnorm : Summable fun n : ι ↦ ‖opMatrix A k n‖ * ‖opMatrix B n l‖) :
    HasSum (fun n : ι ↦ opMatrix A k n ∘L opMatrix B n l) (opMatrix (A ∘L B) k l) :=
  hasSum_opMatrix_mul_of_summable A B k l <|
    hnorm.of_norm_bounded fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _

/-- **Adjoint operator matrix**: the matrix of `A†` is the conjugate transpose of the matrix of
`A`, i.e. `opMatrix A† k l = (opMatrix A l k)†`. -/
@[simp, grind =]
theorem opMatrix_adjoint (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    opMatrix (A†) k l = (opMatrix A l k)† := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ ?_
  calc
    ⟪opMatrix (A†) k l u, v⟫_𝕜
        = ⟪(A.adjoint (singleLpCLM (𝕜 := 𝕜) l u)) k, v⟫_𝕜 := by
      rw [opMatrix_apply]
    _ = ⟪A.adjoint (singleLpCLM (𝕜 := 𝕜) l u), singleLpCLM (𝕜 := 𝕜) k v⟫_𝕜 :=
      (inner_singleLpCLM_right (𝕜 := 𝕜) k v _).symm
    _ = ⟪singleLpCLM (𝕜 := 𝕜) l u, A (singleLpCLM (𝕜 := 𝕜) k v)⟫_𝕜 :=
      ContinuousLinearMap.adjoint_inner_left A _ _
    _ = ⟪u, (A (singleLpCLM (𝕜 := 𝕜) k v)) l⟫_𝕜 :=
      inner_singleLpCLM_left (𝕜 := 𝕜) l u _
    _ = ⟪u, opMatrix A l k v⟫_𝕜 := by
      rw [opMatrix_apply]

/-- Star version of `opMatrix_adjoint`. -/
@[simp, grind =]
theorem opMatrix_star (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    opMatrix (star A) k l = star (opMatrix A l k) :=
  opMatrix_adjoint A k l

/-- An operator on `lp (fun _ : ι ↦ H) 2` is self-adjoint if and only if its operator matrix is
Hermitian (`opMatrix A k l = (opMatrix A l k)†` for all `k, l`). -/
theorem isSelfAdjoint_iff_opMatrix (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) :
    IsSelfAdjoint A ↔ ∀ k l : ι, opMatrix A k l = (opMatrix A l k)† := by
  simp only [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ⟨fun h k l ↦ ?_, fun h ↦ eq_of_opMatrix_eq ?_⟩
  · rw [← opMatrix_adjoint, h]
  · ext k l v
    simpa only [opMatrix_adjoint] using DFunLike.congr_fun (h k l).symm v

end CompositionAndAdjoint

section Diagonal

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded diagonal scalar multiplication on `lp (fun _ : ι ↦ H) 2`, acting coordinatewise by
`(diagLpCLM d hd f) i = d i • f i`. -/
def diagLpCLM (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) :
    lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2 :=
  lp.mapCLM 2 (fun i ↦ d i • ContinuousLinearMap.id 𝕜 H)
    (le_max_right (Classical.choose hd) 0)
    fun i ↦ (norm_smul_le (d i) (ContinuousLinearMap.id 𝕜 H)).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        ((Classical.choose_spec hd i).trans (le_max_left _ _))

/-- Definitional unfolding lemma for `diagLpCLM`. -/
theorem diagLpCLM_def (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) :
    diagLpCLM (H := H) d hd =
      lp.mapCLM 2 (fun i ↦ d i • ContinuousLinearMap.id 𝕜 H)
        (le_max_right (Classical.choose hd) 0)
        fun i ↦ (norm_smul_le (d i) (ContinuousLinearMap.id 𝕜 H)).trans <|
          (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
            ((Classical.choose_spec hd i).trans (le_max_left _ _)) := by
  rw [diagLpCLM]

@[simp, grind =]
theorem diagLpCLM_apply_apply (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C)
    (f : lp (fun _ : ι ↦ H) 2) (i : ι) :
    diagLpCLM (H := H) d hd f i = d i • f i := by
  rw [diagLpCLM_def]
  simp

/-- `diagLpCLM` scales single-coordinate vectors `singleLpCLM i v` by `d i`. -/
@[simp, grind =]
theorem diagLpCLM_singleLpCLM (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) (i : ι) (v : H) :
    diagLpCLM (H := H) d hd (singleLpCLM (𝕜 := 𝕜) i v) = singleLpCLM (𝕜 := 𝕜) i (d i • v) := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [singleLpCLM_apply_ne (𝕜 := 𝕜) h]

/-- Diagonal entries of `opMatrix (diagLpCLM d hd)` act by `d k • 1`. -/
theorem opMatrix_diagLpCLM_self (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) (k : ι) :
    opMatrix (diagLpCLM (H := H) d hd) k k = d k • 1 := by
  ext v
  simp

/-- Off-diagonal entries of `opMatrix (diagLpCLM d hd)` vanish. -/
theorem opMatrix_diagLpCLM_ne (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) {k l : ι}
    (hkl : k ≠ l) :
    opMatrix (diagLpCLM (H := H) d hd) k l = 0 := by
  ext v
  simp [singleLpCLM_apply_ne (𝕜 := 𝕜) hkl]

@[simp, grind =]
theorem opMatrix_diagLpCLM [DecidableEq ι] (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C)
    (k l : ι) :
    opMatrix (diagLpCLM (H := H) d hd) k l = if k = l then d k • 1 else 0 := by
  split_ifs with h
  · subst h
    exact opMatrix_diagLpCLM_self d hd k
  · exact opMatrix_diagLpCLM_ne d hd h

/-- Left-composing with a diagonal multiplier scales row `k` of `opMatrix` by `d k`. -/
@[simp, grind =]
theorem opMatrix_diagLpCLM_comp (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C)
    (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    opMatrix (diagLpCLM (H := H) d hd ∘L A) k l = d k • opMatrix A k l := by
  ext v
  simp

/-- Right-composing with a diagonal multiplier scales column `l` of `opMatrix` by `d l`. -/
@[simp, grind =]
theorem opMatrix_comp_diagLpCLM (A : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2)
    (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) (k l : ι) :
    opMatrix (A ∘L diagLpCLM (H := H) d hd) k l = d l • opMatrix A k l := by
  ext v
  simp

/-- Uniform norm bound on `diagLpCLM` when `∀ i, ‖d i‖ ≤ C` with `0 ≤ C`. -/
theorem norm_diagLpCLM_le (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) {C : ℝ} (hC : 0 ≤ C)
    (hdC : ∀ i, ‖d i‖ ≤ C) :
    ‖diagLpCLM (H := H) d hd‖ ≤ C := by
  have hcongr : diagLpCLM (H := H) d hd =
      lp.mapCLM 2 (fun i ↦ d i • ContinuousLinearMap.id 𝕜 H) hC
        fun i ↦ (norm_smul_le (d i) (ContinuousLinearMap.id 𝕜 H)).trans <|
          (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
            (hdC i) := by
    ext f i
    simp
  rw [hcongr]
  exact lp.norm_mapCLM_le 2 _ hC _

/-- Every bounded diagonal multiplier whose entries are uniformly bounded away from zero is a unit
in `lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2`. -/
theorem isUnit_diagLpCLM_of_norm_ge (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hdδ : ∀ i, δ ≤ ‖d i‖) :
    IsUnit (diagLpCLM (H := H) d hd) := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i hi ↦ by
    have : δ ≤ 0 := by simpa [hi] using hdδ i
    linarith
  have hd_inv : ∃ C', ∀ i, ‖(d i)⁻¹‖ ≤ C' :=
    ⟨δ⁻¹, fun i ↦ by
      rw [norm_inv]
      exact inv_anti₀ hδ (hdδ i)⟩
  refine ⟨⟨diagLpCLM d hd, diagLpCLM (fun i ↦ (d i)⁻¹) hd_inv, ?_, ?_⟩, rfl⟩
  · ext f i
    simp [ContinuousLinearMap.mul_def, smul_smul, mul_inv_cancel₀ (hd_ne i)]
  · ext f i
    simp [ContinuousLinearMap.mul_def, smul_smul, inv_mul_cancel₀ (hd_ne i)]

/-- A unimodular diagonal multiplier (`∀ i, ‖d i‖ = 1`) is a unit (boundedly invertible). -/
theorem isUnit_diagLpCLM (d : ι → 𝕜) (hd1 : ∀ i, ‖d i‖ = 1) :
    IsUnit (diagLpCLM (H := H) d ⟨1, fun i ↦ (hd1 i).le⟩) :=
  isUnit_diagLpCLM_of_norm_ge d ⟨1, fun i ↦ (hd1 i).le⟩ zero_lt_one fun i ↦ (hd1 i).ge

variable [CompleteSpace H]

/-- The adjoint of a diagonal multiplication operator conjugates its multiplier sequence. -/
@[simp, grind =]
theorem diagLpCLM_adjoint (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) :
    (diagLpCLM (H := H) d hd)† =
      diagLpCLM (H := H) (fun i ↦ star (d i))
        (hd.imp fun _ hC i ↦ (norm_star (d i)).symm ▸ hC i) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  simp only [lp.inner_eq_tsum, diagLpCLM_apply_apply, inner_smul_left, inner_smul_right,
    RCLike.star_def, starRingEnd_self_apply]

/-- Star version of `diagLpCLM_adjoint`. -/
@[simp, grind =]
theorem diagLpCLM_star (d : ι → 𝕜) (hd : ∃ C, ∀ i, ‖d i‖ ≤ C) :
    star (diagLpCLM (H := H) d hd) =
      diagLpCLM (H := H) (fun i ↦ star (d i))
        (hd.imp fun _ hC i ↦ (norm_star (d i)).symm ▸ hC i) :=
  diagLpCLM_adjoint d hd

/-- A unimodular diagonal multiplier (`∀ i, ‖d i‖ = 1`) is unitary on `lp (fun _ : ι ↦ H) 2`. -/
theorem diagLpCLM_mem_unitary (d : ι → 𝕜) (hd1 : ∀ i, ‖d i‖ = 1) :
    diagLpCLM (H := H) d ⟨1, fun i ↦ (hd1 i).le⟩ ∈
      unitary (lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2) := by
  have hmul : ∀ i : ι, (starRingEnd 𝕜) (d i) * d i = 1 := fun i ↦ by
    simpa [hd1 i] using RCLike.conj_mul (d i)
  have hmul' : ∀ i : ι, d i * (starRingEnd 𝕜) (d i) = 1 := fun i ↦ by
    rw [mul_comm]
    exact hmul i
  rw [Unitary.mem_iff]
  constructor
  · ext f i
    simp [ContinuousLinearMap.mul_def, smul_smul, hmul i]
  · ext f i
    simp [ContinuousLinearMap.mul_def, smul_smul, hmul' i]

end Diagonal

/-! ### Sharpness Counterexample: SOT vs. Operator-Norm Matrix Multiplication -/

section Counterexample

private abbrev Seqℓ2 := lp (fun _ : ℕ ↦ ℂ) 2

private def seqBasisVec (n : ℕ) : Seqℓ2 :=
  lp.single 2 n (1 : ℂ)

private lemma norm_seqBasisVec (n : ℕ) : ‖seqBasisVec n‖ = 1 := by
  simp [seqBasisVec]

private def seqRankOneProj (n : ℕ) : Seqℓ2 →L[ℂ] Seqℓ2 :=
  rankOne ℂ (seqBasisVec n) (seqBasisVec n)

private lemma norm_seqRankOneProj (n : ℕ) : ‖seqRankOneProj n‖ = 1 := by
  simp [seqRankOneProj, norm_seqBasisVec]

private lemma seqRankOneProj_apply_coord (n m : ℕ) (x : Seqℓ2) :
    (seqRankOneProj n x) m = if m = n then x n else 0 := by
  have hinner : ⟪seqBasisVec n, x⟫_ℂ = x n := by
    rw [seqBasisVec, lp.inner_single_left]
    simp
  rw [seqRankOneProj, rankOne_apply, hinner, seqBasisVec]
  by_cases h : m = n
  · subst h
    simp
  · simp [h]

private def diagExtractLM : lp (fun _ : ℕ ↦ Seqℓ2) 2 →ₗ[ℂ] Seqℓ2 where
  toFun f := ⟨fun n ↦ (f n) n, by
    refine Memℓp.mono (lp.toNorm f).memℓp fun n ↦ ?_
    simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f n) n⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma norm_diagExtractLM_le (f : lp (fun _ : ℕ ↦ Seqℓ2) 2) :
    ‖diagExtractLM f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).1 ?_
  rw [lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ ℂ) hp,
    lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ Seqℓ2) hp]
  have hsum1 : Summable fun n : ℕ ↦ ‖(diagExtractLM f) n‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp (diagExtractLM f)).summable hp
  have hsum2 : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp f).summable hp
  refine hsum1.tsum_le_tsum (fun n ↦ ?_) hsum2
  exact Real.rpow_le_rpow (norm_nonneg _)
    (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f n) n) hp.le

private def diagExtractCLM : lp (fun _ : ℕ ↦ Seqℓ2) 2 →L[ℂ] Seqℓ2 :=
  diagExtractLM.mkContinuous 1 norm_diagExtractLM_le

private lemma diagExtractCLM_apply_coord (f : lp (fun _ : ℕ ↦ Seqℓ2) 2) (n : ℕ) :
    diagExtractCLM f n = (f n) n :=
  rfl

private lemma norm_diagExtractCLM_le : ‖diagExtractCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le diagExtractLM zero_le_one norm_diagExtractLM_le

private def diagSpreadLM : Seqℓ2 →ₗ[ℂ] lp (fun _ : ℕ ↦ Seqℓ2) 2 where
  toFun x := ⟨fun n ↦ lp.single 2 n (x n), by
    refine Memℓp.mono (lp.toNorm x).memℓp fun n ↦ ?_
    simp⟩
  map_add' x y := lp.ext <|
    funext fun n ↦ lp.single_add (E := fun _ : ℕ ↦ ℂ) 2 n (x n) (y n)
  map_smul' c x := lp.ext <|
    funext fun n ↦ lp.single_smul (E := fun _ : ℕ ↦ ℂ) 2 n c (x n)

private lemma norm_diagSpreadLM_apply (x : Seqℓ2) : ‖diagSpreadLM x‖ = ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).1 ?_ |>.antisymm ?_
  · rw [lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ Seqℓ2) hp,
      lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ ℂ) hp]
    simp [diagSpreadLM]
  · refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).1 ?_
    rw [lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ ℂ) hp,
      lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ Seqℓ2) hp]
    simp [diagSpreadLM]

private def diagSpreadCLM : Seqℓ2 →L[ℂ] lp (fun _ : ℕ ↦ Seqℓ2) 2 :=
  diagSpreadLM.mkContinuous 1 fun x ↦ by rw [one_mul, norm_diagSpreadLM_apply]

private lemma diagSpreadCLM_apply_coord (x : Seqℓ2) (n : ℕ) :
    diagSpreadCLM x n = lp.single 2 n (x n) :=
  rfl

private lemma norm_diagSpreadCLM_apply (x : Seqℓ2) : ‖diagSpreadCLM x‖ = ‖x‖ :=
  norm_diagSpreadLM_apply x

private lemma norm_diagSpreadCLM_le : ‖diagSpreadCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le diagSpreadLM zero_le_one fun x ↦ by
    rw [one_mul, norm_diagSpreadLM_apply]

/-- **Sharpness counterexample (SOT vs. operator-norm matrix multiplication)**: there exist
norm-`1` operators `A, B : lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2 →L[ℂ] ...` such that
`opMatrix (A ∘L B) 0 0 = 1` (indeed `opMatrix A 0 n = P_n = opMatrix B n 0`, the rank-`1`
projections onto standard basis vectors), while `‖opMatrix A 0 n ∘L opMatrix B n 0‖ = 1` for
every `n : ℕ`, so the product series does not converge in operator norm. -/
theorem exists_opMatrix_comp_not_summable :
    ∃ A B : lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2 →L[ℂ]
        lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2,
      ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ opMatrix (A ∘L B) 0 0 = 1 ∧
        (∀ n : ℕ, ‖opMatrix A 0 n ∘L opMatrix B n 0‖ = 1) ∧
        ¬ Summable (fun n : ℕ ↦ opMatrix A 0 n ∘L opMatrix B n 0) := by
  let A : lp (fun _ : ℕ ↦ Seqℓ2) 2 →L[ℂ] lp (fun _ : ℕ ↦ Seqℓ2) 2 :=
    singleLpCLM 0 ∘L diagExtractCLM
  let B : lp (fun _ : ℕ ↦ Seqℓ2) 2 →L[ℂ] lp (fun _ : ℕ ↦ Seqℓ2) 2 :=
    diagSpreadCLM ∘L evalLpCLM 0
  have hA_le : ‖A‖ ≤ 1 := by
    calc
      ‖A‖ ≤ ‖singleLpCLM (𝕜 := ℂ) (H := Seqℓ2) 0‖ * ‖diagExtractCLM‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
        gcongr
        · exact norm_singleLpCLM_le 0
        · exact norm_diagExtractCLM_le
      _ = 1 := one_mul 1
  have hB_le : ‖B‖ ≤ 1 := by
    calc
      ‖B‖ ≤ ‖diagSpreadCLM‖ * ‖evalLpCLM (𝕜 := ℂ) (H := Seqℓ2) 0‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
        gcongr
        · exact norm_diagSpreadCLM_le
        · exact norm_evalLpCLM_le 0
      _ = 1 := one_mul 1
  let f₀ : lp (fun _ : ℕ ↦ Seqℓ2) 2 := singleLpCLM (𝕜 := ℂ) 0 (seqBasisVec 0)
  have hf₀ : ‖f₀‖ = 1 := by simp [f₀, norm_seqBasisVec]
  have hA_norm : ‖A‖ = 1 := by
    refine le_antisymm hA_le ?_
    have hAf₀ : ‖A f₀‖ = 1 := by
      have hdiag : diagExtractCLM f₀ = seqBasisVec 0 := by
        ext m
        rw [diagExtractCLM_apply_coord]
        by_cases hm : m = 0
        · subst hm; simp [f₀, seqBasisVec]
        · simp [f₀, seqBasisVec, Pi.single_eq_of_ne hm]
      simp [A, hdiag, norm_seqBasisVec]
    simpa [hf₀, hAf₀] using A.le_opNorm f₀
  have hB_norm : ‖B‖ = 1 := by
    refine le_antisymm hB_le ?_
    have hBf₀ : ‖B f₀‖ = 1 := by
      have hev : evalLpCLM (𝕜 := ℂ) (H := Seqℓ2) 0 f₀ = seqBasisVec 0 := by
        simp [f₀]
      have hsp : ‖diagSpreadCLM (seqBasisVec 0)‖ = 1 := by
        rw [norm_diagSpreadCLM_apply, norm_seqBasisVec]
      simpa [B, hev] using hsp
    simpa [hf₀, hBf₀] using B.le_opNorm f₀
  have hAB : opMatrix (A ∘L B) 0 0 = 1 := by
    ext x m
    simp [A, B, diagExtractCLM_apply_coord, diagSpreadCLM_apply_coord]
  have hAn : ∀ n : ℕ, opMatrix A 0 n = seqRankOneProj n := fun n ↦ by
    ext x m
    rw [opMatrix_apply, seqRankOneProj_apply_coord]
    simp only [A, ContinuousLinearMap.comp_apply, singleLpCLM_apply_self,
      diagExtractCLM_apply_coord]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  have hBn : ∀ n : ℕ, opMatrix B n 0 = seqRankOneProj n := fun n ↦ by
    ext x m
    rw [opMatrix_apply, seqRankOneProj_apply_coord]
    simp only [B, ContinuousLinearMap.comp_apply, evalLpCLM_apply, singleLpCLM_apply_self,
      diagSpreadCLM_apply_coord]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  have hprod : ∀ n : ℕ, opMatrix A 0 n ∘L opMatrix B n 0 = seqRankOneProj n := fun n ↦ by
    rw [hAn n, hBn n]
    ext x m
    simp [seqRankOneProj_apply_coord]
  have hnorm_prod : ∀ n : ℕ, ‖opMatrix A 0 n ∘L opMatrix B n 0‖ = 1 := fun n ↦ by
    rw [hprod n, norm_seqRankOneProj]
  refine ⟨A, B, hA_norm, hB_norm, hAB, hnorm_prod, fun hsum ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ‖opMatrix A 0 n ∘L opMatrix B n 0‖) atTop (𝓝 0) := by
    simpa only [← Nat.cofinite_eq_atTop, _root_.norm_zero] using hsum.tendsto_cofinite_zero.norm
  simp_rw [hnorm_prod] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

end Counterexample

end InnerProductSpace
