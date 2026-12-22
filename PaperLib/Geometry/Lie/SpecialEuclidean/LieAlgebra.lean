module

public import PaperLib.Geometry.Euclidean.SpecialEuclidean.Defs
public import PaperLib.Geometry.Lie.SpecialEuclidean.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.Units.Basic

import PaperLib.Geometry.Euclidean.CayleyTransform
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

/-!
# The Special Euclidean Lie Algebra `se(n)` and Three-Dimensional Screw Lie Algebra `se(3, R)`

This module develops, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), both the general-dimension real special Euclidean Lie algebra
$\mathfrak{se}(n) \le \mathfrak{gl}_{n+1}(\mathbb{R})$ of infinitesimal rigid motions
$\begin{bmatrix} A & w \\ 0 & 0 \end{bmatrix}$ ($A \in \mathfrak{so}(n)$, $w \in \mathbb{R}^n$) and
the three-dimensional screw Lie algebra $\mathfrak{se}(3, R)$ on `EuclideanGeometry.Screw R` over
an arbitrary commutative ring $R$, together with their canonical real Lie algebra isomorphism in
dimension $n = 3$.

## Main definitions

- `PaperLib.Matrix.affineLieMatrix`: the $(n + 1) \times (n + 1)$ infinitesimal rigid-motion matrix
  $\begin{bmatrix} A & w \\ 0 & 0 \end{bmatrix}$.
- `PaperLib.LieAlgebra.SpecialEuclidean.se`: the Lie subalgebra
  $\mathfrak{se}(n) \le \mathfrak{gl}_{n+1}(\mathbb{R})$.
- `PaperLib.LieAlgebra.SpecialEuclidean.seLinearEquiv`,
  `PaperLib.LieAlgebra.SpecialEuclidean.soLinearEquivSkewAdjoint`,
  `PaperLib.LieAlgebra.SpecialEuclidean.seDerivation`,
  `PaperLib.LieAlgebra.SpecialEuclidean.seSemiDirectLieEquiv`: linear, skew-adjoint, and
  semidirect-sum $\mathbb{R}^n \rtimes \mathfrak{so}(n)$ identifications for $\mathfrak{se}(n)$.
- `PaperLib.EuclideanGeometry.Screw.instBracket`,
  `PaperLib.EuclideanGeometry.Screw.instLieRing`,
  `PaperLib.EuclideanGeometry.Screw.instLieAlgebra`: screw product Lie bracket and $R$-Lie algebra
  structure on `EuclideanGeometry.Screw R` ($\mathfrak{se}(3, R)$).
- `PaperLib.EuclideanGeometry.Screw.adMatrix`,
  `PaperLib.EuclideanGeometry.Screw.adAngMatrix`,
  `PaperLib.EuclideanGeometry.Screw.adLinMatrix`: the $6 \times 6$ infinitesimal adjoint matrix
  $\mathbf{ad}_{\mathbf{X}}$ and its pure angular and pure linear components.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.adjointLieEquiv`: bundled $R$-Lie algebra
  automorphism $\mathrm{Ad}_C : \mathfrak{se}(3, R) \simeq_{\mathfrak{lie}} \mathfrak{se}(3, R)$.
- `PaperLib.LieAlgebra.SpecialEuclidean.screwLieEquivSe3`: canonical real Lie algebra isomorphism
  identifying `EuclideanGeometry.Screw ℝ` with `PaperLib.LieAlgebra.SpecialEuclidean.se 3`.

## Main results

- `PaperLib.Matrix.affineLieMatrix_mul`, `PaperLib.Matrix.affineLieMatrix_pow_succ`,
  `PaperLib.Matrix.eq_affineLieMatrix_iff`: block multiplication, powers, and characterization of
  infinitesimal rigid-motion matrices.
- `PaperLib.LieAlgebra.SpecialEuclidean.mem_se_iff`,
  `PaperLib.LieAlgebra.SpecialEuclidean.mem_se_iff_exists`,
  `PaperLib.LieAlgebra.SpecialEuclidean.bracket_affineLieMatrix`,
  `PaperLib.LieAlgebra.SpecialEuclidean.finrank_se`: membership characterizations, Lie bracket
  formula, and dimension $\dim \mathfrak{se}(n) = n(n + 1)/2$.
- `PaperLib.Matrix.seRotBlock_exp_affineLieMatrix`,
  `PaperLib.Matrix.seTransVec_exp_affineLieMatrix`,
  `PaperLib.Matrix.exp_affineLieMatrix_eq_affineHomogeneousMatrix`,
  `PaperLib.Matrix.expUnit_affineLieMatrix_mem_specialEuclideanSubgroup`,
  `PaperLib.Matrix.forall_exp_smul_mem_se_iff`,
  `PaperLib.Matrix.forall_expUnit_smul_mem_specialEuclideanSubgroup_iff_mem_se`: block matrix
  exponential formula and one-parameter subgroup characterization of $\mathfrak{se}(n)$ inside
  $\mathrm{SE}(n)$.
- `PaperLib.EuclideanGeometry.Screw.hatMatrix_lie`,
  `PaperLib.EuclideanGeometry.Screw.toVec_lie`,
  `PaperLib.EuclideanGeometry.Screw.adMatrix_lie`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.adjoint_lie`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.AdMatrix_mul_adMatrix_mul_inv`: matrix commutator
  homomorphisms and adjoint conjugation intertwining on $\mathfrak{se}(3, R)$.
- `PaperLib.EuclideanGeometry.Screw.reciprocal_lie_add_lie`,
  `PaperLib.EuclideanGeometry.Screw.trace_adMatrix`,
  `PaperLib.EuclideanGeometry.Screw.exists_lie_ne_zero`,
  `PaperLib.EuclideanGeometry.Screw.not_exists_posDef_adInvariant_bilin`: infinitesimal
  $\mathrm{ad}$-invariance of Klein's reciprocal form, unimodularity, non-abelianness, and
  obstruction to $\mathrm{ad}$-invariant positive-definite bilinear forms.

## References

- J. M. Selig, *Geometric Fundamentals of Robotics*, 2nd ed., Monographs in Computer Science,
  Springer, New York, 2005, `doi:10.1007/b138859`.
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics 222, Springer, Cham, 2015, `doi:10.1007/978-3-319-13467-3`.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer, New York, 1972, `doi:10.1007/978-1-4612-6398-2`.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
- F. C. Park, *Distance Metrics on the Rigid-Body Motions with Applications to Mechanism Design*,
  J. Mech. Des. **117** (1995), no. 1, 48–54, `doi:10.1115/1.2826116`.
- V. Sonneville, A. Cardona, and O. Brüls, *Geometrically exact beam finite element formulated on
  the special Euclidean group*, Comput. Methods Appl. Mech. Engrg. **268** (2014), 451–474,
  `doi:10.1016/j.cma.2013.10.008`.
* A. Sanand Amita Dilip, Chirayu D. Athalye, *Structural Controllability of Bilinear Systems on
  $\mathbb{SE(n)}$*, arXiv:2310.00589 (2023) (source licensed under CC BY 4.0).

## Tags

special Euclidean Lie algebra, se(n), se(3), screw theory, infinitesimal adjoint, matrix
exponential, one-parameter subgroup, unimodularity, Klein reciprocal form
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section AffineLieMatrix

variable {n : ℕ}

/-- The `(n + 1) × (n + 1)` infinitesimal rigid-motion matrix
$\begin{bmatrix} A & w \\ 0 & 0 \end{bmatrix}$ associated to `A : Matrix (Fin n) (Fin n) ℝ` and
`w : Fin n → ℝ`. -/
@[expose] def affineLieMatrix (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  _root_.Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (A i) (w i)) 0)

/-- Definitional unfolding of `PaperLib.Matrix.affineLieMatrix`. -/
theorem affineLieMatrix_def (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    affineLieMatrix A w = _root_.Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (A i) (w i)) 0) :=
  rfl

@[simp, grind =]
theorem affineLieMatrix_castSucc_castSucc (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (i j : Fin n) :
    affineLieMatrix A w i.castSucc j.castSucc = A i j := by
  simp [affineLieMatrix]

@[simp, grind =]
theorem affineLieMatrix_castSucc_last (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (i : Fin n) :
    affineLieMatrix A w i.castSucc (Fin.last n) = w i := by
  simp [affineLieMatrix]

@[simp, grind =]
theorem affineLieMatrix_last_castSucc (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (j : Fin n) :
    affineLieMatrix A w (Fin.last n) j.castSucc = 0 := by
  simp [affineLieMatrix]

@[simp, grind =]
theorem affineLieMatrix_last_last (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    affineLieMatrix A w (Fin.last n) (Fin.last n) = 0 := by
  simp [affineLieMatrix]

@[simp, grind =]
theorem seRotBlock_affineLieMatrix (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    seRotBlock (affineLieMatrix A w) = A := by
  ext i j
  simp

@[simp, grind =]
theorem seTransVec_affineLieMatrix (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    seTransVec (affineLieMatrix A w) = w := by
  ext i
  simp

@[simp, grind =]
theorem affineLieMatrix_zero_zero :
    affineLieMatrix (0 : _root_.Matrix (Fin n) (Fin n) ℝ) 0 = 0 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

@[simp, grind =]
theorem affineLieMatrix_add (A₁ A₂ : _root_.Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℝ) :
    affineLieMatrix (A₁ + A₂) (w₁ + w₂) = affineLieMatrix A₁ w₁ + affineLieMatrix A₂ w₂ := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

@[simp, grind =]
theorem affineLieMatrix_sub (A₁ A₂ : _root_.Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℝ) :
    affineLieMatrix (A₁ - A₂) (w₁ - w₂) = affineLieMatrix A₁ w₁ - affineLieMatrix A₂ w₂ := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

@[simp, grind =]
theorem affineLieMatrix_neg (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    affineLieMatrix (-A) (-w) = -affineLieMatrix A w := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

@[simp, grind =]
theorem affineLieMatrix_smul (c : ℝ) (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    affineLieMatrix (c • A) (c • w) = c • affineLieMatrix A w := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

@[simp, grind =]
theorem affineLieMatrix_mul (A₁ A₂ : _root_.Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℝ) :
    affineLieMatrix A₁ w₁ * affineLieMatrix A₂ w₂ = affineLieMatrix (A₁ * A₂) (A₁ *ᵥ w₂) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct]

@[simp, grind =]
theorem affineLieMatrix_inj {A₁ A₂ : _root_.Matrix (Fin n) (Fin n) ℝ} {w₁ w₂ : Fin n → ℝ} :
    affineLieMatrix A₁ w₁ = affineLieMatrix A₂ w₂ ↔ A₁ = A₂ ∧ w₁ = w₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hw⟩ ↦ by rw [hA, hw]⟩
  · simpa using congrArg seRotBlock h
  · simpa using congrArg seTransVec h

/-- Characterization of matrices in infinitesimal rigid-motion block form. -/
theorem eq_affineLieMatrix_iff (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    M = affineLieMatrix (seRotBlock M) (seTransVec M) ↔
      ∀ j : Fin (n + 1), M (Fin.last n) j = 0 := by
  constructor
  · intro h j
    cases j using Fin.lastCases <;> rw [h] <;> simp
  · intro h
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [h]

/-- Inductive block formula for positive powers of `PaperLib.Matrix.affineLieMatrix A w`. -/
theorem affineLieMatrix_pow_succ (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (k : ℕ) :
    (affineLieMatrix A w) ^ (k + 1) = affineLieMatrix (A ^ (k + 1)) (A ^ k *ᵥ w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, affineLieMatrix_mul, mulVec_mulVec, ← pow_succ', ← pow_succ']

/-- Top-left block of every power `(affineLieMatrix A w) ^ k` is `A ^ k`. -/
@[simp]
theorem seRotBlock_affineLieMatrix_pow (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (k : ℕ) :
    seRotBlock ((affineLieMatrix A w) ^ k) = A ^ k := by
  cases k with
  | zero => simp
  | succ k => simp [affineLieMatrix_pow_succ]

end AffineLieMatrix

end PaperLib.Matrix

namespace PaperLib.LieAlgebra.SpecialEuclidean

open _root_.Matrix PaperLib.Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The special Euclidean Lie algebra $\mathfrak{se}(n) \le \mathfrak{gl}_{n+1}(\mathbb{R})$,
consisting of matrices $\begin{bmatrix} A & w \\ 0 & 0 \end{bmatrix}$ with $A \in \mathfrak{so}(n)$
and $w \in \mathbb{R}^n$. -/
@[expose] def se (n : ℕ) : LieSubalgebra ℝ (_root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  carrier := {M | seRotBlock M ∈ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ ∧
    ∀ j : Fin (n + 1), M (Fin.last n) j = 0}
  zero_mem' := ⟨zero_mem _, fun _ ↦ rfl⟩
  add_mem' {X Y} hX hY := ⟨add_mem hX.1 hY.1, fun j ↦ by simp [hX.2 j, hY.2 j]⟩
  smul_mem' c {X} hX := ⟨Submodule.smul_mem _ c hX.1, fun j ↦ by simp [hX.2 j]⟩
  lie_mem' {X Y} hX hY := by
    have hXeq : X = affineLieMatrix (seRotBlock X) (seTransVec X) :=
      (eq_affineLieMatrix_iff X).mpr hX.2
    have hYeq : Y = affineLieMatrix (seRotBlock Y) (seTransVec Y) :=
      (eq_affineLieMatrix_iff Y).mpr hY.2
    have hlie : ⁅X, Y⁆ = affineLieMatrix ⁅seRotBlock X, seRotBlock Y⁆
        (seRotBlock X *ᵥ seTransVec Y - seRotBlock Y *ᵥ seTransVec X) := by
      conv_lhs => rw [hXeq, hYeq]
      simp [LieRing.of_associative_ring_bracket]
    rw [hlie]
    refine ⟨?_, fun j ↦ ?_⟩
    · simpa using LieSubalgebra.lie_mem _ hX.1 hY.1
    · cases j using Fin.lastCases <;> simp

variable {n : ℕ}

/-- Block membership characterization for `PaperLib.LieAlgebra.SpecialEuclidean.se n`. -/
@[grind =]
theorem mem_se_iff (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    M ∈ se n ↔
      seRotBlock M ∈ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ ∧
        ∀ j : Fin (n + 1), M (Fin.last n) j = 0 :=
  Iff.rfl

/-- Existential block membership characterization for
`PaperLib.LieAlgebra.SpecialEuclidean.se n`. -/
theorem mem_se_iff_exists (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    M ∈ se n ↔ ∃ A ∈ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ, ∃ w : Fin n → ℝ,
      M = affineLieMatrix A w := by
  constructor
  · intro hM
    exact ⟨seRotBlock M, hM.1, seTransVec M, (eq_affineLieMatrix_iff M).mpr hM.2⟩
  · rintro ⟨A, hA, w, rfl⟩
    refine ⟨by simpa using hA, fun j ↦ ?_⟩
    cases j using Fin.lastCases <;> simp

/-- `PaperLib.Matrix.affineLieMatrix A w` lies in `se n` whenever
`A ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ`. -/
theorem affineLieMatrix_mem_se {A : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ) (w : Fin n → ℝ) :
    affineLieMatrix A w ∈ se n :=
  (mem_se_iff_exists _).mpr ⟨A, hA, w, rfl⟩

/-- The Lie bracket of two `affineLieMatrix` matrices. -/
@[simp]
theorem bracket_affineLieMatrix (A₁ A₂ : _root_.Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℝ) :
    ⁅affineLieMatrix A₁ w₁, affineLieMatrix A₂ w₂⁆ =
      affineLieMatrix ⁅A₁, A₂⁆ (A₁ *ᵥ w₂ - A₂ *ᵥ w₁) := by
  simp [LieRing.of_associative_ring_bracket]

/-- Linear equivalence identifying `PaperLib.LieAlgebra.SpecialEuclidean.se n` with
`so (Fin n) ℝ × (Fin n → ℝ)`. -/
def seLinearEquiv (n : ℕ) :
    se n ≃ₗ[ℝ] _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ × (Fin n → ℝ) where
  toFun X := (⟨seRotBlock X.val, X.property.1⟩, seTransVec X.val)
  invFun p := ⟨affineLieMatrix p.1.val p.2, affineLieMatrix_mem_se p.1.property p.2⟩
  left_inv X := Subtype.ext ((eq_affineLieMatrix_iff X.val).mpr X.property.2).symm
  right_inv p := by ext <;> simp
  map_add' X Y := by ext <;> simp
  map_smul' c X := by ext <;> simp

@[simp]
theorem seLinearEquiv_apply (X : se n) :
    seLinearEquiv n X = (⟨seRotBlock X.val, X.property.1⟩, seTransVec X.val) := by
  rfl

@[simp]
theorem seLinearEquiv_symm_apply
    (p : _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ × (Fin n → ℝ)) :
    ((seLinearEquiv n).symm p : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineLieMatrix p.1.val p.2 := by
  rfl

/-- Linear isomorphism identifying `LieAlgebra.Orthogonal.so (Fin n) ℝ` with
`skewAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
def soLinearEquivSkewAdjoint (n : ℕ) :
    _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ ≃ₗ[ℝ]
      skewAdjoint (_root_.Matrix (Fin n) (Fin n) ℝ) where
  toFun A := ⟨A.val, _root_.Matrix.mem_skewAdjoint_matrix_iff.mpr
    ((_root_.LieAlgebra.Orthogonal.mem_so (Fin n) ℝ A.val).mp A.property)⟩
  invFun A := ⟨A.val, (_root_.LieAlgebra.Orthogonal.mem_so (Fin n) ℝ A.val).mpr
    (_root_.Matrix.mem_skewAdjoint_matrix_iff.mp A.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem soLinearEquivSkewAdjoint_apply (A : _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ) :
    ((soLinearEquivSkewAdjoint n A : skewAdjoint (_root_.Matrix (Fin n) (Fin n) ℝ)) :
      _root_.Matrix (Fin n) (Fin n) ℝ) = A.val := by
  rfl

@[simp]
theorem soLinearEquivSkewAdjoint_symm_apply (A : skewAdjoint (_root_.Matrix (Fin n) (Fin n) ℝ)) :
    (((soLinearEquivSkewAdjoint n).symm A : _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ) :
      _root_.Matrix (Fin n) (Fin n) ℝ) = A.val := by
  rfl

/-- The real Lie algebra `se n` has dimension $\binom{n}{2} + n$. -/
theorem finrank_se_eq_choose_add (n : ℕ) :
    Module.finrank ℝ (se n) = n.choose 2 + n := by
  rw [(seLinearEquiv n).finrank_eq, Module.finrank_prod,
    (soLinearEquivSkewAdjoint n).finrank_eq, _root_.Matrix.finrank_skewAdjoint_matrix_fin_eq_choose,
    Module.finrank_pi, Fintype.card_fin]

/-- The real Lie algebra `se n` has dimension $n(n + 1)/2$. -/
theorem finrank_se (n : ℕ) :
    Module.finrank ℝ (se n) = n * (n + 1) / 2 := by
  rw [finrank_se_eq_choose_add, Nat.choose_two_right]
  have h2 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, by simp; ring⟩
  obtain ⟨m, hm⟩ := h2
  rw [hm]
  have hmul : n * (n + 1) = 2 * (m + n) := by
    cases n with
    | zero => simp at hm; omega
    | succ k =>
      have hm' : (k + 1) * k = 2 * m := by simpa using hm
      calc
        (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        _ = 2 * m + 2 * (k + 1) := by rw [hm']
        _ = 2 * (m + (k + 1)) := by ring
  rw [hmul, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]

/-- The Lie algebra homomorphism `so (Fin n) ℝ →ₗ⁅ℝ⁆ LieDerivation ℝ (Fin n → ℝ) (Fin n → ℝ)`
given by matrix-vector multiplication, defining the semidirect sum `(Fin n → ℝ) ⋊ so (Fin n) ℝ`. -/
def seDerivation (n : ℕ) :
    _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ →ₗ⁅ℝ⁆ LieDerivation ℝ (Fin n → ℝ) (Fin n → ℝ) where
  toFun A :=
    { toLinearMap := _root_.Matrix.mulVecLin A.val
      leibniz' := fun u v ↦ by
        have huv : ⁅u, v⁆ = 0 := by
          simp [LieRing.of_associative_ring_bracket, mul_comm]
        have hu : ⁅u, A.val *ᵥ v⁆ = 0 := by
          simp [LieRing.of_associative_ring_bracket, mul_comm]
        have hv : ⁅v, A.val *ᵥ u⁆ = 0 := by
          simp [LieRing.of_associative_ring_bracket, mul_comm]
        simp [huv, hu, hv] }
  map_add' A B := by
    ext v i
    simp
  map_smul' c A := by
    ext v i
    simp
  map_lie' {A B} := by
    ext v i
    simp [LieRing.of_associative_ring_bracket, _root_.Matrix.mulVec_mulVec]

@[simp]
theorem seDerivation_apply (A : _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ) (w : Fin n → ℝ) :
    seDerivation n A w = A.val *ᵥ w := by
  rfl

/-- Canonical Lie algebra isomorphism identifying `PaperLib.LieAlgebra.SpecialEuclidean.se n` with
the semidirect sum `(Fin n → ℝ) ⋊⁅seDerivation n⁆ LieAlgebra.Orthogonal.so (Fin n) ℝ`. -/
def seSemiDirectLieEquiv (n : ℕ) :
    se n ≃ₗ⁅ℝ⁆ (Fin n → ℝ) ⋊⁅seDerivation n⁆ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ where
  toFun X := ⟨seTransVec X.val, ⟨seRotBlock X.val, X.property.1⟩⟩
  invFun p := ⟨affineLieMatrix p.right.val p.left, affineLieMatrix_mem_se p.right.property p.left⟩
  left_inv X := Subtype.ext ((eq_affineLieMatrix_iff X.val).mpr X.property.2).symm
  right_inv p := by ext <;> simp
  map_add' X Y := by ext <;> simp
  map_smul' c X := by ext <;> simp
  map_lie' {X Y} := by
    have hX : X.val = affineLieMatrix (seRotBlock X.val) (seTransVec X.val) :=
      (eq_affineLieMatrix_iff X.val).mpr X.property.2
    have hY : Y.val = affineLieMatrix (seRotBlock Y.val) (seTransVec Y.val) :=
      (eq_affineLieMatrix_iff Y.val).mpr Y.property.2
    have hbracket : ⁅X.val, Y.val⁆ = affineLieMatrix ⁅seRotBlock X.val, seRotBlock Y.val⁆
        (seRotBlock X.val *ᵥ seTransVec Y.val - seRotBlock Y.val *ᵥ seTransVec X.val) := by
      conv_lhs => rw [hX, hY]
      simp
    have hL : seTransVec ⁅X.val, Y.val⁆ =
        seRotBlock X.val *ᵥ seTransVec Y.val - seRotBlock Y.val *ᵥ seTransVec X.val := by
      rw [hbracket, seTransVec_affineLieMatrix]
    have hR : seRotBlock ⁅X.val, Y.val⁆ = ⁅seRotBlock X.val, seRotBlock Y.val⁆ := by
      rw [hbracket, seRotBlock_affineLieMatrix]
    have hcomm : ⁅seTransVec X.val, seTransVec Y.val⁆ = 0 := by
      simp [LieRing.of_associative_ring_bracket, mul_comm]
    ext : 1
    · change seTransVec ⁅X.val, Y.val⁆ =
        ⁅seTransVec X.val, seTransVec Y.val⁆ +
          seRotBlock X.val *ᵥ seTransVec Y.val - seRotBlock Y.val *ᵥ seTransVec X.val
      rw [hcomm, zero_add, hL]
    · ext1
      exact hR

@[simp]
theorem seSemiDirectLieEquiv_apply (X : se n) :
    seSemiDirectLieEquiv n X = ⟨seTransVec X.val, ⟨seRotBlock X.val, X.property.1⟩⟩ := by
  rfl

@[simp]
theorem seSemiDirectLieEquiv_symm_apply
    (p : (Fin n → ℝ) ⋊⁅seDerivation n⁆ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ) :
    ((seSemiDirectLieEquiv n).symm p : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineLieMatrix p.right.val p.left := by
  rfl

end PaperLib.LieAlgebra.SpecialEuclidean

namespace PaperLib.Matrix

open _root_.Matrix

section Exponential

open NormedSpace
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace

variable {n : ℕ}

private noncomputable def seRotBlockCLM (n : ℕ) :
    _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] _root_.Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := seRotBlock
      map_add' := seRotBlock_add
      map_smul' := fun c M ↦ seRotBlock_smul c M }

private noncomputable def seTransVecCLM (n : ℕ) :
    _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := seTransVec
      map_add' := seTransVec_add
      map_smul' := fun c M ↦ seTransVec_smul c M }

private noncomputable def matrixEvalCLM {m : ℕ} (i j : Fin m) :
    _root_.Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The top-left `n × n` block of `NormedSpace.exp (affineLieMatrix A w)` equals
`NormedSpace.exp A`. -/
@[simp]
theorem seRotBlock_exp_affineLieMatrix (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    seRotBlock (exp (affineLieMatrix A w)) = exp A := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (affineLieMatrix A w)).map
    ({ toFun := seRotBlock, map_zero' := seRotBlock_zero, map_add' := seRotBlock_add } :
      _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →+ _root_.Matrix (Fin n) (Fin n) ℝ)
    (seRotBlockCLM n).continuous
  change HasSum (fun k : ℕ ↦ seRotBlock ((Nat.factorial k : ℝ)⁻¹ • (affineLieMatrix A w) ^ k))
    (seRotBlock (exp (affineLieMatrix A w))) at h
  have h' : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • A ^ k)
      (seRotBlock (exp (affineLieMatrix A w))) := by
    simpa only [seRotBlock_smul, seRotBlock_affineLieMatrix_pow] using h
  exact h'.unique (exp_series_hasSum_exp' (𝕂 := ℝ) A)

/-- The bottom-left row entries of `NormedSpace.exp (affineLieMatrix A w)` vanish. -/
@[simp]
theorem exp_affineLieMatrix_last_castSucc (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (j : Fin n) :
    exp (affineLieMatrix A w) (Fin.last n) j.castSucc = 0 := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (affineLieMatrix A w)).map
    ({ toFun := fun M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M (Fin.last n) j.castSucc,
       map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →+ ℝ)
    (matrixEvalCLM (Fin.last n) j.castSucc).continuous
  change HasSum
    (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • (affineLieMatrix A w) ^ k) (Fin.last n) j.castSucc)
    (exp (affineLieMatrix A w) (Fin.last n) j.castSucc) at h
  have hzero : ∀ k : ℕ,
      ((Nat.factorial k : ℝ)⁻¹ • (affineLieMatrix A w) ^ k) (Fin.last n) j.castSucc = 0 := by
    intro k
    cases k with
    | zero =>
      simp [(Fin.castSucc_ne_last j).symm]
    | succ k =>
      simp [affineLieMatrix_pow_succ]
  simp only [hzero] at h
  exact h.unique hasSum_zero

/-- The bottom-right entry of `NormedSpace.exp (affineLieMatrix A w)` is `1`. -/
@[simp]
theorem exp_affineLieMatrix_last_last (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    exp (affineLieMatrix A w) (Fin.last n) (Fin.last n) = 1 := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (affineLieMatrix A w)).map
    ({ toFun := fun M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M (Fin.last n) (Fin.last n),
       map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →+ ℝ)
    (matrixEvalCLM (Fin.last n) (Fin.last n)).continuous
  change HasSum
    (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • (affineLieMatrix A w) ^ k) (Fin.last n) (Fin.last n))
    (exp (affineLieMatrix A w) (Fin.last n) (Fin.last n)) at h
  have hsingle : (fun k : ℕ ↦
      ((Nat.factorial k : ℝ)⁻¹ • (affineLieMatrix A w) ^ k) (Fin.last n) (Fin.last n)) =
      Pi.single 0 (1 : ℝ) := by
    ext k
    cases k with
    | zero => simp
    | succ k => simp [affineLieMatrix_pow_succ]
  rw [hsingle] at h
  exact (h.unique (hasSum_single 0 fun _ hk ↦ Pi.single_eq_of_ne hk _)).trans (by simp)

/-- Series representation of the translation column `seTransVec (exp (affineLieMatrix A w))`. -/
theorem seTransVec_exp_affineLieMatrix (A : _root_.Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    seTransVec (exp (affineLieMatrix A w)) =
      ∑' k : ℕ, (Nat.factorial (k + 1) : ℝ)⁻¹ • (A ^ k *ᵥ w) := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (affineLieMatrix A w)).map
    ({ toFun := seTransVec, map_zero' := seTransVec_zero, map_add' := seTransVec_add } :
      _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →+ (Fin n → ℝ))
    (seTransVecCLM n).continuous
  change HasSum (fun k : ℕ ↦ seTransVec ((Nat.factorial k : ℝ)⁻¹ • (affineLieMatrix A w) ^ k))
    (seTransVec (exp (affineLieMatrix A w))) at h
  have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • seTransVec ((affineLieMatrix A w) ^ k))
      (seTransVec (exp (affineLieMatrix A w))) := by
    simpa only [seTransVec_smul] using h
  rw [← hasSum_nat_add_iff' (k := 1)] at hsum
  have hzero :
      ∑ i ∈ Finset.range 1,
        (Nat.factorial i : ℝ)⁻¹ • seTransVec ((affineLieMatrix A w) ^ i) = 0 := by
    simp
  rw [hzero, sub_zero] at hsum
  have hshift :
      (fun k : ℕ ↦ (Nat.factorial (k + 1) : ℝ)⁻¹ • seTransVec ((affineLieMatrix A w) ^ (k + 1))) =
      fun k : ℕ ↦ (Nat.factorial (k + 1) : ℝ)⁻¹ • (A ^ k *ᵥ w) := by
    ext k i
    simp [affineLieMatrix_pow_succ]
  rw [hshift] at hsum
  exact hsum.tsum_eq.symm

/-- Block form of `NormedSpace.exp (affineLieMatrix A w)` as a homogeneous affine matrix. -/
theorem exp_affineLieMatrix_eq_affineHomogeneousMatrix (A : _root_.Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) :
    exp (affineLieMatrix A w) =
      affineHomogeneousMatrix (exp A) (seTransVec (exp (affineLieMatrix A w))) := by
  rw [← seRotBlock_exp_affineLieMatrix A w, eq_affineHomogeneousMatrix_iff]
  exact ⟨exp_affineLieMatrix_last_castSucc A w, exp_affineLieMatrix_last_last A w⟩

/-- For `A ∈ so (Fin n) ℝ`, `TauCeti.expUnit (affineLieMatrix A w)` belongs to
`Matrix.specialEuclideanSubgroup n`. -/
theorem expUnit_affineLieMatrix_mem_specialEuclideanSubgroup {A : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ) (w : Fin n → ℝ) :
    TauCeti.expUnit (affineLieMatrix A w) ∈ specialEuclideanSubgroup n := by
  rw [mem_specialEuclideanSubgroup_iff, TauCeti.expUnit_coe]
  refine ⟨?_, exp_affineLieMatrix_last_castSucc A w, exp_affineLieMatrix_last_last A w⟩
  rw [seRotBlock_exp_affineLieMatrix]
  exact exp_mem_specialOrthogonalGroup_of_mem_so A hA

/-- For `A ∈ so (Fin n) ℝ`, `NormedSpace.exp (affineLieMatrix A w)` is the underlying matrix of an
element of `Matrix.specialEuclideanSubgroup n`. -/
theorem exp_affineLieMatrix_mem_specialEuclideanSubgroup {A : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ) (w : Fin n → ℝ) :
    ∃ g ∈ specialEuclideanSubgroup n,
      ((g : GL (Fin (n + 1)) ℝ) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        exp (affineLieMatrix A w) :=
  ⟨TauCeti.expUnit (affineLieMatrix A w), expUnit_affineLieMatrix_mem_specialEuclideanSubgroup hA w,
    TauCeti.expUnit_coe _⟩

private lemma hasDerivAt_exp_smul_apply_zero {m : ℕ} (X : _root_.Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ exp (t • X) i j) (X i j) 0 := by
  have hderiv := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul] at hderiv
  exact (matrixEvalCLM i j).hasFDerivAt.comp_hasDerivAt 0 hderiv

/-- Matrix-level one-parameter subgroup characterization of
`PaperLib.LieAlgebra.SpecialEuclidean.se n`. -/
@[simp]
theorem forall_exp_smul_mem_se_iff (X : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (∀ t : ℝ, seRotBlock (exp (t • X)) ∈ specialOrthogonalGroup (Fin n) ℝ ∧
      (∀ j : Fin n, exp (t • X) (Fin.last n) j.castSucc = 0) ∧
      exp (t • X) (Fin.last n) (Fin.last n) = 1) ↔
      X ∈ PaperLib.LieAlgebra.SpecialEuclidean.se n := by
  constructor
  · intro h
    have hrow_cast : ∀ j : Fin n, X (Fin.last n) j.castSucc = 0 := by
      intro j
      have hderiv := hasDerivAt_exp_smul_apply_zero X (Fin.last n) j.castSucc
      have hconst : HasDerivAt (fun t : ℝ ↦ exp (t • X) (Fin.last n) j.castSucc) 0 0 := by
        rw [show (fun t : ℝ ↦ exp (t • X) (Fin.last n) j.castSucc) = fun _ ↦ (0 : ℝ) from
          funext fun t ↦ (h t).2.1 j]
        exact hasDerivAt_const 0 0
      exact hderiv.unique hconst
    have hrow_last : X (Fin.last n) (Fin.last n) = 0 := by
      have hderiv := hasDerivAt_exp_smul_apply_zero X (Fin.last n) (Fin.last n)
      have hconst : HasDerivAt (fun t : ℝ ↦ exp (t • X) (Fin.last n) (Fin.last n)) 0 0 := by
        rw [show (fun t : ℝ ↦ exp (t • X) (Fin.last n) (Fin.last n)) = fun _ ↦ (1 : ℝ) from
          funext fun t ↦ (h t).2.2]
        exact hasDerivAt_const 0 1
      exact hderiv.unique hconst
    have hrow : ∀ j : Fin (n + 1), X (Fin.last n) j = 0 := by
      intro j
      cases j using Fin.lastCases
      · exact hrow_last
      · exact hrow_cast _
    have hXeq : X = affineLieMatrix (seRotBlock X) (seTransVec X) :=
      (eq_affineLieMatrix_iff X).mpr hrow
    have hso : seRotBlock X ∈ _root_.LieAlgebra.Orthogonal.so (Fin n) ℝ := by
      rw [← forall_exp_smul_mem_specialOrthogonalGroup_iff_mem_so]
      intro t
      have ht : t • X = affineLieMatrix (t • seRotBlock X) (t • seTransVec X) := by
        conv_lhs => rw [hXeq, ← affineLieMatrix_smul]
      have hrot : exp (t • seRotBlock X) = seRotBlock (exp (t • X)) := by
        rw [ht, seRotBlock_exp_affineLieMatrix]
      rw [hrot]
      exact (h t).1
    exact ⟨hso, hrow⟩
  · intro hX t
    obtain ⟨A, hA, w, rfl⟩ := (PaperLib.LieAlgebra.SpecialEuclidean.mem_se_iff_exists X).mp hX
    have ht : t • affineLieMatrix A w = affineLieMatrix (t • A) (t • w) :=
      (affineLieMatrix_smul t A w).symm
    rw [ht]
    exact ⟨(by
        rw [seRotBlock_exp_affineLieMatrix]
        exact exp_mem_specialOrthogonalGroup_of_mem_so (t • A)
          ((_root_.LieAlgebra.Orthogonal.so (Fin n) ℝ).smul_mem t hA)),
      exp_affineLieMatrix_last_castSucc (t • A) (t • w),
      exp_affineLieMatrix_last_last (t • A) (t • w)⟩

/-- Exponential-line characterization of `PaperLib.LieAlgebra.SpecialEuclidean.se n` inside
`GL (Fin (n + 1)) ℝ`: the Banach-algebra exponential line `t ↦ expUnit (t • X)` stays inside
`Matrix.specialEuclideanSubgroup n` if and only if
`X ∈ PaperLib.LieAlgebra.SpecialEuclidean.se n`. -/
@[simp]
theorem forall_expUnit_smul_mem_specialEuclideanSubgroup_iff_mem_se
    (X : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (∀ t : ℝ, TauCeti.expUnit (t • X) ∈ specialEuclideanSubgroup n) ↔
      X ∈ PaperLib.LieAlgebra.SpecialEuclidean.se n := by
  simp only [mem_specialEuclideanSubgroup_iff, TauCeti.expUnit_coe]
  exact forall_exp_smul_mem_se_iff X

end Exponential

end PaperLib.Matrix

namespace PaperLib.EuclideanGeometry

open _root_.Matrix
open _root_.EuclideanGeometry

namespace Screw

open _root_.EuclideanGeometry.Screw

section LieStructure

variable {R : Type*} [CommRing R]

/-- Screw product (spatial cross product)
$[\mathbf{X}_1, \mathbf{X}_2] = (\boldsymbol{\omega}_1 \times \boldsymbol{\omega}_2,\;
\mathbf{v}_1 \times \boldsymbol{\omega}_2 + \boldsymbol{\omega}_1 \times \mathbf{v}_2)$. -/
instance instBracket :
    Bracket (_root_.EuclideanGeometry.Screw R) (_root_.EuclideanGeometry.Screw R) where
  bracket X Y := ⟨X.ang ⨯₃ Y.ang, X.lin ⨯₃ Y.ang + X.ang ⨯₃ Y.lin⟩

@[simp, grind =]
lemma lie_ang (X Y : _root_.EuclideanGeometry.Screw R) : ⁅X, Y⁆.ang = X.ang ⨯₃ Y.ang :=
  rfl

@[simp, grind =]
lemma lie_lin (X Y : _root_.EuclideanGeometry.Screw R) :
    ⁅X, Y⁆.lin = X.lin ⨯₃ Y.ang + X.ang ⨯₃ Y.lin :=
  rfl

/-- Equivalent subtraction form of the linear screw bracket component:
$[\mathbf{X}, \mathbf{Y}]_{\mathrm{lin}} = \boldsymbol{\omega}_X \times \mathbf{v}_Y -
\boldsymbol{\omega}_Y \times \mathbf{v}_X$. -/
lemma lie_lin_eq_sub (X Y : _root_.EuclideanGeometry.Screw R) :
    ⁅X, Y⁆.lin = X.ang ⨯₃ Y.lin - Y.ang ⨯₃ X.lin := by
  rw [lie_lin, ← cross_anticomm Y.ang X.lin, add_comm, sub_eq_add_neg]

/-- The $4 \times 4$ homogeneous hat map intertwines the screw Lie bracket with the associative
matrix commutator: $\widehat{[\mathbf{X}, \mathbf{Y}]} =
\widehat{\mathbf{X}}\widehat{\mathbf{Y}} - \widehat{\mathbf{Y}}\widehat{\mathbf{X}}$. -/
theorem hatMatrix_lie (X Y : _root_.EuclideanGeometry.Screw R) :
    hatMatrix R ⁅X, Y⁆ = hatMatrix R X * hatMatrix R Y - hatMatrix R Y * hatMatrix R X := by
  simp only [hatMatrix_apply_def, _root_.Matrix.fromBlocks_multiply, lie_lin_eq_sub]
  ext idx₁ idx₂
  cases idx₁ <;> cases idx₂ <;>
    simp [TauCeti.crossProductMatrix_cross, _root_.EuclideanGeometry.SpecialEuclidean.mul_colUnit,
      TauCeti.crossProductMatrix_mulVec]

/-- Lie ring structure on `EuclideanGeometry.Screw R` ($\mathfrak{se}(3, R)$). -/
instance instLieRing : LieRing (_root_.EuclideanGeometry.Screw R) where
  add_lie X Y Z := by
    apply hatMatrix_injective (R := R)
    rw [hatMatrix_lie, map_add, map_add, hatMatrix_lie, hatMatrix_lie]
    noncomm_ring
  lie_add X Y Z := by
    apply hatMatrix_injective (R := R)
    rw [hatMatrix_lie, map_add, map_add, hatMatrix_lie, hatMatrix_lie]
    noncomm_ring
  lie_self X := by
    apply hatMatrix_injective (R := R)
    rw [hatMatrix_lie, map_zero, sub_self]
  leibniz_lie X Y Z := by
    apply hatMatrix_injective (R := R)
    simp only [map_add, hatMatrix_lie]
    noncomm_ring

/-- $R$-Lie algebra structure on `EuclideanGeometry.Screw R` ($\mathfrak{se}(3, R)$). -/
instance instLieAlgebra : LieAlgebra R (_root_.EuclideanGeometry.Screw R) where
  lie_smul c X Y := by
    apply hatMatrix_injective (R := R)
    rw [hatMatrix_lie, map_smul, map_smul, hatMatrix_lie, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_sub]

/-- Jacobi identity in cyclic three-term sum form:
$[\mathbf{X}, [\mathbf{Y}, \mathbf{Z}]] + [\mathbf{Y}, [\mathbf{Z}, \mathbf{X}]] +
[\mathbf{Z}, [\mathbf{X}, \mathbf{Y}]] = \mathbf{0}$. -/
theorem lie_jacobi (X Y Z : _root_.EuclideanGeometry.Screw R) :
    ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆ = 0 :=
  _root_.lie_jacobi X Y Z

variable (R) in
/-- The $6 \times 6$ infinitesimal adjoint (spatial cross-product) matrix
$\mathbf{ad}_{\mathbf{X}} = \begin{psmallmatrix} \widetilde{\boldsymbol{\omega}} & \mathbf{0} \\
\widetilde{\mathbf{v}} & \widetilde{\boldsymbol{\omega}} \end{psmallmatrix}$. -/
@[expose] def adMatrix :
    _root_.EuclideanGeometry.Screw R →ₗ[R] _root_.Matrix ScrewIdx ScrewIdx R where
  toFun X :=
    _root_.Matrix.fromBlocks (TauCeti.crossProductMatrix R X.ang) 0
      (TauCeti.crossProductMatrix R X.lin) (TauCeti.crossProductMatrix R X.ang)
  map_add' X Y := by
    ext idx₁ idx₂
    cases idx₁ <;> cases idx₂ <;> simp [_root_.Matrix.fromBlocks]
  map_smul' c X := by
    ext idx₁ idx₂
    cases idx₁ <;> cases idx₂ <;> simp [_root_.Matrix.fromBlocks]

lemma adMatrix_apply_def (X : _root_.EuclideanGeometry.Screw R) :
    adMatrix R X =
      _root_.Matrix.fromBlocks (TauCeti.crossProductMatrix R X.ang) 0
        (TauCeti.crossProductMatrix R X.lin) (TauCeti.crossProductMatrix R X.ang) :=
  rfl

variable (R) in
/-- Pure angular $6 \times 6$ infinitesimal adjoint matrix
$\mathbf{ad}_{\mathrm{ang}}(\boldsymbol{\omega}) =
\mathrm{diag}(\widetilde{\boldsymbol{\omega}}, \widetilde{\boldsymbol{\omega}})$. -/
@[expose] def adAngMatrix (ω : Fin 3 → R) : _root_.Matrix ScrewIdx ScrewIdx R :=
  adMatrix R (ofAng R ω)

variable (R) in
/-- Pure linear $6 \times 6$ infinitesimal adjoint matrix
$\mathbf{ad}_{\mathrm{lin}}(\mathbf{v}) =
\begin{psmallmatrix} \mathbf{0} & \mathbf{0} \\
\widetilde{\mathbf{v}} & \mathbf{0} \end{psmallmatrix}$. -/
@[expose] def adLinMatrix (v : Fin 3 → R) : _root_.Matrix ScrewIdx ScrewIdx R :=
  adMatrix R (ofLin R v)

lemma adAngMatrix_def (ω : Fin 3 → R) :
    adAngMatrix R ω =
      _root_.Matrix.fromBlocks (TauCeti.crossProductMatrix R ω) 0 0
        (TauCeti.crossProductMatrix R ω) := by
  simp [adAngMatrix, adMatrix_apply_def]

lemma adLinMatrix_def (v : Fin 3 → R) :
    adLinMatrix R v =
      _root_.Matrix.fromBlocks 0 0 (TauCeti.crossProductMatrix R v) 0 := by
  simp [adLinMatrix, adMatrix_apply_def]

/-- Decomposition $\mathbf{ad}_{\mathbf{X}} =
\mathbf{ad}_{\mathrm{ang}}(\boldsymbol{\omega}) + \mathbf{ad}_{\mathrm{lin}}(\mathbf{v})$. -/
lemma adMatrix_eq_adAngMatrix_add_adLinMatrix (X : _root_.EuclideanGeometry.Screw R) :
    adMatrix R X = adAngMatrix R X.ang + adLinMatrix R X.lin := by
  rw [adAngMatrix, adLinMatrix, ← map_add, ofAng_add_ofLin]

/-- In 6-vector coordinates, the screw Lie bracket is multiplication by $\mathbf{ad}_{\mathbf{X}}$:
$[\mathbf{X}, \mathbf{Y}] = \mathbf{ad}_{\mathbf{X}}\mathbf{Y}$. -/
@[simp, grind =]
theorem toVec_lie (X Y : _root_.EuclideanGeometry.Screw R) :
    ⁅X, Y⁆.toVec = adMatrix R X *ᵥ Y.toVec := by
  ext idx
  cases idx with
  | inl i =>
    have hm := congr_fun (TauCeti.crossProductMatrix_mulVec (R := R) X.ang Y.ang) i
    simpa [adMatrix_apply_def, toVec_def, _root_.Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using hm.symm
  | inr i =>
    have h1 := congr_fun (TauCeti.crossProductMatrix_mulVec (R := R) X.lin Y.ang) i
    have h2 := congr_fun (TauCeti.crossProductMatrix_mulVec (R := R) X.ang Y.lin) i
    simpa [adMatrix_apply_def, toVec_def, _root_.Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congrArg₂ (· + ·) h1.symm h2.symm

@[simp, grind =]
lemma adMatrix_mulVec_self (X : _root_.EuclideanGeometry.Screw R) :
    adMatrix R X *ᵥ X.toVec = 0 := by
  rw [← toVec_lie, lie_self, toVec_zero]

/-- The $6 \times 6$ infinitesimal adjoint representation preserves brackets:
$\mathbf{ad}_{[\mathbf{X}, \mathbf{Y}]} =
\mathbf{ad}_{\mathbf{X}}\mathbf{ad}_{\mathbf{Y}} -
\mathbf{ad}_{\mathbf{Y}}\mathbf{ad}_{\mathbf{X}}$. -/
theorem adMatrix_lie (X Y : _root_.EuclideanGeometry.Screw R) :
    adMatrix R ⁅X, Y⁆ = adMatrix R X * adMatrix R Y - adMatrix R Y * adMatrix R X := by
  refine _root_.Matrix.mulVecLin_injective (LinearMap.ext fun z ↦ ?_)
  set Z := ofVec z
  have hz : z = Z.toVec := (toVec_ofVec z).symm
  rw [hz]
  simp only [_root_.Matrix.mulVecLin_apply, _root_.Matrix.sub_mulVec,
    ← _root_.Matrix.mulVec_mulVec, ← toVec_lie]
  rw [← toVec_sub]
  congr 1
  rw [leibniz_lie, add_sub_cancel_right]

/-- Explicit block transpose of $\mathbf{ad}_{\mathbf{X}}$:
$\mathbf{ad}_{\mathbf{X}}^T = \begin{psmallmatrix} -\widetilde{\boldsymbol{\omega}} &
-\widetilde{\mathbf{v}} \\ \mathbf{0} & -\widetilde{\boldsymbol{\omega}} \end{psmallmatrix}$. -/
lemma transpose_adMatrix (X : _root_.EuclideanGeometry.Screw R) :
    (adMatrix R X)ᵀ =
      _root_.Matrix.fromBlocks (-TauCeti.crossProductMatrix R X.ang)
        (-TauCeti.crossProductMatrix R X.lin) 0 (-TauCeti.crossProductMatrix R X.ang) := by
  simp [adMatrix_apply_def, _root_.Matrix.fromBlocks_transpose]

/-- Infinitesimal $\mathrm{ad}$-invariance of Klein's reciprocal product:
$[\mathbf{X}, \mathbf{Y}] \odot \mathbf{Z} + \mathbf{Y} \odot [\mathbf{X}, \mathbf{Z}] = 0$. -/
theorem reciprocal_lie_add_lie (X Y Z : _root_.EuclideanGeometry.Screw R) :
    reciprocal ⁅X, Y⁆ Z + reciprocal Y ⁅X, Z⁆ = 0 := by
  simp [reciprocal_def, cross_apply, _root_.Matrix.vecHead, _root_.Matrix.vecTail]
  ring

/-- Algebraic unimodularity of $\mathfrak{se}(3, R)$:
$\mathrm{tr}(\mathbf{ad}_{\mathbf{X}}) = 0$. -/
@[simp, grind =]
theorem trace_adMatrix (X : _root_.EuclideanGeometry.Screw R) : (adMatrix R X).trace = 0 := by
  simp [adMatrix_apply_def, _root_.Matrix.trace, _root_.Matrix.diag, Fintype.sum_sum_type,
    TauCeti.crossProductMatrix_apply, Fin.sum_univ_three]

/-- Over any nontrivial commutative ring, $\mathfrak{se}(3, R)$ is non-abelian:
$[\overset{\omega}{\mathbf{e}_1}, \overset{v}{\mathbf{e}_2}] =
\overset{v}{\mathbf{e}_3} \neq \mathbf{0}$. -/
theorem exists_lie_ne_zero [Nontrivial R] :
    ∃ X Y : _root_.EuclideanGeometry.Screw R, ⁅X, Y⁆ ≠ 0 := by
  refine ⟨ofAng R ![1, 0, 0], ofLin R ![0, 1, 0], ?_⟩
  intro h
  have hlin := congr_fun (congrArg _root_.EuclideanGeometry.Screw.lin h) 2
  simp [cross_apply] at hlin

/-- Over any strictly ordered commutative ring (in particular $\mathbb{R}$),
$\mathfrak{se}(3, R)$ admits no symmetric bilinear form that is simultaneously strictly
positive-definite on nonzero screws and infinitesimally $\mathrm{ad}$-invariant. -/
theorem not_exists_posDef_adInvariant_bilin [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ ∃ B : _root_.EuclideanGeometry.Screw R →ₗ[R] _root_.EuclideanGeometry.Screw R →ₗ[R] R,
      (∀ X : _root_.EuclideanGeometry.Screw R, X ≠ 0 → 0 < B X X) ∧
      (∀ X Y Z : _root_.EuclideanGeometry.Screw R, B ⁅X, Y⁆ Z + B Y ⁅X, Z⁆ = 0) := by
  rintro ⟨B, hpos, had⟩
  let E₁ : _root_.EuclideanGeometry.Screw R := ofAng R ![1, 0, 0]
  let F₂ : _root_.EuclideanGeometry.Screw R := ofLin R ![0, 1, 0]
  let F₃ : _root_.EuclideanGeometry.Screw R := ofLin R ![0, 0, 1]
  have hEF : ⁅F₂, E₁⁆ = -F₃ := by
    ext i <;> fin_cases i <;> simp [E₁, F₂, F₃, cross_apply]
  have hFF : ⁅F₂, F₃⁆ = 0 := by
    ext i <;> fin_cases i <;> simp [F₂, F₃, cross_apply]
  have hF₃_ne : F₃ ≠ 0 := by
    intro h
    have h2 := congr_fun (congrArg _root_.EuclideanGeometry.Screw.lin h) 2
    simp [F₃] at h2
  have hzero : B F₃ F₃ = 0 := by
    have hinv := had F₂ E₁ F₃
    rw [hEF, hFF, map_neg, LinearMap.neg_apply, map_zero] at hinv
    linarith
  exact (ne_of_gt (hpos F₃ hF₃_ne)) hzero

end LieStructure

end Screw

namespace SpecialEuclidean

open _root_.EuclideanGeometry.SpecialEuclidean

section AdjointAutomorphism

variable {R : Type*} [CommRing R]

/-- The adjoint action $\mathrm{Ad}_C$ preserves the screw Lie bracket:
$\mathrm{Ad}_C[\mathbf{X}, \mathbf{Y}] = [\mathrm{Ad}_C \mathbf{X}, \mathrm{Ad}_C \mathbf{Y}]$. -/
@[simp, grind =]
theorem adjoint_lie (C : _root_.EuclideanGeometry.SpecialEuclidean R)
    (X Y : _root_.EuclideanGeometry.Screw R) :
    C.adjoint ⁅X, Y⁆ = ⁅C.adjoint X, C.adjoint Y⁆ := by
  apply _root_.EuclideanGeometry.Screw.hatMatrix_injective (R := R)
  rw [← toHomMatrix_mul_hatMatrix_mul_inv, Screw.hatMatrix_lie, Screw.hatMatrix_lie,
    ← toHomMatrix_mul_hatMatrix_mul_inv, ← toHomMatrix_mul_hatMatrix_mul_inv]
  have hinv' := toHomMatrix_inv_mul C
  calc
    C.toHomMatrix *
        (_root_.EuclideanGeometry.Screw.hatMatrix R X *
          _root_.EuclideanGeometry.Screw.hatMatrix R Y -
        _root_.EuclideanGeometry.Screw.hatMatrix R Y *
          _root_.EuclideanGeometry.Screw.hatMatrix R X) * C⁻¹.toHomMatrix
      = C.toHomMatrix * _root_.EuclideanGeometry.Screw.hatMatrix R X *
          (C⁻¹.toHomMatrix * C.toHomMatrix) *
          _root_.EuclideanGeometry.Screw.hatMatrix R Y * C⁻¹.toHomMatrix -
        C.toHomMatrix * _root_.EuclideanGeometry.Screw.hatMatrix R Y *
          (C⁻¹.toHomMatrix * C.toHomMatrix) *
          _root_.EuclideanGeometry.Screw.hatMatrix R X * C⁻¹.toHomMatrix := by
        rw [hinv']
        noncomm_ring
    _ = C.toHomMatrix * _root_.EuclideanGeometry.Screw.hatMatrix R X * C⁻¹.toHomMatrix *
          (C.toHomMatrix * _root_.EuclideanGeometry.Screw.hatMatrix R Y * C⁻¹.toHomMatrix) -
        C.toHomMatrix * _root_.EuclideanGeometry.Screw.hatMatrix R Y * C⁻¹.toHomMatrix *
          (C.toHomMatrix * _root_.EuclideanGeometry.Screw.hatMatrix R X * C⁻¹.toHomMatrix) := by
        noncomm_ring

/-- Bundled $R$-Lie algebra automorphism
$\mathrm{Ad}_C : \mathfrak{se}(3, R) \simeq_{\mathfrak{lie}} \mathfrak{se}(3, R)$. -/
@[expose] def adjointLieEquiv (C : _root_.EuclideanGeometry.SpecialEuclidean R) :
    _root_.EuclideanGeometry.Screw R ≃ₗ⁅R⁆ _root_.EuclideanGeometry.Screw R :=
  { C.adjoint with
    map_lie' := adjoint_lie C _ _ }

@[simp, grind =]
lemma adjointLieEquiv_apply (C : _root_.EuclideanGeometry.SpecialEuclidean R)
    (X : _root_.EuclideanGeometry.Screw R) :
    adjointLieEquiv C X = C.adjoint X :=
  rfl

/-- Matrix intertwining $\mathbf{Ad}_C \mathbf{ad}_{\mathbf{X}} \mathbf{Ad}_{C^{-1}} =
\mathbf{ad}_{\mathrm{Ad}_C \mathbf{X}}$. -/
theorem AdMatrix_mul_adMatrix_mul_inv (C : _root_.EuclideanGeometry.SpecialEuclidean R)
    (X : _root_.EuclideanGeometry.Screw R) :
    C.AdMatrix * Screw.adMatrix R X * C⁻¹.AdMatrix = Screw.adMatrix R (C.adjoint X) := by
  refine _root_.Matrix.mulVecLin_injective (LinearMap.ext fun y ↦ ?_)
  set Y := _root_.EuclideanGeometry.Screw.ofVec y
  have hy : y = Y.toVec := (_root_.EuclideanGeometry.Screw.toVec_ofVec y).symm
  rw [hy, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVecLin_apply,
    ← _root_.Matrix.mulVec_mulVec, ← _root_.Matrix.mulVec_mulVec, ← toVec_adjoint,
    ← Screw.toVec_lie, ← toVec_adjoint, adjoint_lie, adjoint_adjoint_inv, Screw.toVec_lie]

/-- Inverse conjugation $\mathbf{Ad}_{C^{-1}} \mathbf{ad}_{\mathbf{X}} \mathbf{Ad}_C =
\mathbf{ad}_{\mathrm{Ad}_{C^{-1}} \mathbf{X}}$. -/
theorem AdMatrix_inv_mul_adMatrix_mul (C : _root_.EuclideanGeometry.SpecialEuclidean R)
    (X : _root_.EuclideanGeometry.Screw R) :
    C⁻¹.AdMatrix * Screw.adMatrix R X * C.AdMatrix = Screw.adMatrix R (C⁻¹.adjoint X) := by
  simpa using AdMatrix_mul_adMatrix_mul_inv C⁻¹ X

end AdjointAutomorphism

end SpecialEuclidean

end PaperLib.EuclideanGeometry

namespace PaperLib.LieAlgebra.SpecialEuclidean

open _root_.Matrix PaperLib.Matrix

section ScrewEquivalence

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma crossProductMatrix_mem_so (ω : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ ω ∈ _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [_root_.LieAlgebra.Orthogonal.mem_so]
  exact TauCeti.transpose_crossProductMatrix ω

/-- Canonical real Lie algebra isomorphism identifying the three-dimensional screw Lie algebra
`EuclideanGeometry.Screw ℝ` with the $4 \times 4$ matrix Lie subalgebra
`PaperLib.LieAlgebra.SpecialEuclidean.se 3`. -/
def screwLieEquivSe3 : _root_.EuclideanGeometry.Screw ℝ ≃ₗ⁅ℝ⁆ se 3 where
  toFun X :=
    ⟨affineLieMatrix (TauCeti.crossProductMatrix ℝ X.ang) X.lin,
      affineLieMatrix_mem_se (crossProductMatrix_mem_so X.ang) X.lin⟩
  invFun M :=
    ⟨![seRotBlock M.val 2 1, seRotBlock M.val 0 2, seRotBlock M.val 1 0], seTransVec M.val⟩
  left_inv X := by
    ext i
    · change ![seRotBlock (affineLieMatrix (TauCeti.crossProductMatrix ℝ X.ang) X.lin) 2 1,
        seRotBlock (affineLieMatrix (TauCeti.crossProductMatrix ℝ X.ang) X.lin) 0 2,
        seRotBlock (affineLieMatrix (TauCeti.crossProductMatrix ℝ X.ang) X.lin) 1 0] i = X.ang i
      rw [seRotBlock_affineLieMatrix]
      fin_cases i <;> simp [TauCeti.crossProductMatrix_apply]
    · exact congrFun (seTransVec_affineLieMatrix (TauCeti.crossProductMatrix ℝ X.ang) X.lin) i
  right_inv M := by
    apply Subtype.ext
    have hM := (eq_affineLieMatrix_iff M.val).mpr M.property.2
    set A := seRotBlock M.val
    have hskew : Aᵀ = -A := (_root_.LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ A).mp M.property.1
    have hentry : ∀ r s : Fin 3, A s r = -A r s := fun r s ↦ by
      simpa using congr_fun (congr_fun hskew r) s
    conv_rhs => rw [hM]
    refine congrArg (fun B ↦ affineLieMatrix B (seTransVec M.val)) ?_
    change TauCeti.crossProductMatrix ℝ ![A 2 1, A 0 2, A 1 0] = A
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.crossProductMatrix_apply] <;>
      linarith [hentry 0 0, hentry 1 1, hentry 2 2, hentry 0 1, hentry 0 2, hentry 1 2]
  map_add' X Y := by
    apply Subtype.ext
    simp
  map_smul' c X := by
    apply Subtype.ext
    simp
  map_lie' {X Y} := by
    apply Subtype.ext
    change affineLieMatrix (TauCeti.crossProductMatrix ℝ ⁅X, Y⁆.ang) ⁅X, Y⁆.lin =
      ⁅affineLieMatrix (TauCeti.crossProductMatrix ℝ X.ang) X.lin,
        affineLieMatrix (TauCeti.crossProductMatrix ℝ Y.ang) Y.lin⁆
    rw [bracket_affineLieMatrix, PaperLib.EuclideanGeometry.Screw.lie_ang,
      PaperLib.EuclideanGeometry.Screw.lie_lin_eq_sub, TauCeti.crossProductMatrix_mulVec,
      TauCeti.crossProductMatrix_mulVec]
    congr 1
    rw [LieRing.of_associative_ring_bracket, TauCeti.crossProductMatrix_cross]

/-- Underlying $4 \times 4$ matrix of `screwLieEquivSe3 X`. -/
@[simp, grind =]
theorem coe_screwLieEquivSe3_apply (X : _root_.EuclideanGeometry.Screw ℝ) :
    (screwLieEquivSe3 X : _root_.Matrix (Fin 4) (Fin 4) ℝ) =
      affineLieMatrix (TauCeti.crossProductMatrix ℝ X.ang) X.lin := by
  rfl

/-- Angular component of `screwLieEquivSe3.symm M`. -/
@[simp, grind =]
theorem screwLieEquivSe3_symm_ang (M : se 3) :
    (screwLieEquivSe3.symm M).ang =
      ![seRotBlock M.val 2 1, seRotBlock M.val 0 2, seRotBlock M.val 1 0] := by
  rfl

/-- Linear component of `screwLieEquivSe3.symm M`. -/
@[simp, grind =]
theorem screwLieEquivSe3_symm_lin (M : se 3) :
    (screwLieEquivSe3.symm M).lin = seTransVec M.val := by
  rfl

end ScrewEquivalence

end PaperLib.LieAlgebra.SpecialEuclidean
