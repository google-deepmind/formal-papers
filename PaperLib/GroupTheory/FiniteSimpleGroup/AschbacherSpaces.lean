module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

/-!
# Semilinear Groups and Finite Formed Classical Spaces for Aschbacher's Theorem

This module provides the (under standard Lean axioms) algebraic and geometric foundations for
Aschbacher's maximal
subgroup classification of finite classical groups:

1. **Semilinear general linear groups**: $\Gamma\mathrm{L}_n(K) = \mathrm{GL}_n(K) \rtimes
   \mathrm{Aut}(K)$, the normal scalar subgroup $K^\times I_n$, the projective semilinear group
   $\mathrm{P\Gamma L}_n(K) = \Gamma\mathrm{L}_n(K) / K^\times I_n$, and their canonical action
   on the lattice of $K$-subspaces of $K^n$.
2. **Formed finite classical spaces and simple socles**: `Aschbacher.OrthogonalSign`,
   `Aschbacher.ClassicalSpaceSpec`, simplicity parameter ranges `IsSimpleParam`, standard unitary,
   symplectic, and orthogonal forms (`specialUnitarySubgroup`, `standardQuadraticForm`,
   `orthogonalSubgroup`, `omegaSubgroup`), the defining sesquilinear/polar pairing `polarPairing`,
   and the canonical classical simple socle subgroup `classicalSocleSubgroup` inside
   $\mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$.

## Main declarations

- `Matrix.gammaLinearMulAut`, `Matrix.GammaLinearGroup`, `Matrix.gammaLinearSmul`,
  `Matrix.scalarToGammaLinear`, `Matrix.gammaScalarSubgroup`, `Matrix.ProjectiveGammaLinearGroup`,
  `Matrix.mkProjectiveGammaLinear`, `Matrix.linearToGammaLinear`, `Matrix.linearToProjectiveGamma`,
  `Matrix.gammaLinearMapSubmodule`, `Matrix.projectiveGammaMapSubmodule`.
- `Aschbacher.OrthogonalSign`, `Aschbacher.ClassicalSpaceSpec`,
  `Aschbacher.ClassicalSpaceSpec.IsSimpleParam`, `Aschbacher.ClassicalSpaceSpec.polarPairing`,
  `Aschbacher.ClassicalSpaceSpec.classicalSocleSubgroup`,
  `Aschbacher.specialUnitarySubgroup`, `Aschbacher.standardQuadraticForm`,
  `Aschbacher.orthogonalSubgroup`, `Aschbacher.omegaSubgroup`.

## References

* Wei Tang, Yue Zhou, *Equivalence and automorphism groups of two families of maximum scattered
  linear sets*, arXiv:2212.13037 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

section SemilinearGeneralLinear

namespace Matrix

/-- Entrywise action of $\mathrm{Aut}(K)$ (`RingAut K`) by automorphisms on $\mathrm{GL}_n(K)$. -/
def gammaLinearMulAut (n : ℕ) (K : Type*) [CommRing K] :
    RingAut K →* MulAut (GL (Fin n) K) where
  toFun σ :=
    { toFun := fun g ↦ Units.map (RingHom.mapMatrix σ.toRingHom).toMonoidHom g
      invFun := fun g ↦ Units.map (RingHom.mapMatrix σ.symm.toRingHom).toMonoidHom g
      left_inv := fun g ↦ by ext i j; exact σ.symm_apply_apply (g.val i j)
      right_inv := fun g ↦ by ext i j; exact σ.apply_symm_apply (g.val i j)
      map_mul' := fun _ _ ↦ by simp only [map_mul] }
  map_one' := by ext g i j; rfl
  map_mul' _ _ := by ext g i j; rfl

/-- Matrix entry evaluation of the Galois twist `gammaLinearMulAut`. -/
@[simp, grind =] theorem gammaLinearMulAut_val_apply {n : ℕ} {K : Type*} [CommRing K]
    (σ : RingAut K) (g : GL (Fin n) K) (i j : Fin n) :
    (gammaLinearMulAut n K σ g).val i j = σ (g.val i j) := rfl

/-- The semilinear general linear group
$\Gamma\mathrm{L}_n(K) = \mathrm{GL}_n(K) \rtimes \mathrm{Aut}(K)$ acting on $K^n$. -/
abbrev GammaLinearGroup (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  GL (Fin n) K ⋊[gammaLinearMulAut n K] RingAut K

/-- $\Gamma\mathrm{L}_n(K)$ is finite whenever $K$ is finite. -/
instance instFiniteGammaLinearGroup (n : ℕ) (K : Type*) [CommRing K] [Finite K] :
    Finite (GammaLinearGroup n K) := by
  have : Finite (RingAut K) :=
    Finite.of_injective (fun σ : RingAut K ↦ (σ : K → K)) DFunLike.coe_injective
  exact Finite.of_injective (fun g : GammaLinearGroup n K ↦ (g.left, g.right))
    fun _ _ h ↦ SemidirectProduct.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h)

/-- Semilinear action $(A, \sigma) \cdot v = A (\sigma \circ v)$ of $\Gamma\mathrm{L}_n(K)$. -/
def gammaLinearSmul {n : ℕ} {K : Type*} [CommRing K] (g : GammaLinearGroup n K) (v : Fin n → K) :
    Fin n → K := g.left.val.mulVec (fun j ↦ g.right (v j))

/-- Coordinate formula for `gammaLinearSmul`. -/
@[simp, grind =] theorem gammaLinearSmul_apply {n : ℕ} {K : Type*} [CommRing K]
    (g : GammaLinearGroup n K) (v : Fin n → K) (i : Fin n) :
    gammaLinearSmul g v i = ∑ j : Fin n, g.left.val i j * g.right (v j) := rfl

/-- Canonical `MulAction` of $\Gamma\mathrm{L}_n(K)$ on $K^n$. -/
instance instMulActionGammaLinearGroup (n : ℕ) (K : Type*) [CommRing K] :
    MulAction (GammaLinearGroup n K) (Fin n → K) where
  smul := gammaLinearSmul
  one_smul v := Matrix.one_mulVec v
  mul_smul g₁ g₂ v := by
    ext i
    simp only [HSMul.hSMul, SMul.smul, gammaLinearSmul, Matrix.mulVec, dotProduct,
      SemidirectProduct.mul_left, SemidirectProduct.mul_right, Units.val_mul, Matrix.mul_apply,
      gammaLinearMulAut_val_apply, RingAut.mul_apply, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

/-- Definitional formula for the `GammaLinearGroup` action on $K^n$. -/
theorem gammaLinearGroup_smul_def {n : ℕ} {K : Type*} [CommRing K]
    (g : GammaLinearGroup n K) (v : Fin n → K) :
    g • v = g.left.val.mulVec (fun j ↦ g.right (v j)) := rfl

/-- The semilinear action of $\Gamma\mathrm{L}_n(K)$ on $K^n$ is additive. -/
theorem gammaLinearGroup_smul_add {n : ℕ} {K : Type*} [CommRing K] (g : GammaLinearGroup n K)
    (u v : Fin n → K) : g • (u + v) = g • u + g • v := by
  rw [gammaLinearGroup_smul_def, show (fun j ↦ g.right ((u + v) j)) =
    (fun j ↦ g.right (u j)) + (fun j ↦ g.right (v j)) from funext fun j ↦ map_add g.right _ _,
    Matrix.mulVec_add]; rfl

/-- The semilinear action of $\Gamma\mathrm{L}_n(K)$ twists scalar multiplication by `g.right`. -/
theorem gammaLinearGroup_smul_scalar {n : ℕ} {K : Type*} [CommRing K] (g : GammaLinearGroup n K)
    (c : K) (v : Fin n → K) : g • (c • v) = (g.right c) • (g • v) := by
  rw [gammaLinearGroup_smul_def, show (fun j ↦ g.right ((c • v) j)) =
    g.right c • (fun j ↦ g.right (v j)) from funext fun j ↦ map_mul g.right c (v j),
    Matrix.mulVec_smul]; rfl

/-- Canonical scalar embedding $K^\times \to \Gamma\mathrm{L}_n(K)$, $u \mapsto (u I_n, 1)$. -/
def scalarToGammaLinear (n : ℕ) (K : Type*) [CommRing K] : Kˣ →* GammaLinearGroup n K where
  toFun u := ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom u, 1⟩
  map_one' := SemidirectProduct.ext (map_one _) rfl
  map_mul' u v := SemidirectProduct.ext
    (by simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, map_mul]) (one_mul 1).symm

/-- Linear component of `scalarToGammaLinear n K u`. -/
@[simp, grind =] theorem scalarToGammaLinear_left {n : ℕ} {K : Type*} [CommRing K] (u : Kˣ) :
    (scalarToGammaLinear n K u).left = Units.map (Matrix.scalar (Fin n)).toMonoidHom u := rfl

/-- Field-automorphism component of `scalarToGammaLinear n K u`. -/
@[simp, grind =] theorem scalarToGammaLinear_right {n : ℕ} {K : Type*} [CommRing K] (u : Kˣ) :
    (scalarToGammaLinear n K u).right = 1 := rfl

/-- Scalar elements in $\Gamma\mathrm{L}_n(K)$ act on $K^n$ by scalar multiplication. -/
theorem scalarToGammaLinear_smul {n : ℕ} {K : Type*} [CommRing K] (u : Kˣ) (v : Fin n → K) :
    scalarToGammaLinear n K u • v = (u : K) • v := by
  ext i; exact Matrix.mulVec_diagonal (fun _ : Fin n ↦ (u : K)) v i

/-- The subgroup $K^\times I_n \le \Gamma\mathrm{L}_n(K)$ of invertible scalar transformations. -/
def gammaScalarSubgroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GammaLinearGroup n K) :=
  (scalarToGammaLinear n K).range

/-- Scalar transformations $K^\times I_n$ form a normal subgroup of $\Gamma\mathrm{L}_n(K)$. -/
instance instNormalGammaScalarSubgroup (n : ℕ) (K : Type*) [CommRing K] :
    (gammaScalarSubgroup n K).Normal where
  conj_mem := by
    rintro _ ⟨u, rfl⟩ g
    let u' : Kˣ := Units.map g.right.toRingHom.toMonoidHom u
    refine ⟨u', SemidirectProduct.ext ?_ (by simp)⟩
    have hsc : gammaLinearMulAut n K g.right (Units.map (Matrix.scalar (Fin n)).toMonoidHom u) =
        Units.map (Matrix.scalar (Fin n)).toMonoidHom u' := by
      ext i j; change g.right (Matrix.diagonal (fun _ : Fin n ↦ (u : K)) i j) =
        Matrix.diagonal (fun _ : Fin n ↦ g.right (u : K)) i j
      by_cases hij : i = j <;> simp [hij]
    have hcomm : g.left * Units.map (Matrix.scalar (Fin n)).toMonoidHom u' =
        Units.map (Matrix.scalar (Fin n)).toMonoidHom u' * g.left := by
      ext i j; change (g.left.val * Matrix.diagonal (fun _ : Fin n ↦ g.right (u : K))) i j =
        (Matrix.diagonal (fun _ : Fin n ↦ g.right (u : K)) * g.left.val) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.mul_right, scalarToGammaLinear_left, scalarToGammaLinear_right, mul_one]
    rw [hsc, hcomm, ← MulAut.mul_apply, ← map_mul (gammaLinearMulAut n K), mul_inv_cancel,
      map_one, MulAut.one_apply, mul_assoc, mul_inv_cancel, mul_one]

/-- Projective semilinear group $\mathrm{P\Gamma L}_n(K) = \Gamma\mathrm{L}_n(K) / K^\times I_n$.
-/
abbrev ProjectiveGammaLinearGroup (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  GammaLinearGroup n K ⧸ gammaScalarSubgroup n K

/-- Canonical quotient homomorphism $\pi : \Gamma\mathrm{L}_n(K) \to \mathrm{P\Gamma L}_n(K)$. -/
def mkProjectiveGammaLinear (n : ℕ) (K : Type*) [CommRing K] :
    GammaLinearGroup n K →* ProjectiveGammaLinearGroup n K :=
  QuotientGroup.mk' (gammaScalarSubgroup n K)

/-- Canonical embedding of $\mathrm{GL}_n(K)$ into $\Gamma\mathrm{L}_n(K)$ ($\sigma = 1$). -/
def linearToGammaLinear (n : ℕ) (K : Type*) [CommRing K] :
    GL (Fin n) K →* GammaLinearGroup n K := SemidirectProduct.inl

/-- Linear component of `linearToGammaLinear n K A`. -/
@[simp, grind =] theorem linearToGammaLinear_left {n : ℕ} {K : Type*} [CommRing K]
    (A : GL (Fin n) K) : (linearToGammaLinear n K A).left = A := rfl

/-- Field-automorphism component of `linearToGammaLinear n K A`. -/
@[simp, grind =] theorem linearToGammaLinear_right {n : ℕ} {K : Type*} [CommRing K]
    (A : GL (Fin n) K) : (linearToGammaLinear n K A).right = 1 := rfl

/-- Linear automorphisms act via matrix-vector multiplication in $\Gamma\mathrm{L}_n(K)$. -/
theorem linearToGammaLinear_smul {n : ℕ} {K : Type*} [CommRing K] (A : GL (Fin n) K)
    (v : Fin n → K) : linearToGammaLinear n K A • v = A.val.mulVec v := rfl

/-- Canonical homomorphism $\mathrm{GL}_n(K) \to \mathrm{P\Gamma L}_n(K)$. -/
def linearToProjectiveGamma (n : ℕ) (K : Type*) [CommRing K] :
    GL (Fin n) K →* ProjectiveGammaLinearGroup n K :=
  (mkProjectiveGammaLinear n K).comp (linearToGammaLinear n K)

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Factoring `linearToProjectiveGamma` through `mkProjectiveGammaLinear` and
`linearToGammaLinear`. -/
@[simp, grind =] theorem linearToProjectiveGamma_apply (A : GL (Fin n) K) :
    linearToProjectiveGamma n K A = mkProjectiveGammaLinear n K (linearToGammaLinear n K A) := rfl

/-- Image of a $K$-submodule $W \le K^n$ under $g \in \Gamma\mathrm{L}_n(K)$. -/
def gammaLinearMapSubmodule (g : GammaLinearGroup n K) (W : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) where
  carrier := (g • ·) '' (W : Set (Fin n → K))
  add_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨u + v, W.add_mem hu hv,
    gammaLinearGroup_smul_add g u v⟩
  zero_mem' := ⟨0, W.zero_mem, by
    change g.left.val.mulVec (fun j ↦ g.right 0) = 0
    rw [show (fun _ : Fin n ↦ g.right (0 : K)) = 0 from funext fun _ ↦ map_zero g.right,
      Matrix.mulVec_zero]⟩
  smul_mem' c _ := by rintro ⟨v, hv, rfl⟩; exact ⟨g.right.symm c • v, W.smul_mem _ hv, by
    dsimp only; rw [gammaLinearGroup_smul_scalar, g.right.apply_symm_apply]⟩

/-- Membership characterization for `gammaLinearMapSubmodule`. -/
@[simp, grind =] theorem mem_gammaLinearMapSubmodule_iff (g : GammaLinearGroup n K)
    (W : Submodule K (Fin n → K)) (x : Fin n → K) :
    x ∈ gammaLinearMapSubmodule g W ↔ ∃ w ∈ W, g • w = x := Iff.rfl

/-- The identity element of $\Gamma\mathrm{L}_n(K)$ fixes every $K$-submodule. -/
@[simp, grind =] theorem gammaLinearMapSubmodule_one (W : Submodule K (Fin n → K)) :
    gammaLinearMapSubmodule (1 : GammaLinearGroup n K) W = W := by
  ext x; simp only [mem_gammaLinearMapSubmodule_iff, one_smul, exists_eq_right]

/-- Action of a product in $\Gamma\mathrm{L}_n(K)$ on a $K$-submodule. -/
theorem gammaLinearMapSubmodule_mul (g₁ g₂ : GammaLinearGroup n K) (W : Submodule K (Fin n → K)) :
    gammaLinearMapSubmodule (g₁ * g₂) W =
      gammaLinearMapSubmodule g₁ (gammaLinearMapSubmodule g₂ W) := by
  ext x; simp only [mem_gammaLinearMapSubmodule_iff, mul_smul]
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨g₂ • w, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩

/-- Scalar matrices preserve every $K$-submodule of $K^n$. -/
theorem gammaLinearMapSubmodule_scalar (u : Kˣ) (W : Submodule K (Fin n → K)) :
    gammaLinearMapSubmodule (scalarToGammaLinear n K u) W = W := by
  ext x; simp only [mem_gammaLinearMapSubmodule_iff, scalarToGammaLinear_smul]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ W.smul_mem (u : K) hw,
    fun hx ↦ ⟨(u⁻¹ : Kˣ) • x, W.smul_mem ((u⁻¹ : Kˣ) : K) hx, by simp [Units.smul_def, smul_smul]⟩⟩

/-- Well-defined action of $\mathrm{P\Gamma L}_n(K)$ on $K$-subspaces of $K^n$. -/
def projectiveGammaMapSubmodule (g : ProjectiveGammaLinearGroup n K)
    (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  Quotient.liftOn' g (fun ĝ ↦ gammaLinearMapSubmodule ĝ W) fun ĝ₁ ĝ₂ hrel ↦ by
    obtain ⟨u, hu⟩ : ĝ₁⁻¹ * ĝ₂ ∈ gammaScalarSubgroup n K := QuotientGroup.leftRel_apply.mp hrel
    rw [eq_mul_of_inv_mul_eq hu.symm, gammaLinearMapSubmodule_mul, gammaLinearMapSubmodule_scalar]

/-- Quotient-coset evaluation of `projectiveGammaMapSubmodule`. -/
@[simp, grind =] theorem projectiveGammaMapSubmodule_mk (ĝ : GammaLinearGroup n K)
    (W : Submodule K (Fin n → K)) :
    projectiveGammaMapSubmodule (mkProjectiveGammaLinear n K ĝ) W =
      gammaLinearMapSubmodule ĝ W := rfl

/-- The identity element of $\mathrm{P\Gamma L}_n(K)$ fixes every $K$-submodule. -/
@[simp, grind =] theorem projectiveGammaMapSubmodule_one (W : Submodule K (Fin n → K)) :
    projectiveGammaMapSubmodule (1 : ProjectiveGammaLinearGroup n K) W = W :=
  gammaLinearMapSubmodule_one W

/-- Action of a product in $\mathrm{P\Gamma L}_n(K)$ on a $K$-submodule. -/
theorem projectiveGammaMapSubmodule_mul (g₁ g₂ : ProjectiveGammaLinearGroup n K)
    (W : Submodule K (Fin n → K)) : projectiveGammaMapSubmodule (g₁ * g₂) W =
      projectiveGammaMapSubmodule g₁ (projectiveGammaMapSubmodule g₂ W) := by
  induction g₁ using QuotientGroup.induction_on with | H ĝ₁ =>
  induction g₂ using QuotientGroup.induction_on with | H ĝ₂ =>
  exact gammaLinearMapSubmodule_mul ĝ₁ ĝ₂ W

end Matrix

end SemilinearGeneralLinear

namespace Aschbacher

open Matrix

section ClassicalSpaceAndSocle

/-- Witt sign $\epsilon \in \{0, +, -\}$ classifying nondegenerate quadratic forms over
$\mathbb{F}_q$. -/
inductive OrthogonalSign : Type
  /-- Odd-dimensional parabolic type $\epsilon = 0$ ($n = 2m + 1$, $q$ odd). -/
  | zero : OrthogonalSign
  /-- Even-dimensional split hyperbolic type $\epsilon = +$ ($n = 2m$). -/
  | plus : OrthogonalSign
  /-- Even-dimensional elliptic type $\epsilon = -$ ($n = 2m$, Witt index $m - 1$). -/
  | minus : OrthogonalSign
  deriving DecidableEq, Repr

/-- `OrthogonalSign` is nontrivial. -/
instance instNontrivialOrthogonalSign : Nontrivial OrthogonalSign := ⟨⟨.zero, .plus, by decide⟩⟩

/-- Specification of the four finite classical formed space families: linear ($\mathrm{PSL}_n(q)$),
unitary ($\mathrm{PSU}_n(q)$), symplectic ($\mathrm{PSp}_{2m}(q)$), and orthogonal
($\mathrm{P}\Omega^\epsilon_n(q)$). -/
inductive ClassicalSpaceSpec : Type
  /-- Natural module $\mathbb{F}_q^n$ with zero form for $\mathrm{PSL}_n(q)$. -/
  | linear (n : ℕ) : ClassicalSpaceSpec
  /-- Natural module $\mathbb{F}_{q^2}^n$ with standard Hermitian form for $\mathrm{PSU}_n(q)$. -/
  | unitary (n : ℕ) : ClassicalSpaceSpec
  /-- Natural module $\mathbb{F}_q^{2m}$ with alternating form for $\mathrm{PSp}_{2m}(q)$. -/
  | symplectic (m : ℕ) : ClassicalSpaceSpec
  /-- Natural module $\mathbb{F}_q^n$ with quadratic form $Q^\epsilon_n$ for
  $\mathrm{P}\Omega^\epsilon_n(q)$. -/
  | orthogonal (ε : OrthogonalSign) (n : ℕ) : ClassicalSpaceSpec
  deriving DecidableEq, Repr

/-- `ClassicalSpaceSpec` is nontrivial. -/
instance instNontrivialClassicalSpaceSpec : Nontrivial ClassicalSpaceSpec :=
  ⟨⟨.linear 2, .linear 3, by decide⟩⟩

/-- Dimension $n$ of the natural projective module $V = \mathbb{F}_{q^u}^n$. -/
abbrev ClassicalSpaceSpec.dim : ClassicalSpaceSpec → ℕ
  | .linear n => n
  | .unitary n => n
  | .symplectic m => 2 * m
  | .orthogonal _ n => n

/-- Natural field exponent $u f$ at $q = p^f$ ($2 f$ in the unitary case and $f$ otherwise). -/
abbrev ClassicalSpaceSpec.fieldExponent (spec : ClassicalSpaceSpec) (f : ℕ) : ℕ :=
  match spec with | .unitary _ => 2 * f | _ => f

/-- Simplicity parameter range for `ClassicalSpaceSpec` over $q = p^f$. -/
def ClassicalSpaceSpec.IsSimpleParam (spec : ClassicalSpaceSpec) (p f : ℕ) : Prop :=
  p.Prime ∧ 1 ≤ f ∧
    match spec with
    | .linear n => 2 ≤ n ∧ ¬ (n = 2 ∧ p ^ f = 2) ∧ ¬ (n = 2 ∧ p ^ f = 3)
    | .unitary n => 3 ≤ n ∧ ¬ (n = 3 ∧ p ^ f = 2)
    | .symplectic m => 2 ≤ m ∧ ¬ (m = 2 ∧ p ^ f = 2)
    | .orthogonal .zero n => Odd p ∧ Odd n ∧ 7 ≤ n
    | .orthogonal .plus n => Even n ∧ 8 ≤ n
    | .orthogonal .minus n => Even n ∧ 8 ≤ n

/-- Simplicity parameter characterization for the linear family $\mathrm{PSL}_n(p^f)$. -/
@[simp, grind =] theorem ClassicalSpaceSpec.isSimpleParam_linear (n p f : ℕ) :
    (ClassicalSpaceSpec.linear n).IsSimpleParam p f ↔
      p.Prime ∧ 1 ≤ f ∧ 2 ≤ n ∧ ¬ (n = 2 ∧ p ^ f = 2) ∧ ¬ (n = 2 ∧ p ^ f = 3) := Iff.rfl

/-- Simplicity parameter characterization for the unitary family $\mathrm{PSU}_n(p^f)$. -/
@[simp, grind =] theorem ClassicalSpaceSpec.isSimpleParam_unitary (n p f : ℕ) :
    (ClassicalSpaceSpec.unitary n).IsSimpleParam p f ↔
      p.Prime ∧ 1 ≤ f ∧ 3 ≤ n ∧ ¬ (n = 3 ∧ p ^ f = 2) := Iff.rfl

/-- Simplicity parameter characterization for the symplectic family $\mathrm{PSp}_{2m}(p^f)$. -/
@[simp, grind =] theorem ClassicalSpaceSpec.isSimpleParam_symplectic (m p f : ℕ) :
    (ClassicalSpaceSpec.symplectic m).IsSimpleParam p f ↔
      p.Prime ∧ 1 ≤ f ∧ 2 ≤ m ∧ ¬ (m = 2 ∧ p ^ f = 2) := Iff.rfl

/-- Simplicity parameter characterization for odd-dimensional orthogonal type $\epsilon = 0$. -/
@[simp, grind =] theorem ClassicalSpaceSpec.isSimpleParam_orthogonal_zero (n p f : ℕ) :
    (ClassicalSpaceSpec.orthogonal .zero n).IsSimpleParam p f ↔
      p.Prime ∧ 1 ≤ f ∧ Odd p ∧ Odd n ∧ 7 ≤ n := Iff.rfl

/-- Simplicity parameter characterization for hyperbolic orthogonal type $\epsilon = +$. -/
@[simp, grind =] theorem ClassicalSpaceSpec.isSimpleParam_orthogonal_plus (n p f : ℕ) :
    (ClassicalSpaceSpec.orthogonal .plus n).IsSimpleParam p f ↔
      p.Prime ∧ 1 ≤ f ∧ Even n ∧ 8 ≤ n := Iff.rfl

/-- Simplicity parameter characterization for elliptic orthogonal type $\epsilon = -$. -/
@[simp, grind =] theorem ClassicalSpaceSpec.isSimpleParam_orthogonal_minus (n p f : ℕ) :
    (ClassicalSpaceSpec.orthogonal .minus n).IsSimpleParam p f ↔
      p.Prime ∧ 1 ≤ f ∧ Even n ∧ 8 ≤ n := Iff.rfl

/-- Natural defining field $\mathbb{F}_{q^u} = \mathbb{F}_{p^{u f}}$ at $q = p^f$. -/
abbrev ClassicalSpaceSpec.BaseField (spec : ClassicalSpaceSpec) (p f : ℕ) [Fact p.Prime] : Type :=
  GaloisField p (spec.fieldExponent f)

/-- Natural vector space $V = \mathbb{F}_{q^u}^n$ at $q = p^f$. -/
abbrev ClassicalSpaceSpec.Space (spec : ClassicalSpaceSpec) (p f : ℕ) [Fact p.Prime] : Type :=
  Fin spec.dim → spec.BaseField p f

/-- The $\sigma$-Hermitian adjoint $g^* = (g_{ji}^{p^f})$ over $\mathbb{F}_{p^{2f}}$. -/
noncomputable def hermitianAdjoint {n : ℕ} (p f : ℕ) [Fact p.Prime]
    (g : Matrix (Fin n) (Fin n) (GaloisField p (2 * f))) :
    Matrix (Fin n) (Fin n) (GaloisField p (2 * f)) :=
  (gᵀ).map (iterateFrobenius (GaloisField p (2 * f)) p f)

/-- Entrywise formula for `hermitianAdjoint`. -/
@[simp] theorem hermitianAdjoint_apply {n : ℕ} (p f : ℕ) [Fact p.Prime]
    (g : Matrix (Fin n) (Fin n) (GaloisField p (2 * f))) (i j : Fin n) :
    hermitianAdjoint p f g i j = (g j i) ^ (p ^ f) := rfl

private lemma hermitianAdjoint_one (n p f : ℕ) [Fact p.Prime] :
    hermitianAdjoint (n := n) p f 1 = 1 := by
  simp only [hermitianAdjoint, Matrix.transpose_one]
  exact (RingHom.mapMatrix (iterateFrobenius (GaloisField p (2 * f)) p f)).map_one

private lemma hermitianAdjoint_mul {n : ℕ} (p f : ℕ) [Fact p.Prime]
    (g h : Matrix (Fin n) (Fin n) (GaloisField p (2 * f))) :
    hermitianAdjoint p f (g * h) = hermitianAdjoint p f h * hermitianAdjoint p f g := by
  simp only [hermitianAdjoint, Matrix.transpose_mul]
  exact (RingHom.mapMatrix (iterateFrobenius (GaloisField p (2 * f)) p f)).map_mul hᵀ gᵀ

/-- Standard special unitary subgroup $\mathrm{SU}_n(p^f) = \{g \in \mathrm{SL}_n \mid g^* g = 1\}$.
-/
noncomputable def specialUnitarySubgroup (n p f : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) (GaloisField p (2 * f))) where
  carrier := {g | hermitianAdjoint p f g.val * g.val = 1}
  mul_mem' {a b} ha hb := by
    change hermitianAdjoint p f (a * b).val * (a * b).val = 1
    rw [Matrix.SpecialLinearGroup.coe_mul, hermitianAdjoint_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (hermitianAdjoint p f a.val), ha, Matrix.one_mul, hb]
  one_mem' := by change hermitianAdjoint p f 1 * 1 = 1; rw [hermitianAdjoint_one, Matrix.one_mul]
  inv_mem' {a} ha := by
    change hermitianAdjoint p f (a⁻¹).val * (a⁻¹).val = 1
    have hmul : a.val * (a⁻¹).val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hadj : hermitianAdjoint p f (a⁻¹).val * hermitianAdjoint p f a.val = 1 := by
      rw [← hermitianAdjoint_mul, hmul, hermitianAdjoint_one]
    calc hermitianAdjoint p f (a⁻¹).val * (a⁻¹).val
      _ = hermitianAdjoint p f (a⁻¹).val * (hermitianAdjoint p f a.val * a.val) * (a⁻¹).val := by
          rw [ha, Matrix.mul_one]
      _ = (hermitianAdjoint p f (a⁻¹).val * hermitianAdjoint p f a.val) * (a.val * (a⁻¹).val) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hadj, hmul, Matrix.one_mul]

/-- Membership characterization for `Aschbacher.specialUnitarySubgroup`. -/
@[simp, grind =] theorem mem_specialUnitarySubgroup_iff {n p f : ℕ} [Fact p.Prime]
    {g : Matrix.SpecialLinearGroup (Fin n) (GaloisField p (2 * f))} :
    g ∈ specialUnitarySubgroup n p f ↔ hermitianAdjoint p f g.val * g.val = 1 := Iff.rfl

/-- Canonical reindexing $\mathrm{Fin}\ (m + m) \simeq \mathrm{Fin}\ (2 m)$. -/
def symplecticFinEquiv (m : ℕ) : Fin (m + m) ≃ Fin (2 * m) := finCongr (Nat.two_mul m).symm

/-- Reindexing isomorphism $\mathrm{GL}_{m + m}(K) \simeq^* \mathrm{GL}_{2m}(K)$. -/
def symplecticGLReindex (m : ℕ) (K : Type*) [CommRing K] :
    GL (Fin (m + m)) K ≃* GL (Fin (2 * m)) K := Equiv.reindexGL (symplecticFinEquiv m) K

/-- Canonical group isomorphism $((K^n) \simeq_K (K^n)) \simeq^* \mathrm{GL}_n(K)$. -/
noncomputable def linearEquivToGL (n : ℕ) (K : Type*) [CommRing K] :
    ((Fin n → K) ≃ₗ[K] (Fin n → K)) ≃* GL (Fin n) K :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K)).symm.trans
    Matrix.GeneralLinearGroup.toLin.symm

/-- Matrix-vector action of `linearEquivToGL n K T` equals `T x`. -/
@[simp, grind =] theorem linearEquivToGL_mulVec {n : ℕ} {K : Type*} [CommRing K]
    (T : (Fin n → K) ≃ₗ[K] (Fin n → K)) (x : Fin n → K) :
    (linearEquivToGL n K T).val.mulVec x = T x :=
  DFunLike.congr_fun (congr_arg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K)).symm T))) x

/-- Every finite field $K$ admits $c \in K$ with $t^2 - t + c \ne 0$ for all $t \in K$. -/
theorem exists_anisotropic_artin_schreier (K : Type*) [Field K] [Finite K] :
    ∃ c : K, ∀ t : K, t ^ 2 - t + c ≠ 0 := by
  let f : K → K := fun t ↦ t ^ 2 - t
  have hnotsurj : ¬ Function.Surjective f := fun hsurj ↦
    zero_ne_one (((Finite.injective_iff_surjective (f := f)).mpr hsurj) (by simp [f]))
  rw [Function.Surjective] at hnotsurj; push Not at hnotsurj
  obtain ⟨y, hy⟩ := hnotsurj; exact ⟨-y, fun t ht ↦ hy t (by linear_combination ht)⟩

/-- Canonical Artin–Schreier coefficient $c_K \in K$ over a finite field $K$. -/
noncomputable def anisotropicCoeff (K : Type*) [Field K] [Finite K] : K :=
  (exists_anisotropic_artin_schreier K).choose

/-- Standard split hyperbolic quadratic form $Q^+_n(v) = \sum_{i < n / 2} v_{2i} v_{2i+1}$. -/
def hyperbolicQuadraticForm (n : ℕ) (K : Type*) [CommRing K] : QuadraticForm K (Fin n → K) :=
  ∑ i : Fin (n / 2), QuadraticMap.linMulLin
    (LinearMap.proj (R := K) (⟨2 * i.val, by omega⟩ : Fin n))
    (LinearMap.proj (R := K) (⟨2 * i.val + 1, by omega⟩ : Fin n))

/-- Standard quadratic form $Q^\epsilon_n$ on $\mathbb{F}_{p^f}^n$ of Witt sign $\epsilon$. -/
noncomputable def standardQuadraticForm (ε : OrthogonalSign) (n p f : ℕ) [Fact p.Prime] :
    QuadraticForm (GaloisField p f) (Fin n → GaloisField p f) :=
  let K := GaloisField p f
  match ε with
  | .plus => hyperbolicQuadraticForm n K
  | .zero => if hn : 0 < n then
      let pn := LinearMap.proj (R := K) (⟨n - 1, by omega⟩ : Fin n)
      hyperbolicQuadraticForm n K + QuadraticMap.linMulLin pn pn else 0
  | .minus => if hn : 2 ≤ n then
      let p0 := LinearMap.proj (R := K) (⟨n - 2, by omega⟩ : Fin n)
      let p1 := LinearMap.proj (R := K) (⟨n - 1, by omega⟩ : Fin n)
      (∑ i : Fin (n / 2 - 1), QuadraticMap.linMulLin
        (LinearMap.proj (R := K) (⟨2 * i.val, by omega⟩ : Fin n))
        (LinearMap.proj (R := K) (⟨2 * i.val + 1, by omega⟩ : Fin n))) +
        (QuadraticMap.linMulLin p0 p0 - QuadraticMap.linMulLin p0 p1 +
          anisotropicCoeff K • QuadraticMap.linMulLin p1 p1) else 0

/-- Full orthogonal group $\mathrm{O}(Q) = \{g \in \mathrm{GL}(V) \mid Q \circ g = Q\}$. -/
def orthogonalSubgroup {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (Q : QuadraticForm R V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {g | ∀ v : V, Q (g v) = Q v}
  mul_mem' {a b} ha hb v := (ha (b v)).trans (hb v)
  one_mem' _ := rfl
  inv_mem' {a} ha v := by
    have h := ha (a.symm v); rw [LinearEquiv.apply_symm_apply] at h; exact h.symm

/-- Membership characterization for `Aschbacher.orthogonalSubgroup`. -/
@[simp, grind =] theorem mem_orthogonalSubgroup_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (Q : QuadraticForm R V) {g : V ≃ₗ[R] V} :
    g ∈ orthogonalSubgroup Q ↔ ∀ v : V, Q (g v) = Q v := Iff.rfl

/-- Orthogonal commutator subgroup $\Omega(Q) = [\mathrm{O}(Q), \mathrm{O}(Q)]$. -/
def omegaSubgroup {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (Q : QuadraticForm R V) : Subgroup (orthogonalSubgroup Q) := commutator (orthogonalSubgroup Q)

/-- Canonical embedding of the classical simple group $G_0 \in \{\mathrm{PSL}_n(q),
\mathrm{PSU}_n(q), \mathrm{PSp}_{2m}(q), \mathrm{P}\Omega^\epsilon_n(q)\}$ in
$\mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$. -/
noncomputable def ClassicalSpaceSpec.classicalSocleSubgroup (spec : ClassicalSpaceSpec) (p f : ℕ)
    [Fact p.Prime] : Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f)) :=
  match spec with
  | .linear n =>
      ((Matrix.SpecialLinearGroup.mapGL (GaloisField p f) :
          Matrix.SpecialLinearGroup (Fin n) (GaloisField p f) →* _).range).map
        (linearToProjectiveGamma n (GaloisField p f))
  | .unitary n => ((specialUnitarySubgroup n p f).map (Matrix.SpecialLinearGroup.mapGL _)).map
      (linearToProjectiveGamma n (GaloisField p (2 * f)))
  | .symplectic m =>
      ((TauCeti.GLSymplecticFin m (GaloisField p f)).map
        (symplecticGLReindex m _).toMonoidHom).map (linearToProjectiveGamma (2 * m) _)
  | .orthogonal ε n =>
      (((omegaSubgroup (standardQuadraticForm ε n p f)).map (orthogonalSubgroup _).subtype).map
        (linearEquivToGL n _).toMonoidHom).map (linearToProjectiveGamma n _)

/-- Defining sesquilinear or polar bilinear pairing $\kappa$ on $V = \mathbb{F}_{q^u}^n$. -/
noncomputable def ClassicalSpaceSpec.polarPairing (spec : ClassicalSpaceSpec) (p f : ℕ)
    [Fact p.Prime] : spec.Space p f → spec.Space p f → spec.BaseField p f :=
  match spec with
  | .linear _ => fun _ _ ↦ 0
  | .unitary n => fun u v ↦ ∑ i : Fin n, (u i) ^ (p ^ f) * v i
  | .symplectic m => fun u v ↦ dotProduct (u ∘ symplecticFinEquiv m)
      ((TauCeti.JFin m (GaloisField p f)).mulVec (v ∘ symplecticFinEquiv m))
  | .orthogonal ε n => fun u v ↦ QuadraticMap.polar ⇑(standardQuadraticForm ε n p f) u v

end ClassicalSpaceAndSocle

end Aschbacher
