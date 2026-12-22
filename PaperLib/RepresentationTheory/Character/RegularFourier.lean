/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Character.MatrixCoefficient

import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Regular-Representation Fourier Analysis and Peter–Weyl Block Diagonalization

This module develops operator-valued Fourier analysis on the regular representations of a finite
group $G$ and establishes the Peter–Weyl / Wedderburn Fourier algebra isomorphism together with
both algebraic and unitary Peter–Weyl block diagonalizations of group-walk operators. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Representation.rightRegular`: the right-regular representation of $G$ on $k[G]$ given by
  $g \cdot \delta_x = \delta_{x g^{-1}}$.
* `Representation.leftWalkMatrix`: left-invariant walk matrix $L_\nu(s, t) = \nu(s^{-1} t)$.
* `Representation.regularFourierAlgHom`, `Representation.regularFourierAlgEquiv`: the
  Wedderburn / Peter–Weyl Fourier algebra homomorphism and isomorphism
  $\mathbb{C}[G] \simeq_{\mathbb{C}} \prod_{i \in I} \mathrm{End}_{\mathbb{C}}(V_i)$.
* `Representation.peterWeylLinearEquiv`, `Representation.equivLeftRegularPi`: the
  multiplicity-expanded Peter–Weyl linear equivalence and $G$-equivariant equivalence
  $\mathbb{C}[G] \simeq_G \bigoplus_{i \in I} V_i^{d_i}$.
* `Representation.peterWeylLeftMatrix`, `Representation.peterWeylRightMatrix`,
  `Representation.peterWeylLeftIsometry`: unitary Peter–Weyl change-of-basis matrices and the
  Hilbert-space isometry $L^2(\bigoplus_i \mathbb{C}^{d_i \times d_i}) \simeq L^2(G)$.

## Main results

* `Representation.leftWalkMatrix_mul`, `Representation.rightWalkMatrix_mul`,
  `Representation.leftWalkMatrix_pow`, `Representation.rightWalkMatrix_pow`,
  `Representation.trace_rightWalkMatrix_pow`: matrix-algebra, convolution-power, and trace laws
  for `TauCeti.rightWalkMatrix` and `Representation.leftWalkMatrix`.
* `Representation.toMatrix_fourierTransform_leftRegular`,
  `Representation.toMatrix_fourierTransform_groupOpp_leftRegular`,
  `Representation.toMatrix_fourierTransform_rightRegular`,
  `Representation.charpoly_fourierTransform_leftRegular_eq_rightWalkMatrix`,
  `Representation.charpoly_fourierTransform_rightRegular_eq_leftWalkMatrix`: exact matrix and
  characteristic-polynomial identification of the regular-representation Fourier transforms with
  `(rightWalkMatrix f)ᵀ`, `rightWalkMatrix f`, and `leftWalkMatrix f`.
* `Representation.sum_finrank_sq_eq_card`, `Representation.regularFourierAlgEquiv_symm_apply`,
  `Representation.toMatrix_conj_peterWeylLinearEquiv_fourierTransform`,
  `Representation.basis_toMatrix_mul_rightWalkMatrix_transpose_mul`: degree-square identity,
  explicit Fourier-inversion inverse, and algebraic Peter–Weyl block diagonalization over
  arbitrary bases.
* `Representation.peterWeylLeftMatrix_conjTranspose_mul_self`,
  `Representation.peterWeylLeftMatrix_mul_conjTranspose`,
  `Representation.peterWeylRightMatrix_conjTranspose_mul_self`,
  `Representation.peterWeylRightMatrix_mul_conjTranspose`,
  `Representation.peterWeylLeftMatrix_blockDiagonalize`,
  `Representation.peterWeylRightMatrix_blockDiagonalize`,
  `Representation.peterWeylLeftIsometry_symm_toEuclideanLin`: unitarity and exact unitary block
  diagonalization of `(rightWalkMatrix f)ᵀ` and `rightWalkMatrix f`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Grad. Texts in Math. **42**,
  Springer-Verlag, 1977, `doi:10.1007/978-1-4684-9458-7`, `ISBN 978-0-387-90190-9`.
* P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph
  Series **11**, 1988, `doi:10.1214/lnms/1215467407`.
* A. Terras, *Fourier Analysis on Finite Groups and Applications*, London Math. Soc. Stud.
  Texts **43**, Cambridge University Press, 1999, `doi:10.1017/cbo9780511626265`.
* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups*,
  Cambridge Stud. Adv. Math. **108**, Cambridge University Press, 2008,
  `doi:10.1017/cbo9780511619823`.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I*, Wiley, 1981,
  `ISBN 0-471-18994-4`, `Zbl 0469.20001`.
* Yang Chen, Xuanrui Hu, *Spectra and eigenspaces of non-normal Cayley graphs*, arXiv:2504.04134
  (2025) (source licensed under CC BY 4.0).

## Tags

representation theory, regular representation, Fourier analysis, Peter-Weyl, random walks
-/

public section

open scoped BigOperators InnerProductSpace Matrix MonoidAlgebra

namespace Representation

section RightRegular

variable (k G : Type*) [Semiring k] [Group G]

/-- The natural `k`-linear `G`-representation on `k[G]` induced by right multiplication by
$g^{-1}$, sending $\delta_x$ to $\delta_{x g^{-1}}$. -/
noncomputable def rightRegular : Representation k G k[G] where
  toFun g :=
    { toFun x := MonoidAlgebra.ofCoeff (Finsupp.mapDomain (· * g⁻¹) x.coeff)
      map_add' x y := by
        apply MonoidAlgebra.coeff_injective
        simp [Finsupp.mapDomain_add]
      map_smul' c x := by
        apply MonoidAlgebra.coeff_injective
        simp [Finsupp.mapDomain_smul] }
  map_one' := by
    apply LinearMap.ext; intro x; apply MonoidAlgebra.coeff_injective; ext a
    change (Finsupp.mapDomain (· * (1 : G)⁻¹) x.coeff) a = x.coeff a
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro x; apply MonoidAlgebra.coeff_injective; ext a
    change (Finsupp.mapDomain (· * (g * h)⁻¹) x.coeff) a =
      (Finsupp.mapDomain (· * g⁻¹) (Finsupp.mapDomain (· * h⁻¹) x.coeff)) a
    rw [← Finsupp.mapDomain_comp]
    congr 2; funext y; simp [mul_assoc]

variable {k G}

/-- Definitional formula for `Representation.rightRegular`. -/
theorem rightRegular_def (g : G) (x : k[G]) :
    rightRegular k G g x = MonoidAlgebra.ofCoeff (Finsupp.mapDomain (· * g⁻¹) x.coeff) := (rfl)

@[simp]
theorem coeff_rightRegular (g : G) (f : k[G]) (h : G) :
    (rightRegular k G g f).coeff h = f.coeff (h * g) := by
  change (Finsupp.mapDomain (· * g⁻¹) f.coeff) h = f.coeff (h * g)
  conv_lhs => rw [show h = (h * g) * g⁻¹ by group]
  exact Finsupp.mapDomain_apply_of_injective (mul_left_injective g⁻¹) f.coeff (h * g)

@[simp, grind =]
theorem rightRegular_single (g x : G) (r : k) :
    rightRegular k G g (MonoidAlgebra.single x r) = MonoidAlgebra.single (x * g⁻¹) r := by
  apply MonoidAlgebra.coeff_injective; ext h
  rw [coeff_rightRegular, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  by_cases hh : h = x * g⁻¹
  · subst hh; simp
  · have hne : h * g ≠ x := fun h' ↦ hh (eq_mul_inv_iff_mul_eq.mpr h')
    simp [hh, hne]

end RightRegular

open TauCeti

/-! ### 1. Left- and Right-Invariant Walk Matrices and Regular-Representation Fourier Transform -/

section WalkMatrices

section LeftWalkMatrixDef
variable {G : Type*} [Group G]

/-- Left-invariant random-walk transition matrix $L_\nu(s, t) = \nu(s^{-1} t)$ on $G$. -/
def leftWalkMatrix (ν : G → ℂ) : Matrix G G ℂ := Matrix.of fun s t ↦ ν (s⁻¹ * t)

/-- Definitional formula for `Representation.leftWalkMatrix`. -/
theorem leftWalkMatrix_def (ν : G → ℂ) :
    leftWalkMatrix ν = Matrix.of fun s t ↦ ν (s⁻¹ * t) := (rfl)

@[simp, grind =]
theorem leftWalkMatrix_apply (ν : G → ℂ) (s t : G) :
    leftWalkMatrix ν s t = ν (s⁻¹ * t) := (rfl)

/-- Reindexing relation between `leftWalkMatrix` and `rightWalkMatrix` via inversion. -/
theorem leftWalkMatrix_eq_reindex_rightWalkMatrix (ν : G → ℂ) :
    leftWalkMatrix ν = (rightWalkMatrix (groupOpp ν)).reindex (Equiv.inv G) (Equiv.inv G) := by
  ext s t
  simp [leftWalkMatrix_apply, rightWalkMatrix_apply, groupOpp_apply]

/-- Reindexing relation between `leftWalkMatrix` and `(rightWalkMatrix f)ᵀ` via inversion. -/
theorem leftWalkMatrix_eq_reindex_rightWalkMatrix_transpose (f : G → ℂ) :
    leftWalkMatrix f = ((rightWalkMatrix f)ᵀ).reindex (Equiv.inv G) (Equiv.inv G) := by
  ext s t
  simp [leftWalkMatrix_apply, Matrix.transpose_apply, rightWalkMatrix_apply]

/-- Identity law for `rightWalkMatrix`. -/
theorem rightWalkMatrix_one [DecidableEq G] :
    rightWalkMatrix (Pi.single (1 : G) (1 : ℂ)) = 1 := by
  ext s t
  rw [rightWalkMatrix_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · have hne : t * s⁻¹ ≠ 1 := fun h ↦ hst (mul_inv_eq_one.mp h).symm
    simp [Pi.single_eq_of_ne hne, hst]

/-- Identity law for `leftWalkMatrix`. -/
@[simp]
theorem leftWalkMatrix_one [DecidableEq G] :
    leftWalkMatrix (Pi.single (1 : G) (1 : ℂ)) = 1 := by
  ext s t
  rw [leftWalkMatrix_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · have hne : s⁻¹ * t ≠ 1 := fun h ↦ hst (inv_mul_eq_one.mp h)
    simp [Pi.single_eq_of_ne hne, hst]

/-- For an inversion-invariant real function $f : G \to \mathbb{R}$, `rightWalkMatrix f` is
Hermitian. -/
theorem isHermitian_rightWalkMatrix {f : G → ℝ} (hf : ∀ s : G, f s⁻¹ = f s) :
    (rightWalkMatrix (fun s ↦ (f s : ℂ))).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, rightWalkMatrix_apply, RCLike.star_def,
    Complex.conj_ofReal]
  rw [show (s * t⁻¹) = (t * s⁻¹)⁻¹ by group, hf]

/-- For an inversion-invariant real function $f : G \to \mathbb{R}$, `leftWalkMatrix f` is
Hermitian. -/
theorem isHermitian_leftWalkMatrix {f : G → ℝ} (hf : ∀ s : G, f s⁻¹ = f s) :
    (leftWalkMatrix (fun s ↦ (f s : ℂ))).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, leftWalkMatrix_apply, RCLike.star_def,
    Complex.conj_ofReal]
  rw [show (t⁻¹ * s) = (s⁻¹ * t)⁻¹ by group, hf]

end LeftWalkMatrixDef

variable {G : Type*} [Group G] [Fintype G]

/-- For a symmetric probability distribution $\nu$, `rightWalkMatrix ν` is Hermitian. -/
theorem isHermitian_rightWalkMatrix_of_isSymmetricProb {ν : G → ℝ} (hν : IsSymmetricProb ν) :
    (rightWalkMatrix (fun s ↦ (ν s : ℂ))).IsHermitian :=
  isHermitian_rightWalkMatrix hν.inv_eq

/-- Matrix-vector action $(L_\nu u)(s) = \sum_{r \in G} \nu(r)\,u(s r)$. -/
theorem leftWalkMatrix_mulVec (ν u : G → ℂ) (s : G) :
    (leftWalkMatrix ν).mulVec u s = ∑ r : G, ν r * u (s * r) := by
  simp only [Matrix.mulVec, dotProduct, leftWalkMatrix_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun t ↦ ?_
  simp only [Equiv.coe_mulLeft]; rw [show s * (s⁻¹ * t) = t by group]

/-- Left multiplication of a row vector by `rightWalkMatrix ν` computes convolution
$\nu \star \mu$. -/
theorem vecMul_rightWalkMatrix (μ ν : G → ℂ) (t : G) :
    Matrix.vecMul μ (rightWalkMatrix ν) t = groupConv ν μ t := by
  simp only [Matrix.vecMul, dotProduct, rightWalkMatrix_apply]
  rw [groupConv_eq_sum_mul_inv]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm]

/-- Multiplicativity of `rightWalkMatrix` under group convolution (with reversed factor order). -/
theorem rightWalkMatrix_mul (ν₁ ν₂ : G → ℂ) :
    rightWalkMatrix ν₁ * rightWalkMatrix ν₂ = rightWalkMatrix (groupConv ν₂ ν₁) := by
  ext s t
  simp only [Matrix.mul_apply, rightWalkMatrix_apply]
  rw [groupConv_eq_sum_mul_inv]
  refine Fintype.sum_equiv (Equiv.mulRight s⁻¹) _ _ fun u ↦ ?_
  simp only [Equiv.coe_mulRight]
  rw [show t * s⁻¹ * (u * s⁻¹)⁻¹ = t * u⁻¹ by group, mul_comm]

/-- Multiplicativity of `leftWalkMatrix` under group convolution. -/
theorem leftWalkMatrix_mul (ν₁ ν₂ : G → ℂ) :
    leftWalkMatrix ν₁ * leftWalkMatrix ν₂ = leftWalkMatrix (groupConv ν₁ ν₂) := by
  ext s t
  simp only [Matrix.mul_apply, leftWalkMatrix_apply, groupConv_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun u ↦ ?_
  simp only [Equiv.coe_mulLeft]
  rw [show (s⁻¹ * u)⁻¹ * (s⁻¹ * t) = u⁻¹ * t by group]

/-- Matrix powers of `rightWalkMatrix` correspond to convolution powers. -/
theorem rightWalkMatrix_pow [DecidableEq G] (ν : G → ℂ) (k : ℕ) :
    (rightWalkMatrix ν) ^ k = rightWalkMatrix (groupConvPow ν k) := by
  induction k with
  | zero =>
    rw [pow_zero, groupConvPow_zero, rightWalkMatrix_one]
  | succ k ih =>
    rw [pow_succ, ih, rightWalkMatrix_mul]
    have hadd := groupConvPow_add ν 1 k
    rw [groupConvPow_one, Nat.one_add] at hadd
    rw [← hadd]

/-- Matrix powers of `leftWalkMatrix` correspond to convolution powers. -/
theorem leftWalkMatrix_pow [DecidableEq G] (ν : G → ℂ) (k : ℕ) :
    (leftWalkMatrix ν) ^ k = leftWalkMatrix (groupConvPow ν k) := by
  induction k with
  | zero =>
    rw [pow_zero, groupConvPow_zero, leftWalkMatrix_one]
  | succ k ih =>
    rw [pow_succ, ih, leftWalkMatrix_mul]
    have hadd := groupConvPow_add ν k 1
    rw [groupConvPow_one] at hadd
    rw [← hadd]

/-- Trace of `rightWalkMatrix ν` equals $|G|\,\nu(1)$. -/
theorem trace_rightWalkMatrix (ν : G → ℂ) :
    (rightWalkMatrix ν).trace = (Fintype.card G : ℂ) * ν 1 := by
  simp [Matrix.trace, rightWalkMatrix_apply]

/-- Trace of `leftWalkMatrix ν` equals $|G|\,\nu(1)$. -/
theorem trace_leftWalkMatrix (ν : G → ℂ) :
    (leftWalkMatrix ν).trace = (Fintype.card G : ℂ) * ν 1 := by
  simp [Matrix.trace, leftWalkMatrix_apply]

/-- Return-probability trace identity $\mathrm{tr}(P_\nu^k) = |G|\,\nu^{\star k}(1)$. -/
theorem trace_rightWalkMatrix_pow [DecidableEq G] (ν : G → ℂ) (k : ℕ) :
    ((rightWalkMatrix ν) ^ k).trace = (Fintype.card G : ℂ) * groupConvPow ν k 1 := by
  rw [rightWalkMatrix_pow, trace_rightWalkMatrix]

end WalkMatrices

section RegularFourierMatrix

private lemma monoidAlgebra_coeff_sum {G : Type*} (t : Finset G) (g : G → ℂ[G]) (s : G) :
    (∑ r ∈ t, g r).coeff s = ∑ r ∈ t, (g r).coeff s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, MonoidAlgebra.coeff_add]

variable {G : Type*} [Group G] [Fintype G]

/-- Expresses `fourierTransform f ρ` via `Representation.asAlgebraHom` on the group-algebra
element $\sum_{s \in G} f(s)\,\delta_s$. -/
theorem fourierTransform_eq_asAlgebraHom_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform f ρ = ρ.asAlgebraHom (∑ s : G, MonoidAlgebra.single s (f s)) := by
  rw [fourierTransform_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsingle : MonoidAlgebra.single s (f s) = f s • MonoidAlgebra.single s (1 : ℂ) := by
    simp [MonoidAlgebra.smul_single]
  rw [hsingle, map_smul, Representation.asAlgebraHom_single_one]

/-- On the left regular representation $\mathbb{C}[G]$, `fourierTransform f` acts as left
multiplication by $\sum_{s \in G} f(s)\,\delta_s$. -/
theorem fourierTransform_leftRegular_apply (f : G → ℂ) (x : ℂ[G]) :
    fourierTransform f (Representation.leftRegular ℂ G) x =
      (∑ s : G, MonoidAlgebra.single s (f s)) * x := by
  rw [fourierTransform_eq_asAlgebraHom_sum,
    Representation.asAlgebraHom_ofMulAction_smul_eq_mul]

/-- Coefficient formula for the left-regular Fourier transform. -/
theorem coeff_fourierTransform_leftRegular (f : G → ℂ) (x : ℂ[G]) (s : G) :
    (fourierTransform f (Representation.leftRegular ℂ G) x).coeff s =
      ∑ r : G, f r * x.coeff (r⁻¹ * s) := by
  rw [fourierTransform_apply, monoidAlgebra_coeff_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [MonoidAlgebra.coeff_smul, Representation.coeff_ofMulAction]

/-- In the standard basis `MonoidAlgebra.basis G ℂ`, the matrix of
`fourierTransform f (Representation.leftRegular ℂ G)` is `(rightWalkMatrix f)ᵀ`. -/
theorem toMatrix_fourierTransform_leftRegular [DecidableEq G] (f : G → ℂ) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (fourierTransform f (Representation.leftRegular ℂ G)) = (rightWalkMatrix f)ᵀ := by
  ext s t
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, Matrix.transpose_apply,
    rightWalkMatrix_apply]
  change (fourierTransform f (Representation.leftRegular ℂ G)
    (MonoidAlgebra.single t 1)).coeff s = f (s * t⁻¹)
  rw [coeff_fourierTransform_leftRegular, Finset.sum_eq_single (s * t⁻¹)]
  · simp [MonoidAlgebra.coeff_single]
  · intro r _ hr
    have hne : r⁻¹ * s ≠ t := fun h ↦ hr (by rw [← h]; group)
    simp [MonoidAlgebra.coeff_single, hne]
  · intro hs; exact absurd (Finset.mem_univ (s * t⁻¹)) hs

/-- In the standard basis `MonoidAlgebra.basis G ℂ`, the matrix of
`fourierTransform (groupOpp f) (Representation.leftRegular ℂ G)` is `rightWalkMatrix f`. -/
theorem toMatrix_fourierTransform_groupOpp_leftRegular [DecidableEq G] (f : G → ℂ) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (fourierTransform (groupOpp f) (Representation.leftRegular ℂ G)) = rightWalkMatrix f := by
  rw [toMatrix_fourierTransform_leftRegular]
  ext s t
  simp only [Matrix.transpose_apply, rightWalkMatrix_apply, groupOpp_apply]
  rw [show (s * t⁻¹)⁻¹ = t * s⁻¹ by group]

/-- In the standard basis `MonoidAlgebra.basis G ℂ`, the matrix of
`fourierTransform f (Representation.rightRegular ℂ G)` is `leftWalkMatrix f`. -/
theorem toMatrix_fourierTransform_rightRegular [DecidableEq G] (f : G → ℂ) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (fourierTransform f (Representation.rightRegular ℂ G)) = leftWalkMatrix f := by
  ext s t
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, leftWalkMatrix_apply]
  change (fourierTransform f (Representation.rightRegular ℂ G)
    (MonoidAlgebra.single t 1)).coeff s = f (s⁻¹ * t)
  rw [fourierTransform_apply, monoidAlgebra_coeff_sum, Finset.sum_eq_single (s⁻¹ * t)]
  · simp [Representation.rightRegular_single, MonoidAlgebra.coeff_single]
  · intro r _ hr
    have hne : t * r⁻¹ ≠ s := fun h ↦ hr (by rw [← h]; group)
    simp [Representation.rightRegular_single, MonoidAlgebra.coeff_single, hne]
  · intro hs; exact absurd (Finset.mem_univ (s⁻¹ * t)) hs

/-- Characteristic polynomial equality between `fourierTransform f (Representation.leftRegular ℂ G)`
and `rightWalkMatrix f`. -/
theorem charpoly_fourierTransform_leftRegular_eq_rightWalkMatrix [DecidableEq G] (f : G → ℂ) :
    (fourierTransform f (Representation.leftRegular ℂ G)).charpoly =
      (rightWalkMatrix f).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (MonoidAlgebra.basis G ℂ),
    toMatrix_fourierTransform_leftRegular, Matrix.charpoly_transpose]

/-- Characteristic polynomial equality between
`fourierTransform f (Representation.rightRegular ℂ G)` and `leftWalkMatrix f`. -/
theorem charpoly_fourierTransform_rightRegular_eq_leftWalkMatrix [DecidableEq G] (f : G → ℂ) :
    (fourierTransform f (Representation.rightRegular ℂ G)).charpoly =
      (leftWalkMatrix f).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (MonoidAlgebra.basis G ℂ),
    toMatrix_fourierTransform_rightRegular]

end RegularFourierMatrix

/-! ### 2. Peter–Weyl / Wedderburn Fourier Algebra Isomorphism and Block Diagonalization -/

section PeterWeylAlgebra

section RegularFourierAlgHomSec
variable {G : Type*} [Group G] {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i))

/-- The Wedderburn / Peter–Weyl Fourier algebra homomorphism
$\mathbb{C}[G] \to \prod_{i \in I} \mathrm{End}_{\mathbb{C}}(V_i)$ sending $x$ to
$(\rho_i(x))_{i \in I}$. -/
noncomputable def regularFourierAlgHom :
    ℂ[G] →ₐ[ℂ] (∀ i : ι, Module.End ℂ (V i)) where
  toFun x i := (ρ i).asAlgebraHom x
  map_one' := by ext i v; simp
  map_mul' x y := by ext i v; simp
  map_zero' := by ext i v; simp
  map_add' x y := by ext i v; simp
  commutes' r := by ext i v; simp

@[simp, grind =]
theorem regularFourierAlgHom_apply (x : ℂ[G]) (i : ι) :
    regularFourierAlgHom ρ x i = (ρ i).asAlgebraHom x := (rfl)

/-- Value of `regularFourierAlgHom` on $\sum_{s \in G} f(s)\,\delta_s$. -/
theorem regularFourierAlgHom_sum_single [Fintype G] (f : G → ℂ) (i : ι) :
    regularFourierAlgHom ρ (∑ s : G, MonoidAlgebra.single s (f s)) i =
      fourierTransform f (ρ i) := by
  rw [regularFourierAlgHom_apply, fourierTransform_eq_asAlgebraHom_sum]

end RegularFourierAlgHomSec

private lemma monoidAlgebra_eq_sum_single {G : Type*} [Group G] [Fintype G] (x : ℂ[G]) :
    x = ∑ s : G, MonoidAlgebra.single s (x.coeff s) := by
  have hsum := (MonoidAlgebra.basis G ℂ).sum_repr x
  calc x = ∑ s : G, ((MonoidAlgebra.basis G ℂ).repr x s) •
        MonoidAlgebra.basis G ℂ s := hsum.symm
    _ = ∑ s : G, MonoidAlgebra.single s (x.coeff s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single]

variable {G : Type*} [Group G] {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

omit [∀ i, FiniteDimensional ℂ (V i)] in
/-- Sum-of-squares dimension identity $\sum_{i \in I} (\dim_{\mathbb{C}} V_i)^2 = |G|$ for any
complete family of pairwise inequivalent irreducible complex representations of $G$. -/
theorem sum_finrank_sq_eq_card [Fintype G] [Fintype ι] :
    ∑ i : ι, Module.finrank ℂ (V i) ^ 2 = Fintype.card G := by
  classical
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let instInv : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hGne
  have hsum := TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := G)
  rw [Nat.card_eq_fintype_card (α := G)] at hsum
  let idx := Fin (Nat.card (ConjClasses G))
  have hex : ∀ j : idx, ∃ i : ι,
      Nonempty ((TauCeti.irreducibleRepresentation ℂ (G := G) j).Equiv (ρ i)) := fun j ↦
    TauCeti.ClassFunction.exists_nonempty_equiv ρ hind hcard
      (TauCeti.irreducibleRepresentation ℂ j)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro j₁ j₂ hij
    by_contra hne
    obtain ⟨e₁⟩ := hf j₁
    obtain ⟨e₂⟩ := hf j₂
    rw [hij] at e₁
    exact (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ hne).elim (e₁.trans e₂.symm)
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  rw [← hsum]
  refine (Fintype.sum_bijective f hbij _ _ fun j ↦ ?_).symm
  obtain ⟨e⟩ := hf j
  have hrank := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun] at hrank
  rw [hrank]

private lemma regularFourierAlgHom_bijective [Finite G] [Finite ι] :
    Function.Bijective (regularFourierAlgHom ρ) := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype ι
  -- Step 1: Injectivity via group Fourier inversion on the difference `x - y`.
  have hinj : Function.Injective (regularFourierAlgHom ρ) := by
    intro x y hxy
    have hzero : regularFourierAlgHom ρ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    let f : G → ℂ := fun s ↦ (x - y).coeff s
    have hrep : x - y = ∑ s : G, MonoidAlgebra.single s (f s) :=
      monoidAlgebra_eq_sum_single (x - y)
    have hcoeff : ∀ s : G, f s = 0 := fun s ↦ by
      rw [fourier_inversion ρ hind hcard f s]
      have hft : ∀ i : ι, fourierTransform f (ρ i) = 0 := fun i ↦ by
        rw [← regularFourierAlgHom_sum_single ρ f i, ← hrep]
        exact congrFun hzero i
      simp [hft]
    have hsub : x - y = 0 := by
      apply MonoidAlgebra.coeff_injective; ext s
      exact hcoeff s
    exact sub_eq_zero.mp hsub
  -- Step 2: Surjectivity by matching `ℂ`-dimensions using `sum_finrank_sq_eq_card`.
  have hfin : Module.finrank ℂ ℂ[G] = Module.finrank ℂ (∀ i : ι, Module.End ℂ (V i)) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Module.finrank_pi_fintype]
    rw [← sum_finrank_sq_eq_card ρ hind hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_linearMap, sq]
  have hsurj : Function.Surjective (regularFourierAlgHom ρ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (regularFourierAlgHom ρ).toLinearMap) hfin).1 hinj
  exact ⟨hinj, hsurj⟩

/-- **Peter–Weyl / Wedderburn Fourier Algebra Equivalence**: for any complete family
$\{\rho_i\}_{i \in I}$ of pairwise inequivalent irreducible complex representations of $G$,
$x \mapsto (\rho_i(x))_{i \in I}$ is an isomorphism of $\mathbb{C}$-algebras
$\mathbb{C}[G] \xrightarrow{\sim} \prod_{i \in I} \mathrm{End}_{\mathbb{C}}(V_i)$. -/
noncomputable def regularFourierAlgEquiv [Finite G] [Finite ι] :
    ℂ[G] ≃ₐ[ℂ] (∀ i : ι, Module.End ℂ (V i)) :=
  AlgEquiv.ofBijective (regularFourierAlgHom ρ) (regularFourierAlgHom_bijective ρ hind hcard)

/-- Definitional formula for `Representation.regularFourierAlgEquiv`. -/
theorem regularFourierAlgEquiv_def [Finite G] [Finite ι] :
    (regularFourierAlgEquiv ρ hind hcard : ℂ[G] →ₐ[ℂ] (∀ i : ι, Module.End ℂ (V i))) =
      regularFourierAlgHom ρ :=
  AlgHom.ext fun _ ↦ rfl

@[simp, grind =]
theorem regularFourierAlgEquiv_apply [Finite G] [Finite ι] (x : ℂ[G]) (i : ι) :
    regularFourierAlgEquiv ρ hind hcard x i = (ρ i).asAlgebraHom x := (rfl)

/-- Value of `regularFourierAlgEquiv` on $\sum_{s \in G} f(s)\,\delta_s$. -/
theorem regularFourierAlgEquiv_sum_single [Fintype G] [Finite ι] (f : G → ℂ) (i : ι) :
    regularFourierAlgEquiv ρ hind hcard (∑ s : G, MonoidAlgebra.single s (f s)) i =
      fourierTransform f (ρ i) := by
  rw [regularFourierAlgEquiv_apply, ← regularFourierAlgHom_apply, regularFourierAlgHom_sum_single]

/-- Explicit Fourier-inversion formula for the inverse of `regularFourierAlgEquiv`. -/
theorem regularFourierAlgEquiv_symm_apply [Fintype G] [Fintype ι]
    (T : ∀ i : ι, Module.End ℂ (V i)) :
    (regularFourierAlgEquiv ρ hind hcard).symm T =
      ∑ s : G, MonoidAlgebra.single s ((Fintype.card G : ℂ)⁻¹ *
        ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
          LinearMap.trace ℂ (V i) (ρ i s⁻¹ ∘ₗ T i)) := by
  classical
  set x := (regularFourierAlgEquiv ρ hind hcard).symm T
  let f : G → ℂ := fun s ↦ x.coeff s
  have hx : x = ∑ s : G, MonoidAlgebra.single s (f s) := monoidAlgebra_eq_sum_single x
  have hT : ∀ i : ι, fourierTransform f (ρ i) = T i := fun i ↦ by
    rw [← regularFourierAlgEquiv_sum_single ρ hind hcard f i, ← hx]
    exact congrFun ((regularFourierAlgEquiv ρ hind hcard).apply_symm_apply T) i
  conv_lhs => rw [hx]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fourier_inversion ρ hind hcard f s]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT i]

/-- Left-regular equivariance under `regularFourierAlgEquiv`: left translation by $g \in G$
acts on each block $i$ by left composition with $\rho_i(g)$. -/
theorem regularFourierAlgEquiv_leftRegular [Finite G] [Finite ι] (g : G) (x : ℂ[G]) (i : ι) :
    regularFourierAlgEquiv ρ hind hcard (Representation.leftRegular ℂ G g x) i =
      ρ i g ∘ₗ regularFourierAlgEquiv ρ hind hcard x i := by
  have hmul : Representation.leftRegular ℂ G g x = MonoidAlgebra.single g (1 : ℂ) * x := by
    rw [← Representation.asAlgebraHom_ofMulAction_smul_eq_mul (MonoidAlgebra.single g (1 : ℂ)) x,
      Representation.asAlgebraHom_single_one]
  rw [regularFourierAlgEquiv_apply, hmul, map_mul, Representation.asAlgebraHom_single_one,
    regularFourierAlgEquiv_apply]
  rfl

/-- Diagonalization of the left-regular Fourier transform under `regularFourierAlgEquiv`. -/
theorem regularFourierAlgEquiv_fourierTransform_leftRegular [Fintype G] [Finite ι]
    (f : G → ℂ) (x : ℂ[G]) (i : ι) :
    regularFourierAlgEquiv ρ hind hcard
      (fourierTransform f (Representation.leftRegular ℂ G) x) i =
      fourierTransform f (ρ i) ∘ₗ regularFourierAlgEquiv ρ hind hcard x i := by
  rw [fourierTransform_leftRegular_apply, regularFourierAlgEquiv_apply, map_mul,
    ← regularFourierAlgHom_apply, regularFourierAlgHom_sum_single, regularFourierAlgEquiv_apply]
  rfl

private noncomputable def endEquivFun {κ V : Type*} [Finite κ] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis κ ℂ V) : Module.End ℂ V ≃ₗ[ℂ] (κ → V) :=
  let instκ : Fintype κ := Fintype.ofFinite κ
  { toFun T j := T (b j)
    invFun v := b.constr ℂ v
    left_inv T := b.ext fun j ↦ by simp only [Module.Basis.constr_basis]
    right_inv v := funext fun j ↦ by simp only [Module.Basis.constr_basis]
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private def piCurryLinearEquiv {ι : Type*} {κ : ι → Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :
    (∀ i : ι, κ i → V i) ≃ₗ[ℂ] (∀ p : (Σ i : ι, κ i), V p.1) where
  toFun f p := f p.1 p.2
  invFun g i j := g ⟨i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplicity-expanded Peter–Weyl linear equivalence
$\mathbb{C}[G] \xrightarrow{\sim} \prod_{(i, a)} V_i$ induced by bases $b_i$ of $V_i$. -/
noncomputable def peterWeylLinearEquiv [Finite G] [Finite ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (V i)) :
    ℂ[G] ≃ₗ[ℂ] (∀ p : (Σ i : ι, κ i), V p.1) :=
  ((regularFourierAlgEquiv ρ hind hcard).toLinearEquiv.trans
    (LinearEquiv.piCongrRight fun i ↦ endEquivFun (b i))).trans piCurryLinearEquiv

/-- Action of `Representation.leftRegular ℂ G g` under `peterWeylLinearEquiv`. -/
theorem peterWeylLinearEquiv_leftRegular [Finite G] [Finite ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (V i)) (g : G) (x : ℂ[G]) (p : Σ i : ι, κ i) :
    peterWeylLinearEquiv ρ hind hcard b (Representation.leftRegular ℂ G g x) p =
      ρ p.1 g (peterWeylLinearEquiv ρ hind hcard b x p) := by
  change (regularFourierAlgEquiv ρ hind hcard (Representation.leftRegular ℂ G g x) p.1)
    (b p.1 p.2) = ρ p.1 g ((regularFourierAlgEquiv ρ hind hcard x p.1) (b p.1 p.2))
  rw [regularFourierAlgEquiv_leftRegular]
  rfl

/-- Representation equivalence between `Representation.leftRegular ℂ G` and the direct product
$\bigoplus_{i \in I} \rho_i^{\oplus d_i}$. -/
noncomputable def equivLeftRegularPi [Finite G] [Finite ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (V i)) :
    (Representation.leftRegular ℂ G).Equiv
      { toFun g := LinearMap.pi fun (p : Σ i : ι, κ i) ↦ (ρ p.1 g).comp (LinearMap.proj p)
        map_one' := by ext x p; simp
        map_mul' g h := by ext x p; simp } :=
  Representation.Equiv.mk (peterWeylLinearEquiv ρ hind hcard b) fun g ↦
    LinearMap.ext fun x ↦ funext fun p ↦ peterWeylLinearEquiv_leftRegular ρ hind hcard b g x p

/-- Under `peterWeylLinearEquiv`, `fourierTransform f (Representation.leftRegular ℂ G)` acts
blockwise on each copy $p = (i, a)$ by `fourierTransform f (ρ i)`. -/
theorem peterWeylLinearEquiv_fourierTransform_leftRegular [Fintype G] [Finite ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (V i)) (f : G → ℂ) (x : ℂ[G]) (p : Σ i : ι, κ i) :
    peterWeylLinearEquiv ρ hind hcard b
      (fourierTransform f (Representation.leftRegular ℂ G) x) p =
      fourierTransform f (ρ p.1) (peterWeylLinearEquiv ρ hind hcard b x p) := by
  change (regularFourierAlgEquiv ρ hind hcard
    (fourierTransform f (Representation.leftRegular ℂ G) x) p.1) (b p.1 p.2) =
    fourierTransform f (ρ p.1) ((regularFourierAlgEquiv ρ hind hcard x p.1) (b p.1 p.2))
  rw [regularFourierAlgEquiv_fourierTransform_leftRegular]
  rfl

/-- Matrix of the conjugated regular Fourier operator `(peterWeylLinearEquiv ...).conj (...)` in
the product basis `Pi.basis` is the block-diagonal matrix with $d_i$ copies of
$\widehat{f}(\rho_i)$. -/
theorem toMatrix_conj_peterWeylLinearEquiv_fourierTransform [Fintype G] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (V i)) (f : G → ℂ) :
    LinearMap.toMatrix (Pi.basis fun p : (Σ i : ι, κ i) ↦ b p.1)
      (Pi.basis fun p : (Σ i : ι, κ i) ↦ b p.1)
      ((peterWeylLinearEquiv ρ hind hcard b).conj
        (fourierTransform f (Representation.leftRegular ℂ G))) =
      Matrix.blockDiagonal' (fun p : (Σ i : ι, κ i) ↦
        LinearMap.toMatrix (b p.1) (b p.1) (fourierTransform f (ρ p.1))) := by
  ext pa qc
  rcases pa with ⟨p, a⟩
  rcases qc with ⟨q, c⟩
  rw [LinearMap.toMatrix_apply, Pi.basis_apply, LinearEquiv.conj_apply]
  change ((Pi.basis fun p ↦ b p.1).repr ((peterWeylLinearEquiv ρ hind hcard b)
      (fourierTransform f (Representation.leftRegular ℂ G)
        ((peterWeylLinearEquiv ρ hind hcard b).symm (Pi.single q (b q.1 c)))))) ⟨p, a⟩ =
    Matrix.blockDiagonal' (fun p ↦ LinearMap.toMatrix (b p.1) (b p.1)
      (fourierTransform f (ρ p.1))) ⟨p, a⟩ ⟨q, c⟩
  have hact : (peterWeylLinearEquiv ρ hind hcard b)
      (fourierTransform f (Representation.leftRegular ℂ G)
        ((peterWeylLinearEquiv ρ hind hcard b).symm (Pi.single q (b q.1 c)))) =
      Pi.single q (fourierTransform f (ρ q.1) (b q.1 c)) := by
    ext r
    rw [peterWeylLinearEquiv_fourierTransform_leftRegular]
    simp only [LinearEquiv.apply_symm_apply]
    by_cases hrq : r = q
    · subst hrq; simp
    · simp [Pi.single_eq_of_ne hrq]
  rw [hact, Pi.basis_repr, Matrix.blockDiagonal'_apply]
  by_cases hpq : p = q
  · subst hpq; simp [LinearMap.toMatrix_apply]
  · simp [hpq]

/-- **Algebraic Peter–Weyl block diagonalization** of `(rightWalkMatrix f)ᵀ` over arbitrary bases
$b_i$ of $V_i$: the invertible change-of-basis matrix $P$ and its inverse $Q$ satisfy
$Q (P_f)^T P = \bigoplus_{i \in I} I_{d_i} \otimes \widehat{f}(\rho_i)$. -/
theorem basis_toMatrix_mul_rightWalkMatrix_transpose_mul [Fintype G] [Fintype ι]
    [DecidableEq G] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (V i)) (f : G → ℂ) :
    let bReg := MonoidAlgebra.basis G ℂ
    let bPW := (Pi.basis fun p : (Σ i : ι, κ i) ↦ b p.1).map
      (peterWeylLinearEquiv ρ hind hcard b).symm
    let P := bReg.toMatrix bPW
    let Q := bPW.toMatrix bReg
    P * Q = 1 ∧ Q * P = 1 ∧
      Q * (rightWalkMatrix f)ᵀ * P =
        Matrix.blockDiagonal' (fun p : (Σ i : ι, κ i) ↦
          LinearMap.toMatrix (b p.1) (b p.1) (fourierTransform f (ρ p.1))) := by
  intro bReg bPW P Q
  refine ⟨Module.Basis.toMatrix_mul_toMatrix_flip bReg bPW,
    Module.Basis.toMatrix_mul_toMatrix_flip bPW bReg, ?_⟩
  rw [← toMatrix_fourierTransform_leftRegular f,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bPW bReg bPW bReg]
  have heq : LinearMap.toMatrix bPW bPW (fourierTransform f (Representation.leftRegular ℂ G)) =
      LinearMap.toMatrix (Pi.basis fun p : (Σ i : ι, κ i) ↦ b p.1)
        (Pi.basis fun p : (Σ i : ι, κ i) ↦ b p.1)
        ((peterWeylLinearEquiv ρ hind hcard b).conj
          (fourierTransform f (Representation.leftRegular ℂ G))) := by
    ext ⟨p, a⟩ ⟨q, c⟩
    simp [bPW, LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
  rw [heq, toMatrix_conj_peterWeylLinearEquiv_fourierTransform]

end PeterWeylAlgebra

/-! ### 3. Unitary Peter–Weyl Block Diagonalization -/

section PeterWeylUnitary

private lemma toMatrix_rep_inv_eq_star {G V κ : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype κ] [DecidableEq κ] (σ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪σ g u, σ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (b : OrthonormalBasis κ ℂ V) (s : G) (c d : κ) :
    LinearMap.toMatrix b.toBasis b.toBasis (σ s⁻¹) d c =
      star (LinearMap.toMatrix b.toBasis b.toBasis (σ s) c d) := by
  have h1 : LinearMap.toMatrix b.toBasis b.toBasis (σ s⁻¹) d c = ⟪b d, σ s⁻¹ (b c)⟫_ℂ := by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have h2 : LinearMap.toMatrix b.toBasis b.toBasis (σ s) c d = ⟪b c, σ s (b d)⟫_ℂ := by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hadj : ⟪b d, σ s⁻¹ (b c)⟫_ℂ = ⟪σ s (b d), b c⟫_ℂ := by
    have h := hunit s (σ s⁻¹ (b c)) (b d)
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
    calc ⟪b d, σ s⁻¹ (b c)⟫_ℂ
        = starRingEnd ℂ ⟪σ s⁻¹ (b c), b d⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪b c, σ s (b d)⟫_ℂ := by rw [h]
      _ = ⟪σ s (b d), b c⟫_ℂ := inner_conj_symm _ _
  rw [h1, h2, hadj, ← inner_conj_symm, RCLike.star_def]

section PeterWeylMatrixDef

variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i))
  {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (b : ∀ i, OrthonormalBasis (κ i) ℂ (V i))

/-- Unitary Peter–Weyl matrix $U$ indexing normalized matrix coefficients
$U_{s, \langle\langle i, a\rangle, c\rangle} = \sqrt{d_i / |G|}\,(\rho_i(s^{-1}))_{a, c}$
that conjugates `(rightWalkMatrix f)ᵀ` into block-diagonal form. -/
noncomputable def peterWeylLeftMatrix :
    Matrix G (Σ p : (Σ i : ι, κ i), κ p.1) ℂ :=
  Matrix.of fun s q ↦
    ((Real.sqrt (Module.finrank ℂ (V q.1.1)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
      LinearMap.toMatrix (b q.1.1).toBasis (b q.1.1).toBasis (ρ q.1.1 s⁻¹) q.1.2 q.2

/-- Definitional formula for `Representation.peterWeylLeftMatrix`. -/
theorem peterWeylLeftMatrix_def :
    peterWeylLeftMatrix ρ b = Matrix.of fun s q ↦
      ((Real.sqrt (Module.finrank ℂ (V q.1.1)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
        LinearMap.toMatrix (b q.1.1).toBasis (b q.1.1).toBasis (ρ q.1.1 s⁻¹) q.1.2 q.2 := (rfl)

@[simp, grind =]
theorem peterWeylLeftMatrix_apply (s : G) (q : Σ p : (Σ i : ι, κ i), κ p.1) :
    peterWeylLeftMatrix ρ b s q =
      ((Real.sqrt (Module.finrank ℂ (V q.1.1)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
        LinearMap.toMatrix (b q.1.1).toBasis (b q.1.1).toBasis (ρ q.1.1 s⁻¹) q.1.2 q.2 := (rfl)

/-- Unitary Peter–Weyl matrix $V$ indexing normalized matrix coefficients
$V_{s, \langle\langle i, a\rangle, c\rangle} = \sqrt{d_i / |G|}\,(\rho_i(s))_{c, a}$
that conjugates `rightWalkMatrix f` directly into transposed block-diagonal form. -/
noncomputable def peterWeylRightMatrix :
    Matrix G (Σ p : (Σ i : ι, κ i), κ p.1) ℂ :=
  Matrix.of fun s q ↦
    ((Real.sqrt (Module.finrank ℂ (V q.1.1)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
      LinearMap.toMatrix (b q.1.1).toBasis (b q.1.1).toBasis (ρ q.1.1 s) q.2 q.1.2

/-- Definitional formula for `Representation.peterWeylRightMatrix`. -/
theorem peterWeylRightMatrix_def :
    peterWeylRightMatrix ρ b = Matrix.of fun s q ↦
      ((Real.sqrt (Module.finrank ℂ (V q.1.1)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
        LinearMap.toMatrix (b q.1.1).toBasis (b q.1.1).toBasis (ρ q.1.1 s) q.2 q.1.2 := (rfl)

@[simp, grind =]
theorem peterWeylRightMatrix_apply (s : G) (q : Σ p : (Σ i : ι, κ i), κ p.1) :
    peterWeylRightMatrix ρ b s q =
      ((Real.sqrt (Module.finrank ℂ (V q.1.1)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
        LinearMap.toMatrix (b q.1.1).toBasis (b q.1.1).toBasis (ρ q.1.1 s) q.2 q.1.2 := (rfl)

/-- For unitary representations with orthonormal bases, `peterWeylRightMatrix` is entrywise complex
conjugate to `peterWeylLeftMatrix`. -/
theorem peterWeylRightMatrix_eq_map_star
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    peterWeylRightMatrix ρ b = (peterWeylLeftMatrix ρ b).map star := by
  ext s p
  rcases p with ⟨⟨i, a⟩, c⟩
  simp only [peterWeylRightMatrix_apply, Matrix.map_apply, peterWeylLeftMatrix_apply, star_mul']
  rw [RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def,
    toMatrix_rep_inv_eq_star (ρ i) (hunit i) (b i) s c a, star_star, mul_comm]

end PeterWeylMatrixDef

private lemma matrix_map_star_conjTranspose {α β : Type*} (A : Matrix α β ℂ) :
    (A.map star)ᴴ = Aᴴ.map (starRingEnd ℂ) := by
  ext i j; simp [RCLike.star_def]

private lemma matrix_map_star_eq_starRingEnd {α β : Type*} (A : Matrix α β ℂ) :
    A.map star = A.map (starRingEnd ℂ) := by
  ext i j; simp [RCLike.star_def]

variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i))
  {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (b : ∀ i, OrthonormalBasis (κ i) ℂ (V i))
  [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

omit [Fintype ι] hcard in
/-- Column orthonormality $U^\dagger U = I$ of `peterWeylLeftMatrix`. -/
theorem peterWeylLeftMatrix_conjTranspose_mul_self
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    (peterWeylLeftMatrix ρ b)ᴴ * peterWeylLeftMatrix ρ b = 1 := by
  classical
  ext p q
  rcases p with ⟨⟨i, a⟩, c⟩
  rcases q with ⟨⟨j, a'⟩, c'⟩
  dsimp only at a c a' c'
  rw [Matrix.mul_apply, Matrix.one_apply]
  -- Step 1: Express entries of `Uᴴ` via unitarity and pull out scalar normalization factors.
  have hstar : ∀ s : G, ∀ k : ι, ∀ x y : κ k,
      LinearMap.toMatrix (b k).toBasis (b k).toBasis (ρ k s⁻¹) x y =
        star (LinearMap.toMatrix (b k).toBasis (b k).toBasis (ρ k s) y x) := fun s k x y ↦
    toMatrix_rep_inv_eq_star (ρ k) (hunit k) (b k) s y x
  simp only [Matrix.conjTranspose_apply, peterWeylLeftMatrix_apply, hstar, RCLike.star_def,
    map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  have hfact : ∑ s : G,
      (↑(√↑(Module.finrank ℂ (V i)) / √↑(Fintype.card G)) *
          LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) c a) *
        (↑(√↑(Module.finrank ℂ (V j)) / √↑(Fintype.card G)) *
          (starRingEnd ℂ) (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) c' a')) =
      ((Real.sqrt (Module.finrank ℂ (V i)) * Real.sqrt (Module.finrank ℂ (V j)) /
          Fintype.card G : ℝ) : ℂ) *
        ∑ s : G, LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) c a *
          star (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) c' a') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hG0 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
    have hsq : Real.sqrt (Fintype.card G) * Real.sqrt (Fintype.card G) = Fintype.card G :=
      Real.mul_self_sqrt hG0
    have hr : (Real.sqrt (Module.finrank ℂ (V i)) / Real.sqrt (Fintype.card G)) *
        (Real.sqrt (Module.finrank ℂ (V j)) / Real.sqrt (Fintype.card G)) =
        Real.sqrt (Module.finrank ℂ (V i)) * Real.sqrt (Module.finrank ℂ (V j)) /
          Fintype.card G := by
      rw [div_mul_div_comm, hsq]
    rw [← RCLike.star_def]
    calc (↑(√↑(Module.finrank ℂ (V i)) / √↑(Fintype.card G)) *
            LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) c a) *
          (↑(√↑(Module.finrank ℂ (V j)) / √↑(Fintype.card G)) *
            star (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) c' a'))
        = (↑(√↑(Module.finrank ℂ (V i)) / √↑(Fintype.card G)) *
              ↑(√↑(Module.finrank ℂ (V j)) / √↑(Fintype.card G))) *
            (LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) c a *
              star (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) c' a')) := by ring
      _ = ↑(√↑(Module.finrank ℂ (V i)) * √↑(Module.finrank ℂ (V j)) / ↑(Fintype.card G)) *
            (LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) c a *
              star (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) c' a')) := by
          rw [← Complex.ofReal_mul, hr]
  rw [hfact]
  -- Step 2: Apply unitary Schur matrix-entry orthogonality and match Kronecker deltas.
  have horth := schur_orthogonality_matrix_entry_unitary ρ hind hunit b c a c' a'
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_eq : ∑ s : G, LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) c a *
        star (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) c' a') =
      (Fintype.card G : ℂ) * (if h : i = j then
        if h ▸ c = c' ∧ h ▸ a = a' then (Module.finrank ℂ (V i) : ℂ)⁻¹ else 0 else 0) :=
    (inv_mul_eq_iff_eq_mul₀ hGne).mp horth
  rw [hsum_eq]
  by_cases hij : i = j
  · subst hij
    have hdi : (0 : ℝ) ≤ Module.finrank ℂ (V i) := Nat.cast_nonneg _
    have hdsq : Real.sqrt (Module.finrank ℂ (V i)) * Real.sqrt (Module.finrank ℂ (V i)) =
        Module.finrank ℂ (V i) := Real.mul_self_sqrt hdi
    have hdim_pos : 0 < Module.finrank ℂ (V i) :=
      Representation.IsIrreducible.finrank_pos (inferInstance : (ρ i).IsIrreducible)
    have hdim_ne : (Module.finrank ℂ (V i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdim_pos.ne'
    have hnum_eq : ((Real.sqrt (Module.finrank ℂ (V i)) * Real.sqrt (Module.finrank ℂ (V i)) /
          Fintype.card G : ℝ) : ℂ) =
        (Module.finrank ℂ (V i) : ℂ) / (Fintype.card G : ℂ) := by
      rw [hdsq, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [hnum_eq]
    simp only [↓reduceDIte]
    by_cases hca : a = a' ∧ c = c'
    · rcases hca with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      field_simp [hGne, hdim_ne]
    · have hca' : ¬(c = c' ∧ a = a') := fun ⟨h1, h2⟩ ↦ hca ⟨h2, h1⟩
      have hneq : (⟨⟨i, a⟩, c⟩ : Σ p : (Σ k : ι, κ k), κ p.1) ≠ ⟨⟨i, a'⟩, c'⟩ := by
        intro h; cases h; exact hca ⟨rfl, rfl⟩
      simp [hca', hneq]
  · have hneq : (⟨⟨i, a⟩, c⟩ : Σ p : (Σ k : ι, κ k), κ p.1) ≠ ⟨⟨j, a'⟩, c'⟩ := fun h ↦
      hij (congrArg (fun x ↦ x.1.1) h)
    simp [hij, hneq]

include b in
omit [∀ i, FiniteDimensional ℂ (V i)] [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
private lemma card_sigma_sigma_eq_card :
    Fintype.card (Σ p : (Σ i : ι, κ i), κ p.1) = Fintype.card G := by
  simp only [Fintype.card_sigma, Fintype.sum_sigma]
  rw [← sum_finrank_sq_eq_card ρ hind hcard]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_eq_card_basis (b i).toBasis]
  refine (Finset.sum_const_nat (m := Fintype.card (κ i)) fun _ _ ↦ rfl).trans ?_
  rw [Finset.card_univ, sq]

omit [DecidableEq ι] in
/-- Row orthogonality $U U^\dagger = I$ of `peterWeylLeftMatrix`. -/
theorem peterWeylLeftMatrix_mul_conjTranspose [DecidableEq G]
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    peterWeylLeftMatrix ρ b * (peterWeylLeftMatrix ρ b)ᴴ = 1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ
    (card_sigma_sigma_eq_card ρ b hind hcard).symm).mpr
    (peterWeylLeftMatrix_conjTranspose_mul_self ρ b hind hunit)

omit [Fintype ι] hcard in
/-- Column orthonormality $V^\dagger V = I$ of `peterWeylRightMatrix`. -/
theorem peterWeylRightMatrix_conjTranspose_mul_self
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    (peterWeylRightMatrix ρ b)ᴴ * peterWeylRightMatrix ρ b = 1 := by
  rw [peterWeylRightMatrix_eq_map_star ρ b hunit, matrix_map_star_conjTranspose,
    matrix_map_star_eq_starRingEnd, ← Matrix.map_mul,
    peterWeylLeftMatrix_conjTranspose_mul_self ρ b hind hunit]
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- Row orthogonality $V V^\dagger = I$ of `peterWeylRightMatrix`. -/
theorem peterWeylRightMatrix_mul_conjTranspose [DecidableEq G]
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    peterWeylRightMatrix ρ b * (peterWeylRightMatrix ρ b)ᴴ = 1 := by
  classical
  rw [peterWeylRightMatrix_eq_map_star ρ b hunit, matrix_map_star_conjTranspose,
    matrix_map_star_eq_starRingEnd, ← Matrix.map_mul,
    peterWeylLeftMatrix_mul_conjTranspose ρ b hind hcard hunit]
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] hcard in
/-- **Unitary Peter–Weyl block diagonalization of `(rightWalkMatrix f)ᵀ`** (the matrix of
`fourierTransform f (Representation.leftRegular ℂ G)`):
$U^\dagger (P_f)^T U = \bigoplus_{i \in I} I_{d_i} \otimes \widehat{f}(\rho_i)$. -/
theorem peterWeylLeftMatrix_blockDiagonalize [Finite ι]
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    (peterWeylLeftMatrix ρ b)ᴴ * (rightWalkMatrix f)ᵀ * peterWeylLeftMatrix ρ b =
      Matrix.blockDiagonal' (fun p : (Σ i : ι, κ i) ↦
        LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis (fourierTransform f (ρ p.1))) := by
  cases nonempty_fintype ι
  let B : ∀ p : (Σ i : ι, κ i), Matrix (κ p.1) (κ p.1) ℂ := fun p ↦
    LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis (fourierTransform f (ρ p.1))
  -- Step 1: Establish the intertwining identity `(P_f)ᵀ * U = U * B` entrywise.
  have hmul : (rightWalkMatrix f)ᵀ * peterWeylLeftMatrix ρ b =
      peterWeylLeftMatrix ρ b * Matrix.blockDiagonal' B := by
    ext s ⟨⟨i, a⟩, c⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, rightWalkMatrix_apply, peterWeylLeftMatrix_apply]
    let c₀ : ℂ := ((Real.sqrt (Module.finrank ℂ (V i)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ)
    have hlhs : ∑ t : G, f (s * t⁻¹) *
          (c₀ * LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i t⁻¹) a c) =
        ∑ e : κ i, (c₀ * LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s⁻¹) a e) *
          B ⟨i, a⟩ e c := by
      have hreidx : ∑ t : G, f (s * t⁻¹) *
            (c₀ * LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i t⁻¹) a c) =
          c₀ * ∑ r : G, f r *
            LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i (s⁻¹ * r)) a c := by
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv ((_root_.Equiv.inv G).trans (_root_.Equiv.mulRight s)) _ _
          fun r ↦ ?_).symm
        simp only [_root_.Equiv.trans_apply, _root_.Equiv.inv_apply, _root_.Equiv.coe_mulRight]
        rw [show s * (r⁻¹ * s)⁻¹ = r by group, show (r⁻¹ * s)⁻¹ = s⁻¹ * r by group, mul_left_comm]
      rw [hreidx]
      have hprod : ∑ r : G, f r *
            LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i (s⁻¹ * r)) a c =
          ∑ r : G, f r * ∑ e : κ i,
            LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s⁻¹) a e *
              LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i r) e c := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix_comp _ (b i).toBasis,
          Matrix.mul_apply]
      rw [hprod]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hft : B ⟨i, a⟩ e c = ∑ r : G, f r *
          LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i r) e c := by
        simp only [B, fourierTransform_def, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
      rw [hft, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hrhs : ∑ q : (Σ p : (Σ j : ι, κ j), κ p.1),
          peterWeylLeftMatrix ρ b s q * Matrix.blockDiagonal' B q ⟨⟨i, a⟩, c⟩ =
        ∑ e : κ i, (c₀ * LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s⁻¹) a e) *
          B ⟨i, a⟩ e c := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨i, a⟩ : Σ j : ι, κ j)]
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [c₀, Matrix.blockDiagonal'_apply]
      · intro p _ hp
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        simp [Matrix.blockDiagonal'_apply, hp]
      · intro hp; exact absurd (Finset.mem_univ (⟨i, a⟩ : Σ j : ι, κ j)) hp
    exact hlhs.trans hrhs.symm
  -- Step 2: Multiply on the left by `Uᴴ` and cancel via `Uᴴ * U = 1`.
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc,
    peterWeylLeftMatrix_conjTranspose_mul_self ρ b hind hunit, Matrix.one_mul]

omit [Fintype ι] hcard in
/-- **Unitary Peter–Weyl block diagonalization of `rightWalkMatrix f`**:
$V^\dagger P_f V = \bigoplus_{i \in I} I_{d_i} \otimes \widehat{f}(\rho_i)^T$. -/
theorem peterWeylRightMatrix_blockDiagonalize [Finite ι]
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    (peterWeylRightMatrix ρ b)ᴴ * rightWalkMatrix f * peterWeylRightMatrix ρ b =
      Matrix.blockDiagonal' (fun p : (Σ i : ι, κ i) ↦
        (LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis (fourierTransform f (ρ p.1)))ᵀ) := by
  have hT := congrArg Matrix.transpose (peterWeylLeftMatrix_blockDiagonalize ρ b hind hunit f)
  have hlhs : ((peterWeylLeftMatrix ρ b)ᴴ * (rightWalkMatrix f)ᵀ *
        peterWeylLeftMatrix ρ b)ᵀ =
      (peterWeylRightMatrix ρ b)ᴴ * rightWalkMatrix f * peterWeylRightMatrix ρ b := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h1 : (peterWeylLeftMatrix ρ b)ᵀ = (peterWeylRightMatrix ρ b)ᴴ := by
      rw [peterWeylRightMatrix_eq_map_star ρ b hunit]
      ext q s; simp
    have h2 : ((peterWeylLeftMatrix ρ b)ᴴ)ᵀ = peterWeylRightMatrix ρ b := by
      rw [peterWeylRightMatrix_eq_map_star ρ b hunit]
      ext s q; simp
    rw [h1, h2]
  have hrhs : (Matrix.blockDiagonal' (fun p : (Σ i : ι, κ i) ↦
        LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis (fourierTransform f (ρ p.1))))ᵀ =
      Matrix.blockDiagonal' (fun p : (Σ i : ι, κ i) ↦
        (LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis (fourierTransform f (ρ p.1)))ᵀ) := by
    ext ⟨p, a⟩ ⟨q, c⟩
    by_cases hpq : p = q
    · subst hpq; simp [Matrix.blockDiagonal'_apply]
    · simp [Matrix.blockDiagonal'_apply, hpq, Ne.symm hpq]
  exact hlhs.symm.trans (hT.trans hrhs)

omit [DecidableEq ι] in
/-- **Unitary Peter–Weyl Hilbert-space isometry**
$L^2(\bigoplus_i \mathbb{C}^{d_i \times d_i}) \xrightarrow{\sim} L^2(G)$
whose inverse conjugates `(rightWalkMatrix f)ᵀ` into block-diagonal form. -/
noncomputable def peterWeylLeftIsometry
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    EuclideanSpace ℂ (Σ p : (Σ i : ι, κ i), κ p.1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
  let instG : DecidableEq G := Classical.decEq G
  let instI : DecidableEq ι := Classical.decEq ι
  let U := peterWeylLeftMatrix ρ b
  { toLinearEquiv :=
      { toFun := U.toEuclideanLin
        invFun := Uᴴ.toEuclideanLin
        left_inv x := by
          apply (WithLp.equiv 2 _).injective
          change Uᴴ *ᵥ (U *ᵥ x.ofLp) = x.ofLp
          rw [Matrix.mulVec_mulVec, peterWeylLeftMatrix_conjTranspose_mul_self ρ b hind hunit,
            Matrix.one_mulVec]
        right_inv y := by
          apply (WithLp.equiv 2 _).injective
          change U *ᵥ (Uᴴ *ᵥ y.ofLp) = y.ofLp
          rw [Matrix.mulVec_mulVec, peterWeylLeftMatrix_mul_conjTranspose ρ b hind hcard hunit,
            Matrix.one_mulVec]
        map_add' := U.toEuclideanLin.map_add
        map_smul' := U.toEuclideanLin.map_smul }
    norm_map' x := by
      -- Step 1: Verify inner-product preservation via `Uᴴ * U = 1`.
      have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct]
        calc ∑ s : G, (∑ q, U s q * x q) * star (∑ q', U s q' * x q')
            = ∑ s : G, ∑ q, ∑ q', (U s q * x q) * (star (U s q') * star (x q')) := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          _ = ∑ q, ∑ q', (∑ s : G, star (U s q') * U s q) * (x q * star (x q')) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q' _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ ↦ by ring
          _ = ∑ q, ∑ q', ((Uᴴ * U) q' q) * (x q * star (x q')) := by
                refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
                simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          _ = ∑ q, x q * star (x q) := by
                rw [peterWeylLeftMatrix_conjTranspose_mul_self ρ b hind hunit]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                rw [Finset.sum_eq_single q]
                · simp
                · intro q' _ hne; simp [hne]
                · intro hq; exact absurd (Finset.mem_univ q) hq
      -- Step 2: Deduce `‖U x‖ = ‖x‖` from `‖·‖² = re ⟪·, ·⟫`.
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ,
        @norm_sq_eq_re_inner ℂ]
      change RCLike.re ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = RCLike.re ⟪x, x⟫_ℂ
      rw [hinner] }

/-- Conjugating `(rightWalkMatrix f)ᵀ` by `peterWeylLeftIsometry` yields the block-diagonal
Fourier operator on `EuclideanSpace`. -/
theorem peterWeylLeftIsometry_symm_toEuclideanLin [DecidableEq G]
    (hunit : ∀ i g (u v : V i), ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ)
    (x : EuclideanSpace ℂ (Σ p : (Σ i : ι, κ i), κ p.1)) :
    (peterWeylLeftIsometry ρ b hind hcard hunit).symm
      (((rightWalkMatrix f)ᵀ).toEuclideanLin (peterWeylLeftIsometry ρ b hind hcard hunit x)) =
      (Matrix.blockDiagonal' (fun p : (Σ i : ι, κ i) ↦
        LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis
          (fourierTransform f (ρ p.1)))).toEuclideanLin x := by
  apply (WithLp.equiv 2 _).injective
  change (peterWeylLeftMatrix ρ b)ᴴ *ᵥ
    ((rightWalkMatrix f)ᵀ *ᵥ (peterWeylLeftMatrix ρ b *ᵥ x.ofLp)) = _
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    peterWeylLeftMatrix_blockDiagonalize ρ b hind hunit f]
  simp [Matrix.toLpLin_apply]

end PeterWeylUnitary

end Representation

end
