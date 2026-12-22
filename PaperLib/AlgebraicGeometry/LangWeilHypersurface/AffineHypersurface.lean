module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Affine Hypersurface Schemes, Point Counts, Cafure--Matera Error, and Hyperplanes

Foundational scheme-theoretic and point-counting API for affine hypersurfaces cut out by
$f \in R[X_\sigma]$:

1. **Rational zero finsets, counts, and invariance** (`MvPolynomial`):
   `affineHypersurfaceZeroFinset`, `affineHypersurfaceCard`, invariance under variable permutations,
   ring isomorphisms, invertible `MvPolynomial.linearSubst`, nonzero scalars, and negation, plus
   plane curve witnesses.
2. **Affine hypersurface schemes** (`AlgebraicGeometry.affineHypersurface`):
   $V(f) = \mathrm{Spec}(R[X_\sigma] / (f)) \hookrightarrow \mathbb{A}^\sigma_R$, closed immersion,
   finiteness properties, functor of points, rational point count bridge, variety criterion, and
   plane variety witnesses.
3. **Cafure--Matera error function** (`MvPolynomial.cafureMateraError`):
   $(\delta - 1)(\delta - 2) q^{d - 3/2} + 5 \delta^{13/3} q^{d - 2}$ via `Real.rpow` with
   specializations, positivity, monotonicity, and Lang--Weil majorant.
4. **Exact affine hyperplane counts** (`MvPolynomial`): affine-linear expansion, coordinate
   projection bijection, and exact count $|V(f)(F)| = |F|^{|\sigma| - 1}$ for $\deg(f) = 1$.

## Main declarations

* `MvPolynomial.affineHypersurfaceZeroFinset`, `MvPolynomial.affineHypersurfaceCard`,
  `MvPolynomial.affineHypersurfaceCard_rename_equiv`,
  `MvPolynomial.affineHypersurfaceCard_map_ringEquiv`,
  `MvPolynomial.affineHypersurfaceCard_linearSubst_units`,
  `MvPolynomial.affineHypersurfaceCard_linearSubst_of_isUnit_det`,
  `MvPolynomial.affineHypersurfaceCard_smul_of_ne_zero`.
* `AlgebraicGeometry.affineHypersurface`, `AlgebraicGeometry.affineHypersurface.overSpec`,
  `AlgebraicGeometry.affineHypersurface.closedImmersion`,
  `AlgebraicGeometry.affineHypersurface.valuedPointEquiv`,
  `AlgebraicGeometry.affineHypersurface.rationalPointEquiv`,
  `AlgebraicGeometry.affineHypersurface.numberOfRationalPoints_eq_affineHypersurfaceCard`,
  `AlgebraicGeometry.affineHypersurface.isGeometricallyIntegralVarietyOver_iff`.
* `MvPolynomial.cafureMateraError`, `MvPolynomial.cafureMateraError_of_two_le`,
  `MvPolynomial.cafureMateraError_nonneg`, `MvPolynomial.cafureMateraError_pos`,
  `MvPolynomial.cafureMateraError_mono_right`, `MvPolynomial.cafureMateraError_le_mul_rpow`.
* `MvPolynomial.eq_C_add_sum_C_mul_X_of_totalDegree_le_one`,
  `MvPolynomial.affineHyperplaneZeroEquiv`,
  `MvPolynomial.affineHypersurfaceCard_of_totalDegree_eq_one`.
-/

@[expose] public section

universe u

section AffineHypersurfaceCounts

open Matrix

namespace MvPolynomial

/-! ### Rational zero finset, point count, and symmetry invariance -/

section ZeroFinsetAndCard
variable (F : Type*) [CommSemiring F] [Fintype F]

/-- Finite rational zero set $\{x \in F^\sigma \mid f(x) = 0\}$ of $f \in F[X_\sigma]$. -/
noncomputable def affineHypersurfaceZeroFinset [DecidableEq F] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ F) : Finset (σ → F) :=
  let _ : DecidableEq σ := Classical.decEq σ
  Finset.univ.filter (fun x ↦ eval x f = 0)

/-- Cardinality of the rational zero locus $\{x \in F^\sigma \mid f(x) = 0\}$ of
$f \in F[X_\sigma]$. -/
noncomputable def affineHypersurfaceCard {σ : Type*} [Fintype σ] (f : MvPolynomial σ F) : ℕ :=
  by classical exact Fintype.card {x : σ → F // eval x f = 0}

/-- `MvPolynomial.affineHypersurfaceCard` coincides with `Nat.card` of the rational zero subtype. -/
theorem affineHypersurfaceCard_eq_natCard {σ : Type*} [Fintype σ] (f : MvPolynomial σ F) :
    affineHypersurfaceCard F f = Nat.card {x : σ → F // eval x f = 0} := by
  classical simp [affineHypersurfaceCard, Nat.card_eq_fintype_card]

@[simp, grind =] theorem card_affineHypersurfaceZeroFinset [DecidableEq F] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ F) :
    (affineHypersurfaceZeroFinset F f).card = affineHypersurfaceCard F f := by
  let _ : DecidableEq σ := Classical.decEq σ
  rw [affineHypersurfaceCard_eq_natCard, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [affineHypersurfaceZeroFinset])

/-- `MvPolynomial.affineHypersurfaceCard` equals the cardinality of
`MvPolynomial.affineHypersurfaceZeroFinset`. -/
theorem affineHypersurfaceCard_eq_card_zeroFinset [DecidableEq F] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ F) :
    affineHypersurfaceCard F f = (affineHypersurfaceZeroFinset F f).card :=
  (card_affineHypersurfaceZeroFinset F f).symm

/-- Every affine hypersurface over $F$ in $\sigma$-many variables has at most $|F|^{|\sigma|}$
rational zeros. -/
theorem affineHypersurfaceCard_le_pow {σ : Type*} [Fintype σ] (f : MvPolynomial σ F) :
    affineHypersurfaceCard F f ≤ Fintype.card F ^ Fintype.card σ := by
  classical
  rw [affineHypersurfaceCard_eq_card_zeroFinset]
  exact (Finset.card_le_univ _).trans (by simp)

@[simp, grind =] theorem affineHypersurfaceZeroFinset_zero [DecidableEq F] (σ : Type*) [Fintype σ]
    [DecidableEq σ] : affineHypersurfaceZeroFinset F (0 : MvPolynomial σ F) = Finset.univ := by
  ext x; simp [affineHypersurfaceZeroFinset]

@[simp, grind =] theorem affineHypersurfaceCard_zero (σ : Type*) [Fintype σ] :
    affineHypersurfaceCard F (0 : MvPolynomial σ F) = Fintype.card F ^ Fintype.card σ := by
  classical simp [affineHypersurfaceCard]

@[simp, grind =] theorem affineHypersurfaceZeroFinset_one [DecidableEq F] [Nontrivial F]
    (σ : Type*) [Fintype σ] : affineHypersurfaceZeroFinset F (1 : MvPolynomial σ F) = ∅ := by
  let _ : DecidableEq σ := Classical.decEq σ; ext x; simp [affineHypersurfaceZeroFinset]

@[simp, grind =] theorem affineHypersurfaceCard_one [Nontrivial F] (σ : Type*) [Fintype σ] :
    affineHypersurfaceCard F (1 : MvPolynomial σ F) = 0 := by
  classical rw [affineHypersurfaceCard_eq_card_zeroFinset, affineHypersurfaceZeroFinset_one]; rfl

/-- Renaming variables along a bijection $e : \sigma \simeq \tau$ preserves
`MvPolynomial.affineHypersurfaceCard`. -/
@[simp, grind =] theorem affineHypersurfaceCard_rename_equiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : σ ≃ τ) (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (rename e f) = affineHypersurfaceCard F f := by
  rw [affineHypersurfaceCard_eq_natCard, affineHypersurfaceCard_eq_natCard]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.val ∘ e, by simpa [eval_rename] using x.property⟩
      invFun := fun y ↦ ⟨y.val ∘ e.symm, by
        simpa [eval_rename, show (y.val ∘ e.symm) ∘ e = y.val from by ext; simp] using y.property⟩
      left_inv := fun _ ↦ Subtype.ext (by ext; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext; simp) }

/-- Applying `MvPolynomial.renameEquiv` preserves `MvPolynomial.affineHypersurfaceCard`. -/
theorem affineHypersurfaceCard_renameEquiv {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (renameEquiv F e f) = affineHypersurfaceCard F f := by simp

end ZeroFinsetAndCard

section ImplicitSemiring
variable {F : Type*} [CommSemiring F] [Fintype F] {σ : Type*} [Fintype σ]

@[simp, grind =] lemma mem_affineHypersurfaceZeroFinset_iff [DecidableEq F]
    (f : MvPolynomial σ F) (x : σ → F) :
    x ∈ affineHypersurfaceZeroFinset F f ↔ eval x f = 0 := by
  let _ : DecidableEq σ := Classical.decEq σ; simp [affineHypersurfaceZeroFinset]

@[simp] lemma affineHypersurfaceZeroFinset_C_ne_zero [DecidableEq F] {c : F} (hc : c ≠ 0) :
    affineHypersurfaceZeroFinset F (C c : MvPolynomial σ F) = ∅ := by ext x; simp [hc]

@[simp] theorem affineHypersurfaceCard_C_ne_zero {c : F} (hc : c ≠ 0) :
    affineHypersurfaceCard F (C c : MvPolynomial σ F) = 0 := by
  classical rw [affineHypersurfaceCard_eq_card_zeroFinset,
    affineHypersurfaceZeroFinset_C_ne_zero hc, Finset.card_empty]

/-- Invertible linear coordinate change via `MvPolynomial.linearSubst` preserves
`MvPolynomial.affineHypersurfaceCard`. -/
@[simp, grind =] theorem affineHypersurfaceCard_linearSubst_units [DecidableEq σ]
    (A : (Matrix σ σ F)ˣ) (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (linearSubst (A : Matrix σ σ F) f) = affineHypersurfaceCard F f := by
  rw [affineHypersurfaceCard_eq_natCard, affineHypersurfaceCard_eq_natCard]
  have hmul₁ (x : σ → F) :
      ((A⁻¹ : (Matrix σ σ F)ˣ) : Matrix σ σ F) *ᵥ ((A : Matrix σ σ F) *ᵥ x) = x := by
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hmul₂ (y : σ → F) :
      (A : Matrix σ σ F) *ᵥ (((A⁻¹ : (Matrix σ σ F)ˣ) : Matrix σ σ F) *ᵥ y) = y := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨(A : Matrix σ σ F) *ᵥ x.val, by simpa [eval_linearSubst] using x.property⟩
      invFun := fun y ↦ ⟨((A⁻¹ : (Matrix σ σ F)ˣ) : Matrix σ σ F) *ᵥ y.val, by
        simpa [eval_linearSubst, hmul₂ y.val] using y.property⟩
      left_inv := fun x ↦ Subtype.ext (hmul₁ x.val)
      right_inv := fun y ↦ Subtype.ext (hmul₂ y.val) }

/-- Linear coordinate change by a matrix unit preserves `MvPolynomial.affineHypersurfaceCard`. -/
theorem affineHypersurfaceCard_linearSubst_of_isUnit [DecidableEq σ] {A : Matrix σ σ F}
    (hA : IsUnit A) (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (linearSubst A f) = affineHypersurfaceCard F f := by
  rcases hA with ⟨u, rfl⟩; exact affineHypersurfaceCard_linearSubst_units u f

/-- Any polynomial over a finite commutative semiring with at least two rational zeros admits a
nonzero rational zero. -/
theorem exists_ne_zero_eval_eq_zero_of_two_le_affineHypersurfaceCard {f : MvPolynomial σ F}
    (hcard : 2 ≤ affineHypersurfaceCard F f) : ∃ x : σ → F, x ≠ 0 ∧ eval x f = 0 := by
  classical
  by_contra! hall
  have hsub : Subsingleton {x : σ → F // eval x f = 0} := ⟨fun a b ↦ Subtype.ext <| by
    rw [by_contra fun hne ↦ hall a.val hne a.property, by_contra fun hne ↦ hall b.val hne
        b.property]⟩
  have hle : affineHypersurfaceCard F f ≤ 1 := by
    rw [affineHypersurfaceCard_eq_natCard, Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

end ImplicitSemiring

section MapAndScalarInvariance

/-- Mapping coefficients along a ring isomorphism $e : F \simeq+* K$ preserves
`MvPolynomial.affineHypersurfaceCard`. -/
@[simp, grind =] theorem affineHypersurfaceCard_map_ringEquiv {F K : Type*} [CommSemiring F]
    [CommSemiring K] [Fintype F] [Fintype K] {σ : Type*} [Fintype σ] (e : F ≃+* K)
    (f : MvPolynomial σ F) :
    affineHypersurfaceCard K (MvPolynomial.map (e : F →+* K) f) = affineHypersurfaceCard F f := by
  rw [affineHypersurfaceCard_eq_natCard, affineHypersurfaceCard_eq_natCard]
  have heval (y : σ → K) :
      eval y (MvPolynomial.map (e : F →+* K) f) = e (eval (e.symm ∘ y) f) := by
    simpa [eval_map] using (f.hom_eval₂ (RingHom.id F) (e : F →+* K) (e.symm ∘ y)).symm
  exact Nat.card_congr
    { toFun := fun y ↦ ⟨e.symm ∘ y.val,
        (map_eq_zero_iff e e.injective).mp (by rw [← heval]; exact y.property)⟩
      invFun := fun x ↦ ⟨e ∘ x.val, by
        rw [heval, show e.symm ∘ (e ∘ x.val) = x.val from by ext; simp, x.property, map_zero]⟩
      left_inv := fun _ ↦ Subtype.ext (by ext; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext; simp) }

/-- Applying `MvPolynomial.mapEquiv` preserves `MvPolynomial.affineHypersurfaceCard`. -/
theorem affineHypersurfaceCard_mapEquiv {F K : Type*} [CommSemiring F] [CommSemiring K]
    [Fintype F] [Fintype K] {σ : Type*} [Fintype σ] (e : F ≃+* K) (f : MvPolynomial σ F) :
    affineHypersurfaceCard K (mapEquiv σ e f) = affineHypersurfaceCard F f := by simp

@[simp, grind =] theorem totalDegree_map_ringEquiv {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map (e : R →+* S) f).totalDegree = f.totalDegree := by
  have hsupp : (MvPolynomial.map (e : R →+* S) f).support = f.support :=
    support_map_of_injective f e.injective
  simp [totalDegree, hsupp]

@[simp, grind =] theorem totalDegree_map_algebraMap {F K σ : Type*} [Field F] [Field K]
    [Algebra F K] (f : MvPolynomial σ F) :
    (MvPolynomial.map (algebraMap F K) f).totalDegree = f.totalDegree := by
  simp [totalDegree, support_map_of_injective f (algebraMap F K).injective]

@[simp] theorem totalDegree_smul_of_ne_zero {R σ : Type*} [CommSemiring R] [NoZeroDivisors R]
    {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R) : (c • f).totalDegree = f.totalDegree := by
  have hsupp : (c • f).support = f.support := by ext m; simp [hc]
  simp [totalDegree, hsupp]

section NoZeroDivisors
variable {F : Type*} [CommSemiring F] [NoZeroDivisors F] [Fintype F] {σ : Type*} [Fintype σ]

@[simp] lemma affineHypersurfaceZeroFinset_smul_of_ne_zero [DecidableEq F] {c : F} (hc : c ≠ 0)
    (f : MvPolynomial σ F) :
    affineHypersurfaceZeroFinset F (c • f) = affineHypersurfaceZeroFinset F f := by
  ext x; simp [smul_eq_C_mul, hc]

@[simp] theorem affineHypersurfaceCard_smul_of_ne_zero {c : F} (hc : c ≠ 0)
    (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (c • f) = affineHypersurfaceCard F f := by
  classical rw [affineHypersurfaceCard_eq_card_zeroFinset,
    affineHypersurfaceZeroFinset_smul_of_ne_zero hc, ← affineHypersurfaceCard_eq_card_zeroFinset]

@[simp] lemma affineHypersurfaceZeroFinset_C_mul_of_ne_zero [DecidableEq F] {c : F} (hc : c ≠ 0)
    (f : MvPolynomial σ F) :
    affineHypersurfaceZeroFinset F (C c * f) = affineHypersurfaceZeroFinset F f := by
  rw [← smul_eq_C_mul]; exact affineHypersurfaceZeroFinset_smul_of_ne_zero hc f

@[simp] theorem affineHypersurfaceCard_C_mul_of_ne_zero {c : F} (hc : c ≠ 0)
    (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (C c * f) = affineHypersurfaceCard F f := by
  rw [← smul_eq_C_mul]; exact affineHypersurfaceCard_smul_of_ne_zero hc f

end NoZeroDivisors

section CommRingInvariance
variable {F : Type*} [CommRing F] [Fintype F] {σ : Type*} [Fintype σ]

/-- Over a finite commutative ring $F$, linear substitution by a matrix with unit determinant
preserves `MvPolynomial.affineHypersurfaceCard`. -/
theorem affineHypersurfaceCard_linearSubst_of_isUnit_det [DecidableEq σ] {A : Matrix σ σ F}
    (hA : IsUnit A.det) (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (linearSubst A f) = affineHypersurfaceCard F f :=
  affineHypersurfaceCard_linearSubst_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hA) f

@[simp, grind =] theorem affineHypersurfaceZeroFinset_neg [DecidableEq F] (f : MvPolynomial σ F) :
    affineHypersurfaceZeroFinset F (-f) = affineHypersurfaceZeroFinset F f := by ext x; simp

@[simp, grind =] theorem affineHypersurfaceCard_neg (f : MvPolynomial σ F) :
    affineHypersurfaceCard F (-f) = affineHypersurfaceCard F f := by
  classical rw [affineHypersurfaceCard_eq_card_zeroFinset, affineHypersurfaceZeroFinset_neg,
    ← affineHypersurfaceCard_eq_card_zeroFinset]

end CommRingInvariance

end MapAndScalarInvariance

/-! ### Plane curve witnesses: parabola and parallel lines -/

private lemma le_totalDegree_of_coeff_single_ne_zero {R σ : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {i : σ} {n : ℕ} (h : f.coeff (Finsupp.single i n) ≠ 0) :
    n ≤ f.totalDegree := by
  simpa [totalDegree] using
    Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) (mem_support_iff.mpr h)

/-- Over any field $K$, the parabola $X_0^2 - X_1 \in K[X_0, X_1]$ is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_X_zero_sq_sub_X_one (K : Type*) [Field K] :
    (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff, map_sub, map_pow, map_X, map_X,
    show (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) (AlgebraicClosure K)) = (-1) * X 1 + X 0 ^ 2 by ring]
  refine irreducible_mul_X_add (-1) (X 0 ^ 2) 1 (by simp) ?_ ?_ isUnit_one.neg.isRelPrime_left
  · rw [show (-1 : MvPolynomial (Fin 2) (AlgebraicClosure K)) = C (-1) by simp, vars_C]; simp
  · intro h1
    have hsub := vars_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) (AlgebraicClosure K)) 2 h1
    rw [vars_X] at hsub; simp at hsub

/-- Over any field $K$, $X_0 (X_0 - 1) \in K[X_0, X_1]$ is not absolutely irreducible. -/
theorem not_isAbsolutelyIrreducible_X_zero_mul_X_zero_sub_one (K : Type*) [Field K] :
    ¬ (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  intro habs
  rcases habs.irreducible.isUnit_or_isUnit rfl with h0 | h1
  · have hu : IsUnit (eval (![0, 0] : Fin 2 → K) (X 0)) := h0.map (eval ![0, 0]); simp at hu
  · have hu : IsUnit (eval (![1, 0] : Fin 2 → K) (X 0 - 1)) := h1.map (eval ![1, 0]); simp at hu

/-- Over any finite commutative ring $F$, the parabola $X_0^2 - X_1 = 0$ has $|F|$ rational points.
-/
theorem affineHypersurfaceCard_X_zero_sq_sub_X_one (F : Type*) [CommRing F] [Fintype F] :
    affineHypersurfaceCard F (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) F) = Fintype.card F := by
  rw [affineHypersurfaceCard_eq_natCard, Nat.card_congr (α := {x : Fin 2 → F // _}) (β := F)
    { toFun := fun x ↦ x.val 0
      invFun := fun t ↦ ⟨![t, t ^ 2], by simp⟩
      left_inv := fun x ↦ Subtype.ext <| by
        ext i; fin_cases i
        · simp
        · exact (sub_eq_zero.mp (by simpa using x.property : x.val 0 ^ 2 - x.val 1 = 0))
      right_inv := fun _ ↦ by simp }, Nat.card_eq_fintype_card]

/-- Over any nontrivial commutative ring $R$, $X_0^2 - X_1 \in R[X_0, X_1]$ has total degree $2$. -/
theorem totalDegree_X_zero_sq_sub_X_one (R : Type*) [CommRing R] [Nontrivial R] :
    (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) R).totalDegree = 2 := by
  refine le_antisymm ?_ (le_totalDegree_of_coeff_single_ne_zero (i := 0) ?_)
  · rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_pow _ _).trans (by simp [totalDegree_X]))
      (by rw [totalDegree_neg]; simp [totalDegree_X]))
  · have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 1
    simp [X_pow_eq_monomial, coeff_monomial, coeff_X, hne]

/-- Over any finite integral domain $F$, $X_0 (X_0 - 1) = 0$ has $2 |F|$ rational points. -/
theorem affineHypersurfaceCard_X_zero_mul_X_zero_sub_one (F : Type*) [CommRing F] [IsDomain F]
    [Fintype F] :
    affineHypersurfaceCard F (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) F) = 2 * Fintype.card F := by
  classical
  have hiff (x : Fin 2 → F) :
      eval x (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) F) = 0 ↔ x 0 = 0 ∨ x 0 = 1 := by
    simp [sub_eq_zero]
  rw [affineHypersurfaceCard_eq_natCard,
    Nat.card_congr (α := {x : Fin 2 → F // _}) (β := Bool × F)
    { toFun := fun x ↦ (if x.val 0 = 0 then false else true, x.val 1)
      invFun := fun p ↦ ⟨![if p.1 then 1 else 0, p.2], by rw [hiff]; cases p.1 <;> simp⟩
      left_inv := fun x ↦ Subtype.ext <| by
        ext i; fin_cases i
        · rcases (hiff x.val).mp x.property with h0 | h1
          · simp [h0]
          · simp [h1]
        · simp
      right_inv := fun ⟨b, y⟩ ↦ by cases b <;> simp },
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

/-- Over any nontrivial commutative ring $R$, $X_0 (X_0 - 1) \in R[X_0, X_1]$ has total degree $2$.
-/
theorem totalDegree_X_zero_mul_X_zero_sub_one (R : Type*) [CommRing R] [Nontrivial R] :
    (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) R).totalDegree = 2 := by
  apply le_antisymm
  · refine (totalDegree_mul _ _).trans ?_
    have hsub : (X 0 - 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [show (-1 : MvPolynomial (Fin 2) R) = C (-1 : R) by simp, totalDegree_C]; omega
    have hX : (X 0 : MvPolynomial (Fin 2) R).totalDegree = 1 := totalDegree_X 0
    omega
  · rw [show (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) R) = X 0 ^ 2 - X 0 by ring]
    refine le_totalDegree_of_coeff_single_ne_zero (i := 0) ?_
    have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    simp [X_pow_eq_monomial, coeff_monomial, coeff_X, hne]

end MvPolynomial

end AffineHypersurfaceCounts

section AffineHypersurfaceScheme

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### Affine hypersurface schemes, functor of points, and variety criterion -/

/-- The affine hypersurface scheme $V(f) = \mathrm{Spec}(R[X_\sigma] / (f))$ cut out by a
multivariate polynomial $f \in R[X_\sigma]$ over a commutative ring $R$. -/
noncomputable def affineHypersurface {R σ : Type u} [CommRing R] (f : MvPolynomial σ R) :
    Scheme.{u} :=
  Spec (.of (MvPolynomial σ R ⧸ Ideal.span {f}))

/-- Definitional unfolding of `AlgebraicGeometry.affineHypersurface`. -/
theorem affineHypersurface_def {R σ : Type u} [CommRing R] (f : MvPolynomial σ R) :
    affineHypersurface f = Spec (.of (MvPolynomial σ R ⧸ Ideal.span {f})) := rfl

namespace affineHypersurface

section BaseRing
variable {R σ : Type u} [CommRing R] (f : MvPolynomial σ R)

/-- Canonical structure morphism $\pi_f \colon V(f) \to \mathrm{Spec}(R)$. -/
noncomputable instance overSpec : (affineHypersurface f).Over (Spec (.of R)) where
  hom := Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {f})))

/-- Definitional formula for the structure morphism of `affineHypersurface f` over `Spec R`. -/
theorem overSpec_over :
    (affineHypersurface f ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {f}))) := rfl

/-- Every affine hypersurface scheme is affine. -/
instance isAffine : IsAffine (affineHypersurface f) := by
  dsimp only [affineHypersurface]; infer_instance

/-- Canonical closed immersion $\iota_f \colon V(f) \hookrightarrow \mathbb{A}^\sigma_R =
\mathrm{Spec}(R[X_\sigma])$. -/
noncomputable def closedImmersion : affineHypersurface f ⟶ Spec (.of (MvPolynomial σ R)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))

/-- Definitional unfolding of `AlgebraicGeometry.affineHypersurface.closedImmersion`. -/
theorem closedImmersion_def :
    closedImmersion f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) := rfl

/-- The closed immersion $\iota_f$ commutes with the structure morphisms to $\mathrm{Spec}(R)$. -/
@[reassoc] theorem closedImmersion_comp_over :
    closedImmersion f ≫ (Spec (.of (MvPolynomial σ R)) ↘ Spec (.of R)) =
      (affineHypersurface f ↘ Spec (.of R)) := by
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R))) =
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {f})))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- `closedImmersion` is a morphism over $\mathrm{Spec}(R)$. -/
instance instIsOverClosedImmersion : (closedImmersion f).IsOver (Spec (.of R)) :=
  ⟨closedImmersion_comp_over f⟩

/-- The canonical morphism $\iota_f \colon V(f) \hookrightarrow \mathbb{A}^\sigma_R$ is a closed
immersion. -/
instance isClosedImmersion : IsClosedImmersion (closedImmersion f) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The structure morphism $V(f) \to \mathrm{Spec}(R)$ is separated. -/
instance isSeparated : IsSeparated (affineHypersurface f ↘ Spec (.of R)) := by
  change IsSeparated
    (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {f}))))
  infer_instance

/-- The structure morphism $V(f) \to \mathrm{Spec}(R)$ is quasi-compact. -/
instance quasiCompact : QuasiCompact (affineHypersurface f ↘ Spec (.of R)) := by
  change QuasiCompact
    (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {f}))))
  infer_instance

/-- Whenever $\sigma$ is finite, $V(f) \to \mathrm{Spec}(R)$ is locally of finite type. -/
instance locallyOfFiniteType [Finite σ] :
    LocallyOfFiniteType (affineHypersurface f ↘ Spec (.of R)) := by
  have hft : Algebra.FiniteType R (MvPolynomial σ R ⧸ Ideal.span {f}) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R (Ideal.span {f}))
      Ideal.Quotient.mk_surjective
  change LocallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {f}))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
    RingHom.finiteType_algebraMap]
  exact hft

/-- **Functor of points of an affine hypersurface**: for any commutative $R$-algebra $S$, the
$S$-valued points of $V(f) \to \mathrm{Spec}(R)$ stand in canonical bijection with
$\{x \in S^\sigma \mid f(x) = 0\}$. -/
noncomputable def valuedPointEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (affineHypersurface f ↘ Spec (.of R)).ValuedPoint
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≃
      {x : σ → S // MvPolynomial.aeval x f = 0} where
  toFun p :=
    let φ : (MvPolynomial σ R ⧸ Ideal.span {f}) →ₐ[R] S :=
      Spec.homEquivAlgHom (R := R) ⟨p.hom, p.comp_eq⟩
    ⟨fun i ↦ φ (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)), by
      have hcomp : φ.comp (Ideal.Quotient.mkₐ R (Ideal.span {f})) =
          MvPolynomial.aeval (fun i ↦ φ (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))) :=
        MvPolynomial.algHom_ext fun i ↦ by simp
      have hf0 : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
      simp [← hcomp, hf0]⟩
  invFun x :=
    let ψ : (MvPolynomial σ R ⧸ Ideal.span {f}) →ₐ[R] S :=
      Ideal.Quotient.liftₐ (Ideal.span {f}) (MvPolynomial.aeval x.val) fun _ ha ↦ by
        rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩; simp [x.property]
    .mk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
      change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {f}))) =
        Spec.map (CommRingCat.ofHom (algebraMap R S))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact AlgHom.comp_algebraMap ψ)
  left_inv p := Scheme.Hom.ValuedPoint.ext <| by
    set φ : (MvPolynomial σ R ⧸ Ideal.span {f}) →ₐ[R] S :=
      Spec.homEquivAlgHom (R := R) ⟨p.hom, p.comp_eq⟩
    let x : σ → S := fun i ↦ φ (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
    have hψ : Ideal.Quotient.liftₐ (Ideal.span {f}) (MvPolynomial.aeval x) (fun _ ha ↦ by
        rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
        have hc : φ.comp (Ideal.Quotient.mkₐ R (Ideal.span {f})) = MvPolynomial.aeval x :=
          MvPolynomial.algHom_ext fun i ↦ by simp [x]
        simp [← hc, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))])
        = φ :=
      Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ by
        change (MvPolynomial.aeval x) (MvPolynomial.X i) = _; simp [x])
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.liftₐ _ _ _).toRingHom) = p.hom
    rw [hψ]
    exact congrArg Subtype.val ((Spec.homEquivAlgHom (R := R)).symm_apply_apply ⟨p.hom, p.comp_eq⟩)
  right_inv x := Subtype.ext <| funext fun i ↦ by
    let ψ : (MvPolynomial σ R ⧸ Ideal.span {f}) →ₐ[R] S :=
      Ideal.Quotient.liftₐ (Ideal.span {f}) (MvPolynomial.aeval x.val) fun _ ha ↦ by
        rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩; simp [x.property]
    have hφ : Spec.homEquivAlgHom (R := R)
        (⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact AlgHom.comp_algebraMap ψ⟩ :
          {g : Spec (.of S) ⟶ Spec (.of _) // g ≫ Spec.algebraMap R _ = Spec.algebraMap R S}) =
        ψ := by
      rw [show (⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), _⟩ : _) =
          (Spec.homEquivAlgHom (R := R)).symm ψ from
        Subtype.ext (Spec.homEquivAlgHom_symm_apply_val ψ).symm]
      exact (Spec.homEquivAlgHom (R := R)).apply_symm_apply ψ
    change Spec.homEquivAlgHom (R := R) ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), _⟩
      (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) = x.val i
    rw [hφ]; exact MvPolynomial.aeval_X x.val i

@[simp] theorem valuedPointEquiv_apply (S : Type u) [CommRing S] [Algebra R S]
    (p : (affineHypersurface f ↘ Spec (.of R)).ValuedPoint
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (i : σ) :
    (valuedPointEquiv f S p).val i =
      Spec.homEquivAlgHom (R := R) ⟨p.hom, p.comp_eq⟩
        (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) := rfl

@[simp] theorem valuedPointEquiv_symm_apply (S : Type u) [CommRing S] [Algebra R S]
    (x : {x : σ → S // MvPolynomial.aeval x f = 0}) :
    ((valuedPointEquiv f S).symm x).hom =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.liftₐ (Ideal.span {f}) (MvPolynomial.aeval x.val) fun _ ha ↦ by
          rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩; simp [x.property]).toRingHom) := rfl

/-- For any field $L$ over a commutative ring $R$, the $L$-rational points of
$V(f) \to \mathrm{Spec}(R)$ correspond bijectively to $\{x \in L^\sigma \mid f(x) = 0\}$. -/
noncomputable def rationalPointEquiv (L : Type u) [Field L] [Algebra R L] :
    (affineHypersurface f ↘ Spec (.of R)).RationalPoint L ≃
      {x : σ → L // MvPolynomial.aeval x f = 0} :=
  valuedPointEquiv f L

@[simp] theorem rationalPointEquiv_apply (L : Type u) [Field L] [Algebra R L]
    (p : (affineHypersurface f ↘ Spec (.of R)).RationalPoint L) (i : σ) :
    (rationalPointEquiv f L p).val i =
      Spec.homEquivAlgHom (R := R) ⟨p.hom, p.comp_eq⟩
        (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) := rfl

@[simp] theorem rationalPointEquiv_symm_apply (L : Type u) [Field L] [Algebra R L]
    (x : {x : σ → L // MvPolynomial.aeval x f = 0}) :
    ((rationalPointEquiv f L).symm x).hom =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.liftₐ (Ideal.span {f}) (MvPolynomial.aeval x.val) fun _ ha ↦ by
          rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩; simp [x.property]).toRingHom) := rfl

end BaseRing

/-- Over any finite field $F$ and finite index type $\sigma$, the scheme-theoretic rational point
count equals `MvPolynomial.affineHypersurfaceCard F f`. -/
theorem numberOfRationalPoints_eq_affineHypersurfaceCard {F σ : Type u} [Field F] [Fintype F]
    [Fintype σ] (f : MvPolynomial σ F) :
    (affineHypersurface f ↘ Spec (.of F)).numberOfRationalPoints F =
      MvPolynomial.affineHypersurfaceCard F f := by
  rw [← Scheme.Hom.natCard_rationalPoint, Nat.card_congr (rationalPointEquiv f F),
    MvPolynomial.affineHypersurfaceCard_eq_natCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [MvPolynomial.aeval_eq_eval])

/-- For a nonzero polynomial $f \in K[X_\sigma]$ over a field $K$ with finite $\sigma$,
$V(f)$ is a geometrically integral variety over $K$ iff $f$ is absolutely irreducible over $K$. -/
theorem isGeometricallyIntegralVarietyOver_iff {K σ : Type u} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf : f ≠ 0) :
    (affineHypersurface f).IsGeometricallyIntegralVarietyOver K ↔ f.IsAbsolutelyIrreducible := by
  rw [Scheme.isGeometricallyIntegralVarietyOver_iff]
  have hgi : GeometricallyIntegral (affineHypersurface f ↘ Spec (.of K)) ↔
      f.IsAbsolutelyIrreducible := by
    change GeometricallyIntegral
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K ⧸ Ideal.span {f})))) ↔ _
    exact geometricallyIntegral_spec_quotient_span_iff hf
  rw [hgi]
  refine ⟨fun h ↦ h.2, fun habs ↦ ⟨?_, habs⟩⟩
  have hdom : IsDomain (MvPolynomial σ K ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hf).mpr
      habs.irreducible.prime)
  exact ⟨by rw [affineHypersurface_def, affine_isIntegral_iff]; exact hdom⟩

/-- Over every field $K$, the parabola $V(X_0^2 - X_1) \subseteq \mathbb{A}^2_K$ is a geometrically
integral variety over $K$. -/
theorem isGeometricallyIntegralVarietyOver_X_zero_sq_sub_X_one (K : Type) [Field K] :
    (affineHypersurface
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 :
        MvPolynomial (Fin 2) K)).IsGeometricallyIntegralVarietyOver K :=
  (isGeometricallyIntegralVarietyOver_iff
    (MvPolynomial.isAbsolutelyIrreducible_X_zero_sq_sub_X_one K).ne_zero).mpr
    (MvPolynomial.isAbsolutelyIrreducible_X_zero_sq_sub_X_one K)

/-- Over every field $K$, the parabola scheme $V(X_0^2 - X_1)$ is nontrivial, separating $(0, 0)$
and $(1, 1)$. -/
theorem nontrivial_X_zero_sq_sub_X_one (K : Type) [Field K] :
    Nontrivial (affineHypersurface
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) := by
  let f : MvPolynomial (Fin 2) K := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
  let p₀ := (rationalPointEquiv f K).symm ⟨![(0 : K), 0], by simp [f]⟩
  let p₁ := (rationalPointEquiv f K).symm ⟨![(1 : K), 1], by simp [f]⟩
  have hne : p₀ ≠ p₁ := fun heq ↦ by
    have hval := congrArg (fun p ↦ (rationalPointEquiv f K p).val 0) heq
    dsimp only [p₀, p₁] at hval
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hval
    simp at hval
  exact ⟨⟨p₀.hom (IsLocalRing.closedPoint K), p₁.hom (IsLocalRing.closedPoint K),
    fun hpt ↦ hne (Scheme.Hom.RationalPoint.eq_iff_closedPoint_eq.mpr hpt)⟩⟩

/-- Over every field $K$, the parallel-lines hypersurface $V(X_0 (X_0 - 1))$ is not a
geometrically integral variety over $K$. -/
theorem not_isGeometricallyIntegralVarietyOver_X_zero_mul_X_zero_sub_one (K : Type) [Field K] :
    ¬ (affineHypersurface
      (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) :
        MvPolynomial (Fin 2) K)).IsGeometricallyIntegralVarietyOver K := by
  have hne : (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) : MvPolynomial (Fin 2) K) ≠ 0 := fun h0 ↦ by
    have hdeg := MvPolynomial.totalDegree_X_zero_mul_X_zero_sub_one K
    rw [h0, MvPolynomial.totalDegree_zero] at hdeg; omega
  rw [isGeometricallyIntegralVarietyOver_iff hne]
  exact MvPolynomial.not_isAbsolutelyIrreducible_X_zero_mul_X_zero_sub_one K

end affineHypersurface

end AlgebraicGeometry

end AffineHypersurfaceScheme

section CafureMateraError

namespace MvPolynomial

/-! ### Cafure--Matera error function and properties -/

/-- The explicit **Cafure--Matera error term**
$(\delta - 1)(\delta - 2) q^{d - 3/2} + 5 \delta^{13/3} q^{d - 2}$, formulated via `Real.rpow` so
that exponents remain exact at $d = 1$ without $\mathbb{N}$-subtraction truncation. -/
noncomputable def cafureMateraError (q d δ : ℕ) : ℝ :=
  ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (q : ℝ) ^ ((d : ℝ) - 3 / 2) +
    5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((d : ℝ) - 2)

/-- Unfolding equation for `MvPolynomial.cafureMateraError`. -/
theorem cafureMateraError_eq (q d δ : ℕ) :
    cafureMateraError q d δ =
      ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (q : ℝ) ^ ((d : ℝ) - 3 / 2) +
        5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((d : ℝ) - 2) := rfl

/-- For $d \ge 2$, $(q : \mathbb{R})^{(d : \mathbb{R}) - 2} = (q : \mathbb{R})^{d - 2}$. -/
theorem natCast_rpow_sub_two {q d : ℕ} (hd : 2 ≤ d) :
    (q : ℝ) ^ ((d : ℝ) - 2) = (q : ℝ) ^ (d - 2) := by
  rw [show (d : ℝ) - 2 = ((d - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hd]; norm_num, Real.rpow_natCast]

/-- For $d \ge 2$, the real power $(q : \mathbb{R})^{(d : \mathbb{R}) - 3 / 2}$ factors as
$(q : \mathbb{R})^{d - 2} \sqrt{q}$. -/
theorem natCast_rpow_sub_three_div_two {q d : ℕ} (hd : 2 ≤ d) :
    (q : ℝ) ^ ((d : ℝ) - 3 / 2) = (q : ℝ) ^ (d - 2) * Real.sqrt (q : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp [Real.zero_rpow (show (0 : ℝ) < (d : ℝ) - 3 / 2 by linarith).ne']
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    rw [show (d : ℝ) - 3 / 2 = ((d - 2 : ℕ) : ℝ) + 1 / 2 by rw [Nat.cast_sub hd]; ring,
      Real.rpow_add hq_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]

@[simp, grind =] theorem natCast_rpow_one_sub_two (q : ℕ) :
    (q : ℝ) ^ ((1 : ℝ) - 2) = (q : ℝ)⁻¹ := by
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]

@[simp, grind =] theorem natCast_rpow_one_sub_three_div_two (q : ℕ) :
    (q : ℝ) ^ ((1 : ℝ) - 3 / 2) = (Real.sqrt (q : ℝ))⁻¹ := by
  rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg q),
    Real.sqrt_eq_rpow]

/-- Polynomial-and-square-root expression for `cafureMateraError` in dimension $d \ge 2$. -/
theorem cafureMateraError_of_two_le {q d δ : ℕ} (hd : 2 ≤ d) :
    cafureMateraError q d δ =
      ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((q : ℝ) ^ (d - 2) * Real.sqrt (q : ℝ)) +
        5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (d - 2) := by
  rw [cafureMateraError, natCast_rpow_sub_three_div_two hd, natCast_rpow_sub_two hd]

/-- Inverse-square-root expression for `cafureMateraError` in dimension $d = 1$. -/
theorem cafureMateraError_one_mid (q δ : ℕ) :
    cafureMateraError q 1 δ =
      ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (Real.sqrt (q : ℝ))⁻¹ +
        5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ)⁻¹ := by simp [cafureMateraError]

@[simp, grind =] theorem cafureMateraError_zero_right (q d : ℕ) :
    cafureMateraError q d 0 = 2 * (q : ℝ) ^ ((d : ℝ) - 3 / 2) := by
  rw [cafureMateraError, Nat.cast_zero, Real.zero_rpow (by norm_num)]; ring

@[simp, grind =] theorem cafureMateraError_one_right (q d : ℕ) :
    cafureMateraError q d 1 = 5 * (q : ℝ) ^ ((d : ℝ) - 2) := by simp [cafureMateraError]

@[simp, grind =] theorem cafureMateraError_two_right (q d : ℕ) :
    cafureMateraError q d 2 = 5 * (2 : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((d : ℝ) - 2) := by
  norm_num [cafureMateraError]

/-- For every natural number $\delta \in \mathbb{N}$, $(\delta - 1)(\delta - 2) \ge 0$. -/
theorem sub_one_mul_sub_two_natCast_nonneg (δ : ℕ) : 0 ≤ ((δ : ℝ) - 1) * ((δ : ℝ) - 2) := by
  rcases δ with _ | _ | n
  · norm_num
  · norm_num
  · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_nonneg (by push_cast; linarith) (by push_cast; linarith)

/-- `MvPolynomial.cafureMateraError` is nonnegative for all $q, d, \delta \in \mathbb{N}$. -/
theorem cafureMateraError_nonneg (q d δ : ℕ) : 0 ≤ cafureMateraError q d δ :=
  add_nonneg
    (mul_nonneg (sub_one_mul_sub_two_natCast_nonneg δ) (Real.rpow_nonneg (Nat.cast_nonneg q) _))
    (by positivity)

/-- Whenever $q \ge 1$ and $\delta \ge 1$, `MvPolynomial.cafureMateraError` is positive. -/
theorem cafureMateraError_pos {q d δ : ℕ} (hq : 1 ≤ q) (hδ : 1 ≤ δ) :
    0 < cafureMateraError q d δ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_one_mul_sub_two_natCast_nonneg δ) (Real.rpow_nonneg hq_pos.le _))
    (by positivity)

/-- `MvPolynomial.cafureMateraError` is monotone in $\delta$ for $1 \le \delta_1 \le \delta_2$. -/
theorem cafureMateraError_mono_right {q d δ₁ δ₂ : ℕ} (hδ₁ : 1 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    cafureMateraError q d δ₁ ≤ cafureMateraError q d δ₂ := by
  rw [cafureMateraError, cafureMateraError]
  have hquad : ((δ₁ : ℝ) - 1) * ((δ₁ : ℝ) - 2) ≤ ((δ₂ : ℝ) - 1) * ((δ₂ : ℝ) - 2) := by
    rcases eq_or_lt_of_le hδ₁ with rfl | hgt
    · simpa using sub_one_mul_sub_two_natCast_nonneg δ₂
    · have hle : (δ₁ : ℝ) ≤ (δ₂ : ℝ) := by exact_mod_cast hδ
      have hge2 : (2 : ℝ) ≤ (δ₁ : ℝ) := by exact_mod_cast (hgt : 2 ≤ δ₁)
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hrpow : (δ₁ : ℝ) ^ ((13 : ℝ) / 3) ≤ (δ₂ : ℝ) ^ ((13 : ℝ) / 3) :=
    Real.rpow_le_rpow (Nat.cast_nonneg δ₁) (by exact_mod_cast hδ) (by positivity)
  have hterm1 := mul_le_mul_of_nonneg_right hquad
    (Real.rpow_nonneg (Nat.cast_nonneg q) ((d : ℝ) - 3 / 2))
  have hterm2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow (show (0 : ℝ) ≤ 5 by positivity))
    (Real.rpow_nonneg (Nat.cast_nonneg q) ((d : ℝ) - 2))
  linarith

/-- For $q \ge 1$, `cafureMateraError` is bounded by a degree-dependent multiple of $q^{d - 3/2}$.
-/
theorem cafureMateraError_le_mul_rpow {q d δ : ℕ} (hq : 1 ≤ q) :
    cafureMateraError q d δ ≤
      (((δ : ℝ) - 1) * ((δ : ℝ) - 2) + 5 * (δ : ℝ) ^ ((13 : ℝ) / 3)) *
        (q : ℝ) ^ ((d : ℝ) - 3 / 2) := by
  rw [cafureMateraError]
  have hpow : (q : ℝ) ^ ((d : ℝ) - 2) ≤ (q : ℝ) ^ ((d : ℝ) - 3 / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)
  have hterm := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 5 * (δ : ℝ) ^ ((13 : ℝ) / 3) by
    positivity)
  linarith

end MvPolynomial

end CafureMateraError

section AffineHyperplaneExactCount

namespace MvPolynomial

/-! ### Exact affine hyperplane point count -/

/-- Any polynomial of total degree at least $1$ lives over a nonempty variable index type. -/
theorem nonempty_of_one_le_totalDegree {R σ : Type*} [CommSemiring R] {f : MvPolynomial σ R}
    (hf : 1 ≤ f.totalDegree) : Nonempty σ := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hzero : f.totalDegree ≤ 0 := by
    rw [totalDegree]; refine Finset.sup_le fun s _ ↦ ?_; simp [Subsingleton.elim s 0]
  omega

/-- Over a finite index type $\sigma$, any polynomial of total degree $\ge 1$ has $|\sigma| \ge 1$.
-/
theorem one_le_card_of_one_le_totalDegree {R σ : Type*} [CommSemiring R] [Fintype σ]
    {f : MvPolynomial σ R} (hf : 1 ≤ f.totalDegree) : 1 ≤ Fintype.card σ :=
  @Fintype.card_pos σ _ (nonempty_of_one_le_totalDegree hf)

/-- Every polynomial $f \in R[X_\sigma]$ of total degree at most $1$ decomposes as
$C(f_0) + \sum_{i \in \sigma} C(f_{e_i}) X_i$. -/
theorem eq_C_add_sum_C_mul_X_of_totalDegree_le_one {R σ : Type*} [CommSemiring R] [Fintype σ]
    {f : MvPolynomial σ R} (hf : f.totalDegree ≤ 1) :
    f = C (f.coeff 0) + ∑ i : σ, C (f.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext m
  simp only [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, coeff_C, coeff_sum]
  have hterm (i : σ) :
      (C (f.coeff (Finsupp.single i 1)) * X i).coeff m =
        if Finsupp.single i 1 = m then f.coeff (Finsupp.single i 1) else 0 := by
    rw [X, C_mul_monomial, mul_one, coeff_monomial]; exact if_congr eq_comm rfl rfl
  simp_rw [hterm]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, m i₀ ≠ 0 := Finsupp.ne_iff.mp hm0
    have hi₀_le : m i₀ ≤ m.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi₀)
    by_cases hsum_le : m.sum (fun _ e ↦ e) ≤ 1
    · have hm_eq : m = Finsupp.single i₀ 1 := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp; omega
        · rw [Finsupp.single_eq_of_ne hj]
          by_contra hmj
          have hsub : ({i₀, j} : Finset σ) ⊆ m.support := fun k hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ m k) hsub
            (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hj)] at hle
          change m i₀ + m j ≤ m.sum (fun _ e ↦ e) at hle; omega
      rw [ite_eq_right hm0, zero_add, Finset.sum_eq_single i₀]
      · simp [hm_eq]
      · intro j _ hji
        exact ite_eq_right fun heq ↦
          hji ((Finsupp.single_left_inj one_ne_zero).mp (heq.trans hm_eq))
      · simp
    · have hlt : f.totalDegree < ∑ i ∈ m.support, m i := by
        change f.totalDegree < m.sum (fun _ e ↦ e); omega
      rw [coeff_eq_zero_of_totalDegree_lt hlt, ite_eq_right hm0, zero_add]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun heq ↦ ?_
      have h1 : m.sum (fun _ e ↦ e) = 1 := by rw [← heq, Finsupp.sum_single_index rfl]
      omega

/-- Evaluating $f \in R[X_\sigma]$ of total degree $\le 1$ at $x : \sigma \to R$ gives
$f_0 + \sum_{i \in \sigma} f_{e_i} x_i$. -/
theorem eval_eq_of_totalDegree_le_one {R σ : Type*} [CommSemiring R] [Fintype σ]
    {f : MvPolynomial σ R} (hf : f.totalDegree ≤ 1) (x : σ → R) :
    eval x f = f.coeff 0 + ∑ i : σ, f.coeff (Finsupp.single i 1) * x i := by
  conv_lhs => rw [eq_C_add_sum_C_mul_X_of_totalDegree_le_one hf]
  simp [map_sum]

/-- Every polynomial $f \in R[X_\sigma]$ of total degree $1$ has a nonzero linear coefficient. -/
theorem exists_coeff_single_one_ne_zero_of_totalDegree_eq_one {R σ : Type*} [CommSemiring R]
    [Finite σ] {f : MvPolynomial σ R} (hf : f.totalDegree = 1) :
    ∃ i : σ, f.coeff (Finsupp.single i 1) ≠ 0 := by
  cases nonempty_fintype σ
  by_contra! hall
  have hconst : f = C (f.coeff 0) := by
    rw [eq_C_add_sum_C_mul_X_of_totalDegree_le_one hf.le]; simp [hall]
  have hdeg : f.totalDegree = 0 := by rw [hconst, totalDegree_C]
  omega

private lemma sum_eq_add_sum_subtype_ne {M σ : Type*} [AddCommMonoid M] [Fintype σ]
    [DecidableEq σ] (i₀ : σ) (g : σ → M) :
    ∑ i : σ, g i = g i₀ + ∑ j : {i : σ // i ≠ i₀}, g j.val := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  exact Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

section HyperplaneBijection
variable {F σ : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]

/-- Eliminated $i_0$-th coordinate on an affine hyperplane $f(x) = 0$ whose $X_{i_0}$-coefficient
is a unit $u \in F^\times$. -/
noncomputable def affineHyperplaneSolveCoord (f : MvPolynomial σ F) (i₀ : σ) (u : Fˣ)
    (y : {i : σ // i ≠ i₀} → F) : F :=
  -((u⁻¹ : Fˣ) : F) *
    (f.coeff 0 + ∑ j : {i : σ // i ≠ i₀}, f.coeff (Finsupp.single j.val 1) * y j)

@[simp, grind =] theorem units_mul_affineHyperplaneSolveCoord (f : MvPolynomial σ F) (i₀ : σ)
    (u : Fˣ) (y : {i : σ // i ≠ i₀} → F) :
    (u : F) * affineHyperplaneSolveCoord f i₀ u y =
      -(f.coeff 0 + ∑ j : {i : σ // i ≠ i₀}, f.coeff (Finsupp.single j.val 1) * y j) := by
  rw [affineHyperplaneSolveCoord, neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]

/-- Canonical extension map $(\{i \in \sigma \mid i \ne i_0\} \to F) \to (\sigma \to F)$ to the
unique point on the affine hyperplane $f(x) = 0$. -/
noncomputable def affineHyperplaneExtend (f : MvPolynomial σ F) (i₀ : σ) (u : Fˣ)
    (y : {i : σ // i ≠ i₀} → F) (i : σ) : F :=
  if hi : i = i₀ then affineHyperplaneSolveCoord f i₀ u y else y ⟨i, hi⟩

@[simp, grind =] theorem affineHyperplaneExtend_self (f : MvPolynomial σ F) (i₀ : σ) (u : Fˣ)
    (y : {i : σ // i ≠ i₀} → F) :
    affineHyperplaneExtend f i₀ u y i₀ = affineHyperplaneSolveCoord f i₀ u y := by
  simp [affineHyperplaneExtend]

@[simp] theorem affineHyperplaneExtend_of_ne (f : MvPolynomial σ F) (i₀ : σ) (u : Fˣ)
    (y : {i : σ // i ≠ i₀} → F) {i : σ} (hi : i ≠ i₀) :
    affineHyperplaneExtend f i₀ u y i = y ⟨i, hi⟩ := by simp [affineHyperplaneExtend, hi]

@[simp, grind =] theorem affineHyperplaneExtend_coe (f : MvPolynomial σ F) (i₀ : σ) (u : Fˣ)
    (y : {i : σ // i ≠ i₀} → F) (j : {i : σ // i ≠ i₀}) :
    affineHyperplaneExtend f i₀ u y j.val = y j :=
  affineHyperplaneExtend_of_ne f i₀ u y j.property

/-- Evaluating an affine-linear polynomial $f$ ($\deg(f) \le 1$, $f_{e_{i_0}} = u \in F^\times$) at
`MvPolynomial.affineHyperplaneExtend` gives $0$. -/
theorem eval_affineHyperplaneExtend_eq_zero {f : MvPolynomial σ F} (hf : f.totalDegree ≤ 1)
    (i₀ : σ) (u : Fˣ) (hu : f.coeff (Finsupp.single i₀ 1) = u) (y : {i : σ // i ≠ i₀} → F) :
    eval (affineHyperplaneExtend f i₀ u y) f = 0 := by
  rw [eval_eq_of_totalDegree_le_one hf, sum_eq_add_sum_subtype_ne i₀]
  simp only [hu, affineHyperplaneExtend_self, units_mul_affineHyperplaneSolveCoord,
    affineHyperplaneExtend_coe]
  ring

/-- Canonical coordinate-projection bijection between $\{x \in F^\sigma \mid f(x) = 0\}$ and
$\{i \in \sigma \mid i \ne i_0\} \to F$ for an affine-linear polynomial with unit pivot
coefficient. -/
noncomputable def affineHyperplaneZeroEquiv {f : MvPolynomial σ F} (hf : f.totalDegree ≤ 1)
    (i₀ : σ) (u : Fˣ) (hu : f.coeff (Finsupp.single i₀ 1) = u) :
    {x : σ → F // eval x f = 0} ≃ ({i : σ // i ≠ i₀} → F) where
  toFun x j := x.val j.val
  invFun y := ⟨affineHyperplaneExtend f i₀ u y, eval_affineHyperplaneExtend_eq_zero hf i₀ u hu y⟩
  left_inv x := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp only [affineHyperplaneExtend_self, affineHyperplaneSolveCoord]
      have hx := x.property
      rw [eval_eq_of_totalDegree_le_one hf, sum_eq_add_sum_subtype_ne i, hu] at hx
      have hux : (u : F) * x.val i =
          -(f.coeff 0 + ∑ j : {k : σ // k ≠ i}, f.coeff
              (Finsupp.single j.val 1) * x.val j.val) := by
        linear_combination hx
      rw [neg_mul, ← mul_neg, ← hux, ← mul_assoc, Units.inv_mul, one_mul]
    · simp [hi]
  right_inv y := by ext j; simp

@[simp, grind =] theorem affineHyperplaneZeroEquiv_apply {f : MvPolynomial σ F}
    (hf : f.totalDegree ≤ 1) (i₀ : σ) (u : Fˣ) (hu : f.coeff (Finsupp.single i₀ 1) = u)
    (x : {x : σ → F // eval x f = 0}) (j : {i : σ // i ≠ i₀}) :
    affineHyperplaneZeroEquiv hf i₀ u hu x j = x.val j.val := rfl

@[simp, grind =] theorem affineHyperplaneZeroEquiv_symm_apply {f : MvPolynomial σ F}
    (hf : f.totalDegree ≤ 1) (i₀ : σ) (u : Fˣ) (hu : f.coeff (Finsupp.single i₀ 1) = u)
    (y : {i : σ // i ≠ i₀} → F) (i : σ) :
    ((affineHyperplaneZeroEquiv hf i₀ u hu).symm y).val i = affineHyperplaneExtend f i₀ u y i := rfl

end HyperplaneBijection

/-- Over any finite commutative ring $F$, a polynomial $f \in F[X_\sigma]$ of total degree $\le 1$
with a unit linear coefficient has $|F|^{|\sigma| - 1}$ rational zeros. -/
theorem affineHypersurfaceCard_of_totalDegree_le_one_of_isUnit_coeff {F : Type*} [CommRing F]
    [Fintype F] {σ : Type*} [Fintype σ] {f : MvPolynomial σ F} (hf : f.totalDegree ≤ 1) {i₀ : σ}
    (hu : IsUnit (f.coeff (Finsupp.single i₀ 1))) :
    affineHypersurfaceCard F f = Fintype.card F ^ (Fintype.card σ - 1) := by
  classical
  rcases hu with ⟨u, hu'⟩
  rw [affineHypersurfaceCard_eq_natCard,
    Nat.card_congr (affineHyperplaneZeroEquiv hf i₀ u hu'.symm),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- **Exact Hyperplane Rational Point Count**: over any finite field $F$, every polynomial
$f \in F[X_\sigma]$ of total degree $1$ has $|F|^{|\sigma| - 1}$ rational zeros. -/
theorem affineHypersurfaceCard_of_totalDegree_eq_one {F : Type*} [Field F] [Fintype F]
    {σ : Type*} [Fintype σ] {f : MvPolynomial σ F} (hf : f.totalDegree = 1) :
    affineHypersurfaceCard F f = Fintype.card F ^ (Fintype.card σ - 1) :=
  let ⟨_, hi₀⟩ := exists_coeff_single_one_ne_zero_of_totalDegree_eq_one hf
  affineHypersurfaceCard_of_totalDegree_le_one_of_isUnit_coeff hf.le (IsUnit.mk0 _ hi₀)

end MvPolynomial

end AffineHyperplaneExactCount
