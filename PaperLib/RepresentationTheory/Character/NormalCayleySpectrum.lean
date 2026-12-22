module

public import PaperLib.RepresentationTheory.Character.GroupFourier
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Spectrum and Real Eigenbases of Weighted Normal Cayley Operators

Develops weighted normal Cayley operators (`weightedDegree`, `realRightWalkMatrix`,
`regularWalkOp`), Rockmore–Peter–Weyl complex eigenbases (`cayleyEigenvalue`), real-eigenbasis
spectral transfer for symmetric conjugation-invariant weights, algebraic integrality of
integer-weight spectra, and concrete non-symmetric (`ZMod 3`) and symmetric
(`Equiv.Perm (Fin 3)`) witnesses.

## Main declarations

- `RepresentationTheory.weightedDegree`, `RepresentationTheory.realRightWalkMatrix`,
  `RepresentationTheory.regularWalkOp`
- `RepresentationTheory.cayleyEigenvalue`,
  `RepresentationTheory.star_matrixCoeff_mem_eigenspace_rightWalkMatrix`,
  `RepresentationTheory.finrank_eigenspace_rightWalkMatrix`,
  `RepresentationTheory.hasEigenvalue_rightWalkMatrix_iff_of_isConjInvariant`,
  `RepresentationTheory.spectrum_rightWalkMatrix_of_isConjInvariant`,
  `RepresentationTheory.exists_complex_eigenbasis_rightWalkMatrix`
- `RepresentationTheory.finrank_eigenspace_realMatrix_map_ofReal`,
  `RepresentationTheory.finrank_eigenspace_realRightWalkMatrix`,
  `RepresentationTheory.hasEigenvalue_realRightWalkMatrix_iff`,
  `RepresentationTheory.spectrum_realRightWalkMatrix`,
  `RepresentationTheory.exists_real_orthonormal_eigenbasis_realRightWalkMatrix`,
  `RepresentationTheory.exists_real_eigenbasis_realRightWalkMatrix`
- `RepresentationTheory.exists_int_eq_of_hasEigenvalue_matrix_int`,
  `RepresentationTheory.isIntegral_cayleyEigenvalue_int`,
  `RepresentationTheory.exists_int_eq_cayleyEigenvalue_int_of_rat`,
  `RepresentationTheory.exists_int_eq_of_mem_spectrum_realRightWalkMatrix_int`,
  `RepresentationTheory.exists_int_eq_cayleyEigenvalue_of_rat_char`
- `RepresentationTheory.zmodThreeWeight`, `RepresentationTheory.zmodThreeChar`,
  `RepresentationTheory.exists_hasEigenvalue_rightWalkMatrix_nonreal_zmodThree`,
  `RepresentationTheory.permFinThreeZeroSumSubmodule`, `RepresentationTheory.permFinThreeStdRep`,
  `RepresentationTheory.permFinThreeIrreps`,
  `RepresentationTheory.cayleyEigenvalue_permFinThreeIrreps`,
  `RepresentationTheory.permFinThreeTransWeight`,
  `RepresentationTheory.spectrum_realRightWalkMatrix_transposition`,
  `RepresentationTheory.permFinThreeNonOneWeight`,
  `RepresentationTheory.spectrum_and_multiplicities_realRightWalkMatrix_nonOne`

## References

* Bernat Bassols-Cornudella, Francesco Viganò, *Binomial Cayley Graphs and Applications to
  Dynamics on Finite Spaces*, arXiv:2305.11249 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

open TauCeti

namespace RepresentationTheory

/-! ### 1. Weighted Degrees, Real Walk Matrices, and Regular Walk Operators -/

section WeightedDegree

variable {G R : Type*} [Fintype G]

/-- The total weight (weighted degree) $\sum_{g \in G} \omega(g)$ of a weight function
$\omega : G \to R$ on a finite type $G$. -/
def weightedDegree [AddCommMonoid R] (ω : G → R) : R := ∑ g : G, ω g

/-- Definitional unfolding of `RepresentationTheory.weightedDegree`. -/
theorem weightedDegree_def [AddCommMonoid R] (ω : G → R) :
    weightedDegree ω = ∑ g : G, ω g := (rfl)

/-- The weighted degree of the zero weight vanishes. -/
@[simp, grind =] theorem weightedDegree_zero [AddCommMonoid R] :
    weightedDegree (0 : G → R) = 0 := by simp [weightedDegree_def]

/-- Additivity of `RepresentationTheory.weightedDegree`. -/
@[simp, grind =] theorem weightedDegree_add [AddCommMonoid R] (ω₁ ω₂ : G → R) :
    weightedDegree (ω₁ + ω₂) = weightedDegree ω₁ + weightedDegree ω₂ := by
  simp [weightedDegree_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `RepresentationTheory.weightedDegree`. -/
@[simp, grind =] theorem weightedDegree_smul {M : Type*} [AddCommMonoid R] [DistribSMul M R]
    (c : M) (ω : G → R) : weightedDegree (c • ω) = c • weightedDegree ω := by
  simp [weightedDegree_def, Finset.smul_sum]

/-- Negation law for `RepresentationTheory.weightedDegree`. -/
@[simp, grind =] theorem weightedDegree_neg [AddCommGroup R] (ω : G → R) :
    weightedDegree (-ω) = -weightedDegree ω := by simp [weightedDegree_def]

/-- Subtraction law for `RepresentationTheory.weightedDegree`. -/
@[simp, grind =] theorem weightedDegree_sub [AddCommGroup R] (ω₁ ω₂ : G → R) :
    weightedDegree (ω₁ - ω₂) = weightedDegree ω₁ - weightedDegree ω₂ := by simp [weightedDegree_def]

/-- Real-to-complex compatibility of `RepresentationTheory.weightedDegree`. -/
@[simp] theorem weightedDegree_ofReal (ω : G → ℝ) :
    weightedDegree (fun g ↦ (ω g : ℂ)) = ((weightedDegree ω : ℝ) : ℂ) := by
  simp [weightedDegree_def]

end WeightedDegree

section RealWalkAndRegularOp

variable {G : Type*} [Group G]

/-- The real right-invariant walk matrix $(M_\omega)_{s, t} = \omega(t s^{-1})$ associated to a
real weight function $\omega : G \to \mathbb{R}$. -/
def realRightWalkMatrix (ω : G → ℝ) : Matrix G G ℝ := Matrix.of fun s t ↦ ω (t * s⁻¹)

/-- Definitional formula for `RepresentationTheory.realRightWalkMatrix`. -/
theorem realRightWalkMatrix_def (ω : G → ℝ) :
    realRightWalkMatrix ω = Matrix.of fun s t ↦ ω (t * s⁻¹) := (rfl)

/-- Entry evaluation of `RepresentationTheory.realRightWalkMatrix`. -/
@[simp, grind =] theorem realRightWalkMatrix_apply (ω : G → ℝ) (s t : G) :
    realRightWalkMatrix ω s t = ω (t * s⁻¹) := (rfl)

/-- Matrix-vector action of `RepresentationTheory.realRightWalkMatrix`:
$(M_\omega u)(s) = \sum_{r \in G} \omega(r)\,u(r s)$. -/
theorem realRightWalkMatrix_mulVec [Fintype G] (ω u : G → ℝ) (s : G) :
    (realRightWalkMatrix ω).mulVec u s = ∑ r : G, ω r * u (r * s) := by
  rw [Matrix.mulVec]
  refine Fintype.sum_equiv (Equiv.mulRight s⁻¹) _ _ fun t ↦ ?_
  simp only [Equiv.coe_mulRight, realRightWalkMatrix_apply, inv_mul_cancel_right]

/-- Complexifying `realRightWalkMatrix ω` yields `rightWalkMatrix (fun g ↦ (ω g : ℂ))`. -/
@[simp, grind =] theorem map_realRightWalkMatrix_ofReal (ω : G → ℝ) :
    (realRightWalkMatrix ω).map Complex.ofReal = rightWalkMatrix (fun g ↦ (ω g : ℂ)) := by
  ext s t; simp [realRightWalkMatrix_apply, rightWalkMatrix_apply]

/-- For a symmetric real weight ($\omega(g^{-1}) = \omega(g)$), `realRightWalkMatrix ω` is
Hermitian (symmetric). -/
theorem isHermitian_realRightWalkMatrix {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g) :
    (realRightWalkMatrix ω).IsHermitian := by
  refine Matrix.IsHermitian.ext fun s t ↦ ?_
  simp only [realRightWalkMatrix_apply, star_trivial]
  rw [show s * t⁻¹ = (t * s⁻¹)⁻¹ by group, hinv]

/-- For a conjugate-symmetric complex weight ($\overline{\nu(g^{-1})} = \nu(g)$),
`rightWalkMatrix ν` is Hermitian. -/
theorem isHermitian_rightWalkMatrix_of_star_inv {ν : G → ℂ} (hstar : ∀ g : G, star (ν g⁻¹) = ν g) :
    (rightWalkMatrix ν).IsHermitian := by
  refine Matrix.IsHermitian.ext fun s t ↦ ?_
  simp only [rightWalkMatrix_apply]; rw [show s * t⁻¹ = (t * s⁻¹)⁻¹ by group, hstar]

section RegularOp

variable [Fintype G]

/-- The left-convolution regular Cayley walk operator
$(T_\omega f)(g) = \sum_{s \in G} \omega(s)\,f(s^{-1} g)$ on $G \to \mathbb{C}$. -/
def regularWalkOp (ω : G → ℂ) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f g := ∑ s : G, ω s * f (s⁻¹ * g)
  map_add' f₁ f₂ := by funext g; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext g; simp [Finset.mul_sum, mul_left_comm]

/-- Definitional formula for `RepresentationTheory.regularWalkOp`. -/
theorem regularWalkOp_def (ω : G → ℂ) :
    ⇑(regularWalkOp ω) = fun f g ↦ ∑ s : G, ω s * f (s⁻¹ * g) := (rfl)

/-- Pointwise evaluation of `RepresentationTheory.regularWalkOp`. -/
@[simp, grind =] theorem regularWalkOp_apply (ω : G → ℂ) (f : G → ℂ) (g : G) :
    regularWalkOp ω f g = ∑ s : G, ω s * f (s⁻¹ * g) := (rfl)

/-- When $\omega(s^{-1}) = \omega(s)$, `regularWalkOp ω` agrees with
`Matrix.toLin' (rightWalkMatrix ω)`. -/
theorem regularWalkOp_eq_toLin'_rightWalkMatrix [DecidableEq G] {ω : G → ℂ}
    (hinv : ∀ s : G, ω s⁻¹ = ω s) :
    regularWalkOp ω = Matrix.toLin' (rightWalkMatrix ω) := by
  apply LinearMap.ext; intro f; funext g
  rw [regularWalkOp_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, rightWalkMatrix_mulVec]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun s ↦ ?_
  simp only [Equiv.inv_apply, hinv]

/-- On matrix coefficients of a unitary representation, `regularWalkOp ω` acts on the second
vector by the Fourier transform `fourierTransform ω π`. -/
theorem regularWalkOp_matrixCoeff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Representation ℂ G V) (hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (ω : G → ℂ) (u v : V) (g : G) :
    regularWalkOp ω (fun x ↦ ⟪π x u, v⟫_ℂ) g = ⟪π g u, fourierTransform ω π v⟫_ℂ := by
  rw [regularWalkOp_apply, fourierTransform_apply, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmul : π (s⁻¹ * g) u = π s⁻¹ (π g u) := by rw [map_mul, mul_apply_eq_comp]
  have hmove : ⟪π s⁻¹ (π g u), v⟫_ℂ = ⟪π g u, π s v⟫_ℂ := by
    have h := (hunit s (π s⁻¹ (π g u)) v).symm
    rwa [Representation.self_inv_apply] at h
  rw [hmul, hmove, inner_smul_right]

end RegularOp

end RealWalkAndRegularOp

/-! ### 2. Cayley Eigenvalues and Rockmore–Peter–Weyl Eigenbases -/

section CayleyEigenvalue

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- The Cayley eigenvalue $\lambda_\rho(\omega) = \frac{1}{\dim_{\mathbb{C}} V}
\sum_{g \in G} \omega(g)\,\chi_\rho(g)$ attached to a weight $\omega : G \to \mathbb{C}$ and
representation $\rho$. -/
noncomputable def cayleyEigenvalue (ω : G → ℂ) (ρ : Representation ℂ G V) : ℂ :=
  (∑ g : G, ω g * ρ.character g) / (Module.finrank ℂ V : ℂ)

/-- Definitional formula for `RepresentationTheory.cayleyEigenvalue`. -/
theorem cayleyEigenvalue_def (ω : G → ℂ) (ρ : Representation ℂ G V) :
    cayleyEigenvalue ω ρ = (∑ g : G, ω g * ρ.character g) / (Module.finrank ℂ V : ℂ) := (rfl)

/-- Equivalent representations have the same Cayley eigenvalue. -/
theorem cayleyEigenvalue_eq_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ω : G → ℂ) {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    cayleyEigenvalue ω ρ = cayleyEigenvalue ω σ := by
  rw [cayleyEigenvalue_def, cayleyEigenvalue_def, Representation.char_iso e,
    e.toLinearEquiv.finrank_eq]

/-- For the trivial representation on `ℂ`, the Cayley eigenvalue equals `weightedDegree ω`. -/
@[simp, grind =]
theorem cayleyEigenvalue_trivial (ω : G → ℂ) :
    cayleyEigenvalue ω (Representation.trivial ℂ G ℂ) = weightedDegree ω := by
  have hchar : ∀ g : G, (Representation.trivial ℂ G ℂ).character g = 1 := fun g ↦ by
    have h1 : Representation.trivial ℂ G ℂ g = LinearMap.id := LinearMap.ext fun _ ↦ rfl
    simp [Representation.character, h1]
  simp [cayleyEigenvalue_def, weightedDegree_def, hchar]

/-- Reformulation of `TauCeti.fourierTransform_of_isConjInvariant` using
`RepresentationTheory.cayleyEigenvalue`. -/
theorem fourierTransform_of_isConjInvariant_eq_cayleyEigenvalue [FiniteDimensional ℂ V]
    {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    fourierTransform f ρ = cayleyEigenvalue f ρ • LinearMap.id := by
  rw [fourierTransform_of_isConjInvariant hf ρ, cayleyEigenvalue_def]

/-- For an inversion-invariant weight $\omega(g^{-1}) = \omega(g)$, complex conjugation of the
Cayley eigenvalue conjugates the weight. -/
theorem star_cayleyEigenvalue_of_isSymmetric
    {ω : G → ℂ} (hinv : ∀ g : G, ω g⁻¹ = ω g) (ρ : Representation ℂ G V) :
    star (cayleyEigenvalue ω ρ) = cayleyEigenvalue (fun g ↦ star (ω g)) ρ := by
  rw [cayleyEigenvalue_def, cayleyEigenvalue_def, RCLike.star_def, map_div₀, map_sum,
    show (starRingEnd ℂ) (Module.finrank ℂ V : ℂ) = (Module.finrank ℂ V : ℂ) by simp]
  congr 1; refine (Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_).symm
  simp only [Equiv.inv_apply, map_mul, Representation.conj_char, hinv, inv_inv]

/-- A symmetric real weight ($\omega : G \to \mathbb{R}$ with $\omega(g^{-1}) = \omega(g)$) has
real Cayley eigenvalues ($\mathrm{Im}\,\lambda_\rho(\omega) = 0$). -/
theorem cayleyEigenvalue_im_eq_zero
    {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g) (ρ : Representation ℂ G V) :
    (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ).im = 0 := by
  have hinvC : ∀ g : G, (ω g⁻¹ : ℂ) = (ω g : ℂ) := fun g ↦ congrArg Complex.ofReal (hinv g)
  have hstar : star (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ) =
      cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ := by
    rw [star_cayleyEigenvalue_of_isSymmetric hinvC]; simp [RCLike.star_def]
  exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hstar)

/-- For a symmetric real weight, casting the real part of `cayleyEigenvalue` back to `ℂ` recovers
`cayleyEigenvalue`. -/
theorem ofReal_re_cayleyEigenvalue
    {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g) (ρ : Representation ℂ G V) :
    ((cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ).re : ℂ) =
      cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ :=
  Complex.ext rfl (by simp [cayleyEigenvalue_im_eq_zero hinv ρ])

end CayleyEigenvalue

section RockmorePeterWeyl

variable {G : Type*} [Group G]

/-- Transport any finite-dimensional irreducible complex representation of a finite group to an
equivalent unitary representation on `EuclideanSpace ℂ (Fin d)`. -/
private lemma exists_unitary_equiv {V : Type*} [Finite G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    ∃ σ : Representation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ V))),
      σ.IsIrreducible ∧ (∀ g u v, ⟪σ g u, σ g v⟫_ℂ = ⟪u, v⟫_ℂ) ∧ Nonempty (ρ.Equiv σ) := by
  let d := Module.finrank ℂ V
  let e₀ : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    (Module.finBasis ℂ V).equiv (EuclideanSpace.basisFun (Fin d) ℂ).toBasis (Equiv.refl _)
  let π₀ : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin d)) :=
    ContRepresentation.ofMonoidHom
      { toFun g := LinearMap.toContinuousLinearMap (e₀.conj (ρ g))
        map_one' := by ext x; simp
        map_mul' g h := by ext x; simp }
  obtain ⟨e₁, he₁⟩ := ContRepresentation.exists_isUnitary_congr_of_finite π₀
  let σ : Representation ℂ G (EuclideanSpace ℂ (Fin d)) :=
    (ContinuousLinearEquiv.congr e₁ π₀).toRepresentation
  have hσ_eq : ∀ g v, e₁ (e₀ (ρ g v)) = σ g (e₁ (e₀ v)) := fun g v ↦ by
    have hint := (π₀.congrEquiv e₁).toContIntertwiningMap.isIntertwining g (e₀ v)
    simp only [ContRepresentation.Equiv.coe_toContIntertwiningMap,
      ContRepresentation.congrEquiv_apply] at hint
    change e₁ (e₀ (ρ g v)) = (e₁.congr π₀) g (e₁ (e₀ v)); rw [← hint]; congr 1
    change e₀ (ρ g v) = LinearMap.toContinuousLinearMap (e₀.conj (ρ g)) (e₀ v); simp
  let φ : ρ.Equiv σ := Representation.Equiv.mk (e₀.trans e₁.toLinearEquiv) fun g ↦
    LinearMap.ext fun v ↦ hσ_eq g v
  exact ⟨σ, Representation.isIrreducible_of_linearEquiv φ.toLinearEquiv hσ_eq hρ,
    fun g u v ↦ he₁.inner_map_map g u v, ⟨φ⟩⟩

variable [Fintype G]

/-- **Rockmore–Peter–Weyl eigenvector identity**: for any irreducible complex representation
$\pi$ on an inner-product space (in particular, any unitary irreducible representation) and any
conjugation-invariant weight $\omega : G \to \mathbb{C}$, every conjugate matrix coefficient
$g \mapsto \overline{\langle \pi(g) u, v \rangle}$ is an eigenvector of
`Matrix.toLin' (rightWalkMatrix ω)` with eigenvalue `cayleyEigenvalue ω π`. -/
theorem star_matrixCoeff_mem_eigenspace_rightWalkMatrix [DecidableEq G]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ G V) [π.IsIrreducible]
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (u v : V) :
    (fun g ↦ star ⟪π g u, v⟫_ℂ) ∈
      Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix ω)) (cayleyEigenvalue ω π) := by
  rw [Module.End.mem_eigenspace_iff]; funext g
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, rightWalkMatrix_mulVec, Pi.smul_apply,
    smul_eq_mul]
  have hsum : ∑ r : G, ω r * star ⟪π (r * g) u, v⟫_ℂ = ⟪v, fourierTransform ω π (π g u)⟫_ℂ := by
    rw [fourierTransform_apply, inner_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.star_def, inner_conj_symm, map_mul, mul_apply_eq_comp, inner_smul_right]
  rw [hsum, fourierTransform_of_isConjInvariant_eq_cayleyEigenvalue hconj π,
    LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, RCLike.star_def, inner_conj_symm]

private lemma sum_finrank_sq_eq_card
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ∑ i : ι, (Module.finrank ℂ (V i)) ^ 2 = Fintype.card G := by
  have h1 := ClassFunction.card_conjClass_mul_sum_char_mul_char_inv ρ hind hcard (1 : G) (1 : G)
  have hcarrier : (ConjClasses.mk (1 : G)).carrier = {1} := by ext y; simp
  have hcard1 : (Nat.card (ConjClasses.mk (1 : G)).carrier : ℂ) = 1 := by rw [hcarrier]; simp
  rw [hcard1, one_mul, inv_one, ite_eq_left (IsConj.refl 1), Nat.card_eq_fintype_card] at h1
  have hsum : ((∑ i : ι, (Module.finrank ℂ (V i)) ^ 2 : ℕ) : ℂ) = (Fintype.card G : ℂ) := by
    push_cast; simpa [Representation.char_one, sq] using h1
  exact Nat.cast_injective hsum

private noncomputable def rockmorePeterWeylBasis [DecidableEq G]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [hρ : ∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    {b : Module.Basis (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)))
        ℂ (G → ℂ) //
      ∀ i a c, Matrix.toLin' (rightWalkMatrix ω) (b ⟨i, a, c⟩) =
        cayleyEigenvalue ω (ρ i) • b ⟨i, a, c⟩} := by
  classical
  let _ : Finite G := inferInstance
  let σ : ∀ i, Representation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ (V i)))) :=
    fun i ↦ (exists_unitary_equiv (ρ i)).choose
  have hspec (i : ι) := (exists_unitary_equiv (ρ i)).choose_spec
  have hσ_irr (i : ι) : (σ i).IsIrreducible := (hspec i).1
  have hσ_unit (i : ι) := (hspec i).2.1
  have hσ_equiv (i : ι) := (hspec i).2.2
  have hσ_ind : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)) := fun i j hij ↦
    ⟨fun e ↦ (hind hij).elim ((hσ_equiv i).some.trans (e.trans (hσ_equiv j).some.symm))⟩
  let eb (i : ι) := EuclideanSpace.basisFun (Fin (Module.finrank ℂ (V i))) ℂ
  let ψ (x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i))) : G → ℂ :=
    fun g ↦ star ⟪σ x.1 g (eb x.1 x.2.1), eb x.1 x.2.2⟫_ℂ
  have hψ_entry (i : ι) (a c : Fin (Module.finrank ℂ (V i))) (s : G) :
      ψ ⟨i, a, c⟩ s = LinearMap.toMatrix (eb i).toBasis (eb i).toBasis (σ i s) c a := by
    simp only [ψ, RCLike.star_def, inner_conj_symm, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  have hli : LinearIndependent ℂ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨i, a, b⟩
    have hpair : (Fintype.card G : ℂ)⁻¹ *
        ∑ s : G, (∑ y : Σ j : ι, Fin (Module.finrank ℂ (V j)) × Fin (Module.finrank ℂ (V j)),
          c y * ψ y s) * star (ψ ⟨i, a, b⟩ s) = 0 := by
      have hzero : ∀ s : G, (∑ y, c y * ψ y s) = 0 := fun s ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc s
      simp [hzero]
    rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul .., Finset.sum_comm, Finset.mul_sum] at hpair
    have hterm : ∀ y : Σ j : ι, Fin (Module.finrank ℂ (V j)) × Fin (Module.finrank ℂ (V j)),
        (Fintype.card G : ℂ)⁻¹ * ∑ s : G, c y * ψ y s * star (ψ ⟨i, a, b⟩ s) =
          if y = ⟨i, a, b⟩ then c ⟨i, a, b⟩ * (Module.finrank ℂ (V i) : ℂ)⁻¹ else 0 := by
      rintro ⟨j, c', d'⟩
      have hmul : ∑ s : G, c ⟨j, c', d'⟩ * ψ ⟨j, c', d'⟩ s * star (ψ ⟨i, a, b⟩ s) =
          c ⟨j, c', d'⟩ * ∑ s : G, ψ ⟨j, c', d'⟩ s * star (ψ ⟨i, a, b⟩ s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hmul, mul_left_comm]
      have horth := schur_orthogonality_matrix_entry_unitary (G := G) σ hσ_ind hσ_unit eb
        (i := j) (j := i) d' c' b a
      have heq_sum : ∑ s : G, LinearMap.toMatrix (eb j).toBasis (eb j).toBasis (σ j s) d' c' *
            star (LinearMap.toMatrix (eb i).toBasis (eb i).toBasis (σ i s) b a) =
          ∑ s : G, ψ ⟨j, c', d'⟩ s * star (ψ ⟨i, a, b⟩ s) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [← hψ_entry, ← hψ_entry]
      rw [heq_sum] at horth; rw [horth]
      by_cases hji : j = i
      · subst hji
        simp only [dite_true, finrank_euclideanSpace_fin]
        by_cases hbd : d' = b ∧ c' = a
        · obtain ⟨rfl, rfl⟩ := hbd; simp
        · have hne : (⟨j, c', d'⟩ : Σ k : ι,
              Fin (Module.finrank ℂ (V k)) × Fin (Module.finrank ℂ (V k))) ≠ ⟨j, a, b⟩ := by
            intro heq; have hp := eq_of_heq (Sigma.ext_iff.mp heq).2
            exact hbd ⟨(Prod.ext_iff.mp hp).2, (Prod.ext_iff.mp hp).1⟩
          rw [ite_eq_right hbd, ite_eq_right hne, mul_zero]
      · have hne : (⟨j, c', d'⟩ : Σ k : ι,
            Fin (Module.finrank ℂ (V k)) × Fin (Module.finrank ℂ (V k))) ≠ ⟨i, a, b⟩ :=
          fun heq ↦ hji (Sigma.ext_iff.mp heq).1
        rw [dite_eq_right hji, ite_eq_right hne, mul_zero]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right
      (inv_ne_zero (Representation.IsIrreducible.natCast_finrank_ne_zero (ρ := ρ i) (hρ i)))
  have hcard_eq : Fintype.card
      (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i))) =
      Module.finrank ℂ (G → ℂ) := by
    rw [Module.finrank_pi, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
    exact sum_finrank_sq_eq_card ρ hind hcard
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' ψ hli hcard_eq, fun i a c ↦ ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  have heig := star_matrixCoeff_mem_eigenspace_rightWalkMatrix (σ i) hconj (eb i a) (eb i c)
  rw [Module.End.mem_eigenspace_iff, ← cayleyEigenvalue_eq_of_equiv ω (hσ_equiv i).some] at heig
  exact heig

private lemma card_sigma_fiber_eq_sum_sq {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {α : Type*} [DecidableEq α] (f : ι → α) (μ : α) :
    Fintype.card {x : Σ i : ι, Fin (d i) × Fin (d i) // f x.1 = μ} =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ f i = μ), d i ^ 2 := by
  have hcard_sub : Fintype.card {x : Σ i : ι, Fin (d i) × Fin (d i) // f x.1 = μ} =
      Fintype.card (Σ i : {i : ι // f i = μ}, Fin (d i.val) × Fin (d i.val)) :=
    Fintype.card_congr ⟨fun ⟨⟨i, ac⟩, hi⟩ ↦ ⟨⟨i, hi⟩, ac⟩, fun ⟨⟨i, hi⟩, ac⟩ ↦ ⟨⟨i, ac⟩, hi⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [hcard_sub, Fintype.card_sigma,
    ← Finset.sum_subtype (Finset.univ.filter (fun i : ι ↦ f i = μ))
      (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
      (fun i ↦ Fintype.card (Fin (d i) × Fin (d i)))]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private lemma sum_filter_sq_pos_iff {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) {α : Type*} [DecidableEq α] (f : ι → α) (μ : α) :
    (0 < ∑ i ∈ Finset.univ.filter (fun i : ι ↦ f i = μ), d i ^ 2) ↔ ∃ i : ι, f i = μ := by
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra! hne
    have hfilt : Finset.univ.filter (fun i : ι ↦ f i = μ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ hne i
    simp [hfilt] at hpos
  · exact lt_of_lt_of_le (sq_pos_of_pos (hd i)) (Finset.single_le_sum
      (fun j _ ↦ Nat.zero_le (d j ^ 2)) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

/-- **Rockmore–Peter–Weyl eigenspace multiplicity formula**: for any conjugation-invariant
complex weight $\omega : G \to \mathbb{C}$ and any complete family $\{\rho_i\}_{i \in \iota}$ of
pairwise inequivalent finite-dimensional irreducible complex representations of $G$, the
$\mu$-eigenspace of `Matrix.toLin' (rightWalkMatrix ω)` has dimension
$\sum_{\lambda_{\rho_i}(\omega) = \mu} (\dim_{\mathbb{C}} V_i)^2$. -/
theorem finrank_eigenspace_rightWalkMatrix [DecidableEq G]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix ω)) μ) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ cayleyEigenvalue ω (ρ i) = μ),
        (Module.finrank ℂ (V i)) ^ 2 := by
  obtain ⟨b, hb⟩ := rockmorePeterWeylBasis ρ hind hcard hconj
  have hfe : ∀ x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)),
      Matrix.toLin' (rightWalkMatrix ω) (b x) = cayleyEigenvalue ω (ρ x.1) • b x :=
    fun ⟨i, a, c⟩ ↦ hb i a c
  classical
  rw [b.finrank_eigenspace_eq_card hfe μ, Nat.card_eq_fintype_card]
  exact card_sigma_fiber_eq_sum_sq (fun i ↦ cayleyEigenvalue ω (ρ i)) μ

/-- **Exact eigenvalue characterization for normal Cayley operators**: for conjugation-invariant
$\omega : G \to \mathbb{C}$, $\mu \in \mathbb{C}$ is an eigenvalue of
`Matrix.toLin' (rightWalkMatrix ω)` if and only if $\mu = \lambda_{\rho_i}(\omega)$ for some
irreducible representation $\rho_i$ in a complete family. -/
theorem hasEigenvalue_rightWalkMatrix_iff_of_isConjInvariant [DecidableEq G]
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [hρ : ∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix ω)) μ ↔
      ∃ i : ι, cayleyEigenvalue ω (ρ i) = μ := by
  classical
  have hfin : Finite ι := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℂ),
    finrank_eigenspace_rightWalkMatrix ρ hind hcard hconj μ]
  exact sum_filter_sq_pos_iff (fun i ↦ Representation.IsIrreducible.finrank_pos (hρ i))
    (fun i ↦ cayleyEigenvalue ω (ρ i)) μ

/-- **Exact complex spectrum of normal Cayley matrices**: for conjugation-invariant
$\omega : G \to \mathbb{C}$, `spectrum ℂ (rightWalkMatrix ω)` equals the range of the Cayley
eigenvalues across a complete family of irreducible representations. -/
theorem spectrum_rightWalkMatrix_of_isConjInvariant [DecidableEq G]
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    spectrum ℂ (rightWalkMatrix ω) = Set.range (fun i : ι ↦ cayleyEigenvalue ω (ρ i)) := by
  ext μ
  rw [← Matrix.spectrum_mulVecLin, ← Matrix.toLin'_apply',
    ← Module.End.hasEigenvalue_iff_mem_spectrum,
    hasEigenvalue_rightWalkMatrix_iff_of_isConjInvariant ρ hind hcard hconj μ]
  rfl

/-- **Complex Rockmore–Peter–Weyl eigenbasis**: for any conjugation-invariant
$\omega : G \to \mathbb{C}$, $G \to \mathbb{C}$ admits a $\mathbb{C}$-basis indexed by
$\Sigma_{i \in \iota}\, \mathrm{Fin}\,d_i \times \mathrm{Fin}\,d_i$ of eigenvectors of
`Matrix.toLin' (rightWalkMatrix ω)` with eigenvalues `cayleyEigenvalue ω (ρ i)`. -/
theorem exists_complex_eigenbasis_rightWalkMatrix [DecidableEq G]
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    ∃ b : Module.Basis (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)))
        ℂ (G → ℂ),
      ∀ i a c, Matrix.toLin' (rightWalkMatrix ω) (b ⟨i, a, c⟩) =
        cayleyEigenvalue ω (ρ i) • b ⟨i, a, c⟩ := by
  have hfin : Finite ι := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  let _ : Fintype ι := Fintype.ofFinite ι
  exact ⟨(rockmorePeterWeylBasis ρ hind hcard hconj).val,
    (rockmorePeterWeylBasis ρ hind hcard hconj).property⟩

end RockmorePeterWeyl

/-! ### 3. Real-Eigenbasis Spectral Theorem and Complexification Transfer -/

section RealSpectral

/-- **Complexification eigenspace dimension transfer**: for any real matrix $M \in M_G(\mathbb{R})$
and real $\mu \in \mathbb{R}$, the $\mu$-eigenspace of $M$ over $\mathbb{R}$ and of
$M_{\mathbb{C}}$ over $\mathbb{C}$ have the same dimension. -/
theorem finrank_eigenspace_realMatrix_map_ofReal {G : Type*} [Fintype G] [DecidableEq G]
    (M : Matrix G G ℝ) (μ : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (M.map Complex.ofReal)) (μ : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' M) μ) := by
  let Eℝ := Module.End.eigenspace (Matrix.toLin' M) μ
  let Eℂ := Module.End.eigenspace (Matrix.toLin' (M.map Complex.ofReal)) (μ : ℂ)
  let liftVec (v : G → ℝ) : G → ℂ := fun g ↦ (v g : ℂ)
  have hmem_lift : ∀ v ∈ Eℝ, liftVec v ∈ Eℂ := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    funext g
    have hmul : (Matrix.toLin' (M.map Complex.ofReal) (liftVec v)) g =
        ((Matrix.toLin' M v g : ℝ) : ℂ) := by
      simp [Matrix.mulVec, dotProduct, liftVec]
    rw [hmul, congrFun hv g]; simp [liftVec]
  let b := Module.finBasis ℝ Eℝ
  let bℂ (k : Fin (Module.finrank ℝ Eℝ)) : Eℂ :=
    ⟨liftVec (b k).val, hmem_lift (b k).val (b k).property⟩
  have hli : LinearIndependent ℂ bℂ := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hc_val : ∑ j : Fin (Module.finrank ℝ Eℝ), c j • liftVec (b j).val = 0 := by
      simpa [bℂ] using congrArg Subtype.val hc
    have hre_sum : ∑ j : Fin (Module.finrank ℝ Eℝ), (c j).re • b j = 0 := by
      apply Subtype.ext; funext g
      simpa [Finset.sum_apply, liftVec, Complex.add_re, Complex.mul_re] using
        congrArg Complex.re (congrFun hc_val g)
    have him_sum : ∑ j : Fin (Module.finrank ℝ Eℝ), (c j).im • b j = 0 := by
      apply Subtype.ext; funext g
      simpa [Finset.sum_apply, liftVec, Complex.add_im, Complex.mul_im] using
        congrArg Complex.im (congrFun hc_val g)
    exact Complex.ext (Fintype.linearIndependent_iff.mp b.linearIndependent _ hre_sum k)
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ him_sum k)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range bℂ) := fun w _ ↦ by
    have hw : (M.map Complex.ofReal) *ᵥ w.val = (μ : ℂ) • w.val := by
      simpa using Module.End.mem_eigenspace_iff.mp w.property
    let wRe : G → ℝ := fun g ↦ (w.val g).re
    let wIm : G → ℝ := fun g ↦ (w.val g).im
    have hwRe_mem : wRe ∈ Eℝ := by
      rw [Module.End.mem_eigenspace_iff]; funext g
      simpa [Matrix.mulVec, dotProduct, wRe] using
        congrArg Complex.re (congrFun hw g)
    have hwIm_mem : wIm ∈ Eℝ := by
      rw [Module.End.mem_eigenspace_iff]; funext g
      simpa [Matrix.mulVec, dotProduct, wIm] using
        congrArg Complex.im (congrFun hw g)
    let wReSub : Eℝ := ⟨wRe, hwRe_mem⟩
    let wImSub : Eℝ := ⟨wIm, hwIm_mem⟩
    have hw_eq : w = ∑ k : Fin (Module.finrank ℝ Eℝ),
        ((b.repr wReSub k : ℂ) + Complex.I * (b.repr wImSub k : ℂ)) • bℂ k := by
      apply Subtype.ext; funext g
      have hre_sum : wRe = ∑ k, b.repr wReSub k • (b k).val := by
        have hsr := congrArg Subtype.val (b.sum_repr wReSub).symm; rwa [Submodule.coe_sum] at hsr
      have him_sum : wIm = ∑ k, b.repr wImSub k • (b k).val := by
        have hsr := congrArg Subtype.val (b.sum_repr wImSub).symm; rwa [Submodule.coe_sum] at hsr
      have hre_g : wRe g = ∑ k, b.repr wReSub k * (b k).val g := by
        simpa [Finset.sum_apply] using congrFun hre_sum g
      have him_g : wIm g = ∑ k, b.repr wImSub k * (b k).val g := by
        simpa [Finset.sum_apply] using congrFun him_sum g
      calc w.val g = (wRe g : ℂ) + Complex.I * (wIm g : ℂ) := by
            apply Complex.ext <;> simp [wRe, wIm]
        _ = (∑ k, ((b.repr wReSub k : ℂ) + Complex.I * (b.repr wImSub k : ℂ)) *
              liftVec (b k).val g) := by
            rw [hre_g, him_g, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [liftVec, add_mul]; ring
        _ = (∑ k, ((b.repr wReSub k : ℂ) + Complex.I * (b.repr wImSub k : ℂ)) • bℂ k).val g := by
            simp [bℂ, Finset.sum_apply]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simpa [Eℂ, Eℝ] using (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)).trans
    (Fintype.card_fin _)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Real Cayley eigenspace multiplicity formula**: for a symmetric conjugation-invariant real
weight $\omega : G \to \mathbb{R}$, the $\mu$-eigenspace of
`Matrix.toLin' (realRightWalkMatrix ω)` has real dimension
$\sum_{\mathrm{Re}(\lambda_{\rho_i}(\omega)) = \mu} (\dim_{\mathbb{C}} V_i)^2$. -/
theorem finrank_eigenspace_realRightWalkMatrix
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g)
    (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix ω)) μ) =
      ∑ i ∈ Finset.univ.filter
          (fun i ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re = μ),
        (Module.finrank ℂ (V i)) ^ 2 := by
  have hconjC : ∀ s t : G, ((ω (t * s * t⁻¹) : ℝ) : ℂ) = ((ω s : ℝ) : ℂ) :=
    fun s t ↦ congrArg Complex.ofReal (hconj s t)
  rw [← finrank_eigenspace_realMatrix_map_ofReal, map_realRightWalkMatrix_ofReal,
    finrank_eigenspace_rightWalkMatrix ρ hind hcard hconjC (μ : ℂ)]
  refine Finset.sum_congr (by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [← ofReal_re_cayleyEigenvalue hinv (ρ i)]
    rw [Complex.ofReal_inj]) fun _ _ ↦ rfl

/-- **Real eigenvalue characterization**: for symmetric conjugation-invariant
$\omega : G \to \mathbb{R}$, $\mu \in \mathbb{R}$ is an eigenvalue of
`Matrix.toLin' (realRightWalkMatrix ω)` if and only if $\mu = \mathrm{Re}\,\lambda_{\rho_i}(\omega)$
for some irreducible $\rho_i$. -/
theorem hasEigenvalue_realRightWalkMatrix_iff
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [hρ : ∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g)
    (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (realRightWalkMatrix ω)) μ ↔
      ∃ i : ι, (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re = μ := by
  have hfin : Finite ι := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℝ),
    finrank_eigenspace_realRightWalkMatrix ρ hind hcard hinv hconj μ]
  exact sum_filter_sq_pos_iff (fun i ↦ Representation.IsIrreducible.finrank_pos (hρ i))
    (fun i ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re) μ

/-- **Exact real spectrum of symmetric normal Cayley matrices**: for symmetric conjugation-invariant
$\omega : G \to \mathbb{R}$, `spectrum ℝ (realRightWalkMatrix ω)` equals the range of the real
Cayley eigenvalues across any complete family of complex irreducibles. -/
theorem spectrum_realRightWalkMatrix
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g)
    (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    spectrum ℝ (realRightWalkMatrix ω) =
      Set.range (fun i : ι ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re) := by
  ext μ
  rw [← Matrix.spectrum_mulVecLin, ← Matrix.toLin'_apply',
    ← Module.End.hasEigenvalue_iff_mem_spectrum,
    hasEigenvalue_realRightWalkMatrix_iff ρ hind hcard hinv hconj μ]
  rfl

/-- **Real orthonormal eigenbasis of a symmetric normal Cayley operator**: for symmetric
conjugation-invariant $\omega : G \to \mathbb{R}$, `EuclideanSpace ℝ G` admits a real
orthonormal basis indexed by $\Sigma_{i \in \iota}\, \mathrm{Fin}\,d_i \times \mathrm{Fin}\,d_i$
consisting of eigenvectors of `Matrix.toLin' (realRightWalkMatrix ω)` with eigenvalues
$\mathrm{Re}\,\lambda_{\rho_i}(\omega)$. -/
theorem exists_real_orthonormal_eigenbasis_realRightWalkMatrix
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g)
    (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    ∃ b : OrthonormalBasis
        (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)))
        ℝ (EuclideanSpace ℝ G),
      ∀ i a c, Matrix.toLin' (realRightWalkMatrix ω) ⇑(b ⟨i, a, c⟩) =
        (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re • ⇑(b ⟨i, a, c⟩) := by
  classical
  let hA := isHermitian_realRightWalkMatrix hinv
  let eb := hA.eigenvectorBasis; let ev := hA.eigenvalues
  let B : Module.Basis G ℝ (G → ℝ) := eb.toBasis.map (WithLp.linearEquiv 2 ℝ (G → ℝ))
  have hB_eig : ∀ k : G, Matrix.toLin' (realRightWalkMatrix ω) (B k) = ev k • B k := fun k ↦ by
    simpa [B] using hA.mulVec_eigenvectorBasis k
  let evCay (x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i))) : ℝ :=
    (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ x.1)).re
  have hcard_fiber : ∀ μ : ℝ, Fintype.card
      {x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)) // evCay x = μ} =
      Fintype.card {k : G // ev k = μ} := fun μ ↦ by
    have hB_card := B.finrank_eigenspace_eq_card hB_eig μ
    rw [Nat.card_eq_fintype_card] at hB_card
    rw [← hB_card, finrank_eigenspace_realRightWalkMatrix ρ hind hcard hinv hconj μ]
    exact card_sigma_fiber_eq_sum_sq (fun i ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re) μ
  let e_fiber (μ : ℝ) :
      {x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)) // evCay x = μ} ≃
        {k : G // ev k = μ} := Fintype.equivOfCardEq (hcard_fiber μ)
  let e : (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i))) ≃ G :=
    (Equiv.sigmaFiberEquiv evCay).symm.trans
      ((Equiv.sigmaCongrRight e_fiber).trans (Equiv.sigmaFiberEquiv ev))
  have he_ev : ∀ x, hA.eigenvalues (e x) = evCay x := fun x ↦ (e_fiber (evCay x) ⟨x, rfl⟩).property
  refine ⟨eb.reindex e.symm, fun i a c ↦ ?_⟩
  have hre : ⇑((eb.reindex e.symm) ⟨i, a, c⟩) = ⇑(eb (e ⟨i, a, c⟩)) := by
    simp [OrthonormalBasis.reindex_apply]
  rw [hre, Matrix.toLin'_apply', Matrix.mulVecLin_apply, hA.mulVec_eigenvectorBasis,
    he_ev ⟨i, a, c⟩]

/-- **Real function-space eigenbasis of a symmetric normal Cayley operator**: for symmetric
conjugation-invariant $\omega : G \to \mathbb{R}$, $G \to \mathbb{R}$ admits an $\mathbb{R}$-basis
indexed by $\Sigma_{i \in \iota}\, \mathrm{Fin}\,d_i \times \mathrm{Fin}\,d_i$ consisting of
pairwise orthogonal eigenvectors of `Matrix.toLin' (realRightWalkMatrix ω)` with eigenvalues
$\mathrm{Re}\,\lambda_{\rho_i}(\omega)$. -/
theorem exists_real_eigenbasis_realRightWalkMatrix
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℝ} (hinv : ∀ g : G, ω g⁻¹ = ω g)
    (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    ∃ b : Module.Basis
        (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i))) ℝ (G → ℝ),
      (∀ i a c, Matrix.toLin' (realRightWalkMatrix ω) (b ⟨i, a, c⟩) =
        (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re • b ⟨i, a, c⟩) ∧
      (∀ x y, x ≠ y → dotProduct (b x) (b y) = 0) ∧
      (∀ x, dotProduct (b x) (b x) = 1) := by
  have hfin : Finite ι := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ob, hob⟩ := exists_real_orthonormal_eigenbasis_realRightWalkMatrix ρ hind hcard hinv hconj
  let b := ob.toBasis.map (WithLp.linearEquiv 2 ℝ (G → ℝ))
  refine ⟨b, fun i a c ↦ by simpa [b] using hob i a c, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [← ob.inner_eq_zero hxy, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [b]
  · rw [← ob.inner_eq_one x, EuclideanSpace.inner_eq_star_dotProduct]; simp [b]

end RealSpectral

/-! ### 4. Integer-Weight Cayley Spectrum Integrality -/

section Integrality

/-- If a real eigenvalue $\mu \in \mathbb{R}$ of an integer matrix `A.map Int.cast` is rational,
then $\mu$ is an integer. -/
theorem exists_int_eq_of_hasEigenvalue_matrix_int {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℤ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Int.cast)) μ)
    (hq : μ ∈ Set.range ((↑) : ℚ → ℝ)) : ∃ m : ℤ, (m : ℝ) = μ := by
  obtain ⟨q, rfl⟩ := hq
  have hIntℝ : IsIntegral ℤ (q : ℝ) := Matrix.isIntegral_of_hasEigenvalue_map hμ
  have hIntℚ : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℝ)).mp hIntℝ
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hIntℚ
  exact ⟨m, by simpa using congrArg ((↑) : ℚ → ℝ) hm⟩

/-- For an integer-valued conjugation-invariant weight $\omega : G \to \mathbb{Z}$ and any
finite-dimensional irreducible complex representation $\rho$, the Cayley eigenvalue
`cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_cayleyEigenvalue_int {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ω : G → ℤ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s)
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    IsIntegral ℤ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ) := by
  classical
  let A : Matrix G G ℤ := Matrix.of fun s t ↦ ω (t * s⁻¹)
  have hA : A.map (algebraMap ℤ ℂ) = rightWalkMatrix (fun g ↦ (ω g : ℂ)) := by
    ext s t; simp [A, rightWalkMatrix_apply]
  have hFT := fourierTransform_of_isConjInvariant_eq_cayleyEigenvalue
    (f := fun g ↦ (ω g : ℂ)) (fun s t ↦ congrArg (Int.cast : ℤ → ℂ) (hconj s t)) ρ
  have heigF : Module.End.HasEigenvalue (fourierTransform (fun g ↦ (ω g : ℂ)) ρ)
      (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ) := by
    have : Nontrivial V := hρ.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by rw [hFT]; simp, hv⟩
  have heigW := hasEigenvalue_rightWalkMatrix_of_fourierTransform (fun g ↦ (ω g : ℂ)) ρ heigF
  rw [← hA] at heigW; exact Matrix.isIntegral_of_hasEigenvalue_map heigW

/-- If the Cayley eigenvalue of an integer-valued conjugation-invariant weight
$\omega : G \to \mathbb{Z}$ at an irreducible $\rho$ is rational, then it is an integer. -/
theorem exists_int_eq_cayleyEigenvalue_int_of_rat {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ω : G → ℤ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hq : cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ ∈ Set.range ((↑) : ℚ → ℂ)) :
    ∃ m : ℤ, (m : ℂ) = cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ := by
  obtain ⟨q, hq_eq⟩ := hq
  have hIntℂ : IsIntegral ℤ (q : ℂ) := by rw [hq_eq]; exact isIntegral_cayleyEigenvalue_int hconj ρ
  have hIntℚ : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp hIntℂ
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hIntℚ
  exact ⟨m, by rw [← hq_eq]; simpa using congrArg ((↑) : ℚ → ℂ) hm⟩

/-- Every rational element of the real spectrum
`spectrum ℝ (realRightWalkMatrix (fun g ↦ (ω g : ℝ)))` for an integer weight
$\omega : G \to \mathbb{Z}$ is an integer. -/
theorem exists_int_eq_of_mem_spectrum_realRightWalkMatrix_int {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] (ω : G → ℤ) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (realRightWalkMatrix (fun g ↦ (ω g : ℝ))))
    (hq : μ ∈ Set.range ((↑) : ℚ → ℝ)) : ∃ m : ℤ, (m : ℝ) = μ := by
  let A : Matrix G G ℤ := Matrix.of fun s t ↦ ω (t * s⁻¹)
  have hA : A.map Int.cast = realRightWalkMatrix (fun g ↦ (ω g : ℝ)) := by
    ext s t; simp [A, realRightWalkMatrix_apply]
  rw [← hA, ← Matrix.spectrum_mulVecLin, ← Matrix.toLin'_apply',
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  exact exists_int_eq_of_hasEigenvalue_matrix_int A hμ hq

/-- If a finite-dimensional irreducible complex representation $\rho$ has rational-valued character,
then for every integer-valued conjugation-invariant weight $\omega : G \to \mathbb{Z}$, its Cayley
eigenvalue `cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ` is an integer. -/
theorem exists_int_eq_cayleyEigenvalue_of_rat_char {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ω : G → ℤ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hchar : ∀ g : G, ρ.character g ∈ Set.range ((↑) : ℚ → ℂ)) :
    ∃ m : ℤ, (m : ℂ) = cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ := by
  choose c hc using hchar
  refine exists_int_eq_cayleyEigenvalue_int_of_rat hconj ρ
    ⟨(∑ g : G, (ω g : ℚ) * c g) / (Module.finrank ℂ V : ℚ), ?_⟩
  rw [cayleyEigenvalue_def]; push_cast; simp only [hc]

end Integrality

/-! ### 5. Complete `[Nontrivial]` Witnesses on $S_3$ and $C_3$ -/

section CyclicThreeWitness

/-- A non-symmetric conjugation-invariant weight on `Multiplicative (ZMod 3)`, supported at the
generator `Multiplicative.ofAdd 1`. -/
noncomputable def zmodThreeWeight : Multiplicative (ZMod 3) → ℂ :=
  Pi.single (Multiplicative.ofAdd 1) 1

/-- Definitional formula for `RepresentationTheory.zmodThreeWeight`. -/
theorem zmodThreeWeight_def :
    zmodThreeWeight = Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℂ) := (rfl)

/-- Pointwise evaluation of `RepresentationTheory.zmodThreeWeight`. -/
@[simp, grind =] theorem zmodThreeWeight_apply (x : Multiplicative (ZMod 3)) :
    zmodThreeWeight x = if x = Multiplicative.ofAdd 1 then 1 else 0 := by
  rw [zmodThreeWeight_def, Pi.single_apply]

/-- Since `Multiplicative (ZMod 3)` is abelian, `zmodThreeWeight` is conjugation-invariant. -/
theorem isConjInvariant_zmodThreeWeight (s t : Multiplicative (ZMod 3)) :
    zmodThreeWeight (t * s * t⁻¹) = zmodThreeWeight s := by rw [mul_inv_cancel_comm]

/-- `zmodThreeWeight` is not symmetric under inversion. -/
theorem not_isSymmetric_zmodThreeWeight :
    ¬ ∀ g : Multiplicative (ZMod 3), zmodThreeWeight g⁻¹ = zmodThreeWeight g := fun h ↦ by
  have h1 := h (Multiplicative.ofAdd 1)
  have hne : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod 3) := by decide
  simp [zmodThreeWeight_apply, hne] at h1

/-- Primitive cube root of unity $\zeta_3 = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$. -/
noncomputable def zmodThreeRoot : ℂ := (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I

/-- $\zeta_3^3 = 1$. -/
theorem zmodThreeRoot_pow_three : zmodThreeRoot ^ 3 = 1 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by simp [pow_three]
  calc zmodThreeRoot ^ 3
      = (-1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I) ^ 3 := by simp [zmodThreeRoot]
    _ = (-1 / 8 + 3 / 8 * (Real.sqrt 3 : ℂ) ^ 2) +
          ((3 / 8 - 1 / 8 * (Real.sqrt 3 : ℂ) ^ 2) * Real.sqrt 3) * Complex.I := by
        ring_nf; rw [Complex.I_sq, hI3]; ring
    _ = 1 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- $\zeta_3 \neq 0$. -/
theorem zmodThreeRoot_ne_zero : zmodThreeRoot ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp [zmodThreeRoot] at hre

/-- Nontrivial multiplicative character of `Multiplicative (ZMod 3)` sending `ofAdd 1` to
$\zeta_3 = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$. -/
noncomputable def zmodThreeChar : Multiplicative (ZMod 3) →* ℂˣ :=
  let u : ℂˣ := Units.mk0 zmodThreeRoot zmodThreeRoot_ne_zero
  have hu3 : u ^ 3 = 1 := Units.ext zmodThreeRoot_pow_three
  { toFun x := u ^ x.toAdd.val
    map_one' := by simp
    map_mul' x y := by
      change u ^ (x.toAdd + y.toAdd).val = u ^ x.toAdd.val * u ^ y.toAdd.val
      rw [ZMod.val_add, ← pow_add]
      have hmod : ∀ n : ℕ, u ^ (n % 3) = u ^ n := fun n ↦ by
        conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hu3, one_pow, one_mul]
      exact hmod (x.toAdd.val + y.toAdd.val) }

/-- Explicit non-real complex Cayley eigenvalue witness on `Multiplicative (ZMod 3)` for the
non-symmetric conjugation-invariant weight `zmodThreeWeight`. -/
theorem exists_hasEigenvalue_rightWalkMatrix_nonreal_zmodThree :
    ∃ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix zmodThreeWeight)) μ ∧
      μ.im ≠ 0 := by
  let ρ : Representation ℂ (Multiplicative (ZMod 3)) ℂ :=
    { toFun x := (zmodThreeChar x : ℂ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' x y := by ext; simp [mul_comm] }
  have hFT : fourierTransform zmodThreeWeight ρ = zmodThreeRoot • LinearMap.id := by
    ext; rw [fourierTransform_apply, zmodThreeWeight_def]
    simp [Pi.single_apply, ρ, zmodThreeChar, show (1 : ZMod 3).val = 1 by decide]
  have heig : Module.End.HasEigenvalue (fourierTransform zmodThreeWeight ρ) zmodThreeRoot :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨by rw [hFT]; simp, one_ne_zero⟩
  refine ⟨zmodThreeRoot,
    hasEigenvalue_rightWalkMatrix_of_fourierTransform zmodThreeWeight ρ heig, ?_⟩
  simp [zmodThreeRoot]

end CyclicThreeWitness

section SymmetricThreeWitness

/-- The $2$-dimensional zero-sum subspace $\{v \in \mathbb{C}^3 \mid v_0 + v_1 + v_2 = 0\}$ inside
`EuclideanSpace ℂ (Fin 3)`. -/
def permFinThreeZeroSumSubmodule : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) where
  carrier := {v : EuclideanSpace ℂ (Fin 3) | v.ofLp 0 + v.ofLp 1 + v.ofLp 2 = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change u.ofLp 0 + u.ofLp 1 + u.ofLp 2 = 0 at hu
    change v.ofLp 0 + v.ofLp 1 + v.ofLp 2 = 0 at hv
    change (u.ofLp 0 + v.ofLp 0) + (u.ofLp 1 + v.ofLp 1) + (u.ofLp 2 + v.ofLp 2) = 0
    linear_combination hu + hv
  smul_mem' c {v} hv := by
    change v.ofLp 0 + v.ofLp 1 + v.ofLp 2 = 0 at hv
    change c * v.ofLp 0 + c * v.ofLp 1 + c * v.ofLp 2 = 0; linear_combination c * hv

/-- Membership criterion for `RepresentationTheory.permFinThreeZeroSumSubmodule`. -/
@[simp]
theorem mem_permFinThreeZeroSumSubmodule_iff (v : EuclideanSpace ℂ (Fin 3)) :
    v ∈ permFinThreeZeroSumSubmodule ↔ v.ofLp 0 + v.ofLp 1 + v.ofLp 2 = 0 := Iff.rfl

/-- The $2$-dimensional standard unitary irreducible representation of
$S_3 = \mathrm{Equiv.Perm (Fin 3)}$ acting by coordinate permutation on
`permFinThreeZeroSumSubmodule`. -/
def permFinThreeStdRep :
    Representation ℂ (Equiv.Perm (Fin 3)) permFinThreeZeroSumSubmodule where
  toFun σ :=
    { toFun v := ⟨WithLp.toLp 2 fun i ↦ v.val.ofLp (σ⁻¹ i), by
        rw [mem_permFinThreeZeroSumSubmodule_iff]
        have hsum : ∑ i : Fin 3, v.val.ofLp (σ⁻¹ i) = ∑ i : Fin 3, v.val.ofLp i :=
          Equiv.sum_comp σ⁻¹ v.val.ofLp
        have hv2 : v.val.ofLp 0 + v.val.ofLp 1 + v.val.ofLp 2 = 0 := v.property
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum; exact hsum.trans hv2⟩
      map_add' u v := by ext i; simp
      map_smul' c v := by ext i; simp }
  map_one' := by ext v i; rfl
  map_mul' σ τ := by ext v i; rfl

/-- Coordinate evaluation of `RepresentationTheory.permFinThreeStdRep`. -/
@[simp, grind =]
theorem permFinThreeStdRep_apply (σ : Equiv.Perm (Fin 3))
    (v : permFinThreeZeroSumSubmodule) (i : Fin 3) :
    (permFinThreeStdRep σ v).val.ofLp i = v.val.ofLp (σ⁻¹ i) := (rfl)

/-- `permFinThreeStdRep` preserves the Euclidean inner product on `permFinThreeZeroSumSubmodule`. -/
theorem isUnitary_permFinThreeStdRep (σ : Equiv.Perm (Fin 3))
    (u v : permFinThreeZeroSumSubmodule) :
    ⟪permFinThreeStdRep σ u, permFinThreeStdRep σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [Submodule.coe_inner, PiLp.inner_apply, permFinThreeStdRep_apply]
  exact Equiv.sum_comp σ⁻¹ fun i ↦ ⟪u.val.ofLp i, v.val.ofLp i⟫_ℂ

private def stdRepVec0 : permFinThreeZeroSumSubmodule := ⟨WithLp.toLp 2 ![1, -1, 0], by simp⟩

private def stdRepVec1 : permFinThreeZeroSumSubmodule := ⟨WithLp.toLp 2 ![0, 1, -1], by simp⟩

private noncomputable def permFinThreeStdBasis :
    Module.Basis (Fin 2) ℂ permFinThreeZeroSumSubmodule := by
  let vec : Fin 2 → permFinThreeZeroSumSubmodule := ![stdRepVec0, stdRepVec1]
  have hli : LinearIndependent ℂ vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (fun x : permFinThreeZeroSumSubmodule ↦ x.val.ofLp 0) hc
    have h2 := congrArg (fun x : permFinThreeZeroSumSubmodule ↦ x.val.ofLp 2) hc
    simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Submodule.coe_zero, PiLp.zero_apply, vec,
      Matrix.cons_val_zero, Matrix.cons_val_one, stdRepVec0, stdRepVec1] at h0 h2
    fin_cases i <;> [simpa using h0; simpa using neg_eq_zero.mp (by simpa using h2)]
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range vec) := fun v _ ↦ by
    have hv_eq : v = v.val.ofLp 0 • stdRepVec0 + (-v.val.ofLp 2) • stdRepVec1 := by
      apply Subtype.ext; ext i
      have hvsum : v.val.ofLp 0 + v.val.ofLp 1 + v.val.ofLp 2 = 0 := v.property
      fin_cases i <;> simp [stdRepVec0, stdRepVec1]; linear_combination hvsum
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact Module.Basis.mk hli hsp

/-- `permFinThreeZeroSumSubmodule` has complex dimension `2`. -/
@[simp]
theorem finrank_permFinThreeZeroSumSubmodule :
    Module.finrank ℂ permFinThreeZeroSumSubmodule = 2 := by
  simpa using Module.finrank_eq_card_basis permFinThreeStdBasis

private lemma repr_permFinThreeStdBasis (v : permFinThreeZeroSumSubmodule) :
    permFinThreeStdBasis.repr v 0 = v.val.ofLp 0 ∧
      permFinThreeStdBasis.repr v 1 = -v.val.ofLp 2 := by
  have hv_eq : v =
      v.val.ofLp 0 • permFinThreeStdBasis 0 + (-v.val.ofLp 2) • permFinThreeStdBasis 1 := by
    apply Subtype.ext; ext i
    have hvsum : v.val.ofLp 0 + v.val.ofLp 1 + v.val.ofLp 2 = 0 := v.property
    fin_cases i <;> simp [permFinThreeStdBasis, stdRepVec0, stdRepVec1]; linear_combination hvsum
  have hr := congrArg permFinThreeStdBasis.repr hv_eq
  rw [map_add, map_smul, map_smul, permFinThreeStdBasis.repr_self,
    permFinThreeStdBasis.repr_self] at hr
  exact ⟨by simpa using congrArg (fun f : Fin 2 →₀ ℂ ↦ f 0) hr,
    by simpa using congrArg (fun f : Fin 2 →₀ ℂ ↦ f 1) hr⟩

/-- Closed-form character formula for `RepresentationTheory.permFinThreeStdRep`. -/
theorem character_permFinThreeStdRep_eq (σ : Equiv.Perm (Fin 3)) :
    permFinThreeStdRep.character σ =
      (if σ⁻¹ 0 = 0 then (1 : ℂ) else if σ⁻¹ 0 = 1 then -1 else 0) -
        (if σ⁻¹ 2 = 1 then 1 else if σ⁻¹ 2 = 2 then -1 else 0) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ permFinThreeStdBasis,
    Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have h0 : permFinThreeStdBasis 0 = stdRepVec0 := by simp [permFinThreeStdBasis]
  have h1 : permFinThreeStdBasis 1 = stdRepVec1 := by simp [permFinThreeStdBasis]
  rw [(repr_permFinThreeStdBasis _).1, (repr_permFinThreeStdBasis _).2, h0, h1,
    permFinThreeStdRep_apply, permFinThreeStdRep_apply]
  have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
  have ha : stdRepVec0.val.ofLp (σ⁻¹ 0) =
      if σ⁻¹ 0 = 0 then (1 : ℂ) else if σ⁻¹ 0 = 1 then -1 else 0 := by
    simp only [stdRepVec0, WithLp.ofLp_toLp]; change ![1, -1, 0] (σ⁻¹ 0) = _
    rcases hcases (σ⁻¹ 0) with h | h | h <;> rw [h] <;> norm_num
  have hb : stdRepVec1.val.ofLp (σ⁻¹ 2) =
      if σ⁻¹ 2 = 1 then (1 : ℂ) else if σ⁻¹ 2 = 2 then -1 else 0 := by
    simp only [stdRepVec1, WithLp.ofLp_toLp]; change ![0, 1, -1] (σ⁻¹ 2) = _
    rcases hcases (σ⁻¹ 2) with h | h | h <;> rw [h] <;> norm_num
  rw [ha, hb]; ring

/-- Character values of `permFinThreeStdRep` on `1`, `Equiv.swap 0 1`, and `finRotate 3`. -/
theorem character_permFinThreeStdRep_one : permFinThreeStdRep.character 1 = 2 := by
  rw [character_permFinThreeStdRep_eq]; norm_num

@[simp] theorem character_permFinThreeStdRep_swap_zero_one :
    permFinThreeStdRep.character (Equiv.swap 0 1) = 0 := by
  rw [character_permFinThreeStdRep_eq, show (Equiv.swap (0 : Fin 3) 1)⁻¹ 0 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 1)⁻¹ 2 = 2 by decide]; norm_num

@[simp] theorem character_permFinThreeStdRep_finRotate_three :
    permFinThreeStdRep.character (finRotate 3) = -1 := by
  rw [character_permFinThreeStdRep_eq, show (finRotate 3)⁻¹ 0 = 2 by decide,
    show (finRotate 3)⁻¹ 2 = 1 by decide]; norm_num

/-- `permFinThreeStdRep` is irreducible over `ℂ`. -/
theorem isIrreducible_permFinThreeStdRep : permFinThreeStdRep.IsIrreducible := by
  have _ : Nontrivial (Subrepresentation permFinThreeStdRep) := ⟨⟨⊥, ⊤, fun hbot ↦ by
    have hmem : stdRepVec0 ∈ (⊥ : Subrepresentation permFinThreeStdRep).toSubmodule := by
      rw [hbot]; trivial
    rw [Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun x : permFinThreeZeroSumSubmodule ↦ x.val.ofLp 0) hmem
    simp [stdRepVec0] at h0⟩⟩
  refine ⟨fun U ↦ ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · refine Or.inr ?_
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h ↦ hU (Subrepresentation.toSubmodule_injective h))
    have hr : ∀ i : Fin 3, (finRotate 3)⁻¹ i = ![2, 0, 1] i := by decide
    have hrot0 : permFinThreeStdRep (finRotate 3) stdRepVec0 = stdRepVec1 := by
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [permFinThreeStdRep_apply, stdRepVec0, stdRepVec1, hr]
    have hrot1 : permFinThreeStdRep (finRotate 3) stdRepVec1 = -(stdRepVec0 + stdRepVec1) := by
      apply Subtype.ext; ext i
      fin_cases i <;> simp [permFinThreeStdRep_apply, stdRepVec0, stdRepVec1, hr]
    have hrot01 : permFinThreeStdRep (finRotate 3) (stdRepVec0 + stdRepVec1) = -stdRepVec0 := by
      apply Subtype.ext; ext i
      fin_cases i <;> simp [permFinThreeStdRep_apply, stdRepVec0, stdRepVec1]
    have hvec01 : v - permFinThreeStdRep (Equiv.swap 0 1) v =
        (v.val.ofLp 0 - v.val.ofLp 1) • stdRepVec0 := by
      apply Subtype.ext; ext i
      fin_cases i <;> simp [stdRepVec0, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
    have hvec12 : v - permFinThreeStdRep (Equiv.swap 1 2) v =
        (v.val.ofLp 1 - v.val.ofLp 2) • stdRepVec1 := by
      apply Subtype.ext; ext i
      fin_cases i <;> simp [stdRepVec1, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
    have hmem0 : stdRepVec0 ∈ U.toSubmodule := by
      by_cases h01 : v.val.ofLp 0 - v.val.ofLp 1 ≠ 0
      · exact (U.toSubmodule.smul_mem_iff h01).mp
          (hvec01 ▸ U.toSubmodule.sub_mem hvU (U.apply_mem_toSubmodule _ hvU))
      · by_cases h12 : v.val.ofLp 1 - v.val.ofLp 2 ≠ 0
        · have hmem1 : stdRepVec1 ∈ U.toSubmodule := (U.toSubmodule.smul_mem_iff h12).mp
            (hvec12 ▸ U.toSubmodule.sub_mem hvU (U.apply_mem_toSubmodule _ hvU))
          have hmem01 : stdRepVec0 + stdRepVec1 ∈ U.toSubmodule := U.toSubmodule.neg_mem_iff.mp
            (by simpa [hrot1] using U.apply_mem_toSubmodule (finRotate 3) hmem1)
          exact U.toSubmodule.neg_mem_iff.mp
            (by simpa [hrot01] using U.apply_mem_toSubmodule (finRotate 3) hmem01)
        · exfalso; apply hv0; apply Subtype.ext; ext i
          rw [not_not, sub_eq_zero] at h01 h12
          have hv0z : v.val.ofLp 0 = 0 := by
            have hvsum : v.val.ofLp 0 + v.val.ofLp 1 + v.val.ofLp 2 = 0 := v.property
            rw [← h12, ← h01] at hvsum; linear_combination hvsum / 3
          fin_cases i <;> simp [hv0z, ← h01, ← h12]
    have hmem1 : stdRepVec1 ∈ U.toSubmodule := by
      simpa [hrot0] using U.apply_mem_toSubmodule (finRotate 3) hmem0
    have htop : (⊤ : Submodule ℂ permFinThreeZeroSumSubmodule) ≤ U.toSubmodule := fun w _ ↦ by
      have hw_eq : w = w.val.ofLp 0 • stdRepVec0 + (-w.val.ofLp 2) • stdRepVec1 := by
        apply Subtype.ext; ext i
        have hwsum : w.val.ofLp 0 + w.val.ofLp 1 + w.val.ofLp 2 = 0 := w.property
        fin_cases i <;> simp [stdRepVec0, stdRepVec1]; linear_combination hwsum
      rw [hw_eq]
      exact U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ hmem0) (U.toSubmodule.smul_mem _ hmem1)
    exact Subrepresentation.toSubmodule_injective (top_unique htop)

/-- Carrier spaces for the $3$ irreducible complex representations of `Equiv.Perm (Fin 3)`. -/
abbrev permFinThreeIrrepSpace : Fin 3 → Type
  | ⟨0, _⟩ => ℂ
  | ⟨1, _⟩ => ℂ
  | ⟨2, _⟩ => permFinThreeZeroSumSubmodule

/-- Additive group structure on each carrier space in `permFinThreeIrrepSpace`. -/
instance instAddCommGroupPermFinThreeIrrepSpace (i : Fin 3) :
    AddCommGroup (permFinThreeIrrepSpace i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance

/-- Complex module structure on each carrier space in `permFinThreeIrrepSpace`. -/
instance instModulePermFinThreeIrrepSpace (i : Fin 3) :
    Module ℂ (permFinThreeIrrepSpace i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance

/-- Finite-dimensionality over `ℂ` of each carrier space in `permFinThreeIrrepSpace`. -/
instance instFiniteDimensionalPermFinThreeIrrepSpace (i : Fin 3) :
    FiniteDimensional ℂ (permFinThreeIrrepSpace i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance

/-- The complete family of $3$ pairwise inequivalent irreducible complex representations of
$S_3 = \mathrm{Equiv.Perm (Fin 3)}$: trivial ($d = 1$), sign ($d = 1$), and standard ($d = 2$). -/
def permFinThreeIrreps :
    ∀ i : Fin 3, Representation ℂ (Equiv.Perm (Fin 3)) (permFinThreeIrrepSpace i)
  | ⟨0, _⟩ => Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ
  | ⟨1, _⟩ => Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin 3))
  | ⟨2, _⟩ => permFinThreeStdRep

/-- Irreducibility of each representation in `permFinThreeIrreps`. -/
instance instIsIrreduciblePermFinThreeIrreps (i : Fin 3) :
    (permFinThreeIrreps i).IsIrreducible := by
  rcases i with ⟨_ | _ | _ | k, hk⟩ <;>
    [exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ);
     exact Representation.isIrreducible_ofLinearCharacter _;
     exact isIrreducible_permFinThreeStdRep; omega]

/-- The $3$ irreducible representations in `permFinThreeIrreps` are pairwise inequivalent. -/
theorem pairwise_isEmpty_equiv_permFinThreeIrreps :
    Pairwise fun i j ↦ IsEmpty ((permFinThreeIrreps i).Equiv (permFinThreeIrreps j)) := by
  have hi3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  intro i j hij; refine ⟨fun e ↦ ?_⟩
  have hc1 := congrFun (Representation.char_iso e) 1
  have hcs := congrFun (Representation.char_iso e) (Equiv.swap 0 1)
  have ht1 : (permFinThreeIrreps 0).character 1 = 1 := by
    simp [permFinThreeIrreps, Representation.character,
      show Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ 1 = LinearMap.id from rfl]
  have hts : (permFinThreeIrreps 0).character (Equiv.swap 0 1) = 1 := by
    simp [permFinThreeIrreps, Representation.character,
      show Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ (Equiv.swap 0 1) = LinearMap.id from rfl]
  have hs1 : (permFinThreeIrreps 1).character 1 = 1 := by
    simp [permFinThreeIrreps]
  have hss : (permFinThreeIrreps 1).character (Equiv.swap 0 1) = -1 := by
    simp [permFinThreeIrreps, Representation.char_ofLinearCharacter,
      TauCeti.signLinearCharacter_swap (by decide : (0 : Fin 3) ≠ 1)]
  have h21 : (permFinThreeIrreps 2).character 1 = 2 := character_permFinThreeStdRep_one
  rcases hi3 i with rfl | rfl | rfl <;> rcases hi3 j with rfl | rfl | rfl
  all_goals first
    | exact hij rfl
    | (rw [hts, hss] at hcs; norm_num at hcs)
    | (rw [ht1, h21] at hc1; norm_num at hc1)
    | (rw [hs1, h21] at hc1; norm_num at hc1)

/-- `Equiv.Perm (Fin 3)` has exactly $3$ conjugacy classes. -/
theorem card_conjClasses_perm_fin_three :
    Nat.card (Fin 3) = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
  classical
  let toFin : Equiv.Perm (Fin 3) → Fin 3 := fun σ ↦
    if σ = 1 then 0 else if Equiv.Perm.sign σ = -1 then 1 else 2
  have hconj : ∀ {σ τ : Equiv.Perm (Fin 3)}, IsConj σ τ → toFin σ = toFin τ := by
    intro σ τ hst; obtain ⟨c, rfl⟩ := isConj_iff.mp hst
    simp only [toFin, conj_eq_one_iff, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    by_cases h1 : σ = 1
    · simp [h1]
    · simp only [h1, ite_false]
      cases Int.units_eq_one_or (Equiv.Perm.sign c) with | inl h => simp [h] | inr h => simp [h]
  let f : ConjClasses (Equiv.Perm (Fin 3)) → Fin 3 := Quotient.lift toFin (fun _ _ h ↦ hconj h)
  have hf_mk : ∀ x, f (ConjClasses.mk x) = toFin x := fun _ ↦ rfl
  let g : Fin 3 → ConjClasses (Equiv.Perm (Fin 3)) :=
    ![ConjClasses.mk 1, ConjClasses.mk (Equiv.swap 0 1), ConjClasses.mk (finRotate 3)]
  have hfg : Function.LeftInverse g f := by
    intro C; obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C; rw [hf_mk]
    rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [g, toFin]
    · simp [g, toFin, show Equiv.swap (0 : Fin 3) 1 ≠ 1 by decide,
        show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide]
    · simp [g, toFin, show Equiv.swap (1 : Fin 3) 2 ≠ 1 by decide,
        show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 by decide,
        ConjClasses.mk_eq_mk_iff_isConj.mpr
          (show IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) from
            isConj_iff.mpr ⟨finRotate 3, by decide⟩)]
    · simp [g, toFin, show Equiv.swap (0 : Fin 3) 2 ≠ 1 by decide,
        show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 by decide,
        ConjClasses.mk_eq_mk_iff_isConj.mpr
          (show IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 0 2) from
            isConj_iff.mpr ⟨(finRotate 3)⁻¹, by decide⟩)]
    · simp [g, toFin, show finRotate 3 ≠ 1 by decide]
    · simp [g, toFin, show (finRotate 3)⁻¹ ≠ 1 by decide,
        ConjClasses.mk_eq_mk_iff_isConj.mpr
          (show IsConj (finRotate 3) (finRotate 3)⁻¹ from
            isConj_iff.mpr ⟨Equiv.swap 0 1, by decide⟩)]
  have hgf : Function.RightInverse g f := by
    intro i; rcases i with ⟨_ | _ | _ | k, hk⟩ <;> try omega
    · simp [g, hf_mk, toFin]
    · simp [g, hf_mk, toFin, show Equiv.swap (0 : Fin 3) 1 ≠ 1 by decide,
        show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide]
    · simp [g, hf_mk, toFin, show finRotate 3 ≠ 1 by decide]
  exact (Nat.card_congr ⟨f, g, hfg, hgf⟩).symm

/-- Every conjugation-invariant weight on `Equiv.Perm (Fin 3)` is automatically symmetric. -/
theorem isSymmetric_of_isConjInvariant_permFinThree {ω : Equiv.Perm (Fin 3) → ℝ}
    (hconj : ∀ s t : Equiv.Perm (Fin 3), ω (t * s * t⁻¹) = ω s) (g : Equiv.Perm (Fin 3)) :
    ω g⁻¹ = ω g := by
  rcases Equiv.Perm.fin_three_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try rw [Equiv.swap_inv]
  · simp
  · rw [show (finRotate 3)⁻¹ = Equiv.swap 0 1 * finRotate 3 * (Equiv.swap 0 1)⁻¹ by decide, hconj]
  · rw [show ((finRotate 3)⁻¹)⁻¹ =
      Equiv.swap 0 1 * (finRotate 3)⁻¹ * (Equiv.swap 0 1)⁻¹ by decide, hconj]

private def permFinThreeEnum : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 0 1 | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 2 | 4 => finRotate 3 | 5 => (finRotate 3)⁻¹

private lemma sum_permFinThree_of_isConjInvariant {ω : Equiv.Perm (Fin 3) → ℝ}
    (hconj : ∀ s t, ω (t * s * t⁻¹) = ω s) (f : Equiv.Perm (Fin 3) → ℂ)
    (hf : ∀ s t, f (t * s * t⁻¹) = f s) :
    ∑ g : Equiv.Perm (Fin 3), (ω g : ℂ) * f g =
      (ω 1 : ℂ) * f 1 + 3 * (ω (Equiv.swap 0 1) : ℂ) * f (Equiv.swap 0 1) +
        2 * (ω (finRotate 3) : ℂ) * f (finRotate 3) := by
  have hbij : Function.Bijective permFinThreeEnum := by constructor <;> decide
  rw [← Fintype.sum_bijective permFinThreeEnum hbij
      (fun i ↦ (ω (permFinThreeEnum i) : ℂ) * f (permFinThreeEnum i))
      (fun g ↦ (ω g : ℂ) * f g) fun _ ↦ rfl, Fin.sum_univ_six]
  have hs12 : Equiv.swap (1 : Fin 3) 2 = finRotate 3 * Equiv.swap 0 1 * (finRotate 3)⁻¹ := by decide
  have hs02 : Equiv.swap (0 : Fin 3) 2 = (finRotate 3)⁻¹ * Equiv.swap 0 1 * finRotate 3 := by decide
  have hrinv : (finRotate 3)⁻¹ = Equiv.swap 0 1 * finRotate 3 * (Equiv.swap 0 1)⁻¹ := by decide
  have hω12 : ω (Equiv.swap 1 2) = ω (Equiv.swap 0 1) := by rw [hs12, hconj]
  have hω02 : ω (Equiv.swap 0 2) = ω (Equiv.swap 0 1) := by
    simpa only [inv_inv] using hs02 ▸ hconj (Equiv.swap 0 1) (finRotate 3)⁻¹
  have hωinv : ω (finRotate 3)⁻¹ = ω (finRotate 3) := by rw [hrinv, hconj]
  have hf12 : f (Equiv.swap 1 2) = f (Equiv.swap 0 1) := by rw [hs12, hf]
  have hf02 : f (Equiv.swap 0 2) = f (Equiv.swap 0 1) := by
    simpa only [inv_inv] using hs02 ▸ hf (Equiv.swap 0 1) (finRotate 3)⁻¹
  have hfinv : f (finRotate 3)⁻¹ = f (finRotate 3) := by rw [hrinv, hf]
  dsimp only [permFinThreeEnum]; rw [hω12, hω02, hωinv, hf12, hf02, hfinv]; ring

/-- Exact closed-form real Cayley eigenvalues on `Equiv.Perm (Fin 3)` for any
conjugation-invariant weight $\omega : \mathrm{Equiv.Perm (Fin 3)} \to \mathbb{R}$:
$a + 3b + 2c$, $a - 3b + 2c$, and $a - c$. -/
theorem cayleyEigenvalue_permFinThreeIrreps {ω : Equiv.Perm (Fin 3) → ℝ}
    (hconj : ∀ s t : Equiv.Perm (Fin 3), ω (t * s * t⁻¹) = ω s) :
    (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (permFinThreeIrreps 0)).re =
        ω 1 + 3 * ω (Equiv.swap 0 1) + 2 * ω (finRotate 3) ∧
      (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (permFinThreeIrreps 1)).re =
        ω 1 - 3 * ω (Equiv.swap 0 1) + 2 * ω (finRotate 3) ∧
      (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (permFinThreeIrreps 2)).re =
        ω 1 - ω (finRotate 3) := by
  have hconj_char : ∀ (i : Fin 3) (s t : Equiv.Perm (Fin 3)),
      (permFinThreeIrreps i).character (t * s * t⁻¹) = (permFinThreeIrreps i).character s :=
    fun i s t ↦ (permFinThreeIrreps i).char_conj s t
  refine ⟨?_, ?_, ?_⟩
  · have htriv : ∀ g, (permFinThreeIrreps 0).character g = 1 := fun g ↦ by
      simp [permFinThreeIrreps, Representation.character,
        show Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ g = LinearMap.id from rfl]
    rw [cayleyEigenvalue_def, sum_permFinThree_of_isConjInvariant hconj _ (hconj_char 0)]
    simp only [htriv, mul_one, Module.finrank_self, Nat.cast_one, div_one]; simp
  · have hsign : ∀ g, (permFinThreeIrreps 1).character g = ((Equiv.Perm.sign g : ℤ) : ℂ) :=
      fun g ↦ by
        simp [permFinThreeIrreps, Representation.char_ofLinearCharacter,
          TauCeti.coe_signLinearCharacter_apply]
    rw [cayleyEigenvalue_def, sum_permFinThree_of_isConjInvariant hconj _ (hconj_char 1)]
    simp only [hsign, Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      show Equiv.Perm.sign (finRotate 3) = 1 by decide, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, Module.finrank_self, Nat.cast_one, div_one]; simp; ring
  · rw [cayleyEigenvalue_def, sum_permFinThree_of_isConjInvariant hconj _ (hconj_char 2)]
    change (((ω 1 : ℂ) * permFinThreeStdRep.character 1 +
        3 * (ω (Equiv.swap 0 1) : ℂ) * permFinThreeStdRep.character (Equiv.swap 0 1) +
        2 * (ω (finRotate 3) : ℂ) * permFinThreeStdRep.character (finRotate 3)) /
        (Module.finrank ℂ permFinThreeZeroSumSubmodule : ℂ)).re = _
    rw [character_permFinThreeStdRep_one, character_permFinThreeStdRep_swap_zero_one,
      character_permFinThreeStdRep_finRotate_three, finrank_permFinThreeZeroSumSubmodule]
    have hval : ((ω 1 : ℂ) * 2 + 3 * (ω (Equiv.swap 0 1) : ℂ) * 0 +
        2 * (ω (finRotate 3) : ℂ) * (-1)) / ((2 : ℕ) : ℂ) =
        ((ω 1 - ω (finRotate 3) : ℝ) : ℂ) := by push_cast; ring
    rw [hval, Complex.ofReal_re]

/-- Transposition Cayley graph weight on $S_3 = \mathrm{Equiv.Perm (Fin 3)}$: $1$ on the $3$
transpositions and $0$ on the even permutations. -/
def permFinThreeTransWeight : Equiv.Perm (Fin 3) → ℝ :=
  fun g ↦ if Equiv.Perm.sign g = -1 then 1 else 0

/-- Conjugation-invariance of `permFinThreeTransWeight`. -/
theorem isConjInvariant_permFinThreeTransWeight (s t : Equiv.Perm (Fin 3)) :
    permFinThreeTransWeight (t * s * t⁻¹) = permFinThreeTransWeight s := by
  simp only [permFinThreeTransWeight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  cases Int.units_eq_one_or (Equiv.Perm.sign t) with | inl h => simp [h] | inr h => simp [h]

private lemma spectrum_and_finrank_permFinThree {ω : Equiv.Perm (Fin 3) → ℝ}
    (hconj : ∀ s t, ω (t * s * t⁻¹) = ω s) (v0 v1 v2 : ℝ)
    (hv0 : ω 1 + 3 * ω (Equiv.swap 0 1) + 2 * ω (finRotate 3) = v0)
    (hv1 : ω 1 - 3 * ω (Equiv.swap 0 1) + 2 * ω (finRotate 3) = v1)
    (hv2 : ω 1 - ω (finRotate 3) = v2) :
    spectrum ℝ (realRightWalkMatrix ω) = {v0, v1, v2} ∧
      ∀ μ : ℝ, Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix ω)) μ) =
        (if v0 = μ then 1 else 0) + (if v1 = μ then 1 else 0) + (if v2 = μ then 4 else 0) := by
  have hi3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  have hinv := isSymmetric_of_isConjInvariant_permFinThree hconj
  have hval := cayleyEigenvalue_permFinThreeIrreps hconj
  have h0 : (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (permFinThreeIrreps 0)).re = v0 :=
    hval.1.trans hv0
  have h1 : (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (permFinThreeIrreps 1)).re = v1 :=
    hval.2.1.trans hv1
  have h2 : (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (permFinThreeIrreps 2)).re = v2 :=
    hval.2.2.trans hv2
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [spectrum_realRightWalkMatrix permFinThreeIrreps pairwise_isEmpty_equiv_permFinThreeIrreps
      card_conjClasses_perm_fin_three hinv hconj]
    ext μ; constructor
    · rintro ⟨i, rfl⟩; rcases hi3 i with rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | rfl | rfl) <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩]
  · rw [finrank_eigenspace_realRightWalkMatrix permFinThreeIrreps
      pairwise_isEmpty_equiv_permFinThreeIrreps card_conjClasses_perm_fin_three hinv hconj μ,
      Finset.sum_filter, Fin.sum_univ_three]
    simp [h0, h1, h2, finrank_permFinThreeZeroSumSubmodule, add_assoc]

private lemma permFinThreeTransWeight_spec :
    spectrum ℝ (realRightWalkMatrix permFinThreeTransWeight) = {3, -3, 0} ∧
      ∀ μ : ℝ, Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix permFinThreeTransWeight)) μ) =
        (if 3 = μ then 1 else 0) + (if -3 = μ then 1 else 0) + (if 0 = μ then 4 else 0) :=
  spectrum_and_finrank_permFinThree isConjInvariant_permFinThreeTransWeight 3 (-3) 0
    (by simp [permFinThreeTransWeight, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      show Equiv.Perm.sign (finRotate 3) = 1 by decide])
    (by simp [permFinThreeTransWeight, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      show Equiv.Perm.sign (finRotate 3) = 1 by decide])
    (by simp [permFinThreeTransWeight, show Equiv.Perm.sign (finRotate 3) = 1 by decide])

/-- Exact spectrum `{3, -3, 0}` of the transposition Cayley graph on $S_3$. -/
theorem spectrum_realRightWalkMatrix_transposition :
    spectrum ℝ (realRightWalkMatrix permFinThreeTransWeight) = {3, -3, 0} :=
  permFinThreeTransWeight_spec.1

/-- Exact eigenspace multiplicities `(1, 1, 4)` for `{3, -3, 0}` on $S_3$. -/
theorem finrank_eigenspace_transposition_multiplicities :
    Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix permFinThreeTransWeight)) 3) =
      1 ∧ Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix permFinThreeTransWeight)) (-3)) =
      1 ∧ Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix permFinThreeTransWeight)) 0) =
      4 := by
  have hm := permFinThreeTransWeight_spec.2
  exact ⟨by have h := hm 3; norm_num at h; exact h,
    by have h := hm (-3); norm_num at h; exact h, by have h := hm 0; norm_num at h; exact h⟩

/-- Every eigenvalue of the $S_3$ transposition Cayley graph is an integer. -/
theorem exists_int_eq_of_mem_spectrum_transposition {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (realRightWalkMatrix permFinThreeTransWeight)) :
    ∃ m : ℤ, (m : ℝ) = μ := by
  rw [spectrum_realRightWalkMatrix_transposition] at hμ
  rcases hμ with rfl | rfl | rfl <;> [exact ⟨3, by norm_num⟩; exact ⟨-3, by norm_num⟩;
    exact ⟨0, by norm_num⟩]

/-- Complete non-identity Cayley graph weight on $S_3$ ($0$ at `1`, $1$ elsewhere), witnessing
multiplicity collision $1^2 + 2^2 = 5$ at eigenvalue `-1`. -/
def permFinThreeNonOneWeight : Equiv.Perm (Fin 3) → ℝ := fun g ↦ if g = 1 then 0 else 1

/-- Conjugation-invariance of `permFinThreeNonOneWeight`. -/
theorem isConjInvariant_permFinThreeNonOneWeight (s t : Equiv.Perm (Fin 3)) :
    permFinThreeNonOneWeight (t * s * t⁻¹) = permFinThreeNonOneWeight s := by
  simp only [permFinThreeNonOneWeight, conj_eq_one_iff]

/-- Exact spectrum `{5, -1}` and multiplicities `(1, 5)` of `permFinThreeNonOneWeight` on $S_3$. -/
theorem spectrum_and_multiplicities_realRightWalkMatrix_nonOne :
    spectrum ℝ (realRightWalkMatrix permFinThreeNonOneWeight) = {5, -1} ∧
      Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix permFinThreeNonOneWeight)) 5) =
      1 ∧ Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix permFinThreeNonOneWeight)) (-1))
      = 5 := by
  have h := spectrum_and_finrank_permFinThree isConjInvariant_permFinThreeNonOneWeight 5 (-1) (-1)
    (by simp [permFinThreeNonOneWeight, show Equiv.swap (0 : Fin 3) 1 ≠ 1 by decide,
      show finRotate 3 ≠ 1 by decide]; norm_num)
    (by simp [permFinThreeNonOneWeight, show Equiv.swap (0 : Fin 3) 1 ≠ 1 by decide,
      show finRotate 3 ≠ 1 by decide]; norm_num)
    (by simp [permFinThreeNonOneWeight, show finRotate 3 ≠ 1 by decide])
  exact ⟨by rw [h.1]; ext μ; simp, by have h5 := h.2 5; norm_num at h5; exact h5,
    by have h1 := h.2 (-1); norm_num at h1; exact h1⟩

end SymmetricThreeWitness

end RepresentationTheory
