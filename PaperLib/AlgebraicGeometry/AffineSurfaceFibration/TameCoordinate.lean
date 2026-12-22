module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Polynomial Coordinates, Tame Automorphisms, and Coordinate Subalgebras

This module develops polynomial coordinates, elementary/affine/tame automorphisms, tame
coordinates, variable splitting, coordinate quotient hyperplanes, chain-rule Jacobian smoothness,
and univariate coordinate subalgebras on multivariate polynomial algebras `MvPolynomial ι R`.

## Main declarations

- `MvPolynomial.IsCoordinate`, `MvPolynomial.isCoordinate_iff_exists_apply_X`,
  `MvPolynomial.isCoordinate_X`, `MvPolynomial.IsCoordinate.algEquiv`,
  `MvPolynomial.isCoordinate_algEquiv_iff`, `MvPolynomial.IsCoordinate.add_C`,
  `MvPolynomial.not_isCoordinate_C`, `MvPolynomial.algEquivMap`, `MvPolynomial.IsCoordinate.map`,
  `MvPolynomial.coeff_sq_two_smul`: polynomial coordinates, index-swap normalization,
  automorphism, base-change, and constant-shift stability, characteristic-2 Frobenius coefficients,
  and constant exclusion.
- `MvPolynomial.aeval_eq_self_of_mem_adjoin_compl`, `MvPolynomial.elementaryAut`,
  `MvPolynomial.swapAut`, `MvPolynomial.fixingVarComplSubgroup`,
  `MvPolynomial.elementarySubgroup`, `MvPolynomial.affineSubgroup`, `MvPolynomial.tameSubgroup`,
  `MvPolynomial.IsTameCoordinate`, `MvPolynomial.isTameCoordinate_C_mul_add_C`,
  `MvPolynomial.isCoordinate_C_mul_add_C`: elementary and swap automorphisms, elementary/affine/tame
  automorphism subgroups, and tame coordinates.
- `MvPolynomial.finZeroPolynomialEquiv`, `MvPolynomial.isCoordinate_finZeroPolynomialEquiv_iff`,
  `MvPolynomial.span_X_zero_eq_ker_aeval`, `MvPolynomial.IsCoordinate.nonempty_quotient_algEquiv`:
  variable splitting and coordinate quotient hyperplanes.
- `MvPolynomial.pderiv_algHom`, `MvPolynomial.IsCoordinate.span_range_pderiv_eq_top`,
  `MvPolynomial.IsCoordinate.exists_aeval_pderiv_ne_zero`,
  `MvPolynomial.not_isCoordinate_of_forall_aeval_pderiv_eq_zero`: algebra-homomorphism chain rule
  and Jacobian smoothness of coordinates.
- `MvPolynomial.aeval_injective_of_isCoordinate`, `MvPolynomial.adjoinCoordinateAlgEquiv`,
  `MvPolynomial.mul_mem_adjoin_coordinate_iff`,
  `MvPolynomial.irreducible_adjoinCoordinateAlgEquiv_symm`,
  `MvPolynomial.not_algebraicIndependent_of_mem_adjoin_coordinate`: univariate coordinate
  subalgebra isomorphism, factorial closedness, irreducibility transfer, and algebraic dependence.
- `MvPolynomial.exists_nontrivial_isCoordinate`, `MvPolynomial.exists_nontrivial_not_isCoordinate`,
  `MvPolynomial.exists_nontrivial_isTameCoordinate`,
  `MvPolynomial.exists_nontrivial_not_isTameCoordinate`: non-degenerate `[Nontrivial]` positive and
  negative witnesses.

## References

* Angelo Bianchi, Adriana Freitas, Marcelo Veloso, *On the tame isotropy group of a derivation*,
  arXiv:2501.10520 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Polynomial coordinates and swap automorphisms -/

section PolynomialCoordinates

/-- A polynomial `f ∈ R[X_ι]` over a commutative semiring `R` is a *polynomial coordinate* if
`e (X i) = f` for some index `i : ι` and some `R`-algebra automorphism `e` of `R[X_ι]`. -/
def IsCoordinate {R ι : Type*} [CommSemiring R] (f : MvPolynomial ι R) : Prop :=
  ∃ (i : ι) (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R), e (X i) = f

@[simp, grind =]
theorem isCoordinate_iff {R ι : Type*} [CommSemiring R] (f : MvPolynomial ι R) :
    f.IsCoordinate ↔ ∃ (i : ι) (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R), e (X i) = f :=
  Iff.rfl

/-- The swap `R`-algebra automorphism of `R[X_ι]` exchanging `X i` and `X j` while fixing `X k`
for `k ∉ {i, j}`. -/
noncomputable def swapAut {R ι : Type*} [CommSemiring R] (i j : ι) :
    MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
  let _ := Classical.decEq ι
  renameEquiv R (Equiv.swap i j)

/-- Unfolding of `MvPolynomial.swapAut` as `renameEquiv R (Equiv.swap i j)`. -/
theorem swapAut_def {R ι : Type*} [CommSemiring R] [DecidableEq ι] (i j : ι) :
    swapAut (R := R) i j = renameEquiv R (Equiv.swap i j) := by
  unfold swapAut
  rw [Subsingleton.elim (Classical.decEq ι) _]

@[simp, grind =]
theorem swapAut_apply {R ι : Type*} [CommSemiring R] [DecidableEq ι] (i j : ι)
    (f : MvPolynomial ι R) :
    swapAut i j f = rename (Equiv.swap i j) f := by
  rw [swapAut_def, renameEquiv_apply]

@[simp 1100, grind =]
theorem swapAut_X_left {R ι : Type*} [CommSemiring R] (i j : ι) :
    swapAut i j (X i : MvPolynomial ι R) = X j := by
  classical simp [swapAut_def]

@[simp 1100, grind =]
theorem swapAut_X_right {R ι : Type*} [CommSemiring R] (i j : ι) :
    swapAut i j (X j : MvPolynomial ι R) = X i := by
  classical simp [swapAut_def]

/-- `MvPolynomial.swapAut` is involutive, so its inverse equals itself. -/
theorem swapAut_symm {R ι : Type*} [CommSemiring R] (i j : ι) :
    (swapAut i j : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R).symm = swapAut i j := by
  classical
  apply AlgEquiv.ext
  intro f
  simp [swapAut_def]

/-- Given any fixed index `i₀ : ι`, a polynomial `f ∈ R[X_ι]` is a coordinate if and only if
`e (X i₀) = f` for some `R`-algebra automorphism `e` of `R[X_ι]`. -/
theorem isCoordinate_iff_exists_apply_X {R ι : Type*} [CommSemiring R] (i₀ : ι)
    (f : MvPolynomial ι R) :
    f.IsCoordinate ↔ ∃ e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R, e (X i₀) = f := by
  refine ⟨fun ⟨i, e, he⟩ ↦ ⟨(swapAut i₀ i).trans e, ?_⟩, fun ⟨e, he⟩ ↦ ⟨i₀, e, he⟩⟩
  rw [AlgEquiv.trans_apply, swapAut_X_left, he]

/-- Every standard indeterminate `X i` is a coordinate of `R[X_ι]` over `R`. -/
theorem isCoordinate_X {R ι : Type*} [CommSemiring R] (i : ι) :
    (X i : MvPolynomial ι R).IsCoordinate :=
  ⟨i, AlgEquiv.refl, rfl⟩

/-- Images of coordinates under `R`-algebra automorphisms of `R[X_ι]` are coordinates. -/
theorem IsCoordinate.algEquiv {R ι : Type*} [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f.IsCoordinate) (σ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :
    (σ f).IsCoordinate := by
  rcases hf with ⟨i, e, rfl⟩
  exact ⟨i, e.trans σ, rfl⟩

/-- Invariance of `MvPolynomial.IsCoordinate` under `R`-algebra automorphisms of `R[X_ι]`. -/
theorem isCoordinate_algEquiv_iff {R ι : Type*} [CommSemiring R]
    (σ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (f : MvPolynomial ι R) :
    (σ f).IsCoordinate ↔ f.IsCoordinate :=
  ⟨fun h ↦ σ.symm_apply_apply f ▸ h.algEquiv σ.symm, fun h ↦ h.algEquiv σ⟩

/-- Over a commutative ring `R`, shifting any coordinate `f ∈ R[X_ι]` by a constant `C r` yields
a coordinate. -/
theorem IsCoordinate.add_C {R ι : Type*} [CommRing R] {f : MvPolynomial ι R}
    (hf : f.IsCoordinate) (r : R) : (f + C r).IsCoordinate := by
  classical
  rcases hf with ⟨i₀, e, rfl⟩
  let shiftFwd : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    aeval fun j ↦ if j = i₀ then X i₀ + C r else X j
  let shiftInv : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    aeval fun j ↦ if j = i₀ then X i₀ - C r else X j
  let τ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
    AlgEquiv.ofAlgHom shiftFwd shiftInv
      (algHom_ext fun j ↦ by by_cases hj : j = i₀ <;> simp [shiftFwd, shiftInv, hj])
      (algHom_ext fun j ↦ by by_cases hj : j = i₀ <;> simp [shiftFwd, shiftInv, hj])
  refine ⟨i₀, τ.trans e, ?_⟩
  change e (shiftFwd (X i₀)) = e (X i₀) + C r
  rw [show shiftFwd (X i₀) = X i₀ + C r by simp [shiftFwd], map_add, ← algebraMap_eq, e.commutes]

/-- Over a nontrivial commutative semiring `R`, no constant polynomial `C r` is a coordinate of
`R[X_ι]`. -/
theorem not_isCoordinate_C {R ι : Type*} [CommSemiring R] [Nontrivial R] (r : R) :
    ¬ (C r : MvPolynomial ι R).IsCoordinate := by
  classical
  rintro ⟨i, e, he⟩
  have h1 : e.symm (C r) = C r := by rw [← algebraMap_eq, e.symm.commutes]
  have h2 : X i = C r := by rw [← e.symm_apply_apply (X i), he, h1]
  have hcoeff := congr_arg (fun q : MvPolynomial ι R ↦ q.coeff (Finsupp.single i 1)) h2
  have hne : Finsupp.single i 1 ≠ (0 : ι →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [coeff_X, ite_eq_left rfl, coeff_C, ite_eq_right hne] at hcoeff
  exact one_ne_zero hcoeff

private lemma aeval_map_algEquiv {R S ι : Type*} [CommSemiring R] [CommSemiring S] (ψ : R →+* S)
    (φ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (p : MvPolynomial ι R) :
    aeval (fun i ↦ map ψ (φ (X i))) (map ψ p) = map ψ (φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [map_C, aeval_C, show φ (C r) = C r by rw [← algebraMap_eq, φ.commutes, algebraMap_eq],
      map_C, algebraMap_eq]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X _ _ ih => simp only [map_mul, map_X, aeval_X, ih]

/-- Base change of an `R`-algebra automorphism `φ` of `R[X_ι]` along a ring homomorphism
`ψ : R →+* S`, yielding the `S`-algebra automorphism of `S[X_ι]` sending
`X i ↦ map ψ (φ (X i))`. -/
noncomputable def algEquivMap {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (ψ : R →+* S) (φ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :
    MvPolynomial ι S ≃ₐ[S] MvPolynomial ι S :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ map ψ (φ (X i))) (aeval fun i ↦ map ψ (φ.symm (X i)))
    (algHom_ext fun i ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        aeval_X, aeval_map_algEquiv ψ φ, φ.apply_symm_apply, map_X])
    (algHom_ext fun i ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        aeval_X, aeval_map_algEquiv ψ φ.symm, φ.symm_apply_apply, map_X])

/-- `MvPolynomial.algEquivMap` commutes with coefficient-wise base change `MvPolynomial.map`. -/
@[simp, grind =]
theorem algEquivMap_map {R S ι : Type*} [CommSemiring R] [CommSemiring S] (ψ : R →+* S)
    (φ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (p : MvPolynomial ι R) :
    algEquivMap ψ φ (map ψ p) = map ψ (φ p) :=
  aeval_map_algEquiv ψ φ p

/-- Action of `MvPolynomial.algEquivMap` on standard indeterminates `X i`. -/
@[simp, grind =]
theorem algEquivMap_X {R S ι : Type*} [CommSemiring R] [CommSemiring S] (ψ : R →+* S)
    (φ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (i : ι) :
    algEquivMap ψ φ (X i) = map ψ (φ (X i)) := by
  simpa using algEquivMap_map ψ φ (X i)

/-- Polynomial coordinates are preserved by base change along any ring homomorphism
`ψ : R →+* S`. -/
theorem IsCoordinate.map {R S ι : Type*} [CommSemiring R] [CommSemiring S] (ψ : R →+* S)
    {f : MvPolynomial ι R} (hf : f.IsCoordinate) : (map ψ f).IsCoordinate := by
  rcases hf with ⟨i, φ, rfl⟩
  exact ⟨i, algEquivMap ψ φ, algEquivMap_X ψ φ i⟩

/-- In characteristic `2`, the `(2 • μ)`-th monomial coefficient of `f ^ 2` equals the square of
the `μ`-th coefficient of `f`. -/
theorem coeff_sq_two_smul {L σ : Type*} [CommSemiring L] [CharP L 2]
    (f : MvPolynomial σ L) (μ : σ →₀ ℕ) : (f ^ 2).coeff (2 • μ) = (f.coeff μ) ^ 2 := by
  classical
  have h2L : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
  have hadd_sq : ∀ (a b : L), (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    calc (a + b) ^ 2 = a ^ 2 + (2 : L) * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2L, zero_mul, add_zero]
  have hadd_sq_p : ∀ (p q : MvPolynomial σ L), (p + q) ^ 2 = p ^ 2 + q ^ 2 := fun p q ↦ by
    have h2 : (2 : MvPolynomial σ L) = 0 := by
      rw [← Nat.cast_two, ← map_natCast C, Nat.cast_two, h2L, map_zero]
    calc (p + q) ^ 2 = p ^ 2 + (2 : MvPolynomial σ L) * (p * q) + q ^ 2 := by ring
      _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, add_zero]
  induction f using MvPolynomial.induction_on' with
  | monomial ν c =>
    rw [show (monomial ν c : MvPolynomial σ L) ^ 2 = monomial (2 • ν) (c ^ 2) by
      rw [sq, monomial_mul_monomial, two_smul, sq], coeff_monomial, coeff_monomial]
    simp
  | add _ _ ih₁ ih₂ =>
    rw [hadd_sq_p, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, ih₁, ih₂, hadd_sq]

end PolynomialCoordinates

/-! ### 2. Elementary, affine, and tame automorphisms and tame coordinates -/

section TameAutomorphisms

/-- If `w : ι → R[X_ι]` fixes every indeterminate `X j` with `j ≠ i`, then `aeval w` fixes every
polynomial in the subalgebra `R[X_j | j ≠ i]`. -/
theorem aeval_eq_self_of_mem_adjoin_compl {R ι : Type*} [CommSemiring R] {i : ι}
    (w : ι → MvPolynomial ι R) (hw : ∀ j : ι, j ≠ i → w j = X j) {p : MvPolynomial ι R}
    (hp : p ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) :
    aeval w p = p := by
  induction hp using Algebra.adjoin_induction with
  | mem _ hx =>
    rcases hx with ⟨j, hj, rfl⟩
    rw [aeval_X, hw j hj]
  | algebraMap r => exact (aeval w).commutes r
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]
  | mul _ _ _ _ hx hy => rw [map_mul, hx, hy]

/-- For an index `i : ι`, a unit `u : Rˣ`, and a polynomial `h ∈ R[X_j | j ≠ i]`, the elementary
`R`-algebra automorphism of `R[X_ι]` sending `X i ↦ C (u : R) * X i + h` and fixing `X j` for
`j ≠ i`, with inverse sending `X i ↦ C (↑u⁻¹ : R) * (X i - h)`. -/
noncomputable def elementaryAut {R ι : Type*} [CommRing R] (i : ι) (u : Rˣ)
    (h : MvPolynomial ι R) (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) :
    MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
  let _ := Classical.decEq ι
  AlgEquiv.ofAlgHom
    (aeval fun j ↦ if j = i then C (u : R) * X i + h else X j)
    (aeval fun j ↦ if j = i then C (↑u⁻¹ : R) * (X i - h) else X j)
    (algHom_ext fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, aeval_X, ↓reduceIte,
          map_mul, map_sub, aeval_C, algebraMap_eq]
        rw [aeval_eq_self_of_mem_adjoin_compl _ (fun k hki ↦ ite_eq_right hki) hh,
          add_sub_cancel_right, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]
      · simp [hji])
    (algHom_ext fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, aeval_X, ↓reduceIte,
          map_add, map_mul, aeval_C, algebraMap_eq]
        rw [aeval_eq_self_of_mem_adjoin_compl _ (fun k hki ↦ ite_eq_right hki) hh, ← mul_assoc,
          ← C_mul, Units.mul_inv, C_1, one_mul, sub_add_cancel]
      · simp [hji])

/-- Unfolding of `MvPolynomial.elementaryAut` on arbitrary polynomials via `aeval`. -/
theorem elementaryAut_def {R ι : Type*} [CommRing R] [DecidableEq ι] (i : ι) (u : Rˣ)
    (h : MvPolynomial ι R) (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι)))
    (f : MvPolynomial ι R) :
    elementaryAut i u h hh f =
      aeval (fun j ↦ if j = i then C (u : R) * X i + h else X j) f := by
  have hhom : (elementaryAut i u h hh).toAlgHom =
      aeval (fun j ↦ if j = i then C (u : R) * X i + h else X j) :=
    algHom_ext fun j ↦ by
      change aeval (fun k ↦ @ite _ (k = i) (Classical.decEq ι k i) (C (u : R) * X i + h) (X k))
          (X j) = _
      rw [aeval_X, aeval_X]
      congr 1
  exact AlgHom.congr_fun hhom f

@[simp, grind =]
theorem elementaryAut_apply_X_self {R ι : Type*} [CommRing R] (i : ι) (u : Rˣ)
    (h : MvPolynomial ι R) (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) :
    elementaryAut i u h hh (X i) = C (u : R) * X i + h := by
  classical rw [elementaryAut_def, aeval_X, ite_eq_left rfl]

/-- `MvPolynomial.elementaryAut` fixes every indeterminate `X j` with `j ≠ i`. -/
theorem elementaryAut_apply_X_of_ne {R ι : Type*} [CommRing R] {i j : ι} (u : Rˣ)
    (h : MvPolynomial ι R) (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) (hji : j ≠ i) :
    elementaryAut i u h hh (X j) = X j := by
  classical rw [elementaryAut_def, aeval_X, ite_eq_right hji]

@[simp, grind =]
theorem elementaryAut_symm_apply_X_self {R ι : Type*} [CommRing R] (i : ι) (u : Rˣ)
    (h : MvPolynomial ι R) (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) :
    (elementaryAut i u h hh).symm (X i) = C (↑u⁻¹ : R) * (X i - h) := by
  change aeval _ (X i) = _
  rw [aeval_X, ite_eq_left rfl]

/-- Subgroup of `Aut_R(R[X_ι])` generated by all elementary automorphisms `elementaryAut i u h hh`
at a fixed variable index `i : ι`. -/
noncomputable def fixingVarComplSubgroup {R ι : Type*} [CommRing R] (i : ι) :
    Subgroup (MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :=
  Subgroup.closure
    {σ | ∃ (u : Rˣ) (h : MvPolynomial ι R)
      (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))), σ = elementaryAut i u h hh}

/-- Definitional unfolding of `MvPolynomial.fixingVarComplSubgroup`. -/
theorem fixingVarComplSubgroup_def {R ι : Type*} [CommRing R] (i : ι) :
    fixingVarComplSubgroup (R := R) i =
      Subgroup.closure
        {σ | ∃ (u : Rˣ) (h : MvPolynomial ι R)
          (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))), σ = elementaryAut i u h hh} :=
  rfl

/-- The elementary subgroup of `Aut_R(R[X_ι])`, generated by the union of
`fixingVarComplSubgroup i` over all `i : ι`. -/
noncomputable def elementarySubgroup (ι R : Type*) [CommRing R] :
    Subgroup (MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :=
  ⨆ i : ι, fixingVarComplSubgroup i

/-- Definitional unfolding of `MvPolynomial.elementarySubgroup`. -/
theorem elementarySubgroup_def (ι R : Type*) [CommRing R] :
    elementarySubgroup ι R = ⨆ i : ι, fixingVarComplSubgroup i :=
  rfl

private lemma mem_span_insert_one_range_X_comp {R ι : Type*} [CommRing R]
    {σ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R}
    (hσ : ∀ i : ι, σ (X i) ∈ Submodule.span R (insert 1 (Set.range X)))
    {p : MvPolynomial ι R} (hp : p ∈ Submodule.span R (insert 1 (Set.range X))) :
    σ p ∈ Submodule.span R (insert 1 (Set.range X)) := by
  have hmap : σ p = σ.toLinearMap p := rfl
  rw [hmap]
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hp
  rintro x (rfl | ⟨j, rfl⟩)
  · change σ 1 ∈ _
    rw [map_one]
    exact Submodule.subset_span (Set.mem_insert 1 _)
  · exact hσ j

/-- The affine subgroup of `Aut_R(R[X_ι])`, consisting of automorphisms `σ` such that both
`σ (X i)` and `σ.symm (X i)` lie in the `R`-linear span of `{1} ∪ {X j | j : ι}` for all `i : ι`. -/
noncomputable def affineSubgroup (ι R : Type*) [CommRing R] :
    Subgroup (MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) where
  carrier := {σ | ∀ i : ι,
    σ (X i) ∈ Submodule.span R (insert 1 (Set.range X)) ∧
      σ.symm (X i) ∈ Submodule.span R (insert 1 (Set.range X))}
  mul_mem' {σ τ} hσ hτ i := by
    refine ⟨?_, ?_⟩
    · change σ.toAlgHom (τ (X i)) ∈ _
      exact mem_span_insert_one_range_X_comp (σ := σ.toAlgHom) (fun j ↦ (hσ j).1) (hτ i).1
    · change τ.symm.toAlgHom (σ.symm (X i)) ∈ _
      exact mem_span_insert_one_range_X_comp (σ := τ.symm.toAlgHom) (fun j ↦ (hτ j).2) (hσ i).2
  one_mem' i := by
    have hX : (X i : MvPolynomial ι R) ∈ Submodule.span R (insert 1 (Set.range X)) :=
      Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i, rfl⟩)
    exact ⟨hX, hX⟩
  inv_mem' {σ} hσ i := ⟨(hσ i).2, (hσ i).1⟩

/-- Definitional characterization of membership in `MvPolynomial.affineSubgroup`. -/
theorem affineSubgroup_def (ι R : Type*) [CommRing R] :
    (affineSubgroup ι R : Set (MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R)) =
      {σ | ∀ i : ι,
        σ (X i) ∈ Submodule.span R (insert 1 (Set.range X)) ∧
          σ.symm (X i) ∈ Submodule.span R (insert 1 (Set.range X))} :=
  rfl

/-- The tame automorphism subgroup of `Aut_R(R[X_ι])`, generated by `elementarySubgroup ι R` and
`affineSubgroup ι R`. -/
noncomputable def tameSubgroup (ι R : Type*) [CommRing R] :
    Subgroup (MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :=
  elementarySubgroup ι R ⊔ affineSubgroup ι R

/-- Definitional unfolding of `MvPolynomial.tameSubgroup`. -/
theorem tameSubgroup_def (ι R : Type*) [CommRing R] :
    tameSubgroup ι R = elementarySubgroup ι R ⊔ affineSubgroup ι R :=
  rfl

/-- Every elementary automorphism `elementaryAut i u h hh` belongs to
`fixingVarComplSubgroup i`. -/
theorem elementaryAut_mem_fixingVarComplSubgroup {R ι : Type*} [CommRing R] (i : ι) (u : Rˣ)
    (h : MvPolynomial ι R) (hh : h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) :
    elementaryAut i u h hh ∈ fixingVarComplSubgroup i :=
  Subgroup.subset_closure ⟨u, h, hh, rfl⟩

/-- `fixingVarComplSubgroup i` is contained in `elementarySubgroup ι R`. -/
theorem fixingVarComplSubgroup_le_elementarySubgroup {R ι : Type*} [CommRing R] (i : ι) :
    fixingVarComplSubgroup i ≤ elementarySubgroup ι R :=
  le_iSup (fun j : ι ↦ fixingVarComplSubgroup (R := R) j) i

/-- `elementarySubgroup ι R` is contained in `tameSubgroup ι R`. -/
theorem elementarySubgroup_le_tameSubgroup {R ι : Type*} [CommRing R] :
    elementarySubgroup ι R ≤ tameSubgroup ι R :=
  le_sup_left

/-- Every variable-swap automorphism `swapAut i j` belongs to `affineSubgroup ι R`. -/
theorem swapAut_mem_affineSubgroup {R ι : Type*} [CommRing R] (i j : ι) :
    swapAut i j ∈ affineSubgroup ι R := by
  classical
  intro k
  have hmem : swapAut (R := R) i j (X k) ∈ Submodule.span R (insert 1 (Set.range X)) := by
    rw [swapAut_apply, rename_X]
    exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨Equiv.swap i j k, rfl⟩)
  exact ⟨hmem, by rwa [swapAut_symm]⟩

/-- `affineSubgroup ι R` is contained in `tameSubgroup ι R`. -/
theorem affineSubgroup_le_tameSubgroup {R ι : Type*} [CommRing R] :
    affineSubgroup ι R ≤ tameSubgroup ι R :=
  le_sup_right

/-- A polynomial `f ∈ R[X_ι]` over a commutative ring `R` is a *tame coordinate* if `e (X i) = f`
for some `i : ι` and some tame automorphism `e ∈ tameSubgroup ι R`. -/
def IsTameCoordinate {R ι : Type*} [CommRing R] (f : MvPolynomial ι R) : Prop :=
  ∃ (i : ι) (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R), e ∈ tameSubgroup ι R ∧ e (X i) = f

@[simp, grind =]
theorem isTameCoordinate_iff {R ι : Type*} [CommRing R] (f : MvPolynomial ι R) :
    f.IsTameCoordinate ↔
      ∃ (i : ι) (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R),
        e ∈ tameSubgroup ι R ∧ e (X i) = f :=
  Iff.rfl

/-- Every standard indeterminate `X i` is a tame coordinate of `R[X_ι]` over a commutative ring
`R`. -/
theorem isTameCoordinate_X {R ι : Type*} [CommRing R] (i : ι) :
    (X i : MvPolynomial ι R).IsTameCoordinate :=
  ⟨i, 1, Subgroup.one_mem _, rfl⟩

/-- Every tame coordinate of `R[X_ι]` over a commutative ring `R` is a polynomial coordinate. -/
theorem IsTameCoordinate.isCoordinate {R ι : Type*} [CommRing R] {f : MvPolynomial ι R}
    (hf : f.IsTameCoordinate) : f.IsCoordinate := by
  rcases hf with ⟨i, e, _, rfl⟩
  exact ⟨i, e, rfl⟩

private lemma C_mem_adjoin_compl {R ι : Type*} [CommSemiring R] (i : ι) (b : R) :
    (C b : MvPolynomial ι R) ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι)) := by
  rw [← algebraMap_eq]
  exact Subalgebra.algebraMap_mem _ b

/-- Over a field `k`, any nonzero affine transformation `C c * f + C b` (`c ≠ 0`) of a tame
coordinate `f ∈ k[X_ι]` is a tame coordinate. -/
theorem isTameCoordinate_C_mul_add_C {k ι : Type*} [Field k] {f : MvPolynomial ι k}
    (hf : f.IsTameCoordinate) {c : k} (hc : c ≠ 0) (b : k) :
    (C c * f + C b).IsTameCoordinate := by
  rcases hf with ⟨i, e, he_tame, rfl⟩
  let lin := elementaryAut i (Units.mk0 c hc) (C b) (C_mem_adjoin_compl i b)
  have hlin_tame : lin ∈ tameSubgroup ι k :=
    elementarySubgroup_le_tameSubgroup
      (fixingVarComplSubgroup_le_elementarySubgroup i
        (elementaryAut_mem_fixingVarComplSubgroup i _ _ _))
  refine ⟨i, e * lin, Subgroup.mul_mem _ he_tame hlin_tame, ?_⟩
  change e (lin (X i)) = C c * e (X i) + C b
  have heC : ∀ r : k, e (C r) = C r := fun r ↦ by rw [← algebraMap_eq, e.commutes]
  simp [lin, heC]

/-- Over a field `k`, any nonzero affine transformation `C c * f + C b` (`c ≠ 0`) of a coordinate
`f ∈ k[X_ι]` is a coordinate. -/
theorem isCoordinate_C_mul_add_C {k ι : Type*} [Field k] {f : MvPolynomial ι k}
    (hf : f.IsCoordinate) {c : k} (hc : c ≠ 0) (b : k) :
    (C c * f + C b).IsCoordinate := by
  rcases hf with ⟨i, e, rfl⟩
  obtain ⟨j, σ, hσ⟩ :=
    ((isTameCoordinate_C_mul_add_C (isTameCoordinate_X i) hc b).isCoordinate).algEquiv e
  have heC : ∀ r : k, e (C r) = C r := fun r ↦ by rw [← algebraMap_eq, e.commutes]
  exact ⟨j, σ, by simpa [heC] using hσ⟩

end TameAutomorphisms

/-! ### 3. Variable splitting and quotient hyperplanes -/

section VariableSplittingAndQuotients

/-- Canonical `R`-algebra isomorphism `R[X_0, ..., X_n] ≃ₐ[R] (R[T])[Y_0, ..., Y_{n-1}]` sending
`X 0 ↦ C Polynomial.X` and `X j.succ ↦ X j`. -/
noncomputable def finZeroPolynomialEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (renameEquiv R (_root_.finSuccEquiv n)).trans (optionEquivRight R (Fin n))

/-- Definitional unfolding of `MvPolynomial.finZeroPolynomialEquiv`. -/
theorem finZeroPolynomialEquiv_def (R : Type*) [CommSemiring R] (n : ℕ) :
    finZeroPolynomialEquiv R n =
      (renameEquiv R (_root_.finSuccEquiv n)).trans (optionEquivRight R (Fin n)) :=
  rfl

@[simp, grind =]
theorem finZeroPolynomialEquiv_X_zero (R : Type*) [CommSemiring R] (n : ℕ) :
    finZeroPolynomialEquiv R n (X 0) = C Polynomial.X := by
  simp [finZeroPolynomialEquiv]

@[simp, grind =]
theorem finZeroPolynomialEquiv_X_succ (R : Type*) [CommSemiring R] (n : ℕ) (j : Fin n) :
    finZeroPolynomialEquiv R n (X j.succ) = X j := by
  simp [finZeroPolynomialEquiv]

@[simp, grind =]
theorem finZeroPolynomialEquiv_C (R : Type*) [CommSemiring R] (n : ℕ) (r : R) :
    finZeroPolynomialEquiv R n (C r) = C (Polynomial.C r) := by
  simp [finZeroPolynomialEquiv]

@[simp, grind =]
theorem finZeroPolynomialEquiv_symm_C (R : Type*) [CommSemiring R] (n : ℕ) (P : Polynomial R) :
    (finZeroPolynomialEquiv R n).symm (C P) = Polynomial.aeval (X 0) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    apply (finZeroPolynomialEquiv R n).injective
    simp [algebraMap_eq]

@[simp, grind =]
theorem finZeroPolynomialEquiv_symm_X (R : Type*) [CommSemiring R] (n : ℕ) (j : Fin n) :
    (finZeroPolynomialEquiv R n).symm (X j) = X j.succ := by
  apply (finZeroPolynomialEquiv R n).injective
  simp

/-- A polynomial `p ∈ R[X_0, ..., X_{n+1}]` maps under `finZeroPolynomialEquiv R (n + 1)` to a
coordinate of `(R[T])[Y_0, ..., Y_n]` over `R[T]` if and only if some `R`-algebra automorphism of
`R[X_0, ..., X_{n+1}]` fixes `X 0` and maps `X 1` to `p`. -/
theorem isCoordinate_finZeroPolynomialEquiv_iff {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin (n + 2)) R) :
    (finZeroPolynomialEquiv R (n + 1) p).IsCoordinate ↔
      ∃ e : MvPolynomial (Fin (n + 2)) R ≃ₐ[R] MvPolynomial (Fin (n + 2)) R,
        e (X 0) = X 0 ∧ e (X 1) = p := by
  rw [isCoordinate_iff_exists_apply_X (0 : Fin (n + 1))]
  let e₀ := finZeroPolynomialEquiv R (n + 1)
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun ⟨e, he0, he1⟩ ↦ ?_⟩
  · let e : MvPolynomial (Fin (n + 2)) R ≃ₐ[R] MvPolynomial (Fin (n + 2)) R :=
      e₀.trans ((ψ.restrictScalars R).trans e₀.symm)
    refine ⟨e, ?_, ?_⟩
    · simp only [e, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, e₀,
        finZeroPolynomialEquiv_X_zero]
      rw [← algebraMap_eq, ψ.commutes Polynomial.X, algebraMap_eq, finZeroPolynomialEquiv_symm_C,
        Polynomial.aeval_X]
    · have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
      rw [h1]
      simp only [e, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, e₀,
        finZeroPolynomialEquiv_X_succ, hψ, AlgEquiv.symm_apply_apply]
  · let conjHom (τ : MvPolynomial (Fin (n + 2)) R ≃ₐ[R] MvPolynomial (Fin (n + 2)) R)
        (hτ0 : τ (X 0) = X 0) :
        MvPolynomial (Fin (n + 1)) (Polynomial R) →ₐ[Polynomial R]
          MvPolynomial (Fin (n + 1)) (Polynomial R) :=
      { (e₀.symm.trans (τ.trans e₀)).toRingEquiv.toRingHom with
        commutes' := fun P ↦ by
          change e₀ (τ (e₀.symm (C P))) = C P
          induction P using Polynomial.induction_on' with
          | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
          | monomial m r =>
            have hτC : τ (C r) = C r := by rw [← algebraMap_eq, τ.commutes, algebraMap_eq]
            rw [← Polynomial.C_mul_X_pow_eq_monomial]
            simp only [map_mul, map_pow, e₀, finZeroPolynomialEquiv_symm_C, Polynomial.aeval_C,
              Polynomial.aeval_X, hτ0, algebraMap_eq, hτC, finZeroPolynomialEquiv_C,
              finZeroPolynomialEquiv_X_zero] }
    have he_symm0 : e.symm (X 0) = X 0 := e.injective (by simp [he0])
    refine ⟨AlgEquiv.ofAlgHom (conjHom e he0) (conjHom e.symm he_symm0)
      (AlgHom.ext fun x ↦ by simp [conjHom]) (AlgHom.ext fun x ↦ by simp [conjHom]), ?_⟩
    change e₀ (e (e₀.symm (X 0))) = e₀ p
    rw [finZeroPolynomialEquiv_symm_X]
    exact congr_arg e₀ he1

/-- Over a commutative ring `R`, the principal ideal `(X 0)` in `R[X_0, ..., X_n]` equals the
kernel of evaluation `X 0 ↦ 0, X j.succ ↦ X j`. -/
theorem span_X_zero_eq_ker_aeval (R : Type*) [CommRing R] (n : ℕ) :
    Ideal.span {X (0 : Fin (n + 1))} =
      RingHom.ker
        (aeval (Fin.cases (0 : MvPolynomial (Fin n) R) X) :
          MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R).toRingHom := by
  let evalZero : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
    aeval (Fin.cases 0 X)
  let inclSucc : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
    rename Fin.succ
  have hsub_mem : ∀ g : MvPolynomial (Fin (n + 1)) R,
      g - inclSucc (evalZero g) ∈ Ideal.span {X (0 : Fin (n + 1))} := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [← algebraMap_eq, evalZero.commutes, inclSucc.commutes, sub_self]
      exact Ideal.zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have h0 : evalZero (p * X 0) = 0 := by simp [evalZero]
        rw [h0, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
      · have hj : inclSucc (evalZero (p * X j.succ)) = inclSucc (evalZero p) * X j.succ := by
          simp [evalZero, inclSucc]
        rw [hj, ← sub_mul]
        exact Ideal.mul_mem_right (X j.succ) _ hp
  refine le_antisymm ?_ (fun g hg ↦ ?_)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp
  · rw [RingHom.mem_ker] at hg
    have h := hsub_mem g
    change evalZero g = 0 at hg
    rwa [hg, map_zero, sub_zero] at h

/-- For every coordinate `f ∈ R[X_0, ..., X_n]` over a commutative ring `R`, the quotient algebra
`R[X_0, ..., X_n] ⧸ Ideal.span {f}` is isomorphic over `R` to `R[X_0, ..., X_{n-1}]`. -/
theorem IsCoordinate.nonempty_quotient_algEquiv {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsCoordinate) :
    Nonempty ((MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {f}) ≃ₐ[R] MvPolynomial (Fin n) R) := by
  obtain ⟨e, rfl⟩ := (isCoordinate_iff_exists_apply_X (0 : Fin (n + 1)) f).mp hf
  let I : Ideal (MvPolynomial (Fin (n + 1)) R) := Ideal.span {e (X 0)}
  let evalZero : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
    aeval (Fin.cases 0 X)
  let φ : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
    evalZero.comp e.symm.toAlgHom
  have hker : ∀ g ∈ I, φ g = 0 := by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    simp [φ, evalZero]
  let toFun : (MvPolynomial (Fin (n + 1)) R ⧸ I) →ₐ[R] MvPolynomial (Fin n) R :=
    Ideal.Quotient.liftₐ I φ hker
  let invFun : MvPolynomial (Fin n) R →ₐ[R] (MvPolynomial (Fin (n + 1)) R ⧸ I) :=
    (Ideal.Quotient.mkₐ R I).comp (e.toAlgHom.comp (rename Fin.succ))
  have hright : toFun.comp invFun = AlgHom.id R (MvPolynomial (Fin n) R) := by
    refine algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, invFun, rename_X, AlgEquiv.coe_toAlgHom]
    change φ (e (X j.succ)) = X j
    simp [φ, evalZero]
  have hleft : invFun.comp toFun = AlgHom.id R (MvPolynomial (Fin (n + 1)) R ⧸ I) := by
    refine Ideal.Quotient.algHom_ext R ?_
    have hcomp :
        ((invFun.comp toFun).comp (Ideal.Quotient.mkₐ R I)).comp e.toAlgHom =
          (Ideal.Quotient.mkₐ R I).comp e.toAlgHom := by
      refine algHom_ext fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change invFun (evalZero (e.symm (e (X 0)))) = Ideal.Quotient.mk I (e (X 0))
        rw [e.symm_apply_apply]
        have h0 : evalZero (X (0 : Fin (n + 1))) = 0 := by simp [evalZero]
        rw [h0, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
      · change invFun (evalZero (e.symm (e (X j.succ)))) = Ideal.Quotient.mk I (e (X j.succ))
        rw [e.symm_apply_apply]
        simp [invFun, evalZero]
    refine AlgHom.ext fun p ↦ ?_
    have hp := AlgHom.congr_fun hcomp (e.symm p)
    simpa [AlgHom.comp_apply] using hp
  exact ⟨AlgEquiv.ofAlgHom toFun invFun hright hleft⟩

end VariableSplittingAndQuotients

/-! ### 4. Chain rule and Jacobian smoothness -/

section ChainRuleAndJacobianSmoothness

/-- Multivariate partial-derivative chain rule for an `R`-algebra homomorphism
`φ : R[X_ι] →ₐ[R] R[X_κ]` over a finite index type `ι`. -/
theorem pderiv_algHom {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    (φ : MvPolynomial ι R →ₐ[R] MvPolynomial κ R) (k : κ) (f : MvPolynomial ι R) :
    pderiv k (φ f) = ∑ j : ι, φ (pderiv j f) * pderiv k (φ (X j)) := by
  have hφ : φ = aeval (fun j : ι ↦ φ (X j)) := algHom_ext fun j ↦ by simp
  conv_lhs => rw [hφ]
  rw [pderiv_aeval]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hφ]

/-- For any coordinate `f ∈ R[X_ι]` over a commutative semiring `R` and finite variable type `ι`,
the partial derivatives `{pderiv k f | k : ι}` generate the unit ideal of `R[X_ι]`. -/
theorem IsCoordinate.span_range_pderiv_eq_top {R ι : Type*} [CommSemiring R] [Finite ι]
    {f : MvPolynomial ι R} (hf : f.IsCoordinate) :
    Ideal.span (Set.range fun k : ι ↦ pderiv k f) = ⊤ := by
  cases nonempty_fintype ι
  rcases hf with ⟨i₀, e, rfl⟩
  rw [Ideal.eq_top_iff_one]
  have hchain := pderiv_algHom e.symm.toAlgHom i₀ (e (X i₀))
  simp only [AlgEquiv.coe_toAlgHom, e.symm_apply_apply, pderiv_X_self] at hchain
  have h1 := congr_arg e hchain
  rw [map_one, map_sum] at h1
  rw [h1]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  simp only [map_mul, e.apply_symm_apply]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- At every `S`-point `x : ι → S` over a nontrivial commutative `R`-algebra `S` (`ι` finite),
at least one partial derivative of any coordinate `f ∈ R[X_ι]` evaluates to a nonzero element of
`S`. -/
theorem IsCoordinate.exists_aeval_pderiv_ne_zero {R S ι : Type*} [CommSemiring R]
    [CommSemiring S] [Nontrivial S] [Algebra R S] [Finite ι] {f : MvPolynomial ι R}
    (hf : f.IsCoordinate) (x : ι → S) :
    ∃ k : ι, aeval x (pderiv k f) ≠ 0 := by
  by_contra! hall
  have hmem : (1 : MvPolynomial ι R) ∈ Ideal.span (Set.range fun k : ι ↦ pderiv k f) := by
    rw [hf.span_range_pderiv_eq_top]
    exact Submodule.mem_top
  have hker : Ideal.span (Set.range fun k : ι ↦ pderiv k f) ≤
      RingHom.ker (aeval x : MvPolynomial ι R →ₐ[R] S).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hall k
  have h10 : (aeval x : MvPolynomial ι R →ₐ[R] S) 1 = 0 := hker hmem
  rw [map_one] at h10
  exact one_ne_zero h10

/-- Singular-point non-coordinate criterion: if all partial derivatives of `f ∈ R[X_ι]` (`ι`
finite) vanish simultaneously at an `S`-point `x : ι → S` over a nontrivial commutative `R`-algebra
`S`, then `f` is not a coordinate of `R[X_ι]` over `R`. -/
theorem not_isCoordinate_of_forall_aeval_pderiv_eq_zero {R S ι : Type*} [CommSemiring R]
    [CommSemiring S] [Nontrivial S] [Algebra R S] [Finite ι] {f : MvPolynomial ι R}
    (x : ι → S) (hsing : ∀ k : ι, aeval x (pderiv k f) = 0) :
    ¬ f.IsCoordinate :=
  fun hf ↦ let ⟨k, hk⟩ := hf.exists_aeval_pderiv_ne_zero x; hk (hsing k)

end ChainRuleAndJacobianSmoothness

/-! ### 5. Univariate coordinate subalgebras -/

section UnivariateCoordinateSubalgebras

/-- For any coordinate `p ∈ R[X_ι]` over a commutative semiring `R`, univariate evaluation
`Polynomial.aeval p : R[T] →ₐ[R] R[X_ι]` is injective. -/
theorem aeval_injective_of_isCoordinate {R ι : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate) :
    Function.Injective (Polynomial.aeval p : Polynomial R →ₐ[R] MvPolynomial ι R) := by
  classical
  obtain ⟨i, e, rfl⟩ := hp
  refine Function.LeftInverse.injective
    (g := (aeval fun j ↦ if j = i then Polynomial.X else 0).comp e.symm.toAlgHom) fun P ↦ ?_
  rw [AlgHom.comp_apply, ← Polynomial.aeval_algHom_apply]
  simp [← Polynomial.aeval_algHom_apply]

/-- For any coordinate `p ∈ R[X_ι]` over a commutative semiring `R`, univariate evaluation
`P ↦ P(p)` induces an `R`-algebra isomorphism `R[T] ≃ₐ[R] R[p]`. -/
noncomputable def adjoinCoordinateAlgEquiv {R ι : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate) :
    Polynomial R ≃ₐ[R] Algebra.adjoin R ({p} : Set (MvPolynomial ι R)) :=
  (AlgEquiv.ofInjective (Polynomial.aeval p) (aeval_injective_of_isCoordinate hp)).trans
    (Subalgebra.equivOfEq _ _ (by
      rw [← Algebra.map_top, ← Polynomial.adjoin_X, AlgHom.map_adjoin_singleton,
        Polynomial.aeval_X]))

/-- Definitional unfolding of `MvPolynomial.adjoinCoordinateAlgEquiv`. -/
theorem adjoinCoordinateAlgEquiv_def {R ι : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate) :
    adjoinCoordinateAlgEquiv hp =
      (AlgEquiv.ofInjective (Polynomial.aeval p) (aeval_injective_of_isCoordinate hp)).trans
        (Subalgebra.equivOfEq _ _ (by
          rw [← Algebra.map_top, ← Polynomial.adjoin_X, AlgHom.map_adjoin_singleton,
            Polynomial.aeval_X])) :=
  rfl

@[simp, grind =]
theorem adjoinCoordinateAlgEquiv_apply {R ι : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate) (P : Polynomial R) :
    (adjoinCoordinateAlgEquiv hp P : MvPolynomial ι R) = Polynomial.aeval p P :=
  rfl

@[simp, grind =]
theorem adjoinCoordinateAlgEquiv_X {R ι : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate) :
    adjoinCoordinateAlgEquiv hp Polynomial.X = ⟨p, Algebra.self_mem_adjoin_singleton R p⟩ :=
  Subtype.ext (by simp)

@[simp, grind =]
theorem adjoinCoordinateAlgEquiv_symm_self {R ι : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate) :
    (adjoinCoordinateAlgEquiv hp).symm ⟨p, Algebra.self_mem_adjoin_singleton R p⟩ =
      Polynomial.X :=
  (adjoinCoordinateAlgEquiv hp).injective (Subtype.ext (by simp))

/-- Over an integral domain `R`, the univariate subalgebra `R[p]` generated by any coordinate
`p ∈ R[X_ι]` is factorially closed inside `R[X_ι]`. -/
theorem mul_mem_adjoin_coordinate_iff {R ι : Type*} [CommRing R] [IsDomain R]
    {p a b : MvPolynomial ι R} (hp : p.IsCoordinate) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ∈ Algebra.adjoin R ({p} : Set (MvPolynomial ι R)) ↔
      a ∈ Algebra.adjoin R ({p} : Set (MvPolynomial ι R)) ∧
        b ∈ Algebra.adjoin R ({p} : Set (MvPolynomial ι R)) := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha_mem, hb_mem⟩ ↦ Subalgebra.mul_mem _ ha_mem hb_mem⟩
  classical
  rcases hp with ⟨i, e, rfl⟩
  let equivOpt : ι ≃ Option {j : ι // j ≠ i} :=
    { toFun := fun j ↦ if h : j = i then none else some ⟨j, h⟩
      invFun := fun o ↦ o.elim i Subtype.val
      left_inv := fun j ↦ by by_cases h : j = i <;> simp [h]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some j => simp [j.property] }
  let Φ : MvPolynomial ι R ≃ₐ[R] MvPolynomial {j : ι // j ≠ i} (Polynomial R) :=
    e.symm.trans ((renameEquiv R equivOpt).trans (optionEquivRight R {j : ι // j ≠ i}))
  have hΦ_aeval : ∀ P : Polynomial R, Φ (Polynomial.aeval (e (X i)) P) = C P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
    | monomial m r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow]
      have hC : Φ (algebraMap R (MvPolynomial ι R) r) = C (Polynomial.C r) := by
        rw [algebraMap_eq]
        have heC : e.symm (C r) = C r := by rw [← algebraMap_eq, e.symm.commutes, algebraMap_eq]
        simp [Φ, heC]
      have hX : Φ (e (X i)) = C Polynomial.X := by simp [Φ, equivOpt]
      rw [hC, hX]
  have hmem_iff : ∀ f : MvPolynomial ι R,
      f ∈ Algebra.adjoin R ({e (X i)} : Set (MvPolynomial ι R)) ↔
        ∃ P : Polynomial R, Φ f = C P := by
    intro f
    have hrange : (Polynomial.aeval (e (X i)) : Polynomial R →ₐ[R] MvPolynomial ι R).range =
        Algebra.adjoin R ({e (X i)} : Set (MvPolynomial ι R)) := by
      rw [← Algebra.map_top, ← Polynomial.adjoin_X, AlgHom.map_adjoin_singleton,
        Polynomial.aeval_X]
    rw [← hrange, AlgHom.mem_range]
    exact ⟨fun ⟨P, hP⟩ ↦ ⟨P, hP ▸ hΦ_aeval P⟩,
      fun ⟨P, hP⟩ ↦ ⟨P, Φ.injective ((hΦ_aeval P).trans hP.symm)⟩⟩
  obtain ⟨P, hP⟩ := (hmem_iff (a * b)).mp hab
  have ha' : Φ a ≠ 0 := fun h0 ↦ ha (Φ.injective (h0.trans (map_zero Φ).symm))
  have hb' : Φ b ≠ 0 := fun h0 ↦ hb (Φ.injective (h0.trans (map_zero Φ).symm))
  have hdeg : (Φ a * Φ b).totalDegree = 0 := by rw [← map_mul, hP, totalDegree_C]
  rw [totalDegree_mul_of_isDomain ha' hb', Nat.add_eq_zero_iff] at hdeg
  exact ⟨(hmem_iff a).mpr ⟨(Φ a).coeff 0, totalDegree_eq_zero_iff_eq_C.mp hdeg.1⟩,
    (hmem_iff b).mpr ⟨(Φ b).coeff 0, totalDegree_eq_zero_iff_eq_C.mp hdeg.2⟩⟩

private theorem isUnit_coe_adjoin_coordinate_iff {R ι : Type*} [CommRing R] [IsDomain R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate)
    (x : Algebra.adjoin R ({p} : Set (MvPolynomial ι R))) :
    IsUnit (x : MvPolynomial ι R) ↔ IsUnit x := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ hx.map (Algebra.adjoin R ({p} : Set _)).val.toRingHom⟩
  have hinv_mem : (↑u⁻¹ : MvPolynomial ι R) ∈ Algebra.adjoin R ({p} : Set (MvPolynomial ι R)) :=
    ((mul_mem_adjoin_coordinate_iff hp u.ne_zero u⁻¹.ne_zero).mp
      (Units.mul_inv u ▸ Subalgebra.one_mem _)).2
  exact ⟨⟨x, ⟨↑u⁻¹, hinv_mem⟩, Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩

/-- For any coordinate `p ∈ R[X_ι]` over an integral domain `R`, an element `x ∈ R[p]` that is
irreducible in `R[X_ι]` maps under `(adjoinCoordinateAlgEquiv hp).symm` to an irreducible
univariate polynomial in `R[T]`. -/
theorem irreducible_adjoinCoordinateAlgEquiv_symm {R ι : Type*} [CommRing R] [IsDomain R]
    {p : MvPolynomial ι R} (hp : p.IsCoordinate)
    {x : Algebra.adjoin R ({p} : Set (MvPolynomial ι R))}
    (hx : Irreducible (x : MvPolynomial ι R)) :
    Irreducible ((adjoinCoordinateAlgEquiv hp).symm x) := by
  let eₚ := adjoinCoordinateAlgEquiv hp
  have hx_sub : Irreducible x :=
    ⟨(isUnit_coe_adjoin_coordinate_iff hp x).not.mp hx.not_isUnit, fun a b hab ↦
      (hx.isUnit_or_isUnit (congr_arg Subtype.val hab)).imp
        (isUnit_coe_adjoin_coordinate_iff hp a).mp (isUnit_coe_adjoin_coordinate_iff hp b).mp⟩
  exact ⟨fun hu ↦ hx_sub.not_isUnit (eₚ.apply_symm_apply x ▸ hu.map eₚ.toRingEquiv.toRingHom),
    fun P₁ P₂ hmul ↦ (hx_sub.isUnit_or_isUnit
      (by rw [← map_mul, ← hmul, eₚ.apply_symm_apply])).imp
      (fun h ↦ eₚ.symm_apply_apply P₁ ▸ h.map eₚ.symm.toRingEquiv.toRingHom)
      (fun h ↦ eₚ.symm_apply_apply P₂ ▸ h.map eₚ.symm.toRingEquiv.toRingHom)⟩

/-- Over any field `k`, any two elements `f₁, f₂` in the univariate subalgebra `k[p]` generated by
a coordinate `p ∈ k[X_ι]` are algebraically dependent over `k`. -/
theorem not_algebraicIndependent_of_mem_adjoin_coordinate {k ι : Type*} [Field k]
    {p f₁ f₂ : MvPolynomial ι k} (hp : p.IsCoordinate)
    (hf₁ : f₁ ∈ Algebra.adjoin k ({p} : Set (MvPolynomial ι k)))
    (hf₂ : f₂ ∈ Algebra.adjoin k ({p} : Set (MvPolynomial ι k))) :
    ¬ AlgebraicIndependent k ![f₁, f₂] := by
  intro hind
  let Aₚ := Algebra.adjoin k ({p} : Set (MvPolynomial ι k))
  let eₚ := adjoinCoordinateAlgEquiv hp
  let g : Fin 2 → Aₚ := ![⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩]
  have hg_ind : AlgebraicIndependent k g := by
    refine (AlgHom.algebraicIndependent_iff Aₚ.val Subtype.val_injective).mp ?_
    convert hind using 1
    ext j
    fin_cases j <;> rfl
  have hh_ind : AlgebraicIndependent k (eₚ.symm ∘ g) :=
    (AlgHom.algebraicIndependent_iff eₚ.symm.toAlgHom eₚ.symm.injective).mpr hg_ind
  have htb : IsTranscendenceBasis k (eₚ.symm ∘ g) :=
    hh_ind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by
      rw [Polynomial.trdeg_of_isDomain]
      simp)
  have hcard := htb.lift_cardinalMk_eq_trdeg
  rw [Polynomial.trdeg_of_isDomain] at hcard
  simp at hcard

end UnivariateCoordinateSubalgebras

/-! ### 6. Non-degenerate `[Nontrivial]` witnesses -/

section Witnesses

/-- Non-degenerate positive witness for `MvPolynomial.IsCoordinate` on `ℤ[X_0, X_1]`: the sheared
polynomial `X 0 + X 1 ^ 2` is a polynomial coordinate over `ℤ`. -/
theorem exists_nontrivial_isCoordinate :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      f.IsCoordinate := by
  have hh : (X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ∈
      Algebra.adjoin ℤ ((X : Fin 2 → MvPolynomial (Fin 2) ℤ) '' ({(0 : Fin 2)}ᶜ : Set (Fin 2))) :=
    pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by decide : (1 : Fin 2) ≠ 0))) 2
  refine ⟨ℤ, inferInstance, inferInstance, (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ), ?_⟩
  exact ⟨0, elementaryAut 0 1 (X 1 ^ 2) hh, by simp⟩

/-- Non-degenerate negative witness for `MvPolynomial.IsCoordinate` on `ℤ[X_0, X_1]`: the quadratic
monomial `X 0 ^ 2` is nonzero and nonconstant, yet not a polynomial coordinate over `ℤ` because its
partial derivatives vanish at `(0, 0)`. -/
theorem exists_nontrivial_not_isCoordinate :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      f ≠ 0 ∧ ¬ f.IsCoordinate := by
  refine ⟨ℤ, inferInstance, inferInstance, (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ),
    pow_ne_zero 2 (X_ne_zero 0), ?_⟩
  refine not_isCoordinate_of_forall_aeval_pderiv_eq_zero (0 : Fin 2 → ℤ) fun k ↦ ?_
  fin_cases k <;> simp [pow_two, Derivation.leibniz]

/-- Non-degenerate positive witness for `MvPolynomial.IsTameCoordinate` on `ℤ[X_0, X_1]`: the
sheared polynomial `X 0 + X 1 ^ 2` is a tame coordinate over `ℤ`. -/
theorem exists_nontrivial_isTameCoordinate :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      f.IsTameCoordinate := by
  have hh : (X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ∈
      Algebra.adjoin ℤ ((X : Fin 2 → MvPolynomial (Fin 2) ℤ) '' ({(0 : Fin 2)}ᶜ : Set (Fin 2))) :=
    pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by decide : (1 : Fin 2) ≠ 0))) 2
  refine ⟨ℤ, inferInstance, inferInstance, (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ), ?_⟩
  exact ⟨0, elementaryAut 0 1 (X 1 ^ 2) hh,
    elementarySubgroup_le_tameSubgroup
      (fixingVarComplSubgroup_le_elementarySubgroup 0
        (elementaryAut_mem_fixingVarComplSubgroup 0 1 (X 1 ^ 2) hh)), by simp⟩

/-- Non-degenerate negative witness for `MvPolynomial.IsTameCoordinate` on `ℤ[X_0, X_1]`: the
quadratic monomial `X 0 ^ 2` is nonzero and not a tame coordinate over `ℤ`. -/
theorem exists_nontrivial_not_isTameCoordinate :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      f ≠ 0 ∧ ¬ f.IsTameCoordinate := by
  refine ⟨ℤ, inferInstance, inferInstance, (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ),
    pow_ne_zero 2 (X_ne_zero 0), fun hf ↦ ?_⟩
  refine not_isCoordinate_of_forall_aeval_pderiv_eq_zero (0 : Fin 2 → ℤ) (fun k ↦ ?_)
    hf.isCoordinate
  fin_cases k <;> simp [pow_two, Derivation.leibniz]

end Witnesses

end MvPolynomial
