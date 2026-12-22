module

public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multivariate Lagrange Point Indicators, Interpolation Spaces, and Unitriangular Newton Bases

This module develops the domain-agnostic multivariate polynomial interpolation foundations over an
arbitrary field `K` and variable index type `σ` underlying the Buchberger--Möller algorithm and
zero-dimensional point-ideal algebra:

1. **Vanishing-ideal radicality and finite-set evaluation**: over any field extension `K / k`,
   `MvPolynomial.vanishingIdeal k V` is radical (`MvPolynomial.isRadical_vanishingIdeal`,
   `MvPolynomial.radical_vanishingIdeal`). For any finite point set `Ξ : Finset (σ → K)`, bundling
   pointwise `aeval` defines `MvPolynomial.evalOnFinset Ξ : MvPolynomial σ K →ₐ[K] (Ξ → K)` with
   kernel `MvPolynomial.vanishingIdeal K (Ξ : Set (σ → K))`.
2. **Multivariate Lagrange point indicators and coordinate-ring isomorphism**: separating distinct
   points of `Ξ` along single coordinates constructs `MvPolynomial.lagrangePointIndicator Ξ ξ`
   evaluating to Kronecker delta `δ_{η, ξ}` on `Ξ`. Consequently `MvPolynomial.evalOnFinset Ξ` is
   surjective and induces the `K`-algebra isomorphism
   `MvPolynomial.quotientVanishingIdealAlgEquiv Ξ :
   (MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ) ≃ₐ[K] (Ξ → K)`, establishing `Module.Finite` and
   `Module.finrank K (MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ) = Ξ.card`.
3. **Multivariate interpolation spaces and Lagrange projectors**: a `K`-submodule `P` of
   `MvPolynomial σ K` satisfies `MvPolynomial.IsInterpolationSpace Ξ P` when restricting
   `evalOnFinset Ξ` to `P` is bijective. This yields `IsInterpolationSpace.evalLinearEquiv`,
   `Module.finrank K P = Ξ.card`, the direct-sum decomposition
   `IsCompl P ((vanishingIdeal K ↑Ξ).restrictScalars K)`, and the idempotent `K`-linear endomorphism
   `IsInterpolationSpace.lagrangeProjector` with kernel `vanishingIdeal K ↑Ξ` and range `P`.
4. **Unitriangular Newton bases**: `MvPolynomial.IsNewtonBasis Ξ P q ξ` packages a spanning family
   `q : ι → MvPolynomial σ K` and enumeration `ξ : ι ≃ Ξ` satisfying the upper unitriangular law
   `aeval (ξ i).1 (q j) = δ_{i, j}` for `i ≤ j`. Any such family is `K`-linearly independent,
   defines a `K`-basis `IsNewtonBasis.basis` of `P`, and forces `IsInterpolationSpace Ξ P`;
   conversely, any `ι`-indexed unitriangular family inside an interpolation space `P` automatically
   spans `P` (`IsNewtonBasis.of_isInterpolationSpace`).
5. **Affine geometry separation witnesses over `ℚ`**: for the degree-at-most-`1` subspace
   `P₁ = span_ℚ {1, X 0, X 1}` in `MvPolynomial (Fin 2) ℚ`, the non-collinear triangle
   `{![0, 0], ![1, 0], ![0, 1]}` admits the explicit unitriangular Newton basis `![1, X 0, X 1]` and
   satisfies `IsInterpolationSpace`, whereas the collinear triple `{![0, 0], ![1, 0], ![2, 0]}` of
   the same cardinality `3` fails `IsInterpolationSpace`.

## Main declarations

* Vanishing ideals and finite evaluation: `MvPolynomial.isRadical_vanishingIdeal`,
  `MvPolynomial.radical_vanishingIdeal`, `MvPolynomial.evalOnFinset`,
  `MvPolynomial.evalOnFinset_def`, `MvPolynomial.evalOnFinset_apply`,
  `MvPolynomial.ker_evalOnFinset`, `MvPolynomial.ker_evalOnFinset_toLinearMap`.
* Lagrange point indicators and quotient equivalence: `MvPolynomial.lagrangePointIndicator`,
  `MvPolynomial.lagrangePointIndicator_def`, `MvPolynomial.aeval_lagrangePointIndicator_self`,
  `MvPolynomial.aeval_lagrangePointIndicator_of_ne`, `MvPolynomial.aeval_lagrangePointIndicator`,
  `MvPolynomial.linearIndependent_lagrangePointIndicator`,
  `MvPolynomial.sum_lagrangePointIndicator_sub_one_mem_vanishingIdeal`,
  `MvPolynomial.evalOnFinset_surjective`, `MvPolynomial.quotientVanishingIdealAlgEquiv`,
  `MvPolynomial.quotientVanishingIdealAlgEquiv_mk`,
  `MvPolynomial.moduleFinite_quotient_vanishingIdeal`,
  `MvPolynomial.finrank_quotient_vanishingIdeal`,
  `MvPolynomial.mk_lagrangePointIndicator_mul_self`,
  `MvPolynomial.mk_lagrangePointIndicator_mul_of_ne`,
  `MvPolynomial.sum_mk_lagrangePointIndicator`,
  `MvPolynomial.quotientVanishingIdealIndicatorBasis`,
  `MvPolynomial.quotientVanishingIdealIndicatorBasis_apply`.
* Interpolation spaces and Lagrange projectors: `MvPolynomial.IsInterpolationSpace`,
  `MvPolynomial.isInterpolationSpace_def`, `MvPolynomial.isInterpolationSpace_iff`,
  `MvPolynomial.isInterpolationSpace_empty`, `MvPolynomial.isInterpolationSpace_empty_iff`,
  `MvPolynomial.IsInterpolationSpace.evalLinearEquiv`,
  `MvPolynomial.IsInterpolationSpace.moduleFinite`,
  `MvPolynomial.IsInterpolationSpace.finrank_eq_card`,
  `MvPolynomial.IsInterpolationSpace.disjoint_vanishingIdeal`,
  `MvPolynomial.IsInterpolationSpace.eq_zero_of_mem_vanishingIdeal`,
  `MvPolynomial.IsInterpolationSpace.eq_of_sub_mem_vanishingIdeal`,
  `MvPolynomial.IsInterpolationSpace.isCompl_vanishingIdeal`,
  `MvPolynomial.isInterpolationSpace_of_finrank_eq_card_of_disjoint`,
  `MvPolynomial.isInterpolationSpace_iff_finrank_and_disjoint`,
  `MvPolynomial.isInterpolationSpace_of_isCompl`,
  `MvPolynomial.isInterpolationSpace_iff_isCompl`,
  `MvPolynomial.IsInterpolationSpace.lagrangeProjector`,
  `MvPolynomial.IsInterpolationSpace.lagrangeProjector_eq_iff`,
  `MvPolynomial.IsInterpolationSpace.lagrangeProjector_eq_zero_iff`,
  `MvPolynomial.IsInterpolationSpace.eq_lagrangeProjector_of_range_of_ker`.
* Unitriangular Newton bases and sequential Newton reduction: `MvPolynomial.IsNewtonBasis`,
  `MvPolynomial.isNewtonBasis_def`, `MvPolynomial.IsNewtonBasis.linearIndependent`,
  `MvPolynomial.IsNewtonBasis.basis`, `MvPolynomial.IsNewtonBasis.isInterpolationSpace`,
  `MvPolynomial.IsNewtonBasis.of_isInterpolationSpace`, `MvPolynomial.bmNewtonReduce`,
  `MvPolynomial.bmNewtonInterpolant`, `MvPolynomial.bmNewtonCoeffs`,
  `MvPolynomial.bmNewtonInterpolant_eq_sum_fin`, `MvPolynomial.getElem_bmNewtonCoeffs_eq_sub_sum`,
  `MvPolynomial.aeval_bmNewtonReduce_eq_zero`, `MvPolynomial.pivotsEquivOfNodup`,
  `MvPolynomial.isNewtonBasis_of_unitriangular`,
  `MvPolynomial.bmNewtonInterpolant_eq_lagrangeProjector`.
* Concrete `Fin 2` over `ℚ` witnesses: `MvPolynomial.exists_isNewtonBasis_witness_triangle`,
  `MvPolynomial.isInterpolationSpace_witness_triangle`,
  `MvPolynomial.not_isInterpolationSpace_witness_collinear`,
  `MvPolynomial.isInterpolationSpace_witness_collinear_quad`,
  `MvPolynomial.card_eq_three_and_not_isInterpolationSpace_witness_collinear`,
  `MvPolynomial.lagrangeProjector_X_zero_sq_witness_triangle`.

## References

* Xiaoying Wang, Shugong Zhang, Tian Dong, *A Bivariate Preprocessing Paradigm for
  Buchberger-Möller Algorithm*, arXiv:1001.1186 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Radicality of vanishing ideals and evaluation on finite point sets -/

section VanishingIdealRadical

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Over any field extension `K / k` and variable index type `σ`, the vanishing ideal
`vanishingIdeal k V` of an arbitrary subset `V : Set (σ → K)` is radical. -/
theorem isRadical_vanishingIdeal (V : Set (σ → K)) : (vanishingIdeal k V).IsRadical := by
  rintro p ⟨n, hn⟩
  rw [mem_vanishingIdeal_iff] at hn ⊢
  exact fun ξ hξ ↦ eq_zero_of_pow_eq_zero (by rw [← map_pow, hn ξ hξ])

/-- The radical of `vanishingIdeal k V` equals `vanishingIdeal k V`. -/
theorem radical_vanishingIdeal (V : Set (σ → K)) :
    (vanishingIdeal k V).radical = vanishingIdeal k V :=
  (isRadical_vanishingIdeal V).radical

end VanishingIdealRadical

section EvalOnFinset

variable {σ K : Type*} [Field K]

/-- Evaluation of multivariate polynomials in `MvPolynomial σ K` at all points of a finite affine
subset `Ξ : Finset (σ → K)`, bundled as a `K`-algebra homomorphism
`MvPolynomial σ K →ₐ[K] (Ξ → K)`. -/
noncomputable def evalOnFinset (Ξ : Finset (σ → K)) : MvPolynomial σ K →ₐ[K] (Ξ → K) :=
  AlgHom.pi fun ξ : Ξ ↦ aeval ξ.val

/-- Function-level formula for `MvPolynomial.evalOnFinset`. -/
theorem evalOnFinset_def (Ξ : Finset (σ → K)) (p : MvPolynomial σ K) :
    evalOnFinset Ξ p = fun ξ ↦ aeval ξ.val p :=
  rfl

@[simp, grind =]
theorem evalOnFinset_apply (Ξ : Finset (σ → K)) (p : MvPolynomial σ K) (ξ : Ξ) :
    evalOnFinset Ξ p ξ = aeval ξ.val p :=
  rfl

/-- The ring-homomorphism kernel of `evalOnFinset Ξ` is the vanishing ideal of `Ξ`. -/
@[simp]
theorem ker_evalOnFinset (Ξ : Finset (σ → K)) :
    RingHom.ker (evalOnFinset Ξ : MvPolynomial σ K →+* (Ξ → K)) =
      vanishingIdeal K (Ξ : Set (σ → K)) := by
  ext p
  simp [RingHom.mem_ker, funext_iff]

/-- The `K`-linear kernel of `(evalOnFinset Ξ).toLinearMap` is `vanishingIdeal K ↑Ξ` viewed as a
`K`-submodule of `MvPolynomial σ K`. -/
theorem ker_evalOnFinset_toLinearMap (Ξ : Finset (σ → K)) :
    LinearMap.ker (evalOnFinset Ξ).toLinearMap =
      (vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K := by
  ext p
  simp [LinearMap.mem_ker, funext_iff]

/-! ### 2. Multivariate Lagrange point indicators and quotient isomorphism -/

/-- Multivariate Lagrange point-indicator polynomial attached to `ξ : σ → K` relative to a finite
point set `Ξ : Finset (σ → K)`. For each `η ∈ Ξ` with `η ≠ ξ`, a separating coordinate `i : σ`
satisfying `ξ i ≠ η i` is normalized into the linear factor
`C (ξ i - η i)⁻¹ * (X i - C (η i))`. -/
noncomputable def lagrangePointIndicator (Ξ : Finset (σ → K)) (ξ : σ → K) : MvPolynomial σ K := by
  classical
  exact ∏ η ∈ (Ξ.erase ξ).attach,
    let i := Classical.choose (Function.ne_iff.1 (Finset.ne_of_mem_erase η.property).symm)
    C (ξ i - η.val i)⁻¹ * (X i - C (η.val i))

/-- Explicit product formula for `MvPolynomial.lagrangePointIndicator` over `(Ξ.erase ξ).attach`. -/
theorem lagrangePointIndicator_def [DecidableEq (σ → K)] (Ξ : Finset (σ → K)) (ξ : σ → K) :
    lagrangePointIndicator Ξ ξ =
      ∏ η ∈ (Ξ.erase ξ).attach,
        let i := Classical.choose (Function.ne_iff.1 (Finset.ne_of_mem_erase η.property).symm)
        C (ξ i - η.val i)⁻¹ * (X i - C (η.val i)) :=
  Subsingleton.elim ‹DecidableEq (σ → K)› (Classical.decEq (σ → K)) ▸ rfl

@[simp]
theorem lagrangePointIndicator_empty (ξ : σ → K) :
    lagrangePointIndicator (∅ : Finset (σ → K)) ξ = 1 := by
  classical
  simp [lagrangePointIndicator_def]

@[simp]
theorem lagrangePointIndicator_singleton (ξ : σ → K) :
    lagrangePointIndicator ({ξ} : Finset (σ → K)) ξ = 1 := by
  classical
  rw [lagrangePointIndicator_def]
  exact Finset.prod_eq_one fun η _ ↦
    absurd (Finset.mem_singleton.1 (Finset.mem_of_mem_erase η.property))
      (Finset.ne_of_mem_erase η.property)

/-- Evaluating `lagrangePointIndicator Ξ ξ` at `ξ` itself yields `1`. -/
theorem aeval_lagrangePointIndicator_self (Ξ : Finset (σ → K)) (ξ : σ → K) :
    aeval ξ (lagrangePointIndicator Ξ ξ) = 1 := by
  classical
  rw [lagrangePointIndicator_def, map_prod]
  refine Finset.prod_eq_one fun η _ ↦ ?_
  set i := Classical.choose (Function.ne_iff.1 (Finset.ne_of_mem_erase η.property).symm)
  have hi : ξ i ≠ η.val i :=
    Classical.choose_spec (Function.ne_iff.1 (Finset.ne_of_mem_erase η.property).symm)
  simp [inv_mul_cancel₀ (sub_ne_zero.2 hi)]

/-- Evaluating `lagrangePointIndicator Ξ ξ` at any point `η ∈ Ξ` distinct from `ξ` yields `0`. -/
theorem aeval_lagrangePointIndicator_of_ne {Ξ : Finset (σ → K)} {ξ η : σ → K} (hη : η ∈ Ξ)
    (hne : η ≠ ξ) : aeval η (lagrangePointIndicator Ξ ξ) = 0 := by
  classical
  rw [lagrangePointIndicator_def, map_prod]
  have hmem : η ∈ Ξ.erase ξ := Finset.mem_erase.2 ⟨hne, hη⟩
  exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨η, hmem⟩) (by simp)

/-- Kronecker-delta evaluation law for `lagrangePointIndicator Ξ ξ` on `Ξ`. -/
@[simp, grind =]
theorem aeval_lagrangePointIndicator {Ξ : Finset (σ → K)} {ξ η : σ → K} [Decidable (η = ξ)]
    (hη : η ∈ Ξ) :
    aeval η (lagrangePointIndicator Ξ ξ) = if η = ξ then 1 else 0 := by
  by_cases h : η = ξ
  · subst h
    simpa using aeval_lagrangePointIndicator_self Ξ η
  · simp [h, aeval_lagrangePointIndicator_of_ne hη h]

/-- Multivariate Lagrange point indicators `(lagrangePointIndicator Ξ ξ.1)_{ξ : Ξ}` are
`K`-linearly independent in `MvPolynomial σ K`. -/
theorem linearIndependent_lagrangePointIndicator (Ξ : Finset (σ → K)) :
    LinearIndependent K (fun ξ : Ξ ↦ lagrangePointIndicator Ξ ξ.val) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c hc ξ ↦ ?_
  have h := congr_arg (aeval ξ.val) hc
  rw [map_sum, map_zero] at h
  have hsum : (∑ η : Ξ, aeval ξ.val (c η • lagrangePointIndicator Ξ η.val)) = c ξ := by
    rw [Finset.sum_eq_single ξ]
    · rw [map_smul, aeval_lagrangePointIndicator_self, smul_eq_mul, mul_one]
    · intro η _ hηξ
      rw [map_smul,
        aeval_lagrangePointIndicator_of_ne ξ.property (fun heq ↦ hηξ (Subtype.ext heq).symm),
        smul_eq_mul, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ ξ) hmem
  exact hsum.symm.trans h

/-- The sum of the multivariate Lagrange point indicators over `Ξ` is congruent to `1` modulo
`vanishingIdeal K ↑Ξ`. -/
theorem sum_lagrangePointIndicator_sub_one_mem_vanishingIdeal (Ξ : Finset (σ → K)) :
    (∑ ξ ∈ Ξ.attach, lagrangePointIndicator Ξ ξ.val) - 1 ∈
      vanishingIdeal K (Ξ : Set (σ → K)) := by
  rw [mem_vanishingIdeal_iff]
  intro η hη
  classical
  have hsum : (∑ ξ ∈ Ξ.attach, aeval η (lagrangePointIndicator Ξ ξ.val)) = 1 := by
    have hcongr :
        (∑ ξ ∈ Ξ.attach, aeval η (lagrangePointIndicator Ξ ξ.val)) =
          ∑ ξ ∈ Ξ.attach, if (⟨η, hη⟩ : Ξ) = ξ then (1 : K) else 0 := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [aeval_lagrangePointIndicator hη]
      by_cases h : (⟨η, hη⟩ : Ξ) = ξ
      · subst h; simp
      · have hval : η ≠ ξ.val := fun hv ↦ h (Subtype.ext hv)
        simp [h, hval]
    rw [hcongr, Finset.sum_ite_eq]
    simp
  rw [map_sub, map_sum, map_one, hsum, sub_self]

/-- Evaluating the explicit Lagrange interpolant
`∑ ξ ∈ Ξ.attach, C (f ξ) * lagrangePointIndicator Ξ ξ.1` on `Ξ` recovers `f`. -/
theorem evalOnFinset_sum_lagrangePointIndicator (Ξ : Finset (σ → K)) (f : Ξ → K) :
    evalOnFinset Ξ (∑ ξ ∈ Ξ.attach, C (f ξ) * lagrangePointIndicator Ξ ξ.val) = f := by
  classical
  ext η
  rw [evalOnFinset_apply, map_sum]
  have hsum :
      (∑ ξ ∈ Ξ.attach, aeval η.val (C (f ξ) * lagrangePointIndicator Ξ ξ.val)) =
        ∑ ξ ∈ Ξ.attach, if η = ξ then f ξ else 0 := by
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      aeval_lagrangePointIndicator η.property]
    by_cases h : η = ξ
    · subst h
      simp
    · have hval : η.val ≠ ξ.val := fun hv ↦ h (Subtype.ext hv)
      simp [h, hval]
  rw [hsum, Finset.sum_ite_eq]
  simp

/-- Surjectivity of `evalOnFinset Ξ` for any finite affine point set `Ξ : Finset (σ → K)`, proved
by explicit multivariate Lagrange interpolation
`∑ ξ ∈ Ξ.attach, C (f ξ) * lagrangePointIndicator Ξ ξ.1`. -/
theorem evalOnFinset_surjective (Ξ : Finset (σ → K)) :
    Function.Surjective (evalOnFinset Ξ) :=
  fun f ↦ ⟨∑ ξ ∈ Ξ.attach, C (f ξ) * lagrangePointIndicator Ξ ξ.val,
    evalOnFinset_sum_lagrangePointIndicator Ξ f⟩

/-- Canonical `K`-algebra isomorphism between the coordinate ring
`MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ` of a finite affine point set `Ξ` and the product algebra
`Ξ → K`. -/
noncomputable def quotientVanishingIdealAlgEquiv (Ξ : Finset (σ → K)) :
    (MvPolynomial σ K ⧸ vanishingIdeal K (Ξ : Set (σ → K))) ≃ₐ[K] (Ξ → K) :=
  (Ideal.quotientEquivAlgOfEq K (ker_evalOnFinset Ξ).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evalOnFinset_surjective Ξ))

/-- Definitional formula for `MvPolynomial.quotientVanishingIdealAlgEquiv`. -/
theorem quotientVanishingIdealAlgEquiv_def (Ξ : Finset (σ → K)) :
    quotientVanishingIdealAlgEquiv Ξ =
      (Ideal.quotientEquivAlgOfEq K (ker_evalOnFinset Ξ).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (evalOnFinset_surjective Ξ)) :=
  rfl

@[simp, grind =]
theorem quotientVanishingIdealAlgEquiv_mk (Ξ : Finset (σ → K)) (p : MvPolynomial σ K) :
    quotientVanishingIdealAlgEquiv Ξ
        (Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) p) =
      evalOnFinset Ξ p :=
  rfl

@[simp, grind =]
theorem quotientVanishingIdealAlgEquiv_symm_apply (Ξ : Finset (σ → K)) (f : Ξ → K) :
    (quotientVanishingIdealAlgEquiv Ξ).symm f =
      Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K)))
        (∑ ξ ∈ Ξ.attach, C (f ξ) * lagrangePointIndicator Ξ ξ.val) := by
  apply (quotientVanishingIdealAlgEquiv Ξ).injective
  rw [AlgEquiv.apply_symm_apply, quotientVanishingIdealAlgEquiv_mk,
    evalOnFinset_sum_lagrangePointIndicator]

/-- For any finite affine point set `Ξ : Finset (σ → K)`, the quotient
`MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ` is a finite-dimensional `K`-module. -/
theorem moduleFinite_quotient_vanishingIdeal (Ξ : Finset (σ → K)) :
    Module.Finite K (MvPolynomial σ K ⧸ vanishingIdeal K (Ξ : Set (σ → K))) :=
  Module.Finite.equiv (quotientVanishingIdealAlgEquiv Ξ).toLinearEquiv.symm

/-- The `K`-vector space dimension of `MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ` equals `Ξ.card`. -/
theorem finrank_quotient_vanishingIdeal (Ξ : Finset (σ → K)) :
    Module.finrank K (MvPolynomial σ K ⧸ vanishingIdeal K (Ξ : Set (σ → K))) = Ξ.card := by
  rw [LinearEquiv.finrank_eq (quotientVanishingIdealAlgEquiv Ξ).toLinearEquiv,
    Module.finrank_pi, Fintype.card_coe]

/-- Each multivariate Lagrange point indicator coset is idempotent in
`MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ`. -/
theorem mk_lagrangePointIndicator_mul_self (Ξ : Finset (σ → K)) (ξ : σ → K) :
    Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) (lagrangePointIndicator Ξ ξ) *
        Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) (lagrangePointIndicator Ξ ξ) =
      Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) (lagrangePointIndicator Ξ ξ) := by
  classical
  apply (quotientVanishingIdealAlgEquiv Ξ).injective
  ext ζ
  simp only [map_mul, quotientVanishingIdealAlgEquiv_mk, Pi.mul_apply, evalOnFinset_apply,
    aeval_lagrangePointIndicator ζ.property]
  split_ifs <;> simp

/-- Distinct multivariate Lagrange point indicator cosets are orthogonal in
`MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ`. -/
theorem mk_lagrangePointIndicator_mul_of_ne (Ξ : Finset (σ → K)) {ξ η : σ → K} (hne : ξ ≠ η) :
    Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) (lagrangePointIndicator Ξ ξ) *
        Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) (lagrangePointIndicator Ξ η) =
      0 := by
  classical
  apply (quotientVanishingIdealAlgEquiv Ξ).injective
  ext ζ
  simp only [map_mul, map_zero, quotientVanishingIdealAlgEquiv_mk, Pi.mul_apply, Pi.zero_apply,
    evalOnFinset_apply, aeval_lagrangePointIndicator ζ.property]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · simp
  · simp
  · simp

/-- The multivariate Lagrange point indicator cosets sum to `1` in
`MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ`. -/
theorem sum_mk_lagrangePointIndicator (Ξ : Finset (σ → K)) :
    ∑ ξ ∈ Ξ.attach,
        Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) (lagrangePointIndicator Ξ ξ.val) =
      1 := by
  rw [← map_sum, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K)))),
    ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact sum_lagrangePointIndicator_sub_one_mem_vanishingIdeal Ξ

/-- Orthogonal idempotent `K`-basis of `MvPolynomial σ K ⧸ vanishingIdeal K ↑Ξ` formed by the
multivariate Lagrange point indicator cosets `(lagrangePointIndicator Ξ ξ.1 + vanishingIdeal K ↑Ξ)`
for `ξ : Ξ`. -/
noncomputable def quotientVanishingIdealIndicatorBasis (Ξ : Finset (σ → K)) :
    Module.Basis Ξ K (MvPolynomial σ K ⧸ vanishingIdeal K (Ξ : Set (σ → K))) :=
  (Pi.basisFun K Ξ).map (quotientVanishingIdealAlgEquiv Ξ).toLinearEquiv.symm

@[simp, grind =]
theorem quotientVanishingIdealIndicatorBasis_apply (Ξ : Finset (σ → K)) (ξ : Ξ) :
    quotientVanishingIdealIndicatorBasis Ξ ξ =
      Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K)))
        (lagrangePointIndicator Ξ ξ.val) := by
  classical
  apply (quotientVanishingIdealAlgEquiv Ξ).injective
  change quotientVanishingIdealAlgEquiv Ξ
      ((quotientVanishingIdealAlgEquiv Ξ).symm (Pi.basisFun K Ξ ξ)) = _
  rw [AlgEquiv.apply_symm_apply, quotientVanishingIdealAlgEquiv_mk]
  ext η
  rw [Pi.basisFun_apply, Pi.single_apply, evalOnFinset_apply,
    aeval_lagrangePointIndicator η.property]
  by_cases h : η = ξ
  · subst h; simp
  · have hval : η.val ≠ ξ.val := fun hv ↦ h (Subtype.ext hv)
    simp [h, hval]

/-! ### 3. Multivariate interpolation spaces and Lagrange projectors -/

/-- A `K`-submodule `P` of `MvPolynomial σ K` is a multivariate interpolation space for a finite
point set `Ξ : Finset (σ → K)` when the restriction of `evalOnFinset Ξ` to `P` is bijective onto
`Ξ → K`. -/
def IsInterpolationSpace (Ξ : Finset (σ → K)) (P : Submodule K (MvPolynomial σ K)) : Prop :=
  Function.Bijective ((evalOnFinset Ξ).toLinearMap.comp P.subtype)

/-- Definitional characterization of `MvPolynomial.IsInterpolationSpace`. -/
theorem isInterpolationSpace_def (Ξ : Finset (σ → K)) (P : Submodule K (MvPolynomial σ K)) :
    IsInterpolationSpace Ξ P ↔
      Function.Bijective ((evalOnFinset Ξ).toLinearMap.comp P.subtype) :=
  Iff.rfl

/-- Pointwise unique-interpolation characterization of `MvPolynomial.IsInterpolationSpace`: every
assignment `f : Ξ → K` admits a unique polynomial `p ∈ P` attaining those values on `Ξ`. -/
theorem isInterpolationSpace_iff {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)} :
    IsInterpolationSpace Ξ P ↔
      ∀ f : Ξ → K, ∃! p : MvPolynomial σ K, p ∈ P ∧ ∀ ξ (hξ : ξ ∈ Ξ), aeval ξ p = f ⟨ξ, hξ⟩ := by
  rw [isInterpolationSpace_def, Function.bijective_iff_existsUnique]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨⟨p, hp⟩, hp_eq, hp_uniq⟩ := h f
    refine ⟨p, ⟨hp, fun ξ hξ ↦ congr_fun hp_eq ⟨ξ, hξ⟩⟩, fun q ⟨hq, hq_eq⟩ ↦ ?_⟩
    exact congr_arg Subtype.val (hp_uniq ⟨q, hq⟩ (funext fun ⟨ξ, hξ⟩ ↦ hq_eq ξ hξ))
  · obtain ⟨p, ⟨hp, hp_eq⟩, hp_uniq⟩ := h f
    refine ⟨⟨p, hp⟩, funext fun ⟨ξ, hξ⟩ ↦ hp_eq ξ hξ, fun ⟨q, hq⟩ hq_eq ↦ Subtype.ext ?_⟩
    exact hp_uniq q ⟨hq, fun ξ hξ ↦ congr_fun hq_eq ⟨ξ, hξ⟩⟩

/-- For the empty point set `∅`, a `K`-submodule `P` is an interpolation space if and only if
`P = ⊥`. -/
@[simp, grind =]
theorem isInterpolationSpace_empty_iff {P : Submodule K (MvPolynomial σ K)} :
    IsInterpolationSpace (∅ : Finset (σ → K)) P ↔ P = ⊥ := by
  rw [isInterpolationSpace_def]
  refine ⟨fun h ↦ (Submodule.eq_bot_iff P).2 fun p hp ↦ ?_, ?_⟩
  · have hzero :
        ((evalOnFinset (∅ : Finset (σ → K))).toLinearMap.comp P.subtype) ⟨p, hp⟩ =
          ((evalOnFinset (∅ : Finset (σ → K))).toLinearMap.comp P.subtype) 0 :=
      Subsingleton.elim _ _
    exact congr_arg Subtype.val (h.1 hzero)
  · rintro rfl
    exact ⟨fun x y _ ↦ Subsingleton.elim x y, fun f ↦ ⟨0, Subsingleton.elim _ f⟩⟩

/-- The zero submodule `⊥` is an interpolation space for the empty point set `∅`. -/
theorem isInterpolationSpace_empty :
    IsInterpolationSpace (∅ : Finset (σ → K)) (⊥ : Submodule K (MvPolynomial σ K)) :=
  isInterpolationSpace_empty_iff.2 rfl

namespace IsInterpolationSpace

variable {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)}

/-- Bundled `K`-linear evaluation equivalence `P ≃ₗ[K] (Ξ → K)` induced by an interpolation space
`P` for `Ξ`. -/
noncomputable def evalLinearEquiv (h : IsInterpolationSpace Ξ P) : P ≃ₗ[K] (Ξ → K) :=
  LinearEquiv.ofBijective ((evalOnFinset Ξ).toLinearMap.comp P.subtype) h

/-- Definitional formula for `MvPolynomial.IsInterpolationSpace.evalLinearEquiv`. -/
theorem evalLinearEquiv_def (h : IsInterpolationSpace Ξ P) :
    h.evalLinearEquiv =
      LinearEquiv.ofBijective ((evalOnFinset Ξ).toLinearMap.comp P.subtype) h :=
  rfl

@[simp, grind =]
theorem evalLinearEquiv_apply (h : IsInterpolationSpace Ξ P) (p : P) (ξ : Ξ) :
    h.evalLinearEquiv p ξ = aeval ξ.val (p : MvPolynomial σ K) :=
  rfl

@[simp, grind =]
theorem aeval_evalLinearEquiv_symm (h : IsInterpolationSpace Ξ P) (f : Ξ → K) {ξ : σ → K}
    (hξ : ξ ∈ Ξ) :
    aeval ξ (h.evalLinearEquiv.symm f : MvPolynomial σ K) = f ⟨ξ, hξ⟩ := by
  change h.evalLinearEquiv (h.evalLinearEquiv.symm f) ⟨ξ, hξ⟩ = f ⟨ξ, hξ⟩
  rw [LinearEquiv.apply_symm_apply]

/-- Every interpolation space `P` for a finite point set `Ξ` is finite-dimensional over `K`. -/
theorem moduleFinite (h : IsInterpolationSpace Ξ P) : Module.Finite K P :=
  Module.Finite.equiv h.evalLinearEquiv.symm

/-- The `K`-vector space dimension of an interpolation space `P` for `Ξ` equals `Ξ.card`. -/
theorem finrank_eq_card (h : IsInterpolationSpace Ξ P) : Module.finrank K P = Ξ.card := by
  rw [LinearEquiv.finrank_eq h.evalLinearEquiv, Module.finrank_pi, Fintype.card_coe]

/-- Zero is the only polynomial in an interpolation space `P` for `Ξ` that vanishes at every point
of `Ξ`. -/
theorem eq_zero_of_mem_vanishingIdeal (h : IsInterpolationSpace Ξ P) {p : MvPolynomial σ K}
    (hp : p ∈ P) (hv : p ∈ vanishingIdeal K (Ξ : Set (σ → K))) : p = 0 := by
  have heq : h.evalLinearEquiv ⟨p, hp⟩ = h.evalLinearEquiv 0 := by
    ext ⟨ξ, hξ⟩
    rw [evalLinearEquiv_apply, map_zero, Pi.zero_apply]
    exact mem_vanishingIdeal_iff.1 hv ξ hξ
  exact congr_arg Subtype.val (h.evalLinearEquiv.injective heq)

/-- Two polynomials in an interpolation space `P` for `Ξ` congruent modulo `vanishingIdeal K ↑Ξ`
are equal. -/
theorem eq_of_sub_mem_vanishingIdeal (h : IsInterpolationSpace Ξ P) {p q : MvPolynomial σ K}
    (hp : p ∈ P) (hq : q ∈ P) (hsub : p - q ∈ vanishingIdeal K (Ξ : Set (σ → K))) : p = q :=
  sub_eq_zero.1 (h.eq_zero_of_mem_vanishingIdeal (P.sub_mem hp hq) hsub)

/-- An interpolation space `P` for `Ξ` is disjoint from `vanishingIdeal K ↑Ξ`. -/
theorem disjoint_vanishingIdeal (h : IsInterpolationSpace Ξ P) :
    Disjoint P ((vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K) :=
  Submodule.disjoint_def.2 fun _ hp hv ↦ h.eq_zero_of_mem_vanishingIdeal hp hv

/-- **Lagrange projector** onto an interpolation space `P` for `Ξ`: the `K`-linear endomorphism of
`MvPolynomial σ K` sending `q` to the unique polynomial in `P` agreeing with `q` on `Ξ`. -/
noncomputable def lagrangeProjector (h : IsInterpolationSpace Ξ P) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  P.subtype.comp (h.evalLinearEquiv.symm.toLinearMap.comp (evalOnFinset Ξ).toLinearMap)

/-- Definitional formula for `MvPolynomial.IsInterpolationSpace.lagrangeProjector`. -/
theorem lagrangeProjector_def (h : IsInterpolationSpace Ξ P) :
    h.lagrangeProjector =
      P.subtype.comp (h.evalLinearEquiv.symm.toLinearMap.comp (evalOnFinset Ξ).toLinearMap) :=
  rfl

@[simp]
theorem lagrangeProjector_mem (h : IsInterpolationSpace Ξ P) (q : MvPolynomial σ K) :
    h.lagrangeProjector q ∈ P :=
  (h.evalLinearEquiv.symm (evalOnFinset Ξ q)).property

@[simp, grind =]
theorem aeval_lagrangeProjector (h : IsInterpolationSpace Ξ P) (q : MvPolynomial σ K) {ξ : σ → K}
    (hξ : ξ ∈ Ξ) : aeval ξ (h.lagrangeProjector q) = aeval ξ q :=
  h.aeval_evalLinearEquiv_symm (evalOnFinset Ξ q) hξ

/-- Every polynomial is congruent modulo `vanishingIdeal K ↑Ξ` to its Lagrange projection. -/
theorem sub_lagrangeProjector_mem_vanishingIdeal (h : IsInterpolationSpace Ξ P)
    (q : MvPolynomial σ K) :
    q - h.lagrangeProjector q ∈ vanishingIdeal K (Ξ : Set (σ → K)) := by
  rw [mem_vanishingIdeal_iff]
  intro ξ hξ
  rw [map_sub, h.aeval_lagrangeProjector q hξ, sub_self]

@[simp]
theorem mk_lagrangeProjector (h : IsInterpolationSpace Ξ P) (q : MvPolynomial σ K) :
    Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) (h.lagrangeProjector q) =
      Ideal.Quotient.mk (vanishingIdeal K (Ξ : Set (σ → K))) q :=
  (Ideal.Quotient.eq.2 (h.sub_lagrangeProjector_mem_vanishingIdeal q)).symm

/-- Characterization of the Lagrange projector: `h.lagrangeProjector q = p` if and only if `p ∈ P`
and `q - p ∈ vanishingIdeal K ↑Ξ`. -/
theorem lagrangeProjector_eq_iff (h : IsInterpolationSpace Ξ P) {q p : MvPolynomial σ K} :
    h.lagrangeProjector q = p ↔
      p ∈ P ∧ q - p ∈ vanishingIdeal K (Ξ : Set (σ → K)) := by
  refine ⟨fun hp ↦ hp ▸ ⟨h.lagrangeProjector_mem q, h.sub_lagrangeProjector_mem_vanishingIdeal q⟩,
    fun ⟨hp, hqp⟩ ↦ h.eq_of_sub_mem_vanishingIdeal (h.lagrangeProjector_mem q) hp ?_⟩
  have hsub : h.lagrangeProjector q - p = (q - p) - (q - h.lagrangeProjector q) := by ring
  rw [hsub]
  exact (vanishingIdeal K (Ξ : Set (σ → K))).sub_mem hqp
    (h.sub_lagrangeProjector_mem_vanishingIdeal q)

@[simp]
theorem lagrangeProjector_of_mem (h : IsInterpolationSpace Ξ P) {p : MvPolynomial σ K}
    (hp : p ∈ P) : h.lagrangeProjector p = p :=
  h.lagrangeProjector_eq_iff.2 ⟨hp, by simp⟩

/-- The Lagrange projector onto an interpolation space is idempotent. -/
theorem lagrangeProjector_idem (h : IsInterpolationSpace Ξ P) (q : MvPolynomial σ K) :
    h.lagrangeProjector (h.lagrangeProjector q) = h.lagrangeProjector q :=
  h.lagrangeProjector_of_mem (h.lagrangeProjector_mem q)

/-- Two polynomials have the same Lagrange projection onto `P` if and only if their difference lies
in `vanishingIdeal K ↑Ξ`. -/
theorem lagrangeProjector_eq_lagrangeProjector_iff (h : IsInterpolationSpace Ξ P)
    {p q : MvPolynomial σ K} :
    h.lagrangeProjector p = h.lagrangeProjector q ↔
      p - q ∈ vanishingIdeal K (Ξ : Set (σ → K)) := by
  rw [h.lagrangeProjector_eq_iff]
  refine ⟨fun ⟨_, hpq⟩ ↦ ?_, fun hpq ↦ ⟨h.lagrangeProjector_mem q, ?_⟩⟩
  · have hsub : p - q = (p - h.lagrangeProjector q) - (q - h.lagrangeProjector q) := by ring
    rw [hsub]
    exact (vanishingIdeal K (Ξ : Set (σ → K))).sub_mem hpq
      (h.sub_lagrangeProjector_mem_vanishingIdeal q)
  · have hsub : p - h.lagrangeProjector q = (p - q) + (q - h.lagrangeProjector q) := by ring
    rw [hsub]
    exact (vanishingIdeal K (Ξ : Set (σ → K))).add_mem hpq
      (h.sub_lagrangeProjector_mem_vanishingIdeal q)

/-- The Lagrange projection of `q` vanishes if and only if `q ∈ vanishingIdeal K ↑Ξ`. -/
@[simp]
theorem lagrangeProjector_eq_zero_iff (h : IsInterpolationSpace Ξ P) {q : MvPolynomial σ K} :
    h.lagrangeProjector q = 0 ↔ q ∈ vanishingIdeal K (Ξ : Set (σ → K)) := by
  simpa using h.lagrangeProjector_eq_lagrangeProjector_iff (p := q) (q := 0)

@[simp]
theorem ker_lagrangeProjector (h : IsInterpolationSpace Ξ P) :
    LinearMap.ker h.lagrangeProjector =
      (vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K := by
  ext q
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, h.lagrangeProjector_eq_zero_iff]

@[simp]
theorem range_lagrangeProjector (h : IsInterpolationSpace Ξ P) :
    LinearMap.range h.lagrangeProjector = P :=
  le_antisymm (by rintro _ ⟨q, rfl⟩; exact h.lagrangeProjector_mem q)
    fun p hp ↦ ⟨p, h.lagrangeProjector_of_mem hp⟩

/-- Uniqueness of the Lagrange projector: any idempotent `K`-linear endomorphism `E` of
`MvPolynomial σ K` with range `P` and kernel `vanishingIdeal K ↑Ξ` coincides with
`h.lagrangeProjector`. -/
theorem eq_lagrangeProjector_of_range_of_ker (h : IsInterpolationSpace Ξ P)
    {E : MvPolynomial σ K →ₗ[K] MvPolynomial σ K} (hidem : ∀ q, E (E q) = E q)
    (hrange : LinearMap.range E = P)
    (hker : LinearMap.ker E = (vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K) :
    E = h.lagrangeProjector := by
  refine LinearMap.ext fun q ↦ (h.lagrangeProjector_eq_iff.2
    ⟨hrange ▸ LinearMap.mem_range_self E q, ?_⟩).symm
  have hmem : q - E q ∈ LinearMap.ker E := by rw [LinearMap.mem_ker, map_sub, hidem q, sub_self]
  rwa [hker, Submodule.restrictScalars_mem] at hmem

/-- Direct-sum decomposition `MvPolynomial σ K = P ⊕ vanishingIdeal K ↑Ξ` associated to an
interpolation space `P` for `Ξ`. -/
theorem isCompl_vanishingIdeal (h : IsInterpolationSpace Ξ P) :
    IsCompl P ((vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K) := by
  refine ⟨h.disjoint_vanishingIdeal, codisjoint_iff.2 ?_⟩
  rw [Submodule.eq_top_iff']
  intro q
  have hq : q = h.lagrangeProjector q + (q - h.lagrangeProjector q) := (add_sub_cancel _ _).symm
  rw [hq]
  exact Submodule.add_mem_sup (h.lagrangeProjector_mem q)
    (h.sub_lagrangeProjector_mem_vanishingIdeal q)

end IsInterpolationSpace

/-- Dimension-and-disjointness criterion: a `K`-submodule `P` of `MvPolynomial σ K` with
`Module.finrank K P = Ξ.card` and `Disjoint P (vanishingIdeal K ↑Ξ)` is an interpolation space
for `Ξ`. -/
theorem isInterpolationSpace_of_finrank_eq_card_of_disjoint
    {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)}
    (hdim : Module.finrank K P = Ξ.card)
    (hdisj : Disjoint P ((vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K)) :
    IsInterpolationSpace Ξ P := by
  rw [isInterpolationSpace_def]
  have hinj : Function.Injective ((evalOnFinset Ξ).toLinearMap.comp P.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨p, hp⟩ hker
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply] at hker
    change (evalOnFinset Ξ : MvPolynomial σ K →+* (Ξ → K)) p = 0 at hker
    rw [← RingHom.mem_ker, ker_evalOnFinset] at hker
    exact Subtype.ext (Submodule.disjoint_def.1 hdisj p hp hker)
  have : Module.Finite K P := Module.Finite.of_injective _ hinj
  have hdim' : Module.finrank K P = Module.finrank K (Ξ → K) := by
    rw [hdim, Module.finrank_pi, Fintype.card_coe]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').1 hinj⟩

/-- A `K`-submodule `P` of `MvPolynomial σ K` is an interpolation space for `Ξ` if and only if
`Module.finrank K P = Ξ.card` and `Disjoint P (vanishingIdeal K ↑Ξ)`. -/
theorem isInterpolationSpace_iff_finrank_and_disjoint
    {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)} :
    IsInterpolationSpace Ξ P ↔
      Module.finrank K P = Ξ.card ∧
        Disjoint P ((vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K) :=
  ⟨fun h ↦ ⟨h.finrank_eq_card, h.disjoint_vanishingIdeal⟩,
    fun ⟨hdim, hdisj⟩ ↦ isInterpolationSpace_of_finrank_eq_card_of_disjoint hdim hdisj⟩

/-- Direct-sum sufficiency: any `K`-submodule `P` complementary to `vanishingIdeal K ↑Ξ` in
`MvPolynomial σ K` is an interpolation space for `Ξ`. -/
theorem isInterpolationSpace_of_isCompl
    {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)}
    (hc : IsCompl P ((vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K)) :
    IsInterpolationSpace Ξ P := by
  rw [isInterpolationSpace_def]
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨p, hp⟩ hker
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply] at hker
    change (evalOnFinset Ξ : MvPolynomial σ K →+* (Ξ → K)) p = 0 at hker
    rw [← RingHom.mem_ker, ker_evalOnFinset] at hker
    exact Subtype.ext (Submodule.disjoint_def.1 hc.disjoint p hp hker)
  · obtain ⟨q, rfl⟩ := evalOnFinset_surjective Ξ f
    have hmem : q ∈ P ⊔ (vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K := by
      rw [hc.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨p, hp, v, hv, hpv⟩ := Submodule.mem_sup.1 hmem
    refine ⟨⟨p, hp⟩, ?_⟩
    have hv0 : evalOnFinset Ξ v = 0 := by
      change (evalOnFinset Ξ : MvPolynomial σ K →+* (Ξ → K)) v = 0
      rwa [← RingHom.mem_ker, ker_evalOnFinset]
    calc ((evalOnFinset Ξ).toLinearMap.comp P.subtype) ⟨p, hp⟩
        = evalOnFinset Ξ p := rfl
      _ = evalOnFinset Ξ (p + v) - evalOnFinset Ξ v := by rw [map_add, add_sub_cancel_right]
      _ = evalOnFinset Ξ q := by rw [hpv, hv0, sub_zero]

/-- A `K`-submodule `P` of `MvPolynomial σ K` is an interpolation space for `Ξ` if and only if
`IsCompl P ((vanishingIdeal K ↑Ξ).restrictScalars K)`. -/
theorem isInterpolationSpace_iff_isCompl
    {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)} :
    IsInterpolationSpace Ξ P ↔
      IsCompl P ((vanishingIdeal K (Ξ : Set (σ → K))).restrictScalars K) :=
  ⟨IsInterpolationSpace.isCompl_vanishingIdeal, isInterpolationSpace_of_isCompl⟩

end EvalOnFinset

/-! ### 4. Unitriangular Newton bases -/

section NewtonBasis

variable {σ K ι : Type*} [Field K] [LinearOrder ι]

/-- An `ι`-indexed family `q : ι → MvPolynomial σ K` together with an enumeration `ξ : ι ≃ Ξ` is a
**unitriangular Newton basis** for `(Ξ, P)` when `q` spans `P` over `K` and satisfies the upper
unitriangular evaluation law `aeval (ξ i).1 (q j) = δ_{i, j}` whenever `i ≤ j`. -/
def IsNewtonBasis (Ξ : Finset (σ → K)) (P : Submodule K (MvPolynomial σ K))
    (q : ι → MvPolynomial σ K) (ξ : ι ≃ Ξ) : Prop :=
  Submodule.span K (Set.range q) = P ∧
    ∀ i j, i ≤ j → aeval (ξ i).val (q j) = if i = j then 1 else 0

/-- Definitional formula for `MvPolynomial.IsNewtonBasis`. -/
theorem isNewtonBasis_def (Ξ : Finset (σ → K)) (P : Submodule K (MvPolynomial σ K))
    (q : ι → MvPolynomial σ K) (ξ : ι ≃ Ξ) :
    IsNewtonBasis Ξ P q ξ ↔
      Submodule.span K (Set.range q) = P ∧
        ∀ i j, i ≤ j → aeval (ξ i).val (q j) = if i = j then 1 else 0 :=
  Iff.rfl

private lemma eq_zero_of_unitriangular_aeval [Fintype ι] {Ξ : Finset (σ → K)}
    {q : ι → MvPolynomial σ K} {ξ : ι ≃ Ξ}
    (htri : ∀ i j, i ≤ j → aeval (ξ i).val (q j) = if i = j then 1 else 0)
    {g : ι → K} (hg : ∀ i, aeval (ξ i).val (∑ j, g j • q j) = 0) :
    ∀ i, g i = 0 := by
  classical
  intro i₀
  by_contra hi₀
  let S : Finset ι := Finset.univ.filter fun j ↦ g j ≠ 0
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let m : ι := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hgm : g m ≠ 0 := (Finset.mem_filter.1 hm_mem).2
  have eval_m := hg m
  rw [map_sum] at eval_m
  have hsum : (∑ j, aeval (ξ m).val (g j • q j)) = g m := by
    rw [Finset.sum_eq_single m]
    · rw [map_smul, htri m m le_rfl]
      simp
    · intro j _ hjm
      rw [map_smul, smul_eq_mul]
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · have hjS : j ∉ S := fun hj ↦ not_le_of_gt hlt (Finset.min'_le S j hj)
        have hgj : g j = 0 := by
          by_contra hgj
          exact hjS (Finset.mem_filter.2 ⟨Finset.mem_univ j, hgj⟩)
        rw [hgj, zero_mul]
      · rw [htri m j hgt.le]
        simp [hgt.ne]
    · intro hm_univ
      exact absurd (Finset.mem_univ m) hm_univ
  exact hgm (hsum.symm.trans eval_m)

namespace IsNewtonBasis

variable {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)}
  {q : ι → MvPolynomial σ K} {ξ : ι ≃ Ξ}

/-- A Newton basis `q` spans `P` over `K`. -/
theorem span_eq (h : IsNewtonBasis Ξ P q ξ) : Submodule.span K (Set.range q) = P :=
  h.1

/-- Every member of a Newton basis for `(Ξ, P)` belongs to `P`. -/
theorem mem_submodule (h : IsNewtonBasis Ξ P q ξ) (j : ι) : q j ∈ P :=
  h.span_eq ▸ Submodule.subset_span (Set.mem_range_self j)

/-- Upper unitriangular evaluation law `aeval (ξ i).1 (q j) = δ_{i, j}` for `i ≤ j`. -/
theorem aeval_le (h : IsNewtonBasis Ξ P q ξ) {i j : ι} (hij : i ≤ j) :
    aeval (ξ i).val (q j) = if i = j then 1 else 0 :=
  h.2 i j hij

/-- Diagonal normalization `aeval (ξ i).1 (q i) = 1` of a Newton basis. -/
theorem aeval_self (h : IsNewtonBasis Ξ P q ξ) (i : ι) : aeval (ξ i).val (q i) = 1 := by
  simpa using h.aeval_le (i := i) (j := i) le_rfl

/-- Strictly upper-triangular vanishing `aeval (ξ i).1 (q j) = 0` for `i < j`. -/
theorem aeval_of_lt (h : IsNewtonBasis Ξ P q ξ) {i j : ι} (hij : i < j) :
    aeval (ξ i).val (q j) = 0 := by
  simpa [hij.ne] using h.aeval_le hij.le

/-- Every unitriangular Newton basis `q` is `K`-linearly independent in `MvPolynomial σ K`. -/
theorem linearIndependent (h : IsNewtonBasis Ξ P q ξ) : LinearIndependent K q := by
  let : Fintype ι := Fintype.ofEquiv Ξ ξ.symm
  exact Fintype.linearIndependent_iff.2 fun g hg ↦
    eq_zero_of_unitriangular_aeval h.2 fun i ↦ by rw [hg, map_zero]

/-- Bundled `K`-module basis of `P` induced by a unitriangular Newton basis
`IsNewtonBasis Ξ P q ξ`. -/
noncomputable def basis (h : IsNewtonBasis Ξ P q ξ) : Module.Basis ι K P :=
  (Module.Basis.span h.linearIndependent).map (LinearEquiv.ofEq _ _ h.span_eq)

@[simp]
theorem coe_basis_apply (h : IsNewtonBasis Ξ P q ξ) (i : ι) :
    (h.basis i : MvPolynomial σ K) = q i := by
  simp [basis]

/-- Any submodule `P` admitting a unitriangular Newton basis relative to `Ξ` is an interpolation
space for `Ξ`. -/
theorem isInterpolationSpace (h : IsNewtonBasis Ξ P q ξ) : IsInterpolationSpace Ξ P := by
  let : Fintype ι := Fintype.ofEquiv Ξ ξ.symm
  have : Module.Finite K P := Module.Finite.of_basis h.basis
  have hdim : Module.finrank K P = Module.finrank K (Ξ → K) := by
    rw [Module.finrank_eq_card_basis h.basis, Module.finrank_pi, Fintype.card_congr ξ]
  have hinj : Function.Injective ((evalOnFinset Ξ).toLinearMap.comp P.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have hsum : (p : MvPolynomial σ K) = ∑ j, h.basis.repr p j • q j := by
      change P.subtype p = _
      rw [← h.basis.sum_equivFun p, map_sum]
      simp [Module.Basis.equivFun_apply]
    have hrepr : ∀ j, h.basis.repr p j = 0 :=
      eq_zero_of_unitriangular_aeval h.2 fun i ↦ by
        rw [← hsum]
        exact congr_fun hp (ξ i)
    exact h.basis.repr.injective (by ext j; simp [hrepr j])
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

/-- Criterion for `IsNewtonBasis` inside a known interpolation space: if `P` satisfies
`IsInterpolationSpace Ξ P` and an `ι`-indexed family `q` in `P` is upper unitriangular with respect
to `ξ : ι ≃ Ξ`, then `q` automatically spans `P` and forms a Newton basis. -/
theorem of_isInterpolationSpace (hP : IsInterpolationSpace Ξ P) (hq : ∀ j, q j ∈ P)
    (htri : ∀ i j, i ≤ j → aeval (ξ i).val (q j) = if i = j then 1 else 0) :
    IsNewtonBasis Ξ P q ξ := by
  let : Fintype ι := Fintype.ofEquiv Ξ ξ.symm
  refine ⟨?_, htri⟩
  have : Module.Finite K P := hP.moduleFinite
  have hli : LinearIndependent K q :=
    Fintype.linearIndependent_iff.2 fun g hg ↦
      eq_zero_of_unitriangular_aeval htri fun i ↦ by rw [hg, map_zero]
  have hle : Submodule.span K (Set.range q) ≤ P :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hq)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [Module.finrank_eq_card_basis (Module.Basis.span hli), hP.finrank_eq_card,
    ← Fintype.card_coe, Fintype.card_congr ξ]

end IsNewtonBasis

end NewtonBasis

section NewtonReduction

/-- Sequential Newton reduction of `f : MvPolynomial σ K` along pivot points `pivots` and Newton
polynomials `newton`, folding `u ↦ u - C (aeval ξ u) * q` over `pivots.zip newton`. -/
noncomputable def bmNewtonReduce {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) : MvPolynomial σ K :=
  (pivots.zip newton).foldl (fun u x ↦ u - C (aeval x.1 u) * x.2) f

/-- Definitional formula for `MvPolynomial.bmNewtonReduce`. -/
theorem bmNewtonReduce_def {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    bmNewtonReduce pivots newton f =
      (pivots.zip newton).foldl (fun u x ↦ u - C (aeval x.1 u) * x.2) f :=
  rfl

@[simp, grind =]
theorem bmNewtonReduce_nil_left {σ K : Type*} [CommRing K] (newton : List (MvPolynomial σ K))
    (f : MvPolynomial σ K) : bmNewtonReduce [] newton f = f := rfl

@[simp, grind =]
theorem bmNewtonReduce_nil_right {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (f : MvPolynomial σ K) : bmNewtonReduce pivots [] f = f := by
  simp [bmNewtonReduce_def]

@[simp, grind =]
theorem bmNewtonReduce_cons_cons {σ K : Type*} [CommRing K] (ξ : σ → K) (pivots : List (σ → K))
    (q : MvPolynomial σ K) (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    bmNewtonReduce (ξ :: pivots) (q :: newton) f =
      bmNewtonReduce pivots newton (f - C (aeval ξ f) * q) := rfl

theorem bmNewtonReduce_append {σ K : Type*} [CommRing K] (pivots₁ pivots₂ : List (σ → K))
    (newton₁ newton₂ : List (MvPolynomial σ K)) (h₁ : pivots₁.length = newton₁.length)
    (f : MvPolynomial σ K) :
    bmNewtonReduce (pivots₁ ++ pivots₂) (newton₁ ++ newton₂) f =
      bmNewtonReduce pivots₂ newton₂ (bmNewtonReduce pivots₁ newton₁ f) := by
  rw [bmNewtonReduce_def, bmNewtonReduce_def, bmNewtonReduce_def, List.zip_append h₁,
    List.foldl_append]

/-- Newton interpolant `f - bmNewtonReduce pivots newton f` subtracted from `f` during sequential
Newton reduction. -/
noncomputable def bmNewtonInterpolant {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) : MvPolynomial σ K :=
  f - bmNewtonReduce pivots newton f

/-- Definitional formula for `MvPolynomial.bmNewtonInterpolant`. -/
theorem bmNewtonInterpolant_def {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    bmNewtonInterpolant pivots newton f = f - bmNewtonReduce pivots newton f := rfl

@[simp, grind =]
theorem bmNewtonInterpolant_nil_left {σ K : Type*} [CommRing K] (newton : List (MvPolynomial σ K))
    (f : MvPolynomial σ K) : bmNewtonInterpolant [] newton f = 0 := by
  simp [bmNewtonInterpolant_def]

@[simp, grind =]
theorem bmNewtonInterpolant_nil_right {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (f : MvPolynomial σ K) : bmNewtonInterpolant pivots [] f = 0 := by
  simp [bmNewtonInterpolant_def]

theorem bmNewtonReduce_eq_sub_bmNewtonInterpolant {σ K : Type*} [CommRing K]
    (pivots : List (σ → K)) (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    bmNewtonReduce pivots newton f = f - bmNewtonInterpolant pivots newton f := by
  rw [bmNewtonInterpolant_def, sub_sub_cancel]

/-- Forward-substitution Newton coefficients `a_0, …, a_{r-1} ∈ K` defined recursively by
`a_k = f(ξ_k) - ∑_{j < k} a_j q_j(ξ_k)`. -/
noncomputable def bmNewtonCoeffs {σ K : Type*} [CommRing K] :
    List (σ → K) → List (MvPolynomial σ K) → MvPolynomial σ K → List K
  | [], _, _ => []
  | _, [], _ => []
  | ξ :: pivots, q :: newton, f =>
      let a := aeval ξ f
      a :: bmNewtonCoeffs pivots newton (f - C a * q)

@[simp, grind =]
theorem bmNewtonCoeffs_nil_left {σ K : Type*} [CommRing K] (newton : List (MvPolynomial σ K))
    (f : MvPolynomial σ K) : bmNewtonCoeffs [] newton f = [] := rfl

@[simp, grind =]
theorem bmNewtonCoeffs_nil_right {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (f : MvPolynomial σ K) : bmNewtonCoeffs pivots [] f = [] := by
  cases pivots <;> rfl

@[simp, grind =]
theorem bmNewtonCoeffs_cons_cons {σ K : Type*} [CommRing K] (ξ : σ → K) (pivots : List (σ → K))
    (q : MvPolynomial σ K) (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    bmNewtonCoeffs (ξ :: pivots) (q :: newton) f =
      aeval ξ f :: bmNewtonCoeffs pivots newton (f - C (aeval ξ f) * q) := rfl

@[simp]
theorem length_bmNewtonCoeffs {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    (bmNewtonCoeffs pivots newton f).length = min pivots.length newton.length := by
  induction pivots generalizing newton f with
  | nil => simp
  | cons _ _ ih => cases newton <;> simp [ih, Nat.succ_min_succ]

/-- Linear-combination expansion `bmNewtonInterpolant pivots newton f = ∑ k, C a_k * q_k`. -/
theorem bmNewtonInterpolant_eq_sum_fin {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    bmNewtonInterpolant pivots newton f =
      ∑ k : Fin (min pivots.length newton.length),
        C ((bmNewtonCoeffs pivots newton f)[k.val]'(by rw [length_bmNewtonCoeffs]; exact k.isLt)) *
          (newton[k.val]'(lt_of_lt_of_le k.isLt (Nat.min_le_right _ _))) := by
  induction pivots generalizing newton f with
  | nil => simp
  | cons ξ pivots ih =>
      cases newton with
      | nil => simp
      | cons q newton =>
          have hdecomp : bmNewtonInterpolant (ξ :: pivots) (q :: newton) f =
              C (aeval ξ f) * q + bmNewtonInterpolant pivots newton (f - C (aeval ξ f) * q) := by
            simp only [bmNewtonInterpolant_def, bmNewtonReduce_cons_cons]; ring
          rw [hdecomp, ih]
          have hmin : min (ξ :: pivots).length (q :: newton).length =
              min pivots.length newton.length + 1 := by simp [Nat.succ_min_succ]
          let term : Fin (min (ξ :: pivots).length (q :: newton).length) → MvPolynomial σ K :=
            fun k ↦ C ((bmNewtonCoeffs (ξ :: pivots) (q :: newton) f)[k.val]'(by
                rw [length_bmNewtonCoeffs]; exact k.isLt)) *
              ((q :: newton)[k.val]'(lt_of_lt_of_le k.isLt (Nat.min_le_right _ _)))
          have hcongr : (∑ k, term k) = ∑ i : Fin (min pivots.length newton.length + 1),
              term (Fin.cast hmin.symm i) := (Fin.sum_congr' term hmin.symm).symm
          change C (aeval ξ f) * q + _ = ∑ k, term k
          rw [hcongr, Fin.sum_univ_succ]; simp [term]

/-- Forward-substitution recursion `a_k = f(ξ_k) - ∑_{j < k} a_j q_j(ξ_k)` for
`MvPolynomial.bmNewtonCoeffs`. -/
theorem getElem_bmNewtonCoeffs_eq_sub_sum {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) (k : ℕ)
    (hk : k < (bmNewtonCoeffs pivots newton f).length) :
    (bmNewtonCoeffs pivots newton f)[k] =
      aeval (pivots[k]'(by rw [length_bmNewtonCoeffs] at hk; omega)) f -
        ∑ j : Fin k,
          (bmNewtonCoeffs pivots newton f)[j.val]'(lt_trans j.isLt hk) *
            aeval (pivots[k]'(by rw [length_bmNewtonCoeffs] at hk; omega))
              (newton[j.val]'(by
                have hk' : k < min pivots.length newton.length := by
                  rwa [length_bmNewtonCoeffs] at hk
                exact lt_trans j.isLt (lt_of_lt_of_le hk' (Nat.min_le_right _ _)))) := by
  induction pivots generalizing newton f k with
  | nil => simp at hk
  | cons ξ pivots ih =>
      cases newton with
      | nil => simp at hk
      | cons q newton =>
          cases k with
          | zero => simp
          | succ k =>
              have hk' : k < (bmNewtonCoeffs pivots newton (f - C (aeval ξ f) * q)).length := by
                simpa using hk
              simp only [bmNewtonCoeffs_cons_cons, List.getElem_cons_succ]
              rw [ih newton (f - C (aeval ξ f) * q) k hk', Fin.sum_univ_succ]
              simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, map_sub, map_mul,
                aeval_C, Algebra.algebraMap_self, RingHom.id_apply, List.getElem_cons_succ]
              ring

/-- Every Newton interpolant `bmNewtonInterpolant pivots newton f` lies in the `K`-span of
`newton`. -/
theorem bmNewtonInterpolant_mem_span {σ K : Type*} [CommRing K] (pivots : List (σ → K))
    (newton : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    bmNewtonInterpolant pivots newton f ∈ Submodule.span K {q | q ∈ newton} := by
  rw [bmNewtonInterpolant_eq_sum_fin]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (List.getElem_mem _))

/-- For an upper-unitriangular pair `(pivots, newton)`, sequential Newton reduction annihilates
evaluation at every pivot point `ξ ∈ pivots`. -/
theorem aeval_bmNewtonReduce_eq_zero {σ K : Type*} [CommRing K] {pivots : List (σ → K)}
    {newton : List (MvPolynomial σ K)} (hlen : pivots.length = newton.length)
    (htri : ∀ i j : Fin pivots.length, i ≤ j →
      aeval pivots[i.val] (newton[j.val]'(hlen ▸ j.isLt)) = if i = j then 1 else 0)
    (f : MvPolynomial σ K) {ξ : σ → K} (hξ : ξ ∈ pivots) :
    aeval ξ (bmNewtonReduce pivots newton f) = 0 := by
  induction pivots generalizing newton f with
  | nil => cases hξ
  | cons η pivots ih =>
      cases newton with
      | nil => simp at hlen
      | cons q newton =>
          have hlen' : pivots.length = newton.length := by simpa using hlen
          rw [bmNewtonReduce_cons_cons]
          rcases List.mem_cons.1 hξ with rfl | hmem
          · have hq_head : aeval ξ q = 1 := by
              simpa using htri ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ le_rfl
            have hstep : aeval ξ (f - C (aeval ξ f) * q) = 0 := by
              rw [map_sub, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hq_head,
                mul_one, sub_self]
            have hvanish : ∀ j : Fin pivots.length,
                aeval ξ (newton[j.val]'(hlen' ▸ j.isLt)) = 0 := fun j ↦ by
              have h0j : (0 : Fin (pivots.length + 1)) < j.succ := Fin.succ_pos j
              have hval := htri 0 j.succ h0j.le
              rw [ite_eq_right h0j.ne] at hval; simpa using hval
            rw [bmNewtonReduce_eq_sub_bmNewtonInterpolant, map_sub, hstep, zero_sub, neg_eq_zero,
              bmNewtonInterpolant_eq_sum_fin, map_sum]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
              hvanish ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩, mul_zero]
          · refine ih hlen' (fun i j hij ↦ ?_) (f - C (aeval η f) * q) hmem
            simpa [Fin.succ_le_succ_iff, Fin.succ_inj] using htri i.succ j.succ
              (Fin.succ_le_succ_iff.2 hij)

/-- Under upper unitriangularity, `bmNewtonInterpolant pivots newton f` agrees with `f` at every
pivot point `ξ ∈ pivots`. -/
theorem aeval_bmNewtonInterpolant_eq {σ K : Type*} [CommRing K] {pivots : List (σ → K)}
    {newton : List (MvPolynomial σ K)} (hlen : pivots.length = newton.length)
    (htri : ∀ i j : Fin pivots.length, i ≤ j →
      aeval pivots[i.val] (newton[j.val]'(hlen ▸ j.isLt)) = if i = j then 1 else 0)
    (f : MvPolynomial σ K) {ξ : σ → K} (hξ : ξ ∈ pivots) :
    aeval ξ (bmNewtonInterpolant pivots newton f) = aeval ξ f := by
  rw [bmNewtonInterpolant_def, map_sub, aeval_bmNewtonReduce_eq_zero hlen htri f hξ, sub_zero]

/-- Any upper-unitriangular pair `(pivots, newton)` over a nontrivial commutative ring has
pairwise distinct pivot points (`pivots.Nodup`). -/
theorem nodup_of_unitriangular {σ K : Type*} [CommRing K] [Nontrivial K]
    {pivots : List (σ → K)} {newton : List (MvPolynomial σ K)}
    (hlen : pivots.length = newton.length)
    (htri : ∀ i j : Fin pivots.length, i ≤ j →
      aeval pivots[i.val] (newton[j.val]'(hlen ▸ j.isLt)) = if i = j then 1 else 0) :
    pivots.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij; dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 : aeval pivots[i.val] (newton[j.val]'(hlen ▸ j.isLt)) = 0 := by
      simpa [hlt.ne] using htri i j hlt.le
    have h1 : aeval pivots[j.val] (newton[j.val]'(hlen ▸ j.isLt)) = 1 := by
      simpa using htri j j le_rfl
    rw [hij] at h0; exact zero_ne_one (h0.symm.trans h1)
  · have h0 : aeval pivots[j.val] (newton[i.val]'(hlen ▸ i.isLt)) = 0 := by
      simpa [hgt.ne] using htri j i hgt.le
    have h1 : aeval pivots[i.val] (newton[i.val]'(hlen ▸ i.isLt)) = 1 := by
      simpa using htri i i le_rfl
    rw [← hij] at h0; exact zero_ne_one (h0.symm.trans h1)

/-- Canonical `Equiv` from `Fin pivots.length` onto `Ξ : Finset (σ → K)` induced by a duplicate-free
list `pivots` enumerating `Ξ`. -/
noncomputable def pivotsEquivOfNodup {σ K : Type*} {pivots : List (σ → K)} {Ξ : Finset (σ → K)}
    (hnodup : pivots.Nodup) (hmem : ∀ x, x ∈ pivots ↔ x ∈ Ξ) : Fin pivots.length ≃ Ξ :=
  Equiv.ofBijective (fun i ↦ ⟨pivots[i.val], (hmem _).1 (List.getElem_mem _)⟩)
    ⟨fun i j hij ↦ List.nodup_iff_injective_getElem.1 hnodup (congrArg Subtype.val hij),
     fun ⟨x, hx⟩ ↦ let ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 ((hmem x).2 hx)
      ⟨⟨i, hi⟩, Subtype.ext hix⟩⟩

@[simp, grind =]
theorem coe_pivotsEquivOfNodup_apply {σ K : Type*} {pivots : List (σ → K)} {Ξ : Finset (σ → K)}
    (hnodup : pivots.Nodup) (hmem : ∀ x, x ∈ pivots ↔ x ∈ Ξ) (i : Fin pivots.length) :
    (pivotsEquivOfNodup hnodup hmem i : σ → K) = pivots[i.val] := rfl

/-- Any upper-unitriangular pair `(pivots, newton)` over a field `K` forms a bundled
`MvPolynomial.IsNewtonBasis` on `Ξ` for `Submodule.span K {q | q ∈ newton}` whenever
`∀ x, x ∈ pivots ↔ x ∈ Ξ`. -/
theorem isNewtonBasis_of_unitriangular {σ K : Type*} [Field K] {pivots : List (σ → K)}
    {newton : List (MvPolynomial σ K)} {Ξ : Finset (σ → K)}
    (hlen : pivots.length = newton.length)
    (htri : ∀ i j : Fin pivots.length, i ≤ j →
      aeval pivots[i.val] (newton[j.val]'(hlen ▸ j.isLt)) = if i = j then 1 else 0)
    (hmem : ∀ x, x ∈ pivots ↔ x ∈ Ξ) :
    IsNewtonBasis Ξ (Submodule.span K {q | q ∈ newton})
      (fun j : Fin pivots.length ↦ newton[j.val]'(hlen ▸ j.isLt))
      (pivotsEquivOfNodup (nodup_of_unitriangular hlen htri) hmem) := by
  refine ⟨?_, fun i j hij ↦ by simpa using htri i j hij⟩
  congr 1; ext p
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, hlen ▸ j.isLt, hj⟩, fun ⟨k, hk, hkp⟩ ↦ ⟨⟨k, hlen.symm ▸ hk⟩, hkp⟩⟩

/-- When `(pivots, newton)` is upper unitriangular on `Ξ` and `newton` lies in an interpolation
space `P` for `Ξ`, `bmNewtonInterpolant pivots newton f` coincides with `hP.lagrangeProjector f`. -/
theorem bmNewtonInterpolant_eq_lagrangeProjector {σ K : Type*} [Field K] {pivots : List (σ → K)}
    {newton : List (MvPolynomial σ K)} {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)}
    (hP : IsInterpolationSpace Ξ P) (hlen : pivots.length = newton.length)
    (htri : ∀ i j : Fin pivots.length, i ≤ j →
      aeval pivots[i.val] (newton[j.val]'(hlen ▸ j.isLt)) = if i = j then 1 else 0)
    (hmem : ∀ x, x ∈ pivots ↔ x ∈ Ξ) (hqP : ∀ q ∈ newton, q ∈ P) (f : MvPolynomial σ K) :
    bmNewtonInterpolant pivots newton f = hP.lagrangeProjector f := by
  symm
  refine hP.lagrangeProjector_eq_iff.2 ⟨?_, ?_⟩
  · exact (Submodule.span_le.2 fun q hq ↦ hqP q hq) (bmNewtonInterpolant_mem_span pivots newton f)
  · rw [mem_vanishingIdeal_iff]
    intro ξ hξ
    rw [map_sub, aeval_bmNewtonInterpolant_eq hlen htri f ((hmem ξ).2 (Finset.mem_coe.1 hξ)),
      sub_self]

end NewtonReduction

/-! ### 5. Concrete `Fin 2` over `ℚ` separation witnesses -/

section Witnesses

private noncomputable def trianglePointsEquiv :
    Fin 3 ≃ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℚ)) :=
  Equiv.ofBijective
    ![⟨![0, 0], by simp⟩, ⟨![1, 0], by simp⟩, ⟨![0, 1], by simp⟩]
    ⟨fun i j hij ↦ by
      have hval := congr_arg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp_all,
     fun ⟨x, hx⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩⟩

private lemma trianglePointsEquiv_coe (i : Fin 3) :
    (trianglePointsEquiv i : Fin 2 → ℚ) =
      (![![0, 0], ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ℚ) i := by fin_cases i <;> rfl

/-- The affine basis `![1, X 0, X 1]` of `span_ℚ {1, X 0, X 1}` in `MvPolynomial (Fin 2) ℚ` is a
unitriangular Newton basis on the non-collinear triangle `{![0, 0], ![1, 0], ![0, 1]}`. -/
theorem exists_isNewtonBasis_witness_triangle :
    ∃ ξ : Fin 3 ≃ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℚ)),
      IsNewtonBasis ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℚ))
        (Submodule.span ℚ ({1, X 0, X 1} : Set (MvPolynomial (Fin 2) ℚ)))
        (![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) ξ := by
  refine ⟨trianglePointsEquiv, ?_, fun i j hij ↦ by
    rw [trianglePointsEquiv_coe]; fin_cases i <;> fin_cases j <;> simp_all⟩
  congr 1; ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hp⟩ ↦ by subst hp; fin_cases i <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

/-- The degree-at-most-`1` subspace `span_ℚ {1, X 0, X 1}` is an interpolation space for the
non-collinear triangle `{![0, 0], ![1, 0], ![0, 1]}` in `ℚ²`. -/
theorem isInterpolationSpace_witness_triangle :
    IsInterpolationSpace ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℚ))
      (Submodule.span ℚ ({1, X 0, X 1} : Set (MvPolynomial (Fin 2) ℚ))) :=
  let ⟨_, hξ⟩ := exists_isNewtonBasis_witness_triangle; hξ.isInterpolationSpace

/-- The degree-at-most-`1` subspace `span_ℚ {1, X 0, X 1}` is **not** an interpolation space for the
collinear triple `{![0, 0], ![1, 0], ![2, 0]}` in `ℚ²`, because `X 1` is a nonzero member of the
subspace vanishing at all three points. -/
theorem not_isInterpolationSpace_witness_collinear :
    ¬ IsInterpolationSpace ({![0, 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ℚ))
      (Submodule.span ℚ ({1, X 0, X 1} : Set (MvPolynomial (Fin 2) ℚ))) := fun h ↦
  X_ne_zero (1 : Fin 2) <| h.eq_zero_of_mem_vanishingIdeal (Submodule.subset_span (by simp))
    (mem_vanishingIdeal_iff.2 fun ξ hξ ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hξ
      rcases hξ with rfl | rfl | rfl <;> simp)

/-- Geometric separation witness at equal cardinality `3`: both `{![0, 0], ![1, 0], ![0, 1]}` and
`{![0, 0], ![1, 0], ![2, 0]}` have `3` distinct points in `ℚ²`, yet `span_ℚ {1, X 0, X 1}`
interpolates the former and fails to interpolate the latter. -/
theorem card_eq_three_and_not_isInterpolationSpace_witness_collinear :
    ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℚ)).card = 3 ∧
      ({![0, 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ℚ)).card = 3 ∧
      IsInterpolationSpace ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℚ))
        (Submodule.span ℚ ({1, X 0, X 1} : Set (MvPolynomial (Fin 2) ℚ))) ∧
      ¬ IsInterpolationSpace ({![0, 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ℚ))
        (Submodule.span ℚ ({1, X 0, X 1} : Set (MvPolynomial (Fin 2) ℚ))) :=
  ⟨by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton],
   by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton],
   isInterpolationSpace_witness_triangle, not_isInterpolationSpace_witness_collinear⟩

/-- Concrete Lagrange projection on `{![0, 0], ![1, 0], ![0, 1]}`: `X 0 ^ 2` projects onto
`X 0 ∈ span_ℚ {1, X 0, X 1}` modulo the vanishing ideal of the triangle. -/
theorem lagrangeProjector_X_zero_sq_witness_triangle :
    isInterpolationSpace_witness_triangle.lagrangeProjector
        ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2) = X 0 :=
  isInterpolationSpace_witness_triangle.lagrangeProjector_eq_iff.2
    ⟨Submodule.subset_span (by simp),
    mem_vanishingIdeal_iff.2 fun ξ hξ ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hξ
      rcases hξ with rfl | rfl | rfl <;> simp⟩

private noncomputable def collinearPointsEquiv :
    Fin 3 ≃ ({![0, 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ℚ)) :=
  Equiv.ofBijective
    ![⟨![0, 0], by simp⟩, ⟨![1, 0], by simp⟩, ⟨![2, 0], by simp⟩]
    ⟨fun i j hij ↦ by
      have hval := congr_arg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp_all,
     fun ⟨x, hx⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩⟩

private lemma collinearPointsEquiv_coe (i : Fin 3) :
    (collinearPointsEquiv i : Fin 2 → ℚ) =
      (![![0, 0], ![1, 0], ![2, 0]] : Fin 3 → Fin 2 → ℚ) i := by fin_cases i <;> rfl

/-- On the collinear triple `{![0, 0], ![1, 0], ![2, 0]}` in `ℚ²`, replacing `X 1` with `X 0 ^ 2`
produces a regular interpolation space `span_ℚ {1, X 0, X 0 ^ 2}`. -/
theorem isInterpolationSpace_witness_collinear_quad :
    IsInterpolationSpace ({![0, 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ℚ))
      (Submodule.span ℚ ({1, X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))) := by
  let P := Submodule.span ℚ ({1, X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))
  let q : Fin 3 → MvPolynomial (Fin 2) ℚ := ![1, X 0, C (1 / 2 : ℚ) * (X 0 ^ 2 - X 0)]
  have h1mem : (1 : MvPolynomial (Fin 2) ℚ) ∈ P := Submodule.subset_span (by simp)
  have hXmem : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ P := Submodule.subset_span (by simp)
  have hX2mem : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ P :=
    Submodule.subset_span (by simp)
  have hspan : Submodule.span ℚ (Set.range q) = P := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_))
      (Submodule.span_le.2 fun p hp ↦ ?_)
    · fin_cases i
      · exact h1mem
      · exact hXmem
      · simpa [q, smul_eq_C_mul] using P.smul_mem (1 / 2 : ℚ) (P.sub_mem hX2mem hXmem)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have hq2 : q 2 = C (1 / 2 : ℚ) * (X 0 ^ 2 - X 0) := rfl
        have hq1 : q 1 = (X 0 : MvPolynomial (Fin 2) ℚ) := rfl
        have hsq : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 = (2 : ℚ) • q 2 + q 1 := by
          rw [hq2, hq1, smul_eq_C_mul, ← mul_assoc, ← C_mul]
          have htwo : ((2 : ℚ) * (1 / 2 : ℚ)) = 1 := by norm_num
          rw [htwo, map_one, one_mul, sub_add_cancel]
        rw [hsq]
        exact add_mem
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (2 : Fin 3))))
          (Submodule.subset_span (Set.mem_range_self (1 : Fin 3)))
  have hN :
      IsNewtonBasis ({![0, 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ℚ)) P q
        collinearPointsEquiv := by
    refine ⟨hspan, fun i j hij ↦ ?_⟩
    rw [collinearPointsEquiv_coe]
    fin_cases i <;> fin_cases j <;> simp_all [q]; norm_num
  exact hN.isInterpolationSpace

end Witnesses

end MvPolynomial
