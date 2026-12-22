module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.Graded.Subalgebra
public import TauCeti.Algebra.Lie.Quotient

import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Polynomial Witt Lie Algebra of Polynomial Vector Fields

This file develops the structure theory of the polynomial Witt Lie algebra `W_n(R)`, modelled
directly on Mathlib's canonical carrier `Derivation R (MvPolynomial σ R) (MvPolynomial σ R)`
with its commutator `LieAlgebra R` structure from `Mathlib.RingTheory.Derivation.Lie`.

## Main declarations

* `MvPolynomial.derivationMonomial`, `MvPolynomial.derivationMonomial_lie`: monomial vector fields
  `t^α ∂_i = monomial α 1 • pderiv i` and their exact Lie bracket formula.
* `MvPolynomial.derivation_eq_sum_pderiv`, `MvPolynomial.mkDerivation_eq_sum_pderiv`,
  `MvPolynomial.derivationBasis`: coordinate expansion via `pderiv` and the monomial basis indexed
  by `(σ →₀ ℕ) × σ` for finite `σ` (using Mathlib's `MvPolynomial.mkDerivationEquiv`).
* `MvPolynomial.wittPiece`: `ℤ`-graded pieces `𝔤_k` (vanishing for `k < -1`) with
  `DirectSum.Decomposition`, `GradedLieAlgebra`, and `Module.Finite` / `FiniteDimensional`.
* `MvPolynomial.wittGe`, `MvPolynomial.wittGeIdeal`, `MvPolynomial.wittNegOne`,
  `MvPolynomial.wittNegOneBasis`, `MvPolynomial.isCompl_wittNegOne_wittGe_zero`: filtration
  subalgebras `𝔤_{≥ r}`, ideals `𝔤_{≥ r} ◁ 𝔤_{≥ 0}`, and the abelian complement `𝔤_{-1}`.
* `MvPolynomial.wittZero`, `MvPolynomial.wittZeroLieEquivMatrix`, `MvPolynomial.wittZeroQuotEquiv`,
  `MvPolynomial.wittEuler`, `MvPolynomial.lie_wittEuler_of_mem_wittPiece`: degree-`0` Lie
  isomorphisms to `Matrix σ σ R` and the Euler grading derivation `ω = ∑ i, t_i ∂_i`.
* Over a characteristic-zero field `R`: `MvPolynomial.lie_top_top_eq_top_derivation`,
  `MvPolynomial.isTrivial_of_finrank_eq_one`, `MvPolynomial.wittGeIdeal_one_le_derived_wittGe_zero`,
  `MvPolynomial.isCompl_derived_wittGe_zero_span_wittEuler`,
  `MvPolynomial.lieCharacter_wittGe_zero_eq_zero_of_mem_wittGeIdeal_one`,
  `MvPolynomial.lieCharacter_wittGe_zero_apply`,
  `MvPolynomial.lieCharacter_wittGe_zero_eq_of_apply_wittEuler`,
  `MvPolynomial.wittGe_two_le_derived_wittGe_one`,
  `MvPolynomial.lieCharacter_wittGe_one_eq_zero_of_mem_wittGe_two`, and
  `MvPolynomial.not_mem_derived_wittGe_one_finOne`.

## References

* Zhiqiang Li, Cunguang Cheng, Shiyuan Liu, Rencai Lu, Kaiming Zhao, et al., *Simple smooth
  modules over the Lie algebras of polynomial vector fields*, arXiv:2506.18262 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

open scoped DirectSum

private lemma derivation_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M]
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]; rfl

section MonomialDerivations

variable (R : Type*) [CommRing R] {σ : Type*}

/-- The monomial derivation `t^α ∂_i = monomial α 1 • pderiv i` on `MvPolynomial σ R`. -/
def derivationMonomial (α : σ →₀ ℕ) (i : σ) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  monomial α (1 : R) • pderiv i

theorem derivationMonomial_def (α : σ →₀ ℕ) (i : σ) :
    derivationMonomial R α i = monomial α (1 : R) • pderiv i := rfl

theorem derivationMonomial_apply (α : σ →₀ ℕ) (i : σ) (p : MvPolynomial σ R) :
    derivationMonomial R α i p = monomial α (1 : R) * pderiv i p := rfl

@[simp]
theorem derivationMonomial_X [DecidableEq σ] (α : σ →₀ ℕ) (i j : σ) :
    derivationMonomial R α i (X j) = if i = j then monomial α (1 : R) else 0 := by
  rw [derivationMonomial_apply, pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp]
theorem derivationMonomial_X_self (α : σ →₀ ℕ) (i : σ) :
    derivationMonomial R α i (X i) = monomial α (1 : R) := by classical simp

@[simp]
theorem derivationMonomial_X_of_ne (α : σ →₀ ℕ) {i j : σ} (h : j ≠ i) :
    derivationMonomial R α i (X j) = 0 := by classical simp [h.symm]

@[simp]
theorem derivationMonomial_monomial (α β : σ →₀ ℕ) (i : σ) (c : R) :
    derivationMonomial R α i (monomial β c) =
      monomial (α + (β - Finsupp.single i 1)) (c * β i) := by
  rw [derivationMonomial_apply, pderiv_monomial, monomial_mul_monomial, one_mul]

@[simp]
theorem derivationMonomial_zero_eq_pderiv (i : σ) :
    derivationMonomial R (0 : σ →₀ ℕ) i = pderiv i := by
  rw [derivationMonomial_def, monomial_zero', C_1, one_smul]

/-- The Lie bracket of two monomial derivations `t^α ∂_i` and `t^β ∂_j`. The formula holds
unconditionally because `(β i : R) • _ = 0` whenever `β i = 0` (and likewise for `α j`). -/
theorem derivationMonomial_lie (α β : σ →₀ ℕ) (i j : σ) :
    ⁅derivationMonomial R α i, derivationMonomial R β j⁆ =
      (β i : R) • derivationMonomial R (α + (β - Finsupp.single i 1)) j -
        (α j : R) • derivationMonomial R (β + (α - Finsupp.single j 1)) i := by
  classical
  ext k
  simp only [Derivation.commutator_apply, sub_apply, smul_apply, derivationMonomial_X]
  by_cases hki : i = k <;> by_cases hkj : j = k
  · subst hki; subst hkj; simp [derivationMonomial_monomial, smul_monomial]
  · subst hki; simp [hkj, derivationMonomial_monomial, smul_monomial]
  · subst hkj; simp [hki, derivationMonomial_monomial, smul_monomial]
  · simp [hki, hkj]

end MonomialDerivations

section CoordinateEquivAndBasis

variable (R : Type*) [CommRing R] (σ : Type*) [Fintype σ]

/-- Every `R`-derivation of `MvPolynomial σ R` (with `σ` finite) equals
`∑ i, D (X i) • pderiv i`. -/
theorem derivation_eq_sum_pderiv (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    D = ∑ i : σ, D (X i) • pderiv i := by
  classical
  ext j; rw [derivation_sum_apply]; simp [pderiv_X, Pi.single_apply]

/-- For finite `σ`, `MvPolynomial.mkDerivation R f` equals `∑ i, f i • pderiv i`. -/
theorem mkDerivation_eq_sum_pderiv (f : σ → MvPolynomial σ R) :
    mkDerivation R f = ∑ i : σ, f i • pderiv i := by
  simpa using derivation_eq_sum_pderiv R σ (mkDerivation R f)

/-- The canonical monomial `R`-basis of `Derivation R (MvPolynomial σ R) (MvPolynomial σ R)`
indexed by `(σ →₀ ℕ) × σ`, sending `(α, i)` to `derivationMonomial R α i`. -/
def derivationBasis :
    Module.Basis ((σ →₀ ℕ) × σ) R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :=
  Module.Basis.ofRepr <|
    (mkDerivationEquiv R (A := MvPolynomial σ R)).symm.trans <|
      (LinearEquiv.piCongrRight fun _ : σ ↦ (basisMonomials σ R).repr).trans <|
        (Finsupp.linearEquivFunOnFinite R ((σ →₀ ℕ) →₀ R) σ).symm.trans <|
          (Finsupp.curryLinearEquiv R).symm.trans <|
            Finsupp.domLCongr (Equiv.prodComm σ (σ →₀ ℕ))

@[simp]
theorem derivationBasis_repr_apply (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (α : σ →₀ ℕ) (i : σ) :
    (derivationBasis R σ).repr D (α, i) = (D (X i)).coeff α := by
  simp [derivationBasis, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, basisMonomials]
  rfl

@[simp]
theorem derivationBasis_apply (α : σ →₀ ℕ) (i : σ) :
    derivationBasis R σ (α, i) = derivationMonomial R α i := by
  classical
  apply (derivationBasis R σ).repr.injective; ext ⟨β, j⟩
  rw [Module.Basis.repr_self, derivationBasis_repr_apply, derivationMonomial_X,
    Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; simp [Prod.mk.injEq]
  · simp [hij, Ne.symm hij, Prod.mk.injEq]

private lemma derivation_eq_sum_repr (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    D = ∑ p ∈ ((derivationBasis R σ).repr D).support,
      (D (X p.2)).coeff p.1 • derivationMonomial R p.1 p.2 := by
  conv_lhs => rw [← (derivationBasis R σ).linearCombination_repr D]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [derivationBasis_repr_apply, derivationBasis_apply]

private lemma coeff_ne_zero_of_mem_repr_support
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    {p : (σ →₀ ℕ) × σ} (hp : p ∈ ((derivationBasis R σ).repr D).support) :
    (D (X p.2)).coeff p.1 ≠ 0 := by
  rcases p with ⟨α, i⟩; simpa only [Finsupp.mem_support_iff, derivationBasis_repr_apply] using hp

end CoordinateEquivAndBasis

section Grading

variable (R : Type*) [CommRing R] (σ : Type*)

/-- The degree-`k` homogeneous piece `𝔤_k` of the polynomial Witt Lie algebra, consisting of
derivations `D` such that every monomial occurring in `D (X i)` has total degree `k + 1`.
For `k < -1`, this submodule is `⊥`. -/
def wittPiece (k : ℤ) : Submodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) where
  carrier := { D | ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) ≠ k + 1 → (D (X i)).coeff α = 0 }
  add_mem' {D₁ D₂} h₁ h₂ i α hα := by
    rw [add_apply, AddMonoidAlgebra.coeff_add, add_apply, h₁ i α hα, h₂ i α hα, add_zero]
  zero_mem' i α _ := by simp
  smul_mem' r {D} hD i α hα := by
    rw [smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply, hD i α hα, smul_zero]

@[simp, grind =]
theorem mem_wittPiece_iff {k : ℤ} {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} :
    D ∈ wittPiece R σ k ↔
      ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) ≠ k + 1 → (D (X i)).coeff α = 0 := Iff.rfl

theorem wittPiece_eq_bot_of_lt_neg_one {k : ℤ} (hk : k < -1) : wittPiece R σ k = ⊥ := by
  rw [eq_bot_iff]; intro D hD; rw [Submodule.mem_bot]; ext i α
  simpa only [zero_apply, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] using
    hD i α (by omega)

theorem derivationMonomial_mem_wittPiece {k : ℤ} {α : σ →₀ ℕ} (hα : (α.degree : ℤ) = k + 1)
    (i : σ) : derivationMonomial R α i ∈ wittPiece R σ k := by
  classical
  intro j β hβ; rw [derivationMonomial_X]
  split_ifs
  · rw [coeff_monomial]; split_ifs with h
    · exact absurd (h ▸ hα) hβ
    · rfl
  · simp

theorem pderiv_mem_wittPiece_neg_one (i : σ) :
    (pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittPiece R σ (-1) := by
  rw [← derivationMonomial_zero_eq_pderiv R i]
  exact derivationMonomial_mem_wittPiece R σ (by simp) i

private lemma degree_sub_single_one_of_ne_zero {σ : Type*} {β : σ →₀ ℕ} {j : σ} (hj : β j ≠ 0) :
    (β - Finsupp.single j 1).degree + 1 = β.degree := by
  simpa only [← Finsupp.degree_eq_weight_one] using
    Finsupp.weight_sub_single_add (w := fun _ : σ ↦ (1 : ℕ)) hj

private lemma coeff_derivation_eq_zero_of_forall {P Q : ℤ → Prop}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : ∀ (i : σ) (α : σ →₀ ℕ), P (α.degree : ℤ) → (D (X i)).coeff α = 0)
    {p : MvPolynomial σ R} (hp : ∀ β : σ →₀ ℕ, Q (β.degree : ℤ) → p.coeff β = 0)
    {γ : σ →₀ ℕ} (hγ : ∀ a b : ℤ, a + b = (γ.degree : ℤ) + 1 → P a ∨ Q b) :
    (D p).coeff γ = 0 := by
  classical
  have hmk : D = mkDerivation R (fun j ↦ D (X j)) := by ext j; simp
  rw [p.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have hnotQ : ¬ Q (β.degree : ℤ) := fun hQ ↦ Finsupp.mem_support_iff.mp hβ (hp β hQ)
  rw [hmk, mkDerivation_monomial, AddMonoidAlgebra.coeff_smul, smul_apply, Finsupp.sum,
    coeff_sum, Finset.sum_eq_zero, smul_zero]
  intro j hj
  have hsub := degree_sub_single_one_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  rw [smul_eq_mul, coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv; rw [coeff_monomial]
  split_ifs with hu
  · have hadd : uv.1.degree + uv.2.degree = γ.degree := by rw [← map_add, huv]
    rw [hD j uv.2 ((hγ _ _ (by rw [hu] at hadd; omega)).resolve_right hnotQ), mul_zero]
  · rw [zero_mul]

private lemma coeff_commutator_eq_zero_of_forall {P Q : ℤ → Prop}
    {D₁ D₂ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (h₁ : ∀ (i : σ) (α : σ →₀ ℕ), P (α.degree : ℤ) → (D₁ (X i)).coeff α = 0)
    (h₂ : ∀ (i : σ) (α : σ →₀ ℕ), Q (α.degree : ℤ) → (D₂ (X i)).coeff α = 0)
    {i : σ} {γ : σ →₀ ℕ}
    (hγ : ∀ a b : ℤ, a + b = (γ.degree : ℤ) + 1 → P a ∨ Q b) :
    (⁅D₁, D₂⁆ (X i)).coeff γ = 0 := by
  rw [Derivation.commutator_apply, AddMonoidAlgebra.coeff_sub, sub_apply,
    coeff_derivation_eq_zero_of_forall R σ h₁ (h₂ i) hγ,
    coeff_derivation_eq_zero_of_forall R σ h₂ (h₁ i) fun a b hab ↦
      (hγ b a (by omega)).symm,
    sub_self]

/-- The Lie bracket of a degree-`k` derivation and a degree-`l` derivation has degree `k + l`. -/
theorem lie_mem_wittPiece {k l : ℤ}
    {D₁ D₂ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (h₁ : D₁ ∈ wittPiece R σ k) (h₂ : D₂ ∈ wittPiece R σ l) :
    ⁅D₁, D₂⁆ ∈ wittPiece R σ (k + l) := fun _ _ hγ ↦
  coeff_commutator_eq_zero_of_forall R σ (P := (· ≠ k + 1)) (Q := (· ≠ l + 1))
    ((mem_wittPiece_iff R σ).mp h₁) ((mem_wittPiece_iff R σ).mp h₂) fun _ _ hab ↦ by omega

instance instGradedBracketWittPiece :
    SetLike.GradedBracket (wittPiece R σ) (wittPiece R σ) where
  bracket_mem {_ _ _ _} h₁ h₂ := lie_mem_wittPiece R σ h₁ h₂

section FiniteGrading

theorem wittPiece_eq_span_derivationMonomial [Finite σ] (k : ℤ) :
    wittPiece R σ k =
      Submodule.span R
        { D | ∃ (α : σ →₀ ℕ) (i : σ), (α.degree : ℤ) = k + 1 ∧ D = derivationMonomial R α i } := by
  let _ := Fintype.ofFinite σ
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨_, _, hα, hD⟩ ↦
    hD ▸ derivationMonomial_mem_wittPiece R σ hα _)
  intro D hD; rw [derivation_eq_sum_repr R σ D]
  refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨p.1, p.2, ?_, rfl⟩
  by_contra hne; exact coeff_ne_zero_of_mem_repr_support R σ hp (hD p.2 p.1 hne)

private def wittDecomposeLinear [Fintype σ] :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) →ₗ[R] ⨁ k : ℤ, wittPiece R σ k :=
  (derivationBasis R σ).constr R fun p ↦
    DirectSum.of (fun k : ℤ ↦ wittPiece R σ k) ((p.1.degree : ℤ) - 1)
      ⟨derivationMonomial R p.1 p.2, derivationMonomial_mem_wittPiece R σ (by omega) p.2⟩

private lemma wittDecomposeLinear_derivationMonomial [Fintype σ] (α : σ →₀ ℕ) (i : σ) :
    wittDecomposeLinear R σ (derivationMonomial R α i) =
      DirectSum.of (fun k : ℤ ↦ wittPiece R σ k) ((α.degree : ℤ) - 1)
        ⟨derivationMonomial R α i, derivationMonomial_mem_wittPiece R σ (by omega) i⟩ := by
  conv_lhs => rw [← derivationBasis_apply R σ α i]
  rw [wittDecomposeLinear, Module.Basis.constr_basis]

private lemma wittDecomposeLinear_of_mem_wittPiece [Fintype σ] {k : ℤ}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : D ∈ wittPiece R σ k) :
    wittDecomposeLinear R σ D = DirectSum.of (fun m : ℤ ↦ wittPiece R σ m) k ⟨D, hD⟩ := by
  have hspan : D ∈ Submodule.span R
      { D' | ∃ (α : σ →₀ ℕ) (i : σ), (α.degree : ℤ) = k + 1 ∧ D' = derivationMonomial R α i } := by
    rwa [← wittPiece_eq_span_derivationMonomial R σ k]
  induction hspan using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨α, i, hα, rfl⟩ := hx
    rw [wittDecomposeLinear_derivationMonomial]
    have hk : (α.degree : ℤ) - 1 = k := by omega
    subst hk; rfl
  | zero => rw [map_zero]; exact (map_zero (DirectSum.of (fun m : ℤ ↦ wittPiece R σ m) k)).symm
  | add x y hx hy ihx ihy =>
    have hx' : x ∈ wittPiece R σ k := (wittPiece_eq_span_derivationMonomial R σ k).ge hx
    have hy' : y ∈ wittPiece R σ k := (wittPiece_eq_span_derivationMonomial R σ k).ge hy
    rw [map_add, ihx hx', ihy hy', ← map_add]; rfl
  | smul r x hx ihx =>
    have hx' : x ∈ wittPiece R σ k := (wittPiece_eq_span_derivationMonomial R σ k).ge hx
    rw [map_smul, ihx hx', ← DirectSum.of_smul]; rfl

variable [Finite σ]

/-- The `ℤ`-graded direct sum decomposition of the polynomial Witt Lie algebra. -/
@[no_expose]
instance instDirectSumDecompositionWittPiece : DirectSum.Decomposition (wittPiece R σ) :=
  let _ := Fintype.ofFinite σ
  DirectSum.Decomposition.ofAddHom (wittPiece R σ) (wittDecomposeLinear R σ).toAddMonoidHom
    (by
      apply AddMonoidHom.ext; intro D
      have hlin : (DirectSum.coeLinearMap (wittPiece R σ)).comp (wittDecomposeLinear R σ) =
          LinearMap.id := by
        apply (derivationBasis R σ).ext; intro ⟨α, i⟩
        simp [derivationBasis_apply, wittDecomposeLinear_derivationMonomial]
      exact LinearMap.congr_fun hlin D)
    (by
      apply DirectSum.addHom_ext; intro k D
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of,
        LinearMap.toAddMonoidHom_coe]
      exact wittDecomposeLinear_of_mem_wittPiece R σ D.property)

/-- The polynomial Witt Lie algebra is a `ℤ`-graded Lie algebra. -/
instance instGradedLieAlgebraWittPiece : GradedLieAlgebra (wittPiece R σ) where

/-- Each homogeneous piece `wittPiece R σ k` is finitely generated over `R` when `σ` is finite. -/
instance instModuleFiniteWittPiece (k : ℤ) : Module.Finite R (wittPiece R σ k) := by
  by_cases hk : k < -1
  · rw [wittPiece_eq_bot_of_lt_neg_one R σ hk]; infer_instance
  · classical
    let _ := Fintype.ofFinite σ
    let S : Finset ((σ →₀ ℕ) × σ) :=
      (Finsupp.finite_of_degree_eq (σ := σ) (k + 1).toNat).toFinset ×ˢ Finset.univ
    refine Module.Finite.iff_fg.mpr ⟨S.image (fun p ↦ derivationMonomial R p.1 p.2), ?_⟩
    rw [wittPiece_eq_span_derivationMonomial]; congr 1; ext D
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, Finset.mem_product,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, and_true, Prod.exists]
    exact ⟨fun ⟨α, i, hα, hD⟩ ↦ ⟨α, i, by omega, hD.symm⟩,
      fun ⟨α, i, hα, hD⟩ ↦ ⟨α, i, by omega, hD.symm⟩⟩

/-- Over a field `K` with finite variable set `σ`, every homogeneous piece `wittPiece K σ k` is
finite-dimensional. -/
theorem finiteDimensional_wittPiece {K : Type*} [Field K] (k : ℤ) :
    FiniteDimensional K (wittPiece K σ k) := inferInstance

end FiniteGrading

end Grading

section SubalgebrasAndIdeals

variable (R : Type*) [CommRing R] (σ : Type*)

/-- The filtration Lie subalgebra `𝔤_{≥ r}` consisting of derivations `D` whose variable images
`D (X i)` have no monomials of degree strictly less than `r + 1`. -/
def wittGe (r : ℤ) :
    LieSubalgebra R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) where
  carrier := { D | ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) < r + 1 → (D (X i)).coeff α = 0 }
  add_mem' {D₁ D₂} h₁ h₂ i α hα := by
    rw [add_apply, AddMonoidAlgebra.coeff_add, add_apply, h₁ i α hα, h₂ i α hα, add_zero]
  zero_mem' i α _ := by simp
  smul_mem' c {D} hD i α hα := by
    rw [smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply, hD i α hα, smul_zero]
  lie_mem' {D₁ D₂} h₁ h₂ i γ hγ := by
    by_cases hr : r ≤ -1
    · omega
    · exact coeff_commutator_eq_zero_of_forall R σ (P := (· < r + 1)) (Q := (· < r + 1))
        h₁ h₂ fun _ _ hab ↦ by omega

@[simp, grind =]
theorem mem_wittGe_iff {r : ℤ} {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} :
    D ∈ wittGe R σ r ↔
      ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) < r + 1 → (D (X i)).coeff α = 0 := Iff.rfl

theorem wittGe_eq_top_of_le_neg_one {r : ℤ} (hr : r ≤ -1) : wittGe R σ r = ⊤ := by
  ext D; simp only [mem_wittGe_iff, LieSubalgebra.mem_top, iff_true]; intro _ α hα; omega

@[simp]
theorem wittGe_neg_one_eq_top : wittGe R σ (-1) = ⊤ := wittGe_eq_top_of_le_neg_one R σ le_rfl

theorem wittGe_antitone : Antitone (wittGe R σ) := fun _ _ hrs _ hD i α hα ↦ hD i α (by omega)

theorem wittPiece_le_wittGe {r k : ℤ} (hrk : r ≤ k) :
    wittPiece R σ k ≤ (wittGe R σ r).toSubmodule := fun _ hD i α hα ↦ hD i α (by omega)

theorem derivationMonomial_mem_wittGe {r : ℤ} {α : σ →₀ ℕ} (hα : r + 1 ≤ (α.degree : ℤ)) (i : σ) :
    derivationMonomial R α i ∈ wittGe R σ r :=
  wittPiece_le_wittGe R σ (k := (α.degree : ℤ) - 1) (by omega)
    (derivationMonomial_mem_wittPiece R σ (by omega) i)

/-- The filtration subalgebras satisfy `[𝔤_{≥ r}, 𝔤_{≥ s}] ⊆ 𝔤_{≥ r + s}`. -/
theorem lie_mem_wittGe {r s : ℤ}
    {D₁ D₂ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (h₁ : D₁ ∈ wittGe R σ r) (h₂ : D₂ ∈ wittGe R σ s) :
    ⁅D₁, D₂⁆ ∈ wittGe R σ (r + s) := fun _ _ hγ ↦
  coeff_commutator_eq_zero_of_forall R σ (P := (· < r + 1)) (Q := (· < s + 1))
    ((mem_wittGe_iff R σ).mp h₁) ((mem_wittGe_iff R σ).mp h₂) fun _ _ hab ↦ by omega

/-- For finite `σ`, `𝔤_{≥ r}` is the supremum of the graded pieces `𝔤_k` with `k ≥ r`. -/
theorem wittGe_eq_iSup_wittPiece [Finite σ] (r : ℤ) :
    (wittGe R σ r : Submodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))) =
      ⨆ (k : ℤ) (_ : r ≤ k), wittPiece R σ k := by
  let _ := Fintype.ofFinite σ
  refine le_antisymm ?_ (iSup₂_le fun _ hk ↦ wittPiece_le_wittGe R σ hk)
  intro D hD; rw [derivation_eq_sum_repr R σ D]
  refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
  have hdeg : r ≤ (p.1.degree : ℤ) - 1 := by
    by_contra hlt; exact coeff_ne_zero_of_mem_repr_support R σ hp (hD p.2 p.1 (by omega))
  exact Submodule.mem_iSup_of_mem ((p.1.degree : ℤ) - 1) <| Submodule.mem_iSup_of_mem hdeg <|
    derivationMonomial_mem_wittPiece R σ (by omega) p.2

/-- Every filtration subalgebra `wittGe R σ r` is homogeneous for `wittPiece R σ`. -/
theorem isHomogeneous_wittGe [Finite σ] (r : ℤ) :
    DirectSum.SetLike.IsHomogeneous (wittPiece R σ) (wittGe R σ r) := by
  let _ := Fintype.ofFinite σ
  intro k D hD
  by_cases hrk : r ≤ k
  · exact wittPiece_le_wittGe R σ hrk (DirectSum.decompose (wittPiece R σ) D k).property
  · have hzero : (DirectSum.decompose (wittPiece R σ) D k :
        Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) = 0 := by
      let compK := (wittPiece R σ k).subtype.comp
        ((DirectSum.component R ℤ (fun m : ℤ ↦ wittPiece R σ m) k).comp
          (DirectSum.decomposeLinearEquiv (wittPiece R σ)).toLinearMap)
      change compK D = 0
      rw [derivation_eq_sum_repr R σ D, map_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hdeg : r ≤ (p.1.degree : ℤ) - 1 := by
        by_contra hlt; exact coeff_ne_zero_of_mem_repr_support R σ hp (hD p.2 p.1 (by omega))
      rw [map_smul]
      have hmem := derivationMonomial_mem_wittPiece R σ (α := p.1) (k := (p.1.degree : ℤ) - 1)
        (by omega) p.2
      change (D (X p.2)).coeff p.1 • (DirectSum.decompose (wittPiece R σ)
        (derivationMonomial R p.1 p.2) k : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) = 0
      rw [DirectSum.decompose_of_mem_ne (wittPiece R σ) (j := k) hmem (by omega), smul_zero]
    rw [hzero]; exact zero_mem _

/-- The inherited `ℤ`-graded Lie algebra structure on `wittGe R σ r`. -/
@[instance_reducible]
def gradedLieAlgebraWittGe [Finite σ] (r : ℤ) :
    GradedLieAlgebra (fun k : ℤ ↦ (wittPiece R σ k).comap (wittGe R σ r).incl.toLinearMap) :=
  (wittGe R σ r).gradedLieAlgebra (wittPiece R σ) (isHomogeneous_wittGe R σ r)

/-- The canonical Lie ideal `𝔤_{≥ r} ◁ 𝔤_{≥ 0}` for `r : ℕ`. -/
def wittGeIdeal (r : ℕ) : LieIdeal R (wittGe R σ 0) where
  carrier := { D | (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittGe R σ (r : ℤ) }
  add_mem' {D₁ D₂} h₁ h₂ := (wittGe R σ (r : ℤ)).add_mem h₁ h₂
  zero_mem' := (wittGe R σ (r : ℤ)).zero_mem
  smul_mem' c {D} hD := (wittGe R σ (r : ℤ)).smul_mem c hD
  lie_mem {X D} hD := by
    change ⁅X.val, D.val⁆ ∈ wittGe R σ (r : ℤ)
    simpa only [zero_add] using lie_mem_wittGe R σ X.property hD

@[simp, grind =]
theorem mem_wittGeIdeal_iff {r : ℕ} {D : wittGe R σ 0} :
    D ∈ wittGeIdeal R σ r ↔
      (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittGe R σ (r : ℤ) := Iff.rfl

private lemma mem_submodule_wittGe_of_monomials [Finite σ] {r s : ℤ} (hrs : r ≤ s)
    {M : Submodule R (wittGe R σ r)} {D : wittGe R σ r}
    (hD : (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittGe R σ s)
    (hgen : ∀ (α : σ →₀ ℕ) (i : σ) (hα : s + 1 ≤ (α.degree : ℤ)),
      (⟨derivationMonomial R α i, derivationMonomial_mem_wittGe R σ (by omega) i⟩ :
        wittGe R σ r) ∈ M) : D ∈ M := by
  classical
  let _ := Fintype.ofFinite σ
  let supp := ((derivationBasis R σ).repr D.val).support
  have hdeg : ∀ p ∈ supp, s + 1 ≤ (p.1.degree : ℤ) := fun p hp ↦ by
    by_contra hlt; exact coeff_ne_zero_of_mem_repr_support R σ hp (hD p.2 p.1 (by omega))
  let term : (σ →₀ ℕ) × σ → wittGe R σ r := fun p ↦
    if h : s + 1 ≤ (p.1.degree : ℤ) then
      ⟨derivationMonomial R p.1 p.2, derivationMonomial_mem_wittGe R σ (by omega) p.2⟩
    else 0
  have hDeq : D = ∑ p ∈ supp, (D.val (X p.2)).coeff p.1 • term p := by
    apply Subtype.ext; change D.val = (wittGe R σ r).incl.toLinearMap (∑ p ∈ supp, _)
    rw [map_sum]; conv_lhs => rw [derivation_eq_sum_repr R σ D.val]
    exact Finset.sum_congr rfl fun p hp ↦ by
      simp only [LinearMap.map_smul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, term,
        dite_eq_left (hdeg p hp)]
  rw [hDeq]; refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
  simp only [term, dite_eq_left (hdeg p hp)]; exact hgen p.1 p.2 (hdeg p hp)

/-- For finite `σ`, the quotient `𝔤_{≥ 0} ⧸ 𝔤_{≥ r}` is finitely generated over `R`. -/
instance instModuleFiniteWittGeZeroQuot [Finite σ] (r : ℕ) :
    Module.Finite R (wittGe R σ 0 ⧸ wittGeIdeal R σ r) := by
  classical
  let _ := Fintype.ofFinite σ
  let S : Finset ((σ →₀ ℕ) × σ) :=
    ((Finsupp.finite_of_degree_lt (σ := σ) (r + 1)).toFinset.filter (fun α ↦ 1 ≤ α.degree)) ×ˢ
      Finset.univ
  let term : ((σ →₀ ℕ) × σ) → wittGe R σ 0 := fun p ↦
    if h : 1 ≤ p.1.degree then
      ⟨derivationMonomial R p.1 p.2, derivationMonomial_mem_wittGe R σ (by omega) p.2⟩
    else 0
  let N : Submodule R (wittGe R σ 0 ⧸ wittGeIdeal R σ r) :=
    Submodule.span R (S.image (fun p ↦ LieSubmodule.Quotient.mk' (wittGeIdeal R σ r) (term p)))
  refine Module.Finite.of_fg_top ⟨S.image (fun p ↦ LieSubmodule.Quotient.mk' _ (term p)), ?_⟩
  rw [eq_top_iff]; intro q _
  obtain ⟨D, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (wittGeIdeal R σ r) q
  change D ∈ N.comap (LieSubmodule.Quotient.mk' (wittGeIdeal R σ r)).toLinearMap
  refine mem_submodule_wittGe_of_monomials R σ le_rfl D.property fun α i hα ↦ ?_
  change LieSubmodule.Quotient.mk' (wittGeIdeal R σ r) _ ∈ N
  by_cases hlt : α.degree < r + 1
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(α, i), ?_, ?_⟩))
    · simp only [S, Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, Finset.mem_univ, and_true]; exact ⟨hlt, by omega⟩
    · simp [term, dite_eq_left (by omega : 1 ≤ α.degree)]
  · rw [(LieSubmodule.Quotient.mk_eq_zero (N := wittGeIdeal R σ r)).mpr
      (derivationMonomial_mem_wittGe R σ (by omega) i)]
    exact zero_mem _

/-- Over a field `K` with finite variable set `σ`, the quotient `𝔤_{≥ 0} ⧸ 𝔤_{≥ r}` is
finite-dimensional. -/
theorem finiteDimensional_wittGe_zero_quot {K : Type*} [Field K] [Finite σ] (r : ℕ) :
    FiniteDimensional K (wittGe K σ 0 ⧸ wittGeIdeal K σ r) := inferInstance

/-- The abelian translation Lie subalgebra `𝔤_{-1} = Span_R { ∂_i }`. -/
def wittNegOne :
    LieSubalgebra R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) where
  __ := wittPiece R σ (-1)
  lie_mem' {D₁ D₂} h₁ h₂ := by
    change ⁅D₁, D₂⁆ ∈ wittPiece R σ (-1)
    have h := lie_mem_wittPiece R σ h₁ h₂
    rw [wittPiece_eq_bot_of_lt_neg_one R σ (by omega), Submodule.mem_bot] at h
    rw [h]; exact zero_mem _

@[simp, grind =]
theorem mem_wittNegOne_iff {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} :
    D ∈ wittNegOne R σ ↔ D ∈ wittPiece R σ (-1) := Iff.rfl

theorem wittNegOne_toSubmodule : (wittNegOne R σ).toSubmodule = wittPiece R σ (-1) := rfl

theorem pderiv_mem_wittNegOne (i : σ) :
    (pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittNegOne R σ :=
  pderiv_mem_wittPiece_neg_one R σ i

instance instIsLieAbelianWittNegOne : IsLieAbelian (wittNegOne R σ) where
  trivial D₁ D₂ := Subtype.ext <| by
    have h := lie_mem_wittPiece R σ D₁.property D₂.property
    rwa [wittPiece_eq_bot_of_lt_neg_one R σ (by omega), Submodule.mem_bot] at h

/-- The canonical basis `{ ∂_i }` of `wittNegOne R σ` for finite `σ`. -/
def wittNegOneBasis [Fintype σ] : Module.Basis σ R (wittNegOne R σ) :=
  Module.Basis.ofRepr
    { toFun := fun D ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (D.val (X i)).coeff 0
      invFun := fun f ↦
        ⟨∑ i : σ, f i • pderiv i,
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (pderiv_mem_wittNegOne R σ i)⟩
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp
      left_inv := fun D ↦ by
        classical
        apply Subtype.ext; ext j α; rw [derivation_sum_apply]
        simp only [smul_apply, pderiv_X, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        change ((D.val (X j)).coeff 0 • (1 : MvPolynomial σ R)).coeff α = (D.val (X j)).coeff α
        by_cases hα : α = 0
        · subst hα; simp
        · have hdeg : (α.degree : ℤ) ≠ (-1 : ℤ) + 1 := by
            have := mt (Finsupp.degree_eq_zero_iff α).mp hα; omega
          rw [D.property j α hdeg, AddMonoidAlgebra.coeff_smul, smul_apply, coeff_one,
            ite_eq_right hα, smul_zero]
      right_inv := fun f ↦ by
        classical
        ext j; change ((∑ i : σ, f i • pderiv i) (X j)).coeff 0 = f j
        rw [derivation_sum_apply]; simp [pderiv_X, Pi.single_apply] }

@[simp]
theorem wittNegOneBasis_repr_apply [Fintype σ] (D : wittNegOne R σ) (i : σ) :
    (wittNegOneBasis R σ).repr D i = (D.val (X i)).coeff 0 := rfl

@[simp]
theorem wittNegOneBasis_apply [Fintype σ] (i : σ) :
    wittNegOneBasis R σ i = ⟨pderiv i, pderiv_mem_wittNegOne R σ i⟩ := by
  classical
  apply (wittNegOneBasis R σ).repr.injective; ext j
  rw [Module.Basis.repr_self, wittNegOneBasis_repr_apply, pderiv_X, Pi.single_apply,
    Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Ne.symm h]

/-- The translation subalgebra `𝔤_{-1}` and the non-negative subalgebra `𝔤_{≥ 0}` are
complementary submodules of `Derivation R (MvPolynomial σ R) (MvPolynomial σ R)`. -/
theorem isCompl_wittNegOne_wittGe_zero :
    IsCompl (wittNegOne R σ : Submodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)))
      (wittGe R σ 0 : Submodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))) := by
  classical
  refine ⟨Submodule.disjoint_def.mpr fun D hneg hge ↦ ?_, codisjoint_iff_le_sup.mpr fun D _ ↦ ?_⟩
  · ext i α; simp only [zero_apply, AddMonoidAlgebra.coeff_zero]
    by_cases hα : α.degree = 0
    · exact hge i α (by omega)
    · exact hneg i α (by omega)
  · let Dneg : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
      mkDerivation R fun i ↦ C ((D (X i)).coeff 0)
    let Dge : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
      mkDerivation R fun i ↦ D (X i) - C ((D (X i)).coeff 0)
    refine Submodule.mem_sup.mpr ⟨Dneg, ?_, Dge, ?_, by ext i; simp [Dneg, Dge]⟩
    · intro i α hα
      have hα0 : α ≠ 0 := fun h ↦ by subst h; simp at hα
      rw [show Dneg (X i) = C ((D (X i)).coeff 0) from mkDerivation_X R _ i, coeff_C,
        ite_eq_right hα0]
    · intro i α hα
      have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (by omega)
      subst hα0; simp [Dge]

end SubalgebrasAndIdeals

section WittZeroAndEuler

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (σ : Type*)

/-- The degree-`0` Lie subalgebra `𝔤_0 = wittPiece R σ 0` of linear vector fields. -/
def wittZero :
    LieSubalgebra R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) where
  __ := wittPiece R σ 0
  lie_mem' {D₁ D₂} h₁ h₂ := by
    change ⁅D₁, D₂⁆ ∈ wittPiece R σ 0
    simpa only [add_zero] using lie_mem_wittPiece R σ h₁ h₂

@[simp, grind =]
theorem mem_wittZero_iff {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} :
    D ∈ wittZero R σ ↔ D ∈ wittPiece R σ 0 := Iff.rfl

theorem wittZero_toSubmodule : (wittZero R σ).toSubmodule = wittPiece R σ 0 := rfl

theorem derivationMonomial_single_mem_wittZero (i j : σ) :
    derivationMonomial R (Finsupp.single i 1) j ∈ wittZero R σ :=
  derivationMonomial_mem_wittPiece R σ (by simp) j

private lemma exists_single_one_of_degree_eq_one {σ : Type*} {α : σ →₀ ℕ} (h : α.degree = 1) :
    ∃ a : σ, Finsupp.single a 1 = α :=
  Set.mem_range.mp (by rw [Finsupp.range_single_one]; exact h)

private lemma wittGe_zero_apply_single_coeff [Fintype σ]
    {D₁ D₂ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (h₁ : D₁ ∈ wittGe R σ 0) (h₂ : D₂ ∈ wittGe R σ 0) (i j : σ) :
    (D₁ (D₂ (X j))).coeff (Finsupp.single i 1) =
      ∑ k : σ, (D₁ (X k)).coeff (Finsupp.single i 1) * (D₂ (X j)).coeff (Finsupp.single k 1) := by
  classical
  let lin : MvPolynomial σ R := ∑ k : σ, (D₂ (X j)).coeff (Finsupp.single k 1) • X k
  let rem : MvPolynomial σ R := D₂ (X j) - lin
  have hrem_deg : ∀ β : σ →₀ ℕ, (β.degree : ℤ) < 2 → rem.coeff β = 0 := by
    intro β hβ
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : β.degree ≤ 1) with h0 | h1
    · have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).mp h0
      subst hβ0
      simp only [rem, lin, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_sum,
        AddMonoidAlgebra.coeff_smul, smul_apply, coeff_zero_X, smul_zero,
        Finset.sum_const_zero, sub_zero]
      exact h₂ j 0 (by simp)
    · obtain ⟨a, rfl⟩ := exists_single_one_of_degree_eq_one h1
      simp only [rem, lin, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_sum,
        AddMonoidAlgebra.coeff_smul, smul_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have hDrem : (D₁ rem).coeff (Finsupp.single i 1) = 0 :=
    coeff_derivation_eq_zero_of_forall R σ (P := (· < 0 + 1)) (Q := (· < 2))
      ((mem_wittGe_iff R σ).mp h₁) hrem_deg fun _ _ h ↦ by simp at h; omega
  conv_lhs => rw [show D₂ (X j) = lin + rem from (add_sub_cancel _ _).symm]
  rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hDrem, add_zero]
  dsimp only [lin]; rw [map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [D₁.map_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_comm]

/-- Canonical Lie algebra homomorphism `𝔤_{≥ 0} →ₗ⁅R⁆ Matrix σ σ R` extracting the linear part
`D ↦ ((D (X j)).coeff (single i 1))_{i, j}`. -/
def wittGeZeroToMatrix [Fintype σ] [DecidableEq σ] :
    wittGe R σ 0 →ₗ⁅R⁆ Matrix σ σ R where
  toFun D := Matrix.of fun i j ↦ (D.val (X j)).coeff (Finsupp.single i 1)
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_lie' {D₁ D₂} := by
    ext i j
    simp only [LieSubalgebra.coe_bracket, Derivation.commutator_apply,
      AddMonoidAlgebra.coeff_sub, sub_apply,
      LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [wittGe_zero_apply_single_coeff R σ D₁.property D₂.property i j,
      wittGe_zero_apply_single_coeff R σ D₂.property D₁.property i j]

@[simp]
theorem wittGeZeroToMatrix_apply [Fintype σ] [DecidableEq σ] (D : wittGe R σ 0) (i j : σ) :
    wittGeZeroToMatrix R σ D i j = (D.val (X j)).coeff (Finsupp.single i 1) := rfl

/-- The canonical Lie algebra isomorphism `𝔤_0 ≃ₗ⁅R⁆ Matrix σ σ R` sending
`t_i ∂_j ↦ Matrix.single i j 1`. -/
def wittZeroLieEquivMatrix [Fintype σ] [DecidableEq σ] :
    wittZero R σ ≃ₗ⁅R⁆ Matrix σ σ R where
  toFun D := Matrix.of fun i j ↦ (D.val (X j)).coeff (Finsupp.single i 1)
  invFun A :=
    ⟨∑ i : σ, ∑ j : σ, A i j • derivationMonomial R (Finsupp.single i 1) j,
      Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (derivationMonomial_single_mem_wittZero R σ i j)⟩
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_lie' {D₁ D₂} :=
    (wittGeZeroToMatrix R σ).map_lie
      ⟨D₁.val, wittPiece_le_wittGe R σ le_rfl D₁.property⟩ ⟨D₂.val,
        wittPiece_le_wittGe R σ le_rfl D₂.property⟩
  left_inv D := by
    apply Subtype.ext; ext k α; rw [derivation_sum_apply, coeff_sum]
    simp only [derivation_sum_apply, smul_apply, derivationMonomial_X, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, AddMonoidAlgebra.coeff_smul,
      smul_apply, smul_eq_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    by_cases hα : α.degree = 1
    · obtain ⟨a, rfl⟩ := exists_single_one_of_degree_eq_one hα
      simp [Finsupp.single_left_inj one_ne_zero]
    · rw [D.property k α (by omega)]
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ ?_
      exact hα (by rw [h, Finsupp.degree_single])
  right_inv A := by
    ext i j; simp only [Matrix.of_apply]; rw [derivation_sum_apply, coeff_sum]
    simp [derivationMonomial_X, Finsupp.single_left_inj one_ne_zero]

@[simp]
theorem wittZeroLieEquivMatrix_apply [Fintype σ] [DecidableEq σ] (D : wittZero R σ) (i j : σ) :
    wittZeroLieEquivMatrix R σ D i j = (D.val (X j)).coeff (Finsupp.single i 1) := rfl

@[simp]
theorem wittZeroLieEquivMatrix_symm_apply [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R) :
    ((wittZeroLieEquivMatrix R σ).symm A :
      Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) =
      ∑ i : σ, ∑ j : σ, A i j • derivationMonomial R (Finsupp.single i 1) j := rfl

@[simp]
theorem wittZeroLieEquivMatrix_derivationMonomial [Fintype σ] [DecidableEq σ] (i j : σ) :
    wittZeroLieEquivMatrix R σ
        ⟨derivationMonomial R (Finsupp.single i 1) j,
          derivationMonomial_single_mem_wittZero R σ i j⟩ =
      Matrix.single i j (1 : R) := by
  ext a b; rw [wittZeroLieEquivMatrix_apply, derivationMonomial_X, Matrix.single_apply]
  by_cases hjb : j = b
  · subst hjb; by_cases hai : a = i
    · subst hai; simp
    · simp [hai, Ne.symm hai, Finsupp.single_left_inj one_ne_zero]
  · simp [hjb]

theorem ker_wittGeZeroToMatrix [Fintype σ] [DecidableEq σ] :
    (wittGeZeroToMatrix R σ).ker = wittGeIdeal R σ 1 := by
  ext D; rw [LieHom.mem_ker, mem_wittGeIdeal_iff, mem_wittGe_iff]
  refine ⟨fun hD j α hα ↦ ?_, fun hD ↦ Matrix.ext fun i j ↦ ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α.degree ≤ 1) with h0 | h1
    · exact D.property j α (by omega)
    · obtain ⟨a, rfl⟩ := exists_single_one_of_degree_eq_one h1
      simpa only [wittGeZeroToMatrix_apply, Matrix.zero_apply] using congr_fun (congr_fun hD a) j
  · simpa only [wittGeZeroToMatrix_apply, Matrix.zero_apply] using
      hD j (Finsupp.single i 1) (by simp)

theorem surjective_wittGeZeroToMatrix [Fintype σ] [DecidableEq σ] :
    Function.Surjective (wittGeZeroToMatrix R σ) := fun A ↦
  ⟨⟨((wittZeroLieEquivMatrix R σ).symm A).val,
      wittPiece_le_wittGe R σ le_rfl ((wittZeroLieEquivMatrix R σ).symm A).property⟩,
    Matrix.ext fun i j ↦ by
      simpa only [wittGeZeroToMatrix_apply, wittZeroLieEquivMatrix_apply] using
        congr_fun (congr_fun ((wittZeroLieEquivMatrix R σ).apply_symm_apply A) i) j⟩

/-- The canonical Lie algebra isomorphism `𝔤_{≥ 0} ⧸ 𝔤_{≥ 1} ≃ₗ⁅R⁆ Matrix σ σ R`. -/
def wittZeroQuotEquiv [Fintype σ] [DecidableEq σ] :
    (wittGe R σ 0 ⧸ wittGeIdeal R σ 1) ≃ₗ⁅R⁆ Matrix σ σ R :=
  LieEquiv.ofBijective
    (LieIdeal.liftQ (wittGeIdeal R σ 1) (wittGeZeroToMatrix R σ) (ker_wittGeZeroToMatrix R σ).ge)
    ⟨(LieIdeal.liftQ_injective_iff _ _ (ker_wittGeZeroToMatrix R σ).ge).mpr
        (ker_wittGeZeroToMatrix R σ).le,
      (LieIdeal.liftQ_surjective_iff _ _ (ker_wittGeZeroToMatrix R σ).ge).mpr
        (surjective_wittGeZeroToMatrix R σ)⟩

@[simp]
theorem wittZeroQuotEquiv_apply_mk [Fintype σ] [DecidableEq σ] (D : wittGe R σ 0) :
    wittZeroQuotEquiv R σ (LieSubmodule.Quotient.mk D) = wittGeZeroToMatrix R σ D := by
  change (LieIdeal.liftQ (wittGeIdeal R σ 1) (wittGeZeroToMatrix R σ) _)
    (LieSubmodule.Quotient.mk D) = _
  exact LieIdeal.liftQ_apply _ _ _ D

@[simp]
theorem wittZeroQuotEquiv_symm_apply [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R) :
    (wittZeroQuotEquiv R σ).symm A =
      LieSubmodule.Quotient.mk
        ⟨((wittZeroLieEquivMatrix R σ).symm A).val,
          wittPiece_le_wittGe R σ le_rfl
            ((mem_wittZero_iff R σ).mp ((wittZeroLieEquivMatrix R σ).symm A).property)⟩ := by
  apply (wittZeroQuotEquiv R σ).injective
  change wittZeroQuotEquiv R σ ((wittZeroQuotEquiv R σ).symm A) =
    wittZeroQuotEquiv R σ (LieSubmodule.Quotient.mk _)
  rw [LieEquiv.apply_symm_apply, wittZeroQuotEquiv_apply_mk]; ext i j
  simpa only [wittGeZeroToMatrix_apply, wittZeroLieEquivMatrix_apply] using
    (congr_fun (congr_fun ((wittZeroLieEquivMatrix R σ).apply_symm_apply A) i) j).symm

/-- The Euler derivation `ω = ∑ i, t_i ∂_i` on `MvPolynomial σ R` for finite `σ`. -/
def wittEuler [Fintype σ] :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ i : σ, derivationMonomial R (Finsupp.single i 1) i

theorem wittEuler_def [Fintype σ] :
    wittEuler R σ = ∑ i : σ, derivationMonomial R (Finsupp.single i 1) i := rfl

@[simp]
theorem wittEuler_X [Fintype σ] (i : σ) : wittEuler R σ (X i) = X i := by
  classical
  rw [wittEuler, derivation_sum_apply]
  simp only [derivationMonomial_X, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

@[simp]
theorem wittEuler_monomial [Fintype σ] (α : σ →₀ ℕ) (c : R) :
    wittEuler R σ (monomial α c) = (α.degree : R) • monomial α c := by
  rw [wittEuler, derivation_sum_apply]
  have hterm : ∀ i : σ, derivationMonomial R (Finsupp.single i 1) i (monomial α c) =
      α i • monomial α c := fun _ ↦ X_mul_pderiv_monomial
  simp only [hterm, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, Nat.cast_smul_eq_nsmul]

theorem wittEuler_mem_wittZero [Fintype σ] : wittEuler R σ ∈ wittZero R σ :=
  Submodule.sum_mem _ fun i _ ↦ derivationMonomial_single_mem_wittZero R σ i i

theorem wittEuler_mem_wittGe_zero [Fintype σ] : wittEuler R σ ∈ wittGe R σ 0 :=
  wittPiece_le_wittGe R σ le_rfl (wittEuler_mem_wittZero R σ)

@[simp]
theorem wittZeroLieEquivMatrix_wittEuler [Fintype σ] [DecidableEq σ] :
    wittZeroLieEquivMatrix R σ ⟨wittEuler R σ, wittEuler_mem_wittZero R σ⟩ = 1 := by
  ext i j; rw [wittZeroLieEquivMatrix_apply, wittEuler_X, coeff_X, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Finsupp.single_left_inj one_ne_zero]

@[simp]
theorem wittGeZeroToMatrix_wittEuler [Fintype σ] [DecidableEq σ] :
    wittGeZeroToMatrix R σ ⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩ = 1 := by
  ext i j
  simpa only [wittGeZeroToMatrix_apply, wittZeroLieEquivMatrix_apply] using
    congr_fun (congr_fun (wittZeroLieEquivMatrix_wittEuler R σ) i) j

/-- The Euler derivation acts on `wittPiece R σ k` by scalar multiplication by `k`. -/
theorem lie_wittEuler_of_mem_wittPiece [Fintype σ] {k : ℤ}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : D ∈ wittPiece R σ k) :
    ⁅wittEuler R σ, D⁆ = (k : R) • D := by
  ext j; rw [Derivation.commutator_apply, wittEuler_X, smul_apply]
  have heuler : wittEuler R σ (D (X j)) = ((k + 1 : ℤ) : R) • D (X j) := by
    conv_lhs => rw [(D (X j)).as_sum]
    conv_rhs => rw [(D (X j)).as_sum]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg : (α.degree : ℤ) = k + 1 := by
      by_contra hne; exact Finsupp.mem_support_iff.mp hα (hD j α hne)
    rw [wittEuler_monomial, ← hdeg, Int.cast_natCast]
  rw [heuler, Int.cast_add, Int.cast_one, add_smul, one_smul, add_sub_cancel_right]

end WittZeroAndEuler

section CharZeroStructure

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [Field R] [CharZero R] (σ : Type*)

/-- Over a field of characteristic zero with finite variable set `σ`, the polynomial Witt Lie
algebra is perfect: `[W_n(R), W_n(R)] = W_n(R)`. -/
theorem lie_top_top_eq_top_derivation [Finite σ] :
    ⁅(⊤ : LieIdeal R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))),
      (⊤ : LieIdeal R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)))⁆ = ⊤ := by
  let _ := Fintype.ofFinite σ
  rw [eq_top_iff]; intro D _; rw [derivation_eq_sum_repr R σ D]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
  have hbr :
      ⁅(pderiv p.2 : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)),
          derivationMonomial R (p.1 + Finsupp.single p.2 1) p.2⁆ =
        ((p.1 p.2 + 1 : ℕ) : R) • derivationMonomial R p.1 p.2 := by
    rw [← derivationMonomial_zero_eq_pderiv R p.2, derivationMonomial_lie]; simp
  rw [show derivationMonomial R p.1 p.2 = ((p.1 p.2 + 1 : ℕ) : R)⁻¹ •
      ⁅(pderiv p.2 : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)),
        derivationMonomial R (p.1 + Finsupp.single p.2 1) p.2⁆ by
    rw [hbr, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), one_smul]]
  exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _)
    (LieSubmodule.mem_top _))

/-- Every 1-dimensional Lie module over the polynomial Witt Lie algebra `W_n(R)` (with `R` a field
of characteristic zero and `σ` finite) is trivial. -/
theorem isTrivial_of_finrank_eq_one [Finite σ] {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) M]
    [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) M]
    (hfin : Module.finrank R M = 1) :
    LieModule.IsTrivial (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) M := by
  have _ : FiniteDimensional R M := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 1) R M := Module.finBasisOfFinrankEq R M hfin
  have hcomm : ∀ (f g : Module.End R M), ⁅f, g⁆ = 0 := fun f g ↦ by
    have hscal : ∀ h : Module.End R M, h = (b.repr (h (b 0)) 0) • LinearMap.id := fun h ↦ by
      apply b.ext; intro i; fin_cases i
      change h (b 0) = (b.repr (h (b 0)) 0) • b 0
      conv_lhs => rw [← b.sum_repr (h (b 0))]; simp
    rw [hscal f, hscal g, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hzero : ∀ D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R),
      LieModule.toEnd R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) M D = 0 := fun D ↦ by
    have hD : D ∈ Submodule.span R
        {⁅X, Y⁆ | (X : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
          (Y : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq, LieAlgebra.derivedSeries_def,
        LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
        lie_top_top_eq_top_derivation R σ]
      exact Submodule.mem_top
    induction hD using Submodule.span_induction with
    | mem _ hx => obtain ⟨_, _, rfl⟩ := hx; rw [LieHom.map_lie]; exact hcomm _ _
    | zero => exact map_zero _
    | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [map_smul, hx, smul_zero]
  exact ⟨fun D m ↦ by
    simpa only [LieModule.toEnd_apply_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (hzero D) m⟩

/-- The ideal `𝔤_{≥ 1}` is contained in the derived ideal `[𝔤_{≥ 0}, 𝔤_{≥ 0}]`. -/
theorem wittGeIdeal_one_le_derived_wittGe_zero [Finite σ] :
    wittGeIdeal R σ 1 ≤
      ⁅(⊤ : LieIdeal R (wittGe R σ 0)), (⊤ : LieIdeal R (wittGe R σ 0))⁆ := by
  let _ := Fintype.ofFinite σ
  intro D hD
  refine mem_submodule_wittGe_of_monomials R σ (r := 0) (s := 1) (by omega)
    (M := (⁅(⊤ : LieIdeal R (wittGe R σ 0)), (⊤ : LieIdeal R (wittGe R σ 0))⁆ :
      LieIdeal R (wittGe R σ 0)).toSubmodule) hD fun α i hα ↦ ?_
  let k : ℤ := (α.degree : ℤ) - 1
  let e : wittGe R σ 0 := ⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩
  let x : wittGe R σ 0 := ⟨derivationMonomial R α i, derivationMonomial_mem_wittGe R σ (by omega) i⟩
  have hbr : ⁅e, x⁆ = (k : R) • x := Subtype.ext <|
    lie_wittEuler_of_mem_wittPiece R σ
      (derivationMonomial_mem_wittPiece R σ (k := k) (by omega) i)
  change x ∈ ⁅(⊤ : LieIdeal R (wittGe R σ 0)), (⊤ : LieIdeal R (wittGe R σ 0))⁆
  rw [show x = (k : R)⁻¹ • ⁅e, x⁆ by
    rw [hbr, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr (by omega)), one_smul]]
  exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _)
    (LieSubmodule.mem_top _))

/-- An element `D ∈ 𝔤_{≥ 0}` lies in `[𝔤_{≥ 0}, 𝔤_{≥ 0}]` iff its linear part has trace zero. -/
theorem mem_derived_wittGe_zero_iff [Fintype σ] [DecidableEq σ] (D : wittGe R σ 0) :
    D ∈ ⁅(⊤ : LieIdeal R (wittGe R σ 0)), (⊤ : LieIdeal R (wittGe R σ 0))⁆ ↔
      (wittGeZeroToMatrix R σ D).trace = 0 := by
  constructor
  · intro hD
    have hspan : D ∈ Submodule.span R {⁅X, Y⁆ | (X : wittGe R σ 0) (Y : wittGe R σ 0)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq]; exact hD
    clear hD
    induction hspan using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨_, _, rfl⟩ := hx
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, Matrix.trace_sub,
        Matrix.trace_mul_comm, sub_self]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, Matrix.trace_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [map_smul, Matrix.trace_smul, hx, smul_zero]
  · intro htr
    let embed : Matrix σ σ R →ₗ⁅R⁆ wittGe R σ 0 :=
      { toFun := fun B ↦ ⟨((wittZeroLieEquivMatrix R σ).symm B).val,
            wittPiece_le_wittGe R σ le_rfl ((wittZeroLieEquivMatrix R σ).symm B).property⟩
        map_add' := fun B₁ B₂ ↦ Subtype.ext (congr_arg (fun x : wittZero R σ ↦ x.val)
          ((wittZeroLieEquivMatrix R σ).symm.map_add B₁ B₂))
        map_smul' := fun r B ↦ Subtype.ext (congr_arg (fun x : wittZero R σ ↦ x.val)
          ((wittZeroLieEquivMatrix R σ).symm.map_smul r B))
        map_lie' := fun {B₁ B₂} ↦ Subtype.ext (congr_arg (fun x : wittZero R σ ↦ x.val)
          ((wittZeroLieEquivMatrix R σ).symm.map_lie B₁ B₂)) }
    have hembed : ∀ B : Matrix σ σ R, B.trace = 0 →
        embed B ∈ ⁅(⊤ : LieIdeal R (wittGe R σ 0)), (⊤ : LieIdeal R (wittGe R σ 0))⁆ := by
      intro B hB
      have hB_span : B ∈ Submodule.span R {⁅X, Y⁆ | (X : Matrix σ σ R) (Y : Matrix σ σ R)} := by
        rw [← LieAlgebra.coe_derivedSeries_one_eq, TauCeti.derivedSeries_one_eq_slIdeal R σ]
        exact TauCeti.mem_slIdeal_iff.mpr hB
      clear hB
      induction hB_span using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨_, _, rfl⟩ := hx; rw [LieHom.map_lie]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have hrem : D - embed (wittGeZeroToMatrix R σ D) ∈ wittGeIdeal R σ 1 := by
      rw [← ker_wittGeZeroToMatrix R σ, LieHom.mem_ker, map_sub, sub_eq_zero]
      ext i j
      change (D.val (X j)).coeff (Finsupp.single i 1) =
        (((wittZeroLieEquivMatrix R σ).symm (wittGeZeroToMatrix R σ D)).val (X j)).coeff
          (Finsupp.single i 1)
      exact (congr_fun (congr_fun ((wittZeroLieEquivMatrix R σ).apply_symm_apply
        (wittGeZeroToMatrix R σ D)) i) j).symm
    simpa only [add_sub_cancel] using
      add_mem (hembed _ htr) (wittGeIdeal_one_le_derived_wittGe_zero R σ hrem)

private lemma sub_trace_smul_wittEuler_mem_derived [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (D : wittGe R σ 0) :
    D - ((Fintype.card σ : R)⁻¹ * (wittGeZeroToMatrix R σ D).trace) •
        (⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩ : wittGe R σ 0) ∈
      ⁅(⊤ : LieIdeal R (wittGe R σ 0)), (⊤ : LieIdeal R (wittGe R σ 0))⁆ := by
  have hcard : (Fintype.card σ : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_derived_wittGe_zero_iff, map_sub, map_smul, wittGeZeroToMatrix_wittEuler,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    mul_comm ((Fintype.card σ : R)⁻¹), mul_assoc, inv_mul_cancel₀ hcard, mul_one, sub_self]

/-- In `𝔤_{≥ 0}` over a characteristic-zero field, the derived ideal `[𝔤_{≥ 0}, 𝔤_{≥ 0}]` and the
line `R · ω` spanned by the Euler derivation are complementary submodules. -/
theorem isCompl_derived_wittGe_zero_span_wittEuler [Fintype σ] :
    IsCompl
      (⁅(⊤ : LieIdeal R (wittGe R σ 0)), (⊤ : LieIdeal R (wittGe R σ 0))⁆ :
        LieIdeal R (wittGe R σ 0)).toSubmodule
      (R ∙ (⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩ : wittGe R σ 0)) := by
  classical
  rcases isEmpty_or_nonempty σ with hemp | hne
  · have : Subsingleton (wittGe R σ 0) :=
      ⟨fun _ _ ↦ Subtype.ext (by ext i; exact hemp.elim i)⟩
    exact ⟨Submodule.disjoint_def.mpr fun x _ _ ↦ Subsingleton.elim x 0,
      codisjoint_iff_le_sup.mpr fun x _ ↦ by rw [Subsingleton.elim x 0]; exact zero_mem _⟩
  · have hcard : (Fintype.card σ : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let e : wittGe R σ 0 := ⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩
    refine ⟨Submodule.disjoint_def.mpr fun D hder hspan ↦ ?_,
      codisjoint_iff_le_sup.mpr fun D _ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hspan
      have htr := (mem_derived_wittGe_zero_iff R σ (r • e)).mp hder
      rw [map_smul, wittGeZeroToMatrix_wittEuler, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul, mul_eq_zero] at htr
      rcases htr with rfl | h0
      · exact zero_smul R e
      · exact absurd h0 hcard
    · let r : R := (Fintype.card σ : R)⁻¹ * (wittGeZeroToMatrix R σ D).trace
      exact Submodule.mem_sup.mpr ⟨D - r • e, sub_trace_smul_wittEuler_mem_derived R σ D, r • e,
        Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, sub_add_cancel D (r • e)⟩

/-- Every Lie character of `𝔤_{≥ 0}` vanishes on the ideal `𝔤_{≥ 1}`. -/
theorem lieCharacter_wittGe_zero_eq_zero_of_mem_wittGeIdeal_one [Finite σ]
    (χ : LieAlgebra.LieCharacter R (wittGe R σ 0)) {D : wittGe R σ 0}
    (hD : D ∈ wittGeIdeal R σ 1) : χ D = 0 :=
  LieAlgebra.lieCharacter_apply_of_mem_derived χ (wittGeIdeal_one_le_derived_wittGe_zero R σ hD)

/-- Over a characteristic-zero field with nonempty finite `σ`, every Lie character of `𝔤_{≥ 0}` is
explicitly determined by its value on the Euler derivation `wittEuler R σ`. -/
theorem lieCharacter_wittGe_zero_apply [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (χ : LieAlgebra.LieCharacter R (wittGe R σ 0)) (D : wittGe R σ 0) :
    χ D =
      ((Fintype.card σ : R)⁻¹ * (wittGeZeroToMatrix R σ D).trace) *
        χ ⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩ := by
  have h0 := LieAlgebra.lieCharacter_apply_of_mem_derived χ
    (sub_trace_smul_wittEuler_mem_derived R σ D)
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0

/-- Two Lie characters of `𝔤_{≥ 0}` that agree on `wittEuler R σ` are equal. -/
theorem lieCharacter_wittGe_zero_eq_of_apply_wittEuler [Fintype σ]
    {χ₁ χ₂ : LieAlgebra.LieCharacter R (wittGe R σ 0)}
    (h : χ₁ ⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩ =
      χ₂ ⟨wittEuler R σ, wittEuler_mem_wittGe_zero R σ⟩) : χ₁ = χ₂ := by
  classical
  ext D
  rcases isEmpty_or_nonempty σ with hemp | hne
  · rw [show D = 0 from Subtype.ext (by ext i; exact hemp.elim i), map_zero, map_zero]
  · rw [lieCharacter_wittGe_zero_apply R σ χ₁ D, lieCharacter_wittGe_zero_apply R σ χ₂ D, h]

omit [CharZero R] in
private lemma mem_derived_wittGe_one_of_eq_smul_lie {x : wittGe R σ 1}
    {u v : σ →₀ ℕ} {a b : σ} (hu : 2 ≤ u.degree) (hv : 2 ≤ v.degree) (c : R)
    (h : x.val = c • ⁅derivationMonomial R u a, derivationMonomial R v b⁆) :
    x ∈ ⁅(⊤ : LieIdeal R (wittGe R σ 1)), (⊤ : LieIdeal R (wittGe R σ 1))⁆ := by
  let U : wittGe R σ 1 := ⟨derivationMonomial R u a, derivationMonomial_mem_wittGe R σ (by omega) a⟩
  let V : wittGe R σ 1 := ⟨derivationMonomial R v b, derivationMonomial_mem_wittGe R σ (by omega) b⟩
  rw [show x = c • ⁅U, V⁆ from Subtype.ext h]
  exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _)
    (LieSubmodule.mem_top _))

private lemma derivationMonomial_mem_derived_wittGe_one_of_deg_ge_three [Fintype σ]
    (hcard : 2 ≤ Fintype.card σ) {α : σ →₀ ℕ} (hα : 3 ≤ α.degree) (i : σ) :
    (⟨derivationMonomial R α i, derivationMonomial_mem_wittGe R σ (by omega) i⟩ : wittGe R σ 1) ∈
      ⁅(⊤ : LieIdeal R (wittGe R σ 1)), (⊤ : LieIdeal R (wittGe R σ 1))⁆ := by
  classical
  by_cases hex : ∃ j : σ, j ≠ i ∧ α j ≠ 0
  · obtain ⟨j, hji, hαj⟩ := hex
    let β : σ →₀ ℕ := α - Finsupp.single j 1
    have hβadd : β + Finsupp.single j 1 = α := Finsupp.sub_add_single_one_cancel hαj
    have hβdeg : 2 ≤ β.degree := by
      have h1 : β.degree + 1 = α.degree := degree_sub_single_one_of_ne_zero hαj; omega
    by_cases hexk : ∃ k : σ, k ≠ i ∧ β k ≠ 0
    · obtain ⟨k, hki, hβk⟩ := hexk
      let u : σ →₀ ℕ := Finsupp.single j 1 + Finsupp.single k 1
      refine mem_derived_wittGe_one_of_eq_smul_lie R σ (u := u) (v := β) (a := k) (b := i)
        (by simp [u]) hβdeg (β k : R)⁻¹ ?_
      change derivationMonomial R α i = _
      have hui : u i = 0 := by
        simp [u, Finsupp.single_eq_of_ne hji.symm, Finsupp.single_eq_of_ne hki.symm]
      rw [derivationMonomial_lie, hui, Nat.cast_zero, zero_smul, sub_zero, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hβk), one_smul]
      congr 1
      rw [add_assoc, add_comm (Finsupp.single k 1) (β - Finsupp.single k 1),
        Finsupp.sub_add_single_one_cancel hβk, add_comm, hβadd]
    · push Not at hexk
      have hβ_eq : β = Finsupp.single i (β i) := by
        ext k; by_cases hki : k = i
        · subst hki; simp
        · simp [hexk k hki, Finsupp.single_eq_of_ne hki]
      have hβi : 2 ≤ β i := by
        have : β.degree = β i := by conv_lhs => rw [hβ_eq]; exact Finsupp.degree_single i (β i)
        omega
      let u : σ →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
      have hne : ((β i : R) - 1) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : β i ≠ 1)
      refine mem_derived_wittGe_one_of_eq_smul_lie R σ (u := u) (v := β) (a := i) (b := i)
        (by simp [u]) hβdeg ((β i : R) - 1)⁻¹ ?_
      change derivationMonomial R α i = _
      have hexp : u + (β - Finsupp.single i 1) = α := by
        rw [show u = Finsupp.single j 1 + Finsupp.single i 1 from add_comm _ _, add_assoc,
          add_comm (Finsupp.single i 1) (β - Finsupp.single i 1),
          Finsupp.sub_add_single_one_cancel (by omega : β i ≠ 0), add_comm, hβadd]
      rw [derivationMonomial_lie, show u i = 1 by simp [u, Finsupp.single_eq_of_ne hji.symm],
        Nat.cast_one, show u - Finsupp.single i 1 = Finsupp.single j 1 by simp [u], hβadd, hexp,
        ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · push Not at hex
    have hα_eq : α = Finsupp.single i (α i) := by
      ext k; by_cases hki : k = i
      · subst hki; simp
      · simp [hex k hki, Finsupp.single_eq_of_ne hki]
    set m : ℕ := α i
    have hm : 3 ≤ m := by
      have : α.degree = m := by conv_lhs => rw [hα_eq]; exact Finsupp.degree_single i m
      omega
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card σ) i
    let u : σ →₀ ℕ := Finsupp.single i 2
    let v : σ →₀ ℕ := Finsupp.single i (m - 2) + Finsupp.single j 1
    let γ : σ →₀ ℕ := Finsupp.single i (m - 1) + Finsupp.single j 1
    have hvdeg : 2 ≤ v.degree := by
      have : v.degree = (m - 2) + 1 := by simp only [v, map_add, Finsupp.degree_single]
      omega
    have hbr1 : ⁅derivationMonomial R u i, derivationMonomial R v j⁆ =
        ((m - 2 : ℕ) : R) • derivationMonomial R γ j := by
      rw [derivationMonomial_lie, show u j = 0 by simp [u, Finsupp.single_eq_of_ne hji],
        Nat.cast_zero, zero_smul, sub_zero,
        show v i = m - 2 by simp [v, Finsupp.single_eq_of_ne hji.symm]]
      congr 2; ext k; by_cases hki : k = i
      · subst hki; simp [u, v, γ, Finsupp.single_eq_of_ne hji.symm]; omega
      · by_cases hkj : k = j
        · subst hkj; simp [u, v, γ, Finsupp.single_eq_of_ne hki]
        · simp [u, v, γ, Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
    have hbr2 : ⁅derivationMonomial R u j, derivationMonomial R v i⁆ =
        derivationMonomial R α i - (2 : R) • derivationMonomial R γ j := by
      rw [derivationMonomial_lie, show v j = 1 by simp [v, Finsupp.single_eq_of_ne hji],
        Nat.cast_one, one_smul, show u i = 2 by simp [u], Nat.cast_ofNat]
      have hexp1 : u + (v - Finsupp.single j 1) = α := by
        rw [hα_eq]; simp only [u, v, add_tsub_cancel_right, ← Finsupp.single_add]; congr 1; omega
      have hexp2 : v + (u - Finsupp.single i 1) = γ := by
        ext k; by_cases hki : k = i
        · subst hki; simp [u, v, γ, Finsupp.single_eq_of_ne hji.symm]; omega
        · by_cases hkj : k = j
          · subst hkj; simp [u, v, γ, Finsupp.single_eq_of_ne hki]
          · simp [u, v, γ, Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
      rw [hexp1, hexp2]
    let x1 : wittGe R σ 1 :=
      ⟨⁅derivationMonomial R u j, derivationMonomial R v i⁆,
        wittGe_antitone R σ (by omega : (1 : ℤ) ≤ 1 + 1) <|
          lie_mem_wittGe R σ (derivationMonomial_mem_wittGe R σ (by simp [u]) j)
            (derivationMonomial_mem_wittGe R σ (by omega) i)⟩
    let x2 : wittGe R σ 1 :=
      ⟨((2 : R) * ((m - 2 : ℕ) : R)⁻¹) • ⁅derivationMonomial R u i, derivationMonomial R v j⁆,
        Submodule.smul_mem _ _ <| wittGe_antitone R σ (by omega : (1 : ℤ) ≤ 1 + 1) <|
          lie_mem_wittGe R σ (derivationMonomial_mem_wittGe R σ (by simp [u]) i)
            (derivationMonomial_mem_wittGe R σ (by omega) j)⟩
    have heq : (⟨derivationMonomial R α i, derivationMonomial_mem_wittGe R σ (by omega) i⟩ :
        wittGe R σ 1) = x1 + x2 := Subtype.ext <| by
      change derivationMonomial R α i =
        ⁅derivationMonomial R u j, derivationMonomial R v i⁆ +
          ((2 : R) * ((m - 2 : ℕ) : R)⁻¹) • ⁅derivationMonomial R u i, derivationMonomial R v j⁆
      rw [hbr1, hbr2, smul_smul, mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by omega))), mul_one,
        sub_add_cancel]
    rw [heq]
    exact add_mem
      (mem_derived_wittGe_one_of_eq_smul_lie R σ (by simp [u]) hvdeg 1 (one_smul R _).symm)
      (mem_derived_wittGe_one_of_eq_smul_lie R σ (by simp [u]) hvdeg _ rfl)

/-- For `2 ≤ Fintype.card σ` over a field of characteristic zero, every element of `𝔤_{≥ 2}` lies
in the derived ideal `[𝔤_{≥ 1}, 𝔤_{≥ 1}]`. -/
theorem mem_derived_wittGe_one_of_mem_wittGe_two [Fintype σ] (hcard : 2 ≤ Fintype.card σ)
    {D : wittGe R σ 1}
    (hD : (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittGe R σ 2) :
    D ∈ ⁅(⊤ : LieIdeal R (wittGe R σ 1)), (⊤ : LieIdeal R (wittGe R σ 1))⁆ :=
  mem_submodule_wittGe_of_monomials R σ (r := 1) (s := 2) (by omega)
    (M := (⁅(⊤ : LieIdeal R (wittGe R σ 1)), (⊤ : LieIdeal R (wittGe R σ 1))⁆ :
      LieIdeal R (wittGe R σ 1)).toSubmodule) hD fun α i hα ↦
    derivationMonomial_mem_derived_wittGe_one_of_deg_ge_three R σ hcard (by omega) i

/-- Subalgebra inclusion form of `mem_derived_wittGe_one_of_mem_wittGe_two`:
for `2 ≤ Fintype.card σ`, `𝔤_{≥ 2} ≤ [𝔤_{≥ 1}, 𝔤_{≥ 1}]` inside `𝔤_{≥ 1}`. -/
theorem wittGe_two_le_derived_wittGe_one [Fintype σ] (hcard : 2 ≤ Fintype.card σ) :
    (wittGe R σ 2).comap (wittGe R σ 1).incl ≤
      (⁅(⊤ : LieIdeal R (wittGe R σ 1)), (⊤ : LieIdeal R (wittGe R σ 1))⁆ :
        LieIdeal R (wittGe R σ 1)).toLieSubalgebra :=
  fun _ hD ↦ mem_derived_wittGe_one_of_mem_wittGe_two R σ hcard hD

/-- For `2 ≤ Fintype.card σ` over a field of characteristic zero, every Lie character of `𝔤_{≥ 1}`
vanishes on `𝔤_{≥ 2}`. -/
theorem lieCharacter_wittGe_one_eq_zero_of_mem_wittGe_two [Fintype σ] (hcard : 2 ≤ Fintype.card σ)
    (χ : LieAlgebra.LieCharacter R (wittGe R σ 1)) {D : wittGe R σ 1}
    (hD : (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittGe R σ 2) :
    χ D = 0 :=
  LieAlgebra.lieCharacter_apply_of_mem_derived χ
    (mem_derived_wittGe_one_of_mem_wittGe_two R σ hcard hD)

end CharZeroStructure

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Positive and negative membership witnesses on the nontrivial carrier `Fin 2`: `∂_0` is a
nonzero element of `wittPiece R (Fin 2) (-1)` outside `wittGe R (Fin 2) 0`, and `wittEuler` is a
nonzero element of `wittZero R (Fin 2)` outside `wittGe R (Fin 2) 1`. -/
theorem witt_nontrivial_witnesses :
    (pderiv (0 : Fin 2) : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R)) ∈
        wittPiece R (Fin 2) (-1) ∧
      (pderiv (0 : Fin 2) : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R)) ∉
        wittGe R (Fin 2) 0 ∧
      wittEuler R (Fin 2) ∈ wittZero R (Fin 2) ∧
      wittEuler R (Fin 2) ∉ wittGe R (Fin 2) 1 := by
  refine ⟨pderiv_mem_wittPiece_neg_one R (Fin 2) 0, ?_, wittEuler_mem_wittZero R (Fin 2), ?_⟩
  · intro h; have h0 := h 0 0 (by simp)
    simp only [pderiv_X_self, coeff_one, ↓reduceIte] at h0; exact one_ne_zero h0
  · intro h; have h1 := h 0 (Finsupp.single 0 1) (by simp)
    simp only [wittEuler_X, coeff_X, ↓reduceIte] at h1; exact one_ne_zero h1

/-- Sharpness witness for `wittGe_two_le_derived_wittGe_one`: when `σ = Fin 1`, the degree-2
derivation `t_0^3 ∂_0 ∈ 𝔤_{≥ 2}` does not lie in `[𝔤_{≥ 1}, 𝔤_{≥ 1}]` over any nontrivial ring. -/
theorem not_mem_derived_wittGe_one_finOne :
    (⟨derivationMonomial R (Finsupp.single (0 : Fin 1) 3) 0,
        derivationMonomial_mem_wittGe R (Fin 1) (by simp) 0⟩ : wittGe R (Fin 1) 1) ∉
      ⁅(⊤ : LieIdeal R (wittGe R (Fin 1) 1)), (⊤ : LieIdeal R (wittGe R (Fin 1) 1))⁆ := by
  intro hmem
  have hspan :
      (⟨derivationMonomial R (Finsupp.single (0 : Fin 1) 3) 0,
          derivationMonomial_mem_wittGe R (Fin 1) (by simp) 0⟩ : wittGe R (Fin 1) 1) ∈
        Submodule.span R {⁅X, Y⁆ | (X : wittGe R (Fin 1) 1) (Y : wittGe R (Fin 1) 1)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]; exact hmem
  have happ : ∀ (A B : wittGe R (Fin 1) 1),
      (A.val (B.val (X 0))).coeff (Finsupp.single 0 3) =
        2 * (B.val (X 0)).coeff (Finsupp.single 0 2) * (A.val (X 0)).coeff (Finsupp.single 0 2)
          := by
    intro A B
    let b := (B.val (X 0)).coeff (Finsupp.single 0 2)
    let rem : MvPolynomial (Fin 1) R := B.val (X 0) - monomial (Finsupp.single 0 2) b
    have hrem : ∀ β : Fin 1 →₀ ℕ, (β.degree : ℤ) < 3 → rem.coeff β = 0 := by
      intro β hβ
      have hβ_eq : β = Finsupp.single 0 (β 0) := Finsupp.ext fun k ↦ by fin_cases k; simp
      have hβdeg : β.degree = β 0 := by simp [Finsupp.degree_eq_sum]
      rw [hβ_eq]
      by_cases h2 : β 0 = 2
      · rw [h2]; simp [rem, b]
      · rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial,
          ite_eq_right fun h ↦ h2 (Finsupp.single_injective 0 h), sub_zero]
        exact B.property 0 (Finsupp.single 0 (β 0)) (by simp; omega)
    have hArem : (A.val rem).coeff (Finsupp.single 0 3) = 0 :=
      coeff_derivation_eq_zero_of_forall R (Fin 1) (P := (· < 1 + 1)) (Q := (· < 3))
        ((mem_wittGe_iff R (Fin 1)).mp A.property) hrem fun _ _ hac ↦ by simp at hac; omega
    have hmon : monomial (Finsupp.single (0 : Fin 1) 2) b = C b * (X 0 * X 0) := by
      rw [X, monomial_mul_monomial, C_mul_monomial]; simp [← Finsupp.single_add]
    conv_lhs =>
      rw [show B.val (X 0) = monomial (Finsupp.single 0 2) b + rem from (add_sub_cancel _ _).symm]
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hArem, add_zero, hmon, C_mul',
      A.val.map_smul, A.val.leibniz, smul_eq_mul, AddMonoidAlgebra.coeff_smul, smul_apply,
      smul_eq_mul, AddMonoidAlgebra.coeff_add, add_apply,
      show Finsupp.single (0 : Fin 1) 3 = Finsupp.single 0 1 + Finsupp.single 0 2 by
        rw [← Finsupp.single_add],
      X, coeff_monomial_mul]
    dsimp only [b]; rw [X]; ring
  have hcoeff_zero : ∀ D : wittGe R (Fin 1) 1,
      D ∈ Submodule.span R {⁅X, Y⁆ | (X : wittGe R (Fin 1) 1) (Y : wittGe R (Fin 1) 1)} →
        (D.val (X 0)).coeff (Finsupp.single 0 3) = 0 := fun _ hD ↦ by
    induction hD using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨A, B, rfl⟩ := hx
      change (⁅A.val, B.val⁆ (X 0)).coeff (Finsupp.single 0 3) = 0
      rw [Derivation.commutator_apply, AddMonoidAlgebra.coeff_sub, sub_apply,
        happ A B, happ B A]; ring
    | zero => simp
    | add x y _ _ hx hy =>
      change (x.val (X 0) + y.val (X 0)).coeff _ = 0
      rw [AddMonoidAlgebra.coeff_add, add_apply, hx, hy, add_zero]
    | smul r x _ hx =>
      change (r • x.val (X 0)).coeff _ = 0
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, hx, smul_zero]
  have h0 := hcoeff_zero _ hspan
  simp only [derivationMonomial_X_self, coeff_monomial, ↓reduceIte] at h0
  exact one_ne_zero h0

end Witnesses

end MvPolynomial
