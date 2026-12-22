module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Relative Polynomial Algebras, Higher Derivations, and the Makar–Limanov Subalgebra

This module develops relative polynomial algebras $A \simeq_R R^{[n]}$
(`Algebra.IsPolynomialAlgebra`), relative linear and split-variable polynomial extensions on
multivariate polynomial rings, polynomial comultiplication (`Algebra.polyComulAlgHom`),
Hasse–Schmidt higher derivations (`Algebra.HigherDerivation`) and their correspondence with
polynomial coactions, and the Makar–Limanov invariant subalgebra
(`Algebra.makarLimanovSubalgebra`) and triviality predicate (`Algebra.IsMakarLimanovTrivial`),
culminating in Makar–Limanov triviality of polynomial rings in arbitrarily many variables over any
commutative ring and non-triviality of $\mathbb{Q}[T] / (T^2 + 1)$ over $\mathbb{Q}$.

## Main declarations

* `Algebra.IsPolynomialAlgebra`, `Algebra.isPolynomialAlgebra_mvPolynomial`,
  `Algebra.IsPolynomialAlgebra.of_algEquiv`, `Algebra.IsPolynomialAlgebra.baseChange`,
  `Algebra.IsPolynomialAlgebra.isDomain`, `Algebra.IsPolynomialAlgebra.uniqueFactorizationMonoid`,
  `Algebra.IsPolynomialAlgebra.units_map_algebraMap_surjective`,
  `Algebra.isPolynomialAlgebra_adjoin_singleton_of_algEquiv`: relative polynomial algebras over
  commutative semirings and structural inheritance over domains and unique factorization domains.
* `MvPolynomial.isPolynomialAlgebra_adjoin_units_smul_X_add`,
  `MvPolynomial.isPolynomialAlgebra_adjoin_rename_inr_add_rename_inl`: relative polynomial
  algebra structure over unit-scaled variable shifts and split-variable sums.
* `Algebra.polyComulAlgHom`, `Algebra.HigherDerivation`, `Algebra.HigherDerivation.IsNormalized`,
  `Algebra.HigherDerivation.IsLocallyFinite`, `Algebra.HigherDerivation.IsIterative`,
  `Algebra.HigherDerivation.IsLFI`, `Algebra.HigherDerivation.ofPolyAlgHom`,
  `Algebra.HigherDerivation.expPolyHom`, `Algebra.HigherDerivation.kerSubalgebra`: polynomial
  comultiplication, Hasse–Schmidt higher derivations, coaction correspondence, and kernel
  subalgebras.
* `Algebra.makarLimanovSubalgebra`, `Algebra.IsMakarLimanovTrivial`,
  `Algebra.apply_eq_C_of_mem_makarLimanovSubalgebra`, `AlgEquiv.map_makarLimanovSubalgebra`,
  `AlgEquiv.isMakarLimanovTrivial_iff`, `Algebra.isMakarLimanovTrivial_mvPolynomial`,
  `Algebra.isMakarLimanovTrivial_of_nonempty_algEquiv_mvPolynomial`,
  `Algebra.not_isMakarLimanovTrivial_adjoinRoot_X_sq_add_one`: the Makar–Limanov subalgebra,
  automorphism covariance, polynomial ring triviality, and quadratic field obstruction.
-/

@[expose] public section

open scoped TensorProduct

section RelativePolynomialAlgebra
namespace Algebra

/-- A commutative $R$-algebra $A$ over a commutative semiring $R$ is a *polynomial algebra in $n$
variables over $R$* ($A \simeq_R R^{[n]}$) if $A \simeqₐ[R] R[X_0, \dots, X_{n-1}]$. -/
def IsPolynomialAlgebra (R : Type*) (n : ℕ) (A : Type*)
    [CommSemiring R] [CommSemiring A] [Algebra R A] : Prop :=
  Nonempty (A ≃ₐ[R] MvPolynomial (Fin n) R)

@[simp, grind =] theorem isPolynomialAlgebra_iff (R : Type*) (n : ℕ) (A : Type*)
    [CommSemiring R] [CommSemiring A] [Algebra R A] :
    IsPolynomialAlgebra R n A ↔ Nonempty (A ≃ₐ[R] MvPolynomial (Fin n) R) := Iff.rfl

/-- `MvPolynomial (Fin n) R` is a polynomial algebra in `n` variables over any commutative
semiring `R`. -/
theorem isPolynomialAlgebra_mvPolynomial (R : Type*) [CommSemiring R] (n : ℕ) :
    IsPolynomialAlgebra R n (MvPolynomial (Fin n) R) := ⟨AlgEquiv.refl⟩

/-- `Algebra.IsPolynomialAlgebra` transfers forward along any $R$-algebra isomorphism. -/
theorem IsPolynomialAlgebra.of_algEquiv {R A B : Type*} {n : ℕ}
    [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
    (h : IsPolynomialAlgebra R n A) (e : A ≃ₐ[R] B) : IsPolynomialAlgebra R n B := by
  rcases h with ⟨φ⟩; exact ⟨e.symm.trans φ⟩

/-- Base change of $A \simeq_R R^{[n]}$ along any commutative $R$-algebra $L$ gives
$L \otimes_R A \simeq_L L^{[n]}$. -/
theorem IsPolynomialAlgebra.baseChange {R A : Type*} (L : Type*) {n : ℕ}
    [CommSemiring R] [CommSemiring A] [CommSemiring L] [Algebra R A] [Algebra R L]
    (h : IsPolynomialAlgebra R n A) : IsPolynomialAlgebra L n (L ⊗[R] A) := by
  rcases h with ⟨e⟩
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e).trans
    (MvPolynomial.algebraTensorAlgEquiv R L)⟩

/-- Over an integral domain $R$, any $R$-algebra $A \simeq_R R^{[n]}$ is an integral domain. -/
theorem IsPolynomialAlgebra.isDomain {R A : Type*} {n : ℕ}
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    (h : IsPolynomialAlgebra R n A) : IsDomain A := by
  rcases h with ⟨e⟩; exact e.toMulEquiv.isDomain (MvPolynomial (Fin n) R)

/-- Over a unique factorization domain $R$, any $R$-algebra $A \simeq_R R^{[n]}$ is a unique
factorization domain. -/
theorem IsPolynomialAlgebra.uniqueFactorizationMonoid {R A : Type*} {n : ℕ}
    [CommRing R] [UniqueFactorizationMonoid R] [CommRing A] [Algebra R A]
    (h : IsPolynomialAlgebra R n A) : UniqueFactorizationMonoid A := by
  rcases h with ⟨e⟩
  exact MulEquiv.uniqueFactorizationMonoid e.symm.toMulEquiv inferInstance

/-- Over an integral domain $R$, every unit of $A \simeq_R R^{[n]}$ lies in the image of
$R^\times \to A^\times$. -/
theorem IsPolynomialAlgebra.units_map_algebraMap_surjective {R A : Type*} {n : ℕ}
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] (h : IsPolynomialAlgebra R n A) :
    Function.Surjective (Units.map (algebraMap R A : R →* A)) := by
  rcases h with ⟨e⟩
  intro u
  have hu : IsUnit (e u) := (Units.map (e : A →* MvPolynomial (Fin n) R) u).isUnit
  rcases MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu with ⟨r, hr, heq⟩
  refine ⟨hr.unit, Units.ext (e.injective ?_)⟩
  change e (algebraMap R A r) = e u
  rw [e.commutes, MvPolynomial.algebraMap_eq, heq]

/-- Pullback of relative polynomial algebra structure over a singly-generated subalgebra along an
$R$-algebra isomorphism $e \colon A \simeqₐ[R] B$: if $B \simeq_{R[e(g)]} R[e(g)]^{[d]}$, then
$A \simeq_{R[g]} R[g]^{[d]}$. -/
theorem isPolynomialAlgebra_adjoin_singleton_of_algEquiv {R A B : Type*} [CommSemiring R]
    [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B] {d : ℕ} (e : A ≃ₐ[R] B) (g : A)
    (hB : Algebra.IsPolynomialAlgebra (Algebra.adjoin R ({e g} : Set B)) d B) :
    Algebra.IsPolynomialAlgebra (Algebra.adjoin R ({g} : Set A)) d A := by
  rcases hB with ⟨φ⟩
  let SA := Algebra.adjoin R ({g} : Set A)
  let SB := Algebra.adjoin R ({e g} : Set B)
  let eSub : SA ≃ₐ[R] SB := (e.subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (by rw [AlgHom.map_adjoin, Set.image_singleton]; rfl))
  let ψR : A ≃ₐ[R] MvPolynomial (Fin d) SA :=
    (e.trans (φ.restrictScalars R)).trans (MvPolynomial.mapAlgEquiv (Fin d) eSub.symm)
  refine ⟨AlgEquiv.ofCommutes ψR.toRingEquiv fun s ↦ ?_⟩
  have hφ : φ (e s.val) = MvPolynomial.C (eSub s) :=
    (φ.commutes (eSub s)).trans (by rw [MvPolynomial.algebraMap_eq])
  change MvPolynomial.map eSub.symm.toRingHom (φ (e s.val)) = algebraMap SA _ s
  rw [hφ, MvPolynomial.map_C, MvPolynomial.algebraMap_eq]
  exact congr_arg MvPolynomial.C (eSub.symm_apply_apply s)

end Algebra

namespace AlgEquiv

/-- Invariance of `Algebra.IsPolynomialAlgebra` across $R$-algebra isomorphisms. -/
theorem isPolynomialAlgebra_iff {R A B : Type*} {n : ℕ}
    [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) : Algebra.IsPolynomialAlgebra R n A ↔ Algebra.IsPolynomialAlgebra R n B :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

end AlgEquiv
end RelativePolynomialAlgebra

section RelativePolynomialExtensions
namespace MvPolynomial

private lemma aeval_congr_of_notMem_vars {R B σ : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] {i₀ : σ} {q : MvPolynomial σ R} (hq : i₀ ∉ q.vars)
    {v₁ v₂ : σ → B} (hv : ∀ j, j ≠ i₀ → v₁ j = v₂ j) : aeval v₁ q = aeval v₂ q := by
  classical
  rw [q.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [aeval_monomial]; congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_ne : j ≠ i₀ := fun h ↦ hq ((mem_vars_iff_mem_support _).mpr ⟨m, hm, h ▸ hj⟩)
  dsimp only; rw [hv j hj_ne]

/-- Over any commutative ring $R$ and finite index type $\sigma$ with $i_0 \in \sigma$ (so
$1 \le |\sigma|$), $u \in R^\times$, and $q \in R[X_\sigma]$ not involving $X_{i_0}$, the ambient
polynomial ring $R[X_\sigma]$ is a polynomial algebra in $|\sigma| - 1$ variables over
$R[u X_{i_0} + q]$. -/
theorem isPolynomialAlgebra_adjoin_units_smul_X_add {R σ : Type*} [CommRing R] [Fintype σ]
    (i₀ : σ) (u : Rˣ) {q : MvPolynomial σ R} (hq : i₀ ∉ q.vars) :
    Algebra.IsPolynomialAlgebra
      (Algebra.adjoin R ({(u : R) • X i₀ + q} : Set (MvPolynomial σ R)))
      (Fintype.card σ - 1) (MvPolynomial σ R) := by
  classical
  let g : MvPolynomial σ R := (u : R) • X i₀ + q
  let S : Subalgebra R (MvPolynomial σ R) := Algebra.adjoin R {g}
  let gSub : S := ⟨g, Algebra.self_mem_adjoin_singleton R g⟩
  let τ := {j : σ // j ≠ i₀}
  let varτ : σ → MvPolynomial τ S := fun j ↦ if hj : j = i₀ then 0 else X ⟨j, hj⟩
  let qτ : MvPolynomial τ S := aeval varτ q
  let inv : MvPolynomial τ S →ₐ[S] MvPolynomial σ R := aeval fun k : τ ↦ X k.val
  let fwdVar : σ → MvPolynomial τ S :=
    fun j ↦ if hj : j = i₀ then (↑u⁻¹ : R) • (C gSub - qτ) else X ⟨j, hj⟩
  let fwdR : MvPolynomial σ R →ₐ[R] MvPolynomial τ S := aeval fwdVar
  have hfwd_q : fwdR q = qτ :=
    aeval_congr_of_notMem_vars hq fun j hj ↦ by simp [fwdVar, varτ, hj]
  have hfwd_g : fwdR g = C gSub := by
    change fwdR ((u : R) • X i₀ + q) = C gSub
    rw [map_add, map_smul, hfwd_q, show fwdR (X i₀) = (↑u⁻¹ : R) • (C gSub - qτ) by
      simp [fwdR, fwdVar], smul_smul, Units.mul_inv, one_smul, sub_add_cancel]
  have hinv_qτ : inv qτ = q := by
    have hcomp : (inv.restrictScalars R).comp (aeval varτ) =
        aeval (fun j : σ ↦ if j = i₀ then (0 : MvPolynomial σ R) else X j) :=
      algHom_ext fun j ↦ by by_cases hj : j = i₀ <;> simp [varτ, inv, hj]
    have hq_eval : (inv.restrictScalars R) qτ =
        aeval (fun j : σ ↦ if j = i₀ then (0 : MvPolynomial σ R) else X j) q :=
      AlgHom.congr_fun hcomp q
    have hq_rest : aeval (fun j : σ ↦ if j = i₀ then (0 : MvPolynomial σ R) else X j) q = q :=
      (aeval_congr_of_notMem_vars hq (v₂ := X) fun j hj ↦ by simp [hj]).trans (aeval_X_left_apply q)
    exact hq_eval.trans hq_rest
  have hcomm : ∀ s : S, fwdR s.val = algebraMap S (MvPolynomial τ S) s := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases Set.mem_singleton_iff.mp hy with rfl
      simpa [algebraMap_eq, gSub] using hfwd_g
    | algebraMap r =>
      rw [fwdR.commutes, IsScalarTower.algebraMap_apply R S (MvPolynomial τ S)]; rfl
    | add y₁ y₂ _ _ ih₁ ih₂ => exact (map_add fwdR y₁ y₂).trans (by rw [ih₁, ih₂, ← map_add]; rfl)
    | mul y₁ y₂ _ _ ih₁ ih₂ => exact (map_mul fwdR y₁ y₂).trans (by rw [ih₁, ih₂, ← map_mul]; rfl)
  let fwd : MvPolynomial σ R →ₐ[S] MvPolynomial τ S := { fwdR.toRingHom with commutes' := hcomm }
  have hleft : inv.comp fwd = AlgHom.id S (MvPolynomial σ R) := by
    apply AlgHom.restrictScalars_injective R
    refine algHom_ext fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      change inv (fwdR (X j)) = X j
      rw [show fwdR (X j) = (↑u⁻¹ : R) • (C gSub - qτ) by simp [fwdR, fwdVar],
        show (↑u⁻¹ : R) • (C gSub - qτ) = (algebraMap R S ↑u⁻¹) • (C gSub - qτ) by
          rw [IsScalarTower.algebraMap_smul],
        map_smul, map_sub, hinv_qτ, show inv (C gSub) = g by simp [inv, gSub],
        IsScalarTower.algebraMap_smul]
      dsimp only [g]
      rw [add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]
    · simp [fwd, fwdR, fwdVar, inv, hj]
  have hright : fwd.comp inv = AlgHom.id S (MvPolynomial τ S) :=
    algHom_ext fun ⟨j, hj⟩ ↦ by simp [fwd, fwdR, fwdVar, inv, hj]
  have hcard : Fintype.card τ = Fintype.card σ - 1 := by
    dsimp only [τ]; rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact ⟨(AlgEquiv.ofAlgHom fwd inv hright hleft).trans
    (renameEquiv S (Fintype.equivFinOfCardEq hcard))⟩

/-- Over any commutative ring $R$, finite index type $\alpha$, index type $\beta$, polynomial
$f \in R[Z_\beta]$ with $P(T) \mapsto P(f)$ injective and $R[Z_\beta] \simeq_{R[f]} R[f]^{[m]}$,
and any $q \in R[X_\alpha]$, the joint polynomial ring $R[X_\alpha, Z_\beta]$ is a polynomial
algebra in $|\alpha| + m$ variables over $R[f(Z) + q(X)]$. -/
theorem isPolynomialAlgebra_adjoin_rename_inr_add_rename_inl {R α β : Type*}
    [CommRing R] [Fintype α] {m : ℕ} {f : MvPolynomial β R} (q : MvPolynomial α R)
    (hf_inj : Function.Injective (Polynomial.aeval f : Polynomial R →ₐ[R] MvPolynomial β R))
    (hf_poly : Algebra.IsPolynomialAlgebra
      (Algebra.adjoin R ({f} : Set (MvPolynomial β R))) m (MvPolynomial β R)) :
    Algebra.IsPolynomialAlgebra
      (Algebra.adjoin R ({rename Sum.inr f + rename Sum.inl q} : Set (MvPolynomial (α ⊕ β) R)))
      (Fintype.card α + m) (MvPolynomial (α ⊕ β) R) := by
  classical
  rcases hf_poly with ⟨eβ_rel⟩
  let Sf := Algebra.adjoin R ({f} : Set (MvPolynomial β R))
  let eSf : Sf ≃ₐ[R] Polynomial R :=
    ((AlgEquiv.ofInjective (Polynomial.aeval f) hf_inj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval R f).symm)).symm
  have heSf_f : eSf ⟨f, Algebra.self_mem_adjoin_singleton R f⟩ = Polynomial.X :=
    eSf.symm.injective (by
      rw [AlgEquiv.symm_apply_apply]; exact Subtype.ext (Polynomial.aeval_X f).symm)
  let eβ : MvPolynomial β R ≃ₐ[R] MvPolynomial (Option (Fin m)) R :=
    ((eβ_rel.restrictScalars R).trans (mapAlgEquiv (Fin m) eSf)).trans
      (optionEquivRight R (Fin m)).symm
  have heβ_f : eβ f = X none := by
    let fSub : Sf := ⟨f, Algebra.self_mem_adjoin_singleton R f⟩
    have hcomm : eβ_rel f = C fSub := (eβ_rel.commutes fSub).trans (by rw [algebraMap_eq])
    change (optionEquivRight R (Fin m)).symm (map eSf.toRingHom (eβ_rel f)) = X none
    rw [hcomm, map_C, show eSf.toRingHom fSub = Polynomial.X from heSf_f]
    exact (optionEquivRight R (Fin m)).injective (by simp)
  let fwd : MvPolynomial (α ⊕ β) R →ₐ[R] MvPolynomial (α ⊕ Option (Fin m)) R :=
    aeval (Sum.elim (fun a ↦ X (Sum.inl a)) (fun b ↦ rename Sum.inr (eβ (X b))))
  let inv : MvPolynomial (α ⊕ Option (Fin m)) R →ₐ[R] MvPolynomial (α ⊕ β) R :=
    aeval (Sum.elim (fun a ↦ X (Sum.inl a)) (fun c ↦ rename Sum.inr (eβ.symm (X c))))
  have hfwd_inl : fwd.comp (rename Sum.inl) = rename Sum.inl := algHom_ext fun _ ↦ by simp [fwd]
  have hfwd_inr : fwd.comp (rename Sum.inr) = (rename Sum.inr).comp eβ.toAlgHom :=
    algHom_ext fun _ ↦ by simp [fwd]
  have hinv_inr : inv.comp (rename Sum.inr) = (rename Sum.inr).comp eβ.symm.toAlgHom :=
    algHom_ext fun _ ↦ by simp [inv]
  let eαβ : MvPolynomial (α ⊕ β) R ≃ₐ[R] MvPolynomial (α ⊕ Option (Fin m)) R :=
    AlgEquiv.ofAlgHom fwd inv
      (algHom_ext fun w ↦ by
        rcases w with a | c
        · simp [fwd, inv]
        · simpa [inv] using AlgHom.congr_fun hfwd_inr (eβ.symm (X c)))
      (algHom_ext fun w ↦ by
        rcases w with a | b
        · simp [fwd, inv]
        · simpa [fwd] using AlgHom.congr_fun hinv_inr (eβ (X b)))
  have heαβ_gen : eαβ (rename Sum.inr f + rename Sum.inl q) =
      ((1 : Rˣ) : R) • X (Sum.inr none) + rename Sum.inl q := by
    have hinr : fwd (rename Sum.inr f) = rename Sum.inr (eβ f) := AlgHom.congr_fun hfwd_inr f
    have hinl : fwd (rename Sum.inl q) = rename Sum.inl q := AlgHom.congr_fun hfwd_inl q
    change fwd (rename Sum.inr f + rename Sum.inl q) = _
    rw [map_add, hinr, hinl, heβ_f]; simp
  have hnot : (Sum.inr none : α ⊕ Option (Fin m)) ∉ (rename Sum.inl q).vars := by
    intro hmem
    rcases Finset.mem_image.mp (vars_rename _ _ hmem) with ⟨a, _, ha⟩
    exact Sum.inl_ne_inr ha
  have hcard : Fintype.card (α ⊕ Option (Fin m)) - 1 = Fintype.card α + m := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  refine Algebra.isPolynomialAlgebra_adjoin_singleton_of_algEquiv eαβ
    (rename Sum.inr f + rename Sum.inl q) ?_
  rw [heαβ_gen, ← hcard]
  exact isPolynomialAlgebra_adjoin_units_smul_X_add (Sum.inr none) (1 : Rˣ) hnot

end MvPolynomial
end RelativePolynomialExtensions

section HigherDerivations
namespace Algebra

section PolyComul
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The *polynomial comultiplication* $R$-algebra homomorphism $\Delta \colon A[T] \to (A[T])[U]$
sending $C(a) \mapsto C(C(a))$ for $a \in A$ and $T \mapsto C(T) + U$. -/
noncomputable def polyComulAlgHom : Polynomial A →ₐ[R] Polynomial (Polynomial A) :=
  (Polynomial.aeval (R := A)
    (Polynomial.C Polynomial.X + Polynomial.X : Polynomial (Polynomial A))).restrictScalars R

/-- Definitional unfolding of `Algebra.polyComulAlgHom`. -/
theorem polyComulAlgHom_def :
    polyComulAlgHom (R := R) (A := A) = (Polynomial.aeval (R := A)
      (Polynomial.C Polynomial.X + Polynomial.X : Polynomial (Polynomial A))).restrictScalars R :=
  rfl

@[simp, grind =] theorem polyComulAlgHom_C (a : A) :
    polyComulAlgHom (R := R) (Polynomial.C a) = Polynomial.C (Polynomial.C a) := by
  simp [polyComulAlgHom_def]

@[simp, grind =] theorem polyComulAlgHom_X :
    polyComulAlgHom (R := R) (A := A) Polynomial.X = Polynomial.C Polynomial.X + Polynomial.X := by
  simp [polyComulAlgHom_def]

/-- Binomial coefficient formula for the iterated coefficients of `Algebra.polyComulAlgHom`: the
coefficient of $T^i U^j$ in $\Delta(p)$ is $\binom{i+j}{i} p_{i+j}$. -/
theorem coeff_coeff_polyComulAlgHom (p : Polynomial A) (j i : ℕ) :
    ((polyComulAlgHom (R := R) p).coeff j).coeff i = (i + j).choose i • p.coeff (i + j) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyComulAlgHom_C,
      polyComulAlgHom_X, add_comm (Polynomial.C Polynomial.X) Polynomial.X,
      Commute.add_pow (Commute.all _ _), Finset.mul_sum, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((Polynomial.C (Polynomial.C a) *
          (Polynomial.X ^ k * Polynomial.C Polynomial.X ^ (m - k) *
            (m.choose k : Polynomial (Polynomial A)))).coeff j).coeff i
        = if k = j ∧ m - k = i then m.choose k • a else 0 := by
      intro k _
      have hrew : Polynomial.C (Polynomial.C a) *
          (Polynomial.X ^ k * Polynomial.C Polynomial.X ^ (m - k) *
            (m.choose k : Polynomial (Polynomial A))) =
          Polynomial.C (m.choose k • (Polynomial.C a * Polynomial.X ^ (m - k))) *
            Polynomial.X ^ k := by
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, nsmul_eq_mul, Polynomial.C_mul,
          Polynomial.C_mul]
        ring
      rw [hrew, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      by_cases hkj : k = j
      · subst hkj
        by_cases hmi : m - k = i <;>
          simp [hmi, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      · simp [hkj]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m = i + j
    · subst hm
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun hj ↦ absurd (Finset.mem_range.mpr (by omega)) hj)]
      simp [Nat.choose_symm_add, Polynomial.C_mul_X_pow_eq_monomial]
    · rw [Finset.sum_eq_zero fun k hk ↦ ?_, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (Ne.symm hm), smul_zero]
      rw [Finset.mem_range] at hk
      exact ite_eq_right fun ⟨hkj, hmk⟩ ↦ hm (by omega)

end PolyComul
/-- A *higher $R$-derivation* (Hasse–Schmidt derivation) on a commutative $R$-algebra $A$ is a
sequence $D = (D_n)_{n \in \mathbb{N}}$ of $R$-linear endomorphisms $D_n \colon A \to A$ satisfying
$D_n(1) = \delta_{n, 0}$ and $D_n(ab) = \sum_{i+j=n} D_i(a) D_j(b)$. -/
@[ext]
structure HigherDerivation (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] where
  /-- The sequence of `R`-linear endomorphisms `D_n : A →ₗ[R] A`. -/
  toFun : ℕ → (A →ₗ[R] A)
  /-- Action on the multiplicative identity: `D_n(1) = δ_{n, 0}`. -/
  map_one' : ∀ n, toFun n 1 = if n = 0 then 1 else 0
  /-- The Hasse–Schmidt Leibniz rule `D_n(ab) = ∑_{i+j=n} D_i(a) D_j(b)`. -/
  leibniz' : ∀ n a b,
    toFun n (a * b) = ∑ ij ∈ Finset.antidiagonal n, toFun ij.1 a * toFun ij.2 b

namespace HigherDerivation
section Semiring

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]
/-- Coercion of a higher derivation to its indexed family of `R`-linear endomorphisms. -/
instance instCoeFun : CoeFun (HigherDerivation R A) (fun _ ↦ ℕ → (A →ₗ[R] A)) :=
  ⟨HigherDerivation.toFun⟩

@[simp] theorem mk_apply (f : ℕ → (A →ₗ[R] A)) (h₁ hm) (n : ℕ) :
    (⟨f, h₁, hm⟩ : HigherDerivation R A) n = f n := rfl

@[ext] theorem ext_apply {D₁ D₂ : HigherDerivation R A} (h : ∀ n a, D₁ n a = D₂ n a) : D₁ = D₂ :=
  HigherDerivation.ext (funext fun n ↦ LinearMap.ext (h n))

/-- Action of a higher derivation on $1 \in A$: $D_n(1) = \delta_{n, 0}$. -/
theorem apply_one (D : HigherDerivation R A) (n : ℕ) : D n 1 = if n = 0 then 1 else 0 :=
  D.map_one' n

@[simp, grind =] theorem apply_zero_one (D : HigherDerivation R A) : D 0 1 = 1 := by
  simpa using D.apply_one 0

@[simp, grind =] theorem apply_succ_one (D : HigherDerivation R A) (n : ℕ) : D (n + 1) 1 = 0 := by
  simpa using D.apply_one (n + 1)

/-- Action of a higher derivation on scalars from $R$. -/
theorem apply_algebraMap (D : HigherDerivation R A) (n : ℕ) (r : R) :
    D n (algebraMap R A r) = if n = 0 then algebraMap R A r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D.apply_one]; split_ifs <;> simp

@[simp, grind =] theorem apply_zero_algebraMap (D : HigherDerivation R A) (r : R) :
    D 0 (algebraMap R A r) = algebraMap R A r := by simpa using D.apply_algebraMap 0 r

@[simp, grind =] theorem apply_succ_algebraMap (D : HigherDerivation R A) (n : ℕ) (r : R) :
    D (n + 1) (algebraMap R A r) = 0 := by simpa using D.apply_algebraMap (n + 1) r

@[simp, grind =] theorem apply_mul (D : HigherDerivation R A) (n : ℕ) (a b : A) :
    D n (a * b) = ∑ ij ∈ Finset.antidiagonal n, D ij.1 a * D ij.2 b := D.leibniz' n a b

/-- Multiplicativity of the degree-zero component $D_0$. -/
theorem apply_zero_mul (D : HigherDerivation R A) (a b : A) : D 0 (a * b) = D 0 a * D 0 b := by
  simp

/-- A higher derivation $D$ is *normalized* if $D_0 = \mathrm{id}_A$. -/
def IsNormalized (D : HigherDerivation R A) : Prop := D 0 = LinearMap.id

@[simp, grind =] theorem isNormalized_iff (D : HigherDerivation R A) :
    D.IsNormalized ↔ D 0 = LinearMap.id := Iff.rfl

/-- Pointwise evaluation of `D 0` for a normalized higher derivation. -/
theorem IsNormalized.apply_zero {D : HigherDerivation R A} (hN : D.IsNormalized) (a : A) :
    D 0 a = a := by rw [hN]; rfl

/-- Normalized Leibniz expansion of $D_{n+1}(ab)$ separating the $i = 0$ term $a D_{n+1}(b)$. -/
theorem IsNormalized.apply_succ_mul {D : HigherDerivation R A} (hN : D.IsNormalized)
    (n : ℕ) (a b : A) :
    D (n + 1) (a * b) =
      a * D (n + 1) b + ∑ ij ∈ Finset.antidiagonal n, D (ij.1 + 1) a * D ij.2 b := by
  rw [D.apply_mul, Finset.Nat.sum_antidiagonal_succ, hN.apply_zero]

/-- A higher derivation $D$ is *locally finite* if for every $a \in A$ there exists $N \in
\mathbb{N}$ such that $D_n(a) = 0$ for all $n \ge N$. -/
def IsLocallyFinite (D : HigherDerivation R A) : Prop := ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, D n a = 0

@[simp, grind =] theorem isLocallyFinite_iff (D : HigherDerivation R A) :
    D.IsLocallyFinite ↔ ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, D n a = 0 := Iff.rfl

/-- A higher derivation $D$ is *iterative* if $D_i(D_j(a)) = \binom{i+j}{i} D_{i+j}(a)$ for all
$i, j \in \mathbb{N}$ and $a \in A$. -/
def IsIterative (D : HigherDerivation R A) : Prop :=
  ∀ (i j : ℕ) (a : A), D i (D j a) = (i + j).choose i • D (i + j) a

@[simp, grind =] theorem isIterative_iff (D : HigherDerivation R A) :
    D.IsIterative ↔ ∀ (i j : ℕ) (a : A), D i (D j a) = (i + j).choose i • D (i + j) a := Iff.rfl

/-- A higher derivation $D$ is *locally finite iterative* (*LFI*) if it is normalized, locally
finite, and iterative. -/
def IsLFI (D : HigherDerivation R A) : Prop :=
  D.IsNormalized ∧ D.IsLocallyFinite ∧ D.IsIterative

@[simp, grind =] theorem isLFI_iff (D : HigherDerivation R A) :
    D.IsLFI ↔ D.IsNormalized ∧ D.IsLocallyFinite ∧ D.IsIterative := Iff.rfl

/-- The higher $R$-derivation $D^\Phi$ associated to an $R$-algebra homomorphism
$\Phi \colon A \to A[T]$, given by $D^\Phi_n(a) = (\Phi(a))_n$. -/
noncomputable def ofPolyAlgHom (Φ : A →ₐ[R] Polynomial A) : HigherDerivation R A where
  toFun n :=
    { toFun := fun a ↦ (Φ a).coeff n
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by simp [Algebra.smul_def, Polynomial.coeff_C_mul] }
  map_one' n := by simp [Polynomial.coeff_one]
  leibniz' n a b := by simp [Polynomial.coeff_mul]

/-- Coefficient evaluation of `Algebra.HigherDerivation.ofPolyAlgHom`:
`(ofPolyAlgHom Φ) n a = (Φ a).coeff n`. -/
@[simp, grind =] theorem ofPolyAlgHom_apply (Φ : A →ₐ[R] Polynomial A) (n : ℕ) (a : A) :
    ofPolyAlgHom Φ n a = (Φ a).coeff n := rfl

/-- `ofPolyAlgHom Φ` is normalized if and only if $\mathrm{ev}_0 \circ \Phi = \mathrm{id}_A$. -/
theorem isNormalized_ofPolyAlgHom_iff (Φ : A →ₐ[R] Polynomial A) :
    (ofPolyAlgHom Φ).IsNormalized ↔
      ((Polynomial.aeval (0 : A)).restrictScalars R).comp Φ = AlgHom.id R A := by
  rw [isNormalized_iff, LinearMap.ext_iff, AlgHom.ext_iff]
  exact forall_congr' fun a ↦ by simp [Polynomial.coeff_zero_eq_eval_zero]

/-- If $\mathrm{ev}_0 \circ \Phi = \mathrm{id}_A$, then `ofPolyAlgHom Φ` is normalized. -/
theorem isNormalized_ofPolyAlgHom (Φ : A →ₐ[R] Polynomial A)
    (h0 : ((Polynomial.aeval (0 : A)).restrictScalars R).comp Φ = AlgHom.id R A) :
    (ofPolyAlgHom Φ).IsNormalized := (isNormalized_ofPolyAlgHom_iff Φ).mpr h0

/-- Every higher derivation arising from $\Phi \colon A \to A[T]$ is locally finite. -/
theorem isLocallyFinite_ofPolyAlgHom (Φ : A →ₐ[R] Polynomial A) :
    (ofPolyAlgHom Φ).IsLocallyFinite := fun a ↦
  ⟨(Φ a).natDegree + 1, fun _ hn ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩

/-- `ofPolyAlgHom Φ` is iterative if and only if $(\mathrm{map}\,\Phi) \circ \Phi =
\Delta \circ \Phi$. -/
theorem isIterative_ofPolyAlgHom_iff (Φ : A →ₐ[R] Polynomial A) :
    (ofPolyAlgHom Φ).IsIterative ↔
      (Polynomial.mapAlgHom Φ).comp Φ = (polyComulAlgHom (R := R)).comp Φ := by
  rw [isIterative_iff]
  refine ⟨fun h ↦ AlgHom.ext fun a ↦
      AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_,
    fun h i j a ↦ ?_⟩
  · simpa [coeff_coeff_polyComulAlgHom] using h i j a
  · have hc := congr_arg (fun q : Polynomial (Polynomial A) ↦ (q.coeff j).coeff i)
      (AlgHom.congr_fun h a)
    simpa [coeff_coeff_polyComulAlgHom] using hc

/-- Coassociativity $(\mathrm{map}\,\Phi) \circ \Phi = \Delta \circ \Phi$ implies that
`ofPolyAlgHom Φ` is iterative. -/
theorem isIterative_ofPolyAlgHom (Φ : A →ₐ[R] Polynomial A)
    (hco : (Polynomial.mapAlgHom Φ).comp Φ = (polyComulAlgHom (R := R)).comp Φ) :
    (ofPolyAlgHom Φ).IsIterative := (isIterative_ofPolyAlgHom_iff Φ).mpr hco

private lemma coeff_sum_range_choose (D : HigherDerivation R A) (hLF : D.IsLocallyFinite)
    (a : A) (n : ℕ) :
    (∑ k ∈ Finset.range (Classical.choose (hLF a)), Polynomial.monomial k (D k a)).coeff n =
      D n a := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlt
  · rfl
  · exact (Classical.choose_spec (hLF a) n (Nat.not_lt.mp hlt)).symm

/-- Exponentiation of a locally finite higher $R$-derivation $D$ to the $R$-algebra homomorphism
$\Phi_D \colon A \to A[T]$ given by $\Phi_D(a) = \sum_{n \ge 0} D_n(a) T^n$. -/
noncomputable def expPolyHom (D : HigherDerivation R A) (hLF : D.IsLocallyFinite) :
    A →ₐ[R] Polynomial A where
  toFun a := ∑ k ∈ Finset.range (Classical.choose (hLF a)), Polynomial.monomial k (D k a)
  map_one' := by ext n; rw [coeff_sum_range_choose, D.apply_one, Polynomial.coeff_one]
  map_mul' a b := by
    ext n; rw [coeff_sum_range_choose, D.apply_mul, Polynomial.coeff_mul]
    simp only [coeff_sum_range_choose]
  map_zero' := by ext n; rw [coeff_sum_range_choose, map_zero, Polynomial.coeff_zero]
  map_add' a b := by
    ext n; rw [coeff_sum_range_choose, map_add, Polynomial.coeff_add, coeff_sum_range_choose,
      coeff_sum_range_choose]
  commutes' r := by
    ext n; rw [coeff_sum_range_choose, D.apply_algebraMap, Polynomial.algebraMap_apply,
      Polynomial.coeff_C]

@[simp, grind =] theorem coeff_expPolyHom (D : HigherDerivation R A) (hLF : D.IsLocallyFinite)
    (a : A) (n : ℕ) : (D.expPolyHom hLF a).coeff n = D n a := coeff_sum_range_choose D hLF a n

/-- Finite-sum representation $\Phi_D(a) = \sum_{n < N} D_n(a) T^n$ whenever $D_n(a) = 0$ for all
$n \ge N$. -/
theorem expPolyHom_apply_eq_sum (D : HigherDerivation R A) (hLF : D.IsLocallyFinite)
    {a : A} {N : ℕ} (hN : ∀ n ≥ N, D n a = 0) :
    D.expPolyHom hLF a = ∑ k ∈ Finset.range N, Polynomial.monomial k (D k a) := by
  ext n; rw [coeff_expPolyHom, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlt
  · rfl
  · exact hN n (Nat.not_lt.mp hlt)

@[simp, grind =] theorem ofPolyAlgHom_expPolyHom (D : HigherDerivation R A)
    (hLF : D.IsLocallyFinite) : ofPolyAlgHom (D.expPolyHom hLF) = D := by ext n a; simp

/-- Exponentiating `ofPolyAlgHom Φ` recovers $\Phi$ unconditionally. -/
@[simp, grind =] theorem expPolyHom_ofPolyAlgHom (Φ : A →ₐ[R] Polynomial A) :
    (ofPolyAlgHom Φ).expPolyHom (isLocallyFinite_ofPolyAlgHom Φ) = Φ := by ext a n; simp

/-- The *kernel subalgebra* $\ker(D) = \{a \in A \mid \forall n \ge 1,\, D_n(a) = 0\}$ of a
normalized higher $R$-derivation $D$ on $A$. -/
def kerSubalgebra (D : HigherDerivation R A) (hN : D.IsNormalized) : Subalgebra R A where
  carrier := {a : A | ∀ n ≥ 1, D n a = 0}
  mul_mem' {a b} ha hb n hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
    rw [hN.apply_succ_mul, hb (m + 1) (by omega), mul_zero, zero_add]
    exact Finset.sum_eq_zero fun ij _ ↦ by rw [ha (ij.1 + 1) (by omega), zero_mul]
  one_mem' n hn := by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn; exact D.apply_succ_one m
  add_mem' {a b} ha hb n hn := by rw [map_add, ha n hn, hb n hn, add_zero]
  zero_mem' n _ := map_zero _
  algebraMap_mem' r n hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn; exact D.apply_succ_algebraMap m r

@[simp, grind =] theorem mem_kerSubalgebra_iff (D : HigherDerivation R A) (hN : D.IsNormalized)
    {a : A} : a ∈ D.kerSubalgebra hN ↔ ∀ n ≥ 1, D n a = 0 := Iff.rfl

/-- For a normalized locally finite higher derivation $D$, an element $a \in A$ lies in $\ker(D)$
if and only if $\Phi_D(a) = C(a)$. -/
theorem mem_kerSubalgebra_iff_expPolyHom (D : HigherDerivation R A) (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) {a : A} :
    a ∈ D.kerSubalgebra hN ↔ D.expPolyHom hLF a = Polynomial.C a := by
  rw [mem_kerSubalgebra_iff, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  refine ⟨fun ha n ↦ ?_, fun h n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [hN.apply_zero]
    · rw [coeff_expPolyHom, ha n (Nat.one_le_iff_ne_zero.mpr hn),
        Polynomial.coeff_C_of_ne_zero hn]
  · simpa [Polynomial.coeff_C_of_ne_zero (by omega : n ≠ 0)] using h n

/-- Conjugation of a higher $R$-derivation $D$ on $A$ across an $R$-algebra isomorphism
$e \colon A \simeqₐ[R] B$, given by $(e D e^{-1})_n(b) = e(D_n(e^{-1}(b)))$. -/
def conjAlgEquiv (D : HigherDerivation R A) (e : A ≃ₐ[R] B) : HigherDerivation R B where
  toFun n := e.toLinearMap.comp ((D n).comp e.symm.toLinearMap)
  map_one' n := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_one,
      D.apply_one]
    split_ifs <;> simp
  leibniz' n b₁ b₂ := by simp [map_mul, D.apply_mul, map_sum]

/-- Pointwise evaluation of `Algebra.HigherDerivation.conjAlgEquiv`:
`(D.conjAlgEquiv e) n b = e (D n (e.symm b))`. -/
@[simp, grind =] theorem conjAlgEquiv_apply (D : HigherDerivation R A) (e : A ≃ₐ[R] B) (n : ℕ)
    (b : B) : D.conjAlgEquiv e n b = e (D n (e.symm b)) := rfl

/-- Conjugation preserves normalization of higher derivations. -/
theorem IsNormalized.conjAlgEquiv {D : HigherDerivation R A} (hN : D.IsNormalized)
    (e : A ≃ₐ[R] B) : (D.conjAlgEquiv e).IsNormalized := by ext b; simp [hN.apply_zero]

/-- Conjugation preserves local finiteness of higher derivations. -/
theorem IsLocallyFinite.conjAlgEquiv {D : HigherDerivation R A} (hLF : D.IsLocallyFinite)
    (e : A ≃ₐ[R] B) : (D.conjAlgEquiv e).IsLocallyFinite := fun b ↦ by
  obtain ⟨N, hN⟩ := hLF (e.symm b); exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

/-- Conjugation preserves iterativity of higher derivations. -/
theorem IsIterative.conjAlgEquiv {D : HigherDerivation R A} (hIt : D.IsIterative)
    (e : A ≃ₐ[R] B) : (D.conjAlgEquiv e).IsIterative := fun i j b ↦ by
  simp [hIt i j (e.symm b)]

/-- Conjugation preserves the LFI property of higher derivations. -/
theorem IsLFI.conjAlgEquiv {D : HigherDerivation R A} (h : D.IsLFI) (e : A ≃ₐ[R] B) :
    (D.conjAlgEquiv e).IsLFI := ⟨h.1.conjAlgEquiv e, h.2.1.conjAlgEquiv e, h.2.2.conjAlgEquiv e⟩

end Semiring
end HigherDerivation

section MakarLimanov

/-- The *Makar–Limanov subalgebra* $\mathrm{ML}_R(A) = \bigcap_{D \text{ LFI}} \ker(D)$ of a
commutative $R$-algebra $A$ over a commutative ring $R$. -/
def makarLimanovSubalgebra (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    Subalgebra R A := ⨅ (D : HigherDerivation R A) (h : D.IsLFI), D.kerSubalgebra h.1

/-- Definitional unfolding of `Algebra.makarLimanovSubalgebra`. -/
theorem makarLimanovSubalgebra_def (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    makarLimanovSubalgebra R A =
      ⨅ (D : HigherDerivation R A) (h : D.IsLFI), D.kerSubalgebra h.1 := rfl

@[simp, grind =] theorem mem_makarLimanovSubalgebra_iff {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {a : A} :
    a ∈ makarLimanovSubalgebra R A ↔
      ∀ (D : HigherDerivation R A), D.IsLFI → ∀ n ≥ 1, D n a = 0 := by
  simp [makarLimanovSubalgebra_def]

/-- Any polynomial coaction $\Phi \colon A \to A[T]$ satisfying $\mathrm{ev}_0 \circ \Phi =
\mathrm{id}_A$ and $(\mathrm{map}\,\Phi) \circ \Phi = \Delta \circ \Phi$ acts trivially ($\Phi(a) =
C(a)$) on every element $a \in \mathrm{ML}_R(A)$. -/
theorem apply_eq_C_of_mem_makarLimanovSubalgebra {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (Φ : A →ₐ[R] Polynomial A)
    (h0 : ((Polynomial.aeval (0 : A)).restrictScalars R).comp Φ = AlgHom.id R A)
    (hco : (Polynomial.mapAlgHom Φ).comp Φ = (polyComulAlgHom (R := R)).comp Φ)
    {a : A} (ha : a ∈ makarLimanovSubalgebra R A) : Φ a = Polynomial.C a := by
  let D := HigherDerivation.ofPolyAlgHom Φ
  have hN : D.IsNormalized := HigherDerivation.isNormalized_ofPolyAlgHom Φ h0
  have hLF : D.IsLocallyFinite := HigherDerivation.isLocallyFinite_ofPolyAlgHom Φ
  have hLFI : D.IsLFI := ⟨hN, hLF, HigherDerivation.isIterative_ofPolyAlgHom Φ hco⟩
  have hker : a ∈ D.kerSubalgebra hN :=
    (iInf₂_le D hLFI : makarLimanovSubalgebra R A ≤ D.kerSubalgebra hN) ha
  rwa [D.mem_kerSubalgebra_iff_expPolyHom hN hLF, HigherDerivation.expPolyHom_ofPolyAlgHom]
    at hker

/-- A commutative $R$-algebra $A$ over a commutative ring $R$ is *Makar–Limanov trivial over $R$*
if $\mathrm{ML}_R(A) = \bot$ (the image of $R \to A$). -/
def IsMakarLimanovTrivial (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] : Prop :=
  Algebra.makarLimanovSubalgebra R A = ⊥

@[simp, grind =] theorem isMakarLimanovTrivial_iff (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] : IsMakarLimanovTrivial R A ↔ makarLimanovSubalgebra R A = ⊥ := Iff.rfl

end MakarLimanov
end Algebra

namespace AlgEquiv

/-- Covariance of `Algebra.makarLimanovSubalgebra` under $R$-algebra isomorphisms:
$e(\mathrm{ML}_R(A)) = \mathrm{ML}_R(B)$. -/
theorem map_makarLimanovSubalgebra {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    (Algebra.makarLimanovSubalgebra R A).map (e : A →ₐ[R] B) =
      Algebra.makarLimanovSubalgebra R B := by
  ext b
  rw [Subalgebra.mem_map, Algebra.mem_makarLimanovSubalgebra_iff]
  refine ⟨?_, fun hb ↦ ⟨e.symm b, Algebra.mem_makarLimanovSubalgebra_iff.mpr fun D hD n hn ↦ ?_,
    e.apply_symm_apply b⟩⟩
  · rintro ⟨a, ha, rfl⟩ D' hD' n hn
    have h0 := Algebra.mem_makarLimanovSubalgebra_iff.mp ha
      (D'.conjAlgEquiv e.symm) (hD'.conjAlgEquiv e.symm) n hn
    simpa using congr_arg e h0
  · have h0 := hb (D.conjAlgEquiv e) (hD.conjAlgEquiv e) n hn
    exact e.injective (by simpa using h0)

/-- Isomorphism invariance of `Algebra.IsMakarLimanovTrivial`. -/
theorem isMakarLimanovTrivial_iff {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsMakarLimanovTrivial R A ↔ Algebra.IsMakarLimanovTrivial R B := by
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · rw [Algebra.isMakarLimanovTrivial_iff] at hA ⊢
    rw [← e.map_makarLimanovSubalgebra, hA, Algebra.map_bot]
  · rw [Algebra.isMakarLimanovTrivial_iff] at hB ⊢
    rw [← e.symm.map_makarLimanovSubalgebra, hB, Algebra.map_bot]

end AlgEquiv

namespace Algebra

private lemma coeff_killVar_eq_zero {R σ : Type*} [CommRing R] [DecidableEq σ]
    (i : σ) (p : MvPolynomial σ R) {d : σ →₀ ℕ} (hdi : d i ≠ 0) :
    (MvPolynomial.aeval (fun j : σ ↦ if j = i then (0 : MvPolynomial σ R) else MvPolynomial.X j)
      p).coeff d = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial m c =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hmi : m i = 0
    · have hprod : (m.prod fun j k ↦
          (if j = i then (0 : MvPolynomial σ R) else MvPolynomial.X j) ^ k) =
          (m.prod fun j k ↦ MvPolynomial.X j ^ k) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hji : j ≠ i := fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hmi)
          simp [hji]
      rw [hprod, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
      split_ifs with hmd
      · exact absurd (hmd ▸ hmi) hdi
      · rfl
    · have him : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
      have hzero : (m.prod fun j k ↦
          (if j = i then (0 : MvPolynomial σ R) else MvPolynomial.X j) ^ k) = 0 :=
        Finset.prod_eq_zero him (by simp [zero_pow hmi])
      rw [hzero, mul_zero]; simp

/-- Over any commutative ring $R$ and arbitrary index type $\sigma$, `MvPolynomial σ R` is
Makar–Limanov trivial over $R$. -/
theorem isMakarLimanovTrivial_mvPolynomial (R σ : Type*) [CommRing R] :
    Algebra.IsMakarLimanovTrivial R (MvPolynomial σ R) := by
  classical
  rw [isMakarLimanovTrivial_iff, eq_bot_iff]
  intro f hf
  have hkill : ∀ i : σ,
      MvPolynomial.aeval (fun j : σ ↦ if j = i then (0 : MvPolynomial σ R) else MvPolynomial.X j)
        f = f := by
    intro i
    let Φ : MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
      MvPolynomial.aeval fun j : σ ↦
        if j = i then Polynomial.C (MvPolynomial.X i) + Polynomial.X
        else Polynomial.C (MvPolynomial.X j)
    have h0 : ((Polynomial.aeval (0 : MvPolynomial σ R)).restrictScalars R).comp Φ =
        AlgHom.id R (MvPolynomial σ R) :=
      MvPolynomial.algHom_ext fun j ↦ by by_cases hji : j = i <;> simp [Φ, hji]
    have hco : (Polynomial.mapAlgHom Φ).comp Φ = (polyComulAlgHom (R := R)).comp Φ :=
      MvPolynomial.algHom_ext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [Φ, add_assoc]
        · simp [Φ, hji]
    have hΦf : Φ f = Polynomial.C f := apply_eq_C_of_mem_makarLimanovSubalgebra Φ h0 hco hf
    let evNeg : Polynomial (MvPolynomial σ R) →ₐ[R] MvPolynomial σ R :=
      (Polynomial.aeval (-MvPolynomial.X i : MvPolynomial σ R)).restrictScalars R
    have hcomp : evNeg.comp Φ = MvPolynomial.aeval (fun j : σ ↦
        if j = i then (0 : MvPolynomial σ R) else MvPolynomial.X j) :=
      MvPolynomial.algHom_ext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [evNeg, Φ]
        · simp [evNeg, Φ, hji]
    simpa [evNeg] using (AlgHom.congr_fun hcomp f).symm.trans (congr_arg evNeg hΦf)
  have hf_C : f = MvPolynomial.C (f.coeff 0) := by
    ext d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · obtain ⟨i, hdi⟩ := Finsupp.ne_iff.mp hd
      rw [← hkill i, coeff_killVar_eq_zero i f hdi, MvPolynomial.coeff_C, ite_eq_right hd]
  rw [hf_C, ← MvPolynomial.algebraMap_eq]
  exact Subalgebra.algebraMap_mem ⊥ (f.coeff 0)

/-- Any commutative $R$-algebra $A$ isomorphic to `MvPolynomial σ R` over a commutative ring $R$
is Makar–Limanov trivial over $R$. -/
theorem isMakarLimanovTrivial_of_nonempty_algEquiv_mvPolynomial {R σ A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (h : Nonempty (A ≃ₐ[R] MvPolynomial σ R)) :
    Algebra.IsMakarLimanovTrivial R A := by
  rcases h with ⟨e⟩
  exact e.isMakarLimanovTrivial_iff.mpr (isMakarLimanovTrivial_mvPolynomial R σ)

/-- Every relative polynomial algebra $A \simeq_R R^{[n]}$ over a commutative ring $R$ is
Makar–Limanov trivial over $R$. -/
theorem IsPolynomialAlgebra.isMakarLimanovTrivial {R A : Type*} {n : ℕ}
    [CommRing R] [CommRing A] [Algebra R A] (h : IsPolynomialAlgebra R n A) :
    IsMakarLimanovTrivial R A := isMakarLimanovTrivial_of_nonempty_algEquiv_mvPolynomial h

end Algebra
end HigherDerivations

section Witnesses
namespace Algebra

private lemma irreducible_X_sq_add_one_rat :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
  have hmonic : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).Monic := by monicity!
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun g h hgh ↦ ?_⟩
  by_contra! hnu; rcases hnu with ⟨hgu, hhu⟩
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hmonic.ne_zero)
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hmonic.ne_zero)
  have hdeg_pos : ∀ {q : Polynomial ℚ}, q ≠ 0 → ¬ IsUnit q → 1 ≤ q.natDegree := fun {q} hne hnu ↦ by
    by_contra hlt
    exact hnu (Polynomial.isUnit_iff.mpr ⟨q.coeff 0,
      isUnit_iff_ne_zero.mpr fun hc0 ↦ hne
        ((Polynomial.eq_C_of_natDegree_eq_zero (by omega)).trans (by simp [hc0])),
      (Polynomial.eq_C_of_natDegree_eq_zero (by omega)).symm⟩)
  have hg_deg := hdeg_pos hg_ne hgu
  have hh_deg := hdeg_pos hh_ne hhu
  have hsum : g.natDegree + h.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hdeg]
  have hg1 : g.natDegree = 1 := by omega
  have hg_eq : g = Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hg1.le
  have hc1 : g.coeff 1 ≠ 0 := by
    rw [← hg1, ← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let r : ℚ := -g.coeff 0 / g.coeff 1
  have hgr : g.eval r = 0 := by conv_lhs => rw [hg_eq]; simp [r, mul_div_cancel₀ _ hc1]
  have hev := congr_arg (Polynomial.eval r) hgh
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, hgr, zero_mul] at hev
  nlinarith

/-- The quadratic field extension $\mathbb{Q}[T] / (T^2 + 1)$ (`AdjoinRoot (X^2 + 1)`) is *not*
Makar–Limanov trivial over $\mathbb{Q}$. -/
theorem not_isMakarLimanovTrivial_adjoinRoot_X_sq_add_one :
    ¬ IsMakarLimanovTrivial ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 + 1
  let _ : Fact (Irreducible p) := ⟨irreducible_X_sq_add_one_rat⟩
  intro hML
  let α : AdjoinRoot p := AdjoinRoot.root p
  have hα_sq : α ^ 2 = -1 := by
    have h0 : α ^ 2 + 1 = 0 := by simpa [p] using AdjoinRoot.eval₂_root p
    linear_combination h0
  have hα_mem : α ∈ makarLimanovSubalgebra ℚ (AdjoinRoot p) := by
    refine mem_makarLimanovSubalgebra_iff.mpr fun D hD ↦ ?_
    rw [← D.mem_kerSubalgebra_iff hD.1, D.mem_kerSubalgebra_iff_expPolyHom hD.1 hD.2.1]
    let Φ := D.expPolyHom hD.2.1
    have hΦ_sq : Φ α * Φ α = Polynomial.C (-1 : AdjoinRoot p) := by
      rw [← sq, ← map_pow, hα_sq, map_neg, map_one]; simp
    have hΦ_ne : Φ α ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, eq_comm] at hΦ_sq
      exact one_ne_zero (neg_eq_zero.mp (Polynomial.C_injective (hΦ_sq.trans Polynomial.C_0.symm)))
    have hdeg0 : (Φ α).natDegree = 0 := by
      have hd := congr_arg Polynomial.natDegree hΦ_sq
      rw [Polynomial.natDegree_mul hΦ_ne hΦ_ne, Polynomial.natDegree_C] at hd; omega
    exact (Polynomial.eq_C_of_natDegree_eq_zero hdeg0).trans
      (congr_arg Polynomial.C (by simpa [Φ] using hD.1.apply_zero α))
  rw [(isMakarLimanovTrivial_iff ℚ (AdjoinRoot p)).mp hML, Algebra.mem_bot] at hα_mem
  rcases hα_mem with ⟨q, hq⟩
  have hq0 : algebraMap ℚ (AdjoinRoot p) (q ^ 2 + 1) = 0 := by
    rw [map_add, map_pow, map_one, hq, hα_sq, neg_add_cancel]
  have hq_rat : q ^ 2 + 1 = 0 :=
    (RingHom.injective (algebraMap ℚ (AdjoinRoot p))) (hq0.trans (map_zero _).symm)
  nlinarith

/-- For every $n \in \mathbb{N}$, $\mathbb{Q}[T] / (T^2 + 1)$ is not isomorphic as a
$\mathbb{Q}$-algebra to $\mathbb{Q}^{[n]}$. -/
theorem not_isPolynomialAlgebra_adjoinRoot_X_sq_add_one (n : ℕ) :
    ¬ IsPolynomialAlgebra ℚ n (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
  fun h ↦ not_isMakarLimanovTrivial_adjoinRoot_X_sq_add_one h.isMakarLimanovTrivial

/-- Non-degenerate positive witness for `Algebra.IsPolynomialAlgebra`. -/
theorem exists_nontrivial_isPolynomialAlgebra :
    ∃ (R A : Type) (_ : CommRing R) (_ : CommRing A) (_ : Nontrivial R) (_ : Nontrivial A)
      (_ : Algebra R A), IsPolynomialAlgebra R 1 A :=
  ⟨ℚ, MvPolynomial (Fin 1) ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isPolynomialAlgebra_mvPolynomial ℚ 1⟩

/-- Non-degenerate negative witness for `Algebra.IsPolynomialAlgebra`. -/
theorem exists_nontrivial_not_isPolynomialAlgebra :
    ∃ (R A : Type) (_ : CommRing R) (_ : CommRing A) (_ : Nontrivial R) (_ : Nontrivial A)
      (_ : Algebra R A), ∀ n : ℕ, ¬ IsPolynomialAlgebra R n A := by
  let _ : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
    ⟨irreducible_X_sq_add_one_rat⟩
  exact ⟨ℚ, AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, not_isPolynomialAlgebra_adjoinRoot_X_sq_add_one⟩

/-- Non-degenerate positive witness for `Algebra.IsMakarLimanovTrivial`. -/
theorem exists_nontrivial_isMakarLimanovTrivial :
    ∃ (R A : Type) (_ : CommRing R) (_ : CommRing A) (_ : Nontrivial R) (_ : Nontrivial A)
      (_ : Algebra R A), IsMakarLimanovTrivial R A :=
  ⟨ℚ, MvPolynomial (Fin 1) ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isMakarLimanovTrivial_mvPolynomial ℚ (Fin 1)⟩

/-- Non-degenerate negative witness for `Algebra.IsMakarLimanovTrivial`. -/
theorem exists_nontrivial_not_isMakarLimanovTrivial :
    ∃ (R A : Type) (_ : CommRing R) (_ : CommRing A) (_ : Nontrivial R) (_ : Nontrivial A)
      (_ : Algebra R A), ¬ IsMakarLimanovTrivial R A := by
  let _ : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
    ⟨irreducible_X_sq_add_one_rat⟩
  exact ⟨ℚ, AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, not_isMakarLimanovTrivial_adjoinRoot_X_sq_add_one⟩

/-- Non-degenerate positive witness for `Algebra.HigherDerivation.IsLFI`. -/
theorem HigherDerivation.exists_nontrivial_isLFI :
    ∃ (R A : Type) (_ : CommRing R) (_ : CommRing A) (_ : Nontrivial R) (_ : Nontrivial A)
      (_ : Algebra R A) (D : HigherDerivation R A), D.IsLFI ∧ D 1 ≠ 0 := by
  let Φ : Polynomial ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) := polyComulAlgHom (R := ℚ) (A := ℚ)
  let D : HigherDerivation ℚ (Polynomial ℚ) := HigherDerivation.ofPolyAlgHom Φ
  refine ⟨ℚ, Polynomial ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, D, ⟨?_, HigherDerivation.isLocallyFinite_ofPolyAlgHom Φ, ?_⟩, ?_⟩
  · refine HigherDerivation.isNormalized_ofPolyAlgHom Φ (Polynomial.algHom_ext ?_); simp [Φ]
  · refine HigherDerivation.isIterative_ofPolyAlgHom Φ (Polynomial.algHom_ext ?_)
    simp [Φ, add_assoc]
  · intro h0
    have hX : D 1 Polynomial.X = 0 := by rw [h0]; rfl
    have hX1 : D 1 Polynomial.X = 1 := by simp [D, Φ]
    exact one_ne_zero (hX1.symm.trans hX)

/-- Non-degenerate negative witness for `Algebra.HigherDerivation.IsLFI`. -/
theorem HigherDerivation.exists_nontrivial_not_isLFI :
    ∃ (R A : Type) (_ : CommRing R) (_ : CommRing A) (_ : Nontrivial R) (_ : Nontrivial A)
      (_ : Algebra R A) (D : HigherDerivation R A), D.IsNormalized ∧ D.IsLocallyFinite ∧
        ¬ D.IsLFI := by
  let Φ : Polynomial ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
    (Polynomial.aeval (Polynomial.C Polynomial.X + Polynomial.X ^ 2 :
      Polynomial (Polynomial ℚ))).restrictScalars ℚ
  let D : HigherDerivation ℚ (Polynomial ℚ) := HigherDerivation.ofPolyAlgHom Φ
  have hN : D.IsNormalized := by
    refine HigherDerivation.isNormalized_ofPolyAlgHom Φ (Polynomial.algHom_ext ?_); simp [Φ]
  refine ⟨ℚ, Polynomial ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, D, hN, HigherDerivation.isLocallyFinite_ofPolyAlgHom Φ, fun hLFI ↦ ?_⟩
  have hIt := hLFI.2.2 1 1 Polynomial.X
  have h1 : D 1 Polynomial.X = 0 := by simp [D, Φ]
  have h2 : D 2 Polynomial.X = 1 := by simp [D, Φ]
  rw [h1, map_zero, h2] at hIt
  norm_num at hIt

end Algebra
end Witnesses
