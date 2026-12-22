module

public import PaperLib.RingTheory.AdicCompletion.Dimension
public import PaperLib.RingTheory.BigCohenMacaulay.DirectSummand
public import PaperLib.RingTheory.BigCohenMacaulay.Monomial
public import PaperLib.RingTheory.Flat.Splinter
public import PaperLib.RingTheory.MatlisDuality.CompleteEquivalence
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.MatlisDuality.Endomorphism
public import TauCeti.RingTheory.MatlisDuality.FiniteLength

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Local, Complete, Monomial, and Equal-Characteristic Reductions for Direct Summand

This module establishes the (under standard Lean axioms) algebraic reductions for André's Direct
Summand Theorem:

1. **Universe reduction** (`Algebra.IsLinearlySplit.of_same_univ_finite`): any module-finite
   `R`-algebra `S : Type v` is `R`-algebra isomorphic to a quotient of a finite-variable
   polynomial ring over `R`, reducing splitting across arbitrary universes to `S : Type u`.
2. **Flat base-change of the splitting ideal** (`Algebra.splittingIdeal`,
   `Algebra.splittingIdeal_baseChange`): for any finitely presented `R`-module algebra `S` and
   any flat `R`-algebra `A`, the evaluation-at-`1` ideal `I_split(R, S)` commutes with base
   change to `A`. This simultaneously yields maximal-ideal localization descent and faithfully
   flat descent (in particular along `𝔪`-adic completion).
3. **Domain quotient reduction** (`IsDomain.exists_prime_comap_bot_of_injective`): passing to a
   quotient `S ⧸ Q` by a prime lying over `(0) ⊆ R`.
4. **Hochster's Monomial Equivalence** (`IsRegularLocalRing.isLinearlySplit_of_notMem_pow_succ`):
   over a complete regular local ring `(R, 𝔪)` with regular system of parameters `x`, any
   `R`-algebra `S` avoiding `(x.prod)^t ∈ (x_1^{t+1}, ..., x_d^{t+1}) S` for all `t` is linearly
   split, proved via Matlis duality (`TauCeti.IsInjectiveEnvelope.completeEndLinearEquivSelf`) and
   Gorenstein Artinian socle identification on `R ⧸ I_t`.
5. **Equal characteristic `p` Direct Summand** (`IsRegularLocalRing.isLinearlySplit_of_charP`):
   Frobenius + colon capture + Krull intersection theorem.
6. **Master reduction to complete mixed-characteristic regular local domains**
   (`IsRegularRing.isLinearlySplit_of_complete_mixedChar`).
-/

@[expose] public section

universe u v w

open scoped TensorProduct Pointwise
open IsLocalRing

namespace DirectSummand

/-! ### Section 1: Universe Reduction for Module-Finite Algebras -/

section UniverseReduction

/-- Any module-finite commutative `R`-algebra `S` in universe `v` is `R`-algebra isomorphic to
a commutative `R`-algebra in the same universe `u` as `R`. -/
theorem exists_algEquiv_same_univ {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra R S'), Nonempty (S ≃ₐ[R] S') := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let f : MvPolynomial (Fin n) R →ₐ[R] S := MvPolynomial.aeval (fun i ↦ (e i : S))
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ Submodule.span R (s : Set S) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      refine ⟨MvPolynomial.X (e.symm ⟨x, hx⟩), ?_⟩
      simp [f]
    · exact ⟨0, map_zero f⟩
    · rintro _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p + q, map_add f p q⟩
    · rintro r _ _ ⟨p, rfl⟩
      exact ⟨MvPolynomial.C r * p, by simp [f, Algebra.smul_def]⟩
  exact ⟨MvPolynomial (Fin n) R ⧸ RingHom.ker f.toRingHom, inferInstance, inferInstance,
    ⟨(Ideal.quotientKerAlgEquivOfSurjective hsurj).symm⟩⟩

/-- To prove `Algebra.IsLinearlySplit R S` for all module-finite `S` in any universe `v`, it
suffices to prove it for `S` in the same universe `u` as `R`. -/
theorem isLinearlySplit_of_same_univ {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] (hinj : Function.Injective (algebraMap R S))
    (h : ∀ (S' : Type u) [CommRing S'] [Algebra R S'] [Module.Finite R S'],
      Function.Injective (algebraMap R S') → Algebra.IsLinearlySplit R S') :
    Algebra.IsLinearlySplit R S := by
  obtain ⟨S', _, _, ⟨e⟩⟩ := exists_algEquiv_same_univ (R := R) (S := S)
  have : Module.Finite R S' := Module.Finite.equiv e.toLinearEquiv
  have hinj' : Function.Injective (algebraMap R S') := by
    intro a b hab
    apply hinj
    apply e.injective
    simpa [AlgEquiv.commutes] using hab
  exact (AlgEquiv.isLinearlySplit_iff e).mpr (h S' hinj')

end UniverseReduction

/-! ### Section 2: Splitting Ideal and Flat / Local / Faithfully Flat Descent -/

section SplittingIdeal

/-- The ideal of `R` consisting of all values `φ 1` for `R`-linear maps `φ : S →ₗ[R] R`. -/
def splittingIdeal (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] :
    Ideal R :=
  LinearMap.range (LinearMap.applyₗ (R := R) (M := S) (M₂ := R) (1 : S))

theorem mem_splittingIdeal_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {r : R} : r ∈ splittingIdeal R S ↔ ∃ φ : S →ₗ[R] R, φ 1 = r :=
  Iff.rfl

theorem isLinearlySplit_iff_splittingIdeal_eq_top (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] :
    Algebra.IsLinearlySplit R S ↔ splittingIdeal R S = ⊤ := by
  rw [Algebra.isLinearlySplit_iff_exists_apply_one_eq_one, Ideal.eq_top_iff_one,
    mem_splittingIdeal_iff]

/-- Canonical `A`-linear comparison map
`A ⊗[R] (M →ₗ[R] R) →ₗ[A] (A ⊗[R] M →ₗ[A] A)`. -/
noncomputable def baseChangeHomMap (R : Type u) (A : Type w) (M : Type v)
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] :
    A ⊗[R] (M →ₗ[R] R) →ₗ[A] (A ⊗[R] M →ₗ[A] A) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun φ ↦
            a • (TensorProduct.AlgebraTensorModule.lift
              { toFun := fun b ↦
                  { toFun := fun m ↦ b * algebraMap R A (φ m)
                    map_add' := fun m₁ m₂ ↦ by simp [mul_add]
                    map_smul' := fun r m ↦ by
                      simp [Algebra.smul_def]
                      ring }
                map_add' := fun b₁ b₂ ↦ by ext m; simp [add_mul]
                map_smul' := fun r b ↦ by
                  ext m
                  simp
                  ring } : A ⊗[R] M →ₗ[A] A)
          map_add' := fun φ₁ φ₂ ↦ by
            ext m
            simp [mul_add]
          map_smul' := fun r φ ↦ by
            ext m
            simp [Algebra.smul_def]
            ring }
      map_add' := fun a₁ a₂ ↦ by
        ext φ m
        simp [add_smul]
      map_smul' := fun a₁ a₂ ↦ by
        ext φ m
        simp [mul_smul] }

@[simp]
theorem baseChangeHomMap_tmul_tmul {R : Type u} {A : Type w} {M : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    (a b : A) (φ : M →ₗ[R] R) (m : M) :
    baseChangeHomMap R A M (a ⊗ₜ[R] φ) (b ⊗ₜ[R] m) = a * (b * algebraMap R A (φ m)) := by
  simp [baseChangeHomMap]

/-- Naturality of `baseChangeHomMap` in the module `M`. -/
theorem baseChangeHomMap_natural {R : Type u} {A : Type w} {M N : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : A ⊗[R] (N →ₗ[R] R)) :
    baseChangeHomMap R A M (LinearMap.lTensor A (LinearMap.lcomp R R f) x) =
      LinearMap.lcomp A A (LinearMap.baseChange A f) (baseChangeHomMap R A N x) := by
  refine TensorProduct.inductionOn x (fun a φ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ by simp [hx₁, hx₂])
  refine TensorProduct.AlgebraTensorModule.ext fun b m ↦ ?_
  simp

/-- For a finite free module `Fin n → R`, `baseChangeHomMap` is bijective. -/
theorem baseChangeHomMap_bijective_fin (R : Type u) (A : Type w) (n : ℕ)
    [CommRing R] [CommRing A] [Algebra R A] :
    Function.Bijective (baseChangeHomMap R A (Fin n → R)) := by
  classical
  let inv : (A ⊗[R] (Fin n → R) →ₗ[A] A) →ₗ[A] A ⊗[R] ((Fin n → R) →ₗ[R] R) :=
    { toFun := fun ψ ↦ ∑ i : Fin n, ψ (1 ⊗ₜ[R] Pi.single i 1) ⊗ₜ[R] LinearMap.proj i
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a ψ ↦ by
        simp [TensorProduct.smul_tmul', Finset.smul_sum] }
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro x
    refine TensorProduct.inductionOn x ?_ (fun x y hx hy ↦ by simp [hx, hy])
    intro a φ
    have hφ : φ = ∑ i : Fin n, φ (Pi.single i 1) • LinearMap.proj (R := R) i := by
      refine LinearMap.ext fun w ↦ ?_
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : R) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, mul_comm]
    calc inv (baseChangeHomMap R A (Fin n → R) (a ⊗ₜ[R] φ))
        = ∑ i : Fin n, (a * algebraMap R A (φ (Pi.single i 1))) ⊗ₜ[R] LinearMap.proj i := by
          simp [inv]
      _ = ∑ i : Fin n, a ⊗ₜ[R] (φ (Pi.single i 1) • LinearMap.proj i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            Algebra.smul_def, mul_comm]
      _ = a ⊗ₜ[R] (∑ i : Fin n, φ (Pi.single i 1) • LinearMap.proj i) := by
          rw [TensorProduct.tmul_sum]
      _ = a ⊗ₜ[R] φ := by rw [← hφ]
  · intro ψ
    refine TensorProduct.AlgebraTensorModule.ext fun a w ↦ ?_
    have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : R) := by
      ext j
      simp [Pi.single_apply]
    have h1 : baseChangeHomMap R A (Fin n → R) (inv ψ) (1 ⊗ₜ[R] w) = ψ (1 ⊗ₜ[R] w) := by
      calc baseChangeHomMap R A (Fin n → R) (inv ψ) (1 ⊗ₜ[R] w)
          = ∑ i : Fin n, ψ (1 ⊗ₜ[R] Pi.single i 1) * algebraMap R A (w i) := by
            simp [inv, map_sum]
        _ = ∑ i : Fin n, ψ (algebraMap R A (w i) • (1 ⊗ₜ[R] Pi.single i 1)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul, mul_comm]
        _ = ψ (1 ⊗ₜ[R] (∑ i : Fin n, w i • Pi.single i 1)) := by
            rw [TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.tmul_smul, ← algebra_compatible_smul A]
        _ = ψ (1 ⊗ₜ[R] w) := by rw [← hw]
    have hsmul : a ⊗ₜ[R] w = a • ((1 : A) ⊗ₜ[R] w) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, h1]

/-- For a finitely presented `R`-module `M` and a flat `R`-algebra `A`, the canonical comparison
`A ⊗[R] (M →ₗ[R] R) → (A ⊗[R] M →ₗ[A] A)` is bijective. -/
theorem baseChangeHomMap_bijective_of_flat {R : Type u} {A : Type w} {M : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    Function.Bijective (baseChangeHomMap R A M) := by
  classical
  obtain ⟨n, g, hg_surj⟩ := Module.Finite.exists_fin' R M
  have hker_fg : (LinearMap.ker g).FG := Module.FinitePresentation.fg_ker g hg_surj
  have : Module.Finite R (LinearMap.ker g) := Module.Finite.iff_fg.mpr hker_fg
  obtain ⟨m, f', hf'_surj⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  let f : (Fin m → R) →ₗ[R] (Fin n → R) := (LinearMap.ker g).subtype ∘ₗ f'
  have hfg : Function.Exact f g := by
    intro v
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := hf'_surj ⟨v, hv⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, rfl⟩
      exact (f' w).property
  -- Left exactness of Hom(-, R) followed by flat A ⊗[R] -
  have hg_comp_inj : Function.Injective (LinearMap.lcomp R R g) := by
    intro φ₁ φ₂ h
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := hg_surj y
    exact LinearMap.congr_fun h v
  have h_hom_exact : Function.Exact (LinearMap.lcomp R R g) (LinearMap.lcomp R R f) := by
    intro ψ
    constructor
    · intro hψ
      have hker : LinearMap.ker g ≤ LinearMap.ker ψ := by
        intro v hv
        obtain ⟨w, rfl⟩ := (hfg v).mp hv
        exact LinearMap.congr_fun hψ w
      let φ : M →ₗ[R] R := (LinearMap.ker g).liftQ ψ hker ∘ₗ
        (LinearEquiv.ofBijective (g.quotKerEquivOfSurjective hg_surj).toLinearMap
          (g.quotKerEquivOfSurjective hg_surj).bijective).symm.toLinearMap
      refine ⟨φ, ?_⟩
      refine LinearMap.ext fun v ↦ ?_
      have hq : (g.quotKerEquivOfSurjective hg_surj).symm (g v) = Submodule.Quotient.mk v := by
        apply (g.quotKerEquivOfSurjective hg_surj).injective
        simp
      change (LinearMap.ker g).liftQ ψ hker
        ((g.quotKerEquivOfSurjective hg_surj).symm (g v)) = ψ v
      rw [hq]
      rfl
    · rintro ⟨φ, rfl⟩
      refine LinearMap.ext fun w ↦ ?_
      change φ (g (f w)) = 0
      rw [(hfg (f w)).mpr ⟨w, rfl⟩, map_zero]
  have hlT_inj : Function.Injective (LinearMap.lTensor A (LinearMap.lcomp R R g)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hg_comp_inj
  have hlT_exact : Function.Exact (LinearMap.lTensor A (LinearMap.lcomp R R g))
      (LinearMap.lTensor A (LinearMap.lcomp R R f)) :=
    Module.Flat.lTensor_exact A h_hom_exact
  -- Right exactness of A ⊗[R] - on f, g
  have hbg_surj : Function.Surjective (LinearMap.baseChange A g) := by
    intro z
    refine TensorProduct.inductionOn z ?_ ?_
    · intro a y
      obtain ⟨v, rfl⟩ := hg_surj y
      exact ⟨a ⊗ₜ[R] v, by simp⟩
    · rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
      exact ⟨x₁ + x₂, map_add _ _ _⟩
  have hbfg : Function.Exact (LinearMap.baseChange A f) (LinearMap.baseChange A g) :=
    lTensor_exact A hfg hg_surj
  have hbg_comp_inj :
      Function.Injective (LinearMap.lcomp A A (LinearMap.baseChange A g)) := by
    intro ψ₁ ψ₂ h
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨v, rfl⟩ := hbg_surj z
    exact LinearMap.congr_fun h v
  have hbij_n := baseChangeHomMap_bijective_fin R A n
  have hbij_m := baseChangeHomMap_bijective_fin R A m
  constructor
  · -- Injectivity of baseChangeHomMap R A M
    intro x₁ x₂ hx
    apply hlT_inj
    apply hbij_n.1
    rw [baseChangeHomMap_natural (A := A) g x₁, baseChangeHomMap_natural (A := A) g x₂, hx]
  · -- Surjectivity of baseChangeHomMap R A M
    intro ψ
    obtain ⟨y, hy⟩ := hbij_n.2 (LinearMap.lcomp A A (LinearMap.baseChange A g) ψ)
    have hfy : LinearMap.lTensor A (LinearMap.lcomp R R f) y = 0 := by
      apply hbij_m.1
      rw [map_zero, baseChangeHomMap_natural (A := A) f y, hy]
      refine TensorProduct.AlgebraTensorModule.ext fun a w ↦ ?_
      change ψ ((LinearMap.baseChange A g) ((LinearMap.baseChange A f) (a ⊗ₜ[R] w))) = 0
      rw [(hbfg _).mpr ⟨a ⊗ₜ[R] w, rfl⟩, map_zero]
    obtain ⟨x, rfl⟩ := (hlT_exact y).mp hfy
    refine ⟨x, hbg_comp_inj ?_⟩
    rw [← baseChangeHomMap_natural (A := A) g x, hy]

/-- Under flat base change `R → A` of a finitely presented `R`-module algebra `S`, the splitting
ideal of `A ⊗[R] S` over `A` is the extension of `splittingIdeal R S`. -/
theorem splittingIdeal_baseChange {R : Type u} {A : Type w} {S : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    [CommRing S] [Algebra R S] [Module.FinitePresentation R S] :
    splittingIdeal A (A ⊗[R] S) = (splittingIdeal R S).map (algebraMap R A) := by
  have hbij := baseChangeHomMap_bijective_of_flat (R := R) (A := A) (M := S)
  ext c
  constructor
  · rintro ⟨ψ, rfl⟩
    obtain ⟨x, rfl⟩ := hbij.2 ψ
    refine TensorProduct.inductionOn x ?_ ?_
    · intro a φ
      have hval : baseChangeHomMap R A S (a ⊗ₜ[R] φ) 1 = a * algebraMap R A (φ 1) := by
        change baseChangeHomMap R A S (a ⊗ₜ[R] φ) (1 ⊗ₜ[R] (1 : S)) = _
        simp
      change baseChangeHomMap R A S (a ⊗ₜ[R] φ) 1 ∈ _
      rw [hval]
      exact Ideal.mul_mem_left _ a (Ideal.mem_map_of_mem _ ⟨φ, rfl⟩)
    · intro x₁ x₂ hx₁ hx₂
      simpa using Ideal.add_mem _ hx₁ hx₂
  · intro hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨r, ⟨φ, rfl⟩, rfl⟩
      refine ⟨baseChangeHomMap R A S (1 ⊗ₜ[R] φ), ?_⟩
      change baseChangeHomMap R A S (1 ⊗ₜ[R] φ) (1 ⊗ₜ[R] (1 : S)) = _
      simp
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨ψ₁, rfl⟩ ⟨ψ₂, rfl⟩
      exact ⟨ψ₁ + ψ₂, by simp⟩
    · rintro a _ _ ⟨ψ, rfl⟩
      exact ⟨a • ψ, by simp⟩

/-- **Maximal-ideal local-to-global criterion for linear splitting**: a module-finite algebra `S`
over a Noetherian ring `R` is `R`-linearly split if every localization at a maximal ideal `𝔪`
is linearly split. -/
theorem isLinearlySplit_of_forall_localization_atMaximal {R : Type u} {S : Type v}
    [CommRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal],
      Algebra.IsLinearlySplit (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪 ⊗[R] S)) :
    Algebra.IsLinearlySplit R S := by
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  rw [isLinearlySplit_iff_splittingIdeal_eq_top]
  by_contra hne
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal (splittingIdeal R S) hne
  have htop : splittingIdeal (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪 ⊗[R] S) = ⊤ :=
    (isLinearlySplit_iff_splittingIdeal_eq_top _ _).mp (h 𝔪)
  rw [splittingIdeal_baseChange] at htop
  have hle' : (splittingIdeal R S).map (algebraMap R (Localization.AtPrime 𝔪)) ≤
      𝔪.map (algebraMap R (Localization.AtPrime 𝔪)) := Ideal.map_mono hle
  rw [htop] at hle'
  have h1 : (1 : Localization.AtPrime 𝔪) ∈ 𝔪.map (algebraMap R (Localization.AtPrime 𝔪)) :=
    hle' Submodule.mem_top
  rw [IsLocalization.mem_map_algebraMap_iff 𝔪.primeCompl (Localization.AtPrime 𝔪)] at h1
  obtain ⟨⟨⟨r, hr⟩, ⟨s, hs⟩⟩, hrs⟩ := h1
  rw [one_mul] at hrs
  obtain ⟨⟨t, ht⟩, hts⟩ := (IsLocalization.eq_iff_exists 𝔪.primeCompl _).mp hrs
  have hmem : t * s ∈ 𝔪 := by
    rw [hts]
    exact 𝔪.mul_mem_left _ hr
  exact (𝔪.primeCompl.mul_mem ht hs) hmem

/-- **Faithfully flat descent of linear splitting** for finitely presented module algebras. -/
theorem isLinearlySplit_of_faithfullyFlat {R : Type u} {A : Type w} {S : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]
    [CommRing S] [Algebra R S] [Module.FinitePresentation R S]
    (h : Algebra.IsLinearlySplit A (A ⊗[R] S)) :
    Algebra.IsLinearlySplit R S := by
  rw [isLinearlySplit_iff_splittingIdeal_eq_top] at h ⊢
  rw [splittingIdeal_baseChange] at h
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := A) (splittingIdeal R S), h, Ideal.comap_top]

/-- For a flat `R`-algebra `A`, injectivity of `algebraMap R S` transfers to `A → A ⊗[R] S`. -/
theorem algebraMap_baseChange_injective_of_flat {R : Type u} {A : Type w} {S : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    [CommRing S] [Algebra R S] (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (algebraMap A (A ⊗[R] S)) := by
  have hinj' : Function.Injective (LinearMap.lTensor A (Algebra.linearMap R S)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hinj
  intro a₁ a₂ ha
  have h1 : LinearMap.lTensor A (Algebra.linearMap R S) (a₁ ⊗ₜ[R] (1 : R)) =
      LinearMap.lTensor A (Algebra.linearMap R S) (a₂ ⊗ₜ[R] (1 : R)) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using ha
  have h2 := hinj' h1
  have h3 := congrArg (TensorProduct.rid R A) h2
  simpa using h3

end SplittingIdeal

/-! ### Section 3: Domain Quotient Reduction -/

section DomainQuotient

/-- If `R` is a domain and `algebraMap R S` is injective with `S` integral over `R`, then there
exists a prime ideal `Q` of `S` lying over `⊥` (`Q.comap (algebraMap R S) = ⊥`). -/
theorem exists_prime_comap_bot_of_injective {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap (algebraMap R S) = ⊥ := by
  have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have hle : (⊥ : Ideal S).under R ≤ ⊥ := by
    intro r hr
    rw [Ideal.mem_under, Ideal.mem_bot] at hr
    exact Ideal.mem_bot.mpr (hinj (by simpa using hr))
  obtain ⟨Q, _, hQprime, hQlies⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ⊥ ⊥ hle
  exact ⟨Q, hQprime, hQlies⟩

/-- To prove `Algebra.IsLinearlySplit R S` for a module-finite `R`-algebra `S` with injective
`algebraMap R S` over a domain `R`, it suffices to prove it when `S` is a domain. -/
theorem isLinearlySplit_of_isDomain_quotient {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (h : ∀ (Q : Ideal S) [Q.IsPrime], Q.comap (algebraMap R S) = ⊥ →
      Algebra.IsLinearlySplit R (S ⧸ Q)) :
    Algebra.IsLinearlySplit R S := by
  obtain ⟨Q, hQprime, hQcomap⟩ := exists_prime_comap_bot_of_injective hinj
  have hsplit : Algebra.IsLinearlySplit R (S ⧸ Q) := h Q hQcomap
  exact Algebra.IsLinearlySplit.of_tower_left R S (S ⧸ Q)

end DomainQuotient

/-! ### Section 4: Socle Identification and Hochster's Monomial Equivalence -/

section MonomialEquivalence

/-- Over a regular local ring `R` with regular system of parameters `x` generating `𝔪`, the socle
of `R ⧸ I_t` (`I_t = (x_1^{t+1}, ..., x_d^{t+1})`) is generated by `(x.prod)^t mod I_t`. -/
theorem exists_sub_mul_prod_pow_mem_ofList_pow_succ {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (x : List R) (hx : IsListSystemOfParameters R x)
    (hgen : Ideal.ofList x = maximalIdeal R) (t : ℕ) (r : R)
    (hr : ∀ a ∈ maximalIdeal R, a * r ∈ Ideal.ofList (x.map (· ^ (t + 1)))) :
    ∃ c : R, r - c * x.prod ^ t ∈ Ideal.ofList (x.map (· ^ (t + 1))) := by
  suffices hmain : ∀ (n : ℕ) {R : Type u} [CommRing R] [IsRegularLocalRing R]
      (x : List R), x.length = n → IsListSystemOfParameters R x →
      Ideal.ofList x = maximalIdeal R → ∀ (t : ℕ) (r : R),
      (∀ a ∈ maximalIdeal R, a * r ∈ Ideal.ofList (x.map (· ^ (t + 1)))) →
      ∃ c : R, r - c * x.prod ^ t ∈ Ideal.ofList (x.map (· ^ (t + 1))) by
    exact hmain x.length x rfl hx hgen t r hr
  intro n
  induction n with
  | zero =>
    intro R _ _ x hlen _ _ t r _
    cases x with
    | nil => exact ⟨r, by simp⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro R _ _ x hlen hx hgen t r hr
    cases x with
    | nil => simp at hlen
    | cons y ys =>
      have hlen_ys : ys.length = m := Nat.succ.inj hlen
      have hcm : Module.IsBalancedBigCohenMacaulay R R :=
        IsRegularLocalRing.isBalancedBigCohenMacaulay_self
      -- `y` is regular and `R ⧸ (y)` is a regular local ring of dimension `ys.length`.
      have hy_not_sq : y ∉ maximalIdeal R ^ 2 := by
        by_contra hysq
        have hle : maximalIdeal R ≤ Ideal.ofList ys ⊔ maximalIdeal R ^ 2 := by
          conv_lhs => rw [← hgen]
          rw [Ideal.ofList_cons, sup_le_iff]
          exact ⟨((Ideal.span_singleton_le_iff_mem _).mpr hysq).trans le_sup_right, le_sup_left⟩
        have heq : Ideal.ofList ys = maximalIdeal R := by
          apply le_antisymm
          · rw [← hgen, Ideal.ofList_cons]
            exact le_sup_right
          · have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
            exact Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R) hfg
              (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson ⊥)
              (by simpa [sq, smul_eq_mul, sup_comm] using hle)
        have hdim_le : ringKrullDim R ≤ (ys.length : WithBot ℕ∞) := by
          have hrad : (Ideal.ofList ys).radical = maximalIdeal R := by
            rw [heq]
            exact (maximalIdeal.isMaximal R).isPrime.isRadical.radical
          exact IsLocalRing.ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal hrad
        rw [← hx.length_eq_ringKrullDim] at hdim_le
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hdim_le
        have hlt : (ys.length : WithBot ℕ∞) < (ys.length : WithBot ℕ∞) + 1 := by
          exact_mod_cast Nat.lt_succ_self ys.length
        exact not_lt_of_ge hdim_le hlt
      have hy_mem : y ∈ maximalIdeal R := by
        rw [← hgen, Ideal.ofList_cons]
        exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self y)
      have hreg_quot : IsRegularLocalRing (R ⧸ Ideal.span {y}) :=
        TauCeti.IsRegularLocalRing.quotient_span_singleton hy_mem hy_not_sq
      let π := Ideal.Quotient.mk (Ideal.span {y})
      -- Show `ys.map π` is a list system of parameters generating `maximalIdeal (R ⧸ (y))`.
      have hmax_quot : Ideal.ofList (ys.map π) = maximalIdeal (R ⧸ Ideal.span {y}) := by
        rw [← Ideal.map_ofList, ← IsLocalRing.map_maximalIdeal_of_surjective π
          Ideal.Quotient.mk_surjective]
        apply le_antisymm
        · refine Ideal.map_mono ?_
          rw [← hgen, Ideal.ofList_cons]
          exact le_sup_right
        · rw [← hgen, Ideal.ofList_cons, Ideal.map_sup, Ideal.map_span]
          refine sup_le ?_ le_rfl
          rw [Ideal.span_le]
          rintro _ ⟨a, ha, rfl⟩
          rw [Set.mem_singleton_iff] at ha
          subst ha
          simp [π]
      have hys_sop : IsListSystemOfParameters (R ⧸ Ideal.span {y}) (ys.map π) := by
        have hdim_q : ringKrullDim (R ⧸ Ideal.span {y}) = (ys.length : WithBot ℕ∞) := by
          have hy_ne : y ≠ 0 := fun h0 ↦ hy_not_sq (h0 ▸ Ideal.zero_mem _)
          have hdrop := IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_isDomain
            (R := R) hy_mem hy_ne
          rw [← hx.length_eq_ringKrullDim] at hdrop
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hdrop
          have hdrop' : ringKrullDim (R ⧸ Ideal.span {y}) + 1 =
              (ys.length : WithBot ℕ∞) + 1 := hdrop
          cases hq : ringKrullDim (R ⧸ Ideal.span {y}) with
          | bot =>
            rw [hq] at hdrop'
            have hne : (⊥ : WithBot ℕ∞) ≠ ((ys.length + 1 : ℕ) : WithBot ℕ∞) :=
              WithBot.bot_ne_coe
            exact absurd (by simpa [Nat.cast_add, Nat.cast_one] using hdrop') hne
          | coe a =>
            rw [hq] at hdrop'
            have hdrop'' : a + 1 = (ys.length : ℕ∞) + 1 := WithBot.coe_injective hdrop'
            have ha : a = (ys.length : ℕ∞) := WithTop.add_right_cancel ENat.one_ne_top hdrop''
            simp [ha]
        rw [IsLocalRing.isListSystemOfParameters_iff_ofList]
        refine ⟨inferInstance, ?_, ?_⟩
        · rw [hmax_quot]
          exact (maximalIdeal.isMaximal _).isPrime.isRadical.radical
        · rw [List.length_map, hdim_q]
      -- Use regularity of `(ys.map (· ^ (t+1))) ++ [y]` to cancel `y` and `y^t` mod `J_t`.
      let Jt : Ideal R := Ideal.ofList (ys.map (· ^ (t + 1)))
      have htail_sop : IsListSystemOfParameters R (ys.map (· ^ (t + 1)) ++ [y]) :=
        hx.tail_map_pow_append_head (Nat.succ_ne_zero t)
      have htail_reg : RingTheory.Sequence.IsRegular R (ys.map (· ^ (t + 1)) ++ [y]) :=
        hcm.isRegular_of_isListSystemOfParameters htail_sop
      have hy_reg_Jt : IsSMulRegular (R ⧸ Jt) y := by
        have hweak := htail_reg.toIsWeaklyRegular
        rw [RingTheory.Sequence.isWeaklyRegular_append_iff] at hweak
        have hsingle := hweak.2
        rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hsingle
        have hsingle' : IsSMulRegular (R ⧸ (Jt * (⊤ : Ideal R))) y := by
          simpa [QuotSMulTop, smul_eq_mul, Jt] using hsingle
        rwa [Ideal.mul_top] at hsingle'
      have hy_pow_reg_Jt (k : ℕ) : IsSMulRegular (R ⧸ Jt) (y ^ k) := hy_reg_Jt.pow k
      -- Step 1: `y * r ∈ (y^{t+1}) ⊔ Jt` gives `r - y^t * u ∈ Jt`.
      have hyr : y * r ∈ Ideal.span {y ^ (t + 1)} ⊔ Jt := by
        simpa [Jt, Ideal.ofList_cons] using hr y hy_mem
      obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hyr
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hv₁
      have hdiff_mem : y * (r - y ^ t * u) ∈ Jt := by
        have heq : y * (r - y ^ t * u) = v₂ := by
          have : y ^ (t + 1) * u + v₂ = y * r := hsum
          rw [pow_succ'] at this
          linear_combination -this
        rw [heq]
        exact hv₂
      have hr_sub : r - y ^ t * u ∈ Jt := by
        have h0 : y • (Ideal.Quotient.mk Jt (r - y ^ t * u)) = 0 := by
          change Ideal.Quotient.mk Jt (y * (r - y ^ t * u)) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_mem
        exact Ideal.Quotient.eq_zero_iff_mem.mp (hy_reg_Jt (by simpa using h0))
      -- Step 2: For all `b ∈ maximalIdeal (R ⧸ (y))`, `b * π u ∈ Jt_quot`.
      have hmap_Jt : Ideal.ofList ((ys.map π).map (· ^ (t + 1))) = Jt.map π := by
        have hlist : (ys.map π).map (· ^ (t + 1)) = (ys.map (· ^ (t + 1))).map π := by
          simp [List.map_map, Function.comp_def]
        rw [hlist, ← Ideal.map_ofList]
      have hu_soc : ∀ a ∈ maximalIdeal (R ⧸ Ideal.span {y}),
          a * π u ∈ Ideal.ofList ((ys.map π).map (· ^ (t + 1))) := by
        intro a ha
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hb_mem : b ∈ maximalIdeal R := by
          rw [← IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective,
            Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at ha
          obtain ⟨b', hb', hbb'⟩ := ha
          have hsub : b - b' ∈ Ideal.span {y} := Ideal.Quotient.eq.mp hbb'.symm
          have hsub' : b - b' ∈ maximalIdeal R :=
            (Ideal.span_singleton_le_iff_mem _).mpr hy_mem hsub
          simpa using add_mem hsub' hb'
        have hbr : b * r ∈ Ideal.span {y ^ (t + 1)} ⊔ Jt := by
          simpa [Jt, Ideal.ofList_cons] using hr b hb_mem
        have hbu_yt : y ^ t * (b * u) ∈ Ideal.span {y ^ (t + 1)} ⊔ Jt := by
          have h1 : b * (r - y ^ t * u) ∈ Ideal.span {y ^ (t + 1)} ⊔ Jt :=
            Ideal.mem_sup_right (Ideal.mul_mem_left Jt b hr_sub)
          have h2 : y ^ t * (b * u) = b * r - b * (r - y ^ t * u) := by ring
          rw [h2]
          exact sub_mem hbr h1
        obtain ⟨w₁, hw₁, w₂, hw₂, hsum'⟩ := Submodule.mem_sup.mp hbu_yt
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hw₁
        have hyt_diff : y ^ t * (b * u - y * w) ∈ Jt := by
          have heq : y ^ t * (b * u - y * w) = w₂ := by
            have : y ^ (t + 1) * w + w₂ = y ^ t * (b * u) := hsum'
            rw [pow_succ] at this
            linear_combination -this
          rw [heq]
          exact hw₂
        have hbu_sub : b * u - y * w ∈ Jt := by
          have h0 : (y ^ t) • (Ideal.Quotient.mk Jt (b * u - y * w)) = 0 := by
            change Ideal.Quotient.mk Jt (y ^ t * (b * u - y * w)) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hyt_diff
          exact Ideal.Quotient.eq_zero_iff_mem.mp (hy_pow_reg_Jt t (by simpa using h0))
        rw [hmap_Jt]
        have heqπ : π b * π u = π (b * u - y * w) := by
          rw [map_sub, map_mul, map_mul]
          have hy0 : π y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self y)
          simp [hy0]
        rw [heqπ]
        exact Ideal.mem_map_of_mem π hbu_sub
      -- Step 3: Apply IH on `R ⧸ (y)` and lift back.
      obtain ⟨cbar, hcbar⟩ := ih (R := R ⧸ Ideal.span {y}) (ys.map π)
        (by rw [List.length_map, hlen_ys]) hys_sop hmax_quot t (π u) hu_soc
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cbar
      rw [hmap_Jt, ← map_list_prod, ← map_pow, ← map_mul, ← map_sub,
        Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hcbar
      obtain ⟨z, hzJt, hz_eq⟩ := hcbar
      have hdiff_y : (u - c * ys.prod ^ t) - z ∈ Ideal.span {y} :=
        Ideal.Quotient.eq.mp hz_eq.symm
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hdiff_y
      refine ⟨c, ?_⟩
      rw [List.map_cons, Ideal.ofList_cons, List.prod_cons, mul_pow]
      have hdecomp : r - c * (y ^ t * ys.prod ^ t) =
          y ^ (t + 1) * q + (r - y ^ t * u + y ^ t * z) := by
        have : u - c * ys.prod ^ t - z = y * q := hq
        rw [pow_succ]
        linear_combination y ^ t * this
      rw [hdecomp]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩))
        (Ideal.mem_sup_right (Ideal.add_mem _ hr_sub (Ideal.mul_mem_left Jt (y ^ t) hzJt)))

/-- Every regular local ring admits a list system of parameters generating its maximal ideal. -/
theorem exists_regular_sop_generating_maximalIdeal (R : Type u) [CommRing R]
    [IsRegularLocalRing R] :
    ∃ x : List R, IsListSystemOfParameters R x ∧ Ideal.ofList x = maximalIdeal R := by
  classical
  obtain ⟨s, hs_card, hs_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal R))
  let x : List R := s.toList
  have hgen : Ideal.ofList x = maximalIdeal R := by
    have hset : { r : R | r ∈ x } = (s : Set R) := by
      ext r
      simp [x]
    change Submodule.span R { r : R | r ∈ x } = maximalIdeal R
    rw [hset, hs_span]
  have hlen : (x.length : WithBot ℕ∞) = ringKrullDim R := by
    have hlen' : x.length = s.card := Finset.length_toList s
    rw [hlen', hs_card]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hsop : IsListSystemOfParameters R x := by
    rw [IsLocalRing.isListSystemOfParameters_iff_ofList]
    refine ⟨inferInstance, ?_, hlen⟩
    rw [hgen]
    exact (maximalIdeal.isMaximal R).isPrime.isRadical.radical
  exact ⟨x, hsop, hgen⟩

/-- A directed union of submodules commutes with kernels of `1 ⊗ -` into `S ⊗[R] E`. -/
private theorem exists_tmul_eq_zero_of_iSup_eq_top {R S E : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup E] [Module R E] (P : ℕ → Submodule R E)
    (hmono : Monotone P) (hsup : ⨆ t, P t = ⊤) {t₀ : ℕ} {e : P t₀}
    (h0 : (1 : S) ⊗ₜ[R] (e : E) = 0) :
    ∃ (t : ℕ) (ht : t₀ ≤ t), (1 : S) ⊗ₜ[R] (⟨(e : E), hmono ht e.property⟩ : P t) = 0 := by
  classical
  let f (i j : ℕ) (hij : i ≤ j) : P i →ₗ[R] P j := Submodule.inclusion (hmono hij)
  have : DirectedSystem (fun t ↦ P t) (fun i j hij ↦ f i j hij) :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  let descE : Module.DirectLimit (fun t ↦ P t) (fun i j hij ↦ f i j hij) →ₗ[R] E :=
    Module.DirectLimit.lift R ℕ (fun t ↦ P t) (fun i j hij ↦ f i j hij)
      (fun t ↦ (P t).subtype) (fun _ _ _ _ ↦ rfl)
  have hdescE_of (t : ℕ) (x : P t) :
      descE (Module.DirectLimit.of R ℕ (fun t ↦ P t) (fun i j hij ↦ f i j hij) t x) = (x : E) :=
    Module.DirectLimit.lift_of (fun t ↦ (P t).subtype) (fun _ _ _ _ ↦ rfl) x
  have hdescE_bij : Function.Bijective descE := by
    constructor
    · intro x y hxy
      obtain ⟨i, xi, rfl⟩ := Module.DirectLimit.exists_of x
      obtain ⟨j, yj, rfl⟩ := Module.DirectLimit.exists_of y
      rw [← Module.DirectLimit.of_f (hij := le_max_left i j),
        ← Module.DirectLimit.of_f (hij := le_max_right i j)]
      congr 1
      apply Subtype.ext
      rw [hdescE_of, hdescE_of] at hxy
      exact hxy
    · intro z
      have hz : z ∈ ⨆ t, P t := hsup ▸ Submodule.mem_top
      rw [Submodule.mem_iSup_of_directed P (hmono.directed_le)] at hz
      obtain ⟨t, ht⟩ := hz
      exact ⟨Module.DirectLimit.of R ℕ (fun t ↦ P t) (fun i j hij ↦ f i j hij) t ⟨z, ht⟩,
        hdescE_of t ⟨z, ht⟩⟩
  let eE := LinearEquiv.ofBijective descE hdescE_bij
  let g (i j : ℕ) (hij : i ≤ j) : S ⊗[R] P i →ₗ[R] S ⊗[R] P j :=
    LinearMap.lTensor S (f i j hij)
  have : DirectedSystem (fun t ↦ S ⊗[R] P t) (fun i j hij ↦ g i j hij) :=
    ⟨fun i x ↦ by
      have hid : f i i le_rfl = LinearMap.id := by ext _; rfl
      simp [g, hid],
    fun i j k hkj hji x ↦ by
      have hcomp : f j i hji ∘ₗ f k j hkj = f k i (hkj.trans hji) := by ext _; rfl
      change (LinearMap.lTensor S (f j i hji) ∘ₗ LinearMap.lTensor S (f k j hkj)) x =
        LinearMap.lTensor S (f k i (hkj.trans hji)) x
      rw [← LinearMap.lTensor_comp, hcomp]⟩
  let toDL : S ⊗[R] Module.DirectLimit (fun t ↦ P t) (fun i j hij ↦ f i j hij) →ₗ[R]
      Module.DirectLimit (fun t ↦ S ⊗[R] P t) (fun i j hij ↦ g i j hij) :=
    TensorProduct.lift
      { toFun := fun s ↦ Module.DirectLimit.lift R ℕ (fun t ↦ P t) (fun i j hij ↦ f i j hij)
          (fun t ↦ (Module.DirectLimit.of R ℕ (fun t ↦ S ⊗[R] P t) (fun i j hij ↦ g i j hij) t) ∘ₗ
            (TensorProduct.mk R S (P t) s))
          (fun i j hij x ↦ by
            simpa [g] using Module.DirectLimit.of_f (R := R) (G := fun t ↦ S ⊗[R] P t)
              (f := fun i j hij ↦ g i j hij) (hij := hij) (x := s ⊗ₜ[R] x))
        map_add' := fun s₁ s₂ ↦ by
          apply Module.DirectLimit.hom_ext
          intro t
          ext x
          simp
        map_smul' := fun r s ↦ by
          apply Module.DirectLimit.hom_ext
          intro t
          ext x
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.DirectLimit.lift_of,
            TensorProduct.mk_apply, map_smul, RingHom.id_apply] }
  have htoDL_of : ∀ (t : ℕ) (s : S) (x : P t),
      toDL (s ⊗ₜ[R] Module.DirectLimit.of R ℕ (fun t ↦ P t) (fun i j hij ↦ f i j hij) t x) =
        Module.DirectLimit.of R ℕ (fun t ↦ S ⊗[R] P t) (fun i j hij ↦ g i j hij) t (s ⊗ₜ[R] x) := by
    intro t s x
    simp [toDL]
  have hzero : toDL ((1 : S) ⊗ₜ[R] eE.symm (e : E)) = 0 := by
    have h1 : (1 : S) ⊗ₜ[R] eE.symm (e : E) =
        LinearMap.lTensor S eE.symm.toLinearMap ((1 : S) ⊗ₜ[R] (e : E)) := rfl
    rw [h1, h0, map_zero, map_zero]
  have he_symm : eE.symm (e : E) =
      Module.DirectLimit.of R ℕ (fun t ↦ P t) (fun i j hij ↦ f i j hij) t₀ e := by
    apply eE.injective
    rw [eE.apply_symm_apply]
    exact (hdescE_of t₀ e).symm
  rw [he_symm, htoDL_of] at hzero
  obtain ⟨t, ht, hgt⟩ := Module.DirectLimit.of.zero_exact hzero
  exact ⟨t, ht, hgt⟩

/-- **Hochster's Monomial Equivalence for Complete Regular Local Rings**: over a complete regular
local ring `(R, 𝔪)` with regular system of parameters `x` generating `𝔪`, if `(x.prod)^t` never
lies in `(x_1^{t+1}, ..., x_d^{t+1}) S` for any `t : ℕ`, then `S` is `R`-linearly split. -/
theorem isLinearlySplit_of_notMem_pow_succ {R S : Type u}
    [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing S] [Algebra R S] {x : List R}
    (hx : IsListSystemOfParameters R x) (hgen : Ideal.ofList x = maximalIdeal R)
    (hmon : ∀ t : ℕ,
      algebraMap R S (x.prod ^ t) ∉ (Ideal.ofList (x.map (· ^ (t + 1)))).map (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  classical
  -- Let `ι : ResidueField R →ₗ[R] E` be an injective envelope of `k = R ⧸ 𝔪`.
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope R (ResidueField R)
  have hcm : Module.IsBalancedBigCohenMacaulay R R :=
    IsRegularLocalRing.isBalancedBigCohenMacaulay_self
  -- Define the ascending submodules `E_t = (0 :_E I_t)`.
  let I (t : ℕ) : Ideal R := Ideal.ofList (x.map (· ^ (t + 1)))
  let P (t : ℕ) : Submodule R E := Submodule.torsionBySet R E (I t : Set R)
  have hI_anti : Antitone I := by
    intro a b hab
    change Ideal.span { z : R | z ∈ x.map (· ^ (b + 1)) } ≤
      Ideal.span { z : R | z ∈ x.map (· ^ (a + 1)) }
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    have hpow : r ^ (b + 1) = r ^ (b - a) * r ^ (a + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have hP_mono : Monotone P := fun a b hab e he ↦
    (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦
      (Submodule.mem_torsionBySet_iff _ _).mp he ⟨r, hI_anti hab hr⟩
  -- Every element of `E` is killed by some `I t`.
  have hP_sup : ⨆ t, P t = ⊤ := by
    rw [eq_top_iff]
    intro e _
    obtain ⟨n, hn⟩ := ((maximalIdeal R).primaryComponent_mem E e).mp (hι.mem_primaryComponent e)
    have hI_le : I n ≤ maximalIdeal R ^ n := by
      change Ideal.span { z : R | z ∈ x.map (· ^ (n + 1)) } ≤ maximalIdeal R ^ n
      rw [Ideal.span_le]
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hr_mem : r ∈ maximalIdeal R := by
        rw [← hgen]
        exact Ideal.subset_span hr
      have hpow : r ^ (n + 1) = r * r ^ n := pow_succ' r n
      rw [hpow]
      exact Ideal.mul_mem_left _ r (Ideal.pow_mem_pow hr_mem n)
    refine Submodule.mem_iSup_of_mem n ?_
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨r, hr⟩
    exact (Submodule.mem_torsionBySet_iff _ _).mp hn ⟨r, hI_le hr⟩
  -- For each `t`, construct an isomorphism `φ_t : R ⧸ I t ≃ₗ[R] P t` sending `x.prod^t ↦ ι 1`.
  have hex_iso (t : ℕ) : ∃ φ : (R ⧸ I t) ≃ₗ[R] P t,
      (φ (Ideal.Quotient.mk (I t) (x.prod ^ t)) : E) = ι 1 := by
    have hcolon (r : R) : r * x.prod ^ t ∈ I t ↔ r ∈ maximalIdeal R := by
      have h := hcm.prod_pow_smul_mem_map_pow_succ_iff hx t r
      simpa [I, hgen, smul_eq_mul, mul_comm, Ideal.smul_top_eq_map] using h
    let j : ResidueField R →ₗ[R] R ⧸ I t :=
      (maximalIdeal R).liftQ
        ((Ideal.Quotient.mkₐ R (I t)).toLinearMap.comp
          (LinearMap.mulLeft R (x.prod ^ t)))
        (fun r hr ↦ by
          change Ideal.Quotient.mk (I t) (x.prod ^ t * r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
          exact (hcolon r).mpr hr)
    have hj_res (r : R) : j (residue R r) = Ideal.Quotient.mk (I t) (x.prod ^ t * r) := rfl
    have hj_inj : Function.Injective j := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨r, rfl⟩ := residue_surjective a
      have hr : r * x.prod ^ t ∈ I t := by
        rw [hj_res, Ideal.Quotient.eq_zero_iff_mem, mul_comm] at ha
        exact ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hcolon r).mp hr)
    have : Module.Injective R E := hι.moduleInjective
    obtain ⟨ψ, hψ⟩ := Module.Injective.out (R := R) (Q := E) j hj_inj ι
    let ψ' : (R ⧸ I t) →ₗ[R] P t :=
      ψ.codRestrict (P t) fun z ↦ by
        rw [Submodule.mem_torsionBySet_iff]
        rintro ⟨r, hr⟩
        rw [← map_smul]
        have hrz : r • z = 0 := by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk (I t) (r * a) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a (I t) hr)
        rw [hrz, map_zero]
    have hψ'_inj : Function.Injective ψ' := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      by_contra hz0
      have hrad : (I t).radical = maximalIdeal R := by
        have hsop_t : IsListSystemOfParameters R (x.map (· ^ (t + 1))) :=
          hx.map_pow (Nat.succ_ne_zero t)
        exact hsop_t.radical_ofList_eq_maximalIdeal
      obtain ⟨m, hm⟩ := (I t).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
      rw [hrad] at hm
      have hex_k : ∃ k : ℕ, ∃ w : R ⧸ I t, w ∈ Submodule.span R {z} ∧ w ≠ 0 ∧
          ∀ a ∈ maximalIdeal R, a • w = 0 := by
        have hnil : ∀ k ≥ m, (maximalIdeal R ^ k) • (Submodule.span R {z}) = ⊥ := by
          intro k hk
          rw [eq_bot_iff]
          intro u hu
          refine Submodule.smul_induction_on hu ?_
            (fun _ _ h₁ h₂ ↦ Submodule.add_mem ⊥ h₁ h₂)
          intro a ha b _
          have ha' : a ∈ I t := hm (Ideal.pow_le_pow_right hk ha)
          obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
          rw [Submodule.mem_bot]
          change Ideal.Quotient.mk (I t) (a * b₀) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b₀ (I t) ha')
        let S_k : Set ℕ := {k | (maximalIdeal R ^ k) • (Submodule.span R {z}) = ⊥}
        have hS_ne : S_k.Nonempty := ⟨m, hnil m le_rfl⟩
        let k₀ := Nat.find hS_ne
        have hk₀ : (maximalIdeal R ^ k₀) • (Submodule.span R {z}) = ⊥ := Nat.find_spec hS_ne
        have hk₀_pos : 0 < k₀ := by
          by_contra h0
          have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
          rw [hk0, pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hk₀
          have hz_bot : z ∈ (⊥ : Submodule R (R ⧸ I t)) := hk₀ ▸ Submodule.subset_span rfl
          exact hz0 ((Submodule.mem_bot R).mp hz_bot)
        have hprev : (maximalIdeal R ^ (k₀ - 1)) • (Submodule.span R {z}) ≠ ⊥ :=
          Nat.find_min hS_ne (Nat.sub_lt hk₀_pos Nat.one_pos)
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprev
        refine ⟨k₀ - 1, w, ?_, hw_ne, ?_⟩
        · exact Submodule.smul_le_right hw_mem
        · intro a ha
          have ha_mem : a • w ∈ (maximalIdeal R ^ k₀) • (Submodule.span R {z}) := by
            have hk_eq : maximalIdeal R ^ k₀ = maximalIdeal R * maximalIdeal R ^ (k₀ - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk₀_pos, pow_succ']
            rw [hk_eq, mul_smul]
            exact Submodule.smul_mem_smul ha hw_mem
          exact (Submodule.mem_bot R).mp (hk₀ ▸ ha_mem)
      obtain ⟨_, w, hw_span, hw_ne, hw_soc⟩ := hex_k
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hr_soc : ∀ a ∈ maximalIdeal R, a * r ∈ I t := fun a ha ↦ by
        have h0 : Ideal.Quotient.mk (I t) (a * r) = 0 := hw_soc a ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      obtain ⟨c, hc⟩ := exists_sub_mul_prod_pow_mem_ofList_pow_succ x hx hgen t r hr_soc
      have hw_eq : Ideal.Quotient.mk (I t) r = j (residue R c) := by
        symm
        rw [hj_res, Ideal.Quotient.eq, mul_comm]
        simpa using neg_mem hc
      have hψw : ψ (Ideal.Quotient.mk (I t) r) = 0 := by
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hw_span
        rw [← hs, map_smul]
        have hz' : ψ z = 0 := congrArg Subtype.val hz
        rw [hz', smul_zero]
      rw [hw_eq] at hψw
      have hι0 : ι (residue R c) = 0 := by
        rw [← hψ (residue R c)]
        exact hψw
      have hc0 : residue R c = 0 :=
        (injective_iff_map_eq_zero ι).mp hι.injective _ hι0
      exact hw_ne (by rw [hw_eq, hc0, map_zero])
    have hfl : IsFiniteLength R (R ⧸ I t) := by
      have hrad : (I t).radical = maximalIdeal R :=
        (hx.map_pow (Nat.succ_ne_zero t)).radical_ofList_eq_maximalIdeal
      obtain ⟨m, hm⟩ := (I t).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
      rw [hrad] at hm
      have hfl_pow := TauCeti.isFiniteLength_quotient_maximalIdeal_pow (A := R) m
      rw [← Module.length_ne_top_iff] at hfl_pow ⊢
      exact ne_top_of_le_ne_top hfl_pow
        (Module.length_le_of_surjective (Submodule.factor hm) (Submodule.factor_surjective hm))
    let eHom : P t ≃ₗ[R] ((R ⧸ I t) →ₗ[R] E) :=
      { toFun := fun ⟨e, he⟩ ↦ (I t).liftQ
          (LinearMap.toSpanSingleton R E e)
          (fun r hr ↦ (Submodule.mem_torsionBySet_iff _ _).mp he ⟨r, hr⟩)
        map_add' := fun ⟨e₁, _⟩ ⟨e₂, _⟩ ↦ by
          refine LinearMap.ext fun z ↦ ?_
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
          change r • (e₁ + e₂) = r • e₁ + r • e₂
          exact smul_add r e₁ e₂
        map_smul' := fun s ⟨e, _⟩ ↦ by
          refine LinearMap.ext fun z ↦ ?_
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
          change r • (s • e) = s • (r • e)
          exact smul_comm r s e
        invFun := fun f ↦ ⟨f 1, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦ by
          rw [← map_smul]
          have h1 : r • (1 : R ⧸ I t) = 0 := by
            change Ideal.Quotient.mk (I t) (r * 1) = 0
            rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
            exact hr
          rw [h1, map_zero]⟩
        left_inv := fun ⟨e, _⟩ ↦ by
          apply Subtype.ext
          change (1 : R) • e = e
          exact one_smul R e
        right_inv := fun f ↦ by
          refine LinearMap.ext fun z ↦ ?_
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
          have hr : Ideal.Quotient.mk (I t) r = r • (1 : R ⧸ I t) := by
            change _ = Ideal.Quotient.mk (I t) (r * 1)
            rw [mul_one]
          change r • f 1 = f (Ideal.Quotient.mk (I t) r)
          rw [hr, map_smul] }
    have hlen_eq : Module.length R (P t) = Module.length R (R ⧸ I t) := by
      rw [eHom.length_eq, hι.length_linearMap]
    have hfl_P : IsFiniteLength R (P t) := by
      rw [← Module.length_ne_top_iff, hlen_eq]
      exact Module.length_ne_top_iff.mpr hfl
    have hψ'_surj : Function.Surjective ψ' := by
      rw [← LinearMap.range_eq_top]
      have hlen_range : Module.length R (LinearMap.range ψ') = Module.length R (P t) := by
        rw [hlen_eq]
        exact (LinearEquiv.ofInjective ψ' hψ'_inj).symm.length_eq
      have hadd := Module.length_eq_add_of_exact (LinearMap.range ψ').subtype
        (LinearMap.range ψ').mkQ (Submodule.subtype_injective _)
        (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
      rw [hlen_range] at hadd
      have hfin_P : Module.length R (P t) ≠ ⊤ := Module.length_ne_top_iff.mpr hfl_P
      have hadd' : Module.length R (P t) + Module.length R (P t ⧸ LinearMap.range ψ') =
          Module.length R (P t) + 0 := by
        rw [add_zero]
        exact hadd.symm
      have hq0 : Module.length R (P t ⧸ LinearMap.range ψ') = 0 :=
        WithTop.add_left_cancel hfin_P hadd'
      have hsub : Subsingleton (P t ⧸ LinearMap.range ψ') :=
        Module.length_eq_zero_iff.mp hq0
      rw [eq_top_iff]
      intro y _
      have hy0 : (Submodule.Quotient.mk y : P t ⧸ LinearMap.range ψ') = 0 :=
        Subsingleton.elim _ _
      exact (Submodule.Quotient.mk_eq_zero _).mp hy0
    refine ⟨LinearEquiv.ofBijective ψ' ⟨hψ'_inj, hψ'_surj⟩, ?_⟩
    have h1 : Ideal.Quotient.mk (I t) (x.prod ^ t) = j 1 := by
      change _ = Ideal.Quotient.mk (I t) (x.prod ^ t * 1)
      rw [mul_one]
    rw [h1]
    exact hψ 1
  -- Show `e ↦ 1 ⊗ e : E →ₗ[R] S ⊗[R] E` is injective by checking on the socle `ι 1`.
  let u : E →ₗ[R] S ⊗[R] E := TensorProduct.mk R S E 1
  have hu_inj : Function.Injective u := by
    apply hι.isEssential_range.injective_of_injective_comp
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have h1 : u (ι 1) = 0 := by
      calc u (ι 1) = u (ι (a⁻¹ * a)) := by rw [inv_mul_cancel₀ ha0]
        _ = u (ι (a⁻¹ • a)) := rfl
        _ = 0 := by
          obtain ⟨r, hr⟩ := residue_surjective a⁻¹
          have hsmul : a⁻¹ • a = r • a := by
            rw [← hr]
            rfl
          have ha' : u (ι a) = 0 := ha
          rw [hsmul, map_smul, map_smul, ha', smul_zero]
    obtain ⟨φ₀, hφ₀⟩ := hex_iso 0
    have he0 : ι 1 ∈ P 0 := hφ₀ ▸ (φ₀ (Ideal.Quotient.mk (I 0) (x.prod ^ 0))).property
    obtain ⟨t, ht, ht0⟩ := exists_tmul_eq_zero_of_iSup_eq_top P hP_mono hP_sup
      (t₀ := 0) (e := ⟨ι 1, he0⟩) h1
    obtain ⟨φ_t, hφ_t⟩ := hex_iso t
    have h_elem : φ_t.symm ⟨ι 1, hP_mono ht he0⟩ =
        Ideal.Quotient.mk (I t) (x.prod ^ t) := by
      apply φ_t.injective
      ext
      simpa using hφ_t.symm
    have ht_quot : (1 : S) ⊗ₜ[R] Ideal.Quotient.mk (I t) (x.prod ^ t) =
        (0 : S ⊗[R] (R ⧸ I t)) := by
      rw [← h_elem]
      have hmap := congrArg (LinearMap.lTensor S φ_t.symm.toLinearMap) ht0
      simpa using hmap
    let qMap : S ⊗[R] (R ⧸ I t) →ₗ[R] S ⧸ (I t).map (algebraMap R S) :=
      TensorProduct.lift
        { toFun := fun s ↦ (I t).liftQ
            ((Ideal.Quotient.mkₐ R ((I t).map (algebraMap R S))).toLinearMap.comp
              ((LinearMap.mulLeft R s).comp (Algebra.linearMap R S)))
            (fun r hr ↦ by
              change Ideal.Quotient.mk ((I t).map (algebraMap R S)) (s * algebraMap R S r) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem _ hr))
          map_add' := fun s₁ s₂ ↦ by
            refine LinearMap.ext fun z ↦ ?_
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Ideal.Quotient.mk ((I t).map (algebraMap R S))
                ((s₁ + s₂) * algebraMap R S r) =
              Ideal.Quotient.mk ((I t).map (algebraMap R S)) (s₁ * algebraMap R S r) +
                Ideal.Quotient.mk ((I t).map (algebraMap R S)) (s₂ * algebraMap R S r)
            rw [add_mul, map_add]
          map_smul' := fun r s ↦ by
            refine LinearMap.ext fun z ↦ ?_
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Ideal.Quotient.mk ((I t).map (algebraMap R S))
                ((r • s) * algebraMap R S a) =
              r • Ideal.Quotient.mk ((I t).map (algebraMap R S)) (s * algebraMap R S a)
            rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]
            exact map_mul (Ideal.Quotient.mk ((I t).map (algebraMap R S))) _ _ }
    have hq0 := congrArg qMap ht_quot
    simp only [map_zero] at hq0
    have hmem : algebraMap R S (x.prod ^ t) ∈ (I t).map (algebraMap R S) := by
      have hq0' : Ideal.Quotient.mk ((I t).map (algebraMap R S))
          (1 * algebraMap R S (x.prod ^ t)) = 0 := hq0
      rw [one_mul, Ideal.Quotient.eq_zero_iff_mem] at hq0'
      exact hq0'
    exact hmon t hmem
  have : Module.Injective R E := hι.moduleInjective
  obtain ⟨ρ, hρ⟩ := Module.Injective.out (R := R) (Q := E) u hu_inj LinearMap.id
  let Φ : S →ₗ[R] (E →ₗ[R] E) :=
    { toFun := fun s ↦ ρ ∘ₗ TensorProduct.mk R S E s
      map_add' := fun s₁ s₂ ↦ by ext e; simp
      map_smul' := fun r s ↦ by
        ext e
        change ρ ((r • s) ⊗ₜ[R] e) = r • ρ (s ⊗ₜ[R] e)
        rw [← TensorProduct.smul_tmul', map_smul] }
  refine Algebra.IsLinearlySplit.of_retraction_one (hι.completeEndLinearEquivSelf ∘ₗ Φ) ?_
  change hι.completeEndLinearEquivSelf (Φ 1) = 1
  rw [TauCeti.IsInjectiveEnvelope.completeEndLinearEquivSelf_def]
  apply (hι.completeAlgEquivEnd).injective
  rw [AlgEquiv.apply_symm_apply]
  ext e
  simpa [Φ, u] using hρ e

end MonomialEquivalence

/-! ### Section 5: Equal Characteristic `p` Direct Summand Theorem -/

section EqualCharP

/-- **Equal characteristic `p` Direct Summand Theorem** for a complete regular local ring `R`
and a finite `R`-algebra domain `S`. -/
theorem isLinearlySplit_of_charP {R S : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨x, hx, hgen⟩ := exists_regular_sop_generating_maximalIdeal R
  -- Construct a nonzero `R`-linear map `φ : S →ₗ[R] R` with `φ 1 = c ≠ 0` via `FractionRing R`.
  let K := FractionRing R
  let L := FractionRing S
  let hRL : R →+* L := (algebraMap S L).comp (algebraMap R S)
  have hinj_RL : Function.Injective hRL :=
    (IsFractionRing.injective S L).comp hinj
  let hKL : K →+* L := IsLocalization.lift (M := nonZeroDivisors R)
    (g := hRL) fun y ↦ IsUnit.mk0 _ (fun h0 ↦
      nonZeroDivisors.ne_zero y.property (hinj_RL (by simpa using h0)))
  let : Algebra K L := hKL.toAlgebra
  have hKL_alg (r : R) : algebraMap K L (algebraMap R K r) = algebraMap S L (algebraMap R S r) :=
    IsLocalization.lift_eq _ r
  have hK_inj : Function.Injective (algebraMap K L) := RingHom.injective _
  have hK_split : Algebra.IsLinearlySplit K L := Field.isLinearlySplit_of_injective hK_inj
  obtain ⟨ψ, hψ1⟩ := (Algebra.isLinearlySplit_iff_exists_apply_one_eq_one K L).mp hK_split
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  have hden : ∀ y ∈ s, ∃ d : nonZeroDivisors R, ∃ a : R,
      algebraMap R K a = (d : R) • ψ (algebraMap S L y) := by
    intro y _
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors R) (ψ (algebraMap S L y))
    exact ⟨d, a, by rw [Algebra.smul_def, mul_comm]; exact hd.symm⟩
  let c : R :=
    ∏ y ∈ s.attach, ((Classical.choose (hden y.val y.property) : nonZeroDivisors R) : R)
  have hc_ne : c ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun y _ ↦ ?_
    exact nonZeroDivisors.ne_zero (Classical.choose (hden y.val y.property)).property
  have hψ_smul (r : R) (y : S) :
      ψ (algebraMap S L (r • y)) = algebraMap R K r * ψ (algebraMap S L y) := by
    rw [Algebra.smul_def, map_mul, ← hKL_alg r, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hrange : ∀ y : S, ∃ a : R, algebraMap R K a = c • ψ (algebraMap S L y) := by
    intro y
    have hy : y ∈ Submodule.span R (s : Set S) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro u hu
      let d₀ := Classical.choose (hden u hu)
      obtain ⟨a₀, ha₀⟩ := Classical.choose_spec (hden u hu)
      have hdvd : (d₀ : R) ∣ c :=
        Finset.dvd_prod_of_mem _ (Finset.mem_attach s ⟨u, hu⟩)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q * a₀, ?_⟩
      have ha₀' : algebraMap R K a₀ = (d₀ : R) • ψ (algebraMap S L u) := ha₀
      rw [map_mul, ha₀', hq, Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      exact ⟨a₁ + a₂, by rw [map_add, map_add, map_add, smul_add, ha₁, ha₂]⟩
    · rintro r u _ ⟨a, ha⟩
      refine ⟨r * a, ?_⟩
      rw [map_mul, ha, hψ_smul r u]
      simp [Algebra.smul_def]
      ring
  let φ : S →ₗ[R] R :=
    { toFun := fun y ↦ Classical.choose (hrange y)
      map_add' := fun y₁ y₂ ↦ by
        apply IsFractionRing.injective R K
        have h12 := Classical.choose_spec (hrange (y₁ + y₂))
        have h1 := Classical.choose_spec (hrange y₁)
        have h2 := Classical.choose_spec (hrange y₂)
        calc algebraMap R K (Classical.choose (hrange (y₁ + y₂)))
            = c • ψ (algebraMap S L (y₁ + y₂)) := h12
          _ = c • ψ (algebraMap S L y₁) + c • ψ (algebraMap S L y₂) := by
              rw [map_add, map_add, smul_add]
          _ = algebraMap R K (Classical.choose (hrange y₁)) +
                algebraMap R K (Classical.choose (hrange y₂)) := by
              rw [h1, h2]
          _ = algebraMap R K (Classical.choose (hrange y₁) + Classical.choose (hrange y₂)) :=
              (map_add _ _ _).symm
      map_smul' := fun r y ↦ by
        apply IsFractionRing.injective R K
        have h1 := Classical.choose_spec (hrange (r • y))
        have h2 := Classical.choose_spec (hrange y)
        rw [RingHom.id_apply, smul_eq_mul, map_mul, h1, h2, hψ_smul r y]
        simp [Algebra.smul_def]
        ring }
  have hφ1 : φ 1 = c := by
    apply IsFractionRing.injective R K
    change algebraMap R K (Classical.choose (hrange 1)) = algebraMap R K c
    rw [Classical.choose_spec (hrange 1), map_one, hψ1, Algebra.smul_def, mul_one]
  -- Apply Hochster's Monomial Equivalence!
  refine isLinearlySplit_of_notMem_pow_succ hx hgen fun t hmem ↦ ?_
  have hcm : Module.IsBalancedBigCohenMacaulay R R :=
    IsRegularLocalRing.isBalancedBigCohenMacaulay_self
  have : CharP S p := charP_of_injective_ringHom hinj p
  have hφ_mem : ∀ J : Ideal R, ∀ u ∈ J.map (algebraMap R S), φ u ∈ J := by
    intro J u hu
    have hu' : u ∈ J • (⊤ : Submodule R S) := by
      rw [Ideal.smul_top_eq_map]
      exact hu
    refine Submodule.smul_induction_on hu' ?_
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact J.add_mem h₁ h₂)
    intro r hr y _
    rw [map_smul, smul_eq_mul]
    exact J.mul_mem_right (φ y) hr
  have hc_mem_pow (e : ℕ) : c ∈ maximalIdeal R ^ (p ^ e) := by
    have hpow_mem : algebraMap R S ((x.prod ^ t) ^ (p ^ e)) ∈
        (Ideal.ofList ((x.map (· ^ (p ^ e))).map (· ^ (t + 1)))).map (algebraMap R S) := by
      have h_ind : ∀ u ∈ (Ideal.ofList (x.map (· ^ (t + 1)))).map (algebraMap R S),
          u ^ (p ^ e) ∈
            (Ideal.ofList ((x.map (· ^ (p ^ e))).map (· ^ (t + 1)))).map (algebraMap R S) := by
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨a, ha, rfl⟩
          rw [← map_pow]
          apply Ideal.mem_map_of_mem
          change a ∈ Ideal.span { z : R | z ∈ x.map (· ^ (t + 1)) } at ha
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
          · intro z hz
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
            rw [← pow_mul, mul_comm (t + 1), pow_mul]
            exact Ideal.subset_span (List.mem_map.mpr ⟨b ^ (p ^ e),
              List.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩)
          · rw [zero_pow (pow_ne_zero e hp.ne_zero)]
            exact Ideal.zero_mem _
          · intro u₁ u₂ _ _ hu₁ hu₂
            rw [add_pow_char_pow]
            exact Ideal.add_mem _ hu₁ hu₂
          · intro r u₁ _ hu₁
            rw [smul_eq_mul, mul_pow]
            exact Ideal.mul_mem_left _ _ hu₁
        · rw [zero_pow (pow_ne_zero e hp.ne_zero)]
          exact Ideal.zero_mem _
        · intro u₁ u₂ _ _ hu₁ hu₂
          rw [add_pow_char_pow]
          exact Ideal.add_mem _ hu₁ hu₂
        · intro y u₁ _ hu₁
          rw [smul_eq_mul, mul_pow]
          exact Ideal.mul_mem_left _ _ hu₁
      rw [map_pow]
      exact h_ind _ hmem
    have hφ_apply : φ (algebraMap R S ((x.prod ^ t) ^ (p ^ e))) ∈
        Ideal.ofList ((x.map (· ^ (p ^ e))).map (· ^ (t + 1))) :=
      hφ_mem _ _ hpow_mem
    have hsmul_eq : φ (algebraMap R S ((x.prod ^ t) ^ (p ^ e))) =
        ((x.map (· ^ (p ^ e))).prod ^ t) • c := by
      have hprod : ∀ l : List R, (l.map (· ^ (p ^ e))).prod = l.prod ^ (p ^ e) := fun l ↦ by
        induction l with
        | nil => simp
        | cons a l ihl => simp [ihl, mul_pow]
      rw [hprod x, ← pow_mul, ← pow_mul, mul_comm (p ^ e) t, ← hφ1, ← map_smul,
        Algebra.smul_def, mul_one]
    rw [hsmul_eq] at hφ_apply
    have hxe : IsListSystemOfParameters R (x.map (· ^ (p ^ e))) :=
      hx.map_pow (pow_ne_zero e hp.ne_zero)
    have hc_in := (hcm.prod_pow_smul_mem_map_pow_succ_iff hxe t c).mp
      (by simpa [Ideal.smul_top_eq_map] using hφ_apply)
    rw [Ideal.smul_top_eq_map] at hc_in
    change c ∈ Ideal.map (algebraMap R R) _ at hc_in
    rw [Algebra.algebraMap_self, Ideal.map_id] at hc_in
    have hle : Ideal.ofList (x.map (· ^ (p ^ e))) ≤ maximalIdeal R ^ (p ^ e) := by
      change Ideal.span { z : R | z ∈ x.map (· ^ (p ^ e)) } ≤ maximalIdeal R ^ (p ^ e)
      rw [Ideal.span_le]
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hr_mem : r ∈ maximalIdeal R := by
        rw [← hgen]
        exact Ideal.subset_span hr
      exact Ideal.pow_mem_pow hr_mem (p ^ e)
    exact hle hc_in
  have hc_inf : c ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    have hle : n ≤ p ^ n := Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)
    exact Ideal.pow_le_pow_right hle (hc_mem_pow n)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hc_inf
  exact hc_ne (Ideal.mem_bot.mp hc_inf)

end EqualCharP

/-! ### Section 6: Master Reduction to Complete Mixed-Characteristic Regular Local Domains -/

section MasterReduction

/-- To prove André's Direct Summand Theorem in full generality (`{R : Type u} {S : Type v}`), it
suffices to prove it for complete regular local domains `R : Type u` of mixed characteristic
`(0, p)` (`CharZero R`, `Fact p.Prime`, `CharP (ResidueField R) p`) and finite domain extensions
`S : Type u`. -/
theorem isLinearlySplit_of_complete_mixedChar {R : Type u} {S : Type v}
    [CommRing R] [IsRegularRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (hmixed : ∀ (A B : Type u) [CommRing A] [IsRegularLocalRing A]
      [IsAdicComplete (maximalIdeal A) A] [CharZero A]
      (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p]
      [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B],
      Function.Injective (algebraMap A B) → Algebra.IsLinearlySplit A B) :
    Algebra.IsLinearlySplit R S := by
  -- Step 1: Global regular → regular local at every maximal ideal `𝔪`.
  refine isLinearlySplit_of_forall_localization_atMaximal fun 𝔪 _ ↦ ?_
  have : IsRegularLocalRing (Localization.AtPrime 𝔪) :=
    IsRegularRing.isRegularLocalRing_localization 𝔪
  have hinj_loc : Function.Injective
      (algebraMap (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪 ⊗[R] S)) :=
    algebraMap_baseChange_injective_of_flat hinj
  -- Step 2: Regular local → complete regular local via `AdicCompletion`.
  let R₀ := Localization.AtPrime 𝔪
  let S₀ := R₀ ⊗[R] S
  have : Module.Finite R₀ S₀ := inferInstance
  have : Module.FinitePresentation R₀ S₀ := Module.finitePresentation_of_finite R₀ S₀
  let Rhat := AdicCompletion (maximalIdeal R₀) R₀
  have : IsRegularLocalRing Rhat := inferInstance
  have : IsAdicComplete (maximalIdeal Rhat) Rhat := inferInstance
  refine isLinearlySplit_of_faithfullyFlat (A := Rhat) ?_
  have hinj_hat : Function.Injective (algebraMap Rhat (Rhat ⊗[R₀] S₀)) :=
    algebraMap_baseChange_injective_of_flat hinj_loc
  -- Step 3: Reduce `Rhat ⊗[R₀] S₀` to same universe `u` and to a domain quotient.
  refine isLinearlySplit_of_same_univ hinj_hat fun S₁ _ _ _ hinj₁ ↦ ?_
  refine isLinearlySplit_of_isDomain_quotient hinj₁ fun Q _ hQcomap ↦ ?_
  have : Module.Finite Rhat (S₁ ⧸ Q) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ Rhat Q).toLinearMap
      Ideal.Quotient.mk_surjective
  have hinjQ : Function.Injective (algebraMap Rhat (S₁ ⧸ Q)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hmem : r ∈ Q.comap (algebraMap Rhat S₁) := by
      simpa [Ideal.Quotient.algebraMap_eq] using Ideal.Quotient.eq_zero_iff_mem.mp hr
    rw [hQcomap] at hmem
    exact Ideal.mem_bot.mp hmem
  -- Step 4: Trichotomy on `(ringChar Rhat, ringChar (ResidueField Rhat))`.
  rcases CharP.char_is_prime_or_zero Rhat (ringChar Rhat) with hpR | h0R
  · -- Equal characteristic `p`.
    have : Fact (ringChar Rhat).Prime := ⟨hpR⟩
    have : CharP Rhat (ringChar Rhat) := ringChar.charP Rhat
    exact isLinearlySplit_of_charP (ringChar Rhat) hinjQ
  · -- `CharZero Rhat`: check residue characteristic!
    have : CharP Rhat 0 := h0R ▸ ringChar.charP Rhat
    have : CharZero Rhat := CharP.charP_to_charZero Rhat
    rcases CharP.char_is_prime_or_zero (ResidueField Rhat)
        (ringChar (ResidueField Rhat)) with hpk | h0k
    · -- Mixed characteristic `(0, p)`!
      have : Fact (ringChar (ResidueField Rhat)).Prime := ⟨hpk⟩
      have : CharP (ResidueField Rhat) (ringChar (ResidueField Rhat)) :=
        ringChar.charP (ResidueField Rhat)
      exact hmixed Rhat (S₁ ⧸ Q) (ringChar (ResidueField Rhat)) hinjQ
    · -- Equal characteristic `0` (`Algebra ℚ Rhat`)!
      have : CharP (ResidueField Rhat) 0 := h0k ▸ ringChar.charP _
      have : CharZero (ResidueField Rhat) := CharP.charP_to_charZero _
      let hQR : ℚ →+* Rhat := IsLocalization.lift (M := nonZeroDivisors ℤ)
        (g := Int.castRingHom Rhat) fun y ↦ by
          by_contra hnu
          have hy0 : (y : ℤ) ≠ 0 := nonZeroDivisors.ne_zero y.property
          have hmem : (Int.castRingHom Rhat (y : ℤ)) ∈ maximalIdeal Rhat :=
            (IsLocalRing.mem_maximalIdeal _).mpr hnu
          have h0 : IsLocalRing.residue Rhat (Int.castRingHom Rhat (y : ℤ)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          have hne : (y : ResidueField Rhat) ≠ 0 := Int.cast_ne_zero.mpr hy0
          rw [Int.coe_castRingHom, map_intCast] at h0
          exact hne h0
      let : Algebra ℚ Rhat := hQR.toAlgebra
      exact IsRegularLocalRing.isLinearlySplit_of_ratAlgebra Rhat (S₁ ⧸ Q) hinjQ

end MasterReduction

end DirectSummand

