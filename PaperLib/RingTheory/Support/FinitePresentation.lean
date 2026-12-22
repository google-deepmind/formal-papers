module

public import PaperLib.Topology.Sets.SpecializationClosure.Thomason
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Module

import PaperLib.RingTheory.Support.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Matrix
import TauCeti.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# Finite Presentation, Hom Supports, and Thomason Subsets of Prime Spectra

This module develops the interaction between finite presentation of modules, supports and
associated primes of homomorphism modules, Fitting ideals, and Thomason subsets of prime spectra
$\mathrm{Spec}(R)$ over commutative rings.

1. **Support and associated primes of $\mathrm{Hom}_R(M, N)$**:
   For a finitely presented $R$-module $M$ and any $R$-module $N$, localization commutes with
   $\mathrm{Hom}_R(M, N)$, yielding
   $\mathrm{Supp}_R(\mathrm{Hom}_R(M, N)) \subseteq \mathrm{Supp}_R(M) \cap \mathrm{Supp}_R(N)$
   with equality whenever $M$ is also flat (`Module.support_linearMap_subset`,
   `Module.support_linearMap_of_finitePresentation_of_flat`), and similarly for the dual module
   `Module.Dual R M`. Assuming only that $M$ is finite over an arbitrary commutative ring $R$,
   both the weakly associated primes and the strict point-annihilator (Bourbaki) associated primes
   of $\mathrm{Hom}_R(M, N)$ lie in those of $N$ intersected with $\mathrm{Supp}_R(M)$
   (`Module.associatedPrimes_linearMap_subset`,
   `Module.mem_support_and_exists_colon_singleton_eq_of_linearMap`,
   `Module.mem_support_and_exists_injective_linearMap_of_linearMap`). When $R$ is Noetherian and
   $M$ is finite, equality holds (`Module.associatedPrimes_linearMap`) and
   $\mathrm{Hom}_R(M, N) = 0$ if and only if $\mathrm{Supp}_R(M)$ and $\mathrm{Ass}_R(N)$ are
   disjoint (`Module.subsingleton_linearMap_iff_disjoint_support_associatedPrimes`).

2. **Fitting ideals and Thomason characterization on $\mathrm{Spec}(R)$**:
   For any finitely presented $R$-module $M$, every Fitting ideal $\mathrm{Fitt}_k(M)$ is finitely
   generated (`TauCeti.fittingIdeal_fg`). Since
   $\mathrm{Supp}_R(M) = V(\mathrm{Fitt}_0(M))$, the complement $(\mathrm{Supp}_R(M))^c$ is
   retrocompact and quasi-compact, so $\mathrm{Supp}_R(M)$ is both constructible and a Thomason
   subset of $\mathrm{Spec}(R)$ (`Module.isRetrocompact_compl_support`,
   `Module.isCompact_compl_support`, `Module.isConstructible_support`,
   `Module.isThomasonSubset_support`). Globally on $\mathrm{Spec}(R)$, Thomason subsets are
   characterized as unions of vanishing loci of finitely generated ideals
   (`PrimeSpectrum.isThomasonSubset_iff_exists_iUnion_zeroLocus_fg`) and as supports of direct sums
   of finitely presented $R$-modules
   (`Module.isThomasonSubset_iff_exists_directSum_finitePresentation_support_eq`); over a
   Noetherian ring, Thomason subsets, specialization-stable subsets, and module supports coincide
   (`PrimeSpectrum.isThomasonSubset_tfae`).

3. **Non-Noetherian separation witness**:
   On the infinite-variable polynomial ring $\mathbb{Q}[X_0, X_1, \dots]$ (`MvPolynomial ℕ ℚ`), the
   maximal ideal $\mathfrak{m} = \ker(\mathrm{eval}_0)$ defines a cyclic module $R / \mathfrak{m}$
   whose support $\{\mathfrak{m}\}$ is closed in $\mathrm{Spec}(R)$ yet not a Thomason subset,
   certifying that $R / \mathfrak{m}$ is finitely generated but not finitely presented
   (`MvPolynomial.not_isThomasonSubset_support_quotient_ker_eval_zero_nat_rat`,
   `MvPolynomial.not_finitePresentation_quotient_ker_eval_zero_nat_rat`,
   `Module.exists_finite_isClosed_support_and_not_isThomasonSubset`).

## Main declarations

- `Module.support_linearMap_subset`, `Module.support_dual_subset`: upper bounds on supports of
  homomorphism and dual modules from a finitely presented source.
- `Module.support_linearMap_of_finitePresentation_of_flat`,
  `Module.support_dual_of_finitePresentation_of_flat`: exact support formulas when the finitely
  presented source is flat.
- `Module.associatedPrimes_linearMap_subset`,
  `Module.mem_support_and_exists_colon_singleton_eq_of_linearMap`,
  `Module.mem_support_and_exists_injective_linearMap_of_linearMap`: inclusion
  $\mathrm{Ass}_R(\mathrm{Hom}_R(M, N)) \subseteq \mathrm{Ass}_R(N) \cap \mathrm{Supp}_R(M)$ for
  finite $M$ over any commutative ring, both for radical colon primes (`associatedPrimes`) and for
  strict point-annihilator and $R / \mathfrak{p}$-embedding associated primes.
- `Module.isAssociatedPrime_linearMap_iff`, `Module.isAssociatedPrime_linearMap_iff_mem_support`,
  `Module.associatedPrimes_linearMap`,
  `Module.subsingleton_linearMap_iff_disjoint_support_associatedPrimes`: Bourbaki / Stacks Tag 0ATK
  description of associated primes and vanishing of $\mathrm{Hom}_R(M, N)$ over a Noetherian ring.
- `Module.isRetrocompact_compl_support`, `Module.isCompact_compl_support`,
  `Module.isConstructible_support`, `Module.isThomasonSubset_support`: Stacks Tag 051B topological
  finiteness properties of the support of a finitely presented module.
- `PrimeSpectrum.isThomasonSubset_iff_exists_iUnion_zeroLocus_fg`,
  `Module.isThomasonSubset_iff_exists_directSum_finitePresentation_support_eq`,
  `PrimeSpectrum.isThomasonSubset_tfae`: Thomason characterizations of module supports on
  $\mathrm{Spec}(R)$.
- `MvPolynomial.isMaximal_ker_eval_zero`, `MvPolynomial.support_quotient_ker_eval_zero`,
  `MvPolynomial.not_isThomasonSubset_support_quotient_ker_eval_zero`,
  `MvPolynomial.not_finitePresentation_quotient_ker_eval_zero`,
  `MvPolynomial.isMaximal_ker_eval_zero_nat_rat`,
  `MvPolynomial.support_quotient_ker_eval_zero_nat_rat`,
  `MvPolynomial.not_isThomasonSubset_support_quotient_ker_eval_zero_nat_rat`,
  `MvPolynomial.not_finitePresentation_quotient_ker_eval_zero_nat_rat`,
  `Module.exists_finite_isClosed_support_and_not_isThomasonSubset`: non-Noetherian separation
  witnesses between closed finite-module supports and Thomason subsets.
-/

public section

open DirectSum TensorProduct Topology

universe u

/-! ### Support and associated primes of homomorphism modules -/

namespace Module

section HomSupport

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If $M$ is a finitely presented $R$-module and $N$ is an arbitrary $R$-module, then
$\mathrm{Supp}_R(\mathrm{Hom}_R(M, N)) \subseteq \mathrm{Supp}_R(M) \cap \mathrm{Supp}_R(N)$. -/
theorem support_linearMap_subset [Module.FinitePresentation R M] :
    Module.support R (M →ₗ[R] N) ⊆ Module.support R M ∩ Module.support R N := by
  intro p hp
  rw [Module.mem_support_iff,
    (Module.FinitePresentation.linearEquivMap p.asIdeal.primeCompl
      (M := M) (N := N)).nontrivial_congr] at hp
  refine ⟨?_, ?_⟩
  · rw [Module.mem_support_iff, ← not_subsingleton_iff_nontrivial]
    intro hsub
    exact not_subsingleton_iff_nontrivial.mpr hp inferInstance
  · rw [Module.mem_support_iff, ← not_subsingleton_iff_nontrivial]
    intro hsub
    exact not_subsingleton_iff_nontrivial.mpr hp inferInstance

/-- If $M$ is a finitely presented $R$-module, then the support of its dual module
$\mathrm{Hom}_R(M, R)$ is contained in $\mathrm{Supp}_R(M)$. -/
theorem support_dual_subset [Module.FinitePresentation R M] :
    Module.support R (Module.Dual R M) ⊆ Module.support R M :=
  (support_linearMap_subset (R := R) (M := M) (N := R)).trans Set.inter_subset_left

/-- If $M$ is a finitely presented flat $R$-module and $N$ is an arbitrary $R$-module, then
$\mathrm{Supp}_R(\mathrm{Hom}_R(M, N)) = \mathrm{Supp}_R(M) \cap \mathrm{Supp}_R(N)$. -/
theorem support_linearMap_of_finitePresentation_of_flat
    [Module.FinitePresentation R M] [Module.Flat R M] :
    Module.support R (M →ₗ[R] N) = Module.support R M ∩ Module.support R N := by
  refine Set.Subset.antisymm support_linearMap_subset ?_
  rintro p ⟨hpM, hpN⟩
  let S := p.asIdeal.primeCompl
  let Rₚ := Localization S
  let Mₚ := LocalizedModule S M
  let Nₚ := LocalizedModule S N
  have : IsLocalRing Rₚ := inferInstanceAs (IsLocalRing (Localization.AtPrime p.asIdeal))
  have : Module.Flat Rₚ Mₚ := Module.Flat.of_linearEquiv (LocalizedModule.equivTensorProduct S M)
  have : Module.Free Rₚ Mₚ := Module.free_of_flat_of_isLocalRing
  rw [Module.mem_support_iff] at hpM hpN ⊢
  rw [(Module.FinitePresentation.linearEquivMapExtendScalars S (M := M) (N := N)).nontrivial_congr]
  let b := Module.Free.chooseBasis Rₚ Mₚ
  obtain ⟨i₀⟩ := b.index_nonempty
  obtain ⟨y, hy⟩ := exists_ne (0 : Nₚ)
  classical
  refine ⟨b.constr Rₚ (fun _ ↦ y), 0, fun h ↦ hy ?_⟩
  simpa using congr($h (b i₀))

/-- If $M$ is a finitely presented flat $R$-module, then the support of its dual module
$\mathrm{Hom}_R(M, R)$ equals $\mathrm{Supp}_R(M)$. -/
theorem support_dual_of_finitePresentation_of_flat
    [Module.FinitePresentation R M] [Module.Flat R M] :
    Module.support R (Module.Dual R M) = Module.support R M := by
  have hR : Module.support R R = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ by
      rw [Module.support_of_algebra, PrimeSpectrum.mem_zeroLocus]
      intro r hr
      have hr0 : r = 0 := RingHom.mem_ker.mp hr
      exact hr0 ▸ p.asIdeal.zero_mem
  change Module.support R (M →ₗ[R] R) = Module.support R M
  rw [support_linearMap_of_finitePresentation_of_flat, hR, Set.inter_univ]

end HomSupport

section HomAssociatedPrimes

private lemma associatedPrimes_fin_pi_subset {R N : Type*} [CommSemiring R]
    [AddCommMonoid N] [Module R N] :
    ∀ n : ℕ, associatedPrimes R (Fin n → N) ⊆ associatedPrimes R N
  | 0 => by
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.empty_subset _
  | n + 1 => by
    have heq := LinearEquiv.AssociatedPrimes.eq
      ((Fin.consLinearEquiv R (fun _ : Fin (n + 1) ↦ N)).symm)
    rw [heq, associatedPrimes.prod]
    exact Set.union_subset Set.Subset.rfl (associatedPrimes_fin_pi_subset n)

private lemma annihilator_le_annihilator_linearMap {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    Module.annihilator R M ≤ Module.annihilator R (M →ₗ[R] N) := by
  intro r hr
  rw [Module.mem_annihilator] at hr ⊢
  intro f
  ext m
  calc
    (r • f) m = r • f m := rfl
    _ = f (r • m) := (f.map_smul r m).symm
    _ = 0 := by rw [hr m, map_zero]

/-- For any finite $R$-module $M$ and arbitrary $R$-module $N$ over a commutative ring $R$,
every associated prime of $\mathrm{Hom}_R(M, N)$ is an associated prime of $N$ lying in the image
of $\mathrm{Supp}_R(M)$. -/
theorem associatedPrimes_linearMap_subset {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] :
    associatedPrimes R (M →ₗ[R] N) ⊆
      associatedPrimes R N ∩ PrimeSpectrum.asIdeal '' Module.support R M := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R M
  let ev : (M →ₗ[R] N) →ₗ[R] (Fin n → N) :=
    LinearMap.pi fun i ↦ LinearMap.applyₗ (φ (Pi.single i 1))
  have hev : Function.Injective ev := by
    intro f₁ f₂ h
    apply LinearMap.ext
    intro m
    obtain ⟨x, rfl⟩ := hφ m
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by
      ext j
      simp [Pi.single_apply]
    rw [hx, map_sum φ, map_sum f₁, map_sum f₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φ.map_smul, f₁.map_smul, f₂.map_smul]
    exact congr_arg (x i • ·) (congr_fun h i)
  intro p hp
  have hpN : p ∈ associatedPrimes R N :=
    associatedPrimes_fin_pi_subset n (associatedPrimes.subset_of_injective hev hp)
  have hann : Module.annihilator R M ≤ p :=
    annihilator_le_annihilator_linearMap.trans
      ((Submodule.annihilator_top (R := R) (M := M →ₗ[R] N)).symm.trans_le hp.annihilator_le)
  refine ⟨hpN, ⟨⟨p, hp.isPrime⟩, Module.mem_support_iff_of_finite.mpr hann, rfl⟩⟩

/-- For any finite $R$-module $M$ and arbitrary $R$-module $N$ over a commutative ring $R$, if a
prime ideal $\mathfrak{p}$ is the point annihilator $(0 :_R \{f\})$ of a linear map
$f : M \to_R N$, then $\mathfrak{p} \in \mathrm{Supp}_R(M)$ and $\mathfrak{p} = (0 :_R \{y\})$ for
some element $y \in N$. -/
theorem mem_support_and_exists_colon_singleton_eq_of_linearMap {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    {p : Ideal R} [hp : p.IsPrime] {f : M →ₗ[R] N}
    (hf : (⊥ : Submodule R (M →ₗ[R] N)).colon {f} = p) :
    (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R M ∧
      ∃ y : N, (⊥ : Submodule R N).colon {y} = p := by
  have hann : Module.annihilator R M ≤ p := by
    rw [← hf]
    intro r hr
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact Module.mem_annihilator.mp (annihilator_le_annihilator_linearMap hr) f
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hcolon :
      (⊥ : Submodule R (M →ₗ[R] N)).colon {f} =
        s.inf fun m ↦ (⊥ : Submodule R N).colon {f m} := by
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, Submodule.mem_finsetInf]
    refine ⟨fun h m _ ↦ DFunLike.congr_fun h m, fun h ↦ ?_⟩
    have hker : (s : Set M) ⊆ LinearMap.ker (r • f) := fun m hm ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.smul_apply]
      exact h m hm
    exact LinearMap.ker_eq_top.mp (top_unique (hs ▸ Submodule.span_le.mpr hker))
  have hinf : (s.inf fun m ↦ (⊥ : Submodule R N).colon {f m}) = p := hcolon.symm.trans hf
  obtain ⟨m, -, hm⟩ := Ideal.eq_inf_of_isPrime_inf (hinf.symm ▸ hp)
  exact ⟨Module.mem_support_iff_of_finite.mpr hann, f m, hm.trans hinf⟩

/-- For any finite $R$-module $M$ and arbitrary $R$-module $N$ over a commutative ring $R$, if a
prime ideal $\mathfrak{p}$ admits an injective $R$-linear map
$R / \mathfrak{p} \to_R \mathrm{Hom}_R(M, N)$, then $\mathfrak{p} \in \mathrm{Supp}_R(M)$ and there
exists an injective $R$-linear map $R / \mathfrak{p} \to_R N$. -/
theorem mem_support_and_exists_injective_linearMap_of_linearMap {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    {p : Ideal R} [hp : p.IsPrime] {φ : R ⧸ p →ₗ[R] (M →ₗ[R] N)}
    (hφ : Function.Injective φ) :
    (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R M ∧
      ∃ ψ : R ⧸ p →ₗ[R] N, Function.Injective ψ := by
  have hf : (⊥ : Submodule R (M →ₗ[R] N)).colon {φ 1} = p := by
    ext r
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← φ.map_smul, map_eq_zero_iff φ hφ,
      Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨hpM, y, hy⟩ := mem_support_and_exists_colon_singleton_eq_of_linearMap hf
  have hker : p = LinearMap.ker (LinearMap.toSpanSingleton R N y) := by
    ext r
    rw [← hy, Submodule.mem_colon_singleton, Submodule.mem_bot, LinearMap.mem_ker,
      LinearMap.toSpanSingleton_apply]
  exact ⟨hpM, p.liftQ (LinearMap.toSpanSingleton R N y) hker.le,
    LinearMap.ker_eq_bot.mp (p.ker_liftQ_eq_bot' (LinearMap.toSpanSingleton R N y) hker)⟩

/-- Over a Noetherian commutative ring $R$, for a finite $R$-module $M$ and an arbitrary
$R$-module $N$, an ideal $\mathfrak{p}$ is an associated prime of $\mathrm{Hom}_R(M, N)$ if and
only if $\mathfrak{p}$ is an associated prime of $N$ and $\mathrm{Ann}_R(M) \le \mathfrak{p}$. -/
theorem isAssociatedPrime_linearMap_iff {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    {p : Ideal R} :
    IsAssociatedPrime p (M →ₗ[R] N) ↔ IsAssociatedPrime p N ∧ Module.annihilator R M ≤ p := by
  constructor
  · intro hp
    obtain ⟨hpN, ⟨q, hq, rfl⟩⟩ := associatedPrimes_linearMap_subset hp
    exact ⟨hpN, Module.mem_support_iff_of_finite.mp hq⟩
  · rintro ⟨hpN, hann⟩
    have hp : p.IsPrime := hpN.isPrime
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    let S := p.primeCompl
    let Rₚ := Localization S
    let Mₚ := LocalizedModule S M
    let Nₚ := LocalizedModule S N
    have : IsLocalRing Rₚ := IsLocalization.AtPrime.isLocalRing Rₚ p
    have : IsNoetherianRing Rₚ := IsLocalization.isNoetherianRing S Rₚ inferInstance
    rw [← AssociatedPrimes.mem_iff,
      ← LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule (Rₚ := Rₚ)
        (LocalizedModule.mkLinearMap S (M →ₗ[R] N)) (IsNoetherian.noetherian p)]
    have heq := LinearEquiv.AssociatedPrimes.eq
      ((Module.FinitePresentation.linearEquivMapExtendScalars S
        (M := M) (N := N)).restrictScalars Rₚ)
    change IsLocalRing.maximalIdeal Rₚ ∈ associatedPrimes Rₚ (LocalizedModule S (M →ₗ[R] N))
    rw [heq]
    have hpN' : IsLocalRing.maximalIdeal Rₚ ∈ associatedPrimes Rₚ Nₚ :=
      (LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule (Rₚ := Rₚ)
        (LocalizedModule.mkLinearMap S N) (IsNoetherian.noetherian p)).mpr hpN
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hpN'
    obtain ⟨hm_prime, j, hj⟩ := hpN'
    have hpM : (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R M :=
      Module.mem_support_iff_of_finite.mpr hann
    rw [Module.mem_support_iff] at hpM
    let k := IsLocalRing.ResidueField Rₚ
    have : Nontrivial (k ⊗[Rₚ] Mₚ) := by
      rw [← not_subsingleton_iff_nontrivial, IsLocalRing.subsingleton_tensorProduct]
      exact not_subsingleton_iff_nontrivial.mpr hpM
    let b := Module.Free.chooseBasis k (k ⊗[Rₚ] Mₚ)
    obtain ⟨i₀⟩ := b.index_nonempty
    let φk : k ⊗[Rₚ] Mₚ →ₗ[k] k := b.coord i₀
    have hφk : φk (b i₀) = 1 := by simp [φk]
    obtain ⟨m₀, hm₀⟩ := TensorProduct.mk_surjective Rₚ Mₚ k Ideal.Quotient.mk_surjective (b i₀)
    let φ : Mₚ →ₗ[Rₚ] (Rₚ ⧸ IsLocalRing.maximalIdeal Rₚ) :=
      φk.restrictScalars Rₚ ∘ₗ TensorProduct.mk Rₚ k Mₚ 1
    let f : Mₚ →ₗ[Rₚ] Nₚ := j ∘ₗ φ
    have hf_ne : f ≠ 0 := by
      intro hf0
      have h0 : f m₀ = 0 := by simp [hf0]
      have h1 : φ m₀ = 0 := hj (by simpa [f] using h0)
      have h2 : φk (b i₀) = 0 := by
        change φk (TensorProduct.mk Rₚ k Mₚ 1 m₀) = 0 at h1
        rwa [hm₀] at h1
      exact one_ne_zero (hφk.symm.trans h2)
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    refine ⟨hm_prime, f, (IsLocalRing.maximalIdeal.isMaximal Rₚ).eq_of_le ?_ ?_⟩
    · intro htop
      have h1 : (1 : Rₚ) ∈ (⊥ : Submodule Rₚ (Mₚ →ₗ[Rₚ] Nₚ)).colon {f} :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul, Submodule.mem_bot] at h1
      exact hf_ne h1
    · intro r hr
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      ext m
      have hr0 : algebraMap Rₚ k r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      have htmul : TensorProduct.mk Rₚ k Mₚ 1 (r • m) = 0 := by
        change (1 : k) ⊗ₜ[Rₚ] (r • m) = 0
        rw [← smul_tmul, Algebra.smul_def, mul_one, hr0, zero_tmul]
      have hφ_smul : φ (r • m) = 0 := by
        change φk (TensorProduct.mk Rₚ k Mₚ 1 (r • m)) = (0 : k)
        rw [htmul, map_zero]
      calc
        (r • f) m = j (φ (r • m)) := by
          rw [LinearMap.smul_apply, ← f.map_smul]
          rfl
        _ = 0 := by rw [hφ_smul, map_zero]

/-- Over a Noetherian commutative ring $R$, for a finite $R$-module $M$ and an arbitrary
$R$-module $N$, an ideal $\mathfrak{p}$ is an associated prime of $\mathrm{Hom}_R(M, N)$ if and
only if $\mathfrak{p}$ is an associated prime of $N$ and belongs to $\mathrm{Supp}_R(M)$. -/
theorem isAssociatedPrime_linearMap_iff_mem_support {R M N : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] {p : Ideal R} :
    IsAssociatedPrime p (M →ₗ[R] N) ↔
      IsAssociatedPrime p N ∧
        ∃ hp : p.IsPrime, (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R M := by
  rw [isAssociatedPrime_linearMap_iff]
  refine and_congr_right fun hpN ↦ ?_
  exact ⟨fun hann ↦ ⟨hpN.isPrime, Module.mem_support_iff_of_finite.mpr hann⟩,
    fun ⟨_, hmem⟩ ↦ Module.mem_support_iff_of_finite.mp hmem⟩

/-- **Bourbaki / Stacks Tag 0ATK**: over a Noetherian commutative ring $R$, for any finite
$R$-module $M$ and arbitrary $R$-module $N$,
$\mathrm{Ass}_R(\mathrm{Hom}_R(M, N)) = \mathrm{Ass}_R(N) \cap \mathrm{Supp}_R(M)$. -/
theorem associatedPrimes_linearMap {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] :
    associatedPrimes R (M →ₗ[R] N) =
      associatedPrimes R N ∩ PrimeSpectrum.asIdeal '' Module.support R M := by
  ext p
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_linearMap_iff_mem_support, Set.mem_inter_iff,
    AssociatedPrimes.mem_iff, Set.mem_image]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hp, hmem⟩
    exact ⟨⟨p, hp⟩, hmem, rfl⟩
  · rintro ⟨q, hmem, rfl⟩
    exact ⟨q.isPrime, hmem⟩

/-- Over a Noetherian commutative ring $R$, for any finite $R$-module $M$ and arbitrary
$R$-module $N$, $\mathrm{Hom}_R(M, N)$ is trivial if and only if $\mathrm{Supp}_R(M)$ and
$\mathrm{Ass}_R(N)$ are disjoint. -/
theorem subsingleton_linearMap_iff_disjoint_support_associatedPrimes {R M N : Type*}
    [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] :
    Subsingleton (M →ₗ[R] N) ↔
      Disjoint (PrimeSpectrum.asIdeal '' Module.support R M) (associatedPrimes R N) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm, ← associatedPrimes_linearMap]
  refine ⟨fun _ ↦ associatedPrimes.eq_empty_of_subsingleton, fun hemp ↦ ?_⟩
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  exact (associatedPrimes.nonempty R (M →ₗ[R] N)).ne_empty hemp

end HomAssociatedPrimes

end Module

/-! ### Fitting ideals and quasi-compact complements of supports -/

namespace Module

section FinitePresentationSupport

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Stacks Tag 051B**: for a finitely presented $R$-module $M$, the complement
$(\mathrm{Supp}_R(M))^c$ in $\mathrm{Spec}(R)$ is retrocompact. -/
theorem isRetrocompact_compl_support [Module.FinitePresentation R M] :
    IsRetrocompact (Module.support R M)ᶜ := by
  rw [support_eq_zeroLocus_fittingIdeal_zero]
  exact PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (TauCeti.fittingIdeal_fg 0)

/-- **Stacks Tag 051B**: for a finitely presented $R$-module $M$, the complement
$(\mathrm{Supp}_R(M))^c$ in $\mathrm{Spec}(R)$ is quasi-compact. -/
theorem isCompact_compl_support [Module.FinitePresentation R M] :
    IsCompact (Module.support R M)ᶜ :=
  (isRetrocompact_compl_support (R := R) (M := M)).isCompact

/-- For a finitely presented $R$-module $M$, $\mathrm{Supp}_R(M)$ is a constructible subset of
$\mathrm{Spec}(R)$. -/
theorem isConstructible_support [Module.FinitePresentation R M] :
    IsConstructible (Module.support R M) :=
  isConstructible_compl.mp
    ((isRetrocompact_compl_support (R := R) (M := M)).isConstructible
      (Module.isClosed_support (R := R) (M := M)).isOpen_compl)

/-- For a finitely presented $R$-module $M$, $\mathrm{Supp}_R(M)$ is a Thomason subset of
$\mathrm{Spec}(R)$. -/
theorem isThomasonSubset_support [Module.FinitePresentation R M] :
    PaperLib.TopologicalSpace.IsThomasonSubset (Module.support R M) :=
  PaperLib.TopologicalSpace.IsClosed.isThomasonSubset_of_isCompact_compl
    (Module.isClosed_support (R := R) (M := M))
    (isCompact_compl_support (R := R) (M := M))

end FinitePresentationSupport

end Module

/-! ### Thomason characterizations of supports on prime spectra -/

namespace PrimeSpectrum

/-- A subset $W \subseteq \mathrm{Spec}(R)$ of the prime spectrum of a commutative ring $R$ is a
Thomason subset if and only if it can be written as an indexed union of vanishing loci
$V(J_i)$ of finitely generated ideals $J_i \le R$. -/
theorem isThomasonSubset_iff_exists_iUnion_zeroLocus_fg {R : Type u} [CommRing R]
    {W : Set (PrimeSpectrum R)} :
    PaperLib.TopologicalSpace.IsThomasonSubset W ↔
      ∃ (ι : Type u) (J : ι → Ideal R), (∀ i, (J i).FG) ∧
        W = ⋃ i, PrimeSpectrum.zeroLocus (J i : Set R) := by
  constructor
  · intro hW
    let ι : Type u := {J : Ideal R // J.FG ∧ PrimeSpectrum.zeroLocus (J : Set R) ⊆ W}
    refine ⟨ι, Subtype.val, fun i ↦ i.property.1, Set.Subset.antisymm ?_
        (Set.iUnion_subset fun i ↦ i.property.2)⟩
    intro p hp
    obtain ⟨V, ⟨hVc, hVk⟩, hpV, hVW⟩ :=
      PaperLib.TopologicalSpace.isThomasonSubset_iff_forall_mem.mp hW p hp
    obtain ⟨J, hJfg, hJVc⟩ := isCompact_isOpen_iff_ideal.mp ⟨hVk, hVc.isOpen_compl⟩
    have hJV : PrimeSpectrum.zeroLocus (J : Set R) = V := compl_injective hJVc
    exact Set.mem_iUnion.mpr ⟨⟨J, hJfg, hJV ▸ hVW⟩, hJV ▸ hpV⟩
  · rintro ⟨ι, J, hJ, rfl⟩
    exact PaperLib.TopologicalSpace.isThomasonSubset_iUnion fun i ↦
      PaperLib.TopologicalSpace.IsClosed.isThomasonSubset_of_isCompact_compl
        (isClosed_zeroLocus (J i : Set R))
        (isRetrocompact_zeroLocus_compl_of_fg (hJ i)).isCompact

end PrimeSpectrum

namespace Module

/-- **Thomason's characterization of supports**: on $\mathrm{Spec}(R)$, a subset $W$ is a Thomason
subset if and only if $W$ is the support of a direct sum of finitely presented $R$-modules. -/
theorem isThomasonSubset_iff_exists_directSum_finitePresentation_support_eq {R : Type u}
    [CommRing R] {W : Set (PrimeSpectrum R)} :
    PaperLib.TopologicalSpace.IsThomasonSubset W ↔
      ∃ (ι : Type u) (M : ι → Type u) (_ : ∀ i, AddCommGroup (M i))
        (_ : ∀ i, Module R (M i)) (_ : ∀ i, Module.FinitePresentation R (M i)),
        Module.support R (⨁ i, M i) = W := by
  constructor
  · intro hW
    obtain ⟨ι, J, hJ, rfl⟩ := PrimeSpectrum.isThomasonSubset_iff_exists_iUnion_zeroLocus_fg.mp hW
    refine ⟨ι, fun i ↦ R ⧸ J i, inferInstance, inferInstance, fun i ↦ ?_, ?_⟩
    · refine Module.finitePresentation_of_surjective (J i).mkQ (Submodule.mkQ_surjective (J i)) ?_
      rw [Submodule.ker_mkQ]
      exact hJ i
    · rw [support_directSum]
      refine Set.iUnion_congr fun i ↦ ?_
      rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  · rintro ⟨ι, M, hadd, hmod, hfp, rfl⟩
    rw [support_directSum]
    exact PaperLib.TopologicalSpace.isThomasonSubset_iUnion fun i ↦ isThomasonSubset_support

end Module

namespace PrimeSpectrum

/-- Over a Noetherian commutative ring $R$, the following are equivalent for a subset
$W \subseteq \mathrm{Spec}(R)$:
1. $W$ is a Thomason subset;
2. $W$ is stable under specialization;
3. $W = \mathrm{Supp}_R(M)$ for some $R$-module $M$. -/
theorem isThomasonSubset_tfae {R : Type u} [CommRing R] [IsNoetherianRing R]
    {W : Set (PrimeSpectrum R)} :
    List.TFAE
      [PaperLib.TopologicalSpace.IsThomasonSubset W,
       StableUnderSpecialization W,
       ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M), Module.support R M = W] := by
  tfae_have 1 → 3
  | hW => by
    obtain ⟨ι, M, hadd, hmod, _, hsupp⟩ :=
      Module.isThomasonSubset_iff_exists_directSum_finitePresentation_support_eq.mp hW
    exact ⟨⨁ i, M i, inferInstance, inferInstance, hsupp⟩
  tfae_have 3 → 2
  | ⟨M, hadd, hmod, hMW⟩ => hMW ▸ Module.stableUnderSpecialization_support
  tfae_have 2 → 1
  | hW => PaperLib.TopologicalSpace.isThomasonSubset_iff_stableUnderSpecialization.mpr hW
  tfae_finish

end PrimeSpectrum

/-! ### Non-Noetherian separation between closed finite-module supports and Thomason subsets -/

namespace MvPolynomial

/-- Over any field $K$ and variable type $\sigma$, the kernel of evaluation at $0 : \sigma \to K$
in $K[X_\sigma]$ is a maximal ideal. -/
theorem isMaximal_ker_eval_zero {σ K : Type*} [Field K] :
    (RingHom.ker (MvPolynomial.eval (0 : σ → K))).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval (0 : σ → K))
    fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩

/-- Over any field $K$ and variable type $\sigma$, the support of the quotient of $K[X_\sigma]$ by
$\mathfrak{m} = \ker(\mathrm{eval}_0)$ is the singleton $\{\mathfrak{m}\}$. -/
theorem support_quotient_ker_eval_zero {σ K : Type*} [Field K] :
    Module.support (MvPolynomial σ K)
      (MvPolynomial σ K ⧸ RingHom.ker (MvPolynomial.eval (0 : σ → K))) =
      {⟨RingHom.ker (MvPolynomial.eval (0 : σ → K)), RingHom.ker_isPrime _⟩} := by
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  ext p
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff,
    PrimeSpectrum.ext_iff]
  exact ⟨fun hle ↦ (isMaximal_ker_eval_zero.eq_of_le p.isPrime.ne_top hle).symm,
    fun heq ↦ heq.symm.le⟩

/-- Over any field $K$ and infinite variable set $\sigma$, the singleton support of
$K[X_\sigma] / \ker(\mathrm{eval}_0)$ is closed in $\mathrm{Spec}(K[X_\sigma])$ yet is not a
Thomason subset. -/
theorem not_isThomasonSubset_support_quotient_ker_eval_zero {σ K : Type*} [Field K] [Infinite σ] :
    ¬ PaperLib.TopologicalSpace.IsThomasonSubset
      (Module.support (MvPolynomial σ K)
        (MvPolynomial σ K ⧸ RingHom.ker (MvPolynomial.eval (0 : σ → K)))) := by
  classical
  let R := MvPolynomial σ K
  let 𝔪 : Ideal R := RingHom.ker (MvPolynomial.eval (0 : σ → K))
  let p₀ : PrimeSpectrum R := ⟨𝔪, RingHom.ker_isPrime _⟩
  rw [support_quotient_ker_eval_zero]
  intro hT
  obtain ⟨V, ⟨hVc, hVk⟩, hp₀V, hVsub⟩ :=
    PaperLib.TopologicalSpace.isThomasonSubset_iff_forall_mem.mp hT p₀ (Set.mem_singleton p₀)
  have hVeq : V = {p₀} := Set.Subset.antisymm hVsub (Set.singleton_subset_iff.mpr hp₀V)
  subst hVeq
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp ⟨hVk, hVc.isOpen_compl⟩
  have hzero : PrimeSpectrum.zeroLocus (t : Set R) = {p₀} := compl_injective ht
  obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset (t.biUnion MvPolynomial.vars)
  let a : σ → K := Pi.single i₀ 1
  let q : PrimeSpectrum R := ⟨RingHom.ker (MvPolynomial.eval a), RingHom.ker_isPrime _⟩
  have hq_mem : q ∈ PrimeSpectrum.zeroLocus (t : Set R) := by
    intro f hf
    have hf₀ : MvPolynomial.eval (0 : σ → K) f = 0 := by
      have hp₀_mem : p₀ ∈ PrimeSpectrum.zeroLocus (t : Set R) := hzero ▸ Set.mem_singleton p₀
      exact RingHom.mem_ker.mp (hp₀_mem hf)
    have heval : MvPolynomial.eval a f = MvPolynomial.eval (0 : σ → K) f := by
      refine MvPolynomial.eval₂Hom_congr' rfl (fun j hj _ ↦ ?_) rfl
      have hne : j ≠ i₀ := fun hji ↦ hi₀ (Finset.mem_biUnion.mpr ⟨f, hf, hji ▸ hj⟩)
      exact Pi.single_eq_of_ne hne 1
    exact RingHom.mem_ker.mpr (heval.trans hf₀)
  have hqp₀ : q = p₀ := Set.mem_singleton_iff.mp (hzero ▸ hq_mem)
  have hX_mem : MvPolynomial.X i₀ ∈ 𝔪 := RingHom.mem_ker.mpr (by simp)
  have hX_q : MvPolynomial.X i₀ ∈ q.asIdeal := by rwa [hqp₀]
  have h10 : (1 : K) = 0 := by simpa [q, a] using RingHom.mem_ker.mp hX_q
  exact one_ne_zero h10

/-- Over any field $K$ and infinite variable set $\sigma$, the cyclic module
$K[X_\sigma] / \ker(\mathrm{eval}_0)$ is not finitely presented over $K[X_\sigma]$. -/
theorem not_finitePresentation_quotient_ker_eval_zero {σ K : Type*} [Field K] [Infinite σ] :
    ¬ Module.FinitePresentation (MvPolynomial σ K)
      (MvPolynomial σ K ⧸ RingHom.ker (MvPolynomial.eval (0 : σ → K))) :=
  fun hfp ↦ by
    have := hfp
    exact not_isThomasonSubset_support_quotient_ker_eval_zero
      (Module.isThomasonSubset_support (R := MvPolynomial σ K)
        (M := MvPolynomial σ K ⧸ RingHom.ker (MvPolynomial.eval (0 : σ → K))))

/-- In $\mathbb{Q}[X_0, X_1, \dots]$, the kernel $\mathfrak{m} = \ker(\mathrm{eval}_0)$ is a
maximal ideal. -/
theorem isMaximal_ker_eval_zero_nat_rat :
    (RingHom.ker (MvPolynomial.eval (0 : ℕ → ℚ))).IsMaximal :=
  isMaximal_ker_eval_zero

/-- On $R = \mathbb{Q}[X_0, X_1, \dots]$, the support of $R / \ker(\mathrm{eval}_0)$ is the
singleton $\{\ker(\mathrm{eval}_0)\}$. -/
theorem support_quotient_ker_eval_zero_nat_rat :
    Module.support (MvPolynomial ℕ ℚ)
      (MvPolynomial ℕ ℚ ⧸ RingHom.ker (MvPolynomial.eval (0 : ℕ → ℚ))) =
      {⟨RingHom.ker (MvPolynomial.eval (0 : ℕ → ℚ)), isMaximal_ker_eval_zero_nat_rat.isPrime⟩} :=
  support_quotient_ker_eval_zero

/-- On $R = \mathbb{Q}[X_0, X_1, \dots]$, the support of $R / \ker(\mathrm{eval}_0)$ is not a
Thomason subset of $\mathrm{Spec}(R)$. -/
theorem not_isThomasonSubset_support_quotient_ker_eval_zero_nat_rat :
    ¬ PaperLib.TopologicalSpace.IsThomasonSubset
      (Module.support (MvPolynomial ℕ ℚ)
        (MvPolynomial ℕ ℚ ⧸ RingHom.ker (MvPolynomial.eval (0 : ℕ → ℚ)))) :=
  not_isThomasonSubset_support_quotient_ker_eval_zero

/-- On $R = \mathbb{Q}[X_0, X_1, \dots]$, the cyclic quotient $R / \ker(\mathrm{eval}_0)$ is not a
finitely presented $R$-module. -/
theorem not_finitePresentation_quotient_ker_eval_zero_nat_rat :
    ¬ Module.FinitePresentation (MvPolynomial ℕ ℚ)
      (MvPolynomial ℕ ℚ ⧸ RingHom.ker (MvPolynomial.eval (0 : ℕ → ℚ))) :=
  not_finitePresentation_quotient_ker_eval_zero

end MvPolynomial

namespace Module

/-- Separation witness: there exist a nontrivial commutative ring $R$ and a finitely generated
$R$-module $M$ whose support $\mathrm{Supp}_R(M)$ is closed in $\mathrm{Spec}(R)$ yet is not a
Thomason subset. -/
theorem exists_finite_isClosed_support_and_not_isThomasonSubset :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (M : Type) (_ : AddCommGroup M)
      (_ : Module R M) (_ : Module.Finite R M),
      IsClosed (Module.support R M) ∧
        ¬ PaperLib.TopologicalSpace.IsThomasonSubset (Module.support R M) :=
  ⟨MvPolynomial ℕ ℚ, inferInstance, inferInstance,
    MvPolynomial ℕ ℚ ⧸ RingHom.ker (MvPolynomial.eval (0 : ℕ → ℚ)),
    inferInstance, inferInstance, inferInstance,
    Module.isClosed_support,
    MvPolynomial.not_isThomasonSubset_support_quotient_ker_eval_zero_nat_rat⟩

end Module

end
