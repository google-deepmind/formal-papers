module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support

import Mathlib.RingTheory.Ideal.MinimalPrime.Colon

/-!
# Weakly Associated Primes of Modules over Arbitrary Commutative Rings

This module develops Bourbaki's theory of **weakly associated primes** (*Commutative Algebra*,
Ch. IV, §1, Ex. 17; Stacks Project Tag 0546, Lemma 10.66.5) of submodules and modules over
arbitrary (not necessarily Noetherian) commutative semirings and commutative rings, modeled
directly alongside Mathlib's `Submodule.IsAssociatedPrime`, `IsAssociatedPrime`, and
`associatedPrimes`:

- **Definitions and invariance**: an ideal $\mathfrak{p} \le R$ is weakly associated to a submodule
  $N \le M$ if $\mathfrak{p}$ is a minimal prime over the colon ideal $(N :_R \{x\})$ for some
  $x \in M$, and weakly associated to the module $M$ if $\mathfrak{p}$ is a minimal prime over the
  element annihilator $(0 :_R \{x\}) = \mathrm{Ann}_R(R \cdot x)$ for some $x \in M$. Weakly
  associated primes are prime ideals, push forward along injective $R$-linear maps, and are
  invariant under $R$-linear equivalences.
- **Comparison with `associatedPrimes` and Noetherian coincidence**: every radical-annihilator
  associated prime $\mathfrak{p} = \sqrt{(0 :_R \{x\})}$ is weakly associated, giving
  $\mathrm{Ass}_R(M) \subseteq \mathrm{WeakAss}_R(M)$ unconditionally, with equality
  $\mathrm{WeakAss}_R(M) = \mathrm{Ass}_R(M)$ over any Noetherian commutative semiring.
- **Unconditional nonemptiness, support stratification, and exactness**: over any commutative
  semiring $R$, $\mathrm{WeakAss}_R(M) \ne \emptyset \iff M \ne 0$ (and
  $\mathrm{WeakAss}_R(M) = \emptyset \iff M = 0$). Over any commutative ring $R$ (without any
  Noetherian hypothesis), $\mathrm{WeakAss}_R(M) \subseteq \mathrm{Supp}_R(M)$,
  $\mathrm{Supp}_R(M) = \bigcup_{\mathfrak{q} \in \mathrm{WeakAss}_R(M)} \mathcal{V}(\mathfrak{q})
  = \mathrm{sp}(\mathrm{WeakAss}_R(M))$, minimal primes of $\mathrm{Supp}_R(M)$ coincide with
  minimal weakly associated primes, and left-exact sequences and submodules satisfy
  $\mathrm{WeakAss}_R(N) \subseteq \mathrm{WeakAss}_R(M) \subseteq
  \mathrm{WeakAss}_R(N) \cup \mathrm{WeakAss}_R(M / N)$.
- **Non-Noetherian Boolean separation witness**: for the Boolean product ring
  $R = \prod_{n \in \mathbb{N}} \mathbb{Z} / 2\mathbb{Z}$ and the ideal $I$ of finitely supported
  sequences, $R / I$ is nontrivial with $\mathrm{WeakAss}_R(R / I) \ne \emptyset$ whereas
  $\mathrm{Ass}_R(R / I) = \emptyset$.

## Main declarations

- `Submodule.IsWeaklyAssociatedPrime`, `Submodule.weaklyAssociatedPrimes`,
  `IsWeaklyAssociatedPrime`, `weaklyAssociatedPrimes`: weakly associated primes of submodules and
  modules over arbitrary commutative semirings.
- `isWeaklyAssociatedPrime_iff_exists_annihilator_span_singleton`,
  `IsWeaklyAssociatedPrime.map_of_injective`, `LinearEquiv.weaklyAssociatedPrimes_eq`: cyclic
  annihilator characterization and functorial invariance.
- `Submodule.IsAssociatedPrime.isWeaklyAssociatedPrime`,
  `IsAssociatedPrime.isWeaklyAssociatedPrime`, `associatedPrimes_subset_weaklyAssociatedPrimes`,
  `isWeaklyAssociatedPrime_iff_isAssociatedPrime`,
  `weaklyAssociatedPrimes_eq_associatedPrimes`: unconditional inclusion and Noetherian coincidence.
- `Module.nonempty_weaklyAssociatedPrimes`,
  `Module.weaklyAssociatedPrimes_eq_empty_iff_subsingleton`,
  `Module.nonempty_weaklyAssociatedPrimes_iff_nontrivial`: unconditional nonemptiness criteria.
- `IsWeaklyAssociatedPrime.mem_support`, `Module.mem_support_iff_exists_weaklyAssociatedPrimes_le`,
  `Module.support_eq_biUnion_zeroLocus_weaklyAssociatedPrimes`,
  `Module.support_eq_specializationClosure_weaklyAssociatedPrimes`,
  `Module.minimal_mem_support_iff_minimal_mem_weaklyAssociatedPrimes`,
  `Module.mem_weaklyAssociatedPrimes_of_minimal_mem_support`: unconditional support stratification.
- `Module.weaklyAssociatedPrimes_subset_of_injective`,
  `Module.weaklyAssociatedPrimes_subset_union_of_exact`, `Module.weaklyAssociatedPrimes_prod`,
  `Submodule.weaklyAssociatedPrimes_submodule_subset`,
  `Submodule.weaklyAssociatedPrimes_subset_union_quotient`,
  `Submodule.weaklyAssociatedPrimes_quotient`,
  `Module.weaklyAssociatedPrimes_quotient_of_isPrimary`,
  `Module.weaklyAssociatedPrimes_quotient_of_isPrime`: exactness, submodule, product, and quotient
  laws.
- `Ideal.finiteSupport`, `Module.nontrivial_quotient_finiteSupport_nat_zmod_two`,
  `Module.nonempty_weaklyAssociatedPrimes_quotient_finiteSupport_nat_zmod_two`,
  `Module.associatedPrimes_quotient_finiteSupport_nat_zmod_two_eq_empty`,
  `Module.associatedPrimes_ssubset_weaklyAssociatedPrimes_quotient_finiteSupport`: non-Noetherian
  separation of `associatedPrimes` and `weaklyAssociatedPrimes` over `ℕ → ZMod 2`.

## References

* Amartya Goswami, Danielle Kleyn, Kerry Porrill, *Some structural aspects of the ring of
  arithmetical functions: prime ideals and beyond*, arXiv:2410.10824 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Submodule weakly associated primes -/

namespace Submodule

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An ideal `I : Ideal R` is a weakly associated prime of a submodule `N : Submodule R M`
if `I` is a minimal prime over the colon ideal `(N :_R {x})` for some `x : M`. -/
protected def IsWeaklyAssociatedPrime (N : Submodule R M) (I : Ideal R) : Prop :=
  ∃ x : M, I ∈ (Submodule.colon N {x}).minimalPrimes

/-- The set of weakly associated primes of a submodule `N : Submodule R M`. -/
protected def weaklyAssociatedPrimes (N : Submodule R M) : Set (Ideal R) :=
  {I | N.IsWeaklyAssociatedPrime I}

protected theorem isWeaklyAssociatedPrime_def {N : Submodule R M} {I : Ideal R} :
    N.IsWeaklyAssociatedPrime I ↔ ∃ x : M, I ∈ (Submodule.colon N {x}).minimalPrimes := Iff.rfl

protected theorem weaklyAssociatedPrimes_def (N : Submodule R M) :
    N.weaklyAssociatedPrimes = {I | N.IsWeaklyAssociatedPrime I} := rfl

@[simp, grind =] protected theorem mem_weaklyAssociatedPrimes_iff {N : Submodule R M}
    {I : Ideal R} : I ∈ N.weaklyAssociatedPrimes ↔ N.IsWeaklyAssociatedPrime I := Iff.rfl

/-- Every weakly associated prime of a submodule `N` is a prime ideal. -/
theorem IsWeaklyAssociatedPrime.isPrime {N : Submodule R M} {I : Ideal R}
    (h : N.IsWeaklyAssociatedPrime I) : I.IsPrime :=
  let ⟨_, hx⟩ := h; hx.isPrime

/-- Elements of `N.weaklyAssociatedPrimes` are prime ideals. -/
instance instIsPrimeElemSubmoduleWeaklyAssociatedPrimes {N : Submodule R M}
    (I : N.weaklyAssociatedPrimes) : I.val.IsPrime := I.property.isPrime

@[simp] protected theorem not_isWeaklyAssociatedPrime_top (I : Ideal R) :
    ¬ (⊤ : Submodule R M).IsWeaklyAssociatedPrime I := by
  rintro ⟨x, hx⟩
  have htop : Submodule.colon (⊤ : Submodule R M) {x} = ⊤ :=
    Submodule.eq_top_iff'.mpr fun _ ↦ by simp
  rw [htop, Ideal.minimalPrimes_top] at hx
  exact hx

@[simp] protected theorem weaklyAssociatedPrimes_top :
    (⊤ : Submodule R M).weaklyAssociatedPrimes = ∅ := by
  ext; simp [Submodule.not_isWeaklyAssociatedPrime_top]

/-- Every associated prime of a submodule `N` (in the radical-colon sense) is a weakly associated
prime of `N`. -/
theorem IsAssociatedPrime.isWeaklyAssociatedPrime {N : Submodule R M} {I : Ideal R}
    (h : N.IsAssociatedPrime I) : N.IsWeaklyAssociatedPrime I := by
  obtain ⟨hI, x, hx⟩ := h
  refine ⟨x, ?_⟩
  rw [← Ideal.radical_minimalPrimes, ← hx,
    @Ideal.minimalPrimes_eq_subsingleton_self _ _ I hI, Set.mem_singleton_iff]

/-- For every submodule `N`, `N.associatedPrimes ⊆ N.weaklyAssociatedPrimes`. -/
theorem associatedPrimes_subset_weaklyAssociatedPrimes (N : Submodule R M) :
    N.associatedPrimes ⊆ N.weaklyAssociatedPrimes := fun _ h ↦ h.isWeaklyAssociatedPrime

/-- Over a Noetherian commutative semiring, weakly associated primes of any submodule `N` coincide
with associated primes of `N`. -/
protected theorem isWeaklyAssociatedPrime_iff_isAssociatedPrime [IsNoetherianRing R]
    {N : Submodule R M} {I : Ideal R} :
    N.IsWeaklyAssociatedPrime I ↔ N.IsAssociatedPrime I := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, IsAssociatedPrime.isWeaklyAssociatedPrime⟩
  rw [N.isAssociatedPrime_iff]
  exact ⟨hx.isPrime, Submodule.exists_eq_colon_of_mem_minimalPrimes hx⟩

/-- Over a Noetherian commutative semiring, `N.weaklyAssociatedPrimes = N.associatedPrimes`. -/
protected theorem weaklyAssociatedPrimes_eq_associatedPrimes [IsNoetherianRing R]
    (N : Submodule R M) : N.weaklyAssociatedPrimes = N.associatedPrimes :=
  Set.ext fun _ ↦ N.isWeaklyAssociatedPrime_iff_isAssociatedPrime

end CommSemiring

end Submodule

/-! ### Module weakly associated primes over commutative semirings -/

section Semiring

variable {R : Type*} [CommSemiring R]

/-- An ideal `I : Ideal R` is a weakly associated prime of an `R`-module `M` if `I` is a minimal
prime over the element annihilator `(0 :_R {x})` for some `x : M`. -/
def IsWeaklyAssociatedPrime (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] : Prop :=
  (⊥ : Submodule R M).IsWeaklyAssociatedPrime I

variable (R) in
/-- The set of weakly associated primes of an `R`-module `M`. -/
def weaklyAssociatedPrimes (M : Type*) [AddCommMonoid M] [Module R M] : Set (Ideal R) :=
  {I | IsWeaklyAssociatedPrime I M}

section BasicAPI

variable {M M' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  {I : Ideal R}

theorem isWeaklyAssociatedPrime_def :
    IsWeaklyAssociatedPrime I M ↔ (⊥ : Submodule R M).IsWeaklyAssociatedPrime I := Iff.rfl

theorem isWeaklyAssociatedPrime_iff :
    IsWeaklyAssociatedPrime I M ↔
      ∃ x : M, I ∈ (Submodule.colon (⊥ : Submodule R M) {x}).minimalPrimes := Iff.rfl

variable (R M) in
theorem weaklyAssociatedPrimes_def :
    weaklyAssociatedPrimes R M = {I | IsWeaklyAssociatedPrime I M} := rfl

@[simp, grind =] theorem mem_weaklyAssociatedPrimes_iff :
    I ∈ weaklyAssociatedPrimes R M ↔ IsWeaklyAssociatedPrime I M := Iff.rfl

@[simp, grind =] theorem Submodule.bot_isWeaklyAssociatedPrime_iff :
    (⊥ : Submodule R M).IsWeaklyAssociatedPrime I ↔ IsWeaklyAssociatedPrime I M := Iff.rfl

variable (M) in
@[simp] theorem Submodule.bot_weaklyAssociatedPrimes :
    (⊥ : Submodule R M).weaklyAssociatedPrimes = weaklyAssociatedPrimes R M := rfl

/-- Every weakly associated prime of an `R`-module `M` is a prime ideal. -/
theorem IsWeaklyAssociatedPrime.isPrime (h : IsWeaklyAssociatedPrime I M) : I.IsPrime :=
  Submodule.IsWeaklyAssociatedPrime.isPrime h

/-- Elements of `weaklyAssociatedPrimes R M` are prime ideals. -/
instance instIsPrimeElemWeaklyAssociatedPrimes (I : weaklyAssociatedPrimes R M) : I.val.IsPrime :=
  I.property.isPrime

/-- An ideal `I` is a weakly associated prime of `M` if and only if `I` is a minimal prime over the
annihilator of the cyclic submodule `R ∙ x` for some `x : M`. -/
theorem isWeaklyAssociatedPrime_iff_exists_annihilator_span_singleton :
    IsWeaklyAssociatedPrime I M ↔
      ∃ x : M, I ∈ (Submodule.annihilator (Submodule.span R {x})).minimalPrimes := by
  simp_rw [isWeaklyAssociatedPrime_iff, Submodule.bot_colon']

/-- Every weakly associated prime of `M` contains `Module.annihilator R M`. -/
theorem IsWeaklyAssociatedPrime.annihilator_le (h : IsWeaklyAssociatedPrime I M) :
    Module.annihilator R M ≤ I := by
  obtain ⟨x, hx⟩ := isWeaklyAssociatedPrime_iff_exists_annihilator_span_singleton.mp h
  rw [← Submodule.annihilator_top]
  exact (Submodule.annihilator_mono le_top).trans hx.le

/-- Weakly associated primes push forward along injective `R`-linear maps. -/
theorem IsWeaklyAssociatedPrime.map_of_injective (h : IsWeaklyAssociatedPrime I M)
    {f : M →ₗ[R] M'} (hf : Function.Injective f) : IsWeaklyAssociatedPrime I M' := by
  obtain ⟨x, hx⟩ := h
  have hcolon : Submodule.colon (⊥ : Submodule R M') {f x} =
      Submodule.colon (⊥ : Submodule R M) {x} := by
    ext r
    simp_rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, map_eq_zero_iff f hf]
  exact ⟨f x, hcolon.symm ▸ hx⟩

/-- `R`-linear equivalences preserve `IsWeaklyAssociatedPrime`. -/
theorem LinearEquiv.isWeaklyAssociatedPrime_iff (e : M ≃ₗ[R] M') :
    IsWeaklyAssociatedPrime I M ↔ IsWeaklyAssociatedPrime I M' :=
  ⟨fun h ↦ h.map_of_injective e.injective, fun h ↦ h.map_of_injective e.symm.injective⟩

/-- `R`-linear equivalences preserve `weaklyAssociatedPrimes`. -/
theorem LinearEquiv.weaklyAssociatedPrimes_eq (e : M ≃ₗ[R] M') :
    weaklyAssociatedPrimes R M = weaklyAssociatedPrimes R M' :=
  Set.ext fun _ ↦ e.isWeaklyAssociatedPrime_iff

/-- A subsingleton module has no weakly associated primes. -/
theorem not_isWeaklyAssociatedPrime_of_subsingleton [Subsingleton M] :
    ¬ IsWeaklyAssociatedPrime I M := by
  rintro ⟨x, hx⟩
  have htop : Submodule.colon (⊥ : Submodule R M) {x} = ⊤ := by
    rw [Subsingleton.elim x 0]
    exact Submodule.eq_top_iff'.mpr fun _ ↦ by simp
  rw [htop, Ideal.minimalPrimes_top] at hx
  exact hx

/-- Every associated prime of `M` is a weakly associated prime of `M`. -/
theorem IsAssociatedPrime.isWeaklyAssociatedPrime (h : IsAssociatedPrime I M) :
    IsWeaklyAssociatedPrime I M :=
  Submodule.IsAssociatedPrime.isWeaklyAssociatedPrime h

/-- For any `R`-module `M`, `associatedPrimes R M ⊆ weaklyAssociatedPrimes R M`. -/
theorem associatedPrimes_subset_weaklyAssociatedPrimes :
    associatedPrimes R M ⊆ weaklyAssociatedPrimes R M := fun _ h ↦ h.isWeaklyAssociatedPrime

/-- Over a Noetherian commutative semiring, `IsWeaklyAssociatedPrime` coincides with
`IsAssociatedPrime`. -/
theorem isWeaklyAssociatedPrime_iff_isAssociatedPrime [IsNoetherianRing R] :
    IsWeaklyAssociatedPrime I M ↔ IsAssociatedPrime I M :=
  (⊥ : Submodule R M).isWeaklyAssociatedPrime_iff_isAssociatedPrime

/-- Over a Noetherian commutative semiring, `weaklyAssociatedPrimes R M = associatedPrimes R M`. -/
theorem weaklyAssociatedPrimes_eq_associatedPrimes [IsNoetherianRing R] :
    weaklyAssociatedPrimes R M = associatedPrimes R M :=
  (⊥ : Submodule R M).weaklyAssociatedPrimes_eq_associatedPrimes

end BasicAPI

end Semiring

/-! ### Unconditional nonemptiness and exactness over commutative semirings -/

namespace Module

section Semiring

variable {R M M' M'' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid M''] [Module R M'']

/-- A subsingleton module has empty set of weakly associated primes. -/
theorem weaklyAssociatedPrimes_eq_empty_of_subsingleton [Subsingleton M] :
    weaklyAssociatedPrimes R M = ∅ := by
  ext; simp [not_isWeaklyAssociatedPrime_of_subsingleton]

/-- Every nontrivial module over an arbitrary commutative semiring has at least one weakly
associated prime (Stacks Tag 0546, Lemma 10.66.5). -/
theorem nonempty_weaklyAssociatedPrimes [Nontrivial M] :
    (weaklyAssociatedPrimes R M).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hne : Submodule.colon (⊥ : Submodule R M) {x} ≠ ⊤ := by
    intro htop
    apply hx
    have h1 : (1 : R) ∈ Submodule.colon (⊥ : Submodule R M) {x} := htop ▸ Submodule.mem_top
    simpa [Submodule.mem_colon_singleton] using h1
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes hne
  exact ⟨p, x, hp⟩

/-- For any module `M` over a commutative semiring `R`, `weaklyAssociatedPrimes R M = ∅` if and
only if `Subsingleton M`. -/
theorem weaklyAssociatedPrimes_eq_empty_iff_subsingleton :
    weaklyAssociatedPrimes R M = ∅ ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ weaklyAssociatedPrimes_eq_empty_of_subsingleton⟩
  by_contra hns
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hns
  exact nonempty_weaklyAssociatedPrimes.ne_empty h

/-- For any module `M` over a commutative semiring `R`, `(weaklyAssociatedPrimes R M).Nonempty` if
and only if `Nontrivial M`. -/
theorem nonempty_weaklyAssociatedPrimes_iff_nontrivial :
    (weaklyAssociatedPrimes R M).Nonempty ↔ Nontrivial M := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, weaklyAssociatedPrimes_eq_empty_iff_subsingleton,
    not_subsingleton_iff_nontrivial]

/-- If `f : M →ₗ[R] M'` is injective, then
`weaklyAssociatedPrimes R M ⊆ weaklyAssociatedPrimes R M'`. -/
theorem weaklyAssociatedPrimes_subset_of_injective {f : M →ₗ[R] M'} (hf : Function.Injective f) :
    weaklyAssociatedPrimes R M ⊆ weaklyAssociatedPrimes R M' :=
  fun _ h ↦ h.map_of_injective hf

/-- For a left-exact sequence `0 → M →ᶠ M' →ᵍ M''` of `R`-modules over an arbitrary commutative
semiring `R`, `weaklyAssociatedPrimes R M' ⊆ weaklyAssociatedPrimes R M ∪
weaklyAssociatedPrimes R M''` (Stacks Tag 0546). -/
theorem weaklyAssociatedPrimes_subset_union_of_exact {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''}
    (hf : Function.Injective f) (hfg : Function.Exact f g) :
    weaklyAssociatedPrimes R M' ⊆ weaklyAssociatedPrimes R M ∪ weaklyAssociatedPrimes R M'' := by
  rintro p ⟨x, hx⟩
  have hle_g : Submodule.colon (⊥ : Submodule R M') {x} ≤
      Submodule.colon (⊥ : Submodule R M'') {g x} := fun r hr ↦ by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hr ⊢
    rw [← map_smul, hr, map_zero]
  by_cases hgp : Submodule.colon (⊥ : Submodule R M'') {g x} ≤ p
  · exact Or.inr ⟨g x, ⟨hx.isPrime, hgp⟩, fun q hq hqp ↦ hx.2 ⟨hq.1, hle_g.trans hq.2⟩ hqp⟩
  · left
    obtain ⟨s, hs, hsp⟩ : ∃ s ∈ Submodule.colon (⊥ : Submodule R M'') {g x}, s ∉ p := by
      by_contra! H; exact hgp H
    have hs_ker : s • x ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_smul]; simpa [Submodule.mem_colon_singleton] using hs
    obtain ⟨y, hy⟩ := (hfg (s • x)).mp hs_ker
    have hmem_y : ∀ r : R, r ∈ Submodule.colon (⊥ : Submodule R M) {y} ↔
        r * s ∈ Submodule.colon (⊥ : Submodule R M') {x} := fun r ↦ by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_eq_zero_iff f hf,
        map_smul, hy, ← mul_smul, ← Submodule.mem_bot R, ← Submodule.mem_colon_singleton]
    have hle_y : Submodule.colon (⊥ : Submodule R M') {x} ≤
        Submodule.colon (⊥ : Submodule R M) {y} := fun r hr ↦
      (hmem_y r).mpr (Ideal.mul_mem_right s _ hr)
    have hyp : Submodule.colon (⊥ : Submodule R M) {y} ≤ p := fun r hr ↦
      (hx.isPrime.mem_or_mem (hx.le ((hmem_y r).mp hr))).resolve_right hsp
    exact ⟨y, ⟨hx.isPrime, hyp⟩, fun q hq hqp ↦ hx.2 ⟨hq.1, hle_y.trans hq.2⟩ hqp⟩

variable (M M') in
/-- The weakly associated primes of a binary product `M × M'` equal the union of those of `M` and
`M'`. -/
@[simp] theorem weaklyAssociatedPrimes_prod :
    weaklyAssociatedPrimes R (M × M') =
      weaklyAssociatedPrimes R M ∪ weaklyAssociatedPrimes R M' :=
  (weaklyAssociatedPrimes_subset_union_of_exact LinearMap.inl_injective .inl_snd).antisymm
    (Set.union_subset
      (weaklyAssociatedPrimes_subset_of_injective LinearMap.inl_injective)
      (weaklyAssociatedPrimes_subset_of_injective LinearMap.inr_injective))

end Semiring

end Module

/-! ### Unconditional support stratification and submodule laws over commutative rings -/

section SupportAndSubmodules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every weakly associated prime of `M` belongs to `Module.support R M` without any Noetherian
assumption on `R`. -/
theorem IsWeaklyAssociatedPrime.mem_support {I : Ideal R} (hI : IsWeaklyAssociatedPrime I M) :
    (⟨I, hI.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R M := by
  rw [Module.mem_support_iff_exists_annihilator]
  obtain ⟨x, hx⟩ := isWeaklyAssociatedPrime_iff_exists_annihilator_span_singleton.mp hI
  exact ⟨x, hx.le⟩

/-- For every weakly associated prime `I` of `M`, `zeroLocus I ⊆ Module.support R M`. -/
theorem IsWeaklyAssociatedPrime.zeroLocus_subset_support {I : Ideal R}
    (hI : IsWeaklyAssociatedPrime I M) :
    PrimeSpectrum.zeroLocus (I : Set R) ⊆ Module.support R M := fun _ hq ↦ by
  rw [PrimeSpectrum.mem_zeroLocus] at hq
  exact Module.mem_support_mono (p := ⟨I, hI.isPrime⟩) hq hI.mem_support

namespace Module

/-- Over an arbitrary commutative ring `R`, a prime `p : PrimeSpectrum R` belongs to
`Module.support R M` if and only if `q ≤ p.asIdeal` for some `q ∈ weaklyAssociatedPrimes R M`. -/
theorem mem_support_iff_exists_weaklyAssociatedPrimes_le {p : PrimeSpectrum R} :
    p ∈ Module.support R M ↔ ∃ q ∈ weaklyAssociatedPrimes R M, q ≤ p.asIdeal := by
  refine ⟨fun hp ↦ ?_,
    fun ⟨q, hq, hqp⟩ ↦ Module.mem_support_mono (p := ⟨q, hq.isPrime⟩) hqp hq.mem_support⟩
  obtain ⟨x, hx⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  rw [← Submodule.bot_colon'] at hx
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hx
  exact ⟨q, ⟨x, hq⟩, hqp⟩

/-- Over an arbitrary commutative ring `R`, `Module.support R M` equals the union of the Zariski
zero loci `zeroLocus q` as `q` ranges over `weaklyAssociatedPrimes R M`. -/
theorem support_eq_biUnion_zeroLocus_weaklyAssociatedPrimes :
    Module.support R M =
      ⋃ q ∈ weaklyAssociatedPrimes R M, PrimeSpectrum.zeroLocus (q : Set R) := by
  ext p
  simp only [mem_support_iff_exists_weaklyAssociatedPrimes_le, Set.mem_iUnion,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]

/-- Over an arbitrary commutative ring `R`, `Module.support R M` equals the specialization closure
`⋃ p ∈ {p | p.asIdeal ∈ weaklyAssociatedPrimes R M}, closure {p}` in `PrimeSpectrum R`. -/
theorem support_eq_specializationClosure_weaklyAssociatedPrimes :
    Module.support R M =
      ⋃ p ∈ {p : PrimeSpectrum R | p.asIdeal ∈ weaklyAssociatedPrimes R M}, closure {p} := by
  rw [support_eq_biUnion_zeroLocus_weaklyAssociatedPrimes]
  ext q
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, PrimeSpectrum.closure_singleton,
    PrimeSpectrum.mem_zeroLocus, exists_prop]
  exact ⟨fun ⟨I, hI, hIq⟩ ↦ ⟨⟨I, hI.isPrime⟩, hI, hIq⟩, fun ⟨p, hp, hpq⟩ ↦ ⟨p.asIdeal, hp, hpq⟩⟩

/-- Over an arbitrary commutative ring `R`, a point `p : PrimeSpectrum R` is minimal in
`Module.support R M` if and only if `p.asIdeal` is minimal in `weaklyAssociatedPrimes R M`. -/
theorem minimal_mem_support_iff_minimal_mem_weaklyAssociatedPrimes {p : PrimeSpectrum R} :
    Minimal (· ∈ Module.support R M) p ↔ Minimal (· ∈ weaklyAssociatedPrimes R M) p.asIdeal := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨q, hq, hqp⟩ := mem_support_iff_exists_weaklyAssociatedPrimes_le.mp hp.prop
    have hpeq : (⟨q, hq.isPrime⟩ : PrimeSpectrum R) = p := hp.eq_of_le hq.mem_support hqp
    have hp_mem : p.asIdeal ∈ weaklyAssociatedPrimes R M := congrArg PrimeSpectrum.asIdeal hpeq ▸ hq
    exact ⟨hp_mem, fun r hr hrp ↦ hp.2 (y := ⟨r, hr.isPrime⟩) hr.mem_support hrp⟩
  · refine ⟨hp.prop.mem_support, fun q hq hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq⟩ := mem_support_iff_exists_weaklyAssociatedPrimes_le.mp hq
    exact (hp.2 hr (hrq.trans hqp)).trans hrq

/-- Over an arbitrary commutative ring `R`, every minimal element of `Module.support R M` is a
weakly associated prime of `M`. -/
theorem mem_weaklyAssociatedPrimes_of_minimal_mem_support {p : PrimeSpectrum R}
    (hp : Minimal (· ∈ Module.support R M) p) :
    p.asIdeal ∈ weaklyAssociatedPrimes R M :=
  (minimal_mem_support_iff_minimal_mem_weaklyAssociatedPrimes.mp hp).prop

end Module

namespace Submodule

/-- An ideal `I` is a weakly associated prime of `M ⧸ N` if and only if `I` is a weakly associated
prime of the submodule `N`. -/
theorem isWeaklyAssociatedPrime_quotient_iff (N : Submodule R M) {I : Ideal R} :
    IsWeaklyAssociatedPrime I (M ⧸ N) ↔ N.IsWeaklyAssociatedPrime I := by
  have hcolon : ∀ x : M,
      Submodule.colon (⊥ : Submodule R (M ⧸ N)) {Submodule.Quotient.mk x} =
        Submodule.colon N {x} := fun x ↦ by
    ext r
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_colon_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨Submodule.Quotient.mk x, (hcolon x).symm ▸ hx⟩⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
  exact ⟨x, hcolon x ▸ hq⟩

/-- For any submodule `N : Submodule R M`, `weaklyAssociatedPrimes R (M ⧸ N)` equals
`N.weaklyAssociatedPrimes`. -/
theorem weaklyAssociatedPrimes_quotient (N : Submodule R M) :
    weaklyAssociatedPrimes R (M ⧸ N) = N.weaklyAssociatedPrimes :=
  Set.ext fun _ ↦ N.isWeaklyAssociatedPrime_quotient_iff

/-- For any submodule `N : Submodule R M`,
`weaklyAssociatedPrimes R N ⊆ weaklyAssociatedPrimes R M`. -/
theorem weaklyAssociatedPrimes_submodule_subset (N : Submodule R M) :
    weaklyAssociatedPrimes R N ⊆ weaklyAssociatedPrimes R M :=
  Module.weaklyAssociatedPrimes_subset_of_injective N.injective_subtype

/-- For any submodule `N : Submodule R M` over an arbitrary commutative ring `R`,
`weaklyAssociatedPrimes R M ⊆ weaklyAssociatedPrimes R N ∪ weaklyAssociatedPrimes R (M ⧸ N)`
(Stacks Tag 0546). -/
theorem weaklyAssociatedPrimes_subset_union_quotient (N : Submodule R M) :
    weaklyAssociatedPrimes R M ⊆
      weaklyAssociatedPrimes R N ∪ weaklyAssociatedPrimes R (M ⧸ N) :=
  Module.weaklyAssociatedPrimes_subset_union_of_exact N.injective_subtype
    (LinearMap.exact_subtype_mkQ N)

end Submodule

/-- Every minimal prime over an ideal `I` is a weakly associated prime of `R ⧸ I`. -/
theorem Ideal.minimalPrimes_subset_weaklyAssociatedPrimes_quotient (I : Ideal R) :
    I.minimalPrimes ⊆ weaklyAssociatedPrimes R (R ⧸ I) := by
  intro p hp
  have hcolon : Submodule.colon (⊥ : Submodule R (R ⧸ I)) {Ideal.Quotient.mk I 1} = I := by
    ext r
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨Ideal.Quotient.mk I 1, hcolon.symm ▸ hp⟩

namespace Module

/-- Over an arbitrary commutative ring `R`, if `I : Ideal R` is primary, then `I.radical` is the
unique weakly associated prime of `R ⧸ I`. -/
theorem weaklyAssociatedPrimes_quotient_of_isPrimary {I : Ideal R} (hI : I.IsPrimary) :
    weaklyAssociatedPrimes R (R ⧸ I) = {I.radical} := by
  refine Set.Subset.antisymm (fun p ⟨q, hq⟩ ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    by_cases hx : x ∈ I
    · have h0 : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have htop : Submodule.colon (⊥ : Submodule R (R ⧸ I)) {0} = ⊤ :=
        Submodule.eq_top_iff'.mpr fun _ ↦ by simp
      rw [h0, htop, Ideal.minimalPrimes_top] at hq
      exact hq.elim
    · have hrad : (Submodule.colon (⊥ : Submodule R (R ⧸ I)) {Ideal.Quotient.mk I x}).radical =
          I.radical := by
        refine le_antisymm (Ideal.radical_le_radical_iff.mpr fun r hr ↦ ?_)
          (Ideal.radical_mono fun r hr ↦ ?_)
        · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
            Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hr
          exact ((Ideal.isPrimary_iff.mp hI).2 (mul_comm r x ▸ hr)).resolve_left hx
        · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
            Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact I.mul_mem_right x hr
      rw [← Ideal.radical_minimalPrimes, hrad, Ideal.radical_minimalPrimes,
        Ideal.minimalPrimes_eq_subsingleton hI] at hq
      exact hq
  · rw [← Ideal.minimalPrimes_eq_subsingleton hI]
    exact I.minimalPrimes_subset_weaklyAssociatedPrimes_quotient

/-- Over an arbitrary commutative ring `R`, for any prime ideal `I`, the unique weakly associated
prime of `R ⧸ I` is `I`. -/
@[simp] theorem weaklyAssociatedPrimes_quotient_of_isPrime (I : Ideal R) [hI : I.IsPrime] :
    weaklyAssociatedPrimes R (R ⧸ I) = {I} := by
  rw [weaklyAssociatedPrimes_quotient_of_isPrimary hI.isPrimary, hI.radical]

end Module

end SupportAndSubmodules

/-! ### Non-Noetherian Boolean separation witness (`ℕ → ZMod 2`) -/

namespace Ideal

/-- The ideal of finitely supported functions `{f : ι → R | {i | f i ≠ 0}.Finite}` in the product
semiring `ι → R`. -/
def finiteSupport (ι R : Type*) [Semiring R] : Ideal (ι → R) where
  carrier := {f : ι → R | {i | f i ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).subset fun i hi ↦ by
    by_contra h
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_ne_iff, not_ne_iff] at h
    exact hi (by simp [h.1, h.2])
  smul_mem' c {f} hf := hf.subset fun i hi hfi ↦ hi (by simp [hfi])

theorem finiteSupport_def (ι R : Type*) [Semiring R] :
    (finiteSupport ι R : Set (ι → R)) = {f | {i | f i ≠ 0}.Finite} := rfl

@[simp, grind =] theorem mem_finiteSupport_iff {ι R : Type*} [Semiring R] {f : ι → R} :
    f ∈ finiteSupport ι R ↔ {i | f i ≠ 0}.Finite := Iff.rfl

/-- Over an infinite index type `ι` and nontrivial semiring `R`, `(1 : ι → R)` does not belong to
`Ideal.finiteSupport ι R`. -/
theorem one_notMem_finiteSupport {ι R : Type*} [Semiring R] [Infinite ι] [Nontrivial R] :
    (1 : ι → R) ∉ finiteSupport ι R := by
  rw [mem_finiteSupport_iff]
  have huniv : {i : ι | (1 : ι → R) i ≠ 0} = Set.univ := Set.eq_univ_of_forall fun _ ↦ one_ne_zero
  rw [huniv]
  exact Set.infinite_univ.not_finite

/-- Over an infinite index type `ι` and nontrivial semiring `R`, `Ideal.finiteSupport ι R ≠ ⊤`. -/
theorem finiteSupport_ne_top (ι R : Type*) [Semiring R] [Infinite ι] [Nontrivial R] :
    finiteSupport ι R ≠ ⊤ :=
  fun htop ↦ one_notMem_finiteSupport (htop ▸ Submodule.mem_top)

/-- Over an infinite index type `ι` and nontrivial commutative ring `R`, the quotient by finitely
supported functions is nontrivial. -/
instance instNontrivialQuotientFiniteSupport (ι R : Type*) [CommRing R] [Infinite ι]
    [Nontrivial R] : Nontrivial ((ι → R) ⧸ finiteSupport ι R) :=
  Ideal.Quotient.nontrivial_iff.mpr (finiteSupport_ne_top ι R)

end Ideal

private lemma zmod_two_mul_self (x : ZMod 2) : x * x = x := by
  have hlt : x.val < 2 := ZMod.val_lt x
  obtain h | h : x.val = 0 ∨ x.val = 1 := by omega
  · rw [← ZMod.natCast_zmod_val x, h]; simp
  · rw [← ZMod.natCast_zmod_val x, h]; simp

private lemma pi_zmod_two_pow_succ (f : ℕ → ZMod 2) : ∀ m : ℕ, f ^ (m + 1) = f
  | 0 => pow_one f
  | m + 1 => by
    rw [pow_succ, pi_zmod_two_pow_succ f m]
    ext n; exact zmod_two_mul_self (f n)

private lemma ideal_radical_eq_self_pi_zmod_two (J : Ideal (ℕ → ZMod 2)) : J.radical = J := by
  refine le_antisymm (fun f ⟨k, hk⟩ ↦ ?_) Ideal.le_radical
  rcases k with _ | m
  · rw [pow_zero] at hk; simpa using J.mul_mem_left f hk
  · rwa [pi_zmod_two_pow_succ f m] at hk

private lemma indicator_subseq_mul_notMem_finiteSupport {g : ℕ → ZMod 2}
    (e : ℕ ↪ {n : ℕ | g n ≠ 0}) (v : ℕ → ℕ) (hv : Function.Injective v)
    {f : ℕ → ZMod 2} (hf : ∀ k : ℕ, f (e (v k)).val = 1) :
    f * g ∉ Ideal.finiteSupport ℕ (ZMod 2) := by
  rw [Ideal.mem_finiteSupport_iff]
  have hinj : Function.Injective (fun k : ℕ ↦ (e (v k)).val) :=
    fun _ _ h ↦ hv (e.injective (Subtype.ext h))
  refine ((Set.infinite_range_of_injective hinj).mono ?_).not_finite
  rintro _ ⟨k, rfl⟩
  rw [Set.mem_ofPred_eq, Pi.mul_apply, hf k, one_mul]
  exact (e (v k)).property

namespace Module

/-- The quotient of the Boolean ring `ℕ → ZMod 2` by the ideal of finitely supported sequences is
nontrivial. -/
theorem nontrivial_quotient_finiteSupport_nat_zmod_two :
    Nontrivial ((ℕ → ZMod 2) ⧸ Ideal.finiteSupport ℕ (ZMod 2)) := inferInstance

/-- The quotient `(ℕ → ZMod 2) ⧸ Ideal.finiteSupport ℕ (ZMod 2)` has a nonempty set of weakly
associated primes over `ℕ → ZMod 2`. -/
theorem nonempty_weaklyAssociatedPrimes_quotient_finiteSupport_nat_zmod_two :
    (weaklyAssociatedPrimes (ℕ → ZMod 2)
      ((ℕ → ZMod 2) ⧸ Ideal.finiteSupport ℕ (ZMod 2))).Nonempty :=
  nonempty_weaklyAssociatedPrimes

/-- Over the non-Noetherian Boolean ring `ℕ → ZMod 2`, the nontrivial quotient by finitely
supported sequences has no radical-annihilator associated primes (`associatedPrimes = ∅`),
separating `associatedPrimes` from `weaklyAssociatedPrimes` (Stacks Tag 0567). -/
theorem associatedPrimes_quotient_finiteSupport_nat_zmod_two_eq_empty :
    associatedPrimes (ℕ → ZMod 2) ((ℕ → ZMod 2) ⧸ Ideal.finiteSupport ℕ (ZMod 2)) = ∅ := by
  classical
  set I := Ideal.finiteSupport ℕ (ZMod 2)
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, x, hx⟩
  rw [ideal_radical_eq_self_pi_zmod_two] at hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmemP : ∀ f : ℕ → ZMod 2, f ∈ P ↔ f * g ∈ I := fun f ↦ by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hgI : g ∉ I := fun hg ↦ hP.ne_top <| Submodule.eq_top_iff'.mpr fun f ↦ by
    have h1 : (1 : ℕ → ZMod 2) ∈ P := (hmemP 1).mpr (by simpa using hg)
    simpa using P.mul_mem_left f h1
  have hS_inf : {n : ℕ | g n ≠ 0}.Infinite := fun hfin ↦ hgI hfin
  let e : ℕ ↪ {n : ℕ | g n ≠ 0} := hS_inf.natEmbedding {n : ℕ | g n ≠ 0}
  let E : Set ℕ := Set.range fun k : ℕ ↦ (e (2 * k)).val
  let O : Set ℕ := Set.range fun k : ℕ ↦ (e (2 * k + 1)).val
  let fE : ℕ → ZMod 2 := fun n ↦ if n ∈ E then 1 else 0
  let fO : ℕ → ZMod 2 := fun n ↦ if n ∈ O then 1 else 0
  have hdisj : ∀ n : ℕ, ¬ (n ∈ E ∧ n ∈ O) := by
    rintro n ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    have heq : 2 * j = 2 * k + 1 := e.injective (Subtype.ext (hj.trans hk.symm))
    omega
  have hmul : fE * fO = 0 := by
    ext n
    by_cases hn : n ∈ E
    · have hnO : n ∉ O := fun hO ↦ hdisj n ⟨hn, hO⟩
      simp [fE, fO, hn, hnO]
    · simp [fE, fO, hn]
  have hfE : fE ∉ P := (hmemP fE).not.mpr <|
    indicator_subseq_mul_notMem_finiteSupport e (fun k ↦ 2 * k)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun k ↦ by have hk : (e (2 * k)).val ∈ E := ⟨k, rfl⟩; simp [fE, hk])
  have hfO : fO ∉ P := (hmemP fO).not.mpr <|
    indicator_subseq_mul_notMem_finiteSupport e (fun k ↦ 2 * k + 1)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun k ↦ by have hk : (e (2 * k + 1)).val ∈ O := ⟨k, rfl⟩; simp [fO, hk])
  have hprodP : fE * fO ∈ P := hmul ▸ P.zero_mem
  exact (hP.mem_or_mem hprodP).elim hfE hfO

/-- Over `ℕ → ZMod 2`, `associatedPrimes` is strictly contained in `weaklyAssociatedPrimes` on the
quotient by finitely supported sequences. -/
theorem associatedPrimes_ssubset_weaklyAssociatedPrimes_quotient_finiteSupport :
    associatedPrimes (ℕ → ZMod 2) ((ℕ → ZMod 2) ⧸ Ideal.finiteSupport ℕ (ZMod 2)) ⊂
      weaklyAssociatedPrimes (ℕ → ZMod 2) ((ℕ → ZMod 2) ⧸ Ideal.finiteSupport ℕ (ZMod 2)) := by
  rw [associatedPrimes_quotient_finiteSupport_nat_zmod_two_eq_empty, Set.empty_ssubset]
  exact nonempty_weaklyAssociatedPrimes_quotient_finiteSupport_nat_zmod_two

end Module
