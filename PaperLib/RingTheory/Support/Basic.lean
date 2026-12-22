module

public import PaperLib.Topology.Sets.SpecializationClosure.Defs
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import TauCeti.RingTheory.FittingIdeal.Determinant

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Module Support, Associated Primes, Coproducts, and Zeroth Fitting Ideals

This module develops foundational structural characterizations of the support
$\mathrm{Supp}_R(M) = \{\mathfrak{p} \in \mathrm{Spec}(R) \mid M_{\mathfrak{p}} \ne 0\}$ of a
module $M$ over a commutative ring $R$, extending `Mathlib.RingTheory.Support`,
`Mathlib.RingTheory.Spectrum.Prime.Module`, and `TauCeti.RingTheory.Support`:

- **Element annihilators, colon ideals, and specialization closure**: union formulas over cyclic
  annihilators and generating sets, inclusion in $\mathcal{V}(\mathrm{Ann}_R(M))$, idempotence under
  `PaperLib.TopologicalSpace.specializationClosure`, and the exact characterization that a subset
  $W \subseteq \mathrm{Spec}(R)$ equals $\mathrm{Supp}_R(M)$ for some $R$-module $M$ in the same
  universe if and only if $W$ satisfies `StableUnderSpecialization`
  (`Module.exists_support_eq_iff_stableUnderSpecialization`).
- **Associated primes**: containment $\mathrm{Ass}_R(M) \subseteq \mathrm{Supp}_R(M)$ over arbitrary
  commutative rings, and over Noetherian rings the stratification
  $\mathrm{Supp}_R(M) = \bigcup_{\mathfrak{q} \in \mathrm{Ass}_R(M)} \mathcal{V}(\mathfrak{q}) =
  \mathrm{sp}(\mathrm{Ass}_R(M))$ and the coincidence of minimal primes of $\mathrm{Supp}_R(M)$ with
  minimal associated primes.
- **Exactness, submodules, products, and coproducts**: subadditivity across middle-exact sequences,
  additivity across submodules and quotients, suprema of submodules, binary and finite products,
  arbitrary direct sums and `DFinsupp`/`Finsupp` modules without decidability or finiteness
  hypotheses, and cyclic quotients $R / I$.
- **Finitely generated modules and zeroth Fitting ideals**: closure, radical-annihilator, stalk and
  away vanishing characterizations, the quantitative power bound
  $\mathrm{Ann}_R(M)^n \subseteq \mathrm{Fitt}_0(M)$ for $n$-generated modules, and the equality
  $\mathrm{Supp}_R(M) = \mathcal{V}(\mathrm{Fitt}_0(M))$ together with
  $\sqrt{\mathrm{Fitt}_0(M)} = \sqrt{\mathrm{Ann}_R(M)}$ via `TauCeti.fittingIdeal`.
- **Concrete support and non-closedness witnesses**: prime support equality
  $\mathrm{Supp}_{\mathbb{Z}}(\mathbb{Z} / (6)) = \{(2), (3)\}$, membership and non-membership for
  $k[X_0, X_1] / (X_0 X_1)$, and the infinite direct sum
  $\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$ exhibiting non-closed support, trivial global
  annihilator, and strict divergence between infinite direct-sum and infinite product supports.

## Main declarations

- `PrimeSpectrum.mem_specializationClosure_iff`,
  `PrimeSpectrum.specializationClosure_eq_biUnion_zeroLocus`: order and zero-locus formulas for
  `PaperLib.TopologicalSpace.specializationClosure` in $\mathrm{Spec}(R)$.
- `Module.mem_support_iff_exists_colon_singleton_le`,
  `Module.support_eq_iUnion_zeroLocus_annihilator_span_singleton`,
  `Module.support_eq_biUnion_zeroLocus_of_span_eq_top`, `Module.subsingleton_tfae`:
  element-annihilator zero-locus decompositions and module vanishing equivalences.
- `Module.specializationClosure_support`, `Module.support_directSum_quotient_asIdeal`,
  `Module.exists_support_eq_iff_stableUnderSpecialization`: specialization closure of module support
  and realization of arbitrary specialization-stable subsets of $\mathrm{Spec}(R)$.
- `IsAssociatedPrime.mem_support`, `Module.mem_support_iff_exists_associatedPrimes_le`,
  `Module.support_eq_biUnion_zeroLocus_associatedPrimes`,
  `Module.support_eq_specializationClosure_associatedPrimes`,
  `Module.minimal_mem_support_iff_minimal_mem_associatedPrimes`,
  `Module.mem_associatedPrimes_of_minimal_mem_support`: associated prime containment and Noetherian
  support decomposition.
- `Module.support_subset_union_of_exact`, `Submodule.support_eq_union_quotient`,
  `Submodule.support_sup`, `Submodule.support_iSup`, `Module.support_prod`, `Module.support_pi`,
  `Module.support_directSum`, `Module.support_dfinsupp`, `Module.support_finsupp`,
  `Module.support_quotient_ideal`: exactness, lattice, product, coproduct, and cyclic-quotient laws.
- `Module.annihilator_pow_le_fittingIdeal_zero_of_surjective`,
  `Module.annihilator_pow_card_le_fittingIdeal_zero`,
  `Module.support_eq_zeroLocus_fittingIdeal_zero`,
  `Module.radical_fittingIdeal_zero_eq_radical_annihilator`,
  `Module.annihilator_le_radical_fittingIdeal_zero`: zeroth Fitting ideal bridges and power bounds
  for finite modules (re-exporting `TauCeti.fittingIdeal_zero_le_annihilator`).
- `Int.primeSpecTwo`, `Int.primeSpecThree`, `Int.primeSpecFive`,
  `Module.support_quotient_span_six_int_eq_pair`, `MvPolynomial.primeSpecX`,
  `Module.support_directSum_quotient_span_prime_int`,
  `Module.not_isClosed_support_directSum_quotient_span_prime_int`,
  `Module.bot_mem_support_pi_quotient_span_prime_int`: explicit prime witnesses and infinite
  coproduct vs. product separation over $\mathbb{Z}$ and $k[X_0, X_1]$.
-/

@[expose] public section

open scoped DirectSum

universe u

/-! ### Specialization closure in the prime spectrum -/

namespace PrimeSpectrum

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- In $\mathrm{Spec}(R)$, a prime $\mathfrak{q}$ lies in the specialization closure of $s$ if and
only if it contains some prime $\mathfrak{p} \in s$. -/
theorem mem_specializationClosure_iff {s : Set (PrimeSpectrum R)} {y : PrimeSpectrum R} :
    y ∈ PaperLib.TopologicalSpace.specializationClosure s ↔ ∃ x ∈ s, x ≤ y := by
  simp_rw [PaperLib.TopologicalSpace.mem_specializationClosure_iff,
    ← PrimeSpectrum.le_iff_specializes]

/-- In $\mathrm{Spec}(R)$, the specialization closure of a subset $s$ equals the union of the
Zariski zero loci $\mathcal{V}(\mathfrak{p})$ over all $\mathfrak{p} \in s$. -/
theorem specializationClosure_eq_biUnion_zeroLocus (s : Set (PrimeSpectrum R)) :
    PaperLib.TopologicalSpace.specializationClosure s =
      ⋃ x ∈ s, PrimeSpectrum.zeroLocus (x.asIdeal : Set R) := by
  rw [PaperLib.TopologicalSpace.specializationClosure_eq_biUnion_closure_singleton]
  exact Set.iUnion₂_congr fun x _ ↦ PrimeSpectrum.closure_singleton x

end CommSemiring

end PrimeSpectrum

/-! ### Element annihilators, colon ideals, and specialization stability -/

namespace Module

section AnnihilatorAndSpecialization

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A prime $\mathfrak{p} \in \mathrm{Spec}(R)$ belongs to $\mathrm{Supp}_R(M)$ if and only if
$(0 :_R \{m\}) \le \mathfrak{p}$ for some element $m \in M$. -/
theorem mem_support_iff_exists_colon_singleton_le {p : PrimeSpectrum R} :
    p ∈ Module.support R M ↔ ∃ m : M, (⊥ : Submodule R M).colon {m} ≤ p.asIdeal := by
  simp_rw [Module.mem_support_iff_exists_annihilator, Submodule.bot_colon']

/-- The support $\mathrm{Supp}_R(M)$ equals the union over all $m \in M$ of the Zariski zero loci
$\mathcal{V}(\mathrm{Ann}_R(R \cdot m))$. -/
theorem support_eq_iUnion_zeroLocus_annihilator_span_singleton :
    Module.support R M =
      ⋃ m : M, PrimeSpectrum.zeroLocus ((Submodule.span R {m}).annihilator : Set R) := by
  ext p
  simp only [Module.mem_support_iff_exists_annihilator, Set.mem_iUnion,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

/-- The support $\mathrm{Supp}_R(M)$ equals the union over all $m \in M$ of the Zariski zero loci
$\mathcal{V}((0 :_R \{m\}))$. -/
theorem support_eq_iUnion_zeroLocus_colon_singleton :
    Module.support R M =
      ⋃ m : M, PrimeSpectrum.zeroLocus (((⊥ : Submodule R M).colon {m} : Ideal R) : Set R) := by
  simp_rw [Submodule.bot_colon']
  exact support_eq_iUnion_zeroLocus_annihilator_span_singleton

/-- If $s \subseteq M$ spans $M$ over $R$, then $\mathrm{Supp}_R(M)$ is the union over $m \in s$ of
$\mathcal{V}(\mathrm{Ann}_R(R \cdot m))$. -/
theorem support_eq_biUnion_zeroLocus_of_span_eq_top {s : Set M} (hs : Submodule.span R s = ⊤) :
    Module.support R M =
      ⋃ m ∈ s, PrimeSpectrum.zeroLocus ((Submodule.span R {m}).annihilator : Set R) := by
  ext p
  simp only [Module.mem_support_iff_of_span_eq_top hs, Set.mem_iUnion,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]

/-- For every $R$-module $M$, the support $\mathrm{Supp}_R(M)$ is contained in the Zariski zero
locus $\mathcal{V}(\mathrm{Ann}_R(M))$ of the global module annihilator. -/
theorem support_subset_zeroLocus_annihilator :
    Module.support R M ⊆ PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) := fun _ hp ↦
  (PrimeSpectrum.mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr
    (Module.annihilator_le_of_mem_support hp))

/-- The Zariski closure of $\mathrm{Supp}_R(M)$ in $\mathrm{Spec}(R)$ is contained in
$\mathcal{V}(\mathrm{Ann}_R(M))$. -/
theorem closure_support_subset_zeroLocus_annihilator :
    closure (Module.support R M) ⊆ PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) :=
  (PrimeSpectrum.isClosed_zeroLocus _).closure_subset_iff.mpr support_subset_zeroLocus_annihilator

/-- The specialization closure of $\mathrm{Supp}_R(M)$ equals $\mathrm{Supp}_R(M)$. -/
@[simp]
theorem specializationClosure_support :
    PaperLib.TopologicalSpace.specializationClosure (Module.support R M) = Module.support R M :=
  PaperLib.TopologicalSpace.StableUnderSpecialization.specializationClosure_eq
    Module.stableUnderSpecialization_support

/-- If $\mathfrak{p} \in \mathrm{Supp}_R(M)$, then its Zariski closure $\overline{\{\mathfrak{p}\}}$
is contained in $\mathrm{Supp}_R(M)$. -/
theorem closure_singleton_subset_support {p : PrimeSpectrum R} (hp : p ∈ Module.support R M) :
    closure ({p} : Set (PrimeSpectrum R)) ⊆ Module.support R M :=
  PaperLib.TopologicalSpace.StableUnderSpecialization.closure_singleton_subset
    Module.stableUnderSpecialization_support hp

/-- If $\mathfrak{p} \in \mathrm{Supp}_R(M)$, then the zero locus $\mathcal{V}(\mathfrak{p})$ is
contained in $\mathrm{Supp}_R(M)$. -/
theorem zeroLocus_subset_support_of_mem {p : PrimeSpectrum R} (hp : p ∈ Module.support R M) :
    PrimeSpectrum.zeroLocus (p.asIdeal : Set R) ⊆ Module.support R M := by
  rw [← PrimeSpectrum.closure_singleton]
  exact closure_singleton_subset_support hp

variable (R M) in
/-- For any $R$-module $M$, the following are equivalent: $M$ is a subsingleton,
$\mathrm{Supp}_R(M) = \emptyset$, $\mathrm{Ann}_R(M) = \top$, and
$\mathcal{V}(\mathrm{Ann}_R(M)) = \emptyset$. -/
theorem subsingleton_tfae :
    List.TFAE [Subsingleton M,
      Module.support R M = ∅,
      Module.annihilator R M = ⊤,
      PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) = ∅] := by
  tfae_have 1 ↔ 2 := Module.support_eq_empty_iff.symm
  tfae_have 1 ↔ 3 := by
    rw [← Submodule.annihilator_top, Submodule.annihilator_eq_top_iff, Submodule.eq_bot_iff,
      subsingleton_iff_forall_eq 0]
    simp
  tfae_have 3 ↔ 4 := PrimeSpectrum.zeroLocus_empty_iff_eq_top.symm
  tfae_finish

end AnnihilatorAndSpecialization

end Module

/-! ### Associated primes and Noetherian support stratification -/

section AssociatedPrimes

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every associated prime $\mathfrak{p} \in \mathrm{Ass}_R(M)$ belongs to the module support
$\mathrm{Supp}_R(M)$. -/
theorem IsAssociatedPrime.mem_support {p : Ideal R} (hp : IsAssociatedPrime p M) :
    (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R M := by
  rw [Module.mem_support_iff_exists_colon_singleton_le]
  obtain ⟨_, m, rfl⟩ := hp
  exact ⟨m, Ideal.le_radical⟩

/-- If $\mathfrak{p} \in \mathrm{Ass}_R(M)$ is an associated prime of $M$, then the Zariski zero
locus $\mathcal{V}(\mathfrak{p})$ is contained in $\mathrm{Supp}_R(M)$. -/
theorem IsAssociatedPrime.zeroLocus_subset_support {p : Ideal R} (hp : IsAssociatedPrime p M) :
    PrimeSpectrum.zeroLocus (p : Set R) ⊆ Module.support R M :=
  Module.zeroLocus_subset_support_of_mem (p := ⟨p, hp.isPrime⟩) hp.mem_support

namespace Module

section Noetherian

variable [IsNoetherianRing R]

/-- Over a Noetherian ring $R$, a prime $\mathfrak{p} \in \mathrm{Spec}(R)$ belongs to
$\mathrm{Supp}_R(M)$ if and only if $\mathfrak{q} \le \mathfrak{p}$ for some associated prime
$\mathfrak{q} \in \mathrm{Ass}_R(M)$. -/
theorem mem_support_iff_exists_associatedPrimes_le {p : PrimeSpectrum R} :
    p ∈ Module.support R M ↔ ∃ q ∈ associatedPrimes R M, q ≤ p.asIdeal := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq, hqp⟩ ↦ Module.mem_support_mono hqp hq.mem_support⟩
  have : Nontrivial (LocalizedModule p.asIdeal.primeCompl M) := hp
  let Rₚ := Localization.AtPrime p.asIdeal
  have : IsNoetherianRing Rₚ := IsLocalization.isNoetherianRing p.asIdeal.primeCompl Rₚ ‹_›
  obtain ⟨Q, hQ⟩ := associatedPrimes.nonempty Rₚ (LocalizedModule p.asIdeal.primeCompl M)
  have hQ_prime : Q.IsPrime := hQ.isPrime
  have hcomap : Ideal.comap (algebraMap R Rₚ) Q ∈ associatedPrimes R M := by
    open Module.associatedPrimes in
    rwa [← preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
      p.asIdeal.primeCompl Rₚ (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)] at hQ
  refine ⟨Ideal.comap (algebraMap R Rₚ) Q, hcomap, ?_⟩
  have hdisj := (IsLocalization.disjoint_under_iff p.asIdeal.primeCompl Rₚ Q).mpr hQ_prime.ne_top
  exact Set.disjoint_compl_left_iff_subset.mp hdisj

/-- Over a Noetherian ring $R$, the support $\mathrm{Supp}_R(M)$ equals the union of the zero loci
$\mathcal{V}(\mathfrak{q})$ as $\mathfrak{q}$ ranges over $\mathrm{Ass}_R(M)$. -/
theorem support_eq_biUnion_zeroLocus_associatedPrimes :
    Module.support R M = ⋃ q ∈ associatedPrimes R M, PrimeSpectrum.zeroLocus (q : Set R) := by
  ext p
  simp only [mem_support_iff_exists_associatedPrimes_le, Set.mem_iUnion,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]

/-- Over a Noetherian ring $R$, the support $\mathrm{Supp}_R(M)$ equals the specialization closure
in $\mathrm{Spec}(R)$ of the set of associated primes $\mathrm{Ass}_R(M)$. -/
theorem support_eq_specializationClosure_associatedPrimes :
    Module.support R M =
      PaperLib.TopologicalSpace.specializationClosure
        {p : PrimeSpectrum R | p.asIdeal ∈ associatedPrimes R M} := by
  rw [PrimeSpectrum.specializationClosure_eq_biUnion_zeroLocus,
    support_eq_biUnion_zeroLocus_associatedPrimes]
  ext q
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus, exists_prop]
  exact ⟨fun ⟨I, hI, hIq⟩ ↦ ⟨⟨I, hI.isPrime⟩, hI, hIq⟩, fun ⟨p, hp, hpq⟩ ↦ ⟨p.asIdeal, hp, hpq⟩⟩

/-- Over a Noetherian ring $R$, a point $\mathfrak{p} \in \mathrm{Spec}(R)$ is minimal in
$\mathrm{Supp}_R(M)$ if and only if its underlying ideal is minimal in $\mathrm{Ass}_R(M)$. -/
theorem minimal_mem_support_iff {p : PrimeSpectrum R} :
    Minimal (· ∈ Module.support R M) p ↔ Minimal (· ∈ associatedPrimes R M) p.asIdeal := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨q, hq, hqp⟩ := mem_support_iff_exists_associatedPrimes_le.mp hp.prop
    have hpeq : (⟨q, hq.isPrime⟩ : PrimeSpectrum R) = p := hp.eq_of_le hq.mem_support hqp
    have hp_mem : p.asIdeal ∈ associatedPrimes R M := congrArg PrimeSpectrum.asIdeal hpeq ▸ hq
    exact ⟨hp_mem, fun r hr hrp ↦ hp.2 (y := ⟨r, hr.isPrime⟩) hr.mem_support hrp⟩
  · refine ⟨hp.prop.mem_support, fun q hq hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq⟩ := mem_support_iff_exists_associatedPrimes_le.mp hq
    exact (hp.2 hr (hrq.trans hqp)).trans hrq

/-- Over a Noetherian ring $R$, an ideal $\mathfrak{p} \le R$ is minimal among prime ideals in
$\mathrm{Supp}_R(M)$ if and only if it is minimal in $\mathrm{Ass}_R(M)$. -/
theorem minimal_mem_support_iff_minimal_mem_associatedPrimes {p : Ideal R} :
    Minimal (fun q : Ideal R ↦ ∃ hq : q.IsPrime, (⟨q, hq⟩ : PrimeSpectrum R) ∈ Module.support R M)
        p ↔
      Minimal (· ∈ associatedPrimes R M) p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rcases hp.prop with ⟨hp_prime, hp_supp⟩
    have hmin : Minimal (· ∈ Module.support R M) ⟨p, hp_prime⟩ :=
      ⟨hp_supp, fun q hq hqp ↦ hp.2 ⟨q.isPrime, hq⟩ hqp⟩
    exact minimal_mem_support_iff.mp hmin
  · refine ⟨⟨hp.prop.isPrime, hp.prop.mem_support⟩, fun q ⟨_, hq_supp⟩ hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq⟩ := mem_support_iff_exists_associatedPrimes_le.mp hq_supp
    exact (hp.2 hr (hrq.trans hqp)).trans hrq

/-- Over a Noetherian ring $R$, every minimal element of $\mathrm{Supp}_R(M)$ is an associated
prime of $M$. -/
theorem mem_associatedPrimes_of_minimal_mem_support {p : PrimeSpectrum R}
    (hp : Minimal (· ∈ Module.support R M) p) :
    p.asIdeal ∈ associatedPrimes R M :=
  (minimal_mem_support_iff.mp hp).prop

end Noetherian

end Module

end AssociatedPrimes

/-! ### Exact sequences, submodules, products, coproducts, and cyclic quotients -/

private lemma exists_notMem_smul_add_eq_zero {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] {I : Ideal R} [I.IsPrime] {y z : A}
    (hy : ∃ r ∉ I, r • y = 0) (hz : ∃ r ∉ I, r • z = 0) :
    ∃ r ∉ I, r • (y + z) = 0 := by
  obtain ⟨r₁, hr₁, hy0⟩ := hy
  obtain ⟨r₂, hr₂, hz0⟩ := hz
  refine ⟨r₁ * r₂, I.primeCompl.mul_mem hr₁ hr₂, ?_⟩
  rw [smul_add, mul_comm r₁ r₂, mul_smul, hy0, smul_zero, zero_add,
    mul_comm r₂ r₁, mul_smul, hz0, smul_zero]

namespace Module

section ExactAndProducts

variable {R : Type*} [CommRing R]

/-- For any middle-exact sequence $N \xrightarrow{f} M \xrightarrow{g} P$ of $R$-modules,
$\mathrm{Supp}_R(M) \subseteq \mathrm{Supp}_R(N) \cup \mathrm{Supp}_R(P)$. -/
theorem support_subset_union_of_exact {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {f : N →ₗ[R] M} {g : M →ₗ[R] P} (h : Function.Exact f g) :
    Module.support R M ⊆ Module.support R N ∪ Module.support R P := by
  intro x
  contrapose
  simp only [Set.mem_union, not_or, and_imp, Module.notMem_support_iff']
  intro hN hP m
  obtain ⟨r, hr, e₁⟩ := hP (g m)
  rw [← map_smul, h] at e₁
  obtain ⟨n, hn⟩ := e₁
  obtain ⟨s, hs, e₂⟩ := hN n
  exact ⟨s * r, x.asIdeal.primeCompl.mul_mem hs hr, by
    rw [mul_smul, ← hn, ← map_smul, e₂, map_zero]⟩

/-- The support of the binary product $N \times P$ of $R$-modules is
$\mathrm{Supp}_R(N) \cup \mathrm{Supp}_R(P)$. -/
@[simp]
theorem support_prod (N P : Type*) [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] :
    Module.support R (N × P) = Module.support R N ∪ Module.support R P := by
  refine Module.support_of_exact (f := LinearMap.inl R N P) (g := LinearMap.snd R N P)
    (fun ⟨n, p⟩ ↦ ?_) LinearMap.inl_injective Prod.snd_surjective
  simp [eq_comm]

/-- For any finite family $(N_i)_{i \in \iota}$ of $R$-modules, the support of the product module
$\prod_{i \in \iota} N_i$ equals $\bigcup_{i \in \iota} \mathrm{Supp}_R(N_i)$. -/
theorem support_pi {ι : Type*} [Finite ι] (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Module.support R (∀ i, N i) = ⋃ i, Module.support R (N i) := by
  ext p
  simp only [Module.mem_support_iff', Set.mem_iUnion]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨i, m, hm⟩ ↦ ?_⟩
  · classical
    cases nonempty_fintype ι
    by_contra! H
    choose r hr hrm using fun i ↦ H i (f i)
    refine hf (∏ i, r i) (p.asIdeal.primeCompl.prod_mem fun i _ ↦ hr i) ?_
    ext i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    rw [Pi.smul_apply, hc, mul_comm, mul_smul, hrm i, smul_zero, Pi.zero_apply]
  · classical
    refine ⟨Pi.single i m, fun r hr e ↦ hm r hr ?_⟩
    simpa using congr_fun e i

/-- For an arbitrary indexed family $(N_i)_{i \in \iota}$ of $R$-modules (without finiteness or
decidability assumptions), the support of the direct sum $\bigoplus_{i \in \iota} N_i$ equals
$\bigcup_{i \in \iota} \mathrm{Supp}_R(N_i)$. -/
@[simp]
theorem support_directSum {ι : Type*} (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Module.support R (⨁ i, N i) = ⋃ i, Module.support R (N i) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i ↦
    Module.support_subset_of_injective (DirectSum.lof R ι N i) DFinsupp.single_injective)
  intro p
  contrapose
  simp only [Set.mem_iUnion, not_exists, Module.notMem_support_iff']
  intro hN x
  refine DirectSum.induction_on x ⟨1, p.asIdeal.primeCompl.one_mem, one_smul R 0⟩
    (fun i m ↦ ?_) (fun _ _ hy hz ↦ exists_notMem_smul_add_eq_zero hy hz)
  obtain ⟨r, hr, hrm⟩ := hN i m
  exact ⟨r, hr, by rw [← DirectSum.of_smul, hrm, map_zero]⟩

/-- For an arbitrary indexed family $(N_i)_{i \in \iota}$ of $R$-modules, the support of the
finitely supported dependent product $\prod^{\mathrm{fin}}_{i \in \iota} N_i$ (`DFinsupp`) equals
$\bigcup_{i \in \iota} \mathrm{Supp}_R(N_i)$. -/
@[simp]
theorem support_dfinsupp {ι : Type*} (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Module.support R (Π₀ i, N i) = ⋃ i, Module.support R (N i) :=
  support_directSum N

/-- For any index type $\iota$ and $R$-module $M$, the support of the finitely supported function
module $\iota \to_0 M$ equals $\bigcup_{i \in \iota} \mathrm{Supp}_R(M)$. -/
theorem support_finsupp (ι M : Type*) [AddCommGroup M] [Module R M] :
    Module.support R (ι →₀ M) = ⋃ _ : ι, Module.support R M := by
  classical
  rw [(finsuppLequivDFinsupp R : (ι →₀ M) ≃ₗ[R] Π₀ _ : ι, M).support_eq]
  exact support_directSum (fun _ : ι ↦ M)

/-- Over a nonempty index type $\iota$, the support of $\iota \to_0 M$ equals
$\mathrm{Supp}_R(M)$. -/
@[simp]
theorem support_finsupp_of_nonempty (ι M : Type*) [Nonempty ι] [AddCommGroup M] [Module R M] :
    Module.support R (ι →₀ M) = Module.support R M := by
  rw [support_finsupp, Set.iUnion_const]

/-- For any ideal $I \le R$, the support of the cyclic quotient module $R / I$ equals the Zariski
zero locus $\mathcal{V}(I)$. -/
@[simp]
theorem support_quotient_ideal (I : Ideal R) :
    Module.support R (R ⧸ I) = PrimeSpectrum.zeroLocus (I : Set R) := by
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]

/-- For any ideal $I \le R$, the support of $R / I$ equals the Zariski zero locus
$\mathcal{V}(\sqrt{I})$ of the radical of $I$. -/
theorem support_quotient_ideal_eq_zeroLocus_radical (I : Ideal R) :
    Module.support R (R ⧸ I) = PrimeSpectrum.zeroLocus (I.radical : Set R) := by
  rw [support_quotient_ideal, PrimeSpectrum.zeroLocus_radical]

/-- A prime $\mathfrak{p} \in \mathrm{Spec}(R)$ belongs to $\mathrm{Supp}_R(R / I)$ if and only if
$I \le \mathfrak{p}$. -/
theorem mem_support_quotient_ideal_iff {I : Ideal R} {p : PrimeSpectrum R} :
    p ∈ Module.support R (R ⧸ I) ↔ I ≤ p.asIdeal := by
  rw [support_quotient_ideal, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

end ExactAndProducts

end Module

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any submodule $N \le M$, $\mathrm{Supp}_R(M) = \mathrm{Supp}_R(N) \cup
\mathrm{Supp}_R(M / N)$. -/
theorem support_eq_union_quotient (N : Submodule R M) :
    Module.support R M = Module.support R N ∪ Module.support R (M ⧸ N) :=
  Module.support_of_exact
    (fun x ↦ (Submodule.Quotient.mk_eq_zero N).trans
      ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩)
    N.injective_subtype (Submodule.mkQ_surjective N)

/-- The support of an arbitrary indexed supremum $\bigsqcup_{i} N_i$ of submodules of $M$ equals
$\bigcup_{i} \mathrm{Supp}_R(N_i)$. -/
@[simp]
theorem support_iSup {ι : Sort*} (N : ι → Submodule R M) :
    Module.support R ↥(⨆ i, N i) = ⋃ i, Module.support R (N i) := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i ↦
    Module.support_subset_of_injective (Submodule.inclusion (le_iSup N i))
      (Submodule.inclusion_injective (le_iSup N i)))
  intro p
  contrapose
  simp only [Set.mem_iUnion, not_exists, Module.notMem_support_iff']
  intro hN ⟨x, hx⟩
  suffices ∃ r ∉ p.asIdeal, r • x = 0 by
    obtain ⟨r, hr, hrx⟩ := this
    exact ⟨r, hr, Subtype.ext hrx⟩
  refine Submodule.iSup_induction N (motive := fun y ↦ ∃ r ∉ p.asIdeal, r • y = 0) hx
    (fun i y hy ↦ ?_) ⟨1, p.asIdeal.primeCompl.one_mem, one_smul R 0⟩
    (fun _ _ hy hz ↦ exists_notMem_smul_add_eq_zero hy hz)
  obtain ⟨r, hr, hry⟩ := hN i ⟨y, hy⟩
  exact ⟨r, hr, congrArg Subtype.val hry⟩

/-- The support of the supremum $N_1 \sqcup N_2$ of two submodules of $M$ equals
$\mathrm{Supp}_R(N_1) \cup \mathrm{Supp}_R(N_2)$. -/
@[simp]
theorem support_sup (N₁ N₂ : Submodule R M) :
    Module.support R ↥(N₁ ⊔ N₂) = Module.support R N₁ ∪ Module.support R N₂ := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset
      (Module.support_subset_of_injective (Submodule.inclusion le_sup_left)
        (Submodule.inclusion_injective le_sup_left))
      (Module.support_subset_of_injective (Submodule.inclusion le_sup_right)
        (Submodule.inclusion_injective le_sup_right)))
  intro p
  contrapose
  simp only [Set.mem_union, not_or, and_imp, Module.notMem_support_iff']
  intro h₁ h₂ ⟨x, hx⟩
  rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
  have hy' : ∃ r ∉ p.asIdeal, r • y = 0 := by
    obtain ⟨r, hr, hry⟩ := h₁ ⟨y, hy⟩
    exact ⟨r, hr, congrArg Subtype.val hry⟩
  have hz' : ∃ r ∉ p.asIdeal, r • z = 0 := by
    obtain ⟨r, hr, hrz⟩ := h₂ ⟨z, hz⟩
    exact ⟨r, hr, congrArg Subtype.val hrz⟩
  obtain ⟨r, hr, hsum⟩ := exists_notMem_smul_add_eq_zero hy' hz'
  exact ⟨r, hr, Subtype.ext hsum⟩

end Submodule

/-! ### Characterization of arbitrary module supports -/

namespace Module

/-- For any subset $W \subseteq \mathrm{Spec}(R)$, the support of the direct sum
$\bigoplus_{\mathfrak{p} \in W} R / \mathfrak{p}$ equals the specialization closure of $W$. -/
theorem support_directSum_quotient_asIdeal {R : Type u} [CommRing R]
    (W : Set (PrimeSpectrum R)) :
    Module.support R (⨁ p : W, R ⧸ p.val.asIdeal) =
      PaperLib.TopologicalSpace.specializationClosure W := by
  rw [support_directSum, PrimeSpectrum.specializationClosure_eq_biUnion_zeroLocus,
    Set.biUnion_eq_iUnion]
  exact Set.iUnion_congr fun p ↦ support_quotient_ideal p.val.asIdeal

/-- A subset $W \subseteq \mathrm{Spec}(R)$ is the support of some $R$-module $M$ in the same
universe as $R$ if and only if $W$ is stable under specialization. -/
theorem exists_support_eq_iff_stableUnderSpecialization {R : Type u} [CommRing R]
    {W : Set (PrimeSpectrum R)} :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M), Module.support R M = W) ↔
      StableUnderSpecialization W :=
  ⟨fun ⟨_, _, _, hM⟩ ↦ hM ▸ Module.stableUnderSpecialization_support,
    fun hW ↦ ⟨⨁ p : W, R ⧸ p.val.asIdeal, inferInstance, inferInstance,
      (support_directSum_quotient_asIdeal W).trans
        (PaperLib.TopologicalSpace.StableUnderSpecialization.specializationClosure_eq hW)⟩⟩

end Module

/-! ### Finitely generated modules and zeroth Fitting ideals -/

private lemma ideal_pow_le_of_prod_mem {R : Type*} [CommRing R] {I J : Ideal R} :
    ∀ {n : ℕ}, (∀ r : Fin n → R, (∀ i, r i ∈ I) → ∏ i, r i ∈ J) → I ^ n ≤ J
  | 0, h => by
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    simpa using h finZeroElim finZeroElim
  | n + 1, h => by
    rw [pow_succ', Submodule.mul_le]
    intro a ha
    have ih : I ^ n ≤ Submodule.comap (LinearMap.mulLeft R a) J :=
      ideal_pow_le_of_prod_mem fun r hr ↦ by
        simpa [Fin.prod_univ_succ] using h (Fin.cons a r) (Fin.cases ha hr)
    exact fun b hb ↦ ih hb

namespace Module

section Finite

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- For a finitely generated $R$-module $M$, the Zariski closure of $\mathrm{Supp}_R(M)$ equals
$\mathcal{V}(\mathrm{Ann}_R(M))$. -/
theorem closure_support_eq_zeroLocus_annihilator :
    closure (Module.support R M) = PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) := by
  rw [Module.isClosed_support.closure_eq, Module.support_eq_zeroLocus]

/-- For a finitely generated $R$-module $M$, a prime $\mathfrak{p} \in \mathrm{Spec}(R)$ belongs to
$\mathrm{Supp}_R(M)$ if and only if $\mathfrak{p} \in \mathcal{V}(\mathrm{Ann}_R(M))$. -/
theorem mem_support_iff_mem_zeroLocus_annihilator {p : PrimeSpectrum R} :
    p ∈ Module.support R M ↔ p ∈ PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) := by
  rw [Module.support_eq_zeroLocus]

/-- For a finitely generated $R$-module $M$, the support $\mathrm{Supp}_R(M)$ equals the zero locus
$\mathcal{V}(\sqrt{\mathrm{Ann}_R(M)})$ of the radical of the module annihilator. -/
theorem support_eq_zeroLocus_radical_annihilator :
    Module.support R M = PrimeSpectrum.zeroLocus ((Module.annihilator R M).radical : Set R) := by
  rw [PrimeSpectrum.zeroLocus_radical, Module.support_eq_zeroLocus]

/-- For a finitely generated $R$-module $M$ and $\mathfrak{p} \in \mathrm{Spec}(R)$, the stalk
$M_{\mathfrak{p}}$ is a subsingleton if and only if there exists $s \in \mathrm{Ann}_R(M)$ with
$s \notin \mathfrak{p}$. -/
theorem subsingleton_localizedModule_iff_exists_mem_annihilator_notMem {p : PrimeSpectrum R} :
    Subsingleton (LocalizedModule p.asIdeal.primeCompl M) ↔
      ∃ s ∈ Module.annihilator R M, s ∉ p.asIdeal := by
  rw [← Module.notMem_support_iff, Module.mem_support_iff_of_finite, not_le_iff_exists_mem_notMem]

/-- For a finitely generated $R$-module $M$ and $f \in R$, the localized module $M_f$ is a
subsingleton if and only if $f \in \sqrt{\mathrm{Ann}_R(M)}$. -/
theorem subsingleton_away_iff_mem_radical_annihilator {f : R} :
    Subsingleton (LocalizedModule.Away f M) ↔ f ∈ (Module.annihilator R M).radical := by
  rw [LocalizedModule.subsingleton_iff_support_subset, Module.support_eq_zeroLocus,
    ← PrimeSpectrum.zeroLocus_span {f}, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff,
    Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]

/-- For a finitely generated $R$-module $M$, the support $\mathrm{Supp}_R(M)$ equals the Zariski
zero locus $\mathcal{V}(\mathrm{Fitt}_0(M))$ of the zeroth Fitting ideal. -/
theorem support_eq_zeroLocus_fittingIdeal_zero :
    Module.support R M = PrimeSpectrum.zeroLocus (TauCeti.fittingIdeal R M 0 : Set R) := by
  ext p
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe, TauCeti.fittingIdeal_le_iff_lt_finrank, Module.finrank_pos_iff]

/-- For a finitely generated $R$-module $M$, the radical of the zeroth Fitting ideal
$\mathrm{Fitt}_0(M)$ coincides with the radical of $\mathrm{Ann}_R(M)$. -/
@[simp]
theorem radical_fittingIdeal_zero_eq_radical_annihilator :
    (TauCeti.fittingIdeal R M 0).radical = (Module.annihilator R M).radical := by
  rw [← PrimeSpectrum.zeroLocus_eq_iff, ← support_eq_zeroLocus_fittingIdeal_zero,
    Module.support_eq_zeroLocus]

/-- If $M$ admits an $R$-linear surjection from $R^n$, then the $n$-th power of the annihilator
$\mathrm{Ann}_R(M)^n$ is contained in the zeroth Fitting ideal $\mathrm{Fitt}_0(M)$. -/
theorem annihilator_pow_le_fittingIdeal_zero_of_surjective {n : ℕ} {φ : (Fin n → R) →ₗ[R] M}
    (hφ : Function.Surjective φ) :
    Module.annihilator R M ^ n ≤ TauCeti.fittingIdeal R M 0 := by
  nontriviality R
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ, Module.finrank_fin_fun, Nat.sub_zero]
  refine ideal_pow_le_of_prod_mem fun r hr ↦ ?_
  let v : Fin n → (Fin n → R) := fun i ↦ r i • Pi.single i 1
  have hv : ∀ i, v i ∈ LinearMap.ker φ := fun i ↦ by
    rw [LinearMap.mem_ker, map_smul, Module.mem_annihilator.mp (hr i)]
  have hdet := Submodule.det_mem_minorsIdeal (fun j : Fin n ↦ LinearMap.proj (R := R) j) hv
  have hmat :
      (Matrix.of fun i j : Fin n ↦ LinearMap.proj (R := R) j (v i)) = Matrix.diagonal r := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.proj_apply, v, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.diagonal_apply, eq_comm]
  rwa [hmat, Matrix.det_diagonal] at hdet

/-- If a finite set $s \subseteq M$ spans $M$ over $R$, then $\mathrm{Ann}_R(M)^{|s|}$ is contained
in the zeroth Fitting ideal $\mathrm{Fitt}_0(M)$. -/
theorem annihilator_pow_card_le_fittingIdeal_zero {s : Finset M}
    (hs : Submodule.span R (s : Set M) = ⊤) :
    Module.annihilator R M ^ s.card ≤ TauCeti.fittingIdeal R M 0 := by
  classical
  let e : (Fin s.card → R) ≃ₗ[R] (s →₀ R) :=
    (Finsupp.linearEquivFunOnFinite R R (Fin s.card)).symm.trans
      (Finsupp.lcongr s.equivFin.symm (.refl R R))
  have hcomb : Function.Surjective (Finsupp.linearCombination R ((↑) : s → M)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype,
      Finset.setOfPred_mem, hs]
  exact annihilator_pow_le_fittingIdeal_zero_of_surjective
    (φ := Finsupp.linearCombination R ((↑) : s → M) ∘ₗ e.toLinearMap) (hcomb.comp e.surjective)

/-- For a finitely generated $R$-module $M$, the annihilator $\mathrm{Ann}_R(M)$ is contained in
the radical of the zeroth Fitting ideal $\mathrm{Fitt}_0(M)$
(complementing `TauCeti.fittingIdeal_zero_le_annihilator`). -/
theorem annihilator_le_radical_fittingIdeal_zero :
    Module.annihilator R M ≤ (TauCeti.fittingIdeal R M 0).radical := by
  rw [radical_fittingIdeal_zero_eq_radical_annihilator]
  exact Ideal.le_radical

end Finite

end Module

/-! ### Explicit quotient, polynomial, and infinite direct-sum witnesses -/

namespace Int

/-- The prime point $(2) \in \mathrm{Spec}(\mathbb{Z})$. -/
def primeSpecTwo : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(2 : ℤ)}, Ideal.isPrime_span_singleton_of_prime Int.prime_two⟩

/-- Explicit definition of `Int.primeSpecTwo`. -/
theorem primeSpecTwo_def :
    primeSpecTwo = ⟨Ideal.span {(2 : ℤ)}, Ideal.isPrime_span_singleton_of_prime Int.prime_two⟩ :=
  rfl

/-- The underlying prime ideal of `Int.primeSpecTwo` is $(2) \le \mathbb{Z}$. -/
@[simp, grind =]
theorem primeSpecTwo_asIdeal : primeSpecTwo.asIdeal = Ideal.span {(2 : ℤ)} :=
  rfl

/-- The prime point $(3) \in \mathrm{Spec}(\mathbb{Z})$. -/
def primeSpecThree : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(3 : ℤ)}, Ideal.isPrime_span_singleton_of_prime Int.prime_three⟩

/-- Explicit definition of `Int.primeSpecThree`. -/
theorem primeSpecThree_def :
    primeSpecThree =
      ⟨Ideal.span {(3 : ℤ)}, Ideal.isPrime_span_singleton_of_prime Int.prime_three⟩ :=
  rfl

/-- The underlying prime ideal of `Int.primeSpecThree` is $(3) \le \mathbb{Z}$. -/
@[simp, grind =]
theorem primeSpecThree_asIdeal : primeSpecThree.asIdeal = Ideal.span {(3 : ℤ)} :=
  rfl

/-- The prime point $(5) \in \mathrm{Spec}(\mathbb{Z})$. -/
def primeSpecFive : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(5 : ℤ)},
    Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))⟩

/-- Explicit definition of `Int.primeSpecFive`. -/
theorem primeSpecFive_def :
    primeSpecFive = ⟨Ideal.span {(5 : ℤ)},
      Ideal.isPrime_span_singleton_of_prime
        (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))⟩ :=
  rfl

/-- The underlying prime ideal of `Int.primeSpecFive` is $(5) \le \mathbb{Z}$. -/
@[simp, grind =]
theorem primeSpecFive_asIdeal : primeSpecFive.asIdeal = Ideal.span {(5 : ℤ)} :=
  rfl

end Int

namespace Module

/-- Over $\mathbb{Z}$, the support of $\mathbb{Z} / (6)$ in $\mathrm{Spec}(\mathbb{Z})$ equals the
Zariski zero locus $\mathcal{V}((6))$. -/
theorem support_quotient_span_six_int :
    Module.support ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) =
      PrimeSpectrum.zeroLocus (Ideal.span {(6 : ℤ)} : Set ℤ) :=
  support_quotient_ideal (Ideal.span {(6 : ℤ)})

/-- The prime ideal $(2) \in \mathrm{Spec}(\mathbb{Z})$ belongs to
$\mathrm{Supp}_{\mathbb{Z}}(\mathbb{Z} / (6))$. -/
theorem mem_support_quotient_span_six_int_two :
    Int.primeSpecTwo ∈ Module.support ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) := by
  rw [mem_support_quotient_ideal_iff, Int.primeSpecTwo_asIdeal]
  exact Ideal.span_singleton_le_span_singleton.mpr ⟨3, by norm_num⟩

/-- The prime ideal $(3) \in \mathrm{Spec}(\mathbb{Z})$ belongs to
$\mathrm{Supp}_{\mathbb{Z}}(\mathbb{Z} / (6))$. -/
theorem mem_support_quotient_span_six_int_three :
    Int.primeSpecThree ∈ Module.support ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) := by
  rw [mem_support_quotient_ideal_iff, Int.primeSpecThree_asIdeal]
  exact Ideal.span_singleton_le_span_singleton.mpr ⟨2, by norm_num⟩

/-- The prime ideal $(5) \in \mathrm{Spec}(\mathbb{Z})$ does not belong to
$\mathrm{Supp}_{\mathbb{Z}}(\mathbb{Z} / (6))$. -/
theorem notMem_support_quotient_span_six_int_five :
    Int.primeSpecFive ∉ Module.support ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) := by
  rw [mem_support_quotient_ideal_iff, Int.primeSpecFive_asIdeal,
    Ideal.span_singleton_le_span_singleton]
  rintro ⟨k, hk⟩
  omega

/-- Over $\mathbb{Z}$, the support of $\mathbb{Z} / (6)$ in $\mathrm{Spec}(\mathbb{Z})$ consists
precisely of the two prime points $(2)$ and $(3)$. -/
theorem support_quotient_span_six_int_eq_pair :
    Module.support ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) = {Int.primeSpecTwo, Int.primeSpecThree} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim (· ▸ mem_support_quotient_span_six_int_two)
    (· ▸ mem_support_quotient_span_six_int_three)⟩
  rw [mem_support_quotient_ideal_iff] at hp
  let n : ℕ := Ideal.absNorm p.asIdeal
  have hspan : Ideal.span {(n : ℤ)} = p.asIdeal := Int.ideal_span_absNorm_eq_self p.asIdeal
  have hdvd_int : (n : ℤ) ∣ 6 :=
    Ideal.mem_span_singleton.mp (hspan.symm ▸ hp (Ideal.mem_span_singleton_self (6 : ℤ)))
  have hdvd : n ∣ 6 := Int.ofNat_dvd.mp hdvd_int
  have hn0 : (n : ℤ) ≠ 0 := fun h0 ↦ by norm_num [h0] at hdvd_int
  have hprime : n.Prime :=
    Nat.prime_iff_prime_int.mpr ((Ideal.span_singleton_prime hn0).mp (hspan ▸ p.isPrime))
  have hn_le : n ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  interval_cases n
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact Or.inl (PrimeSpectrum.ext hspan.symm)
  · exact Or.inr (PrimeSpectrum.ext hspan.symm)
  · exact absurd hprime (by norm_num)
  · exact absurd hdvd (by omega)
  · exact absurd hprime (by norm_num)

end Module

namespace MvPolynomial

/-- Over an integral domain $k$, the principal ideal $(X_i) \le k[X_\sigma]$ generated by any
indeterminate $X_i$ is prime. -/
theorem isPrime_span_X {k σ : Type*} [CommRing k] [IsDomain k] (i : σ) :
    (Ideal.span ({X i} : Set (MvPolynomial σ k))).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero i)).mpr prime_X

/-- Over an integral domain $k$, the prime point $(X_i) \in \mathrm{Spec}(k[X_\sigma])$ cut out by
the $i$-th coordinate hyperplane. -/
noncomputable def primeSpecX (k : Type*) [CommRing k] [IsDomain k] {σ : Type*} (i : σ) :
    PrimeSpectrum (MvPolynomial σ k) :=
  ⟨Ideal.span {X i}, isPrime_span_X i⟩

/-- Explicit definition of `MvPolynomial.primeSpecX`. -/
theorem primeSpecX_def (k : Type*) [CommRing k] [IsDomain k] {σ : Type*} (i : σ) :
    primeSpecX k i = ⟨Ideal.span {X i}, isPrime_span_X i⟩ :=
  rfl

/-- The underlying prime ideal of `MvPolynomial.primeSpecX k i` is $(X_i)$. -/
@[simp, grind =]
theorem primeSpecX_asIdeal (k : Type*) [CommRing k] [IsDomain k] {σ : Type*} (i : σ) :
    (primeSpecX k i).asIdeal = Ideal.span {X i} :=
  rfl

/-- Over any commutative ring $k$, the support of $k[X_0, X_1] / (X_0 X_1)$ equals the Zariski zero
locus $\mathcal{V}((X_0 X_1))$. -/
theorem support_quotient_span_X_mul_X {k : Type*} [CommRing k] :
    Module.support (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) k))) =
      PrimeSpectrum.zeroLocus
        (Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) k)) :
          Set (MvPolynomial (Fin 2) k)) :=
  Module.support_quotient_ideal _

/-- Over any integral domain $k$, the coordinate prime $(X_0)$ belongs to
$\mathrm{Supp}_{k[X_0, X_1]}(k[X_0, X_1] / (X_0 X_1))$. -/
theorem mem_support_quotient_span_X_mul_X_zero (k : Type*) [CommRing k] [IsDomain k] :
    primeSpecX k (0 : Fin 2) ∈
      Module.support (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸
          Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) k))) := by
  rw [Module.mem_support_quotient_ideal_iff, primeSpecX_asIdeal]
  exact Ideal.span_singleton_le_span_singleton.mpr ⟨X 1, rfl⟩

/-- Over any integral domain $k$, the coordinate prime $(X_1)$ belongs to
$\mathrm{Supp}_{k[X_0, X_1]}(k[X_0, X_1] / (X_0 X_1))$. -/
theorem mem_support_quotient_span_X_mul_X_one (k : Type*) [CommRing k] [IsDomain k] :
    primeSpecX k (1 : Fin 2) ∈
      Module.support (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸
          Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) k))) := by
  rw [Module.mem_support_quotient_ideal_iff, primeSpecX_asIdeal]
  exact Ideal.span_singleton_le_span_singleton.mpr ⟨X 0, mul_comm _ _⟩

/-- Over any integral domain $k$, the generic point $(0)$ does not belong to
$\mathrm{Supp}_{k[X_0, X_1]}(k[X_0, X_1] / (X_0 X_1))$. -/
theorem bot_notMem_support_quotient_span_X_mul_X (k : Type*) [CommRing k] [IsDomain k] :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin 2) k)) ∉
      Module.support (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸
          Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) k))) := by
  rw [Module.mem_support_quotient_ideal_iff, le_bot_iff, Ideal.span_singleton_eq_bot]
  exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)

end MvPolynomial

namespace Module

/-- Over $\mathbb{Z}$, the support of the infinite direct sum
$\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$ consists precisely of the nonzero prime ideals of
$\mathbb{Z}$. -/
theorem support_directSum_quotient_span_prime_int :
    Module.support ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) =
      {q : PrimeSpectrum ℤ | q.asIdeal ≠ ⊥} := by
  ext q
  rw [support_directSum, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp⟩ hbot ↦ ?_, fun hq ↦ ?_⟩
  · rw [support_quotient_ideal, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      hbot, le_bot_iff, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] at hp
    exact p.property.ne_zero hp
  · let p : ℕ := Ideal.absNorm q.asIdeal
    have hp0 : (p : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hq)
    have hspan : Ideal.span {(p : ℤ)} = q.asIdeal := Int.ideal_span_absNorm_eq_self q.asIdeal
    have hp : p.Prime :=
      Nat.prime_iff_prime_int.mpr ((Ideal.span_singleton_prime hp0).mp (hspan ▸ q.isPrime))
    exact ⟨⟨p, hp⟩, mem_support_quotient_ideal_iff.mpr hspan.le⟩

/-- The generic point $(0) \in \mathrm{Spec}(\mathbb{Z})$ does not belong to the support of
$\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$. -/
theorem bot_notMem_support_directSum_quotient_span_prime_int :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∉
      Module.support ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) := by
  rw [support_directSum_quotient_span_prime_int, Set.mem_ofPred_eq]
  exact not_not.mpr rfl

/-- The global annihilator of $\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$ over $\mathbb{Z}$ is
the zero ideal, showing that $\mathrm{Supp}_R(M) \subsetneq \mathcal{V}(\mathrm{Ann}_R(M))$ can be
strict when $M$ is not finitely generated. -/
theorem annihilator_directSum_quotient_span_prime_int :
    Module.annihilator ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) = ⊥ := by
  rw [eq_bot_iff]
  intro n hn
  rw [Submodule.mem_bot]
  by_contra hn0
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  have hmem : (⟨Ideal.span {(p : ℤ)},
      Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)⟩ : PrimeSpectrum ℤ) ∈
      Module.support ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) := by
    rw [support_directSum_quotient_span_prime_int, Set.mem_ofPred_eq, ne_eq,
      Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact hp.ne_zero
  have hle := Module.annihilator_le_of_mem_support hmem hn
  rw [Ideal.mem_span_singleton] at hle
  have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp hle
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hdvd) (by omega)

/-- The support of $\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$ is not Zariski closed in
$\mathrm{Spec}(\mathbb{Z})$. -/
theorem not_isClosed_support_directSum_quotient_span_prime_int :
    ¬ IsClosed (Module.support ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)})) := by
  intro hcl
  rcases (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hcl with ⟨I, hI⟩
  have hI_ne_bot : I ≠ ⊥ := by
    rintro rfl
    apply bot_notMem_support_directSum_quotient_span_prime_int
    rw [hI, PrimeSpectrum.zeroLocus_bot]
    exact Set.mem_univ _
  obtain ⟨n, hnI, hn0⟩ := (Submodule.ne_bot_iff I).mp hI_ne_bot
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  have hmem : (⟨Ideal.span {(p : ℤ)},
      Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)⟩ : PrimeSpectrum ℤ) ∈
      PrimeSpectrum.zeroLocus (I : Set ℤ) := by
    rw [← hI, support_directSum_quotient_span_prime_int, Set.mem_ofPred_eq, ne_eq,
      Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact hp.ne_zero
  have hpn : n ∈ Ideal.span {(p : ℤ)} := hmem hnI
  rw [Ideal.mem_span_singleton] at hpn
  have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp hpn
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hdvd) (by omega)

/-- The generic point $(0) \in \mathrm{Spec}(\mathbb{Z})$ belongs to the support of the infinite
product $\prod_{p \text{ prime}} \mathbb{Z} / (p)$, showing that `Module.support_pi` fails without
`[Finite ι]`. -/
theorem bot_mem_support_pi_quotient_span_prime_int :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∈
      Module.support ℤ (∀ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) := by
  rw [Module.mem_support_iff']
  refine ⟨fun _ ↦ 1, fun r hr hrm ↦ ?_⟩
  have hr0 : r ≠ 0 := by simpa using hr
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (r.natAbs + 1)
  have h0 : Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) r = 0 := by
    have := congr_fun hrm ⟨p, hp⟩
    simpa [Int.zsmul_eq_mul] using this
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hdvd : p ∣ r.natAbs := Int.natCast_dvd.mp h0
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hr0) hdvd) (by omega)

end Module
