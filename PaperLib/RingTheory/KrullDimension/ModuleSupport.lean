module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import TauCeti.RingTheory.KrullDimension.Module

import PaperLib.RingTheory.KrullDimension.Product
import PaperLib.RingTheory.Support.BaseChange
import PaperLib.RingTheory.Support.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Support Krull Dimension of Modules

This module develops the calculus of the support Krull dimension
`Module.supportDim R M = Order.krullDim (Module.support R M)` of a module `M` over a commutative
ring `R`, building on `Mathlib.RingTheory.KrullDimension.Module`,
`TauCeti.RingTheory.KrullDimension.Module`, `PaperLib.RingTheory.KrullDimension.Product`, and
`PaperLib.RingTheory.Support`:

* **Specialization upper-set structure, monotonicity, and exact sequences**:
  Because `Module.support R M` is an upper set in `PrimeSpectrum R`, monotonicity and upper-set
  unions yield `Module.supportDim R N ≤ max (Module.supportDim R M) (Module.supportDim R P)` for
  any middle-exact sequence `M →ₗ[R] N →ₗ[R] P`, with equality when the first map is injective and
  the second is surjective, and `Module.supportDim R M = max (Module.supportDim R N)
  (Module.supportDim R (M ⧸ N))` for every submodule `N ≤ M`.
* **Submodule sums, direct sums, finitely supported functions, and products**:
  `Module.supportDim` converts binary and arbitrary submodule suprema, direct sums `⨁ i, M i`,
  finitely supported dependent products `Π₀ i, M i`, finitely supported function modules
  `ι →₀ M`, binary products `M × N`, and finite products `∀ i, M i` into maxima and suprema of the
  component dimensions. Over `ℤ`, the infinite product `∀ p : Nat.Primes, ℤ ⧸ Ideal.span {(p : ℤ)}`
  has support dimension `1` while every factor has support dimension `0`, showing that `[Finite ι]`
  cannot be dropped for direct products.
* **Minimal-prime and associated-prime formulas**:
  For a finitely generated module `M` over an arbitrary (not necessarily Noetherian) commutative
  ring `R`, `Module.supportDim R M = ⨆ p ∈ (Module.annihilator R M).minimalPrimes,
  ringKrullDim (R ⧸ p)`. Over a Noetherian ring `R`, for an arbitrary (not necessarily finitely
  generated) `R`-module `M`, `Module.supportDim R M = ⨆ p ∈ associatedPrimes R M,
  ringKrullDim (R ⧸ p)`.
* **Localization, local-to-global suprema, tensor products, and surjective scalar restriction**:
  Localization cannot increase support dimension (`IsLocalizedModule.supportDim_le`,
  `LocalizedModule.supportDim_le`), and `Module.supportDim R M` equals the supremum of
  `Module.supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M)` over all prime
  ideals `p` as well as over all maximal ideals `m`. Tensor products satisfy
  `Module.supportDim R (M ⊗[R] N) ≤ min (Module.supportDim R M) (Module.supportDim R N)` in
  general and `= ringKrullDim (R ⧸ (Module.annihilator R M ⊔ Module.annihilator R N))` when both
  factors are finite, with strict-inequality witnesses `(ℤ ⧸ (2)) ⊗[ℤ] (ℤ ⧸ (3))` and
  `(ℤ ⧸ (2)) ⊗[ℤ] ℚ` over `ℤ`. Finally, restriction of scalars along any surjective ring or
  algebra homomorphism preserves `Module.supportDim`.

## Main declarations

* `Module.isUpperSet_support`, `Module.supportDim_nonneg_of_nontrivial`,
  `Module.supportDim_le_of_support_subset`, `Module.supportDim_of_support_eq_univ`,
  `Module.supportDim_of_isTorsionFree`: basic order and support bridges for `Module.supportDim`.
* `Module.supportDim_le_max_of_exact`, `Module.supportDim_of_exact`,
  `Submodule.supportDim_eq_max_quotient`, `Submodule.supportDim_sup`, `Submodule.supportDim_iSup`:
  exact-sequence bounds and submodule sum formulas.
* `Module.supportDim_directSum`, `Module.supportDim_dfinsupp`, `Module.supportDim_finsupp`,
  `Module.supportDim_finsupp_of_nonempty`, `Module.supportDim_finsupp_of_isEmpty`,
  `Module.supportDim_prod`, `Module.supportDim_pi`: coproduct and finite-product formulas.
* `Module.supportDim_quotient_span_natPrime_int`, `Module.supportDim_quotient_span_prime_int`,
  `Module.iSup_supportDim_quotient_span_prime_int`, `Module.support_pi_quotient_span_prime_int`,
  `Module.supportDim_pi_quotient_span_prime_int`,
  `Module.supportDim_pi_quotient_span_prime_int_ne_iSup`: infinite-product sharpness witness over
  `ℤ`.
* `Module.supportDim_eq_iSup_minimalPrimes_annihilator`,
  `Module.supportDim_eq_iSup_associatedPrimes`,
  `Module.supportDim_localizedModule_eq_zero_iff`: minimal-prime and associated-prime dimension
  formulas and stalk zero-dimensionality characterization.
* `IsLocalizedModule.supportDim_le`, `LocalizedModule.supportDim_le`,
  `Module.supportDim_eq_iSup_localization_atPrime`,
  `Module.supportDim_eq_iSup_localization_maximal`: localization monotonicity and local-to-global
  suprema.
* `Module.supportDim_tensorProduct_le`, `Module.supportDim_tensorProduct_of_finite`,
  `Module.supportDim_quotient_tensorProduct_quotient`, `IsTensorProduct.supportDim_le`,
  `IsTensorProduct.supportDim_eq_of_finite`, `Module.supportDim_rat_int`,
  `Module.supportDim_quotient_span_two_tensorProduct_three_int`,
  `Module.supportDim_quotient_span_two_tensorProduct_three_int_lt_min`,
  `Module.supportDim_quotient_span_two_tensorProduct_rat`,
  `Module.supportDim_quotient_span_two_tensorProduct_rat_lt_min`: tensor product bounds, finite
  formulas, and strict-inequality witnesses over `ℤ`.
* `Module.supportDim_of_ringHom_surjective`, `Module.supportDim_compHom_of_surjective`: invariance
  under surjective restriction of scalars.
-/

public section

open scoped DirectSum TensorProduct

/-! ### Upper-set structure, basic support bridges, and exact sequences -/

namespace Module

section BasicBridges

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (R M) in
/-- For every `R`-module `M`, its support `Module.support R M` is an upper set with respect to
ideal inclusion in `PrimeSpectrum R`. -/
theorem isUpperSet_support : IsUpperSet (Module.support R M) :=
  fun _ _ hpq hp ↦ Module.mem_support_mono hpq hp

variable (R M) in
/-- Every nontrivial `R`-module `M` has nonnegative support Krull dimension. -/
theorem supportDim_nonneg_of_nontrivial [Nontrivial M] : 0 ≤ Module.supportDim R M := by
  have : Nonempty (Module.support R M) :=
    (Module.nonempty_support_of_nontrivial (R := R)).to_subtype
  exact Order.krullDim_nonneg

/-- An inclusion of module supports `Module.support R M ⊆ Module.support R N` implies the
corresponding inequality `Module.supportDim R M ≤ Module.supportDim R N` of support Krull
dimensions. -/
theorem supportDim_le_of_support_subset (h : Module.support R M ⊆ Module.support R N) :
    Module.supportDim R M ≤ Module.supportDim R N :=
  Order.krullDim_le_of_strictMono (Set.inclusion h) fun _ _ hlt ↦ hlt

/-- Any `R`-module `M` with full support `Module.support R M = Set.univ` satisfies
`Module.supportDim R M = ringKrullDim R`. -/
theorem supportDim_of_support_eq_univ (h : Module.support R M = Set.univ) :
    Module.supportDim R M = ringKrullDim R := by
  let e : (Set.univ : Set (PrimeSpectrum R)) ≃o PrimeSpectrum R :=
    { Equiv.Set.univ (PrimeSpectrum R) with map_rel_iff' := .rfl }
  rw [Module.supportDim, h]
  exact Order.krullDim_eq_of_orderIso e

variable (R M) in
/-- Over an integral domain `R`, every nontrivial torsion-free `R`-module `M` has support Krull
dimension equal to `ringKrullDim R`. -/
theorem supportDim_of_isTorsionFree [IsDomain R] [IsTorsionFree R M] [Nontrivial M] :
    Module.supportDim R M = ringKrullDim R :=
  supportDim_of_support_eq_univ Module.support_of_isTorsionFree

end BasicBridges

section ExactSequences

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- For any middle-exact sequence `M →ₗ[R] N →ₗ[R] P` of `R`-modules,
`Module.supportDim R N ≤ max (Module.supportDim R M) (Module.supportDim R P)`. -/
theorem supportDim_le_max_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g) :
    Module.supportDim R N ≤ max (Module.supportDim R M) (Module.supportDim R P) := by
  calc Module.supportDim R N
      ≤ Order.krullDim (Module.support R M ∪ Module.support R P : Set (PrimeSpectrum R)) :=
        Order.krullDim_le_of_strictMono
          (Set.inclusion (Module.support_subset_union_of_exact h)) fun _ _ hlt ↦ hlt
    _ = max (Module.supportDim R M) (Module.supportDim R P) :=
        Order.krullDim_union_of_isUpperSet (isUpperSet_support R M) (isUpperSet_support R P)

/-- For any short exact sequence `0 → M →ₗ[R] N →ₗ[R] P → 0` of `R`-modules (`f` injective,
`g` surjective, and `Function.Exact f g`),
`Module.supportDim R N = max (Module.supportDim R M) (Module.supportDim R P)`. -/
theorem supportDim_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.supportDim R N = max (Module.supportDim R M) (Module.supportDim R P) := by
  rw [Module.supportDim, Module.support_of_exact h hf hg,
    Order.krullDim_union_of_isUpperSet (isUpperSet_support R M) (isUpperSet_support R P)]
  rfl

end ExactSequences

end Module

/-! ### Submodule quotients and submodule sums -/

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For every submodule `N ≤ M`, the support Krull dimension of `M` equals the maximum of
`Module.supportDim R N` and `Module.supportDim R (M ⧸ N)`. -/
theorem supportDim_eq_max_quotient (N : Submodule R M) :
    Module.supportDim R M = max (Module.supportDim R N) (Module.supportDim R (M ⧸ N)) := by
  rw [Module.supportDim, N.support_eq_union_quotient,
    Order.krullDim_union_of_isUpperSet (Module.isUpperSet_support R N)
      (Module.isUpperSet_support R (M ⧸ N))]
  rfl

/-- The support Krull dimension of the supremum `N₁ ⊔ N₂` of two submodules of `M` equals the
maximum of `Module.supportDim R N₁` and `Module.supportDim R N₂`. -/
@[simp]
theorem supportDim_sup (N₁ N₂ : Submodule R M) :
    Module.supportDim R ↥(N₁ ⊔ N₂) = max (Module.supportDim R N₁) (Module.supportDim R N₂) := by
  rw [Module.supportDim, N₁.support_sup N₂,
    Order.krullDim_union_of_isUpperSet (Module.isUpperSet_support R N₁)
      (Module.isUpperSet_support R N₂)]
  rfl

/-- The support Krull dimension of an arbitrary indexed supremum `⨆ i, N i` of submodules of `M`
equals `⨆ i, Module.supportDim R (N i)`. -/
@[simp]
theorem supportDim_iSup {ι : Sort*} (N : ι → Submodule R M) :
    Module.supportDim R ↥(⨆ i, N i) = ⨆ i, Module.supportDim R (N i) := by
  rw [Module.supportDim, Submodule.support_iSup,
    Order.krullDim_iUnion_of_isUpperSet (fun i ↦ Module.isUpperSet_support R (N i))]
  rfl

end Submodule

/-! ### Direct sums, finitely supported functions, finite products, and infinite-product witness -/

namespace Module

section CoproductsAndProducts

variable {R : Type*} [CommRing R]

variable (R) in
/-- For an arbitrary family `M : ι → Type*` of `R`-modules (without finiteness or decidability
hypotheses on `ι`), the support Krull dimension of the direct sum `⨁ i, M i` equals
`⨆ i, Module.supportDim R (M i)`. -/
@[simp]
theorem supportDim_directSum {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.supportDim R (⨁ i, M i) = ⨆ i, Module.supportDim R (M i) := by
  rw [Module.supportDim, Module.support_directSum,
    Order.krullDim_iUnion_of_isUpperSet (fun i ↦ isUpperSet_support R (M i))]
  rfl

variable (R) in
/-- For an arbitrary family `M : ι → Type*` of `R`-modules, the support Krull dimension of the
finitely supported dependent product `Π₀ i, M i` equals `⨆ i, Module.supportDim R (M i)`. -/
theorem supportDim_dfinsupp {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.supportDim R (Π₀ i, M i) = ⨆ i, Module.supportDim R (M i) :=
  supportDim_directSum R M

variable (R) in
/-- For any index type `ι` and `R`-module `M`, the support Krull dimension of the finitely
supported function module `ι →₀ M` equals `⨆ _ : ι, Module.supportDim R M`. -/
theorem supportDim_finsupp (ι M : Type*) [AddCommGroup M] [Module R M] :
    Module.supportDim R (ι →₀ M) = ⨆ _ : ι, Module.supportDim R M := by
  rw [Module.supportDim, Module.support_finsupp,
    Order.krullDim_iUnion_of_isUpperSet (fun _ ↦ isUpperSet_support R M)]
  rfl

variable (R) in
/-- Over a nonempty index type `ι`, the support Krull dimension of `ι →₀ M` equals
`Module.supportDim R M`. -/
@[simp]
theorem supportDim_finsupp_of_nonempty (ι M : Type*) [Nonempty ι] [AddCommGroup M] [Module R M] :
    Module.supportDim R (ι →₀ M) = Module.supportDim R M := by
  rw [supportDim_finsupp, iSup_const]

variable (R) in
/-- Over an empty index type `ι`, the support Krull dimension of `ι →₀ M` is `⊥`. -/
@[simp]
theorem supportDim_finsupp_of_isEmpty (ι M : Type*) [IsEmpty ι] [AddCommGroup M] [Module R M] :
    Module.supportDim R (ι →₀ M) = ⊥ :=
  Module.supportDim_eq_bot_of_subsingleton R (ι →₀ M)

variable (R) in
/-- The support Krull dimension of the binary product `M × N` of two `R`-modules equals
`max (Module.supportDim R M) (Module.supportDim R N)`. -/
@[simp]
theorem supportDim_prod (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    Module.supportDim R (M × N) = max (Module.supportDim R M) (Module.supportDim R N) := by
  rw [Module.supportDim, Module.support_prod,
    Order.krullDim_union_of_isUpperSet (isUpperSet_support R M) (isUpperSet_support R N)]
  rfl

variable (R) in
/-- For any finite family `M : ι → Type*` of `R`-modules, the support Krull dimension of the
product module `∀ i, M i` equals `⨆ i, Module.supportDim R (M i)`. -/
theorem supportDim_pi {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.supportDim R (∀ i, M i) = ⨆ i, Module.supportDim R (M i) := by
  rw [Module.supportDim, Module.support_pi,
    Order.krullDim_iUnion_of_isUpperSet (fun i ↦ isUpperSet_support R (M i))]
  rfl

end CoproductsAndProducts

section InfiniteProductWitness

/-- For every prime natural number `p`, the cyclic `ℤ`-module `ℤ ⧸ Ideal.span {(p : ℤ)}` has
support Krull dimension `0`. -/
theorem supportDim_quotient_span_natPrime_int {p : ℕ} (hp : p.Prime) :
    Module.supportDim ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) = 0 := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Prime.isMaximal_span_singleton hp_int
  rw [Module.supportDim_quotient_eq_ringKrullDim]
  exact ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax)

/-- For every `p : Nat.Primes`, the cyclic `ℤ`-module `ℤ ⧸ Ideal.span {(p : ℤ)}` has support Krull
dimension `0`. -/
@[simp]
theorem supportDim_quotient_span_prime_int (p : Nat.Primes) :
    Module.supportDim ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) = 0 :=
  supportDim_quotient_span_natPrime_int p.property

/-- The supremum of `Module.supportDim ℤ (ℤ ⧸ Ideal.span {(p : ℤ)})` over all primes
`p : Nat.Primes` equals `0`. -/
theorem iSup_supportDim_quotient_span_prime_int :
    (⨆ p : Nat.Primes, Module.supportDim ℤ (ℤ ⧸ Ideal.span {(p : ℤ)})) = 0 := by
  simp [supportDim_quotient_span_prime_int]

/-- Over `ℤ`, the support of the infinite product `∀ p : Nat.Primes, ℤ ⧸ Ideal.span {(p : ℤ)}` is
the entire prime spectrum `Set.univ`. -/
theorem support_pi_quotient_span_prime_int :
    Module.support ℤ (∀ p : Nat.Primes, ℤ ⧸ Ideal.span {(p : ℤ)}) = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  have hle : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ≤ q := bot_le
  exact isUpperSet_support ℤ _ hle Module.bot_mem_support_pi_quotient_span_prime_int

/-- Over `ℤ`, the infinite product `∀ p : Nat.Primes, ℤ ⧸ Ideal.span {(p : ℤ)}` has support Krull
dimension `1`. -/
@[simp]
theorem supportDim_pi_quotient_span_prime_int :
    Module.supportDim ℤ (∀ p : Nat.Primes, ℤ ⧸ Ideal.span {(p : ℤ)}) = 1 := by
  rw [supportDim_of_support_eq_univ support_pi_quotient_span_prime_int]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

/-- Sharpness of `[Finite ι]` in `Module.supportDim_pi`: over `ℤ`, the infinite product
`∀ p : Nat.Primes, ℤ ⧸ Ideal.span {(p : ℤ)}` has support Krull dimension `1`, strictly larger than
the supremum `0` of the factor dimensions. -/
theorem supportDim_pi_quotient_span_prime_int_ne_iSup :
    Module.supportDim ℤ (∀ p : Nat.Primes, ℤ ⧸ Ideal.span {(p : ℤ)}) ≠
      ⨆ p : Nat.Primes, Module.supportDim ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) := by
  rw [supportDim_pi_quotient_span_prime_int, iSup_supportDim_quotient_span_prime_int]
  decide

end InfiniteProductWitness

/-! ### Minimal-prime and associated-prime dimension formulas -/

section MinimalAndAssociatedPrimes

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- For a finitely generated `R`-module `M` over an arbitrary commutative ring `R` (without
Noetherian assumptions), `Module.supportDim R M` equals the supremum of `ringKrullDim (R ⧸ p)` over
all minimal primes `p` of `Module.annihilator R M`. -/
theorem supportDim_eq_iSup_minimalPrimes_annihilator [Module.Finite R M] :
    Module.supportDim R M =
      ⨆ p ∈ (Module.annihilator R M).minimalPrimes, ringKrullDim (R ⧸ p) := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
    ringKrullDim_quotient_eq_iSup_minimalPrimes]

variable (R M) in
/-- Over a Noetherian ring `R`, for an arbitrary `R`-module `M` (without finite-generation
assumptions), `Module.supportDim R M` equals the supremum of `ringKrullDim (R ⧸ p)` over all
associated primes `p ∈ associatedPrimes R M`. -/
theorem supportDim_eq_iSup_associatedPrimes [IsNoetherianRing R] :
    Module.supportDim R M = ⨆ p ∈ associatedPrimes R M, ringKrullDim (R ⧸ p) := by
  have hunion : Module.support R M =
      ⋃ p : associatedPrimes R M, PrimeSpectrum.zeroLocus (p.val : Set R) := by
    rw [Module.support_eq_biUnion_zeroLocus_associatedPrimes, Set.biUnion_eq_iUnion]
  rw [Module.supportDim, hunion,
    Order.krullDim_iUnion_of_isUpperSet (fun p ↦ PrimeSpectrum.isUpperSet_zeroLocus _),
    ← iSup_subtype'']
  exact iSup_congr fun p ↦ (ringKrullDim_quotient p.val).symm

/-- Over a Noetherian ring `R`, for a finite `R`-module `M` and any prime ideal `p` of `R`
(without assuming `Module.annihilator R M ≤ p`), the localized module `M_p` has support Krull
dimension `0` over `R_p` if and only if `p` is a minimal prime of `Module.annihilator R M`. -/
theorem supportDim_localizedModule_eq_zero_iff [IsNoetherianRing R] [Module.Finite R M]
    {p : Ideal R} [p.IsPrime] :
    Module.supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M) = 0 ↔
      p ∈ (Module.annihilator R M).minimalPrimes := by
  refine ⟨fun h0 ↦ ?_, fun hp_min ↦ ?_⟩
  · have hne_bot :
        Module.supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M) ≠ ⊥ := by
      rw [h0]
      exact WithBot.coe_ne_bot
    have hnt : Nontrivial (LocalizedModule p.primeCompl M) :=
      (Module.supportDim_ne_bot_iff_nontrivial _ _).mp hne_bot
    have hp : Module.annihilator R M ≤ p :=
      Module.annihilator_le_of_mem_support (p := ⟨p, ‹_›⟩) hnt
    exact (Module.supportDim_localizedModule_nonpos_iff hp).mp h0.le
  · have hp : Module.annihilator R M ≤ p := hp_min.1.2
    have hnt : Nontrivial (LocalizedModule p.primeCompl M) :=
      Module.mem_support_iff_of_finite (p := ⟨p, ‹_›⟩).mpr hp
    exact le_antisymm ((Module.supportDim_localizedModule_nonpos_iff hp).mpr hp_min)
      (supportDim_nonneg_of_nontrivial _ _)

end MinimalAndAssociatedPrimes

end Module

/-! ### Localization monotonicity and local-to-global suprema -/

section LocalizationMonotonicity

variable {R R' M M' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M']

/-- If `R'` is an `S`-localization of `R` and `f : M →ₗ[R] M'` exhibits `M'` as an `S`-localized
module with compatible `R'`-action, then `Module.supportDim R' M' ≤ Module.supportDim R M`. -/
theorem IsLocalizedModule.supportDim_le (S : Submonoid R) [IsLocalization S R']
    (f : M →ₗ[R] M') [IsLocalizedModule S f] :
    Module.supportDim R' M' ≤ Module.supportDim R M :=
  Order.krullDim_le_of_strictMono
    (fun q ↦ ⟨PrimeSpectrum.comap (algebraMap R R') q.val,
      (IsLocalizedModule.mem_support_iff S f).mp q.property⟩)
    fun _ _ hlt ↦ (IsLocalization.orderEmbedding S R').strictMono hlt

end LocalizationMonotonicity

section CanonicalLocalizedModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any multiplicative submonoid `S` of `R`, the localized module `LocalizedModule S M` over
`Localization S` satisfies
`Module.supportDim (Localization S) (LocalizedModule S M) ≤ Module.supportDim R M`. -/
theorem LocalizedModule.supportDim_le (S : Submonoid R) :
    Module.supportDim (Localization S) (LocalizedModule S M) ≤ Module.supportDim R M :=
  IsLocalizedModule.supportDim_le S (LocalizedModule.mkLinearMap S M)

namespace Module

variable (R M)

/-- Over an arbitrary commutative ring `R`, the support Krull dimension of any `R`-module `M`
equals the supremum over all maximal ideals `m` of `R` of the localized support Krull dimension
`Module.supportDim (Localization.AtPrime m) (LocalizedModule m.primeCompl M)`. -/
theorem supportDim_eq_iSup_localization_maximal :
    Module.supportDim R M =
      ⨆ (m : Ideal R) (_ : m.IsMaximal),
        Module.supportDim (Localization.AtPrime m) (LocalizedModule m.primeCompl M) := by
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup₂_le fun m hm ↦ ?_)
  · obtain ⟨m, hm, hm_le⟩ :=
      Ideal.exists_le_maximal s.last.val.asIdeal s.last.val.isPrime.ne_top
    have := hm.isPrime
    have hdisj : ∀ k : Fin (s.length + 1), Disjoint (m.primeCompl : Set R) (s k).val.asIdeal :=
      fun k ↦ Set.disjoint_left.mpr fun _ hx hxk ↦
        hx (hm_le ((s.monotone (Fin.le_last k)) hxk))
    let e := (IsLocalization.primeSpectrumOrderIso m.primeCompl (Localization.AtPrime m)).symm
    have hmem : ∀ k : Fin (s.length + 1),
        e ⟨(s k).val, hdisj k⟩ ∈
          Module.support (Localization.AtPrime m) (LocalizedModule m.primeCompl M) := by
      intro k
      rw [LocalizedModule.mem_support_iff]
      have hcomap :
          PrimeSpectrum.comap (algebraMap R (Localization.AtPrime m)) (e ⟨(s k).val, hdisj k⟩) =
            (s k).val := by
        have happ := (IsLocalization.primeSpectrumOrderIso
          m.primeCompl (Localization.AtPrime m)).apply_symm_apply ⟨(s k).val, hdisj k⟩
        exact congrArg Subtype.val happ
      rw [hcomap]
      exact (s k).property
    let s' : LTSeries (Module.support (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) :=
      { length := s.length
        toFun := fun k ↦ ⟨e ⟨(s k).val, hdisj k⟩, hmem k⟩
        step := fun k ↦ e.strictMono (Subtype.mk_lt_mk.mpr (s.step k)) }
    exact le_iSup₂_of_le m hm (le_iSup (fun r : LTSeries _ ↦ (r.length : WithBot ℕ∞)) s')
  · have := hm.isPrime
    exact LocalizedModule.supportDim_le m.primeCompl

/-- Over an arbitrary commutative ring `R`, the support Krull dimension of any `R`-module `M`
equals the supremum over all prime ideals `p : PrimeSpectrum R` of the localized support Krull
dimension `Module.supportDim (Localization.AtPrime p.asIdeal)
(LocalizedModule p.asIdeal.primeCompl M)`. -/
theorem supportDim_eq_iSup_localization_atPrime :
    Module.supportDim R M =
      ⨆ p : PrimeSpectrum R,
        Module.supportDim (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M) := by
  refine le_antisymm ?_ (iSup_le fun p ↦ LocalizedModule.supportDim_le p.asIdeal.primeCompl)
  rw [supportDim_eq_iSup_localization_maximal R M]
  exact iSup₂_le fun m hm ↦ le_iSup_of_le ⟨m, hm.isPrime⟩ le_rfl

end Module

end CanonicalLocalizedModule

/-! ### Tensor products and strict-inequality witnesses over `ℤ` -/

section TensorProducts

namespace Module

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (R M N) in
/-- For arbitrary `R`-modules `M` and `N` (without finiteness hypotheses),
`Module.supportDim R (M ⊗[R] N) ≤ min (Module.supportDim R M) (Module.supportDim R N)`. -/
theorem supportDim_tensorProduct_le :
    Module.supportDim R (M ⊗[R] N) ≤ min (Module.supportDim R M) (Module.supportDim R N) :=
  le_min
    (supportDim_le_of_support_subset
      (Module.support_tensorProduct_subset.trans Set.inter_subset_left))
    (supportDim_le_of_support_subset
      (Module.support_tensorProduct_subset.trans Set.inter_subset_right))

variable (R M N) in
/-- For finitely generated `R`-modules `M` and `N`, the support Krull dimension of `M ⊗[R] N`
equals `ringKrullDim (R ⧸ (Module.annihilator R M ⊔ Module.annihilator R N))`. -/
theorem supportDim_tensorProduct_of_finite [Module.Finite R M] [Module.Finite R N] :
    Module.supportDim R (M ⊗[R] N) =
      ringKrullDim (R ⧸ (Module.annihilator R M ⊔ Module.annihilator R N)) := by
  rw [Module.supportDim, Module.support_tensorProduct, Module.support_eq_zeroLocus,
    Module.support_eq_zeroLocus, ← PrimeSpectrum.zeroLocus_sup, ← ringKrullDim_quotient]

/-- For any ideals `I` and `J` of a commutative ring `R`, the support Krull dimension of
`(R ⧸ I) ⊗[R] (R ⧸ J)` over `R` equals `ringKrullDim (R ⧸ (I ⊔ J))`. -/
@[simp]
theorem supportDim_quotient_tensorProduct_quotient (I J : Ideal R) :
    Module.supportDim R ((R ⧸ I) ⊗[R] (R ⧸ J)) = ringKrullDim (R ⧸ (I ⊔ J)) := by
  rw [supportDim_tensorProduct_of_finite, Ideal.annihilator_quotient, Ideal.annihilator_quotient]

end Module

section IsTensorProduct

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N →ₗ[R] P}

/-- If `f : M →ₗ[R] N →ₗ[R] P` exhibits `P` as a tensor product of `M` and `N` over `R`, then
`Module.supportDim R P ≤ min (Module.supportDim R M) (Module.supportDim R N)`. -/
theorem IsTensorProduct.supportDim_le (hf : IsTensorProduct f) :
    Module.supportDim R P ≤ min (Module.supportDim R M) (Module.supportDim R N) := by
  rw [Module.supportDim_eq_of_equiv hf.equiv.symm]
  exact Module.supportDim_tensorProduct_le R M N

/-- If `f : M →ₗ[R] N →ₗ[R] P` exhibits `P` as a tensor product of finite `R`-modules `M` and `N`,
then `Module.supportDim R P =
ringKrullDim (R ⧸ (Module.annihilator R M ⊔ Module.annihilator R N))`. -/
theorem IsTensorProduct.supportDim_eq_of_finite [Module.Finite R M] [Module.Finite R N]
    (hf : IsTensorProduct f) :
    Module.supportDim R P =
      ringKrullDim (R ⧸ (Module.annihilator R M ⊔ Module.annihilator R N)) := by
  rw [Module.supportDim_eq_of_equiv hf.equiv.symm, Module.supportDim_tensorProduct_of_finite]

end IsTensorProduct

namespace Module

/-- Over `ℤ`, the rational numbers `ℚ` have support Krull dimension `1`. -/
@[simp]
theorem supportDim_rat_int : Module.supportDim ℤ ℚ = 1 := by
  rw [supportDim_of_support_eq_univ Module.support_rat_int]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

/-- Over `ℤ`, the tensor product `(ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] (ℤ ⧸ Ideal.span {(3 : ℤ)})` has
support Krull dimension `⊥`. -/
theorem supportDim_quotient_span_two_tensorProduct_three_int :
    Module.supportDim ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] (ℤ ⧸ Ideal.span {(3 : ℤ)})) = ⊥ := by
  refine (supportDim_quotient_tensorProduct_quotient
    (Ideal.span {(2 : ℤ)}) (Ideal.span {(3 : ℤ)})).trans ?_
  have htop : Ideal.span {(2 : ℤ)} ⊔ Ideal.span {(3 : ℤ)} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    exact ⟨-2, Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩,
      3, Ideal.mem_span_singleton_self 3, by norm_num⟩
  rw [htop, ringKrullDim_quotient_top]

/-- Strict inequality in `Module.supportDim_tensorProduct_le` for finite modules with disjoint
supports: `(ℤ ⧸ (2)) ⊗[ℤ] (ℤ ⧸ (3))` has support dimension `⊥`, whereas
`min (Module.supportDim ℤ (ℤ ⧸ (2))) (Module.supportDim ℤ (ℤ ⧸ (3))) = 0`. -/
theorem supportDim_quotient_span_two_tensorProduct_three_int_lt_min :
    Module.supportDim ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] (ℤ ⧸ Ideal.span {(3 : ℤ)})) <
      min (Module.supportDim ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))
        (Module.supportDim ℤ (ℤ ⧸ Ideal.span {(3 : ℤ)})) := by
  have h2 : Module.supportDim ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 :=
    supportDim_quotient_span_natPrime_int Nat.prime_two
  have h3 : Module.supportDim ℤ (ℤ ⧸ Ideal.span {(3 : ℤ)}) = 0 :=
    supportDim_quotient_span_natPrime_int Nat.prime_three
  rw [supportDim_quotient_span_two_tensorProduct_three_int, h2, h3, min_self]
  exact WithBot.bot_lt_coe 0

/-- Over `ℤ`, the tensor product `(ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ` has support Krull dimension
`⊥`. -/
@[simp]
theorem supportDim_quotient_span_two_tensorProduct_rat :
    Module.supportDim ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) = ⊥ := by
  have := Module.subsingleton_quotient_span_two_tensorProduct_rat
  exact Module.supportDim_eq_bot_of_subsingleton ℤ _

/-- Strict inequality in `Module.supportDim_tensorProduct_le` with overlapping factor supports:
`(ℤ ⧸ (2)) ⊗[ℤ] ℚ` has support dimension `⊥`, whereas `Module.supportDim ℤ (ℤ ⧸ (2)) = 0` and
`Module.supportDim ℤ ℚ = 1`, giving
`min (Module.supportDim ℤ (ℤ ⧸ (2))) (Module.supportDim ℤ ℚ) = 0`. -/
theorem supportDim_quotient_span_two_tensorProduct_rat_lt_min :
    Module.supportDim ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) <
      min (Module.supportDim ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) (Module.supportDim ℤ ℚ) := by
  have h2 : Module.supportDim ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 :=
    supportDim_quotient_span_natPrime_int Nat.prime_two
  have hmin : min (0 : WithBot ℕ∞) 1 = 0 := min_eq_left zero_le_one
  rw [supportDim_quotient_span_two_tensorProduct_rat, h2, supportDim_rat_int, hmin]
  exact WithBot.bot_lt_coe 0

end Module

end TensorProducts

/-! ### Invariance under surjective restriction of scalars -/

namespace Module

section SurjectiveScalarRestriction

/-- Along a surjective ring homomorphism `φ : R →+* A`, if `L` carries compatible `R`- and
`A`-module structures satisfying `φ r • x = r • x`, then
`Module.supportDim R L = Module.supportDim A L`. -/
theorem supportDim_of_ringHom_surjective {R A L : Type*} [CommRing R] [CommRing A]
    [AddCommGroup L] [Module R L] [Module A L] {φ : R →+* A}
    (hφ : Function.Surjective φ) (hsmul : ∀ (r : R) (x : L), φ r • x = r • x) :
    Module.supportDim R L = Module.supportDim A L := by
  let _ : Algebra R A := φ.toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_smul hsmul
  exact Module.supportDim_eq_of_surjective (R := R) (S := A) (M := L) hφ

/-- Equipping an `A`-module `L` with `Module.compHom L φ` along a surjective ring homomorphism
`φ : R →+* A` preserves its support Krull dimension. -/
theorem supportDim_compHom_of_surjective {R A L : Type*} [CommRing R] [CommRing A]
    [AddCommGroup L] [Module A L] {φ : R →+* A} (hφ : Function.Surjective φ) :
    @Module.supportDim R _ L _ (Module.compHom L φ) = Module.supportDim A L := by
  let _ : Module R L := Module.compHom L φ
  exact supportDim_of_ringHom_surjective hφ fun _ _ ↦ rfl

end SurjectiveScalarRestriction

end Module

end
