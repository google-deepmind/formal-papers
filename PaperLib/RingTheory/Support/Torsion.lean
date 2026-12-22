module

public import PaperLib.RingTheory.Support.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import PaperLib.RingTheory.Support.FinitePresentation
import Mathlib.CategoryTheory.Preadditive.LeftExact
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# Support Torsion, Prime-Spectrum Associated Primes, and Hom-Orthogonal Subcategories

Minimal prime spectra, `PrimeSpectrum`-valued associated primes, support-torsion submodule
$\Gamma_W(M)$ and its left-exact endofunctor on `ModuleCat` and `FGModuleCat`, categorical
indecomposability of finitely generated modules, subcategory support/associated-prime preimages,
and Hom-orthogonal formulas (`D^⊥`, `^⊥ D`). Reuses Mathlib's `StableUnderSpecialization`,
`PaperLib.Topology.Sets.SpecializationClosure.Defs`, `PaperLib.RingTheory.Support.{Basic,
FinitePresentation}`, and `TauCeti`. For `R : Type u`, `[Small.{v} R]` is assumed strictly where
$R / \mathfrak{p}$ is shrunk into `FGModuleCat.{v} R`.

## Main declarations

`PrimeSpectrum.minimalPrimeSpectrum`, `Module.associatedPrimeSpectrum`, `Module.supportTorsion`,
`Module.IsSupportTorsion`, `Module.IsSupportTorsionfree`, `Module.supportTorsionEquivOfExact`,
`Module.quotientSupportTorsionEquivOfExact`, `Module.associatedPrimeSpectrum_supportTorsion`,
`Module.associatedPrimeSpectrum_quotient_supportTorsion`, `ModuleCat.supportTorsionFunctor`,
`FGModuleCat.homLinearEquiv`, `FGModuleCat.indecomposable_iff_isIndecomposableModule`,
`FGModuleCat.quotientPrimeObj`, `FGModuleCat.supportTorsionFunctor`,
`FGModuleCat.rightOrthogonal_eq_associatedPrimesPreimage_compl_support`,
`FGModuleCat.leftOrthogonal_eq_supportPreimage_compl_associatedPrimeSpectrum`.
-/

@[expose] public section

universe u v

/-! ### Minimal prime spectrum and specialization-stable subspaces -/

namespace PrimeSpectrum

/-- The set of minimal prime ideals viewed as points of `PrimeSpectrum R`. -/
def minimalPrimeSpectrum (R : Type*) [CommSemiring R] : Set (PrimeSpectrum R) :=
  {p | p.asIdeal ∈ minimalPrimes R}

section CommSemiring
variable {R : Type*} [CommSemiring R]

theorem minimalPrimeSpectrum_def : minimalPrimeSpectrum R = {p | p.asIdeal ∈ minimalPrimes R} := rfl

@[simp, grind =] theorem mem_minimalPrimeSpectrum_iff {p : PrimeSpectrum R} :
    p ∈ minimalPrimeSpectrum R ↔ p.asIdeal ∈ minimalPrimes R := Iff.rfl

/-- The image of `minimalPrimeSpectrum R` under `asIdeal` is `minimalPrimes R`. -/
theorem image_asIdeal_minimalPrimeSpectrum :
    PrimeSpectrum.asIdeal '' minimalPrimeSpectrum R = minimalPrimes R :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun hI ↦ ⟨⟨_, hI.1.1⟩, hI, rfl⟩⟩

/-- Points of `minimalPrimeSpectrum R` are precisely the minimal elements of `PrimeSpectrum R`. -/
theorem minimalPrimeSpectrum_eq_setOf_isMin :
    minimalPrimeSpectrum R = {p : PrimeSpectrum R | IsMin p} := by
  ext p; rw [mem_minimalPrimeSpectrum_iff, minimalPrimes_eq_minimals, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, IsMin]
  exact ⟨fun hp q hqp ↦ hp.2 q.isPrime hqp,
    fun hp ↦ ⟨p.isPrime, fun q hq hqp ↦ hp (b := ⟨q, hq⟩) hqp⟩⟩

/-- The minimal prime spectrum of any commutative semiring carries a $T_1$ subspace topology. -/
instance instT1SpaceMinimalPrimeSpectrum : T1Space (minimalPrimeSpectrum R) := by
  rw [t1Space_iff_specializes_imp_eq]; intro p q hpq
  have hle : (p : PrimeSpectrum R) ≤ q :=
    (PrimeSpectrum.le_iff_specializes p.val q.val).mpr (hpq.map continuous_subtypeVal)
  exact Subtype.ext (le_antisymm hle
    (((Set.ext_iff.mp minimalPrimeSpectrum_eq_setOf_isMin q.val).mp q.property) hle))

/-- The zero locus of a positive ideal power $I^n$ ($n \neq 0$) equals $\mathcal{V}(I)$. -/
theorem zeroLocus_ideal_pow_eq (I : Ideal R) {n : ℕ} (hn : n ≠ 0) :
    zeroLocus ((I ^ n : Ideal R) : Set R) = zeroLocus (I : Set R) := zeroLocus_pow I hn

variable [IsNoetherianRing R]
variable (R) in
/-- Over a Noetherian commutative semiring, `minimalPrimeSpectrum R` is finite. -/
theorem finite_minimalPrimeSpectrum : (minimalPrimeSpectrum R).Finite :=
  (minimalPrimes.finite_of_isNoetherianRing R).preimage fun _ _ _ _ h ↦ PrimeSpectrum.ext h

/-- Over a Noetherian commutative semiring, the minimal prime spectrum is discrete. -/
instance instDiscreteTopologyMinimalPrimeSpectrum : DiscreteTopology (minimalPrimeSpectrum R) :=
  have : Finite (minimalPrimeSpectrum R) := (finite_minimalPrimeSpectrum R).to_subtype
  inferInstance

/-- If $\mathrm{Min}(R) \subseteq \mathcal{V}(K) \cup \mathcal{V}(L)$ for Noetherian $R$,
then $K^n L^n = 0$ for some $n \ge 1$. -/
theorem exists_pos_pow_mul_pow_eq_bot_of_minimalPrimeSpectrum_subset {K L : Ideal R}
    (h : minimalPrimeSpectrum R ⊆ zeroLocus (K : Set R) ∪ zeroLocus (L : Set R)) :
    ∃ n : ℕ, 1 ≤ n ∧ K ^ n * L ^ n = ⊥ := by
  have hrad : K * L ≤ (⊥ : Ideal R).radical := by
    rw [← Ideal.sInf_minimalPrimes, le_sInf_iff]; intro p hp
    exact (h (a := ⟨p, hp.1.1⟩) hp).elim (Ideal.mul_le_left.trans ·) (Ideal.mul_le_right.trans ·)
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), le_bot_iff.mp <| by
    rw [← mul_pow]; exact (Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm⟩
end CommSemiring
end PrimeSpectrum

namespace TopologicalSpace

/-- For $Z \subseteq \Delta \subseteq X$, $Z$ is specialization-stable in $\Delta$ iff
$Z = \Delta \cap W$ for some specialization-stable $W \subseteq X$. -/
theorem stableUnderSpecialization_preimage_subtype_iff_exists_inter {X : Type*}
    [TopologicalSpace X] {Δ Z : Set X} (hZ : Z ⊆ Δ) :
    StableUnderSpecialization (((↑) : Δ → X) ⁻¹' Z) ↔
      ∃ W : Set X, StableUnderSpecialization W ∧ Z = Δ ∩ W := by
  refine ⟨fun h ↦ ⟨PaperLib.TopologicalSpace.specializationClosure Z,
      PaperLib.TopologicalSpace.stableUnderSpecialization_specializationClosure Z,
      Set.Subset.antisymm
        (Set.subset_inter hZ PaperLib.TopologicalSpace.subset_specializationClosure)
        fun y ⟨hyΔ, hy⟩ ↦ ?_⟩,
    fun ⟨_, hW, h⟩ ↦ h ▸ by simpa [Set.preimage_inter] using hW.preimage continuous_subtypeVal⟩
  obtain ⟨x, hxZ, hxy⟩ := PaperLib.TopologicalSpace.mem_specializationClosure_iff.mp hy
  exact h ((Topology.IsInducing.subtypeVal.specializes_iff (x := ⟨x, hZ hxZ⟩)
    (y := ⟨y, hyΔ⟩)).mp hxy) hxZ

end TopologicalSpace

/-! ### `PrimeSpectrum`-valued associated primes -/

namespace Module

/-- The set of associated primes of an $R$-module $M$, viewed inside `PrimeSpectrum R`. -/
def associatedPrimeSpectrum (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (PrimeSpectrum R) := {p | p.asIdeal ∈ associatedPrimes R M}

section AssociatedPrimeSpectrumSemiring
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

theorem associatedPrimeSpectrum_def :
    associatedPrimeSpectrum R M = {p | p.asIdeal ∈ associatedPrimes R M} := rfl

@[simp, grind =] theorem mem_associatedPrimeSpectrum_iff {p : PrimeSpectrum R} :
    p ∈ associatedPrimeSpectrum R M ↔ p.asIdeal ∈ associatedPrimes R M := Iff.rfl

/-- The image of `associatedPrimeSpectrum R M` under `asIdeal` is `associatedPrimes R M`. -/
theorem image_asIdeal_associatedPrimeSpectrum :
    PrimeSpectrum.asIdeal '' associatedPrimeSpectrum R M = associatedPrimes R M :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun hI ↦ ⟨⟨_, hI.isPrime⟩, hI, rfl⟩⟩

/-- A subsingleton module has empty associated prime spectrum. -/
theorem associatedPrimeSpectrum_eq_empty_of_subsingleton [Subsingleton M] :
    associatedPrimeSpectrum R M = ∅ := by ext; simp [associatedPrimes.eq_empty_of_subsingleton]

variable (R M) in
/-- Over a Noetherian ring, `associatedPrimeSpectrum R M = ∅ ↔ Subsingleton M`. -/
theorem associatedPrimeSpectrum_eq_empty_iff [IsNoetherianRing R] :
    associatedPrimeSpectrum R M = ∅ ↔ Subsingleton M := by
  refine ⟨fun h ↦ by_contra fun hns ↦ ?_, fun _ ↦ associatedPrimeSpectrum_eq_empty_of_subsingleton⟩
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R M
  exact Set.notMem_empty (⟨p, hp.isPrime⟩ : PrimeSpectrum R) (h ▸ hp)

/-- An injective linear map induces an inclusion of associated prime spectra. -/
theorem associatedPrimeSpectrum_subset_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    associatedPrimeSpectrum R M ⊆ associatedPrimeSpectrum R N :=
  fun _ hp ↦ associatedPrimes.subset_of_injective hf hp

/-- Exactness bound: $\mathrm{Ass}_R(N) \subseteq \mathrm{Ass}_R(M) \cup \mathrm{Ass}_R(P)$. -/
theorem associatedPrimeSpectrum_subset_union_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hfg : Function.Exact f g) :
    associatedPrimeSpectrum R N ⊆ associatedPrimeSpectrum R M ∪ associatedPrimeSpectrum R P :=
  fun _ hp ↦ associatedPrimes.subset_union_of_exact hf hfg hp

/-- Linear equivalences preserve `Module.associatedPrimeSpectrum`. -/
theorem _root_.LinearEquiv.associatedPrimeSpectrum_eq (e : M ≃ₗ[R] N) :
    associatedPrimeSpectrum R M = associatedPrimeSpectrum R N := by
  ext; simp [LinearEquiv.AssociatedPrimes.eq e]
end AssociatedPrimeSpectrumSemiring

section AssociatedPrimeSpectrumRing
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Every associated prime of $M$ belongs to `Module.support R M`. -/
theorem associatedPrimeSpectrum_subset_support :
    associatedPrimeSpectrum R M ⊆ Module.support R M := fun _ hp ↦ IsAssociatedPrime.mem_support hp

/-- For any prime $\mathfrak{p}$, $\mathrm{Ass}_R(R / \mathfrak{p}) = \{\mathfrak{p}\}$. -/
@[simp] theorem associatedPrimeSpectrum_quotient_prime (p : PrimeSpectrum R) :
    associatedPrimeSpectrum R (R ⧸ p.asIdeal) = {p} := by
  ext q; rw [mem_associatedPrimeSpectrum_iff, Set.mem_singleton_iff]
  refine ⟨fun hq ↦ PrimeSpectrum.ext (p.isPrime.radical ▸ IsAssociatedPrime.eq_radical
    p.isPrime.isPrimary hq), fun h ↦ ?_⟩
  subst h; refine ⟨q.isPrime, 1, ?_⟩; conv_lhs => rw [← q.isPrime.radical]
  exact congrArg Ideal.radical (Ideal.ext fun _ ↦ by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem])

variable [IsNoetherianRing R]

/-- For Noetherian $R$ and specialization-stable $W$, `Supp M ⊆ W ↔ Ass M ⊆ W`. -/
theorem support_subset_iff_associatedPrimeSpectrum_subset {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) :
    Module.support R M ⊆ W ↔ associatedPrimeSpectrum R M ⊆ W := by
  rw [support_eq_specializationClosure_associatedPrimes]
  exact PaperLib.TopologicalSpace.StableUnderSpecialization.specializationClosure_subset_iff hW

/-- Over Noetherian $R$ with finite $M$, `Ass (M →ₗ[R] N) = Ass N ∩ Supp M`. -/
theorem associatedPrimeSpectrum_linearMap [Module.Finite R M] :
    associatedPrimeSpectrum R (M →ₗ[R] N) = associatedPrimeSpectrum R N ∩ Module.support R M := by
  ext p; simp only [mem_associatedPrimeSpectrum_iff, associatedPrimes_linearMap, Set.mem_inter_iff,
    Set.mem_image]
  exact and_congr_right fun _ ↦ ⟨fun ⟨_, hq, h⟩ ↦ PrimeSpectrum.ext h ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- For Noetherian $R$ and finite $M$, `Subsingleton (M →ₗ[R] N) ↔ Disjoint Supp Ass`. -/
theorem subsingleton_linearMap_iff_disjoint_support_associatedPrimeSpectrum [Module.Finite R M] :
    Subsingleton (M →ₗ[R] N) ↔ Disjoint (Module.support R M) (associatedPrimeSpectrum R N) := by
  rw [subsingleton_linearMap_iff_disjoint_support_associatedPrimes,
    ← image_asIdeal_associatedPrimeSpectrum, Set.disjoint_image_iff (fun _ _ ↦ PrimeSpectrum.ext)]
end AssociatedPrimeSpectrumRing

/-! ### Support-torsion submodule $\Gamma_W(M)$ -/

section SupportTorsionDefs
variable {R : Type*} [CommRing R]

/-- The $W$-support-torsion submodule $\Gamma_W(M) = \{x \in M \mid \mathrm{Supp}_R(R \cdot x)
\subseteq W\}$ for an arbitrary $W \subseteq \mathrm{Spec}(R)$. -/
def supportTorsion (W : Set (PrimeSpectrum R)) (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {x : M | Module.support R (Submodule.span R {x}) ⊆ W}
  zero_mem' := by
    have : Subsingleton (Submodule.span R {(0 : M)}) := by
      rw [Submodule.span_zero_singleton]; infer_instance
    rw [Set.mem_ofPred_eq, Module.support_eq_empty]; exact Set.empty_subset W
  add_mem' {x y} hx hy :=
    have hle : Submodule.span R {x + y} ≤ Submodule.span R {x} ⊔ Submodule.span R {y} :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.add_mem_sup (Submodule.subset_span rfl) (Submodule.subset_span rfl)))
    (Module.support_subset_of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)).trans
      ((Submodule.support_sup (Submodule.span R {x}) (Submodule.span R {y})).symm ▸
        Set.union_subset hx hy)
  smul_mem' r {x} hx :=
    have hle : Submodule.span R {r • x} ≤ Submodule.span R {x} := Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (Submodule.smul_mem _ r (Submodule.subset_span rfl)))
    (Module.support_subset_of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)).trans hx

/-- A module $M$ is $W$-support-torsion if $\Gamma_W(M) = \top$. -/
def IsSupportTorsion (W : Set (PrimeSpectrum R)) (M : Type*) [AddCommGroup M] [Module R M] :
    Prop := supportTorsion W M = ⊤

/-- A module $M$ is $W$-support-torsionfree if $\Gamma_W(M) = \bot$. -/
def IsSupportTorsionfree (W : Set (PrimeSpectrum R)) (M : Type*) [AddCommGroup M] [Module R M] :
    Prop := supportTorsion W M = ⊥

end SupportTorsionDefs

section SupportTorsionBasic
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private lemma map_span_singleton (f : M →ₗ[R] N) (x : M) :
    (Submodule.span R {x}).map f = Submodule.span R {f x} := by
  rw [Submodule.map_span, Set.image_singleton]

theorem supportTorsion_def (W : Set (PrimeSpectrum R)) :
    (supportTorsion W M : Set M) = {x : M | Module.support R (Submodule.span R {x}) ⊆ W} := rfl

@[simp, grind =] theorem mem_supportTorsion_iff {W : Set (PrimeSpectrum R)} {x : M} :
    x ∈ supportTorsion W M ↔ Module.support R (Submodule.span R {x}) ⊆ W := Iff.rfl

theorem mem_supportTorsion_iff_zeroLocus_subset {W : Set (PrimeSpectrum R)} {x : M} :
    x ∈ supportTorsion W M ↔
      PrimeSpectrum.zeroLocus (((Submodule.span R {x}).annihilator : Ideal R) : Set R) ⊆ W := by
  have : Module.Finite R (Submodule.span R {x}) := Module.Finite.span_singleton R x
  rw [mem_supportTorsion_iff, Module.support_eq_zeroLocus]

theorem isSupportTorsion_def (W : Set (PrimeSpectrum R)) :
    IsSupportTorsion W M ↔ supportTorsion W M = ⊤ := Iff.rfl

theorem isSupportTorsionfree_def (W : Set (PrimeSpectrum R)) :
    IsSupportTorsionfree W M ↔ supportTorsion W M = ⊥ := Iff.rfl

/-- Every $R$-linear map $f : M \to_R N$ sends $\Gamma_W(M)$ into $\Gamma_W(N)$. -/
theorem map_supportTorsion_le (W : Set (PrimeSpectrum R)) (f : M →ₗ[R] N) :
    (supportTorsion W M).map f ≤ supportTorsion W N := by
  rintro _ ⟨x, hx, rfl⟩
  exact (Module.support_subset_of_surjective
    (f.restrict (p := Submodule.span R {x}) (q := Submodule.span R {f x})
      fun _ hy ↦ map_span_singleton f x ▸ Submodule.mem_map_of_mem hy)
    fun ⟨_, hz⟩ ↦ let ⟨y, hy, hyz⟩ := map_span_singleton f x ▸ hz
                  ⟨⟨y, hy⟩, Subtype.ext hyz⟩).trans hx

/-- Pulling back $\Gamma_W(N)$ along an injective $R$-linear map recovers $\Gamma_W(M)$. -/
theorem supportTorsion_comap_eq_of_injective (W : Set (PrimeSpectrum R)) {f : M →ₗ[R] N}
    (hf : Function.Injective f) : (supportTorsion W N).comap f = supportTorsion W M :=
  le_antisymm (fun x hx ↦ (Module.support_subset_of_injective
    (f.restrict (p := Submodule.span R {x}) (q := Submodule.span R {f x})
      fun _ hy ↦ map_span_singleton f x ▸ Submodule.mem_map_of_mem hy)
    fun _ _ hab ↦ Subtype.ext (hf (congrArg Subtype.val hab))).trans hx)
    (fun x hx ↦ map_supportTorsion_le W f ⟨x, hx, rfl⟩)

/-- For arbitrary $R$ and $W$, $M$ is $W$-torsion iff $\mathrm{Supp}_R(M) \subseteq W$. -/
theorem isSupportTorsion_iff_support_subset {W : Set (PrimeSpectrum R)} :
    IsSupportTorsion W M ↔ Module.support R M ⊆ W := by
  rw [isSupportTorsion_def, Submodule.eq_top_iff',
    Module.support_eq_iUnion_zeroLocus_annihilator_span_singleton, Set.iUnion_subset_iff]
  exact forall_congr' fun _ ↦ mem_supportTorsion_iff_zeroLocus_subset

theorem isSupportTorsion_congr {W : Set (PrimeSpectrum R)} (e : M ≃ₗ[R] N) :
    IsSupportTorsion W M ↔ IsSupportTorsion W N := by
  rw [isSupportTorsion_iff_support_subset, isSupportTorsion_iff_support_subset, e.support_eq]

theorem isSupportTorsionfree_congr {W : Set (PrimeSpectrum R)} (e : M ≃ₗ[R] N) :
    IsSupportTorsionfree W M ↔ IsSupportTorsionfree W N := by
  have h := supportTorsion_comap_eq_of_injective W (f := e.toLinearMap) e.injective
  simp only [isSupportTorsionfree_def, Submodule.eq_bot_iff]
  exact ⟨fun hM y hy ↦ by
      simpa using congrArg e (hM (e.symm y) (by rw [← h, Submodule.mem_comap]; simpa)),
    fun hN x hx ↦ e.injective (by rw [← h, Submodule.mem_comap] at hx; simpa using hN (e x) hx)⟩

end SupportTorsionBasic

section SupportTorsionExplicit
variable {R : Type*} [CommRing R]

/-- For any $W \subseteq \mathrm{Spec}(R)$, $\Gamma_W(M)$ is $W$-support-torsion. -/
theorem isSupportTorsion_supportTorsion (W : Set (PrimeSpectrum R)) (M : Type*)
    [AddCommGroup M] [Module R M] : IsSupportTorsion W (supportTorsion W M) := by
  rw [isSupportTorsion_def,
    ← supportTorsion_comap_eq_of_injective W (supportTorsion W M).injective_subtype,
    Submodule.comap_subtype_self]

/-- For any $W \subseteq \mathrm{Spec}(R)$, $M / \Gamma_W(M)$ is $W$-support-torsionfree. -/
theorem isSupportTorsionfree_quotient_supportTorsion (W : Set (PrimeSpectrum R)) (M : Type*)
    [AddCommGroup M] [Module R M] : IsSupportTorsionfree W (M ⧸ supportTorsion W M) := by
  rw [isSupportTorsionfree_def, Submodule.eq_bot_iff]; intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero, mem_supportTorsion_iff]
  let S := Submodule.span R {x}
  let φ : S →ₗ[R] M ⧸ supportTorsion W M := (supportTorsion W M).mkQ.comp S.subtype
  have hker : Module.support R (LinearMap.ker φ) ⊆ W := (Module.support_subset_of_injective
    ((S.subtype.comp (LinearMap.ker φ).subtype).codRestrict (supportTorsion W M)
      fun y ↦ (Submodule.Quotient.mk_eq_zero _).mp y.property)
    fun _ _ h ↦ Subtype.ext <| Subtype.ext <|
      congrArg (Subtype.val : supportTorsion W M → M) h).trans
    (isSupportTorsion_iff_support_subset.mp (isSupportTorsion_supportTorsion W M))
  have hrange : LinearMap.range φ = Submodule.span R {Submodule.Quotient.mk x} := by
    rw [LinearMap.range_comp, Submodule.range_subtype, map_span_singleton]; rfl
  rw [Submodule.support_eq_union_quotient (LinearMap.ker φ)]
  exact Set.union_subset hker
    ((φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)).support_eq ▸ hq)

end SupportTorsionExplicit

section SupportTorsionExact
variable {R L M N : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {W : Set (PrimeSpectrum R)}

private lemma exact_subtype_mkQ (K : Submodule R M) : Function.Exact K.subtype K.mkQ :=
  fun x ↦ (Submodule.Quotient.mk_eq_zero K).trans
    ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- Corestriction of $f : L \to_R M$ to $\Gamma_W(M)$ when $L$ is $W$-support-torsion. -/
def supportTorsionCodRestrict (f : L →ₗ[R] M) (hL : IsSupportTorsion W L) :
    L →ₗ[R] supportTorsion W M :=
  f.codRestrict (supportTorsion W M) fun x ↦
    map_supportTorsion_le W f ⟨x, hL.symm ▸ Submodule.mem_top, rfl⟩

@[simp, grind =] theorem coe_supportTorsionCodRestrict_apply (f : L →ₗ[R] M)
    (hL : IsSupportTorsion W L) (x : L) : (supportTorsionCodRestrict f hL x : M) = f x := rfl

variable {f : L →ₗ[R] M} {g : M →ₗ[R] N}

/-- For exact $0 \to L \xrightarrow{f} M \xrightarrow{g} N$ with $L$ $W$-torsion and $N$
$W$-torsionfree, `supportTorsionCodRestrict f hL` is bijective. -/
theorem bijective_supportTorsionCodRestrict_of_exact (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hL : IsSupportTorsion W L) (hN : IsSupportTorsionfree W N) :
    Function.Bijective (supportTorsionCodRestrict f hL) := by
  refine ⟨fun _ _ hab ↦ hf (congrArg Subtype.val hab), fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨l, rfl⟩ := (hfg m).mp ((Submodule.mem_bot R).mp
    (hN ▸ map_supportTorsion_le W g ⟨m, hm, rfl⟩))
  exact ⟨l, Subtype.ext rfl⟩

/-- Canonical isomorphism $L \simeq_R \Gamma_W(M)$ from exact $0 \to L \to M \to N$. -/
noncomputable def supportTorsionEquivOfExact (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hL : IsSupportTorsion W L) (hN : IsSupportTorsionfree W N) : L ≃ₗ[R] supportTorsion W M :=
  LinearEquiv.ofBijective (supportTorsionCodRestrict f hL)
    (bijective_supportTorsionCodRestrict_of_exact hf hfg hL hN)

@[simp] theorem coe_supportTorsionEquivOfExact_apply (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hL : IsSupportTorsion W L) (hN : IsSupportTorsionfree W N)
    (x : L) : (supportTorsionEquivOfExact hf hfg hL hN x : M) = f x := rfl

/-- Canonical isomorphism $M / \Gamma_W(M) \simeq_R N$ from exact $L \to M \to N \to 0$. -/
noncomputable def quotientSupportTorsionEquivOfExact (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hL : IsSupportTorsion W L) (hN : IsSupportTorsionfree W N) :
    (M ⧸ supportTorsion W M) ≃ₗ[R] N :=
  have hker : supportTorsion W M = LinearMap.ker g := Submodule.ext fun m ↦
    ⟨fun hm ↦ (Submodule.mem_bot R).mp (hN ▸ map_supportTorsion_le W g ⟨m, hm, rfl⟩),
     fun hm ↦ let ⟨l, hl⟩ := (hfg m).mp hm
              hl ▸ map_supportTorsion_le W f ⟨l, hL.symm ▸ Submodule.mem_top, rfl⟩⟩
  (Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg)

@[simp] theorem quotientSupportTorsionEquivOfExact_mk (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hL : IsSupportTorsion W L) (hN : IsSupportTorsionfree W N)
    (m : M) : quotientSupportTorsionEquivOfExact hfg hg hL hN (Submodule.Quotient.mk m) = g m := rfl

end SupportTorsionExact

section SupportTorsionNoetherian
variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- For Noetherian $R$ and specialization-stable $W$, `IsSupportTorsion W M ↔ Ass M ⊆ W`. -/
theorem isSupportTorsion_iff_associatedPrimeSpectrum_subset {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) :
    IsSupportTorsion W M ↔ associatedPrimeSpectrum R M ⊆ W := by
  rw [isSupportTorsion_iff_support_subset, support_subset_iff_associatedPrimeSpectrum_subset hW]

/-- For Noetherian $R$ and specialization-stable $W$, `IsSupportTorsionfree W M ↔ Disjoint`. -/
theorem isSupportTorsionfree_iff_disjoint_associatedPrimeSpectrum {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) :
    IsSupportTorsionfree W M ↔ Disjoint (associatedPrimeSpectrum R M) W := by
  rw [isSupportTorsionfree_def, Submodule.eq_bot_iff, Set.disjoint_left]
  refine ⟨fun h p hp hpW ↦ ?_, fun h x hx ↦ by_contra fun hx0 ↦ ?_⟩
  · obtain ⟨hp_prime, x, hx_eq⟩ := isAssociatedPrime_iff.mp hp
    have hx_mem : x ∈ supportTorsion W M := by
      rw [mem_supportTorsion_iff_zeroLocus_subset, ← Submodule.bot_colon', ← hx_eq,
        ← PrimeSpectrum.closure_singleton p]
      exact PaperLib.TopologicalSpace.StableUnderSpecialization.closure_singleton_subset hW hpW
    exact hp_prime.ne_top (by simp [hx_eq, h x hx_mem])
  · obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x hx0
    exact h (a := ⟨q, hq.isPrime⟩) hq (mem_supportTorsion_iff_zeroLocus_subset.mp hx (by
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, ← Submodule.bot_colon']; exact hle))

/-- Over Noetherian $R$ with specialization-stable $W$, $\mathrm{Ass}_R(\Gamma_W(M)) =
\mathrm{Ass}_R(M) \cap W$. -/
theorem associatedPrimeSpectrum_supportTorsion {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) :
    associatedPrimeSpectrum R (supportTorsion W M) = associatedPrimeSpectrum R M ∩ W :=
  Set.Subset.antisymm (Set.subset_inter
      (associatedPrimeSpectrum_subset_of_injective (supportTorsion W M).injective_subtype)
      ((isSupportTorsion_iff_associatedPrimeSpectrum_subset hW).mp
        (isSupportTorsion_supportTorsion W M))) fun _ ⟨hpM, hpW⟩ ↦
    (associatedPrimeSpectrum_subset_union_of_exact (supportTorsion W M).injective_subtype
      (exact_subtype_mkQ _) hpM).resolve_right fun hpQ ↦
      Set.disjoint_left.mp ((isSupportTorsionfree_iff_disjoint_associatedPrimeSpectrum hW).mp
        (isSupportTorsionfree_quotient_supportTorsion W M)) hpQ hpW

/-- Over Noetherian $R$ with specialization-stable $W$, $\mathrm{Ass}_R(M / \Gamma_W(M)) =
\mathrm{Ass}_R(M) \setminus W$. -/
theorem associatedPrimeSpectrum_quotient_supportTorsion {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) :
    associatedPrimeSpectrum R (M ⧸ supportTorsion W M) = associatedPrimeSpectrum R M \ W := by
  have hdisj := (isSupportTorsionfree_iff_disjoint_associatedPrimeSpectrum hW).mp
    (isSupportTorsionfree_quotient_supportTorsion W M)
  refine Set.Subset.antisymm (fun p hp ↦ ⟨?_, Set.disjoint_left.mp hdisj hp⟩) fun _ ⟨hpM, hpW⟩ ↦
    (associatedPrimeSpectrum_subset_union_of_exact (supportTorsion W M).injective_subtype
      (exact_subtype_mkQ _) hpM).resolve_left fun hpT ↦ hpW
      (((isSupportTorsion_iff_associatedPrimeSpectrum_subset hW).mp
        (isSupportTorsion_supportTorsion W M)) hpT)
  let S := p.asIdeal.primeCompl; let N := supportTorsion W M
  let f : LocalizedModule S M →ₗ[Localization.AtPrime p.asIdeal] LocalizedModule S (M ⧸ N) :=
    (LocalizedModule.map S N.mkQ).extendScalarsOfIsLocalization S (Localization.AtPrime p.asIdeal)
  have hsurj : Function.Surjective f := fun y ↦ by
    induction y using LocalizedModule.induction_on with
    | h q s => obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
               exact ⟨LocalizedModule.mk m s, LocalizedModule.map_mk S N.mkQ m s⟩
  have hinj : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun y hy ↦ by
    induction y using LocalizedModule.induction_on with
    | h m s =>
      rw [show f (LocalizedModule.mk m s) = LocalizedModule.mk (N.mkQ m) s from
        LocalizedModule.map_mk S N.mkQ m s, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
        at hy
      obtain ⟨t, ht⟩ := hy
      have htm : (t : R) • m ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul]
        simpa [Submonoid.smul_def] using ht
      obtain ⟨u, hu, hum⟩ := Module.notMem_support_iff'.mp (fun hp_in ↦ Set.disjoint_left.mp
        hdisj hp (isSupportTorsion_iff_support_subset.mp (isSupportTorsion_supportTorsion W M)
          hp_in)) ⟨(t : R) • m, htm⟩
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      exact ⟨⟨u * t, S.mul_mem hu t.property⟩, by simpa [mul_smul] using congrArg Subtype.val hum⟩
  rw [mem_associatedPrimeSpectrum_iff,
    ← LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule
      (Rₚ := Localization.AtPrime p.asIdeal)
      (LocalizedModule.mkLinearMap S M) (IsNoetherian.noetherian p.asIdeal),
    LinearEquiv.AssociatedPrimes.eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)]
  exact (LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule
    (Rₚ := Localization.AtPrime p.asIdeal)
    (LocalizedModule.mkLinearMap S (M ⧸ N)) (IsNoetherian.noetherian p.asIdeal)).mpr hp

end SupportTorsionNoetherian
end Module

/-! ### Left-exact support-torsion endofunctor on `ModuleCat` -/

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits
variable {R : Type u} [CommRing R]

/-- The $W$-support-torsion endofunctor $\Gamma_W : \mathrm{Mod}_R \to \mathrm{Mod}_R$. -/
def supportTorsionFunctor (W : Set (PrimeSpectrum R)) : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (Module.supportTorsion W M)
  map f := ModuleCat.ofHom <|
    f.hom.restrict fun x hx ↦ Module.map_supportTorsion_le W f.hom ⟨x, hx, rfl⟩
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

@[simp] theorem supportTorsionFunctor_obj (W : Set (PrimeSpectrum R)) (M : ModuleCat.{v} R) :
    (supportTorsionFunctor W).obj M = ModuleCat.of R (Module.supportTorsion W M) := rfl

theorem supportTorsionFunctor_map_apply (W : Set (PrimeSpectrum R)) {M N : ModuleCat.{v} R}
    (f : M ⟶ N) (x : (supportTorsionFunctor W).obj M) :
    (((supportTorsionFunctor W).map f).hom x).val = f.hom x.val := rfl

/-- `ModuleCat.supportTorsionFunctor W` is additive. -/
instance instAdditiveSupportTorsionFunctor (W : Set (PrimeSpectrum R)) :
    (supportTorsionFunctor.{u, v} W).Additive where map_add := by intros; ext x; rfl

/-- `ModuleCat.supportTorsionFunctor W` is $R$-linear. -/
instance instLinearSupportTorsionFunctor (W : Set (PrimeSpectrum R)) :
    (supportTorsionFunctor.{u, v} W).Linear R where map_smul := by intros; ext x; rfl

/-- `ModuleCat.supportTorsionFunctor W` is left exact (preserves all finite limits). -/
noncomputable instance instPreservesFiniteLimitsSupportTorsionFunctor (W : Set (PrimeSpectrum R)) :
    PreservesFiniteLimits (supportTorsionFunctor.{u, v} W) := by
  let F := supportTorsionFunctor.{u, v} W
  have : ∀ {M N : ModuleCat.{v} R} (f : M ⟶ N), PreservesLimit (parallelPair f 0) F := fun f ↦ by
    refine preservesLimit_of_preserves_limit_cone (ModuleCat.kernelIsLimit f) ?_
    let i : ModuleCat.of R (LinearMap.ker f.hom) ⟶ _ :=
      ModuleCat.ofHom (LinearMap.ker f.hom).subtype
    have : Mono (F.map i) := (ModuleCat.mono_iff_injective _).mpr fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : F.obj _ ↦ z.val) h))
    refine (isLimitMapConeForkEquiv F (by ext x; exact x.property)).invFun
      (KernelFork.IsLimit.ofι' (F.map i) (by ext x; exact Subtype.ext x.val.property)
        fun {A} k hk ↦ ?_)
    exact ⟨ModuleCat.ofHom ((((Module.supportTorsion W _).subtype.comp k.hom).codRestrict
      (LinearMap.ker f.hom) fun a ↦ congrArg (fun φ : A ⟶ F.obj _ ↦ (φ.hom a).val) hk).codRestrict
      (Module.supportTorsion W (LinearMap.ker f.hom)) fun a ↦ by
        rw [← Module.supportTorsion_comap_eq_of_injective W (LinearMap.ker f.hom).injective_subtype]
        exact (k.hom a).property), by ext a; rfl⟩
  exact Functor.preservesFiniteLimits_of_preservesKernels F

end ModuleCat

/-! ### `FGModuleCat` helpers, torsion functor, subcategory loci, and Hom-orthogonals -/

namespace FGModuleCat

open CategoryTheory CategoryTheory.Limits

section RingHelpers
variable {R : Type u} [Ring R] {M N : FGModuleCat.{v} R}

/-- Converts a linear equivalence between finitely generated modules into an isomorphism. -/
def isoOfLinearEquiv (e : M ≃ₗ[R] N) : M ≅ N where
  hom := FGModuleCat.ofHom e.toLinearMap
  inv := FGModuleCat.ofHom e.symm.toLinearMap
  hom_inv_id := by ext x; exact e.left_inv x
  inv_hom_id := by ext x; exact e.right_inv x

@[simp] theorem isoOfLinearEquiv_hom (e : M ≃ₗ[R] N) :
    (isoOfLinearEquiv e).hom = FGModuleCat.ofHom e.toLinearMap := rfl

@[simp] theorem isoOfLinearEquiv_inv (e : M ≃ₗ[R] N) :
    (isoOfLinearEquiv e).inv = FGModuleCat.ofHom e.symm.toLinearMap := rfl

/-- Converts an isomorphism in `FGModuleCat R` into a linear equivalence. -/
def linearEquivOfIso (e : M ≅ N) : M ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap e.hom.hom.hom e.inv.hom.hom
    (LinearMap.ext fun x ↦ congrArg (fun φ : N ⟶ N ↦ φ.hom.hom x) e.inv_hom_id)
    (LinearMap.ext fun x ↦ congrArg (fun φ : M ⟶ M ↦ φ.hom.hom x) e.hom_inv_id)

@[simp] theorem linearEquivOfIso_apply (e : M ≅ N) (x : M) :
    linearEquivOfIso e x = e.hom.hom.hom x := rfl

@[simp] theorem linearEquivOfIso_symm_apply (e : M ≅ N) (y : N) :
    (linearEquivOfIso e).symm y = e.inv.hom.hom y := rfl

@[simp] theorem linearEquivOfIso_isoOfLinearEquiv (e : M ≃ₗ[R] N) :
    linearEquivOfIso (isoOfLinearEquiv e) = e := by ext x; rfl

@[simp] theorem isoOfLinearEquiv_linearEquivOfIso (e : M ≅ N) :
    isoOfLinearEquiv (linearEquivOfIso e) = e := by ext x; rfl

/-- Categorical indecomposability in `FGModuleCat R` equals `TauCeti.IsIndecomposableModule`. -/
theorem indecomposable_iff_isIndecomposableModule [HasBinaryBiproducts (FGModuleCat.{v} R)]
    (M : FGModuleCat.{v} R) : Indecomposable M ↔ TauCeti.IsIndecomposableModule R M := by
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    ← not_subsingleton_iff_nontrivial, ← FGModuleCat.isZero_iff_subsingleton]
  refine ⟨fun hM ↦ ⟨hM.1, fun f hf ↦ ?_⟩, fun ⟨hzero, hidem⟩ ↦
    TauCeti.indecomposable_of_idempotent_eq_zero_or_id hzero fun e he ↦
      (hidem e.hom.hom (congrArg (fun φ : M ⟶ M ↦ φ.hom.hom) he)).imp hom_ext hom_ext⟩
  have : Module.Finite R (LinearMap.range f) := Module.Finite.range f
  have : Module.Finite R (LinearMap.range (1 - f)) := Module.Finite.range (1 - f)
  let N' : FGModuleCat.{v} R := of R (LinearMap.range f)
  let P' : FGModuleCat.{v} R := of R (LinearMap.range (1 - f))
  have h₁ : ofHom (LinearMap.range f).subtype ≫ ofHom f.rangeRestrict = 𝟙 N' := by
    ext ⟨_, x, rfl⟩; exact DFunLike.congr_fun hf.eq x
  have h₂ : ofHom (LinearMap.range (1 - f)).subtype ≫ ofHom (1 - f).rangeRestrict = 𝟙 P' := by
    ext ⟨_, x, rfl⟩; exact DFunLike.congr_fun hf.one_sub.eq x
  have hsum : ofHom f.rangeRestrict ≫ ofHom (LinearMap.range f).subtype +
      ofHom (1 - f).rangeRestrict ≫ ofHom (LinearMap.range (1 - f)).subtype = 𝟙 M := by
    ext x; exact add_sub_cancel (f x) x
  rcases hM.2 N' P' (TauCeti.isoBiprodOfRetracts _ _ _ _ h₁ h₂ hsum) with hN | hP
  · left; have : Subsingleton (LinearMap.range f) := isZero_iff_subsingleton.mp hN
    ext x; exact congrArg Subtype.val (Subsingleton.elim (⟨f x, x, rfl⟩ : LinearMap.range f) 0)
  · right; have : Subsingleton (LinearMap.range (1 - f)) := isZero_iff_subsingleton.mp hP
    ext x; exact (sub_eq_zero.mp (congrArg Subtype.val
      (Subsingleton.elim (⟨(1 - f) x, x, rfl⟩ : LinearMap.range (1 - f)) 0))).symm

end RingHelpers

section CommRingHelpers
variable {R : Type u} [CommRing R]

/-- The $R$-linear equivalence `(M ⟶ N) ≃ₗ[R] (M →ₗ[R] N)` in `FGModuleCat R`. -/
def homLinearEquiv (M N : FGModuleCat.{v} R) : (M ⟶ N) ≃ₗ[R] (M →ₗ[R] N) :=
  InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv

@[simp] theorem homLinearEquiv_apply (M N : FGModuleCat.{v} R) (f : M ⟶ N) :
    homLinearEquiv M N f = f.hom.hom := rfl

@[simp] theorem homLinearEquiv_symm_apply (M N : FGModuleCat.{v} R) (f : M →ₗ[R] N) :
    (homLinearEquiv M N).symm f = FGModuleCat.ofHom f := rfl

/-- The prime quotient $R / \mathfrak{p}$ shrunk into `FGModuleCat.{v} R` using `[Small.{v} R]`. -/
noncomputable def quotientPrimeObj [Small.{v} R] (p : PrimeSpectrum R) : FGModuleCat.{v} R :=
  have : Small.{v} (R ⧸ p.asIdeal) := small_of_surjective Ideal.Quotient.mk_surjective
  have : Module.Finite R (Shrink.{v} (R ⧸ p.asIdeal)) :=
    Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ p.asIdeal)).symm
  FGModuleCat.of R (Shrink.{v} (R ⧸ p.asIdeal))

/-- Canonical $R$-linear equivalence `quotientPrimeObj p ≃ₗ[R] R ⧸ p.asIdeal`. -/
noncomputable def quotientPrimeObjLinearEquiv [Small.{v} R] (p : PrimeSpectrum R) :
    quotientPrimeObj.{u, v} p ≃ₗ[R] (R ⧸ p.asIdeal) :=
  have : Small.{v} (R ⧸ p.asIdeal) := small_of_surjective Ideal.Quotient.mk_surjective
  Shrink.linearEquiv R (R ⧸ p.asIdeal)

@[simp] theorem associatedPrimeSpectrum_quotientPrimeObj [Small.{v} R] (p : PrimeSpectrum R) :
    Module.associatedPrimeSpectrum R (quotientPrimeObj.{u, v} p) = {p} := by
  rw [(quotientPrimeObjLinearEquiv p).associatedPrimeSpectrum_eq,
    Module.associatedPrimeSpectrum_quotient_prime]

@[simp] theorem support_quotientPrimeObj [Small.{v} R] (p : PrimeSpectrum R) :
    Module.support R (quotientPrimeObj.{u, v} p) = PrimeSpectrum.zeroLocus (p.asIdeal : Set R) := by
  rw [(quotientPrimeObjLinearEquiv p).support_eq, Module.support_quotient_ideal]

/-- The quotient object $M / \Gamma_W(M)$ in `FGModuleCat R`. -/
def supportTorsionQuotObj (W : Set (PrimeSpectrum R)) (M : FGModuleCat.{v} R) :
    FGModuleCat.{v} R := FGModuleCat.of R (M ⧸ Module.supportTorsion W M)

/-- The canonical projection $M \longrightarrow M / \Gamma_W(M)$ in `FGModuleCat R`. -/
def supportTorsionMkQ (W : Set (PrimeSpectrum R)) (M : FGModuleCat.{v} R) :
    M ⟶ supportTorsionQuotObj W M := FGModuleCat.ofHom (Module.supportTorsion W M).mkQ

section NoetherianTorsion
variable [IsNoetherianRing R]

/-- Over a Noetherian ring, the support-torsion submodule $\Gamma_W(M)$ in `FGModuleCat R`. -/
def supportTorsionObj (W : Set (PrimeSpectrum R)) (M : FGModuleCat.{v} R) : FGModuleCat.{v} R :=
  have : Module.Finite R (Module.supportTorsion W M) :=
    Module.finite_def.mpr (IsNoetherian.noetherian _)
  FGModuleCat.of R (Module.supportTorsion W M)

/-- The canonical inclusion $\Gamma_W(M) \longrightarrow M$ in `FGModuleCat R`. -/
def supportTorsionSubtype (W : Set (PrimeSpectrum R)) (M : FGModuleCat.{v} R) :
    supportTorsionObj W M ⟶ M := FGModuleCat.ofHom (Module.supportTorsion W M).subtype

/-- The canonical short complex $0 \to \Gamma_W(M) \to M \to M / \Gamma_W(M) \to 0$. -/
def supportTorsionShortComplex (W : Set (PrimeSpectrum R)) (M : FGModuleCat.{v} R) :
    ShortComplex (FGModuleCat.{v} R) :=
  ShortComplex.mk (supportTorsionSubtype W M) (supportTorsionMkQ W M) <| by
    ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr x.property

/-- The canonical short complex `FGModuleCat.supportTorsionShortComplex W M` is short exact. -/
theorem shortExact_supportTorsionShortComplex (W : Set (PrimeSpectrum R)) (M : FGModuleCat.{v} R) :
    (supportTorsionShortComplex W M).ShortExact := by
  let F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  have : Mono (F.map (supportTorsionShortComplex W M).f) :=
    (ModuleCat.mono_iff_injective _).mpr (Module.supportTorsion W M).injective_subtype
  have : Epi (F.map (supportTorsionShortComplex W M).g) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  have : Mono (supportTorsionShortComplex W M).f := F.mono_of_mono_map inferInstance
  have : Epi (supportTorsionShortComplex W M).g := F.epi_of_epi_map inferInstance
  exact ShortComplex.ShortExact.mk ((ShortComplex.exact_map_iff_of_faithful _ F).mp <| by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm)

/-- Over a Noetherian ring, the $W$-support-torsion endofunctor on `FGModuleCat R`. -/
def supportTorsionFunctor (W : Set (PrimeSpectrum R)) : FGModuleCat.{v} R ⥤ FGModuleCat.{v} R where
  obj M := supportTorsionObj W M
  map f := FGModuleCat.ofHom <|
    f.hom.hom.restrict fun x hx ↦ Module.map_supportTorsion_le W f.hom.hom ⟨x, hx, rfl⟩
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- `FGModuleCat.supportTorsionFunctor W` preserves finite limits (is left exact). -/
noncomputable instance instPreservesFiniteLimitsSupportTorsionFunctor
    (W : Set (PrimeSpectrum R)) : PreservesFiniteLimits (supportTorsionFunctor.{u, v} W) := by
  let F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  have e : supportTorsionFunctor.{u, v} W ⋙ F ≅ F ⋙ ModuleCat.supportTorsionFunctor.{u, v} W :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext x; rfl)
  have : PreservesFiniteLimits (supportTorsionFunctor.{u, v} W ⋙ F) :=
    preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves (supportTorsionFunctor.{u, v} W) F

end NoetherianTorsion

/-! ### Subcategory support, associated-prime loci, and preimages -/

/-- The support $\bigcup_{M \in \mathcal{X}} \mathrm{Supp}_R(M)$ of a subcategory $\mathcal{X}$. -/
def support (X : ObjectProperty (FGModuleCat.{v} R)) : Set (PrimeSpectrum R) :=
  ⋃ (M : FGModuleCat.{v} R) (_ : X M), Module.support R M

theorem support_def (X : ObjectProperty (FGModuleCat.{v} R)) :
    support X = ⋃ (M : FGModuleCat.{v} R) (_ : X M), Module.support R M := rfl

@[simp, grind =] theorem mem_support_iff {X : ObjectProperty (FGModuleCat.{v} R)}
    {p : PrimeSpectrum R} :
    p ∈ support X ↔ ∃ M : FGModuleCat.{v} R, X M ∧ p ∈ Module.support R M := by simp [support_def]

/-- The support of any subcategory of `FGModuleCat R` is stable under specialization. -/
theorem stableUnderSpecialization_support (X : ObjectProperty (FGModuleCat.{v} R)) :
    StableUnderSpecialization (support X) := fun _ _ hpq hp ↦
  let ⟨M, hXM, hpM⟩ := mem_support_iff.mp hp
  mem_support_iff.mpr ⟨M, hXM, Module.stableUnderSpecialization_support hpq hpM⟩

/-- The associated-prime locus $\bigcup_{M \in \mathcal{X}} \mathrm{Ass}_R(M)$ of a subcategory. -/
def associatedPrimeSpectrum (X : ObjectProperty (FGModuleCat.{v} R)) : Set (PrimeSpectrum R) :=
  ⋃ (M : FGModuleCat.{v} R) (_ : X M), Module.associatedPrimeSpectrum R M

theorem associatedPrimeSpectrum_def (X : ObjectProperty (FGModuleCat.{v} R)) :
    associatedPrimeSpectrum X =
      ⋃ (M : FGModuleCat.{v} R) (_ : X M), Module.associatedPrimeSpectrum R M := rfl

@[simp, grind =] theorem mem_associatedPrimeSpectrum_iff {X : ObjectProperty (FGModuleCat.{v} R)}
    {p : PrimeSpectrum R} : p ∈ associatedPrimeSpectrum X ↔
      ∃ M : FGModuleCat.{v} R, X M ∧ p ∈ Module.associatedPrimeSpectrum R M := by
  simp [associatedPrimeSpectrum_def]

/-- The subcategory $\mathrm{Supp}^{-1}(W)$ of objects $M$ with $\mathrm{Supp}_R(M) \subseteq W$. -/
def supportPreimage (W : Set (PrimeSpectrum R)) : ObjectProperty (FGModuleCat.{v} R) :=
  fun M ↦ Module.support R M ⊆ W

theorem supportPreimage_def (W : Set (PrimeSpectrum R)) :
    supportPreimage.{u, v} W = fun (M : FGModuleCat.{v} R) ↦ Module.support R M ⊆ W := rfl

@[simp, grind =] theorem supportPreimage_iff {W : Set (PrimeSpectrum R)} {M : FGModuleCat.{v} R} :
    supportPreimage.{u, v} W M ↔ Module.support R M ⊆ W := Iff.rfl

/-- Galois connection between `support` and `supportPreimage`. -/
theorem support_subset_iff (X : ObjectProperty (FGModuleCat.{v} R)) (W : Set (PrimeSpectrum R)) :
    support X ⊆ W ↔ X ≤ supportPreimage W :=
  ⟨fun h M hXM _ hp ↦ h (mem_support_iff.mpr ⟨M, hXM, hp⟩),
    fun h _ hp ↦ let ⟨M, hXM, hpM⟩ := mem_support_iff.mp hp; h M hXM hpM⟩

/-- The subcategory $\mathrm{Ass}^{-1}(W)$ of objects $M$ with $\mathrm{Ass}_R(M) \subseteq W$. -/
def associatedPrimesPreimage (W : Set (PrimeSpectrum R)) : ObjectProperty (FGModuleCat.{v} R) :=
  fun M ↦ Module.associatedPrimeSpectrum R M ⊆ W

theorem associatedPrimesPreimage_def (W : Set (PrimeSpectrum R)) :
    associatedPrimesPreimage.{u, v} W =
      fun (M : FGModuleCat.{v} R) ↦ Module.associatedPrimeSpectrum R M ⊆ W := rfl

@[simp, grind =] theorem associatedPrimesPreimage_iff {W : Set (PrimeSpectrum R)}
    {M : FGModuleCat.{v} R} :
    associatedPrimesPreimage.{u, v} W M ↔ Module.associatedPrimeSpectrum R M ⊆ W := Iff.rfl

/-- Galois connection between `associatedPrimeSpectrum` and `associatedPrimesPreimage`. -/
theorem associatedPrimeSpectrum_subset_iff (X : ObjectProperty (FGModuleCat.{v} R))
    (W : Set (PrimeSpectrum R)) : associatedPrimeSpectrum X ⊆ W ↔ X ≤ associatedPrimesPreimage W :=
  ⟨fun h M hXM _ hp ↦ h (mem_associatedPrimeSpectrum_iff.mpr ⟨M, hXM, hp⟩),
    fun h _ hp ↦ let ⟨M, hXM, hpM⟩ := mem_associatedPrimeSpectrum_iff.mp hp; h M hXM hpM⟩

/-- `supportPreimage W` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsSupportPreimage (W : Set (PrimeSpectrum R)) :
    (supportPreimage.{u, v} W).IsClosedUnderIsomorphisms where
  of_iso e h := by rw [supportPreimage_iff, ← (linearEquivOfIso e).support_eq]; exact h

/-- `supportPreimage W` contains zero objects. -/
instance instContainsZeroSupportPreimage (W : Set (PrimeSpectrum R)) :
    (supportPreimage.{u, v} W).ContainsZero where
  exists_zero := ⟨FGModuleCat.of R PUnit, isZero_iff_subsingleton.mpr inferInstance, by
    rw [supportPreimage_iff, Module.support_eq_empty]; exact Set.empty_subset W⟩

/-- `supportPreimage W` is closed under quotients. -/
instance instIsClosedUnderQuotientsSupportPreimage (W : Set (PrimeSpectrum R)) :
    (supportPreimage.{u, v} W).IsClosedUnderQuotients where
  prop_of_epi f _ hX := (Module.support_subset_of_surjective f.hom.hom
    ((ModuleCat.epi_iff_surjective
      ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f)).mp inferInstance)).trans hX

/-- `associatedPrimesPreimage W` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsAssociatedPrimesPreimage (W : Set (PrimeSpectrum R)) :
    (associatedPrimesPreimage.{u, v} W).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [associatedPrimesPreimage_iff, ← (linearEquivOfIso e).associatedPrimeSpectrum_eq]; exact h

/-- `associatedPrimesPreimage W` contains zero objects. -/
instance instContainsZeroAssociatedPrimesPreimage (W : Set (PrimeSpectrum R)) :
    (associatedPrimesPreimage.{u, v} W).ContainsZero where
  exists_zero := ⟨FGModuleCat.of R PUnit, isZero_iff_subsingleton.mpr inferInstance, by
    rw [associatedPrimesPreimage_iff, Module.associatedPrimeSpectrum_eq_empty_of_subsingleton]
    exact Set.empty_subset W⟩

/-- Under `[Small.{v} R]`, $\mathrm{Supp}(\mathrm{Supp}^{-1}(W)) = W$ for
specialization-stable $W$. -/
theorem support_supportPreimage [Small.{v} R] {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) : support (supportPreimage.{u, v} W) = W :=
  Set.Subset.antisymm ((support_subset_iff _ _).mpr le_rfl) fun p hp ↦
    mem_support_iff.mpr ⟨quotientPrimeObj.{u, v} p, by
      rw [supportPreimage_iff, support_quotientPrimeObj, ← PrimeSpectrum.closure_singleton]
      exact PaperLib.TopologicalSpace.StableUnderSpecialization.closure_singleton_subset hW hp,
      by rw [support_quotientPrimeObj, PrimeSpectrum.mem_zeroLocus]⟩

/-- Under `[Small.{v} R]`, $\mathrm{Ass}(\mathrm{Ass}^{-1}(W)) = W$ for every $W$. -/
theorem associatedPrimeSpectrum_associatedPrimesPreimage [Small.{v} R]
    (W : Set (PrimeSpectrum R)) :
    associatedPrimeSpectrum (associatedPrimesPreimage.{u, v} W) = W :=
  Set.Subset.antisymm ((associatedPrimeSpectrum_subset_iff _ _).mpr le_rfl) fun p hp ↦
    mem_associatedPrimeSpectrum_iff.mpr ⟨quotientPrimeObj.{u, v} p, by
      rw [associatedPrimesPreimage_iff, associatedPrimeSpectrum_quotientPrimeObj]
      exact Set.singleton_subset_iff.mpr hp,
      by rw [associatedPrimeSpectrum_quotientPrimeObj]; exact Set.mem_singleton p⟩

section NoetherianOrthogonal
variable [IsNoetherianRing R]

private lemma injective_of_mono_fg {M N : FGModuleCat.{v} R} (f : M ⟶ N) [Mono f] :
    Function.Injective f.hom.hom := (ModuleCat.mono_iff_injective
  ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f)).mp inferInstance

private lemma exact_of_shortExact_fg {S : ShortComplex (FGModuleCat.{v} R)} (hS : S.ShortExact) :
    Function.Exact S.f.hom.hom S.g.hom.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (S.map (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)))).mp
    (hS.exact.map (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)))

/-- Over a Noetherian ring, `supportPreimage W` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsSupportPreimage (W : Set (PrimeSpectrum R)) :
    (supportPreimage.{u, v} W).IsClosedUnderSubobjects where
  prop_of_mono f _ hY :=
    (Module.support_subset_of_injective f.hom.hom (injective_of_mono_fg f)).trans hY

/-- Over a Noetherian ring, `supportPreimage W` is closed under extensions. -/
instance instIsClosedUnderExtensionsSupportPreimage (W : Set (PrimeSpectrum R)) :
    (supportPreimage.{u, v} W).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    (Module.support_subset_union_of_exact (exact_of_shortExact_fg hS)).trans
      (Set.union_subset h₁ h₃)

/-- Over a Noetherian ring, `supportPreimage W` is a Serre subcategory. -/
instance instIsSerreClassSupportPreimage (W : Set (PrimeSpectrum R)) :
    (supportPreimage.{u, v} W).IsSerreClass where

/-- Over a Noetherian ring, `associatedPrimesPreimage W` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsAssociatedPrimesPreimage (W : Set (PrimeSpectrum R)) :
    (associatedPrimesPreimage.{u, v} W).IsClosedUnderSubobjects where
  prop_of_mono f _ hY :=
    (Module.associatedPrimeSpectrum_subset_of_injective (injective_of_mono_fg f)).trans hY

/-- Over a Noetherian ring, `associatedPrimesPreimage W` is closed under extensions. -/
instance instIsClosedUnderExtensionsAssociatedPrimesPreimage (W : Set (PrimeSpectrum R)) :
    (associatedPrimesPreimage.{u, v} W).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := have := hS.mono_f
    (Module.associatedPrimeSpectrum_subset_union_of_exact (injective_of_mono_fg S.f)
      (exact_of_shortExact_fg hS)).trans (Set.union_subset h₁ h₃)

/-- Every morphism $M \longrightarrow N$ vanishes iff $\mathrm{Supp}_R(M)$ and $\mathrm{Ass}_R(N)$
are disjoint. -/
theorem forall_hom_eq_zero_iff_disjoint (M N : FGModuleCat.{v} R) :
    (∀ f : M ⟶ N, f = 0) ↔
      Disjoint (Module.support R M) (Module.associatedPrimeSpectrum R N) := by
  rw [← subsingleton_iff_forall_eq (0 : M ⟶ N), (homLinearEquiv M N).toEquiv.subsingleton_congr,
    Module.subsingleton_linearMap_iff_disjoint_support_associatedPrimeSpectrum]

/-- Over a Noetherian ring, $\mathcal{D}^\perp = \mathrm{Ass}^{-1}((\mathrm{Supp}\,\mathcal{D})^c)$
for every subcategory $\mathcal{D}$ of `FGModuleCat R`. -/
theorem rightOrthogonal_eq_associatedPrimesPreimage_compl_support
    (D : ObjectProperty (FGModuleCat.{v} R)) :
    D.rightOrthogonal = associatedPrimesPreimage (support D)ᶜ := by
  ext N; rw [ObjectProperty.rightOrthogonal_iff, associatedPrimesPreimage_iff,
    Set.subset_compl_iff_disjoint_left]
  refine ⟨fun h ↦ Set.disjoint_left.mpr fun _ hpD hpN ↦ ?_, fun h M f hDM ↦
    (forall_hom_eq_zero_iff_disjoint M N).mpr
      (h.mono_left fun _ hpM ↦ mem_support_iff.mpr ⟨M, hDM, hpM⟩) f⟩
  obtain ⟨M, hDM, hpM⟩ := mem_support_iff.mp hpD
  exact Set.disjoint_left.mp ((forall_hom_eq_zero_iff_disjoint M N).mp fun f ↦ h f hDM) hpM hpN

/-- Over a Noetherian ring, ${}^\perp\mathcal{D} =
\mathrm{Supp}^{-1}((\mathrm{Ass}\,\mathcal{D})^c)$ for every $\mathcal{D}$. -/
theorem leftOrthogonal_eq_supportPreimage_compl_associatedPrimeSpectrum
    (D : ObjectProperty (FGModuleCat.{v} R)) :
    D.leftOrthogonal = supportPreimage (associatedPrimeSpectrum D)ᶜ := by
  ext M; rw [ObjectProperty.leftOrthogonal_iff, supportPreimage_iff,
    Set.subset_compl_iff_disjoint_right]
  refine ⟨fun h ↦ Set.disjoint_right.mpr fun _ hpD hpM ↦ ?_, fun h N f hDN ↦
    (forall_hom_eq_zero_iff_disjoint M N).mpr
      (h.mono_right fun _ hpN ↦ mem_associatedPrimeSpectrum_iff.mpr ⟨N, hDN, hpN⟩) f⟩
  obtain ⟨N, hDN, hpN⟩ := mem_associatedPrimeSpectrum_iff.mp hpD
  exact Set.disjoint_left.mp ((forall_hom_eq_zero_iff_disjoint M N).mp fun f ↦ h f hDN) hpM hpN

end NoetherianOrthogonal
end CommRingHelpers
end FGModuleCat

/-! ### Non-vacuity witnesses over $\mathbb{Z}$ -/

namespace Module

private lemma colon_quotient_six_int (a b : ℤ) (hab : ∀ r : ℤ, (6 : ℤ) ∣ r * a ↔ b ∣ r) :
    (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})).colon
        {Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) a} = Ideal.span {b} := by
  ext r; rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]; exact hab r

private lemma zeroLocus_two_int_eq_singleton :
    PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ) = {Int.primeSpecTwo} := by
  ext p; rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff,
    PrimeSpectrum.ext_iff, Int.primeSpecTwo_asIdeal]
  exact ⟨fun h ↦ ((PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible).eq_of_le
    p.isPrime.ne_top h).symm, fun h ↦ h.symm.le⟩

/-- Over $\mathbb{Z}$, $\mathrm{Ass}_{\mathbb{Z}}(\mathbb{Z} / (6)) = \{(2), (3)\}$. -/
theorem associatedPrimeSpectrum_quotient_span_six_int :
    associatedPrimeSpectrum ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) =
      {Int.primeSpecTwo, Int.primeSpecThree} := by
  refine Set.Subset.antisymm (associatedPrimeSpectrum_subset_support.trans
      (by rw [support_quotient_span_six_int_eq_pair])) fun p hp ↦ ?_
  rw [mem_associatedPrimeSpectrum_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  rcases hp with rfl | rfl
  · exact ⟨Int.primeSpecTwo.isPrime, Ideal.Quotient.mk _ 3, (colon_quotient_six_int 3 2 fun _ ↦
      ⟨fun ⟨k, _⟩ ↦ ⟨k, by omega⟩, fun ⟨k, _⟩ ↦ ⟨k, by omega⟩⟩).symm⟩
  · exact ⟨Int.primeSpecThree.isPrime, Ideal.Quotient.mk _ 2, (colon_quotient_six_int 2 3 fun _ ↦
      ⟨fun ⟨k, _⟩ ↦ ⟨k, by omega⟩, fun ⟨k, _⟩ ↦ ⟨k, by omega⟩⟩).symm⟩

/-- Positive witness: $\mathbb{Z} / (2)$ is $\mathcal{V}((2))$-support-torsion. -/
theorem isSupportTorsion_quotient_span_two_int :
    IsSupportTorsion (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ))
      (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  rw [isSupportTorsion_iff_support_subset, support_quotient_ideal]

/-- Negative witness: $\mathbb{Z}$ is not $\mathcal{V}((2))$-support-torsion. -/
theorem not_isSupportTorsion_int_zeroLocus_two :
    ¬ IsSupportTorsion (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ)) ℤ := by
  rw [isSupportTorsion_iff_support_subset]; intro h
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∈ support ℤ ℤ := by
    rw [support_of_algebra, PrimeSpectrum.mem_zeroLocus]
    exact fun r hr ↦ (show r = 0 by simpa using RingHom.mem_ker.mp hr) ▸ Submodule.zero_mem _
  exact two_ne_zero (Ideal.mem_bot.mp (h hbot (Ideal.subset_span rfl)))

/-- Positive witness: $\mathbb{Z}$ is $\mathcal{V}((2))$-support-torsionfree. -/
theorem isSupportTorsionfree_int_zeroLocus_two :
    IsSupportTorsionfree (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ)) ℤ := by
  rw [isSupportTorsionfree_iff_disjoint_associatedPrimeSpectrum
    (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization, Set.disjoint_left]
  intro p hp hpW; obtain ⟨hp_prime, x, hx⟩ := isAssociatedPrime_iff.mp hp
  have h2 : (2 : ℤ) ∈ p.asIdeal := hpW (Ideal.subset_span rfl)
  rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).elim (by decide) fun h0 ↦ hp_prime.ne_top (by simp [hx, h0])

/-- Negative witness: $\mathbb{Z} / (2)$ is not $\mathcal{V}((2))$-support-torsionfree. -/
theorem not_isSupportTorsionfree_quotient_span_two_int :
    ¬ IsSupportTorsionfree (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ))
        (ℤ ⧸ Ideal.span {(2 : ℤ)}) := fun h ↦ by
  have h1 : (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 :=
    (Submodule.mem_bot ℤ).mp ((isSupportTorsion_quotient_span_two_int.symm.trans h) ▸
      Submodule.mem_top)
  obtain ⟨k, _⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1); omega

/-- Nontriviality witness: $\Gamma_{\mathcal{V}((2))}(\mathbb{Z} / (6))$ is nontrivial. -/
theorem nontrivial_supportTorsion_quotient_span_six_int :
    Nontrivial (supportTorsion (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ))
      (ℤ ⧸ Ideal.span {(6 : ℤ)})) := by
  rw [← not_subsingleton_iff_nontrivial, ← associatedPrimeSpectrum_eq_empty_iff ℤ,
    associatedPrimeSpectrum_supportTorsion
      (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization,
    associatedPrimeSpectrum_quotient_span_six_int, zeroLocus_two_int_eq_singleton]
  exact Set.Nonempty.ne_empty ⟨Int.primeSpecTwo, Or.inl rfl, rfl⟩

/-- Nontriviality witness: $(\mathbb{Z} / (6)) / \Gamma_{\mathcal{V}((2))}(\mathbb{Z} / (6))$
is nontrivial. -/
theorem nontrivial_quotient_supportTorsion_quotient_span_six_int :
    Nontrivial ((ℤ ⧸ Ideal.span {(6 : ℤ)}) ⧸
      supportTorsion (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ))
        (ℤ ⧸ Ideal.span {(6 : ℤ)})) := by
  rw [← not_subsingleton_iff_nontrivial, ← associatedPrimeSpectrum_eq_empty_iff ℤ,
    associatedPrimeSpectrum_quotient_supportTorsion
      (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization,
    associatedPrimeSpectrum_quotient_span_six_int, zeroLocus_two_int_eq_singleton]
  refine Set.Nonempty.ne_empty ⟨Int.primeSpecThree, Or.inr rfl, fun h ↦ ?_⟩
  have h2 : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
    (Int.primeSpecThree_asIdeal ▸ Int.primeSpecTwo_asIdeal ▸ congrArg PrimeSpectrum.asIdeal h).symm
      ▸ Ideal.subset_span rfl
  obtain ⟨k, _⟩ := Ideal.mem_span_singleton.mp h2; omega

end Module

end
