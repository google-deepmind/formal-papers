module

public import PaperLib.RingTheory.Ideal.MultiplicationModule.Basic

import PaperLib.RingTheory.Ideal.MultiplicationModule.LocalGlobal
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Distributive Submodules, Local Uniseriality, and Barnard's Maximal-Product Theorem

Over a semiring $R$, a submodule $N$ of a left $R$-module $M$ is a **distributive submodule**
(`Submodule.IsDistributive N`) if $(M_1 \sqcup M_2) \sqcap N = (M_1 \sqcap N) \sqcup (M_2 \sqcap N)$
for all submodules $M_1, M_2 \le M$; and $M$ is a **distributive module**
(`IsDistributiveModule R M`) if every submodule $N \le M$ is a distributive submodule.

This module develops the lattice-theoretic permanence of distributive modules, the local structure
of finitely generated and Noetherian distributive modules, and Barnard's unique maximal-ideal
product representation theorem:

1. **Dual distributive law and distributive submodule lattice**: over a ring $R$, an individual
   submodule $N \le M$ satisfies $(M_1 \sqcup M_2) \sqcap N = (M_1 \sqcap N) \sqcup (M_2 \sqcap N)$
   for all $M_1, M_2 \le M$ if and only if it satisfies the dual law
   $(M_1 \sqcap M_2) \sqcup N = (M_1 \sqcup N) \sqcap (M_2 \sqcup N)$ for all $M_1, M_2 \le M$
   (`Submodule.isDistributive_iff_inf_sup_eq`), and $M$ is a distributive $R$-module if and only if
   `Submodule R M` is a distributive lattice (`IsDistributiveModule.distribLatticeSubmodule`,
   `isDistributiveModule_iff_inf_sup_le`).
2. **Permanence laws**: distributive modules are preserved under linearly ordered submodule
   lattices, passing to submodules, surjective linear maps and quotients, linear equivalences,
   scalar change along surjective ring homomorphisms, module localizations, finite componentwise
   products, and binary product rings.
3. **Local cyclicity and uniseriality**: over a commutative local ring $(A, \mathfrak{m})$, every
   finitely generated distributive $A$-module $M$ is cyclic (hence a multiplication $A$-module); if
   $M$ is Noetherian and distributive over $A$, then $A \mathbin{/\mkern-5mu/} \mathrm{ann}_A(M)$
   is a principal ideal ring and every nonzero submodule $N \ne \bot$ of $M$ has the form
   $N = \mathfrak{m}^k \cdot \top$ for a unique exponent $k \in \mathbb{N}$
   (`IsDistributiveModule.existsUnique_maximalIdeal_pow_smul_top_eq_of_ne_bot`).
4. **Barnard's unique maximal-ideal product theorem**: over a commutative ring $R$, if $M$ is a
   Noetherian distributive $R$-module and $N \le M$ is locally nonzero at every maximal ideal of
   $R$, then there exists a unique finite multiset $\mathcal{S}$ of maximal ideals of $R$ such that
   $\bigl(\prod_{\mathfrak{m} \in \mathcal{S}} \mathfrak{m}\bigr) \cdot \top = N$
   (`IsDistributiveModule.existsUnique_multiset_maximal_prod_smul_top_eq`), and hence a unique ideal
   $I \le R$ expressible as a finite product of maximal ideals (`Ideal.IsMaximalIdealProduct`) such
   that $N = I \cdot \top$ (`IsDistributiveModule.existsUnique_isMaximalIdealProduct_smul_top_eq`).
5. **Benchmarks and separation**: $\mathbb{Z}$ is a Noetherian distributive $\mathbb{Z}$-module
   realizing Barnard's unique maximal-ideal product decomposition on $(6) \le \mathbb{Z}$, whereas
   $\mathbb{Z} \times \mathbb{Z}$ is a faithful Noetherian $\mathbb{Z}$-module that is not
   distributive (`not_isDistributiveModule_int_prod_int`).

## Main declarations

- `Submodule.IsDistributive`, `Submodule.isDistributive_def`, `Submodule.isDistributive_iff`,
  `IsDistributiveModule`, `isDistributiveModule_def`, `isDistributiveModule_iff`,
  `Submodule.isDistributive`, `IsDistributiveModule.sup_inf_right`,
  `IsDistributiveModule.sup_inf_left`, `IsDistributiveModule.instOfSubsingleton`:
  distributive submodules, distributive modules, and basic lattice API.
- `Submodule.isDistributive_iff_inf_sup_eq`, `IsDistributiveModule.distribLatticeSubmodule`,
  `IsDistributiveModule.inf_sup_right`, `IsDistributiveModule.inf_sup_left`,
  `isDistributiveModule_iff_inf_sup_le`:
  equivalence with the dual distributive identity and `DistribLattice (Submodule R M)`.
- `IsDistributiveModule.of_le_or_ge`, `Submodule.instIsDistributiveModule`,
  `LinearMap.isDistributiveModule_of_surjective`, `Submodule.Quotient.instIsDistributiveModule`,
  `LinearEquiv.isDistributiveModule`, `LinearEquiv.isDistributiveModule_iff`,
  `RingHom.isDistributiveModule_iff_of_surjective`,
  `Algebra.isDistributiveModule_iff_of_surjective`, `Ideal.Quotient.isDistributiveModule_iff`,
  `IsLocalizedModule.isDistributiveModule`, `LocalizedModule.instIsDistributiveModule`,
  `Pi.instIsDistributiveModule`, `isDistributiveModule_pi_iff`, `Prod.instIsDistributiveModule`,
  `isDistributiveModule_prod_iff`:
  permanence laws for distributive modules.
- `IsDistributiveModule.exists_span_singleton_eq_top_of_isLocalRing`,
  `IsDistributiveModule.isMultiplicationModule_of_isLocalRing`,
  `IsDistributiveModule.isPrincipalIdealRing_quotient_annihilator_of_isLocalRing`,
  `IsDistributiveModule.existsUnique_maximalIdeal_pow_smul_top_eq_of_ne_bot`:
  local cyclicity, local PIR annihilator quotient, and unique $\mathfrak{m}^k \cdot \top$
  representation of nonzero submodules over commutative local rings.
- `Ideal.IsMaximalIdealProduct`, `Ideal.isMaximalIdealProduct_def`,
  `Ideal.isMaximalIdealProduct_iff`,
  `IsDistributiveModule.existsUnique_multiset_maximal_prod_smul_top_eq`,
  `IsDistributiveModule.existsUnique_isMaximalIdealProduct_smul_top_eq`:
  finite products of maximal ideals and Barnard's unique maximal-ideal product theorem.
- `isDistributiveModule_int`, `existsUnique_multiset_maximal_prod_smul_top_eq_span_six_int`,
  `not_isDistributiveModule_int_prod_int`,
  `faithfulSMul_and_isNoetherian_and_not_isDistributiveModule_int_prod_int`:
  positive non-vacuity and sharpness witnesses over $\mathbb{Z}$.

## References

* Volodymyr Bavula, *Classification of multiplication modules over multiplication rings with
  finitely many minimal primes*, arXiv:2312.17170 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Distributive submodules and distributive modules -/

section Defs

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A submodule `N` of a left `R`-module `M` over a semiring `R` is a **distributive submodule** if
`(M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N)` for all submodules `M₁, M₂` of `M`. -/
def Submodule.IsDistributive (N : Submodule R M) : Prop :=
  ∀ M₁ M₂ : Submodule R M, (M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N)

/-- Definitional characterization of `Submodule.IsDistributive`. -/
theorem Submodule.isDistributive_def (N : Submodule R M) :
    Submodule.IsDistributive N ↔
      ∀ M₁ M₂ : Submodule R M, (M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N) :=
  Iff.rfl

/-- Equivalence unfolding `Submodule.IsDistributive N` to intersection distributing over binary
suprema. -/
theorem Submodule.isDistributive_iff {N : Submodule R M} :
    Submodule.IsDistributive N ↔
      ∀ M₁ M₂ : Submodule R M, (M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N) :=
  Iff.rfl

variable (R M) in
/-- A left `R`-module `M` over a semiring `R` is a **distributive module** if every submodule `N`
of `M` is a distributive submodule. -/
class IsDistributiveModule : Prop where
  /-- Every submodule `N` of `M` satisfies `(M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N)`. -/
  forall_isDistributive : ∀ N : Submodule R M, Submodule.IsDistributive N

/-- Definitional characterization of `IsDistributiveModule`. -/
theorem isDistributiveModule_def :
    IsDistributiveModule R M ↔ ∀ N : Submodule R M, Submodule.IsDistributive N :=
  ⟨fun h ↦ h.forall_isDistributive, fun h ↦ ⟨h⟩⟩

/-- Equivalence unfolding `IsDistributiveModule R M` to distributivity of every submodule. -/
theorem isDistributiveModule_iff :
    IsDistributiveModule R M ↔ ∀ N : Submodule R M, Submodule.IsDistributive N :=
  isDistributiveModule_def

/-- Every submodule `N` of a distributive `R`-module `M` is a distributive submodule. -/
theorem Submodule.isDistributive [IsDistributiveModule R M] (N : Submodule R M) :
    Submodule.IsDistributive N :=
  IsDistributiveModule.forall_isDistributive N

/-- In a distributive `R`-module `M`, `(M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N)` for all submodules
`M₁, M₂, N` of `M`. -/
theorem IsDistributiveModule.sup_inf_right [IsDistributiveModule R M] (M₁ M₂ N : Submodule R M) :
    (M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N) :=
  Submodule.isDistributive N M₁ M₂

/-- In a distributive `R`-module `M`, `N ⊓ (M₁ ⊔ M₂) = (N ⊓ M₁) ⊔ (N ⊓ M₂)` for all submodules
`N, M₁, M₂` of `M`. -/
theorem IsDistributiveModule.sup_inf_left [IsDistributiveModule R M] (N M₁ M₂ : Submodule R M) :
    N ⊓ (M₁ ⊔ M₂) = (N ⊓ M₁) ⊔ (N ⊓ M₂) := by
  rw [inf_comm, IsDistributiveModule.sup_inf_right, inf_comm M₁ N, inf_comm M₂ N]

/-- Any subsingleton module is a distributive module. -/
instance IsDistributiveModule.instOfSubsingleton [Subsingleton M] : IsDistributiveModule R M where
  forall_isDistributive _ _ _ := Subsingleton.elim _ _

variable (R M) in
/-- The distributive lattice structure on `Submodule R M` induced by `IsDistributiveModule R M`. -/
@[instance_reducible]
def IsDistributiveModule.distribLatticeSubmodule [IsDistributiveModule R M] :
    DistribLattice (Submodule R M) :=
  DistribLattice.ofInfSupLe fun a b c ↦ (IsDistributiveModule.sup_inf_left a b c).le

/-- In a distributive `R`-module `M`, `(M₁ ⊓ M₂) ⊔ N = (M₁ ⊔ N) ⊓ (M₂ ⊔ N)` for all submodules
`M₁, M₂, N` of `M`. -/
theorem IsDistributiveModule.inf_sup_right [IsDistributiveModule R M] (M₁ M₂ N : Submodule R M) :
    (M₁ ⊓ M₂) ⊔ N = (M₁ ⊔ N) ⊓ (M₂ ⊔ N) :=
  @_root_.sup_inf_right _ (IsDistributiveModule.distribLatticeSubmodule R M) M₁ M₂ N

/-- In a distributive `R`-module `M`, `N ⊔ (M₁ ⊓ M₂) = (N ⊔ M₁) ⊓ (N ⊔ M₂)` for all submodules
`N, M₁, M₂` of `M`. -/
theorem IsDistributiveModule.inf_sup_left [IsDistributiveModule R M] (N M₁ M₂ : Submodule R M) :
    N ⊔ (M₁ ⊓ M₂) = (N ⊔ M₁) ⊓ (N ⊔ M₂) :=
  @_root_.sup_inf_left _ (IsDistributiveModule.distribLatticeSubmodule R M) N M₁ M₂

/-- A left `R`-module `M` over a semiring `R` is distributive if and only if
`(M₁ ⊔ N) ⊓ (M₂ ⊔ N) ≤ (M₁ ⊓ M₂) ⊔ N` holds for all submodules `M₁, M₂, N` of `M`. -/
theorem isDistributiveModule_iff_inf_sup_le :
    IsDistributiveModule R M ↔
      ∀ M₁ M₂ N : Submodule R M, (M₁ ⊔ N) ⊓ (M₂ ⊔ N) ≤ (M₁ ⊓ M₂) ⊔ N := by
  refine ⟨fun _ M₁ M₂ N ↦ (IsDistributiveModule.inf_sup_right M₁ M₂ N).ge, fun h ↦ ?_⟩
  let inst : DistribLattice (Submodule R M) :=
    { le_sup_inf := fun x y z ↦ by
        rw [sup_comm x y, sup_comm x z, sup_comm x (y ⊓ z)]
        exact h y z x }
  exact ⟨fun N M₁ M₂ ↦ @_root_.inf_sup_right _ inst M₁ M₂ N⟩

end Defs

/-! ### Dual distributive law for an individual submodule -/

section DualLaw

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Over a ring `R`, an individual submodule `N` of `M` is distributive
(`∀ M₁ M₂, (M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N)`) if and only if it satisfies the dual identity
`∀ M₁ M₂, (M₁ ⊓ M₂) ⊔ N = (M₁ ⊔ N) ⊓ (M₂ ⊔ N)`. -/
theorem Submodule.isDistributive_iff_inf_sup_eq {N : Submodule R M} :
    Submodule.IsDistributive N ↔
      ∀ M₁ M₂ : Submodule R M, (M₁ ⊓ M₂) ⊔ N = (M₁ ⊔ N) ⊓ (M₂ ⊔ N) := by
  refine ⟨fun hN M₁ M₂ ↦ le_antisymm
      (le_inf (sup_le_sup_right inf_le_left N) (sup_le_sup_right inf_le_right N)) fun z hz ↦ ?_,
    fun hN M₁ M₂ ↦ le_antisymm (fun z hz ↦ ?_)
      (sup_le (inf_le_inf_right N le_sup_left) (inf_le_inf_right N le_sup_right))⟩
  · obtain ⟨hz₁, hz₂⟩ := Submodule.mem_inf.mp hz
    obtain ⟨m₁, hm₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.mp hz₁
    obtain ⟨m₂, hm₂, n₂, hn₂, h₂⟩ := Submodule.mem_sup.mp hz₂
    have hdiff_N : m₁ - m₂ ∈ N := by
      have heq : m₁ - m₂ = n₂ - n₁ := by
        rw [sub_eq_sub_iff_add_eq_add, ← h₂, add_comm]
      rw [heq]
      exact N.sub_mem hn₂ hn₁
    have hdiff_sup : m₁ - m₂ ∈ M₁ ⊔ M₂ :=
      Submodule.mem_sup.mpr ⟨m₁, hm₁, -m₂, M₂.neg_mem hm₂, (sub_eq_add_neg m₁ m₂).symm⟩
    have hdiff_mem : m₁ - m₂ ∈ (M₁ ⊓ N) ⊔ (M₂ ⊓ N) := by
      rw [← hN M₁ M₂]
      exact Submodule.mem_inf.mpr ⟨hdiff_sup, hdiff_N⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := Submodule.mem_sup.mp hdiff_mem
    have hw₁ : m₁ - x₁ ∈ M₁ := M₁.sub_mem hm₁ hx₁.1
    have hw₂ : m₁ - x₁ ∈ M₂ := by
      have hw_eq : m₁ - x₁ = m₂ + x₂ := by
        rw [sub_eq_iff_eq_add, add_assoc, add_comm x₂ x₁, hx, add_sub_cancel]
      rw [hw_eq]
      exact M₂.add_mem hm₂ hx₂.1
    refine Submodule.mem_sup.mpr ⟨m₁ - x₁, ⟨hw₁, hw₂⟩, x₁ + n₁, N.add_mem hx₁.2 hn₁, ?_⟩
    rw [← add_assoc, sub_add_cancel]
  · obtain ⟨hz_sup, hzN⟩ := Submodule.mem_inf.mp hz
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hz_sup
    have hm₁_left : m₁ ∈ M₁ ⊔ N := Submodule.mem_sup_left hm₁
    have hm₁_right : m₁ ∈ M₂ ⊔ N := by
      refine Submodule.mem_sup.mpr ⟨-m₂, M₂.neg_mem hm₂, m₁ + m₂, hzN, ?_⟩
      rw [add_comm m₁ m₂, neg_add_cancel_left]
    have hm₁_mem : m₁ ∈ (M₁ ⊓ M₂) ⊔ N := by
      rw [hN M₁ M₂]
      exact Submodule.mem_inf.mpr ⟨hm₁_left, hm₁_right⟩
    obtain ⟨w, ⟨hw₁, hw₂⟩, n₁, hn₁, hw_eq⟩ := Submodule.mem_sup.mp hm₁_mem
    have hn₁_M₁ : n₁ ∈ M₁ := by
      have heq : n₁ = m₁ - w := eq_sub_of_add_eq' hw_eq
      rw [heq]
      exact M₁.sub_mem hm₁ hw₁
    have hrem_M₂ : (m₁ + m₂) - n₁ ∈ M₂ := by
      have heq : (m₁ + m₂) - n₁ = m₂ + w := by
        rw [← hw_eq, add_right_comm, add_sub_cancel_right, add_comm]
      rw [heq]
      exact M₂.add_mem hm₂ hw₂
    exact Submodule.mem_sup.mpr
      ⟨n₁, ⟨hn₁_M₁, hn₁⟩, (m₁ + m₂) - n₁, ⟨hrem_M₂, N.sub_mem hzN hn₁⟩,
        add_sub_cancel n₁ (m₁ + m₂)⟩

end DualLaw

/-! ### Permanence laws for distributive modules -/

section Permanence

/-- Any module whose submodule lattice is linearly ordered by inclusion is a distributive module. -/
theorem IsDistributiveModule.of_le_or_ge {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (h : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) :
    IsDistributiveModule R M where
  forall_isDistributive N M₁ M₂ := by
    rcases h M₁ M₂ with hle | hle
    · rw [sup_eq_right.mpr hle, sup_eq_right.mpr (inf_le_inf_right N hle)]
    · rw [sup_eq_left.mpr hle, sup_eq_left.mpr (inf_le_inf_right N hle)]

/-- Every submodule `P` of a distributive `R`-module `M` is a distributive `R`-module. -/
instance Submodule.instIsDistributiveModule {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [IsDistributiveModule R M] (P : Submodule R M) :
    IsDistributiveModule R P where
  forall_isDistributive N M₁ M₂ := by
    apply Submodule.map_injective_of_injective P.injective_subtype
    rw [Submodule.map_inf P.subtype P.injective_subtype, Submodule.map_sup,
      IsDistributiveModule.sup_inf_right, Submodule.map_sup,
      Submodule.map_inf P.subtype P.injective_subtype,
      Submodule.map_inf P.subtype P.injective_subtype]

/-- Any surjective `R`-linear map `f : M →ₗ[R] N` over a ring `R` carries a distributive
`R`-module `M` to a distributive `R`-module `N`. -/
theorem LinearMap.isDistributiveModule_of_surjective {R M N : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [IsDistributiveModule R M] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) :
    IsDistributiveModule R N where
  forall_isDistributive P M₁ M₂ := by
    have hcomap_sup : ∀ A B : Submodule R N, (A ⊔ B).comap f = A.comap f ⊔ B.comap f := by
      intro A B
      refine le_antisymm (fun x hx ↦ ?_)
        (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      obtain ⟨m₁, rfl⟩ := hf a
      have hm₂ : f (x - m₁) ∈ B := by
        rw [map_sub, ← hab, add_sub_cancel_left]
        exact hb
      exact Submodule.mem_sup.mpr ⟨m₁, ha, x - m₁, hm₂, add_sub_cancel m₁ x⟩
    apply Submodule.comap_injective_of_surjective hf
    rw [Submodule.comap_inf, hcomap_sup, IsDistributiveModule.sup_inf_right, hcomap_sup,
      Submodule.comap_inf, Submodule.comap_inf]

/-- Every quotient `M ⧸ N` of a distributive `R`-module `M` over a ring `R` is a distributive
`R`-module. -/
instance Submodule.Quotient.instIsDistributiveModule {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [IsDistributiveModule R M] (N : Submodule R M) :
    IsDistributiveModule R (M ⧸ N) :=
  LinearMap.isDistributiveModule_of_surjective (Submodule.mkQ_surjective N)

/-- An `R`-linear equivalence `M ≃ₗ[R] N` transports `IsDistributiveModule` from `M` to `N`. -/
theorem LinearEquiv.isDistributiveModule {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [IsDistributiveModule R M] (e : M ≃ₗ[R] N) :
    IsDistributiveModule R N where
  forall_isDistributive P M₁ M₂ := by
    let iso : Submodule R M ≃o Submodule R N := Submodule.orderIsoMapComap e
    apply iso.symm.injective
    rw [iso.symm.map_inf, iso.symm.map_sup, IsDistributiveModule.sup_inf_right,
      iso.symm.map_sup, iso.symm.map_inf, iso.symm.map_inf]

/-- Linearly equivalent `R`-modules satisfy `IsDistributiveModule` simultaneously. -/
theorem LinearEquiv.isDistributiveModule_iff {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) :
    IsDistributiveModule R M ↔ IsDistributiveModule R N :=
  ⟨fun _ ↦ LinearEquiv.isDistributiveModule e, fun _ ↦ LinearEquiv.isDistributiveModule e.symm⟩

private def ringHomSubmoduleOrderIso {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [Module S M] {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), f r • m = r • m) :
    Submodule S M ≃o Submodule R M where
  toFun P :=
    { carrier := P
      add_mem' := P.add_mem
      zero_mem' := P.zero_mem
      smul_mem' := fun r _ hx ↦ hsmul r _ ▸ P.smul_mem (f r) hx }
  invFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun s _ hx ↦ by
        obtain ⟨r, rfl⟩ := hf s
        rw [hsmul]
        exact N.smul_mem r hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- If `f : R →+* S` is a surjective semiring homomorphism compatible with the `R`- and `S`-module
actions on `M` (`∀ r m, f r • m = r • m`), then `M` is a distributive `R`-module if and only if `M`
is a distributive `S`-module. -/
theorem RingHom.isDistributiveModule_iff_of_surjective {R S M : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [Module S M] {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), f r • m = r • m) :
    IsDistributiveModule R M ↔ IsDistributiveModule S M := by
  let iso := ringHomSubmoduleOrderIso hf hsmul
  refine ⟨fun _ ↦ ⟨fun P M₁ M₂ ↦ iso.injective ?_⟩,
    fun _ ↦ ⟨fun N M₁ M₂ ↦ iso.symm.injective ?_⟩⟩
  · rw [iso.map_inf, iso.map_sup, IsDistributiveModule.sup_inf_right, iso.map_sup,
      iso.map_inf, iso.map_inf]
  · rw [iso.symm.map_inf, iso.symm.map_sup, IsDistributiveModule.sup_inf_right, iso.symm.map_sup,
      iso.symm.map_inf, iso.symm.map_inf]

/-- Along a surjective `algebraMap R S`, an `S`-module `M` equipped with a compatible `R`-action is
a distributive `R`-module if and only if it is a distributive `S`-module. -/
theorem Algebra.isDistributiveModule_iff_of_surjective {R S M : Type*} [CommSemiring R]
    [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hf : Function.Surjective (algebraMap R S)) :
    IsDistributiveModule R M ↔ IsDistributiveModule S M :=
  RingHom.isDistributiveModule_iff_of_surjective hf (algebraMap_smul S)

/-- For a two-sided ideal `I` of a ring `R` and an `(R ⧸ I)`-module `M` with compatible `R`-action,
`M` is a distributive `R`-module if and only if `M` is a distributive `(R ⧸ I)`-module. -/
theorem Ideal.Quotient.isDistributiveModule_iff {R M : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] [AddCommMonoid M] [Module R M] [Module (R ⧸ I) M]
    [IsScalarTower R (R ⧸ I) M] :
    IsDistributiveModule R M ↔ IsDistributiveModule (R ⧸ I) M := by
  refine RingHom.isDistributiveModule_iff_of_surjective Ideal.Quotient.mk_surjective
    fun r m ↦ ?_
  have hmk : Ideal.Quotient.mk I r = r • (1 : R ⧸ I) := by
    change Submodule.Quotient.mk r = r • (Submodule.Quotient.mk 1 : R ⧸ I)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hmk, smul_assoc, one_smul]

/-- Module localization at a multiplicative submonoid `U` over a commutative semiring `R` preserves
distributive modules. -/
theorem IsLocalizedModule.isDistributiveModule {R S M N : Type*} [CommSemiring R]
    [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S]
    [Module S N] [IsScalarTower R S N] (U : Submonoid R) [IsLocalization U S] {f : M →ₗ[R] N}
    [IsLocalizedModule U f] [IsDistributiveModule R M] :
    IsDistributiveModule S N where
  forall_isDistributive P' M₁' M₂' := by
    let gi := Submodule.localized'gi S U f
    let u : Submodule S N → Submodule R M := fun Q' ↦ (Q'.restrictScalars R).comap f
    have hsup : ∀ A B : Submodule R M,
        (A ⊔ B).localized' S U f = A.localized' S U f ⊔ B.localized' S U f :=
      map_sup (Submodule.localized'FrameHom S U f)
    calc
      (M₁' ⊔ M₂') ⊓ P'
          = ((u M₁').localized' S U f ⊔ (u M₂').localized' S U f) ⊓
              (u P').localized' S U f := by
            rw [gi.l_u_eq M₁', gi.l_u_eq M₂', gi.l_u_eq P']
      _ = ((u M₁' ⊔ u M₂') ⊓ u P').localized' S U f := by
            rw [← hsup, ← Submodule.localized'_inf]
      _ = ((u M₁' ⊓ u P') ⊔ (u M₂' ⊓ u P')).localized' S U f := by
            rw [IsDistributiveModule.sup_inf_right]
      _ = (M₁' ⊓ P') ⊔ (M₂' ⊓ P') := by
            rw [hsup, Submodule.localized'_inf, Submodule.localized'_inf,
              gi.l_u_eq M₁', gi.l_u_eq M₂', gi.l_u_eq P']

/-- The canonical localized module `LocalizedModule U M` of a distributive `R`-module `M` is a
distributive `(Localization U)`-module. -/
instance LocalizedModule.instIsDistributiveModule {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [IsDistributiveModule R M] (U : Submonoid R) :
    IsDistributiveModule (Localization U) (LocalizedModule U M) :=
  IsLocalizedModule.isDistributiveModule (S := Localization U) U
    (f := LocalizedModule.mkLinearMap U M)

end Permanence

/-! ### Componentwise action of finite product semirings and binary product rings -/

section PiProd

section Pi

variable {ι : Type*} {R : ι → Type*} {M : ι → Type*} [∀ i, Semiring (R i)]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module (R i) (M i)]

private def piSubmodule (P : ∀ i, Submodule (R i) (M i)) : Submodule (∀ i, R i) (∀ i, M i) where
  carrier := { x | ∀ i, x i ∈ P i }
  add_mem' hx hy i := (P i).add_mem (hx i) (hy i)
  zero_mem' i := (P i).zero_mem
  smul_mem' r _ hx i := (P i).smul_mem (r i) (hx i)

private def projSubmodule [DecidableEq ι] (N : Submodule (∀ i, R i) (∀ i, M i)) (i : ι) :
    Submodule (R i) (M i) where
  carrier := { y | Pi.single i y ∈ N }
  add_mem' {y₁ y₂} h₁ h₂ := by
    change Pi.single i (y₁ + y₂) ∈ N
    rw [Pi.single_add]
    exact N.add_mem h₁ h₂
  zero_mem' := by
    change Pi.single i 0 ∈ N
    rw [Pi.single_zero]
    exact N.zero_mem
  smul_mem' c y hy := by
    change Pi.single i (c • y) ∈ N
    have hmul : Pi.single i (c • y) = Pi.single (M := R) i c • Pi.single i y := by
      ext j
      rcases eq_or_ne j i with rfl | hne <;> simp [*]
    rw [hmul]
    exact N.smul_mem (Pi.single i c) hy

private noncomputable def piSubmoduleOrderIso [Finite ι] :
    (∀ i, Submodule (R i) (M i)) ≃o Submodule (∀ i, R i) (∀ i, M i) := by
  classical
  have := Fintype.ofFinite ι
  refine
    { toFun := piSubmodule
      invFun := projSubmodule
      left_inv := fun P ↦ ?_
      right_inv := fun N ↦ ?_
      map_rel_iff' := fun {P Q} ↦ ?_ }
  · ext i y
    refine ⟨fun hy ↦ by simpa using hy i, fun hy j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · simpa using hy
    · simp [hne]
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx i ↦ ?_⟩
    · have hsum : x = ∑ i : ι, Pi.single i (x i) := by
        ext j
        rw [Finset.sum_apply, Fintype.sum_eq_single j]
        · simp
        · intro i hne
          exact Pi.single_eq_of_ne' hne (x i)
      rw [hsum]
      exact N.sum_mem fun i _ ↦ hx i
    · change Pi.single i (x i) ∈ N
      have hsingle : Pi.single i (x i) = Pi.single (M := R) i (1 : R i) • x := by
        ext j
        rcases eq_or_ne j i with rfl | hne <;> simp [*]
      rw [hsingle]
      exact N.smul_mem _ hx
  · refine ⟨fun h i y hy ↦ ?_, fun h x hx i ↦ h i (hx i)⟩
    have hmem : Pi.single i y ∈ piSubmodule P := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa using hy
      · simp [hne]
    simpa using h hmem i

/-- Over a finite product semiring `∀ i, R i` acting componentwise on `∀ i, M i`, the product
module is a distributive module whenever each factor `M i` is a distributive `(R i)`-module. -/
instance Pi.instIsDistributiveModule [Finite ι] [∀ i, IsDistributiveModule (R i) (M i)] :
    IsDistributiveModule (∀ i, R i) (∀ i, M i) where
  forall_isDistributive N M₁ M₂ := by
    let iso := piSubmoduleOrderIso (R := R) (M := M)
    apply iso.symm.injective
    rw [iso.symm.map_inf, iso.symm.map_sup, iso.symm.map_sup, iso.symm.map_inf, iso.symm.map_inf]
    ext i : 1
    exact IsDistributiveModule.sup_inf_right _ _ _

/-- Over a finite index type `ι`, `∀ i, M i` is a distributive `(∀ i, R i)`-module if and only if
each coordinate `M i` is a distributive `(R i)`-module. -/
theorem isDistributiveModule_pi_iff [Finite ι] :
    IsDistributiveModule (∀ i, R i) (∀ i, M i) ↔
      ∀ i, IsDistributiveModule (R i) (M i) := by
  refine ⟨fun _ i ↦ ⟨fun N M₁ M₂ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  classical
  let iso := piSubmoduleOrderIso (R := R) (M := M)
  let lift : Submodule (R i) (M i) → ∀ j, Submodule (R j) (M j) :=
    Function.update (fun j ↦ (⊥ : Submodule (R j) (M j))) i
  have h_eq := IsDistributiveModule.sup_inf_right (iso (lift M₁)) (iso (lift M₂)) (iso (lift N))
  have h_proj := congrArg (fun Q ↦ iso.symm Q i) h_eq
  rw [iso.symm.map_inf, iso.symm.map_sup, iso.symm.map_sup, iso.symm.map_inf, iso.symm.map_inf]
    at h_proj
  simpa [lift] using h_proj

end Pi

/-- If semirings `R` and `S` are distributive modules over themselves, then `R × S` is a
distributive module over itself. -/
instance Prod.instIsDistributiveModule {R S : Type*} [Semiring R] [Semiring S]
    [IsDistributiveModule R R] [IsDistributiveModule S S] :
    IsDistributiveModule (R × S) (R × S) where
  forall_isDistributive N M₁ M₂ := by
    let iso : Submodule (R × S) (R × S) ≃o Ideal R × Ideal S := Ideal.idealProdEquiv
    apply iso.injective
    rw [iso.map_inf, iso.map_sup, iso.map_sup, iso.map_inf, iso.map_inf]
    ext1
    · exact IsDistributiveModule.sup_inf_right _ _ _
    · exact IsDistributiveModule.sup_inf_right _ _ _

/-- A binary product semiring `R × S` is a distributive module over itself if and only if both `R`
and `S` are distributive modules over themselves. -/
theorem isDistributiveModule_prod_iff {R S : Type*} [Semiring R] [Semiring S] :
    IsDistributiveModule (R × S) (R × S) ↔
      IsDistributiveModule R R ∧ IsDistributiveModule S S := by
  let iso : Submodule (R × S) (R × S) ≃o Ideal R × Ideal S := Ideal.idealProdEquiv
  refine ⟨fun _ ↦ ⟨⟨fun N M₁ M₂ ↦ ?_⟩, ⟨fun N M₁ M₂ ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have h := congrArg (fun Q ↦ (iso Q).1)
      (IsDistributiveModule.sup_inf_right (iso.symm ⟨M₁, ⊥⟩) (iso.symm ⟨M₂, ⊥⟩) (iso.symm ⟨N, ⊥⟩))
    rw [iso.map_inf, iso.map_sup, iso.map_sup, iso.map_inf, iso.map_inf] at h
    simpa only [OrderIso.apply_symm_apply, Prod.fst_inf, Prod.fst_sup] using h
  · have h := congrArg (fun Q ↦ (iso Q).2)
      (IsDistributiveModule.sup_inf_right (iso.symm ⟨⊥, M₁⟩) (iso.symm ⟨⊥, M₂⟩) (iso.symm ⟨⊥, N⟩))
    rw [iso.map_inf, iso.map_sup, iso.map_sup, iso.map_inf, iso.map_inf] at h
    simpa only [OrderIso.apply_symm_apply, Prod.snd_inf, Prod.snd_sup] using h

end PiProd

/-! ### Local cyclicity and uniseriality of distributive modules -/

section LocalStructure

private lemma exists_span_singleton_eq_top_of_divisionRing {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [IsDistributiveModule K V] :
    ∃ v : V, Submodule.span K {v} = ⊤ := by
  by_contra! hnot
  have hex_ne : ∃ e₁ : V, e₁ ≠ 0 := by
    by_contra! hall
    refine hnot 0 (eq_top_iff.mpr fun x _ ↦ ?_)
    rw [hall x]
    exact Submodule.zero_mem _
  obtain ⟨e₁, he₁0⟩ := hex_ne
  have hex_not_mem : ∃ e₂ : V, e₂ ∉ Submodule.span K {e₁} := by
    by_contra! hall
    exact hnot e₁ (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨e₂, he₂⟩ := hex_not_mem
  let M₁ : Submodule K V := Submodule.span K {e₁}
  let M₂ : Submodule K V := Submodule.span K {e₂}
  let N : Submodule K V := Submodule.span K {e₁ + e₂}
  have hM₁N : M₁ ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hw₁, hwN⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwN
    by_cases hc0 : c = 0
    · rw [← hc, hc0, zero_smul]
      exact Submodule.zero_mem _
    · exfalso
      apply he₂
      have heq : c • e₂ = (c₁ - c) • e₁ := by
        rw [sub_smul, ← hc, smul_add, add_sub_cancel_left]
      have he₂_eq : e₂ = (c⁻¹ * (c₁ - c)) • e₁ := by
        rw [mul_smul, ← heq, inv_smul_smul₀ hc0]
      rw [he₂_eq]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hM₂N : M₂ ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hw₂, hwN⟩
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwN
    by_cases hc0 : c = 0
    · rw [← hc, hc0, zero_smul]
      exact Submodule.zero_mem _
    · exfalso
      have heq : c • e₁ = (c₂ - c) • e₂ := by
        rw [sub_smul, ← hc, smul_add, add_sub_cancel_right]
      by_cases hsub : c₂ - c = 0
      · rw [hsub, zero_smul] at heq
        exact he₁0 (by simpa [hc0] using congrArg (c⁻¹ • ·) heq)
      · apply he₂
        have he₂_eq : e₂ = ((c₂ - c)⁻¹ * c) • e₁ := by
          rw [mul_smul, heq, inv_smul_smul₀ hsub]
        rw [he₂_eq]
        exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hmem_lhs : e₁ + e₂ ∈ (M₁ ⊔ M₂) ⊓ N :=
    ⟨Submodule.add_mem_sup (Submodule.mem_span_singleton_self e₁)
      (Submodule.mem_span_singleton_self e₂), Submodule.mem_span_singleton_self (e₁ + e₂)⟩
  rw [IsDistributiveModule.sup_inf_right, hM₁N, hM₂N, bot_sup_eq, Submodule.mem_bot] at hmem_lhs
  apply he₂
  have he₂_neg : e₂ = (-1 : K) • e₁ := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_right hmem_lhs
  rw [he₂_neg]
  exact Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩

/-- Over a commutative local ring `A`, every finitely generated distributive `A`-module `M` is
cyclic (`∃ x : M, A ∙ x = ⊤`). -/
theorem IsDistributiveModule.exists_span_singleton_eq_top_of_isLocalRing {A M : Type*}
    [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [IsDistributiveModule A M] :
    ∃ x : M, Submodule.span A {x} = ⊤ := by
  let m := IsLocalRing.maximalIdeal A
  let k := A ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  let V := M ⧸ (m • (⊤ : Submodule A M))
  have hdist_k : IsDistributiveModule k V :=
    (Ideal.Quotient.isDistributiveModule_iff m).mp inferInstance
  obtain ⟨v, hv⟩ := exists_span_singleton_eq_top_of_divisionRing (K := k) (V := V)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨x, top_unique ?_⟩
  refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge fun y _ ↦ ?_
  have hy_mem : (Submodule.Quotient.mk y : V) ∈ Submodule.span k
      {(Submodule.Quotient.mk x : V)} := by
    rw [hv]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_mem
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [Module.Quotient.mk_smul_mk] at hc
  have hdiff : y - a • x ∈ m • (⊤ : Submodule A M) := by
    rw [← Submodule.Quotient.eq]
    exact hc.symm
  exact Submodule.mem_sup.mpr
    ⟨a • x, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, y - a • x, hdiff, add_sub_cancel _ _⟩

/-- Over a commutative local ring `A`, every finitely generated distributive `A`-module `M` is a
multiplication `A`-module. -/
theorem IsDistributiveModule.isMultiplicationModule_of_isLocalRing {A M : Type*} [CommRing A]
    [IsLocalRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [IsDistributiveModule A M] :
    IsMultiplicationModule A M :=
  IsMultiplicationModule.of_exists_span_singleton_eq_top
    IsDistributiveModule.exists_span_singleton_eq_top_of_isLocalRing

/-- Over a commutative local ring `A`, if `M` is a Noetherian distributive `A`-module, then
`A ⧸ Module.annihilator A M` is a principal ideal ring. -/
theorem IsDistributiveModule.isPrincipalIdealRing_quotient_annihilator_of_isLocalRing
    {A M : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M] [IsNoetherian A M]
    [IsDistributiveModule A M] :
    IsPrincipalIdealRing (A ⧸ Module.annihilator A M) := by
  let ann := Module.annihilator A M
  let B := A ⧸ ann
  rcases subsingleton_or_nontrivial M with hsub | hnontriv
  · have hann_top : ann = ⊤ :=
      (Ideal.eq_top_iff_one ann).mpr (Module.mem_annihilator.mpr fun m ↦ Subsingleton.elim _ _)
    have : Subsingleton B := Ideal.Quotient.subsingleton_iff.mpr hann_top
    exact ⟨fun I ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hann_ne : ann ≠ ⊤ := by
      intro htop
      obtain ⟨m, hm0⟩ := exists_ne (0 : M)
      apply hm0
      have h1 : (1 : A) ∈ ann := htop ▸ Submodule.mem_top
      simpa only [one_smul] using Module.mem_annihilator.mp h1 m
    have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hann_ne
    have : IsLocalRing B :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk ann) Ideal.Quotient.mk_surjective
    have : IsMultiplicationModule A M := IsDistributiveModule.isMultiplicationModule_of_isLocalRing
    obtain ⟨e⟩ :=
      IsMultiplicationModule.nonempty_quotientAnnihilator_linearEquiv_of_isLocalRing (A := A)
        (M := M)
    have hdist_A : IsDistributiveModule A B := LinearEquiv.isDistributiveModule e.symm
    have hdist_B : IsDistributiveModule B B :=
      (Ideal.Quotient.isDistributiveModule_iff ann).mp hdist_A
    have hnoeth_A : IsNoetherian A B := isNoetherian_of_linearEquiv e.symm
    have hnoeth_B : IsNoetherianRing B := isNoetherian_of_tower A hnoeth_A
    refine ⟨fun I ↦ ?_⟩
    obtain ⟨x, hx⟩ :=
      IsDistributiveModule.exists_span_singleton_eq_top_of_isLocalRing (A := B) (M := I)
    refine ⟨(x : B), ?_⟩
    have hmap := congrArg (Submodule.map I.subtype) hx
    rw [Submodule.map_span, Set.image_singleton, Submodule.coe_subtype, Submodule.map_top,
      Submodule.range_subtype] at hmap
    exact hmap.symm

private lemma exists_maximalIdeal_pow_eq_of_ne_bot {B : Type*} [CommRing B] [IsLocalRing B]
    [IsPrincipalIdealRing B] {J : Ideal B} (hJ : J ≠ ⊥) :
    ∃ k : ℕ, IsLocalRing.maximalIdeal B ^ k = J := by
  classical
  let m := IsLocalRing.maximalIdeal B
  let p : B := Submodule.IsPrincipal.generator m
  let a : B := Submodule.IsPrincipal.generator J
  have hm_span : Ideal.span {p} = m := Ideal.span_singleton_generator m
  have hJ_span : Ideal.span {a} = J := Ideal.span_singleton_generator J
  have ha0 : a ≠ 0 := by
    intro ha0
    rw [ha0, Ideal.span_singleton_zero] at hJ_span
    exact hJ hJ_span.symm
  have hiInf : ⨅ k : ℕ, m ^ k = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal B).ne_top
  have hex_not_mem : ∃ n : ℕ, a ∉ m ^ n := by
    by_contra! hall
    have ha_bot : a ∈ (⊥ : Ideal B) := by
      rw [← hiInf, Ideal.mem_iInf]
      exact hall
    exact ha0 ((Submodule.mem_bot B).mp ha_bot)
  have hn0 : Nat.find hex_not_mem ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex_not_mem
    rw [h0, pow_zero, Ideal.one_eq_top] at hspec
    exact hspec Submodule.mem_top
  obtain ⟨k, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have ha_mem : a ∈ m ^ k := by
    by_contra hnot
    have hk_lt : k < Nat.find hex_not_mem := by omega
    exact Nat.find_min hex_not_mem hk_lt hnot
  have ha_not_succ : a ∉ m ^ (k + 1) := by
    have hspec := Nat.find_spec hex_not_mem
    rwa [hn_eq] at hspec
  rw [← hm_span, Ideal.span_singleton_pow] at ha_mem ha_not_succ
  obtain ⟨u, ha_eq⟩ := Ideal.mem_span_singleton.mp ha_mem
  have hu_not_m : u ∉ m := by
    intro hum
    rw [← hm_span] at hum
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hum
    apply ha_not_succ
    rw [ha_eq, ← mul_assoc, ← pow_succ]
    exact Ideal.mem_span_singleton.mpr ⟨v, rfl⟩
  have hu_unit : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp hu_not_m
  refine ⟨k, ?_⟩
  change m ^ k = J
  rw [← hm_span, Ideal.span_singleton_pow, ← hJ_span, ha_eq,
    Ideal.span_singleton_mul_right_unit hu_unit]

/-- Over a commutative local ring `A`, every nonzero submodule `N ≠ ⊥` of a Noetherian distributive
`A`-module `M` has the form `(IsLocalRing.maximalIdeal A ^ k) • ⊤ = N` for a unique `k : ℕ`. -/
theorem IsDistributiveModule.existsUnique_maximalIdeal_pow_smul_top_eq_of_ne_bot {A M : Type*}
    [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M] [IsNoetherian A M]
    [IsDistributiveModule A M] {N : Submodule A M} (hN : N ≠ ⊥) :
    ∃! k : ℕ, (IsLocalRing.maximalIdeal A ^ k) • (⊤ : Submodule A M) = N := by
  let m := IsLocalRing.maximalIdeal A
  have huniq : ∀ j k : ℕ,
      (m ^ j) • (⊤ : Submodule A M) = N → (m ^ k) • (⊤ : Submodule A M) = N → j = k := by
    have hlt_false : ∀ {j k : ℕ}, j < k →
        (m ^ j) • (⊤ : Submodule A M) = N → (m ^ k) • (⊤ : Submodule A M) = N → False := by
      intro j k hjk hj hk
      have hpow : m ^ k ≤ m * m ^ j := by
        rw [← pow_succ']
        exact Ideal.pow_le_pow_right hjk
      have hle : N ≤ m • N := by
        calc
          N = (m ^ k) • (⊤ : Submodule A M) := hk.symm
          _ ≤ (m * m ^ j) • (⊤ : Submodule A M) := Submodule.smul_mono_left hpow
          _ = m • ((m ^ j) • (⊤ : Submodule A M)) := mul_smul m (m ^ j) ⊤
          _ = m • N := by rw [hj]
      exact hN (Submodule.eq_bot_of_le_smul_of_le_jacobson m N (IsNoetherian.noetherian N) hle
        (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge)
    intro j k hj hk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact False.elim (hlt_false hlt hj hk)
    · rfl
    · exact False.elim (hlt_false hgt hk hj)
  have hnontriv : Nontrivial M := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hN (Subsingleton.elim N ⊥)
  have hann_ne : Module.annihilator A M ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx0⟩ := exists_ne (0 : M)
    apply hx0
    have h1 : (1 : A) ∈ Module.annihilator A M := htop ▸ Submodule.mem_top
    simpa only [one_smul] using Module.mem_annihilator.mp h1 x
  have : Nontrivial (A ⧸ Module.annihilator A M) := Ideal.Quotient.nontrivial_iff.mpr hann_ne
  have : IsLocalRing (A ⧸ Module.annihilator A M) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Module.annihilator A M))
      Ideal.Quotient.mk_surjective
  have : IsPrincipalIdealRing (A ⧸ Module.annihilator A M) :=
    IsDistributiveModule.isPrincipalIdealRing_quotient_annihilator_of_isLocalRing (A := A) (M := M)
  have : IsMultiplicationModule A M := IsDistributiveModule.isMultiplicationModule_of_isLocalRing
  obtain ⟨e⟩ :=
    IsMultiplicationModule.nonempty_quotientAnnihilator_linearEquiv_of_isLocalRing (A := A) (M := M)
  let π : A →+* A ⧸ Module.annihilator A M := Ideal.Quotient.mk (Module.annihilator A M)
  have hm_map : m.map π = IsLocalRing.maximalIdeal (A ⧸ Module.annihilator A M) := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [(Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective)]
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro ⟨a', ha', heq⟩
      have hsub : a - a' ∈ Module.annihilator A M := Ideal.Quotient.eq.mp heq.symm
      have ha_m : a ∈ m := by
        simpa only [sub_add_cancel] using m.add_mem (IsLocalRing.le_maximalIdeal hann_ne hsub) ha'
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A ⧸ Module.annihilator A M)
      have h1_sub : 1 - a * c ∈ Module.annihilator A M := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change π (1 - a * c) = 0
        rw [map_sub, map_one, map_mul]
        change 1 - Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ c = 0
        rw [← hu, hc, Units.mul_inv, sub_self]
      have h1_m : (1 : A) ∈ m := by
        simpa only [sub_add_cancel] using m.add_mem (IsLocalRing.le_maximalIdeal hann_ne h1_sub)
          (m.mul_mem_right c ha_m)
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one m).mpr h1_m)
    · refine ⟨a, ?_, rfl⟩
      by_contra ha_not
      have hu : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp ha_not
      exact (IsLocalRing.mem_maximalIdeal _).mp hb (hu.map π)
  let iso := ringHomSubmoduleOrderIso (M := A ⧸ Module.annihilator A M) (f := π)
    Ideal.Quotient.mk_surjective (algebraMap_smul (A ⧸ Module.annihilator A M))
  let J : Ideal (A ⧸ Module.annihilator A M) := iso.symm (N.map e.symm.toLinearMap)
  have hJ_ne : J ≠ ⊥ := by
    intro hJ0
    apply hN
    have hmap0 : iso J = iso ⊥ := congrArg iso hJ0
    rw [iso.apply_symm_apply, map_bot] at hmap0
    exact Submodule.map_eq_bot_iff.mp hmap0
  obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_eq_of_ne_bot hJ_ne
  have hk_eq : (m ^ k) • (⊤ : Submodule A M) = N := by
    have hmap_pow : ((m ^ k).map π : Ideal (A ⧸ Module.annihilator A M)) = J := by
      rw [Ideal.map_pow, hm_map, hk]
    have hcoe : (iso ((m ^ k).map π) : Submodule A (A ⧸ Module.annihilator A M)) =
        (m ^ k) • (⊤ : Submodule A (A ⧸ Module.annihilator A M)) := by
      ext b
      change b ∈ (m ^ k).map π ↔ b ∈ (m ^ k) • (⊤ : Submodule A (A ⧸ Module.annihilator A M))
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · obtain ⟨a, ha, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hb
        have h1 : π a = a • (1 : A ⧸ Module.annihilator A M) := by
          rw [Algebra.smul_def, mul_one]
          rfl
        rw [h1]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      · refine Submodule.smul_induction_on hb (fun a ha x _ ↦ ?_) fun _ _ ↦ add_mem
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_right x _ (Ideal.mem_map_of_mem π ha)
    have hN_B : (m ^ k) • (⊤ : Submodule A (A ⧸ Module.annihilator A M)) =
        N.map e.symm.toLinearMap := by
      rw [← hcoe, hmap_pow, iso.apply_symm_apply]
    have hN_M := congrArg (Submodule.map e.toLinearMap) hN_B
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, ← Submodule.map_comp,
      e.comp_symm, Submodule.map_id] at hN_M
    exact hN_M
  exact ⟨k, hk_eq, fun j hj ↦ huniq j k hj hk_eq⟩

end LocalStructure

/-! ### Barnard's unique maximal-ideal product theorem -/

section BarnardTheorem

/-- An ideal `I` of a commutative semiring `R` is a **maximal-ideal product** if `I` is the product
`(S.map Subtype.val).prod` of some finite multiset `S` of maximal ideals of `R` (with the empty
product equal to `1 = ⊤`). -/
def Ideal.IsMaximalIdealProduct {R : Type*} [CommSemiring R] (I : Ideal R) : Prop :=
  ∃ S : Multiset { m : Ideal R // m.IsMaximal }, I = (S.map Subtype.val).prod

/-- Definitional characterization of `Ideal.IsMaximalIdealProduct`. -/
theorem Ideal.isMaximalIdealProduct_def {R : Type*} [CommSemiring R] (I : Ideal R) :
    Ideal.IsMaximalIdealProduct I ↔
      ∃ S : Multiset { m : Ideal R // m.IsMaximal }, I = (S.map Subtype.val).prod :=
  Iff.rfl

/-- Equivalence unfolding `Ideal.IsMaximalIdealProduct I` to a finite multiset product of maximal
ideals. -/
theorem Ideal.isMaximalIdealProduct_iff {R : Type*} [CommSemiring R] {I : Ideal R} :
    Ideal.IsMaximalIdealProduct I ↔
      ∃ S : Multiset { m : Ideal R // m.IsMaximal }, I = (S.map Subtype.val).prod :=
  Iff.rfl

/-- The unit ideal `⊤` is a maximal-ideal product (witnessed by the empty multiset). -/
@[simp, grind .]
theorem Ideal.isMaximalIdealProduct_top {R : Type*} [CommSemiring R] :
    Ideal.IsMaximalIdealProduct (⊤ : Ideal R) :=
  ⟨0, Ideal.one_eq_top.symm⟩

/-- Every maximal ideal of a commutative semiring `R` is a maximal-ideal product. -/
theorem Ideal.IsMaximal.isMaximalIdealProduct {R : Type*} [CommSemiring R] {m : Ideal R}
    (hm : m.IsMaximal) : Ideal.IsMaximalIdealProduct m :=
  ⟨{⟨m, hm⟩}, by simp⟩

/-- Products of maximal-ideal products are maximal-ideal products. -/
theorem Ideal.IsMaximalIdealProduct.mul {R : Type*} [CommSemiring R] {I J : Ideal R}
    (hI : Ideal.IsMaximalIdealProduct I) (hJ : Ideal.IsMaximalIdealProduct J) :
    Ideal.IsMaximalIdealProduct (I * J) := by
  obtain ⟨S₁, rfl⟩ := hI
  obtain ⟨S₂, rfl⟩ := hJ
  exact ⟨S₁ + S₂, by rw [Multiset.map_add, Multiset.prod_add]⟩

private lemma isNoetherian_localizedModule {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (U : Submonoid R) [IsLocalization U S] (f : M →ₗ[R] N)
    [IsLocalizedModule U f] [IsNoetherian R M] :
    IsNoetherian S N := by
  rw [isNoetherian_iff]
  let gi := Submodule.localized'gi S U f
  let u : Submodule S N → Submodule R M := fun Q' ↦ (Q'.restrictScalars R).comap f
  let emb : Submodule S N ↪o Submodule R M :=
    OrderEmbedding.ofMapLEIff u fun A B ↦
      ⟨fun h ↦ by
        have hl := gi.gc.monotone_l h
        rwa [gi.l_u_eq A, gi.l_u_eq B] at hl,
      fun h ↦ gi.gc.monotone_u h⟩
  exact emb.wellFoundedGT

private lemma localized'_ideal_eq_map {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (U : Submonoid R) [IsLocalization U S] (I : Ideal R) :
    I.localized' S U (Algebra.linearMap R S) = Ideal.map (algebraMap R S) I :=
  Submodule.localized'_eq_span S U (Algebra.linearMap R S) I

private lemma map_atPrime_of_isMaximal_ne {R : Type*} [CommRing R] {m n : Ideal R}
    [hm : m.IsMaximal] [hn : n.IsMaximal] (hne : n ≠ m) :
    Ideal.map (algebraMap R (Localization.AtPrime m)) n = ⊤ := by
  have hnot_le : ¬ n ≤ m := fun hle ↦ hne (hn.eq_of_le hm.ne_top hle)
  obtain ⟨u, hun, hum⟩ := Set.not_subset.mp hnot_le
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hun)
    (IsLocalization.map_units (Localization.AtPrime m) (⟨u, hum⟩ : m.primeCompl))

private lemma localized_multiset_maximal_prod_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (S : Multiset { p : Ideal R // p.IsMaximal })
    (m : Ideal R) [hm : m.IsMaximal] :
    (((S.map Subtype.val).prod • (⊤ : Submodule R M)).localized m.primeCompl) =
      (IsLocalRing.maximalIdeal (Localization.AtPrime m) ^
          (by classical exact Multiset.count ⟨m, hm⟩ S)) •
        (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) := by
  classical
  change ((S.map Subtype.val).prod • (⊤ : Submodule R M)).localized' (Localization.AtPrime m)
      m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl M) = _
  rw [Submodule.localized'_smul, Submodule.localized'_top, localized'_ideal_eq_map]
  congr 1
  induction S using Multiset.induction_on with
  | empty =>
    simp [Ideal.one_eq_top, Ideal.map_top]
  | @cons n S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Ideal.map_mul, ih]
    rcases eq_or_ne n ⟨m, hm⟩ with rfl | hne
    · rw [Multiset.count_cons_self, pow_succ', Localization.AtPrime.map_eq_maximalIdeal]
    · have hval_ne : n.val ≠ m := fun h ↦ hne (Subtype.ext h)
      have := n.property
      rw [Multiset.count_cons_of_ne hne.symm, map_atPrime_of_isMaximal_ne hval_ne,
        ← Ideal.one_eq_top, one_mul]

private lemma isNoetherianRing_quotient_annihilator {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] [IsNoetherian R Q] :
    IsNoetherianRing (R ⧸ Module.annihilator R Q) := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R Q)
  let φ : R →ₗ[R] s → Q := LinearMap.pi fun x : s ↦ LinearMap.toSpanSingleton R Q (x : Q)
  have hker : LinearMap.ker φ = Module.annihilator R Q := by
    ext r
    simp only [LinearMap.mem_ker, funext_iff, LinearMap.pi_apply,
      LinearMap.toSpanSingleton_apply, Pi.zero_apply, Subtype.forall, Module.mem_annihilator, φ]
    refine ⟨fun hr q ↦ ?_, fun hr x _ ↦ hr x⟩
    have hq : q ∈ Submodule.span R (s : Set Q) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ hr x hx) (smul_zero r)
      (fun x y _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [smul_comm r c x, hx, smul_zero]) hq
  let e : (R ⧸ Module.annihilator R Q) ≃ₗ[R] LinearMap.range φ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans φ.quotKerEquivRange
  have hnoeth_R : IsNoetherian R (R ⧸ Module.annihilator R Q) :=
    isNoetherian_of_linearEquiv e.symm
  exact isNoetherian_of_tower R hnoeth_R

private lemma comap_map_quotient_mk_of_le {R : Type*} [CommRing R] {I m : Ideal R} (hIm : I ≤ m) :
    (m.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = m := by
  rw [Ideal.comap_map_of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    Ideal.mk_ker]
  exact sup_eq_left.mpr hIm

private lemma isMaximal_map_quotient_mk_of_le {R : Type*} [CommRing R] {I m : Ideal R}
    [hm : m.IsMaximal] (hIm : I ≤ m) :
    (m.map (Ideal.Quotient.mk I)).IsMaximal := by
  let π := Ideal.Quotient.mk I
  have hcomap : (m.map π).comap π = m := comap_map_quotient_mk_of_le hIm
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ hm.ne_top ?_, fun J x hle hxm hxJ ↦ ?_⟩
  · rw [← hcomap, Ideal.eq_top_iff_one]
    exact h1
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr_not_m : r ∉ m := hcomap ▸ hxm
    have htop_R : m ⊔ Ideal.span {r} = ⊤ := by
      by_contra hne_top
      have heq_m : m = m ⊔ Ideal.span {r} := hm.eq_of_le hne_top le_sup_left
      exact hr_not_m (heq_m.symm ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self r))
    have hJ_top : J.comap π = ⊤ := top_unique (htop_R ▸ sup_le
      (hcomap ▸ Ideal.comap_mono hle) ((Ideal.span_singleton_le_iff_mem _).mpr hxJ))
    have h1 : (1 : R) ∈ J.comap π := hJ_top ▸ Submodule.mem_top
    simpa only [Ideal.mem_comap, map_one] using h1

private lemma eq_of_isPrime_le_isMaximal_quotient_annihilator {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {N : Submodule R M}
    {q mbar : Ideal (R ⧸ Module.annihilator R (M ⧸ N))} [hq : q.IsPrime]
    (hle : q ≤ mbar) {m : Ideal R} [hm : m.IsMaximal]
    (hm_eq : mbar.comap (Ideal.Quotient.mk (Module.annihilator R (M ⧸ N))) = m) {k : ℕ}
    (hk : (IsLocalRing.maximalIdeal (Localization.AtPrime m) ^ k) •
        (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) =
      N.localized m.primeCompl) :
    q = mbar := by
  classical
  let ann := Module.annihilator R (M ⧸ N)
  let π : R →+* R ⧸ ann := Ideal.Quotient.mk ann
  obtain ⟨sM, hsM⟩ := (inferInstance : Module.Finite R M)
  refine le_antisymm hle fun xbar hxbar ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  have hxm : x ∈ m := by
    rw [← hm_eq]
    exact hxbar
  have hxk_loc : ∀ w : sM, ∃ v : m.primeCompl, (v : R) • (x ^ k • (w : M)) ∈ N := by
    intro w
    let Rₘ := Localization.AtPrime m
    let fₘ := LocalizedModule.mkLinearMap m.primeCompl M
    have hxk_max : algebraMap R Rₘ (x ^ k) ∈ IsLocalRing.maximalIdeal Rₘ ^ k := by
      rw [map_pow, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hxm) k
    have hf_smul : fₘ (x ^ k • (w : M)) = algebraMap R Rₘ (x ^ k) • fₘ (w : M) := by
      rw [map_smul, algebraMap_smul]
    have hmem_loc : fₘ (x ^ k • (w : M)) ∈ N.localized m.primeCompl := by
      rw [← hk, hf_smul]
      exact Submodule.smul_mem_smul hxk_max Submodule.mem_top
    obtain ⟨n₀, hn₀, t, hnt⟩ := hmem_loc
    rw [← IsLocalizedModule.mk'_one m.primeCompl fₘ (x ^ k • (w : M)),
      IsLocalizedModule.mk'_eq_mk'_iff] at hnt
    obtain ⟨u, hu⟩ := hnt
    refine ⟨u * t, ?_⟩
    have heq : ((u * t : m.primeCompl) : R) • (x ^ k • (w : M)) = (u : R) • n₀ := by
      rw [Submonoid.coe_mul, mul_smul]
      simpa only [Submonoid.smul_def, one_smul] using hu
    exact heq ▸ N.smul_mem (u : R) hn₀
  choose v hv using hxk_loc
  let v_prod : m.primeCompl := ∏ w ∈ sM.attach, v w
  have hv_ann : (v_prod : R) * x ^ k ∈ ann := by
    rw [Module.mem_annihilator]
    intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N y
    change Submodule.Quotient.mk (((v_prod : R) * x ^ k) • w) = (0 : M ⧸ N)
    rw [Submodule.Quotient.mk_eq_zero]
    have hw_span : w ∈ Submodule.span R (sM : Set M) := hsM.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [smul_add]; exact N.add_mem h₁ h₂)
      (fun c z _ hz ↦ by rw [smul_comm]; exact N.smul_mem c hz) hw_span
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem v (Finset.mem_attach sM ⟨z, hz⟩)
    have hval : (v_prod : R) * x ^ k = (d : R) * ((v ⟨z, hz⟩ : R) * x ^ k) := by
      have hd_val : (v_prod : R) = (v ⟨z, hz⟩ : R) * (d : R) := congrArg Subtype.val hd
      rw [hd_val, mul_comm (v ⟨z, hz⟩ : R) (d : R), mul_assoc]
    rw [hval, mul_smul, mul_smul]
    exact N.smul_mem (d : R) (hv ⟨z, hz⟩)
  have hprod_q : π (v_prod : R) * (π x) ^ k ∈ q := by
    have h0 : π (v_prod : R) * (π x) ^ k = 0 := by
      rw [← map_pow, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hv_ann
    exact h0 ▸ q.zero_mem
  have hv_not_q : π (v_prod : R) ∉ q := fun hvq ↦ by
    have hmem_comap : (v_prod : R) ∈ mbar.comap π := hle hvq
    rw [hm_eq] at hmem_comap
    exact v_prod.property hmem_comap
  have hpow_q : (π x) ^ k ∈ q := (hq.mem_or_mem hprod_q).resolve_left hv_not_q
  rcases eq_or_ne k 0 with rfl | _
  · rw [pow_zero] at hpow_q
    exact False.elim (hq.ne_top ((Ideal.eq_top_iff_one q).mpr hpow_q))
  · exact hq.mem_of_pow_mem k hpow_q

/-- **Barnard's unique maximal-ideal product theorem (multiset form)**: over a commutative ring `R`,
if `M` is a Noetherian distributive `R`-module and `N` is a submodule of `M` that is locally nonzero
at every maximal ideal `m` of `R` (`N.localized m.primeCompl ≠ ⊥`), then there exists a unique
finite multiset `S` of maximal ideals of `R` such that `(S.map Subtype.val).prod • ⊤ = N`. -/
theorem IsDistributiveModule.existsUnique_multiset_maximal_prod_smul_top_eq {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsDistributiveModule R M]
    {N : Submodule R M} (hN : ∀ (m : Ideal R) [m.IsMaximal], N.localized m.primeCompl ≠ ⊥) :
    ∃! S : Multiset { m : Ideal R // m.IsMaximal },
      (S.map Subtype.val).prod • (⊤ : Submodule R M) = N := by
  classical
  have hlocal_ex : ∀ (m : Ideal R) [m.IsMaximal],
      ∃! k : ℕ,
        (IsLocalRing.maximalIdeal (Localization.AtPrime m) ^ k) •
            (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) =
          N.localized m.primeCompl := by
    intro m hm
    have : IsNoetherian (Localization.AtPrime m) (LocalizedModule m.primeCompl M) :=
      isNoetherian_localizedModule m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl M)
    exact IsDistributiveModule.existsUnique_maximalIdeal_pow_smul_top_eq_of_ne_bot (hN m)
  let k : { m : Ideal R // m.IsMaximal } → ℕ := fun m ↦ (@hlocal_ex m.val m.property).choose
  have hk_spec : ∀ (m : Ideal R) [hm : m.IsMaximal],
      (IsLocalRing.maximalIdeal (Localization.AtPrime m) ^ k ⟨m, hm⟩) •
          (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) =
        N.localized m.primeCompl := fun m hm ↦ (@hlocal_ex m hm).choose_spec.1
  have hk_uniq : ∀ (m : Ideal R) [hm : m.IsMaximal] (j : ℕ),
      (IsLocalRing.maximalIdeal (Localization.AtPrime m) ^ j) •
          (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) =
        N.localized m.primeCompl → j = k ⟨m, hm⟩ :=
    fun m hm j hj ↦ (@hlocal_ex m hm).choose_spec.2 j hj
  let ann := Module.annihilator R (M ⧸ N)
  let S_ring := R ⧸ ann
  let π : R →+* S_ring := Ideal.Quotient.mk ann
  have : IsNoetherianRing S_ring := isNoetherianRing_quotient_annihilator
  have hann_le_of_ne_zero : ∀ m : { m : Ideal R // m.IsMaximal }, k m ≠ 0 → ann ≤ m.val := by
    intro m hkm
    by_contra hnot_le
    obtain ⟨a, ha_ann, ha_not_m⟩ := Set.not_subset.mp hnot_le
    have ha_mem_N : ∀ w : M, a • w ∈ N := fun w ↦ by
      rw [← Submodule.Quotient.mk_eq_zero N]
      change a • (Submodule.Quotient.mk w : M ⧸ N) = 0
      exact Module.mem_annihilator.mp ha_ann (Submodule.Quotient.mk w)
    have := m.property
    have hloc_top : N.localized m.val.primeCompl = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨w, s⟩, rfl⟩ :=
        IsLocalizedModule.mk'_surjective m.val.primeCompl
          (LocalizedModule.mkLinearMap m.val.primeCompl M) z
      refine ⟨a • w, ha_mem_N w, (⟨a, ha_not_m⟩ : m.val.primeCompl) * s, ?_⟩
      exact IsLocalizedModule.mk'_cancel_left _ _ (⟨a, ha_not_m⟩ : m.val.primeCompl) s
    exact hkm (hk_uniq m.val 0 (by simp [hloc_top])).symm
  have hsupp_fin : { m : { m : Ideal R // m.IsMaximal } | k m ≠ 0 }.Finite := by
    refine Set.Finite.of_injOn (f := fun m ↦ m.val.map π) ?_ ?_
      (minimalPrimes.finite_of_isNoetherianRing S_ring)
    · intro m hkm
      have := m.property
      have hann_le : ann ≤ m.val := hann_le_of_ne_zero m hkm
      have hmax_map : (m.val.map π).IsMaximal := isMaximal_map_quotient_mk_of_le hann_le
      rw [minimalPrimes_eq_minimals]
      refine ⟨hmax_map.isPrime, fun q hq hq_le ↦ ?_⟩
      exact (eq_of_isPrime_le_isMaximal_quotient_annihilator (hq := hq) hq_le
        (comap_map_quotient_mk_of_le hann_le) (hk_spec m.val)).ge
    · intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      apply Subtype.ext
      rw [← comap_map_quotient_mk_of_le (hann_le_of_ne_zero m₁ hm₁),
        ← comap_map_quotient_mk_of_le (hann_le_of_ne_zero m₂ hm₂), heq]
  let F : Finset { m : Ideal R // m.IsMaximal } := hsupp_fin.toFinset
  let S₀ : Multiset { m : Ideal R // m.IsMaximal } :=
    F.val.bind fun m ↦ Multiset.replicate (k m) m
  have hcount_S₀ : ∀ m : { m : Ideal R // m.IsMaximal }, Multiset.count m S₀ = k m := by
    intro m
    rw [Multiset.count_bind]
    have hmap_eq : (F.val.map fun x ↦ Multiset.count m (Multiset.replicate (k x) x)) =
        F.val.map fun x ↦ if x = m then k x else 0 := by
      congr 1
      ext x
      rw [Multiset.count_replicate]
    rw [hmap_eq]
    change (∑ x ∈ F, if x = m then k x else 0) = k m
    rw [Finset.sum_ite_eq' F m k]
    split_ifs with hmF
    · rfl
    · have hnot : ¬ k m ≠ 0 := fun hkm ↦ hmF (hsupp_fin.mem_toFinset.mpr hkm)
      exact (not_not.mp hnot).symm
  have hS₀_eq : (S₀.map Subtype.val).prod • (⊤ : Submodule R M) = N := by
    refine Submodule.eq_of_localization_maximal
      (fun m _ ↦ Localization.AtPrime m)
      (fun m _ ↦ LocalizedModule m.primeCompl M)
      (fun m _ ↦ LocalizedModule.mkLinearMap m.primeCompl M)
      fun m hm ↦ ?_
    change (((S₀.map Subtype.val).prod • (⊤ : Submodule R M)).localized m.primeCompl) =
      N.localized m.primeCompl
    rw [localized_multiset_maximal_prod_smul_top S₀ m]
    convert hk_spec m
    exact hcount_S₀ ⟨m, hm⟩
  refine ⟨S₀, hS₀_eq, fun S' hS' ↦ Multiset.ext.mpr fun m ↦ ?_⟩
  have := m.property
  have hloc_S' : (((S'.map Subtype.val).prod • (⊤ : Submodule R M)).localized m.val.primeCompl) =
      N.localized m.val.primeCompl := congrArg (Submodule.localized m.val.primeCompl) hS'
  rw [localized_multiset_maximal_prod_smul_top S' m.val] at hloc_S'
  have hcount_S' : Multiset.count m S' = k m := by
    refine hk_uniq m.val (Multiset.count m S') ?_
    convert hloc_S'
  rw [hcount_S', hcount_S₀ m]

/-- **Barnard's unique maximal-ideal product theorem (ideal form)**: over a commutative ring `R`, if
`M` is a Noetherian distributive `R`-module and `N` is a submodule of `M` that is locally nonzero at
every maximal ideal `m` of `R` (`N.localized m.primeCompl ≠ ⊥`), then there exists a unique ideal
`I` of `R` expressible as a finite product of maximal ideals (`I.IsMaximalIdealProduct`) such that
`N = I • ⊤`. -/
theorem IsDistributiveModule.existsUnique_isMaximalIdealProduct_smul_top_eq {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsDistributiveModule R M]
    {N : Submodule R M} (hN : ∀ (m : Ideal R) [m.IsMaximal], N.localized m.primeCompl ≠ ⊥) :
    ∃! I : Ideal R, Ideal.IsMaximalIdealProduct I ∧ N = I • (⊤ : Submodule R M) := by
  obtain ⟨S, hS, hS_uniq⟩ :=
    IsDistributiveModule.existsUnique_multiset_maximal_prod_smul_top_eq hN
  refine ⟨(S.map Subtype.val).prod, ⟨⟨S, rfl⟩, hS.symm⟩, ?_⟩
  rintro J ⟨⟨S', rfl⟩, hJ⟩
  rw [hS_uniq S' hJ.symm]

end BarnardTheorem

/-! ### Benchmarks and separation witnesses over `ℤ` -/

section Examples

/-- The ring of integers `ℤ` is a distributive module over itself. -/
theorem isDistributiveModule_int : IsDistributiveModule ℤ ℤ where
  forall_isDistributive N M₁ M₂ := by
    refine le_antisymm (fun x ⟨hx_sup, hxN⟩ ↦ ?_)
      (sup_le (inf_le_inf_right N le_sup_left) (inf_le_inf_right N le_sup_right))
    let a : ℤ := Submodule.IsPrincipal.generator M₁
    let b : ℤ := Submodule.IsPrincipal.generator M₂
    have hM₁ : Ideal.span {a} = M₁ := Ideal.span_singleton_generator M₁
    have hM₂ : Ideal.span {b} = M₂ := Ideal.span_singleton_generator M₂
    let d : ℤ := Int.gcd a b
    obtain ⟨a', ha'⟩ : d ∣ a := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ : d ∣ b := Int.gcd_dvd_right a b
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hx_sup
    obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton.mp (hM₁.symm ▸ hm₁)
    obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton.mp (hM₂.symm ▸ hm₂)
    have hd_dvd : d ∣ a * r₁ + b * r₂ :=
      dvd_add (dvd_mul_of_dvd_left ⟨a', ha'⟩ r₁) (dvd_mul_of_dvd_left ⟨b', hb'⟩ r₂)
    obtain ⟨q, hq⟩ := hd_dvd
    let x₀ : ℤ := a * r₁ + b * r₂
    let ga : ℤ := Int.gcdA a b
    let gb : ℤ := Int.gcdB a b
    let y₁ : ℤ := (a' * ga) * x₀
    let y₂ : ℤ := (b' * gb) * x₀
    have hy₁_M₁ : y₁ ∈ M₁ := by
      rw [← hM₁]
      refine Ideal.mem_span_singleton.mpr ⟨ga * q, ?_⟩
      change (a' * ga) * x₀ = a * (ga * q)
      rw [show x₀ = d * q from hq, ha']
      ring
    have hy₂_M₂ : y₂ ∈ M₂ := by
      rw [← hM₂]
      refine Ideal.mem_span_singleton.mpr ⟨gb * q, ?_⟩
      change (b' * gb) * x₀ = b * (gb * q)
      rw [show x₀ = d * q from hq, hb']
      ring
    have hy₁_N : y₁ ∈ N := N.smul_mem (a' * ga) hxN
    have hy₂_N : y₂ ∈ N := N.smul_mem (b' * gb) hxN
    refine Submodule.mem_sup.mpr ⟨y₁, ⟨hy₁_M₁, hy₁_N⟩, y₂, ⟨hy₂_M₂, hy₂_N⟩, ?_⟩
    change (a' * ga) * x₀ + (b' * gb) * x₀ = x₀
    have hbez : d = a * ga + b * gb := Int.gcd_eq_gcd_ab a b
    calc
      (a' * ga) * x₀ + (b' * gb) * x₀
          = (d * a' * ga + d * b' * gb) * q := by
            rw [show x₀ = d * q from hq]
            ring
      _ = (a * ga + b * gb) * q := by rw [← ha', ← hb']
      _ = d * q := by rw [← hbez]
      _ = x₀ := hq.symm

/-- Joint non-vacuity witness for Barnard's theorem: the nonzero ideal `(6) ≤ ℤ` is locally nonzero
at every maximal ideal of the Noetherian distributive module `ℤ` and admits a unique finite
multiset of maximal ideals of `ℤ` whose product scales `⊤` to `(6)`. -/
theorem existsUnique_multiset_maximal_prod_smul_top_eq_span_six_int :
    ∃! S : Multiset { m : Ideal ℤ // m.IsMaximal },
      (S.map Subtype.val).prod • (⊤ : Submodule ℤ ℤ) = Ideal.span {(6 : ℤ)} := by
  have : IsDistributiveModule ℤ ℤ := isDistributiveModule_int
  refine IsDistributiveModule.existsUnique_multiset_maximal_prod_smul_top_eq fun m hm ↦ ?_
  intro hbot
  have hmem : LocalizedModule.mk (6 : ℤ) (1 : m.primeCompl) ∈
      (Ideal.span {(6 : ℤ)}).localized m.primeCompl := by
    refine ⟨6, Ideal.mem_span_singleton_self 6, 1, ?_⟩
    rw [IsLocalizedModule.mk'_one, LocalizedModule.mkLinearMap_apply]
  rw [hbot, Submodule.mem_bot, ← LocalizedModule.zero_mk (1 : m.primeCompl),
    LocalizedModule.mk_eq] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hu6 : (u : ℤ) * 6 = 0 := by
    simpa only [Submonoid.smul_def, one_smul, smul_zero, smul_eq_mul] using hu
  have hu0 : (u : ℤ) = 0 := by omega
  exact u.property (hu0 ▸ m.zero_mem)

/-- The rank-2 free `ℤ`-module `ℤ × ℤ` is not a distributive `ℤ`-module: for `M₁ = ℤ ∙ (1, 0)`,
`M₂ = ℤ ∙ (0, 1)`, and `N = ℤ ∙ (1, 1)`, `(M₁ ⊔ M₂) ⊓ N = N` whereas `(M₁ ⊓ N) ⊔ (M₂ ⊓ N) = ⊥`. -/
theorem not_isDistributiveModule_int_prod_int :
    ¬ IsDistributiveModule ℤ (ℤ × ℤ) := by
  intro hdist
  let M₁ : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(1, 0)}
  let M₂ : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(0, 1)}
  let N : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(1, 1)}
  have hM₁N : M₁ ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₁, hxN⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxN
    have hb0 : b = 0 := by
      have h2 := congrArg Prod.snd (ha.trans hb.symm)
      simpa using h2.symm
    rw [← hb, hb0, zero_smul]
    exact Submodule.zero_mem _
  have hM₂N : M₂ ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₂, hxN⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx₂
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxN
    have hb0 : b = 0 := by
      have h1 := congrArg Prod.fst (ha.trans hb.symm)
      simpa using h1.symm
    rw [← hb, hb0, zero_smul]
    exact Submodule.zero_mem _
  have hmem : ((1 : ℤ), (1 : ℤ)) ∈ (M₁ ⊔ M₂) ⊓ N := by
    refine ⟨?_, Submodule.mem_span_singleton_self (1, 1)⟩
    have heq : ((1 : ℤ), (1 : ℤ)) = (1, 0) + (0, 1) := by ext <;> simp
    rw [heq]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self (1, 0))
      (Submodule.mem_span_singleton_self (0, 1))
  rw [IsDistributiveModule.sup_inf_right, hM₁N, hM₂N, bot_sup_eq, Submodule.mem_bot] at hmem
  have h10 : (1 : ℤ) = 0 := congrArg Prod.fst hmem
  exact one_ne_zero h10

/-- Over the Dedekind domain `ℤ`, `ℤ × ℤ` is a faithful Noetherian `ℤ`-module that is not
distributive. -/
theorem faithfulSMul_and_isNoetherian_and_not_isDistributiveModule_int_prod_int :
    FaithfulSMul ℤ (ℤ × ℤ) ∧
      IsNoetherian ℤ (ℤ × ℤ) ∧
      ¬ IsDistributiveModule ℤ (ℤ × ℤ) :=
  ⟨⟨fun {a b} hab ↦ by simpa using congrArg Prod.fst (hab (1, 0))⟩,
    inferInstance,
    not_isDistributiveModule_int_prod_int⟩

end Examples

end PaperLib
