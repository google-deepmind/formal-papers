module

public import PaperLib.RingTheory.Flat.PureInjective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.SimpleModule.Isotypic

import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Baer Multipliers, Closed Submodules, Extending Modules, and the Johnson–Wong Theorem

This module develops three pillars of homological and submodule-lattice module theory:

1. **Baer multipliers and Baer's criterion**: `Ideal.IsBaerMultiplier`, closure under `0`, `+`, `-`,
   subtraction, commuting scalars, and linear maps, uniqueness modulo `(0 :_M I)`
   (`Ideal.torsionOf`, `Submodule.torsionBySet`), `Ideal.IsBaerMultiplier.extension`, and Baer's
   multiplier criteria for `Module.Baer` and `Module.Injective`.
2. **Closed submodules, relative complements, Sandomierski's theorem, and extending (`CS`)
   modules**: `Submodule.IsClosedSubmodule`, closure of `⊥`, `⊤`, and `IsCompl` summands, Zorn
   relative complements and closed essential extensions, Sandomierski's reciprocity and
   **transitivity theorem**, and `Module.IsExtending` with closed-summand equivalence, `LinearEquiv`
   invariance, `[Module.Injective R M]` instance, and direct-summand inheritance.
3. **Quasi-injective modules and the Johnson–Wong theorem**: `Module.IsQuasiInjective`, monomorphism
   lifting, `LinearEquiv` and `IsCompl` permanence, left minimality of essential monomorphisms, the
   **Johnson–Wong theorem** (`Module.isQuasiInjective_iff_isFullyInvariant_range`),
   `IsQuasiInjective → IsExtending`, and `[Nontrivial]` separation witnesses over `ℤ`.

## Main declarations

- `Ideal.IsBaerMultiplier`, `Ideal.IsBaerMultiplier.extension`,
  `Ideal.exists_linearMap_comp_subtype_eq_iff_exists_isBaerMultiplier`,
  `Module.baer_iff_forall_isBaerMultiplier`, `Module.injective_iff_forall_isBaerMultiplier`.
- `Submodule.IsClosedSubmodule`, `Submodule.exists_le_isClosedSubmodule_and_isEssential`,
  `Submodule.exists_maximal_disjoint`, `Submodule.isClosedSubmodule_iff_exists_maximal_disjoint`,
  `Submodule.IsClosedSubmodule.trans`, `Module.IsExtending`,
  `Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl`,
  `Module.Injective.instIsExtending`, `Module.IsExtending.of_isCompl`.
- `Module.IsQuasiInjective`, `LinearEquiv.isQuasiInjective_iff`,
  `Module.IsQuasiInjective.of_isCompl`, `Module.isQuasiInjective_iff_isFullyInvariant_range`,
  `Module.IsQuasiInjective.instIsExtending`, `Module.isQuasiInjective_int_zmod_four`,
  `Module.not_injective_int_zmod_four`, `Submodule.not_isClosedSubmodule_two_smul_top_zmod_four`,
  `Module.not_isExtending_int_prod_zmod_two`, `Module.not_isQuasiInjective_int_prod_zmod_two`,
  `Module.isExtending_int_int`, `Module.not_isQuasiInjective_int_int`.

## References

* Mauricio Medina-Bárcenas, Hugo Rincón Mejía, *$\mathfrak{m}$-Baer and $\mathfrak{m}$-Rickart
  lattices*, arXiv:2204.11800 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Baer multipliers and Baer's ideal-extension criterion -/

section BaerMultiplierSemiring
namespace Ideal
variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- For a left ideal `I : Ideal R` and `α : I →ₗ[R] M`, `σ : M` is a **Baer multiplier** for `α`
if `α a = (a : R) • σ` for every `a : I`. -/
def IsBaerMultiplier (I : Ideal R) (α : I →ₗ[R] M) (σ : M) : Prop :=
  ∀ a : I, α a = (a : R) • σ

/-- Definitional expansion of `Ideal.IsBaerMultiplier`. -/
theorem isBaerMultiplier_def (I : Ideal R) (α : I →ₗ[R] M) (σ : M) :
    I.IsBaerMultiplier α σ = (∀ a : I, α a = (a : R) • σ) := rfl

/-- Characterization of `Ideal.IsBaerMultiplier` via elementwise scalar multiplication. -/
@[grind =]
theorem isBaerMultiplier_iff {I : Ideal R} {α : I →ₗ[R] M} {σ : M} :
    I.IsBaerMultiplier α σ ↔ ∀ a : I, α a = (a : R) • σ := Iff.rfl

/-- Zero in `M` is a Baer multiplier for `0 : I →ₗ[R] M`. -/
theorem isBaerMultiplier_zero (I : Ideal R) : I.IsBaerMultiplier (0 : I →ₗ[R] M) (0 : M) :=
  fun a ↦ (smul_zero (a : R)).symm

/-- Baer multipliers are closed under addition. -/
theorem IsBaerMultiplier.add {I : Ideal R} {α₁ α₂ : I →ₗ[R] M} {σ₁ σ₂ : M}
    (h₁ : I.IsBaerMultiplier α₁ σ₁) (h₂ : I.IsBaerMultiplier α₂ σ₂) :
    I.IsBaerMultiplier (α₁ + α₂) (σ₁ + σ₂) :=
  fun a ↦ by rw [LinearMap.add_apply, h₁ a, h₂ a, smul_add]

/-- Baer multipliers are closed under any scalar action on `M` commuting with `R`. -/
theorem IsBaerMultiplier.smul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    {I : Ideal R} {α : I →ₗ[R] M} {σ : M} (s : S) (hσ : I.IsBaerMultiplier α σ) :
    I.IsBaerMultiplier (s • α) (s • σ) := fun a ↦ by
  have := SMulCommClass.symm R S M
  rw [LinearMap.smul_apply, hσ a, smul_comm]

/-- Postcomposing `α` with `f : M →ₗ[R] N` maps a Baer multiplier `σ` to `f σ`. -/
theorem IsBaerMultiplier.comp_left {I : Ideal R} {α : I →ₗ[R] M} {σ : M}
    (f : M →ₗ[R] N) (hσ : I.IsBaerMultiplier α σ) : I.IsBaerMultiplier (f ∘ₗ α) (f σ) :=
  fun a ↦ by rw [LinearMap.comp_apply, hσ a, map_smul]

@[simp]
theorem isBaerMultiplier_comp_linearEquiv_iff {I : Ideal R} {α : I →ₗ[R] M} {σ : M}
    (e : M ≃ₗ[R] N) :
    I.IsBaerMultiplier (e.toLinearMap ∘ₗ α) (e σ) ↔ I.IsBaerMultiplier α σ :=
  ⟨fun h a ↦ e.injective ((h a).trans (map_smul e (a : R) σ).symm),
    IsBaerMultiplier.comp_left e.toLinearMap⟩

variable (R) in
/-- The canonical `R`-linear map `R →ₗ[R] M` (`r ↦ r • σ`) associated with a multiplier `σ : M`. -/
def IsBaerMultiplier.extension (σ : M) : R →ₗ[R] M := LinearMap.toSpanSingleton R M σ

variable (R) in
/-- Definitional expansion of `Ideal.IsBaerMultiplier.extension`. -/
theorem IsBaerMultiplier.extension_def (σ : M) :
    IsBaerMultiplier.extension R σ = LinearMap.toSpanSingleton R M σ := rfl

variable (R) in
@[simp, grind =]
theorem IsBaerMultiplier.extension_apply (σ : M) (r : R) :
    IsBaerMultiplier.extension R σ r = r • σ := rfl

/-- `IsBaerMultiplier.extension R σ` extends `α` along `I.subtype` whenever `σ` represents `α`. -/
theorem IsBaerMultiplier.extension_comp_subtype {I : Ideal R} {α : I →ₗ[R] M} {σ : M}
    (hσ : I.IsBaerMultiplier α σ) : IsBaerMultiplier.extension R σ ∘ₗ I.subtype = α :=
  LinearMap.ext fun a ↦ (hσ a).symm

/-- If `β : R →ₗ[R] M` satisfies `β ∘ₗ I.subtype = α`, then `β 1` is a Baer multiplier for `α`. -/
theorem isBaerMultiplier_apply_one_of_comp_subtype {I : Ideal R} {α : I →ₗ[R] M}
    {β : R →ₗ[R] M} (hβ : β ∘ₗ I.subtype = α) : I.IsBaerMultiplier α (β 1) := fun a ↦ by
  have ha : α a = β (a : R) := (LinearMap.congr_fun hβ a).symm
  rw [ha]
  conv_lhs => rw [show (a : R) = (a : R) • (1 : R) from (mul_one (a : R)).symm]
  exact β.map_smul (a : R) 1

/-- `α : I →ₗ[R] M` extends along `I.subtype` iff `α` admits a Baer multiplier `σ : M`. -/
theorem exists_linearMap_comp_subtype_eq_iff_exists_isBaerMultiplier
    (I : Ideal R) (α : I →ₗ[R] M) :
    (∃ β : R →ₗ[R] M, β ∘ₗ I.subtype = α) ↔ ∃ σ : M, I.IsBaerMultiplier α σ :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨β 1, isBaerMultiplier_apply_one_of_comp_subtype hβ⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨IsBaerMultiplier.extension R σ, hσ.extension_comp_subtype⟩⟩

end Ideal
end BaerMultiplierSemiring

section BaerMultiplierAddCommGroup
namespace Ideal
variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- Baer multipliers are closed under negation. -/
theorem IsBaerMultiplier.neg {I : Ideal R} {α : I →ₗ[R] M} {σ : M}
    (hσ : I.IsBaerMultiplier α σ) : I.IsBaerMultiplier (-α) (-σ) :=
  fun a ↦ by rw [LinearMap.neg_apply, hσ a, smul_neg]

/-- Baer multipliers are closed under subtraction. -/
theorem IsBaerMultiplier.sub {I : Ideal R} {α₁ α₂ : I →ₗ[R] M} {σ₁ σ₂ : M}
    (h₁ : I.IsBaerMultiplier α₁ σ₁) (h₂ : I.IsBaerMultiplier α₂ σ₂) :
    I.IsBaerMultiplier (α₁ - α₂) (σ₁ - σ₂) :=
  fun a ↦ by rw [LinearMap.sub_apply, h₁ a, h₂ a, smul_sub]

/-- Given `h₁ : I.IsBaerMultiplier α σ₁`, `σ₂` represents `α` iff
`I ≤ Ideal.torsionOf R M (σ₁ - σ₂)`. -/
theorem IsBaerMultiplier.iff_le_torsionOf_sub {I : Ideal R} {α : I →ₗ[R] M} {σ₁ σ₂ : M}
    (h₁ : I.IsBaerMultiplier α σ₁) :
    I.IsBaerMultiplier α σ₂ ↔ I ≤ Ideal.torsionOf R M (σ₁ - σ₂) := by
  refine ⟨fun h₂ a ha ↦ ?_, fun h a ↦ ?_⟩
  · change a • (σ₁ - σ₂) = 0
    rw [smul_sub, ← h₁ ⟨a, ha⟩, ← h₂ ⟨a, ha⟩, sub_self]
  · rw [h₁ a]; exact sub_eq_zero.mp (by rw [← smul_sub]; exact h a.property)

end Ideal
end BaerMultiplierAddCommGroup

section BaerMultiplierCommSemiring
namespace Ideal
variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]

/-- Uniqueness of Baer multipliers modulo `(0 :_M I) = Submodule.torsionBySet R M (I : Set R)`. -/
theorem IsBaerMultiplier.iff_sub_mem_torsionBySet {I : Ideal R} {α : I →ₗ[R] M} {σ₁ σ₂ : M}
    (h₁ : I.IsBaerMultiplier α σ₁) :
    I.IsBaerMultiplier α σ₂ ↔ σ₁ - σ₂ ∈ Submodule.torsionBySet R M (I : Set R) := by
  rw [h₁.iff_le_torsionOf_sub, Submodule.mem_torsionBySet_iff]
  exact ⟨fun h a ↦ h a.property, fun h a ha ↦ h ⟨a, ha⟩⟩

/-- When `Submodule.torsionBySet R M (I : Set R) = ⊥`, Baer multipliers on `I` are unique. -/
theorem IsBaerMultiplier.eq_of_torsionBySet_eq_bot {I : Ideal R} {α : I →ₗ[R] M} {σ₁ σ₂ : M}
    (h₁ : I.IsBaerMultiplier α σ₁) (h₂ : I.IsBaerMultiplier α σ₂)
    (htor : Submodule.torsionBySet R M (I : Set R) = ⊥) : σ₁ = σ₂ := by
  have hmem := h₁.iff_sub_mem_torsionBySet.mp h₂
  rw [htor, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem

end Ideal
end BaerMultiplierCommSemiring

section BaerMultiplierCriterion
universe u v
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- **Baer's multiplier criterion**: `Module.Baer R M` holds iff every `α : I →ₗ[R] M` from a left
ideal `I : Ideal R` admits a Baer multiplier `σ : M`. -/
theorem Module.baer_iff_forall_isBaerMultiplier :
    Module.Baer R M ↔
      ∀ (I : Ideal R) (α : I →ₗ[R] M), ∃ σ : M, Ideal.IsBaerMultiplier I α σ := by
  refine forall₂_congr fun I α ↦ ?_
  rw [← Ideal.exists_linearMap_comp_subtype_eq_iff_exists_isBaerMultiplier]
  exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β, LinearMap.ext fun a ↦ hβ a.val a.property⟩,
    fun ⟨β, hβ⟩ ↦ ⟨β, fun x hx ↦ LinearMap.congr_fun hβ ⟨x, hx⟩⟩⟩

/-- **Baer's multiplier criterion for injective modules**: under `[Small.{v} R]`, `M : Type v` is
injective iff every `α : I →ₗ[R] M` from `I : Ideal R` admits a Baer multiplier. -/
theorem Module.injective_iff_forall_isBaerMultiplier [Small.{v} R] :
    Module.Injective R M ↔
      ∀ (I : Ideal R) (α : I →ₗ[R] M), ∃ σ : M, Ideal.IsBaerMultiplier I α σ :=
  Module.Baer.iff_injective.symm.trans Module.baer_iff_forall_isBaerMultiplier

/-- Every direct summand of a Baer left `R`-module satisfies `Module.Baer`. -/
theorem Module.Baer.of_isCompl {D K : Submodule R M} (hM : Module.Baer R M) (hDK : IsCompl D K) :
    Module.Baer R D := by
  rw [Module.baer_iff_forall_isBaerMultiplier] at hM ⊢
  intro I α
  obtain ⟨σ, hσ⟩ := hM I (D.subtype ∘ₗ α)
  exact ⟨D.projectionOnto K hDK σ, fun a ↦ by
    simpa [Submodule.projectionOnto_apply_left hDK] using
      congrArg (D.projectionOnto K hDK) (hσ a)⟩

/-- Every direct summand of an injective left `R`-module is injective. -/
theorem Module.Injective.of_isCompl [Module.Injective R M] {D K : Submodule R M}
    (hDK : IsCompl D K) : Module.Injective R D :=
  Module.Injective.of_leftInverse ‹_› D.subtype (D.projectionOnto K hDK)
    (Submodule.projectionOnto_apply_left hDK)

/-- Positive non-vacuity witness: `(1 : ℤ)` is a Baer multiplier for `2ℤ ↪ ℤ`. -/
theorem Ideal.isBaerMultiplier_subtype_span_two_int :
    (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsBaerMultiplier
      (Ideal.span ({(2 : ℤ)} : Set ℤ)).subtype (1 : ℤ) :=
  fun a ↦ (mul_one (a : ℤ)).symm

private def halfSpanTwoInt : Ideal.span ({(2 : ℤ)} : Set ℤ) →ₗ[ℤ] ℤ where
  toFun x := (x : ℤ) / 2
  map_add' x y := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.property
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp y.property
    change ((x : ℤ) + (y : ℤ)) / 2 = (x : ℤ) / 2 + (y : ℤ) / 2
    rw [ha, hb]; omega
  map_smul' r x := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.property
    change (r * (x : ℤ)) / 2 = r * ((x : ℤ) / 2)
    rw [ha, mul_left_comm r 2 a, Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide)]

/-- Negative non-tautology witness: `2k ↦ k` on `2ℤ` admits no Baer multiplier in `ℤ`. -/
theorem Ideal.exists_not_isBaerMultiplier_span_two_int :
    ∃ α : Ideal.span ({(2 : ℤ)} : Set ℤ) →ₗ[ℤ] ℤ,
      ∀ σ : ℤ, ¬ (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsBaerMultiplier α σ :=
  ⟨halfSpanTwoInt, fun σ hσ ↦ by
    have h2 : (1 : ℤ) = 2 * σ := hσ ⟨2, Ideal.mem_span_singleton_self (2 : ℤ)⟩; omega⟩

end BaerMultiplierCriterion

/-! ### 2. Closed submodules, relative complements, Sandomierski's theorem, and extending modules -/

section ClosedSubmoduleSemiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A submodule `N` of `M` is **essentially closed** (or **closed**) in `M` if whenever `N ≤ L` and
`N.comap L.subtype` is essential in `L`, one has `N = L`. -/
def Submodule.IsClosedSubmodule (N : Submodule R M) : Prop :=
  ∀ L : Submodule R M, N ≤ L → TauCeti.IsEssential (N.comap L.subtype) → N = L

/-- Definitional expansion of `Submodule.IsClosedSubmodule`. -/
theorem Submodule.isClosedSubmodule_def (N : Submodule R M) :
    N.IsClosedSubmodule =
      (∀ L : Submodule R M, N ≤ L → TauCeti.IsEssential (N.comap L.subtype) → N = L) := rfl

/-- Characterization of `Submodule.IsClosedSubmodule`: `N` has no proper essential extension in
`M`. -/
@[grind =]
theorem Submodule.isClosedSubmodule_iff {N : Submodule R M} :
    N.IsClosedSubmodule ↔
      ∀ L : Submodule R M, N ≤ L → TauCeti.IsEssential (N.comap L.subtype) → N = L := Iff.rfl

@[simp]
theorem Submodule.isClosedSubmodule_bot : (⊥ : Submodule R M).IsClosedSubmodule := by
  intro L _ hess
  have hcomap : (⊥ : Submodule R M).comap L.subtype = ⊥ := by ext x; simp
  rw [hcomap, TauCeti.isEssential_bot_iff] at hess
  have htop : (⊤ : Submodule R L) = ⊥ := hess.elim ⊤ ⊥
  exact ((Submodule.eq_bot_iff L).mpr fun x hx ↦
    congrArg Subtype.val (show (⟨x, hx⟩ : L) = 0 from
      (Submodule.mem_bot R).mp (htop ▸ (Submodule.mem_top : (⟨x, hx⟩ : L) ∈ ⊤)))).symm

@[simp]
theorem Submodule.isClosedSubmodule_top : (⊤ : Submodule R M).IsClosedSubmodule :=
  fun _ hL _ ↦ top_unique hL ▸ rfl

/-- Transitivity of relative essentiality across submodules `K`, `N`, `L` of `M`. -/
theorem TauCeti.isEssential_comap_subtype_trans {K N L : Submodule R M}
    (hKN_ess : TauCeti.IsEssential (K.comap N.subtype))
    (hNL_ess : TauCeti.IsEssential (N.comap L.subtype)) :
    TauCeti.IsEssential (K.comap L.subtype) := by
  rw [TauCeti.isEssential_comap_subtype_iff] at hKN_ess hNL_ess ⊢
  intro x hxL hx0
  obtain ⟨r₁, hr₁N, hr₁0⟩ := hNL_ess x hxL hx0
  obtain ⟨r₂, hr₂K, hr₂0⟩ := hKN_ess (r₁ • x) hr₁N hr₁0
  exact ⟨r₂ * r₁, by rwa [mul_smul], by rwa [mul_smul]⟩

/-- For `K ≤ N`, `K` is essential in `M` iff `K` is essential in `N` and `N` is essential in `M`. -/
theorem TauCeti.isEssential_iff_comap_subtype_and_isEssential {K N : Submodule R M}
    (hKN : K ≤ N) :
    TauCeti.IsEssential K ↔
      TauCeti.IsEssential (K.comap N.subtype) ∧ TauCeti.IsEssential N := by
  refine ⟨fun hK ↦ ⟨hK.comap N.subtype, hK.mono hKN⟩, fun ⟨hKN_ess, hN_ess⟩ ↦ ?_⟩
  rw [TauCeti.isEssential_iff_forall_exists_smul] at hN_ess ⊢
  rw [TauCeti.isEssential_comap_subtype_iff] at hKN_ess
  intro x hx0
  obtain ⟨r₁, hr₁N, hr₁0⟩ := hN_ess x hx0
  obtain ⟨r₂, hr₂K, hr₂0⟩ := hKN_ess (r₁ • x) hr₁N hr₁0
  exact ⟨r₂ * r₁, by rwa [mul_smul], by rwa [mul_smul]⟩

/-- By Zorn's lemma, every submodule `N` of `M` admits a maximal essential extension inside `M`. -/
theorem Submodule.exists_maximal_isEssential_comap (N : Submodule R M) :
    ∃ E : Submodule R M,
      Maximal (fun E ↦ N ≤ E ∧ TauCeti.IsEssential (N.comap E.subtype)) E := by
  obtain ⟨E, -, hE⟩ := zorn_le_nonempty₀
    {E : Submodule R M | N ≤ E ∧ TauCeti.IsEssential (N.comap E.subtype)}
    (fun c hcS hc y hy ↦ ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy),
      TauCeti.isEssential_comap_subtype_sSup hc.directedOn fun P hP ↦ (hcS hP).2⟩,
      fun _ hz ↦ le_sSup hz⟩)
    N ⟨le_rfl, by rw [Submodule.comap_subtype_self]; exact TauCeti.isEssential_top⟩
  exact ⟨E, hE⟩

/-- Every maximal essential extension `E` of a submodule `N` inside `M` is closed in `M`. -/
theorem Submodule.IsClosedSubmodule.of_maximal_isEssential_comap {N E : Submodule R M}
    (hE : Maximal (fun E ↦ N ≤ E ∧ TauCeti.IsEssential (N.comap E.subtype)) E) :
    E.IsClosedSubmodule := fun L hEL hEL_ess ↦
  (hE.eq_of_le ⟨hE.prop.1.trans hEL,
    TauCeti.isEssential_comap_subtype_trans hE.prop.2 hEL_ess⟩ hEL : E = L)

/-- Every submodule `N` of `M` is essential in a closed submodule `E` of `M`. -/
theorem Submodule.exists_le_isClosedSubmodule_and_isEssential (N : Submodule R M) :
    ∃ E : Submodule R M,
      N ≤ E ∧ E.IsClosedSubmodule ∧ TauCeti.IsEssential (N.comap E.subtype) :=
  let ⟨E, hE⟩ := Submodule.exists_maximal_isEssential_comap N
  ⟨E, hE.prop.1, Submodule.IsClosedSubmodule.of_maximal_isEssential_comap hE, hE.prop.2⟩

/-- Every `K₀` disjoint from `N` extends to a relative complement maximal disjoint from `N`. -/
theorem Submodule.exists_le_maximal_disjoint {N K₀ : Submodule R M} (h₀ : Disjoint N K₀) :
    ∃ K : Submodule R M, K₀ ≤ K ∧ Maximal (Disjoint N) K := by
  obtain ⟨K, -, hK⟩ := zorn_le_nonempty₀ {K : Submodule R M | K₀ ≤ K ∧ Disjoint N K}
    (fun c hcS hc y hy ↦ ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy),
      hc.directedOn.disjoint_sSup_right.mpr fun _ hL ↦ (hcS hL).2⟩, fun _ hz ↦ le_sSup hz⟩)
    K₀ ⟨le_rfl, h₀⟩
  exact ⟨K, hK.prop.1, hK.prop.2, fun {L} hNL hKL ↦
    (hK.le_of_ge ⟨hK.prop.1.trans hKL, hNL⟩ hKL : L ≤ K)⟩

/-- Every submodule `N` of `M` admits a relative complement maximal disjoint from `N`. -/
theorem Submodule.exists_maximal_disjoint (N : Submodule R M) :
    ∃ K : Submodule R M, Maximal (Disjoint N) K :=
  (Submodule.exists_le_maximal_disjoint (N := N) disjoint_bot_right).imp fun _ h ↦ h.2

/-- Every relative complement `K` maximal among submodules disjoint from `N` is closed in `M`. -/
theorem Submodule.IsClosedSubmodule.of_maximal_disjoint {N K : Submodule R M}
    (hK : Maximal (Disjoint N) K) : K.IsClosedSubmodule := by
  intro L hKL hess
  have hN_bot : N.comap L.subtype = ⊥ :=
    TauCeti.isEssential_iff.mp hess _ ((Submodule.eq_bot_iff _).mpr fun ⟨x, _⟩ ⟨hxK, hxN⟩ ↦
      Subtype.ext (Submodule.disjoint_def.mp hK.prop x hxN hxK))
  exact hK.eq_of_le (Submodule.disjoint_def.mpr fun x hxN hxL ↦
    congrArg Subtype.val ((Submodule.mem_bot R).mp (hN_bot ▸ hxN : (⟨x, hxL⟩ : L) ∈ ⊥))) hKL

variable (R M) in
/-- A left `R`-module `M` is **extending** (or a **CS module**) if every submodule `N` of `M` is
essential in a direct summand `D` of `M`. -/
class Module.IsExtending : Prop where
  /-- Every submodule `N` of `M` is essential in some direct summand `D` of `M`. -/
  exists_isCompl_and_isEssential :
    ∀ N : Submodule R M, ∃ D K : Submodule R M,
      IsCompl D K ∧ N ≤ D ∧ TauCeti.IsEssential (N.comap D.subtype)

/-- Characterization of `Module.IsExtending` via essential containment in direct summands. -/
@[grind =]
theorem Module.isExtending_iff :
    Module.IsExtending R M ↔ ∀ N : Submodule R M, ∃ D K : Submodule R M,
      IsCompl D K ∧ N ≤ D ∧ TauCeti.IsEssential (N.comap D.subtype) :=
  ⟨fun h ↦ h.exists_isCompl_and_isEssential, fun h ↦ ⟨h⟩⟩

variable (R M) in
/-- Definitional expansion of `Module.IsExtending`. -/
theorem Module.isExtending_def :
    Module.IsExtending R M = (∀ N : Submodule R M, ∃ D K : Submodule R M,
      IsCompl D K ∧ N ≤ D ∧ TauCeti.IsEssential (N.comap D.subtype)) :=
  propext Module.isExtending_iff

/-- A module `M` is extending (`CS`) iff every closed submodule of `M` is a direct summand. -/
theorem Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl :
    Module.IsExtending R M ↔
      ∀ N : Submodule R M, N.IsClosedSubmodule → ∃ K : Submodule R M, IsCompl N K := by
  rw [Module.isExtending_iff]
  refine ⟨fun h N hN ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨D, K, hDK, hND, hess⟩ := h N; exact (hN D hND hess) ▸ ⟨K, hDK⟩
  · obtain ⟨D, hND, hD_closed, hess⟩ := Submodule.exists_le_isClosedSubmodule_and_isEssential N
    obtain ⟨K, hDK⟩ := h D hD_closed; exact ⟨D, K, hDK, hND, hess⟩

end ClosedSubmoduleSemiring

section ClosedSubmoduleEquiv
variable {R M M₂ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M₂] [Module R M₂]

private lemma comap_map_equiv_subtype {N L : Submodule R M} (e : M ≃ₗ[R] M₂) :
    (N.map e.toLinearMap).comap (L.map e.toLinearMap).subtype =
      (N.comap L.subtype).map (L.equivMapOfInjective e.toLinearMap e.injective).toLinearMap := by
  ext z
  obtain ⟨y, hy⟩ := z
  obtain ⟨x, hxL, hxy⟩ := hy
  refine ⟨fun ⟨x', hx'N, hxx'⟩ ↦ ?_,
    fun ⟨⟨x', _⟩, hx'N, hxx'⟩ ↦ ⟨x', hx'N, congrArg Subtype.val hxx'⟩⟩
  exact ⟨⟨x, hxL⟩, (e.injective (hxx'.trans hxy.symm)) ▸ hx'N, Subtype.ext hxy⟩

private lemma isClosedSubmodule_map_of_equiv {N : Submodule R M} (e : M ≃ₗ[R] M₂)
    (hN : N.IsClosedSubmodule) : (N.map e.toLinearMap).IsClosedSubmodule := by
  intro L₂ hNL₂ hess₂
  have hsymm : N ≤ L₂.map e.symm.toLinearMap :=
    fun x hx ↦ ⟨e x, hNL₂ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hN_eq : (N.map e.toLinearMap).map e.symm.toLinearMap = N := by ext x; simp
  have hcomap := comap_map_equiv_subtype e.symm (N := N.map e.toLinearMap) (L := L₂)
  rw [hN_eq] at hcomap
  have heq := hN (L₂.map e.symm.toLinearMap) hsymm (by
    rw [hcomap, TauCeti.isEssential_map_equiv_iff]; exact hess₂)
  have hmap := congrArg (Submodule.map e.toLinearMap) heq
  have hL₂ : (L₂.map e.symm.toLinearMap).map e.toLinearMap = L₂ := by ext y; simp
  rwa [hL₂] at hmap

@[simp]
theorem Submodule.isClosedSubmodule_map_equiv_iff {N : Submodule R M} (e : M ≃ₗ[R] M₂) :
    (N.map e.toLinearMap).IsClosedSubmodule ↔ N.IsClosedSubmodule :=
  ⟨fun h ↦ by
    have h' := isClosedSubmodule_map_of_equiv e.symm h
    have hN : (N.map e.toLinearMap).map e.symm.toLinearMap = N := by ext x; simp
    rwa [hN] at h',
   isClosedSubmodule_map_of_equiv e⟩

/-- Extending modules are preserved across `R`-linear equivalences. -/
theorem Module.IsExtending.of_linearEquiv [Module.IsExtending R M] (e : M ≃ₗ[R] M₂) :
    Module.IsExtending R M₂ := by
  rw [Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl]
  intro N₂ hN₂
  obtain ⟨K, hK⟩ := (Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl.mp ‹_›) _
    ((Submodule.isClosedSubmodule_map_equiv_iff e.symm).mpr hN₂)
  refine ⟨Submodule.orderIsoMapComap e K, ?_⟩
  have hmap := (Submodule.orderIsoMapComap e).isCompl_iff.mp hK
  have hN₂_eq : Submodule.orderIsoMapComap e (N₂.map e.symm.toLinearMap) = N₂ := by ext y; simp
  rwa [hN₂_eq] at hmap

/-- An `R`-linear equivalence preserves and reflects `Module.IsExtending`. -/
theorem LinearEquiv.isExtending_iff (e : M ≃ₗ[R] M₂) :
    Module.IsExtending R M ↔ Module.IsExtending R M₂ :=
  ⟨fun _ ↦ Module.IsExtending.of_linearEquiv e, fun _ ↦ Module.IsExtending.of_linearEquiv e.symm⟩

end ClosedSubmoduleEquiv

section SandomierskiAndExtendingRing
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Over a ring `R`, every direct summand `N` of `M` (`IsCompl N K`) is closed in `M`. -/
theorem Submodule.IsClosedSubmodule.of_isCompl {N K : Submodule R M} (hNK : IsCompl N K) :
    N.IsClosedSubmodule := by
  refine Submodule.IsClosedSubmodule.of_maximal_disjoint (N := K) ⟨hNK.symm.disjoint, ?_⟩
  intro L hKL hNL
  have hmod : (N ⊔ K) ⊓ L = N ⊔ K ⊓ L := sup_inf_assoc_of_le K hNL
  rw [hNK.sup_eq_top, top_inf_eq, hKL.eq_bot, sup_bot_eq] at hmod; exact hmod.le

/-- If `K` is a relative complement of `N` in `M` (`Maximal (Disjoint N) K`), then `N ⊔ K` is
essential in `M`. -/
theorem Submodule.isEssential_sup_of_maximal_disjoint {N K : Submodule R M}
    (hK : Maximal (Disjoint N) K) : TauCeti.IsEssential (N ⊔ K) := by
  rw [TauCeti.isEssential_iff]
  intro L hL
  have hdisj : Disjoint N (K ⊔ L) := Submodule.disjoint_def.mpr fun x hxN hxKL ↦ by
    obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hxKL
    have hl_mem : l ∈ (N ⊔ K) ⊓ L := ⟨by
      rw [show l = (k + l) - k by abel]
      exact sub_mem (Submodule.mem_sup_left hxN) (Submodule.mem_sup_right hk), hl⟩
    rw [hL, Submodule.mem_bot] at hl_mem; rw [hl_mem, add_zero] at hxN ⊢
    exact Submodule.disjoint_def.mp hK.prop k hxN hk
  have hKL_eq : K = K ⊔ L := hK.eq_of_le hdisj le_sup_left
  rwa [inf_eq_right.mpr (le_sup_right.trans (hKL_eq.symm.le.trans le_sup_right))] at hL

/-- **Sandomierski's reciprocity**: if `N` is closed in `M` and `K` is a relative complement of `N`
in `M`, then `N` is a relative complement of `K` in `M`. -/
theorem Submodule.IsClosedSubmodule.maximal_disjoint_of_maximal_disjoint {N K : Submodule R M}
    (hN : N.IsClosedSubmodule) (hK : Maximal (Disjoint N) K) : Maximal (Disjoint K) N := by
  refine ⟨hK.prop.symm, fun E hKE hNE ↦ ?_⟩
  suffices hess : TauCeti.IsEssential (N.comap E.subtype) from (hN E hNE hess).ge
  rw [TauCeti.isEssential_iff]
  intro L hL
  have hmap_inf : (N ⊔ K) ⊓ L.map E.subtype = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxNK, ⟨y, hyL, rfl⟩⟩
    obtain ⟨n, hnN, k, hkK, hnk⟩ := Submodule.mem_sup.mp hxNK
    have hk0 : k = 0 := Submodule.disjoint_def.mp hKE k hkK
      ((eq_sub_of_add_eq' hnk) ▸ sub_mem y.property (hNE hnN))
    rw [hk0, add_zero] at hnk
    have hy0 : y ∈ (N.comap E.subtype) ⊓ L := ⟨Submodule.mem_comap.mpr (hnk ▸ hnN), hyL⟩
    rw [hL, Submodule.mem_bot] at hy0; simp [hy0]
  have hmap_bot : L.map E.subtype = ⊥ :=
    TauCeti.isEssential_iff.mp (Submodule.isEssential_sup_of_maximal_disjoint hK) _ hmap_inf
  refine (Submodule.eq_bot_iff L).mpr fun y hyL ↦ E.injective_subtype ?_
  have hy0 : E.subtype y ∈ L.map E.subtype := Submodule.mem_map_of_mem hyL
  rwa [hmap_bot, Submodule.mem_bot] at hy0

/-- **Sandomierski's characterization of closed submodules**: `N` is closed in `M` iff `N` is a
relative complement of some submodule `K` of `M`. -/
theorem Submodule.isClosedSubmodule_iff_exists_maximal_disjoint {N : Submodule R M} :
    N.IsClosedSubmodule ↔ ∃ K : Submodule R M, Maximal (Disjoint K) N :=
  ⟨fun hN ↦ let ⟨K, hK⟩ := Submodule.exists_maximal_disjoint N
    ⟨K, hN.maximal_disjoint_of_maximal_disjoint hK⟩,
   fun ⟨_, hN⟩ ↦ Submodule.IsClosedSubmodule.of_maximal_disjoint hN⟩

/-- **Sandomierski's transitivity theorem**: if `K ≤ N` are submodules of `M` such that
`K.comap N.subtype` is closed in `N` and `N` is closed in `M`, then `K` is closed in `M`. -/
theorem Submodule.IsClosedSubmodule.trans {K N : Submodule R M} (hKN : K ≤ N)
    (hKN_closed : (K.comap N.subtype).IsClosedSubmodule) (hN_closed : N.IsClosedSubmodule) :
    K.IsClosedSubmodule := by
  intro L hKL hessKL
  obtain ⟨H, hH_max⟩ := Submodule.exists_maximal_disjoint N
  have hN_max : Maximal (Disjoint H) N := hN_closed.maximal_disjoint_of_maximal_disjoint hH_max
  have hLH_disj : Disjoint L H := by
    have hH_bot : H.comap L.subtype = ⊥ :=
      TauCeti.isEssential_iff.mp hessKL _ ((Submodule.eq_bot_iff _).mpr fun ⟨x, _⟩ ⟨hxK, hxH⟩ ↦
        Subtype.ext (Submodule.disjoint_def.mp hH_max.prop x (hKN hxK) hxH))
    exact Submodule.disjoint_def.mpr fun x hxL hxH ↦
      congrArg Subtype.val ((Submodule.mem_bot R).mp (hH_bot ▸ hxH : (⟨x, hxL⟩ : L) ∈ ⊥))
  set N' : Submodule R M := (L ⊔ H) ⊓ N
  have hKN' : K ≤ N' := le_inf (hKL.trans le_sup_left) hKN
  have hKN'_ess : TauCeti.IsEssential (K.comap N'.subtype) := by
    rw [TauCeti.isEssential_comap_subtype_iff]
    intro x ⟨hxLH, hxN⟩ hx0
    obtain ⟨l, hlL, h, hhH, rfl⟩ := Submodule.mem_sup.mp hxLH
    have hl0 : l ≠ 0 := fun hl ↦ hx0 (by
      rw [hl, zero_add] at hxN ⊢; exact Submodule.disjoint_def.mp hH_max.prop h hxN hhH)
    obtain ⟨r, hrK, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessKL l hlL hl0
    have hrh0 : r • h = 0 := by
      have heq : r • h = r • (l + h) - r • l := by rw [smul_add, add_sub_cancel_left]
      exact Submodule.disjoint_def.mp hH_max.prop (r • h)
        (heq ▸ sub_mem (N.smul_mem r hxN) (hKN hrK)) (H.smul_mem r hhH)
    exact ⟨r, by rwa [smul_add, hrh0, add_zero], by rwa [smul_add, hrh0, add_zero]⟩
  have hN'_eq : N' = K := by
    let eN' : N'.comap N.subtype ≃ₗ[R] N' :=
      (N'.comap N.subtype).equivMapOfInjective N.subtype N.injective_subtype ≪≫ₗ
        LinearEquiv.ofEq _ N' (by
          rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_eq_right.mpr inf_le_right)
    have hess_in_N : TauCeti.IsEssential
        ((K.comap N.subtype).comap (N'.comap N.subtype).subtype) := by
      rw [← TauCeti.isEssential_map_equiv_iff eN']
      exact hKN'_ess.mono fun ⟨y, hyN'⟩ hyK ↦ ⟨⟨⟨y, hyN'.2⟩, hyN'⟩, hyK, rfl⟩
    have hcomap_eq := hKN_closed (N'.comap N.subtype) (Submodule.comap_mono hKN') hess_in_N
    refine le_antisymm (fun x hxN' ↦ ?_) hKN'
    have hx_mem : (⟨x, hxN'.2⟩ : N) ∈ N'.comap N.subtype := hxN'
    rwa [← hcomap_eq] at hx_mem
  have hNL_disj : Disjoint H (N ⊔ L) := Submodule.disjoint_def.mpr fun y hyH hyNL ↦ by
    obtain ⟨n, hnN, l, hlL, rfl⟩ := Submodule.mem_sup.mp hyNL
    have hn_mem : n ∈ N' := ⟨by
      rw [show n = (-l) + (n + l) by abel]
      exact add_mem (Submodule.mem_sup_left (neg_mem hlL)) (Submodule.mem_sup_right hyH), hnN⟩
    rw [hN'_eq] at hn_mem
    exact Submodule.disjoint_def.mp hLH_disj (n + l) (add_mem (hKL hn_mem) hlL) hyH
  have hLN : L ≤ N := le_sup_right.trans (hN_max.eq_of_le hNL_disj le_sup_left).symm.le
  exact le_antisymm hKL ((le_inf (le_sup_left : L ≤ L ⊔ H) hLN).trans hN'_eq.le)

namespace Module.Injective

/-- Every injective left `R`-module is an extending (`CS`) module. -/
instance instIsExtending [Module.Injective R M] : Module.IsExtending R M where
  exists_isCompl_and_isEssential N := by
    obtain ⟨D, hND, hD⟩ := N.subtype.exists_isInjectiveEnvelope_submodule N.injective_subtype
    obtain ⟨r, hr⟩ := hD.moduleInjective.out D.subtype D.injective_subtype LinearMap.id
    have hND' : N ≤ D := by simpa [Submodule.range_subtype] using hND
    have hrange : LinearMap.range (N.subtype.codRestrict D fun x ↦ hND ⟨x, rfl⟩) =
        N.comap D.subtype := by
      ext ⟨y, hyD⟩
      simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hyN ↦ ⟨⟨y, hyN⟩, rfl⟩⟩
      have hxy : (x : M) = y := congrArg Subtype.val hx
      exact hxy ▸ x.property
    exact ⟨D, LinearMap.ker r, LinearMap.isCompl_of_proj hr, hND', hrange ▸ hD.isEssential_range⟩

end Module.Injective

/-- Over a ring `R`, every direct summand of an extending left `R`-module is extending. -/
theorem Module.IsExtending.of_isCompl [Module.IsExtending R M] {D K : Submodule R M}
    (hDK : IsCompl D K) : Module.IsExtending R D := by
  rw [Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl]
  intro L hL
  have hL_comap : (L.map D.subtype).comap D.subtype = L :=
    Submodule.comap_map_eq_of_injective D.injective_subtype L
  have hL_closed : (L.map D.subtype).IsClosedSubmodule :=
    Submodule.IsClosedSubmodule.trans (Submodule.map_subtype_le D L) (hL_comap.symm ▸ hL)
      (Submodule.IsClosedSubmodule.of_isCompl hDK)
  obtain ⟨C, hLC⟩ :=
    (Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl.mp ‹_›) _ hL_closed
  let eL : L ≃ₗ[R] L.map D.subtype := L.equivMapOfInjective D.subtype D.injective_subtype
  let p : D →ₗ[R] L :=
    eL.symm.toLinearMap ∘ₗ (L.map D.subtype).projectionOnto C hLC ∘ₗ D.subtype
  refine ⟨LinearMap.ker p, LinearMap.isCompl_of_proj fun x ↦ ?_⟩
  change eL.symm (((L.map D.subtype).projectionOnto C hLC) (D.subtype (L.subtype x))) = x
  rw [Submodule.projectionOnto_apply_of_mem_left hLC ⟨L.subtype x, x.property, rfl⟩]
  exact eL.symm_apply_apply x

end SandomierskiAndExtendingRing

/-! ### 3. Quasi-injective modules, the Johnson–Wong theorem, and separation witnesses -/

section QuasiInjectiveBasic
universe u
variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- A left `R`-module `M` is **quasi-injective** (Johnson–Wong) if for every submodule
`K : Submodule R M`, `K.subtype : K →ₗ[R] M` is `M`-injective (`LinearMap.IsRelInjective`). -/
class Module.IsQuasiInjective : Prop where
  /-- Every submodule inclusion into `M` is relatively injective with respect to `M`. -/
  isRelInjective_subtype : ∀ K : Submodule R M, K.subtype.IsRelInjective M

/-- Characterization of `Module.IsQuasiInjective` via relative injectivity of submodule
inclusions. -/
@[grind =]
theorem Module.isQuasiInjective_iff :
    Module.IsQuasiInjective R M ↔ ∀ K : Submodule R M, K.subtype.IsRelInjective M :=
  ⟨fun h ↦ h.isRelInjective_subtype, fun h ↦ ⟨h⟩⟩

variable (R M) in
/-- Definitional expansion of `Module.IsQuasiInjective`. -/
theorem Module.isQuasiInjective_def :
    Module.IsQuasiInjective R M = (∀ K : Submodule R M, K.subtype.IsRelInjective M) :=
  propext Module.isQuasiInjective_iff

/-- `M` is quasi-injective iff every injective `u : K →ₗ[R] M` is `M`-injective. -/
theorem Module.isQuasiInjective_iff_forall_injective :
    Module.IsQuasiInjective R M ↔
      ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (u : K →ₗ[R] M),
        Function.Injective u → u.IsRelInjective M := by
  rw [Module.isQuasiInjective_iff]
  refine ⟨fun h K _ _ u hu ↦ LinearMap.isRelInjective_iff _ _ |>.mpr fun g ↦ ?_,
    fun h K ↦ h K.subtype K.injective_subtype⟩
  let e : K ≃ₗ[R] LinearMap.range u := LinearEquiv.ofInjective u hu
  obtain ⟨φ, hφ⟩ := LinearMap.isRelInjective_iff _ _ |>.mp (h (LinearMap.range u))
    (g ∘ₗ e.symm.toLinearMap)
  exact ⟨φ, LinearMap.ext fun k ↦ by simpa [e] using LinearMap.congr_fun hφ (e k)⟩

namespace Module.Injective

/-- Every injective left `R`-module is quasi-injective. -/
instance instIsQuasiInjective [Module.Injective R M] :
    Module.IsQuasiInjective R M where
  isRelInjective_subtype K := Module.Injective.isRelInjective K.injective_subtype

end Module.Injective

end QuasiInjectiveBasic

section QuasiInjectivePermanence
universe u
variable {R M N : Type u} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Every linear retract of a quasi-injective left `R`-module is quasi-injective. -/
theorem Module.IsQuasiInjective.of_leftInverse [Module.IsQuasiInjective R M]
    (s : N →ₗ[R] M) (r : M →ₗ[R] N) (hrs : ∀ x : N, r (s x) = x) :
    Module.IsQuasiInjective R N := by
  have hs_inj : Function.Injective s := Function.LeftInverse.injective hrs
  rw [Module.isQuasiInjective_iff_forall_injective]
  intro K _ _ u hu
  rw [LinearMap.isRelInjective_iff]
  intro g
  obtain ⟨h, hh⟩ := LinearMap.isRelInjective_iff _ _ |>.mp
    ((Module.isQuasiInjective_iff_forall_injective.mp ‹_›) (s ∘ₗ u) (hs_inj.comp hu)) (s ∘ₗ g)
  exact ⟨r ∘ₗ h ∘ₗ s, LinearMap.ext fun k ↦ by
    simpa [hrs] using congrArg r (LinearMap.congr_fun hh k)⟩

/-- Quasi-injectivity is preserved across `R`-linear equivalences. -/
theorem Module.IsQuasiInjective.of_linearEquiv [Module.IsQuasiInjective R M] (e : M ≃ₗ[R] N) :
    Module.IsQuasiInjective R N :=
  Module.IsQuasiInjective.of_leftInverse e.symm.toLinearMap e.toLinearMap e.apply_symm_apply

/-- An `R`-linear equivalence preserves and reflects `Module.IsQuasiInjective`. -/
theorem LinearEquiv.isQuasiInjective_iff (e : M ≃ₗ[R] N) :
    Module.IsQuasiInjective R M ↔ Module.IsQuasiInjective R N :=
  ⟨fun _ ↦ Module.IsQuasiInjective.of_linearEquiv e,
    fun _ ↦ Module.IsQuasiInjective.of_linearEquiv e.symm⟩

/-- Every direct summand of a quasi-injective left `R`-module is quasi-injective. -/
theorem Module.IsQuasiInjective.of_isCompl [Module.IsQuasiInjective R M] {D K : Submodule R M}
    (hDK : IsCompl D K) : Module.IsQuasiInjective R D :=
  Module.IsQuasiInjective.of_leftInverse D.subtype (D.projectionOnto K hDK)
    (Submodule.projectionOnto_apply_left hDK)

/-- Every essential monomorphism `u : N →ₗ[R] M` into a quasi-injective module is left minimal. -/
theorem Module.IsQuasiInjective.isLeftMinimal_of_isEssential_range [Module.IsQuasiInjective R M]
    {u : N →ₗ[R] M} (hu : Function.Injective u)
    (hess : TauCeti.IsEssential (LinearMap.range u)) : u.IsLeftMinimal := by
  rw [LinearMap.isLeftMinimal_iff]
  intro φ hφu
  have hφ_inj : Function.Injective φ := hess.injective_of_injective_comp (hφu.symm ▸ hu)
  let e : M ≃ₗ[R] LinearMap.range φ := LinearEquiv.ofInjective φ hφ_inj
  obtain ⟨r, hr⟩ := LinearMap.isRelInjective_iff _ _ |>.mp
    (Module.IsQuasiInjective.isRelInjective_subtype (LinearMap.range φ)) e.symm.toLinearMap
  have hrφ : r ∘ₗ φ = LinearMap.id := LinearMap.ext fun m ↦
    (LinearMap.congr_fun hr ⟨φ m, ⟨m, rfl⟩⟩).trans (e.symm_apply_apply m)
  have hess_φ : TauCeti.IsEssential (LinearMap.range φ) :=
    hess.mono (by rintro _ ⟨n, rfl⟩; exact ⟨u n, LinearMap.congr_fun hφu n⟩)
  have hr_inj : Function.Injective r :=
    hess_φ.injective_of_injective_comp (f := φ) (by rw [hrφ]; exact Function.injective_id)
  exact ⟨hφ_inj, fun y ↦ ⟨r y, hr_inj (by simpa using LinearMap.congr_fun hrφ (r y))⟩⟩

end QuasiInjectivePermanence

section JohnsonWong
universe u
variable {R M E : Type u} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]

/-- Forward direction of the Johnson–Wong theorem: for any essential monomorphism `f : M →ₗ[R] E`
out of a quasi-injective module `M`, `LinearMap.range f` is fully invariant in `E`. -/
theorem Module.IsQuasiInjective.isFullyInvariant_range_of_isEssential_range
    [Module.IsQuasiInjective R M] {f : M →ₗ[R] E} (hf : Function.Injective f)
    (hess : TauCeti.IsEssential (LinearMap.range f)) :
    (LinearMap.range f).IsFullyInvariant := by
  rintro φ _ ⟨m₀, rfl⟩
  let L : Submodule R M := (LinearMap.range f).comap (φ ∘ₗ f)
  let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  let f_res : L →ₗ[R] LinearMap.range f :=
    (φ ∘ₗ f ∘ₗ L.subtype).codRestrict (LinearMap.range f) fun x ↦ x.property
  obtain ⟨g, hg⟩ := LinearMap.isRelInjective_iff _ _ |>.mp
    (Module.IsQuasiInjective.isRelInjective_subtype L) (e.symm.toLinearMap ∘ₗ f_res)
  have hdiff_bot : LinearMap.range (φ ∘ₗ f - f ∘ₗ g) = ⊥ := by
    refine TauCeti.isEssential_iff.mp hess _ ((Submodule.eq_bot_iff _).mpr ?_)
    rintro z ⟨hz_f, ⟨m, rfl⟩⟩
    have hmL : m ∈ L := by
      rw [Submodule.mem_comap, LinearMap.comp_apply]
      exact (show φ (f m) = (φ ∘ₗ f - f ∘ₗ g) m + f (g m) by simp) ▸ add_mem hz_f ⟨g m, rfl⟩
    have hgm : g m = e.symm (f_res ⟨m, hmL⟩) := LinearMap.congr_fun hg ⟨m, hmL⟩
    have hfgm : f (g m) = φ (f m) :=
      (congrArg f hgm).trans (congrArg Subtype.val (e.apply_symm_apply (f_res ⟨m, hmL⟩)))
    simp [hfgm]
  have hφf : φ ∘ₗ f = f ∘ₗ g := sub_eq_zero.mp (LinearMap.range_eq_bot.mp hdiff_bot)
  exact ⟨g m₀, (LinearMap.congr_fun hφf m₀).symm⟩

/-- Converse direction of the Johnson–Wong theorem: if `f : M →ₗ[R] E` is an injective envelope
with `(LinearMap.range f).IsFullyInvariant`, then `M` is quasi-injective. -/
theorem Module.isQuasiInjective_of_isInjectiveEnvelope_of_isFullyInvariant_range
    {f : M →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f)
    (hinv : (LinearMap.range f).IsFullyInvariant) :
    Module.IsQuasiInjective R M where
  isRelInjective_subtype K := LinearMap.isRelInjective_iff _ _ |>.mpr fun g ↦ by
    obtain ⟨φ, hφ⟩ := hf.moduleInjective.out (f ∘ₗ K.subtype)
      (hf.injective.comp K.injective_subtype) (f ∘ₗ g)
    let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf.injective
    let φ_res : M →ₗ[R] LinearMap.range f :=
      (φ ∘ₗ f).codRestrict (LinearMap.range f) fun m ↦ hinv φ ⟨m, rfl⟩
    refine ⟨e.symm.toLinearMap ∘ₗ φ_res, LinearMap.ext fun x ↦ hf.injective ?_⟩
    exact (congrArg Subtype.val (e.apply_symm_apply (φ_res (K.subtype x)))).trans (hφ x)

/-- **The Johnson–Wong theorem**: for any injective envelope `f : M →ₗ[R] E`
(`TauCeti.IsInjectiveEnvelope f`), `M` is quasi-injective if and only if `LinearMap.range f` is a
fully invariant submodule of `E`. -/
theorem Module.isQuasiInjective_iff_isFullyInvariant_range {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    Module.IsQuasiInjective R M ↔ (LinearMap.range f).IsFullyInvariant :=
  ⟨fun _ ↦ Module.IsQuasiInjective.isFullyInvariant_range_of_isEssential_range hf.injective
    hf.isEssential_range,
   Module.isQuasiInjective_of_isInjectiveEnvelope_of_isFullyInvariant_range hf⟩

namespace Module.IsQuasiInjective

/-- Every quasi-injective left `R`-module is an extending (`CS`) module. -/
instance instIsExtending [Module.IsQuasiInjective R M] :
    Module.IsExtending R M where
  exists_isCompl_and_isEssential K := by
    obtain ⟨Q, _, _, f, hf⟩ := TauCeti.exists_isInjectiveEnvelope R M
    have hinv : (LinearMap.range f).IsFullyInvariant :=
      (Module.isQuasiInjective_iff_isFullyInvariant_range hf).mp ‹_›
    have : Module.Injective R Q := hf.moduleInjective
    obtain ⟨E₁, E₂, hE₁₂, hmap_le, hess_E₁⟩ :=
      Module.IsExtending.exists_isCompl_and_isEssential (K.map f)
    let p₁ : Module.End R Q := E₁.projection E₂ hE₁₂
    let p₂ : Module.End R Q := LinearMap.id - p₁
    set D₁ : Submodule R M := E₁.comap f
    set D₂ : Submodule R M := E₂.comap f
    have hcompl : IsCompl D₁ D₂ := by
      refine ⟨Submodule.disjoint_def.mpr fun m hm₁ hm₂ ↦ hf.injective
        (by simpa using Submodule.disjoint_def.mp hE₁₂.disjoint (f m) hm₁ hm₂), ?_⟩
      rw [codisjoint_iff_le_sup]
      intro m _
      obtain ⟨m₁, hm₁⟩ : p₁ (f m) ∈ LinearMap.range f := hinv p₁ ⟨m, rfl⟩
      obtain ⟨m₂, hm₂⟩ : p₂ (f m) ∈ LinearMap.range f := hinv p₂ ⟨m, rfl⟩
      have hm₁_mem : m₁ ∈ D₁ :=
        Submodule.mem_comap.mpr (hm₁ ▸ Submodule.projection_apply_mem hE₁₂ (f m))
      have hm₂_mem : m₂ ∈ D₂ := by
        rw [Submodule.mem_comap, ← Submodule.projection_apply_eq_zero_iff hE₁₂, hm₂]
        change p₁ (f m - p₁ (f m)) = 0
        have hidem := LinearMap.congr_fun (Submodule.isIdempotentElem_projection hE₁₂) (f m)
        rw [map_sub, show p₁ (p₁ (f m)) = p₁ (f m) from hidem, sub_self]
      have hm_eq : m = m₁ + m₂ := hf.injective (by
        rw [map_add, hm₁, hm₂]; exact (add_sub_cancel (p₁ (f m)) (f m)).symm)
      exact hm_eq ▸ Submodule.mem_sup.mpr ⟨m₁, hm₁_mem, m₂, hm₂_mem, rfl⟩
    have hess_D₁ : TauCeti.IsEssential (K.comap D₁.subtype) := by
      rw [TauCeti.isEssential_comap_subtype_iff]
      intro m hmD₁ hm0
      obtain ⟨r, ⟨k, hkK, hfk⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess_E₁ (f m) hmD₁
        (fun h0 ↦ hm0 (hf.injective (h0.trans (map_zero f).symm)))
      exact ⟨r, (hf.injective (by rw [map_smul, ← hfk]) : r • m = k) ▸ hkK,
        fun h0 ↦ hr0 (by rw [← map_smul, h0, map_zero])⟩
    exact ⟨D₁, D₂, hcompl, Submodule.map_le_iff_le_comap.mp hmap_le, hess_D₁⟩

end Module.IsQuasiInjective

end JohnsonWong

section SeparationWitnesses

/-- The cyclic torsion group `ZMod 4` is a quasi-injective `ℤ`-module. -/
theorem Module.isQuasiInjective_int_zmod_four : Module.IsQuasiInjective ℤ (ZMod 4) where
  isRelInjective_subtype N := LinearMap.isRelInjective_iff _ _ |>.mpr fun g ↦ by
    by_cases h1 : (1 : ZMod 4) ∈ N
    · refine ⟨g ∘ₗ LinearMap.id.codRestrict N fun x ↦ ?_, LinearMap.ext fun _ ↦ rfl⟩
      exact (show x = (x.val : ℤ) • (1 : ZMod 4) by simp) ▸ N.smul_mem (x.val : ℤ) h1
    · have hmem : ∀ x : N, (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2 := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact Or.inl rfl
        · exact (h1 hx).elim
        · exact Or.inr rfl
        · exact (h1 ((show -(3 : ZMod 4) = 1 by decide) ▸ neg_mem hx)).elim
      by_cases h2 : (2 : ZMod 4) ∈ N
      · have h22 : (2 : ℤ) • (⟨2, h2⟩ : N) = 0 :=
          Subtype.ext (show (2 : ℤ) • (2 : ZMod 4) = 0 by decide)
        have hg2 : (2 : ℤ) • g ⟨2, h2⟩ = 0 := by rw [← map_smul, h22, map_zero]
        obtain ⟨c, hc⟩ :=
          (by decide : ∀ y : ZMod 4, (2 : ℤ) • y = 0 → ∃ c : ZMod 4, c * 2 = y) (g ⟨2, h2⟩) hg2
        refine ⟨LinearMap.mulLeft ℤ c, LinearMap.ext fun x ↦ ?_⟩
        rcases hmem x with hx0 | hx2
        · obtain rfl : x = 0 := Subtype.ext hx0; simp
        · obtain rfl : x = ⟨2, h2⟩ := Subtype.ext hx2; exact hc
      · refine ⟨0, LinearMap.ext fun x ↦ ?_⟩
        rcases hmem x with hx0 | hx2
        · obtain rfl : x = 0 := Subtype.ext hx0; simp
        · exact (h2 (hx2 ▸ x.property)).elim

/-- Because `ZMod 4` is quasi-injective over `ℤ`, it is an extending (`CS`) `ℤ`-module. -/
theorem Module.isExtending_int_zmod_four : Module.IsExtending ℤ (ZMod 4) :=
  let _ := Module.isQuasiInjective_int_zmod_four; inferInstance

/-- Separation witness: `ZMod 4` does not satisfy `Module.Baer ℤ (ZMod 4)`. -/
theorem Module.not_baer_int_zmod_four : ¬ Module.Baer ℤ (ZMod 4) := by
  rw [Module.baer_iff_forall_isBaerMultiplier]; push Not
  refine ⟨Ideal.span ({(2 : ℤ)} : Set ℤ),
    (Int.castAddHom (ZMod 4)).toIntLinearMap ∘ₗ halfSpanTwoInt, fun σ hσ ↦ ?_⟩
  have h2 : (1 : ZMod 4) = (2 : ℤ) • σ := hσ ⟨2, Ideal.mem_span_singleton_self (2 : ℤ)⟩
  fin_cases σ <;> revert h2 <;> decide

/-- Separation witness: `ZMod 4` is quasi-injective over `ℤ` but not an injective `ℤ`-module. -/
theorem Module.not_injective_int_zmod_four : ¬ Module.Injective ℤ (ZMod 4) :=
  fun h ↦ Module.not_baer_int_zmod_four (Module.Baer.of_injective h)

/-- In `ZMod 4` over `ℤ`, the proper essential submodule `(2 : ℤ) • ⊤` is not closed. -/
theorem Submodule.not_isClosedSubmodule_two_smul_top_zmod_four :
    ¬ ((2 : ℤ) • (⊤ : Submodule ℤ (ZMod 4))).IsClosedSubmodule := by
  intro hclosed
  set N : Submodule ℤ (ZMod 4) := (2 : ℤ) • ⊤
  have hmem2 : (2 : ZMod 4) ∈ N :=
    (Submodule.mem_smul_pointwise_iff_exists (2 : ZMod 4) (2 : ℤ) ⊤).mpr
      ⟨1, Submodule.mem_top, by decide⟩
  have hess : TauCeti.IsEssential (N.comap (⊤ : Submodule ℤ (ZMod 4)).subtype) := by
    rw [TauCeti.isEssential_comap_subtype_iff]
    intro x _ hx0
    fin_cases x
    · exact (hx0 rfl).elim
    · exact ⟨2, (show (2 : ℤ) • (1 : ZMod 4) = 2 by decide) ▸ hmem2, by decide⟩
    · exact ⟨1, (show (1 : ℤ) • (2 : ZMod 4) = 2 by decide) ▸ hmem2, by decide⟩
    · exact ⟨2, (show (2 : ℤ) • (3 : ZMod 4) = 2 by decide) ▸ hmem2, by decide⟩
  have h1 : (1 : ZMod 4) ∈ N := (hclosed ⊤ le_top hess).symm ▸ Submodule.mem_top
  rcases (Submodule.mem_smul_pointwise_iff_exists (1 : ZMod 4) (2 : ℤ) ⊤).mp h1 with ⟨y, -, hy⟩
  fin_cases y <;> revert hy <;> decide

/-- In `ℤ × ZMod 2` over `ℤ`, the cyclic submodule `Submodule.span ℤ {(2, 1)}` is closed. -/
theorem Submodule.isClosedSubmodule_span_two_one_int_prod_zmod_two :
    (Submodule.span ℤ {((2 : ℤ), (1 : ZMod 2))}).IsClosedSubmodule := by
  set g₀ : ℤ × ZMod 2 := (2, 1)
  set A : Submodule ℤ (ℤ × ZMod 2) := Submodule.span ℤ {g₀}
  intro E hAE hess
  have hzero_snd : ∀ y : ZMod 2, ((0 : ℤ), y) ∈ E → y = 0 := fun y hyE ↦ by
    by_contra hy0
    obtain ⟨r, hrA, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess (0, y) hyE
      (fun h ↦ hy0 (Prod.mk.inj h).2)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hrA
    have hk1 : 2 * k = 0 := by simpa [g₀] using (Prod.mk.inj hk).1
    exact hr0 (by rw [← hk, (by omega : k = 0), zero_smul])
  refine le_antisymm hAE fun ⟨x, b⟩ hxb ↦ ?_
  have hdiff₁ : ((0 : ℤ), (x : ZMod 2)) ∈ E := by
    have hmem₁ : x • g₀ - (2 : ℤ) • (x, b) ∈ E :=
      sub_mem (hAE (A.smul_mem x (Submodule.mem_span_singleton_self g₀))) (E.smul_mem 2 hxb)
    have h2b : (2 : ℤ) • b = 0 := by fin_cases b <;> decide
    have heq₁ : x • g₀ - (2 : ℤ) • (x, b) = (0, (x : ZMod 2)) := by ext <;> simp [g₀, mul_comm, h2b]
    rwa [heq₁] at hmem₁
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp (hzero_snd (x : ZMod 2) hdiff₁)
  have hdiff₂ : ((0 : ℤ), b - (k : ZMod 2)) ∈ E := by
    have hmem₂ : (2 * k, b) - k • g₀ ∈ E :=
      sub_mem hxb (hAE (A.smul_mem k (Submodule.mem_span_singleton_self g₀)))
    have heq₂ : (2 * k, b) - k • g₀ = (0, b - (k : ZMod 2)) := by ext <;> simp [g₀, mul_comm]
    rwa [heq₂] at hmem₂
  rw [sub_eq_zero.mp (hzero_snd _ hdiff₂)]
  refine Submodule.mem_span_singleton.mpr ⟨k, ?_⟩; ext <;> simp [g₀, mul_comm]

/-- The closed submodule `Submodule.span ℤ {(2, 1)}` of `ℤ × ZMod 2` admits no complement. -/
theorem Submodule.not_exists_isCompl_span_two_one_int_prod_zmod_two :
    ¬ ∃ K : Submodule ℤ (ℤ × ZMod 2),
      IsCompl (Submodule.span ℤ {((2 : ℤ), (1 : ZMod 2))}) K := by
  set g₀ : ℤ × ZMod 2 := (2, 1)
  set A : Submodule ℤ (ℤ × ZMod 2) := Submodule.span ℤ {g₀}
  rintro ⟨K, hAK⟩
  obtain ⟨a, haA, k, hkK, hak⟩ := Submodule.mem_sup.mp
    (hAK.sup_eq_top ▸ trivial : ((1 : ℤ), (0 : ZMod 2)) ∈ A ⊔ K)
  obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp haA
  have h4k_A : (4 : ℤ) • k ∈ A := by
    have h40 : (4 : ℤ) • ((1 : ℤ), (0 : ZMod 2)) = (2 : ℤ) • g₀ := by ext <;> decide
    rw [eq_sub_of_add_eq' hak, smul_sub, h40]
    exact sub_mem (A.smul_mem 2 (Submodule.mem_span_singleton_self g₀))
      (A.smul_mem 4 (A.smul_mem n (Submodule.mem_span_singleton_self g₀)))
  have h4k0 : (4 : ℤ) • k = 0 := Submodule.disjoint_def.mp hAK.disjoint _ h4k_A (K.smul_mem 4 hkK)
  have hk1 : 4 * k.1 = 0 := (Prod.mk.inj h4k0).1
  have hsum1 : 2 * n + k.1 = 1 := by simpa [g₀, mul_comm] using (Prod.mk.inj hak).1
  omega

/-- Separation witness: the nontrivial `ℤ`-module `ℤ × ZMod 2` is not extending (`CS`). -/
theorem Module.not_isExtending_int_prod_zmod_two : ¬ Module.IsExtending ℤ (ℤ × ZMod 2) := by
  rw [Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl]
  exact fun h ↦ Submodule.not_exists_isCompl_span_two_one_int_prod_zmod_two
    (h _ Submodule.isClosedSubmodule_span_two_one_int_prod_zmod_two)

/-- Separation witness: the nontrivial `ℤ`-module `ℤ × ZMod 2` is not quasi-injective. -/
theorem Module.not_isQuasiInjective_int_prod_zmod_two :
    ¬ Module.IsQuasiInjective ℤ (ℤ × ZMod 2) :=
  fun h ↦ Module.not_isExtending_int_prod_zmod_two
    (@Module.IsQuasiInjective.instIsExtending _ _ _ _ _ h)

/-- Separation witness: the regular `ℤ`-module `ℤ` is an extending (`CS`) module. -/
theorem Module.isExtending_int_int : Module.IsExtending ℤ ℤ where
  exists_isCompl_and_isEssential N := by
    by_cases hN : N = ⊥
    · subst hN; exact ⟨⊥, ⊤, isCompl_bot_top, le_rfl,
        by rw [Submodule.comap_subtype_self]; exact TauCeti.isEssential_top⟩
    · obtain ⟨a, haN, ha0⟩ := Submodule.ne_bot_iff N |>.mp hN
      refine ⟨⊤, ⊥, isCompl_top_bot, le_top, ?_⟩
      rw [TauCeti.isEssential_comap_subtype_iff]
      exact fun x _ hx0 ↦ ⟨a, by simpa [mul_comm] using N.smul_mem x haN, mul_ne_zero ha0 hx0⟩

/-- Separation witness: `ℤ` over `ℤ` is extending (`Module.isExtending_int_int`) but not
quasi-injective. -/
theorem Module.not_isQuasiInjective_int_int : ¬ Module.IsQuasiInjective ℤ ℤ := by
  rw [Module.isQuasiInjective_iff]
  intro h
  obtain ⟨α, hα⟩ := Ideal.exists_not_isBaerMultiplier_span_two_int
  obtain ⟨β, hβ⟩ := LinearMap.isRelInjective_iff _ _ |>.mp
    (h (Ideal.span ({(2 : ℤ)} : Set ℤ))) α
  exact hα (β 1) (Ideal.isBaerMultiplier_apply_one_of_comp_subtype hβ)

end SeparationWitnesses
