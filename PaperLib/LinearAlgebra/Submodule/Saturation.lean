module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.LinearAlgebra.Submodule.Primitive

import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Saturated Submodules and Scalar Saturation Closure

A submodule `N` of an `R`-module `M` is saturated with respect to a multiplicative submonoid
`S ⊆ R` when `s • m ∈ N` with `s ∈ S` implies `m ∈ N`. Specializing to the submonoid `R⁰` of
non-zero-divisors recovers ordinary saturated (torsion-pure / primitive) submodules. Over a
commutative semiring, the `S`-saturation `N.saturationBy S = {m : M | ∃ s ∈ S, s • m ∈ N}` forms an
idempotent, `⊓`-preserving closure operator on `Submodule R M` whose fixed points are precisely the
`S`-saturated submodules. Over a commutative ring, `N.saturationBy S` is the preimage under `N.mkQ`
of `Submodule.torsion' R (M ⧸ N) S`; over an integral domain (and PID), saturation characterizes
torsion-freeness of `M ⧸ N` and direct-summand complements via
`TauCeti.LinearAlgebra.Submodule.Primitive`.

## Main declarations

* `Submodule.IsSaturatedBy`: predicate that `N` is `S`-saturated (`s ∈ S → s • m ∈ N → m ∈ N`).
* `Submodule.IsSaturated`: predicate that `N` is `R⁰`-saturated (`N.IsSaturatedBy R⁰`).
* `Submodule.saturationBy`: the `S`-saturation closure submodule `{m : M | ∃ s ∈ S, s • m ∈ N}`.
* `Submodule.saturation`: the `R⁰`-saturation closure submodule `N.saturationBy R⁰`.
* `Submodule.saturationBy_eq_comap_mkQ_torsion'`: `N.saturationBy S` equals the preimage under
  `N.mkQ` of `Submodule.torsion' R (M ⧸ N) S`.
* `Submodule.isSaturatedBy_iff_torsion'_quotient_eq_bot`: `N` is `S`-saturated iff
  `Submodule.torsion' R (M ⧸ N) S = ⊥`.
* `Submodule.isSaturated_iff_isTorsionFree_quotient`: over a domain, `N` is saturated iff `M ⧸ N`
  is torsion-free.
* `Submodule.isSaturated_iff_exists_isCompl`: over a PID with torsion-free `M` and finitely
  generated `M ⧸ N`, `N` is saturated iff `N` admits a complementary submodule.
* `Submodule.exists_isSaturatedBy_int`, `Submodule.exists_not_isSaturatedBy_int`,
  `Submodule.exists_isSaturated_int`, `Submodule.exists_not_isSaturated_int`: positive and negative
  `[Nontrivial]` separation witnesses for `Submodule.IsSaturatedBy` and `Submodule.IsSaturated`.

## References

* Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
  *$\phi$-$\delta$-$S$-primary submodule*, arXiv:2307.16175 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped nonZeroDivisors

namespace Submodule

section Semiring

variable {R M P : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P]

/-- A submodule `N` of an `R`-module `M` is `S`-saturated for a multiplicative submonoid `S` of `R`
if `s • m ∈ N` with `s ∈ S` implies `m ∈ N`. -/
def IsSaturatedBy (N : Submodule R M) (S : Submonoid R) : Prop :=
  ∀ ⦃s : R⦄, s ∈ S → ∀ ⦃m : M⦄, s • m ∈ N → m ∈ N

/-- A submodule `N` of an `R`-module `M` is saturated if it is saturated with respect to the
submonoid `R⁰` of non-zero-divisors of `R`. -/
def IsSaturated (N : Submodule R M) : Prop :=
  N.IsSaturatedBy R⁰

/-- Unfolded characterization of `Submodule.IsSaturatedBy`. -/
theorem isSaturatedBy_def (N : Submodule R M) (S : Submonoid R) :
    N.IsSaturatedBy S ↔ ∀ ⦃s : R⦄, s ∈ S → ∀ ⦃m : M⦄, s • m ∈ N → m ∈ N :=
  Iff.rfl

/-- Unfolded characterization of `Submodule.IsSaturated` as `R⁰`-saturation. -/
theorem isSaturated_def (N : Submodule R M) :
    N.IsSaturated ↔ N.IsSaturatedBy R⁰ :=
  Iff.rfl

/-- `Submodule.IsSaturatedBy` is antitone in the scalar submonoid. -/
theorem IsSaturatedBy.anti_submonoid {N : Submodule R M} {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂)
    (hN : N.IsSaturatedBy S₂) : N.IsSaturatedBy S₁ :=
  fun _ hs _ hm ↦ hN (hS hs) hm

/-- The top submodule `⊤` is `S`-saturated for every submonoid `S`. -/
@[simp]
theorem isSaturatedBy_top (S : Submonoid R) : (⊤ : Submodule R M).IsSaturatedBy S :=
  fun _ _ _ _ ↦ trivial

/-- The top submodule `⊤` is saturated. -/
@[simp]
theorem isSaturated_top : (⊤ : Submodule R M).IsSaturated :=
  isSaturatedBy_top R⁰

/-- The intersection of two `S`-saturated submodules is `S`-saturated. -/
theorem IsSaturatedBy.inf {N₁ N₂ : Submodule R M} {S : Submonoid R}
    (h₁ : N₁.IsSaturatedBy S) (h₂ : N₂.IsSaturatedBy S) : (N₁ ⊓ N₂).IsSaturatedBy S :=
  fun _ hs _ hm ↦ ⟨h₁ hs hm.1, h₂ hs hm.2⟩

/-- The intersection of two saturated submodules is saturated. -/
theorem IsSaturated.inf {N₁ N₂ : Submodule R M} (h₁ : N₁.IsSaturated) (h₂ : N₂.IsSaturated) :
    (N₁ ⊓ N₂).IsSaturated :=
  IsSaturatedBy.inf h₁ h₂

/-- Any `sInf` of `S`-saturated submodules is `S`-saturated. -/
theorem isSaturatedBy_sInf {𝒜 : Set (Submodule R M)} {S : Submonoid R}
    (h𝒜 : ∀ N ∈ 𝒜, N.IsSaturatedBy S) : (sInf 𝒜).IsSaturatedBy S :=
  fun _ hs _ hm ↦ mem_sInf.mpr fun N hN ↦ h𝒜 N hN hs (mem_sInf.mp hm N hN)

/-- Any `sInf` of saturated submodules is saturated. -/
theorem isSaturated_sInf {𝒜 : Set (Submodule R M)}
    (h𝒜 : ∀ N ∈ 𝒜, N.IsSaturated) : (sInf 𝒜).IsSaturated :=
  isSaturatedBy_sInf h𝒜

/-- Any indexed `iInf` of `S`-saturated submodules is `S`-saturated. -/
theorem isSaturatedBy_iInf {ι : Sort*} {N : ι → Submodule R M} {S : Submonoid R}
    (hN : ∀ i, (N i).IsSaturatedBy S) : (⨅ i, N i).IsSaturatedBy S :=
  fun _ hs _ hm ↦ (mem_iInf N).mpr fun i ↦ hN i hs ((mem_iInf N).mp hm i)

/-- Any indexed `iInf` of saturated submodules is saturated. -/
theorem isSaturated_iInf {ι : Sort*} {N : ι → Submodule R M}
    (hN : ∀ i, (N i).IsSaturated) : (⨅ i, N i).IsSaturated :=
  isSaturatedBy_iInf hN

/-- Preimages of `S`-saturated submodules along linear maps are `S`-saturated. -/
theorem IsSaturatedBy.comap {L : Submodule R P} {S : Submonoid R} (hL : L.IsSaturatedBy S)
    (f : M →ₗ[R] P) : (L.comap f).IsSaturatedBy S := by
  intro s hs m hm
  rw [mem_comap, map_smul] at hm
  exact hL hs hm

/-- Preimages of saturated submodules along linear maps are saturated. -/
theorem IsSaturated.comap {L : Submodule R P} (hL : L.IsSaturated) (f : M →ₗ[R] P) :
    (L.comap f).IsSaturated :=
  IsSaturatedBy.comap hL f

/-- Linear equivalences preserve `S`-saturated submodules. -/
@[simp, grind =]
theorem isSaturatedBy_map_equiv_iff (N : Submodule R M) (S : Submonoid R) (e : M ≃ₗ[R] P) :
    (N.map (e : M →ₗ[R] P)).IsSaturatedBy S ↔ N.IsSaturatedBy S := by
  have hmap : N.map (e : M →ₗ[R] P) = N.comap (e.symm : P →ₗ[R] M) := by
    ext p
    simp only [mem_map_equiv, mem_comap, LinearEquiv.coe_toLinearMap]
  refine ⟨fun h ↦ ?_, fun h ↦ hmap ▸ h.comap (e.symm : P →ₗ[R] M)⟩
  simpa only [comap_map_eq_of_injective e.injective] using h.comap (e : M →ₗ[R] P)

/-- Linear equivalences preserve and reflect saturated submodules. -/
@[simp, grind =]
theorem isSaturated_map_equiv_iff (N : Submodule R M) (e : M ≃ₗ[R] P) :
    (N.map (e : M →ₗ[R] P)).IsSaturated ↔ N.IsSaturated :=
  isSaturatedBy_map_equiv_iff N R⁰ e

/-- The supremum of a nonempty directed family of `S`-saturated submodules is `S`-saturated. -/
theorem isSaturatedBy_iSup_of_directed {ι : Sort*} [Nonempty ι] {N : ι → Submodule R M}
    {S : Submonoid R} (hdir : Directed (· ≤ ·) N) (hN : ∀ i, (N i).IsSaturatedBy S) :
    (⨆ i, N i).IsSaturatedBy S := by
  intro s hs m hm
  have hex : ∃ i, s • m ∈ N i := by
    refine iSup_induction N (motive := fun x ↦ ∃ i, x ∈ N i) hm
      (fun i _ hx ↦ ⟨i, hx⟩)
      (let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, zero_mem (N i₀)⟩) ?_
    rintro x y ⟨i, hxi⟩ ⟨j, hyj⟩
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, add_mem (hik hxi) (hjk hyj)⟩
  obtain ⟨i, hi⟩ := hex
  exact mem_iSup_of_mem i (hN i hs hi)

/-- The supremum of a nonempty directed family of saturated submodules is saturated. -/
theorem isSaturated_iSup_of_directed {ι : Sort*} [Nonempty ι] {N : ι → Submodule R M}
    (hdir : Directed (· ≤ ·) N) (hN : ∀ i, (N i).IsSaturated) :
    (⨆ i, N i).IsSaturated :=
  isSaturatedBy_iSup_of_directed hdir hN

end Semiring

section CommSemiring

variable {R M P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P]

/-- The `S`-saturation closure of a submodule `N` of an `R`-module `M` over a commutative semiring
`R`, consisting of all `m : M` such that `s • m ∈ N` for some `s ∈ S`. -/
def saturationBy (N : Submodule R M) (S : Submonoid R) : Submodule R M where
  carrier := {m : M | ∃ s ∈ S, s • m ∈ N}
  zero_mem' := ⟨1, S.one_mem, by simp⟩
  add_mem' := by
    rintro m₁ m₂ ⟨s₁, hs₁, hm₁⟩ ⟨s₂, hs₂, hm₂⟩
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, ?_⟩
    have h₁ : (s₁ * s₂) • m₁ = s₂ • (s₁ • m₁) := by rw [mul_comm, mul_smul]
    have h₂ : (s₁ * s₂) • m₂ = s₁ • (s₂ • m₂) := mul_smul s₁ s₂ m₂
    rw [smul_add, h₁, h₂]
    exact add_mem (N.smul_mem s₂ hm₁) (N.smul_mem s₁ hm₂)
  smul_mem' := by
    rintro r m ⟨s, hs, hm⟩
    refine ⟨s, hs, ?_⟩
    rw [smul_comm]
    exact N.smul_mem r hm

/-- The scalar saturation closure of a submodule `N` with respect to the non-zero-divisors `R⁰`. -/
def saturation (N : Submodule R M) : Submodule R M :=
  N.saturationBy R⁰

/-- Carrier characterization of `Submodule.saturationBy`. -/
theorem saturationBy_def (N : Submodule R M) (S : Submonoid R) :
    (N.saturationBy S : Set M) = {m : M | ∃ s ∈ S, s • m ∈ N} := by
  exact Eq.refl (N.saturationBy S : Set M)

/-- Definitional equation expressing `Submodule.saturation` via `Submodule.saturationBy R⁰`. -/
theorem saturation_def (N : Submodule R M) :
    N.saturation = N.saturationBy R⁰ := by
  exact Eq.refl N.saturation

/-- An element `m : M` belongs to `N.saturationBy S` if and only if `s • m ∈ N` for some
`s ∈ S`. -/
@[simp, grind =]
theorem mem_saturationBy_iff {N : Submodule R M} {S : Submonoid R} {m : M} :
    m ∈ N.saturationBy S ↔ ∃ s ∈ S, s • m ∈ N :=
  Iff.rfl

/-- An element `m : M` belongs to `N.saturation` if and only if `s • m ∈ N` for some
non-zero-divisor `s ∈ R⁰`. -/
@[simp, grind =]
theorem mem_saturation_iff {N : Submodule R M} {m : M} :
    m ∈ N.saturation ↔ ∃ s ∈ R⁰, s • m ∈ N :=
  Iff.rfl

/-- Every submodule is contained in its `S`-saturation. -/
theorem le_saturationBy (N : Submodule R M) (S : Submonoid R) :
    N ≤ N.saturationBy S :=
  fun m hm ↦ ⟨1, S.one_mem, by simpa only [one_smul] using hm⟩

/-- Every submodule is contained in its saturation. -/
theorem le_saturation (N : Submodule R M) : N ≤ N.saturation :=
  N.le_saturationBy R⁰

/-- `Submodule.saturationBy` is monotone in the submodule argument. -/
theorem saturationBy_mono {N₁ N₂ : Submodule R M} {S : Submonoid R} (h : N₁ ≤ N₂) :
    N₁.saturationBy S ≤ N₂.saturationBy S :=
  fun _ ⟨s, hs, hm⟩ ↦ ⟨s, hs, h hm⟩

/-- `Submodule.saturation` is monotone in the submodule argument. -/
theorem saturation_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    N₁.saturation ≤ N₂.saturation :=
  saturationBy_mono h

/-- `Submodule.saturationBy` commutes with images along linear equivalences. -/
theorem map_equiv_saturationBy (N : Submodule R M) (S : Submonoid R) (e : M ≃ₗ[R] P) :
    (N.saturationBy S).map (e : M →ₗ[R] P) = (N.map (e : M →ₗ[R] P)).saturationBy S := by
  ext p
  simp only [mem_map_equiv, mem_saturationBy_iff, ← map_smul]

/-- `Submodule.saturation` commutes with images along linear equivalences. -/
theorem map_equiv_saturation (N : Submodule R M) (e : M ≃ₗ[R] P) :
    N.saturation.map (e : M →ₗ[R] P) = (N.map (e : M →ₗ[R] P)).saturation :=
  map_equiv_saturationBy N R⁰ e

/-- The `S`-saturation of any submodule is `S`-saturated. -/
@[simp]
theorem isSaturatedBy_saturationBy (N : Submodule R M) (S : Submonoid R) :
    (N.saturationBy S).IsSaturatedBy S := by
  rintro s hs m ⟨t, ht, htm⟩
  exact ⟨t * s, S.mul_mem ht hs, by rwa [mul_smul]⟩

/-- The saturation of any submodule is saturated. -/
@[simp]
theorem isSaturated_saturation (N : Submodule R M) : N.saturation.IsSaturated :=
  N.isSaturatedBy_saturationBy R⁰

/-- Universal property of `S`-saturation as the least `S`-saturated submodule containing `N`. -/
theorem saturationBy_le_iff {N L : Submodule R M} {S : Submonoid R} (hL : L.IsSaturatedBy S) :
    N.saturationBy S ≤ L ↔ N ≤ L :=
  ⟨fun h ↦ (N.le_saturationBy S).trans h, fun h _ ⟨_, hs, hm⟩ ↦ hL hs (h hm)⟩

/-- Universal property of `Submodule.saturation` as the least saturated submodule containing `N`. -/
theorem saturation_le_iff {N L : Submodule R M} (hL : L.IsSaturated) :
    N.saturation ≤ L ↔ N ≤ L :=
  saturationBy_le_iff hL

/-- `Submodule.saturationBy` is idempotent. -/
@[simp, grind =]
theorem saturationBy_saturationBy (N : Submodule R M) (S : Submonoid R) :
    (N.saturationBy S).saturationBy S = N.saturationBy S :=
  le_antisymm ((saturationBy_le_iff (N.isSaturatedBy_saturationBy S)).mpr le_rfl)
    ((N.saturationBy S).le_saturationBy S)

/-- `Submodule.saturation` is idempotent. -/
@[simp, grind =]
theorem saturation_saturation (N : Submodule R M) :
    N.saturation.saturation = N.saturation :=
  N.saturationBy_saturationBy R⁰

/-- A submodule is `S`-saturated if and only if it equals its `S`-saturation. -/
theorem isSaturatedBy_iff_saturationBy_eq_self {N : Submodule R M} {S : Submonoid R} :
    N.IsSaturatedBy S ↔ N.saturationBy S = N :=
  ⟨fun h ↦ le_antisymm ((saturationBy_le_iff h).mpr le_rfl) (N.le_saturationBy S),
    fun h ↦ h ▸ N.isSaturatedBy_saturationBy S⟩

/-- A submodule is saturated if and only if it equals its saturation. -/
theorem isSaturated_iff_saturation_eq_self {N : Submodule R M} :
    N.IsSaturated ↔ N.saturation = N :=
  isSaturatedBy_iff_saturationBy_eq_self

/-- `Submodule.saturationBy` preserves binary intersections. -/
@[simp, grind =]
theorem saturationBy_inf (N₁ N₂ : Submodule R M) (S : Submonoid R) :
    (N₁ ⊓ N₂).saturationBy S = N₁.saturationBy S ⊓ N₂.saturationBy S := by
  refine le_antisymm
    (le_inf (saturationBy_mono inf_le_left) (saturationBy_mono inf_le_right)) ?_
  rintro m ⟨⟨s₁, hs₁, hm₁⟩, ⟨s₂, hs₂, hm₂⟩⟩
  refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, ?_, ?_⟩
  · have h₁ : (s₁ * s₂) • m = s₂ • (s₁ • m) := by rw [mul_comm, mul_smul]
    rw [h₁]
    exact N₁.smul_mem s₂ hm₁
  · rw [mul_smul]
    exact N₂.smul_mem s₁ hm₂

/-- `Submodule.saturation` preserves binary intersections. -/
@[simp, grind =]
theorem saturation_inf (N₁ N₂ : Submodule R M) :
    (N₁ ⊓ N₂).saturation = N₁.saturation ⊓ N₂.saturation :=
  saturationBy_inf N₁ N₂ R⁰

/-- The `S`-saturation of `⊤` is `⊤`. -/
@[simp, grind =]
theorem saturationBy_top (S : Submonoid R) :
    (⊤ : Submodule R M).saturationBy S = ⊤ :=
  top_unique ((⊤ : Submodule R M).le_saturationBy S)

/-- The saturation of `⊤` is `⊤`. -/
@[simp, grind =]
theorem saturation_top : (⊤ : Submodule R M).saturation = ⊤ :=
  saturationBy_top R⁰

/-- The `S`-saturation of `⊥` is the `S`-torsion submodule `Submodule.torsion' R M S`. -/
@[simp, grind =]
theorem saturationBy_bot_eq_torsion' (S : Submonoid R) :
    (⊥ : Submodule R M).saturationBy S = Submodule.torsion' R M S := by
  ext m
  simp [Subtype.exists, Submonoid.smul_def]

/-- The saturation of `⊥` is the torsion submodule `Submodule.torsion R M`. -/
@[simp, grind =]
theorem saturation_bot_eq_torsion :
    (⊥ : Submodule R M).saturation = Submodule.torsion R M :=
  saturationBy_bot_eq_torsion' R⁰

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring, the `S`-saturation of `N` is the preimage under `N.mkQ` of the
`S`-torsion submodule `Submodule.torsion' R (M ⧸ N) S`. -/
theorem saturationBy_eq_comap_mkQ_torsion' (N : Submodule R M) (S : Submonoid R) :
    N.saturationBy S = (Submodule.torsion' R (M ⧸ N) S).comap N.mkQ := by
  ext m
  simp only [mem_saturationBy_iff, mem_comap, mkQ_apply, mem_torsion'_iff, Subtype.exists,
    exists_prop, Submonoid.smul_def, ← Quotient.mk_smul, Quotient.mk_eq_zero]

/-- Over a commutative ring, the saturation of `N` is the preimage under `N.mkQ` of the torsion
submodule `Submodule.torsion R (M ⧸ N)`. -/
theorem saturation_eq_comap_mkQ_torsion (N : Submodule R M) :
    N.saturation = (Submodule.torsion R (M ⧸ N)).comap N.mkQ :=
  N.saturationBy_eq_comap_mkQ_torsion' R⁰

/-- Over a commutative ring, `N` is `S`-saturated in `M` if and only if the `S`-torsion submodule
of the quotient `M ⧸ N` is trivial. -/
theorem isSaturatedBy_iff_torsion'_quotient_eq_bot (N : Submodule R M) (S : Submonoid R) :
    N.IsSaturatedBy S ↔ Submodule.torsion' R (M ⧸ N) S = ⊥ := by
  calc
    N.IsSaturatedBy S ↔ N.saturationBy S = N := isSaturatedBy_iff_saturationBy_eq_self
    _ ↔ (Submodule.torsion' R (M ⧸ N) S).comap N.mkQ =
          (⊥ : Submodule R (M ⧸ N)).comap N.mkQ := by
        rw [saturationBy_eq_comap_mkQ_torsion', comap_bot, ker_mkQ]
    _ ↔ Submodule.torsion' R (M ⧸ N) S = ⊥ :=
        (comap_injective_of_surjective N.mkQ_surjective).eq_iff

/-- Over a commutative ring, `N` is saturated in `M` if and only if the torsion submodule of the
quotient `M ⧸ N` is trivial. -/
theorem isSaturated_iff_torsion_quotient_eq_bot (N : Submodule R M) :
    N.IsSaturated ↔ Submodule.torsion R (M ⧸ N) = ⊥ :=
  N.isSaturatedBy_iff_torsion'_quotient_eq_bot R⁰

end CommRing

section IsDomain

variable {R M : Type*} [Ring R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- Over a domain, a submodule `N` is saturated if and only if `c • m ∈ N` implies `m ∈ N` for
every nonzero scalar `c ≠ 0`. -/
theorem isSaturated_iff_forall_ne_zero {N : Submodule R M} :
    N.IsSaturated ↔ ∀ ⦃c : R⦄, c ≠ 0 → ∀ ⦃m : M⦄, c • m ∈ N → m ∈ N := by
  simp only [isSaturated_def, isSaturatedBy_def, mem_nonZeroDivisors_iff_ne_zero]

/-- Over a domain, a submodule `N` is saturated in `M` if and only if the quotient module `M ⧸ N`
is torsion-free. -/
theorem isSaturated_iff_isTorsionFree_quotient {N : Submodule R M} :
    N.IsSaturated ↔ Module.IsTorsionFree R (M ⧸ N) := by
  rw [isSaturated_iff_forall_ne_zero]
  refine ⟨fun h ↦ Submodule.isTorsionFree_quotient_iff.mpr fun c z hc hcz ↦ h hc.ne_zero hcz,
    fun h ↦ ?_⟩
  intro c hc m hcm
  have hq : c • N.mkQ m = 0 := by
    rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero]
    exact hcm
  have hm0 : N.mkQ m = 0 := (smul_eq_zero.mp hq).resolve_left hc
  rwa [mkQ_apply, Quotient.mk_eq_zero] at hm0

end IsDomain

section PID

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- Over a principal ideal domain, a submodule `N` of a torsion-free module `M` with finitely
generated quotient `M ⧸ N` is saturated if and only if `N` admits a complementary submodule. -/
theorem isSaturated_iff_exists_isCompl (N : Submodule R M) [Module.Finite R (M ⧸ N)] :
    N.IsSaturated ↔ ∃ T : Submodule R M, IsCompl N T :=
  isSaturated_iff_isTorsionFree_quotient.trans
    (exists_isCompl_iff_isTorsionFree_quotient N).symm

end PID

section Witnesses

/-- Positive non-vacuity witness on the nontrivial carrier `ℤ`: the ideal `3ℤ` viewed as a
`ℤ`-submodule of `ℤ` is proper, nonzero, and saturated with respect to `Submonoid.powers 2`. -/
theorem exists_isSaturatedBy_int :
    ∃ (N : Submodule ℤ ℤ) (S : Submonoid ℤ),
      N ≠ ⊥ ∧ N ≠ ⊤ ∧ (2 : ℤ) ∈ S ∧ N.IsSaturatedBy S := by
  let N : Submodule ℤ ℤ := Ideal.span {(3 : ℤ)}
  let S : Submonoid ℤ := Submonoid.powers (2 : ℤ)
  refine ⟨N, S, ?_, ?_, Submonoid.mem_powers (2 : ℤ), ?_⟩
  · intro hbot
    have h3 : (3 : ℤ) ∈ N := Ideal.subset_span rfl
    rw [hbot, mem_bot] at h3
    omega
  · intro htop
    have h1 : (1 : ℤ) ∈ N := htop.symm ▸ mem_top
    dsimp only [N] at h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨k, hk⟩ := h1
    omega
  · rintro s ⟨k, rfl⟩ m hm
    dsimp only [N] at hm ⊢
    rw [smul_eq_mul, Ideal.mem_span_singleton] at hm
    rw [Ideal.mem_span_singleton]
    induction k generalizing m with
    | zero => simpa using hm
    | succ k ih =>
      rw [pow_succ', mul_assoc] at hm
      have h2 : (3 : ℤ) ∣ (2 : ℤ) ^ k * m := by
        obtain ⟨q, hq⟩ := hm
        exact ⟨2 * q - (2 : ℤ) ^ k * m, by omega⟩
      exact ih h2

/-- Negative non-tautology witness on the nontrivial carrier `ℤ`: the ideal `2ℤ` viewed as a
`ℤ`-submodule of `ℤ` is not saturated with respect to `Submonoid.powers 2`, and its
`Submonoid.powers 2`-saturation is `⊤`. -/
theorem exists_not_isSaturatedBy_int :
    ∃ (N : Submodule ℤ ℤ) (S : Submonoid ℤ),
      ¬ N.IsSaturatedBy S ∧ N.saturationBy S = ⊤ := by
  let N : Submodule ℤ ℤ := Ideal.span {(2 : ℤ)}
  let S : Submonoid ℤ := Submonoid.powers (2 : ℤ)
  refine ⟨N, S, ?_, ?_⟩
  · intro hsat
    have hmem2 : (2 : ℤ) • (1 : ℤ) ∈ N := by
      rw [smul_eq_mul, mul_one]
      exact Ideal.subset_span rfl
    have hmem1 : (1 : ℤ) ∈ N := hsat (Submonoid.mem_powers (2 : ℤ)) hmem2
    dsimp only [N] at hmem1
    rw [Ideal.mem_span_singleton] at hmem1
    obtain ⟨k, hk⟩ := hmem1
    omega
  · rw [eq_top_iff']
    intro m
    rw [mem_saturationBy_iff]
    refine ⟨2, Submonoid.mem_powers (2 : ℤ), ?_⟩
    dsimp only [N]
    rw [smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨m, rfl⟩

/-- Positive non-vacuity witness on the nontrivial carrier `ℤ`: the zero submodule `⊥` of `ℤ` is
saturated. -/
theorem exists_isSaturated_int : ∃ N : Submodule ℤ ℤ, N.IsSaturated := by
  refine ⟨⊥, isSaturated_iff_forall_ne_zero.mpr fun c hc m hm ↦ ?_⟩
  rw [mem_bot, smul_eq_mul, mul_eq_zero] at hm
  exact (mem_bot ℤ).mpr (hm.resolve_left hc)

/-- Negative non-tautology witness on the nontrivial carrier `ℤ`: the ideal `2ℤ` viewed as a
`ℤ`-submodule of `ℤ` is not saturated, and its saturation is `⊤`. -/
theorem exists_not_isSaturated_int :
    ∃ N : Submodule ℤ ℤ, ¬ N.IsSaturated ∧ N.saturation = ⊤ := by
  let N : Submodule ℤ ℤ := Ideal.span {(2 : ℤ)}
  refine ⟨N, ?_, ?_⟩
  · intro hsat
    have hmem2 : (2 : ℤ) • (1 : ℤ) ∈ N := by
      rw [smul_eq_mul, mul_one]
      exact Ideal.subset_span rfl
    have hmem1 : (1 : ℤ) ∈ N :=
      isSaturated_iff_forall_ne_zero.mp hsat (by decide : (2 : ℤ) ≠ 0) hmem2
    dsimp only [N] at hmem1
    rw [Ideal.mem_span_singleton] at hmem1
    obtain ⟨k, hk⟩ := hmem1
    omega
  · rw [eq_top_iff']
    intro m
    rw [mem_saturation_iff]
    refine ⟨2, mem_nonZeroDivisors_of_ne_zero (by decide), ?_⟩
    dsimp only [N]
    rw [Ideal.mem_span_singleton]
    exact ⟨m, rfl⟩

end Witnesses

end Submodule
