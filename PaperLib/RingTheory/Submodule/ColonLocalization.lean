module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Ideal
public import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Fraction Membership and Colon Ideals under Module Localization

This module develops fraction and image membership criteria for localized submodules
`Submodule.localized'`, compatibility of ideal radicals and full-module colon ideals
`(P.colon Set.univ)` with ring and module localization (including equality for finitely generated
modules), colon ideals of contracted submodules along localization maps, disjointness criteria from
the localizing submonoid, and concrete non-vacuity witnesses on `ℤ` localized at powers of `3`.

## Main declarations

- `Ideal.disjoint_radical_iff`: `I.radical` is disjoint from a submonoid `U` if and only if `I` is
  disjoint from `U`.
- `Submodule.localized'_radical_eq`: localizing `I.radical` along `Algebra.linearMap R S` commutes
  with `Ideal.radical`.
- `Submodule.mk'_mem_localized'_of_mem`, `Submodule.apply_mem_localized'_of_mem`,
  `Submodule.apply_mem_localized'_iff`, `Submodule.localized'_eq_top_iff`: fraction membership,
  image membership, and `⊤`-characterization for `P.localized' S U f`.
- `Submodule.localized'_colon_univ_le`, `Submodule.colon_univ_localized'`,
  `Submodule.localized'_radical_colon_univ_le`, `Submodule.radical_colon_univ_localized'`:
  comparison and `[Module.Finite R M]` commutation of `(P.colon Set.univ)` and its radical with
  localization.
- `Submodule.disjoint_colon_univ_of_localized'_ne_top`,
  `Submodule.localized'_ne_top_iff_disjoint_colon_univ_of_finite`: disjointness of
  `P.colon Set.univ` from `U` when `P.localized' S U f ≠ ⊤`, and equivalence under
  `[Module.Finite R M]`.
- `Submodule.colon_univ_comap_restrictScalars`,
  `Submodule.radical_colon_univ_comap_restrictScalars`,
  `Submodule.disjoint_colon_univ_comap_restrictScalars_of_ne_top`: colon ideal, radical, and
  submonoid-disjointness identities for contractions `(Q'.restrictScalars R).comap f`.
- `Submodule.localized_span_two_powers_three_ne_top`,
  `Submodule.localized_span_three_powers_three_eq_top`: concrete `ℤ`-witnesses localized at
  `Submonoid.powers (3 : ℤ)`.

## References

* Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
  *$\phi$-$\delta$-$S$-primary submodule*, arXiv:2307.16175 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-- Over a commutative semiring `R`, the radical `I.radical` of an ideal `I` is disjoint from a
multiplicative submonoid `U` if and only if `I` itself is disjoint from `U`. -/
theorem Ideal.disjoint_radical_iff {R : Type*} [CommSemiring R] {I : Ideal R} {U : Submonoid R} :
    Disjoint (I.radical : Set R) (U : Set R) ↔ Disjoint (I : Set R) (U : Set R) := by
  refine ⟨fun h ↦ h.mono_left Ideal.le_radical, fun h ↦ ?_⟩
  rw [Set.disjoint_left] at h ⊢
  rintro r ⟨n, hrn⟩ hrU
  exact h hrn (U.pow_mem hrU n)

namespace Submodule

section RadicalLocalization

/-- Over a commutative semiring `R` with `S` a localization at `U`, localizing the radical
`I.radical` of an ideal `I` along `Algebra.linearMap R S` coincides with the radical of the
localized ideal `I.localized' S U (Algebra.linearMap R S)`. -/
theorem localized'_radical_eq {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (U : Submonoid R) [IsLocalization U S] (I : Ideal R) :
    I.radical.localized' S U (Algebra.linearMap R S) =
      Ideal.radical (I.localized' S U (Algebra.linearMap R S)) := by
  rw [Ideal.localized'_eq_map S U I.radical, Ideal.localized'_eq_map S U I,
    IsLocalization.map_radical U S I]

end RadicalLocalization

section FractionMembership

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N] {U : Submonoid R}
  [IsLocalization U S] {f : M →ₗ[R] N} [IsLocalizedModule U f]

/-- If `x ∈ P` for an `R`-submodule `P` of `M`, then every fraction `IsLocalizedModule.mk' f x u`
with denominator `u : U` belongs to `P.localized' S U f`. -/
theorem mk'_mem_localized'_of_mem {P : Submodule R M} {x : M} (hx : x ∈ P) (u : U) :
    IsLocalizedModule.mk' f x u ∈ P.localized' S U f :=
  ⟨x, hx, u, rfl⟩

/-- If `x ∈ P` for an `R`-submodule `P` of `M`, then `f x` belongs to `P.localized' S U f`. -/
theorem apply_mem_localized'_of_mem {P : Submodule R M} {x : M} (hx : x ∈ P) :
    f x ∈ P.localized' S U f := by
  rw [← IsLocalizedModule.mk'_one U f x]
  exact mk'_mem_localized'_of_mem hx 1

/-- The image `f x` of `x : M` under a module localization map `f` belongs to `P.localized' S U f`
if and only if `(v : R) • x ∈ P` for some `v : U`. -/
theorem apply_mem_localized'_iff {P : Submodule R M} {x : M} :
    f x ∈ P.localized' S U f ↔ ∃ v : U, (v : R) • x ∈ P := by
  simpa only [Submonoid.smul_def] using map_mem_localized'_iff S P U f x

/-- The localized submodule `P.localized' S U f` equals `⊤` if and only if for every `x : M` there
exists `v : U` with `(v : R) • x ∈ P`. -/
theorem localized'_eq_top_iff {P : Submodule R M} :
    P.localized' S U f = ⊤ ↔ ∀ x : M, ∃ v : U, (v : R) • x ∈ P := by
  rw [eq_top_iff]
  refine ⟨fun h x ↦ apply_mem_localized'_iff.mp (h trivial), fun h y _ ↦ ?_⟩
  obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f y
  exact (mk'_mem_localized'_iff S P U f x u).mpr (by simpa only [Submonoid.smul_def] using h x)

/-- Localizing the colon ideal `P.colon Set.univ` along `Algebra.linearMap R S` is contained in the
colon ideal `(P.localized' S U f).colon Set.univ` of the localized submodule. -/
theorem localized'_colon_univ_le (P : Submodule R M) :
    (P.colon Set.univ).localized' S U (Algebra.linearMap R S) ≤
      (P.localized' S U f).colon Set.univ := by
  rw [Ideal.localized'_eq_map S U, Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, mem_colon]
  intro y _
  obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f y
  dsimp only [Function.uncurry_apply_pair]
  rw [algebraMap_smul, ← IsLocalizedModule.mk'_smul]
  exact mk'_mem_localized'_of_mem (mem_colon.mp hr x (Set.mem_univ x)) u

private lemma exists_mul_smul_mem_of_fg {P Q : Submodule R M} (hQ : Q.FG) {r : R}
    (hr : ∀ x ∈ Q, f (r • x) ∈ P.localized' S U f) :
    ∃ v : U, ∀ x ∈ Q, ((v : R) * r) • x ∈ P := by
  induction Q, hQ using fg_induction with
  | singleton x =>
    obtain ⟨v, hv⟩ := apply_mem_localized'_iff.mp (hr x (mem_span_singleton_self x))
    refine ⟨v, fun y hy ↦ ?_⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
    rw [mul_smul, smul_comm r c x, smul_comm (v : R) c (r • x)]
    exact P.smul_mem c hv
  | sup Q₁ Q₂ _ _ ih₁ ih₂ =>
    obtain ⟨v₁, hv₁⟩ := ih₁ fun x hx ↦ hr x (mem_sup_left hx)
    obtain ⟨v₂, hv₂⟩ := ih₂ fun x hx ↦ hr x (mem_sup_right hx)
    refine ⟨v₂ * v₁, fun x hx ↦ ?_⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_sup.mp hx
    have h₁ : (((v₂ * v₁ : U) : R) * r) • x₁ = (v₂ : R) • ((v₁ : R) * r) • x₁ := by
      rw [Submonoid.coe_mul, mul_assoc, mul_smul]
    have h₂ : (((v₂ * v₁ : U) : R) * r) • x₂ = (v₁ : R) • ((v₂ : R) * r) • x₂ := by
      rw [Submonoid.coe_mul, mul_comm (v₂ : R) (v₁ : R), mul_assoc, mul_smul]
    rw [smul_add, h₁, h₂]
    exact add_mem (P.smul_mem (v₂ : R) (hv₁ x₁ hx₁)) (P.smul_mem (v₁ : R) (hv₂ x₂ hx₂))

variable (S f) in
/-- When `M` is a finitely generated `R`-module, the colon ideal
`(P.localized' S U f).colon Set.univ` of a localized submodule equals the localization of
`P.colon Set.univ`. -/
@[simp]
theorem colon_univ_localized' [Module.Finite R M] (P : Submodule R M) :
    (P.localized' S U f).colon Set.univ =
      (P.colon Set.univ).localized' S U (Algebra.linearMap R S) := by
  refine le_antisymm ?_ (localized'_colon_univ_le P)
  intro s hs
  obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq U s
  have hfg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  have hr : ∀ x ∈ (⊤ : Submodule R M), f (r • x) ∈ P.localized' S U f := by
    intro x _
    have hmem : IsLocalization.mk' S r u • f x ∈ P.localized' S U f :=
      mem_colon.mp hs (f x) (Set.mem_univ (f x))
    rw [← IsLocalizedModule.mk'_one U f x, IsLocalizedModule.mk'_smul_mk' S, mul_one,
      IsLocalizedModule.mk'_mem_iff f] at hmem
    exact hmem
  obtain ⟨v, hv⟩ := exists_mul_smul_mem_of_fg hfg hr
  have hvr : (v : R) * r ∈ P.colon Set.univ :=
    mem_colon.mpr fun x _ ↦ hv x trivial
  rw [Ideal.localized'_eq_map S U, IsLocalization.mk'_mem_map_algebraMap_iff U]
  exact ⟨v, v.property, hvr⟩

/-- Localizing the radical `(P.colon Set.univ).radical` is always contained in the radical
`((P.localized' S U f).colon Set.univ).radical`. -/
theorem localized'_radical_colon_univ_le (P : Submodule R M) :
    (P.colon Set.univ).radical.localized' S U (Algebra.linearMap R S) ≤
      ((P.localized' S U f).colon Set.univ).radical := by
  rw [localized'_radical_eq S U]
  exact Ideal.radical_mono (localized'_colon_univ_le P)

variable (S f) in
/-- When `M` is a finitely generated `R`-module, the radical of
`(P.localized' S U f).colon Set.univ` equals the localization of `(P.colon Set.univ).radical`. -/
theorem radical_colon_univ_localized' [Module.Finite R M] (P : Submodule R M) :
    ((P.localized' S U f).colon Set.univ).radical =
      (P.colon Set.univ).radical.localized' S U (Algebra.linearMap R S) := by
  rw [colon_univ_localized' S f P, localized'_radical_eq S U]

/-- If the localized submodule `P.localized' S U f` is proper (`≠ ⊤`), then the colon ideal
`P.colon Set.univ` is disjoint from the localizing submonoid `U`. -/
theorem disjoint_colon_univ_of_localized'_ne_top {P : Submodule R M}
    (h : P.localized' S U f ≠ ⊤) :
    Disjoint (P.colon Set.univ : Set R) (U : Set R) := by
  rw [Set.disjoint_left]
  intro u huP huU
  refine h (localized'_eq_top_iff.mpr fun x ↦ ?_)
  exact ⟨⟨u, huU⟩, mem_colon.mp huP x (Set.mem_univ x)⟩

variable (S f) in
/-- When `M` is a finitely generated `R`-module, the localized submodule `P.localized' S U f` is
proper (`≠ ⊤`) if and only if `P.colon Set.univ` is disjoint from `U`. -/
theorem localized'_ne_top_iff_disjoint_colon_univ_of_finite [Module.Finite R M]
    {P : Submodule R M} :
    P.localized' S U f ≠ ⊤ ↔ Disjoint (P.colon Set.univ : Set R) (U : Set R) := by
  refine ⟨disjoint_colon_univ_of_localized'_ne_top, fun hdisj htop ↦ ?_⟩
  have hcolon_top : (P.localized' S U f).colon Set.univ = ⊤ := by
    rw [htop, top_colon]
  rw [colon_univ_localized' S f P, Ideal.localized'_eq_map S U] at hcolon_top
  exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint U S (P.colon Set.univ)).mpr
    hdisj.symm hcolon_top

end FractionMembership

section ContractionColon

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N]

/-- Given a ring localization `S` of `R` at `U`, a module localization map `f : M →ₗ[R] N` at `U`,
and an `S`-submodule `Q'` of `N`, the colon ideal of the contraction
`(Q'.restrictScalars R).comap f` over `R` equals the preimage `(Q'.colon Set.univ).comap` along
`algebraMap R S`. -/
theorem colon_univ_comap_restrictScalars (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] (Q' : Submodule S N) :
    ((Q'.restrictScalars R).comap f).colon Set.univ =
      (Q'.colon Set.univ).comap (algebraMap R S) := by
  ext r
  simp only [mem_colon, Set.mem_univ, true_implies, mem_comap, restrictScalars_mem, Ideal.mem_comap]
  refine ⟨fun hr y ↦ ?_, fun hr x ↦ ?_⟩
  · obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f y
    dsimp only [Function.uncurry_apply_pair]
    rw [algebraMap_smul, ← IsLocalizedModule.mk'_smul, IsLocalizedModule.mk'_mem_iff f]
    exact hr x
  · rw [map_smul, ← algebraMap_smul S]
    exact hr (f x)

/-- Given a ring localization `S` of `R` at `U` and a module localization map `f : M →ₗ[R] N` at
`U`, the radical of the colon ideal of `(Q'.restrictScalars R).comap f` equals the preimage of
`(Q'.colon Set.univ).radical` along `algebraMap R S`. -/
theorem radical_colon_univ_comap_restrictScalars (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] (Q' : Submodule S N) :
    (((Q'.restrictScalars R).comap f).colon Set.univ).radical =
      (Q'.colon Set.univ).radical.comap (algebraMap R S) := by
  rw [colon_univ_comap_restrictScalars U f Q', Ideal.comap_radical]

/-- If `Q'` is a proper `S`-submodule of `N` (`Q' ≠ ⊤`), then the colon ideal of its contraction
`(Q'.restrictScalars R).comap f` along a localization map `f` at `U` is disjoint from `U`. -/
theorem disjoint_colon_univ_comap_restrictScalars_of_ne_top (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] {Q' : Submodule S N} (hQ' : Q' ≠ ⊤) :
    Disjoint ((((Q'.restrictScalars R).comap f).colon Set.univ) : Set R) (U : Set R) := by
  have hne : Q'.colon Set.univ ≠ ⊤ := by
    rwa [ne_eq, colon_eq_top_iff_subset, Set.univ_subset_iff, coe_eq_univ]
  rw [colon_univ_comap_restrictScalars U f Q']
  exact ((IsLocalization.disjoint_under_iff U S (Q'.colon Set.univ)).mpr hne).symm

end ContractionColon

section IntWitnesses

private lemma localized_eq_top_iff_aux {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {U : Submonoid R} {P : Submodule R M} :
    P.localized U = ⊤ ↔ ∀ x : M, ∃ v : U, (v : R) • x ∈ P :=
  localized'_eq_top_iff

private lemma localized_ne_top_iff_disjoint_colon_univ_of_finite_aux {R M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M] {U : Submonoid R}
    {P : Submodule R M} :
    P.localized U ≠ ⊤ ↔ Disjoint (P.colon Set.univ : Set R) (U : Set R) :=
  localized'_ne_top_iff_disjoint_colon_univ_of_finite (Localization U)
    (LocalizedModule.mkLinearMap U M)

/-- Localizing the ideal `2ℤ` (viewed as a `ℤ`-submodule of `ℤ`) at the multiplicative submonoid
`Submonoid.powers (3 : ℤ)` yields a proper submodule (`≠ ⊤`), witnessing non-vacuity of properness
and submonoid-disjointness criteria under localization. -/
theorem localized_span_two_powers_three_ne_top :
    (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (3 : ℤ)) ≠ ⊤ := by
  rw [localized_ne_top_iff_disjoint_colon_univ_of_finite_aux, colon_univ, Set.disjoint_left]
  rintro r hr ⟨n, rfl⟩
  dsimp only at hr
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hr
  obtain ⟨k, hk⟩ := hr
  have hodd : ∀ m : ℕ, ∃ q : ℤ, (3 : ℤ) ^ m = 2 * q + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨3 * q + 1, by rw [pow_succ, hq]; ring⟩
  obtain ⟨q, hq⟩ := hodd n
  omega

/-- Localizing the ideal `3ℤ` (viewed as a `ℤ`-submodule of `ℤ`) at the multiplicative submonoid
`Submonoid.powers (3 : ℤ)` yields the full localized module `⊤`, witnessing sharpness when the
submodule meets the localizing submonoid. -/
theorem localized_span_three_powers_three_eq_top :
    (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (3 : ℤ)) = ⊤ := by
  rw [localized_eq_top_iff_aux]
  intro x
  refine ⟨⟨3, Submonoid.mem_powers (3 : ℤ)⟩, ?_⟩
  rw [smul_eq_mul, Ideal.mem_span_singleton]
  exact dvd_mul_right 3 x

end IntWitnesses

end Submodule
