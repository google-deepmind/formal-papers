module

public import PaperLib.RingTheory.Submodule.ColonLocalization
public import PaperLib.RingTheory.Submodule.Prime

import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Localization, Contraction, and Poset Correspondences for Primary, Prime, and Semiprime Submodules

For a module `M` over a commutative semiring `R`, a multiplicative submonoid `U : Submonoid R`, a
ring localization `S` of `R` at `U`, and a module localization map `f : M →ₗ[R] N` at `U`, this
module establishes the saturation, localization, contraction, and inclusion-preserving poset order
isomorphism theorems for primary submodules (`Submodule.IsPrimary`), prime submodules
(`Submodule.IsPrime`), and semiprime submodules (`Submodule.IsSemiprime`).

Crucially, when a primary submodule `Q` satisfies
`Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)` (or when a prime submodule `P`
satisfies `Disjoint (P.colon Set.univ : Set R) (U : Set R)`), `U`-saturation along `f` upgrades
the radical-colon inclusion to the exact equality
`((Q.localized' S U f).colon Set.univ).radical =
  (Q.colon Set.univ).radical.localized' S U (Algebra.linearMap R S)` and the prime-colon inclusion
to `(P.localized' S U f).colon Set.univ =
  (P.colon Set.univ).localized' S U (Algebra.linearMap R S)` with no finite-generation assumption
on `M`.

## Main declarations

- `Submodule.localized'_comap_restrictScalars`: localizing the contraction
  `(Q'.restrictScalars R).comap f` recovers `Q'`.
- `Submodule.IsPrimary.mk'_mem_localized'_iff`, `Submodule.IsPrimary.apply_mem_localized'_iff`,
  `Submodule.IsPrimary.comap_restrictScalars_localized'_eq`: `U`-saturation of primary submodules
  whose radical colon ideal is disjoint from `U`.
- `Submodule.IsPrimary.localized'_ne_top_of_disjoint_radical_colon_univ`,
  `Submodule.IsPrimary.localized'_ne_top_iff_disjoint_radical_colon_univ`,
  `Submodule.IsPrimary.localized'_ne_top_iff_disjoint_colon_univ`,
  `Submodule.IsPrimary.isPrimary_localized'`,
  `Submodule.IsPrimary.radical_colon_univ_localized'_eq`: properness criteria, primary
  preservation, and finiteness-free radical-colon commutation under localization.
- `Submodule.IsPrimary.comap_restrictScalars`,
  `Submodule.IsPrimary.disjoint_radical_colon_univ_comap_restrictScalars`,
  `Submodule.primaryLocalizedOrderIso`: contraction of primary submodules and canonical poset
  order isomorphism between primary submodules of `M` with radical colon disjoint from `U` and
  primary submodules of `N`.
- `Submodule.IsPrime.mk'_mem_localized'_iff`, `Submodule.IsPrime.apply_mem_localized'_iff`,
  `Submodule.IsPrime.comap_restrictScalars_localized'_eq`,
  `Submodule.IsPrime.localized'_ne_top_iff_disjoint_colon_univ`,
  `Submodule.IsPrime.isPrime_localized'`, `Submodule.IsPrime.colon_univ_localized'_eq`,
  `Submodule.IsPrime.comap_restrictScalars`,
  `Submodule.IsPrime.disjoint_colon_univ_comap_restrictScalars`,
  `Submodule.primeLocalizedOrderIso`: saturation, localization, finiteness-free colon commutation,
  contraction, and poset order isomorphism for prime submodules.
- `Submodule.IsSemiprime.comap_restrictScalars`,
  `Submodule.IsSemiprime.disjoint_colon_univ_comap_restrictScalars`,
  `Submodule.IsSemiprime.isSemiprime_localized'_of_ne_top`,
  `Submodule.IsSemiprime.isSemiprime_localized'_iff_ne_top`,
  `Submodule.IsSemiprime.isSemiprime_localized'_iff_disjoint_colon_univ`: contraction and
  localization laws for semiprime submodules.
- `Submodule.isPrimary_localized_span_four_powers_three`,
  `Submodule.isPrime_localized_span_two_powers_three`,
  `Submodule.localized_span_two_powers_three_ne_bot`,
  `Submodule.localized_span_two_powers_two_eq_top`,
  `Submodule.not_isPrime_localized_span_two_powers_two`,
  `Submodule.not_isPrimary_localized_span_four_powers_two`: concrete primary, prime, non-collapse,
  and collapse sharpness witnesses in `ℤ` localized at `Submonoid.powers (3 : ℤ)` and
  `Submonoid.powers (2 : ℤ)`.
-/

@[expose] public section

namespace Submodule

/-! ### Localization of contracted submodules -/

section ContractionExtension

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Localizing the contraction `(Q'.restrictScalars R).comap f` of any `S`-submodule `Q'` of `N`
along a module localization map `f : M →ₗ[R] N` at `U` recovers `Q'`. -/
@[simp, grind =]
theorem localized'_comap_restrictScalars (S : Type*) [CommSemiring S] [Algebra R S]
    [Module S N] [IsScalarTower R S N] (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] (Q' : Submodule S N) :
    ((Q'.restrictScalars R).comap f).localized' S U f = Q' :=
  (localized'gi S U f).l_u_eq Q'

end ContractionExtension

/-! ### Primary submodules under localization, contraction, and poset correspondence -/

section PrimaryLocalization

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N] {U : Submonoid R}
  [IsLocalization U S] {f : M →ₗ[R] N} [IsLocalizedModule U f]

/-- If `Q` is a primary `R`-submodule of `M` whose radical colon ideal `(Q.colon Set.univ).radical`
is disjoint from `U`, then a fraction `IsLocalizedModule.mk' f x u` belongs to
`Q.localized' S U f` if and only if `x ∈ Q`. -/
theorem IsPrimary.mk'_mem_localized'_iff {Q : Submodule R M} (hQ : Q.IsPrimary)
    (hdisj : Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)) {x : M} {u : U} :
    IsLocalizedModule.mk' f x u ∈ Q.localized' S U f ↔ x ∈ Q := by
  rw [Submodule.mk'_mem_localized'_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hx ↦ ⟨1, by simpa only [Submonoid.coe_one, one_smul] using hx⟩⟩
  exact (hQ.mem_or_mem hv).resolve_right fun hvrad ↦ Set.disjoint_left.mp hdisj hvrad v.property

/-- If `Q` is a primary `R`-submodule of `M` whose radical colon ideal `(Q.colon Set.univ).radical`
is disjoint from `U`, then `f x ∈ Q.localized' S U f` if and only if `x ∈ Q`. -/
theorem IsPrimary.apply_mem_localized'_iff {Q : Submodule R M} (hQ : Q.IsPrimary)
    (hdisj : Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)) {x : M} :
    f x ∈ Q.localized' S U f ↔ x ∈ Q := by
  rw [← IsLocalizedModule.mk'_one U f x, hQ.mk'_mem_localized'_iff hdisj]

variable (S f) in
/-- Contracting the localized submodule `Q.localized' S U f` of a primary submodule `Q` whose
radical colon ideal is disjoint from `U` recovers `Q`. -/
theorem IsPrimary.comap_restrictScalars_localized'_eq {Q : Submodule R M} (hQ : Q.IsPrimary)
    (hdisj : Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)) :
    ((Q.localized' S U f).restrictScalars R).comap f = Q := by
  ext x
  simp only [mem_comap, restrictScalars_mem]
  exact hQ.apply_mem_localized'_iff hdisj

variable (S f) in
/-- If `Q` is a primary `R`-submodule of `M` whose radical colon ideal is disjoint from `U`, then
the localized submodule `Q.localized' S U f` is proper (`≠ ⊤`). -/
theorem IsPrimary.localized'_ne_top_of_disjoint_radical_colon_univ {Q : Submodule R M}
    (hQ : Q.IsPrimary) (hdisj : Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)) :
    Q.localized' S U f ≠ ⊤ := by
  intro htop
  refine hQ.ne_top ?_
  rw [← hQ.comap_restrictScalars_localized'_eq S f hdisj, htop]
  rfl

variable (S f) in
/-- For a primary `R`-submodule `Q` of `M`, the localized submodule `Q.localized' S U f` is proper
(`≠ ⊤`) if and only if `(Q.colon Set.univ).radical` is disjoint from `U`. -/
theorem IsPrimary.localized'_ne_top_iff_disjoint_radical_colon_univ {Q : Submodule R M}
    (hQ : Q.IsPrimary) :
    Q.localized' S U f ≠ ⊤ ↔ Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R) :=
  ⟨fun hne ↦ Ideal.disjoint_radical_iff.mpr (disjoint_colon_univ_of_localized'_ne_top hne),
    hQ.localized'_ne_top_of_disjoint_radical_colon_univ S f⟩

variable (S f) in
/-- For a primary `R`-submodule `Q` of `M`, the localized submodule `Q.localized' S U f` is proper
(`≠ ⊤`) if and only if `Q.colon Set.univ` is disjoint from `U`. -/
theorem IsPrimary.localized'_ne_top_iff_disjoint_colon_univ {Q : Submodule R M}
    (hQ : Q.IsPrimary) :
    Q.localized' S U f ≠ ⊤ ↔ Disjoint (Q.colon Set.univ : Set R) (U : Set R) := by
  rw [hQ.localized'_ne_top_iff_disjoint_radical_colon_univ S f, Ideal.disjoint_radical_iff]

variable (S f) in
/-- For a primary `R`-submodule `Q` of `M` whose radical colon ideal is disjoint from `U`, the
radical of `(Q.localized' S U f).colon Set.univ` equals the localization of
`(Q.colon Set.univ).radical`, with no finite-generation hypothesis on `M`. -/
theorem IsPrimary.radical_colon_univ_localized'_eq {Q : Submodule R M} (hQ : Q.IsPrimary)
    (hdisj : Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)) :
    ((Q.localized' S U f).colon Set.univ).radical =
      (Q.colon Set.univ).radical.localized' S U (Algebra.linearMap R S) := by
  refine le_antisymm ?_ (localized'_radical_colon_univ_le Q)
  have hnot_all : ¬ ∀ x : M, x ∈ Q := fun hall ↦ hQ.ne_top (eq_top_iff'.mpr hall)
  push Not at hnot_all
  obtain ⟨x₀, hx₀⟩ := hnot_all
  intro s hs
  obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq U s
  obtain ⟨n, hn⟩ := hs
  have hmem : (IsLocalization.mk' S r u ^ n) • f x₀ ∈ Q.localized' S U f :=
    mem_colon_univ_iff.mp hn (f x₀)
  rw [← IsLocalization.mk'_pow, ← IsLocalizedModule.mk'_one U f x₀,
    IsLocalizedModule.mk'_smul_mk' S, mul_one, hQ.mk'_mem_localized'_iff hdisj] at hmem
  obtain ⟨m, hm⟩ := (hQ.mem_or_mem hmem).resolve_left hx₀
  have hr_rad : r ∈ (Q.colon Set.univ).radical := ⟨n * m, by rwa [pow_mul]⟩
  rw [Ideal.localized'_eq_map S U, IsLocalization.mk'_mem_map_algebraMap_iff U]
  exact ⟨1, U.one_mem, by simpa only [one_mul] using hr_rad⟩

variable (S f) in
/-- If `Q` is a primary `R`-submodule of `M` whose radical colon ideal is disjoint from `U`, then
the localized submodule `Q.localized' S U f` is a primary `S`-submodule of `N`. -/
theorem IsPrimary.isPrimary_localized' {Q : Submodule R M} (hQ : Q.IsPrimary)
    (hdisj : Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)) :
    (Q.localized' S U f).IsPrimary := by
  refine ⟨hQ.localized'_ne_top_of_disjoint_radical_colon_univ S f hdisj, fun {s z} hsz ↦ ?_⟩
  refine or_iff_not_imp_left.mpr fun hz ↦ ?_
  obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq U s
  obtain ⟨⟨x, w⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f z
  dsimp only [Function.uncurry_apply_pair] at hz hsz ⊢
  rw [hQ.mk'_mem_localized'_iff hdisj] at hz
  rw [IsLocalizedModule.mk'_smul_mk' S, hQ.mk'_mem_localized'_iff hdisj] at hsz
  have hr : r ∈ (Q.colon Set.univ).radical := (hQ.mem_or_mem hsz).resolve_left hz
  have hmem : IsLocalization.mk' S r u ∈
      (Q.colon Set.univ).radical.localized' S U (Algebra.linearMap R S) := by
    rw [Ideal.localized'_eq_map S U, IsLocalization.mk'_mem_map_algebraMap_iff U]
    exact ⟨1, U.one_mem, by simpa only [one_mul] using hr⟩
  change IsLocalization.mk' S r u ∈ ((Q.localized' S U f).colon Set.univ).radical
  rwa [hQ.radical_colon_univ_localized'_eq S f hdisj]

end PrimaryLocalization

section PrimaryContraction

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N]

/-- Contracting a primary `S`-submodule `Q'` of `N` along a module localization map `f : M →ₗ[R] N`
at `U` yields a primary `R`-submodule `(Q'.restrictScalars R).comap f` of `M`. -/
theorem IsPrimary.comap_restrictScalars (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] {Q' : Submodule S N} (hQ' : Q'.IsPrimary) :
    ((Q'.restrictScalars R).comap f).IsPrimary := by
  refine ⟨fun htop ↦ hQ'.ne_top ?_, fun {r x} hrx ↦ ?_⟩
  · rw [← localized'_comap_restrictScalars S U f Q', htop, localized'_top]
  · rw [mem_comap, restrictScalars_mem, map_smul, ← algebraMap_smul S] at hrx
    refine (hQ'.mem_or_mem hrx).imp (fun hx ↦ hx) fun hr ↦ ?_
    change r ∈ (((Q'.restrictScalars R).comap f).colon Set.univ).radical
    rwa [radical_colon_univ_comap_restrictScalars U f Q']

/-- For any primary `S`-submodule `Q'` of `N`, the radical colon ideal of its contraction
`(Q'.restrictScalars R).comap f` along a localization map `f` at `U` is disjoint from `U`. -/
theorem IsPrimary.disjoint_radical_colon_univ_comap_restrictScalars (U : Submonoid R)
    [IsLocalization U S] (f : M →ₗ[R] N) [IsLocalizedModule U f] {Q' : Submodule S N}
    (hQ' : Q'.IsPrimary) :
    Disjoint ((((Q'.restrictScalars R).comap f).colon Set.univ).radical : Set R) (U : Set R) :=
  Ideal.disjoint_radical_iff.mpr
    (disjoint_colon_univ_comap_restrictScalars_of_ne_top U f hQ'.ne_top)

end PrimaryContraction

section PrimaryOrderIso

variable {R M N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N]

/-- Inclusion-preserving order isomorphism between primary `R`-submodules `Q` of `M` whose radical
colon ideal is disjoint from `U` and primary `S`-submodules `Q'` of `N`, given by extension
`Q ↦ Q.localized' S U f` and contraction `Q' ↦ (Q'.restrictScalars R).comap f`. -/
def primaryLocalizedOrderIso (U : Submonoid R) [IsLocalization U S] (f : M →ₗ[R] N)
    [IsLocalizedModule U f] :
    {Q : Submodule R M // Q.IsPrimary ∧ Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)}
      ≃o {Q' : Submodule S N // Q'.IsPrimary} where
  toFun Q := ⟨Q.val.localized' S U f, Q.property.1.isPrimary_localized' S f Q.property.2⟩
  invFun Q' :=
    ⟨((Q'.val.restrictScalars R).comap f),
      Q'.property.comap_restrictScalars U f,
      Q'.property.disjoint_radical_colon_univ_comap_restrictScalars U f⟩
  left_inv Q := Subtype.ext (Q.property.1.comap_restrictScalars_localized'_eq S f Q.property.2)
  right_inv Q' := Subtype.ext (localized'_comap_restrictScalars S U f Q'.val)
  map_rel_iff' := by
    intro Q₁ Q₂
    refine ⟨fun h ↦ ?_, fun h ↦ (localized'gi S U f).gc.monotone_l h⟩
    rw [← Subtype.coe_le_coe,
      ← Q₁.property.1.comap_restrictScalars_localized'_eq S f Q₁.property.2,
      ← Q₂.property.1.comap_restrictScalars_localized'_eq S f Q₂.property.2]
    exact comap_mono h

/-- Explicit characterization of `Submodule.primaryLocalizedOrderIso` via its underlying equivalence
of primary submodules. -/
theorem primaryLocalizedOrderIso_def (U : Submonoid R) [IsLocalization U S] (f : M →ₗ[R] N)
    [IsLocalizedModule U f] :
    (primaryLocalizedOrderIso S U f).toEquiv =
      { toFun := fun Q ↦
          ⟨Q.val.localized' S U f, Q.property.1.isPrimary_localized' S f Q.property.2⟩
        invFun := fun Q' ↦
          ⟨((Q'.val.restrictScalars R).comap f),
            Q'.property.comap_restrictScalars U f,
            Q'.property.disjoint_radical_colon_univ_comap_restrictScalars U f⟩
        left_inv := fun Q ↦
          Subtype.ext (Q.property.1.comap_restrictScalars_localized'_eq S f Q.property.2)
        right_inv := fun Q' ↦ Subtype.ext (localized'_comap_restrictScalars S U f Q'.val) } :=
  rfl

/-- Underlying submodule of `Submodule.primaryLocalizedOrderIso` applied to `Q`. -/
@[simp, grind =]
theorem primaryLocalizedOrderIso_apply_coe (U : Submonoid R) [IsLocalization U S] (f : M →ₗ[R] N)
    [IsLocalizedModule U f]
    (Q :
      {Q : Submodule R M //
        Q.IsPrimary ∧ Disjoint ((Q.colon Set.univ).radical : Set R) (U : Set R)}) :
    (primaryLocalizedOrderIso S U f Q : Submodule S N) = (Q : Submodule R M).localized' S U f :=
  rfl

/-- Underlying submodule of `(Submodule.primaryLocalizedOrderIso S U f).symm` applied to `Q'`. -/
@[simp, grind =]
theorem primaryLocalizedOrderIso_symm_apply_coe (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] (Q' : {Q' : Submodule S N // Q'.IsPrimary}) :
    ((primaryLocalizedOrderIso S U f).symm Q' : Submodule R M) =
      ((Q' : Submodule S N).restrictScalars R).comap f :=
  rfl

end PrimaryOrderIso

/-! ### Prime and semiprime submodules under localization, contraction, and poset correspondence -/

section PrimeSemiprimeLocalization

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N] {U : Submonoid R}
  [IsLocalization U S] {f : M →ₗ[R] N} [IsLocalizedModule U f]

/-- If `P` is a prime `R`-submodule of `M` whose colon ideal `P.colon Set.univ` is disjoint from
`U`, then a fraction `IsLocalizedModule.mk' f x u` belongs to `P.localized' S U f` if and only if
`x ∈ P`. -/
theorem IsPrime.mk'_mem_localized'_iff {P : Submodule R M} (hP : P.IsPrime)
    (hdisj : Disjoint (P.colon Set.univ : Set R) (U : Set R)) {x : M} {u : U} :
    IsLocalizedModule.mk' f x u ∈ P.localized' S U f ↔ x ∈ P := by
  rw [Submodule.mk'_mem_localized'_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hx ↦ ⟨1, by simpa only [Submonoid.coe_one, one_smul] using hx⟩⟩
  exact hP.mem_of_smul_mem hv fun hvcol ↦ Set.disjoint_left.mp hdisj hvcol v.property

/-- If `P` is a prime `R`-submodule of `M` whose colon ideal `P.colon Set.univ` is disjoint from
`U`, then `f x ∈ P.localized' S U f` if and only if `x ∈ P`. -/
theorem IsPrime.apply_mem_localized'_iff {P : Submodule R M} (hP : P.IsPrime)
    (hdisj : Disjoint (P.colon Set.univ : Set R) (U : Set R)) {x : M} :
    f x ∈ P.localized' S U f ↔ x ∈ P := by
  rw [← IsLocalizedModule.mk'_one U f x, hP.mk'_mem_localized'_iff hdisj]

variable (S f) in
/-- Contracting the localized submodule `P.localized' S U f` of a prime submodule `P` whose colon
ideal is disjoint from `U` recovers `P`. -/
theorem IsPrime.comap_restrictScalars_localized'_eq {P : Submodule R M} (hP : P.IsPrime)
    (hdisj : Disjoint (P.colon Set.univ : Set R) (U : Set R)) :
    ((P.localized' S U f).restrictScalars R).comap f = P := by
  ext x
  simp only [mem_comap, restrictScalars_mem]
  exact hP.apply_mem_localized'_iff hdisj

variable (S f) in
/-- For a prime `R`-submodule `P` of `M`, the localized submodule `P.localized' S U f` is proper
(`≠ ⊤`) if and only if `P.colon Set.univ` is disjoint from `U`. -/
theorem IsPrime.localized'_ne_top_iff_disjoint_colon_univ {P : Submodule R M} (hP : P.IsPrime) :
    P.localized' S U f ≠ ⊤ ↔ Disjoint (P.colon Set.univ : Set R) (U : Set R) := by
  refine ⟨disjoint_colon_univ_of_localized'_ne_top, fun hdisj htop ↦ hP.ne_top ?_⟩
  rw [← hP.comap_restrictScalars_localized'_eq S f hdisj, htop]
  rfl

variable (S f) in
/-- For a prime `R`-submodule `P` of `M` whose colon ideal is disjoint from `U`, the colon ideal
`(P.localized' S U f).colon Set.univ` equals the localization of `P.colon Set.univ`, with no
finite-generation hypothesis on `M`. -/
theorem IsPrime.colon_univ_localized'_eq {P : Submodule R M} (hP : P.IsPrime)
    (hdisj : Disjoint (P.colon Set.univ : Set R) (U : Set R)) :
    (P.localized' S U f).colon Set.univ =
      (P.colon Set.univ).localized' S U (Algebra.linearMap R S) := by
  refine le_antisymm ?_ (localized'_colon_univ_le P)
  have hnot_all : ¬ ∀ x : M, x ∈ P := fun hall ↦ hP.ne_top (eq_top_iff'.mpr hall)
  push Not at hnot_all
  obtain ⟨x₀, hx₀⟩ := hnot_all
  intro s hs
  obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq U s
  have hmem : IsLocalization.mk' S r u • f x₀ ∈ P.localized' S U f :=
    mem_colon_univ_iff.mp hs (f x₀)
  rw [← IsLocalizedModule.mk'_one U f x₀, IsLocalizedModule.mk'_smul_mk' S, mul_one,
    hP.mk'_mem_localized'_iff hdisj] at hmem
  have hr : r ∈ P.colon Set.univ := hP.mem_colon_univ_of_smul_mem hmem hx₀
  rw [Ideal.localized'_eq_map S U, IsLocalization.mk'_mem_map_algebraMap_iff U]
  exact ⟨1, U.one_mem, by simpa only [one_mul] using hr⟩

variable (S f) in
/-- If `P` is a prime `R`-submodule of `M` whose colon ideal is disjoint from `U`, then the
localized submodule `P.localized' S U f` is a prime `S`-submodule of `N`. -/
theorem IsPrime.isPrime_localized' {P : Submodule R M} (hP : P.IsPrime)
    (hdisj : Disjoint (P.colon Set.univ : Set R) (U : Set R)) :
    (P.localized' S U f).IsPrime := by
  rw [isPrime_iff]
  refine ⟨(hP.localized'_ne_top_iff_disjoint_colon_univ S f).mpr hdisj, fun {s z} hsz ↦ ?_⟩
  refine or_iff_not_imp_left.mpr fun hz ↦ ?_
  obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq U s
  obtain ⟨⟨x, w⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f z
  dsimp only [Function.uncurry_apply_pair] at hz hsz ⊢
  rw [hP.mk'_mem_localized'_iff hdisj] at hz
  rw [IsLocalizedModule.mk'_smul_mk' S, hP.mk'_mem_localized'_iff hdisj] at hsz
  have hr : r ∈ P.colon Set.univ := hP.mem_colon_univ_of_smul_mem hsz hz
  rw [hP.colon_univ_localized'_eq S f hdisj, Ideal.localized'_eq_map S U,
    IsLocalization.mk'_mem_map_algebraMap_iff U]
  exact ⟨1, U.one_mem, by simpa only [one_mul] using hr⟩

variable (S f) in
/-- If `P` is a semiprime `R`-submodule of `M` such that `P.localized' S U f ≠ ⊤`, then
`P.localized' S U f` is a semiprime `S`-submodule of `N`. -/
theorem IsSemiprime.isSemiprime_localized'_of_ne_top {P : Submodule R M} (hP : P.IsSemiprime)
    (hne : P.localized' S U f ≠ ⊤) : (P.localized' S U f).IsSemiprime := by
  rw [isSemiprime_iff]
  refine ⟨hne, fun {s z} hsz ↦ ?_⟩
  obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq U s
  obtain ⟨⟨x, w⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f z
  dsimp only [Function.uncurry_apply_pair] at hsz ⊢
  rw [← IsLocalization.mk'_pow, IsLocalizedModule.mk'_smul_mk' S, mk'_mem_localized'_iff] at hsz
  obtain ⟨v, hv⟩ := hsz
  have hsq : (((v : R) * r) ^ 2) • x ∈ P := by
    have heq : ((v : R) * r) ^ 2 = (v : R) * ((v : R) * r ^ 2) := by ring
    rw [heq, mul_smul, mul_smul]
    exact P.smul_mem (v : R) hv
  have hvrx : ((v : R) * r) • x ∈ P := hP.smul_mem_of_sq_smul_mem hsq
  rw [IsLocalizedModule.mk'_smul_mk' S, mk'_mem_localized'_iff]
  exact ⟨v, by rwa [← mul_smul]⟩

variable (S f) in
/-- For a semiprime `R`-submodule `P` of `M`, the localized submodule `P.localized' S U f` is a
semiprime `S`-submodule of `N` if and only if `P.localized' S U f ≠ ⊤`. -/
theorem IsSemiprime.isSemiprime_localized'_iff_ne_top {P : Submodule R M} (hP : P.IsSemiprime) :
    (P.localized' S U f).IsSemiprime ↔ P.localized' S U f ≠ ⊤ :=
  ⟨IsSemiprime.ne_top, hP.isSemiprime_localized'_of_ne_top S f⟩

variable (S f) in
/-- When `M` is a finitely generated `R`-module, the localization `P.localized' S U f` of a
semiprime submodule `P` is semiprime if and only if `P.colon Set.univ` is disjoint from `U`. -/
theorem IsSemiprime.isSemiprime_localized'_iff_disjoint_colon_univ [Module.Finite R M]
    {P : Submodule R M} (hP : P.IsSemiprime) :
    (P.localized' S U f).IsSemiprime ↔ Disjoint (P.colon Set.univ : Set R) (U : Set R) := by
  rw [hP.isSemiprime_localized'_iff_ne_top S f, localized'_ne_top_iff_disjoint_colon_univ_of_finite]

end PrimeSemiprimeLocalization

section PrimeSemiprimeContraction

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N]

/-- Contracting a prime `S`-submodule `P'` of `N` along a module localization map `f : M →ₗ[R] N`
at `U` yields a prime `R`-submodule `(P'.restrictScalars R).comap f` of `M`. -/
theorem IsPrime.comap_restrictScalars (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] {P' : Submodule S N} (hP' : P'.IsPrime) :
    ((P'.restrictScalars R).comap f).IsPrime := by
  rw [isPrime_iff]
  refine ⟨fun htop ↦ hP'.ne_top ?_, fun {r x} hrx ↦ ?_⟩
  · rw [← localized'_comap_restrictScalars S U f P', htop, localized'_top]
  · rw [mem_comap, restrictScalars_mem, map_smul, ← algebraMap_smul S] at hrx
    refine (hP'.mem_or_mem hrx).imp (fun hx ↦ hx) fun hr ↦ ?_
    rwa [colon_univ_comap_restrictScalars U f P']

/-- For any prime `S`-submodule `P'` of `N`, the colon ideal of its contraction
`(P'.restrictScalars R).comap f` along a localization map `f` at `U` is disjoint from `U`. -/
theorem IsPrime.disjoint_colon_univ_comap_restrictScalars (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] {P' : Submodule S N} (hP' : P'.IsPrime) :
    Disjoint ((((P'.restrictScalars R).comap f).colon Set.univ) : Set R) (U : Set R) :=
  disjoint_colon_univ_comap_restrictScalars_of_ne_top U f hP'.ne_top

/-- Contracting a semiprime `S`-submodule `P'` of `N` along a module localization map
`f : M →ₗ[R] N` at `U` yields a semiprime `R`-submodule `(P'.restrictScalars R).comap f` of `M`. -/
theorem IsSemiprime.comap_restrictScalars (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] {P' : Submodule S N} (hP' : P'.IsSemiprime) :
    ((P'.restrictScalars R).comap f).IsSemiprime := by
  rw [isSemiprime_iff]
  refine ⟨fun htop ↦ hP'.ne_top ?_, fun {r x} hrx ↦ ?_⟩
  · rw [← localized'_comap_restrictScalars S U f P', htop, localized'_top]
  · rw [mem_comap, restrictScalars_mem, map_smul, ← algebraMap_smul S, map_pow] at hrx
    rw [mem_comap, restrictScalars_mem, map_smul, ← algebraMap_smul S]
    exact hP'.smul_mem_of_sq_smul_mem hrx

/-- For any semiprime `S`-submodule `P'` of `N`, the colon ideal of its contraction
`(P'.restrictScalars R).comap f` along a localization map `f` at `U` is disjoint from `U`. -/
theorem IsSemiprime.disjoint_colon_univ_comap_restrictScalars (U : Submonoid R)
    [IsLocalization U S] (f : M →ₗ[R] N) [IsLocalizedModule U f] {P' : Submodule S N}
    (hP' : P'.IsSemiprime) :
    Disjoint ((((P'.restrictScalars R).comap f).colon Set.univ) : Set R) (U : Set R) :=
  disjoint_colon_univ_comap_restrictScalars_of_ne_top U f hP'.ne_top

end PrimeSemiprimeContraction

section PrimeOrderIso

variable {R M N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N]

/-- Inclusion-preserving order isomorphism between prime `R`-submodules `P` of `M` whose colon
ideal is disjoint from `U` and prime `S`-submodules `P'` of `N`, given by extension
`P ↦ P.localized' S U f` and contraction `P' ↦ (P'.restrictScalars R).comap f`. -/
def primeLocalizedOrderIso (U : Submonoid R) [IsLocalization U S] (f : M →ₗ[R] N)
    [IsLocalizedModule U f] :
    {P : Submodule R M // P.IsPrime ∧ Disjoint (P.colon Set.univ : Set R) (U : Set R)}
      ≃o {P' : Submodule S N // P'.IsPrime} where
  toFun P := ⟨P.val.localized' S U f, P.property.1.isPrime_localized' S f P.property.2⟩
  invFun P' :=
    ⟨((P'.val.restrictScalars R).comap f),
      P'.property.comap_restrictScalars U f,
      P'.property.disjoint_colon_univ_comap_restrictScalars U f⟩
  left_inv P := Subtype.ext (P.property.1.comap_restrictScalars_localized'_eq S f P.property.2)
  right_inv P' := Subtype.ext (localized'_comap_restrictScalars S U f P'.val)
  map_rel_iff' := by
    intro P₁ P₂
    refine ⟨fun h ↦ ?_, fun h ↦ (localized'gi S U f).gc.monotone_l h⟩
    rw [← Subtype.coe_le_coe,
      ← P₁.property.1.comap_restrictScalars_localized'_eq S f P₁.property.2,
      ← P₂.property.1.comap_restrictScalars_localized'_eq S f P₂.property.2]
    exact comap_mono h

/-- Explicit characterization of `Submodule.primeLocalizedOrderIso` via its underlying equivalence
of prime submodules. -/
theorem primeLocalizedOrderIso_def (U : Submonoid R) [IsLocalization U S] (f : M →ₗ[R] N)
    [IsLocalizedModule U f] :
    (primeLocalizedOrderIso S U f).toEquiv =
      { toFun := fun P ↦
          ⟨P.val.localized' S U f, P.property.1.isPrime_localized' S f P.property.2⟩
        invFun := fun P' ↦
          ⟨((P'.val.restrictScalars R).comap f),
            P'.property.comap_restrictScalars U f,
            P'.property.disjoint_colon_univ_comap_restrictScalars U f⟩
        left_inv := fun P ↦
          Subtype.ext (P.property.1.comap_restrictScalars_localized'_eq S f P.property.2)
        right_inv := fun P' ↦ Subtype.ext (localized'_comap_restrictScalars S U f P'.val) } :=
  rfl

/-- Underlying submodule of `Submodule.primeLocalizedOrderIso` applied to `P`. -/
@[simp, grind =]
theorem primeLocalizedOrderIso_apply_coe (U : Submonoid R) [IsLocalization U S] (f : M →ₗ[R] N)
    [IsLocalizedModule U f]
    (P : {P : Submodule R M // P.IsPrime ∧ Disjoint (P.colon Set.univ : Set R) (U : Set R)}) :
    (primeLocalizedOrderIso S U f P : Submodule S N) = (P : Submodule R M).localized' S U f :=
  rfl

/-- Underlying submodule of `(Submodule.primeLocalizedOrderIso S U f).symm` applied to `P'`. -/
@[simp, grind =]
theorem primeLocalizedOrderIso_symm_apply_coe (U : Submonoid R) [IsLocalization U S]
    (f : M →ₗ[R] N) [IsLocalizedModule U f] (P' : {P' : Submodule S N // P'.IsPrime}) :
    ((primeLocalizedOrderIso S U f).symm P' : Submodule R M) =
      ((P' : Submodule S N).restrictScalars R).comap f :=
  rfl

end PrimeOrderIso

/-! ### Concrete localization witnesses in `ℤ` at powers of `3` -/

section IntWitnesses

private lemma isPrimary_localized_of_disjoint_colon_univ_aux {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {U : Submonoid R} {Q : Submodule R M} (hQ : Q.IsPrimary)
    (hdisj : Disjoint (Q.colon Set.univ : Set R) (U : Set R)) :
    (Q.localized U).IsPrimary :=
  hQ.isPrimary_localized' (Localization U) (LocalizedModule.mkLinearMap U M)
    (Ideal.disjoint_radical_iff.mpr hdisj)

private lemma isPrime_localized_of_disjoint_colon_univ_aux {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {U : Submonoid R} {P : Submodule R M} (hP : P.IsPrime)
    (hdisj : Disjoint (P.colon Set.univ : Set R) (U : Set R)) :
    (P.localized U).IsPrime :=
  hP.isPrime_localized' (Localization U) (LocalizedModule.mkLinearMap U M) hdisj

private lemma odd_three_pow_aux : ∀ m : ℕ, ∃ q : ℤ, (3 : ℤ) ^ m = 2 * q + 1
  | 0 => ⟨0, rfl⟩
  | m + 1 => by
    obtain ⟨q, hq⟩ := odd_three_pow_aux m
    exact ⟨3 * q + 1, by rw [pow_succ, hq]; ring⟩

private lemma disjoint_span_two_powers_three_aux :
    Disjoint (Ideal.span {(2 : ℤ)} : Set ℤ) (Submonoid.powers (3 : ℤ) : Set ℤ) := by
  rw [Set.disjoint_left]
  rintro r hr ⟨n, rfl⟩
  dsimp only at hr
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hr
  obtain ⟨k, hk⟩ := hr
  obtain ⟨q, hq⟩ := odd_three_pow_aux n
  omega

private lemma span_four_isPrimary_aux :
    Submodule.IsPrimary (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) := by
  change (Ideal.span {(4 : ℤ)}).IsPrimary
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, fun {x y} hxy ↦ ?_⟩
  · intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span {(4 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    omega
  · rw [Ideal.mem_span_singleton] at hxy ⊢
    obtain ⟨k, hk⟩ := hxy
    by_cases hy : y % 2 = 0
    · refine Or.inr ⟨2, Ideal.mem_span_singleton.mpr ⟨(y / 2) ^ 2, ?_⟩⟩
      set b := y / 2
      have hb : y = 2 * b := by omega
      rw [hb]; ring
    · left
      set b := y / 2
      have hb : y = 2 * b + 1 := by omega
      by_cases hx2 : x % 2 = 0
      · set a := x / 2
        have ha : x = 2 * a := by omega
        by_cases ha2 : a % 2 = 0
        · exact ⟨a / 2, by omega⟩
        · set c := a / 2
          have hc : a = 2 * c + 1 := by omega
          have heq : x * y = 4 * (2 * c * b + c + b) + 2 := by
            rw [ha, hc, hb]; ring
          omega
      · set a := x / 2
        have ha : x = 2 * a + 1 := by omega
        have heq : x * y = 2 * (2 * a * b + a + b) + 1 := by
          rw [ha, hb]; ring
        omega

private lemma span_two_isPrime_aux :
    Submodule.IsPrime (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) := by
  rw [isPrime_iff_idealIsPrime, Ideal.isPrime_iff]
  refine ⟨?_, fun {x y} hxy ↦ ?_⟩
  · intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    omega
  · simp only [Ideal.mem_span_singleton] at hxy ⊢
    obtain ⟨k, hk⟩ := hxy
    by_cases hx : x % 2 = 0
    · exact Or.inl ⟨x / 2, by omega⟩
    · right
      by_cases hy : y % 2 = 0
      · exact ⟨y / 2, by omega⟩
      · set a := x / 2
        set b := y / 2
        have ha : x = 2 * a + 1 := by omega
        have hb : y = 2 * b + 1 := by omega
        have heq : x * y = 2 * (2 * a * b + a + b) + 1 := by
          rw [ha, hb]; ring
        omega

/-- Localizing the primary `ℤ`-submodule `4ℤ` of `ℤ` at the multiplicative submonoid
`Submonoid.powers (3 : ℤ)` yields a primary submodule over `Localization (Submonoid.powers 3)`. -/
theorem isPrimary_localized_span_four_powers_three :
    ((Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (3 : ℤ))).IsPrimary := by
  refine isPrimary_localized_of_disjoint_colon_univ_aux span_four_isPrimary_aux ?_
  rw [colon_univ]
  refine disjoint_span_two_powers_three_aux.mono_left ?_
  rw [SetLike.coe_subset_coe, Ideal.span_singleton_le_span_singleton]
  exact ⟨2, rfl⟩

/-- Localizing the prime `ℤ`-submodule `2ℤ` of `ℤ` at the multiplicative submonoid
`Submonoid.powers (3 : ℤ)` yields a prime submodule over `Localization (Submonoid.powers 3)`. -/
theorem isPrime_localized_span_two_powers_three :
    ((Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (3 : ℤ))).IsPrime := by
  refine isPrime_localized_of_disjoint_colon_univ_aux span_two_isPrime_aux ?_
  rw [colon_univ]
  exact disjoint_span_two_powers_three_aux

private lemma localized_eq_top_iff_aux {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {U : Submonoid R} {P : Submodule R M} :
    P.localized U = ⊤ ↔ ∀ x : M, ∃ v : U, (v : R) • x ∈ P :=
  localized'_eq_top_iff

private lemma mkLinearMap_mem_localized_of_mem_aux {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {U : Submonoid R} {P : Submodule R M} {x : M} (hx : x ∈ P) :
    LocalizedModule.mkLinearMap U M x ∈ P.localized U :=
  apply_mem_localized'_of_mem hx

/-- Non-collapse witness: localizing `2ℤ` at `Submonoid.powers (3 : ℤ)` yields a nonzero submodule
of `LocalizedModule (Submonoid.powers 3) ℤ`. -/
theorem localized_span_two_powers_three_ne_bot :
    (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (3 : ℤ)) ≠ ⊥ := by
  intro hbot
  have hmem : LocalizedModule.mkLinearMap (Submonoid.powers (3 : ℤ)) ℤ 2 ∈
      (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (3 : ℤ)) :=
    mkLinearMap_mem_localized_of_mem_aux (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : LocalizedModule.mk (2 : ℤ) (1 : Submonoid.powers (3 : ℤ)) =
      LocalizedModule.mk (0 : ℤ) (1 : Submonoid.powers (3 : ℤ)) := by
    simpa [LocalizedModule.mkLinearMap_apply, LocalizedModule.zero_mk] using hmem
  rw [LocalizedModule.mk_eq] at h0
  obtain ⟨⟨u, n, hu⟩, hmul⟩ := h0
  simp only [Submonoid.smul_def, one_smul, smul_zero, smul_eq_mul] at hmul
  have hu0 : u ≠ 0 := by
    rw [← hu]
    exact pow_ne_zero n (by decide)
  exact mul_ne_zero hu0 (by decide : (2 : ℤ) ≠ 0) hmul

/-- Collapse witness: localizing `2ℤ` at `Submonoid.powers (2 : ℤ)` collapses to `⊤`. -/
theorem localized_span_two_powers_two_eq_top :
    (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (2 : ℤ)) = ⊤ := by
  refine localized_eq_top_iff_aux.mpr fun x ↦ ⟨⟨2, Submonoid.mem_powers (2 : ℤ)⟩, ?_⟩
  rw [smul_eq_mul, Ideal.mem_span_singleton]
  exact dvd_mul_right 2 x

/-- Negative prime sharpness witness: localizing `2ℤ` at `Submonoid.powers (2 : ℤ)` is not prime
because `2ℤ` meets `Submonoid.powers (2 : ℤ)`. -/
theorem not_isPrime_localized_span_two_powers_two :
    ¬ ((Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (2 : ℤ))).IsPrime := by
  rw [localized_span_two_powers_two_eq_top]
  exact not_isPrime_top

/-- Negative primary sharpness witness: localizing `4ℤ` at `Submonoid.powers (2 : ℤ)` collapses to
`⊤` and is therefore not primary, since `√(4ℤ : ℤ) = 2ℤ` meets `Submonoid.powers (2 : ℤ)`. -/
theorem not_isPrimary_localized_span_four_powers_two :
    ¬ ((Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (2 : ℤ))).IsPrimary := by
  have htop : (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ).localized (Submonoid.powers (2 : ℤ)) = ⊤ := by
    refine localized_eq_top_iff_aux.mpr fun x ↦ ⟨⟨4, ⟨2, by norm_num⟩⟩, ?_⟩
    rw [smul_eq_mul, Ideal.mem_span_singleton]
    exact dvd_mul_right 4 x
  exact fun h ↦ h.ne_top htop

end IntWitnesses

end Submodule
