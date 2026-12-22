module

public import PaperLib.Algebra.Module.BaerInjective
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular
public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import TauCeti.Algebra.Module.Injective.Envelope.Existence

import Mathlib.Algebra.Polynomial.Inductions

/-!
# Goldie Torsion, S-Closed Submodules, CLS and Goldie-Extending Modules, and Rational Hulls

This module develops singular modules, Goldie's second singular (torsion) submodule $Z_2(M)$,
$\mathscr{S}$-closed (nonsingularly closed) submodules, Tercan's `CLS`-modules,
Akalan–Birkenmeier–Tercan's Goldie-extending (`G`-extending) modules, and Findlay–Lambek rational
hulls:

1. **Singular modules and direct-sum essentiality**: `Module.IsSingular`, closure under injective
   and surjective linear maps, vanishing of modules that are simultaneously singular and
   nonsingular, singularity of quotients modulo essential submodules, product decomposition of
   `Module.singularSubmodule`, and essentiality of binary products and internal disjoint suprema.
2. **Second singular (Goldie torsion) submodule**: `Module.secondSingularSubmodule`, Goodearl's
   theorem (`Module.isNonsingular_quotient_secondSingularSubmodule`), functoriality, injective
   pullback, idempotence (`Module.secondSingularSubmodule_self`), external product and internal
   `IsCompl` decompositions, and vanishing of homomorphisms into nonsingular modules.
3. **$\mathscr{S}$-closed submodules, `CLS`-modules, and Goldie-extending modules**:
   `Submodule.IsSClosed`, comparison with `Submodule.IsClosedSubmodule`, the Smith–Tercan extension
   lemma (`Submodule.IsClosedSubmodule.isCompl_of_forall_extend`), `Module.IsCLS` with direct
   summand inheritance and extending quotients modulo $\mathscr{S}$-closed submodules,
   `Module.IsGoldieExtending`, extending instances for uniform and semisimple modules, the
   implication chain `IsExtending → IsGoldieExtending → IsCLS`, and equivalence of all three over
   nonsingular modules (`Module.IsNonsingular.isExtending_tfae`).
4. **Idempotent lifting, Findlay–Lambek rational hulls, and separation witnesses**:
   `Module.IsCLS.of_isEssential_of_idempotent_lift`, `TauCeti.IsInjectiveEnvelope.rationalHull`
   with uniqueness up to `R`-linear isomorphism, unique endomorphism and idempotent extension from
   `M` to its rational hull, `CLS` ascent to `Module.rationalHull`, collapse of the rational hull to
   the injective envelope for nonsingular modules, and concrete `[Nontrivial]` separation witnesses
   over `ℤ`, `ZMod 4`, and `Polynomial ℤ`.

## Main declarations

- `Module.IsSingular`, `LinearEquiv.isSingular_iff`,
  `Module.subsingleton_of_isSingular_and_isNonsingular`, `TauCeti.IsEssential.isSingular_quotient`,
  `TauCeti.IsEssential.prod`, `Submodule.isEssential_sup_of_disjoint`.
- `Module.secondSingularSubmodule`, `Module.secondSingularSubmodule_eq_bot_iff`,
  `Module.isNonsingular_quotient_secondSingularSubmodule`,
  `LinearMap.map_secondSingularSubmodule_le`,
  `LinearMap.comap_secondSingularSubmodule_of_injective`, `Module.secondSingularSubmodule_self`,
  `Module.secondSingularSubmodule_prod`, `Module.secondSingularSubmoduleProdEquiv`,
  `Module.secondSingularSubmodule_eq_sup_of_isCompl`,
  `LinearMap.eq_zero_of_secondSingularSubmodule_eq_top_of_isNonsingular`.
- `Submodule.IsSClosed`, `Module.isSClosed_secondSingularSubmodule`,
  `Submodule.IsSClosed.isClosedSubmodule`, `Submodule.IsClosedSubmodule.isSClosed_of_isNonsingular`,
  `Submodule.IsClosedSubmodule.isCompl_of_forall_extend`, `Module.IsCLS`, `Module.IsCLS.of_isCompl`,
  `Module.IsCLS.isExtending_quotient_of_isSClosed`, `Module.IsGoldieExtending`,
  `Module.IsGoldieExtending.instIsCLS`, `Module.IsNonsingular.isExtending_tfae`,
  `Module.IsUniform.instIsExtending`, `IsSemisimpleModule.instIsExtending`.
- `Module.IsCLS.of_isEssential_of_idempotent_lift`, `TauCeti.IsInjectiveEnvelope.rationalHull`,
  `TauCeti.IsInjectiveEnvelope.rationalHullEquiv`,
  `TauCeti.IsInjectiveEnvelope.exists_idempotent_end_rationalHull`,
  `TauCeti.IsInjectiveEnvelope.isCLS_rationalHull`, `Module.rationalHull`, `Module.toRationalHull`,
  `Module.IsCLS.rationalHull`.

## References

* Yongduo Wang, Dejun Wu, *When an $\mathscr{S}$-closed submodule is a direct summand*,
  arXiv:1005.0132 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

/-! ### 1. Singular modules and direct-sum essentiality -/

section SingularSemiring
variable {R M N M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂]

variable (R M) in
/-- A left `R`-module `M` is **singular** (`Module.IsSingular`) if `Z(M) = ⊤`. -/
def Module.IsSingular : Prop := Module.singularSubmodule R M = ⊤

variable (R M) in
/-- Definitional expansion of `Module.IsSingular`. -/
theorem Module.isSingular_def : Module.IsSingular R M = (Module.singularSubmodule R M = ⊤) := rfl

variable (R M) in
/-- Characterization of `Module.IsSingular` via `Module.singularSubmodule R M = ⊤`. -/
@[simp, grind =]
theorem Module.isSingular_iff : Module.IsSingular R M ↔ Module.singularSubmodule R M = ⊤ := Iff.rfl

/-- Elementwise characterization of `Module.IsSingular`: every element of `M` has an essential
left annihilator in `R`. -/
theorem Module.isSingular_iff_forall :
    Module.IsSingular R M ↔ ∀ m : M, TauCeti.IsEssential (Ideal.torsionOf R M m) := by
  rw [Module.isSingular_iff, Submodule.eq_top_iff']
  exact forall_congr' fun _ ↦ Module.mem_singularSubmodule_iff

/-- A left `R`-module that is simultaneously singular and nonsingular is a subsingleton. -/
theorem Module.subsingleton_of_isSingular_and_isNonsingular
    (hs : Module.IsSingular R M) (hns : Module.IsNonsingular R M) : Subsingleton M :=
  (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top (hs.symm.trans hns).symm)

/-- Singularity pulls back along injective `R`-linear maps. -/
theorem Module.IsSingular.of_injective {f : N →ₗ[R] M} (hf : Function.Injective f)
    (hM : Module.IsSingular R M) : Module.IsSingular R N := by
  rw [Module.isSingular_iff, ← LinearMap.comap_singularSubmodule_of_injective hf, hM,
    Submodule.comap_top]

/-- Singularity pushes forward along surjective `R`-linear maps. -/
theorem Module.IsSingular.of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (hM : Module.IsSingular R M) : Module.IsSingular R N := by
  rw [Module.isSingular_iff, eq_top_iff]
  calc (⊤ : Submodule R N)
      = (⊤ : Submodule R M).map f := by rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    _ = (Module.singularSubmodule R M).map f := by rw [hM]
    _ ≤ Module.singularSubmodule R N := f.map_singularSubmodule_le

/-- An `R`-linear equivalence preserves and reflects `Module.IsSingular`. -/
theorem LinearEquiv.isSingular_iff (e : M ≃ₗ[R] N) :
    Module.IsSingular R M ↔ Module.IsSingular R N :=
  ⟨fun h ↦ h.of_injective e.symm.injective, fun h ↦ h.of_injective e.injective⟩

/-- The singular submodule of a binary product `M₁ × M₂` decomposes coordinatewise. -/
@[simp]
theorem Module.singularSubmodule_prod :
    Module.singularSubmodule R (M₁ × M₂) =
      (Module.singularSubmodule R M₁).prod (Module.singularSubmodule R M₂) := by
  ext ⟨m₁, m₂⟩
  have hann : Ideal.torsionOf R (M₁ × M₂) (m₁, m₂) =
      Ideal.torsionOf R M₁ m₁ ⊓ Ideal.torsionOf R M₂ m₂ := by ext r; simp [Prod.ext_iff]
  rw [Module.mem_singularSubmodule_iff, hann, TauCeti.isEssential_inf_iff, Submodule.mem_prod,
    Module.mem_singularSubmodule_iff, Module.mem_singularSubmodule_iff]

/-- If `K₁` is essential in `M₁` and `K₂` is essential in `M₂`, then `K₁.prod K₂` is essential in
`M₁ × M₂`. -/
theorem TauCeti.IsEssential.prod {K₁ : Submodule R M₁} {K₂ : Submodule R M₂}
    (h₁ : TauCeti.IsEssential K₁) (h₂ : TauCeti.IsEssential K₂) :
    TauCeti.IsEssential (K₁.prod K₂) := by
  classical
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  rintro ⟨x₁, x₂⟩ hx0
  by_cases hx₁ : x₁ = 0
  · obtain ⟨r, hr₂, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp h₂ x₂
      (fun h ↦ hx0 (Prod.ext hx₁ h))
    exact ⟨r, ⟨by simp [hx₁], hr₂⟩, fun h ↦ hr0 (Prod.mk.inj h).2⟩
  · obtain ⟨r₁, hr₁, hr₁0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp h₁ x₁ hx₁
    by_cases hr₁x₂ : r₁ • x₂ = 0
    · exact ⟨r₁, ⟨hr₁, by simp [hr₁x₂]⟩, fun h ↦ hr₁0 (Prod.mk.inj h).1⟩
    · obtain ⟨r₂, hr₂, hr₂0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp h₂ (r₁ • x₂) hr₁x₂
      exact ⟨r₂ * r₁, ⟨by rw [Prod.smul_fst, mul_smul]; exact K₁.smul_mem r₂ hr₁,
        by rw [Prod.smul_snd, mul_smul]; exact hr₂⟩,
        fun h ↦ hr₂0 (by rw [← mul_smul]; exact (Prod.mk.inj h).2)⟩

/-- `K₁.prod K₂` is essential in `M₁ × M₂` iff both `K₁` and `K₂` are essential. -/
@[simp]
theorem TauCeti.IsEssential.prod_iff {K₁ : Submodule R M₁} {K₂ : Submodule R M₂} :
    TauCeti.IsEssential (K₁.prod K₂) ↔ TauCeti.IsEssential K₁ ∧ TauCeti.IsEssential K₂ :=
  ⟨fun h ↦ ⟨(show (K₁.prod K₂).comap (LinearMap.inl R M₁ M₂) = K₁ by ext; simp) ▸
      h.comap (LinearMap.inl R M₁ M₂),
    (show (K₁.prod K₂).comap (LinearMap.inr R M₁ M₂) = K₂ by ext; simp) ▸
      h.comap (LinearMap.inr R M₁ M₂)⟩, fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩

namespace Module.IsUniform

/-- Every uniform left `R`-module is an extending (`CS`) module. -/
instance instIsExtending [Module.IsUniform R M] : Module.IsExtending R M where
  exists_isCompl_and_isEssential N := by
    classical
    by_cases hN : N = ⊥
    · subst hN
      exact ⟨⊥, ⊤, isCompl_bot_top, le_rfl,
        by rw [Submodule.comap_subtype_self]; exact TauCeti.isEssential_top⟩
    · exact ⟨⊤, ⊥, isCompl_top_bot, le_top,
        (Module.IsUniform.isEssential_of_ne_bot hN).comap (⊤ : Submodule R M).subtype⟩

end Module.IsUniform
end SingularSemiring

section SingularRing
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `K` is an essential submodule of `M`, then the quotient module `M ⧸ K` is singular. -/
theorem TauCeti.IsEssential.isSingular_quotient {K : Submodule R M} (hK : TauCeti.IsEssential K) :
    Module.IsSingular R (M ⧸ K) := by
  rw [Module.isSingular_iff_forall]
  intro q; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K q
  have hann : Ideal.torsionOf R (M ⧸ K) (Submodule.Quotient.mk m) =
      K.comap (LinearMap.toSpanSingleton R M m) := by
    ext r
    simp [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact hann ▸ hK.comap (LinearMap.toSpanSingleton R M m)

/-- If the trace of `K` on `L` is essential in `L`, then `L ⧸ K.comap L.subtype` is singular. -/
theorem TauCeti.IsEssential.isSingular_quotient_of_le {K L : Submodule R M}
    (hess : TauCeti.IsEssential (K.comap L.subtype)) :
    Module.IsSingular R (L ⧸ K.comap L.subtype) :=
  hess.isSingular_quotient

/-- If the trace of `K` on `L` is essential in `L`, then `L.map K.mkQ` in `M ⧸ K` is singular. -/
theorem TauCeti.IsEssential.isSingular_map_mkQ {K L : Submodule R M}
    (hess : TauCeti.IsEssential (K.comap L.subtype)) :
    Module.IsSingular R (L.map K.mkQ) := by
  let f : L →ₗ[R] L.map K.mkQ :=
    (K.mkQ ∘ₗ L.subtype).codRestrict (L.map K.mkQ) fun x ↦ Submodule.mem_map_of_mem x.property
  have hker : K.comap L.subtype ≤ LinearMap.ker f := fun x hx ↦
    Subtype.ext ((Submodule.Quotient.mk_eq_zero K).mpr hx)
  exact hess.isSingular_quotient.of_surjective (f := (K.comap L.subtype).liftQ f hker)
    (fun ⟨_, ⟨y, hyL, rfl⟩⟩ ↦ ⟨Submodule.Quotient.mk ⟨y, hyL⟩, rfl⟩)

/-- If `V₁` and `V₂` are disjoint submodules of `M` such that `U₁` has essential trace on `V₁` and
`U₂` has essential trace on `V₂`, then `U₁ ⊔ U₂` has essential trace on `V₁ ⊔ V₂`. -/
theorem Submodule.isEssential_sup_of_disjoint {U₁ U₂ V₁ V₂ : Submodule R M}
    (hdisj : Disjoint V₁ V₂)
    (h₁ : TauCeti.IsEssential (U₁.comap V₁.subtype))
    (h₂ : TauCeti.IsEssential (U₂.comap V₂.subtype)) :
    TauCeti.IsEssential ((U₁ ⊔ U₂).comap (V₁ ⊔ V₂).subtype) := by
  classical
  rw [TauCeti.isEssential_comap_subtype_iff] at h₁ h₂ ⊢
  intro x hx hx0
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hx
  by_cases hv₁0 : v₁ = 0
  · subst hv₁0; rw [zero_add] at hx0 ⊢
    obtain ⟨r, hr₂, hr0⟩ := h₂ v₂ hv₂ hx0
    exact ⟨r, Submodule.mem_sup_right hr₂, hr0⟩
  · obtain ⟨r₁, hr₁, hr₁0⟩ := h₁ v₁ hv₁ hv₁0
    by_cases hr₁v₂ : r₁ • v₂ = 0
    · exact ⟨r₁, by rw [smul_add, hr₁v₂, add_zero]; exact Submodule.mem_sup_left hr₁,
        by rw [smul_add, hr₁v₂, add_zero]; exact hr₁0⟩
    · obtain ⟨r₂, hr₂, hr₂0⟩ := h₂ (r₁ • v₂) (V₂.smul_mem r₁ hv₂) hr₁v₂
      refine ⟨r₂ * r₁, ?_, fun h ↦ hr₂0 ?_⟩
      · rw [mul_smul, smul_add, smul_add]
        exact add_mem (Submodule.mem_sup_left (U₁.smul_mem r₂ hr₁)) (Submodule.mem_sup_right hr₂)
      · rw [mul_smul, smul_add, smul_add] at h
        have hw₁0 := Submodule.disjoint_def.mp hdisj _ (V₁.smul_mem r₂ (V₁.smul_mem r₁ hv₁))
          (eq_neg_of_add_eq_zero_left h ▸ V₂.neg_mem (V₂.smul_mem r₂ (V₂.smul_mem r₁ hv₂)))
        simpa [hw₁0] using h

namespace IsSemisimpleModule

/-- Every semisimple left `R`-module is an extending (`CS`) module. -/
instance instIsExtending [IsSemisimpleModule R M] : Module.IsExtending R M where
  exists_isCompl_and_isEssential N :=
    let ⟨K, hNK⟩ := exists_isCompl N
    ⟨N, K, hNK, le_rfl, by rw [Submodule.comap_subtype_self]; exact TauCeti.isEssential_top⟩

end IsSemisimpleModule
end SingularRing

/-! ### 2. Second singular (Goldie torsion) submodule -/

section SecondSingular
variable {R M N M₁ M₂ L : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup L] [Module R L]

variable (R M) in
/-- The **second singular submodule** (or **Goldie torsion submodule**) `Z₂(M)` of a left
`R`-module `M`, defined as `(Z(M ⧸ Z(M))).comap (Z(M)).mkQ`. -/
def Module.secondSingularSubmodule : Submodule R M :=
  (Module.singularSubmodule R (M ⧸ Module.singularSubmodule R M)).comap
    (Module.singularSubmodule R M).mkQ

variable (R M) in
/-- Definitional expansion of `Module.secondSingularSubmodule`. -/
theorem Module.secondSingularSubmodule_def :
    Module.secondSingularSubmodule R M =
      (Module.singularSubmodule R (M ⧸ Module.singularSubmodule R M)).comap
        (Module.singularSubmodule R M).mkQ := rfl

/-- Membership characterization of `Module.secondSingularSubmodule`. -/
@[grind =]
theorem Module.mem_secondSingularSubmodule_iff {m : M} :
    m ∈ Module.secondSingularSubmodule R M ↔
      (Module.singularSubmodule R M).mkQ m ∈
        Module.singularSubmodule R (M ⧸ Module.singularSubmodule R M) := Iff.rfl

private lemma mem_secondSingularSubmodule_iff_isEssential {m : M} :
    m ∈ Module.secondSingularSubmodule R M ↔
      TauCeti.IsEssential
        ((Module.singularSubmodule R M).comap (LinearMap.toSpanSingleton R M m)) := by
  have hann : Ideal.torsionOf R (M ⧸ Module.singularSubmodule R M)
      ((Module.singularSubmodule R M).mkQ m) =
      (Module.singularSubmodule R M).comap (LinearMap.toSpanSingleton R M m) := by
    ext r
    simp [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  rw [Module.mem_secondSingularSubmodule_iff, Module.mem_singularSubmodule_iff, hann]

/-- The singular submodule `Z(M)` is contained in the second singular submodule `Z₂(M)`. -/
theorem Module.singularSubmodule_le_secondSingularSubmodule :
    Module.singularSubmodule R M ≤ Module.secondSingularSubmodule R M := fun m hm ↦ by
  rw [Module.mem_secondSingularSubmodule_iff, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr hm]
  exact zero_mem _

/-- The second singular submodule `Z₂(M)` vanishes if and only if `M` is nonsingular. -/
@[grind =]
theorem Module.secondSingularSubmodule_eq_bot_iff :
    Module.secondSingularSubmodule R M = ⊥ ↔ Module.IsNonsingular R M := by
  rw [Module.isNonsingular_iff]
  refine ⟨fun h ↦ le_bot_iff.mp (Module.singularSubmodule_le_secondSingularSubmodule.trans h.le),
    fun h ↦ ?_⟩
  have hinj : Function.Injective (Module.singularSubmodule R M).mkQ :=
    LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, h])
  rw [Module.secondSingularSubmodule_def, LinearMap.comap_singularSubmodule_of_injective hinj, h]

/-- **Goodearl's theorem**: for every left `R`-module `M`, the quotient module
`M ⧸ Module.secondSingularSubmodule R M` is nonsingular. -/
theorem Module.isNonsingular_quotient_secondSingularSubmodule :
    Module.IsNonsingular R (M ⧸ Module.secondSingularSubmodule R M) := by
  classical
  rw [Module.isNonsingular_iff_forall_ne_zero]
  intro q hq; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero, mem_secondSingularSubmodule_iff_isEssential,
    TauCeti.isEssential_iff_forall_exists_smul]
  intro a ha
  obtain ⟨b₁, hb₁_mem, hb₁a0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hq a ha
  have hb₁m : (b₁ * a) • m ∈ Module.secondSingularSubmodule R M := by
    rw [Ideal.mem_torsionOf_iff] at hb₁_mem
    rwa [smul_eq_mul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hb₁_mem
  set J := (Module.singularSubmodule R M).comap (LinearMap.toSpanSingleton R M ((b₁ * a) • m))
  have hJ_ess : TauCeti.IsEssential J := mem_secondSingularSubmodule_iff_isEssential.mp hb₁m
  by_cases hJ : ∀ s ∈ J, s * (b₁ * a) = 0
  · refine ⟨b₁, ?_, hb₁a0⟩; change (b₁ * a) • m ∈ Module.singularSubmodule R M
    exact Module.mem_singularSubmodule_iff.mpr (hJ_ess.mono fun s hs ↦ by
      rw [Ideal.mem_torsionOf_iff, ← mul_smul, hJ s hs, zero_smul])
  · push Not at hJ; obtain ⟨s, hsJ, hs0⟩ := hJ
    refine ⟨s * b₁, ?_, by rwa [smul_eq_mul, mul_assoc]⟩
    change ((s * b₁) * a) • m ∈ Module.singularSubmodule R M; rwa [mul_assoc, mul_smul]

/-- Every `R`-linear map `f : M →ₗ[R] N` maps `Z₂(M)` into `Z₂(N)`. -/
theorem LinearMap.map_secondSingularSubmodule_le (f : M →ₗ[R] N) :
    (Module.secondSingularSubmodule R M).map f ≤ Module.secondSingularSubmodule R N := by
  rintro _ ⟨m, hm, rfl⟩
  let fBar : (M ⧸ Module.singularSubmodule R M) →ₗ[R] (N ⧸ Module.singularSubmodule R N) :=
    Submodule.mapQ _ _ f (Submodule.map_le_iff_le_comap.mp f.map_singularSubmodule_le)
  exact fBar.map_singularSubmodule_le ⟨(Module.singularSubmodule R M).mkQ m, hm, rfl⟩

/-- Along an injective `R`-linear map `f : M →ₗ[R] N`, the preimage of `Z₂(N)` equals `Z₂(M)`. -/
theorem LinearMap.comap_secondSingularSubmodule_of_injective {f : M →ₗ[R] N}
    (hf : Function.Injective f) :
    (Module.secondSingularSubmodule R N).comap f = Module.secondSingularSubmodule R M := by
  refine le_antisymm (fun m hm ↦ ?_)
    (Submodule.map_le_iff_le_comap.mp f.map_secondSingularSubmodule_le)
  let fBar : (M ⧸ Module.singularSubmodule R M) →ₗ[R] (N ⧸ Module.singularSubmodule R N) :=
    Submodule.mapQ _ _ f (Submodule.map_le_iff_le_comap.mp f.map_singularSubmodule_le)
  have hfBar_inj : Function.Injective fBar := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ,
      LinearMap.comap_singularSubmodule_of_injective hf, Submodule.mkQ_map_self]
  have hmem : (Module.singularSubmodule R M).mkQ m ∈
      (Module.singularSubmodule R (N ⧸ Module.singularSubmodule R N)).comap fBar := hm
  rwa [LinearMap.comap_singularSubmodule_of_injective hfBar_inj] at hmem

/-- An `R`-linear equivalence maps `Z₂(M)` onto `Z₂(N)`. -/
theorem LinearEquiv.map_secondSingularSubmodule (e : M ≃ₗ[R] N) :
    (Module.secondSingularSubmodule R M).map e.toLinearMap =
      Module.secondSingularSubmodule R N := by
  rw [Submodule.map_equiv_eq_comap_symm,
    LinearMap.comap_secondSingularSubmodule_of_injective e.symm.injective]

/-- Idempotence of Goldie torsion: `Z₂(Z₂(M)) = ⊤`. -/
@[simp]
theorem Module.secondSingularSubmodule_self :
    Module.secondSingularSubmodule R (Module.secondSingularSubmodule R M) = ⊤ := by
  rw [← LinearMap.comap_secondSingularSubmodule_of_injective
    (Module.secondSingularSubmodule R M).injective_subtype, Submodule.comap_subtype_self]

/-- For any submodule `K` of `M`, the image of `Z₂(K)` in `M` is `K ⊓ Z₂(M)`. -/
theorem Submodule.map_secondSingularSubmodule_subtype (K : Submodule R M) :
    (Module.secondSingularSubmodule R K).map K.subtype =
      K ⊓ Module.secondSingularSubmodule R M := by
  rw [← LinearMap.comap_secondSingularSubmodule_of_injective K.injective_subtype,
    Submodule.map_comap_eq, Submodule.range_subtype]

/-- Coordinatewise decomposition of `Module.secondSingularSubmodule` on `M₁ × M₂`. -/
@[simp]
theorem Module.secondSingularSubmodule_prod :
    Module.secondSingularSubmodule R (M₁ × M₂) =
      (Module.secondSingularSubmodule R M₁).prod (Module.secondSingularSubmodule R M₂) :=
  le_antisymm (fun ⟨_, _⟩ hx ↦
    ⟨(LinearMap.fst R M₁ M₂).map_secondSingularSubmodule_le (Submodule.mem_map_of_mem hx),
      (LinearMap.snd R M₁ M₂).map_secondSingularSubmodule_le (Submodule.mem_map_of_mem hx)⟩)
    fun ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ↦ by
      simpa using add_mem ((LinearMap.inl R M₁ M₂).map_secondSingularSubmodule_le ⟨x₁, hx₁, rfl⟩)
        ((LinearMap.inr R M₁ M₂).map_secondSingularSubmodule_le ⟨x₂, hx₂, rfl⟩)

variable (R M₁ M₂) in
/-- Canonical `R`-linear equivalence `Z₂(M₁ × M₂) ≃ₗ[R] Z₂(M₁) × Z₂(M₂)`. -/
def Module.secondSingularSubmoduleProdEquiv :
    Module.secondSingularSubmodule R (M₁ × M₂) ≃ₗ[R]
      Module.secondSingularSubmodule R M₁ × Module.secondSingularSubmodule R M₂ where
  toFun x :=
    (⟨x.val.1, (LinearMap.fst R M₁ M₂).map_secondSingularSubmodule_le
        (Submodule.mem_map_of_mem x.property)⟩,
     ⟨x.val.2, (LinearMap.snd R M₁ M₂).map_secondSingularSubmodule_le
         (Submodule.mem_map_of_mem x.property)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨(y.1.val, y.2.val), by simp [y.1.property, y.2.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem Module.secondSingularSubmoduleProdEquiv_fst_apply
    (x : Module.secondSingularSubmodule R (M₁ × M₂)) :
    ((Module.secondSingularSubmoduleProdEquiv R M₁ M₂ x).1 : M₁) = x.val.1 := rfl

@[simp, grind =]
theorem Module.secondSingularSubmoduleProdEquiv_snd_apply
    (x : Module.secondSingularSubmodule R (M₁ × M₂)) :
    ((Module.secondSingularSubmoduleProdEquiv R M₁ M₂ x).2 : M₂) = x.val.2 := rfl

@[simp, grind =]
theorem Module.secondSingularSubmoduleProdEquiv_symm_apply
    (y : Module.secondSingularSubmodule R M₁ × Module.secondSingularSubmodule R M₂) :
    ((Module.secondSingularSubmoduleProdEquiv R M₁ M₂).symm y : M₁ × M₂) = (y.1.val, y.2.val) := rfl

/-- Internal direct-sum decomposition of `Z₂(M)` along complementary submodules `IsCompl P₁ P₂`. -/
theorem Module.secondSingularSubmodule_eq_sup_of_isCompl {P₁ P₂ : Submodule R M}
    (h : IsCompl P₁ P₂) :
    Module.secondSingularSubmodule R M =
      (P₁ ⊓ Module.secondSingularSubmodule R M) ⊔
        (P₂ ⊓ Module.secondSingularSubmodule R M) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_right inf_le_right)
  rw [← Submodule.projection_add_projection_eq_self h x]
  exact add_mem
    (Submodule.mem_sup_left ⟨Submodule.projection_apply_mem h x,
      (P₁.projection P₂ h).map_secondSingularSubmodule_le (Submodule.mem_map_of_mem hx)⟩)
    (Submodule.mem_sup_right ⟨Submodule.projection_apply_mem h.symm x,
      (P₂.projection P₁ h.symm).map_secondSingularSubmodule_le (Submodule.mem_map_of_mem hx)⟩)

/-- If `IsCompl P₁ P₂` in `M`, then `P₁` and `P₂` restrict to complementary submodules inside
`Module.secondSingularSubmodule R M`. -/
theorem Module.isCompl_comap_secondSingularSubmodule_of_isCompl {P₁ P₂ : Submodule R M}
    (h : IsCompl P₁ P₂) :
    IsCompl (P₁.comap (Module.secondSingularSubmodule R M).subtype)
      (P₂.comap (Module.secondSingularSubmodule R M).subtype) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦
    Subtype.ext (Submodule.disjoint_def.mp h.disjoint x.val hx₁ hx₂), ?_⟩
  rw [codisjoint_iff_le_sup]; rintro ⟨x, hx⟩ -
  refine Submodule.mem_sup.mpr ⟨⟨P₁.projection P₂ h x,
    (P₁.projection P₂ h).map_secondSingularSubmodule_le (Submodule.mem_map_of_mem hx)⟩,
    Submodule.projection_apply_mem h x, ⟨P₂.projection P₁ h.symm x,
    (P₂.projection P₁ h.symm).map_secondSingularSubmodule_le (Submodule.mem_map_of_mem hx)⟩,
    Submodule.projection_apply_mem h.symm x,
    Subtype.ext (Submodule.projection_add_projection_eq_self h x)⟩

/-- Every `R`-linear map from a Goldie-torsion module (`Z₂(L) = ⊤`) into a nonsingular module `N`
vanishes. -/
theorem LinearMap.eq_zero_of_secondSingularSubmodule_eq_top_of_isNonsingular
    (hL : Module.secondSingularSubmodule R L = ⊤) (hN : Module.IsNonsingular R N)
    (f : L →ₗ[R] N) : f = 0 := by
  have hmap := f.map_secondSingularSubmodule_le
  rwa [hL, Submodule.map_top, Module.secondSingularSubmodule_eq_bot_iff.mpr hN,
    le_bot_iff, LinearMap.range_eq_bot] at hmap
end SecondSingular

/-! ### 3. S-closed submodules, Smith–Tercan lemma, CLS-modules, and Goldie-extending modules -/

section SClosedAndCLS
variable {R M M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₂] [Module R M₂]

/-- A submodule `N` of a left `R`-module `M` is **S-closed** (or **nonsingularly closed**,
`Submodule.IsSClosed`) if the quotient module `M ⧸ N` is nonsingular. -/
def Submodule.IsSClosed (N : Submodule R M) : Prop := Module.IsNonsingular R (M ⧸ N)

/-- Definitional expansion of `Submodule.IsSClosed`. -/
theorem Submodule.isSClosed_def (N : Submodule R M) :
    N.IsSClosed = Module.IsNonsingular R (M ⧸ N) := rfl

/-- Characterization of `Submodule.IsSClosed` via nonsingularity of `M ⧸ N`. -/
@[grind =]
theorem Submodule.isSClosed_iff {N : Submodule R M} :
    N.IsSClosed ↔ Module.IsNonsingular R (M ⧸ N) := Iff.rfl

@[simp]
theorem Submodule.isSClosed_top : (⊤ : Submodule R M).IsSClosed :=
  Module.isNonsingular_iff_forall_ne_zero.mpr fun m _ ↦ Subsingleton.elim m 0

/-- `⊥` is `S`-closed in `M` if and only if `M` is nonsingular. -/
@[grind =]
theorem Submodule.isSClosed_bot_iff :
    (⊥ : Submodule R M).IsSClosed ↔ Module.IsNonsingular R M :=
  (Submodule.quotEquivOfEqBot (⊥ : Submodule R M) rfl).isNonsingular_iff

/-- Goodearl's theorem in `Submodule.IsSClosed` form: `Z₂(M)` is `S`-closed in `M`. -/
theorem Module.isSClosed_secondSingularSubmodule :
    (Module.secondSingularSubmodule R M).IsSClosed :=
  Module.isNonsingular_quotient_secondSingularSubmodule

/-- Every `S`-closed submodule of `M` is essentially closed (`Submodule.IsClosedSubmodule`). -/
theorem Submodule.IsSClosed.isClosedSubmodule {N : Submodule R M} (hN : N.IsSClosed) :
    N.IsClosedSubmodule := by
  intro L hNL hess
  have hsub : Subsingleton (L.map N.mkQ) :=
    Module.subsingleton_of_isSingular_and_isNonsingular hess.isSingular_map_mkQ
      (Submodule.isNonsingular hN (L.map N.mkQ))
  refine le_antisymm hNL fun x hxL ↦ (Submodule.Quotient.mk_eq_zero N).mp <|
    congrArg Subtype.val
      (Subsingleton.elim (⟨N.mkQ x, Submodule.mem_map_of_mem hxL⟩ : L.map N.mkQ) 0)

/-- Over a nonsingular module `M`, every closed submodule is `S`-closed. -/
theorem Submodule.IsClosedSubmodule.isSClosed_of_isNonsingular {N : Submodule R M}
    (hN : N.IsClosedSubmodule) (hM : Module.IsNonsingular R M) : N.IsSClosed := by
  classical
  rw [Submodule.isSClosed_iff, Module.isNonsingular_iff]
  set L : Submodule R M := (Module.singularSubmodule R (M ⧸ N)).comap N.mkQ
  have hNL : N ≤ L := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]
    exact zero_mem _
  have hess : TauCeti.IsEssential (N.comap L.subtype) :=
    TauCeti.isEssential_comap_subtype_iff.mpr fun x hxL hx0 ↦ by
      have hnot_le : ¬ Ideal.torsionOf R (M ⧸ N) (N.mkQ x) ≤ Ideal.torsionOf R M x := fun hle ↦
        hx0 ((Module.isNonsingular_iff_forall_ne_zero.mp hM) x (hxL.mono hle))
      obtain ⟨r, hr_quot, hr_ne⟩ := Set.not_subset.mp hnot_le
      rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff] at hr_quot hr_ne
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hr_quot
      exact ⟨r, hr_quot, hr_ne⟩
  rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective (Module.singularSubmodule R (M ⧸ N)),
    show (Module.singularSubmodule R (M ⧸ N)).comap N.mkQ = N from (hN L hNL hess).symm,
    Submodule.mkQ_map_self]

/-- Preimages of `S`-closed submodules along arbitrary `R`-linear maps are `S`-closed. -/
theorem Submodule.IsSClosed.comap {N : Submodule R M₂} (hN : N.IsSClosed) (f : M →ₗ[R] M₂) :
    (N.comap f).IsSClosed := by
  let φ : (M ⧸ N.comap f) →ₗ[R] (M₂ ⧸ N) :=
    (N.comap f).liftQ (N.mkQ ∘ₗ f) fun x hx ↦ by
      simpa [LinearMap.mem_ker, Submodule.ker_mkQ] using hx
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, LinearMap.ker_comp, Submodule.ker_mkQ,
      Submodule.mkQ_map_self]
  exact Module.IsNonsingular.of_injective hφ_inj hN

@[simp]
theorem Submodule.isSClosed_map_equiv_iff {N : Submodule R M} (e : M ≃ₗ[R] M₂) :
    (N.map e.toLinearMap).IsSClosed ↔ N.IsSClosed :=
  ⟨fun h ↦ Submodule.comap_map_eq_of_injective e.injective N ▸ h.comap e.toLinearMap,
   fun h ↦ Submodule.map_equiv_eq_comap_symm e N ▸ h.comap e.symm.toLinearMap⟩

/-- **Smith–Tercan lemma**: if `K` is a closed submodule of `M`, `L` is maximal among submodules of
`M` disjoint from `K`, and every `R`-linear map `↥(K ⊔ L) →ₗ[R] M` extends along
`(K ⊔ L).subtype` to an endomorphism `M →ₗ[R] M`, then `IsCompl K L`. -/
theorem Submodule.IsClosedSubmodule.isCompl_of_forall_extend {K L : Submodule R M}
    (hK : K.IsClosedSubmodule) (hL : Maximal (Disjoint K) L)
    (hext : ∀ f : ↥(K ⊔ L) →ₗ[R] M, ∃ g : M →ₗ[R] M, g ∘ₗ (K ⊔ L).subtype = f) :
    IsCompl K L := by
  set K' : Submodule R ↥(K ⊔ L) := K.comap (K ⊔ L).subtype
  set L' : Submodule R ↥(K ⊔ L) := L.comap (K ⊔ L).subtype
  have hK'L' : IsCompl K' L' := ⟨Submodule.disjoint_def.mpr fun x hxK hxL ↦
    Subtype.ext (Submodule.disjoint_def.mp hL.prop x.val hxK hxL), codisjoint_iff_le_sup.mpr
    fun ⟨x, hx⟩ _ ↦ let ⟨k, hk, l, hl, hkl⟩ := Submodule.mem_sup.mp hx
    Submodule.mem_sup.mpr ⟨⟨k, Submodule.mem_sup_left hk⟩, hk,
      ⟨l, Submodule.mem_sup_right hl⟩, hl, Subtype.ext hkl⟩⟩
  let f : ↥(K ⊔ L) →ₗ[R] M := (K ⊔ L).subtype ∘ₗ K'.projection L' hK'L'
  obtain ⟨g, hg⟩ := hext f
  have hgK : ∀ x ∈ K, g x = x := fun x hx ↦ by
    have hval : g x = ((K'.projection L' hK'L' ⟨x, Submodule.mem_sup_left hx⟩) : M) :=
      LinearMap.congr_fun hg ⟨x, Submodule.mem_sup_left hx⟩
    rwa [Submodule.projection_apply_of_mem_left hK'L' (show _ ∈ K' from hx)] at hval
  have hL_ker : L ≤ LinearMap.ker g := fun y hy ↦ by
    have hval : g y = ((K'.projection L' hK'L' ⟨y, Submodule.mem_sup_right hy⟩) : M) :=
      LinearMap.congr_fun hg ⟨y, Submodule.mem_sup_right hy⟩
    rwa [Submodule.projection_apply_of_mem_right hK'L' (show _ ∈ L' from hy)] at hval
  have hker_eq : L = LinearMap.ker g := hL.eq_of_le
    (Submodule.disjoint_def.mpr fun x hxK hxg ↦ (hgK x hxK).symm.trans hxg) hL_ker
  have hgBar_inj : Function.Injective (L.liftQ g hL_ker) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, ← hker_eq, Submodule.mkQ_map_self]
  let eRange : (M ⧸ L) ≃ₗ[R] LinearMap.range g :=
    LinearEquiv.ofInjective (L.liftQ g hL_ker) hgBar_inj ≪≫ₗ
      LinearEquiv.ofEq _ _ (Submodule.range_liftQ L g hL_ker)
  have hmap_eq : (LinearMap.range (L.mkQ ∘ₗ K.subtype)).map eRange.toLinearMap =
      K.comap (LinearMap.range g).subtype := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_comap]
    refine ⟨?_, fun hyK ↦ ⟨L.mkQ y, ⟨⟨y, hyK⟩, rfl⟩, Subtype.ext (hgK y hyK)⟩⟩
    rintro ⟨_, ⟨⟨k, hkK⟩, rfl⟩, hk_eq⟩
    have hky : g k = y := congrArg Subtype.val hk_eq
    exact (hgK k hkK ▸ hky) ▸ hkK
  have hess_range : TauCeti.IsEssential (K.comap (LinearMap.range g).subtype) :=
    hmap_eq ▸ (TauCeti.isEssential_map_equiv_iff eRange).mpr
      (TauCeti.isEssential_range_mkQ_comp_subtype hL)
  have hK_range : K = LinearMap.range g :=
    hK (LinearMap.range g) (fun x hx ↦ ⟨x, hgK x hx⟩) hess_range
  let p : M →ₗ[R] K := g.codRestrict K fun m ↦ hK_range.symm ▸ LinearMap.mem_range_self g m
  have hker_p : LinearMap.ker p = L := (LinearMap.ker_codRestrict K g _).trans hker_eq.symm
  exact hker_p ▸ LinearMap.isCompl_of_proj fun x ↦ Subtype.ext (hgK x.val x.property)

variable (R M) in
/-- A left `R`-module `M` is a **CLS-module** (`Module.IsCLS`, Tercan) if every `S`-closed
submodule of `M` (`Submodule.IsSClosed`) is a direct summand of `M`. -/
class Module.IsCLS : Prop where
  /-- Every `S`-closed submodule `N` of `M` admits a direct-sum complement in `M`. -/
  exists_isCompl_of_isSClosed : ∀ N : Submodule R M, N.IsSClosed → ∃ K : Submodule R M, IsCompl N K

/-- Characterization of `Module.IsCLS` via complementation of `S`-closed submodules. -/
@[grind =]
theorem Module.isCLS_iff :
    Module.IsCLS R M ↔ ∀ N : Submodule R M, N.IsSClosed → ∃ K : Submodule R M, IsCompl N K :=
  ⟨fun h ↦ h.exists_isCompl_of_isSClosed, fun h ↦ ⟨h⟩⟩

variable (R M) in
/-- Definitional expansion of `Module.IsCLS`. -/
theorem Module.isCLS_def :
    Module.IsCLS R M = (∀ N : Submodule R M, N.IsSClosed → ∃ K : Submodule R M, IsCompl N K) :=
  propext Module.isCLS_iff

/-- `CLS`-modules are preserved across `R`-linear equivalences. -/
theorem Module.IsCLS.of_linearEquiv [Module.IsCLS R M] (e : M ≃ₗ[R] M₂) :
    Module.IsCLS R M₂ := by
  rw [Module.isCLS_iff]
  intro N₂ hN₂
  obtain ⟨K, hK⟩ := Module.IsCLS.exists_isCompl_of_isSClosed (N₂.map e.symm.toLinearMap)
    ((Submodule.isSClosed_map_equiv_iff e.symm).mpr hN₂)
  refine ⟨Submodule.orderIsoMapComap e K, ?_⟩
  have hmap := (Submodule.orderIsoMapComap e).isCompl_iff.mp hK
  have hN₂_eq : Submodule.orderIsoMapComap e (N₂.map e.symm.toLinearMap) = N₂ := by ext y; simp
  rwa [hN₂_eq] at hmap

/-- An `R`-linear equivalence preserves and reflects `Module.IsCLS`. -/
theorem LinearEquiv.isCLS_iff (e : M ≃ₗ[R] M₂) :
    Module.IsCLS R M ↔ Module.IsCLS R M₂ :=
  ⟨fun _ ↦ Module.IsCLS.of_linearEquiv e, fun _ ↦ Module.IsCLS.of_linearEquiv e.symm⟩

/-- Every direct summand of a `CLS`-module is a `CLS`-module. -/
theorem Module.IsCLS.of_isCompl [Module.IsCLS R M] {D K : Submodule R M}
    (hDK : IsCompl D K) : Module.IsCLS R D := by
  rw [Module.isCLS_iff]
  intro L hL
  set N : Submodule R M := L.map D.subtype ⊔ K
  let ψ : M →ₗ[R] D ⧸ L := L.mkQ ∘ₗ D.projectionOnto K hDK
  have hψ_surj : Function.Surjective ψ :=
    L.mkQ_surjective.comp (Submodule.projectionOnto_surjective hDK)
  have hker_ψ : LinearMap.ker ψ = N := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ψ]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [← Submodule.projection_add_projection_eq_self hDK x]
      exact add_mem (Submodule.mem_sup_left ⟨_, hx, rfl⟩)
        (Submodule.mem_sup_right (K.projectionOnto D hDK.symm x).property)
    · obtain ⟨_, ⟨l, hlL, rfl⟩, k, hkK, rfl⟩ := Submodule.mem_sup.mp hx
      simpa [Submodule.projectionOnto_apply_of_mem_right hDK hkK] using hlL
  obtain ⟨C, hNC⟩ := Module.IsCLS.exists_isCompl_of_isSClosed N
    ((Submodule.quotEquivOfEq N (LinearMap.ker ψ) hker_ψ.symm ≪≫ₗ
      ψ.quotKerEquivOfSurjective hψ_surj).isNonsingular_iff.mpr hL)
  let q : D →ₗ[R] L := (D.projectionOnto K hDK ∘ₗ N.projection C hNC ∘ₗ D.subtype).codRestrict L
    fun d ↦ by
      obtain ⟨_, ⟨l, hlL, rfl⟩, k, hkK, hlk⟩ :=
        Submodule.mem_sup.mp (Submodule.projection_apply_mem hNC (D.subtype d))
      change D.projectionOnto K hDK (N.projection C hNC (D.subtype d)) ∈ L
      rw [← hlk]; simpa [Submodule.projectionOnto_apply_of_mem_right hDK hkK] using hlL
  refine ⟨LinearMap.ker q, LinearMap.isCompl_of_proj fun l ↦ Subtype.ext ?_⟩
  change D.projectionOnto K hDK (N.projection C hNC (D.subtype l.val)) = l.val
  rw [Submodule.projection_apply_of_mem_left hNC (Submodule.mem_sup_left ⟨l.val, l.property, rfl⟩)]
  exact Submodule.projectionOnto_apply_left hDK l.val

namespace Module.IsExtending
/-- Every extending (`CS`) left `R`-module is a `CLS`-module. -/
instance instIsCLS [Module.IsExtending R M] : Module.IsCLS R M where
  exists_isCompl_of_isSClosed N hN :=
    (Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl.mp ‹_›) N hN.isClosedSubmodule
end Module.IsExtending

/-- Smith–Tercan characterization of `Module.IsCLS`: `M` is a `CLS`-module iff every `S`-closed
submodule `N` admits a relative complement `L` such that every homomorphism `↥(N ⊔ L) →ₗ[R] M`
extends to `M`. -/
theorem Module.isCLS_iff_forall_isSClosed_exists_maximal_disjoint_extend :
    Module.IsCLS R M ↔
      ∀ N : Submodule R M, N.IsSClosed →
        ∃ L : Submodule R M, Maximal (Disjoint N) L ∧
          ∀ f : ↥(N ⊔ L) →ₗ[R] M, ∃ g : M →ₗ[R] M, g ∘ₗ (N ⊔ L).subtype = f := by
  rw [Module.isCLS_iff]
  refine ⟨fun h N hN ↦ ?_, fun h N hN ↦ ?_⟩
  · obtain ⟨L, hNL⟩ := h N hN
    refine ⟨L, ⟨hNL.disjoint, fun K hNK hLK ↦ ?_⟩, fun f ↦ ?_⟩
    · have hmod : (N ⊔ L) ⊓ K = L ⊔ N ⊓ K := by rw [sup_comm, sup_inf_assoc_of_le N hLK]
      rw [hNL.sup_eq_top, top_inf_eq, hNK.eq_bot, sup_bot_eq] at hmod
      exact hmod.le
    · let eTop : ↥(N ⊔ L) ≃ₗ[R] M := LinearEquiv.ofTop (N ⊔ L) hNL.sup_eq_top
      exact ⟨f ∘ₗ eTop.symm.toLinearMap, LinearMap.ext fun x ↦ congrArg f (eTop.symm_apply_apply x)⟩
  · obtain ⟨L, hL_max, hext⟩ := h N hN
    exact ⟨L, hN.isClosedSubmodule.isCompl_of_forall_extend hL_max hext⟩

/-- If `M` is a `CLS`-module and `X` is an `S`-closed submodule of `M`, then `M ⧸ X` is
extending. -/
theorem Module.IsCLS.isExtending_quotient_of_isSClosed [Module.IsCLS R M]
    {X : Submodule R M} (hX : X.IsSClosed) : Module.IsExtending R (M ⧸ X) := by
  rw [Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl]
  intro A hA_closed
  set Y : Submodule R M := A.comap X.mkQ
  obtain ⟨K, hYK⟩ := Module.IsCLS.exists_isCompl_of_isSClosed Y
    ((hA_closed.isSClosed_of_isNonsingular hX).comap X.mkQ)
  refine ⟨K.map X.mkQ, Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro _ hqA ⟨k, hkK, rfl⟩; simp [Submodule.disjoint_def.mp hYK.disjoint k hqA hkK]
  · intro q _; obtain ⟨m, rfl⟩ := X.mkQ_surjective q
    obtain ⟨y, hyY, k, hkK, rfl⟩ := Submodule.mem_sup.mp
      (hYK.sup_eq_top ▸ Submodule.mem_top : m ∈ Y ⊔ K)
    exact map_add X.mkQ y k ▸ add_mem (Submodule.mem_sup_left hyY)
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hkK))
end SClosedAndCLS

section GoldieExtending
variable {R M M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₂] [Module R M₂]

variable (R M) in
/-- A left `R`-module `M` is **Goldie-extending** (or **G-extending**,
`Module.IsGoldieExtending`, Akalan–Birkenmeier–Tercan) if for every submodule `X` of `M` there
exist complementary submodules `D` and `K` (`IsCompl D K`) such that `X ⊓ D` is essential in both
`X` and `D`. -/
class Module.IsGoldieExtending : Prop where
  /-- Every submodule `X` of `M` meets some direct summand `D` of `M` in a submodule essential in
  both `X` and `D`. -/
  exists_isCompl_and_isEssential_inf :
    ∀ X : Submodule R M, ∃ D K : Submodule R M,
      IsCompl D K ∧ TauCeti.IsEssential ((X ⊓ D).comap X.subtype) ∧
        TauCeti.IsEssential ((X ⊓ D).comap D.subtype)

/-- Characterization of `Module.IsGoldieExtending` via mutual essential intersections with direct
summands. -/
@[grind =]
theorem Module.isGoldieExtending_iff :
    Module.IsGoldieExtending R M ↔
      ∀ X : Submodule R M, ∃ D K : Submodule R M,
        IsCompl D K ∧ TauCeti.IsEssential ((X ⊓ D).comap X.subtype) ∧
          TauCeti.IsEssential ((X ⊓ D).comap D.subtype) :=
  ⟨fun h ↦ h.exists_isCompl_and_isEssential_inf, fun h ↦ ⟨h⟩⟩

variable (R M) in
/-- Definitional expansion of `Module.IsGoldieExtending`. -/
theorem Module.isGoldieExtending_def :
    Module.IsGoldieExtending R M =
      (∀ X : Submodule R M, ∃ D K : Submodule R M,
        IsCompl D K ∧ TauCeti.IsEssential ((X ⊓ D).comap X.subtype) ∧
          TauCeti.IsEssential ((X ⊓ D).comap D.subtype)) :=
  propext Module.isGoldieExtending_iff

/-- Goldie-extending modules are preserved across `R`-linear equivalences. -/
theorem Module.IsGoldieExtending.of_linearEquiv [Module.IsGoldieExtending R M] (e : M ≃ₗ[R] M₂) :
    Module.IsGoldieExtending R M₂ := by
  rw [Module.isGoldieExtending_iff]
  intro X₂
  obtain ⟨D, K, hDK, hessX, hessD⟩ :=
    Module.IsGoldieExtending.exists_isCompl_and_isEssential_inf (X₂.map e.symm.toLinearMap)
  refine ⟨D.map e.toLinearMap, K.map e.toLinearMap,
    (Submodule.orderIsoMapComap e).isCompl_iff.mp hDK,
    TauCeti.isEssential_comap_subtype_iff.mpr fun y hyX₂ hy0 ↦ ?_,
    TauCeti.isEssential_comap_subtype_iff.mpr ?_⟩
  · obtain ⟨r, ⟨⟨z, hzX₂, hzy⟩, hrD⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessX
      (e.symm y) ⟨y, hyX₂, rfl⟩ (fun h ↦ hy0 (e.symm.injective (by simpa using h)))
    exact ⟨r, ⟨X₂.smul_mem r hyX₂, e.symm (r • y), by simpa using hrD, e.apply_symm_apply _⟩,
      fun h ↦ hr0 (by rw [← map_smul, h, map_zero])⟩
  · rintro _ ⟨d, hdD, rfl⟩ hed0
    obtain ⟨r, ⟨⟨z, hzX₂, hzd⟩, hrD⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessD
      d hdD (fun h ↦ hed0 (by rw [h, map_zero]))
    have hrz : r • e d = z := by rw [← map_smul, ← hzd]; exact e.apply_symm_apply z
    exact ⟨r, ⟨hrz ▸ hzX₂, r • d, hrD, map_smul e r d⟩,
      fun h ↦ hr0 (e.injective (by simpa using h))⟩

/-- An `R`-linear equivalence preserves and reflects `Module.IsGoldieExtending`. -/
theorem LinearEquiv.isGoldieExtending_iff (e : M ≃ₗ[R] M₂) :
    Module.IsGoldieExtending R M ↔ Module.IsGoldieExtending R M₂ :=
  ⟨fun _ ↦ Module.IsGoldieExtending.of_linearEquiv e,
   fun _ ↦ Module.IsGoldieExtending.of_linearEquiv e.symm⟩

namespace Module.IsExtending
/-- Every extending (`CS`) left `R`-module is Goldie-extending. -/
instance instIsGoldieExtending [Module.IsExtending R M] : Module.IsGoldieExtending R M where
  exists_isCompl_and_isEssential_inf X :=
    let ⟨D, K, hDK, hXD, hess⟩ := Module.IsExtending.exists_isCompl_and_isEssential X
    ⟨D, K, hDK,
      by rw [inf_eq_left.mpr hXD, Submodule.comap_subtype_self]; exact TauCeti.isEssential_top,
      by rwa [inf_eq_left.mpr hXD]⟩
end Module.IsExtending

namespace Module.IsGoldieExtending
/-- Every Goldie-extending left `R`-module is a `CLS`-module. -/
instance instIsCLS [Module.IsGoldieExtending R M] : Module.IsCLS R M where
  exists_isCompl_of_isSClosed X hX := by
    obtain ⟨D, K, hDK, hessX, hessD⟩ :=
      Module.IsGoldieExtending.exists_isCompl_and_isEssential_inf X
    have hsub : Subsingleton (D.map X.mkQ) :=
      Module.subsingleton_of_isSingular_and_isNonsingular
        ((show (X ⊓ D).comap D.subtype = X.comap D.subtype by ext; simp) ▸ hessD).isSingular_map_mkQ
        (Submodule.isNonsingular hX (D.map X.mkQ))
    have hDX : D ≤ X := fun d hd ↦ (Submodule.Quotient.mk_eq_zero X).mp <| congrArg Subtype.val
      (Subsingleton.elim (⟨X.mkQ d, Submodule.mem_map_of_mem hd⟩ : D.map X.mkQ) 0)
    rw [inf_eq_right.mpr hDX] at hessX
    exact ⟨K, ((Submodule.IsClosedSubmodule.of_isCompl hDK) X hDX hessX) ▸ hDK⟩
end Module.IsGoldieExtending

/-- Over a nonsingular left `R`-module `M`, the properties `Module.IsExtending`,
`Module.IsGoldieExtending`, and `Module.IsCLS` are mutually equivalent. -/
theorem Module.IsNonsingular.isExtending_tfae (hM : Module.IsNonsingular R M) :
    List.TFAE [Module.IsExtending R M, Module.IsGoldieExtending R M, Module.IsCLS R M] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 1 := fun hCLS ↦
    Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl.mpr fun N hN ↦
      hCLS.exists_isCompl_of_isSClosed N (hN.isSClosed_of_isNonsingular hM)
  tfae_finish
end GoldieExtending

/-! ### 4. Idempotent lifting and Findlay–Lambek rational hulls -/

section IdempotentLiftCLS
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `K` is an essential submodule of `M` such that `Module.IsCLS R K` holds and every idempotent
endomorphism of `K` extends to an idempotent endomorphism of `M`, then `Module.IsCLS R M`. -/
theorem Module.IsCLS.of_isEssential_of_idempotent_lift {K : Submodule R M}
    (hK_ess : TauCeti.IsEssential K) [Module.IsCLS R K]
    (hlift : ∀ e : Module.End R K, IsIdempotentElem e →
      ∃ eBar : Module.End R M,
        IsIdempotentElem eBar ∧ ∀ x : K, eBar (K.subtype x) = K.subtype (e x)) :
    Module.IsCLS R M := by
  rw [Module.isCLS_iff]; intro N hN
  set NK : Submodule R K := N.comap K.subtype
  obtain ⟨L, hNKL⟩ := Module.IsCLS.exists_isCompl_of_isSClosed NK (hN.comap K.subtype)
  obtain ⟨eBar, heBar_idem, heBar_ext⟩ :=
    hlift (NK.projection L hNKL) (Submodule.isIdempotentElem_projection hNKL)
  have hCompl : IsCompl (LinearMap.range eBar) (LinearMap.ker eBar) :=
    (LinearMap.IsIdempotentElem.isProj_range eBar heBar_idem).isCompl
  have hrange_le : LinearMap.range eBar ≤ N := by
    rintro _ ⟨m, rfl⟩; set y : M := eBar m
    have hy_fix : eBar y = y := LinearMap.congr_fun heBar_idem.eq m
    have hI_le : K.comap (LinearMap.toSpanSingleton R M y) ≤
        Ideal.torsionOf R (M ⧸ N) (N.mkQ y) := fun r hr ↦ by
      have hry : r • y = eBar (K.subtype ⟨r • y, hr⟩) := by
        change r • y = eBar (r • y); rw [map_smul, hy_fix]
      rw [Ideal.mem_torsionOf_iff, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        hry, heBar_ext ⟨r • y, hr⟩]
      exact Submodule.projection_apply_mem hNKL ⟨r • y, hr⟩
    exact (Submodule.Quotient.mk_eq_zero N).mp <|
      (Module.isNonsingular_iff_forall_ne_zero.mp hN) (N.mkQ y)
        ((hK_ess.comap (LinearMap.toSpanSingleton R M y)).mono hI_le)
  have hess_in_N : TauCeti.IsEssential ((LinearMap.range eBar).comap N.subtype) :=
    TauCeti.isEssential_comap_subtype_iff.mpr fun n hnN hn0 ↦ by
      obtain ⟨r, hrK, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hK_ess n hn0
      refine ⟨r, ⟨r • n, ?_⟩, hr0⟩
      change eBar (K.subtype ⟨r • n, hrK⟩) = r • n; rw [heBar_ext ⟨r • n, hrK⟩]
      exact congrArg Subtype.val (Submodule.projection_apply_of_mem_left hNKL (N.smul_mem r hnN))
  exact ⟨LinearMap.ker eBar,
    ((Submodule.IsClosedSubmodule.of_isCompl hCompl) N hrange_le hess_in_N) ▸ hCompl⟩
end IdempotentLiftCLS

section RationalHullEnvelope
universe u v w w'
variable {R : Type u} {M : Type v} {E : Type w} {E' : Type w'}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E']

/-- The **Findlay–Lambek rational hull** of `M` inside an injective envelope `f : M →ₗ[R] E`,
defined as the intersection of the kernels of all `g : Module.End R E` killing `LinearMap.range f`.
-/
def TauCeti.IsInjectiveEnvelope.rationalHull {f : M →ₗ[R] E}
    (_ : TauCeti.IsInjectiveEnvelope f) : Submodule R E :=
  ⨅ (g : Module.End R E) (_ : LinearMap.range f ≤ LinearMap.ker g), LinearMap.ker g

/-- Definitional expansion of `TauCeti.IsInjectiveEnvelope.rationalHull`. -/
theorem TauCeti.IsInjectiveEnvelope.rationalHull_def {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    hf.rationalHull =
      ⨅ (g : Module.End R E) (_ : LinearMap.range f ≤ LinearMap.ker g), LinearMap.ker g := rfl

/-- Elementwise characterization of membership in `hf.rationalHull`. -/
@[simp, grind =]
theorem TauCeti.IsInjectiveEnvelope.mem_rationalHull_iff {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) {x : E} :
    x ∈ hf.rationalHull ↔
      ∀ g : Module.End R E, LinearMap.range f ≤ LinearMap.ker g → g x = 0 := by
  simp [TauCeti.IsInjectiveEnvelope.rationalHull_def]

/-- The image `LinearMap.range f` is contained in `hf.rationalHull`. -/
theorem TauCeti.IsInjectiveEnvelope.range_le_rationalHull {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) : LinearMap.range f ≤ hf.rationalHull :=
  fun _ hy ↦ hf.mem_rationalHull_iff.mpr fun _ hg ↦ hg hy

/-- The canonical embedding `M →ₗ[R] hf.rationalHull` corestricting `f`. -/
def TauCeti.IsInjectiveEnvelope.toRationalHull {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) : M →ₗ[R] hf.rationalHull :=
  f.codRestrict hf.rationalHull fun m ↦ hf.range_le_rationalHull ⟨m, rfl⟩

@[simp, grind =]
theorem TauCeti.IsInjectiveEnvelope.coe_toRationalHull_apply {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) (m : M) : (hf.toRationalHull m : E) = f m := rfl

/-- `hf.toRationalHull` is injective. -/
theorem TauCeti.IsInjectiveEnvelope.injective_toRationalHull {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) : Function.Injective hf.toRationalHull :=
  fun _ _ h ↦ hf.injective (congrArg Subtype.val h)

/-- `hf.toRationalHull` has essential range in `hf.rationalHull`. -/
theorem TauCeti.IsInjectiveEnvelope.isEssential_range_toRationalHull {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    TauCeti.IsEssential (LinearMap.range hf.toRationalHull) := by
  have hrange : LinearMap.range hf.toRationalHull =
      (LinearMap.range f).comap hf.rationalHull.subtype := by
    ext ⟨y, hy⟩; simp [TauCeti.IsInjectiveEnvelope.toRationalHull, Subtype.ext_iff]
  exact hrange ▸ hf.isEssential_range.comap hf.rationalHull.subtype

/-- Any `R`-linear isomorphism `φ : E ≃ₗ[R] E'` commuting with two injective envelopes `f` and `f'`
maps `hf.rationalHull` onto `hf'.rationalHull`. -/
theorem TauCeti.IsInjectiveEnvelope.map_rationalHull {f : M →ₗ[R] E} {f' : M →ₗ[R] E'}
    (hf : TauCeti.IsInjectiveEnvelope f) (hf' : TauCeti.IsInjectiveEnvelope f')
    {φ : E ≃ₗ[R] E'} (hφ : φ.toLinearMap ∘ₗ f = f') :
    hf.rationalHull.map φ.toLinearMap = hf'.rationalHull := by
  ext y
  rw [Submodule.mem_map_equiv, hf.mem_rationalHull_iff, hf'.mem_rationalHull_iff]
  refine ⟨fun h g' hg' ↦ ?_, fun h g hg ↦ ?_⟩
  · let g : Module.End R E := φ.symm.toLinearMap ∘ₗ g' ∘ₗ φ.toLinearMap
    have hg : LinearMap.range f ≤ LinearMap.ker g := by
      rintro _ ⟨m, rfl⟩; have hfm : φ (f m) = f' m := LinearMap.congr_fun hφ m
      change φ.symm (g' (φ (f m))) = 0; rw [hfm, hg' ⟨m, rfl⟩, map_zero]
    have h0 : φ.symm (g' (φ (φ.symm y))) = 0 := h g hg
    rw [φ.apply_symm_apply] at h0
    exact (map_eq_zero_iff φ.symm φ.symm.injective).mp h0
  · let g' : Module.End R E' := φ.toLinearMap ∘ₗ g ∘ₗ φ.symm.toLinearMap
    have hg' : LinearMap.range f' ≤ LinearMap.ker g' := by
      rintro _ ⟨m, rfl⟩; change φ (g (φ.symm (f' m))) = 0
      rw [φ.symm_apply_eq.mpr (LinearMap.congr_fun hφ m).symm, hg ⟨m, rfl⟩, map_zero]
    exact (map_eq_zero_iff φ φ.injective).mp (h g' hg')

/-- **Uniqueness of the rational hull**: across any two injective envelopes `f : M →ₗ[R] E` and
`f' : M →ₗ[R] E'` (under `[Small.{w} R] [Small.{w'} R]`), `hf.rationalHull` and `hf'.rationalHull`
are `R`-linearly equivalent via a map commuting with `toRationalHull`. -/
noncomputable def TauCeti.IsInjectiveEnvelope.rationalHullEquiv
    [Small.{w} R] [Small.{w'} R] {f : M →ₗ[R] E} {f' : M →ₗ[R] E'}
    (hf : TauCeti.IsInjectiveEnvelope f) (hf' : TauCeti.IsInjectiveEnvelope f') :
    hf.rationalHull ≃ₗ[R] hf'.rationalHull :=
  let φ := (hf.exists_linearEquiv hf').choose
  hf.rationalHull.equivMapOfInjective φ.toLinearMap φ.injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (hf.map_rationalHull hf' (hf.exists_linearEquiv hf').choose_spec)

@[simp, grind =]
theorem TauCeti.IsInjectiveEnvelope.rationalHullEquiv_toRationalHull
    [Small.{w} R] [Small.{w'} R] {f : M →ₗ[R] E} {f' : M →ₗ[R] E'}
    (hf : TauCeti.IsInjectiveEnvelope f) (hf' : TauCeti.IsInjectiveEnvelope f') (m : M) :
    hf.rationalHullEquiv hf' (hf.toRationalHull m) = hf'.toRationalHull m :=
  Subtype.ext (LinearMap.congr_fun (hf.exists_linearEquiv hf').choose_spec m)

/-- Every endomorphism `u : Module.End R M` extends uniquely along `hf.toRationalHull` to an
endomorphism of `hf.rationalHull`. -/
theorem TauCeti.IsInjectiveEnvelope.existsUnique_end_rationalHull
    [Small.{w} R] {f : M →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f) (u : Module.End R M) :
    ∃! uBar : Module.End R hf.rationalHull,
      uBar ∘ₗ hf.toRationalHull = hf.toRationalHull ∘ₗ u := by
  have : Module.Injective R E := hf.moduleInjective
  obtain ⟨φ, hφ⟩ := Module.Injective.extension_property R E M E f hf.injective (f ∘ₗ u)
  have hφ_mem : ∀ x ∈ hf.rationalHull, φ x ∈ hf.rationalHull := fun x hx ↦
    hf.mem_rationalHull_iff.mpr fun g hg ↦ hf.mem_rationalHull_iff.mp hx (g ∘ₗ φ) (by
      rintro _ ⟨m, rfl⟩; have hfm : φ (f m) = f (u m) := LinearMap.congr_fun hφ m
      change g (φ (f m)) = 0; rw [hfm]; exact hg ⟨u m, rfl⟩)
  let uBar : Module.End R hf.rationalHull :=
    (φ ∘ₗ hf.rationalHull.subtype).codRestrict hf.rationalHull fun x ↦ hφ_mem x.val x.property
  refine ⟨uBar, LinearMap.ext fun m ↦ Subtype.ext (LinearMap.congr_fun hφ m), fun ψ hψ ↦ ?_⟩
  obtain ⟨φ', hφ'⟩ := Module.Injective.extension_property R E hf.rationalHull E
    hf.rationalHull.subtype hf.rationalHull.injective_subtype (hf.rationalHull.subtype ∘ₗ ψ)
  have hdiff_ker : LinearMap.range f ≤ LinearMap.ker (φ' - φ) := by
    rintro _ ⟨m, rfl⟩
    have h1 : φ' (f m) = (ψ (hf.toRationalHull m) : E) :=
      LinearMap.congr_fun hφ' (hf.toRationalHull m)
    have h2 : (ψ (hf.toRationalHull m) : E) = f (u m) :=
      congrArg Subtype.val (LinearMap.congr_fun hψ m)
    have h3 : φ (f m) = f (u m) := LinearMap.congr_fun hφ m
    change φ' (f m) - φ (f m) = 0; rw [h1, h2, h3, sub_self]
  ext x
  have h0 : (φ' - φ) x.val = 0 := hf.mem_rationalHull_iff.mp x.property (φ' - φ) hdiff_ker
  have hφ'x : φ' x.val = (ψ x : E) := LinearMap.congr_fun hφ' x
  exact sub_eq_zero.mp (hφ'x ▸ h0 : (ψ x : E) - φ x.val = 0)

/-- Every idempotent endomorphism `e : Module.End R M` extends to an idempotent endomorphism of
`hf.rationalHull`. -/
theorem TauCeti.IsInjectiveEnvelope.exists_idempotent_end_rationalHull
    [Small.{w} R] {f : M →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f)
    {e : Module.End R M} (he : IsIdempotentElem e) :
    ∃ eBar : Module.End R hf.rationalHull,
      IsIdempotentElem eBar ∧ eBar ∘ₗ hf.toRationalHull = hf.toRationalHull ∘ₗ e := by
  obtain ⟨eBar, heBar_comp, heBar_uniq⟩ := hf.existsUnique_end_rationalHull e
  refine ⟨eBar, heBar_uniq (eBar * eBar) ?_, heBar_comp⟩
  change eBar ∘ₗ (eBar ∘ₗ hf.toRationalHull) = hf.toRationalHull ∘ₗ e
  rw [heBar_comp, ← LinearMap.comp_assoc, heBar_comp, LinearMap.comp_assoc]
  exact congrArg (hf.toRationalHull ∘ₗ ·) he.eq

/-- If `M` is a `CLS`-module, then its rational hull `hf.rationalHull` inside any injective
envelope `f : M →ₗ[R] E` (under `[Small.{w} R]`) is a `CLS`-module. -/
theorem TauCeti.IsInjectiveEnvelope.isCLS_rationalHull
    [Small.{w} R] {f : M →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f) [Module.IsCLS R M] :
    Module.IsCLS R hf.rationalHull := by
  set K : Submodule R hf.rationalHull := LinearMap.range hf.toRationalHull
  let eK : M ≃ₗ[R] K := LinearEquiv.ofInjective hf.toRationalHull hf.injective_toRationalHull
  have : Module.IsCLS R K := Module.IsCLS.of_linearEquiv eK
  refine Module.IsCLS.of_isEssential_of_idempotent_lift hf.isEssential_range_toRationalHull
    fun e₀ he₀ ↦ ?_
  let e : Module.End R M := eK.symm.toLinearMap ∘ₗ e₀ ∘ₗ eK.toLinearMap
  have he_idem : IsIdempotentElem e := LinearMap.ext fun m ↦ by
    change eK.symm (e₀ (eK (eK.symm (e₀ (eK m))))) = eK.symm (e₀ (eK m))
    rw [eK.apply_symm_apply]; exact congrArg eK.symm (LinearMap.congr_fun he₀.eq (eK m))
  obtain ⟨eBar, heBar_idem, heBar_ext⟩ := hf.exists_idempotent_end_rationalHull he_idem
  refine ⟨eBar, heBar_idem, fun x ↦ ?_⟩
  obtain ⟨m, rfl⟩ := eK.surjective x
  have hval : eBar (hf.toRationalHull m) = hf.toRationalHull (e m) :=
    LinearMap.congr_fun heBar_ext m
  change eBar (hf.toRationalHull m) = K.subtype (e₀ (eK m))
  rw [hval]; exact congrArg K.subtype (eK.apply_symm_apply (e₀ (eK m)))

/-- For a nonsingular module `M`, `hf.rationalHull = ⊤`. -/
theorem TauCeti.IsInjectiveEnvelope.rationalHull_eq_top_of_isNonsingular
    {f : M →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f) (hM : Module.IsNonsingular R M) :
    hf.rationalHull = ⊤ := by
  have hE : Module.IsNonsingular R E := hf.isNonsingular_iff.mp hM
  refine eq_top_iff.mpr fun x _ ↦ hf.mem_rationalHull_iff.mpr fun g hg ↦ ?_
  have hsub : Subsingleton (LinearMap.range g) :=
    Module.subsingleton_of_isSingular_and_isNonsingular
      (g.quotKerEquivRange.isSingular_iff.mp (hf.isEssential_range.mono hg).isSingular_quotient)
      (Submodule.isNonsingular hE (LinearMap.range g))
  exact congrArg Subtype.val (Subsingleton.elim (⟨g x, ⟨x, rfl⟩⟩ : LinearMap.range g) 0)
end RationalHullEnvelope

section CanonicalRationalHull
universe u
variable (R M : Type u) [Ring R] [AddCommGroup M] [Module R M]

/-- Canonical injective-envelope carrier of `M` in `Type u`. -/
noncomputable def Module.chosenInjectiveEnvelopeCarrier : Type u :=
  (TauCeti.exists_isInjectiveEnvelope R M).choose

noncomputable instance Module.instAddCommGroupChosenInjectiveEnvelopeCarrier :
    AddCommGroup (Module.chosenInjectiveEnvelopeCarrier R M) :=
  (TauCeti.exists_isInjectiveEnvelope R M).choose_spec.choose

noncomputable instance Module.instModuleChosenInjectiveEnvelopeCarrier :
    Module R (Module.chosenInjectiveEnvelopeCarrier R M) :=
  (TauCeti.exists_isInjectiveEnvelope R M).choose_spec.choose_spec.choose

/-- Structure embedding into `Module.chosenInjectiveEnvelopeCarrier R M`. -/
noncomputable def Module.chosenInjectiveEnvelopeMap :
    M →ₗ[R] Module.chosenInjectiveEnvelopeCarrier R M :=
  (TauCeti.exists_isInjectiveEnvelope R M).choose_spec.choose_spec.choose_spec.choose

/-- `Module.chosenInjectiveEnvelopeMap R M` is an injective envelope of `M`. -/
theorem Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap :
    TauCeti.IsInjectiveEnvelope (Module.chosenInjectiveEnvelopeMap R M) :=
  (TauCeti.exists_isInjectiveEnvelope R M).choose_spec.choose_spec.choose_spec.choose_spec

/-- The canonical **rational hull** `Module.rationalHull R M : Type u` of a left `R`-module `M`,
constructed inside `Module.chosenInjectiveEnvelopeCarrier R M`. -/
def Module.rationalHull : Type u :=
  (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M).rationalHull

noncomputable instance Module.instAddCommGroupRationalHull :
    AddCommGroup (Module.rationalHull R M) :=
  Submodule.addCommGroup (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M).rationalHull

noncomputable instance Module.instModuleRationalHull :
    Module R (Module.rationalHull R M) :=
  Submodule.module (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M).rationalHull

/-- The canonical injective essential `R`-linear embedding `M →ₗ[R] Module.rationalHull R M`. -/
noncomputable def Module.toRationalHull : M →ₗ[R] Module.rationalHull R M :=
  (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M).toRationalHull

/-- `Module.toRationalHull R M` is injective. -/
theorem Module.injective_toRationalHull : Function.Injective (Module.toRationalHull R M) :=
  (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M).injective_toRationalHull

/-- `Module.toRationalHull R M` has essential range in `Module.rationalHull R M`. -/
theorem Module.isEssential_range_toRationalHull :
    TauCeti.IsEssential (LinearMap.range (Module.toRationalHull R M)) :=
  (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M).isEssential_range_toRationalHull

variable {R M} in
/-- For any injective envelope `f : M →ₗ[R] E` with `E : Type u`, `hf.rationalHull` is
`R`-linearly equivalent to `Module.rationalHull R M` under `M`. -/
noncomputable def TauCeti.IsInjectiveEnvelope.equivModuleRationalHull
    {E : Type u} [AddCommGroup E] [Module R E] {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) : hf.rationalHull ≃ₗ[R] Module.rationalHull R M :=
  hf.rationalHullEquiv (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M)

variable {R M} in
@[simp, grind =]
theorem TauCeti.IsInjectiveEnvelope.equivModuleRationalHull_toRationalHull
    {E : Type u} [AddCommGroup E] [Module R E] {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) (m : M) :
    hf.equivModuleRationalHull (hf.toRationalHull m) = Module.toRationalHull R M m :=
  hf.rationalHullEquiv_toRationalHull (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M) m

variable {R M} in
/-- If `M` is a `CLS`-module, then `Module.rationalHull R M` is a `CLS`-module. -/
instance Module.IsCLS.rationalHull [Module.IsCLS R M] :
    Module.IsCLS R (Module.rationalHull R M) :=
  (Module.isInjectiveEnvelope_chosenInjectiveEnvelopeMap R M).isCLS_rationalHull

end CanonicalRationalHull

/-! ### 5. Non-vacuity and separation witnesses -/

section SeparationWitnesses

/-- The finite cyclic group `ZMod 4` is a singular `ℤ`-module. -/
theorem Module.isSingular_int_zmod_four : Module.IsSingular ℤ (ZMod 4) := by
  rw [Module.isSingular_iff_forall]
  refine fun x ↦ (Module.IsUniform.isEssential_of_ne_bot
    ((Submodule.ne_bot_iff (Ideal.span ({(4 : ℤ)} : Set ℤ))).mpr
      ⟨4, Ideal.mem_span_singleton_self 4, by decide⟩)).mono fun r hr ↦ ?_
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [Ideal.mem_torsionOf_iff, mul_comm, mul_smul, show (4 : ℤ) • x = 0 by fin_cases x <;> decide,
    smul_zero]

private lemma isEssential_span_two_zmod_four :
    TauCeti.IsEssential (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) :=
  TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ by
    fin_cases x
    · exact (hx0 rfl).elim
    · exact ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩, by decide⟩
    · exact ⟨1, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩, by decide⟩
    · exact ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩, by decide⟩

/-- The regular module of `ZMod 4` is not singular (`Z(ZMod 4) ≠ ⊤`). -/
theorem Module.not_isSingular_zmod_four_self : ¬ Module.IsSingular (ZMod 4) (ZMod 4) := fun h ↦ by
  have h1 : Ideal.torsionOf (ZMod 4) (ZMod 4) (1 : ZMod 4) = ⊥ := by
    ext r; simp [Ideal.mem_torsionOf_iff]
  have hsub : Subsingleton (ZMod 4) :=
    (Submodule.subsingleton_iff (ZMod 4)).mp <|
      TauCeti.isEssential_bot_iff.mp (h1 ▸ Module.isSingular_iff_forall.mp h 1)
  exact absurd (@Subsingleton.elim (ZMod 4) hsub 0 1) (by decide)

/-- Over `ZMod 4`, the second singular submodule of the regular module equals `⊤`. -/
theorem Module.secondSingularSubmodule_zmod_four_self :
    Module.secondSingularSubmodule (ZMod 4) (ZMod 4) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_secondSingularSubmodule_iff_isEssential.mpr <|
    isEssential_span_two_zmod_four.mono fun r hr ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact Module.mem_singularSubmodule_iff.mpr (isEssential_span_two_zmod_four.mono fun s hs ↦ by
        obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.mp hs
        rw [Ideal.mem_torsionOf_iff]; change (2 * m) * ((2 * k) * x) = 0
        fin_cases x <;> fin_cases k <;> fin_cases m <;> decide)

/-- Strict inequality witness: over `ZMod 4`, `Z(ZMod 4) < Z₂(ZMod 4)`. -/
theorem Module.singularSubmodule_lt_secondSingularSubmodule_zmod_four :
    Module.singularSubmodule (ZMod 4) (ZMod 4) <
      Module.secondSingularSubmodule (ZMod 4) (ZMod 4) := by
  rw [Module.secondSingularSubmodule_zmod_four_self, lt_top_iff_ne_top]
  exact Module.not_isSingular_zmod_four_self

private lemma injective_zmod_four_self : Module.Injective (ZMod 4) (ZMod 4) := by
  rw [Module.injective_iff_forall_isBaerMultiplier]
  intro I α
  by_cases h1 : (1 : ZMod 4) ∈ I
  · refine ⟨α ⟨1, h1⟩, fun a ↦ ?_⟩
    conv_lhs => rw [show a = (a : ZMod 4) • ⟨1, h1⟩ from Subtype.ext (mul_one (a : ZMod 4)).symm]
    exact α.map_smul (a : ZMod 4) ⟨1, h1⟩
  · have hmem : ∀ a : I, (a : ZMod 4) = 0 ∨ (a : ZMod 4) = 2 := fun ⟨a, ha⟩ ↦ by
      fin_cases a
      exacts [Or.inl rfl, (h1 ha).elim, Or.inr rfl,
        (h1 ((show -(3 : ZMod 4) = 1 by decide) ▸ neg_mem ha)).elim]
    by_cases h2 : (2 : ZMod 4) ∈ I
    · have h22 : (2 : ZMod 4) • (⟨2, h2⟩ : I) = 0 :=
        Subtype.ext (show (2 : ZMod 4) • (2 : ZMod 4) = 0 by decide)
      have hα2 : (2 : ZMod 4) * α ⟨2, h2⟩ = 0 := by
        simpa using (α.map_smul (2 : ZMod 4) ⟨2, h2⟩).symm.trans (by rw [h22, map_zero])
      obtain ⟨c, hc⟩ :=
        (by decide : ∀ y : ZMod 4, 2 * y = 0 → ∃ c : ZMod 4, 2 * c = y) (α ⟨2, h2⟩) hα2
      refine ⟨c, fun a ↦ (hmem a).elim (fun ha0 ↦ by rw [show a = 0 from Subtype.ext ha0]; simp)
        fun ha2 ↦ by rw [show a = ⟨2, h2⟩ from Subtype.ext ha2]; exact hc.symm⟩
    · exact ⟨0, fun a ↦ (hmem a).elim (fun ha0 ↦ by rw [show a = 0 from Subtype.ext ha0]; simp)
        fun ha2 ↦ (h2 (ha2 ▸ a.property)).elim⟩

/-- Inside its injective envelope `ZMod 4`, the essential ideal `Ideal.span {2}` has proper
rational hull (`hf.rationalHull ≠ ⊤`). -/
theorem Module.exists_rationalHull_ne_top_zmod_four :
    ∃ hf : TauCeti.IsInjectiveEnvelope (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))).subtype,
      hf.rationalHull ≠ ⊤ := by
  let _ : Module.Injective (ZMod 4) (ZMod 4) := injective_zmod_four_self
  set I : Ideal (ZMod 4) := Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))
  let hf : TauCeti.IsInjectiveEnvelope I.subtype :=
    TauCeti.isInjectiveEnvelope_subtype_iff.mpr isEssential_span_two_zmod_four
  refine ⟨hf, fun htop ↦ absurd (hf.mem_rationalHull_iff.mp
    (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ hf.rationalHull)
    (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) ?_) (by decide)⟩
  rw [Submodule.range_subtype]
  intro x hx; obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  change (2 : ZMod 4) * (2 * k) = 0; fin_cases k <;> decide

/-- Separation witness: in `ℤ × ZMod 2` over `ℤ`, the closed submodule `Submodule.span ℤ {(2, 1)}`
is not `S`-closed. -/
theorem Submodule.not_isSClosed_span_two_one_int_prod_zmod_two :
    ¬ (Submodule.span ℤ {((2 : ℤ), (1 : ZMod 2))}).IsSClosed := by
  set A : Submodule ℤ (ℤ × ZMod 2) := Submodule.span ℤ {((2 : ℤ), (1 : ZMod 2))}
  rw [Submodule.isSClosed_iff, Module.isNonsingular_iff_forall_ne_zero]
  intro hns
  have hess : TauCeti.IsEssential (Ideal.torsionOf ℤ ((ℤ × ZMod 2) ⧸ A) (A.mkQ (0, 1))) :=
    (Module.IsUniform.isEssential_of_ne_bot ((Submodule.ne_bot_iff
      (Ideal.span ({(2 : ℤ)} : Set ℤ))).mpr ⟨2, Ideal.mem_span_singleton_self 2, by decide⟩)).mono
      fun r hr ↦ by
        obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hr
        rw [Ideal.mem_torsionOf_iff, ← map_smul, mul_comm, mul_smul,
          show (2 : ℤ) • ((0 : ℤ), (1 : ZMod 2)) = 0 by ext <;> decide, smul_zero, map_zero]
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero A).mp (hns (A.mkQ (0, 1)) hess))
  have hk1 : k * 2 = 0 := by simpa using (Prod.mk.inj hk).1
  have hk0 : k = 0 := by omega
  rw [hk0, zero_smul] at hk
  exact absurd (Prod.mk.inj hk).2 (by decide)

/-- Separation witness: `ℤ × ZMod 2` over `ℤ` is Goldie-extending (whereas
`Module.not_isExtending_int_prod_zmod_two` shows it is not extending). -/
theorem Module.isGoldieExtending_int_prod_zmod_two :
    Module.IsGoldieExtending ℤ (ℤ × ZMod 2) where
  exists_isCompl_and_isEssential_inf X := by
    classical
    set D₁ : Submodule ℤ (ℤ × ZMod 2) := (⊤ : Submodule ℤ ℤ).prod ⊥
    set D₂ : Submodule ℤ (ℤ × ZMod 2) := (⊥ : Submodule ℤ ℤ).prod ⊤
    have hD₁₂ : IsCompl D₁ D₂ := ⟨Submodule.disjoint_def.mpr fun ⟨a, b⟩ ⟨_, hb⟩ ⟨ha, _⟩ ↦
      Prod.ext ha hb, codisjoint_iff_le_sup.mpr fun ⟨a, b⟩ _ ↦
      Submodule.mem_sup.mpr ⟨(a, 0), ⟨trivial, rfl⟩, (0, b), ⟨rfl, trivial⟩, by simp⟩⟩
    by_cases hX_le : X ≤ D₂
    · by_cases h01 : ((0 : ℤ), (1 : ZMod 2)) ∈ X
      · have hX_eq : X = D₂ := le_antisymm hX_le fun ⟨a, b⟩ ⟨ha, _⟩ ↦ by
          change a = 0 at ha; subst ha
          fin_cases b; exacts [zero_mem X, h01]
        subst hX_eq; refine ⟨D₂, D₁, hD₁₂.symm, ?_, ?_⟩ <;>
          (rw [inf_idem, Submodule.comap_subtype_self]; exact TauCeti.isEssential_top)
      · have hX_bot : X = ⊥ := (Submodule.eq_bot_iff X).mpr fun ⟨a, b⟩ hx ↦ by
          have ha : a = 0 := (hX_le hx).1; subst ha
          fin_cases b; exacts [rfl, (h01 hx).elim]
        subst hX_bot; refine ⟨⊥, ⊤, isCompl_bot_top, ?_, ?_⟩ <;>
          (rw [inf_idem, Submodule.comap_subtype_self]; exact TauCeti.isEssential_top)
    · obtain ⟨⟨a, b⟩, habX, hab_not⟩ := Set.not_subset.mp hX_le
      have ha0 : a ≠ 0 := fun ha ↦ hab_not ⟨ha, trivial⟩
      by_cases h01 : ((0 : ℤ), (1 : ZMod 2)) ∈ X
      · have ha0_mem : ((a : ℤ), (0 : ZMod 2)) ∈ X := by
          fin_cases b
          · exact habX
          · exact (show (a, (1 : ZMod 2)) - (0, 1) = (a, 0) by ext <;> simp) ▸ sub_mem habX h01
        refine ⟨⊤, ⊥, isCompl_top_bot, ?_, ?_⟩
        · rw [inf_top_eq, Submodule.comap_subtype_self]; exact TauCeti.isEssential_top
        · rw [inf_top_eq, TauCeti.isEssential_comap_subtype_iff]
          rintro ⟨x, y⟩ - hxy0
          by_cases hx0 : x = 0
          · subst hx0; fin_cases y
            · exact (hxy0 rfl).elim
            · exact ⟨1, (one_smul ℤ ((0 : ℤ), (1 : ZMod 2))).symm ▸ h01, by decide⟩
          · refine ⟨2 * a, ?_,
              fun h ↦ mul_ne_zero (mul_ne_zero (by decide) ha0) hx0 (Prod.mk.inj h).1⟩
            have h2y : (2 : ℤ) • y = 0 := by fin_cases y <;> decide
            have heq : (2 * a) • (x, y) = (2 * x) • (a, (0 : ZMod 2)) := by
              ext
              · simp; ring
              · simp [mul_comm, mul_smul, h2y]
            exact heq ▸ X.smul_mem (2 * x) ha0_mem
      · refine ⟨D₁, D₂, hD₁₂, TauCeti.isEssential_comap_subtype_iff.mpr ?_,
          TauCeti.isEssential_comap_subtype_iff.mpr ?_⟩
        · rintro ⟨x, y⟩ hxyX hxy0
          have hx0 : x ≠ 0 := fun hx ↦ by subst hx; fin_cases y; exacts [hxy0 rfl, h01 hxyX]
          have h2y : (2 : ℤ) • y = 0 := by fin_cases y <;> decide
          exact ⟨2, ⟨X.smul_mem 2 hxyX, trivial, h2y⟩,
            fun h ↦ mul_ne_zero (by decide) hx0 (Prod.mk.inj h).1⟩
        · rintro ⟨n, y⟩ ⟨-, hy0⟩ hny0
          change y = 0 at hy0; subst hy0
          have hn0 : n ≠ 0 := fun hn ↦ hny0 (Prod.ext hn rfl)
          have h2b : (2 : ℤ) • b = 0 := by fin_cases b <;> decide
          have h2a_mem : (2 * a, (0 : ZMod 2)) ∈ X :=
            (Prod.ext rfl h2b : (2 : ℤ) • (a, b) = (2 * a, 0)) ▸ X.smul_mem 2 habX
          refine ⟨2 * a, ⟨?_, trivial, by simp⟩,
            fun h ↦ mul_ne_zero (mul_ne_zero (by decide) ha0) hn0 (Prod.mk.inj h).1⟩
          exact (show (2 * a) • (n, (0 : ZMod 2)) = n • (2 * a, 0) by ext <;> simp [mul_comm]) ▸
            X.smul_mem n h2a_mem

/-- Consequently, `ℤ × ZMod 2` is a `CLS`-module over `ℤ` that is not extending. -/
theorem Module.isCLS_int_prod_zmod_two : Module.IsCLS ℤ (ℤ × ZMod 2) :=
  let _ := Module.isGoldieExtending_int_prod_zmod_two; inferInstance

/-- Non-tautology witness for `Module.IsCLS`: over `Polynomial ℤ`, the nonsingular free module
`Polynomial ℤ × Polynomial ℤ` is not a `CLS`-module. -/
theorem Module.not_isCLS_polynomial_int_prod :
    ¬ Module.IsCLS (Polynomial ℤ) (Polynomial ℤ × Polynomial ℤ) := by
  set v : Polynomial ℤ × Polynomial ℤ := (2, Polynomial.X)
  set N := Submodule.span (Polynomial ℤ) {v}
  have h2_ne : (2 : Polynomial ℤ) ≠ 0 := fun h2 ↦ by
    have := congrArg (fun u : Polynomial ℤ ↦ u.coeff 0) h2; norm_num at this
  have hN_sclosed : N.IsSClosed := by
    rw [Submodule.isSClosed_iff, Module.isNonsingular_iff_forall_ne_zero]
    rintro q hq; obtain ⟨⟨f, g⟩, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨p, hp_mem, hp0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hq 1 one_ne_zero
    rw [smul_eq_mul, mul_one] at hp_mem hp0
    rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      at hp_mem
    obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.mp hp_mem
    have hpf : p * f = h * 2 := by simpa [v] using (Prod.mk.inj hh).1.symm
    have hpg : p * g = h * Polynomial.X := by simpa [v] using (Prod.mk.inj hh).2.symm
    have hXf : Polynomial.X * f = 2 * g := mul_left_cancel₀ hp0 <| by
      calc p * (Polynomial.X * f) = Polynomial.X * (p * f) := by ring
        _ = 2 * (h * Polynomial.X) := by rw [hpf]; ring
        _ = p * (2 * g) := by rw [← hpg]; ring
    have hfc : 2 * g.divX = f := by
      ext n
      have hcoeff := congrArg (fun u : Polynomial ℤ ↦ u.coeff (n + 1)) hXf
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul] at hcoeff
      rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_divX, ← hcoeff]
    have hgc : Polynomial.X * g.divX = g := mul_left_cancel₀ h2_ne <| by
      calc (2 : Polynomial ℤ) * (Polynomial.X * g.divX) = Polynomial.X * f := by rw [← hfc]; ring
        _ = 2 * g := hXf
    exact (Submodule.Quotient.mk_eq_zero N).mpr <| Submodule.mem_span_singleton.mpr
      ⟨g.divX, Prod.ext (by simpa [v, mul_comm] using hfc) (by simpa [v, mul_comm] using hgc)⟩
  intro hCLS; obtain ⟨K, hNK⟩ := hCLS.exists_isCompl_of_isSClosed N hN_sclosed
  obtain ⟨a, haN, k₁, hk₁K, hak₁⟩ := Submodule.mem_sup.mp
    (hNK.sup_eq_top ▸ Submodule.mem_top : ((1 : Polynomial ℤ), (0 : Polynomial ℤ)) ∈ N ⊔ K)
  obtain ⟨b, hbN, k₂, hk₂K, hbk₂⟩ := Submodule.mem_sup.mp
    (hNK.sup_eq_top ▸ Submodule.mem_top : ((0 : Polynomial ℤ), (1 : Polynomial ℤ)) ∈ N ⊔ K)
  obtain ⟨p₁, rfl⟩ := Submodule.mem_span_singleton.mp haN
  obtain ⟨p₂, rfl⟩ := Submodule.mem_span_singleton.mp hbN
  have hk_comb : (2 : Polynomial ℤ) • k₁ + (Polynomial.X : Polynomial ℤ) • k₂ ∈ N := by
    have heq : (2 : Polynomial ℤ) • k₁ + (Polynomial.X : Polynomial ℤ) • k₂ =
        (1 - 2 * p₁ - Polynomial.X * p₂) • v := by
      rw [eq_sub_of_add_eq' hak₁, eq_sub_of_add_eq' hbk₂]
      exact Prod.ext (by simp [v]; ring) (by simp [v]; ring)
    exact heq ▸ N.smul_mem _ (Submodule.mem_span_singleton_self v)
  have hk_zero : (2 : Polynomial ℤ) • k₁ + (Polynomial.X : Polynomial ℤ) • k₂ = 0 :=
    Submodule.disjoint_def.mp hNK.disjoint _ hk_comb
      (add_mem (K.smul_mem (2 : Polynomial ℤ) hk₁K)
        (K.smul_mem (Polynomial.X : Polynomial ℤ) hk₂K))
  have hv_eq : (2 * p₁ + Polynomial.X * p₂) • v = v := by
    calc (2 * p₁ + Polynomial.X * p₂) • v
        = (2 : Polynomial ℤ) • (p₁ • v) + (Polynomial.X : Polynomial ℤ) • (p₂ • v) +
            ((2 : Polynomial ℤ) • k₁ + (Polynomial.X : Polynomial ℤ) • k₂) := by
          rw [hk_zero, add_zero, add_smul, mul_smul, mul_smul]
      _ = (2 : Polynomial ℤ) • (p₁ • v + k₁) + (Polynomial.X : Polynomial ℤ) • (p₂ • v + k₂) := by
          simp [smul_add, add_add_add_comm]
      _ = v := by rw [hak₁, hbk₂]; exact Prod.ext (by simp [v]) (by simp [v])
  have hpoly : 2 * p₁ + Polynomial.X * p₂ = 1 :=
    mul_right_cancel₀ h2_ne (by simpa [v] using (Prod.mk.inj hv_eq).1)
  have hcoeff0 := congrArg (fun u : Polynomial ℤ ↦ u.coeff 0) hpoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul_zero,
    add_zero, (AddMonoidAlgebra.coeff_one_zero (M := ℕ))] at hcoeff0
  omega
end SeparationWitnesses
