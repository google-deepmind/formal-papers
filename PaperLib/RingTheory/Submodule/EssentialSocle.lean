module

public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular
public import PaperLib.RingTheory.SimpleModule.Socle
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Colon

import Mathlib.Data.Fintype.Lattice

/-!
# Singular Submodule Equivalences, Quotient Essentiality, Idempotents, and Essential Socle

Let `R` be a semiring or associative unital ring and let `M` be a left `R`-module. Building on
`Module.singularSubmodule` and `Module.IsNonsingular` from
`PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular`, together with
`TauCeti.IsEssential` from `TauCeti.Algebra.Module.Submodule.Essential` and `TauCeti.socle` from
`PaperLib.RingTheory.SimpleModule.Socle`, this module establishes functoriality and quotient
criteria for singular submodules (`Module.singularSubmodule R M = ⊤`), vanishing of singular
idempotents, finite-infimum and colon-ideal preservation of essentiality, and the essential-infimum
and cyclic-submodule characterizations of the module socle:

* **Functorial equivalences and full-singularity closure**: every `R`-linear equivalence
  `e : M ≃ₗ[R] N` maps `Module.singularSubmodule R M` onto `Module.singularSubmodule R N`
  (`LinearEquiv.map_singularSubmodule`) and induces `LinearEquiv.singularSubmoduleEquiv`; full
  singularity (`Module.singularSubmodule R M = ⊤`) is characterized elementwise
  (`Module.singularSubmodule_eq_top_iff`) and passes along injective and surjective linear maps,
  submodules, quotients, and linear equivalences.
* **Quotient essentiality, nonsingularity over domains, and singular idempotents**: for a left
  ideal `I : Ideal R`, `TauCeti.IsEssential I ↔ Module.singularSubmodule R (R ⧸ I) = ⊤`
  (`Ideal.isEssential_iff_singularSubmodule_quotient_eq_top`); nonsingular modules admit no nonzero
  submodules with top singular submodule
  (`Module.IsNonsingular.singularSubmodule_ne_top_of_ne_bot`);
  torsion-free modules over domains are nonsingular (`Module.isNonsingular_of_isTorsionFree`); and
  every idempotent in the left or right singular ideal vanishes
  (`IsIdempotentElem.eq_zero_of_mem_singularSubmodule`,
  `IsIdempotentElem.eq_zero_of_mem_singularSubmodule_mulOpposite`).
* **Finite intersections, colon ideals, and essential socles**: `TauCeti.IsEssential` is closed
  under `Finset.inf`, finite `iInf`/`biInf`, singleton colons `N.colon {m}`, and—over finitely
  generated modules `[Module.Finite R M]`—full colons `N.colon Set.univ`
  (`Submodule.isEssential_finsetInf`, `Submodule.isEssential_colon_univ`), is characterized by
  nontrivial intersection with nonzero cyclic submodules
  (`Submodule.isEssential_iff_forall_span_singleton_inter_ne_bot`), and satisfies
  `TauCeti.socle R M = sInf {E : Submodule R M | TauCeti.IsEssential E}`
  (`Module.socle_eq_sInf_isEssential`) and the cyclic simple-submodule criterion for essential
  socles (`Module.isEssential_socle_iff_forall_span_singleton_exists_simple`).

## Main declarations

- `LinearEquiv.map_singularSubmodule`, `LinearEquiv.singularSubmoduleEquiv`: preservation of
  `Module.singularSubmodule` and induced `R`-linear equivalence along `M ≃ₗ[R] N`.
- `Module.singularSubmodule_eq_top_iff`, `Module.singularSubmodule_eq_top_of_injective`,
  `Submodule.singularSubmodule_eq_top`, `Module.singularSubmodule_eq_top_of_surjective`,
  `Submodule.Quotient.singularSubmodule_eq_top`, `LinearEquiv.singularSubmodule_eq_top_iff`:
  elementwise and functorial closure properties of `Module.singularSubmodule R M = ⊤`.
- `Ideal.singularSubmodule_quotient_eq_top_of_isEssential`,
  `Ideal.isEssential_iff_singularSubmodule_quotient_eq_top`,
  `Module.singularSubmodule_int_zmod_eq_top`: characterization of essential left ideals
  `I : Ideal R` via `Module.singularSubmodule R (R ⧸ I) = ⊤` and torsion witness `ZMod n` over `ℤ`.
- `Module.IsNonsingular.singularSubmodule_ne_top_of_ne_bot`,
  `Module.IsNonsingular.singularSubmodule_ne_top`, `Module.isNonsingular_of_isTorsionFree`,
  `IsIdempotentElem.eq_zero_of_mem_singularSubmodule`,
  `IsIdempotentElem.eq_zero_of_mem_singularSubmodule_mulOpposite`: disjointness between nonsingular
  and nonzero fully singular modules, torsion-free nonsingularity, and vanishing of singular
  idempotents.
- `Submodule.isEssential_finsetInf`, `Submodule.isEssential_finsetInf_iff`,
  `Submodule.isEssential_iInf_of_finite`, `Submodule.isEssential_iInf_iff_of_finite`,
  `Submodule.isEssential_biInf_iff_of_finite`, `Submodule.isEssential_colon_singleton`,
  `Submodule.isEssential_colon_univ`: finite-infimum and colon-ideal preservation of essentiality.
- `Submodule.isEssential_iff_forall_span_singleton_inter_ne_bot`,
  `Module.socle_eq_sInf_isEssential`,
  `Module.isEssential_socle_iff_forall_span_singleton_exists_simple`: cyclic essentiality criterion,
  infimum-of-essentials formula for `TauCeti.socle`, and cyclic essential-socle characterization.

## References

* Rameez Raja, Shariefuddin Pirzada, *Essential ideals represented by mod-annihilators of
  modules*, arXiv:2203.02463 (2022) (source licensed under CC BY 4.0).
-/

public section

section SingularEquivAndClosure

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Every `R`-linear equivalence `e : M ≃ₗ[R] N` maps `Module.singularSubmodule R M` onto
`Module.singularSubmodule R N` along `e.toLinearMap`. -/
theorem LinearEquiv.map_singularSubmodule_toLinearMap (e : M ≃ₗ[R] N) :
    (Module.singularSubmodule R M).map e.toLinearMap = Module.singularSubmodule R N := by
  apply le_antisymm e.toLinearMap.map_singularSubmodule_le
  have h := Submodule.map_mono (f := e.toLinearMap) e.symm.toLinearMap.map_singularSubmodule_le
  rwa [← Submodule.map_comp, e.comp_symm, Submodule.map_id] at h

/-- Mapping `Module.singularSubmodule R M` along `(e : M →ₗ[R] N)` yields
`Module.singularSubmodule R N`. -/
@[simp]
theorem LinearEquiv.map_singularSubmodule (e : M ≃ₗ[R] N) :
    (Module.singularSubmodule R M).map (e : M →ₗ[R] N) = Module.singularSubmodule R N :=
  e.map_singularSubmodule_toLinearMap

/-- Canonical `R`-linear equivalence `Module.singularSubmodule R M ≃ₗ[R]
Module.singularSubmodule R N` induced by an `R`-linear equivalence `e : M ≃ₗ[R] N`. -/
@[expose]
def LinearEquiv.singularSubmoduleEquiv (e : M ≃ₗ[R] N) :
    Module.singularSubmodule R M ≃ₗ[R] Module.singularSubmodule R N :=
  (e.submoduleMap (Module.singularSubmodule R M)).trans
    (LinearEquiv.ofEq _ _ e.map_singularSubmodule_toLinearMap)

/-- Explicit definition of `LinearEquiv.singularSubmoduleEquiv` via `LinearEquiv.submoduleMap` and
`LinearEquiv.ofEq`. -/
theorem LinearEquiv.singularSubmoduleEquiv_def (e : M ≃ₗ[R] N) :
    e.singularSubmoduleEquiv =
      (e.submoduleMap (Module.singularSubmodule R M)).trans
        (LinearEquiv.ofEq _ _ e.map_singularSubmodule_toLinearMap) :=
  rfl

/-- Evaluating `e.singularSubmoduleEquiv` on `x` and coercing to `N` agrees with `e x`. -/
@[simp, grind =]
theorem LinearEquiv.coe_singularSubmoduleEquiv_apply (e : M ≃ₗ[R] N)
    (x : Module.singularSubmodule R M) :
    (e.singularSubmoduleEquiv x : N) = e x :=
  rfl

/-- Evaluating `e.singularSubmoduleEquiv.symm` on `y` and coercing to `M` agrees with `e.symm y`. -/
@[simp, grind =]
theorem LinearEquiv.coe_singularSubmoduleEquiv_symm_apply (e : M ≃ₗ[R] N)
    (y : Module.singularSubmodule R N) :
    (e.singularSubmoduleEquiv.symm y : M) = e.symm y :=
  rfl

/-- Applying `LinearEquiv.singularSubmoduleEquiv` to `LinearEquiv.refl R M` yields the identity
linear equivalence on `Module.singularSubmodule R M`. -/
@[simp]
theorem LinearEquiv.singularSubmoduleEquiv_refl :
    (LinearEquiv.refl R M).singularSubmoduleEquiv =
      LinearEquiv.refl R (Module.singularSubmodule R M) := by
  ext x
  rfl

/-- Compatibility of `LinearEquiv.singularSubmoduleEquiv` with composition of `R`-linear
equivalences. -/
theorem LinearEquiv.singularSubmoduleEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    (e₁.trans e₂).singularSubmoduleEquiv =
      e₁.singularSubmoduleEquiv.trans e₂.singularSubmoduleEquiv := by
  ext x
  rfl

/-- Symmetry of `LinearEquiv.singularSubmoduleEquiv` commutes with `LinearEquiv.symm`. -/
@[simp]
theorem LinearEquiv.singularSubmoduleEquiv_symm (e : M ≃ₗ[R] N) :
    e.singularSubmoduleEquiv.symm = e.symm.singularSubmoduleEquiv := by
  ext y
  rfl

/-- Elementwise characterization of `Module.singularSubmodule R M = ⊤`: the singular submodule of
`M` equals `⊤` if and only if every `m : M` has an essential torsion ideal
`Ideal.torsionOf R M m` in `R`. -/
theorem Module.singularSubmodule_eq_top_iff :
    Module.singularSubmodule R M = ⊤ ↔ ∀ m : M, TauCeti.IsEssential (Ideal.torsionOf R M m) := by
  rw [Submodule.eq_top_iff']
  rfl

/-- Full singularity (`Module.singularSubmodule = ⊤`) pulls back along injective `R`-linear maps. -/
theorem Module.singularSubmodule_eq_top_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f)
    (hN : Module.singularSubmodule R N = ⊤) : Module.singularSubmodule R M = ⊤ := by
  rw [← f.comap_singularSubmodule_of_injective hf, hN, Submodule.comap_top]

/-- Every submodule `K` of a module `M` with `Module.singularSubmodule R M = ⊤` satisfies
`Module.singularSubmodule R K = ⊤`. -/
theorem Submodule.singularSubmodule_eq_top (hM : Module.singularSubmodule R M = ⊤)
    (K : Submodule R M) : Module.singularSubmodule R K = ⊤ :=
  Module.singularSubmodule_eq_top_of_injective K.injective_subtype hM

/-- Full singularity (`Module.singularSubmodule = ⊤`) pushes forward along surjective `R`-linear
maps. -/
theorem Module.singularSubmodule_eq_top_of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (hM : Module.singularSubmodule R M = ⊤) : Module.singularSubmodule R N = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Module.singularSubmodule R M := hM.symm ▸ Submodule.mem_top
  exact f.map_singularSubmodule_le ⟨x, hx, rfl⟩

/-- `R`-linear equivalences preserve and reflect `Module.singularSubmodule = ⊤`. -/
theorem LinearEquiv.singularSubmodule_eq_top_iff (e : M ≃ₗ[R] N) :
    Module.singularSubmodule R M = ⊤ ↔ Module.singularSubmodule R N = ⊤ :=
  ⟨Module.singularSubmodule_eq_top_of_injective e.symm.injective,
    Module.singularSubmodule_eq_top_of_injective e.injective⟩

/-- No nonzero submodule `K` of a nonsingular `R`-module `M` satisfies
`Module.singularSubmodule R K = ⊤`. -/
theorem Module.IsNonsingular.singularSubmodule_ne_top_of_ne_bot (hM : Module.IsNonsingular R M)
    {K : Submodule R M} (hK : K ≠ ⊥) : Module.singularSubmodule R K ≠ ⊤ := by
  intro hsing
  have hnsK : Module.IsNonsingular R K := Submodule.isNonsingular hM K
  have hbot_eq_top : (⊥ : Submodule R K) = ⊤ :=
    ((Module.isNonsingular_iff R K).mp hnsK).symm.trans hsing
  have : Subsingleton K :=
    (Submodule.subsingleton_iff R).mp (subsingleton_iff_bot_eq_top.mp hbot_eq_top)
  exact hK ((Submodule.subsingleton_iff_eq_bot).mp inferInstance)

/-- A nontrivial nonsingular `R`-module `M` satisfies `Module.singularSubmodule R M ≠ ⊤`. -/
theorem Module.IsNonsingular.singularSubmodule_ne_top [Nontrivial M]
    (hM : Module.IsNonsingular R M) : Module.singularSubmodule R M ≠ ⊤ := by
  intro hsing
  exact bot_ne_top (((Module.isNonsingular_iff R M).mp hM).symm.trans hsing)

/-- Over a nontrivial semiring `R` without zero divisors (`[IsCancelMulZero R]`, in particular over
any domain `[IsDomain R]`), every torsion-free `R`-module `M` (`[Module.IsTorsionFree R M]`) is
nonsingular. -/
theorem Module.isNonsingular_of_isTorsionFree [Nontrivial R] [IsCancelMulZero R]
    [Module.IsTorsionFree R M] : Module.IsNonsingular R M := by
  rw [Module.isNonsingular_iff_forall_ne_zero]
  intro m hm
  by_contra hm0
  have hbot : Ideal.torsionOf R M m = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro r hr
    rw [Ideal.mem_torsionOf_iff, smul_eq_zero] at hr
    exact hr.resolve_right hm0
  rw [hbot] at hm
  exact TauCeti.not_isEssential_bot hm

end SingularEquivAndClosure

section QuotientAndIdempotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every quotient `M ⧸ K` of a module `M` with `Module.singularSubmodule R M = ⊤` satisfies
`Module.singularSubmodule R (M ⧸ K) = ⊤`. -/
theorem Submodule.Quotient.singularSubmodule_eq_top (hM : Module.singularSubmodule R M = ⊤)
    (K : Submodule R M) : Module.singularSubmodule R (M ⧸ K) = ⊤ :=
  Module.singularSubmodule_eq_top_of_surjective K.mkQ_surjective hM

/-- If `I : Ideal R` is an essential left ideal of `R`, then the quotient left `R`-module `R ⧸ I`
has `Module.singularSubmodule R (R ⧸ I) = ⊤`. -/
theorem Ideal.singularSubmodule_quotient_eq_top_of_isEssential {I : Ideal R}
    (hI : TauCeti.IsEssential I) : Module.singularSubmodule R (R ⧸ I) = ⊤ := by
  rw [Module.singularSubmodule_eq_top_iff]
  intro q
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
  have hcomap : Submodule.comap (LinearMap.mulRight R a) I ≤
      Ideal.torsionOf R (R ⧸ I) (Submodule.Quotient.mk a) := by
    intro r hr
    rw [Submodule.mem_comap, LinearMap.mulRight_apply] at hr
    rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Submodule.Quotient.mk_eq_zero]
    exact hr
  exact (hI.comap (LinearMap.mulRight R a)).mono hcomap

/-- A left ideal `I : Ideal R` is essential in `R` if and only if the quotient left `R`-module
`R ⧸ I` satisfies `Module.singularSubmodule R (R ⧸ I) = ⊤`. -/
theorem Ideal.isEssential_iff_singularSubmodule_quotient_eq_top (I : Ideal R) :
    TauCeti.IsEssential I ↔ Module.singularSubmodule R (R ⧸ I) = ⊤ := by
  refine ⟨Ideal.singularSubmodule_quotient_eq_top_of_isEssential, fun hsing ↦ ?_⟩
  have h1 : TauCeti.IsEssential (Ideal.torsionOf R (R ⧸ I) (Submodule.Quotient.mk (1 : R))) :=
    Module.singularSubmodule_eq_top_iff.mp hsing (Submodule.Quotient.mk 1)
  have heq : Ideal.torsionOf R (R ⧸ I) (Submodule.Quotient.mk (1 : R)) = I := by
    ext r
    rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero]
  rwa [heq] at h1

/-- Every idempotent element `e : R` lying in the left singular ideal
`Module.singularSubmodule R R` vanishes (`e = 0`). -/
theorem IsIdempotentElem.eq_zero_of_mem_singularSubmodule {e : R} (he : IsIdempotentElem e)
    (hmem : e ∈ Module.singularSubmodule R R) : e = 0 := by
  have hess : TauCeti.IsEssential (Ideal.torsionOf R R e) :=
    Module.mem_singularSubmodule_iff.mp hmem
  have hdisj : Ideal.torsionOf R R e ⊓ Submodule.span R {e} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx_ann, hx_span⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
    have hre : (r • e) • e = 0 := (Ideal.mem_torsionOf_iff e (r • e)).mp hx_ann
    rw [smul_eq_mul, smul_eq_mul, mul_assoc, he.eq] at hre
    rwa [smul_eq_mul]
  exact Submodule.span_singleton_eq_bot.mp (TauCeti.isEssential_iff.mp hess _ hdisj)

/-- Every idempotent element `e : R` lying in the right singular ideal
`Module.singularSubmodule Rᵐᵒᵖ R` vanishes (`e = 0`). -/
theorem IsIdempotentElem.eq_zero_of_mem_singularSubmodule_mulOpposite {e : R}
    (he : IsIdempotentElem e) (hmem : e ∈ Module.singularSubmodule Rᵐᵒᵖ R) : e = 0 := by
  have he_op : IsIdempotentElem (MulOpposite.op e) := by
    rw [IsIdempotentElem, ← MulOpposite.op_mul, he.eq]
  have hmem_op : MulOpposite.op e ∈ Module.singularSubmodule Rᵐᵒᵖ Rᵐᵒᵖ := by
    have hmap :=
      LinearEquiv.map_singularSubmodule_toLinearMap (R := Rᵐᵒᵖ) (M := R) (N := Rᵐᵒᵖ)
        (MulOpposite.opLinearEquiv Rᵐᵒᵖ)
    rw [← hmap]
    exact ⟨e, hmem, rfl⟩
  exact MulOpposite.op_injective (he_op.eq_zero_of_mem_singularSubmodule hmem_op)

end QuotientAndIdempotent

section FiniteIntersectionsAndColon

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A finite `Finset.inf` of essential submodules is essential. -/
theorem Submodule.isEssential_finsetInf {s : Finset ι} {f : ι → Submodule R M}
    (h : ∀ i ∈ s, TauCeti.IsEssential (f i)) : TauCeti.IsEssential (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using TauCeti.isEssential_top
  | insert a t _ ih =>
    rw [Finset.inf_insert]
    exact (h a (Finset.mem_insert_self a t)).inf
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- A finite `Finset.inf` of submodules is essential if and only if every member is essential. -/
theorem Submodule.isEssential_finsetInf_iff {s : Finset ι} {f : ι → Submodule R M} :
    TauCeti.IsEssential (s.inf f) ↔ ∀ i ∈ s, TauCeti.IsEssential (f i) :=
  ⟨fun h _ hi ↦ h.mono (Finset.inf_le hi), Submodule.isEssential_finsetInf⟩

/-- An indexed infimum of essential submodules over a finite index type is essential. -/
theorem Submodule.isEssential_iInf_of_finite {κ : Sort*} [Finite κ] {f : κ → Submodule R M}
    (h : ∀ i, TauCeti.IsEssential (f i)) : TauCeti.IsEssential (⨅ i, f i) := by
  let _ : Fintype (PLift κ) := Fintype.ofFinite (PLift κ)
  have heq : (⨅ i, f i) = (Finset.univ : Finset (PLift κ)).inf (fun j ↦ f j.down) := by
    rw [Finset.inf_univ_eq_iInf]
    exact (Equiv.plift.iInf_comp (g := f)).symm
  rw [heq]
  exact Submodule.isEssential_finsetInf fun j _ ↦ h j.down

/-- Over a finite index type, `⨅ i, f i` is essential if and only if every `f i` is essential. -/
theorem Submodule.isEssential_iInf_iff_of_finite {κ : Sort*} [Finite κ]
    {f : κ → Submodule R M} :
    TauCeti.IsEssential (⨅ i, f i) ↔ ∀ i, TauCeti.IsEssential (f i) :=
  ⟨fun h i ↦ h.mono (iInf_le f i), Submodule.isEssential_iInf_of_finite⟩

/-- Over a finite set `s : Set ι`, `⨅ i ∈ s, f i` is essential if and only if `f i` is essential
for every `i ∈ s`. -/
theorem Submodule.isEssential_biInf_iff_of_finite {s : Set ι} (hs : s.Finite)
    {f : ι → Submodule R M} :
    TauCeti.IsEssential (⨅ i ∈ s, f i) ↔ ∀ i ∈ s, TauCeti.IsEssential (f i) := by
  have _ : Finite s := hs.to_subtype
  rw [iInf_subtype', Submodule.isEssential_iInf_iff_of_finite, Subtype.forall]

/-- If `N` is an essential submodule of `M`, then the singleton colon ideal `N.colon {m}` is an
essential left ideal (`Submodule R R`) of `R` for every `m : M`. -/
theorem Submodule.isEssential_colon_singleton {N : Submodule R M} (hN : TauCeti.IsEssential N)
    (m : M) : TauCeti.IsEssential (N.colon {m}) := by
  have hcol : N.colon {m} = N.comap (LinearMap.toSpanSingleton R M m) := by
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
  rw [hcol]
  exact hN.comap (LinearMap.toSpanSingleton R M m)

/-- Cyclic-submodule characterization of essentiality: a submodule `N` of `M` is essential if and
only if `N ⊓ Submodule.span R {x} ≠ ⊥` for every nonzero `x : M`. -/
theorem Submodule.isEssential_iff_forall_span_singleton_inter_ne_bot {N : Submodule R M} :
    TauCeti.IsEssential N ↔ ∀ x : M, x ≠ 0 → N ⊓ Submodule.span R {x} ≠ ⊥ := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  refine ⟨fun h x hx hbot ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨r, hrN, hr0⟩ := h x hx
    exact hr0 ((Submodule.eq_bot_iff _).mp hbot (r • x)
      ⟨hrN, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩)
  · obtain ⟨y, ⟨hyN, hy_span⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (h x hx)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
    exact ⟨r, hyN, hy0⟩

end FiniteIntersectionsAndColon

section ColonUniv

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private lemma colon_coe_finset_eq_inf (N : Submodule R M) (s : Finset M) :
    N.colon (s : Set M) = s.inf (fun m ↦ N.colon {m}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.coe_empty, Submodule.colon_empty, Finset.inf_empty]
  | insert a t _ ih =>
    rw [Finset.coe_insert, Set.insert_eq, Submodule.colon_union, Finset.inf_insert, ih]

/-- Over a commutative semiring `R`, if `M` is finitely generated (`[Module.Finite R M]`) and `N`
is an essential submodule of `M`, then `N.colon Set.univ` is an essential ideal of `R`. -/
theorem Submodule.isEssential_colon_univ [Module.Finite R M] {N : Submodule R M}
    (hN : TauCeti.IsEssential N) : TauCeti.IsEssential (N.colon Set.univ) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  have huniv : (Set.univ : Set M) = ((⊤ : Submodule R M) : Set M) := Submodule.top_coe.symm
  rw [huniv, ← hs, Submodule.colon_span, colon_coe_finset_eq_inf]
  exact Submodule.isEssential_finsetInf fun m _ ↦ Submodule.isEssential_colon_singleton hN m

end ColonUniv

section EssentialSocle

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- Over any ring `R` and left `R`-module `M`, the socle `TauCeti.socle R M` equals the infimum
`sInf {E : Submodule R M | TauCeti.IsEssential E}` of all essential submodules of `M`. -/
theorem Module.socle_eq_sInf_isEssential :
    TauCeti.socle R M = sInf {E : Submodule R M | TauCeti.IsEssential E} := by
  apply le_antisymm
  · exact le_sInf fun E hE ↦ hE.socle_le
  · let L : Submodule R M := sInf {E : Submodule R M | TauCeti.IsEssential E}
    rw [TauCeti.le_socle_iff_isSemisimpleModule, isSemisimpleModule_iff]
    refine ⟨fun K ↦ ?_⟩
    obtain ⟨C, -, hC⟩ := zorn_le_nonempty₀ {B : Submodule R M | K.map L.subtype ⊓ B = ⊥}
      (fun c hcS hc _ _ ↦
        ⟨sSup c, disjoint_iff.mp (hc.directedOn.disjoint_sSup_right.mpr fun _ hB ↦
          disjoint_iff.mpr (hcS hB)), fun _ hz ↦ le_sSup hz⟩)
      ⊥ (inf_bot_eq _)
    have hKC_ess : TauCeti.IsEssential (K.map L.subtype ⊔ C) := by
      refine TauCeti.isEssential_iff.mpr fun B hB ↦ ?_
      have hdisj : K.map L.subtype ⊓ (C ⊔ B) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxK, hxCB⟩
        rcases Submodule.mem_sup.mp hxCB with ⟨c, hc, b, hb, rfl⟩
        have hb0 : b = 0 := by
          have hb_mem : b ∈ (K.map L.subtype ⊔ C) ⊓ B := by
            refine ⟨?_, hb⟩
            have hcb : b = (c + b) - c := (add_sub_cancel_left c b).symm
            rw [hcb]
            exact sub_mem (Submodule.mem_sup_left hxK) (Submodule.mem_sup_right hc)
          exact (Submodule.mem_bot R).mp (hB ▸ hb_mem)
        subst hb0
        rw [add_zero] at hxK ⊢
        exact (Submodule.mem_bot R).mp (hC.prop ▸ ⟨hxK, hc⟩)
      have hCB_eq : C ⊔ B = C := le_antisymm (hC.2 hdisj le_sup_left) le_sup_left
      have hB_le_C : B ≤ C := le_sup_right.trans hCB_eq.le
      have hB_le : B ≤ (K.map L.subtype ⊔ C) ⊓ B := le_inf (hB_le_C.trans le_sup_right) le_rfl
      exact le_bot_iff.mp (hB ▸ hB_le)
    have hL_le : L ≤ K.map L.subtype ⊔ C := sInf_le hKC_ess
    refine ⟨C.comap L.subtype, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨hxK, hxC⟩
      have hx0 : (x : M) ∈ K.map L.subtype ⊓ C := ⟨⟨x, hxK, rfl⟩, Submodule.mem_comap.mp hxC⟩
      exact Subtype.ext ((Submodule.mem_bot R).mp (hC.prop ▸ hx0))
    · rw [eq_top_iff]
      intro x _
      have hx_mem : (x : M) ∈ K.map L.subtype ⊔ C := hL_le x.property
      rcases Submodule.mem_sup.mp hx_mem with ⟨y, ⟨k, hkK, rfl⟩, c, hcC, hyc⟩
      have hcL : c ∈ L := by
        have hck : c = (x : M) - (k : M) := eq_sub_of_add_eq' hyc
        rw [hck]
        exact sub_mem x.property k.property
      have hxeq : x = k + ⟨c, hcL⟩ := Subtype.ext hyc.symm
      rw [hxeq]
      exact Submodule.add_mem_sup hkK hcC

/-- The socle `TauCeti.socle R M` is essential in `M` if and only if every nonzero cyclic submodule
`Submodule.span R {x}` (`x ≠ 0`) contains a simple `R`-submodule. -/
theorem Module.isEssential_socle_iff_forall_span_singleton_exists_simple :
    TauCeti.IsEssential (TauCeti.socle R M) ↔
      ∀ x : M, x ≠ 0 → ∃ S : Submodule R M, IsSimpleModule R S ∧ S ≤ Submodule.span R {x} := by
  rw [Submodule.isEssential_iff_forall_span_singleton_inter_ne_bot]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ⟨fun hne ↦ ?_, fun ⟨S, hS, hSx⟩ ↦ ?_⟩
  · have hmap :
        (TauCeti.socle R (Submodule.span R {x})).map (Submodule.span R {x}).subtype ≠ ⊥ := by
      rwa [TauCeti.map_subtype_socle, inf_comm]
    have hsoc_ne : TauCeti.socle R (Submodule.span R {x}) ≠ ⊥ := fun h0 ↦ hmap (by simp [h0])
    have hex : ∃ T : Submodule R (Submodule.span R {x}), IsSimpleModule R T := by
      by_contra! hall
      exact hsoc_ne (TauCeti.socle_eq_bot_iff.mpr hall)
    obtain ⟨T, hT⟩ := hex
    have : IsSimpleModule R T := hT
    refine ⟨T.map (Submodule.span R {x}).subtype, ?_, Submodule.map_subtype_le _ _⟩
    exact IsSimpleModule.congr
      (T.equivMapOfInjective (Submodule.span R {x}).subtype
        (Submodule.span R {x}).injective_subtype).symm
  · intro hbot
    have hS_le : S ≤ TauCeti.socle R M ⊓ Submodule.span R {x} :=
      le_inf (TauCeti.le_socle hS) hSx
    rw [hbot, le_bot_iff] at hS_le
    exact S.nontrivial_iff_ne_bot.mp hS.nontrivial hS_le

end EssentialSocle

section ConcreteWitnesses

/-- For every positive natural number `n` (`[NeZero n]`), `ZMod n` has full singular submodule
`Module.singularSubmodule ℤ (ZMod n) = ⊤` over `ℤ`. -/
theorem Module.singularSubmodule_int_zmod_eq_top (n : ℕ) [NeZero n] :
    Module.singularSubmodule ℤ (ZMod n) = ⊤ := by
  rw [Module.singularSubmodule_eq_top_iff]
  intro z
  have hn_mem : (n : ℤ) ∈ Ideal.torsionOf ℤ (ZMod n) z := by
    rw [Ideal.mem_torsionOf_iff, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  refine TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx ↦ ?_
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨n, ?_, ?_⟩
  · have hnx : (n : ℤ) • x = x • (n : ℤ) := mul_comm (n : ℤ) x
    rw [hnx]
    exact (Ideal.torsionOf ℤ (ZMod n) z).smul_mem x hn_mem
  · rw [smul_eq_mul]
    exact mul_ne_zero hn0 hx

end ConcreteWitnesses
