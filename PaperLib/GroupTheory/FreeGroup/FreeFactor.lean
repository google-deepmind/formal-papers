module

public import PaperLib.GroupTheory.Automorphism.WhiteheadCut
public import PaperLib.GroupTheory.Equations.VerballyClosed.Basic
public import PaperLib.GroupTheory.Quotient.Hopfian
public import TauCeti.GroupTheory.FreeGroup.Primitive

import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
import TauCeti.GroupTheory.FreeGroup.Basis
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.ResiduallyP

/-!
# Retracts, Free Factors, Simple Words, Test Elements, and Basis Length Minimization

This module develops group retracts, free factors, simple elements, Shpilrain test elements, test
elements for monomorphisms, Turner groups, cyclic adjacent letter pairs, and basis-relative
reduced and cyclically reduced word lengths and length minimization across free bases.

## Main declarations

- `IsFreeGroup.isHopfian`, `Subgroup.isRetract_iff_exists_end`,
  `Subgroup.IsProperRetract`, `Subgroup.IsRetract.eq_top_of_mulEquiv`:
  Hopfian free groups, retracts, and retract rigidity.
- `Subgroup.IsFreeFactor`, `Subgroup.IsProperFreeFactor`,
  `FreeGroupBasis.isFreeFactor_closure_image`, `Subgroup.IsFreeFactor.isRetract`,
  `Group.IsSimpleElement`, `FreeGroupBasis.isSimpleElement_of_isPrimitive`,
  `FreeGroup.IsPrimitive.isSimpleElement`, `FreeGroup.isPrimitive_and_not_isSimpleElement_fin_one`,
  `FreeGroupBasis.isSimpleElement_of_not_mem_toWord`,
  `FreeGroupBasis.exists_mem_reduceCyclically_of_not_isSimpleElement`:
  free factors, simple elements, primitive vs simple dichotomy, and omitted-generator criteria.
- `Group.IsTestElement`, `Group.IsMonoTestElement`, `Group.IsTurnerGroup`,
  `Group.not_isTestElement_of_mem_isProperRetract`,
  `Group.not_isMonoTestElement_of_isSimpleElement`, `FreeGroup.isTestElement_zpow_of_fin_one`,
  `FreeGroup.isSimpleElement_and_not_isMonoTestElement_of_fin_two`:
  test elements, monomorphism test elements, Turner groups, obstructions, and rank-`1`/`2` cases.
- `FreeGroup.isCyclicallyReduced_invRev`,
  `FreeGroup.reduceCyclically_eq_self_of_isCyclicallyReduced`,
  `FreeGroup.isCyclicallyReduced_mk_reduceCyclically`, `FreeGroup.mk_reduceCyclically_ne_one_iff`,
  `FreeGroup.cyclicAdjPairs`, `FreeGroup.cyclicTurns_eq_map_cyclicAdjPairs`,
  `FreeGroup.mem_cyclicAdjPairs_of_isRotated`, `FreeGroup.mem_cyclicAdjPairs_invRev_iff`,
  `FreeGroup.mem_cyclicAdjPairs_of_infix`:
  cyclic reduction helpers and cyclic adjacent letter pairs of words.
- `FreeGroupBasis.wordLength`, `FreeGroupBasis.cyclicLength`, `FreeGroupBasis.IsWordPrefix`,
  `FreeGroupBasis.HasSubword`, `FreeGroupBasis.IsCyclicallyReduced`,
  `FreeGroupBasis.MinimizesLength`, `FreeGroupBasis.minimizesLength_iff_forall_mulAut`,
  `FreeGroupBasis.IsCyclicallyReduced.of_minimizesLength`: basis word lengths and minimization.

## References

* Dongxiao Zhao, Qiang Zhang, *A note on test elements for monomorphisms of free groups*,
  arXiv:2408.13449 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### Hopficity of Finitely Generated Free Groups -/

/-- Every finitely generated free group is Hopfian. -/
theorem IsFreeGroup.isHopfian (G : Type*) [Group G] [IsFreeGroup G] [Group.FG G] :
    Group.IsHopfian G := by
  have : Group.ResiduallyFinite G :=
    Group.ResiduallyFinite.of_injective (f := (IsFreeGroup.toFreeGroup G).toMonoidHom)
      (IsFreeGroup.toFreeGroup G).injective
  exact inferInstance

/-! ### Retracts, Free Factors, and Simple Elements -/

section FreeFactorHelpers
private lemma freeGroupBasis_lift_apply_coe {G H : Type*} [Group G] [Group H] {ι : Type*}
    (b : FreeGroupBasis ι G) (f : ι → H) (i : ι) : b.lift f (b i) = f i := by
  simp [FreeGroupBasis.lift]

private lemma expSum_repr_eq_zero_of_mem_closure {G : Type u} [Group G] {ι : Type v}
    [DecidableEq ι] (b : FreeGroupBasis ι G) {J : Set ι} {i₀ : ι} (hi₀ : i₀ ∉ J) {x : G}
    (hx : x ∈ Subgroup.closure (b '' J)) : (FreeGroup.expSum (b.repr x)).toAdd i₀ = 0 := by
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ hy hz ↦ by simp [hy, hz]) (fun _ _ hy ↦ by simp [hy]) hx
  rcases hy with ⟨j, hj, rfl⟩
  rw [b.repr_apply_coe, FreeGroup.expSum_of, toAdd_ofAdd,
    Pi.single_eq_of_ne (fun h : i₀ = j ↦ hi₀ (h ▸ hj))]

private lemma subgroup_map_ne_top {G : Type*} {H : Type*} [Group G] [Group H] {K : Subgroup G}
    (hK : K ≠ ⊤) (e : G ≃* H) : K.map (e : G →* H) ≠ ⊤ :=
  fun htop ↦ hK <| Subgroup.map_injective e.injective <| by
    rw [htop, Subgroup.map_top_of_surjective _ e.surjective]
end FreeFactorHelpers

namespace Subgroup
section RetractDefs
variable {G : Type*} [Group G]

/-- Endomorphism characterization of `Subgroup.IsRetract`: `R` is a retract of `G` if and only if
some endomorphism `ρ : G →* G` has range `R` and fixes `R` pointwise. -/
theorem isRetract_iff_exists_end {R : Subgroup G} :
    R.IsRetract ↔ ∃ ρ : G →* G, ρ.range = R ∧ ∀ x ∈ R, ρ x = x := by
  rw [isRetract_iff_forall]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨R.subtype.comp r, ?_, fun x hx ↦ ?_⟩, fun ⟨ρ, hρ_rng, hfix⟩ ↦ ?_⟩
  · refine le_antisymm (by rintro _ ⟨g, rfl⟩; exact (r g).property) fun x hx ↦ ⟨x, ?_⟩
    exact congrArg Subtype.val (hr ⟨x, hx⟩)
  · exact congrArg Subtype.val (hr ⟨x, hx⟩)
  · exact ⟨ρ.codRestrict R fun g ↦ hρ_rng ▸ ⟨g, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hfix x hx)⟩

/-- A subgroup `R ≤ G` is a **proper retract** of `G` if `R` is a retract of `G` and `R ≠ ⊤`. -/
def IsProperRetract (R : Subgroup G) : Prop := R.IsRetract ∧ R ≠ ⊤

theorem isProperRetract_def (R : Subgroup G) : R.IsProperRetract = (R.IsRetract ∧ R ≠ ⊤) := by rfl

theorem isProperRetract_iff {R : Subgroup G} : R.IsProperRetract ↔ R.IsRetract ∧ R ≠ ⊤ := by rfl

@[simp] theorem not_isProperRetract_top : ¬ (⊤ : Subgroup G).IsProperRetract := fun h ↦ h.2 rfl

end RetractDefs

/-- Group isomorphisms preserve `Subgroup.IsRetract`. -/
theorem IsRetract.map_mulEquiv {G H : Type*} [Group G] [Group H] {R : Subgroup G}
    (hR : R.IsRetract) (e : G ≃* H) : (R.map (e : G →* H)).IsRetract :=
  hR.map_equiv e

theorem IsProperRetract.map_mulEquiv {G H : Type*} [Group G] [Group H] {R : Subgroup G}
    (hR : R.IsProperRetract) (e : G ≃* H) : (R.map (e : G →* H)).IsProperRetract :=
  ⟨hR.1.map_mulEquiv e, subgroup_map_ne_top hR.2 e⟩

end Subgroup

namespace MulEquiv

@[simp] theorem isRetract_map_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {R : Subgroup G} : (R.map (e : G →* H)).IsRetract ↔ R.IsRetract :=
  ⟨fun h ↦ by simpa [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans] using h.map_mulEquiv e.symm,
   fun h ↦ h.map_mulEquiv e⟩

@[simp] theorem isProperRetract_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {R : Subgroup G} : (R.map (e : G →* H)).IsProperRetract ↔ R.IsProperRetract :=
  ⟨fun h ↦ by simpa [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans] using h.map_mulEquiv e.symm,
   fun h ↦ h.map_mulEquiv e⟩

end MulEquiv

namespace Subgroup

/-- Any retract of a Hopfian group `G` that is isomorphic to `G` equals `⊤`. -/
theorem IsRetract.eq_top_of_mulEquiv {G : Type*} [Group G] [Group.IsHopfian G] {R : Subgroup G}
    (hR : R.IsRetract) (e : R ≃* G) : R = ⊤ := by
  obtain ⟨ρ, rfl, hfix⟩ := isRetract_iff_exists_end.mp hR
  have hinj_hom := Group.IsHopfian.injective_of_surjective
    (φ := (e : ρ.range →* G).comp ρ.rangeRestrict) (e.surjective.comp ρ.rangeRestrict_surjective)
  have hinj : Function.Injective ρ := fun _ _ hxy ↦ hinj_hom (congrArg e (Subtype.ext hxy))
  exact eq_top_iff.mpr fun g _ ↦ ⟨g, hinj (hfix (ρ g) ⟨g, rfl⟩)⟩

/-- A subgroup `H ≤ G` is a **free factor** of `G` if `H = Subgroup.closure (b '' J)` for some free
basis `b : FreeGroupBasis ι G` and subset `J : Set ι`. -/
def IsFreeFactor {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∃ (ι : Type u) (b : FreeGroupBasis ι G) (J : Set ι), H = Subgroup.closure (b '' J)

theorem isFreeFactor_def {G : Type u} [Group G] (H : Subgroup G) :
    H.IsFreeFactor =
      (∃ (ι : Type u) (b : FreeGroupBasis ι G) (J : Set ι), H = Subgroup.closure (b '' J)) := by rfl

theorem isFreeFactor_iff {G : Type u} [Group G] {H : Subgroup G} :
    H.IsFreeFactor ↔
      ∃ (ι : Type u) (b : FreeGroupBasis ι G) (J : Set ι), H = Subgroup.closure (b '' J) := by rfl

/-- A subgroup `H ≤ G` is a **proper free factor** of `G` if `H` is a free factor and `H ≠ ⊤`. -/
def IsProperFreeFactor {G : Type u} [Group G] (H : Subgroup G) : Prop := H.IsFreeFactor ∧ H ≠ ⊤

theorem isProperFreeFactor_def {G : Type u} [Group G] (H : Subgroup G) :
    H.IsProperFreeFactor = (H.IsFreeFactor ∧ H ≠ ⊤) := by rfl

theorem isProperFreeFactor_iff {G : Type u} [Group G] {H : Subgroup G} :
    H.IsProperFreeFactor ↔ H.IsFreeFactor ∧ H ≠ ⊤ := by rfl

end Subgroup

namespace FreeGroupBasis

/-- For any free basis `b : FreeGroupBasis ι G` (with `ι` in any universe) and `J : Set ι`, the
subgroup `Subgroup.closure (b '' J)` is a free factor of `G`. -/
theorem isFreeFactor_closure_image {G : Type u} [Group G] {ι : Type v}
    (b : FreeGroupBasis ι G) (J : Set ι) : (Subgroup.closure (b '' J)).IsFreeFactor := by
  let e : ι ≃ Set.range b := Equiv.ofInjective _ b.injective
  refine ⟨Set.range b, b.reindex e, e '' J, ?_⟩
  congr 1; ext x; simp only [Set.mem_image, FreeGroupBasis.reindex_apply]
  exact ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨e i, ⟨i, hi, rfl⟩, by simpa using hxi⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, hxy⟩ ↦ ⟨i, hi, by simpa using hxy⟩⟩

/-- Omitting a single basis element `b i₀` from `b : FreeGroupBasis ι G` generates a proper free
factor of `G`. -/
theorem isProperFreeFactor_closure_compl_singleton {G : Type u} [Group G]
    {ι : Type v} (b : FreeGroupBasis ι G) (i₀ : ι) :
    (Subgroup.closure (b '' {i | i ≠ i₀})).IsProperFreeFactor := by
  classical
  refine ⟨b.isFreeFactor_closure_image {i | i ≠ i₀}, fun htop ↦ ?_⟩
  have hmem : b i₀ ∈ Subgroup.closure (b '' {i | i ≠ i₀}) := htop ▸ Subgroup.mem_top (b i₀)
  have hzero := expSum_repr_eq_zero_of_mem_closure b (fun h : i₀ ≠ i₀ ↦ h rfl) hmem
  rw [b.repr_apply_coe, FreeGroup.expSum_of, toAdd_ofAdd, Pi.single_eq_same] at hzero
  exact one_ne_zero hzero

end FreeGroupBasis

namespace Subgroup

@[simp] theorem isFreeFactor_top {G : Type u} [Group G] [IsFreeGroup G] :
    (⊤ : Subgroup G).IsFreeFactor := by
  have h := (IsFreeGroup.basis G).isFreeFactor_closure_image Set.univ
  rwa [Set.image_univ, FreeGroupBasis.closure_range_eq_top] at h

@[simp] theorem isFreeFactor_bot {G : Type u} [Group G] [IsFreeGroup G] :
    (⊥ : Subgroup G).IsFreeFactor := by
  simpa using (IsFreeGroup.basis G).isFreeFactor_closure_image ∅

@[simp] theorem not_isProperFreeFactor_top {G : Type u} [Group G] :
    ¬ (⊤ : Subgroup G).IsProperFreeFactor := fun h ↦ h.2 rfl

theorem isProperFreeFactor_bot {G : Type u} [Group G] [IsFreeGroup G] [Nontrivial G] :
    (⊥ : Subgroup G).IsProperFreeFactor := ⟨isFreeFactor_bot, bot_ne_top⟩

/-- Every free factor of `G` is a retract of `G`. -/
theorem IsFreeFactor.isRetract {G : Type u} [Group G] {H : Subgroup G}
    (hH : H.IsFreeFactor) : H.IsRetract := by
  classical
  obtain ⟨ι, b, J, rfl⟩ := hH
  let ρ : G →* G := b.lift fun i ↦ if i ∈ J then b i else 1
  have hfix : ∀ x ∈ Subgroup.closure (b '' J), ρ x = x := fun x hx ↦
    Subgroup.closure_induction
      (fun y hy ↦ by
        rcases hy with ⟨j, hj, rfl⟩; simp only [ρ, freeGroupBasis_lift_apply_coe, hj, ↓reduceIte])
      (map_one ρ) (fun _ _ _ _ hx hy ↦ by rw [map_mul, hx, hy])
      (fun _ _ hx ↦ by rw [map_inv, hx]) hx
  refine isRetract_iff_exists_end.mpr ⟨ρ, le_antisymm ?_ fun x hx ↦ ⟨x, hfix x hx⟩, hfix⟩
  rw [← Subgroup.map_top, ← FreeGroupBasis.closure_range_eq_top b, MonoidHom.map_closure]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  by_cases hi : i ∈ J
  · simp only [ρ, freeGroupBasis_lift_apply_coe, hi, ↓reduceIte]
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  · simp only [ρ, freeGroupBasis_lift_apply_coe, hi, ↓reduceIte]; exact Subgroup.one_mem _

/-- Every proper free factor of `G` is a proper retract of `G`. -/
theorem IsProperFreeFactor.isProperRetract {G : Type u} [Group G] {H : Subgroup G}
    (hH : H.IsProperFreeFactor) : H.IsProperRetract := ⟨hH.1.isRetract, hH.2⟩

theorem IsFreeFactor.map_mulEquiv {G : Type u} {K : Type v} [Group G] [Group K] {H : Subgroup G}
    (hH : H.IsFreeFactor) (e : G ≃* K) : (H.map (e : G →* K)).IsFreeFactor := by
  obtain ⟨ι, b, J, rfl⟩ := hH
  rw [MonoidHom.map_closure, Set.image_image]; exact (b.map e).isFreeFactor_closure_image J

theorem IsProperFreeFactor.map_mulEquiv {G : Type u} {K : Type v} [Group G] [Group K]
    {H : Subgroup G} (hH : H.IsProperFreeFactor) (e : G ≃* K) :
    (H.map (e : G →* K)).IsProperFreeFactor := ⟨hH.1.map_mulEquiv e, subgroup_map_ne_top hH.2 e⟩

end Subgroup

namespace MulEquiv

@[simp] theorem isFreeFactor_map_iff {G : Type u} {K : Type v} [Group G] [Group K]
    (e : G ≃* K) {H : Subgroup G} : (H.map (e : G →* K)).IsFreeFactor ↔ H.IsFreeFactor :=
  ⟨fun h ↦ by simpa [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans] using h.map_mulEquiv e.symm,
   fun h ↦ h.map_mulEquiv e⟩

@[simp] theorem isProperFreeFactor_map_iff {G : Type u} {K : Type v} [Group G]
    [Group K] (e : G ≃* K) {H : Subgroup G} :
    (H.map (e : G →* K)).IsProperFreeFactor ↔ H.IsProperFreeFactor :=
  ⟨fun h ↦ by simpa [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans] using h.map_mulEquiv e.symm,
   fun h ↦ h.map_mulEquiv e⟩

end MulEquiv

namespace Group

section SimpleDefs

variable {G : Type u} [Group G]

/-- An element `w : G` is **simple** if it belongs to some proper free factor of `G`. -/
def IsSimpleElement (w : G) : Prop := ∃ H : Subgroup G, H.IsProperFreeFactor ∧ w ∈ H

theorem isSimpleElement_def (w : G) :
    IsSimpleElement w = (∃ H : Subgroup G, H.IsProperFreeFactor ∧ w ∈ H) := by rfl

theorem isSimpleElement_iff {w : G} :
    IsSimpleElement w ↔ ∃ H : Subgroup G, H.IsProperFreeFactor ∧ w ∈ H := by rfl

@[simp] theorem isSimpleElement_one [IsFreeGroup G] [Nontrivial G] : IsSimpleElement (1 : G) :=
  ⟨⊥, Subgroup.isProperFreeFactor_bot, Subgroup.one_mem ⊥⟩

/-- Integer powers of simple elements are simple. -/
theorem IsSimpleElement.zpow {w : G} (hw : IsSimpleElement w) (k : ℤ) : IsSimpleElement (w ^ k) :=
  let ⟨H, hH, hwH⟩ := hw; ⟨H, hH, Subgroup.zpow_mem H hwH k⟩

theorem IsSimpleElement.pow {w : G} (hw : IsSimpleElement w) (n : ℕ) : IsSimpleElement (w ^ n) :=
  let ⟨H, hH, hwH⟩ := hw; ⟨H, hH, Subgroup.pow_mem H hwH n⟩

theorem IsSimpleElement.inv {w : G} (hw : IsSimpleElement w) : IsSimpleElement w⁻¹ :=
  let ⟨H, hH, hwH⟩ := hw; ⟨H, hH, Subgroup.inv_mem H hwH⟩

@[simp] theorem isSimpleElement_inv {w : G} : IsSimpleElement w⁻¹ ↔ IsSimpleElement w :=
  ⟨fun h ↦ by simpa using h.inv, IsSimpleElement.inv⟩

end SimpleDefs

theorem IsSimpleElement.map_mulEquiv {G : Type u} {K : Type v} [Group G] [Group K] {w : G}
    (hw : IsSimpleElement w) (e : G ≃* K) : IsSimpleElement (e w) :=
  let ⟨H, hH, hwH⟩ := hw; ⟨H.map (e : G →* K), hH.map_mulEquiv e, Subgroup.mem_map_of_mem _ hwH⟩

end Group

namespace MulEquiv

/-- Group isomorphisms preserve and reflect `Group.IsSimpleElement`. -/
@[simp] theorem isSimpleElement_map_iff {G : Type u} {K : Type v} [Group G]
    [Group K] (e : G ≃* K) {w : G} : Group.IsSimpleElement (e w) ↔ Group.IsSimpleElement w :=
  ⟨fun h ↦ by simpa using h.map_mulEquiv e.symm, fun h ↦ h.map_mulEquiv e⟩

end MulEquiv

namespace Group

@[simp] theorem isSimpleElement_conj_iff {G : Type u} [Group G] (g w : G) :
    IsSimpleElement (g * w * g⁻¹) ↔ IsSimpleElement w :=
  MulEquiv.isSimpleElement_map_iff (MulAut.conj g)

end Group

namespace FreeGroupBasis

/-- When `G` admits a free basis over a nontrivial index type `ι`, every primitive element of `G`
is simple. -/
theorem isSimpleElement_of_isPrimitive {G : Type u} [Group G] {ι : Type v}
    (b : FreeGroupBasis ι G) [Nontrivial ι] {x : G} (hx : Group.IsPrimitive x) :
    Group.IsSimpleElement x := by
  obtain ⟨κ, b', k₀, rfl⟩ := Group.isPrimitive_iff.mp hx
  have : Nontrivial κ := (Equiv.ofFreeGroupEquiv (b.repr.symm.trans b'.repr)).symm.nontrivial
  obtain ⟨k₁, hk₁⟩ := exists_ne k₀
  exact ⟨Subgroup.closure (b' '' {k | k ≠ k₁}),
    b'.isProperFreeFactor_closure_compl_singleton k₁, Subgroup.subset_closure ⟨k₀, hk₁.symm, rfl⟩⟩

/-- If the reduced word of `w : G` with respect to `b : FreeGroupBasis ι G` omits a generator index
`i₀ : ι` (with both signs), then `w` is a simple element of `G`. -/
theorem isSimpleElement_of_not_mem_toWord {G : Type u} [Group G] {ι : Type v} [DecidableEq ι]
    (b : FreeGroupBasis ι G) {w : G} {i₀ : ι}
    (h : ∀ s : Bool, (i₀, s) ∉ (b.repr w).toWord) : Group.IsSimpleElement w := by
  refine ⟨Subgroup.closure (b '' {i | i ≠ i₀}),
    b.isProperFreeFactor_closure_compl_singleton i₀, ?_⟩
  suffices ∀ L : List (ι × Bool), (∀ s : Bool, (i₀, s) ∉ L) →
      b.repr.symm (FreeGroup.mk L) ∈ Subgroup.closure (b '' {i | i ≠ i₀}) by
    simpa [FreeGroup.mk_toWord] using this (b.repr w).toWord h
  intro L hL
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p rest ih =>
    rcases p with ⟨i, s⟩
    have hi : i ≠ i₀ := fun heq ↦ hL s (heq ▸ List.mem_cons_self)
    rw [show FreeGroup.mk ((i, s) :: rest) = FreeGroup.mk [(i, s)] * FreeGroup.mk rest by
      rw [FreeGroup.mul_mk, List.singleton_append], map_mul]
    refine Subgroup.mul_mem _ ?_ (ih fun t ht ↦ hL t (List.mem_cons_of_mem _ ht))
    rw [FreeGroup.mk_singleton_eq]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, map_inv, b.repr_symm_apply_of]
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    · exact Subgroup.subset_closure ⟨i, hi, rfl⟩

/-- If `w : G` is not simple, then every generator index `i : ι` occurs (with some sign) in the
cyclic reduction of `w` with respect to `b : FreeGroupBasis ι G`. -/
theorem exists_mem_reduceCyclically_of_not_isSimpleElement {G : Type u} [Group G] {ι : Type v}
    [DecidableEq ι] (b : FreeGroupBasis ι G) {w : G} (hw : ¬ Group.IsSimpleElement w) (i : ι) :
    ∃ s : Bool, (i, s) ∈ FreeGroup.reduceCyclically (b.repr w).toWord := by
  let L := FreeGroup.reduceCyclically (b.repr w).toWord
  let c := b.repr.symm (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator (b.repr w).toWord))
  let w' := b.repr.symm (FreeGroup.mk L)
  have hconj : c * w' * c⁻¹ = w := b.repr.injective <| by
    simp only [c, w', map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [FreeGroup.mk_conjugator_mul_mk_reduceCyclically, FreeGroup.mk_toWord]
  have hw' : ¬ Group.IsSimpleElement w' := fun hs ↦
    hw (hconj ▸ (Group.isSimpleElement_conj_iff c w').mpr hs)
  have htoWord : (b.repr w').toWord = L := by
    simp only [w', MulEquiv.apply_symm_apply, FreeGroup.toWord_mk]
    exact (FreeGroup.reduceCyclically.isCyclicallyReduced
      FreeGroup.isReduced_toWord).isReduced.reduce_eq
  by_contra! hnot; exact hw' (b.isSimpleElement_of_not_mem_toWord (i₀ := i) (htoWord ▸ hnot))

end FreeGroupBasis

/-! ### Test Elements, Test Elements for Monomorphisms, and Turner Groups -/

namespace Group
section TestElementDefs
variable {G : Type*} [Group G]

/-- `w : G` is a **test element** in `G` if every endomorphism fixing `w` is bijective. -/
def IsTestElement (w : G) : Prop := ∀ φ : G →* G, φ w = w → Function.Bijective φ

theorem isTestElement_def (w : G) :
    IsTestElement w = (∀ φ : G →* G, φ w = w → Function.Bijective φ) := by rfl

theorem isTestElement_iff {w : G} :
    IsTestElement w ↔ ∀ φ : G →* G, φ w = w → Function.Bijective φ := by rfl

/-- `w : G` is a **test element for monomorphisms** if every injective endomorphism fixing `w` is
bijective. -/
def IsMonoTestElement (w : G) : Prop :=
  ∀ φ : G →* G, Function.Injective φ → φ w = w → Function.Bijective φ

theorem isMonoTestElement_def (w : G) :
    IsMonoTestElement w =
      (∀ φ : G →* G, Function.Injective φ → φ w = w → Function.Bijective φ) := by rfl

theorem isMonoTestElement_iff {w : G} :
    IsMonoTestElement w ↔
      ∀ φ : G →* G, Function.Injective φ → φ w = w → Function.Bijective φ := by rfl

/-- Every test element in `G` is a test element for monomorphisms in `G`. -/
theorem IsTestElement.isMonoTestElement {w : G} (hw : IsTestElement w) : IsMonoTestElement w :=
  fun φ _ hφw ↦ hw φ hφw
end TestElementDefs

/-- A group `G` is a **Turner group** if its test elements are precisely the elements belonging to
no proper retract of `G`. -/
def IsTurnerGroup (G : Type*) [Group G] : Prop :=
  ∀ w : G, IsTestElement w ↔ ∀ R : Subgroup G, R.IsProperRetract → w ∉ R

theorem isTurnerGroup_def (G : Type*) [Group G] :
    IsTurnerGroup G =
      (∀ w : G, IsTestElement w ↔ ∀ R : Subgroup G, R.IsProperRetract → w ∉ R) := by rfl

theorem isTurnerGroup_iff {G : Type*} [Group G] :
    IsTurnerGroup G ↔
      ∀ w : G, IsTestElement w ↔ ∀ R : Subgroup G, R.IsProperRetract → w ∉ R := by rfl

theorem IsTestElement.map_mulEquiv {G H : Type*} [Group G] [Group H] {w : G}
    (hw : IsTestElement w) (e : G ≃* H) : IsTestElement (e w) := by
  intro ψ hψw
  let φ : G →* G := (e.symm : H →* G).comp (ψ.comp (e : G →* H))
  rw [show (ψ : H → H) = e ∘ φ ∘ e.symm from funext fun y ↦ by simp [φ]]
  exact e.bijective.comp ((hw φ (by simp [φ, hψw])).comp e.symm.bijective)

theorem IsMonoTestElement.map_mulEquiv {G H : Type*} [Group G] [Group H] {w : G}
    (hw : IsMonoTestElement w) (e : G ≃* H) : IsMonoTestElement (e w) := by
  intro ψ hψ_inj hψw
  let φ : G →* G := (e.symm : H →* G).comp (ψ.comp (e : G →* H))
  have hφ_inj : Function.Injective φ := e.symm.injective.comp (hψ_inj.comp e.injective)
  rw [show (ψ : H → H) = e ∘ φ ∘ e.symm from funext fun y ↦ by simp [φ]]
  exact e.bijective.comp ((hw φ hφ_inj (by simp [φ, hψw])).comp e.symm.bijective)

end Group

namespace MulEquiv

/-- Group isomorphisms preserve and reflect `Group.IsTestElement`. -/
@[simp] theorem isTestElement_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {w : G} : Group.IsTestElement (e w) ↔ Group.IsTestElement w :=
  ⟨fun h ↦ by simpa using h.map_mulEquiv e.symm, fun h ↦ h.map_mulEquiv e⟩

/-- Group isomorphisms preserve and reflect `Group.IsMonoTestElement`. -/
@[simp] theorem isMonoTestElement_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {w : G} : Group.IsMonoTestElement (e w) ↔ Group.IsMonoTestElement w :=
  ⟨fun h ↦ by simpa using h.map_mulEquiv e.symm, fun h ↦ h.map_mulEquiv e⟩

end MulEquiv

namespace Group

@[simp] theorem isTestElement_conj_iff {G : Type*} [Group G] (g w : G) :
    IsTestElement (g * w * g⁻¹) ↔ IsTestElement w :=
  MulEquiv.isTestElement_map_iff (MulAut.conj g)

@[simp] theorem isMonoTestElement_conj_iff {G : Type*} [Group G] (g w : G) :
    IsMonoTestElement (g * w * g⁻¹) ↔ IsMonoTestElement w :=
  MulEquiv.isMonoTestElement_map_iff (MulAut.conj g)

/-- No element belonging to a proper retract of `G` is a test element in `G`. -/
theorem not_isTestElement_of_mem_isProperRetract {G : Type*} [Group G] {w : G} {R : Subgroup G}
    (hR : R.IsProperRetract) (hw : w ∈ R) : ¬ IsTestElement w := by
  obtain ⟨hRet, hne_top⟩ := hR
  obtain ⟨ρ, rfl, hfix⟩ := Subgroup.isRetract_iff_exists_end.mp hRet
  exact fun htest ↦ hne_top (MonoidHom.range_eq_top.mpr (htest ρ (hfix w hw)).surjective)

section DoubleGeneratorObstruction
private def doubleLetter {ι : Type*} [DecidableEq ι] (i₀ : ι) (s : ι × Bool) : List (ι × Bool) :=
  if s.1 = i₀ then [s, s] else [s]

private lemma head?_doubleWord {ι : Type*} [DecidableEq ι] (i₀ : ι) (L : List (ι × Bool)) :
    (L.flatMap (doubleLetter i₀)).head? = L.head? := by
  cases L with
  | nil => rfl
  | cons s _ => rw [List.flatMap_cons]; dsimp only [doubleLetter]; split_ifs <;> rfl

private lemma isReduced_doubleWord {ι : Type*} [DecidableEq ι] (i₀ : ι) {L : List (ι × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced (L.flatMap (doubleLetter i₀)) := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons s rest ih =>
    have hrest : FreeGroup.IsReduced rest := hL.infix ⟨[s], [], by simp⟩
    have hs_red : FreeGroup.IsReduced (doubleLetter i₀ s) := by
      dsimp only [doubleLetter]; split_ifs
      · exact (FreeGroup.isReduced_cons_cons_iff s s []).mpr
          ⟨(FreeGroup.SignedGen.bar_ne_self s).symm, FreeGroup.IsReduced.singleton⟩
      · exact FreeGroup.IsReduced.singleton
    have hs_last : (doubleLetter i₀ s).getLast? = some s := by
      dsimp only [doubleLetter]; split_ifs <;> rfl
    rw [List.flatMap_cons]
    refine FreeGroup.isReduced_append_of_boundary hs_red (ih hrest) fun a b ha hb ↦ ?_
    rw [hs_last, Option.some.injEq] at ha; subst ha; rw [head?_doubleWord] at hb
    cases rest with
    | nil => simp at hb
    | cons t tl =>
      rw [List.head?_cons, Option.some.injEq] at hb; subst hb
      exact ((FreeGroup.isReduced_cons_cons_iff s t tl).mp hL).1

private lemma mk_doubleWord {ι : Type*} [DecidableEq ι] (i₀ : ι) (L : List (ι × Bool)) :
    FreeGroup.mk (L.flatMap (doubleLetter i₀)) =
      (FreeGroup.lift fun i ↦ if i = i₀ then FreeGroup.of i ^ 2 else FreeGroup.of i)
        (FreeGroup.mk L) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons s rest ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih,
      show FreeGroup.mk (s :: rest) = FreeGroup.mk [s] * FreeGroup.mk rest by
        rw [FreeGroup.mul_mk, List.singleton_append], map_mul]
    congr 1
    have hsq : FreeGroup.mk [s, s] = FreeGroup.mk [s] ^ 2 := by rw [pow_two, FreeGroup.mul_mk]; rfl
    rcases s with ⟨i, _ | _⟩ <;> dsimp only [doubleLetter] <;> by_cases hi : i = i₀
    · subst hi; simp [hsq, FreeGroup.mk_singleton_eq, inv_pow]
    · simp [hi, FreeGroup.mk_singleton_eq]
    · subst hi; simp [hsq, FreeGroup.mk_singleton_eq]
    · simp [hi, FreeGroup.mk_singleton_eq]

/-- No simple element of `G` is a test element for monomorphisms in `G`. -/
theorem not_isMonoTestElement_of_isSimpleElement {G : Type u} [Group G] {w : G}
    (hw : IsSimpleElement w) : ¬ IsMonoTestElement w := by
  classical
  obtain ⟨H, ⟨⟨ι, b, J, rfl⟩, hne_top⟩, hwH⟩ := hw
  have hex : ∃ i₀ : ι, i₀ ∉ J := by
    by_contra! hall
    exact hne_top (by
      rw [Set.eq_univ_of_forall hall, Set.image_univ, FreeGroupBasis.closure_range_eq_top])
  obtain ⟨i₀, hi₀⟩ := hex
  let ψ : FreeGroup ι →* FreeGroup ι :=
    FreeGroup.lift fun i ↦ if i = i₀ then FreeGroup.of i ^ 2 else FreeGroup.of i
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    rw [MonoidHom.mem_ker, ← FreeGroup.mk_toWord (x := x), ← mk_doubleWord i₀,
      FreeGroup.one_eq_mk] at hx
    have hnil := (isReduced_doubleWord i₀ FreeGroup.isReduced_toWord).eq_of_mk_eq
      FreeGroup.IsReduced.nil hx
    have hhead := head?_doubleWord i₀ x.toWord
    rw [hnil, List.head?_nil] at hhead
    exact FreeGroup.toWord_eq_nil_iff.mp (List.head?_eq_none_iff.mp hhead.symm)
  have hexp : ∀ x : FreeGroup ι,
      (FreeGroup.expSum (ψ x)).toAdd i₀ = 2 * (FreeGroup.expSum x).toAdd i₀ := fun x ↦ by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of i => by_cases hi : i = i₀ <;> simp [ψ, hi, FreeGroup.expSum_of]
    | inv_of i _ =>
      by_cases hi : i = i₀
      · subst hi; simp [ψ, FreeGroup.expSum_of, two_mul]
      · simp [ψ, hi, FreeGroup.expSum_of]
    | mul x y ihx ihy => simp [ihx, ihy]; ring
  let φ : G →* G := (b.repr.symm : FreeGroup ι →* G).comp (ψ.comp (b.repr : G →* FreeGroup ι))
  have hφ_inj : Function.Injective φ := b.repr.symm.injective.comp (hψ_inj.comp b.repr.injective)
  have hfix : ∀ x ∈ Subgroup.closure (b '' J), φ x = x := fun x hx ↦
    Subgroup.closure_induction
      (fun _ ⟨j, hj, hbj⟩ ↦ by subst hbj; simp [φ, ψ, show j ≠ i₀ from fun h ↦ hi₀ (h ▸ hj)])
      (map_one φ) (fun _ _ _ _ hx hy ↦ by rw [map_mul, hx, hy])
      (fun _ _ hx ↦ by rw [map_inv, hx]) hx
  intro hmono
  obtain ⟨g, hg⟩ := (hmono φ hφ_inj (hfix w hwH)).surjective (b i₀)
  have heq := congrArg (fun x ↦ (FreeGroup.expSum (b.repr x)).toAdd i₀) hg
  have hlhs : (FreeGroup.expSum (b.repr (φ g))).toAdd i₀ =
      2 * (FreeGroup.expSum (b.repr g)).toAdd i₀ := by
    change (FreeGroup.expSum (b.repr (b.repr.symm (ψ (b.repr g))))).toAdd i₀ = _
    rw [MulEquiv.apply_symm_apply, hexp]
  rw [hlhs, b.repr_apply_coe, FreeGroup.expSum_of, toAdd_ofAdd, Pi.single_eq_same] at heq
  omega
end DoubleGeneratorObstruction

end Group

/-! ### Free-Group Witnesses and Cyclic Adjacent Letter Pairs -/

namespace FreeGroup

/-- Every primitive element of a free group `FreeGroup α` on at least two generators is simple. -/
theorem IsPrimitive.isSimpleElement {α : Type u} [Nontrivial α] {x : FreeGroup α}
    (hx : Group.IsPrimitive x) : Group.IsSimpleElement x :=
  (FreeGroupBasis.ofFreeGroup α).isSimpleElement_of_isPrimitive hx

/-- The generator `FreeGroup.of 0` of the rank-`1` free group `FreeGroup (Fin 1)` is not simple. -/
theorem not_isSimpleElement_of_fin_one : ¬ Group.IsSimpleElement (FreeGroup.of (0 : Fin 1)) := by
  rintro ⟨H, ⟨⟨ι, b, J, rfl⟩, hne_top⟩, hmem⟩
  have : Subsingleton ι := (Equiv.ofFreeGroupEquiv b.repr).symm.subsingleton
  rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hmem
    exact FreeGroup.of_ne_one (0 : Fin 1) hmem
  · have hJ : J = Set.univ := Set.eq_univ_of_forall fun i ↦ Subsingleton.elim i₀ i ▸ hi₀
    exact hne_top (by rw [hJ, Set.image_univ, FreeGroupBasis.closure_range_eq_top])

/-- Sharpness of rank `≥ 2` for simplicity of primitive elements: in `FreeGroup (Fin 1)`, the
generator `FreeGroup.of 0` is primitive yet not simple. -/
theorem isPrimitive_and_not_isSimpleElement_fin_one :
    Group.IsPrimitive (FreeGroup.of (0 : Fin 1)) ∧
      ¬ Group.IsSimpleElement (FreeGroup.of (0 : Fin 1)) :=
  ⟨FreeGroup.isPrimitive_of (0 : Fin 1), not_isSimpleElement_of_fin_one⟩

private lemma eq_of_zero_zpow_expSum_fin_one (x : FreeGroup (Fin 1)) :
    x = FreeGroup.of (0 : Fin 1) ^ (FreeGroup.expSum x).toAdd (0 : Fin 1) := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of i => rw [Subsingleton.elim i 0]; simp [FreeGroup.expSum_of]
  | inv_of i _ => rw [Subsingleton.elim i 0]; simp [FreeGroup.expSum_of]
  | mul x y ihx ihy => rw [_root_.map_mul, toAdd_mul, Pi.add_apply, zpow_add, ← ihx, ← ihy]

/-- Every nonzero integer power `(FreeGroup.of 0) ^ m` (`m ≠ 0`) is a test element in
`FreeGroup (Fin 1)`. -/
theorem isTestElement_zpow_of_fin_one {m : ℤ} (hm : m ≠ 0) :
    Group.IsTestElement ((FreeGroup.of (0 : Fin 1)) ^ m) := by
  intro φ hφ
  have hexp : (FreeGroup.expSum (φ (FreeGroup.of (0 : Fin 1)))).toAdd (0 : Fin 1) = 1 := by
    have h1 := congrArg (fun x ↦ (FreeGroup.expSum x).toAdd (0 : Fin 1)) hφ
    simp only [map_zpow, toAdd_zpow, Pi.smul_apply, smul_eq_mul, FreeGroup.expSum_of,
      toAdd_ofAdd, Pi.single_eq_same, mul_one] at h1
    exact mul_left_cancel₀ hm (by linarith)
  have hgen : φ (FreeGroup.of (0 : Fin 1)) = FreeGroup.of (0 : Fin 1) := by
    conv_lhs => rw [eq_of_zero_zpow_expSum_fin_one (φ (FreeGroup.of (0 : Fin 1))), hexp, zpow_one]
  have hid : φ = MonoidHom.id (FreeGroup (Fin 1)) :=
    FreeGroup.ext_hom _ _ fun i ↦ by rw [Subsingleton.elim i 0]; exact hgen
  rw [hid]; exact Function.bijective_id

/-- The generator `FreeGroup.of 0` is a test element in `FreeGroup (Fin 1)`. -/
theorem isTestElement_of_fin_one : Group.IsTestElement (FreeGroup.of (0 : Fin 1)) := by
  simpa using isTestElement_zpow_of_fin_one one_ne_zero

/-- Non-abelian rank-`2` witness: in `FreeGroup (Fin 2)`, `FreeGroup.of 0` is simple and therefore
not a test element for monomorphisms. -/
theorem isSimpleElement_and_not_isMonoTestElement_of_fin_two :
    Group.IsSimpleElement (FreeGroup.of (0 : Fin 2)) ∧
      ¬ Group.IsMonoTestElement (FreeGroup.of (0 : Fin 2)) :=
  let hs := IsPrimitive.isSimpleElement (FreeGroup.isPrimitive_of (0 : Fin 2))
  ⟨hs, Group.not_isMonoTestElement_of_isSimpleElement hs⟩

/-- Reversing and inverting every signed letter of a cyclically reduced word preserves cyclic
reducedness. -/
theorem isCyclicallyReduced_invRev {ι : Type*} {w : List (ι × Bool)}
    (h : IsCyclicallyReduced w) : IsCyclicallyReduced (invRev w) := by
  rw [isCyclicallyReduced_iff_head_getLast] at h ⊢
  refine ⟨h.1.invRev, fun a b ha hb ↦ ?_⟩
  cases w with
  | nil => simp [invRev] at ha
  | cons x l =>
    have h1 : (invRev (x :: l)).getLast? = some (SignedGen.bar x) := by
      simp [invRev, SignedGen.bar_def]
    rw [h1, Option.some.injEq] at hb
    subst hb
    have h2 : (invRev (x :: l)).head? = ((x :: l).getLast?).map SignedGen.bar := by
      dsimp only [invRev]
      rw [List.head?_reverse, List.getLast?_map]
      rfl
    rw [h2, Option.map_eq_some_iff] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    intro heq
    apply h.2 x y List.head?_cons hy
    rw [SignedGen.bar_bar] at heq
    exact heq.symm

/-- Applying `FreeGroup.reduceCyclically` to a cyclically reduced word returns the same word. -/
theorem reduceCyclically_eq_self_of_isCyclicallyReduced {ι : Type*} [DecidableEq ι]
    {w : List (ι × Bool)} (hw : IsCyclicallyReduced w) : reduceCyclically w = w := by
  have h := reduceCyclically.conj_conjugator_reduceCyclically w
  rcases eq_or_ne (reduceCyclically.conjugator w) [] with hc | hc
  · simpa [hc] using h
  · exact (not_isCyclicallyReduced_append_append_invRev hc
      (reduceCyclically w) (h.symm ▸ hw)).elim

/-- The reduced word of `FreeGroup.mk (FreeGroup.reduceCyclically x.toWord)` is cyclically
reduced. -/
theorem isCyclicallyReduced_mk_reduceCyclically {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) :
    IsCyclicallyReduced (mk (reduceCyclically x.toWord)).toWord := by
  have hcyc := reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := x))
  rw [toWord_mk, hcyc.isReduced.reduce_eq]
  exact hcyc

/-- The cyclic reduction `FreeGroup.mk (FreeGroup.reduceCyclically x.toWord)` is nontrivial iff
`x ≠ 1`. -/
theorem mk_reduceCyclically_ne_one_iff {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} :
    mk (reduceCyclically x.toWord) ≠ 1 ↔ x ≠ 1 := by
  have hcyc := reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := x))
  rw [ne_eq, ← toWord_eq_nil_iff, toWord_mk, hcyc.isReduced.reduce_eq,
    reduceCyclically_toWord_eq_nil_iff]

/-- Cyclic list of adjacent letter pairs `(w_r, w_{r+1})` (indices modulo `w.length`) of `w`. -/
def cyclicAdjPairs {α : Type*} (w : List α) : List (α × α) :=
  match w with | [] => [] | a :: l => List.zip (a :: l) (l ++ [a])

lemma cyclicAdjPairs_def {α : Type*} (w : List α) :
    cyclicAdjPairs w = match w with | [] => [] | a :: l => List.zip (a :: l) (l ++ [a]) := by rfl

@[simp, grind =] lemma cyclicAdjPairs_nil {α : Type*} : cyclicAdjPairs ([] : List α) = [] := by rfl

@[simp, grind =] lemma cyclicAdjPairs_cons {α : Type*} (a : α) (l : List α) :
    cyclicAdjPairs (a :: l) = List.zip (a :: l) (l ++ [a]) := by rfl

@[simp, grind =] lemma length_cyclicAdjPairs {α : Type*} (w : List α) :
    (cyclicAdjPairs w).length = w.length := by cases w <;> simp

/-- `FreeGroup.cyclicTurns w` equals `FreeGroup.cyclicAdjPairs w` with `SignedGen.bar` on first
entries. -/
lemma cyclicTurns_eq_map_cyclicAdjPairs {α : Type*} (w : List (α × Bool)) :
    cyclicTurns w = (cyclicAdjPairs w).map (Prod.map SignedGen.bar id) := by
  cases w with
  | nil => rw [cyclicTurns_nil, cyclicAdjPairs_nil, List.map_nil]
  | cons s₀ rest => rw [cyclicTurns_cons, cyclicAdjPairs_cons, ← List.zip_map_left]

lemma mem_cyclicTurns_iff_mem_cyclicAdjPairs {α : Type*} {p : (α × Bool) × (α × Bool)}
    {w : List (α × Bool)} :
    p ∈ cyclicTurns w ↔ (SignedGen.bar p.1, p.2) ∈ cyclicAdjPairs w := by
  rw [cyclicTurns_eq_map_cyclicAdjPairs, List.mem_map]
  refine ⟨?_, fun hp ↦ ⟨(SignedGen.bar p.1, p.2), hp, by rcases p with ⟨u, v⟩; simp⟩⟩
  rintro ⟨⟨x, y⟩, hxy, rfl⟩; simpa using hxy

private lemma cyclicAdjPairs_rotate_one {α : Type*} (w : List α) :
    cyclicAdjPairs (w.rotate 1) = (cyclicAdjPairs w).rotate 1 := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp
  · simp [cyclicAdjPairs]
  · simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, cyclicAdjPairs_cons]
    rw [show b :: (rest ++ [a]) = (b :: rest) ++ [a] from rfl,
      List.zip_append (by simp : (b :: rest).length = (rest ++ [a]).length)]; simp

private lemma cyclicAdjPairs_rotate {α : Type*} (w : List α) (n : ℕ) :
    cyclicAdjPairs (w.rotate n) = (cyclicAdjPairs w).rotate n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [← List.rotate_rotate, cyclicAdjPairs_rotate_one (w.rotate n), ih w, List.rotate_rotate]

/-- Cyclic rotation preserves membership in `FreeGroup.cyclicAdjPairs`. -/
lemma mem_cyclicAdjPairs_of_isRotated {α : Type*} {w₁ w₂ : List α} (h : w₁ ~r w₂)
    {p : α × α} (hp : p ∈ cyclicAdjPairs w₁) : p ∈ cyclicAdjPairs w₂ := by
  obtain ⟨n, rfl⟩ := h; rw [cyclicAdjPairs_rotate]; exact List.mem_rotate.mpr hp

private lemma zip_reverse {α β : Type*} {l₁ : List α} {l₂ : List β} (h : l₁.length = l₂.length) :
    List.zip l₁.reverse l₂.reverse = (List.zip l₁ l₂).reverse := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp at h
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      have hbs := Nat.succ.inj h
      simp [List.zip_append (by simp [hbs] : as.reverse.length = bs.reverse.length), ih hbs]

private lemma zip_swap {α β : Type*} (l₁ : List α) (l₂ : List β) :
    List.zip l₂ l₁ = (List.zip l₁ l₂).map Prod.swap := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> rfl
  | cons a as ih =>
    cases l₂ with
    | nil => rfl
    | cons b bs => rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, ih]; rfl

private lemma mem_cyclicAdjPairs_reverse_iff {α : Type*} {p : α × α} {w : List α} :
    p ∈ cyclicAdjPairs w.reverse ↔ p.swap ∈ cyclicAdjPairs w := by
  cases w with
  | nil => simp
  | cons a l =>
    have hrot : (a :: l).reverse ~r a :: l.reverse :=
      List.reverse_cons ▸ List.isRotated_concat a l.reverse
    have hmem : p ∈ cyclicAdjPairs (a :: l).reverse ↔ p ∈ cyclicAdjPairs (a :: l.reverse) :=
      ⟨mem_cyclicAdjPairs_of_isRotated hrot, mem_cyclicAdjPairs_of_isRotated hrot.symm⟩
    rw [hmem, cyclicAdjPairs_cons, show a :: l.reverse = (l ++ [a]).reverse by simp,
      show l.reverse ++ [a] = (a :: l).reverse from List.reverse_cons.symm,
      zip_reverse (by simp : (l ++ [a]).length = (a :: l).length), List.mem_reverse,
      zip_swap (a :: l) (l ++ [a]), List.mem_map]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ q.swap_swap.symm ▸ hq, fun hp ↦ ⟨p.swap, hp, p.swap_swap⟩⟩

/-- Membership in `FreeGroup.cyclicAdjPairs (FreeGroup.invRev w)` corresponds to swapped formal-bar
membership in `FreeGroup.cyclicAdjPairs w`. -/
lemma mem_cyclicAdjPairs_invRev_iff {α : Type*} {p : (α × Bool) × (α × Bool)}
    {w : List (α × Bool)} :
    p ∈ cyclicAdjPairs (invRev w) ↔ (SignedGen.bar p.2, SignedGen.bar p.1) ∈ cyclicAdjPairs w := by
  have hmap : cyclicAdjPairs (w.map SignedGen.bar) =
      (cyclicAdjPairs w).map (Prod.map SignedGen.bar SignedGen.bar) := by
    cases w with
    | nil => rfl
    | cons a l => rw [List.map_cons, cyclicAdjPairs_cons, cyclicAdjPairs_cons, ← List.zip_map]; simp
  rw [show invRev w = (w.map SignedGen.bar).reverse from rfl, mem_cyclicAdjPairs_reverse_iff, hmap,
    List.mem_map]
  refine ⟨?_, fun hp ↦ ⟨(SignedGen.bar p.2, SignedGen.bar p.1), hp, by rcases p with ⟨u, v⟩; simp⟩⟩
  rintro ⟨⟨x, y⟩, hxy, heq⟩; rcases p with ⟨u, v⟩
  simp only [Prod.swap_prod_mk, Prod.map_apply, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩; simpa using hxy

/-- Every two-letter contiguous subword `[u, v]` of `w` occurs in `FreeGroup.cyclicAdjPairs w`. -/
lemma mem_cyclicAdjPairs_of_infix {α : Type*} {u v : α} {w : List α}
    (h : [u, v] <:+: w) : (u, v) ∈ cyclicAdjPairs w := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  have hrot : (u :: v :: (l₂ ++ l₁)) ~r (l₁ ++ [u, v] ++ l₂) := by
    simpa [List.append_assoc] using (List.isRotated_append (l := l₁) (l' := [u, v] ++ l₂)).symm
  exact mem_cyclicAdjPairs_of_isRotated hrot (by simp)

end FreeGroup

/-! ### Basis Word Length, Prefixes, Subwords, Cyclic Reducedness, and Length Minimization -/

namespace FreeGroupBasis

section BasisWordDefs
variable {G : Type*} [Group G] {ι : Type*}

/-- Reduced word length $|u|_b$ of $u \in G$ with respect to `b : FreeGroupBasis ι G`. -/
noncomputable def wordLength (b : FreeGroupBasis ι G) (u : G) : ℕ := by
  classical exact (b.repr u).norm

theorem wordLength_def (b : FreeGroupBasis ι G) (u : G) :
    b.wordLength u = (by classical exact (b.repr u).norm) := by rfl

/-- Cyclically reduced word length $\|u\|_{b,\mathrm{cyc}}$ of $u \in G$ with respect to `b`. -/
noncomputable def cyclicLength (b : FreeGroupBasis ι G) (u : G) : ℕ := (b.repr u).cyclicNorm

theorem cyclicLength_def (b : FreeGroupBasis ι G) (u : G) :
    b.cyclicLength u = (b.repr u).cyclicNorm := by rfl

/-- `u₁ : G` is a **reduced prefix** of `u : G` with respect to `b` (`toWord` prefix). -/
def IsWordPrefix (b : FreeGroupBasis ι G) (u₁ u : G) : Prop := by
  classical exact (b.repr u₁).toWord <+: (b.repr u).toWord

theorem isWordPrefix_def (b : FreeGroupBasis ι G) (u₁ u : G) :
    b.IsWordPrefix u₁ u = (by classical exact (b.repr u₁).toWord <+: (b.repr u).toWord) := by rfl

/-- `v : G` is a **reduced subword** of `u : G` with respect to `b` (`toWord` infix). -/
def HasSubword (b : FreeGroupBasis ι G) (v u : G) : Prop := by
  classical exact (b.repr v).toWord <:+: (b.repr u).toWord

theorem hasSubword_def (b : FreeGroupBasis ι G) (v u : G) :
    b.HasSubword v u = (by classical exact (b.repr v).toWord <:+: (b.repr u).toWord) := by rfl

/-- `u : G` is **cyclically reduced** relative to `b` (`(b.repr u).toWord` cyclically reduced). -/
def IsCyclicallyReduced (b : FreeGroupBasis ι G) (u : G) : Prop := by
  classical exact FreeGroup.IsCyclicallyReduced (b.repr u).toWord

theorem isCyclicallyReduced_def (b : FreeGroupBasis ι G) (u : G) :
    b.IsCyclicallyReduced u =
      (by classical exact FreeGroup.IsCyclicallyReduced (b.repr u).toWord) := by rfl
end BasisWordDefs

/-- A free basis `b : FreeGroupBasis ι G` **minimizes the length** of `u : G` if
`b.wordLength u ≤ b'.wordLength u` for every free basis `b'` of `G`. -/
def MinimizesLength {G : Type u} [Group G] {ι : Type v} (b : FreeGroupBasis ι G) (u : G) : Prop :=
  ∀ (κ : Type u) (b' : FreeGroupBasis κ G), b.wordLength u ≤ b'.wordLength u

theorem minimizesLength_def {G : Type u} [Group G] {ι : Type v} (b : FreeGroupBasis ι G) (u : G) :
    b.MinimizesLength u =
      (∀ (κ : Type u) (b' : FreeGroupBasis κ G), b.wordLength u ≤ b'.wordLength u) := by rfl

theorem minimizesLength_iff {G : Type u} [Group G] {ι : Type v} {b : FreeGroupBasis ι G} {u : G} :
    b.MinimizesLength u ↔
      ∀ (κ : Type u) (b' : FreeGroupBasis κ G), b.wordLength u ≤ b'.wordLength u := by rfl

section DecidableBridges
variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
private lemma toWord_classical (x : FreeGroup ι) :
    @FreeGroup.toWord ι (Classical.decEq ι) x = x.toWord :=
  congrArg (fun inst ↦ @FreeGroup.toWord ι inst x) (Subsingleton.elim _ _)

theorem wordLength_eq_norm (b : FreeGroupBasis ι G) (u : G) : b.wordLength u = (b.repr u).norm := by
  dsimp only [wordLength, FreeGroup.norm]; rw [toWord_classical]

theorem isWordPrefix_iff_toWord_prefix (b : FreeGroupBasis ι G) {u₁ u : G} :
    b.IsWordPrefix u₁ u ↔ (b.repr u₁).toWord <+: (b.repr u).toWord := by
  dsimp only [IsWordPrefix]; rw [toWord_classical, toWord_classical]

theorem hasSubword_iff_toWord_infix (b : FreeGroupBasis ι G) {v u : G} :
    b.HasSubword v u ↔ (b.repr v).toWord <:+: (b.repr u).toWord := by
  dsimp only [HasSubword]; rw [toWord_classical, toWord_classical]

theorem isCyclicallyReduced_iff_toWord (b : FreeGroupBasis ι G) {u : G} :
    b.IsCyclicallyReduced u ↔ FreeGroup.IsCyclicallyReduced (b.repr u).toWord := by
  dsimp only [IsCyclicallyReduced]; rw [toWord_classical]
end DecidableBridges

section BasisWordAPI

variable {G : Type*} [Group G] {ι : Type*}

@[simp, grind =] theorem wordLength_one (b : FreeGroupBasis ι G) : b.wordLength 1 = 0 := by
  classical rw [b.wordLength_eq_norm, map_one, FreeGroup.norm_one]

@[simp, grind =] theorem wordLength_inv (b : FreeGroupBasis ι G) (u : G) :
    b.wordLength u⁻¹ = b.wordLength u := by
  classical rw [b.wordLength_eq_norm, b.wordLength_eq_norm, map_inv, FreeGroup.norm_inv_eq]

@[simp, grind =] theorem wordLength_apply (b : FreeGroupBasis ι G) (i : ι) :
    b.wordLength (b i) = 1 := by
  classical rw [b.wordLength_eq_norm, b.repr_apply_coe, FreeGroup.norm_of]

@[simp, grind =] theorem wordLength_eq_zero_iff (b : FreeGroupBasis ι G) {u : G} :
    b.wordLength u = 0 ↔ u = 1 := by
  classical
  rw [b.wordLength_eq_norm, FreeGroup.norm_eq_zero, map_eq_one_iff b.repr b.repr.injective]

theorem wordLength_pos_iff (b : FreeGroupBasis ι G) {u : G} : 0 < b.wordLength u ↔ u ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, b.wordLength_eq_zero_iff]

/-- Subadditivity (triangle inequality) of `FreeGroupBasis.wordLength` under multiplication. -/
theorem wordLength_mul_le (b : FreeGroupBasis ι G) (u v : G) :
    b.wordLength (u * v) ≤ b.wordLength u + b.wordLength v := by
  classical
  rw [b.wordLength_eq_norm, b.wordLength_eq_norm, b.wordLength_eq_norm, map_mul]
  exact FreeGroup.norm_mul_le _ _

/-- Cyclically reduced word length is at most reduced word length. -/
theorem cyclicLength_le_wordLength (b : FreeGroupBasis ι G) (u : G) :
    b.cyclicLength u ≤ b.wordLength u := by
  classical rw [b.cyclicLength_def, b.wordLength_eq_norm]; exact FreeGroup.cyclicNorm_le_norm _

@[simp, grind =] theorem cyclicLength_one (b : FreeGroupBasis ι G) : b.cyclicLength 1 = 0 := by
  rw [b.cyclicLength_def, map_one, FreeGroup.cyclicNorm_one]

@[simp, grind =] theorem cyclicLength_conj (b : FreeGroupBasis ι G) (g u : G) :
    b.cyclicLength (g * u * g⁻¹) = b.cyclicLength u := by
  rw [b.cyclicLength_def, b.cyclicLength_def, map_mul, map_mul, map_inv, FreeGroup.cyclicNorm_conj]

@[simp, grind =] theorem cyclicLength_inv (b : FreeGroupBasis ι G) (u : G) :
    b.cyclicLength u⁻¹ = b.cyclicLength u := by
  rw [b.cyclicLength_def, b.cyclicLength_def, map_inv, FreeGroup.cyclicNorm_inv]

@[simp, grind =] theorem cyclicLength_eq_zero_iff (b : FreeGroupBasis ι G) {u : G} :
    b.cyclicLength u = 0 ↔ u = 1 := by
  rw [b.cyclicLength_def, FreeGroup.cyclicNorm_eq_zero_iff, map_eq_one_iff b.repr b.repr.injective]

theorem cyclicLength_pos_iff (b : FreeGroupBasis ι G) {u : G} : 0 < b.cyclicLength u ↔ u ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, b.cyclicLength_eq_zero_iff]

/-- Additive word-length characterization of `FreeGroupBasis.IsWordPrefix`: `u₁` is a reduced
prefix of `u` with respect to `b` if and only if
`b.wordLength u₁ + b.wordLength (u₁⁻¹ * u) = b.wordLength u`. -/
theorem isWordPrefix_iff_wordLength_add_eq (b : FreeGroupBasis ι G) {u₁ u : G} :
    b.IsWordPrefix u₁ u ↔ b.wordLength u₁ + b.wordLength (u₁⁻¹ * u) = b.wordLength u := by
  classical
  rw [b.isWordPrefix_iff_toWord_prefix, b.wordLength_eq_norm, b.wordLength_eq_norm,
    b.wordLength_eq_norm]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hlen ↦ ?_⟩
  · have hr_red : FreeGroup.IsReduced r :=
      FreeGroup.isReduced_toWord.infix ⟨(b.repr u₁).toWord, [], by rw [List.append_nil, hr]⟩
    have hmul : b.repr (u₁⁻¹ * u) = FreeGroup.mk r := by
      rw [map_mul, map_inv, ← FreeGroup.mk_toWord (x := b.repr u), ← hr, ← FreeGroup.mul_mk,
        FreeGroup.mk_toWord, inv_mul_cancel_left]
    rw [hmul, FreeGroup.norm, FreeGroup.norm, FreeGroup.norm, FreeGroup.toWord_mk,
      hr_red.reduce_eq, ← hr, List.length_append]
  · let L := (b.repr u₁).toWord ++ (b.repr (u₁⁻¹ * u)).toWord
    have hmk : FreeGroup.mk L = b.repr u := by simp [L, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    have hsub : List.Sublist (b.repr u).toWord L := by
      rw [← hmk, FreeGroup.toWord_mk]; exact FreeGroup.reduce.red.sublist
    exact ⟨(b.repr (u₁⁻¹ * u)).toWord,
      (hsub.eq_of_length (by simpa [L, FreeGroup.norm] using hlen.symm)).symm⟩

/-- Multiplicative additive-length characterization of `FreeGroupBasis.HasSubword`: `v` is a
reduced subword of `u` with respect to `b` if and only if `u = a₁ * v * a₂` for some `a₁, a₂ : G`
with `b.wordLength u = b.wordLength a₁ + b.wordLength v + b.wordLength a₂`. -/
theorem hasSubword_iff_exists_mul (b : FreeGroupBasis ι G) {v u : G} :
    b.HasSubword v u ↔
      ∃ a₁ a₂ : G, u = a₁ * v * a₂ ∧
        b.wordLength u = b.wordLength a₁ + b.wordLength v + b.wordLength a₂ := by
  classical
  rw [b.hasSubword_iff_toWord_infix]
  refine ⟨fun ⟨l₁, l₂, hl⟩ ↦ ?_, fun ⟨a₁, a₂, hu, hlen⟩ ↦ ?_⟩
  · have h₁ : FreeGroup.IsReduced l₁ := FreeGroup.isReduced_toWord.infix
      ⟨[], (b.repr v).toWord ++ l₂, by rw [List.nil_append, ← List.append_assoc, hl]⟩
    have h₂ : FreeGroup.IsReduced l₂ :=
      FreeGroup.isReduced_toWord.infix ⟨l₁ ++ (b.repr v).toWord, [], by rw [List.append_nil, hl]⟩
    refine ⟨b.repr.symm (FreeGroup.mk l₁), b.repr.symm (FreeGroup.mk l₂), ?_, ?_⟩
    · apply b.repr.injective; simp only [map_mul, MulEquiv.apply_symm_apply]
      rw [← FreeGroup.mk_toWord (x := b.repr v), FreeGroup.mul_mk, FreeGroup.mul_mk, hl,
        FreeGroup.mk_toWord]
    · simp only [b.wordLength_eq_norm, FreeGroup.norm, MulEquiv.apply_symm_apply,
        FreeGroup.toWord_mk, h₁.reduce_eq, h₂.reduce_eq, ← hl, List.length_append]
  · simp only [b.wordLength_eq_norm] at hlen
    let L := (b.repr a₁).toWord ++ (b.repr v).toWord ++ (b.repr a₂).toWord
    have hmk : FreeGroup.mk L = b.repr u := by
      rw [hu]; simp [L, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc]
    have hsub : List.Sublist (b.repr u).toWord L := by
      rw [← hmk, FreeGroup.toWord_mk]; exact FreeGroup.reduce.red.sublist
    exact ⟨(b.repr a₁).toWord, (b.repr a₂).toWord,
      (hsub.eq_of_length (by simpa [L, FreeGroup.norm, Nat.add_assoc] using hlen)).symm⟩

/-- An element `u : G` is cyclically reduced with respect to `b` if and only if its reduced word
length equals its cyclically reduced word length. -/
theorem isCyclicallyReduced_iff_wordLength_eq_cyclicLength (b : FreeGroupBasis ι G) {u : G} :
    b.IsCyclicallyReduced u ↔ b.wordLength u = b.cyclicLength u := by
  classical
  rw [b.isCyclicallyReduced_iff_toWord, b.wordLength_eq_norm, b.cyclicLength_def]
  set x := b.repr u
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := FreeGroup.cyclicNorm_mk_of_isCyclicallyReduced h
    rwa [FreeGroup.mk_toWord, eq_comm] at hc
  · rw [FreeGroup.cyclicNorm_eq_length_reduceCyclically] at h
    have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
    have hlen := congrArg List.length hconj
    simp only [List.length_append, FreeGroup.invRev_length] at hlen
    have hnil : FreeGroup.reduceCyclically.conjugator x.toWord = [] :=
      List.length_eq_zero_iff.mp (by dsimp only [FreeGroup.norm] at h; omega)
    rw [hnil, List.nil_append, show FreeGroup.invRev [] = [] from rfl, List.append_nil] at hconj
    rw [← hconj]; exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord

end BasisWordAPI

private lemma isReduced_map_of_injective {ι κ : Type*} {f : ι → κ} (hf : Function.Injective f)
    {L : List (ι × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map fun x ↦ (f x.1, x.2)) := by
  rw [FreeGroup.IsReduced, List.isChain_map]; exact hL.imp fun a b hab h1 ↦ hab (hf h1)

@[simp, grind =] theorem wordLength_reindex {G : Type*} [Group G] {ι κ : Type*}
    (b : FreeGroupBasis ι G) (e : ι ≃ κ) (u : G) :
    (b.reindex e).wordLength u = b.wordLength u := by
  classical
  rw [(b.reindex e).wordLength_eq_norm, b.wordLength_eq_norm]
  change (FreeGroup.map e (b.repr u)).norm = (b.repr u).norm
  have hmk : FreeGroup.map e (b.repr u) =
      FreeGroup.mk ((b.repr u).toWord.map fun x ↦ (e x.1, x.2)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := b.repr u), FreeGroup.map.mk]
  rw [FreeGroup.norm, hmk, FreeGroup.toWord_mk,
    (isReduced_map_of_injective e.injective FreeGroup.isReduced_toWord).reduce_eq, List.length_map]
  rfl

@[simp, grind =] theorem wordLength_map {G H : Type*} [Group G] [Group H] {ι : Type*}
    (b : FreeGroupBasis ι G) (e : G ≃* H) (v : H) :
    (b.map e).wordLength v = b.wordLength (e.symm v) := by rfl

/-- Universe-polymorphic length bound from `FreeGroupBasis.MinimizesLength`: if `b` minimizes the
length of `u`, then `b.wordLength u ≤ b'.wordLength u` for any free basis `b'` over any universe. -/
theorem MinimizesLength.wordLength_le {G : Type u} [Group G] {ι : Type v} {κ : Type w}
    {b : FreeGroupBasis ι G} {u : G} (h : b.MinimizesLength u) (b' : FreeGroupBasis κ G) :
    b.wordLength u ≤ b'.wordLength u := by
  let e : κ ≃ Set.range b' := Equiv.ofInjective _ b'.injective
  simpa only [wordLength_reindex] using h (Set.range b') (b'.reindex e)

/-- **Automorphism characterization of length minimization**: `b` minimizes the reduced word length
of `u` across all free bases iff `b.wordLength u ≤ b.wordLength (φ u)` for every `φ : MulAut G`. -/
theorem minimizesLength_iff_forall_mulAut {G : Type u} [Group G] {ι : Type v}
    (b : FreeGroupBasis ι G) {u : G} :
    b.MinimizesLength u ↔ ∀ φ : MulAut G, b.wordLength u ≤ b.wordLength (φ u) := by
  refine ⟨fun h φ ↦ by simpa using h.wordLength_le (b.map φ.symm), fun h κ b' ↦ ?_⟩
  let c : κ ≃ ι := Equiv.ofFreeGroupEquiv (b'.repr.symm.trans b.repr)
  let φ : MulAut G := b'.repr.trans ((FreeGroup.freeGroupCongr c).trans b.repr.symm)
  have hlen : b.wordLength (φ u) = b'.wordLength u := by
    rw [← b'.wordLength_reindex c u]
    change b.wordLength (b.repr.symm (FreeGroup.freeGroupCongr c (b'.repr u))) =
      (ofRepr (b'.repr.trans (FreeGroup.freeGroupCongr c))).wordLength u
    simp [wordLength_def]
  exact hlen ▸ h φ

/-- Any `u : G` whose word length is minimized by `b` is cyclically reduced relative to `b`. -/
theorem IsCyclicallyReduced.of_minimizesLength {G : Type u} [Group G] {ι : Type v}
    {b : FreeGroupBasis ι G} {u : G} (h : b.MinimizesLength u) : b.IsCyclicallyReduced u := by
  classical
  rw [b.isCyclicallyReduced_iff_wordLength_eq_cyclicLength]
  refine le_antisymm ?_ (b.cyclicLength_le_wordLength u)
  obtain ⟨x, hx⟩ := FreeGroup.exists_conj_norm_eq_cyclicNorm (b.repr u)
  have haut := b.minimizesLength_iff_forall_mulAut.mp h (MulAut.conj (b.repr.symm x))
  simp only [MulAut.conj_apply, b.wordLength_eq_norm, map_mul, map_inv] at haut ⊢
  simpa [hx, b.cyclicLength_def] using haut

end FreeGroupBasis
