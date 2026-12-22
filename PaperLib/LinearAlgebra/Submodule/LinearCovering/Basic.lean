module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Linear Coverings of Modules and Vector Spaces

For a left `K`-module `V` over a ring `K`, a *linear covering* of `V` is a collection
`𝒮 : Set (Submodule K V)` of proper submodules (`∀ W ∈ 𝒮, W ≠ ⊤`) whose set-theoretic union covers
the entire ambient module (`⋃ W ∈ 𝒮, (W : Set V) = Set.univ`). Its indexed counterpart
`PaperLib.Submodule.IsIndexedLinearCovering` characterizes families `W : ι → Submodule K V` of
proper submodules covering `V`, and `PaperLib.Submodule.linearCoveringNumber K V : ℕ∞` records the
infimum in `ℕ∞` of `𝒮.encard` over all linear coverings `𝒮` of `V` (taking the value `⊤` whenever
no finite linear covering exists).

This file develops the module-level API for linear coverings and linear covering numbers —
empty/singleton exclusions, the universal lower bound `2 ≤ linearCoveringNumber K V`, enlargement
by proper submodules, contravariant pullback along surjective linear maps, invariance under linear
equivalences — together with the low-rank obstruction over division rings showing that no vector
space of `Module.rank K V ≤ 1` admits any linear covering (`linearCoveringNumber K V = ⊤`).

## Main declarations

* `PaperLib.Submodule.IsLinearCovering`: predicate asserting that a set `𝒮` of submodules of `V`
  consists of proper submodules whose union is `Set.univ`.
* `PaperLib.Submodule.IsIndexedLinearCovering`: indexed counterpart for families
  `W : ι → Submodule K V`.
* `PaperLib.Submodule.linearCoveringNumber`: infimum in `ℕ∞` of `𝒮.encard` over linear coverings
  `𝒮` of `V`.
* `PaperLib.Submodule.isLinearCovering_def`, `PaperLib.Submodule.isLinearCovering_iff`,
  `PaperLib.Submodule.isIndexedLinearCovering_def`,
  `PaperLib.Submodule.isIndexedLinearCovering_iff`,
  `PaperLib.Submodule.isLinearCovering_range_iff`, `PaperLib.Submodule.linearCoveringNumber_def`:
  definitional and elementwise characterizations.
* `PaperLib.Submodule.not_isLinearCovering_empty`,
  `PaperLib.Submodule.not_isLinearCovering_singleton`,
  `PaperLib.Submodule.IsLinearCovering.two_le_encard`,
  `PaperLib.Submodule.two_le_linearCoveringNumber`: cardinality lower bounds excluding empty and
  singleton coverings.
* `PaperLib.Submodule.isLinearCovering_of_subset`,
  `PaperLib.Submodule.isLinearCovering_iff_exists_subset`: monotonicity of linear coverings under
  enlargement by proper submodules.
* `PaperLib.Submodule.IsLinearCovering.comap_image`,
  `PaperLib.Submodule.linearCoveringNumber_le_of_surjective`,
  `PaperLib.Submodule.IsLinearCovering.map_linearEquiv`,
  `PaperLib.Submodule.isLinearCovering_map_linearEquiv_iff`,
  `PaperLib.Submodule.linearCoveringNumber_congr`: pullback monotonicity along surjective linear
  maps and invariance under linear equivalences.
* `PaperLib.Submodule.not_isLinearCovering_of_rank_le_one`,
  `PaperLib.Submodule.linearCoveringNumber_eq_top_of_rank_le_one`,
  `PaperLib.Submodule.not_isLinearCovering_fin_zero`,
  `PaperLib.Submodule.linearCoveringNumber_fin_zero`,
  `PaperLib.Submodule.not_isLinearCovering_fin_one`,
  `PaperLib.Submodule.linearCoveringNumber_fin_one`: rank-at-most-1 obstruction over division rings
  and concrete coordinate-space specializations.

## References

* Bhawesh Mishra, *Polynomials with factors of the form $(x^q-a)$ with roots modulo every
  integer*, arXiv:2408.05872 (2024) (source licensed under CC BY 4.0).
-/

public section

open Submodule

namespace PaperLib.Submodule

section Ring

/-- A set `𝒮` of submodules of a `K`-module `V` is a *linear covering* of `V` if every member of
`𝒮` is a proper submodule (`W ≠ ⊤`) and the set-theoretic union of the members of `𝒮` equals
`Set.univ`. -/
def IsLinearCovering {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (𝒮 : Set (Submodule K V)) : Prop :=
  (∀ W ∈ 𝒮, W ≠ ⊤) ∧ ⋃ W ∈ 𝒮, (W : Set V) = Set.univ

/-- An indexed family `W : ι → Submodule K V` is an *indexed linear covering* of `V` if every
`W i` is proper (`W i ≠ ⊤`) and `⋃ i, (W i : Set V) = Set.univ`. -/
def IsIndexedLinearCovering {K V ι : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (W : ι → Submodule K V) : Prop :=
  (∀ i, W i ≠ ⊤) ∧ ⋃ i, (W i : Set V) = Set.univ

/-- The *linear covering number* of a `K`-module `V` is the infimum in `ℕ∞` of the extended
cardinality `𝒮.encard` over all linear coverings `𝒮` of `V`. Because the infimum is taken over
`Set.encard '' {𝒮 | IsLinearCovering 𝒮}` in `ℕ∞`, it equals `⊤` whenever no finite linear covering
of `V` exists (both when no linear covering exists at all, since `sInf ∅ = ⊤`, and when every
linear covering of `V` is infinite). -/
noncomputable def linearCoveringNumber (K V : Type*) [Ring K] [AddCommGroup V] [Module K V] :
    ℕ∞ :=
  sInf (Set.encard '' {𝒮 : Set (Submodule K V) | IsLinearCovering 𝒮})

variable {K V ι : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- Definitional unfolding of `PaperLib.Submodule.IsLinearCovering`. -/
theorem isLinearCovering_def (𝒮 : Set (Submodule K V)) :
    IsLinearCovering 𝒮 ↔ (∀ W ∈ 𝒮, W ≠ ⊤) ∧ ⋃ W ∈ 𝒮, (W : Set V) = Set.univ :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.Submodule.IsLinearCovering`. -/
@[grind =]
theorem isLinearCovering_iff {𝒮 : Set (Submodule K V)} :
    IsLinearCovering 𝒮 ↔ (∀ W ∈ 𝒮, W ≠ ⊤) ∧ ∀ v : V, ∃ W ∈ 𝒮, v ∈ W := by
  rw [isLinearCovering_def, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

/-- Every member of a linear covering is a proper submodule. -/
theorem IsLinearCovering.ne_top {𝒮 : Set (Submodule K V)} (h : IsLinearCovering 𝒮)
    {W : Submodule K V} (hW : W ∈ 𝒮) : W ≠ ⊤ :=
  h.1 W hW

/-- The union of the members of a linear covering is `Set.univ`. -/
theorem IsLinearCovering.biUnion_eq_univ {𝒮 : Set (Submodule K V)} (h : IsLinearCovering 𝒮) :
    ⋃ W ∈ 𝒮, (W : Set V) = Set.univ :=
  h.2

/-- Every vector of `V` belongs to at least one submodule in a linear covering `𝒮`. -/
theorem IsLinearCovering.exists_mem {𝒮 : Set (Submodule K V)} (h : IsLinearCovering 𝒮) (v : V) :
    ∃ W ∈ 𝒮, v ∈ W :=
  (isLinearCovering_iff.mp h).2 v

/-- Definitional unfolding of `PaperLib.Submodule.IsIndexedLinearCovering`. -/
theorem isIndexedLinearCovering_def (W : ι → Submodule K V) :
    IsIndexedLinearCovering W ↔ (∀ i, W i ≠ ⊤) ∧ ⋃ i, (W i : Set V) = Set.univ :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.Submodule.IsIndexedLinearCovering`. -/
@[grind =]
theorem isIndexedLinearCovering_iff {W : ι → Submodule K V} :
    IsIndexedLinearCovering W ↔ (∀ i, W i ≠ ⊤) ∧ ∀ v : V, ∃ i, v ∈ W i := by
  rw [isIndexedLinearCovering_def, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, SetLike.mem_coe]

/-- Every member of an indexed linear covering is a proper submodule. -/
theorem IsIndexedLinearCovering.ne_top {W : ι → Submodule K V} (h : IsIndexedLinearCovering W)
    (i : ι) : W i ≠ ⊤ :=
  h.1 i

/-- The union of an indexed linear covering is `Set.univ`. -/
theorem IsIndexedLinearCovering.iUnion_eq_univ {W : ι → Submodule K V}
    (h : IsIndexedLinearCovering W) : ⋃ i, (W i : Set V) = Set.univ :=
  h.2

/-- Every vector of `V` belongs to at least one member of an indexed linear covering. -/
theorem IsIndexedLinearCovering.exists_mem {W : ι → Submodule K V} (h : IsIndexedLinearCovering W)
    (v : V) : ∃ i, v ∈ W i :=
  (isIndexedLinearCovering_iff.mp h).2 v

/-- The range of a family `W : ι → Submodule K V` is a linear covering if and only if `W` is an
indexed linear covering. -/
theorem isLinearCovering_range_iff {W : ι → Submodule K V} :
    IsLinearCovering (Set.range W) ↔ IsIndexedLinearCovering W := by
  simp only [isLinearCovering_iff, isIndexedLinearCovering_iff, Set.forall_mem_range,
    Set.exists_range_iff]

/-- An indexed linear covering induces a set-indexed linear covering via `Set.range`. -/
theorem IsIndexedLinearCovering.range {W : ι → Submodule K V} (h : IsIndexedLinearCovering W) :
    IsLinearCovering (Set.range W) :=
  isLinearCovering_range_iff.mpr h

variable (K V) in
/-- Definitional unfolding of `PaperLib.Submodule.linearCoveringNumber`. -/
theorem linearCoveringNumber_def :
    linearCoveringNumber K V =
      sInf (Set.encard '' {𝒮 : Set (Submodule K V) | IsLinearCovering 𝒮}) := by
  rfl

/-- Any linear covering `𝒮` of `V` bounds `linearCoveringNumber K V` from above by `𝒮.encard`. -/
theorem IsLinearCovering.linearCoveringNumber_le_encard {𝒮 : Set (Submodule K V)}
    (h : IsLinearCovering 𝒮) : linearCoveringNumber K V ≤ 𝒮.encard :=
  sInf_le ⟨𝒮, h, rfl⟩

/-- `linearCoveringNumber K V = ⊤` if and only if every linear covering of `V` is infinite. -/
theorem linearCoveringNumber_eq_top_iff :
    linearCoveringNumber K V = ⊤ ↔ ∀ 𝒮 : Set (Submodule K V), IsLinearCovering 𝒮 → 𝒮.Infinite := by
  rw [linearCoveringNumber_def, sInf_eq_top]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.encard_eq_top_iff]

/-- If `V` admits no linear covering at all, then `linearCoveringNumber K V = ⊤`. -/
theorem linearCoveringNumber_eq_top_of_forall_not_isLinearCovering
    (h : ∀ 𝒮 : Set (Submodule K V), ¬ IsLinearCovering 𝒮) :
    linearCoveringNumber K V = ⊤ :=
  linearCoveringNumber_eq_top_iff.mpr fun 𝒮 h𝒮 ↦ (h 𝒮 h𝒮).elim

/-- The empty collection of submodules is never a linear covering (`0 : V` is uncovered). -/
theorem not_isLinearCovering_empty : ¬ IsLinearCovering (∅ : Set (Submodule K V)) := by
  intro h
  obtain ⟨_, hmem, _⟩ := h.exists_mem 0
  exact hmem

/-- Every linear covering is nonempty. -/
theorem IsLinearCovering.nonempty {𝒮 : Set (Submodule K V)} (h : IsLinearCovering 𝒮) :
    𝒮.Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun hemp ↦ not_isLinearCovering_empty (hemp ▸ h)

/-- No singleton `{W}` is a linear covering of `V`. -/
theorem not_isLinearCovering_singleton (W : Submodule K V) :
    ¬ IsLinearCovering ({W} : Set (Submodule K V)) := by
  intro h
  refine h.ne_top (Set.mem_singleton W) (top_unique fun v _ ↦ ?_)
  obtain ⟨U, hU, hv⟩ := h.exists_mem v
  rwa [Set.mem_singleton_iff.mp hU] at hv

/-- Every linear covering `𝒮` has extended cardinality at least `2`. -/
theorem IsLinearCovering.two_le_encard {𝒮 : Set (Submodule K V)} (h : IsLinearCovering 𝒮) :
    2 ≤ 𝒮.encard := by
  obtain ⟨W₀, hW₀⟩ := h.nonempty
  have hnot_all : ¬ ∀ v : V, v ∈ W₀ := fun hall ↦
    h.ne_top hW₀ (top_unique fun v _ ↦ hall v)
  push Not at hnot_all
  obtain ⟨v, hv₀⟩ := hnot_all
  obtain ⟨W₁, hW₁, hv₁⟩ := h.exists_mem v
  have hne : W₀ ≠ W₁ := fun heq ↦ hv₀ (heq ▸ hv₁)
  have hlt : 1 < 𝒮.encard := Set.one_lt_encard_iff.mpr ⟨W₀, W₁, hW₀, hW₁, hne⟩
  exact Order.succ_le_of_lt hlt

variable (K V) in
/-- The linear covering number of any module is at least `2`. -/
theorem two_le_linearCoveringNumber : 2 ≤ linearCoveringNumber K V := by
  rw [linearCoveringNumber_def]
  refine le_sInf ?_
  rintro _ ⟨𝒮, h𝒮, rfl⟩
  exact h𝒮.two_le_encard

/-- Enlarging a linear covering `𝒯` inside a collection `𝒮` of proper submodules yields a linear
covering `𝒮`. -/
theorem isLinearCovering_of_subset {𝒯 𝒮 : Set (Submodule K V)} (h𝒯 : IsLinearCovering 𝒯)
    (hsub : 𝒯 ⊆ 𝒮) (hproper : ∀ W ∈ 𝒮, W ≠ ⊤) : IsLinearCovering 𝒮 :=
  isLinearCovering_iff.mpr ⟨hproper, fun v ↦
    let ⟨W, hW, hv⟩ := h𝒯.exists_mem v
    ⟨W, hsub hW, hv⟩⟩

/-- A collection `𝒮` of proper submodules is a linear covering if and only if it contains a subset
`𝒯 ⊆ 𝒮` that is a linear covering. -/
theorem isLinearCovering_iff_exists_subset {𝒮 : Set (Submodule K V)}
    (hproper : ∀ W ∈ 𝒮, W ≠ ⊤) :
    IsLinearCovering 𝒮 ↔ ∃ 𝒯 ⊆ 𝒮, IsLinearCovering 𝒯 :=
  ⟨fun h𝒮 ↦ ⟨𝒮, Set.Subset.refl 𝒮, h𝒮⟩,
    fun ⟨_, hsub, h𝒯⟩ ↦ isLinearCovering_of_subset h𝒯 hsub hproper⟩

end Ring

section Pullback

variable {K V V' : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Pulling back a linear covering `𝒮` of `V'` along a surjective linear map `f : V →ₗ[K] V'`
produces a linear covering `Submodule.comap f '' 𝒮` of `V`. -/
theorem IsLinearCovering.comap_image {f : V →ₗ[K] V'} (hf : Function.Surjective f)
    {𝒮 : Set (Submodule K V')} (h𝒮 : IsLinearCovering 𝒮) :
    IsLinearCovering (Submodule.comap f '' 𝒮) := by
  rw [isLinearCovering_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro _ ⟨W, hW, rfl⟩ htop
    refine h𝒮.ne_top hW (top_unique fun y _ ↦ ?_)
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ W.comap f := htop.symm ▸ mem_top
    exact hx
  · obtain ⟨W, hW, hfx⟩ := h𝒮.exists_mem (f x)
    exact ⟨W.comap f, ⟨W, hW, rfl⟩, hfx⟩

/-- A surjective `K`-linear map `f : V →ₗ[K] V'` satisfies
`linearCoveringNumber K V ≤ linearCoveringNumber K V'`. -/
theorem linearCoveringNumber_le_of_surjective {f : V →ₗ[K] V'} (hf : Function.Surjective f) :
    linearCoveringNumber K V ≤ linearCoveringNumber K V' := by
  rw [linearCoveringNumber_def K V']
  refine le_sInf ?_
  rintro _ ⟨𝒮, h𝒮, rfl⟩
  exact (h𝒮.comap_image hf).linearCoveringNumber_le_encard.trans (Set.encard_image_le _ _)

/-- Pushing forward a linear covering along a `K`-linear equivalence `e : V ≃ₗ[K] V'` preserves the
linear covering property. -/
theorem IsLinearCovering.map_linearEquiv (e : V ≃ₗ[K] V') {𝒮 : Set (Submodule K V)}
    (h𝒮 : IsLinearCovering 𝒮) :
    IsLinearCovering (Submodule.map (e : V →ₗ[K] V') '' 𝒮) := by
  have hmap : Submodule.map (e : V →ₗ[K] V') = Submodule.comap (e.symm : V' →ₗ[K] V) := by
    ext W y
    exact Submodule.mem_map_equiv (e := e) (p := W)
  rw [hmap]
  exact h𝒮.comap_image e.symm.surjective

/-- Pushforward under a `K`-linear equivalence `e : V ≃ₗ[K] V'` preserves and reflects linear
coverings. -/
theorem isLinearCovering_map_linearEquiv_iff (e : V ≃ₗ[K] V') {𝒮 : Set (Submodule K V)} :
    IsLinearCovering (Submodule.map (e : V →ₗ[K] V') '' 𝒮) ↔ IsLinearCovering 𝒮 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have himg : Submodule.map (e.symm : V' →ₗ[K] V) '' (Submodule.map (e : V →ₗ[K] V') '' 𝒮) = 𝒮 := by
    rw [Set.image_image]
    suffices ∀ W : Submodule K V,
        (W.map (e : V →ₗ[K] V')).map (e.symm : V' →ₗ[K] V) = W by simp [this]
    intro W
    ext x
    simp
  simpa only [himg] using h.map_linearEquiv e.symm

/-- Linearly equivalent modules have equal linear covering numbers. -/
theorem linearCoveringNumber_congr (e : V ≃ₗ[K] V') :
    linearCoveringNumber K V = linearCoveringNumber K V' :=
  le_antisymm
    (linearCoveringNumber_le_of_surjective e.surjective)
    (linearCoveringNumber_le_of_surjective e.symm.surjective)

end Pullback

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Over a division ring `K`, a vector space `V` of rank at most `1` admits no linear covering. -/
theorem not_isLinearCovering_of_rank_le_one (hrank : Module.rank K V ≤ 1)
    (𝒮 : Set (Submodule K V)) : ¬ IsLinearCovering 𝒮 := by
  intro h𝒮
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hrank
  obtain ⟨W, hW, hv₀W⟩ := h𝒮.exists_mem v₀
  refine h𝒮.ne_top hW (top_unique fun v _ ↦ ?_)
  obtain ⟨r, rfl⟩ := hv₀ v
  exact W.smul_mem r hv₀W

/-- Over a division ring `K`, any vector space `V` with `Module.rank K V ≤ 1` has
`linearCoveringNumber K V = ⊤`. -/
theorem linearCoveringNumber_eq_top_of_rank_le_one (hrank : Module.rank K V ≤ 1) :
    linearCoveringNumber K V = ⊤ :=
  linearCoveringNumber_eq_top_of_forall_not_isLinearCovering
    (not_isLinearCovering_of_rank_le_one hrank)

variable (K) in
/-- The rank-`0` coordinate space `Fin 0 → K` over a division ring `K` admits no linear covering. -/
theorem not_isLinearCovering_fin_zero (𝒮 : Set (Submodule K (Fin 0 → K))) :
    ¬ IsLinearCovering 𝒮 := by
  refine not_isLinearCovering_of_rank_le_one ?_ 𝒮
  rw [rank_fin_fun]
  exact zero_le_one

variable (K) in
/-- The linear covering number of `Fin 0 → K` over a division ring `K` equals `⊤`. -/
theorem linearCoveringNumber_fin_zero : linearCoveringNumber K (Fin 0 → K) = ⊤ :=
  linearCoveringNumber_eq_top_of_forall_not_isLinearCovering (not_isLinearCovering_fin_zero K)

variable (K) in
/-- The rank-`1` coordinate space `Fin 1 → K` over a division ring `K` admits no linear covering. -/
theorem not_isLinearCovering_fin_one (𝒮 : Set (Submodule K (Fin 1 → K))) :
    ¬ IsLinearCovering 𝒮 := by
  refine not_isLinearCovering_of_rank_le_one ?_ 𝒮
  rw [rank_fin_fun]
  exact le_rfl

variable (K) in
/-- The linear covering number of `Fin 1 → K` over a division ring `K` equals `⊤`. -/
theorem linearCoveringNumber_fin_one : linearCoveringNumber K (Fin 1 → K) = ⊤ :=
  linearCoveringNumber_eq_top_of_forall_not_isLinearCovering (not_isLinearCovering_fin_one K)

end DivisionRing

end PaperLib.Submodule
