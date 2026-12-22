module

public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Finite
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Intersection Density of Finite Permutation Groups

This module develops intersecting families of permutations, derangement graphs, and rational
intersection density for finite permutation groups `G : Subgroup (Equiv.Perm V)`:

1. **Intersecting permutations, stabilizer cosets, and the derangement graph**: `g, h : Perm V`
   intersect (`PaperLib.Equiv.Perm.Intersecting g h`) iff `g⁻¹ * h ∉ derangements V` (`g * h⁻¹ ∉
   derangements V`); pairwise intersecting families (`PaperLib.Equiv.Perm.IsIntersectingSet`) are
   invariant under left translation and `Equiv.permCongr`, include canonical stabilizer cosets
   `{x ∈ G | x v = g v}` and point-fixing subgroups, and correspond on nonempty `V` to independent
   sets of `PaperLib.Equiv.Perm.derangementGraph G`.
2. **Intersection density invariants and degree spectra**:
   `PaperLib.Equiv.Perm.maxStabilizerCard G`, `PaperLib.Equiv.Perm.maxIntersectingCard G`,
   `PaperLib.Equiv.Perm.setIntersectionDensity G F`, and
   `PaperLib.Equiv.Perm.intersectionDensity G : ℚ`, together with `Equiv.permCongrHom` invariance,
   the lower bound `1 ≤ intersectionDensity G`, transitive formulas, and the degree-`n` transitive
   spectrum `PaperLib.Equiv.Perm.transitiveIntersectionDensities n` and maximum
   `PaperLib.Equiv.Perm.maxIntersectionDensity n`.
3. **Structural bounds, prime-degree rigidity, and block quotients**: subgroup monotonicity
   `intersectionDensity G ≤ intersectionDensity H` (`H ≤ G` transitive), the fixed-point subgroup
   lower bound, semiregular (`IsCancelSMul S V`) subgroups and orbit bound
   `intersectionDensity G ≤ Nat.card V / Nat.card S`, prime-degree rigidity `intersectionDensity G
   = 1` (`I(p) = 1`), and the block-quotient bound `intersectionDensity G ≤ intersectionDensity
   (blockActionSubgroup G B)`.
4. **Separating witnesses in degrees `3` and `6`**: `Sym(3)` (`ρ = 1`), `prodPermSubgroup` on
   `ZMod 2 × Fin 3` (`ρ = 1` via block quotient), and `imprimitiveDegSixSubgroup` (`ρ = 2 > 1` with
   block quotient `ρ = 1`).

## Main declarations

- `PaperLib.Equiv.Perm.Intersecting`, `PaperLib.Equiv.Perm.IsIntersectingSet`,
  `PaperLib.Equiv.Perm.smul_stabilizer_eq_sep`,
  `PaperLib.Equiv.Perm.isIntersectingSet_sep_apply_eq`,
  `PaperLib.Equiv.Perm.ncard_smul_stabilizer`, `PaperLib.Equiv.Perm.ncard_sep_apply_eq`,
  `PaperLib.Equiv.Perm.isIntersectingSet_coe_of_forall_exists_apply_eq`,
  `PaperLib.Equiv.Perm.derangementGraph`, `PaperLib.Equiv.Perm.derangementGraph_adj`,
  `PaperLib.Equiv.Perm.isIndepSet_derangementGraph_iff`.
- `PaperLib.Equiv.Perm.maxStabilizerCard`, `PaperLib.Equiv.Perm.maxIntersectingCard`,
  `PaperLib.Equiv.Perm.setIntersectionDensity`, `PaperLib.Equiv.Perm.intersectionDensity`,
  `PaperLib.Equiv.Perm.isGreatest_intersectionDensity`,
  `PaperLib.Equiv.Perm.one_le_intersectionDensity`,
  `PaperLib.Equiv.Perm.intersectionDensity_eq_mul_div`,
  `PaperLib.Equiv.Perm.intersectionDensity_eq_one_iff`,
  `PaperLib.Equiv.Perm.intersectionDensity_map_permCongrHom`,
  `PaperLib.Equiv.Perm.transitiveIntersectionDensities`,
  `PaperLib.Equiv.Perm.maxIntersectionDensity`,
  `PaperLib.Equiv.Perm.isGreatest_maxIntersectionDensity`.
- `PaperLib.Equiv.Perm.div_maxStabilizerCard_le_intersectionDensity`,
  `PaperLib.Equiv.Perm.intersectionDensity_le_of_le`,
  `PaperLib.Equiv.Perm.isCancelSMul_iff_forall_ne_one_mem_derangements`,
  `PaperLib.Equiv.Perm.ncard_inter_smul_le_one_of_isCancelSMul`,
  `PaperLib.Equiv.Perm.natCard_mul_orbitRel_quotient_eq_of_isCancelSMul`,
  `PaperLib.Equiv.Perm.intersectionDensity_le_of_isCancelSMul`,
  `PaperLib.Equiv.Perm.intersectionDensity_eq_one_of_prime_card`,
  `PaperLib.Equiv.Perm.transitiveIntersectionDensities_prime`,
  `PaperLib.Equiv.Perm.maxIntersectionDensity_prime`, `PaperLib.Equiv.Perm.blockActionSubgroup`,
  `PaperLib.Equiv.Perm.intersectionDensity_le_blockAction`,
  `PaperLib.Equiv.Perm.intersectionDensity_le_blockAction_of_zpowers`.
- `PaperLib.Equiv.Perm.intersectionDensity_top_fin_three`, `PaperLib.Equiv.Perm.evenFlipPerm`,
  `PaperLib.Equiv.Perm.coordShiftPerm`, `PaperLib.Equiv.Perm.imprimitiveDegSixSubgroup`,
  `PaperLib.Equiv.Perm.intersectionDensity_imprimitiveDegSixSubgroup`,
  `PaperLib.Equiv.Perm.prodPermSubgroup`, `PaperLib.Equiv.Perm.mem_prodPermSubgroup_iff`,
  `PaperLib.Equiv.Perm.intersectionDensity_prodPermSubgroup`,
  `PaperLib.Equiv.Perm.intersectionDensity_blockAction_imprimitiveDegSixSubgroup`.

## References

* Ademir Hujdurović, Klavdija Kutnar, Bojan Kuzma, Dragan Marušič, Štefko Miklavič, et al., *On
  intersection density of transitive groups of degree a product of two odd primes*,
  arXiv:2107.09327 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.Equiv.Perm

open _root_.Equiv.Perm

private lemma ncard_coe_subgroup {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    (H : Set Γ).ncard = Nat.card H :=
  (Nat.card_coe_set_eq (H : Set Γ)).symm

/-! ### Intersecting permutations, intersecting sets, and canonical stabilizer cosets -/

section Intersecting

/-- Two permutations `g, h : Equiv.Perm V` are *intersecting* if `g v = h v` for some `v : V`. -/
@[expose] def Intersecting {V : Type*} (g h : Equiv.Perm V) : Prop := ∃ v : V, g v = h v

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.Intersecting`. -/
theorem intersecting_def {V : Type*} (g h : Equiv.Perm V) :
    Intersecting g h = ∃ v : V, g v = h v := rfl

@[grind =]
lemma intersecting_iff {V : Type*} {g h : Equiv.Perm V} :
    Intersecting g h ↔ ∃ v : V, g v = h v := Iff.rfl

/-- Symmetry of `PaperLib.Equiv.Perm.Intersecting`. -/
theorem Intersecting.symm {V : Type*} {g h : Equiv.Perm V} (hgh : Intersecting g h) :
    Intersecting h g := let ⟨v, hv⟩ := hgh; ⟨v, hv.symm⟩

/-- Commutativity of `PaperLib.Equiv.Perm.Intersecting`. -/
theorem intersecting_comm {V : Type*} {g h : Equiv.Perm V} :
    Intersecting g h ↔ Intersecting h g := ⟨Intersecting.symm, Intersecting.symm⟩

/-- On a nonempty type `V`, every permutation intersects itself. -/
theorem intersecting_self {V : Type*} [Nonempty V] (g : Equiv.Perm V) : Intersecting g g :=
  let ⟨v⟩ := ‹Nonempty V›; ⟨v, rfl⟩

/-- Left multiplication in `Equiv.Perm V` preserves intersecting pairs. -/
theorem intersecting_mul_left {V : Type*} (f g h : Equiv.Perm V) :
    Intersecting (f * g) (f * h) ↔ Intersecting g h := by
  simp only [intersecting_iff, coe_mul, Function.comp_apply, f.injective.eq_iff]

/-- Right multiplication in `Equiv.Perm V` preserves intersecting pairs. -/
theorem intersecting_mul_right {V : Type*} (f g h : Equiv.Perm V) :
    Intersecting (g * f) (h * f) ↔ Intersecting g h :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨f v, hv⟩, fun ⟨w, hw⟩ ↦ ⟨f.symm w, by simpa using hw⟩⟩

/-- Conjugation along a bijection `e : V ≃ W` preserves intersecting pairs. -/
theorem intersecting_permCongr {V W : Type*} (e : V ≃ W) (g h : Equiv.Perm V) :
    Intersecting (e.permCongr g) (e.permCongr h) ↔ Intersecting g h :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, e.injective (by simpa [Equiv.permCongr_apply] using hw)⟩,
    fun ⟨v, hv⟩ ↦ ⟨e v, by simp [Equiv.permCongr_apply, hv]⟩⟩

/-- Two permutations `g, h` intersect if and only if `g⁻¹ * h` is not a derangement on `V`. -/
theorem intersecting_iff_inv_mul_notMem_derangements {V : Type*} {g h : Equiv.Perm V} :
    Intersecting g h ↔ g⁻¹ * h ∉ derangements V := by
  simp only [intersecting_iff, derangements, Set.mem_ofPred_eq, not_forall, not_ne_iff, coe_mul,
    Function.comp_apply]
  exact exists_congr fun v ↦ ⟨fun hv ↦ by simp [← hv], fun hv ↦ by simpa using congrArg g hv.symm⟩

/-- Two permutations `g, h` intersect if and only if `g * h⁻¹` is not a derangement on `V`. -/
theorem intersecting_iff_mul_inv_notMem_derangements {V : Type*} {g h : Equiv.Perm V} :
    Intersecting g h ↔ g * h⁻¹ ∉ derangements V := by
  simp only [intersecting_iff, derangements, Set.mem_ofPred_eq, not_forall, not_ne_iff, coe_mul,
    Function.comp_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨h v, by simp [hv]⟩, fun ⟨w, hw⟩ ↦ ⟨h⁻¹ w, by simpa using hw⟩⟩

/-- A subset `F ⊆ Equiv.Perm V` is an *intersecting set* if every pair in `F` intersects. -/
@[expose] def IsIntersectingSet {V : Type*} (F : Set (Equiv.Perm V)) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, Intersecting g h

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.IsIntersectingSet`. -/
theorem isIntersectingSet_def {V : Type*} (F : Set (Equiv.Perm V)) :
    IsIntersectingSet F = ∀ g ∈ F, ∀ h ∈ F, Intersecting g h := rfl

@[grind =]
lemma isIntersectingSet_iff {V : Type*} {F : Set (Equiv.Perm V)} :
    IsIntersectingSet F ↔ ∀ g ∈ F, ∀ h ∈ F, Intersecting g h := Iff.rfl

/-- Subsets of an intersecting set are intersecting. -/
theorem IsIntersectingSet.mono {V : Type*} {F₁ F₂ : Set (Equiv.Perm V)}
    (hF : IsIntersectingSet F₂) (hsub : F₁ ⊆ F₂) : IsIntersectingSet F₁ :=
  fun g hg h hh ↦ hF g (hsub hg) h (hsub hh)

/-- The empty set of permutations is intersecting. -/
theorem isIntersectingSet_empty {V : Type*} : IsIntersectingSet (∅ : Set (Equiv.Perm V)) :=
  fun _ hg ↦ False.elim hg

/-- On a nonempty type `V`, every singleton set of permutations is intersecting. -/
theorem isIntersectingSet_singleton {V : Type*} [Nonempty V] (g : Equiv.Perm V) :
    IsIntersectingSet ({g} : Set (Equiv.Perm V)) := fun x hx y hy ↦ by
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact intersecting_self g

/-- Left translation by `g : Equiv.Perm V` preserves intersecting sets. -/
theorem IsIntersectingSet.smul_set {V : Type*} {F : Set (Equiv.Perm V)}
    (hF : IsIntersectingSet F) (g : Equiv.Perm V) : IsIntersectingSet (g • F) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (intersecting_mul_left g x y).mpr (hF x hx y hy)

/-- Left translation invariance equivalence for `PaperLib.Equiv.Perm.IsIntersectingSet`. -/
theorem isIntersectingSet_smul_set_iff {V : Type*} (g : Equiv.Perm V) (F : Set (Equiv.Perm V)) :
    IsIntersectingSet (g • F) ↔ IsIntersectingSet F :=
  ⟨fun h ↦ by simpa [inv_smul_smul] using h.smul_set g⁻¹, fun h ↦ h.smul_set g⟩

/-- Image under `e.permCongr` preserves intersecting sets. -/
theorem IsIntersectingSet.image_permCongr {V W : Type*} {F : Set (Equiv.Perm V)}
    (hF : IsIntersectingSet F) (e : V ≃ W) : IsIntersectingSet (e.permCongr '' F) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (intersecting_permCongr e x y).mpr (hF x hx y hy)

/-- Equivalence of `PaperLib.Equiv.Perm.IsIntersectingSet` across `e.permCongr`. -/
theorem isIntersectingSet_image_permCongr_iff {V W : Type*} (e : V ≃ W) (F : Set (Equiv.Perm V)) :
    IsIntersectingSet (e.permCongr '' F) ↔ IsIntersectingSet F :=
  ⟨fun h x hx y hy ↦ (intersecting_permCongr e x y).mp
    (h (e.permCongr x) ⟨x, hx, rfl⟩ (e.permCongr y) ⟨y, hy, rfl⟩), fun h ↦ h.image_permCongr e⟩

/-- For `g ∈ G`, the left coset `g • G_v` inside `Equiv.Perm V` equals `{x ∈ G | x v = g v}`. -/
theorem smul_stabilizer_eq_sep {V : Type*} {G : Subgroup (Equiv.Perm V)} {g : Equiv.Perm V}
    (hg : g ∈ G) (v : V) :
    g • (((MulAction.stabilizer G v).map G.subtype : Subgroup (Equiv.Perm V)) :
      Set (Equiv.Perm V)) = {x ∈ (G : Set (Equiv.Perm V)) | x v = g v} := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Subgroup.mem_map.mp hy with ⟨⟨s, hs⟩, hsv, rfl⟩
    have hsv' : s v = v := hsv
    exact ⟨G.mul_mem hg hs, by simp [hsv']⟩
  · rintro ⟨hxG, hxv⟩
    refine ⟨g⁻¹ * x, Subgroup.mem_map.mpr ⟨⟨g⁻¹ * x, G.mul_mem (G.inv_mem hg) hxG⟩, ?_, rfl⟩,
      by simp⟩
    change (g⁻¹ * x) v = v
    simp [hxv]

/-- Every point-evaluation fiber `{x ∈ G | x v = g v}` is an intersecting set. -/
theorem isIntersectingSet_sep_apply_eq {V : Type*} (G : Subgroup (Equiv.Perm V))
    (g : Equiv.Perm V) (v : V) :
    IsIntersectingSet {x ∈ (G : Set (Equiv.Perm V)) | x v = g v} :=
  fun _ hx _ hy ↦ ⟨v, hx.2.trans hy.2.symm⟩

/-- Every left coset of a point stabilizer `G_v` is an intersecting set. -/
theorem isIntersectingSet_smul_stabilizer {V : Type*} (G : Subgroup (Equiv.Perm V))
    (g : Equiv.Perm V) (v : V) :
    IsIntersectingSet
      (g • (((MulAction.stabilizer G v).map G.subtype : Subgroup (Equiv.Perm V)) :
        Set (Equiv.Perm V))) := by
  refine IsIntersectingSet.smul_set (fun x hx y hy ↦ ?_) g
  rcases Subgroup.mem_map.mp hx with ⟨⟨sx, _⟩, hsx, rfl⟩
  rcases Subgroup.mem_map.mp hy with ⟨⟨sy, _⟩, hsy, rfl⟩
  exact ⟨v, (hsx : sx v = v).trans (hsy : sy v = v).symm⟩

/-- Every left coset of the point stabilizer `G_v` has `Set.ncard` equal to `Nat.card G_v`. -/
theorem ncard_smul_stabilizer {V : Type*} (G : Subgroup (Equiv.Perm V))
    (g : Equiv.Perm V) (v : V) :
    (g • (((MulAction.stabilizer G v).map G.subtype : Subgroup (Equiv.Perm V)) :
      Set (Equiv.Perm V))).ncard = Nat.card (MulAction.stabilizer G v) := by
  rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective g), ncard_coe_subgroup]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective (MulAction.stabilizer G v) G.subtype G.subtype_injective).symm

/-- For `g ∈ G`, `{x ∈ G | x v = g v}` has `Set.ncard` equal to `Nat.card (stabilizer G v)`. -/
theorem ncard_sep_apply_eq {V : Type*} {G : Subgroup (Equiv.Perm V)} {g : Equiv.Perm V}
    (hg : g ∈ G) (v : V) :
    {x ∈ (G : Set (Equiv.Perm V)) | x v = g v}.ncard = Nat.card (MulAction.stabilizer G v) := by
  rw [← smul_stabilizer_eq_sep hg v, ncard_smul_stabilizer]

/-- If every element of a subgroup `K ≤ Equiv.Perm V` fixes at least one point of `V`, then `K`
is an intersecting set of permutations. -/
theorem isIntersectingSet_coe_of_forall_exists_apply_eq {V : Type*}
    {K : Subgroup (Equiv.Perm V)} (hK : ∀ k ∈ K, ∃ v : V, k v = v) :
    IsIntersectingSet (K : Set (Equiv.Perm V)) := fun x hx y hy ↦ by
  obtain ⟨v, hv⟩ := hK (x⁻¹ * y) (K.mul_mem (K.inv_mem hx) hy)
  exact ⟨v, (by simpa using congrArg x hv : y v = x v).symm⟩

end Intersecting

/-! ### Derangement graph and independent-set bridge -/

section DerangementGraph

private lemma inv_mem_derangements {V : Type*} {f : Equiv.Perm V} (hf : f ∈ derangements V) :
    f⁻¹ ∈ derangements V := fun v hfv ↦ hf v (by simpa using congrArg f hfv.symm)

/-- The *derangement graph* of `G : Subgroup (Equiv.Perm V)`, with vertex set `G` and edges
between distinct elements `x ≠ y` satisfying `x * y⁻¹ ∈ derangements V`. -/
@[expose] def derangementGraph {V : Type*} (G : Subgroup (Equiv.Perm V)) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x : Equiv.Perm V) * (y : Equiv.Perm V)⁻¹ ∈ derangements V
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [mul_inv_rev] using inv_mem_derangements h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unconditional adjacency characterization of `PaperLib.Equiv.Perm.derangementGraph`. -/
theorem derangementGraph_adj_iff {V : Type*} {G : Subgroup (Equiv.Perm V)} {x y : G} :
    (derangementGraph G).Adj x y ↔
      x ≠ y ∧ (x : Equiv.Perm V) * (y : Equiv.Perm V)⁻¹ ∈ derangements V := Iff.rfl

/-- On a nonempty type `V`, `x` and `y` are adjacent in `derangementGraph G` iff `x * y⁻¹` is a
derangement on `V`. -/
@[simp, grind =]
lemma derangementGraph_adj {V : Type*} [Nonempty V] {G : Subgroup (Equiv.Perm V)} {x y : G} :
    (derangementGraph G).Adj x y ↔
      (x : Equiv.Perm V) * (y : Equiv.Perm V)⁻¹ ∈ derangements V := by
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; obtain ⟨v⟩ := ‹Nonempty V›; exact h v (by simp)

/-- On a nonempty type `V`, independent sets of `derangementGraph G` correspond to intersecting
subsets of `G`. -/
theorem isIndepSet_derangementGraph_iff {V : Type*} [Nonempty V] {G : Subgroup (Equiv.Perm V)}
    {S : Set G} :
    (derangementGraph G).IsIndepSet S ↔ IsIntersectingSet (Subtype.val '' S) := by
  rw [SimpleGraph.isIndepSet_iff, isIntersectingSet_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    by_cases hxy : x = y
    · subst hxy; exact intersecting_self (x : Equiv.Perm V)
    · have hnadj : ¬ (derangementGraph G).Adj x y := h hx hy hxy
      rw [derangementGraph_adj] at hnadj
      exact intersecting_iff_mul_inv_notMem_derangements.mpr hnadj
  · intro h x hx y hy _
    rw [derangementGraph_adj]
    exact intersecting_iff_mul_inv_notMem_derangements.mp
      (h (x : Equiv.Perm V) ⟨x, hx, rfl⟩ (y : Equiv.Perm V) ⟨y, hy, rfl⟩)

end DerangementGraph

/-! ### Intersection density invariants, conjugacy invariance, and degree spectra -/

section Invariants

/-- Maximum cardinality `max_{v ∈ V} |G_v|` of a point stabilizer of `G` on `V`. -/
@[expose] noncomputable def maxStabilizerCard {V : Type*} (G : Subgroup (Equiv.Perm V)) : ℕ :=
  sSup ((fun v : V ↦ Nat.card (MulAction.stabilizer G v)) '' Set.univ)

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.maxStabilizerCard`. -/
theorem maxStabilizerCard_def {V : Type*} (G : Subgroup (Equiv.Perm V)) :
    maxStabilizerCard G =
      sSup ((fun v : V ↦ Nat.card (MulAction.stabilizer G v)) '' Set.univ) := rfl

/-- Every point stabilizer of `G` on a finite type `V` has size at most `maxStabilizerCard G`. -/
theorem le_maxStabilizerCard {V : Type*} [Finite V] (G : Subgroup (Equiv.Perm V)) (v : V) :
    Nat.card (MulAction.stabilizer G v) ≤ maxStabilizerCard G :=
  le_csSup (Set.toFinite _).bddAbove ⟨v, Set.mem_univ v, rfl⟩

/-- On a finite nonempty type `V`, some point stabilizer attains `maxStabilizerCard G`. -/
theorem exists_natCard_stabilizer_eq_maxStabilizerCard {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) :
    ∃ v : V, Nat.card (MulAction.stabilizer G v) = maxStabilizerCard G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rcases Nat.sSup_mem
    (s := (fun v : V ↦ Nat.card (MulAction.stabilizer G v)) '' Set.univ)
    ⟨_, ⟨v₀, Set.mem_univ v₀, rfl⟩⟩ (Set.toFinite _).bddAbove with ⟨v, -, hv⟩
  exact ⟨v, hv⟩

/-- On a finite nonempty type `V`, `0 < maxStabilizerCard G`. -/
theorem maxStabilizerCard_pos {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) : 0 < maxStabilizerCard G :=
  let ⟨v⟩ := ‹Nonempty V›; Nat.card_pos.trans_le (le_maxStabilizerCard G v)

private lemma natCard_stabilizer_mul_natCard_eq {V : Type*} (G : Subgroup (Equiv.Perm V))
    [MulAction.IsPretransitive G V] (v : V) :
    Nat.card (MulAction.stabilizer G v) * Nat.card V = Nat.card G := by
  rw [← MulAction.index_stabilizer_of_transitive G v, Subgroup.card_mul_index]

/-- For transitive `G` on finite nonempty `V`, `maxStabilizerCard G * Nat.card V = Nat.card G`. -/
theorem maxStabilizerCard_mul_natCard_eq {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) [MulAction.IsPretransitive G V] :
    maxStabilizerCard G * Nat.card V = Nat.card G := by
  obtain ⟨v, hv⟩ := exists_natCard_stabilizer_eq_maxStabilizerCard G
  rw [← hv, natCard_stabilizer_mul_natCard_eq]

/-- For transitive `G` on finite nonempty `V`, `maxStabilizerCard G = Nat.card G / Nat.card V`. -/
theorem maxStabilizerCard_eq_div {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) [MulAction.IsPretransitive G V] :
    maxStabilizerCard G = Nat.card G / Nat.card V := by
  rw [← maxStabilizerCard_mul_natCard_eq G, Nat.mul_div_cancel _ Nat.card_pos]

/-- Maximum cardinality of an intersecting subset `F ⊆ G`. -/
@[expose] noncomputable def maxIntersectingCard {V : Type*} (G : Subgroup (Equiv.Perm V)) : ℕ :=
  sSup (Set.ncard '' {F : Set (Equiv.Perm V) | F ⊆ G ∧ IsIntersectingSet F})

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.maxIntersectingCard`. -/
theorem maxIntersectingCard_def {V : Type*} (G : Subgroup (Equiv.Perm V)) :
    maxIntersectingCard G =
      sSup (Set.ncard '' {F : Set (Equiv.Perm V) | F ⊆ G ∧ IsIntersectingSet F}) := rfl

private lemma bddAbove_intersecting_ncard {V : Type*} [Finite V] (G : Subgroup (Equiv.Perm V)) :
    BddAbove (Set.ncard '' {F : Set (Equiv.Perm V) | F ⊆ G ∧ IsIntersectingSet F}) := by
  refine ⟨Nat.card G, ?_⟩
  rintro _ ⟨F, ⟨hFG, -⟩, rfl⟩
  exact (Set.ncard_le_ncard hFG (Set.toFinite _)).trans_eq (ncard_coe_subgroup G)

private lemma nonempty_intersecting_ncard {V : Type*} (G : Subgroup (Equiv.Perm V)) :
    (Set.ncard '' {F : Set (Equiv.Perm V) | F ⊆ G ∧ IsIntersectingSet F}).Nonempty :=
  ⟨0, ∅, ⟨Set.empty_subset _, isIntersectingSet_empty⟩, Set.ncard_empty (Equiv.Perm V)⟩

/-- Every intersecting subset `F ⊆ G` on finite `V` satisfies `F.ncard ≤ maxIntersectingCard G`. -/
theorem ncard_le_maxIntersectingCard {V : Type*} [Finite V] {G : Subgroup (Equiv.Perm V)}
    {F : Set (Equiv.Perm V)} (hFG : F ⊆ G) (hF : IsIntersectingSet F) :
    F.ncard ≤ maxIntersectingCard G :=
  le_csSup (bddAbove_intersecting_ncard G) ⟨F, ⟨hFG, hF⟩, rfl⟩

/-- On a finite type `V`, some intersecting subset `F ⊆ G` attains `maxIntersectingCard G`. -/
theorem exists_isIntersectingSet_ncard_eq_maxIntersectingCard {V : Type*} [Finite V]
    (G : Subgroup (Equiv.Perm V)) :
    ∃ F : Set (Equiv.Perm V), F ⊆ G ∧ IsIntersectingSet F ∧ F.ncard = maxIntersectingCard G := by
  rcases Nat.sSup_mem (nonempty_intersecting_ncard G) (bddAbove_intersecting_ncard G) with
    ⟨F, ⟨hFG, hF⟩, hcard⟩
  exact ⟨F, hFG, hF, hcard⟩

/-- On a finite type `V`, `maxIntersectingCard G ≤ Nat.card G`. -/
theorem maxIntersectingCard_le_natCard {V : Type*} [Finite V] (G : Subgroup (Equiv.Perm V)) :
    maxIntersectingCard G ≤ Nat.card G := by
  obtain ⟨F, hFG, -, hcard⟩ := exists_isIntersectingSet_ncard_eq_maxIntersectingCard G
  exact hcard ▸ (Set.ncard_le_ncard hFG (Set.toFinite _)).trans_eq (ncard_coe_subgroup G)

/-- On a finite nonempty type `V`, `maxStabilizerCard G ≤ maxIntersectingCard G`. -/
theorem maxStabilizerCard_le_maxIntersectingCard {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) : maxStabilizerCard G ≤ maxIntersectingCard G := by
  obtain ⟨v, hv⟩ := exists_natCard_stabilizer_eq_maxStabilizerCard G
  rw [← hv, ← ncard_sep_apply_eq G.one_mem v]
  exact ncard_le_maxIntersectingCard (fun _ hx ↦ hx.1) (isIntersectingSet_sep_apply_eq G 1 v)

/-- Set intersection density `|F| / maxStabilizerCard G` in `ℚ`. -/
@[expose] noncomputable def setIntersectionDensity {V : Type*} (G : Subgroup (Equiv.Perm V))
    (F : Set (Equiv.Perm V)) : ℚ := (F.ncard : ℚ) / (maxStabilizerCard G : ℚ)

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.setIntersectionDensity`. -/
theorem setIntersectionDensity_def {V : Type*} (G : Subgroup (Equiv.Perm V))
    (F : Set (Equiv.Perm V)) :
    setIntersectionDensity G F = (F.ncard : ℚ) / (maxStabilizerCard G : ℚ) := rfl

/-- Intersection density `maxIntersectingCard G / maxStabilizerCard G` of `G` in `ℚ`. -/
@[expose] noncomputable def intersectionDensity {V : Type*} (G : Subgroup (Equiv.Perm V)) : ℚ :=
  (maxIntersectingCard G : ℚ) / (maxStabilizerCard G : ℚ)

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.intersectionDensity`. -/
theorem intersectionDensity_def {V : Type*} (G : Subgroup (Equiv.Perm V)) :
    intersectionDensity G = (maxIntersectingCard G : ℚ) / (maxStabilizerCard G : ℚ) := rfl

/-- Every intersecting subset `F ⊆ G` on finite `V` has `setIntersectionDensity G F ≤
intersectionDensity G`. -/
theorem setIntersectionDensity_le_intersectionDensity {V : Type*} [Finite V]
    {G : Subgroup (Equiv.Perm V)} {F : Set (Equiv.Perm V)} (hFG : F ⊆ G)
    (hF : IsIntersectingSet F) : setIntersectionDensity G F ≤ intersectionDensity G :=
  div_le_div_of_nonneg_right (by exact_mod_cast ncard_le_maxIntersectingCard hFG hF)
    (Nat.cast_nonneg _)

/-- On a finite type `V`, `intersectionDensity G` is the greatest element of
`setIntersectionDensity G '' {F | F ⊆ G ∧ IsIntersectingSet F}`. -/
theorem isGreatest_intersectionDensity {V : Type*} [Finite V] (G : Subgroup (Equiv.Perm V)) :
    IsGreatest (setIntersectionDensity G '' {F : Set (Equiv.Perm V) | F ⊆ G ∧ IsIntersectingSet F})
      (intersectionDensity G) := by
  obtain ⟨F, hFG, hF, hcard⟩ := exists_isIntersectingSet_ncard_eq_maxIntersectingCard G
  exact ⟨⟨F, ⟨hFG, hF⟩, by rw [setIntersectionDensity_def, intersectionDensity_def, hcard]⟩,
    fun _ ⟨F', ⟨hF'G, hF'⟩, hEq⟩ ↦ hEq ▸ setIntersectionDensity_le_intersectionDensity hF'G hF'⟩

/-- On a finite nonempty type `V`, `1 ≤ intersectionDensity G`. -/
theorem one_le_intersectionDensity {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) : 1 ≤ intersectionDensity G := by
  rw [intersectionDensity_def, one_le_div₀ (by exact_mod_cast maxStabilizerCard_pos G)]
  exact_mod_cast maxStabilizerCard_le_maxIntersectingCard G

/-- For transitive `G` on finite nonempty `V`,
`intersectionDensity G = (maxIntersectingCard G * Nat.card V) / Nat.card G`. -/
theorem intersectionDensity_eq_mul_div {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) [MulAction.IsPretransitive G V] :
    intersectionDensity G = (maxIntersectingCard G * Nat.card V : ℚ) / (Nat.card G : ℚ) := by
  have hV : (Nat.card V : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [intersectionDensity_def, ← maxStabilizerCard_mul_natCard_eq G, Nat.cast_mul,
    mul_div_mul_right _ _ hV]

/-- For transitive `G` on finite nonempty `V`, `intersectionDensity G = 1` if and only if
`maxIntersectingCard G = Nat.card G / Nat.card V`. -/
theorem intersectionDensity_eq_one_iff {V : Type*} [Finite V] [Nonempty V]
    (G : Subgroup (Equiv.Perm V)) [MulAction.IsPretransitive G V] :
    intersectionDensity G = 1 ↔ maxIntersectingCard G = Nat.card G / Nat.card V := by
  have hpos : (0 : ℚ) < maxStabilizerCard G := by exact_mod_cast maxStabilizerCard_pos G
  rw [intersectionDensity_def, div_eq_one_iff_eq hpos.ne', Nat.cast_inj, maxStabilizerCard_eq_div G]

private lemma natCard_stabilizer_map_permCongrHom {V W : Type*} (e : V ≃ W)
    (G : Subgroup (Equiv.Perm V)) (v : V) :
    Nat.card (MulAction.stabilizer (G.map (e.permCongrHom : Equiv.Perm V →* Equiv.Perm W)) (e v)) =
      Nat.card (MulAction.stabilizer G v) := by
  symm
  let φ := Subgroup.equivMapOfInjective G (e.permCongrHom : Equiv.Perm V →* Equiv.Perm W)
    e.permCongrHom.injective
  refine Nat.card_congr (φ.toEquiv.subtypeEquiv fun x ↦ ?_)
  change x.val v = v ↔ (e.permCongr x.val) (e v) = e v
  simp [Equiv.permCongr_apply, e.injective.eq_iff]

/-- Conjugating `G` along `e : V ≃ W` preserves `maxStabilizerCard`. -/
@[simp]
lemma maxStabilizerCard_map_permCongrHom {V W : Type*} (e : V ≃ W) (G : Subgroup (Equiv.Perm V)) :
    maxStabilizerCard (G.map (e.permCongrHom : Equiv.Perm V →* Equiv.Perm W)) =
      maxStabilizerCard G := by
  rw [maxStabilizerCard_def, maxStabilizerCard_def]; congr 1; ext n; constructor
  · rintro ⟨w, -, rfl⟩
    have hw := natCard_stabilizer_map_permCongrHom e G (e.symm w)
    rw [e.apply_symm_apply] at hw
    exact ⟨e.symm w, Set.mem_univ _, hw.symm⟩
  · rintro ⟨v, -, rfl⟩
    exact ⟨e v, Set.mem_univ _, natCard_stabilizer_map_permCongrHom e G v⟩

/-- Conjugating `G` along `e : V ≃ W` preserves `maxIntersectingCard`. -/
@[simp]
lemma maxIntersectingCard_map_permCongrHom {V W : Type*} (e : V ≃ W)
    (G : Subgroup (Equiv.Perm V)) :
    maxIntersectingCard (G.map (e.permCongrHom : Equiv.Perm V →* Equiv.Perm W)) =
      maxIntersectingCard G := by
  rw [maxIntersectingCard_def, maxIntersectingCard_def]; congr 1; ext n; constructor
  · rintro ⟨F', ⟨hF'G, hF'⟩, rfl⟩
    refine ⟨e.symm.permCongr '' F', ⟨?_, hF'.image_permCongr e.symm⟩,
      Set.ncard_image_of_injective F' e.symm.permCongr.injective⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases Subgroup.mem_map.mp (hF'G hx) with ⟨g, hgG, rfl⟩
    have hsymm : e.symm.permCongr ((e.permCongrHom : Equiv.Perm V →* Equiv.Perm W) g) = g := by
      ext u; simp [Equiv.permCongr_apply]
    rwa [hsymm]
  · rintro ⟨F, ⟨hFG, hF⟩, rfl⟩
    refine ⟨e.permCongr '' F, ⟨?_, hF.image_permCongr e⟩,
      Set.ncard_image_of_injective F e.permCongr.injective⟩
    rintro _ ⟨x, hx, rfl⟩; exact Subgroup.mem_map.mpr ⟨x, hFG hx, rfl⟩

/-- Conjugating `G` along `e : V ≃ W` preserves `intersectionDensity`. -/
@[simp]
lemma intersectionDensity_map_permCongrHom {V W : Type*} (e : V ≃ W)
    (G : Subgroup (Equiv.Perm V)) :
    intersectionDensity (G.map (e.permCongrHom : Equiv.Perm V →* Equiv.Perm W)) =
      intersectionDensity G := by
  rw [intersectionDensity_def, intersectionDensity_def, maxIntersectingCard_map_permCongrHom,
    maxStabilizerCard_map_permCongrHom]

/-- Spectrum `ℐ_n ⊆ ℚ` of intersection densities of transitive subgroups of `Perm (Fin n)`. -/
@[expose] def transitiveIntersectionDensities (n : ℕ) : Set ℚ :=
  {q : ℚ | ∃ G : Subgroup (Equiv.Perm (Fin n)),
    MulAction.IsPretransitive G (Fin n) ∧ intersectionDensity G = q}

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.transitiveIntersectionDensities`. -/
theorem transitiveIntersectionDensities_def (n : ℕ) :
    transitiveIntersectionDensities n = {q : ℚ | ∃ G : Subgroup (Equiv.Perm (Fin n)),
      MulAction.IsPretransitive G (Fin n) ∧ intersectionDensity G = q} := rfl

@[grind =]
lemma mem_transitiveIntersectionDensities {n : ℕ} {q : ℚ} :
    q ∈ transitiveIntersectionDensities n ↔
      ∃ G : Subgroup (Equiv.Perm (Fin n)),
        MulAction.IsPretransitive G (Fin n) ∧ intersectionDensity G = q := Iff.rfl

/-- For every `n : ℕ`, `transitiveIntersectionDensities n` is finite. -/
theorem finite_transitiveIntersectionDensities (n : ℕ) :
    (transitiveIntersectionDensities n).Finite := by
  have : Finite (Subgroup (Equiv.Perm (Fin n))) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  refine (Set.finite_univ.image
    (fun G : Subgroup (Equiv.Perm (Fin n)) ↦ intersectionDensity G)).subset ?_
  rintro _ ⟨G, -, rfl⟩; exact ⟨G, Set.mem_univ G, rfl⟩

/-- For every `n : ℕ`, `transitiveIntersectionDensities n` is nonempty (witnessed by `⊤`). -/
theorem nonempty_transitiveIntersectionDensities (n : ℕ) :
    (transitiveIntersectionDensities n).Nonempty := by
  classical
  exact ⟨intersectionDensity (⊤ : Subgroup (Equiv.Perm (Fin n))), ⊤,
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩, rfl⟩

/-- Maximum transitive intersection density `I(n) = max ℐ_n` in `ℚ`. -/
@[expose] noncomputable def maxIntersectionDensity (n : ℕ) : ℚ :=
  (finite_transitiveIntersectionDensities n).toFinset.max'
    ((finite_transitiveIntersectionDensities n).toFinset_nonempty.mpr
      (nonempty_transitiveIntersectionDensities n))

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.maxIntersectionDensity`. -/
theorem maxIntersectionDensity_def (n : ℕ) :
    maxIntersectionDensity n = (finite_transitiveIntersectionDensities n).toFinset.max'
      ((finite_transitiveIntersectionDensities n).toFinset_nonempty.mpr
        (nonempty_transitiveIntersectionDensities n)) := rfl

/-- `maxIntersectionDensity n` is the greatest element of `transitiveIntersectionDensities n`. -/
theorem isGreatest_maxIntersectionDensity (n : ℕ) :
    IsGreatest (transitiveIntersectionDensities n) (maxIntersectionDensity n) :=
  ⟨(finite_transitiveIntersectionDensities n).mem_toFinset.mp (Finset.max'_mem _ _),
    fun q hq ↦ Finset.le_max' _ q ((finite_transitiveIntersectionDensities n).mem_toFinset.mpr hq)⟩

/-- For every `n : ℕ`, `maxIntersectionDensity n ∈ transitiveIntersectionDensities n`. -/
theorem maxIntersectionDensity_mem_transitiveIntersectionDensities (n : ℕ) :
    maxIntersectionDensity n ∈ transitiveIntersectionDensities n :=
  (isGreatest_maxIntersectionDensity n).1

/-- Every element of `transitiveIntersectionDensities n` is bounded by `maxIntersectionDensity n`.
-/
theorem le_maxIntersectionDensity {n : ℕ} {q : ℚ} (hq : q ∈ transitiveIntersectionDensities n) :
    q ≤ maxIntersectionDensity n := (isGreatest_maxIntersectionDensity n).2 hq

/-- Upper-bound characterization of `maxIntersectionDensity n`. -/
theorem maxIntersectionDensity_le_iff {n : ℕ} {b : ℚ} :
    maxIntersectionDensity n ≤ b ↔ ∀ q ∈ transitiveIntersectionDensities n, q ≤ b :=
  ⟨fun hb _ hq ↦ (le_maxIntersectionDensity hq).trans hb,
    fun h ↦ h _ (maxIntersectionDensity_mem_transitiveIntersectionDensities n)⟩

/-- Every transitive subgroup `G` on finite `V` realizes a density in
`transitiveIntersectionDensities (Nat.card V)`. -/
theorem intersectionDensity_mem_transitiveIntersectionDensities {V : Type*} [Finite V]
    (G : Subgroup (Equiv.Perm V)) [MulAction.IsPretransitive G V] :
    intersectionDensity G ∈ transitiveIntersectionDensities (Nat.card V) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFinOfCardEq rfl
  exact ⟨G.map (e.permCongrHom : Equiv.Perm V →* Equiv.Perm (Fin (Nat.card V))),
    (Equiv.isPretransitive_map_permCongrHom_iff e G).mpr inferInstance,
    intersectionDensity_map_permCongrHom e G⟩

/-- Every transitive subgroup `G` on finite `V` satisfies
`intersectionDensity G ≤ maxIntersectionDensity (Nat.card V)`. -/
theorem intersectionDensity_le_maxIntersectionDensity {V : Type*} [Finite V]
    (G : Subgroup (Equiv.Perm V)) [MulAction.IsPretransitive G V] :
    intersectionDensity G ≤ maxIntersectionDensity (Nat.card V) :=
  le_maxIntersectionDensity (intersectionDensity_mem_transitiveIntersectionDensities G)

end Invariants

/-! ### Subgroup monotonicity, semiregular subgroups, prime degree, and block quotients -/

section StructuralBounds

/-- Lower bound on `intersectionDensity G` from a subgroup `K ≤ G` every element of which fixes at
least one point of `V`. -/
theorem div_maxStabilizerCard_le_intersectionDensity {V : Type*} [Finite V]
    {G K : Subgroup (Equiv.Perm V)} (hKG : K ≤ G) (hK : ∀ k ∈ K, ∃ v : V, k v = v) :
    (Nat.card K : ℚ) / (maxStabilizerCard G : ℚ) ≤ intersectionDensity G := by
  rw [← ncard_coe_subgroup K, ← setIntersectionDensity_def]
  exact setIntersectionDensity_le_intersectionDensity hKG
    (isIntersectingSet_coe_of_forall_exists_apply_eq hK)

private lemma double_count_cosets {Γ : Type*} [Group Γ] [Finite Γ] {S G : Subgroup Γ}
    (hSG : S ≤ G) {F : Set Γ} (hFG : F ⊆ G) {M : ℕ}
    (hM : ∀ g ∈ G, (F ∩ (g • (S : Set Γ))).ncard ≤ M) :
    F.ncard * Nat.card S ≤ Nat.card G * M := by
  classical
  have hGfin : (G : Set Γ).Finite := Set.toFinite _
  have hFfin : F.Finite := Set.toFinite _
  let GF := hGfin.toFinset
  let FF := hFfin.toFinset
  have hsum_x : ∑ x ∈ FF, (GF.filter fun g ↦ g⁻¹ * x ∈ S).card = F.ncard * Nat.card S := by
    have hcard_x : ∀ x ∈ FF, (GF.filter fun g ↦ g⁻¹ * x ∈ S).card = Nat.card S := fun x hx ↦ by
      have hxG : x ∈ G := hFG (hFfin.mem_toFinset.mp hx)
      have heq : ((GF.filter fun g ↦ g⁻¹ * x ∈ S) : Set Γ) = x • (S : Set Γ) := by
        ext g
        simp only [GF, Finset.mem_filter, hGfin.mem_toFinset, SetLike.mem_coe]
        exact ⟨fun ⟨_, hgS⟩ ↦ ⟨x⁻¹ * g, by simpa using S.inv_mem hgS, by simp⟩,
          fun ⟨s, hsS, hxs⟩ ↦ ⟨hxs ▸ G.mul_mem hxG (hSG hsS), hxs ▸ by simpa using hsS⟩⟩
      rw [← Set.ncard_coe_finset, heq, ← Set.image_smul,
        Set.ncard_image_of_injective _ (MulAction.injective x), ncard_coe_subgroup]
    rw [Finset.sum_congr rfl hcard_x, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_coe_finset, hFfin.coe_toFinset]
  have hsum_g : ∑ g ∈ GF, (FF.filter fun x ↦ g⁻¹ * x ∈ S).card ≤ Nat.card G * M := by
    have hle_g : ∀ g ∈ GF, (FF.filter fun x ↦ g⁻¹ * x ∈ S).card ≤ M := fun g hg ↦ by
      have heq : ((FF.filter fun x ↦ g⁻¹ * x ∈ S) : Set Γ) = F ∩ (g • (S : Set Γ)) := by
        ext x
        simp only [FF, Finset.mem_coe, Finset.mem_filter, hFfin.mem_toFinset, Set.mem_inter_iff]
        exact ⟨fun ⟨hxF, hxS⟩ ↦ ⟨hxF, g⁻¹ * x, hxS, by simp⟩,
          fun ⟨hxF, s, hsS, hgs⟩ ↦ ⟨hxF, hgs ▸ by simpa using hsS⟩⟩
      rw [← Set.ncard_coe_finset, heq]
      exact hM g (hGfin.mem_toFinset.mp hg)
    calc
      ∑ g ∈ GF, (FF.filter fun x ↦ g⁻¹ * x ∈ S).card ≤ ∑ _g ∈ GF, M := Finset.sum_le_sum hle_g
      _ = Nat.card G * M := by
        rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hGfin.coe_toFinset,
          ncard_coe_subgroup]
  have hswap : ∑ x ∈ FF, (GF.filter fun g ↦ g⁻¹ * x ∈ S).card =
      ∑ g ∈ GF, (FF.filter fun x ↦ g⁻¹ * x ∈ S).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  omega

/-- For any finite `V` and subgroups `H ≤ G ≤ Perm V`,
`maxIntersectingCard G * Nat.card H ≤ Nat.card G * maxIntersectingCard H`. -/
theorem maxIntersectingCard_mul_natCard_le {V : Type*} [Finite V]
    {H G : Subgroup (Equiv.Perm V)} (hHG : H ≤ G) :
    maxIntersectingCard G * Nat.card H ≤ Nat.card G * maxIntersectingCard H := by
  obtain ⟨F, hFG, hF, hcard⟩ := exists_isIntersectingSet_ncard_eq_maxIntersectingCard G
  rw [← hcard]
  refine double_count_cosets hHG hFG fun g _ ↦ ?_
  have htrans : (F ∩ (g • (H : Set (Equiv.Perm V)))).ncard =
      ((g⁻¹ • F) ∩ (H : Set (Equiv.Perm V))).ncard := by
    rw [← Set.ncard_image_of_injective (F ∩ (g • (H : Set (Equiv.Perm V))))
      (MulAction.injective g⁻¹), Set.image_smul]
    congr 1; ext x; constructor
    · rintro ⟨y, ⟨hyF, z, hzH, hyz⟩, hyx⟩
      rw [← hyx]; exact ⟨⟨y, hyF, rfl⟩, by rw [← hyz]; simpa using hzH⟩
    · rintro ⟨⟨y, hyF, hyx⟩, hxH⟩
      rw [← hyx] at hxH ⊢; exact ⟨y, ⟨hyF, g⁻¹ * y, hxH, by simp⟩, rfl⟩
  rw [htrans]
  exact ncard_le_maxIntersectingCard Set.inter_subset_right
    ((hF.smul_set g⁻¹).mono Set.inter_subset_left)

/-- **Transitive subgroup monotonicity**: if `H ≤ G` and `H` acts pretransitively on a finite
nonempty type `V`, then `intersectionDensity G ≤ intersectionDensity H`. -/
theorem intersectionDensity_le_of_le {V : Type*} [Finite V] [Nonempty V]
    {H G : Subgroup (Equiv.Perm V)} (hHG : H ≤ G) [MulAction.IsPretransitive H V] :
    intersectionDensity G ≤ intersectionDensity H := by
  have : MulAction.IsPretransitive G V := MulAction.IsPretransitive.of_le hHG
  have hle := maxIntersectingCard_mul_natCard_le hHG
  rw [← maxStabilizerCard_mul_natCard_eq G, ← maxStabilizerCard_mul_natCard_eq H] at hle
  have hmul : (maxIntersectingCard G * maxStabilizerCard H) * Nat.card V ≤
      (maxIntersectingCard H * maxStabilizerCard G) * Nat.card V := by
    calc (maxIntersectingCard G * maxStabilizerCard H) * Nat.card V
        = maxIntersectingCard G * (maxStabilizerCard H * Nat.card V) := by ring
      _ ≤ maxStabilizerCard G * Nat.card V * maxIntersectingCard H := hle
      _ = (maxIntersectingCard H * maxStabilizerCard G) * Nat.card V := by ring
  rw [intersectionDensity_def, intersectionDensity_def,
    div_le_div_iff₀ (by exact_mod_cast maxStabilizerCard_pos G)
      (by exact_mod_cast maxStabilizerCard_pos H)]
  exact_mod_cast Nat.le_of_mul_le_mul_right hmul Nat.card_pos

/-- `S ≤ Equiv.Perm V` acts semiregularly (`IsCancelSMul S V`) if and only if every non-identity
element of `S` is a derangement on `V`. -/
theorem isCancelSMul_iff_forall_ne_one_mem_derangements {V : Type*}
    {S : Subgroup (Equiv.Perm V)} :
    IsCancelSMul S V ↔ ∀ s ∈ S, s ≠ 1 → s ∈ derangements V := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  simp only [derangements, Set.mem_ofPred_eq]
  constructor
  · intro h s hs hne v hv
    exact hne (congrArg Subtype.val (h ⟨s, hs⟩ v hv))
  · rintro h ⟨s, hs⟩ v hv
    apply Subtype.ext
    by_contra hne
    exact h s hs hne v hv

/-- Every left coset `g • S` of a semiregular subgroup `S` (`IsCancelSMul S V`) meets any
intersecting set `F` in at most one element. -/
theorem ncard_inter_smul_le_one_of_isCancelSMul {V : Type*} {S : Subgroup (Equiv.Perm V)}
    {F : Set (Equiv.Perm V)} [IsCancelSMul S V] (hF : IsIntersectingSet F)
    (g : Equiv.Perm V) : (F ∩ (g • (S : Set (Equiv.Perm V)))).ncard ≤ 1 := by
  have hsub : (F ∩ (g • (S : Set (Equiv.Perm V)))).Subsingleton := by
    rintro x₁ ⟨hx₁F, s₁, hs₁S, rfl⟩ x₂ ⟨hx₂F, s₂, hs₂S, rfl⟩
    obtain ⟨v, hv⟩ := hF (g * s₁) hx₁F (g * s₂) hx₂F
    have hs : (⟨s₁, hs₁S⟩ : S) • v = (⟨s₂, hs₂S⟩ : S) • v := g.injective hv
    have hEq : s₁ = s₂ :=
      congrArg Subtype.val (IsCancelSMul.right_cancel ⟨s₁, hs₁S⟩ ⟨s₂, hs₂S⟩ v hs)
    rw [hEq]
  obtain he | ⟨x, hx⟩ := hsub.eq_empty_or_singleton
  · rw [he, Set.ncard_empty]; exact Nat.zero_le 1
  · rw [hx, Set.ncard_singleton]

/-- For a semiregular subgroup `S ≤ Perm V` (`IsCancelSMul S V`),
`Nat.card S * Nat.card (V / S) = Nat.card V`. -/
theorem natCard_mul_orbitRel_quotient_eq_of_isCancelSMul {V : Type*}
    (S : Subgroup (Equiv.Perm V)) [IsCancelSMul S V] :
    Nat.card S * Nat.card (MulAction.orbitRel.Quotient S V) = Nat.card V := by
  rw [mul_comm, ← Nat.card_prod]
  exact (Nat.card_congr
    (MulAction.selfEquivOrbitsQuotientProd IsCancelSMul.stabilizer_eq_bot)).symm

/-- Upper bound `maxIntersectingCard G * Nat.card S ≤ Nat.card G` for semiregular `S ≤ G`
(`IsCancelSMul S V`). -/
theorem maxIntersectingCard_mul_natCard_le_of_isCancelSMul {V : Type*} [Finite V]
    {G S : Subgroup (Equiv.Perm V)} (hSG : S ≤ G) [IsCancelSMul S V] :
    maxIntersectingCard G * Nat.card S ≤ Nat.card G := by
  obtain ⟨F, hFG, hF, hcard⟩ := exists_isIntersectingSet_ncard_eq_maxIntersectingCard G
  rw [← hcard]
  simpa using double_count_cosets hSG hFG fun g _ ↦ ncard_inter_smul_le_one_of_isCancelSMul hF g

/-- **Semiregular subgroup upper bound**: if `G` acts pretransitively on finite nonempty `V` and
`S ≤ G` is semiregular (`IsCancelSMul S V`), then `intersectionDensity G ≤ Nat.card V / Nat.card S`.
-/
theorem intersectionDensity_le_of_isCancelSMul {V : Type*} [Finite V] [Nonempty V]
    {G S : Subgroup (Equiv.Perm V)} [MulAction.IsPretransitive G V] (hSG : S ≤ G)
    [IsCancelSMul S V] :
    intersectionDensity G ≤ (Nat.card V : ℚ) / (Nat.card S : ℚ) := by
  have hle := maxIntersectingCard_mul_natCard_le_of_isCancelSMul hSG
  rw [← maxStabilizerCard_mul_natCard_eq G, mul_comm (maxStabilizerCard G)] at hle
  rw [intersectionDensity_def, div_le_div_iff₀ (by exact_mod_cast maxStabilizerCard_pos G)
    (by exact_mod_cast (Nat.card_pos : 0 < Nat.card S))]
  exact_mod_cast hle

/-- Orbit-count formulation `intersectionDensity G ≤ Nat.card (orbitRel.Quotient S V)`. -/
theorem intersectionDensity_le_natCard_quotient_of_isCancelSMul {V : Type*} [Finite V]
    [Nonempty V] {G S : Subgroup (Equiv.Perm V)} [MulAction.IsPretransitive G V]
    (hSG : S ≤ G) [IsCancelSMul S V] :
    intersectionDensity G ≤ (Nat.card (MulAction.orbitRel.Quotient S V) : ℚ) := by
  have hSpos : (Nat.card S : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos : 0 < Nat.card S).ne'
  refine (intersectionDensity_le_of_isCancelSMul hSG).trans_eq ?_
  rw [← natCard_mul_orbitRel_quotient_eq_of_isCancelSMul S, Nat.cast_mul,
    mul_div_cancel_left₀ _ hSpos]

/-- **Prime-degree theorem**: every transitive permutation group `G` on a finite set `V` of prime
cardinality `(Nat.card V).Prime` has `intersectionDensity G = 1`. -/
theorem intersectionDensity_eq_one_of_prime_card {V : Type*} [Finite V]
    (G : Subgroup (Equiv.Perm V)) [MulAction.IsPretransitive G V] (hp : (Nat.card V).Prime) :
    intersectionDensity G = 1 := by
  have : Nonempty V := (Nat.card_pos_iff.mp hp.pos).1
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdvd : Nat.card V ∣ Nat.card G :=
    ⟨Nat.card (MulAction.stabilizer G v₀), by
      rw [mul_comm, natCard_stabilizer_mul_natCard_eq G v₀]⟩
  have : Fact (Nat.card V).Prime := ⟨hp⟩
  obtain ⟨g, hord⟩ := exists_prime_orderOf_dvd_card' (Nat.card V) hdvd
  let S : Subgroup (Equiv.Perm V) := Subgroup.zpowers (g : Equiv.Perm V)
  have hSG : S ≤ G := Subgroup.zpowers_le.mpr g.property
  have hScard : Nat.card S = Nat.card V :=
    (Nat.card_zpowers (g : Equiv.Perm V)).trans ((Subgroup.orderOf_coe g).trans hord)
  have : IsCancelSMul S V := isCancelSMul_iff_eq_one_of_smul_eq.mpr fun ⟨s, hs⟩ v hsv ↦ by
    refine Subtype.ext ?_
    have hsv : s v = v := hsv
    by_contra hne
    have hs_dvd : orderOf s ∣ Nat.card S := by
      rw [← Subgroup.orderOf_mk s hs]; exact orderOf_dvd_natCard (x := (⟨s, hs⟩ : S))
    rw [hScard] at hs_dvd
    have hs_ord : orderOf s = Nat.card V :=
      (hp.eq_one_or_self_of_dvd _ hs_dvd).resolve_left (orderOf_eq_one_iff.not.mpr hne)
    obtain ⟨w, hsw⟩ : ∃ w : V, s w ≠ w := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    let S' : Subgroup (Equiv.Perm V) := Subgroup.zpowers s
    have hS'card : Nat.card S' = Nat.card V := (Nat.card_zpowers s).trans hs_ord
    have hstab_dvd : Nat.card (MulAction.stabilizer S' w) ∣ Nat.card V :=
      hS'card ▸ Subgroup.card_subgroup_dvd_card _
    have hstab_ne : Nat.card (MulAction.stabilizer S' w) ≠ Nat.card V := fun heq ↦ by
      have htop : MulAction.stabilizer S' w = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (heq.trans hS'card.symm)
      have hmem : (⟨s, Subgroup.mem_zpowers s⟩ : S') ∈ MulAction.stabilizer S' w := by
        rw [htop]; exact Subgroup.mem_top _
      exact hsw hmem
    have hstab_one : Nat.card (MulAction.stabilizer S' w) = 1 :=
      (hp.eq_one_or_self_of_dvd _ hstab_dvd).resolve_right hstab_ne
    have horb_card : (MulAction.orbit S' w).ncard = Nat.card V := by
      rw [← MulAction.index_stabilizer S' w]
      have hmul := Subgroup.card_mul_index (MulAction.stabilizer S' w)
      rwa [hstab_one, one_mul, hS'card] at hmul
    have horb_univ : MulAction.orbit S' w = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [horb_card, Set.ncard_univ])
    rcases (horb_univ ▸ Set.mem_univ v : v ∈ MulAction.orbit S' w) with ⟨⟨t, ht⟩, htw⟩
    have htv : t⁻¹ v = v := by
      rcases Subgroup.mem_zpowers_iff.mp (S'.inv_mem ht) with ⟨k, hk⟩
      rw [← hk]
      have hfix_pow : ∀ n : ℕ, (s ^ n) v = v := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => simp [pow_succ', ih, hsv]
      cases k with
      | ofNat n => exact hfix_pow n
      | negSucc n => exact inv_eq_iff_eq.mpr (hfix_pow (n + 1)).symm
    have hwv : w = v := by calc w = t⁻¹ (t w) := by simp
      _ = t⁻¹ v := congrArg (⇑t⁻¹) htw
      _ = v := htv
    exact hsw (hwv ▸ hsv)
  have hle := intersectionDensity_le_of_isCancelSMul hSG
  have hVne : (Nat.card V : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  rw [hScard, div_self hVne] at hle
  exact le_antisymm hle (one_le_intersectionDensity G)

/-- For every prime `p`, `transitiveIntersectionDensities p = {1}`. -/
theorem transitiveIntersectionDensities_prime {p : ℕ} (hp : p.Prime) :
    transitiveIntersectionDensities p = {1} := by
  ext q; simp only [mem_transitiveIntersectionDensities, Set.mem_singleton_iff]; constructor
  · rintro ⟨G, _, rfl⟩
    exact intersectionDensity_eq_one_of_prime_card G (by simpa [Nat.card_fin] using hp)
  · rintro rfl
    obtain ⟨_, G, hG, rfl⟩ := nonempty_transitiveIntersectionDensities p
    exact ⟨G, hG, intersectionDensity_eq_one_of_prime_card G (by simpa [Nat.card_fin] using hp)⟩

/-- For every prime `p`, `maxIntersectionDensity p = 1`. -/
theorem maxIntersectionDensity_prime {p : ℕ} (hp : p.Prime) : maxIntersectionDensity p = 1 := by
  have hmem := maxIntersectionDensity_mem_transitiveIntersectionDensities p
  rwa [transitiveIntersectionDensities_prime hp, Set.mem_singleton_iff] at hmem

/-- Induced permutation subgroup on the block system `MulAction.orbit G B`. -/
@[expose] def blockActionSubgroup {V : Type*} (G : Subgroup (Equiv.Perm V)) (B : Set V) :
    Subgroup (Equiv.Perm (MulAction.orbit G B)) :=
  (MulAction.toPermHom G (MulAction.orbit G B)).range

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.blockActionSubgroup`. -/
theorem blockActionSubgroup_def {V : Type*} (G : Subgroup (Equiv.Perm V)) (B : Set V) :
    blockActionSubgroup G B = (MulAction.toPermHom G (MulAction.orbit G B)).range := rfl

/-- `blockActionSubgroup G B` acts pretransitively on the block orbit `MulAction.orbit G B`. -/
instance instIsPretransitiveBlockActionSubgroup {V : Type*} (G : Subgroup (Equiv.Perm V))
    (B : Set V) : MulAction.IsPretransitive (blockActionSubgroup G B) (MulAction.orbit G B) :=
  ⟨fun x y ↦ let ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    ⟨⟨MulAction.toPermHom G (MulAction.orbit G B) g, ⟨g, rfl⟩⟩, hg⟩⟩

/-- **Block-quotient bound**: if `G` acts pretransitively on finite nonempty `V`, `B` is a
nonempty `G`-block, and `S ≤ G` is a semiregular (`IsCancelSMul S V`) subgroup of cardinality
`B.ncard` fixing every block in `MulAction.orbit G B` setwise, then
`intersectionDensity G ≤ intersectionDensity (blockActionSubgroup G B)`. -/
theorem intersectionDensity_le_blockAction {V : Type*} [Finite V] [Nonempty V]
    {G S : Subgroup (Equiv.Perm V)} [MulAction.IsPretransitive G V] {B : Set V}
    (hB : MulAction.IsBlock G B) (hBne : B.Nonempty) (hSG : S ≤ G) [IsCancelSMul S V]
    (hScard : Nat.card S = B.ncard)
    (hSfix : ∀ s ∈ S, ∀ C ∈ MulAction.orbit G B, s • C = C) :
    intersectionDensity G ≤ intersectionDensity (blockActionSubgroup G B) := by
  classical
  let Ω := MulAction.orbit G B
  have : Nonempty Ω := ⟨⟨B, MulAction.mem_orbit_self B⟩⟩
  let π := MulAction.toPermHom G Ω
  let Gbar : Subgroup (Equiv.Perm Ω) := blockActionSubgroup G B
  let K : Subgroup G := π.ker
  obtain ⟨F, hFG, hF, hFcard⟩ := exists_isIntersectingSet_ncard_eq_maxIntersectingCard G
  let FG : Set G := {g : G | (g : Equiv.Perm V) ∈ F}
  have hFG_card : FG.ncard = F.ncard := by
    have himg : Subtype.val '' FG = F :=
      Set.ext fun x ↦ ⟨fun ⟨_, hg, hgx⟩ ↦ hgx ▸ hg, fun hx ↦ ⟨⟨x, hFG hx⟩, hx, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective FG Subtype.val_injective]
  let Fbar : Set (Equiv.Perm Ω) := (fun g : G ↦ π g) '' FG
  have hFbar_int : IsIntersectingSet Fbar := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    obtain ⟨v, hv⟩ := hF g₁.val hg₁ g₂.val hg₂
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨h, hbv⟩ := MulAction.exists_smul_eq G b₀ v
    have hvB : v ∈ h • B := hbv ▸ Set.smul_mem_smul_set hb₀
    have hinter : ((g₁ * h) • B ∩ (g₂ * h) • B).Nonempty :=
      ⟨g₁.val v, by rw [mul_smul]; exact ⟨v, hvB, rfl⟩,
        by rw [hv, mul_smul]; exact ⟨v, hvB, rfl⟩⟩
    have hEq := hB.smul_eq_smul_of_nonempty hinter
    refine ⟨⟨h • B, ⟨h, rfl⟩⟩, Subtype.ext ?_⟩
    change g₁ • (h • B) = g₂ • (h • B)
    rwa [← mul_smul, ← mul_smul]
  have hFbar_le : Fbar.ncard ≤ maxIntersectingCard Gbar :=
    ncard_le_maxIntersectingCard (by rintro _ ⟨g, -, rfl⟩; exact ⟨g, rfl⟩) hFbar_int
  have hS_ker : S.subgroupOf G ≤ K := fun g hgS ↦ by
    rw [MonoidHom.mem_ker]; ext ⟨C, hC⟩ : 1; exact Subtype.ext (hSfix g.val hgS C hC)
  have hScard' : Nat.card (S.subgroupOf G) = B.ncard :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSG)).trans hScard
  have hfiber_bound : ∀ g : G, ({x ∈ FG | π x = π g}).ncard * B.ncard ≤ Nat.card K := fun g ↦ by
    have hY_card : (g⁻¹ • {x ∈ FG | π x = π g}).ncard = ({x ∈ FG | π x = π g}).ncard := by
      rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective g⁻¹)]
    have hYK : g⁻¹ • {x ∈ FG | π x = π g} ⊆ (K : Set G) := by
      rintro _ ⟨x, hx, rfl⟩
      change g⁻¹ * x ∈ K
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx.2, inv_mul_cancel]
    rw [← hY_card, ← hScard']
    refine (double_count_cosets hS_ker hYK fun k _ ↦ ?_).trans_eq (mul_one _)
    let φ : G → Equiv.Perm V := fun w ↦ (g * w).val
    have hφ : Function.Injective φ := fun u₁ u₂ hu ↦ mul_left_cancel (Subtype.ext hu)
    rw [← Set.ncard_image_of_injective _ hφ]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
      (ncard_inter_smul_le_one_of_isCancelSMul (S := S) hF (g.val * k.val))
    rintro _ ⟨w, ⟨⟨x, hx, hgx⟩, ⟨s, hsS, hks⟩⟩, rfl⟩
    have hgw_x : φ w = x.val := by simp [φ, ← hgx]
    have hgw_s : φ w = (g.val * k.val) * s.val := by simp [φ, ← hks, mul_assoc]
    exact ⟨hgw_x ▸ hx.1, s.val, hsS, hgw_s.symm⟩
  have hFB_le : maxIntersectingCard G * B.ncard ≤ maxIntersectingCard Gbar * Nat.card K := by
    let FGF := (Set.toFinite FG).toFinset
    let FbarF := (Set.toFinite Fbar).toFinset
    have hpart : FG.ncard = ∑ y ∈ FbarF, (FGF.filter fun x ↦ π x = y).card := by
      have hcard_fg : FG.ncard = FGF.card := by
        rw [← Set.ncard_coe_finset, (Set.toFinite FG).coe_toFinset]
      have hbi : FGF = FbarF.biUnion fun y ↦ FGF.filter fun x ↦ π x = y := by
        ext x
        simp only [FGF, FbarF, Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun hx ↦ ⟨π x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      rw [hcard_fg]
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion fun _ _ _ _ hyne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hyne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [← hFcard, ← hFG_card, hpart, Finset.sum_mul]
    have hterm : ∀ y ∈ FbarF, (FGF.filter fun x ↦ π x = y).card * B.ncard ≤ Nat.card K := by
      intro y hy
      rcases (Set.toFinite Fbar).mem_toFinset.mp hy with ⟨g, -, rfl⟩
      have heq : ((FGF.filter fun x ↦ π x = π g) : Set G) = {x ∈ FG | π x = π g} := by
        ext x; simp [FGF]
      rw [← Set.ncard_coe_finset, heq]
      exact hfiber_bound g
    calc ∑ y ∈ FbarF, (FGF.filter fun x ↦ π x = y).card * B.ncard
        ≤ ∑ _y ∈ FbarF, Nat.card K := Finset.sum_le_sum hterm
      _ = Fbar.ncard * Nat.card K := by
        rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, (Set.toFinite Fbar).coe_toFinset]
      _ ≤ maxIntersectingCard Gbar * Nat.card K := Nat.mul_le_mul_right _ hFbar_le
  have hV_eq : Nat.card V = B.ncard * Nat.card Ω := by
    rw [Nat.card_coe_set_eq, ← hB.ncard_block_mul_ncard_orbit_eq hBne]
  have hG_eq : Nat.card G = Nat.card Gbar * Nat.card K := by
    dsimp only [Gbar, blockActionSubgroup]
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, ← Subgroup.index_eq_card,
      mul_comm, Subgroup.card_mul_index]
  rw [intersectionDensity_eq_mul_div G, intersectionDensity_eq_mul_div Gbar,
    div_le_div_iff₀ (by exact_mod_cast (Nat.card_pos : 0 < Nat.card G))
      (by exact_mod_cast (Nat.card_pos : 0 < Nat.card Gbar))]
  have hnat : maxIntersectingCard G * Nat.card V * Nat.card Gbar ≤
      maxIntersectingCard Gbar * Nat.card Ω * Nat.card G := by
    calc maxIntersectingCard G * Nat.card V * Nat.card Gbar
        = (maxIntersectingCard G * B.ncard) * (Nat.card Ω * Nat.card Gbar) := by rw [hV_eq]; ring
      _ ≤ (maxIntersectingCard Gbar * Nat.card K) * (Nat.card Ω * Nat.card Gbar) :=
          Nat.mul_le_mul_right _ hFB_le
      _ = maxIntersectingCard Gbar * Nat.card Ω * Nat.card G := by rw [hG_eq]; ring
  exact_mod_cast hnat

/-- Cyclic-element specialization of `intersectionDensity_le_blockAction` for `α ∈ G` with
`orderOf α = B.ncard`, `IsCancelSMul (Subgroup.zpowers α) V`, and `α • C = C` on every block. -/
theorem intersectionDensity_le_blockAction_of_zpowers {V : Type*} [Finite V] [Nonempty V]
    {G : Subgroup (Equiv.Perm V)} [MulAction.IsPretransitive G V] {B : Set V}
    (hB : MulAction.IsBlock G B) (hBne : B.Nonempty) {α : Equiv.Perm V} (hαG : α ∈ G)
    (hord : orderOf α = B.ncard) [IsCancelSMul (Subgroup.zpowers α) V]
    (hfix : ∀ C ∈ MulAction.orbit G B, α • C = C) :
    intersectionDensity G ≤ intersectionDensity (blockActionSubgroup G B) := by
  refine intersectionDensity_le_blockAction hB hBne (Subgroup.zpowers_le.mpr hαG)
    ((Nat.card_zpowers α).trans hord) fun s hs C hC ↦ ?_
  have hαC : α ∈ MulAction.stabilizer (Equiv.Perm V) C := hfix C hC
  exact Subgroup.zpowers_le.mpr hαC hs

end StructuralBounds

/-! ### Separating witnesses in degrees `3` and `6` -/

section Witnesses

/-- The full symmetric group `Sym(3)` (`⊤ : Subgroup (Equiv.Perm (Fin 3))`) has intersection
density `1`. -/
theorem intersectionDensity_top_fin_three :
    intersectionDensity (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 1 := by
  have : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  exact intersectionDensity_eq_one_of_prime_card ⊤ (by rw [Nat.card_fin]; decide)

/-- Fiber-flip permutation `(i, j) ↦ (i + c j, j)` on `ZMod 2 × Fin 3`. -/
@[expose] def evenFlipPerm (c : Fin 3 → ZMod 2) : Equiv.Perm (ZMod 2 × Fin 3) where
  toFun p := (p.1 + c p.2, p.2)
  invFun p := (p.1 - c p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp, grind =]
lemma evenFlipPerm_apply (c : Fin 3 → ZMod 2) (p : ZMod 2 × Fin 3) :
    evenFlipPerm c p = (p.1 + c p.2, p.2) := rfl

/-- Cyclic coordinate shift `(i, j) ↦ (i, j + 1)` on `ZMod 2 × Fin 3`. -/
@[expose] def coordShiftPerm : Equiv.Perm (ZMod 2 × Fin 3) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

@[simp, grind =]
lemma coordShiftPerm_apply (p : ZMod 2 × Fin 3) : coordShiftPerm p = (p.1, p.2 + 1) := rfl

private lemma evenFlipPerm_zero : evenFlipPerm 0 = 1 := by ext ⟨i, j⟩ <;> simp

private lemma evenFlipPerm_mul (c₁ c₂ : Fin 3 → ZMod 2) :
    evenFlipPerm c₁ * evenFlipPerm c₂ = evenFlipPerm (c₁ + c₂) := by
  ext ⟨i, j⟩ <;> simp [add_assoc, add_comm (c₂ j)]

private lemma val_nsmul_one_fin_three (a : Fin 3) : a.val • (1 : Fin 3) = a := by
  fin_cases a <;> rfl

private lemma coordShiftPerm_pow_apply (k : ℕ) (p : ZMod 2 × Fin 3) :
    (coordShiftPerm ^ k) p = (p.1, p.2 + k • (1 : Fin 3)) := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ', coe_mul, Function.comp_apply, ih, coordShiftPerm_apply]
    ext <;> simp [succ_nsmul, add_assoc]

private lemma coordShiftPerm_pow_three : coordShiftPerm ^ 3 = 1 := by
  ext ⟨i, j⟩
  · rw [coordShiftPerm_pow_apply]; rfl
  · rw [coordShiftPerm_pow_apply]
    have h3 : (3 : ℕ) • (1 : Fin 3) = 0 := rfl
    rw [h3, add_zero]; rfl

private lemma coordShiftPerm_pow_mul_evenFlipPerm (k : ℕ) (c : Fin 3 → ZMod 2) :
    coordShiftPerm ^ k * evenFlipPerm c =
      evenFlipPerm (fun j ↦ c (j - k • (1 : Fin 3))) * coordShiftPerm ^ k := by
  ext ⟨i, j⟩ <;> simp [coordShiftPerm_pow_apply]

/-- Degree-`6` imprimitive subgroup of `Perm (ZMod 2 × Fin 3)` generated by `coordShiftPerm` and
the four even-weight fiber flips `evenFlipPerm c` with `c 0 + c 1 + c 2 = 0`. -/
@[expose] def imprimitiveDegSixSubgroup : Subgroup (Equiv.Perm (ZMod 2 × Fin 3)) :=
  Subgroup.closure ({coordShiftPerm} ∪
    {g : Equiv.Perm (ZMod 2 × Fin 3) | ∃ c : Fin 3 → ZMod 2,
      c 0 + c 1 + c 2 = 0 ∧ g = evenFlipPerm c})

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.imprimitiveDegSixSubgroup`. -/
theorem imprimitiveDegSixSubgroup_def :
    imprimitiveDegSixSubgroup = Subgroup.closure ({coordShiftPerm} ∪
      {g : Equiv.Perm (ZMod 2 × Fin 3) | ∃ c : Fin 3 → ZMod 2,
        c 0 + c 1 + c 2 = 0 ∧ g = evenFlipPerm c}) := rfl

private lemma sum_shift_eq_zero {c : Fin 3 → ZMod 2} (hc : c 0 + c 1 + c 2 = 0) (k : Fin 3) :
    c (0 - k) + c (1 - k) + c (2 - k) = 0 := by
  fin_cases k
  · simpa using hc
  · calc c (0 - 1) + c (1 - 1) + c (2 - 1) = c 2 + c 0 + c 1 := rfl
      _ = c 0 + c 1 + c 2 := by ring
      _ = 0 := hc
  · calc c (0 - 2) + c (1 - 2) + c (2 - 2) = c 1 + c 2 + c 0 := rfl
      _ = c 0 + c 1 + c 2 := by ring
      _ = 0 := hc

private def evenWeightSubgroup : Subgroup (Equiv.Perm (ZMod 2 × Fin 3)) where
  carrier := {g | ∃ c : Fin 3 → ZMod 2, c 0 + c 1 + c 2 = 0 ∧ g = evenFlipPerm c}
  mul_mem' := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ + c₂, ?_, evenFlipPerm_mul c₁ c₂⟩
    simp only [Pi.add_apply]
    calc (c₁ 0 + c₂ 0) + (c₁ 1 + c₂ 1) + (c₁ 2 + c₂ 2)
        = (c₁ 0 + c₁ 1 + c₁ 2) + (c₂ 0 + c₂ 1 + c₂ 2) := by ring
      _ = 0 := by rw [hc₁, hc₂, add_zero]
  one_mem' := ⟨0, by simp, evenFlipPerm_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨c, hc, mul_left_cancel (a := evenFlipPerm c) ?_⟩
    rw [mul_inv_cancel, evenFlipPerm_mul,
      show c + c = 0 from funext fun j ↦ CharTwo.add_self_eq_zero (c j), evenFlipPerm_zero]

private lemma coordShiftPerm_pow_add_mod (a b : Fin 3) :
    coordShiftPerm ^ a.val * coordShiftPerm ^ b.val = coordShiftPerm ^ (a + b).val := by
  ext ⟨i, j⟩
  · simp [coordShiftPerm_pow_apply]
  · simp only [coe_mul, Function.comp_apply, coordShiftPerm_pow_apply, val_nsmul_one_fin_three,
      add_assoc]
    rw [add_comm b a]

private def explicitDegSixSubgroup : Subgroup (Equiv.Perm (ZMod 2 × Fin 3)) where
  carrier := {g | ∃ c : Fin 3 → ZMod 2, ∃ k : Fin 3,
    c 0 + c 1 + c 2 = 0 ∧ g = evenFlipPerm c * coordShiftPerm ^ k.val}
  one_mem' := ⟨0, 0, by simp, by simp [evenFlipPerm_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, k₁, hc₁, rfl⟩ ⟨c₂, k₂, hc₂, rfl⟩
    refine ⟨c₁ + fun j ↦ c₂ (j - k₁), k₁ + k₂, ?_, ?_⟩
    · have hsh := sum_shift_eq_zero hc₂ k₁
      simp only [Pi.add_apply]
      calc (c₁ 0 + c₂ (0 - k₁)) + (c₁ 1 + c₂ (1 - k₁)) + (c₁ 2 + c₂ (2 - k₁))
          = (c₁ 0 + c₁ 1 + c₁ 2) + (c₂ (0 - k₁) + c₂ (1 - k₁) + c₂ (2 - k₁)) := by ring
        _ = 0 := by rw [hc₁, hsh, add_zero]
    · calc evenFlipPerm c₁ * coordShiftPerm ^ k₁.val * (evenFlipPerm c₂ * coordShiftPerm ^ k₂.val)
          = evenFlipPerm c₁ * (coordShiftPerm ^ k₁.val * evenFlipPerm c₂) *
              coordShiftPerm ^ k₂.val := by simp [mul_assoc]
        _ = (evenFlipPerm c₁ * evenFlipPerm (fun j ↦ c₂ (j - k₁))) *
              (coordShiftPerm ^ k₁.val * coordShiftPerm ^ k₂.val) := by
            rw [coordShiftPerm_pow_mul_evenFlipPerm, val_nsmul_one_fin_three]; simp [mul_assoc]
        _ = evenFlipPerm (c₁ + fun j ↦ c₂ (j - k₁)) * coordShiftPerm ^ (k₁ + k₂).val := by
            rw [evenFlipPerm_mul, coordShiftPerm_pow_add_mod]
  inv_mem' := by
    rintro _ ⟨c, k, hc, rfl⟩
    refine ⟨fun j ↦ c (j - (-k)), -k, sum_shift_eq_zero hc (-k),
      mul_left_cancel (a := evenFlipPerm c * coordShiftPerm ^ k.val) ?_⟩
    rw [mul_inv_cancel]
    symm
    ext ⟨i, j⟩
    · simp [coordShiftPerm_pow_apply, val_nsmul_one_fin_three, add_assoc, CharTwo.add_self_eq_zero]
    · simp [coordShiftPerm_pow_apply, val_nsmul_one_fin_three, add_assoc]

private lemma imprimitiveDegSixSubgroup_eq_explicit :
    imprimitiveDegSixSubgroup = explicitDegSixSubgroup := by
  refine le_antisymm ((Subgroup.closure_le explicitDegSixSubgroup).mpr ?_) ?_
  · rintro g (hshift | ⟨c, hc, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hshift]; exact ⟨0, 1, by simp, by simp [evenFlipPerm_zero]⟩
    · exact ⟨c, 0, hc, by simp⟩
  · rintro _ ⟨c, k, hc, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨c, hc, rfl⟩))
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl rfl)) k.val)

/-- `imprimitiveDegSixSubgroup` acts pretransitively on `ZMod 2 × Fin 3`. -/
instance instIsPretransitiveImprimitiveDegSixSubgroup :
    MulAction.IsPretransitive imprimitiveDegSixSubgroup (ZMod 2 × Fin 3) := by
  refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩
  let d : ZMod 2 := i₂ - i₁
  let c : Fin 3 → ZMod 2 := fun j ↦ if j = j₂ then d else if j = j₂ + 1 then d else 0
  have hc : c 0 + c 1 + c 2 = 0 := by
    have hdd := CharTwo.add_self_eq_zero d; fin_cases j₂ <;> simp [c, hdd]
  have hmem : evenFlipPerm c * coordShiftPerm ^ (j₂ - j₁).val ∈ imprimitiveDegSixSubgroup := by
    rw [imprimitiveDegSixSubgroup_eq_explicit]; exact ⟨c, j₂ - j₁, hc, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  change (evenFlipPerm c * coordShiftPerm ^ (j₂ - j₁).val) (i₁, j₁) = (i₂, j₂)
  simp [coordShiftPerm_pow_apply, val_nsmul_one_fin_three, c, d]

private lemma natCard_evenWeightSubgroup : Nat.card evenWeightSubgroup = 4 := by
  let e : ZMod 2 × ZMod 2 ≃ evenWeightSubgroup :=
    { toFun := fun ab ↦ ⟨evenFlipPerm ![ab.1, ab.2, ab.1 + ab.2],
        ![ab.1, ab.2, ab.1 + ab.2], CharTwo.add_self_eq_zero (ab.1 + ab.2), rfl⟩
      invFun := fun g ↦ ((g.val (0, 0)).1, (g.val (0, 1)).1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := by
        rintro ⟨_, c, hc, rfl⟩
        refine Subtype.ext (Equiv.ext fun ⟨i, j⟩ ↦ Prod.ext ?_ rfl)
        fin_cases j
        · simp
        · simp
        · have hc2 : c 0 + c 1 = c 2 := by
            calc c 0 + c 1 = (c 0 + c 1 + c 2) + c 2 := by
                  rw [add_assoc (c 0 + c 1), CharTwo.add_self_eq_zero, add_zero]
              _ = c 2 := by rw [hc, zero_add]
          simp [hc2] }
  rw [← Nat.card_congr e]; simp

private lemma natCard_imprimitiveDegSixSubgroup_le : Nat.card imprimitiveDegSixSubgroup ≤ 12 := by
  rw [imprimitiveDegSixSubgroup_eq_explicit]
  let f : evenWeightSubgroup × Fin 3 → explicitDegSixSubgroup := fun p ↦
    ⟨p.1.val * coordShiftPerm ^ p.2.val, by
      rcases p.1.property with ⟨c, hc, hgc⟩; exact ⟨c, p.2, hc, by rw [hgc]⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨_, c, k, hc, rfl⟩; exact ⟨(⟨evenFlipPerm c, c, hc, rfl⟩, k), rfl⟩
  exact (Nat.card_le_card_of_surjective f hsurj).trans_eq
    (by rw [Nat.card_prod, natCard_evenWeightSubgroup, Nat.card_fin])

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hv := ZMod.val_lt x
  interval_cases h : x.val
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, h]; rfl)

/-- The degree-`6` imprimitive subgroup `imprimitiveDegSixSubgroup` has intersection density `2`. -/
theorem intersectionDensity_imprimitiveDegSixSubgroup :
    intersectionDensity imprimitiveDegSixSubgroup = 2 := by
  have hVcard : Nat.card (ZMod 2 × Fin 3) = 6 := by simp
  have hm_le : maxStabilizerCard imprimitiveDegSixSubgroup ≤ 2 := by
    have hmul := maxStabilizerCard_mul_natCard_eq imprimitiveDegSixSubgroup
    have hle := natCard_imprimitiveDegSixSubgroup_le
    rw [hVcard] at hmul; omega
  have hm_pos := maxStabilizerCard_pos imprimitiveDegSixSubgroup
  have hK_le : evenWeightSubgroup ≤ imprimitiveDegSixSubgroup := by
    rintro _ ⟨c, hc, rfl⟩; exact Subgroup.subset_closure (Or.inr ⟨c, hc, rfl⟩)
  have hK_fix : ∀ k ∈ evenWeightSubgroup, ∃ v : ZMod 2 × Fin 3, k v = v := by
    rintro _ ⟨c, hc, rfl⟩
    rcases zmod_two_eq_zero_or_one (c 0) with hc0 | hc0
    · exact ⟨(0, 0), by simp [hc0]⟩
    · rcases zmod_two_eq_zero_or_one (c 1) with hc1 | hc1
      · exact ⟨(0, 1), by simp [hc1]⟩
      · rw [hc0, hc1, show (1 : ZMod 2) + 1 = 0 by decide, zero_add] at hc
        exact ⟨(0, 2), by simp [hc]⟩
  have hlow : (2 : ℚ) ≤ intersectionDensity imprimitiveDegSixSubgroup := by
    have hdiv := div_maxStabilizerCard_le_intersectionDensity hK_le hK_fix
    rw [natCard_evenWeightSubgroup] at hdiv
    refine (le_div_iff₀ (by exact_mod_cast hm_pos)).mpr ?_ |>.trans hdiv
    exact_mod_cast (by omega : 2 * maxStabilizerCard imprimitiveDegSixSubgroup ≤ 4)
  let S := Subgroup.zpowers coordShiftPerm
  have hS_le : S ≤ imprimitiveDegSixSubgroup :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Or.inl rfl))
  have hord : orderOf coordShiftPerm = 3 :=
    orderOf_eq_prime coordShiftPerm_pow_three fun h1 ↦ by
      have h01 := congrArg (fun f : Equiv.Perm (ZMod 2 × Fin 3) ↦ (f (0, 0)).2) h1
      simp at h01
  have hS_card : Nat.card S = 3 := (Nat.card_zpowers coordShiftPerm).trans hord
  have : IsCancelSMul S (ZMod 2 × Fin 3) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun ⟨s, hs⟩ ⟨i, j⟩ hsij ↦ by
      refine Subtype.ext ?_
      change s = 1
      have hsij : s (i, j) = (i, j) := hsij
      rcases Subgroup.mem_zpowers_iff.mp hs with ⟨z, rfl⟩
      let r : ℕ := (z % 3).toNat
      have hr_lt : r < 3 := by
        have hlt : z % 3 < 3 := Int.emod_lt_of_pos z (by decide)
        omega
      have hz : coordShiftPerm ^ z = coordShiftPerm ^ r := by
        rw [← zpow_mod_orderOf, hord, show (↑(3 : ℕ) : ℤ) = 3 from rfl,
          ← Int.toNat_of_nonneg (Int.emod_nonneg z (by decide)), zpow_natCast]
      rw [hz] at hsij ⊢
      have hj := congrArg Prod.snd hsij
      rw [coordShiftPerm_pow_apply] at hj
      have hr0 : r • (1 : Fin 3) = 0 := by simpa using hj
      interval_cases r
      · rfl
      · exfalso; revert hr0; decide
      · exfalso; revert hr0; decide
  have hupp : intersectionDensity imprimitiveDegSixSubgroup ≤ 2 := by
    have hle := intersectionDensity_le_of_isCancelSMul hS_le
    rw [hVcard, hS_card] at hle; norm_num at hle; exact hle
  exact le_antisymm hupp hlow

/-- Coordinatewise product subgroup `Sym(2) × Sym(3) ≤ Perm (ZMod 2 × Fin 3)`. -/
@[expose] def prodPermSubgroup : Subgroup (Equiv.Perm (ZMod 2 × Fin 3)) where
  carrier := {g | ∃ (α : Equiv.Perm (ZMod 2)) (β : Equiv.Perm (Fin 3)), g = Equiv.prodCongr α β}
  one_mem' := ⟨1, 1, by ext ⟨i, j⟩ <;> rfl⟩
  mul_mem' := by rintro _ _ ⟨α₁, β₁, rfl⟩ ⟨α₂, β₂, rfl⟩; exact ⟨α₁ * α₂, β₁ * β₂, by ext <;> rfl⟩
  inv_mem' := by rintro _ ⟨α, β, rfl⟩; exact ⟨α⁻¹, β⁻¹, by ext <;> rfl⟩

/-- Membership characterization for `PaperLib.Equiv.Perm.prodPermSubgroup`. -/
@[grind =]
lemma mem_prodPermSubgroup_iff {g : Equiv.Perm (ZMod 2 × Fin 3)} :
    g ∈ prodPermSubgroup ↔
      ∃ (α : Equiv.Perm (ZMod 2)) (β : Equiv.Perm (Fin 3)), g = Equiv.prodCongr α β := Iff.rfl

/-- `prodPermSubgroup` acts pretransitively on `ZMod 2 × Fin 3`. -/
instance instIsPretransitiveProdPermSubgroup :
    MulAction.IsPretransitive prodPermSubgroup (ZMod 2 × Fin 3) :=
  ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦
    ⟨⟨Equiv.prodCongr (Equiv.swap i₁ i₂) (Equiv.swap j₁ j₂),
      Equiv.swap i₁ i₂, Equiv.swap j₁ j₂, rfl⟩,
      Prod.ext (Equiv.swap_apply_left i₁ i₂) (Equiv.swap_apply_left j₁ j₂)⟩⟩

private lemma ncard_fiber_zero :
    (Set.univ ×ˢ ({0} : Set (Fin 3)) : Set (ZMod 2 × Fin 3)).ncard = 2 := by
  have heq : (Set.univ ×ˢ ({0} : Set (Fin 3)) : Set (ZMod 2 × Fin 3)) =
      {(0, 0), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff,
      Set.mem_insert_iff, Prod.mk.injEq]
    exact ⟨fun hj ↦ hj ▸ (zmod_two_eq_zero_or_one i).imp (fun hi ↦ ⟨hi, rfl⟩) (fun hi ↦ ⟨hi, rfl⟩),
      fun h ↦ h.elim (fun ⟨_, hj⟩ ↦ hj) (fun ⟨_, hj⟩ ↦ hj)⟩
  rw [heq, Set.ncard_pair (by decide)]

/-- Non-vacuity witness for `intersectionDensity_le_blockAction`: `prodPermSubgroup` preserves the
nontrivial block system of fibers `Set.univ ×ˢ {j}` with a central semiregular subgroup of order `2`
and satisfies `intersectionDensity prodPermSubgroup = 1`. -/
theorem intersectionDensity_prodPermSubgroup : intersectionDensity prodPermSubgroup = 1 := by
  let B : Set (ZMod 2 × Fin 3) := Set.univ ×ˢ ({0} : Set (Fin 3))
  have hBne : B.Nonempty := ⟨(0, 0), Set.mem_univ 0, Set.mem_singleton 0⟩
  have hBcard : B.ncard = 2 := ncard_fiber_zero
  have hB_smul : ∀ (α : Equiv.Perm (ZMod 2)) (β : Equiv.Perm (Fin 3)),
      (Equiv.prodCongr α β) • B = Set.univ ×ˢ ({β 0} : Set (Fin 3)) := fun α β ↦ by
    ext ⟨i, j⟩; constructor
    · rintro ⟨⟨_, j'⟩, ⟨-, hj'⟩, hEq⟩
      rw [Set.mem_singleton_iff] at hj'; subst hj'
      exact ⟨Set.mem_univ i, (congrArg Prod.snd hEq).symm⟩
    · rintro ⟨-, hj⟩; rw [Set.mem_singleton_iff] at hj; subst hj
      exact ⟨(α⁻¹ i, 0), ⟨Set.mem_univ _, Set.mem_singleton 0⟩, by simp⟩
  have hB : MulAction.IsBlock prodPermSubgroup B := by
    rw [MulAction.isBlock_iff_smul_eq_smul_or_disjoint]
    rintro ⟨_, α₁, β₁, rfl⟩ ⟨_, α₂, β₂, rfl⟩
    change ((Equiv.prodCongr α₁ β₁) • B : Set (ZMod 2 × Fin 3)) = (Equiv.prodCongr α₂ β₂) • B ∨
      Disjoint ((Equiv.prodCongr α₁ β₁) • B) ((Equiv.prodCongr α₂ β₂) • B)
    rw [hB_smul, hB_smul]
    by_cases hβ : β₁ 0 = β₂ 0
    · exact Or.inl (by rw [hβ])
    · exact Or.inr (Set.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ hβ (h₁.2.symm.trans h₂.2))
  let α₀ : Equiv.Perm (ZMod 2 × Fin 3) := Equiv.prodCongr (Equiv.addRight (1 : ZMod 2)) 1
  have hα₀_sq : α₀ ^ 2 = 1 := by
    ext ⟨i, _⟩
    · change i + 1 + 1 = i; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rfl
  have hα₀_ord : orderOf α₀ = 2 := orderOf_eq_prime hα₀_sq fun h1 ↦ by
    have h00 := congrArg (fun f : Equiv.Perm (ZMod 2 × Fin 3) ↦ (f (0, 0)).1) h1
    simp [α₀] at h00
  have : IsCancelSMul (Subgroup.zpowers α₀) (ZMod 2 × Fin 3) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun ⟨s, hs⟩ ⟨i, j⟩ hsij ↦ by
      refine Subtype.ext ?_
      change s = 1
      have hsij : s (i, j) = (i, j) := hsij
      rcases Subgroup.mem_zpowers_iff.mp hs with ⟨z, rfl⟩
      let r : ℕ := (z % 2).toNat
      have hr_lt : r < 2 := by
        have hlt : z % 2 < 2 := Int.emod_lt_of_pos z (by decide)
        omega
      have hz : α₀ ^ z = α₀ ^ r := by
        rw [← zpow_mod_orderOf, hα₀_ord, show (↑(2 : ℕ) : ℤ) = 2 from rfl,
          ← Int.toNat_of_nonneg (Int.emod_nonneg z (by decide)), zpow_natCast]
      rw [hz] at hsij ⊢
      interval_cases r
      · rfl
      · exfalso
        have hi : i + 1 = i := congrArg Prod.fst hsij
        exact one_ne_zero (by simpa using congrArg (fun x ↦ x - i) hi : (1 : ZMod 2) = 0)
  have hα₀_fix : ∀ C ∈ MulAction.orbit prodPermSubgroup B, α₀ • C = C := by
    rintro _ ⟨⟨_, α, β, rfl⟩, rfl⟩
    change α₀ • ((Equiv.prodCongr α β) • B) = (Equiv.prodCongr α β) • B
    rw [hB_smul]; ext ⟨i, j⟩; constructor
    · rintro ⟨⟨_, _⟩, ⟨-, hj'⟩, hEq⟩
      exact ⟨Set.mem_univ _, (congrArg Prod.snd hEq).symm.trans hj'⟩
    · rintro ⟨-, hj⟩; exact ⟨(i - 1, j), ⟨Set.mem_univ _, hj⟩, by simp [α₀]⟩
  have hle := intersectionDensity_le_blockAction_of_zpowers hB hBne ⟨Equiv.addRight 1, 1, rfl⟩
    (hα₀_ord.trans hBcard.symm) hα₀_fix
  have horb_card : Nat.card (MulAction.orbit prodPermSubgroup B) = 3 := by
    have hmul := hB.ncard_block_mul_ncard_orbit_eq hBne
    have hV : Nat.card (ZMod 2 × Fin 3) = 6 := by simp
    rw [hBcard, hV, ← Nat.card_coe_set_eq] at hmul; omega
  have hquot_one : intersectionDensity (blockActionSubgroup prodPermSubgroup B) = 1 :=
    intersectionDensity_eq_one_of_prime_card _ (by rw [horb_card]; decide)
  exact le_antisymm (hquot_one ▸ hle) (one_le_intersectionDensity prodPermSubgroup)

/-- Sharpness witness for `intersectionDensity_le_blockAction`: on the same fiber block
`B = Set.univ ×ˢ {0}`, `imprimitiveDegSixSubgroup` satisfies `MulAction.IsBlock` and has block
quotient intersection density `1` (`< 2 = intersectionDensity imprimitiveDegSixSubgroup`), because
no semiregular subgroup of order `2` fixes every block setwise. -/
theorem intersectionDensity_blockAction_imprimitiveDegSixSubgroup :
    MulAction.IsBlock imprimitiveDegSixSubgroup
        (Set.univ ×ˢ ({0} : Set (Fin 3)) : Set (ZMod 2 × Fin 3)) ∧
      intersectionDensity
        (blockActionSubgroup imprimitiveDegSixSubgroup
          (Set.univ ×ˢ ({0} : Set (Fin 3)) : Set (ZMod 2 × Fin 3))) = 1 := by
  let B : Set (ZMod 2 × Fin 3) := Set.univ ×ˢ ({0} : Set (Fin 3))
  have hBne : B.Nonempty := ⟨(0, 0), Set.mem_univ 0, Set.mem_singleton 0⟩
  have hsmul : ∀ (c : Fin 3 → ZMod 2) (k : Fin 3),
      (evenFlipPerm c * coordShiftPerm ^ k.val) • B = Set.univ ×ˢ ({k} : Set (Fin 3)) := by
    intro c k; ext ⟨i, j⟩; constructor
    · rintro ⟨⟨_, j'⟩, ⟨-, hj'⟩, hEq⟩
      rw [Set.mem_singleton_iff] at hj'; subst hj'
      have hj : k = j := by
        simpa [coordShiftPerm_pow_apply, val_nsmul_one_fin_three] using congrArg Prod.snd hEq
      exact ⟨Set.mem_univ i, hj.symm⟩
    · rintro ⟨-, hj⟩
      have hjk : j = k := hj
      rw [hjk]
      exact ⟨(i - c k, 0), ⟨Set.mem_univ _, Set.mem_singleton 0⟩,
        by simp [coordShiftPerm_pow_apply, val_nsmul_one_fin_three]⟩
  have hB : MulAction.IsBlock imprimitiveDegSixSubgroup B := by
    rw [MulAction.isBlock_iff_smul_eq_smul_or_disjoint]
    intro g₁ g₂
    rcases
      (imprimitiveDegSixSubgroup_eq_explicit ▸ g₁.property : g₁.val ∈ explicitDegSixSubgroup) with
      ⟨c₁, k₁, -, hg₁_eq⟩
    rcases
      (imprimitiveDegSixSubgroup_eq_explicit ▸ g₂.property : g₂.val ∈ explicitDegSixSubgroup) with
      ⟨c₂, k₂, -, hg₂_eq⟩
    change (g₁.val • B : Set (ZMod 2 × Fin 3)) = g₂.val • B ∨ Disjoint (g₁.val • B) (g₂.val • B)
    rw [hg₁_eq, hg₂_eq, hsmul, hsmul]
    by_cases hk : k₁ = k₂
    · exact Or.inl (by rw [hk])
    · exact Or.inr (Set.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ hk (h₁.2.symm.trans h₂.2))
  have horb_card : Nat.card (MulAction.orbit imprimitiveDegSixSubgroup B) = 3 := by
    have hmul := hB.ncard_block_mul_ncard_orbit_eq hBne
    have hV : Nat.card (ZMod 2 × Fin 3) = 6 := by simp
    rw [ncard_fiber_zero, hV, ← Nat.card_coe_set_eq] at hmul; omega
  exact ⟨hB, intersectionDensity_eq_one_of_prime_card _ (by rw [horb_card]; decide)⟩

end Witnesses

end PaperLib.Equiv.Perm
