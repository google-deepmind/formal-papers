module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperplane Families and Canonical Dual Projective Realization

This module develops finite projective hyperplane families `IsHyperplaneFamily` over finite fields
together with their canonical realization via dual projective rays:

1. **Dual projective realization (`hyperplaneOfDualRay`)**:
   - `hyperplaneOfDualRay : Projectivization F (Module.Dual F V) → Submodule F V`, sending each
     dual projective point `[f]` to `LinearMap.ker f`.
   - Injectivity (`hyperplaneOfDualRay_injective`), surjectivity onto `s`-dimensional subspaces
     (`exists_hyperplaneOfDualRay_eq`), and `isHyperplaneFamily_hyperplaneOfDualRay`.
2. **Hyperplane family predicate and counting API (`IsHyperplaneFamily`)**:
   - `IsHyperplaneFamily q s H` for an indexed family `H : ι → Submodule F V` of `s`-dimensional
     subspaces of an `(s + 1)`-dimensional `F`-vector space over a finite field `F` of order `q`,
     together with `_def`/`_iff` lemmas and field/dimension/cardinality extractors (`card_space`,
     `card_hyperplane`, `card_index`, `sup_eq_top_of_ne`, `finrank_inf_eq`, `card_inf_eq`).
   - Canonical bijection `equivDualProjectivization : ι ≃ Projectivization F (Module.Dual F V)`,
     completeness (`exists_eq_hyperplane`), and exact incidence counts through nonzero vectors
     (`card_filter_mem`).

## Main declarations

- `IsHyperplaneFamily`, `isHyperplaneFamily_def`, `isHyperplaneFamily_iff`.
- `hyperplaneOfDualRay`, `hyperplaneOfDualRay_def`, `hyperplaneOfDualRay_mk`,
  `mem_hyperplaneOfDualRay_mk_iff`, `hyperplaneOfDualRay_injective`,
  `exists_hyperplaneOfDualRay_eq`, `isHyperplaneFamily_hyperplaneOfDualRay`.
- `IsHyperplaneFamily.card_space`, `IsHyperplaneFamily.card_hyperplane`,
  `IsHyperplaneFamily.card_index`, `IsHyperplaneFamily.sup_eq_top_of_ne`,
  `IsHyperplaneFamily.finrank_inf_eq`, `IsHyperplaneFamily.card_inf_eq`,
  `IsHyperplaneFamily.bijective_dualRayOfHyperplane`,
  `IsHyperplaneFamily.equivDualProjectivization`,
  `IsHyperplaneFamily.hyperplaneOfDualRay_equivDualProjectivization`,
  `IsHyperplaneFamily.exists_eq_hyperplane`, `IsHyperplaneFamily.card_filter_mem`.
-/

@[expose] public section

open Finset

namespace Finset

/-! ### Auxiliary arithmetic and disjoint-union difference-count lemmas -/

section AuxHelpers

private lemma nat_sub_one_dvd_pow_sub_one (q n : ℕ) : q - 1 ∣ q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      have hpow : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq1
      have hsplit : q ^ (n + 1) - 1 = q * (q ^ n - 1) + (q - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have hle : q ≤ q * q ^ n := Nat.le_mul_of_pos_right q hpow
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih q) dvd_rfl

private lemma mul_pow_sub_one_add_sub_one (q s : ℕ) (hq : 1 ≤ q) :
    q * (q ^ s - 1) + (q - 1) = q ^ (s + 1) - 1 := by
  have hpow : 1 ≤ q ^ s := Nat.one_le_pow _ _ hq
  rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
  have hle : q ≤ q * q ^ s := Nat.le_mul_of_pos_right q hpow
  omega

private lemma mulDiffCount_biUnion_univ {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι]
    {B : ι → Finset G} (hdisj : ((univ : Finset ι) : Set ι).PairwiseDisjoint B) (x : G) :
    mulDiffCount (univ.biUnion B) (univ.biUnion B) x =
      ∑ i : ι, ∑ j : ι, mulDiffCount (B i) (B j) x := by
  have hdisj_prod :
      ((univ ×ˢ univ : Finset (ι × ι)) : Set (ι × ι)).PairwiseDisjoint
        (fun p : ι × ι ↦ (B p.1 ×ˢ B p.2).filter fun z ↦ z.1 * z.2⁻¹ = x) := by
    intro p₁ _ p₂ _ hp
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [mem_filter, mem_product] at hz₁ hz₂
    apply hp
    ext
    · by_contra hne
      exact Finset.disjoint_left.mp (hdisj (mem_coe.mpr (mem_univ _))
        (mem_coe.mpr (mem_univ _)) hne) hz₁.1.1 hz₂.1.1
    · by_contra hne
      exact Finset.disjoint_left.mp (hdisj (mem_coe.mpr (mem_univ _))
        (mem_coe.mpr (mem_univ _)) hne) hz₁.1.2 hz₂.1.2
  have heq :
      ((univ.biUnion B ×ˢ univ.biUnion B).filter fun z ↦ z.1 * z.2⁻¹ = x) =
        (univ ×ˢ univ : Finset (ι × ι)).biUnion
          (fun p : ι × ι ↦ (B p.1 ×ˢ B p.2).filter fun z ↦ z.1 * z.2⁻¹ = x) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_univ, true_and, Prod.exists]
    tauto
  rw [mulDiffCount_def, heq, card_biUnion hdisj_prod, sum_product]
  rfl

private lemma mulDiffCount_prod_fiber {G K : Type*} [Group G] [DecidableEq G] [Group K]
    [DecidableEq K] (A B : Finset G) (k₁ k₂ : K) (g : G) (x : K) :
    mulDiffCount (A.image fun a ↦ (a, k₁)) (B.image fun b ↦ (b, k₂)) (g, x) =
      if k₁ * k₂⁻¹ = x then mulDiffCount A B g else 0 := by
  split_ifs with hk
  · rw [mulDiffCount_def, mulDiffCount_def]
    symm
    refine Finset.card_bij (fun p _ ↦ ((p.1, k₁), (p.2, k₂))) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [mem_filter, mem_product] at hp ⊢
      refine ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, ?_⟩
      exact Prod.ext hp.2 hk
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      injection h with h1 h2
      injection h1 with ha _
      injection h2 with hb _
      exact Prod.ext ha hb
    · rintro ⟨⟨a', k₁'⟩, ⟨b', k₂'⟩⟩ hp
      rw [mem_filter, mem_product] at hp
      rcases mem_image.mp hp.1.1 with ⟨a, ha, ha_eq⟩
      rcases mem_image.mp hp.1.2 with ⟨b, hb, hb_eq⟩
      dsimp only at ha_eq hb_eq
      injection ha_eq with ha' hk₁
      injection hb_eq with hb' hk₂
      subst ha'; subst hk₁; subst hb'; subst hk₂
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, congrArg Prod.fst hp.2⟩, rfl⟩
  · rw [mulDiffCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨⟨a', k₁'⟩, ⟨b', k₂'⟩⟩ hp heq
    rw [mem_product] at hp
    rcases mem_image.mp hp.1 with ⟨a, _, ha_eq⟩
    rcases mem_image.mp hp.2 with ⟨b, _, hb_eq⟩
    dsimp only at ha_eq hb_eq
    injection ha_eq with ha' hk₁
    injection hb_eq with hb' hk₂
    subst hk₁; subst hk₂
    exact hk (congrArg Prod.snd heq)

private lemma mulDiffCount_prod_fiber_swap {K G : Type*} [Group K] [DecidableEq K] [Group G]
    [DecidableEq G] (k₁ k₂ : K) (A B : Finset G) (x : K) (g : G) :
    mulDiffCount (A.image fun a ↦ (k₁, a)) (B.image fun b ↦ (k₂, b)) (x, g) =
      if k₁ * k₂⁻¹ = x then mulDiffCount A B g else 0 := by
  split_ifs with hk
  · rw [mulDiffCount_def, mulDiffCount_def]
    symm
    refine Finset.card_bij (fun p _ ↦ ((k₁, p.1), (k₂, p.2))) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [mem_filter, mem_product] at hp ⊢
      refine ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, ?_⟩
      exact Prod.ext hk hp.2
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      injection h with h1 h2
      injection h1 with _ ha
      injection h2 with _ hb
      exact Prod.ext ha hb
    · rintro ⟨⟨k₁', a'⟩, ⟨k₂', b'⟩⟩ hp
      rw [mem_filter, mem_product] at hp
      rcases mem_image.mp hp.1.1 with ⟨a, ha, ha_eq⟩
      rcases mem_image.mp hp.1.2 with ⟨b, hb, hb_eq⟩
      dsimp only at ha_eq hb_eq
      injection ha_eq with hk₁ ha'
      injection hb_eq with hk₂ hb'
      subst hk₁; subst ha'; subst hk₂; subst hb'
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, congrArg Prod.snd hp.2⟩, rfl⟩
  · rw [mulDiffCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨⟨k₁', a'⟩, ⟨k₂', b'⟩⟩ hp heq
    rw [mem_product] at hp
    rcases mem_image.mp hp.1 with ⟨a, _, ha_eq⟩
    rcases mem_image.mp hp.2 with ⟨b, _, hb_eq⟩
    dsimp only at ha_eq hb_eq
    injection ha_eq with hk₁ _
    injection hb_eq with hk₂ _
    subst hk₁; subst hk₂
    exact hk (congrArg Prod.fst heq)

private lemma card_filter_mul_inv_eq_of_injective_card_succ {ι K : Type*} [Fintype ι] [Group K]
    [Fintype K] [DecidableEq K] {k : ι → K} (hk : Function.Injective k)
    (hcard : Fintype.card K = Fintype.card ι + 1) {x : K} (hx : x ≠ 1) :
    #((univ ×ˢ univ : Finset (ι × ι)).filter fun p ↦ k p.1 * (k p.2)⁻¹ = x) =
      Fintype.card ι - 1 := by
  classical
  let R : Finset K := univ.image k
  have hRcard : #R = Fintype.card ι := by
    rw [card_image_of_injective _ hk, card_univ]
  have hcompl : #(univ \ R) = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, hRcard]
    omega
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp hcompl
  have hu_notMem : u ∉ R := by
    have : u ∈ univ \ R := by rw [hu_eq]; exact mem_singleton_self u
    exact (mem_sdiff.mp this).2
  have hR_eq : R = univ.erase u := by
    ext y
    simp only [mem_erase, mem_univ, and_true]
    constructor
    · rintro hy rfl; exact hu_notMem hy
    · intro hy
      by_contra hnot
      have hmem : y ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ y, hnot⟩
      rw [hu_eq, mem_singleton] at hmem
      exact hy hmem
  have hbij :
      #((univ ×ˢ univ : Finset (ι × ι)).filter fun p ↦ k p.1 * (k p.2)⁻¹ = x) =
        #((R.filter fun y ↦ x * y ∈ R)) := by
    refine Finset.card_bij (fun p _ ↦ k p.2) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_image_of_mem k (mem_univ j), ?_⟩
      have heq : x * k j = k i := by rw [← hp.2, inv_mul_cancel_right]
      rw [heq]; exact mem_image_of_mem k (mem_univ i)
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hjj
      rw [mem_filter] at hp₁ hp₂
      have hj : j₁ = j₂ := hk hjj
      subst hj
      have hi : k i₁ = k i₂ := by
        calc k i₁ = k i₁ * (k j₁)⁻¹ * k j₁ := by group
          _ = x * k j₁ := by rw [hp₁.2]
          _ = k i₂ * (k j₁)⁻¹ * k j₁ := by rw [← hp₂.2]
          _ = k i₂ := by group
      exact Prod.ext (hk hi) rfl
    · intro y hy
      rw [mem_filter] at hy
      rcases mem_image.mp hy.1 with ⟨j, _, rfl⟩
      rcases mem_image.mp hy.2 with ⟨i, _, hi⟩
      refine ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ i, mem_univ j⟩, ?_⟩, rfl⟩
      dsimp only
      rw [hi]; group
  rw [hbij]
  have hfilt : R.filter (fun y ↦ x * y ∈ R) = R.erase (x⁻¹ * u) := by
    ext y
    simp only [mem_filter, mem_erase, hR_eq, mem_univ, and_true]
    constructor
    · rintro ⟨hy, hxy⟩
      refine ⟨fun h ↦ hxy ?_, hy⟩
      rw [h, mul_inv_cancel_left]
    · rintro ⟨hneq, hy⟩
      refine ⟨hy, fun h ↦ hneq ?_⟩
      calc y = x⁻¹ * (x * y) := by group
        _ = x⁻¹ * u := by rw [h]
  have hmem_inv : x⁻¹ * u ∈ R := by
    rw [hR_eq, mem_erase]
    refine ⟨fun h ↦ hx ?_, mem_univ _⟩
    have h1 : x⁻¹ * u = 1 * u := by simpa using h
    exact inv_eq_one.mp (mul_right_cancel h1)
  rw [hfilt, card_erase_of_mem hmem_inv, hRcard]

private lemma card_prod_filter_mul_inv_bijective {ι K : Type*} [Fintype ι] [Group K]
    [DecidableEq K] (k : ι ≃ K) (x : K) :
    #((univ ×ˢ univ : Finset (ι × ι)).filter fun p ↦ k p.1 * (k p.2)⁻¹ = x) =
      Fintype.card ι := by
  classical
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ (rfl : j₁ = j₂)
    rw [mem_filter] at hp₁ hp₂
    have hi : k i₁ = k i₂ := by
      calc k i₁ = (k i₁ * (k j₁)⁻¹) * k j₁ := by group
        _ = x * k j₁ := by rw [hp₁.2]
        _ = (k i₂ * (k j₁)⁻¹) * k j₁ := by rw [← hp₂.2]
        _ = k i₂ := by group
    exact Prod.ext (k.injective hi) rfl
  · intro j _
    refine ⟨(k.symm (x * k j), j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩,
      rfl⟩
    simp

end AuxHelpers

/-! ### Hyperplane families and canonical dual projective realization -/

section DualProjectiveRealization

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The hyperplane `LinearMap.ker f` associated to a projective point `[f] ∈ ℙ F (Module.Dual F V)`
of the dual space. -/
def hyperplaneOfDualRay (p : Projectivization F (Module.Dual F V)) : Submodule F V :=
  Projectivization.lift (fun f ↦ LinearMap.ker f.val) (by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ c hfg
    have hc : c ≠ 0 := by
      rintro rfl
      exact hf (by simpa using hfg)
    ext v
    change f v = 0 ↔ g v = 0
    have hfv : f v = c * g v := by
      have := congrArg (fun (ℓ : Module.Dual F V) ↦ ℓ v) hfg
      simpa using this
    rw [hfv, mul_eq_zero, or_iff_right hc]) p

/-- Definitional unfolding of `Finset.hyperplaneOfDualRay`. -/
lemma hyperplaneOfDualRay_def (p : Projectivization F (Module.Dual F V)) :
    hyperplaneOfDualRay p =
      Projectivization.lift (fun f ↦ LinearMap.ker f.val) (by
        rintro ⟨f, hf⟩ ⟨g, hg⟩ c hfg
        have hc : c ≠ 0 := by rintro rfl; exact hf (by simpa using hfg)
        ext v; change f v = 0 ↔ g v = 0
        have hfv : f v = c * g v := by
          simpa using congrArg (fun (ℓ : Module.Dual F V) ↦ ℓ v) hfg
        rw [hfv, mul_eq_zero, or_iff_right hc]) p := rfl

@[simp, grind =]
theorem hyperplaneOfDualRay_mk (f : Module.Dual F V) (hf : f ≠ 0) :
    hyperplaneOfDualRay (Projectivization.mk F f hf) = LinearMap.ker f := rfl

@[grind =]
theorem mem_hyperplaneOfDualRay_mk_iff (f : Module.Dual F V) (hf : f ≠ 0) (v : V) :
    v ∈ hyperplaneOfDualRay (Projectivization.mk F f hf) ↔ f v = 0 := Iff.rfl

private lemma ker_eq_ker_dual_iff {f g : Module.Dual F V} (hf : f ≠ 0) (hg : g ≠ 0) :
    LinearMap.ker f = LinearMap.ker g ↔ ∃ c : F, c • g = f := by
  constructor
  · intro hker
    have hne : ∃ v : V, g v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (LinearMap.ext hall)
    rcases hne with ⟨v₀, hv₀⟩
    refine ⟨f v₀ * (g v₀)⁻¹, LinearMap.ext fun v ↦ ?_⟩
    have hmem : v - (g v * (g v₀)⁻¹) • v₀ ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀,
        mul_one, sub_self]
    rw [← hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hmem]; ring
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; exact hf (zero_smul F g)
    ext v
    simp [hc]

/-- `hyperplaneOfDualRay` is injective on `Projectivization F (Module.Dual F V)`. -/
theorem hyperplaneOfDualRay_injective :
    Function.Injective (hyperplaneOfDualRay (F := F) (V := V)) := by
  intro p q hpq
  induction p using Projectivization.ind with | h f hf =>
  induction q using Projectivization.ind with | h g hg =>
  rw [hyperplaneOfDualRay_mk, hyperplaneOfDualRay_mk, ker_eq_ker_dual_iff hf hg] at hpq
  exact (Projectivization.mk_eq_mk_iff' F f g hf hg).mpr hpq

/-- Every `s`-dimensional subspace of an `(s + 1)`-dimensional `F`-vector space `V` is the kernel
of some nonzero dual functional, hence lies in the range of `hyperplaneOfDualRay`. -/
theorem exists_hyperplaneOfDualRay_eq [Module.Finite F V] {s : ℕ}
    (hV : Module.finrank F V = s + 1) {W : Submodule F V} (hW : Module.finrank F W = s) :
    ∃ p : Projectivization F (Module.Dual F V), hyperplaneOfDualRay p = W := by
  have hq_dim : Module.finrank F (V ⧸ W) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [hV, hW] at h
    omega
  let e : (V ⧸ W) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by rw [hq_dim, Module.finrank_self])
  let f : Module.Dual F V := e.toLinearMap.comp (Submodule.mkQ W)
  have hf_ker : LinearMap.ker f = W := by
    ext v
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hf_ne : f ≠ 0 := by
    intro h0
    have htop : W = ⊤ := by rw [← hf_ker, h0, LinearMap.ker_zero]
    rw [htop, finrank_top, hV] at hW
    omega
  exact ⟨Projectivization.mk F f hf_ne, hf_ker⟩

end DualProjectiveRealization

section HyperplaneFamilyDef

variable {F V ι : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- An indexed family `H : ι → Submodule F V` of `s`-dimensional subspaces of an
`(s + 1)`-dimensional vector space `V` over a finite field `F` of order `q` is a
*(q, s)-hyperplane family* if `H` enumerates all `(q^(s + 1) - 1) / (q - 1)` hyperplanes of `V`
injectively. -/
def IsHyperplaneFamily (q s : ℕ) (H : ι → Submodule F V) : Prop :=
  Fintype.card F = q ∧ Module.finrank F V = s + 1 ∧
    Fintype.card ι * (q - 1) = q ^ (s + 1) - 1 ∧
    Function.Injective H ∧ ∀ i : ι, Module.finrank F (H i) = s

/-- Definitional unfolding of `Finset.IsHyperplaneFamily`. -/
lemma isHyperplaneFamily_def (q s : ℕ) (H : ι → Submodule F V) :
    IsHyperplaneFamily q s H =
      (Fintype.card F = q ∧ Module.finrank F V = s + 1 ∧
        Fintype.card ι * (q - 1) = q ^ (s + 1) - 1 ∧
        Function.Injective H ∧ ∀ i : ι, Module.finrank F (H i) = s) := rfl

@[simp, grind =]
lemma isHyperplaneFamily_iff {q s : ℕ} {H : ι → Submodule F V} :
    IsHyperplaneFamily q s H ↔
      Fintype.card F = q ∧ Module.finrank F V = s + 1 ∧
        Fintype.card ι * (q - 1) = q ^ (s + 1) - 1 ∧
        Function.Injective H ∧ ∀ i : ι, Module.finrank F (H i) = s := Iff.rfl

/-- For any `(s + 1)`-dimensional vector space `V` over a finite field `F` of cardinality `q`, the
dual-ray map `hyperplaneOfDualRay` forms a `(q, s)`-hyperplane family on
`Projectivization F (Module.Dual F V)`. -/
theorem isHyperplaneFamily_hyperplaneOfDualRay [Module.Finite F V] {s : ℕ}
    [Fintype (Projectivization F (Module.Dual F V))]
    (hV : Module.finrank F V = s + 1) :
    IsHyperplaneFamily (Fintype.card F) s (hyperplaneOfDualRay (F := F) (V := V)) := by
  classical
  refine ⟨rfl, hV, ?_, hyperplaneOfDualRay_injective, fun p ↦ ?_⟩
  · let _ : Finite (Module.Dual F V) := Module.finite_of_finite F
    let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
    have hdual_dim : Module.finrank F (Module.Dual F V) = s + 1 := by
      rw [Subspace.dual_finrank_eq, hV]
    have hdual_card : Nat.card (Module.Dual F V) = Fintype.card F ^ (s + 1) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := Module.Dual F V),
        hdual_dim]
    have hproj := Projectivization.card F (Module.Dual F V)
    rw [hdual_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hproj
    exact hproj.symm
  · induction p using Projectivization.ind with | h f hf =>
    rw [hyperplaneOfDualRay_mk]
    have hsurj : Function.Surjective f := by
      have hne : ∃ v : V, f v ≠ 0 := by
        by_contra hall; push Not at hall; exact hf (LinearMap.ext hall)
      rcases hne with ⟨v₀, hv₀⟩
      intro c
      exact ⟨(c * (f v₀)⁻¹) • v₀, by simp [mul_assoc, inv_mul_cancel₀ hv₀]⟩
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hV] at hnull
    omega

namespace IsHyperplaneFamily

variable [Module.Finite F V] {q s : ℕ} {H : ι → Submodule F V}

omit [Module.Finite F V] in
lemma card_field (h : IsHyperplaneFamily q s H) : Fintype.card F = q := h.1

omit [Module.Finite F V] in
lemma one_lt_q (h : IsHyperplaneFamily q s H) : 1 < q := by
  rw [← h.card_field]; exact Fintype.one_lt_card

omit [Module.Finite F V] in
lemma finrank_space (h : IsHyperplaneFamily q s H) : Module.finrank F V = s + 1 := h.2.1

omit [Module.Finite F V] in
lemma card_index_mul (h : IsHyperplaneFamily q s H) :
    Fintype.card ι * (q - 1) = q ^ (s + 1) - 1 := h.2.2.1

omit [Module.Finite F V] in
lemma injective (h : IsHyperplaneFamily q s H) : Function.Injective H := h.2.2.2.1

omit [Module.Finite F V] in
lemma finrank_hyperplane (h : IsHyperplaneFamily q s H) (i : ι) :
    Module.finrank F (H i) = s := h.2.2.2.2 i

omit [Module.Finite F V] in
/-- The ambient vector space of a `(q, s)`-hyperplane family has cardinality `q ^ (s + 1)`. -/
theorem card_space [Fintype V] (h : IsHyperplaneFamily q s H) : Fintype.card V = q ^ (s + 1) := by
  have hfin := Module.card_eq_pow_finrank (K := F) (V := V)
  rw [h.card_field, h.finrank_space] at hfin
  exact hfin

/-- Every hyperplane `H i` in a `(q, s)`-hyperplane family has cardinality `q ^ s`. -/
theorem card_hyperplane (h : IsHyperplaneFamily q s H) (i : ι) :
    Nat.card (H i) = q ^ s := by
  classical
  let _ : Finite V := Module.finite_of_finite F
  let _ : Fintype (H i) := Fintype.ofFinite _
  have hfin := Module.card_eq_pow_finrank (K := F) (V := H i)
  rw [Nat.card_eq_fintype_card, hfin, h.card_field, h.finrank_hyperplane i]

omit [Module.Finite F V] in
/-- The number of hyperplanes is `(q ^ (s + 1) - 1) / (q - 1)`. -/
theorem card_index (h : IsHyperplaneFamily q s H) :
    Fintype.card ι = (q ^ (s + 1) - 1) / (q - 1) := by
  rw [← h.card_index_mul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt h.one_lt_q)]

/-- Distinct hyperplanes `H i` and `H j` span the whole ambient space `V`. -/
theorem sup_eq_top_of_ne (h : IsHyperplaneFamily q s H) {i j : ι} (hij : i ≠ j) :
    H i ⊔ H j = ⊤ := by
  have hlt : H i < H i ⊔ H j := by
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hij (h.injective ?_)
    have hle : H j ≤ H i := heq ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq hle
      ((h.finrank_hyperplane j).trans (h.finrank_hyperplane i).symm)).symm
  have hfin_lt : Module.finrank F (H i) < Module.finrank F (H i ⊔ H j : Submodule F V) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_le : Module.finrank F (H i ⊔ H j : Submodule F V) ≤ Module.finrank F V :=
    Submodule.finrank_le _
  have hfin_eq : Module.finrank F (H i ⊔ H j : Submodule F V) = Module.finrank F V := by
    rw [h.finrank_hyperplane i] at hfin_lt
    rw [h.finrank_space] at hfin_le ⊢
    omega
  exact Submodule.eq_top_of_finrank_eq hfin_eq

/-- For distinct `i ≠ j`, `Module.finrank F (H i ⊓ H j) = s - 1` (and equals `0` when `s = 0`). -/
theorem finrank_inf_eq (h : IsHyperplaneFamily q s H) {i j : ι} (hij : i ≠ j) :
    Module.finrank F (H i ⊓ H j : Submodule F V) = s - 1 := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (H i) (H j)
  rw [h.sup_eq_top_of_ne hij, finrank_top, h.finrank_space, h.finrank_hyperplane i,
    h.finrank_hyperplane j] at hgrass
  omega

/-- Distinct hyperplanes `H i ≠ H j` intersect in a subspace of cardinality `q ^ (s - 1)` when
`1 ≤ s` (and cardinality `1` when `s = 0`). -/
theorem card_inf_eq (h : IsHyperplaneFamily q s H) {i j : ι} (hij : i ≠ j) :
    Nat.card (H i ⊓ H j : Submodule F V) = q ^ (s - 1) := by
  classical
  let _ : Finite V := Module.finite_of_finite F
  let _ : Fintype (H i ⊓ H j : Submodule F V) := Fintype.ofFinite _
  have hfin := Module.card_eq_pow_finrank (K := F) (V := (H i ⊓ H j : Submodule F V))
  rw [Nat.card_eq_fintype_card, hfin, h.card_field, h.finrank_inf_eq hij]

/-- Choosing a dual projective ray whose kernel is `H i` defines a bijection from `ι` onto
`Projectivization F (Module.Dual F V)`. -/
theorem bijective_dualRayOfHyperplane (h : IsHyperplaneFamily q s H) :
    Function.Bijective (fun i : ι ↦
      (exists_hyperplaneOfDualRay_eq h.finrank_space (h.finrank_hyperplane i)).choose) := by
  classical
  let _ : Finite (Module.Dual F V) := Module.finite_of_finite F
  let _ : Finite (Projectivization F (Module.Dual F V)) :=
    Projectivization.finite_of_finite F (Module.Dual F V)
  let _ : Fintype (Projectivization F (Module.Dual F V)) := Fintype.ofFinite _
  have hdual := isHyperplaneFamily_hyperplaneOfDualRay (F := F) (V := V) h.finrank_space
  let f : ι → Projectivization F (Module.Dual F V) := fun i ↦
    (exists_hyperplaneOfDualRay_eq h.finrank_space (h.finrank_hyperplane i)).choose
  have hf_spec : ∀ i, hyperplaneOfDualRay (f i) = H i := fun i ↦
    (exists_hyperplaneOfDualRay_eq h.finrank_space (h.finrank_hyperplane i)).choose_spec
  have hf_inj : Function.Injective f := fun i j hij ↦
    h.injective (by rw [← hf_spec i, ← hf_spec j, hij])
  have hcard_eq : Fintype.card ι = Fintype.card (Projectivization F (Module.Dual F V)) := by
    rw [h.card_index, hdual.card_index, h.card_field]
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩

/-- Equivalence between the index type `ι` of a `(q, s)`-hyperplane family and the dual projective
space `Projectivization F (Module.Dual F V)`, intertwining `H` with `hyperplaneOfDualRay`. -/
noncomputable def equivDualProjectivization (h : IsHyperplaneFamily q s H) :
    ι ≃ Projectivization F (Module.Dual F V) :=
  Equiv.ofBijective _ (bijective_dualRayOfHyperplane h)

@[simp]
theorem hyperplaneOfDualRay_equivDualProjectivization (h : IsHyperplaneFamily q s H) (i : ι) :
    hyperplaneOfDualRay (h.equivDualProjectivization i) = H i := by
  rw [equivDualProjectivization, Equiv.ofBijective_apply]
  exact (exists_hyperplaneOfDualRay_eq h.finrank_space (h.finrank_hyperplane i)).choose_spec

/-- Every `s`-dimensional subspace `W ≤ V` appears in any `(q, s)`-hyperplane family `H`. -/
theorem exists_eq_hyperplane (h : IsHyperplaneFamily q s H) {W : Submodule F V}
    (hW : Module.finrank F W = s) : ∃ i : ι, H i = W := by
  obtain ⟨p, hp⟩ := exists_hyperplaneOfDualRay_eq h.finrank_space hW
  refine ⟨h.equivDualProjectivization.symm p, ?_⟩
  rw [← h.hyperplaneOfDualRay_equivDualProjectivization, Equiv.apply_symm_apply, hp]

/-- Every nonzero vector `v ∈ V` lies in exactly `(q ^ s - 1) / (q - 1)` hyperplanes of `H`. -/
theorem card_filter_mem {v : V} [DecidablePred fun i : ι ↦ v ∈ H i]
    (h : IsHyperplaneFamily q s H) (hv : v ≠ 0) :
    #(univ.filter fun i : ι ↦ v ∈ H i) = (q ^ s - 1) / (q - 1) := by
  classical
  let _ : Finite (Module.Dual F V) := Module.finite_of_finite F
  let _ : Finite (Projectivization F (Module.Dual F V)) :=
    Projectivization.finite_of_finite F (Module.Dual F V)
  let _ : Fintype (Projectivization F (Module.Dual F V)) := Fintype.ofFinite _
  let ev : Module.Dual F V →ₗ[F] F := LinearMap.applyₗ v
  have hev_surj : Function.Surjective ev := by
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual F V, f v ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : Module.Dual.eval F V v = 0 := LinearMap.ext hall
      exact hv ((Module.evalEquiv F V).injective (by simpa using h0))
    intro c
    exact ⟨(c * (f v)⁻¹) • f, by simp [ev, mul_assoc, inv_mul_cancel₀ hf]⟩
  have hker_dim : Module.finrank F (LinearMap.ker ev) = s := by
    have hnull := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self,
      Subspace.dual_finrank_eq, h.finrank_space] at hnull
    omega
  let _ : Finite (LinearMap.ker ev) := Subtype.finite
  have hker_card : Nat.card (LinearMap.ker ev) = q ^ s := by
    let _ : Fintype (LinearMap.ker ev) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker ev),
      h.card_field, hker_dim]
  let _ : Finite (Projectivization F (LinearMap.ker ev)) :=
    Projectivization.finite_of_finite F (LinearMap.ker ev)
  let _ : Fintype (Projectivization F (LinearMap.ker ev)) := Fintype.ofFinite _
  have hproj_ker : Fintype.card (Projectivization F (LinearMap.ker ev)) =
      (q ^ s - 1) / (q - 1) := by
    have hc := Projectivization.card F (LinearMap.ker ev)
    rw [hker_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h.card_field] at hc
    rw [hc, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt h.one_lt_q)]
  rw [← hproj_ker]
  let inc : Projectivization F (LinearMap.ker ev) → Projectivization F (Module.Dual F V) :=
    Projectivization.map (LinearMap.ker ev).subtype Subtype.val_injective
  have hinc_inj : Function.Injective inc :=
    Projectivization.map_injective (LinearMap.ker ev).subtype Subtype.val_injective
  symm
  refine Finset.card_bij (fun p _ ↦ h.equivDualProjectivization.symm (inc p)) ?_ ?_ ?_
  · intro p _
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← h.hyperplaneOfDualRay_equivDualProjectivization, Equiv.apply_symm_apply]
    induction p using Projectivization.ind with | h f hf =>
    change v ∈ hyperplaneOfDualRay
      (Projectivization.mk F (f.val : Module.Dual F V) (by simpa using hf))
    rw [mem_hyperplaneOfDualRay_mk_iff]
    exact f.property
  · intro p₁ _ p₂ _ heq
    exact hinc_inj (h.equivDualProjectivization.symm.injective heq)
  · intro i hi
    rw [mem_filter] at hi
    let q_ray := h.equivDualProjectivization i
    have hv_q : v ∈ hyperplaneOfDualRay q_ray := by
      rw [h.hyperplaneOfDualRay_equivDualProjectivization]; exact hi.2
    induction hq : q_ray using Projectivization.ind with | h f hf =>
    rw [hq, mem_hyperplaneOfDualRay_mk_iff] at hv_q
    have hf_mem : f ∈ LinearMap.ker ev := hv_q
    have hf_sub : (⟨f, hf_mem⟩ : LinearMap.ker ev) ≠ 0 := by
      intro h0
      exact hf (congrArg Subtype.val h0)
    refine ⟨Projectivization.mk F ⟨f, hf_mem⟩ hf_sub, mem_univ _, ?_⟩
    have hinc_eq : inc (Projectivization.mk F ⟨f, hf_mem⟩ hf_sub) = q_ray := by
      rw [hq]; rfl
    rw [hinc_eq, Equiv.symm_apply_apply]

end IsHyperplaneFamily

end HyperplaneFamilyDef

end Finset
