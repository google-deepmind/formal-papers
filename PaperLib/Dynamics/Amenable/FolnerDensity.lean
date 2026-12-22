module

public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Topology.Algebra.Group.BohrTopology
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Sequence

/-!
# Følner Sequences, Banach Density, Bohr Neighborhoods, and Piecewise Bohr Sets

This module develops Følner sequences and sequential upper Banach density on groups
(`Group.IsFolnerSeq`, `Group.seqUpperDensity`, `Group.folnerUpperBanachDensity`, and
`@[to_additive]` counterparts), equates `folnerUpperBanachDensity` with
`MulAction.upperBanachDensity` on countable discrete amenable and abelian groups, proves full
density calculus and finite-window hitting bounds, and studies Bohr neighborhoods, piecewise Bohr
sets, piecewise syndeticity, and the Bohr compactification `AddRaikovCompletion (Bohr G)`.

## Main declarations

- `Group.IsFolnerSeq` (`AddGroup.IsFolnerSeq`), `Group.seqUpperDensity`
  (`AddGroup.seqUpperDensity`), `Group.folnerUpperBanachDensity`
  (`AddGroup.folnerUpperBanachDensity`).
- `Group.seqUpperDensity_le_upperBanachDensity`,
  `Group.folnerUpperBanachDensity_le_upperBanachDensity`,
  `Group.exists_isFolnerSeq_tendsto_density_eq_upperBanachDensity`,
  `Group.folnerUpperBanachDensity_eq_upperBanachDensity`,
  `AddCommGroup.folnerUpperBanachDensity_eq_upperBanachDensity`,
  `AddCommGroup.exists_isFolnerSeq_tendsto_density_eq_folnerUpperBanachDensity`.
- `AddEquiv.folnerUpperBanachDensity_image`, `AddEquiv.folnerUpperBanachDensity_preimage`,
  `AddSubgroup.isFolnerSeq_of_monotone_iSup_eq_top`,
  `AddCommGroup.exists_sub_inter_finset_card_ge_mul_folnerUpperBanachDensity`.
- `AddCommGroup.IsBohrNbhdAt`, `AddCommGroup.IsBohrNbhd`,
  `AddCommGroup.IsBohrNbhd.folnerUpperBanachDensity_pos`, `AddCommGroup.IsPiecewiseBohr`,
  `AddCommGroup.IsPiecewiseBohr.sub_self_contains_bohrNbhdAt_zero`,
  `AddCommGroup.isPiecewiseBohr_of_folnerUpperBanachDensity_eq_one`,
  `AddCommGroup.IsPiecewiseSyndetic`, `AddCommGroup.IsPiecewiseBohr.isPiecewiseSyndetic`,
  `AddCommGroup.IsPiecewiseSyndetic.folnerUpperBanachDensity_pos`.
- `AddCommGroup.BohrCompactification`, `AddCommGroup.bohrCompactificationHom`,
  `AddCommGroup.denseRange_bohrCompactificationHom`,
  `AddCommGroup.closure_bohrCompactificationHom_eq_univ_of_dense_bohr`,
  `AddCommGroup.addHaarMeasure_closure_bohrCompactificationHom_eq_one_of_dense_bohr`.
- Concrete `[Nontrivial]` separation witnesses on `ℤ`:
  `AddCommGroup.folnerUpperBanachDensity_even_int_pos`,
  `AddCommGroup.folnerUpperBanachDensity_even_int_lt_one`,
  `AddCommGroup.folnerUpperBanachDensity_singleton_zero_int`,
  `AddCommGroup.isPiecewiseBohr_even_int`, `AddCommGroup.not_isPiecewiseBohr_singleton_zero_int`.

## References

* John T. Griesmer, *Bohr topology and difference sets for some abelian groups*,
  arXiv:1608.01014 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology symmDiff

/-! ### 1. Følner sequences and sequential upper Banach density -/

namespace Group

section FolnerSeq

variable {G : Type*} [Group G]

/-- A sequence `Φ : ℕ → Finset G` is a left **Følner sequence** if each `Φ n` is nonempty and
`|(g • Φ n) ∆ Φ n| / |Φ n| → 0` for every `g : G`. -/
@[to_additive
  /-- A sequence `Φ : ℕ → Finset G` is a left **Følner sequence** if each `Φ n` is nonempty and
  `|(g +ᵥ Φ n) ∆ Φ n| / |Φ n| → 0` for every `g : G`. -/]
def IsFolnerSeq (Φ : ℕ → Finset G) : Prop :=
  let _ := Classical.decEq G
  (∀ n, (Φ n).Nonempty) ∧ ∀ g : G,
    Tendsto (fun n ↦ (((g • Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `Group.IsFolnerSeq`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsFolnerSeq`. -/]
theorem isFolnerSeq_def (Φ : ℕ → Finset G) :
    IsFolnerSeq Φ =
      (let _ := Classical.decEq G
      (∀ n, (Φ n).Nonempty) ∧ ∀ g : G,
        Tendsto (fun n ↦ (((g • Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 0)) := rfl

/-- Characterization of `Group.IsFolnerSeq` using an arbitrary `[DecidableEq G]`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddGroup.IsFolnerSeq` using an arbitrary `[DecidableEq G]`. -/]
theorem isFolnerSeq_iff [DecidableEq G] {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ n, (Φ n).Nonempty) ∧ ∀ g : G,
      Tendsto (fun n ↦ (((g • Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 0) := by
  rw [isFolnerSeq_def]; congr!

/-- Characterization of `Group.IsFolnerSeq` via `Set.ncard` without `[DecidableEq G]`. -/
@[to_additive
  /-- Characterization of `AddGroup.IsFolnerSeq` via `Set.ncard` without `[DecidableEq G]`. -/]
theorem isFolnerSeq_iff_ncard {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ n, (Φ n).Nonempty) ∧ ∀ g : G,
      Tendsto (fun n ↦ (((g • (Φ n : Set G)) ∆ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 0) := by
  classical
  rw [isFolnerSeq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  simp_rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

/-- Every term of a Følner sequence is nonempty. -/
@[to_additive /-- Every term of an additive Følner sequence is nonempty. -/]
theorem IsFolnerSeq.nonempty {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (n : ℕ) :
    (Φ n).Nonempty := hΦ.1 n

/-- The relative left-translation boundary ratios of a Følner sequence tend to `0`. -/
@[to_additive
  /-- The relative left-translation boundary ratios of an additive Følner sequence tend to
  `0`. -/]
theorem IsFolnerSeq.tendsto [DecidableEq G] {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (g : G) :
    Tendsto (fun n ↦ (((g • Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 0) :=
  (isFolnerSeq_iff.mp hΦ).2 g

/-- The `Set.ncard` relative left-translation boundary ratios of a Følner sequence tend to `0`. -/
@[to_additive
  /-- The `Set.ncard` relative left-translation boundary ratios of an additive Følner sequence tend
  to `0`. -/]
theorem IsFolnerSeq.tendsto_ncard {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (g : G) :
    Tendsto (fun n ↦ (((g • (Φ n : Set G)) ∆ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 0) :=
  (isFolnerSeq_iff_ncard.mp hΦ).2 g

/-- Left translates of a left Følner sequence remain a left Følner sequence. -/
@[to_additive /-- Left translates of an additive left Følner sequence remain a left Følner
sequence. -/]
theorem IsFolnerSeq.smul_left [DecidableEq G] {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (h : G) :
    IsFolnerSeq (fun n ↦ h • Φ n) := by
  rw [isFolnerSeq_iff]
  refine ⟨fun n ↦ (hΦ.nonempty n).smul_finset, fun g ↦ (hΦ.tendsto (h⁻¹ * g * h)).congr fun n ↦ ?_⟩
  have hmul : h * (h⁻¹ * g * h) = g * h := by
    rw [← mul_assoc h (h⁻¹ * g) h, ← mul_assoc h h⁻¹ g, mul_inv_cancel, one_mul]
  rw [show (g • (h • Φ n)) ∆ (h • Φ n) = h • (((h⁻¹ * g * h) • Φ n) ∆ Φ n) by
    rw [Finset.smul_finset_symmDiff, smul_smul, smul_smul, hmul], Finset.card_smul_finset,
    Finset.card_smul_finset]

/-- Right-translated sequences `n ↦ (Φ n).image (· * y n)` preserve the left Følner property. -/
@[to_additive /-- Right-translated sequences `n ↦ (Φ n).image (· + y n)` preserve the additive
left Følner property. -/]
theorem IsFolnerSeq.image_mul_right [DecidableEq G] {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (y : ℕ → G) : IsFolnerSeq (fun n ↦ (Φ n).image (· * y n)) := by
  rw [isFolnerSeq_iff]
  refine ⟨fun n ↦ (hΦ.nonempty n).image _, fun g ↦ (hΦ.tendsto g).congr fun n ↦ ?_⟩
  have hinj : Function.Injective (· * y n : G → G) := mul_left_injective (y n)
  have hsmul : g • (Φ n).image (· * y n) = (g • Φ n).image (· * y n) := by
    ext x; simp only [Finset.mem_smul_finset, Finset.mem_image, smul_eq_mul]
    exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨g * s, ⟨s, hs, rfl⟩, mul_assoc g s _⟩,
      by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s * y n, ⟨s, hs, rfl⟩, (mul_assoc g s _).symm⟩⟩
  rw [hsmul, ← Finset.image_symmDiff _ _ hinj, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]

end FolnerSeq

section SeqUpperDensity

private lemma densityTerm_nonneg {G : Type*} (Φ : ℕ → Finset G) (A : Set G) (n : ℕ) :
    0 ≤ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) := by positivity

private lemma densityTerm_le_one {G : Type*} (Φ : ℕ → Finset G) (A : Set G) (n : ℕ) :
    ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) ≤ 1 := by
  by_cases hcard : (Φ n).card = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard))]
    exact_mod_cast (Set.ncard_coe_finset (Φ n)) ▸
      Set.ncard_le_ncard Set.inter_subset_right (Φ n).finite_toSet

private lemma densityTerm_isBoundedUnder {G : Type*} (Φ : ℕ → Finset G) (A : Set G) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ densityTerm_le_one Φ A n⟩

private lemma densityTerm_isCoboundedUnder {G : Type*} (Φ : ℕ → Finset G) (A : Set G) :
    atTop.IsCoboundedUnder (· ≤ ·)
      (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le atTop (x := 0) (fun n ↦ densityTerm_nonneg Φ A n)

private lemma limsup_add_le_of_bdd {u v : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hu1 : ∀ n, u n ≤ 1)
    (hv0 : ∀ n, 0 ≤ v n) (hv1 : ∀ n, v n ≤ 1) :
    Filter.limsup (fun n ↦ u n + v n) atTop ≤
      Filter.limsup u atTop + Filter.limsup v atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ u n + v n) :=
    Filter.isCoboundedUnder_le_of_le atTop fun n ↦ add_nonneg (hu0 n) (hv0 n)
  have h1 : ∀ᶠ n in atTop, u n < Filter.limsup u atTop + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε))
      (Filter.isBoundedUnder_of ⟨1, hu1⟩)
  have h2 : ∀ᶠ n in atTop, v n < Filter.limsup v atTop + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε))
      (Filter.isBoundedUnder_of ⟨1, hv1⟩)
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [h1, h2] with n hn1 hn2
  linarith

/-- Sequential upper density of `A ⊆ G` along `Φ : ℕ → Finset G`. -/
@[to_additive (attr := nolint unusedArguments)
  /-- Sequential upper density of `A ⊆ G` along `Φ : ℕ → Finset G`. -/]
noncomputable def seqUpperDensity {G : Type*} [Group G] (Φ : ℕ → Finset G) (A : Set G) : ℝ :=
  Filter.limsup (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) atTop

/-- Definitional unfolding of `Group.seqUpperDensity`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.seqUpperDensity`. -/]
theorem seqUpperDensity_def {G : Type*} [Group G] (Φ : ℕ → Finset G) (A : Set G) :
    seqUpperDensity Φ A =
      Filter.limsup (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) atTop := rfl

/-- Sequential upper density is nonnegative. -/
@[to_additive /-- Additive sequential upper density is nonnegative. -/]
theorem seqUpperDensity_nonneg {G : Type*} [Group G] (Φ : ℕ → Finset G) (A : Set G) :
    0 ≤ seqUpperDensity Φ A := by
  rw [seqUpperDensity_def]
  exact Filter.le_limsup_of_le (densityTerm_isBoundedUnder Φ A) fun b hb ↦
    let ⟨_, hn⟩ := hb.exists
    (densityTerm_nonneg Φ A _).trans hn

/-- Sequential upper density is at most `1`. -/
@[to_additive /-- Additive sequential upper density is at most `1`. -/]
theorem seqUpperDensity_le_one {G : Type*} [Group G] (Φ : ℕ → Finset G) (A : Set G) :
    seqUpperDensity Φ A ≤ 1 := by
  rw [seqUpperDensity_def]
  exact Filter.limsup_le_of_le (densityTerm_isCoboundedUnder Φ A)
    (Eventually.of_forall fun n ↦ densityTerm_le_one Φ A n)

/-- Sequential upper density is monotone in the subset `A`. -/
@[to_additive /-- Additive sequential upper density is monotone in the subset `A`. -/]
theorem seqUpperDensity_mono {G : Type*} [Group G] (Φ : ℕ → Finset G) {A B : Set G}
    (hAB : A ⊆ B) : seqUpperDensity Φ A ≤ seqUpperDensity Φ B := by
  rw [seqUpperDensity_def, seqUpperDensity_def]
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (densityTerm_isCoboundedUnder Φ A) (densityTerm_isBoundedUnder Φ B)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hAB)
    ((Φ n).finite_toSet.inter_of_right B)

/-- Sequential upper density of the empty set is `0`. -/
@[to_additive (attr := simp) /-- Additive sequential upper density of the empty set is `0`. -/]
theorem seqUpperDensity_empty {G : Type*} [Group G] (Φ : ℕ → Finset G) :
    seqUpperDensity Φ (∅ : Set G) = 0 := by
  rw [seqUpperDensity_def]; simp [Filter.limsup_const]

/-- Sequential upper density of `Set.univ` along a nonempty sequence is `1`. -/
@[to_additive
  /-- Additive sequential upper density of `Set.univ` along a nonempty sequence is `1`. -/]
theorem seqUpperDensity_univ {G : Type*} [Group G] {Φ : ℕ → Finset G}
    (hΦ : ∀ n, (Φ n).Nonempty) : seqUpperDensity Φ (Set.univ : Set G) = 1 := by
  rw [seqUpperDensity_def]
  have hconst : (fun n ↦ (((Set.univ : Set G) ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) =
      fun _ ↦ 1 := funext fun n ↦ by
    rw [Set.univ_inter, Set.ncard_coe_finset, div_self (by exact_mod_cast (hΦ n).card_pos.ne')]
  rw [hconst, Filter.limsup_const]

/-- Finite subadditivity of sequential upper density. -/
@[to_additive /-- Finite subadditivity of additive sequential upper density. -/]
theorem seqUpperDensity_union_le {G : Type*} [Group G] (Φ : ℕ → Finset G) (A B : Set G) :
    seqUpperDensity Φ (A ∪ B) ≤ seqUpperDensity Φ A + seqUpperDensity Φ B := by
  rw [seqUpperDensity_def, seqUpperDensity_def, seqUpperDensity_def]
  have hle : Filter.limsup (fun n ↦ (((A ∪ B) ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ))
      atTop ≤ Filter.limsup (fun n ↦
        ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) +
          ((B ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) atTop := by
    refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
      (densityTerm_isCoboundedUnder Φ (A ∪ B))
      (Filter.isBoundedUnder_of ⟨2, fun n ↦ by
        linarith [densityTerm_le_one Φ A n, densityTerm_le_one Φ B n]⟩)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Set.union_inter_distrib_right]
    exact_mod_cast Set.ncard_union_le _ _
  exact hle.trans (limsup_add_le_of_bdd (densityTerm_nonneg Φ A) (densityTerm_le_one Φ A)
    (densityTerm_nonneg Φ B) (densityTerm_le_one Φ B))

end SeqUpperDensity

section FolnerUpperBanachDensity

variable {G : Type*} [Group G]

variable (G) in
/-- **Sequential upper Banach density** of `A ⊆ G`, defined as the supremum of
`seqUpperDensity Φ A` over all Følner sequences `Φ : ℕ → Finset G`. -/
@[to_additive
  /-- **Additive sequential upper Banach density** of `A ⊆ G`, defined as the supremum of
  `seqUpperDensity Φ A` over all additive Følner sequences `Φ : ℕ → Finset G`. -/]
noncomputable def folnerUpperBanachDensity (A : Set G) : ℝ :=
  sSup {r : ℝ | ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ ∧ r = seqUpperDensity Φ A}

/-- Definitional unfolding of `Group.folnerUpperBanachDensity`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.folnerUpperBanachDensity`. -/]
theorem folnerUpperBanachDensity_def (A : Set G) :
    folnerUpperBanachDensity G A =
      sSup {r : ℝ | ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ ∧ r = seqUpperDensity Φ A} := rfl

@[to_additive]
private lemma bddAbove_folnerUpperBanachDensity_set (A : Set G) :
    BddAbove {r : ℝ | ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ ∧ r = seqUpperDensity Φ A} :=
  ⟨1, fun _ ⟨Φ, _, hr⟩ ↦ hr ▸ seqUpperDensity_le_one Φ A⟩

/-- Sequential upper density along any Følner sequence is at most `folnerUpperBanachDensity`. -/
@[to_additive
  /-- Additive sequential upper density along any Følner sequence is at most
  `AddGroup.folnerUpperBanachDensity`. -/]
theorem seqUpperDensity_le_folnerUpperBanachDensity {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (A : Set G) : seqUpperDensity Φ A ≤ folnerUpperBanachDensity G A :=
  folnerUpperBanachDensity_def (G := G) A ▸
    le_csSup (bddAbove_folnerUpperBanachDensity_set A) ⟨Φ, hΦ, rfl⟩

/-- `folnerUpperBanachDensity G A` is nonnegative. -/
@[to_additive /-- `AddGroup.folnerUpperBanachDensity G A` is nonnegative. -/]
theorem folnerUpperBanachDensity_nonneg (A : Set G) : 0 ≤ folnerUpperBanachDensity G A :=
  folnerUpperBanachDensity_def (G := G) A ▸
    Real.sSup_nonneg fun _ ⟨Φ, _, hr⟩ ↦ hr ▸ seqUpperDensity_nonneg Φ A

/-- `folnerUpperBanachDensity G A` is at most `1`. -/
@[to_additive /-- `AddGroup.folnerUpperBanachDensity G A` is at most `1`. -/]
theorem folnerUpperBanachDensity_le_one (A : Set G) : folnerUpperBanachDensity G A ≤ 1 :=
  folnerUpperBanachDensity_def (G := G) A ▸
    Real.sSup_le (fun _ ⟨Φ, _, hr⟩ ↦ hr ▸ seqUpperDensity_le_one Φ A) zero_le_one

/-- `folnerUpperBanachDensity` is monotone in the subset `A`. -/
@[to_additive /-- `AddGroup.folnerUpperBanachDensity` is monotone in the subset `A`. -/]
theorem folnerUpperBanachDensity_mono {A B : Set G} (hAB : A ⊆ B) :
    folnerUpperBanachDensity G A ≤ folnerUpperBanachDensity G B :=
  folnerUpperBanachDensity_def (G := G) A ▸ Real.sSup_le
    (fun _ ⟨Φ, hΦ, hr⟩ ↦
      hr ▸ (seqUpperDensity_mono Φ hAB).trans (seqUpperDensity_le_folnerUpperBanachDensity hΦ B))
    (folnerUpperBanachDensity_nonneg B)

/-- `folnerUpperBanachDensity` of the empty set is `0`. -/
@[to_additive (attr := simp)
  /-- `AddGroup.folnerUpperBanachDensity` of the empty set is `0`. -/]
theorem folnerUpperBanachDensity_empty : folnerUpperBanachDensity G (∅ : Set G) = 0 :=
  le_antisymm
    (folnerUpperBanachDensity_def (G := G) ∅ ▸
      Real.sSup_nonpos fun _ ⟨Φ, _, hr⟩ ↦ by simp [hr])
    (folnerUpperBanachDensity_nonneg _)

@[to_additive]
private lemma folnerUpperBanachDensity_smul_set_le (g : G) (A : Set G) :
    folnerUpperBanachDensity G (g • A) ≤ folnerUpperBanachDensity G A := by
  classical
  rw [folnerUpperBanachDensity_def]
  refine Real.sSup_le (fun _ ⟨Φ, hΦ, hr⟩ ↦ ?_) (folnerUpperBanachDensity_nonneg A)
  have hΦ' : IsFolnerSeq (fun n ↦ g⁻¹ • Φ n) := hΦ.smul_left g⁻¹
  have hseq : seqUpperDensity Φ (g • A) = seqUpperDensity (fun n ↦ g⁻¹ • Φ n) A := by
    rw [seqUpperDensity_def, seqUpperDensity_def]
    congr 1; funext n
    have hinj : Function.Injective (fun x : G ↦ g⁻¹ • x) := mul_right_injective g⁻¹
    have himg : (fun x : G ↦ g⁻¹ • x) '' (g • A ∩ (Φ n : Set G)) =
        A ∩ ((g⁻¹ • Φ n : Finset G) : Set G) := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem,
        Finset.mem_coe, Finset.mem_smul_finset]
      exact ⟨by rintro ⟨y, ⟨hyA, hyΦ⟩, rfl⟩; exact ⟨hyA, y, hyΦ, rfl⟩,
        by rintro ⟨hxA, y, hyΦ, rfl⟩; exact ⟨y, ⟨by simpa using hxA, hyΦ⟩, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ hinj, Finset.card_smul_finset]
  exact hr ▸ hseq ▸ seqUpperDensity_le_folnerUpperBanachDensity hΦ' A

/-- Left-translation invariance of `Group.folnerUpperBanachDensity`. -/
@[to_additive /-- Left-translation invariance of `AddGroup.folnerUpperBanachDensity`. -/]
theorem folnerUpperBanachDensity_smul_set (g : G) (A : Set G) :
    folnerUpperBanachDensity G (g • A) = folnerUpperBanachDensity G A :=
  le_antisymm (folnerUpperBanachDensity_smul_set_le g A)
    (by simpa [inv_smul_smul] using folnerUpperBanachDensity_smul_set_le g⁻¹ (g • A))

end FolnerUpperBanachDensity

end Group

/-! ### 2. Bridge between `Group.folnerUpperBanachDensity` and `MulAction.upperBanachDensity` -/

namespace Group

section BridgeToUpperBanachDensity

variable {G : Type*} [Group G]

/-- Along any Følner sequence, every finite test `(K, ε)` holds eventually as a `IsFoelnerShape`. -/
theorem IsFolnerSeq.eventually_isFoelnerShape {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, MulAction.IsFoelnerShape K ε (Φ n) := by
  classical
  have hall : ∀ᶠ n in atTop, ∀ g ∈ K,
      (((g • Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ) < ε :=
    (Filter.eventually_all_finset K).2 fun g _ ↦ (hΦ.tendsto g).eventually (gt_mem_nhds hε)
  filter_upwards [hall] with n hn
  rw [MulAction.isFoelnerShape_iff_card_symmDiff]
  intro g hg
  exact (div_lt_iff₀ (Nat.cast_pos.2 (hΦ.nonempty n).card_pos)).1 (hn g hg)

/-- Along any Følner sequence, every finite `(K, ε)`-invariance test holds eventually. -/
theorem IsFolnerSeq.eventually_isFolnerInvariant {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsFolnerInvariant K ε (Φ n) := by
  let m : ℝ := max (K.card : ℝ) 1
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hΦ.eventually_isFoelnerShape K (ε := 2 * ε / m) (by positivity)] with n hn
  refine (hn.isFolnerInvariant (hΦ.nonempty n)).mono_eps ?_
  calc (K.card : ℝ) * (2 * ε / m) / 2 ≤ m * (2 * ε / m) / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by norm_num)
    _ = ε := by field_simp [hm.ne']

/-- On any infinite group, the cardinalities of a Følner sequence tend to `∞`. -/
theorem IsFolnerSeq.tendsto_card_atTop [Infinite G] {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) :
    Tendsto (fun n ↦ (Φ n).card) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨K, hKcard⟩ := Infinite.exists_subset_card_eq G (max 1 M)
  have hKne : K.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (hΦ.eventually_isFolnerInvariant K (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := (hN n hn).card_le_of_le_one hKne (by norm_num)
  omega

/-- Every finite subset of an infinite group has sequential upper Banach density `0`. -/
theorem folnerUpperBanachDensity_eq_zero_of_finite [Infinite G] {A : Set G} (hA : A.Finite) :
    folnerUpperBanachDensity G A = 0 := by
  refine le_antisymm ?_ (folnerUpperBanachDensity_nonneg A)
  rw [folnerUpperBanachDensity_def]
  refine Real.sSup_nonpos fun _ ⟨Φ, hΦ, hr⟩ ↦ ?_
  have hzero : Tendsto (fun n ↦ (A.ncard : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hΦ.tendsto_card_atTop)
  have hlim : Tendsto (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ densityTerm_nonneg Φ A n) (fun n ↦ ?_) hzero
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hA
  rw [hr, seqUpperDensity_def, hlim.limsup_eq]

private lemma orbitDensity_one_eq_ncard_div (A : Set G) (S : Finset G) :
    MulAction.orbitDensity G A S (1 : G) = ((A ∩ (S : Set G)).ncard : ℝ) / (S.card : ℝ) := by
  have hfree : ∀ (g x : G), g • x = x → g = 1 := fun g x h ↦ by simpa [smul_eq_mul] using h
  rw [MulAction.orbitDensity_eq_ncard_inter_div hfree]
  have himg : (S : Set G) • ({1} : Set G) = (S : Set G) := by ext x; simp
  rw [himg]

/-- Along any Følner sequence, sequential upper density is bounded above by
`MulAction.upperBanachDensity`. -/
theorem seqUpperDensity_le_upperBanachDensity {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (A : Set G) : seqUpperDensity Φ A ≤ MulAction.upperBanachDensity G A := by
  classical
  rw [MulAction.upperBanachDensity_def]
  refine le_csInf ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩ ?_
  rintro _ ⟨F₁, hF₁, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [seqUpperDensity_def]
  refine Filter.limsup_le_of_le (densityTerm_isCoboundedUnder Φ A) ?_
  filter_upwards [hΦ.eventually_isFolnerInvariant (insert 1 F₁) hε] with n hn
  rw [← orbitDensity_one_eq_ncard_div]
  exact (MulAction.orbitDensity_lt_upperBanachDensityOn_add A hF₁ hn 1).le

/-- Sequential upper Banach density is always bounded above by `MulAction.upperBanachDensity`. -/
theorem folnerUpperBanachDensity_le_upperBanachDensity (A : Set G) :
    folnerUpperBanachDensity G A ≤ MulAction.upperBanachDensity G A := by
  rw [folnerUpperBanachDensity_def]
  exact Real.sSup_le (fun _ ⟨Φ, hΦ, hr⟩ ↦ hr ▸ seqUpperDensity_le_upperBanachDensity hΦ A)
    (MulAction.upperBanachDensity_nonneg A)

section AmenableCountable

variable [Countable G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]

/-- Every subset of a countable discrete amenable group admits a Følner sequence whose densities
converge to `MulAction.upperBanachDensity G A`. -/
theorem exists_isFolnerSeq_tendsto_density_eq_upperBanachDensity (A : Set G) :
    ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ ∧
      Tendsto (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 (MulAction.upperBanachDensity G A)) := by
  classical
  obtain ⟨S, hSne, hS⟩ :=
    TauCeti.hasFoelnerSets_iff_exists_seq.1 (TauCeti.Amenable.hasFoelnerSets (G := G))
  have hS_seq : IsFolnerSeq S := isFolnerSeq_iff.2 ⟨hSne, hS⟩
  have hchoose : ∀ n : ℕ, ∃ y : G,
      MulAction.upperBanachDensityOn G A (S n) - 1 / ((n : ℝ) + 1) <
        MulAction.orbitDensity G A (S n) y := fun n ↦ by
    have hlt : MulAction.upperBanachDensityOn G A (S n) - 1 / ((n : ℝ) + 1) <
        sSup (Set.range (MulAction.orbitDensity G A (S n))) := by
      rw [← MulAction.upperBanachDensityOn_def]
      exact sub_lt_self _ (by positivity)
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
    exact ⟨y, hy⟩
  choose y hy using hchoose
  let Φ : ℕ → Finset G := fun n ↦ (S n).image (· * y n)
  have horb_eq : ∀ n : ℕ,
      ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) =
        MulAction.orbitDensity G A (S n) (y n) := fun n ↦ by
    have hinj : Function.Injective (· * y n : G → G) := mul_left_injective (y n)
    have hfree : ∀ (g x : G), g • x = x → g = 1 := fun g x h ↦ by simpa [smul_eq_mul] using h
    rw [MulAction.orbitDensity_eq_ncard_inter_div hfree]
    have himg : ((S n : Set G) • ({y n} : Set G)) = (Φ n : Set G) := by
      ext z
      simp only [Φ, Finset.mem_coe, Finset.mem_image, smul_eq_mul]
      constructor
      · rintro ⟨s, hs, b, hb, rfl⟩; rw [Set.mem_singleton_iff] at hb; exact ⟨s, hs, hb ▸ rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, y n, Set.mem_singleton _, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hinj]
  refine ⟨Φ, hS_seq.image_mul_right y, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, δ, hδ, hK⟩ :=
    MulAction.exists_isFolnerInvariant_orbitDensity_lt_of_upperBanachDensity_lt (G := G) A
      (lt_add_of_pos_right (MulAction.upperBanachDensity G A) hε)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hS_seq.eventually_isFolnerInvariant K hδ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
  refine ⟨max N₁ (N₂ + 1), fun n hn ↦ ?_⟩
  rw [horb_eq n, Real.dist_eq, abs_lt]
  have hupper : MulAction.orbitDensity G A (S n) (y n) <
      MulAction.upperBanachDensity G A + ε :=
    hK (hN₁ n (le_of_max_le_left hn)) (y n)
  have hinv : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
    have hN2n : (N₂ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ ((le_of_max_le_right hn).trans' (Nat.le_succ N₂))
    exact (one_div_le_one_div_of_le (by positivity) hN2n).trans_lt
      (by simpa [one_div] using hN₂)
  have hlower : MulAction.upperBanachDensity G A - ε <
      MulAction.orbitDensity G A (S n) (y n) := by
    have h1 := MulAction.upperBanachDensity_le_upperBanachDensityOn (G := G) A (hSne n)
    linarith [hy n]
  exact ⟨by linarith, by linarith⟩

/-- On a countable discrete amenable group, `Group.folnerUpperBanachDensity` coincides with
`MulAction.upperBanachDensity`. -/
theorem folnerUpperBanachDensity_eq_upperBanachDensity (A : Set G) :
    folnerUpperBanachDensity G A = MulAction.upperBanachDensity G A := by
  refine le_antisymm (folnerUpperBanachDensity_le_upperBanachDensity A) ?_
  obtain ⟨Φ, hΦ, hlim⟩ := exists_isFolnerSeq_tendsto_density_eq_upperBanachDensity A
  have hseq : seqUpperDensity Φ A = MulAction.upperBanachDensity G A := by
    rw [seqUpperDensity_def]; exact hlim.limsup_eq
  exact hseq ▸ seqUpperDensity_le_folnerUpperBanachDensity hΦ A

/-- `Group.folnerUpperBanachDensity G Set.univ = 1` on countable discrete amenable groups. -/
theorem folnerUpperBanachDensity_univ :
    folnerUpperBanachDensity G (Set.univ : Set G) = 1 := by
  rw [folnerUpperBanachDensity_eq_upperBanachDensity, MulAction.upperBanachDensity_univ]

/-- Finite subadditivity of `Group.folnerUpperBanachDensity` on countable discrete amenable
groups. -/
theorem folnerUpperBanachDensity_union_le (A B : Set G) :
    folnerUpperBanachDensity G (A ∪ B) ≤
      folnerUpperBanachDensity G A + folnerUpperBanachDensity G B := by
  simp_rw [folnerUpperBanachDensity_eq_upperBanachDensity]
  exact MulAction.upperBanachDensity_union_le A B

end AmenableCountable

end BridgeToUpperBanachDensity

end Group

/-! ### 3. Equivalence transfer and exhausting finite subgroups -/

section EquivAndSubgroup

@[to_additive]
private lemma mulEquiv_image_smul_set {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (g : G) (S : Set G) : e '' (g • S) = e g • (e '' S) := by
  ext y
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, (map_mul e g x).symm⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g * x, ⟨x, hx, rfl⟩, map_mul e g x⟩⟩

@[to_additive]
private lemma coe_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Finset G) :
    ((S.map e.toEmbedding : Finset H) : Set H) = e '' (S : Set G) := by
  ext y; simp

/-- A group isomorphism preserves Følner sequences via `Finset.map`. -/
@[to_additive /-- An additive group isomorphism preserves additive Følner sequences via
`Finset.map`. -/]
theorem MulEquiv.isFolnerSeq_map {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {Φ : ℕ → Finset G} :
    Group.IsFolnerSeq (fun n ↦ (Φ n).map e.toEmbedding) ↔ Group.IsFolnerSeq Φ := by
  simp_rw [Group.isFolnerSeq_iff_ncard]
  refine and_congr (forall_congr' fun n ↦ Finset.map_nonempty) ⟨fun h g ↦ ?_, fun h y ↦ ?_⟩
  · refine (h (e g)).congr fun n ↦ ?_
    rw [coe_map_mulEquiv, Finset.card_map, ← mulEquiv_image_smul_set e g (Φ n : Set G),
      ← Set.image_symmDiff e.injective, Set.ncard_image_of_injective _ e.injective]
  · refine (h (e.symm y)).congr fun n ↦ ?_
    rw [coe_map_mulEquiv, Finset.card_map]
    have hsmul : y • (e '' (Φ n : Set G)) = e '' (e.symm y • (Φ n : Set G)) := by
      rw [mulEquiv_image_smul_set, e.apply_symm_apply]
    rw [hsmul, ← Set.image_symmDiff e.injective, Set.ncard_image_of_injective _ e.injective]

/-- A group isomorphism preserves sequential upper density via `Finset.map`. -/
@[to_additive /-- An additive group isomorphism preserves additive sequential upper density via
`Finset.map`. -/]
theorem MulEquiv.seqUpperDensity_map {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (Φ : ℕ → Finset G) (A : Set G) :
    Group.seqUpperDensity (fun n ↦ (Φ n).map e.toEmbedding) (e '' A) =
      Group.seqUpperDensity Φ A := by
  rw [Group.seqUpperDensity_def, Group.seqUpperDensity_def]
  congr 1; funext n
  rw [coe_map_mulEquiv, Finset.card_map, ← Set.image_inter e.injective,
    Set.ncard_image_of_injective _ e.injective]

@[to_additive add_folnerUpperBanachDensity_image_le]
private lemma folnerUpperBanachDensity_image_le {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (A : Set G) :
    Group.folnerUpperBanachDensity H (e '' A) ≤ Group.folnerUpperBanachDensity G A := by
  rw [Group.folnerUpperBanachDensity_def]
  refine Real.sSup_le (fun _ ⟨Ψ, hΨ, hr⟩ ↦ ?_) (Group.folnerUpperBanachDensity_nonneg A)
  let Φ : ℕ → Finset G := fun n ↦ (Ψ n).map e.symm.toEmbedding
  have hΦ : Group.IsFolnerSeq Φ := (e.symm.isFolnerSeq_map).2 hΨ
  have hback : (fun n ↦ (Φ n).map e.toEmbedding) = Ψ := by funext n; ext y; simp [Φ]
  have hseq : Group.seqUpperDensity Ψ (e '' A) = Group.seqUpperDensity Φ A := by
    rw [← hback, e.seqUpperDensity_map]
  exact hr ▸ hseq ▸ Group.seqUpperDensity_le_folnerUpperBanachDensity hΦ A

/-- Transfer of `Group.folnerUpperBanachDensity` along `MulEquiv` images. -/
@[to_additive /-- Transfer of `AddGroup.folnerUpperBanachDensity` along `AddEquiv` images. -/]
theorem MulEquiv.folnerUpperBanachDensity_image {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (A : Set G) :
    Group.folnerUpperBanachDensity H (e '' A) = Group.folnerUpperBanachDensity G A :=
  le_antisymm (folnerUpperBanachDensity_image_le e A)
    (by simpa [Set.image_image] using folnerUpperBanachDensity_image_le e.symm (e '' A))

/-- Transfer of `Group.folnerUpperBanachDensity` along `MulEquiv` preimages. -/
@[to_additive /-- Transfer of `AddGroup.folnerUpperBanachDensity` along `AddEquiv` preimages. -/]
theorem MulEquiv.folnerUpperBanachDensity_preimage {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (B : Set H) :
    Group.folnerUpperBanachDensity G (e ⁻¹' B) = Group.folnerUpperBanachDensity H B := by
  have himg : e '' (e ⁻¹' B) = B := e.surjective.image_preimage B
  rw [← e.folnerUpperBanachDensity_image (e ⁻¹' B), himg]

/-- An increasing sequence of finite subgroups whose supremum is `⊤` forms a Følner sequence. -/
@[to_additive
  /-- An increasing sequence of finite additive subgroups whose supremum is `⊤` forms an
  additive Følner sequence. -/]
theorem Subgroup.isFolnerSeq_of_monotone_iSup_eq_top {G : Type*} [Group G]
    {H : ℕ → Subgroup G} (hmono : Monotone H) (hfin : ∀ n, (H n : Set G).Finite)
    (hsup : ⨆ n, H n = ⊤) :
    Group.IsFolnerSeq (fun n ↦ (hfin n).toFinset) := by
  classical
  rw [Group.isFolnerSeq_iff]
  refine ⟨fun n ↦ ⟨1, (hfin n).mem_toFinset.2 (H n).one_mem⟩, fun g ↦ ?_⟩
  have hg_mem : g ∈ ⨆ n, H n := hsup ▸ Subgroup.mem_top g
  obtain ⟨N, hN⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).1 hg_mem
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hgHn : g ∈ H n := hmono hn hN
  have hsmul : g • (hfin n).toFinset = (hfin n).toFinset := by
    ext x
    simp only [Finset.mem_smul_finset, Set.Finite.mem_toFinset, SetLike.mem_coe, smul_eq_mul]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact (H n).mul_mem hgHn hy,
      fun hx ↦ ⟨g⁻¹ * x, (H n).mul_mem ((H n).inv_mem hgHn) hx, mul_inv_cancel_left g x⟩⟩
  simp [hsmul]

end EquivAndSubgroup

/-! ### 4. `AddCommGroup` Følner density calculus -/

namespace AddCommGroup

open AddGroup

section AddCommGroupDensity

private lemma coe_map_ofAdd {G : Type*} (S : Finset G) :
    ((S.map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩ :
        Finset (Multiplicative G)) : Set (Multiplicative G)) =
      Multiplicative.ofAdd '' (S : Set G) := by ext y; simp

private lemma smul_image_ofAdd {G : Type*} [AddGroup G] (g : G) (S : Set G) :
    Multiplicative.ofAdd g • (Multiplicative.ofAdd '' S) = Multiplicative.ofAdd '' (g +ᵥ S) := by
  ext y; simp only [Set.mem_smul_set, Set.mem_image, Set.mem_vadd_set, smul_eq_mul, vadd_eq_add]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g + x, ⟨x, hx, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Multiplicative.ofAdd x, ⟨x, hx, rfl⟩, rfl⟩⟩

private lemma addGroup_isFolnerSeq_iff_multiplicative {G : Type*} [AddGroup G]
    {Φ : ℕ → Finset G} :
    AddGroup.IsFolnerSeq Φ ↔
      Group.IsFolnerSeq
        (fun n ↦ (Φ n).map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩) := by
  rw [AddGroup.isFolnerSeq_iff_ncard, Group.isFolnerSeq_iff_ncard]
  refine and_congr (forall_congr' fun n ↦ Finset.map_nonempty.symm) ⟨fun h m ↦ ?_, fun h g ↦ ?_⟩
  · refine (h m.toAdd).congr fun n ↦ ?_
    have hm : m = Multiplicative.ofAdd m.toAdd := rfl
    rw [coe_map_ofAdd, Finset.card_map, hm, smul_image_ofAdd,
      ← Set.image_symmDiff Multiplicative.ofAdd.injective,
      Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, toAdd_ofAdd]
  · refine (h (Multiplicative.ofAdd g)).congr fun n ↦ ?_
    rw [coe_map_ofAdd, Finset.card_map, smul_image_ofAdd,
      ← Set.image_symmDiff Multiplicative.ofAdd.injective,
      Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective]

private lemma addGroup_seqUpperDensity_eq_multiplicative {G : Type*} [AddGroup G]
    (Φ : ℕ → Finset G) (A : Set G) :
    AddGroup.seqUpperDensity Φ A =
      Group.seqUpperDensity
        (fun n ↦ (Φ n).map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩)
        (Multiplicative.ofAdd '' A) := by
  rw [AddGroup.seqUpperDensity_def, Group.seqUpperDensity_def]; congr 1; funext n
  rw [coe_map_ofAdd, Finset.card_map, ← Set.image_inter Multiplicative.ofAdd.injective,
    Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective]

private lemma addGroup_folnerUpperBanachDensity_eq_multiplicative {G : Type*} [AddGroup G]
    (A : Set G) :
    AddGroup.folnerUpperBanachDensity G A =
      Group.folnerUpperBanachDensity (Multiplicative G) (Multiplicative.ofAdd '' A) := by
  rw [AddGroup.folnerUpperBanachDensity_def, Group.folnerUpperBanachDensity_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨Φ, hΦ, hr⟩ ↦ ⟨_, addGroup_isFolnerSeq_iff_multiplicative.1 hΦ,
      hr.trans (addGroup_seqUpperDensity_eq_multiplicative Φ A)⟩, ?_⟩
  rintro ⟨Ψ, hΨ, rfl⟩
  let Φ : ℕ → Finset G := fun n ↦ (Ψ n).map ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩
  have hmap : (fun n ↦ (Φ n).map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩) = Ψ := by
    funext n; ext m; simp [Φ]
  refine ⟨Φ, addGroup_isFolnerSeq_iff_multiplicative.2 (hmap ▸ hΨ), ?_⟩
  rw [addGroup_seqUpperDensity_eq_multiplicative Φ A, hmap]

private lemma mulAction_upperBanachDensity_multiplicative_image {G : Type*} [AddGroup G]
    (A : Set G) :
    MulAction.upperBanachDensity (Multiplicative G) (Multiplicative.ofAdd '' A) =
      MulAction.upperBanachDensity (Multiplicative G) A := by
  have horb : ∀ (F : Finset (Multiplicative G)) (y : G),
      MulAction.orbitDensity (Multiplicative G) (Multiplicative.ofAdd '' A) F
          (Multiplicative.ofAdd y) =
        MulAction.orbitDensity (Multiplicative G) A F y := fun F y ↦ by
    rw [MulAction.orbitDensity_def, MulAction.orbitDensity_def]; congr 3; ext m
    change m ∈ F ∧ Multiplicative.ofAdd (m • y) ∈ Multiplicative.ofAdd '' A ↔ m ∈ F ∧ m • y ∈ A
    rw [Multiplicative.ofAdd.injective.mem_set_image]
  have hOn : ∀ F : Finset (Multiplicative G),
      MulAction.upperBanachDensityOn (Multiplicative G) (Multiplicative.ofAdd '' A) F =
        MulAction.upperBanachDensityOn (Multiplicative G) A F := fun F ↦ by
    rw [MulAction.upperBanachDensityOn_def, MulAction.upperBanachDensityOn_def]; congr 1; ext r
    simp only [Set.mem_range]
    exact ⟨by rintro ⟨m, rfl⟩; exact ⟨m.toAdd, (horb F m.toAdd).symm⟩,
      by rintro ⟨y, rfl⟩; exact ⟨Multiplicative.ofAdd y, horb F y⟩⟩
  rw [MulAction.upperBanachDensity_def, MulAction.upperBanachDensity_def]; simp_rw [hOn]

/-- Every finite subset of an infinite additive group has sequential upper Banach density `0`. -/
theorem _root_.AddGroup.folnerUpperBanachDensity_eq_zero_of_finite {G : Type*} [AddGroup G]
    [Infinite G] {A : Set G} (hA : A.Finite) :
    AddGroup.folnerUpperBanachDensity G A = 0 := by
  have _ : Infinite (Multiplicative G) :=
    Infinite.of_surjective Multiplicative.toAdd Multiplicative.toAdd.surjective
  rw [addGroup_folnerUpperBanachDensity_eq_multiplicative]
  exact Group.folnerUpperBanachDensity_eq_zero_of_finite (hA.image Multiplicative.ofAdd)

/-- For a countable abelian group `G`, `AddGroup.folnerUpperBanachDensity G A` coincides with
`MulAction.upperBanachDensity (Multiplicative G) A`. -/
theorem folnerUpperBanachDensity_eq_upperBanachDensity {G : Type*} [AddCommGroup G] [Countable G]
    (A : Set G) :
    folnerUpperBanachDensity G A = MulAction.upperBanachDensity (Multiplicative G) A := by
  let _ : TopologicalSpace (Multiplicative G) := ⊥
  have _ : DiscreteTopology (Multiplicative G) := ⟨rfl⟩
  have _ : Countable (Multiplicative G) := inferInstanceAs (Countable G)
  rw [addGroup_folnerUpperBanachDensity_eq_multiplicative,
    Group.folnerUpperBanachDensity_eq_upperBanachDensity,
    mulAction_upperBanachDensity_multiplicative_image]

/-- Every subset of a countable abelian group admits an additive Følner sequence whose densities
converge to `AddGroup.folnerUpperBanachDensity G A`. -/
theorem exists_isFolnerSeq_tendsto_density_eq_folnerUpperBanachDensity {G : Type*}
    [AddCommGroup G] [Countable G] (A : Set G) :
    ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ ∧
      Tendsto (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 (folnerUpperBanachDensity G A)) := by
  let _ : TopologicalSpace (Multiplicative G) := ⊥
  have _ : DiscreteTopology (Multiplicative G) := ⟨rfl⟩
  have _ : Countable (Multiplicative G) := inferInstanceAs (Countable G)
  obtain ⟨Ψ, hΨ, hlim⟩ := Group.exists_isFolnerSeq_tendsto_density_eq_upperBanachDensity
    (G := Multiplicative G) (Multiplicative.ofAdd '' A)
  let Φ : ℕ → Finset G := fun n ↦ (Ψ n).map ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩
  have hmap : (fun n ↦ (Φ n).map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩) = Ψ := by
    funext n; ext m; simp [Φ]
  refine ⟨Φ, addGroup_isFolnerSeq_iff_multiplicative.2 (hmap ▸ hΨ), ?_⟩
  have heq : (fun n ↦ ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) =
      fun n ↦ (((Multiplicative.ofAdd '' A) ∩ (Ψ n : Set (Multiplicative G))).ncard : ℝ) /
        ((Ψ n).card : ℝ) := by
    funext n
    have himg : Multiplicative.ofAdd '' (Φ n : Set G) = (Ψ n : Set (Multiplicative G)) := by
      ext m; simp [Φ]
    rw [← himg, ← Set.image_inter Multiplicative.ofAdd.injective,
      Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective]; simp [Φ]
  rw [heq, folnerUpperBanachDensity_eq_upperBanachDensity,
    ← mulAction_upperBanachDensity_multiplicative_image]
  exact hlim

/-- `AddGroup.folnerUpperBanachDensity G Set.univ = 1` for every countable abelian group `G`. -/
@[simp]
theorem folnerUpperBanachDensity_univ (G : Type*) [AddCommGroup G] [Countable G] :
    folnerUpperBanachDensity G (Set.univ : Set G) = 1 := by
  rw [folnerUpperBanachDensity_eq_upperBanachDensity, MulAction.upperBanachDensity_univ]

/-- Finite subadditivity of `AddGroup.folnerUpperBanachDensity` on countable abelian groups. -/
theorem folnerUpperBanachDensity_union_le {G : Type*} [AddCommGroup G] [Countable G]
    (A B : Set G) :
    folnerUpperBanachDensity G (A ∪ B) ≤
      folnerUpperBanachDensity G A + folnerUpperBanachDensity G B := by
  let _ : TopologicalSpace (Multiplicative G) := ⊥
  have _ : DiscreteTopology (Multiplicative G) := ⟨rfl⟩
  simp_rw [folnerUpperBanachDensity_eq_upperBanachDensity]
  exact MulAction.upperBanachDensity_union_le A B

/-- Invariance of `AddGroup.folnerUpperBanachDensity` under `A - {g}`. -/
theorem folnerUpperBanachDensity_sub_singleton {G : Type*} [AddCommGroup G] (A : Set G) (g : G) :
    folnerUpperBanachDensity G (A - ({g} : Set G)) = folnerUpperBanachDensity G A := by
  have heq : A - ({g} : Set G) = (-g) +ᵥ A := by
    ext x; simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨by rintro ⟨a, ha, _, rfl, rfl⟩; exact ⟨a, ha, by abel⟩,
      by rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, g, rfl, by abel⟩⟩
  rw [heq, AddGroup.folnerUpperBanachDensity_vadd_set]

/-- **Finite-window hitting bound**: for every countable abelian group `G`, finite window
`F : Finset G`, and subset `A : Set G`, there exists a translate `g : G` such that
`folnerUpperBanachDensity G A * |F| ≤ |(A - {g}) ∩ F|`. -/
theorem exists_sub_inter_finset_card_ge_mul_folnerUpperBanachDensity {G : Type*}
    [AddCommGroup G] [Countable G] (F : Finset G) (A : Set G) :
    ∃ g : G, folnerUpperBanachDensity G A * (F.card : ℝ) ≤
      (((A - ({g} : Set G)) ∩ (F : Set G)).ncard : ℝ) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨0, by simp⟩
  classical
  let countFn : G → ℕ := fun g ↦ ((A - ({g} : Set G)) ∩ (F : Set G)).ncard
  have hrange_fin : (Set.range countFn).Finite :=
    (Set.finite_Iic F.card).subset fun _ ⟨g, hg⟩ ↦ hg ▸
      (Set.ncard_le_ncard Set.inter_subset_right F.finite_toSet).trans_eq (Set.ncard_coe_finset F)
  obtain ⟨m, hm_mem, hm_max⟩ := hrange_fin.toFinset.exists_max_image id
    (hrange_fin.toFinset_nonempty.2 (Set.range_nonempty countFn))
  obtain ⟨g₀, hg₀⟩ := hrange_fin.mem_toFinset.1 hm_mem
  let M : Finset (Multiplicative G) := F.image Multiplicative.ofAdd
  have hM : M.Nonempty := hF.image _
  have hM_card : M.card = F.card := Finset.card_image_of_injective F Multiplicative.ofAdd.injective
  have horb_le : ∀ g : G,
      MulAction.orbitDensity (Multiplicative G) A M g ≤ (m : ℝ) / (F.card : ℝ) := fun g ↦ by
    rw [MulAction.orbitDensity_def, hM_card]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have himg : Multiplicative.toAdd '' {k : Multiplicative G | k ∈ M ∧ k • g ∈ A} =
        (A - ({g} : Set G)) ∩ (F : Set G) := by
      ext f; simp only [M, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_image, Set.mem_inter_iff,
        Set.mem_sub, Set.mem_singleton_iff, Finset.mem_coe]
      constructor
      · rintro ⟨k, ⟨⟨f', hf', rfl⟩, hkg⟩, rfl⟩
        exact ⟨⟨f' + g, hkg, g, rfl, add_sub_cancel_right f' g⟩, hf'⟩
      · rintro ⟨⟨a, ha, b, hb, rfl⟩, hf⟩
        refine ⟨Multiplicative.ofAdd (a - b), ⟨⟨a - b, hf, rfl⟩, ?_⟩, rfl⟩
        change (a - b) + g ∈ A
        rw [← hb, sub_add_cancel]; exact ha
    have hnc : {k : Multiplicative G | k ∈ M ∧ k • g ∈ A}.ncard = countFn g := by
      dsimp [countFn]; rw [← himg, Set.ncard_image_of_injective _ Multiplicative.toAdd.injective]
    rw [hnc]; exact_mod_cast hm_max (countFn g) (hrange_fin.mem_toFinset.2 ⟨g, rfl⟩)
  have hle_on : MulAction.upperBanachDensityOn (Multiplicative G) A M ≤ (m : ℝ) / (F.card : ℝ) := by
    rw [MulAction.upperBanachDensityOn_def]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨g, rfl⟩; exact horb_le g
  have hdens : folnerUpperBanachDensity G A ≤ (m : ℝ) / (F.card : ℝ) := by
    rw [folnerUpperBanachDensity_eq_upperBanachDensity]
    exact (MulAction.upperBanachDensity_le_upperBanachDensityOn A hM).trans hle_on
  refine ⟨g₀, ?_⟩; change _ ≤ (countFn g₀ : ℝ); rw [hg₀]
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hF.card_pos
  exact (mul_le_mul_of_nonneg_right hdens hFpos.le).trans_eq (div_mul_cancel₀ _ hFpos.ne')

end AddCommGroupDensity

/-!
### 5. Bohr neighborhoods, piecewise Bohr sets, piecewise syndeticity, and Bohr compactification
-/

section BohrNbhdAndPiecewise

/-- A subset `B ⊆ G` is a **Bohr neighborhood at `g : G`** if `Bohr.toBohr '' B` is a neighborhood
of `Bohr.toBohr g` in `Bohr G`. -/
def IsBohrNbhdAt {G : Type*} [AddCommGroup G] (g : G) (B : Set G) : Prop :=
  Bohr.toBohr '' B ∈ 𝓝 (Bohr.toBohr g)

/-- Definitional unfolding of `AddCommGroup.IsBohrNbhdAt`. -/
theorem isBohrNbhdAt_def {G : Type*} [AddCommGroup G] (g : G) (B : Set G) :
    IsBohrNbhdAt g B = (Bohr.toBohr '' B ∈ 𝓝 (Bohr.toBohr g)) := rfl

/-- Characterization of `AddCommGroup.IsBohrNbhdAt`. -/
@[simp, grind =]
theorem isBohrNbhdAt_iff {G : Type*} [AddCommGroup G] {g : G} {B : Set G} :
    IsBohrNbhdAt g B ↔ Bohr.toBohr '' B ∈ 𝓝 (Bohr.toBohr g) := Iff.rfl

/-- Open-set characterization of `AddCommGroup.IsBohrNbhdAt`. -/
theorem isBohrNbhdAt_iff_exists_isOpen {G : Type*} [AddCommGroup G] {g : G} {B : Set G} :
    IsBohrNbhdAt g B ↔
      ∃ U : Set (Bohr G), IsOpen U ∧ Bohr.toBohr g ∈ U ∧ Bohr.toBohr ⁻¹' U ⊆ B := by
  rw [isBohrNbhdAt_iff, mem_nhds_iff]
  refine ⟨fun ⟨U, hUB, hUopen, hgU⟩ ↦ ⟨U, hUopen, hgU, fun x hx ↦ ?_⟩,
    fun ⟨U, hUopen, hgU, hUB⟩ ↦ ⟨U, fun x hx ↦ ⟨Bohr.ofBohr x, hUB (by simpa using hx), by simp⟩,
      hUopen, hgU⟩⟩
  obtain ⟨y, hy, hyx⟩ := hUB hx
  exact Bohr.toBohr.injective hyx ▸ hy

/-- If `B` is a Bohr neighborhood at `g`, then `g ∈ B`. -/
theorem IsBohrNbhdAt.mem {G : Type*} [AddCommGroup G] {g : G} {B : Set G}
    (hB : IsBohrNbhdAt g B) : g ∈ B := by
  obtain ⟨x, hx, hgx⟩ := mem_of_mem_nhds (isBohrNbhdAt_iff.mp hB)
  exact Bohr.toBohr.injective hgx ▸ hx

/-- `IsBohrNbhdAt g` is monotone in `B`. -/
theorem IsBohrNbhdAt.mono {G : Type*} [AddCommGroup G] {g : G} {B₁ B₂ : Set G}
    (hsub : B₁ ⊆ B₂) (h : IsBohrNbhdAt g B₁) : IsBohrNbhdAt g B₂ :=
  Filter.mem_of_superset h (Set.image_mono hsub)

/-- Left translation shifts the basepoint of `IsBohrNbhdAt`. -/
theorem IsBohrNbhdAt.vadd_set {G : Type*} [AddCommGroup G] {g : G} {B : Set G}
    (hB : IsBohrNbhdAt g B) (a : G) : IsBohrNbhdAt (a + g) (a +ᵥ B) := by
  rw [isBohrNbhdAt_iff] at hB ⊢
  have himg : Bohr.toBohr '' (a +ᵥ B) = Bohr.toBohr a +ᵥ (Bohr.toBohr '' B) := by
    ext x; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨Bohr.toBohr b, ⟨b, hb, rfl⟩, (map_add _ a b).symm⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨b, hb, rfl⟩, map_add _ a b⟩
  rw [himg, map_add]
  refine Filter.mem_of_superset
    ((Homeomorph.addLeft (Bohr.toBohr a)).isOpenMap.image_mem_nhds hB) fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := hx; exact Set.mem_vadd_set.2 ⟨y, hy, hyx⟩

/-- `Set.univ` is a Bohr neighborhood at any point `g : G`. -/
theorem isBohrNbhdAt_univ {G : Type*} [AddCommGroup G] (g : G) :
    IsBohrNbhdAt g (Set.univ : Set G) := by
  rw [isBohrNbhdAt_iff, Set.image_univ, Bohr.toBohr.surjective.range_eq]; exact Filter.univ_mem

/-- A subset `B ⊆ G` is a **Bohr neighborhood** if it is a Bohr neighborhood at some `g : G`. -/
def IsBohrNbhd {G : Type*} [AddCommGroup G] (B : Set G) : Prop := ∃ g : G, IsBohrNbhdAt g B

/-- Definitional unfolding of `AddCommGroup.IsBohrNbhd`. -/
theorem isBohrNbhd_def {G : Type*} [AddCommGroup G] (B : Set G) :
    IsBohrNbhd B = ∃ g : G, IsBohrNbhdAt g B := rfl

/-- Characterization of `AddCommGroup.IsBohrNbhd`. -/
@[simp, grind =]
theorem isBohrNbhd_iff {G : Type*} [AddCommGroup G] {B : Set G} :
    IsBohrNbhd B ↔ ∃ g : G, IsBohrNbhdAt g B := Iff.rfl

/-- Open-set characterization of `AddCommGroup.IsBohrNbhd`. -/
theorem isBohrNbhd_iff_exists_isOpen {G : Type*} [AddCommGroup G] {B : Set G} :
    IsBohrNbhd B ↔ ∃ U : Set (Bohr G), IsOpen U ∧ U.Nonempty ∧ Bohr.toBohr ⁻¹' U ⊆ B := by
  rw [isBohrNbhd_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨U, hUopen, ⟨x, hxU⟩, hUB⟩ ↦ ?_⟩
  · obtain ⟨U, hUopen, hgU, hUB⟩ := isBohrNbhdAt_iff_exists_isOpen.1 hg
    exact ⟨U, hUopen, ⟨Bohr.toBohr g, hgU⟩, hUB⟩
  · exact ⟨Bohr.ofBohr x, isBohrNbhdAt_iff_exists_isOpen.2 ⟨U, hUopen, by simpa using hxU, hUB⟩⟩

/-- Every Bohr neighborhood is nonempty. -/
theorem IsBohrNbhd.nonempty {G : Type*} [AddCommGroup G] {B : Set G} (hB : IsBohrNbhd B) :
    B.Nonempty := let ⟨g, hg⟩ := hB; ⟨g, hg.mem⟩

/-- `IsBohrNbhd` is monotone in `B`. -/
theorem IsBohrNbhd.mono {G : Type*} [AddCommGroup G] {B₁ B₂ : Set G}
    (hsub : B₁ ⊆ B₂) (h : IsBohrNbhd B₁) : IsBohrNbhd B₂ := let ⟨g, hg⟩ := h; ⟨g, hg.mono hsub⟩

/-- Left translation preserves `IsBohrNbhd`. -/
theorem IsBohrNbhd.vadd_set {G : Type*} [AddCommGroup G] {B : Set G} (hB : IsBohrNbhd B) (a : G) :
    IsBohrNbhd (a +ᵥ B) := let ⟨g, hg⟩ := hB; ⟨a + g, hg.vadd_set a⟩

/-- `Set.univ` is a Bohr neighborhood. -/
theorem isBohrNbhd_univ {G : Type*} [AddCommGroup G] : IsBohrNbhd (Set.univ : Set G) :=
  ⟨0, isBohrNbhdAt_univ 0⟩

/-- The empty set is not a Bohr neighborhood. -/
theorem not_isBohrNbhd_empty {G : Type*} [AddCommGroup G] : ¬ IsBohrNbhd (∅ : Set G) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Transfer of `IsBohrNbhdAt` along `AddEquiv` images. -/
theorem _root_.AddEquiv.isBohrNbhdAt_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (g : G) (B : Set G) : IsBohrNbhdAt (e g) (e '' B) ↔ IsBohrNbhdAt g B := by
  rw [isBohrNbhdAt_iff, isBohrNbhdAt_iff]
  have himg : (Bohr.congr e) '' (Bohr.toBohr '' B) = Bohr.toBohr '' (e '' B) := by
    ext y; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨e b, ⟨b, hb, rfl⟩, by simp⟩,
      by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨Bohr.toBohr b, ⟨b, hb, rfl⟩, by simp⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hback := (Bohr.congr e).symm.toHomeomorph.isOpenMap.image_mem_nhds h
    rw [← himg, Set.image_image] at hback; simpa using hback
  · rw [← himg, ← show Bohr.congr e (Bohr.toBohr g) = Bohr.toBohr (e g) by simp]
    exact (Bohr.congr e).toHomeomorph.isOpenMap.image_mem_nhds h

/-- Transfer of `IsBohrNbhdAt` along `AddEquiv` preimages. -/
theorem _root_.AddEquiv.isBohrNbhdAt_preimage {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (g : G) (B : Set H) : IsBohrNbhdAt g (e ⁻¹' B) ↔ IsBohrNbhdAt (e g) B := by
  simpa [e.surjective.image_preimage B] using (e.isBohrNbhdAt_image g (e ⁻¹' B)).symm

/-- Transfer of `IsBohrNbhd` along `AddEquiv` images. -/
theorem _root_.AddEquiv.isBohrNbhd_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (B : Set G) : IsBohrNbhd (e '' B) ↔ IsBohrNbhd B := by
  simp only [isBohrNbhd_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨e.symm h, (e.isBohrNbhdAt_image (e.symm h) B).1 (by simpa using hh)⟩,
    fun ⟨g, hg⟩ ↦ ⟨e g, (e.isBohrNbhdAt_image g B).2 hg⟩⟩

/-- Transfer of `IsBohrNbhd` along `AddEquiv` preimages. -/
theorem _root_.AddEquiv.isBohrNbhd_preimage {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (B : Set H) : IsBohrNbhd (e ⁻¹' B) ↔ IsBohrNbhd B := by
  rw [← e.isBohrNbhd_image (e ⁻¹' B), e.surjective.image_preimage B]

/-- Every Bohr neighborhood is syndetic: finitely many translates cover `G`. -/
theorem IsBohrNbhd.exists_finset_vadd_eq_univ {G : Type*} [AddCommGroup G] {B : Set G}
    (hB : IsBohrNbhd B) : ∃ F : Finset G, F.Nonempty ∧ (F : Set G) +ᵥ B = Set.univ := by
  classical
  obtain ⟨g, hg⟩ := hB
  have h0 : IsBohrNbhdAt (0 : G) ((-g) +ᵥ B) := by simpa using hg.vadd_set (-g)
  rw [isBohrNbhdAt_iff, map_zero] at h0
  obtain ⟨F₀, hF₀⟩ := (TopologicalAddGroup.isPrecompact_iff (Bohr G)).1 inferInstance
    (Bohr.toBohr '' ((-g) +ᵥ B)) h0
  have hF₀ne : F₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : (0 : Bohr G) ∈ ⋃ x ∈ F₀, x +ᵥ (Bohr.toBohr '' ((-g) +ᵥ B)) :=
      hF₀.symm ▸ Set.mem_univ (0 : Bohr G)
    simp [hemp] at hmem
  let F : Finset G := F₀.image (fun x ↦ Bohr.ofBohr x - g)
  refine ⟨F, hF₀ne.image _, Set.eq_univ_iff_forall.2 fun y ↦ ?_⟩
  obtain ⟨x, hxF₀, hxcov⟩ := Set.mem_iUnion₂.1 (hF₀.symm ▸ Set.mem_univ (Bohr.toBohr y))
  obtain ⟨u, ⟨b, hb, hub⟩, hxu⟩ := Set.mem_vadd_set.1 hxcov
  obtain ⟨b₀, hb₀, rfl⟩ := Set.mem_vadd_set.1 hb
  have heq : Bohr.ofBohr x + (-g + b₀) = y := Bohr.toBohr.injective <| by
    rw [map_add, Bohr.toBohr_ofBohr, ← vadd_eq_add (-g) b₀, hub]; exact hxu
  refine Set.mem_vadd.2 ⟨Bohr.ofBohr x - g, Finset.mem_image_of_mem _ hxF₀, b₀, hb₀, ?_⟩
  rw [vadd_eq_add, ← heq]; abel

/-- Every Bohr neighborhood in a countable abelian group has strictly positive sequential upper
Banach density. -/
theorem IsBohrNbhd.folnerUpperBanachDensity_pos {G : Type*} [AddCommGroup G] [Countable G]
    {B : Set G} (hB : IsBohrNbhd B) : 0 < AddGroup.folnerUpperBanachDensity G B := by
  classical
  obtain ⟨F, hFne, hFcov⟩ := hB.exists_finset_vadd_eq_univ
  let M : Finset (Multiplicative G) := F.image Multiplicative.ofAdd
  have hMne : M.Nonempty := hFne.image _
  have hMcov : (M : Set (Multiplicative G)) • B = Set.univ := by
    rw [← hFcov]; ext y
    simp only [M, Set.mem_smul, Finset.mem_coe, Finset.mem_image, vadd_eq_add]
    exact ⟨by rintro ⟨_, ⟨f, hf, rfl⟩, b, hb, rfl⟩; exact ⟨f, hf, b, hb, rfl⟩,
      by rintro ⟨f, hf, b, hb, rfl⟩; exact ⟨Multiplicative.ofAdd f, ⟨f, hf, rfl⟩, b, hb, rfl⟩⟩
  have h1 : (0 : ℝ) < 1 / (M.card : ℝ) := one_div_pos.2 (Nat.cast_pos.2 hMne.card_pos)
  have h2 := MulAction.one_div_card_le_lowerBanachDensity_of_smul_eq_univ
    (G := Multiplicative G) (Y := G) hMne hMcov
  let _ : TopologicalSpace (Multiplicative G) := ⊥
  have _ : DiscreteTopology (Multiplicative G) := ⟨rfl⟩
  have h3 := MulAction.lowerBanachDensity_le_upperBanachDensity (G := Multiplicative G) B
  rw [← folnerUpperBanachDensity_eq_upperBanachDensity] at h3
  exact h1.trans_le (h2.trans h3)

/-- A subset `S ⊆ G` is **piecewise Bohr** if there exists a Bohr neighborhood `B ⊆ G` every
finite subset of which can be translated into `S`. -/
def IsPiecewiseBohr {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∃ B : Set G, IsBohrNbhd B ∧ ∀ F : Finset G, (F : Set G) ⊆ B → ∃ g : G, g +ᵥ (F : Set G) ⊆ S

/-- Definitional unfolding of `AddCommGroup.IsPiecewiseBohr`. -/
theorem isPiecewiseBohr_def {G : Type*} [AddCommGroup G] (S : Set G) :
    IsPiecewiseBohr S =
      (∃ B : Set G, IsBohrNbhd B ∧
        ∀ F : Finset G, (F : Set G) ⊆ B → ∃ g : G, g +ᵥ (F : Set G) ⊆ S) := rfl

/-- Characterization of `AddCommGroup.IsPiecewiseBohr`. -/
@[simp, grind =]
theorem isPiecewiseBohr_iff {G : Type*} [AddCommGroup G] {S : Set G} :
    IsPiecewiseBohr S ↔
      ∃ B : Set G, IsBohrNbhd B ∧
        ∀ F : Finset G, (F : Set G) ⊆ B → ∃ g : G, g +ᵥ (F : Set G) ⊆ S := Iff.rfl

/-- Every Bohr neighborhood is piecewise Bohr. -/
theorem IsBohrNbhd.isPiecewiseBohr {G : Type*} [AddCommGroup G] {B : Set G} (hB : IsBohrNbhd B) :
    IsPiecewiseBohr B := ⟨B, hB, fun _ hF ↦ ⟨0, by simpa using hF⟩⟩

/-- Every piecewise Bohr set is nonempty. -/
theorem IsPiecewiseBohr.nonempty {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsPiecewiseBohr S) : S.Nonempty := by
  obtain ⟨B, hB, htrans⟩ := hS
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨g, hg⟩ := htrans {b} (by simpa using hb)
  exact ⟨g + b, hg ⟨b, by simp, rfl⟩⟩

/-- `IsPiecewiseBohr` is monotone in `S`. -/
theorem IsPiecewiseBohr.mono {G : Type*} [AddCommGroup G] {S₁ S₂ : Set G}
    (hsub : S₁ ⊆ S₂) (hS : IsPiecewiseBohr S₁) : IsPiecewiseBohr S₂ :=
  let ⟨B, hB, htrans⟩ := hS
  ⟨B, hB, fun F hF ↦ let ⟨g, hg⟩ := htrans F hF; ⟨g, hg.trans hsub⟩⟩

/-- Left translation preserves `IsPiecewiseBohr`. -/
theorem IsPiecewiseBohr.vadd_set {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsPiecewiseBohr S) (a : G) : IsPiecewiseBohr (a +ᵥ S) := by
  obtain ⟨B, hB, htrans⟩ := hS
  refine ⟨B, hB, fun F hF ↦ ?_⟩
  obtain ⟨g, hg⟩ := htrans F hF
  refine ⟨a + g, fun x hx ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := Set.mem_vadd_set.1 hx
  exact Set.mem_vadd_set.2 ⟨g + f, hg ⟨f, hf, rfl⟩, by simp [vadd_eq_add, add_assoc]⟩

private lemma isPiecewiseBohr_image_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {S : Set G} (hS : IsPiecewiseBohr S) : IsPiecewiseBohr (e '' S) := by
  classical
  obtain ⟨B, hB, htrans⟩ := hS
  refine ⟨e '' B, (e.isBohrNbhd_image B).2 hB, fun F' hF' ↦ ?_⟩
  have hFs : ((F'.map e.symm.toEmbedding : Finset G) : Set G) ⊆ B := by
    intro x hx
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨f', hf', rfl⟩ := hx
    obtain ⟨x', hx', hxf⟩ := hF' hf'
    simpa [← hxf] using hx'
  obtain ⟨g, hg⟩ := htrans (F'.map e.symm.toEmbedding) hFs
  refine ⟨e g, fun y hy ↦ ?_⟩
  obtain ⟨f', hf', rfl⟩ := Set.mem_vadd_set.1 hy
  refine ⟨g + e.symm f',
    hg ⟨e.symm f', Finset.mem_coe.2 (Finset.mem_map.2 ⟨f', hf', rfl⟩), rfl⟩, ?_⟩
  simp [vadd_eq_add]

/-- Transfer of `IsPiecewiseBohr` along `AddEquiv` images. -/
theorem _root_.AddEquiv.isPiecewiseBohr_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (S : Set G) : IsPiecewiseBohr (e '' S) ↔ IsPiecewiseBohr S :=
  ⟨fun h ↦ by simpa [Set.image_image] using isPiecewiseBohr_image_of_addEquiv e.symm h,
    isPiecewiseBohr_image_of_addEquiv e⟩

/-- Transfer of `IsPiecewiseBohr` along `AddEquiv` preimages. -/
theorem _root_.AddEquiv.isPiecewiseBohr_preimage {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (S : Set H) : IsPiecewiseBohr (e ⁻¹' S) ↔ IsPiecewiseBohr S := by
  rw [← e.isPiecewiseBohr_image (e ⁻¹' S), e.surjective.image_preimage S]

/-- If `S` is piecewise Bohr, then `S - S` is a Bohr neighborhood of `0`. -/
theorem IsPiecewiseBohr.sub_self_contains_bohrNbhdAt_zero {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsPiecewiseBohr S) : IsBohrNbhdAt (0 : G) (S - S) := by
  classical
  obtain ⟨B, ⟨g₀, hg₀⟩, htrans⟩ := hS
  have hg₀B : g₀ ∈ B := hg₀.mem
  refine (by simpa using hg₀.vadd_set (-g₀) : IsBohrNbhdAt (0 : G) ((-g₀) +ᵥ B)).mono fun x hx ↦ ?_
  obtain ⟨b, hbB, rfl⟩ := Set.mem_vadd_set.1 hx
  obtain ⟨g, hg⟩ := htrans {g₀, b} (fun z hz ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  exact Set.mem_sub.2 ⟨g + b, hg ⟨b, by simp, rfl⟩, g + g₀, hg ⟨g₀, by simp, rfl⟩,
    by simp [vadd_eq_add]; abel⟩

/-- Every subset of a countable abelian group with sequential upper Banach density `1` is thick
and in particular piecewise Bohr. -/
theorem isPiecewiseBohr_of_folnerUpperBanachDensity_eq_one {G : Type*} [AddCommGroup G]
    [Countable G] {S : Set G} (hS : AddGroup.folnerUpperBanachDensity G S = 1) :
    IsPiecewiseBohr S := by
  refine ⟨Set.univ, isBohrNbhd_univ, fun F _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_sub_inter_finset_card_ge_mul_folnerUpperBanachDensity F S
  rw [hS, one_mul] at hg
  have heq : (S - ({g} : Set G)) ∩ (F : Set G) = (F : Set G) :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      ((Set.ncard_coe_finset F).symm ▸ (by exact_mod_cast hg)) F.finite_toSet
  refine ⟨g, fun x hx ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := Set.mem_vadd_set.1 hx
  obtain ⟨s, hs, b, hb, hsf⟩ := Set.mem_sub.1 (heq.symm ▸ hf).1
  rw [Set.mem_singleton_iff] at hb; rw [hb] at hsf
  simpa [vadd_eq_add, ← hsf] using hs

/-- A subset `S ⊆ G` is **piecewise syndetic** if there exists a nonempty finite `F : Finset G`
such that `(F : Set G) + S` contains a translate of every finite subset of `G`. -/
def IsPiecewiseSyndetic {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∃ F : Finset G, F.Nonempty ∧ ∀ K : Finset G, ∃ g : G, g +ᵥ (K : Set G) ⊆ (F : Set G) + S

/-- Definitional unfolding of `AddCommGroup.IsPiecewiseSyndetic`. -/
theorem isPiecewiseSyndetic_def {G : Type*} [AddCommGroup G] (S : Set G) :
    IsPiecewiseSyndetic S =
      (∃ F : Finset G, F.Nonempty ∧ ∀ K : Finset G, ∃ g : G, g +ᵥ (K : Set G) ⊆ (F : Set G) + S) :=
  rfl

/-- Characterization of `AddCommGroup.IsPiecewiseSyndetic`. -/
@[simp, grind =]
theorem isPiecewiseSyndetic_iff {G : Type*} [AddCommGroup G] {S : Set G} :
    IsPiecewiseSyndetic S ↔
      ∃ F : Finset G, F.Nonempty ∧ ∀ K : Finset G, ∃ g : G, g +ᵥ (K : Set G) ⊆ (F : Set G) + S :=
  Iff.rfl

/-- Every piecewise syndetic set is nonempty. -/
theorem IsPiecewiseSyndetic.nonempty {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsPiecewiseSyndetic S) : S.Nonempty := by
  obtain ⟨F, _, hcov⟩ := hS; obtain ⟨g, hg⟩ := hcov {0}
  obtain ⟨_, _, s, hs, _⟩ := Set.mem_add.1 (hg ⟨0, by simp, rfl⟩); exact ⟨s, hs⟩

/-- `IsPiecewiseSyndetic` is monotone in `S`. -/
theorem IsPiecewiseSyndetic.mono {G : Type*} [AddCommGroup G] {S₁ S₂ : Set G}
    (hsub : S₁ ⊆ S₂) (hS : IsPiecewiseSyndetic S₁) : IsPiecewiseSyndetic S₂ :=
  let ⟨F, hF, hcov⟩ := hS
  ⟨F, hF, fun K ↦ let ⟨g, hg⟩ := hcov K; ⟨g, hg.trans (Set.add_subset_add_left hsub)⟩⟩

/-- Left translation preserves `IsPiecewiseSyndetic`. -/
theorem IsPiecewiseSyndetic.vadd_set {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsPiecewiseSyndetic S) (a : G) : IsPiecewiseSyndetic (a +ᵥ S) := by
  obtain ⟨F, hF, hcov⟩ := hS; refine ⟨F, hF, fun K ↦ ?_⟩; obtain ⟨g, hg⟩ := hcov K
  refine ⟨a + g, fun x hx ↦ ?_⟩; obtain ⟨k, hk, rfl⟩ := Set.mem_vadd_set.1 hx
  obtain ⟨f, hf, s, hs, hfs⟩ := Set.mem_add.1 (hg ⟨k, hk, rfl⟩); change f + s = g + k at hfs
  exact Set.mem_add.2 ⟨f, hf, a + s, Set.mem_vadd_set.2 ⟨s, hs, rfl⟩,
    by rw [vadd_eq_add, ← add_assoc, add_comm f a, add_assoc, hfs]; abel⟩

private lemma isPiecewiseSyndetic_image_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {S : Set G} (hS : IsPiecewiseSyndetic S) : IsPiecewiseSyndetic (e '' S) := by
  classical
  obtain ⟨F, hF, hcov⟩ := hS; refine ⟨F.image e, hF.image _, fun K ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcov (K.map e.symm.toEmbedding); refine ⟨e g, fun y hy ↦ ?_⟩
  obtain ⟨k, hkK, rfl⟩ := Set.mem_vadd_set.1 hy
  obtain ⟨f, hfF, s, hsS, hfs⟩ := Set.mem_add.1
    (hg ⟨e.symm k, Finset.mem_coe.2 (Finset.mem_map.2 ⟨k, hkK, rfl⟩), rfl⟩)
  refine Set.mem_add.2 ⟨e f, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hfF), e s,
    ⟨s, hsS, rfl⟩, ?_⟩
  have hfs' : f + s = g + e.symm k := by simpa [vadd_eq_add] using hfs
  have he := congrArg e hfs'
  simpa [vadd_eq_add] using he

/-- Transfer of `IsPiecewiseSyndetic` along `AddEquiv` images. -/
theorem _root_.AddEquiv.isPiecewiseSyndetic_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (S : Set G) : IsPiecewiseSyndetic (e '' S) ↔ IsPiecewiseSyndetic S :=
  ⟨fun h ↦ by simpa [Set.image_image] using isPiecewiseSyndetic_image_of_addEquiv e.symm h,
    isPiecewiseSyndetic_image_of_addEquiv e⟩

/-- Transfer of `IsPiecewiseSyndetic` along `AddEquiv` preimages. -/
theorem _root_.AddEquiv.isPiecewiseSyndetic_preimage {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (S : Set H) :
    IsPiecewiseSyndetic (e ⁻¹' S) ↔ IsPiecewiseSyndetic S := by
  rw [← e.isPiecewiseSyndetic_image (e ⁻¹' S), e.surjective.image_preimage S]

/-- Every piecewise Bohr set is piecewise syndetic. -/
theorem IsPiecewiseBohr.isPiecewiseSyndetic {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsPiecewiseBohr S) : IsPiecewiseSyndetic S := by
  classical
  obtain ⟨B, hB, htrans⟩ := hS
  obtain ⟨F, hFne, hFcov⟩ := hB.exists_finset_vadd_eq_univ
  refine ⟨F, hFne, fun K ↦ ?_⟩
  let E : Finset G := (K.biUnion fun k ↦ F.image fun f ↦ k - f).filter (· ∈ B)
  obtain ⟨g, hg⟩ := htrans E fun x hx ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  refine ⟨g, fun x hx ↦ ?_⟩
  obtain ⟨k, hkK, rfl⟩ := Set.mem_vadd_set.1 hx
  obtain ⟨f, hfF, b, hbB, hfb⟩ := Set.mem_vadd.1 (hFcov.symm ▸ Set.mem_univ k)
  have hkfE : k - f ∈ E := Finset.mem_filter.2
    ⟨Finset.mem_biUnion.2 ⟨k, hkK, Finset.mem_image.2 ⟨f, hfF, rfl⟩⟩,
      by rw [vadd_eq_add] at hfb; exact (sub_eq_of_eq_add' hfb.symm) ▸ hbB⟩
  exact Set.mem_add.2 ⟨f, hfF, g + (k - f), hg ⟨k - f, hkfE, rfl⟩,
    by rw [vadd_eq_add]; abel⟩

private lemma folnerUpperBanachDensity_biUnion_finset_le {G : Type*} [AddCommGroup G] [Countable G]
    (F : Finset G) (S : Set G) :
    folnerUpperBanachDensity G (⋃ f ∈ F, f +ᵥ S) ≤
      (F.card : ℝ) * folnerUpperBanachDensity G S := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    refine (folnerUpperBanachDensity_union_le (a +ᵥ S) (⋃ f ∈ F, f +ᵥ S)).trans ?_
    rw [AddGroup.folnerUpperBanachDensity_vadd_set]
    linarith [ih]

/-- Every piecewise syndetic subset of a countable abelian group has strictly positive sequential
upper Banach density. -/
theorem IsPiecewiseSyndetic.folnerUpperBanachDensity_pos {G : Type*} [AddCommGroup G] [Countable G]
    {S : Set G} (hS : IsPiecewiseSyndetic S) :
    0 < folnerUpperBanachDensity G S := by
  classical
  obtain ⟨F, hFne, hcov⟩ := hS
  obtain ⟨Φ, hΦ, -⟩ :=
    exists_isFolnerSeq_tendsto_density_eq_folnerUpperBanachDensity (G := G) Set.univ
  choose g hg using fun n ↦ hcov (Φ n)
  let Ψ : ℕ → Finset G := fun n ↦ g n +ᵥ Φ n
  have hΨ : IsFolnerSeq Ψ := by
    rw [isFolnerSeq_iff]
    refine ⟨fun n ↦ (hΦ.nonempty n).vadd_finset, fun k ↦ (hΦ.tendsto k).congr fun n ↦ ?_⟩
    have hcomm : k +ᵥ (g n +ᵥ Φ n) = g n +ᵥ (k +ᵥ Φ n) := by
      rw [vadd_vadd, vadd_vadd, add_comm k (g n)]
    rw [show Ψ n = g n +ᵥ Φ n from rfl, hcomm, ← Finset.vadd_finset_symmDiff,
      Finset.card_vadd_finset, Finset.card_vadd_finset]
  have hseq_one : seqUpperDensity Ψ ((F : Set G) + S) = 1 := by
    rw [seqUpperDensity_def]
    have hconst : (fun n ↦ ((((F : Set G) + S) ∩ (Ψ n : Set G)).ncard : ℝ) / ((Ψ n).card : ℝ)) =
        fun _ ↦ 1 := funext fun n ↦ by
      have hsub : (Ψ n : Set G) ⊆ (F : Set G) + S := by
        simpa [Ψ, Finset.coe_vadd_finset] using hg n
      rw [Set.inter_eq_right.2 hsub, Set.ncard_coe_finset,
        div_self (by exact_mod_cast (hΨ.nonempty n).card_pos.ne')]
    rw [hconst, Filter.limsup_const]
  have hadd_eq : (F : Set G) + S = ⋃ f ∈ F, f +ᵥ S := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_vadd_set, Finset.mem_coe, vadd_eq_add]
    exact ⟨by rintro ⟨f, hf, s, hs, rfl⟩; exact ⟨f, hf, s, hs, rfl⟩,
      by rintro ⟨f, hf, s, hs, rfl⟩; exact ⟨f, hf, s, hs, rfl⟩⟩
  have h1 : (1 : ℝ) ≤ (F.card : ℝ) * folnerUpperBanachDensity G S := by
    calc (1 : ℝ) = seqUpperDensity Ψ ((F : Set G) + S) := hseq_one.symm
      _ ≤ folnerUpperBanachDensity G ((F : Set G) + S) :=
          seqUpperDensity_le_folnerUpperBanachDensity hΨ _
      _ = folnerUpperBanachDensity G (⋃ f ∈ F, f +ᵥ S) := by rw [hadd_eq]
      _ ≤ (F.card : ℝ) * folnerUpperBanachDensity G S :=
          folnerUpperBanachDensity_biUnion_finset_le F S
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hFne.card_pos
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h1) hFpos.le

/-- Every piecewise Bohr subset of a countable abelian group has strictly positive sequential upper
Banach density. -/
theorem IsPiecewiseBohr.folnerUpperBanachDensity_pos {G : Type*} [AddCommGroup G] [Countable G]
    {S : Set G} (hS : IsPiecewiseBohr S) :
    0 < folnerUpperBanachDensity G S :=
  hS.isPiecewiseSyndetic.folnerUpperBanachDensity_pos

/-- The **Bohr compactification** of an abelian group `G`, defined as the additive two-sided
Raïkov completion `AddRaikovCompletion (Bohr G)`. -/
abbrev BohrCompactification (G : Type*) [AddCommGroup G] : Type _ :=
  AddRaikovCompletion (Bohr G)

/-- Canonical dense-range homomorphism `G →+ BohrCompactification G`. -/
noncomputable def bohrCompactificationHom (G : Type*) [AddCommGroup G] :
    G →+ BohrCompactification G :=
  (AddRaikovCompletion.coeHom (Bohr G)).toAddMonoidHom.comp Bohr.toBohr.toAddMonoidHom

/-- Definitional unfolding of `AddCommGroup.bohrCompactificationHom`. -/
theorem bohrCompactificationHom_def (G : Type*) [AddCommGroup G] :
    bohrCompactificationHom G =
      (AddRaikovCompletion.coeHom (Bohr G)).toAddMonoidHom.comp Bohr.toBohr.toAddMonoidHom := rfl

/-- Evaluation formula for `AddCommGroup.bohrCompactificationHom`. -/
@[simp, grind =]
theorem bohrCompactificationHom_apply (G : Type*) [AddCommGroup G] (g : G) :
    bohrCompactificationHom G g = AddRaikovCompletion.coeHom (Bohr G) (Bohr.toBohr g) := rfl

/-- `AddCommGroup.bohrCompactificationHom G` is injective. -/
theorem bohrCompactificationHom_injective (G : Type*) [AddCommGroup G] :
    Function.Injective (bohrCompactificationHom G) :=
  (AddRaikovCompletion.coeHom_injective (Bohr G)).comp Bohr.toBohr.injective

/-- `AddCommGroup.bohrCompactificationHom G` has dense range in `BohrCompactification G`. -/
theorem denseRange_bohrCompactificationHom (G : Type*) [AddCommGroup G] :
    DenseRange (bohrCompactificationHom G) := by
  refine (AddRaikovCompletion.denseRange_coeHom (Bohr G)).mono ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨Bohr.ofBohr b, by simp⟩

/-- A subset `S ⊆ G` is dense in `Bohr G` iff it intersects every Bohr neighborhood. -/
theorem dense_toBohr_image_iff {G : Type*} [AddCommGroup G] (S : Set G) :
    Dense (Bohr.toBohr '' S) ↔ ∀ B : Set G, IsBohrNbhd B → (S ∩ B).Nonempty := by
  rw [dense_iff_inter_open]
  constructor
  · intro h B hB
    obtain ⟨U, hUopen, hUne, hUB⟩ := isBohrNbhd_iff_exists_isOpen.1 hB
    obtain ⟨x, hxU, s, hsS, rfl⟩ := h U hUopen hUne
    exact ⟨s, hsS, hUB (by simpa using hxU)⟩
  · intro h U hUopen hUne
    obtain ⟨s, hsS, hsU⟩ := h (Bohr.toBohr ⁻¹' U)
      (isBohrNbhd_iff_exists_isOpen.2 ⟨U, hUopen, hUne, Subset.rfl⟩)
    exact ⟨Bohr.toBohr s, hsU, s, hsS, rfl⟩

/-- If `S ⊆ G` is dense in `Bohr G`, then the closure of its image in `BohrCompactification G`
is `Set.univ`. -/
theorem closure_bohrCompactificationHom_eq_univ_of_dense_bohr {G : Type*} [AddCommGroup G]
    {S : Set G} (hS : Dense (Bohr.toBohr '' S)) :
    closure (bohrCompactificationHom G '' S) = Set.univ := by
  let ι : Bohr G →ₜ+ BohrCompactification G := AddRaikovCompletion.coeHom (Bohr G)
  have himg : bohrCompactificationHom G '' S = ι '' (Bohr.toBohr '' S) := by
    ext x; simp [bohrCompactificationHom_apply, ι]
  have hsub : Set.range ι ⊆ closure (bohrCompactificationHom G '' S) := by
    rw [himg, ← Set.image_univ, ← hS.closure_eq]
    exact image_closure_subset_closure_image ι.continuous
  exact Set.univ_subset_iff.1 <|
    (AddRaikovCompletion.denseRange_coeHom (Bohr G)).closure_range ▸
      closure_minimal hsub isClosed_closure

/-- If `S ⊆ G` is dense in `Bohr G`, then the closure of its image in `BohrCompactification G`
has normalized Haar measure `1`. -/
theorem addHaarMeasure_closure_bohrCompactificationHom_eq_one_of_dense_bohr
    {G : Type*} [AddCommGroup G] {S : Set G} (hS : Dense (Bohr.toBohr '' S))
    [MeasurableSpace (BohrCompactification G)] [BorelSpace (BohrCompactification G)] :
    Measure.addHaarMeasure (⊤ : PositiveCompacts (BohrCompactification G))
      (closure (bohrCompactificationHom G '' S)) = 1 := by
  rw [closure_bohrCompactificationHom_eq_univ_of_dense_bohr hS, ← PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

end BohrNbhdAndPiecewise

/-! ### 6. Concrete `[Nontrivial]` separation witnesses on `ℤ` -/

section Witnesses

private lemma isBohrNbhd_even_int : IsBohrNbhd {n : ℤ | Even n} := by
  let φ : Bohr ℤ →ₜ+ ZMod 2 := Bohr.liftOfIsPrecompact (Int.castAddHom (ZMod 2))
  refine isBohrNbhd_iff_exists_isOpen.2 ⟨φ ⁻¹' {0}, (isOpen_discrete _).preimage φ.continuous,
    ⟨0, by simp⟩, fun n hn ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, Bohr.liftOfIsPrecompact_apply,
    Bohr.ofBohr_toBohr] at hn
  exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1 hn)

/-- The set of even integers has sequential upper Banach density `1 / 2`. -/
theorem folnerUpperBanachDensity_even_int_eq :
    AddGroup.folnerUpperBanachDensity ℤ {n : ℤ | Even n} = 1 / 2 := by
  classical
  let E : Set ℤ := {n : ℤ | Even n}
  let M : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}
  have hMne : M.Nonempty := ⟨Multiplicative.ofAdd 0, by simp [M]⟩
  have hMcard : M.card = 2 := Finset.card_pair (Multiplicative.ofAdd.injective.ne (by decide))
  have hupper : AddGroup.folnerUpperBanachDensity ℤ E ≤ 1 / 2 := by
    rw [folnerUpperBanachDensity_eq_upperBanachDensity]
    refine (MulAction.upperBanachDensity_le_upperBanachDensityOn E hMne).trans ?_
    rw [MulAction.upperBanachDensityOn_def]
    refine csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ ?_
    rw [MulAction.orbitDensity_def, hMcard]
    have hcount : ({k : Multiplicative ℤ | k ∈ M ∧ k • y ∈ E}.ncard : ℕ) = 1 := by
      have h1_not : ∀ {n : ℤ}, Even n → ¬ Even (1 + n) := fun hn h1n ↦ by
        rw [add_comm, Int.even_add_one] at h1n; exact h1n hn
      have h1_of_not : ∀ {n : ℤ}, ¬ Even n → Even (1 + n) := fun hn ↦ by
        rw [add_comm, Int.even_add_one]; exact hn
      rcases em (Even y) with hyE | hyO
      · have hset : {k : Multiplicative ℤ | k ∈ M ∧ k • y ∈ E} = {Multiplicative.ofAdd 0} := by
          ext k; simp only [M, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_singleton_iff, E]
          constructor
          · rintro ⟨rfl | rfl, hk⟩
            · rfl
            · exact absurd (by simpa using hk : Even (1 + y)) (h1_not hyE)
          · rintro rfl; exact ⟨Or.inl rfl, by simpa using hyE⟩
        rw [hset, Set.ncard_singleton]
      · have hset : {k : Multiplicative ℤ | k ∈ M ∧ k • y ∈ E} = {Multiplicative.ofAdd 1} := by
          ext k; simp only [M, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_singleton_iff, E]
          constructor
          · rintro ⟨rfl | rfl, hk⟩
            · exact absurd (by simpa using hk : Even y) hyO
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by simpa using h1_of_not hyO⟩
        rw [hset, Set.ncard_singleton]
    rw [hcount]; norm_num
  have hcov : (M : Set (Multiplicative ℤ)) • E = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun y ↦ ?_
    rcases em (Even y) with hyE | hyO
    · exact Set.mem_smul.2 ⟨Multiplicative.ofAdd 0, by simp [M], y, hyE, by simp⟩
    · refine Set.mem_smul.2 ⟨Multiplicative.ofAdd 1, by simp [M], y - 1, ?_, by simp⟩
      change Even (y - 1)
      by_contra h
      exact hyO (by simpa [sub_add_cancel] using Int.even_add_one.2 h)
  have hlower : 1 / 2 ≤ AddGroup.folnerUpperBanachDensity ℤ E := by
    have h1 := MulAction.one_div_card_le_lowerBanachDensity_of_smul_eq_univ hMne hcov
    rw [hMcard] at h1
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    have h2 := MulAction.lowerBanachDensity_le_upperBanachDensity (G := Multiplicative ℤ) E
    rw [← folnerUpperBanachDensity_eq_upperBanachDensity] at h2
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1 / ((2 : ℕ) : ℝ)).trans (h1.trans h2)
  exact le_antisymm hupper hlower

/-- Positive `[Nontrivial]` witness: `{n : ℤ | Even n}` has strictly positive sequential upper
Banach density. -/
theorem folnerUpperBanachDensity_even_int_pos :
    0 < AddGroup.folnerUpperBanachDensity ℤ {n : ℤ | Even n} := by
  rw [folnerUpperBanachDensity_even_int_eq]; norm_num

/-- Separation witness: `{n : ℤ | Even n}` has sequential upper Banach density strictly below
`1`. -/
theorem folnerUpperBanachDensity_even_int_lt_one :
    AddGroup.folnerUpperBanachDensity ℤ {n : ℤ | Even n} < 1 := by
  rw [folnerUpperBanachDensity_even_int_eq]; norm_num

/-- Null-density witness: `{0} : Set ℤ` has sequential upper Banach density `0`. -/
theorem folnerUpperBanachDensity_singleton_zero_int :
    AddGroup.folnerUpperBanachDensity ℤ ({0} : Set ℤ) = 0 :=
  AddGroup.folnerUpperBanachDensity_eq_zero_of_finite (Set.finite_singleton 0)

/-- Positive `[Nontrivial]` witness: `{n : ℤ | Even n}` is piecewise Bohr in `ℤ`. -/
theorem isPiecewiseBohr_even_int : IsPiecewiseBohr {n : ℤ | Even n} :=
  isBohrNbhd_even_int.isPiecewiseBohr

/-- Negative `[Nontrivial]` witness: `{0} : Set ℤ` is not piecewise Bohr in `ℤ`. -/
theorem not_isPiecewiseBohr_singleton_zero_int : ¬ IsPiecewiseBohr ({0} : Set ℤ) := by
  classical
  rintro ⟨B, hB, htrans⟩
  have hsub : B.Subsingleton := fun x hx y hy ↦ by
    obtain ⟨g, hg⟩ := htrans {x, y} (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption)
    exact add_left_cancel ((Set.mem_singleton_iff.1 (hg ⟨x, by simp, rfl⟩)).trans
      (Set.mem_singleton_iff.1 (hg ⟨y, by simp, rfl⟩)).symm)
  have hpos := hB.folnerUpperBanachDensity_pos
  have hzero := AddGroup.folnerUpperBanachDensity_eq_zero_of_finite (G := ℤ) hsub.finite
  linarith

end Witnesses

end AddCommGroup
