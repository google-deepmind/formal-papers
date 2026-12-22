module

public import PaperLib.GroupTheory.LatticeSubgroup.Basic
public import PaperLib.GroupTheory.LatticeSubgroup.Normalizer

import Mathlib.Tactic.Group

/-!
# Commutators, Descending Central Chains, and Nilpotent $L$-Subgroups

This module develops commutator $L$-subgroups, descending central chains, nilpotent
$L$-subgroups, ascending normalizer series, and subnormality in nilpotent $L$-groups over a
complete lattice or frame $L$:

1. **Commutator $L$-subset and commutator $L$-subgroup (`LSubgroup.commSet`,
   `LSubgroup.commutator`)**: For `L`-subsets `θ₁ θ₂ : G → L`, `commSet θ₁ θ₂ x` takes
   `⨆ p : G × G, ⨆ (_ : ⁅p.1, p.2⁆ = x), θ₁ p.1 ⊓ θ₂ p.2` when `x` is a commutator and
   `LSubset.tail θ₁ ⊓ LSubset.tail θ₂` otherwise, and `commutator θ₁ θ₂ := gen (commSet θ₁ θ₂)`.
   Includes monotonicity, symmetry, identity/tip/tail bounds, containment under normality
   (`commutator_le_of_isNormalIn_left`, `commutator_le_of_isNormalIn_right`), normality of
   commutators over a frame (`commutator_isNormalIn`), and exact coincidence with classical
   subgroup commutators `Subgroup.commutator` (`commutator_ofSubgroup`).
2. **Descending central chain and nilpotency (`LSubgroup.descendingCentralChain`,
   `LSubgroup.IsNilpotent`)**: Defined inductively by `Z₀(η) = η` and
   `Z_{i+1}(η) = commutator (Z_i(η)) η`. Over a frame, each `Z_i(η)` is normal in `η` and the
   chain is antitone (`descendingCentralChain_isNormalIn`, `descendingCentralChain_antitone`).
   An `L`-subgroup `μ` is nilpotent (`LSubgroup.IsNilpotent μ`) when
   `LSubset.tip μ ≠ LSubset.tail μ` and `descendingCentralChain μ c = μ.trivialSubgroup` for some
   `c : ℕ`. On characteristic `L`-subgroups of proper subgroups over a nontrivial lattice, this
   matches `Group.IsNilpotent` (`ofSubgroup_isNilpotent_iff`).
3. **Normalizer series and nilpotent subnormality (`LSubgroup.normalizerSeries`)**: Over a frame,
   iterated coset normalizers `η₀ = η`, `η_{i+1} = normalizer η_i μ` satisfy
   `descendingCentralChain μ (c - i) ≤ normalizerSeries η μ i` for all `i ≤ c` whenever
   `η ≤ μ` shares the tip and tail of `μ` and `descendingCentralChain μ c = μ.trivialSubgroup`
   (`descendingCentralChain_le_normalizerSeries`). Consequently, the ascending normalizer series
   reaches `μ` in at most `c` steps (`normalizerSeries_eq_top_of_isNilpotent`), and every such
   `η` is subnormal in `μ` (`IsSubnormalIn.of_isNilpotent`).
4. **Non-abelian benchmark witness**: In `DihedralGroup 4 × Equiv.Perm (Fin 2)` over `Prop`,
   the characteristic `L`-subgroup of `DihedralGroup 4 × {1}` is nilpotent of class `2`, and
   the reflection subgroup `zpowers (DihedralGroup.sr 0) × {1}` has matching tip and tail, is
   subnormal, reaches the parent `L`-subgroup in two normalizer steps, and is not normal.

## Main declarations

- `LSubgroup.commSet`, `LSubgroup.commSet_def`, `LSubgroup.commSet_apply_of_exists`,
  `LSubgroup.commSet_apply_of_not_exists`, `LSubgroup.le_commSet`, `LSubgroup.commSet_le`,
  `LSubgroup.commSet_le_iff`, `LSubgroup.tail_inf_tail_le_commSet`, `LSubgroup.commSet_mono`,
  `LSubgroup.commSet_apply_one`, `LSubgroup.commSet_le_of_le`,
  `LSubgroup.commSet_le_of_isNormalIn_right`, `LSubgroup.commSet_le_of_isNormalIn_left`.
- `LSubgroup.commutator`, `LSubgroup.commutator_def`, `LSubgroup.commutator_apply`,
  `LSubgroup.commSet_le_commutator`, `LSubgroup.commutator_le`, `LSubgroup.commutator_mono`,
  `LSubgroup.commutator_le_of_le`, `LSubgroup.commutator_comm`, `LSubgroup.commutator_apply_one`,
  `LSubgroup.commutator_tip`, `LSubgroup.tail_inf_tail_le_commutator_tail`,
  `LSubgroup.commutator_le_of_isNormalIn_right`, `LSubgroup.commutator_le_of_isNormalIn_left`,
  `LSubgroup.commutator_isNormalIn`, `LSubgroup.commutator_ofSubgroup`.
- `LSubgroup.descendingCentralChain`, `LSubgroup.descendingCentralChain_zero`,
  `LSubgroup.descendingCentralChain_succ`, `LSubgroup.descendingCentralChain_le`,
  `LSubgroup.descendingCentralChain_apply_one`, `LSubgroup.descendingCentralChain_tip`,
  `LSubgroup.descendingCentralChain_tail`, `LSubgroup.descendingCentralChain_isNormalIn`,
  `LSubgroup.descendingCentralChain_antitone`, `LSubgroup.IsNilpotent`,
  `LSubgroup.isNilpotent_def`, `LSubgroup.isNilpotent_iff`,
  `LSubgroup.ofSubgroup_isNilpotent_iff`.
- `LSubgroup.normalizerSeries`, `LSubgroup.normalizerSeries_zero`,
  `LSubgroup.normalizerSeries_succ`, `LSubgroup.normalizerSeries_le`,
  `LSubgroup.normalizerSeries_monotone`, `LSubgroup.normalizerSeries_isNormalIn_succ`,
  `LSubgroup.descendingCentralChain_le_normalizerSeries`,
  `LSubgroup.normalizerSeries_eq_of_descendingCentralChain_eq`,
  `LSubgroup.normalizerSeries_eq_top_of_isNilpotent`,
  `LSubgroup.IsSubnormalIn.of_descendingCentralChain_eq`,
  `LSubgroup.IsSubnormalIn.of_isNilpotent`, `LSubgroup.dihedralProdPerm_nilpotent_witness`.

## References

* Iffat Jahan, Ananya Manas, *Pronormal L-subgroups of an L-group*, arXiv:2506.21652 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LSubgroup

open scoped commutatorElement

/-! ### 1. Commutator $L$-Subset and Commutator $L$-Subgroup -/

section Commutator

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- The commutator $L$-subset `(θ₁, θ₂) : G → L` of two $L$-subsets `θ₁ θ₂ : G → L`. At a
commutator `x` it takes `⨆ p : G × G, ⨆ (_ : ⁅p.1, p.2⁆ = x), θ₁ p.1 ⊓ θ₂ p.2`, and off
commutators it takes `LSubset.tail θ₁ ⊓ LSubset.tail θ₂`. -/
noncomputable def commSet (θ₁ θ₂ : G → L) (x : G) : L := by
  classical
  exact if ∃ y z : G, ⁅y, z⁆ = x then
    ⨆ p : G × G, ⨆ (_ : ⁅p.1, p.2⁆ = x), θ₁ p.1 ⊓ θ₂ p.2
  else LSubset.tail θ₁ ⊓ LSubset.tail θ₂

/-- Definitional formula for `LSubgroup.commSet`. -/
lemma commSet_def (θ₁ θ₂ : G → L) (x : G) :
    commSet θ₁ θ₂ x =
      @ite L (∃ y z : G, ⁅y, z⁆ = x) (Classical.propDecidable _)
        (⨆ p : G × G, ⨆ (_ : ⁅p.1, p.2⁆ = x), θ₁ p.1 ⊓ θ₂ p.2)
        (LSubset.tail θ₁ ⊓ LSubset.tail θ₂) :=
  rfl

/-- Evaluation of `LSubgroup.commSet` when `x` is a commutator. -/
lemma commSet_apply_of_exists {θ₁ θ₂ : G → L} {x : G} (h : ∃ y z : G, ⁅y, z⁆ = x) :
    commSet θ₁ θ₂ x = ⨆ p : G × G, ⨆ (_ : ⁅p.1, p.2⁆ = x), θ₁ p.1 ⊓ θ₂ p.2 := by
  classical
  rw [commSet_def, ite_eq_left_iff]
  exact fun hc ↦ absurd h hc

/-- Evaluation of `LSubgroup.commSet` when `x` is not a commutator. -/
lemma commSet_apply_of_not_exists {θ₁ θ₂ : G → L} {x : G} (h : ¬ ∃ y z : G, ⁅y, z⁆ = x) :
    commSet θ₁ θ₂ x = LSubset.tail θ₁ ⊓ LSubset.tail θ₂ := by
  classical
  rw [commSet_def, ite_eq_right_iff]
  exact fun hc ↦ absurd hc h

/-- Lower bound on `LSubgroup.commSet θ₁ θ₂ x` from any commutator witness `⁅y, z⁆ = x`. -/
lemma le_commSet {θ₁ θ₂ : G → L} {x y z : G} (h : ⁅y, z⁆ = x) :
    θ₁ y ⊓ θ₂ z ≤ commSet θ₁ θ₂ x := by
  rw [commSet_apply_of_exists ⟨y, z, h⟩]
  exact le_iSup_of_le (y, z) (le_iSup_of_le h le_rfl)

/-- Upper bound criterion for `LSubgroup.commSet θ₁ θ₂ x ≤ a`. -/
lemma commSet_le {θ₁ θ₂ : G → L} {x : G} {a : L}
    (h1 : ∀ y z : G, ⁅y, z⁆ = x → θ₁ y ⊓ θ₂ z ≤ a)
    (h2 : (¬ ∃ y z : G, ⁅y, z⁆ = x) → LSubset.tail θ₁ ⊓ LSubset.tail θ₂ ≤ a) :
    commSet θ₁ θ₂ x ≤ a := by
  classical
  by_cases hx : ∃ y z : G, ⁅y, z⁆ = x
  · rw [commSet_apply_of_exists hx]
    exact iSup_le fun p ↦ iSup_le fun hp ↦ h1 p.1 p.2 hp
  · rw [commSet_apply_of_not_exists hx]
    exact h2 hx

/-- Universal characterization of `LSubgroup.commSet θ₁ θ₂ x ≤ a`. -/
lemma commSet_le_iff {θ₁ θ₂ : G → L} {x : G} {a : L} :
    commSet θ₁ θ₂ x ≤ a ↔
      (∀ y z : G, ⁅y, z⁆ = x → θ₁ y ⊓ θ₂ z ≤ a) ∧
        ((¬ ∃ y z : G, ⁅y, z⁆ = x) → LSubset.tail θ₁ ⊓ LSubset.tail θ₂ ≤ a) :=
  ⟨fun h ↦ ⟨fun _ _ hyz ↦ (le_commSet hyz).trans h,
      fun hx ↦ (commSet_apply_of_not_exists hx).symm.le.trans h⟩,
   fun ⟨h1, h2⟩ ↦ commSet_le h1 h2⟩

/-- Pointwise lower bound `LSubset.tail θ₁ ⊓ LSubset.tail θ₂ ≤ commSet θ₁ θ₂ x`. -/
lemma tail_inf_tail_le_commSet (θ₁ θ₂ : G → L) (x : G) :
    LSubset.tail θ₁ ⊓ LSubset.tail θ₂ ≤ commSet θ₁ θ₂ x := by
  classical
  by_cases hx : ∃ y z : G, ⁅y, z⁆ = x
  · obtain ⟨y, z, hyz⟩ := hx
    exact (inf_le_inf (LSubset.tail_le θ₁ y) (LSubset.tail_le θ₂ z)).trans (le_commSet hyz)
  · rw [commSet_apply_of_not_exists hx]

/-- Tail lower bound `LSubset.tail θ₁ ⊓ LSubset.tail θ₂ ≤ LSubset.tail (commSet θ₁ θ₂)`. -/
lemma tail_inf_tail_le_commSet_tail (θ₁ θ₂ : G → L) :
    LSubset.tail θ₁ ⊓ LSubset.tail θ₂ ≤ LSubset.tail (commSet θ₁ θ₂) :=
  LSubset.le_tail_iff.mpr (tail_inf_tail_le_commSet θ₁ θ₂)

/-- Monotonicity of `LSubgroup.commSet` in both arguments. -/
@[gcongr]
lemma commSet_mono {θ₁ θ₁' θ₂ θ₂' : G → L} (h₁ : θ₁ ≤ θ₁') (h₂ : θ₂ ≤ θ₂') :
    commSet θ₁ θ₂ ≤ commSet θ₁' θ₂' := by
  intro x
  refine commSet_le (fun y z hyz ↦ (inf_le_inf (h₁ y) (h₂ z)).trans (le_commSet hyz))
    (fun _ ↦ (inf_le_inf (LSubset.tail_mono h₁) (LSubset.tail_mono h₂)).trans
      (tail_inf_tail_le_commSet θ₁' θ₂' x))

/-- Swapping arguments in `LSubgroup.commSet` corresponds to inverting the group argument. -/
lemma commSet_apply_comm_inv (θ₁ θ₂ : G → L) (x : G) :
    commSet θ₁ θ₂ x = commSet θ₂ θ₁ x⁻¹ := by
  refine le_antisymm ?_ ?_
  · refine commSet_le (fun y z hyz ↦ ?_) (fun _ ↦ ?_)
    · have hzy : ⁅z, y⁆ = x⁻¹ := by rw [← commutatorElement_inv, hyz]
      rw [inf_comm]
      exact le_commSet hzy
    · rw [inf_comm]
      exact tail_inf_tail_le_commSet θ₂ θ₁ x⁻¹
  · refine commSet_le (fun y z hyz ↦ ?_) (fun _ ↦ ?_)
    · have hzy : ⁅z, y⁆ = x := by
        rw [← inv_inv x, ← hyz, commutatorElement_inv]
      rw [inf_comm]
      exact le_commSet hzy
    · rw [inf_comm]
      exact tail_inf_tail_le_commSet θ₁ θ₂ x

/-- Evaluation of `commSet` on bundled $L$-subgroups at the identity element `1`. -/
@[simp]
lemma commSet_apply_one (θ₁ θ₂ : LSubgroup G L) :
    commSet (θ₁ : G → L) θ₂ 1 = θ₁ 1 ⊓ θ₂ 1 := by
  refine le_antisymm ?_ (le_commSet (commutatorElement_one_right (1 : G)))
  exact commSet_le (fun y z _ ↦ inf_le_inf (θ₁.apply_le_one y) (θ₂.apply_le_one z))
    (fun hx ↦ absurd ⟨1, 1, commutatorElement_one_right 1⟩ hx)

/-- Global upper bound `commSet θ₁ θ₂ ≤ const (θ₁ 1 ⊓ θ₂ 1)` for bundled $L$-subgroups. -/
lemma commSet_le_const (θ₁ θ₂ : LSubgroup G L) :
    commSet (θ₁ : G → L) θ₂ ≤ const (θ₁ 1 ⊓ θ₂ 1) := by
  intro x
  refine commSet_le (fun y z _ ↦ inf_le_inf (θ₁.apply_le_one y) (θ₂.apply_le_one z))
    (fun _ ↦ inf_le_inf (LSubset.tail_le (θ₁ : G → L) 1) (LSubset.tail_le (θ₂ : G → L) 1))

/-- The tip of `commSet θ₁ θ₂` for bundled $L$-subgroups equals `θ₁ 1 ⊓ θ₂ 1`. -/
lemma commSet_tip (θ₁ θ₂ : LSubgroup G L) :
    LSubset.tip (commSet (θ₁ : G → L) θ₂) = θ₁ 1 ⊓ θ₂ 1 := by
  refine le_antisymm (LSubset.tip_le_iff.mpr (commSet_le_const θ₁ θ₂)) ?_
  rw [← commSet_apply_one θ₁ θ₂]
  exact LSubset.le_tip _ 1

/-- If `θ₁ ≤ μ` and `θ₂ ≤ μ` for an $L$-subgroup `μ`, then `commSet θ₁ θ₂ ≤ μ`. -/
lemma commSet_le_of_le {μ : LSubgroup G L} {θ₁ θ₂ : G → L}
    (h₁ : θ₁ ≤ μ) (h₂ : θ₂ ≤ μ) : commSet θ₁ θ₂ ≤ μ := by
  intro x
  refine commSet_le (fun y z hyz ↦ ?_)
    (fun _ ↦ (inf_le_left.trans (LSubset.tail_le θ₁ x)).trans (h₁ x))
  have hmul : (μ y ⊓ μ z) ⊓ (μ y⁻¹ ⊓ μ z⁻¹) ≤ μ ⁅y, z⁆ := by
    have h1 : μ y ⊓ μ z ≤ μ (y * z) := μ.min_le_mul y z
    have h2 : μ y⁻¹ ⊓ μ z⁻¹ ≤ μ (y⁻¹ * z⁻¹) := μ.min_le_mul y⁻¹ z⁻¹
    have h3 : μ (y * z) ⊓ μ (y⁻¹ * z⁻¹) ≤ μ ((y * z) * (y⁻¹ * z⁻¹)) := μ.min_le_mul _ _
    have heq : (y * z) * (y⁻¹ * z⁻¹) = ⁅y, z⁆ := by
      rw [commutatorElement_def]
      group
    exact (inf_le_inf h1 h2).trans (heq ▸ h3)
  have hinf : θ₁ y ⊓ θ₂ z ≤ (μ y ⊓ μ z) ⊓ (μ y⁻¹ ⊓ μ z⁻¹) := by
    rw [μ.apply_inv, μ.apply_inv, inf_idem]
    exact inf_le_inf (h₁ y) (h₂ z)
  exact hinf.trans (hyz ▸ hmul)

/-- If `θ₁ ≤ μ` and `θ₂.IsNormalIn μ`, then `commSet θ₁ θ₂ ≤ θ₂`. -/
lemma commSet_le_of_isNormalIn_right {θ₁ : G → L} {θ₂ μ : LSubgroup G L}
    (h₁ : θ₁ ≤ μ) (h₂ : θ₂.IsNormalIn μ) : commSet θ₁ (θ₂ : G → L) ≤ θ₂ := by
  intro x
  refine commSet_le (fun y z hyz ↦ ?_)
    (fun _ ↦ inf_le_right.trans (LSubset.tail_le (θ₂ : G → L) x))
  have hconj : θ₁ y ⊓ θ₂ z ≤ θ₂ (y * z * y⁻¹) := by
    rw [inf_comm]
    exact (inf_le_inf_left _ (h₁ y)).trans (h₂.2 z y)
  have hinv : θ₁ y ⊓ θ₂ z ≤ θ₂ z⁻¹ :=
    inf_le_right.trans (θ₂.apply_inv z).ge
  have heq : (y * z * y⁻¹) * z⁻¹ = ⁅y, z⁆ := by
    rw [commutatorElement_def]
  exact (le_inf hconj hinv).trans ((heq ▸ θ₂.min_le_mul _ _).trans (hyz ▸ le_rfl))

/-- If `θ₁.IsNormalIn μ` and `θ₂ ≤ μ`, then `commSet θ₁ θ₂ ≤ θ₁`. -/
lemma commSet_le_of_isNormalIn_left {θ₁ μ : LSubgroup G L} {θ₂ : G → L}
    (h₁ : θ₁.IsNormalIn μ) (h₂ : θ₂ ≤ μ) : commSet (θ₁ : G → L) θ₂ ≤ θ₁ := by
  intro x
  refine commSet_le (fun y z hyz ↦ ?_)
    (fun _ ↦ inf_le_left.trans (LSubset.tail_le (θ₁ : G → L) x))
  have hconj : θ₁ y ⊓ θ₂ z ≤ θ₁ (z * y⁻¹ * z⁻¹) := by
    have hinv : θ₁ y ⊓ θ₂ z ≤ θ₁ y⁻¹ ⊓ μ z :=
      inf_le_inf (θ₁.apply_inv y).ge (h₂ z)
    exact hinv.trans (h₁.2 y⁻¹ z)
  have heq : y * (z * y⁻¹ * z⁻¹) = ⁅y, z⁆ := by
    rw [commutatorElement_def]
    group
  exact (le_inf inf_le_left hconj).trans ((heq ▸ θ₁.min_le_mul _ _).trans (hyz ▸ le_rfl))

/-- The commutator $L$-subgroup `[θ₁, θ₂] := gen (commSet θ₁ θ₂)` of two $L$-subgroups
`θ₁ θ₂ : LSubgroup G L`. -/
noncomputable def commutator (θ₁ θ₂ : LSubgroup G L) : LSubgroup G L :=
  gen (commSet θ₁ θ₂)

/-- Definitional formula for `LSubgroup.commutator`. -/
lemma commutator_def (θ₁ θ₂ : LSubgroup G L) :
    commutator θ₁ θ₂ = gen (commSet θ₁ θ₂) := rfl

/-- Pointwise evaluation formula for `LSubgroup.commutator`. -/
lemma commutator_apply (θ₁ θ₂ : LSubgroup G L) (x : G) :
    (commutator θ₁ θ₂) x = gen (commSet θ₁ θ₂) x := rfl

/-- The commutator $L$-subset lies below the commutator $L$-subgroup. -/
lemma commSet_le_commutator (θ₁ θ₂ : LSubgroup G L) :
    commSet (θ₁ : G → L) θ₂ ≤ commutator θ₁ θ₂ :=
  le_gen (commSet (θ₁ : G → L) θ₂)

/-- Universal property of `LSubgroup.commutator`: `commutator θ₁ θ₂ ≤ ν ↔ commSet θ₁ θ₂ ≤ ν`. -/
lemma commutator_le {θ₁ θ₂ ν : LSubgroup G L} :
    commutator θ₁ θ₂ ≤ ν ↔ commSet (θ₁ : G → L) θ₂ ≤ ν :=
  gen_le_iff

/-- Monotonicity of `LSubgroup.commutator` in both arguments. -/
@[gcongr]
lemma commutator_mono {θ₁ θ₁' θ₂ θ₂' : LSubgroup G L} (h₁ : θ₁ ≤ θ₁') (h₂ : θ₂ ≤ θ₂') :
    commutator θ₁ θ₂ ≤ commutator θ₁' θ₂' :=
  gen_mono (commSet_mono h₁ h₂)

/-- If `θ₁ ≤ μ` and `θ₂ ≤ μ`, then `commutator θ₁ θ₂ ≤ μ`. -/
lemma commutator_le_of_le {θ₁ θ₂ μ : LSubgroup G L} (h₁ : θ₁ ≤ μ) (h₂ : θ₂ ≤ μ) :
    commutator θ₁ θ₂ ≤ μ :=
  gen_le (commSet_le_of_le h₁ h₂)

/-- Commutator $L$-subgroups are symmetric: `commutator θ₁ θ₂ = commutator θ₂ θ₁`. -/
theorem commutator_comm (θ₁ θ₂ : LSubgroup G L) :
    commutator θ₁ θ₂ = commutator θ₂ θ₁ := by
  refine le_antisymm (commutator_le.mpr fun x ↦ ?_) (commutator_le.mpr fun x ↦ ?_)
  · rw [commSet_apply_comm_inv, ← (commutator θ₂ θ₁).apply_inv x]
    exact commSet_le_commutator θ₂ θ₁ x⁻¹
  · rw [commSet_apply_comm_inv, ← (commutator θ₁ θ₂).apply_inv x]
    exact commSet_le_commutator θ₁ θ₂ x⁻¹

/-- Evaluation of `LSubgroup.commutator θ₁ θ₂` at the identity element `1`. -/
@[simp]
lemma commutator_apply_one (θ₁ θ₂ : LSubgroup G L) :
    commutator θ₁ θ₂ 1 = θ₁ 1 ⊓ θ₂ 1 := by
  refine le_antisymm ?_ ?_
  · exact (commutator_le.mpr (commSet_le_const θ₁ θ₂)) 1
  · rw [← commSet_apply_one θ₁ θ₂]
    exact commSet_le_commutator θ₁ θ₂ 1

/-- The tip of `commutator θ₁ θ₂` equals `θ₁ 1 ⊓ θ₂ 1`. -/
lemma commutator_tip (θ₁ θ₂ : LSubgroup G L) :
    LSubset.tip (commutator θ₁ θ₂) = θ₁ 1 ⊓ θ₂ 1 := by
  rw [tip_eq_apply_one, commutator_apply_one]

/-- Tail lower bound `LSubset.tail θ₁ ⊓ LSubset.tail θ₂ ≤ LSubset.tail (commutator θ₁ θ₂)`. -/
lemma tail_inf_tail_le_commutator_tail (θ₁ θ₂ : LSubgroup G L) :
    LSubset.tail (θ₁ : G → L) ⊓ LSubset.tail (θ₂ : G → L) ≤
      LSubset.tail (commutator θ₁ θ₂) :=
  (tail_inf_tail_le_commSet_tail (θ₁ : G → L) θ₂).trans
    (LSubset.tail_mono (commSet_le_commutator θ₁ θ₂))

/-- When `θ₁, θ₂ ≤ μ` share the tail of `μ`, `commutator θ₁ θ₂` also has tail `LSubset.tail μ`.
-/
lemma commutator_tail_eq_of_le {θ₁ θ₂ μ : LSubgroup G L}
    (h₁ : θ₁ ≤ μ) (h₂ : θ₂ ≤ μ)
    (ht₁ : LSubset.tail (θ₁ : G → L) = LSubset.tail μ)
    (ht₂ : LSubset.tail (θ₂ : G → L) = LSubset.tail μ) :
    LSubset.tail (commutator θ₁ θ₂ : G → L) = LSubset.tail μ := by
  refine le_antisymm (LSubset.tail_mono (commutator_le_of_le h₁ h₂)) ?_
  have h := tail_inf_tail_le_commutator_tail θ₁ θ₂
  rwa [ht₁, ht₂, inf_idem] at h

/-- The tail of `commutator μ μ` equals `LSubset.tail μ`. -/
lemma commutator_tail_self (μ : LSubgroup G L) :
    LSubset.tail (commutator μ μ : G → L) = LSubset.tail μ :=
  commutator_tail_eq_of_le le_rfl le_rfl rfl rfl

/-- If `θ₁ ≤ μ` and `θ₂.IsNormalIn μ`, then `commutator θ₁ θ₂ ≤ θ₂`. -/
lemma commutator_le_of_isNormalIn_right {θ₁ θ₂ μ : LSubgroup G L}
    (h₁ : θ₁ ≤ μ) (h₂ : θ₂.IsNormalIn μ) : commutator θ₁ θ₂ ≤ θ₂ :=
  commutator_le.mpr (commSet_le_of_isNormalIn_right h₁ h₂)

/-- If `θ₁.IsNormalIn μ` and `θ₂ ≤ μ`, then `commutator θ₁ θ₂ ≤ θ₁`. -/
lemma commutator_le_of_isNormalIn_left {θ₁ θ₂ μ : LSubgroup G L}
    (h₁ : θ₁.IsNormalIn μ) (h₂ : θ₂ ≤ μ) : commutator θ₁ θ₂ ≤ θ₁ :=
  commutator_le.mpr (commSet_le_of_isNormalIn_left h₁ h₂)

/-- The commutator of `μ.trivialSubgroup` with `μ` on the left equals `μ.trivialSubgroup`. -/
@[simp]
lemma commutator_trivialSubgroup_left (μ : LSubgroup G L) :
    commutator μ.trivialSubgroup μ = μ.trivialSubgroup := by
  refine le_antisymm (commutator_le.mpr fun x ↦ ?_) fun x ↦ ?_
  · classical
    by_cases hx1 : x = 1
    · subst hx1
      rw [commSet_apply_one, trivialSubgroup_one, inf_idem]
    · rw [trivialSubgroup_apply_of_ne_one μ hx1]
      refine commSet_le (fun y z hyz ↦ ?_) (fun _ ↦ ?_)
      · have hy1 : y ≠ 1 := by
          intro hy
          subst hy
          rw [commutatorElement_one_left] at hyz
          exact hx1 hyz.symm
        rw [trivialSubgroup_apply_of_ne_one μ hy1]
        exact inf_le_left
      · rw [trivialSubgroup_tail, inf_idem]
  · classical
    by_cases hx1 : x = 1
    · subst hx1
      simp
    · rw [trivialSubgroup_apply_of_ne_one μ hx1]
      have htail : LSubset.tail (μ.trivialSubgroup : G → L) ⊓ LSubset.tail (μ : G → L) =
          LSubset.tail (μ : G → L) := by
        rw [trivialSubgroup_tail, inf_idem]
      exact htail ▸ (tail_inf_tail_le_commutator_tail μ.trivialSubgroup μ).trans
        (LSubset.tail_le _ x)

/-- The commutator of `μ` with `μ.trivialSubgroup` on the right equals `μ.trivialSubgroup`. -/
@[simp]
lemma commutator_trivialSubgroup_right (μ : LSubgroup G L) :
    commutator μ μ.trivialSubgroup = μ.trivialSubgroup := by
  rw [commutator_comm, commutator_trivialSubgroup_left]

private lemma gen_char_eq_ofSubgroup {S : Set G} (h1 : (1 : G) ∈ S) :
    gen (LSubset.char (L := L) S) = ofSubgroup (Subgroup.closure S) := by
  refine le_antisymm (gen_le (LSubset.char_mono Subgroup.subset_closure)) ?_
  have hgen1 : (⊤ : L) ≤ gen (LSubset.char (L := L) S) 1 := by
    rw [← LSubset.char_apply_of_mem (L := L) h1]
    exact le_gen _ 1
  have hS : S ⊆ ((gen (LSubset.char (L := L) S)).levelSubgroup ⊤ hgen1 : Set G) := by
    intro x hx
    rw [SetLike.mem_coe, mem_levelSubgroup_iff, ← LSubset.char_apply_of_mem (L := L) hx]
    exact le_gen _ x
  have hclo : Subgroup.closure S ≤ (gen (LSubset.char (L := L) S)).levelSubgroup ⊤ hgen1 :=
    (Subgroup.closure_le _).mpr hS
  intro x
  classical
  by_cases hx : x ∈ Subgroup.closure S
  · rw [ofSubgroup_apply_of_mem hx]
    exact hclo hx
  · rw [ofSubgroup_apply_of_notMem hx]
    exact bot_le

/-- When at least one of `H` or `K` is a proper subgroup of `G`, the $L$-subgroup commutator of
`ofSubgroup H` and `ofSubgroup K` equals `ofSubgroup ⁅H, K⁆`. -/
theorem commutator_ofSubgroup {H K : Subgroup G} (hHK : H ≠ ⊤ ∨ K ≠ ⊤) :
    commutator (ofSubgroup (L := L) H) (ofSubgroup K) = ofSubgroup ⁅H, K⁆ := by
  have htail : LSubset.tail (ofSubgroup (L := L) H : G → L) ⊓
      LSubset.tail (ofSubgroup (L := L) K : G → L) = ⊥ := by
    rcases hHK with hH | hK
    · have hex : ∃ g : G, g ∉ H := by
        by_contra hcon
        push Not at hcon
        exact hH (eq_top_iff.mpr fun g _ ↦ hcon g)
      obtain ⟨g, hg⟩ := hex
      have hle : LSubset.tail (ofSubgroup (L := L) H : G → L) ≤ ⊥ :=
        (LSubset.tail_le _ g).trans (ofSubgroup_apply_of_notMem hg).le
      exact le_bot_iff.mp (inf_le_left.trans hle)
    · have hex : ∃ g : G, g ∉ K := by
        by_contra hcon
        push Not at hcon
        exact hK (eq_top_iff.mpr fun g _ ↦ hcon g)
      obtain ⟨g, hg⟩ := hex
      have hle : LSubset.tail (ofSubgroup (L := L) K : G → L) ≤ ⊥ :=
        (LSubset.tail_le _ g).trans (ofSubgroup_apply_of_notMem hg).le
      exact le_bot_iff.mp (inf_le_right.trans hle)
  let S : Set G := {x : G | ∃ y ∈ H, ∃ z ∈ K, ⁅y, z⁆ = x}
  have hcommSet : commSet (ofSubgroup (L := L) H : G → L) (ofSubgroup K) = LSubset.char S := by
    ext x
    classical
    by_cases hx : x ∈ S
    · rw [LSubset.char_apply_of_mem hx]
      obtain ⟨y, hy, z, hz, hyz⟩ := hx
      refine le_antisymm le_top ?_
      have htop : (⊤ : L) = ofSubgroup (L := L) H y ⊓ ofSubgroup (L := L) K z := by
        rw [ofSubgroup_apply_of_mem hy, ofSubgroup_apply_of_mem hz, inf_top_eq]
      exact htop.le.trans (le_commSet hyz)
    · rw [LSubset.char_apply_of_notMem hx]
      refine le_antisymm ?_ bot_le
      refine commSet_le (fun y z hyz ↦ ?_) (fun _ ↦ htail.le)
      by_cases hy : y ∈ H <;> by_cases hz : z ∈ K
      · exact absurd ⟨y, hy, z, hz, hyz⟩ hx
      · simp [LSubset.char_apply_of_notMem hz]
      · simp [LSubset.char_apply_of_notMem hy]
      · simp [LSubset.char_apply_of_notMem hy]
  have h1S : (1 : G) ∈ S := ⟨1, H.one_mem, 1, K.one_mem, commutatorElement_one_right 1⟩
  rw [commutator_def, hcommSet, gen_char_eq_ofSubgroup h1S, Subgroup.commutator_def]

end Commutator

section CommutatorFrame

variable {G L : Type*} [Group G] [Order.Frame L]

/-- Over a frame, if `θ₁.IsNormalIn μ` and `θ₂.IsNormalIn μ`, then `commSet θ₁ θ₂` satisfies
the conjugation bound `commSet θ₁ θ₂ x ⊓ μ g ≤ commSet θ₁ θ₂ (g * x * g⁻¹)`. -/
lemma commSet_conj_ge {θ₁ θ₂ μ : LSubgroup G L}
    (h₁ : θ₁.IsNormalIn μ) (h₂ : θ₂.IsNormalIn μ) (x g : G) :
    commSet (θ₁ : G → L) θ₂ x ⊓ μ g ≤ commSet (θ₁ : G → L) θ₂ (g * x * g⁻¹) := by
  classical
  by_cases hx : ∃ y z : G, ⁅y, z⁆ = x
  · rw [commSet_apply_of_exists hx, iSup_inf_eq]
    refine iSup_le fun p ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun hp ↦ ?_
    have hconj : ⁅g * p.1 * g⁻¹, g * p.2 * g⁻¹⁆ = g * x * g⁻¹ := by
      rw [← conjugate_commutatorElement, hp]
    have hle : (θ₁ p.1 ⊓ θ₂ p.2) ⊓ μ g ≤ θ₁ (g * p.1 * g⁻¹) ⊓ θ₂ (g * p.2 * g⁻¹) :=
      le_inf ((inf_le_inf_right _ inf_le_left).trans (h₁.2 p.1 g))
        ((inf_le_inf_right _ inf_le_right).trans (h₂.2 p.2 g))
    exact hle.trans (le_commSet hconj)
  · have hgx : ¬ ∃ y z : G, ⁅y, z⁆ = g * x * g⁻¹ := by
      rintro ⟨y, z, hyz⟩
      apply hx
      refine ⟨g⁻¹ * y * g, g⁻¹ * z * g, ?_⟩
      have hconj : ⁅g⁻¹ * y * g, g⁻¹ * z * g⁆ = g⁻¹ * ⁅y, z⁆ * g := by
        simpa only [inv_inv] using (conjugate_commutatorElement y z g⁻¹).symm
      rw [hconj, hyz]
      group
    rw [commSet_apply_of_not_exists hx, commSet_apply_of_not_exists hgx]
    exact inf_le_left

private lemma isNormalIn_gen_of_conj_ge {η : G → L} {μ : LSubgroup G L}
    (hημ : η ≤ μ) (hconj : ∀ x g : G, η x ⊓ μ g ≤ η (g * x * g⁻¹)) :
    (gen η).IsNormalIn μ := by
  refine ⟨gen_le hημ, fun x g ↦ ?_⟩
  rw [gen_form, iSup_inf_eq]
  refine iSup_le fun a ↦ ?_
  rw [iSup_inf_eq]
  refine iSup_le fun ha ↦ ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hx ↦ ?_
  have hmem : g * x * g⁻¹ ∈ Subgroup.closure (LSubset.level η (a ⊓ μ g)) := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      refine Subgroup.subset_closure ?_
      rw [LSubset.mem_level_iff] at hy ⊢
      exact (inf_le_inf_right (μ g) hy).trans (hconj y g)
    | one => simp
    | mul u v _ _ hu hv =>
      have heq : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
      rw [heq]
      exact Subgroup.mul_mem _ hu hv
    | inv u _ hu =>
      have heq : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
      rw [heq]
      exact Subgroup.inv_mem _ hu
  rw [gen_form]
  exact le_iSup_of_le (a ⊓ μ g) (le_iSup_of_le (inf_le_left.trans ha)
    (le_iSup_of_le hmem le_rfl))

/-- Over a frame, the commutator of two normal $L$-subgroups of `μ` is normal in `μ`. -/
theorem commutator_isNormalIn {θ₁ θ₂ μ : LSubgroup G L}
    (h₁ : θ₁.IsNormalIn μ) (h₂ : θ₂.IsNormalIn μ) :
    (commutator θ₁ θ₂).IsNormalIn μ :=
  isNormalIn_gen_of_conj_ge (commSet_le_of_le h₁.1 h₂.1) (commSet_conj_ge h₁ h₂)

end CommutatorFrame

/-! ### 2. Descending Central Chain and Nilpotent $L$-Subgroups -/

section DescendingCentralChain

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- The descending central chain of an $L$-subgroup `η`: `Z₀(η) = η` and
`Z_{i+1}(η) = commutator (Z_i(η)) η`. -/
noncomputable def descendingCentralChain (η : LSubgroup G L) : ℕ → LSubgroup G L
  | 0 => η
  | i + 1 => commutator (descendingCentralChain η i) η

/-- Base term of `LSubgroup.descendingCentralChain`. -/
@[simp]
lemma descendingCentralChain_zero (η : LSubgroup G L) :
    descendingCentralChain η 0 = η := rfl

/-- Step formula for `LSubgroup.descendingCentralChain`. -/
lemma descendingCentralChain_succ (η : LSubgroup G L) (i : ℕ) :
    descendingCentralChain η (i + 1) = commutator (descendingCentralChain η i) η := rfl

/-- Every term of `descendingCentralChain η` lies below `η`. -/
lemma descendingCentralChain_le (η : LSubgroup G L) :
    ∀ i : ℕ, descendingCentralChain η i ≤ η
  | 0 => le_rfl
  | i + 1 => commutator_le_of_le (descendingCentralChain_le η i) le_rfl

/-- Every term of `descendingCentralChain η` takes value `η 1` at `1`. -/
@[simp]
lemma descendingCentralChain_apply_one (η : LSubgroup G L) :
    ∀ i : ℕ, descendingCentralChain η i 1 = η 1
  | 0 => rfl
  | i + 1 => by
    rw [descendingCentralChain_succ, commutator_apply_one, descendingCentralChain_apply_one η i,
      inf_idem]

/-- Every term of `descendingCentralChain η` has tip `η 1`. -/
lemma descendingCentralChain_tip (η : LSubgroup G L) (i : ℕ) :
    LSubset.tip (descendingCentralChain η i) = η 1 := by
  rw [tip_eq_apply_one, descendingCentralChain_apply_one]

/-- Every term of `descendingCentralChain η` has tail `LSubset.tail η`. -/
lemma descendingCentralChain_tail (η : LSubgroup G L) :
    ∀ i : ℕ, LSubset.tail (descendingCentralChain η i : G → L) = LSubset.tail η
  | 0 => rfl
  | i + 1 =>
    commutator_tail_eq_of_le (descendingCentralChain_le η i) le_rfl
      (descendingCentralChain_tail η i) rfl

/-- `η.trivialSubgroup` lies below every term of `descendingCentralChain η`. -/
lemma trivialSubgroup_le_descendingCentralChain (η : LSubgroup G L) (i : ℕ) :
    η.trivialSubgroup ≤ descendingCentralChain η i := by
  intro x
  classical
  by_cases hx : x = 1
  · subst hx
    simp
  · rw [trivialSubgroup_apply_of_ne_one η hx, ← descendingCentralChain_tail η i]
    exact LSubset.tail_le _ x

/-- Monotonicity of `LSubgroup.descendingCentralChain` in the $L$-subgroup argument. -/
@[gcongr]
lemma descendingCentralChain_mono {η μ : LSubgroup G L} (h : η ≤ μ) :
    ∀ i : ℕ, descendingCentralChain η i ≤ descendingCentralChain μ i
  | 0 => h
  | i + 1 => commutator_mono (descendingCentralChain_mono h i) h

/-- Once `descendingCentralChain η c = η.trivialSubgroup`, all subsequent terms equal
`η.trivialSubgroup`. -/
lemma descendingCentralChain_eq_trivialSubgroup_of_le {η : LSubgroup G L} {c k : ℕ}
    (hc : descendingCentralChain η c = η.trivialSubgroup) (hck : c ≤ k) :
    descendingCentralChain η k = η.trivialSubgroup := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hck
  induction d with
  | zero => simpa using hc
  | succ d ih =>
    rw [← Nat.add_assoc, descendingCentralChain_succ, ih (Nat.le_add_right c d),
      commutator_trivialSubgroup_left]

/-- For a proper subgroup `H ≠ ⊤`, `descendingCentralChain (ofSubgroup H)` agrees with
`ofSubgroup (H.lowerCentralSeries i)`. -/
theorem descendingCentralChain_ofSubgroup {H : Subgroup G} (hH : H ≠ ⊤) :
    ∀ i : ℕ,
      descendingCentralChain (ofSubgroup (L := L) H) i =
        ofSubgroup (H.lowerCentralSeries i)
  | 0 => rfl
  | i + 1 => by
    rw [descendingCentralChain_succ, descendingCentralChain_ofSubgroup hH i,
      commutator_ofSubgroup (Or.inr hH), Subgroup.lowerCentralSeries_succ]

end DescendingCentralChain

section DescendingCentralChainFrame

variable {G L : Type*} [Group G] [Order.Frame L]

/-- Over a frame, every term of `descendingCentralChain η` is normal in `η`. -/
theorem descendingCentralChain_isNormalIn (η : LSubgroup G L) :
    ∀ i : ℕ, (descendingCentralChain η i).IsNormalIn η
  | 0 => IsNormalIn.refl η
  | i + 1 => commutator_isNormalIn (descendingCentralChain_isNormalIn η i) (IsNormalIn.refl η)

/-- Over a frame, `descendingCentralChain η` is antitone. -/
theorem descendingCentralChain_antitone (η : LSubgroup G L) :
    Antitone (descendingCentralChain η) :=
  antitone_nat_of_succ_le fun i ↦
    commutator_le_of_isNormalIn_left (descendingCentralChain_isNormalIn η i) le_rfl

end DescendingCentralChainFrame

section IsNilpotentDef

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- An $L$-subgroup `μ` is *nilpotent* if `LSubset.tip μ ≠ LSubset.tail μ` and its descending
central chain reaches `μ.trivialSubgroup` in finitely many steps. -/
def IsNilpotent (μ : LSubgroup G L) : Prop :=
  LSubset.tip (μ : G → L) ≠ LSubset.tail μ ∧
    ∃ c : ℕ, descendingCentralChain μ c = μ.trivialSubgroup

/-- Definitional characterization of `LSubgroup.IsNilpotent`. -/
lemma isNilpotent_def (μ : LSubgroup G L) :
    μ.IsNilpotent ↔
      LSubset.tip (μ : G → L) ≠ LSubset.tail μ ∧
        ∃ c : ℕ, descendingCentralChain μ c = μ.trivialSubgroup :=
  Iff.rfl

/-- Unfolding lemma for `LSubgroup.IsNilpotent`. -/
@[simp, grind =]
lemma isNilpotent_iff {μ : LSubgroup G L} :
    μ.IsNilpotent ↔
      LSubset.tip (μ : G → L) ≠ LSubset.tail μ ∧
        ∃ c : ℕ, descendingCentralChain μ c = μ.trivialSubgroup :=
  Iff.rfl

/-- A nilpotent $L$-subgroup has distinct tip and tail. -/
lemma IsNilpotent.tip_ne_tail {μ : LSubgroup G L} (h : μ.IsNilpotent) :
    LSubset.tip (μ : G → L) ≠ LSubset.tail μ :=
  h.1

/-- A nilpotent $L$-subgroup has a finite descending central chain reaching `μ.trivialSubgroup`. -/
lemma IsNilpotent.exists_descendingCentralChain_eq {μ : LSubgroup G L} (h : μ.IsNilpotent) :
    ∃ c : ℕ, descendingCentralChain μ c = μ.trivialSubgroup :=
  h.2

private lemma ofSubgroup_trivialSubgroup {H : Subgroup G} (hH : H ≠ ⊤) :
    (ofSubgroup (L := L) H).trivialSubgroup = ofSubgroup (⊥ : Subgroup G) := by
  have hex : ∃ g : G, g ∉ H := by
    by_contra hcon
    push Not at hcon
    exact hH (eq_top_iff.mpr fun g _ ↦ hcon g)
  obtain ⟨g, hg⟩ := hex
  have htail : LSubset.tail (ofSubgroup (L := L) H : G → L) = ⊥ :=
    le_bot_iff.mp ((LSubset.tail_le _ g).trans (ofSubgroup_apply_of_notMem hg).le)
  ext x
  classical
  by_cases hx : x = 1
  · subst hx
    simp
  · rw [trivialSubgroup_apply_of_ne_one _ hx, htail,
      ofSubgroup_apply_of_notMem (Subgroup.mem_bot.not.mpr hx)]

/-- Over a nontrivial complete lattice, the characteristic $L$-subgroup of a proper subgroup
`H ≠ ⊤` is nilpotent iff `H` is nilpotent as a group. -/
theorem ofSubgroup_isNilpotent_iff [Nontrivial L] {H : Subgroup G} (hH : H ≠ ⊤) :
    (ofSubgroup (L := L) H).IsNilpotent ↔ Group.IsNilpotent H := by
  have hex : ∃ g : G, g ∉ H := by
    by_contra hcon
    push Not at hcon
    exact hH (eq_top_iff.mpr fun g _ ↦ hcon g)
  obtain ⟨g, hg⟩ := hex
  have htip : LSubset.tip (ofSubgroup (L := L) H : G → L) = ⊤ := by
    rw [tip_eq_apply_one, ofSubgroup_apply_of_mem H.one_mem]
  have htail : LSubset.tail (ofSubgroup (L := L) H : G → L) = ⊥ :=
    le_bot_iff.mp ((LSubset.tail_le _ g).trans (ofSubgroup_apply_of_notMem hg).le)
  have hne : LSubset.tip (ofSubgroup (L := L) H : G → L) ≠
      LSubset.tail (ofSubgroup (L := L) H : G → L) := by
    rw [htip, htail]
    exact top_ne_bot
  rw [isNilpotent_iff, Subgroup.isNilpotent_iff_lowerCentralSeries]
  refine ⟨fun ⟨_, c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨hne, c, ?_⟩⟩
  · rw [descendingCentralChain_ofSubgroup hH c, ofSubgroup_trivialSubgroup hH] at hc
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (Subgroup.mem_bot.mp hx) ▸ Subgroup.one_mem _⟩
    rw [Subgroup.mem_bot]
    by_contra hx1
    have heq := congrArg (fun μ : LSubgroup G L ↦ μ x) hc
    rw [ofSubgroup_apply_of_mem hx,
      ofSubgroup_apply_of_notMem (Subgroup.mem_bot.not.mpr hx1)] at heq
    exact top_ne_bot heq
  · rw [descendingCentralChain_ofSubgroup hH c, ofSubgroup_trivialSubgroup hH, hc]

/-- No constant $L$-subgroup `const a` is nilpotent, since its tip equals its tail. -/
lemma not_isNilpotent_const (a : L) : ¬ (const (G := G) a).IsNilpotent := by
  intro h
  apply h.tip_ne_tail
  have htip : LSubset.tip (const (G := G) a : G → L) = a := by
    rw [tip_eq_apply_one, const_apply]
  have htail : LSubset.tail (const (G := G) a : G → L) = a :=
    le_antisymm ((LSubset.tail_le _ 1).trans (const_apply a 1).le)
      (LSubset.le_tail_iff.mpr fun _ ↦ le_rfl)
  exact htip.trans htail.symm

/-- The top $L$-subgroup `⊤` is never nilpotent. -/
lemma not_isNilpotent_top : ¬ (⊤ : LSubgroup G L).IsNilpotent :=
  not_isNilpotent_const ⊤

end IsNilpotentDef

/-! ### 3. Normalizer Series and Subnormality in Nilpotent $L$-Groups -/

section NormalizerSeries

variable {G L : Type*} [Group G] [Order.Frame L]

/-- The ascending normalizer series of `η` in `μ`: `η₀ = η` and `η_{i+1} = normalizer η_i μ`. -/
def normalizerSeries (η μ : LSubgroup G L) : ℕ → LSubgroup G L
  | 0 => η
  | i + 1 => normalizer (normalizerSeries η μ i) μ

/-- Base term of `LSubgroup.normalizerSeries`. -/
@[simp]
lemma normalizerSeries_zero (η μ : LSubgroup G L) :
    normalizerSeries η μ 0 = η := rfl

/-- Step formula for `LSubgroup.normalizerSeries`. -/
lemma normalizerSeries_succ (η μ : LSubgroup G L) (i : ℕ) :
    normalizerSeries η μ (i + 1) = normalizer (normalizerSeries η μ i) μ := rfl

/-- When `η ≤ μ`, every term of `normalizerSeries η μ` lies below `μ`. -/
lemma normalizerSeries_le {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    ∀ i : ℕ, normalizerSeries η μ i ≤ μ
  | 0 => hημ
  | _ + 1 => normalizer_le _ μ

/-- Step inclusion `normalizerSeries η μ i ≤ normalizerSeries η μ (i + 1)` when `η ≤ μ`. -/
lemma le_normalizerSeries_succ {η μ : LSubgroup G L} (hημ : η ≤ μ) (i : ℕ) :
    normalizerSeries η μ i ≤ normalizerSeries η μ (i + 1) :=
  le_normalizer (normalizerSeries_le hημ i)

/-- Monotonicity of `normalizerSeries η μ` when `η ≤ μ`. -/
theorem normalizerSeries_monotone {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    Monotone (normalizerSeries η μ) :=
  monotone_nat_of_le_succ (le_normalizerSeries_succ hημ)

/-- `η` lies below every term of `normalizerSeries η μ` when `η ≤ μ`. -/
lemma le_normalizerSeries {η μ : LSubgroup G L} (hημ : η ≤ μ) (i : ℕ) :
    η ≤ normalizerSeries η μ i :=
  normalizerSeries_monotone hημ (Nat.zero_le i)

/-- Each term `normalizerSeries η μ i` is normal in `normalizerSeries η μ (i + 1)` when `η ≤ μ`.
-/
theorem normalizerSeries_isNormalIn_succ {η μ : LSubgroup G L} (hημ : η ≤ μ) (i : ℕ) :
    (normalizerSeries η μ i).IsNormalIn (normalizerSeries η μ (i + 1)) :=
  isNormalIn_normalizer (normalizerSeries_le hημ i)

/-- Once `normalizerSeries η μ m = μ`, all subsequent terms equal `μ`. -/
lemma normalizerSeries_eq_of_le {η μ : LSubgroup G L} {m k : ℕ}
    (hm : normalizerSeries η μ m = μ) (hmk : m ≤ k) :
    normalizerSeries η μ k = μ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    rw [← Nat.add_assoc, normalizerSeries_succ, ih (Nat.le_add_right m d), normalizer_self]

private lemma trivialSubgroup_le_of_tip_eq_tail_eq {η μ : LSubgroup G L}
    (htip : LSubset.tip (η : G → L) = LSubset.tip μ)
    (htail : LSubset.tail (η : G → L) = LSubset.tail μ) :
    μ.trivialSubgroup ≤ η := by
  rw [η.tip_eq_apply_one, μ.tip_eq_apply_one] at htip
  intro x
  classical
  by_cases hx : x = 1
  · subst hx
    rw [trivialSubgroup_one, htip]
  · rw [trivialSubgroup_apply_of_ne_one μ hx, ← htail]
    exact LSubset.tail_le _ x

private lemma conjPt_le_of_descendingCentralChain_succ_le {μ θ : LSubgroup G L} {k : ℕ}
    (hθμ : θ ≤ μ) (hzk : descendingCentralChain μ (k + 1) ≤ θ)
    {z : G} {b : L} (hb : b ≤ descendingCentralChain μ k z) :
    θ.conjPt b z ≤ θ := by
  intro x
  have h1 : b ⊓ θ (z * x * z⁻¹) ≤ descendingCentralChain μ k z⁻¹ ⊓ μ (z * x * z⁻¹) := by
    refine inf_le_inf ?_ (hθμ _)
    simpa only [(descendingCentralChain μ k).apply_inv] using hb
  have h2 : descendingCentralChain μ k z⁻¹ ⊓ μ (z * x * z⁻¹) ≤ θ ⁅z⁻¹, z * x * z⁻¹⁆ :=
    (le_commSet rfl).trans ((commSet_le_commutator _ _ _).trans (hzk _))
  have h3 : b ⊓ θ (z * x * z⁻¹) ≤ θ ⁅z⁻¹, z * x * z⁻¹⁆ ⊓ θ (z * x * z⁻¹) :=
    le_inf (h1.trans h2) inf_le_right
  have heq : ⁅z⁻¹, z * x * z⁻¹⁆ * (z * x * z⁻¹) = x := by
    rw [commutatorElement_def]
    group
  calc
    θ.conjPt b z x = b ⊓ θ (z * x * z⁻¹) := rfl
    _ ≤ θ ⁅z⁻¹, z * x * z⁻¹⁆ ⊓ θ (z * x * z⁻¹) := h3
    _ ≤ θ (⁅z⁻¹, z * x * z⁻¹⁆ * (z * x * z⁻¹)) := θ.min_le_mul _ _
    _ = θ x := by rw [heq]

/-- Key inclusion comparing the descending central chain and the ascending normalizer series:
if `η ≤ μ` shares the tip and tail of `μ` and `descendingCentralChain μ c = μ.trivialSubgroup`,
then `descendingCentralChain μ (c - i) ≤ normalizerSeries η μ i` for all `i ≤ c`. -/
theorem descendingCentralChain_le_normalizerSeries {η μ : LSubgroup G L}
    (hημ : η ≤ μ) (htip : LSubset.tip (η : G → L) = LSubset.tip μ)
    (htail : LSubset.tail (η : G → L) = LSubset.tail μ)
    {c : ℕ} (hc : descendingCentralChain μ c = μ.trivialSubgroup) :
    ∀ i : ℕ, i ≤ c → descendingCentralChain μ (c - i) ≤ normalizerSeries η μ i
  | 0, _ => by
    rw [Nat.sub_zero, hc, normalizerSeries_zero]
    exact trivialSubgroup_le_of_tip_eq_tail_eq htip htail
  | i + 1, hi1 => by
    have hi : i ≤ c := Nat.le_of_succ_le hi1
    have hsub : c - i = (c - (i + 1)) + 1 := by omega
    have hih : descendingCentralChain μ (c - (i + 1) + 1) ≤ normalizerSeries η μ i :=
      hsub ▸ descendingCentralChain_le_normalizerSeries hημ htip htail hc i hi
    have hθμ : normalizerSeries η μ i ≤ μ := normalizerSeries_le hημ i
    intro z
    rw [normalizerSeries_succ, normalizer_eq_iSup_conjPt_symm]
    refine le_iSup_of_le (descendingCentralChain μ (c - (i + 1)) z) (le_iSup_of_le ?_ le_rfl)
    refine ⟨descendingCentralChain_le μ (c - (i + 1)) z, ?_, ?_⟩
    · exact conjPt_le_of_descendingCentralChain_succ_le hθμ hih le_rfl
    · exact conjPt_le_of_descendingCentralChain_succ_le hθμ hih
        ((descendingCentralChain μ (c - (i + 1))).apply_inv z).ge

/-- When `η ≤ μ` shares the tip and tail of `μ` and
`descendingCentralChain μ c = μ.trivialSubgroup`, the ascending normalizer series reaches `μ` at
step `c`: `normalizerSeries η μ c = μ`. -/
theorem normalizerSeries_eq_of_descendingCentralChain_eq {η μ : LSubgroup G L}
    (hημ : η ≤ μ) (htip : LSubset.tip (η : G → L) = LSubset.tip μ)
    (htail : LSubset.tail (η : G → L) = LSubset.tail μ)
    {c : ℕ} (hc : descendingCentralChain μ c = μ.trivialSubgroup) :
    normalizerSeries η μ c = μ := by
  refine le_antisymm (normalizerSeries_le hημ c) ?_
  have h := descendingCentralChain_le_normalizerSeries hημ htip htail hc c le_rfl
  rwa [Nat.sub_self, descendingCentralChain_zero] at h

/-- In a nilpotent $L$-group `μ`, for every `η ≤ μ` with the same tip and tail as `μ`,
the ascending normalizer series terminates at `μ` in at most `c` steps where `Z_c(μ)` is the
trivial $L$-subgroup. -/
theorem normalizerSeries_eq_top_of_isNilpotent {η μ : LSubgroup G L}
    (hμ : μ.IsNilpotent) (hημ : η ≤ μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip μ)
    (htail : LSubset.tail (η : G → L) = LSubset.tail μ) :
    ∃ c : ℕ, descendingCentralChain μ c = μ.trivialSubgroup ∧ normalizerSeries η μ c = μ := by
  obtain ⟨c, hc⟩ := hμ.exists_descendingCentralChain_eq
  exact ⟨c, hc, normalizerSeries_eq_of_descendingCentralChain_eq hημ htip htail hc⟩

/-- If `η ≤ μ` shares the tip and tail of `μ` and `descendingCentralChain μ c = μ.trivialSubgroup`,
then `η` is subnormal in `μ`. -/
theorem IsSubnormalIn.of_descendingCentralChain_eq {η μ : LSubgroup G L}
    (hημ : η ≤ μ) (htip : LSubset.tip (η : G → L) = LSubset.tip μ)
    (htail : LSubset.tail (η : G → L) = LSubset.tail μ)
    {c : ℕ} (hc : descendingCentralChain μ c = μ.trivialSubgroup) :
    η.IsSubnormalIn μ := by
  rw [isSubnormalIn_iff_exists_ascending_chain]
  exact ⟨c, normalizerSeries η μ, normalizerSeries_monotone hημ, rfl,
    normalizerSeries_eq_of_descendingCentralChain_eq hημ htip htail hc,
    fun i _ ↦ normalizerSeries_isNormalIn_succ hημ i⟩

/-- In a nilpotent $L$-group `μ` over a frame, every $L$-subgroup `η ≤ μ` having the same tip
and tail as `μ` is subnormal in `μ`. -/
theorem IsSubnormalIn.of_isNilpotent {η μ : LSubgroup G L}
    (hμ : μ.IsNilpotent) (hημ : η ≤ μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip μ)
    (htail : LSubset.tail (η : G → L) = LSubset.tail μ) :
    η.IsSubnormalIn μ := by
  obtain ⟨_, c, hc⟩ := hμ
  exact IsSubnormalIn.of_descendingCentralChain_eq hημ htip htail hc

end NormalizerSeries

/-! ### 4. Concrete Non-Abelian Nilpotent Witness -/

section Witness

private lemma dihedralFour_comm_eq_one_or_r_two (u v : DihedralGroup 4) :
    ⁅u, v⁆ = 1 ∨ ⁅u, v⁆ = DihedralGroup.r 2 := by
  cases u with
  | r i =>
    cases v with
    | r j =>
      left
      fin_cases i <;> fin_cases j <;> decide
    | sr j =>
      fin_cases i <;> fin_cases j <;> decide
  | sr i =>
    cases v with
    | r j =>
      fin_cases i <;> fin_cases j <;> decide
    | sr j =>
      fin_cases i <;> fin_cases j <;> decide

private lemma dihedralFour_r_two_comm (w : DihedralGroup 4) :
    ⁅(DihedralGroup.r 2 : DihedralGroup 4), w⁆ = 1 := by
  cases w with
  | r j => fin_cases j <;> decide
  | sr j => fin_cases j <;> decide

private lemma zpow_eq_one_or_self_of_mul_self_nilp {G : Type*} [Group G] {a : G}
    (ha : a * a = 1) (m : ℤ) : a ^ m = 1 ∨ a ^ m = a := by
  have hnat : ∀ n : ℕ, a ^ n = 1 ∨ a ^ n = a := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rcases ih with h | h
      · right; simp [pow_succ, h]
      · left; simp [pow_succ, h, ha]
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rcases hnat (n + 1) with h | h
    · left; simp [zpow_negSucc, h]
    · right; simp [zpow_negSucc, h, hainv]

/-- Non-abelian class-$2$ nilpotent benchmark in `DihedralGroup 4 × Equiv.Perm (Fin 2)` over
`Prop`: the characteristic $L$-subgroup `μ` of `DihedralGroup 4 × {1}` is nilpotent of exact
class `2`, and the reflection $L$-subgroup `η` of `zpowers (DihedralGroup.sr 0) × {1}` shares the
tip and tail of `μ`, reaches `μ` in two normalizer steps, is subnormal in `μ`, and is not normal
in `μ`. -/
theorem dihedralProdPerm_nilpotent_witness :
    let G := DihedralGroup 4 × Equiv.Perm (Fin 2)
    let H : Subgroup G := Subgroup.prod ⊤ (⊥ : Subgroup (Equiv.Perm (Fin 2)))
    let K : Subgroup G :=
      Subgroup.prod (Subgroup.zpowers (DihedralGroup.sr 0)) (⊥ : Subgroup (Equiv.Perm (Fin 2)))
    let μ : LSubgroup G Prop := ofSubgroup H
    let η : LSubgroup G Prop := ofSubgroup K
    μ.IsNilpotent ∧
      descendingCentralChain μ 1 ≠ μ.trivialSubgroup ∧
      descendingCentralChain μ 2 = μ.trivialSubgroup ∧
      η ≤ μ ∧
      LSubset.tip (η : G → Prop) = LSubset.tip μ ∧
      LSubset.tail (η : G → Prop) = LSubset.tail μ ∧
      normalizerSeries η μ 2 = μ ∧
      η.IsSubnormalIn μ ∧
      ¬ η.IsNormalIn μ := by
  intro G H K μ η
  let witness : G := (1, Equiv.swap (0 : Fin 2) 1)
  have hw_notH : witness ∉ H := by
    intro h
    have h2 : Equiv.swap (0 : Fin 2) 1 = 1 := Subgroup.mem_bot.mp h.2
    exact absurd h2 (by decide)
  have hH_ne_top : H ≠ ⊤ := fun h ↦ hw_notH (h.symm ▸ Subgroup.mem_top witness)
  have hw_notK : witness ∉ K := fun hw ↦
    hw_notH ((Subgroup.prod_mono (le_top : Subgroup.zpowers _ ≤ ⊤) le_rfl) hw)
  have hημ : η ≤ μ := ofSubgroup_mono (Subgroup.prod_mono le_top le_rfl)
  have htip : LSubset.tip (η : G → Prop) = LSubset.tip μ := by
    rw [η.tip_eq_apply_one, μ.tip_eq_apply_one, ofSubgroup_apply_of_mem K.one_mem,
      ofSubgroup_apply_of_mem H.one_mem]
  have htail : LSubset.tail (η : G → Prop) = LSubset.tail μ := by
    have hη_bot : LSubset.tail (η : G → Prop) = False :=
      le_bot_iff.mp ((LSubset.tail_le _ witness).trans (ofSubgroup_apply_of_notMem hw_notK).le)
    have hμ_bot : LSubset.tail (μ : G → Prop) = False :=
      le_bot_iff.mp ((LSubset.tail_le _ witness).trans (ofSubgroup_apply_of_notMem hw_notH).le)
    exact hη_bot.trans hμ_bot.symm
  have h1_ne : descendingCentralChain μ 1 ≠ μ.trivialSubgroup := by
    intro heq
    let r1 : G := (DihedralGroup.r 1, 1)
    let sr0 : G := (DihedralGroup.sr 0, 1)
    let c0 : G := ⁅r1, sr0⁆
    have hc : c0 ∈ H.lowerCentralSeries 1 := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_mem_commutator
        ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩ ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
    have hne1 : c0 ≠ 1 := by
      intro h1
      have h1' :
          ⁅(DihedralGroup.r 1 : DihedralGroup 4), (DihedralGroup.sr 0 : DihedralGroup 4)⁆ = 1 :=
        congrArg Prod.fst h1
      exact absurd h1' (by decide)
    have hval := congrArg (fun ν : LSubgroup G Prop ↦ ν c0) heq
    rw [descendingCentralChain_ofSubgroup hH_ne_top 1, ofSubgroup_trivialSubgroup hH_ne_top,
      ofSubgroup_apply_of_mem hc, ofSubgroup_apply_of_notMem (Subgroup.mem_bot.not.mpr hne1)]
      at hval
    exact top_ne_bot hval
  have h2_eq : descendingCentralChain μ 2 = μ.trivialSubgroup := by
    rw [descendingCentralChain_ofSubgroup hH_ne_top 2, ofSubgroup_trivialSubgroup hH_ne_top]
    refine congrArg (ofSubgroup (L := Prop)) ?_
    rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    let Z₂ : Subgroup G :=
      Subgroup.prod (Subgroup.zpowers (DihedralGroup.r 2)) (⊥ : Subgroup (Equiv.Perm (Fin 2)))
    have h1_le : H.lowerCentralSeries 1 ≤ Z₂ := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
        Subgroup.commutator_le]
      intro a ha b hb
      have ha2 : a.2 = 1 := Subgroup.mem_bot.mp ha.2
      have hb2 : b.2 = 1 := Subgroup.mem_bot.mp hb.2
      refine ⟨?_, ?_⟩
      · change ⁅a.1, b.1⁆ ∈ Subgroup.zpowers (DihedralGroup.r 2)
        rcases dihedralFour_comm_eq_one_or_r_two a.1 b.1 with h1 | hr2
        · rw [h1]
          exact Subgroup.one_mem _
        · rw [hr2]
          exact Subgroup.mem_zpowers _
      · change ⁅a.2, b.2⁆ ∈ (⊥ : Subgroup (Equiv.Perm (Fin 2)))
        rw [ha2, hb2, commutatorElement_one_right]
        exact Subgroup.one_mem _
    intro x hx y hy
    have hxZ : x ∈ Z₂ := h1_le hx
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hxZ.1
    have hx2 : x.2 = 1 := Subgroup.mem_bot.mp hxZ.2
    have hy2 : y.2 = 1 := Subgroup.mem_bot.mp hy.2
    have hr2sq : (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide
    have hfst : ⁅x.1, y.1⁆ = 1 := by
      rcases zpow_eq_one_or_self_of_mul_self_nilp hr2sq m with h1 | h1
      · rw [← hm, h1, commutatorElement_one_left]
      · rw [← hm, h1]
        exact dihedralFour_r_two_comm y.1
    have hsnd : ⁅x.2, y.2⁆ = 1 := by
      rw [hx2, hy2, commutatorElement_one_right]
    exact Subgroup.mem_bot.mpr (Prod.ext hfst hsnd)
  have hμ_nilp : μ.IsNilpotent := by
    rw [isNilpotent_iff]
    refine ⟨?_, 2, h2_eq⟩
    intro heq
    have htip1 : LSubset.tip (μ : G → Prop) = ⊤ := by
      rw [μ.tip_eq_apply_one, ofSubgroup_apply_of_mem H.one_mem]
    have htail1 : LSubset.tail (μ : G → Prop) = ⊥ :=
      le_bot_iff.mp ((LSubset.tail_le _ witness).trans (ofSubgroup_apply_of_notMem hw_notH).le)
    rw [htip1, htail1] at heq
    exact top_ne_bot heq
  have hnorm2 : normalizerSeries η μ 2 = μ :=
    normalizerSeries_eq_of_descendingCentralChain_eq hημ htip htail h2_eq
  have hsub : η.IsSubnormalIn μ :=
    IsSubnormalIn.of_isNilpotent hμ_nilp hημ htip htail
  have hnot_norm : ¬ η.IsNormalIn μ := by
    intro hN
    have h1 : η (DihedralGroup.sr 0, 1) ⊓ μ (DihedralGroup.r 1, 1) ≤
        η ((DihedralGroup.r 1, 1) * (DihedralGroup.sr 0, 1) * (DihedralGroup.r 1, 1)⁻¹) :=
      hN.2 _ _
    have hsrK : (DihedralGroup.sr 0, (1 : Equiv.Perm (Fin 2))) ∈ K :=
      ⟨Subgroup.mem_zpowers _, Subgroup.one_mem _⟩
    have hrH : (DihedralGroup.r 1, (1 : Equiv.Perm (Fin 2))) ∈ H :=
      ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
    rw [ofSubgroup_apply_of_mem hsrK, ofSubgroup_apply_of_mem hrH, inf_top_eq] at h1
    have hmem : (DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ :
        DihedralGroup 4) ∈ Subgroup.zpowers (DihedralGroup.sr 0) := by
      by_contra hnot
      have hnotK : ((DihedralGroup.r 1, (1 : Equiv.Perm (Fin 2))) * (DihedralGroup.sr 0, 1) *
          (DihedralGroup.r 1, 1)⁻¹ : G) ∉ K := fun hm ↦ hnot hm.1
      rw [ofSubgroup_apply_of_notMem hnotK] at h1
      exact False.elim (h1 trivial)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rcases zpow_eq_one_or_self_of_mul_self_nilp (DihedralGroup.sr_mul_self 0) m with h | h
    · exact absurd (h ▸ hm) (by decide)
    · exact absurd (h ▸ hm) (by decide)
  exact ⟨hμ_nilp, h1_ne, h2_eq, hημ, htip, htail, hnorm2, hsub, hnot_norm⟩

end Witness

end LSubgroup
