module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized and Centered Arithmetic Progressions

This module develops generalized arithmetic progressions (`AddCommGroup.GeneralizedProgression`)
and centered generalized arithmetic progressions (`AddCommGroup.CenteredProgression`) in additive
abelian groups and commutative monoids:

1. **Generalized arithmetic progressions (`AddCommGroup.GeneralizedProgression`)**: formal tuples
   `(dim, base, step, length)` with coordinate box `∏ j, [0, L_j]`, evaluation map
   `v₀ + ∑ j, ℓ_j • v_j`, `[DecidableEq]`-free `toFinset`, `toSet`, formal volume `∏ j, (L_j + 1)`,
   properness `IsProper` (`#P.toFinset = P.volume`), `dilate k`, and `IsKProper k`.
2. **Centered progressions (`AddCommGroup.CenteredProgression`)**: symmetric tuples `(dim, step,
   length)` over `∏ j, [-L_j, L_j] ⊆ ℤ^d`, linear evaluation `∑ j, ℓ_j • v_j`, formal volume
   `∏ j, (2 * L_j + 1)`, symmetry `-P = P`, dilated sumsets `(k₁ ⋆ P) + (k₂ ⋆ P) = (k₁ + k₂) ⋆ P`
   and `P - P = 2 ⋆ P`, and canonical GAP embedding `toGeneralizedProgression` preserving `toSet`,
   `toFinset`, `volume`, `IsProper`, and `IsKProper k` for every `k : ℕ`.
3. **Difference progressions (`AddCommGroup.GeneralizedProgression.diffCentered`)**: `P - P`
   coincides with `P.diffCentered` of volume `≤ 2 ^ P.dim * P.volume`, which is `k`-proper
   whenever `P` is `(2 * k)`-proper.
4. **Coordinate inverse (`AddCommGroup.CenteredProgression.coord`)**: for a `k`-proper centered
   progression `P`, `P.coord k` inverts `P.eval` on `(P.dilate k).toSet` into `(P.dilate k).box`
   and acts linearly with respect to `0`, negation, bounded addition/subtraction, and `ℤ`-smul.
5. **Torsion sharpness and integer witnesses**: in any 2-torsion group (`∀ g, 2 • g = 0`), every
   `d`-dimensional GAP has size `≤ 2 ^ d`, so `Fin (d + 1) → ZMod 2` has doubling `1` yet lies in
   no GAP of dimension `≤ d`; standard progressions in `ℤ` are `k`-proper for all `k : ℕ`.

## Main declarations

- `AddCommGroup.GeneralizedProgression`: `eval`, `box`, `volume`, `toFinset`, `toSet`, `IsProper`,
  `isProper_iff_card_toFinset_eq_volume`, `dilate`, `IsKProper`, `IsKProper.mono`,
  `isKProper_one_iff`, `diffCentered`, `toSet_sub_toSet`, `toFinset_sub_toFinset`,
  `card_diffCentered_toFinset_le`, `IsKProper.diffCentered`,
  `card_toFinset_le_two_pow_of_two_nsmul_eq_zero`
- `AddCommGroup.CenteredProgression`: `eval`, `box`, `volume`, `toFinset`, `toSet`, `IsProper`,
  `isProper_iff_card_toFinset_eq_volume`, `dilate`, `IsKProper`, `IsKProper.mono`,
  `isKProper_one_iff`, `zero_mem_toFinset`, `neg_toSet`, `neg_toFinset`,
  `dilate_toSet_add_dilate_toSet`, `dilate_toFinset_add_dilate_toFinset`, `toSet_sub_toSet`,
  `toGeneralizedProgression`, `toGeneralizedProgression_isKProper_iff`, `coord`, `abs_coord_le`,
  `eval_coord`, `coord_eval`, `coord_zero`, `coord_neg`, `coord_add`, `coord_sub`, `coord_zsmul`,
  `bijOn_coord`
- `AddCommGroup.not_exists_generalizedProgression_univ_fin_zmod_two`,
  `AddCommGroup.card_univ_add_univ_fin_zmod_two`,
  `AddCommGroup.GeneralizedProgression.isKProper_intInterval`,
  `AddCommGroup.CenteredProgression.isKProper_intSymmetricInterval`

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace AddCommGroup

private theorem shift_toNat_spec {m : ℤ} {B : ℕ} (hm : |m| ≤ (B : ℤ)) :
    (m + B).toNat ≤ 2 * B ∧ ((m + B).toNat : ℤ) = m + B := by
  have hj := abs_le.mp hm; refine ⟨?_, by omega⟩
  rw [← Int.ofNat_le, Int.toNat_of_nonneg (by linarith)]; push_cast; linarith

private theorem abs_sub_le_of_le_two_mul {ℓ k L : ℕ} (h : ℓ ≤ k * (2 * L)) :
    |(ℓ : ℤ) - (k : ℤ) * (L : ℤ)| ≤ ((k * L : ℕ) : ℤ) := by
  have hj : (ℓ : ℤ) ≤ ((k * (2 * L) : ℕ) : ℤ) := Int.ofNat_le.mpr h
  push_cast at hj; rw [Nat.cast_mul, abs_le]; exact ⟨by linarith, by linarith⟩

/-! ### Generalized Arithmetic Progressions -/

/-- A generalized arithmetic progression `P = (v₀; v₁, …, v_d; L₁, …, L_d)` of formal dimension
`dim` in `G`, with base point `base`, step vectors `step`, and nonnegative side lengths `length`. -/
@[ext]
structure GeneralizedProgression (G : Type*) where
  /-- The formal dimension `d` of the progression. -/
  dim : ℕ
  /-- The base point `v₀` of the progression. -/
  base : G
  /-- The step vectors `v₁, …, v_d` indexed by `Fin dim`. -/
  step : Fin dim → G
  /-- The nonnegative integer side lengths `L₁, …, L_d` indexed by `Fin dim`. -/
  length : Fin dim → ℕ

namespace GeneralizedProgression

section Carrier
variable {G : Type*}

/-- The coordinate box `∏ j, [0, P.length j]` of a generalized arithmetic progression `P`. -/
def box (P : GeneralizedProgression G) : Finset (Fin P.dim → ℕ) :=
  Fintype.piFinset fun j ↦ Iic (P.length j)

theorem box_def (P : GeneralizedProgression G) :
    P.box = Fintype.piFinset fun j ↦ Iic (P.length j) := by rfl

@[simp, grind =] theorem mem_box {P : GeneralizedProgression G} {ℓ : Fin P.dim → ℕ} :
    ℓ ∈ P.box ↔ ∀ j, ℓ j ≤ P.length j := by simp [box]

@[grind ←] theorem zero_mem_box (P : GeneralizedProgression G) :
    (0 : Fin P.dim → ℕ) ∈ P.box := by simp

theorem box_nonempty (P : GeneralizedProgression G) : P.box.Nonempty := ⟨0, P.zero_mem_box⟩

/-- The formal volume `∏ j, (P.length j + 1)` of a generalized arithmetic progression `P`. -/
def volume (P : GeneralizedProgression G) : ℕ := ∏ j : Fin P.dim, (P.length j + 1)

theorem volume_def (P : GeneralizedProgression G) :
    P.volume = ∏ j : Fin P.dim, (P.length j + 1) := by rfl

@[simp, grind =] theorem card_box (P : GeneralizedProgression G) : #P.box = P.volume := by
  simp [box, volume, Fintype.card_piFinset]

theorem volume_pos (P : GeneralizedProgression G) : 0 < P.volume :=
  P.card_box ▸ P.box_nonempty.card_pos

/-- The `k`-dilate `k · P` scaling all side lengths by `k` while preserving `dim` and `step`. -/
@[expose] def dilate (P : GeneralizedProgression G) (k : ℕ) : GeneralizedProgression G :=
  ⟨P.dim, P.base, P.step, fun j ↦ k * P.length j⟩

theorem dilate_def (P : GeneralizedProgression G) (k : ℕ) :
    P.dilate k = ⟨P.dim, P.base, P.step, fun j ↦ k * P.length j⟩ := by rfl

@[simp, grind =] theorem dilate_dim (P : GeneralizedProgression G) (k : ℕ) :
    (P.dilate k).dim = P.dim := by rfl

@[simp, grind =] theorem dilate_base (P : GeneralizedProgression G) (k : ℕ) :
    (P.dilate k).base = P.base := by rfl

@[simp, grind =] theorem dilate_step (P : GeneralizedProgression G) (k : ℕ) :
    (P.dilate k).step = P.step := by rfl

@[simp, grind =] theorem dilate_length (P : GeneralizedProgression G) (k : ℕ) (j : Fin P.dim) :
    (P.dilate k).length j = k * P.length j := by rfl

@[simp, grind =] theorem dilate_one (P : GeneralizedProgression G) : P.dilate 1 = P := by
  cases P; simp [dilate]

@[simp, grind =] theorem box_dilate_zero (P : GeneralizedProgression G) :
    (P.dilate 0).box = {0} := by
  ext ℓ; rw [mem_box, mem_singleton]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j ↦ by simp [h]⟩
  have hj : ℓ j ≤ 0 * P.length j := h j
  rw [Nat.zero_mul] at hj; exact Nat.eq_zero_of_le_zero hj

theorem box_dilate_mono (P : GeneralizedProgression G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (P.dilate k₁).box ⊆ (P.dilate k₂).box := by
  cases P; exact Fintype.piFinset_subset _ _ fun _ ↦ Iic_subset_Iic.mpr (Nat.mul_le_mul_right _ hk)
end Carrier

section AddCommMonoid
variable {G : Type*} [AddCommMonoid G]

/-- Evaluation `P.base + ∑ j, ℓ j • P.step j` of a GAP `P` at `ℓ : Fin P.dim → ℕ`. -/
def eval (P : GeneralizedProgression G) (ℓ : Fin P.dim → ℕ) : G :=
  P.base + ∑ j : Fin P.dim, ℓ j • P.step j

theorem eval_def (P : GeneralizedProgression G) (ℓ : Fin P.dim → ℕ) :
    P.eval ℓ = P.base + ∑ j : Fin P.dim, ℓ j • P.step j := by rfl

@[simp, grind =] theorem eval_zero (P : GeneralizedProgression G) : P.eval 0 = P.base := by
  simp [eval]

@[simp, grind =] theorem dilate_eval (P : GeneralizedProgression G) (k : ℕ) :
    (P.dilate k).eval = P.eval := by rfl

/-- The underlying `Finset G` of `P`, defined without `[DecidableEq G]` via `Classical.decEq`. -/
noncomputable def toFinset (P : GeneralizedProgression G) : Finset G :=
  @Finset.image _ _ (Classical.decEq G) P.eval P.box

theorem toFinset_def (P : GeneralizedProgression G) :
    P.toFinset = @Finset.image _ _ (Classical.decEq G) P.eval P.box := by rfl

theorem toFinset_eq_image [DecidableEq G] (P : GeneralizedProgression G) :
    P.toFinset = P.box.image P.eval := by rw [toFinset_def]; congr!

/-- The underlying subset `Set G` of a generalized arithmetic progression `P`. -/
def toSet (P : GeneralizedProgression G) : Set G := P.eval '' (P.box : Set (Fin P.dim → ℕ))

theorem toSet_def (P : GeneralizedProgression G) :
    P.toSet = P.eval '' (P.box : Set (Fin P.dim → ℕ)) := by rfl

@[simp, norm_cast, grind =] theorem coe_toFinset (P : GeneralizedProgression G) :
    (P.toFinset : Set G) = P.toSet := by
  rw [toFinset_def, toSet_def, @Finset.coe_image _ _ (Classical.decEq G)]

@[simp, grind =] theorem mem_toSet {P : GeneralizedProgression G} {x : G} :
    x ∈ P.toSet ↔ ∃ ℓ, (∀ j, ℓ j ≤ P.length j) ∧ P.eval ℓ = x := by simp [toSet]

@[simp, grind =] theorem mem_toFinset {P : GeneralizedProgression G} {x : G} :
    x ∈ P.toFinset ↔ ∃ ℓ, (∀ j, ℓ j ≤ P.length j) ∧ P.eval ℓ = x := by
  rw [← mem_coe, coe_toFinset, mem_toSet]

theorem eval_mem_toFinset {P : GeneralizedProgression G} {ℓ : Fin P.dim → ℕ}
    (hℓ : ∀ j, ℓ j ≤ P.length j) : P.eval ℓ ∈ P.toFinset := mem_toFinset.mpr ⟨ℓ, hℓ, rfl⟩

theorem eval_mem_toSet {P : GeneralizedProgression G} {ℓ : Fin P.dim → ℕ}
    (hℓ : ∀ j, ℓ j ≤ P.length j) : P.eval ℓ ∈ P.toSet := mem_toSet.mpr ⟨ℓ, hℓ, rfl⟩

@[grind ←] theorem base_mem_toFinset (P : GeneralizedProgression G) :
    P.base ∈ P.toFinset := P.eval_zero ▸ eval_mem_toFinset fun _ ↦ Nat.zero_le _

@[grind ←] theorem base_mem_toSet (P : GeneralizedProgression G) : P.base ∈ P.toSet := by
  rw [← coe_toFinset]; exact P.base_mem_toFinset

theorem toFinset_nonempty (P : GeneralizedProgression G) : P.toFinset.Nonempty :=
  ⟨P.base, P.base_mem_toFinset⟩

/-- The cardinality of `P.toFinset` is bounded above by the formal volume `P.volume`. -/
theorem card_toFinset_le_volume (P : GeneralizedProgression G) : #P.toFinset ≤ P.volume := by
  classical rw [toFinset_eq_image, ← card_box]; exact Finset.card_image_le

theorem toSet_dilate_mono (P : GeneralizedProgression G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (P.dilate k₁).toSet ⊆ (P.dilate k₂).toSet :=
  Set.image_mono (Finset.coe_subset.mpr (P.box_dilate_mono hk))

theorem toFinset_dilate_mono (P : GeneralizedProgression G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (P.dilate k₁).toFinset ⊆ (P.dilate k₂).toFinset := by
  rw [← Finset.coe_subset, coe_toFinset, coe_toFinset]; exact P.toSet_dilate_mono hk

/-- A generalized arithmetic progression `P` is *proper* if `P.eval` is injective on `P.box`. -/
def IsProper (P : GeneralizedProgression G) : Prop :=
  Set.InjOn P.eval (P.box : Set (Fin P.dim → ℕ))

theorem isProper_def (P : GeneralizedProgression G) :
    P.IsProper = Set.InjOn P.eval (P.box : Set (Fin P.dim → ℕ)) := by rfl

@[grind =] theorem isProper_iff_card_toFinset_eq_volume (P : GeneralizedProgression G) :
    P.IsProper ↔ #P.toFinset = P.volume := by
  classical rw [isProper_def, toFinset_eq_image, ← card_box, Finset.card_image_iff]

theorem IsProper.card_toFinset_eq_volume {P : GeneralizedProgression G} (hP : P.IsProper) :
    #P.toFinset = P.volume := P.isProper_iff_card_toFinset_eq_volume.mp hP

/-- A generalized arithmetic progression `P` is *`k`-proper* if `k · P` is proper. -/
def IsKProper (P : GeneralizedProgression G) (k : ℕ) : Prop := (P.dilate k).IsProper

theorem isKProper_def (P : GeneralizedProgression G) (k : ℕ) :
    P.IsKProper k = (P.dilate k).IsProper := by rfl

@[simp, grind ←] theorem isKProper_zero (P : GeneralizedProgression G) : P.IsKProper 0 := by
  rw [isKProper_def, isProper_def, box_dilate_zero, Finset.coe_singleton]
  exact Set.injOn_singleton P.eval 0

@[simp, grind =] theorem isKProper_one_iff (P : GeneralizedProgression G) :
    P.IsKProper 1 ↔ P.IsProper := by rw [isKProper_def, dilate_one]

theorem IsKProper.mono {P : GeneralizedProgression G} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hP : P.IsKProper k₂) : P.IsKProper k₁ :=
  fun _ h₁ _ h₂ heq ↦ hP (P.box_dilate_mono hk h₁) (P.box_dilate_mono hk h₂) heq

theorem IsKProper.isProper {P : GeneralizedProgression G} {k : ℕ}
    (hk : 1 ≤ k) (hP : P.IsKProper k) : P.IsProper := P.isKProper_one_iff.mp (hP.mono hk)

theorem isKProper_iff_card_toFinset_eq_volume (P : GeneralizedProgression G) (k : ℕ) :
    P.IsKProper k ↔ #(P.dilate k).toFinset = (P.dilate k).volume :=
  (P.dilate k).isProper_iff_card_toFinset_eq_volume

/-- **Torsion cardinality bound**: if `∀ g : G, 2 • g = 0`, then `#P.toFinset ≤ 2 ^ P.dim`. -/
theorem card_toFinset_le_two_pow_of_two_nsmul_eq_zero (P : GeneralizedProgression G)
    (hG : ∀ g : G, 2 • g = 0) : #P.toFinset ≤ 2 ^ P.dim := by
  classical
  let binBox : Finset (Fin P.dim → ℕ) := Fintype.piFinset fun _ ↦ ({0, 1} : Finset ℕ)
  have hsub : P.toFinset ⊆ binBox.image P.eval := fun x hx ↦ by
    obtain ⟨ℓ, _, rfl⟩ := mem_toFinset.mp hx
    refine Finset.mem_image.mpr ⟨fun j ↦ ℓ j % 2, ?_, ?_⟩
    · simp only [binBox, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
      intro j; omega
    · simp only [eval]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiv : ℓ j = 2 * (ℓ j / 2) + ℓ j % 2 := (Nat.div_add_mod (ℓ j) 2).symm
      conv_rhs => rw [hdiv, add_smul, mul_comm 2 (ℓ j / 2), mul_smul, hG, smul_zero, zero_add]
  calc
    #P.toFinset ≤ #(binBox.image P.eval) := Finset.card_le_card hsub
    _ ≤ #binBox := Finset.card_image_le
    _ = 2 ^ P.dim := by simp [binBox, Fintype.card_piFinset]
end AddCommMonoid
end GeneralizedProgression

/-! ### Centered Generalized Arithmetic Progressions -/

/-- A centered generalized arithmetic progression `P = (v₁, …, v_d; L₁, …, L_d)` of formal
dimension `dim` in `G`, with step vectors `step` and nonnegative half-side lengths `length`. -/
@[ext]
structure CenteredProgression (G : Type*) where
  /-- The formal dimension `d` of the centered progression. -/
  dim : ℕ
  /-- The step vectors `v₁, …, v_d` indexed by `Fin dim`. -/
  step : Fin dim → G
  /-- The nonnegative integer half-lengths `L₁, …, L_d` indexed by `Fin dim`. -/
  length : Fin dim → ℕ

namespace CenteredProgression

section Carrier
variable {G : Type*}

/-- The symmetric coordinate box `∏ j, [-P.length j, P.length j] ⊆ ℤ^d` of `P`. -/
def box (P : CenteredProgression G) : Finset (Fin P.dim → ℤ) :=
  Fintype.piFinset fun j ↦ Icc (-(P.length j : ℤ)) (P.length j : ℤ)

theorem box_def (P : CenteredProgression G) :
    P.box = Fintype.piFinset fun j ↦ Icc (-(P.length j : ℤ)) (P.length j : ℤ) := by rfl

@[simp, grind =] theorem mem_box {P : CenteredProgression G} {ℓ : Fin P.dim → ℤ} :
    ℓ ∈ P.box ↔ ∀ j, |ℓ j| ≤ (P.length j : ℤ) := by
  simp [box, abs_le]

@[grind ←] theorem zero_mem_box (P : CenteredProgression G) :
    (0 : Fin P.dim → ℤ) ∈ P.box := by simp

theorem box_nonempty (P : CenteredProgression G) : P.box.Nonempty := ⟨0, P.zero_mem_box⟩

/-- The formal volume `∏ j, (2 * P.length j + 1)` of a centered progression `P`. -/
def volume (P : CenteredProgression G) : ℕ := ∏ j : Fin P.dim, (2 * P.length j + 1)

theorem volume_def (P : CenteredProgression G) :
    P.volume = ∏ j : Fin P.dim, (2 * P.length j + 1) := by rfl

@[simp, grind =] theorem card_box (P : CenteredProgression G) : #P.box = P.volume := by
  rw [box_def, volume_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]
  omega

theorem volume_pos (P : CenteredProgression G) : 0 < P.volume :=
  P.card_box ▸ P.box_nonempty.card_pos

/-- The centered `k`-dilate `k ⋆ P` scaling all half-lengths by `k`. -/
@[expose] def dilate (P : CenteredProgression G) (k : ℕ) : CenteredProgression G :=
  ⟨P.dim, P.step, fun j ↦ k * P.length j⟩

theorem dilate_def (P : CenteredProgression G) (k : ℕ) :
    P.dilate k = ⟨P.dim, P.step, fun j ↦ k * P.length j⟩ := by rfl

@[simp, grind =] theorem dilate_dim (P : CenteredProgression G) (k : ℕ) :
    (P.dilate k).dim = P.dim := by rfl

@[simp, grind =] theorem dilate_step (P : CenteredProgression G) (k : ℕ) :
    (P.dilate k).step = P.step := by rfl

@[simp, grind =] theorem dilate_length (P : CenteredProgression G) (k : ℕ) (j : Fin P.dim) :
    (P.dilate k).length j = k * P.length j := by rfl

@[simp, grind =] theorem dilate_one (P : CenteredProgression G) : P.dilate 1 = P := by
  cases P; simp [dilate]

@[simp, grind =] theorem box_dilate_zero (P : CenteredProgression G) :
    (P.dilate 0).box = {0} := by
  cases P with
  | mk dim step length =>
    ext ℓ; rw [mem_box, mem_singleton]
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j ↦ by simp [h]⟩
    have hj : |ℓ j| ≤ ((0 * length j : ℕ) : ℤ) := h j
    rw [Nat.zero_mul, Nat.cast_zero, abs_nonpos_iff] at hj
    exact hj

theorem box_dilate_mono (P : CenteredProgression G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (P.dilate k₁).box ⊆ (P.dilate k₂).box := by
  cases P with
  | mk dim step length =>
    exact Fintype.piFinset_subset _ _ fun j ↦ Icc_subset_Icc
      (Int.neg_le_neg (by exact_mod_cast Nat.mul_le_mul_right (length j) hk))
      (by exact_mod_cast Nat.mul_le_mul_right (length j) hk)
end Carrier

section AddCommGroup
variable {G : Type*} [AddCommGroup G]

/-- Linear evaluation `∑ j, ℓ j • P.step j` of a centered progression `P` at `ℓ : Fin P.dim → ℤ`. -/
def eval (P : CenteredProgression G) (ℓ : Fin P.dim → ℤ) : G :=
  ∑ j : Fin P.dim, ℓ j • P.step j

theorem eval_def (P : CenteredProgression G) (ℓ : Fin P.dim → ℤ) :
    P.eval ℓ = ∑ j : Fin P.dim, ℓ j • P.step j := by rfl

@[simp, grind =] theorem eval_zero (P : CenteredProgression G) : P.eval 0 = 0 := by
  simp [eval]

@[simp, grind =] theorem eval_neg (P : CenteredProgression G) (ℓ : Fin P.dim → ℤ) :
    P.eval (-ℓ) = -P.eval ℓ := by
  simp [eval, neg_smul, Finset.sum_neg_distrib]

@[simp, grind =] theorem eval_add (P : CenteredProgression G) (ℓ₁ ℓ₂ : Fin P.dim → ℤ) :
    P.eval (ℓ₁ + ℓ₂) = P.eval ℓ₁ + P.eval ℓ₂ := by
  simp [eval, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem eval_sub (P : CenteredProgression G) (ℓ₁ ℓ₂ : Fin P.dim → ℤ) :
    P.eval (ℓ₁ - ℓ₂) = P.eval ℓ₁ - P.eval ℓ₂ := by
  simp [eval, sub_smul, Finset.sum_sub_distrib]

@[grind =] theorem eval_zsmul (P : CenteredProgression G) (c : ℤ) (ℓ : Fin P.dim → ℤ) :
    P.eval (c • ℓ) = c • P.eval ℓ := by
  simp [eval, mul_smul, Finset.smul_sum]

@[grind =] theorem eval_nsmul (P : CenteredProgression G) (n : ℕ) (ℓ : Fin P.dim → ℤ) :
    P.eval (n • ℓ) = n • P.eval ℓ := by
  rw [← natCast_zsmul, ← natCast_zsmul, eval_zsmul]

@[simp, grind =] theorem dilate_eval (P : CenteredProgression G) (k : ℕ) :
    (P.dilate k).eval = P.eval := by rfl

/-- The underlying `Finset G` of `P`, defined without `[DecidableEq G]` via `Classical.decEq`. -/
noncomputable def toFinset (P : CenteredProgression G) : Finset G :=
  @Finset.image _ _ (Classical.decEq G) P.eval P.box

theorem toFinset_def (P : CenteredProgression G) :
    P.toFinset = @Finset.image _ _ (Classical.decEq G) P.eval P.box := by rfl

theorem toFinset_eq_image [DecidableEq G] (P : CenteredProgression G) :
    P.toFinset = P.box.image P.eval := by rw [toFinset_def]; congr!

/-- The underlying subset `Set G` of a centered progression `P`. -/
def toSet (P : CenteredProgression G) : Set G := P.eval '' (P.box : Set (Fin P.dim → ℤ))

theorem toSet_def (P : CenteredProgression G) :
    P.toSet = P.eval '' (P.box : Set (Fin P.dim → ℤ)) := by rfl

@[simp, norm_cast, grind =] theorem coe_toFinset (P : CenteredProgression G) :
    (P.toFinset : Set G) = P.toSet := by
  rw [toFinset_def, toSet_def, @Finset.coe_image _ _ (Classical.decEq G)]

@[simp, grind =] theorem mem_toSet {P : CenteredProgression G} {x : G} :
    x ∈ P.toSet ↔ ∃ ℓ, (∀ j, |ℓ j| ≤ (P.length j : ℤ)) ∧ P.eval ℓ = x := by simp [toSet]

@[simp, grind =] theorem mem_toFinset {P : CenteredProgression G} {x : G} :
    x ∈ P.toFinset ↔ ∃ ℓ, (∀ j, |ℓ j| ≤ (P.length j : ℤ)) ∧ P.eval ℓ = x := by
  rw [← mem_coe, coe_toFinset, mem_toSet]

theorem eval_mem_toFinset {P : CenteredProgression G} {ℓ : Fin P.dim → ℤ}
    (hℓ : ∀ j, |ℓ j| ≤ (P.length j : ℤ)) : P.eval ℓ ∈ P.toFinset := mem_toFinset.mpr ⟨ℓ, hℓ, rfl⟩

theorem eval_mem_toSet {P : CenteredProgression G} {ℓ : Fin P.dim → ℤ}
    (hℓ : ∀ j, |ℓ j| ≤ (P.length j : ℤ)) : P.eval ℓ ∈ P.toSet := mem_toSet.mpr ⟨ℓ, hℓ, rfl⟩

@[grind ←] theorem zero_mem_toFinset (P : CenteredProgression G) :
    (0 : G) ∈ P.toFinset := P.eval_zero ▸ eval_mem_toFinset fun _ ↦ by simp

@[grind ←] theorem zero_mem_toSet (P : CenteredProgression G) : (0 : G) ∈ P.toSet := by
  rw [← coe_toFinset]; exact P.zero_mem_toFinset

theorem toFinset_nonempty (P : CenteredProgression G) : P.toFinset.Nonempty :=
  ⟨0, P.zero_mem_toFinset⟩

/-- The cardinality of `P.toFinset` is bounded above by the formal volume `P.volume`. -/
theorem card_toFinset_le_volume (P : CenteredProgression G) : #P.toFinset ≤ P.volume := by
  classical rw [toFinset_eq_image, ← card_box]; exact Finset.card_image_le

theorem toSet_dilate_mono (P : CenteredProgression G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (P.dilate k₁).toSet ⊆ (P.dilate k₂).toSet :=
  Set.image_mono (Finset.coe_subset.mpr (P.box_dilate_mono hk))

theorem toFinset_dilate_mono (P : CenteredProgression G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (P.dilate k₁).toFinset ⊆ (P.dilate k₂).toFinset := by
  rw [← Finset.coe_subset, coe_toFinset, coe_toFinset]; exact P.toSet_dilate_mono hk

/-- A centered progression `P` is *proper* if `P.eval` is injective on `P.box`. -/
def IsProper (P : CenteredProgression G) : Prop :=
  Set.InjOn P.eval (P.box : Set (Fin P.dim → ℤ))

theorem isProper_def (P : CenteredProgression G) :
    P.IsProper = Set.InjOn P.eval (P.box : Set (Fin P.dim → ℤ)) := by rfl

@[grind =] theorem isProper_iff_card_toFinset_eq_volume (P : CenteredProgression G) :
    P.IsProper ↔ #P.toFinset = P.volume := by
  classical rw [isProper_def, toFinset_eq_image, ← card_box, Finset.card_image_iff]

theorem IsProper.card_toFinset_eq_volume {P : CenteredProgression G} (hP : P.IsProper) :
    #P.toFinset = P.volume := P.isProper_iff_card_toFinset_eq_volume.mp hP

/-- A centered progression `P` is *`k`-proper* if `k ⋆ P` is proper. -/
def IsKProper (P : CenteredProgression G) (k : ℕ) : Prop := (P.dilate k).IsProper

theorem isKProper_def (P : CenteredProgression G) (k : ℕ) :
    P.IsKProper k = (P.dilate k).IsProper := by rfl

@[simp, grind ←] theorem isKProper_zero (P : CenteredProgression G) : P.IsKProper 0 := by
  rw [isKProper_def, isProper_def, box_dilate_zero, Finset.coe_singleton]
  exact Set.injOn_singleton P.eval 0

@[simp, grind =] theorem isKProper_one_iff (P : CenteredProgression G) :
    P.IsKProper 1 ↔ P.IsProper := by rw [isKProper_def, dilate_one]

theorem IsKProper.mono {P : CenteredProgression G} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hP : P.IsKProper k₂) : P.IsKProper k₁ :=
  fun _ h₁ _ h₂ heq ↦ hP (P.box_dilate_mono hk h₁) (P.box_dilate_mono hk h₂) heq

theorem IsKProper.isProper {P : CenteredProgression G} {k : ℕ}
    (hk : 1 ≤ k) (hP : P.IsKProper k) : P.IsProper := P.isKProper_one_iff.mp (hP.mono hk)

theorem isKProper_iff_card_toFinset_eq_volume (P : CenteredProgression G) (k : ℕ) :
    P.IsKProper k ↔ #(P.dilate k).toFinset = (P.dilate k).volume :=
  (P.dilate k).isProper_iff_card_toFinset_eq_volume

/-! ### Symmetry, Sumsets, and Canonical GAP Embedding -/

@[simp, grind =] theorem neg_toSet (P : CenteredProgression G) : -P.toSet = P.toSet := by
  ext x; simp only [Set.mem_neg, mem_toSet]
  exact ⟨fun ⟨ℓ, hℓ, heq⟩ ↦ ⟨-ℓ, fun j ↦ by simpa using hℓ j, by rw [eval_neg, heq, neg_neg]⟩,
    fun ⟨ℓ, hℓ, heq⟩ ↦ ⟨-ℓ, fun j ↦ by simpa using hℓ j, by rw [eval_neg, heq]⟩⟩

@[simp, grind =] theorem neg_toFinset [DecidableEq G] (P : CenteredProgression G) :
    -P.toFinset = P.toFinset := by
  rw [← Finset.coe_inj, Finset.coe_neg, coe_toFinset, neg_toSet]

/-- Sumset of centered dilates: `(k₁ ⋆ P).toSet + (k₂ ⋆ P).toSet = ((k₁ + k₂) ⋆ P).toSet`. -/
@[simp, grind =]
theorem dilate_toSet_add_dilate_toSet (P : CenteredProgression G) (k₁ k₂ : ℕ) :
    (P.dilate k₁).toSet + (P.dilate k₂).toSet = (P.dilate (k₁ + k₂)).toSet := by
  cases P with
  | mk dim step length =>
    ext x; simp only [Set.mem_add, mem_toSet, dilate]
    constructor
    · rintro ⟨_, ⟨ℓ₁, hℓ₁, rfl⟩, _, ⟨ℓ₂, hℓ₂, rfl⟩, rfl⟩
      refine ⟨ℓ₁ + ℓ₂, fun j ↦ ?_, eval_add ⟨dim, step, length⟩ ℓ₁ ℓ₂⟩
      calc
        |(ℓ₁ + ℓ₂) j| ≤ |ℓ₁ j| + |ℓ₂ j| := abs_add_le _ _
        _ ≤ ((k₁ * length j : ℕ) : ℤ) + ((k₂ * length j : ℕ) : ℤ) := add_le_add (hℓ₁ j) (hℓ₂ j)
        _ = (((k₁ + k₂) * length j : ℕ) : ℤ) := by push_cast; ring
    · rintro ⟨ℓ, hℓ, rfl⟩
      let ℓ₁ : Fin dim → ℤ := fun j ↦
        max (-((k₁ * length j : ℕ) : ℤ)) (min ((k₁ * length j : ℕ) : ℤ) (ℓ j))
      let ℓ₂ : Fin dim → ℤ := ℓ - ℓ₁
      refine ⟨eval ⟨dim, step, length⟩ ℓ₁, ⟨ℓ₁, fun j ↦ ?_, rfl⟩,
        eval ⟨dim, step, length⟩ ℓ₂, ⟨ℓ₂, fun j ↦ ?_, rfl⟩, ?_⟩
      · dsimp only [ℓ₁]; rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · have hj := abs_le.mp (hℓ j)
        have hsum : (((k₁ + k₂) * length j : ℕ) : ℤ) =
            ((k₁ * length j : ℕ) : ℤ) + ((k₂ * length j : ℕ) : ℤ) := by push_cast; ring
        rw [hsum] at hj
        dsimp only [ℓ₂, ℓ₁, Pi.sub_apply]
        rw [abs_le]
        rcases le_total (ℓ j) ((k₁ * length j : ℕ) : ℤ) with hle | hge
        · rw [min_eq_right hle]
          rcases le_total (-((k₁ * length j : ℕ) : ℤ)) (ℓ j) with hle' | hge'
          · rw [max_eq_right hle']; omega
          · rw [max_eq_left hge']; omega
        · rw [min_eq_left hge, max_eq_right (by linarith)]; omega
      · rw [← eval_add]; congr 1; ext j
        simp only [ℓ₂, Pi.add_apply, Pi.sub_apply, add_sub_cancel]

@[simp, grind =]
theorem dilate_toFinset_add_dilate_toFinset [DecidableEq G] (P : CenteredProgression G)
    (k₁ k₂ : ℕ) :
    (P.dilate k₁).toFinset + (P.dilate k₂).toFinset = (P.dilate (k₁ + k₂)).toFinset := by
  rw [← Finset.coe_inj, Finset.coe_add, coe_toFinset, coe_toFinset, coe_toFinset,
    dilate_toSet_add_dilate_toSet]

@[simp, grind =]
theorem dilate_toSet_sub_dilate_toSet (P : CenteredProgression G) (k₁ k₂ : ℕ) :
    (P.dilate k₁).toSet - (P.dilate k₂).toSet = (P.dilate (k₁ + k₂)).toSet := by
  rw [sub_eq_add_neg, neg_toSet, dilate_toSet_add_dilate_toSet]

@[simp, grind =] theorem toSet_sub_toSet (P : CenteredProgression G) :
    P.toSet - P.toSet = (P.dilate 2).toSet := by
  simpa using P.dilate_toSet_sub_dilate_toSet 1 1

@[simp, grind =] theorem toFinset_sub_toFinset [DecidableEq G] (P : CenteredProgression G) :
    P.toFinset - P.toFinset = (P.dilate 2).toFinset := by
  rw [← Finset.coe_inj, Finset.coe_sub, coe_toFinset, coe_toFinset, toSet_sub_toSet]

theorem zsmul_mem_dilate_toSet {P : CenteredProgression G} {k₁ k : ℕ} {x : G}
    (hx : x ∈ (P.dilate k₁).toSet) (c : ℤ) (hc : c.natAbs * k₁ ≤ k) :
    c • x ∈ (P.dilate k).toSet := by
  cases P with
  | mk dim step length =>
    dsimp only [dilate] at hx ⊢
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_toSet.mp hx
    refine mem_toSet.mpr ⟨c • ℓ, fun j ↦ ?_, eval_zsmul ⟨dim, step, length⟩ c ℓ⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs]
    calc
      (c.natAbs : ℤ) * |ℓ j| ≤ (c.natAbs : ℤ) * ((k₁ * length j : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left (hℓ j) (by positivity)
      _ = ((c.natAbs * k₁ * length j : ℕ) : ℤ) := by push_cast; ring
      _ ≤ ((k * length j : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right (length j) hc

/-- Canonical view of a centered progression `P` as a GAP with base `-∑ j, P.length j • P.step j`
and side lengths `2 * P.length j`. -/
@[expose] def toGeneralizedProgression (P : CenteredProgression G) : GeneralizedProgression G :=
  ⟨P.dim, -∑ j : Fin P.dim, (P.length j : ℤ) • P.step j, P.step, fun j ↦ 2 * P.length j⟩

theorem toGeneralizedProgression_def (P : CenteredProgression G) :
    P.toGeneralizedProgression =
      ⟨P.dim, -∑ j : Fin P.dim, (P.length j : ℤ) • P.step j,
        P.step, fun j ↦ 2 * P.length j⟩ := by rfl

@[simp, grind =] theorem toGeneralizedProgression_dim (P : CenteredProgression G) :
    P.toGeneralizedProgression.dim = P.dim := by rfl

@[simp, grind =] theorem toGeneralizedProgression_step (P : CenteredProgression G) :
    P.toGeneralizedProgression.step = P.step := by rfl

@[simp, grind =] theorem toGeneralizedProgression_length (P : CenteredProgression G)
    (j : Fin P.dim) : P.toGeneralizedProgression.length j = 2 * P.length j := by rfl

@[simp, grind =] theorem toGeneralizedProgression_volume (P : CenteredProgression G) :
    P.toGeneralizedProgression.volume = P.volume := by rfl

private theorem toGeneralizedProgression_eval_eq_shift (P : CenteredProgression G) (k : ℕ)
    (ℓ : Fin P.dim → ℕ) :
    P.toGeneralizedProgression.eval ℓ =
      ((k : ℤ) - 1) • (∑ j : Fin P.dim, (P.length j : ℤ) • P.step j) +
        P.eval (fun j ↦ (ℓ j : ℤ) - (k : ℤ) * (P.length j : ℤ)) := by
  simp only [GeneralizedProgression.eval, toGeneralizedProgression, eval, sub_smul, one_smul,
    Finset.sum_sub_distrib, mul_smul, ← natCast_zsmul]
  rw [Finset.smul_sum]
  abel

@[simp, grind =] theorem toGeneralizedProgression_toSet (P : CenteredProgression G) :
    P.toGeneralizedProgression.toSet = P.toSet := by
  cases P with
  | mk dim step length =>
    ext x; simp only [GeneralizedProgression.mem_toSet, mem_toSet]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨fun j ↦ (ℓ j : ℤ) - (length j : ℤ),
        fun j ↦ by simpa using abs_sub_le_of_le_two_mul (k := 1) (by simpa using hℓ j), ?_⟩
      have hshift := toGeneralizedProgression_eval_eq_shift ⟨dim, step, length⟩ 1 ℓ
      simp only [Nat.cast_one, sub_self, zero_smul, zero_add, one_mul] at hshift
      exact hshift.symm
    · rintro ⟨m, hm, rfl⟩
      refine ⟨fun j ↦ (m j + (length j : ℤ)).toNat, fun j ↦ (shift_toNat_spec (hm j)).1, ?_⟩
      have hshift := toGeneralizedProgression_eval_eq_shift ⟨dim, step, length⟩ 1
        (fun j ↦ (m j + (length j : ℤ)).toNat)
      simp only [Nat.cast_one, sub_self, zero_smul, zero_add, one_mul] at hshift
      refine hshift.trans (congr_arg _ (funext fun j ↦ ?_))
      rw [(shift_toNat_spec (hm j)).2, add_sub_cancel_right]

@[simp, grind =] theorem toGeneralizedProgression_toFinset (P : CenteredProgression G) :
    P.toGeneralizedProgression.toFinset = P.toFinset := by
  rw [← Finset.coe_inj, GeneralizedProgression.coe_toFinset, coe_toFinset,
    toGeneralizedProgression_toSet]

/-- Embedding a centered progression `P` as a GAP preserves `k`-properness for every `k : ℕ`. -/
@[simp, grind =]
theorem toGeneralizedProgression_isKProper_iff (P : CenteredProgression G) (k : ℕ) :
    P.toGeneralizedProgression.IsKProper k ↔ P.IsKProper k := by
  constructor
  · intro hInj m₁ hm₁ m₂ hm₂ heq
    have hm₁' : ∀ j : Fin P.dim, |m₁ j| ≤ ((k * P.length j : ℕ) : ℤ) := mem_box.mp hm₁
    have hm₂' : ∀ j : Fin P.dim, |m₂ j| ≤ ((k * P.length j : ℕ) : ℤ) := mem_box.mp hm₂
    let ℓ₁ : Fin (P.toGeneralizedProgression.dilate k).dim → ℕ :=
      fun j ↦ (m₁ j + (k * P.length j : ℕ)).toNat
    let ℓ₂ : Fin (P.toGeneralizedProgression.dilate k).dim → ℕ :=
      fun j ↦ (m₂ j + (k * P.length j : ℕ)).toNat
    have hℓ₁_mem : ℓ₁ ∈ (P.toGeneralizedProgression.dilate k).box :=
      GeneralizedProgression.mem_box.mpr fun j ↦
        (shift_toNat_spec (hm₁' j)).1.trans_eq (Nat.mul_left_comm 2 k (P.length j))
    have hℓ₂_mem : ℓ₂ ∈ (P.toGeneralizedProgression.dilate k).box :=
      GeneralizedProgression.mem_box.mpr fun j ↦
        (shift_toNat_spec (hm₂' j)).1.trans_eq (Nat.mul_left_comm 2 k (P.length j))
    have hsub₁ : (fun j : Fin P.dim ↦ (ℓ₁ j : ℤ) - (k : ℤ) * (P.length j : ℤ)) = m₁ :=
      funext fun j ↦ by
        dsimp only [ℓ₁]; rw [(shift_toNat_spec (hm₁' j)).2, Nat.cast_mul, add_sub_cancel_right]
    have hsub₂ : (fun j : Fin P.dim ↦ (ℓ₂ j : ℤ) - (k : ℤ) * (P.length j : ℤ)) = m₂ :=
      funext fun j ↦ by
        dsimp only [ℓ₂]; rw [(shift_toNat_spec (hm₂' j)).2, Nat.cast_mul, add_sub_cancel_right]
    have heq' : P.eval m₁ = P.eval m₂ := heq
    have heval : (P.toGeneralizedProgression.dilate k).eval ℓ₁ =
        (P.toGeneralizedProgression.dilate k).eval ℓ₂ := by
      change P.toGeneralizedProgression.eval ℓ₁ = P.toGeneralizedProgression.eval ℓ₂
      rw [P.toGeneralizedProgression_eval_eq_shift k ℓ₁,
        P.toGeneralizedProgression_eval_eq_shift k ℓ₂, hsub₁, hsub₂, heq']
    exact hsub₁.symm.trans (by rw [hInj hℓ₁_mem hℓ₂_mem heval]; exact hsub₂)
  · intro hInj ℓ₁ hℓ₁ ℓ₂ hℓ₂ heval
    let m₁ : Fin (P.dilate k).dim → ℤ := fun j ↦ (ℓ₁ j : ℤ) - (k : ℤ) * (P.length j : ℤ)
    let m₂ : Fin (P.dilate k).dim → ℤ := fun j ↦ (ℓ₂ j : ℤ) - (k : ℤ) * (P.length j : ℤ)
    have hm₁_mem : m₁ ∈ (P.dilate k).box :=
      mem_box.mpr fun j ↦ abs_sub_le_of_le_two_mul (GeneralizedProgression.mem_box.mp hℓ₁ j)
    have hm₂_mem : m₂ ∈ (P.dilate k).box :=
      mem_box.mpr fun j ↦ abs_sub_le_of_le_two_mul (GeneralizedProgression.mem_box.mp hℓ₂ j)
    have heval' : P.toGeneralizedProgression.eval ℓ₁ = P.toGeneralizedProgression.eval ℓ₂ := heval
    rw [P.toGeneralizedProgression_eval_eq_shift k ℓ₁,
      P.toGeneralizedProgression_eval_eq_shift k ℓ₂, add_right_inj] at heval'
    have hm_eq : m₁ = m₂ := hInj hm₁_mem hm₂_mem heval'
    ext j; have hj := congr_fun hm_eq j; dsimp only [m₁, m₂] at hj; omega

@[simp, grind =] theorem toGeneralizedProgression_isProper_iff (P : CenteredProgression G) :
    P.toGeneralizedProgression.IsProper ↔ P.IsProper := by
  rw [← GeneralizedProgression.isKProper_one_iff, ← isKProper_one_iff,
    toGeneralizedProgression_isKProper_iff]

/-! ### Coordinate Inverse Map on `k`-Proper Centered Progressions -/

/-- Coordinate map of `P` at scale `k`: returns `ℓ ∈ (P.dilate k).box` with `P.eval ℓ = x` when
`x ∈ (P.dilate k).toSet` (unique under `P.IsKProper k`), and `0` otherwise. -/
noncomputable def coord (P : CenteredProgression G) (k : ℕ) (x : G) : Fin P.dim → ℤ :=
  @dite _ (x ∈ (P.dilate k).toSet) (Classical.propDecidable _)
    (fun hx ↦ (mem_toSet.mp hx).choose) (fun _ ↦ 0)

theorem coord_def (P : CenteredProgression G) (k : ℕ) (x : G) :
    P.coord k x = @dite _ (x ∈ (P.dilate k).toSet) (Classical.propDecidable _)
      (fun hx ↦ (mem_toSet.mp hx).choose) (fun _ ↦ 0) := by rfl

theorem coord_mem_box (P : CenteredProgression G) (k : ℕ) (x : G) :
    P.coord k x ∈ (P.dilate k).box := by
  by_cases hx : x ∈ (P.dilate k).toSet
  · simp only [coord_def, hx, ↓reduceDIte]
    exact mem_box.mpr (mem_toSet.mp hx).choose_spec.1
  · simp only [coord_def, hx, ↓reduceDIte]; exact (P.dilate k).zero_mem_box

theorem abs_coord_le (P : CenteredProgression G) (k : ℕ) (x : G) (j : Fin P.dim) :
    |P.coord k x j| ≤ (k : ℤ) * (P.length j : ℤ) := by
  simpa [dilate_length] using (mem_box.mp (P.coord_mem_box k x)) j

theorem coord_eq_zero_of_notMem {P : CenteredProgression G} {k : ℕ} {x : G}
    (hx : x ∉ (P.dilate k).toSet) : P.coord k x = 0 := by
  simp only [coord_def, hx, ↓reduceDIte]; rfl

theorem eval_coord {P : CenteredProgression G} {k : ℕ} {x : G}
    (hx : x ∈ (P.dilate k).toSet) : P.eval (P.coord k x) = x := by
  simp only [coord_def, hx, ↓reduceDIte]; exact (mem_toSet.mp hx).choose_spec.2

theorem coord_eq_of_eval_eq {P : CenteredProgression G} {k : ℕ} {x : G}
    {ℓ : Fin P.dim → ℤ} (hℓ : ∀ j, |ℓ j| ≤ (k : ℤ) * (P.length j : ℤ)) (heval : P.eval ℓ = x)
    (hP : P.IsKProper k) : P.coord k x = ℓ := by
  let ℓ' : Fin (P.dilate k).dim → ℤ := ℓ
  have hℓ_box : ℓ' ∈ (P.dilate k).box := mem_box.mpr fun j ↦ by
    change |ℓ j| ≤ ((k * P.length j : ℕ) : ℤ); rw [Nat.cast_mul]; exact hℓ j
  have hx : x ∈ (P.dilate k).toSet := ⟨ℓ', hℓ_box, heval⟩
  have heq : (P.dilate k).eval (P.coord k x) = (P.dilate k).eval ℓ' := by
    change P.eval (P.coord k x) = P.eval ℓ; rw [P.eval_coord hx, heval]
  exact hP (P.coord_mem_box k x) hℓ_box heq

theorem coord_eval {P : CenteredProgression G} {k : ℕ} {ℓ : Fin P.dim → ℤ}
    (hℓ : ∀ j, |ℓ j| ≤ (k : ℤ) * (P.length j : ℤ)) (hP : P.IsKProper k) :
    P.coord k (P.eval ℓ) = ℓ := coord_eq_of_eval_eq hℓ rfl hP

theorem coord_eq_coord_of_le {P : CenteredProgression G} {k₁ k₂ : ℕ} {x : G}
    (hx : x ∈ (P.dilate k₁).toSet) (hk : k₁ ≤ k₂) (hP : P.IsKProper k₂) :
    P.coord k₂ x = P.coord k₁ x :=
  coord_eq_of_eval_eq (fun j ↦ (P.abs_coord_le k₁ x j).trans
    (by exact_mod_cast Nat.mul_le_mul_right (P.length j) hk)) (P.eval_coord hx) hP

theorem coord_zero {P : CenteredProgression G} {k : ℕ} (hP : P.IsKProper k) :
    P.coord k 0 = 0 := coord_eq_of_eval_eq (fun _ ↦ by positivity) P.eval_zero hP

theorem coord_neg {P : CenteredProgression G} {k : ℕ} (hP : P.IsKProper k) (x : G) :
    P.coord k (-x) = -P.coord k x := by
  by_cases hx : x ∈ (P.dilate k).toSet
  · exact coord_eq_of_eval_eq (fun j ↦ by simpa using P.abs_coord_le k x j)
      (by rw [eval_neg, P.eval_coord hx]) hP
  · have hnx : -x ∉ (P.dilate k).toSet := fun hmem ↦ hx (by
      rw [← (P.dilate k).neg_toSet, Set.mem_neg]; exact hmem)
    rw [coord_eq_zero_of_notMem hx, coord_eq_zero_of_notMem hnx, neg_zero]

/-- Additivity of `coord` on bounded dilates (`k₁ + k₂ ≤ k`) under `P.IsKProper k`. -/
theorem coord_add {P : CenteredProgression G} {k₁ k₂ k : ℕ} {x y : G}
    (hx : x ∈ (P.dilate k₁).toSet) (hy : y ∈ (P.dilate k₂).toSet)
    (hk : k₁ + k₂ ≤ k) (hP : P.IsKProper k) :
    P.coord k (x + y) = P.coord k x + P.coord k y := by
  have hk₁ : k₁ ≤ k := (Nat.le_add_right k₁ k₂).trans hk
  have hk₂ : k₂ ≤ k := (Nat.le_add_left k₂ k₁).trans hk
  refine coord_eq_of_eval_eq (fun j ↦ ?_)
    (by rw [eval_add, P.eval_coord (P.toSet_dilate_mono hk₁ hx),
      P.eval_coord (P.toSet_dilate_mono hk₂ hy)]) hP
  rw [Pi.add_apply, coord_eq_coord_of_le hx hk₁ hP, coord_eq_coord_of_le hy hk₂ hP]
  calc
    |P.coord k₁ x j + P.coord k₂ y j| ≤ |P.coord k₁ x j| + |P.coord k₂ y j| := abs_add_le _ _
    _ ≤ (k₁ : ℤ) * P.length j + (k₂ : ℤ) * P.length j :=
      add_le_add (P.abs_coord_le k₁ x j) (P.abs_coord_le k₂ y j)
    _ = ((k₁ + k₂ : ℕ) : ℤ) * P.length j := by push_cast; ring
    _ ≤ (k : ℤ) * P.length j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)

theorem coord_sub {P : CenteredProgression G} {k₁ k₂ k : ℕ} {x y : G}
    (hx : x ∈ (P.dilate k₁).toSet) (hy : y ∈ (P.dilate k₂).toSet)
    (hk : k₁ + k₂ ≤ k) (hP : P.IsKProper k) :
    P.coord k (x - y) = P.coord k x - P.coord k y := by
  have hny : -y ∈ (P.dilate k₂).toSet := by
    rw [← (P.dilate k₂).neg_toSet]; exact Set.neg_mem_neg.mpr hy
  rw [sub_eq_add_neg, coord_add hx hny hk hP, coord_neg hP y, sub_eq_add_neg]

/-- Integer scalar homogeneity of `coord` (`c.natAbs * k₁ ≤ k`) under `P.IsKProper k`. -/
theorem coord_zsmul {P : CenteredProgression G} {k₁ k : ℕ} {x : G}
    (hx : x ∈ (P.dilate k₁).toSet) (c : ℤ) (hc : c.natAbs * k₁ ≤ k) (hP : P.IsKProper k) :
    P.coord k (c • x) = c • P.coord k x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [coord_zero hP]
  · have hk₁ : k₁ ≤ k := (Nat.le_mul_of_pos_left k₁
      (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hc0))).trans hc
    refine coord_eq_of_eval_eq (fun j ↦ ?_)
      (by rw [eval_zsmul, P.eval_coord (P.toSet_dilate_mono hk₁ hx)]) hP
    rw [Pi.smul_apply, smul_eq_mul, coord_eq_coord_of_le hx hk₁ hP]
    calc
      |c * P.coord k₁ x j| = |c| * |P.coord k₁ x j| := abs_mul c _
      _ ≤ (c.natAbs : ℤ) * ((k₁ : ℤ) * P.length j) :=
        mul_le_mul (by rw [Int.abs_eq_natAbs]) (P.abs_coord_le k₁ x j)
          (abs_nonneg _) (by positivity)
      _ = ((c.natAbs * k₁ : ℕ) : ℤ) * P.length j := by push_cast; ring
      _ ≤ (k : ℤ) * P.length j :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem bijOn_coord {P : CenteredProgression G} {k : ℕ} (hP : P.IsKProper k) :
    Set.BijOn (P.coord k) (P.dilate k).toSet
      {ℓ : Fin P.dim → ℤ | ∀ j, |ℓ j| ≤ (k : ℤ) * (P.length j : ℤ)} := by
  refine ⟨fun x _ j ↦ P.abs_coord_le k x j,
    fun _ hx _ hy hxy ↦ by rw [← P.eval_coord hx, ← P.eval_coord hy, hxy], fun ℓ hℓ ↦ ?_⟩
  have hℓ_dil : ∀ j, |ℓ j| ≤ ((P.dilate k).length j : ℤ) := fun j ↦ by
    simpa [dilate_length] using hℓ j
  exact ⟨P.eval ℓ, eval_mem_toSet hℓ_dil, P.coord_eval hℓ hP⟩
end AddCommGroup
end CenteredProgression

/-! ### Difference Progressions of a Generalized Arithmetic Progression -/

namespace GeneralizedProgression

section DiffCarrier
variable {G : Type*}

/-- The centered difference progression `(v₁, …, v_d; L₁, …, L_d)` representing `P - P`. -/
@[expose] def diffCentered (P : GeneralizedProgression G) : CenteredProgression G :=
  ⟨P.dim, P.step, P.length⟩

theorem diffCentered_def (P : GeneralizedProgression G) :
    P.diffCentered = ⟨P.dim, P.step, P.length⟩ := by rfl

@[simp, grind =] theorem diffCentered_dim (P : GeneralizedProgression G) :
    P.diffCentered.dim = P.dim := by rfl

@[simp, grind =] theorem diffCentered_step (P : GeneralizedProgression G) :
    P.diffCentered.step = P.step := by rfl

@[simp, grind =] theorem diffCentered_length (P : GeneralizedProgression G) :
    P.diffCentered.length = P.length := by rfl

theorem diffCentered_volume_le (P : GeneralizedProgression G) :
    P.diffCentered.volume ≤ 2 ^ P.dim * P.volume := by
  calc
    P.diffCentered.volume = ∏ j : Fin P.dim, (2 * P.length j + 1) := by rfl
    _ ≤ ∏ j : Fin P.dim, 2 * (P.length j + 1) := Finset.prod_le_prod fun _ _ ↦ by omega
    _ = 2 ^ P.dim * P.volume := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, volume_def]
end DiffCarrier

section AddCommGroup
variable {G : Type*} [AddCommGroup G]

@[simp, grind =]
theorem toSet_sub_toSet (P : GeneralizedProgression G) :
    P.toSet - P.toSet = P.diffCentered.toSet := by
  cases P with
  | mk dim base step length =>
    ext x; simp only [Set.mem_sub, mem_toSet, CenteredProgression.mem_toSet, diffCentered]
    constructor
    · rintro ⟨_, ⟨ℓ₁, hℓ₁, rfl⟩, _, ⟨ℓ₂, hℓ₂, rfl⟩, rfl⟩
      refine ⟨fun j ↦ (ℓ₁ j : ℤ) - (ℓ₂ j : ℤ),
        fun j ↦ by have h₁ := hℓ₁ j; have h₂ := hℓ₂ j; dsimp only; rw [abs_le]; omega, ?_⟩
      simp only [CenteredProgression.eval, eval, sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
      abel
    · rintro ⟨m, hm, rfl⟩
      let ℓ₁ : Fin dim → ℕ := fun j ↦ (m j).toNat
      let ℓ₂ : Fin dim → ℕ := fun j ↦ (-m j).toNat
      refine ⟨eval ⟨dim, base, step, length⟩ ℓ₁,
        ⟨ℓ₁, fun j ↦ by have hj := abs_le.mp (hm j); dsimp only [ℓ₁]; omega, rfl⟩,
        eval ⟨dim, base, step, length⟩ ℓ₂,
        ⟨ℓ₂, fun j ↦ by have hj := abs_le.mp (hm j); dsimp only [ℓ₂]; omega, rfl⟩, ?_⟩
      simp only [eval, CenteredProgression.eval]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]; congr 1
      have hj := abs_le.mp (hm j); dsimp only [ℓ₁, ℓ₂]; omega

@[simp, grind =]
theorem toFinset_sub_toFinset [DecidableEq G] (P : GeneralizedProgression G) :
    P.toFinset - P.toFinset = P.diffCentered.toFinset := by
  rw [← Finset.coe_inj, Finset.coe_sub, coe_toFinset, CenteredProgression.coe_toFinset,
    toSet_sub_toSet]

theorem card_diffCentered_toFinset_le (P : GeneralizedProgression G) :
    #P.diffCentered.toFinset ≤ 2 ^ P.dim * P.volume :=
  P.diffCentered.card_toFinset_le_volume.trans P.diffCentered_volume_le

/-- If a GAP `P` is `(2 * k)`-proper, then `P.diffCentered` is `k`-proper. -/
theorem IsKProper.diffCentered {P : GeneralizedProgression G} {k : ℕ}
    (hP : P.IsKProper (2 * k)) : P.diffCentered.IsKProper k := by
  rw [← P.diffCentered.toGeneralizedProgression_isKProper_iff]
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
  have hlen (j : Fin P.dim) : k * (2 * P.length j) = 2 * k * P.length j := by ring
  have h₁ : ℓ₁ ∈ (P.dilate (2 * k)).box := mem_box.mpr fun j ↦ (mem_box.mp hℓ₁ j).trans_eq (hlen j)
  have h₂ : ℓ₂ ∈ (P.dilate (2 * k)).box := mem_box.mpr fun j ↦ (mem_box.mp hℓ₂ j).trans_eq (hlen j)
  have heq' : (P.dilate (2 * k)).eval ℓ₁ = (P.dilate (2 * k)).eval ℓ₂ := by
    change P.base + ∑ j, ℓ₁ j • P.step j = P.base + ∑ j, ℓ₂ j • P.step j
    have h0 : -∑ j, (P.length j : ℤ) • P.step j + ∑ j, ℓ₁ j • P.step j =
        -∑ j, (P.length j : ℤ) • P.step j + ∑ j, ℓ₂ j • P.step j := heq
    rw [add_left_cancel h0]
  exact hP h₁ h₂ heq'
end AddCommGroup
end GeneralizedProgression

/-! ### Torsion Counterexample and Integer `k`-Properness Witnesses -/

/-- In `Fin n → ZMod 2`, the full group `univ` has doubling constant `1`. -/
theorem card_univ_add_univ_fin_zmod_two (n : ℕ) :
    #((univ : Finset (Fin n → ZMod 2)) + univ) = #(univ : Finset (Fin n → ZMod 2)) := by
  have heq : (univ : Finset (Fin n → ZMod 2)) + univ = univ := by
    ext x; simp only [Finset.mem_add, mem_univ, true_and, iff_true]; exact ⟨0, x, zero_add x⟩
  rw [heq]

/-- **Torsion obstruction in `Fin (d + 1) → ZMod 2`**: although `univ` has doubling constant `1`,
no generalized arithmetic progression of dimension at most `d` contains `univ`. -/
theorem not_exists_generalizedProgression_univ_fin_zmod_two (d : ℕ) :
    ¬ ∃ P : GeneralizedProgression (Fin (d + 1) → ZMod 2),
      P.dim ≤ d ∧ (univ : Finset (Fin (d + 1) → ZMod 2)) ⊆ P.toFinset := by
  rintro ⟨P, hdim, hsub⟩
  have htwo : ∀ g : Fin (d + 1) → ZMod 2, 2 • g = 0 := fun g ↦ funext fun i ↦ by
    simp only [Pi.smul_apply, Pi.zero_apply, two_smul]; exact CharTwo.add_self_eq_zero (g i)
  have hle : #P.toFinset ≤ 2 ^ d :=
    (P.card_toFinset_le_two_pow_of_two_nsmul_eq_zero htwo).trans
      (Nat.pow_le_pow_right (by omega) hdim)
  have huniv : 2 ^ (d + 1) ≤ #P.toFinset := by simpa using Finset.card_le_card hsub
  have hlt : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self d)
  omega

/-- The 1-dimensional integer progression `{0, …, L}` in `ℤ` is `k`-proper for every `k : ℕ`. -/
theorem GeneralizedProgression.isKProper_intInterval (L k : ℕ) :
    (⟨1, 0, fun _ ↦ (1 : ℤ), fun _ ↦ L⟩ : GeneralizedProgression ℤ).IsKProper k := by
  intro ℓ₁ _ ℓ₂ _ h
  have h' : 0 + ∑ i : Fin 1, ℓ₁ i • (1 : ℤ) = 0 + ∑ i : Fin 1, ℓ₂ i • (1 : ℤ) := h
  simp only [zero_add, Fin.sum_univ_one, nsmul_eq_mul, mul_one, Nat.cast_inj] at h'
  ext j; rw [Fin.eq_zero j]; exact h'

/-- The 1-dimensional symmetric integer progression `{-L, …, L}` in `ℤ` is `k`-proper for every
`k : ℕ`. -/
theorem CenteredProgression.isKProper_intSymmetricInterval (L k : ℕ) :
    (⟨1, fun _ ↦ (1 : ℤ), fun _ ↦ L⟩ : CenteredProgression ℤ).IsKProper k := by
  intro ℓ₁ _ ℓ₂ _ h
  have h' : ∑ i : Fin 1, ℓ₁ i • (1 : ℤ) = ∑ i : Fin 1, ℓ₂ i • (1 : ℤ) := h
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h'; simp only [smul_eq_mul, mul_one] at h'
  ext j; rw [Fin.eq_zero j]; exact h'
end AddCommGroup
