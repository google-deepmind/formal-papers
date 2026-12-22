module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Combinatorics.Additive.SumsetRace

/-!
# Inner-Product Slabs, Directional Diameter, and Slab Disjointness for Sumsets

This module defines affine hyperplanes `Set.innerHyperplane`, `(s, t)`-slabs `Set.innerSlab`, and
directional diameters `Finset.dirDiam` in real inner product spaces, together with general
additive-functional slab separation lemmas (`Finset.mem_nsmul_slab_range`,
`Finset.pairwiseDisjoint_nsmul_slab`, `Finset.card_nsmul_union_vadd_eq_of_slab`) for splitting
iterated sumsets `h • (B ∪ C)`.

## Main declarations

* `Set.innerHyperplane`, `Set.innerHyperplane_def`, `Set.mem_innerHyperplane_iff`.
* `Set.innerSlab`, `Set.innerSlab_def`, `Set.mem_innerSlab_iff`, `Set.convex_innerSlab`,
  `Set.innerSlab_eq_empty_of_gt`, `Set.disjoint_innerSlab`, `Set.innerSlab_add_subset`,
  `Set.innerHyperplane_eq_innerSlab_self`, `Set.innerHyperplane_subset_innerSlab_self`.
* `Finset.mem_nsmul_slab_range`, `Finset.pairwiseDisjoint_nsmul_slab`,
  `Finset.card_nsmul_union_vadd_eq_of_slab`.
* `Finset.dirDiam`, `Finset.dirDiam_def`, `Finset.dirDiam_empty`, `Finset.dirDiam_singleton`,
  `Finset.dirDiam_nonneg`, `Finset.dirDiam_eq_sub_of_monotone`, `Finset.dirDiam_eq_sSup`.

## References

* Melvyn B. Nathanson, *Compression and complexity for sumset sizes in additive number theory*,
  arXiv:2505.20998 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise InnerProductSpace

namespace Set

section InnerHyperplaneAndSlab

/-- The hyperplane `{x : E | ⟪u, x⟫_ℝ = r}` normal to `u` in a real inner product space. -/
def innerHyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (r : ℝ) : Set E :=
  {x : E | ⟪u, x⟫_ℝ = r}

theorem innerHyperplane_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (r : ℝ) : innerHyperplane u r = {x : E | ⟪u, x⟫_ℝ = r} := by
  rfl

@[simp, grind =] theorem mem_innerHyperplane_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u x : E} {r : ℝ} :
    x ∈ innerHyperplane u r ↔ ⟪u, x⟫_ℝ = r := by
  rfl

/-- The `(s, t)`-slab `{x : E | s ≤ ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ ≤ t}` normal to `u`. -/
def innerSlab {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (s t : ℝ) : Set E :=
  {x : E | s ≤ ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ ≤ t}

theorem innerSlab_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (s t : ℝ) :
    innerSlab u s t = {x : E | s ≤ ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ ≤ t} := by
  rfl

@[simp, grind =] theorem mem_innerSlab_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u x : E} {s t : ℝ} :
    x ∈ innerSlab u s t ↔ s ≤ ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ ≤ t := by
  rfl

/-- Every `(s, t)`-slab `Set.innerSlab u s t` is a convex subset of `E`. -/
theorem convex_innerSlab {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (s t : ℝ) : Convex ℝ (innerSlab u s t) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  rw [mem_innerSlab_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hx1 := mul_le_mul_of_nonneg_left hx.1 ha.le
  have hy1 := mul_le_mul_of_nonneg_left hy.1 hb.le
  have hx2 := mul_le_mul_of_nonneg_left hx.2 ha.le
  have hy2 := mul_le_mul_of_nonneg_left hy.2 hb.le
  have hs_eq : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
  have ht_eq : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith, by linarith⟩

/-- Any slab `Set.innerSlab u s t` with `t < s` is empty. -/
theorem innerSlab_eq_empty_of_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} {s t : ℝ} (hts : t < s) : innerSlab u s t = ∅ := by
  ext x
  simp only [mem_innerSlab_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  linarith

/-- Separated slabs `Set.innerSlab u q r` and `Set.innerSlab u s t` with `r < s` are disjoint. -/
theorem disjoint_innerSlab {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} {q r s t : ℝ} (hrs : r < s) :
    Disjoint (innerSlab u q r) (innerSlab u s t) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]

/-- Pointwise sum of two slabs lies in the summed slab. -/
theorem innerSlab_add_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} {q r s t : ℝ} :
    innerSlab u q r + innerSlab u s t ⊆ innerSlab u (q + s) (r + t) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  rw [mem_innerSlab_iff, inner_add_right]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- The degenerate slab `Set.innerSlab u r r` equals `Set.innerHyperplane u r`. -/
theorem innerHyperplane_eq_innerSlab_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) (r : ℝ) :
    innerHyperplane u r = innerSlab u r r := by
  ext x
  simp only [mem_innerHyperplane_iff, mem_innerSlab_iff]
  exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩

/-- Every hyperplane `Set.innerHyperplane u r` lies in the degenerate slab `Set.innerSlab u r r`. -/
theorem innerHyperplane_subset_innerSlab_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) (r : ℝ) :
    innerHyperplane u r ⊆ innerSlab u r r :=
  fun _ hx ↦ innerHyperplane_eq_innerSlab_self u r ▸ hx

end InnerHyperplaneAndSlab

end Set

namespace Finset

section SlabDecomposition

/-- Additive homomorphisms map `k • S` into the scaled slab `[k • a, k • b]`. -/
theorem mem_nsmul_slab_range {M R : Type*} [AddCommMonoid M] [DecidableEq M]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] (φ : M →+ R)
    {S : Finset M} {a b : R} (hS : ∀ x ∈ S, a ≤ φ x ∧ φ x ≤ b) :
    ∀ (k : ℕ) {z : M}, z ∈ k • S → k • a ≤ φ z ∧ φ z ≤ k • b
  | 0, _, hz => by rw [zero_nsmul, mem_zero] at hz; subst hz; simp
  | k + 1, _, hz => by
    rw [succ_nsmul, mem_add] at hz
    obtain ⟨y, hy, x, hx, rfl⟩ := hz
    have hy' := mem_nsmul_slab_range φ hS k hy
    have hx' := hS x hx
    rw [map_add, succ_nsmul, succ_nsmul]
    exact ⟨add_le_add hy'.1 hx'.1, add_le_add hy'.2 hx'.2⟩

/-- Sufficient gap condition ensuring the pieces `(h - i) • B + i • C` are pairwise disjoint. -/
theorem pairwiseDisjoint_nsmul_slab {M R : Type*} [AddCommMonoid M] [DecidableEq M]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] (φ : M →+ R)
    {B C : Finset M} {q r s t : R} {h : ℕ} (hqr : q ≤ r) (hst : s ≤ t)
    (hB : ∀ x ∈ B, q ≤ φ x ∧ φ x ≤ r) (hC : ∀ x ∈ C, s ≤ φ x ∧ φ x ≤ t)
    (hsep : ∀ i < h, (h - 1 - i) • (r - q) + i • (t - s) < s - r) :
    Set.PairwiseDisjoint (Finset.range (h + 1) : Set ℕ) fun i ↦ (h - i) • B + i • C := by
  intro i₁ hi₁ i₂ hi₂ hne
  rw [mem_coe, mem_range] at hi₁ hi₂
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact (this hi₂ hi₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hstep (i : ℕ) (hi : i < h) : (h - i) • r + i • t < (h - (i + 1)) • q + (i + 1) • s := by
    have hlt₀ := hsep i hi
    rw [nsmul_sub, nsmul_sub, sub_add_sub_comm, sub_lt_sub_iff] at hlt₀
    rw [show h - i = (h - 1 - i) + 1 by omega, show h - (i + 1) = h - 1 - i by omega,
      succ_nsmul, succ_nsmul]
    simpa [add_assoc, add_left_comm, add_comm] using hlt₀
  have hbound : ∀ d : ℕ, i₁ + 1 + d ≤ h →
      (h - i₁) • r + i₁ • t < (h - (i₁ + 1 + d)) • q + (i₁ + 1 + d) • s := by
    intro d
    induction d with
    | zero => intro _; exact hstep i₁ (by omega)
    | succ d ihd =>
      intro hd
      exact lt_of_le_of_lt (le_trans (ihd (by omega)).le (add_le_add
        (nsmul_le_nsmul_right hqr _) (nsmul_le_nsmul_right hst _))) (hstep (i₁ + 1 + d) (by omega))
  have h12 := hbound (i₂ - i₁ - 1) (by omega)
  rw [show i₁ + 1 + (i₂ - i₁ - 1) = i₂ by omega] at h12
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := mem_add.mp hz1
  obtain ⟨u₂, hu₂, v₂, hv₂, heq⟩ := mem_add.mp hz2
  have h1 : φ (u₁ + v₁) ≤ (h - i₁) • r + i₁ • t := by
    rw [map_add]
    exact add_le_add (mem_nsmul_slab_range φ hB _ hu₁).2 (mem_nsmul_slab_range φ hC _ hv₁).2
  have h2 : (h - i₂) • q + i₂ • s ≤ φ (u₂ + v₂) := by
    rw [map_add]
    exact add_le_add (mem_nsmul_slab_range φ hB _ hu₂).1 (mem_nsmul_slab_range φ hC _ hv₂).1
  rw [heq] at h2
  exact absurd (h2.trans h1) h12.not_ge

/-- Shifting the upper slab `C` by `-v` preserves `#(h • (B ∪ C))` whenever all `h + 1` sumset
pieces remain separated along `φ`. -/
theorem card_nsmul_union_vadd_eq_of_slab {M R : Type*} [AddCommGroup M] [DecidableEq M]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] (φ : M →+ R) {B C : Finset M}
    {q r s t δ : R} {v : M} {h : ℕ} (hB : ∀ x ∈ B, q ≤ φ x ∧ φ x ≤ r)
    (hC : ∀ x ∈ C, s ≤ φ x ∧ φ x ≤ t) (hqr : q ≤ r) (hst : s ≤ t) (hδ : 0 ≤ δ) (hv : φ v = δ)
    (hsep : ∀ i < h, (h - 1 - i) • (r - q) + i • (t - s) < (s - r) - δ) :
    #(h • (B ∪ ((-v) +ᵥ C))) = #(h • (B ∪ C)) := by
  have nsmul_vadd (k : ℕ) (w : M) (S : Finset M) : k • (w +ᵥ S) = (k • w) +ᵥ (k • S) := by
    induction k with
    | zero =>
      ext x
      simp [mem_zero]
    | succ m ih =>
      rw [succ_nsmul, ih, succ_nsmul, succ_nsmul]
      ext z
      simp only [mem_add, mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by simp only [add_assoc, add_left_comm]⟩
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
        exact ⟨m • w + u, ⟨u, hu, rfl⟩, w + v, ⟨v, hv, rfl⟩,
          by simp only [add_assoc, add_left_comm]⟩
  have hadd_vadd (w : M) (S T : Finset M) : S + (w +ᵥ T) = w +ᵥ (S + T) := by
    ext z
    simp only [mem_add, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, add_left_comm w a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, w + b, ⟨b, hb, rfl⟩, add_left_comm a w b⟩
  have hC' : ∀ x ∈ (-v) +ᵥ C, s - δ ≤ φ x ∧ φ x ≤ t - δ := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.mp hx
    have hy' := hC y hy
    simp only [vadd_eq_add, map_add, map_neg, hv, sub_eq_neg_add]
    exact ⟨add_le_add_right hy'.1 (-δ), add_le_add_right hy'.2 (-δ)⟩
  rw [nsmul_union_eq_biUnion h B ((-v) +ᵥ C), nsmul_union_eq_biUnion h B C,
    card_biUnion (pairwiseDisjoint_nsmul_slab φ hqr (sub_le_sub_right hst δ) hB hC' fun i hi ↦ by
      simpa only [sub_sub_sub_cancel_right, sub_right_comm] using hsep i hi),
    card_biUnion (pairwiseDisjoint_nsmul_slab φ hqr hst hB hC fun i hi ↦
      lt_of_lt_of_le (hsep i hi) (sub_le_self _ hδ))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nsmul_vadd, hadd_vadd, card_vadd_finset]

end SlabDecomposition

section DirectionalDiameter

/-- Directional diameter of a finite set `A` along `u` in a real inner product space. -/
noncomputable def dirDiam {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (A : Finset E) : ℝ :=
  if hA : A.Nonempty then
    (A.image fun a ↦ ⟪u, a⟫_ℝ).max' (hA.image _) - (A.image fun a ↦ ⟪u, a⟫_ℝ).min' (hA.image _)
  else 0

theorem dirDiam_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (A : Finset E) :
    dirDiam u A = if hA : A.Nonempty then
      (A.image fun a ↦ ⟪u, a⟫_ℝ).max' (hA.image _) - (A.image fun a ↦ ⟪u, a⟫_ℝ).min' (hA.image _)
    else 0 := by
  rfl

@[simp] theorem dirDiam_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : dirDiam u (∅ : Finset E) = 0 := by
  simp [dirDiam_def]

@[simp] theorem dirDiam_singleton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u a : E) : dirDiam u ({a} : Finset E) = 0 := by
  simp [dirDiam_def, Finset.singleton_nonempty]

/-- Directional diameter is always nonnegative. -/
theorem dirDiam_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (A : Finset E) : 0 ≤ dirDiam u A := by
  rw [dirDiam_def]
  split_ifs with hA
  · exact sub_nonneg.mpr (Finset.min'_le_max' _ (hA.image _))
  · exact le_rfl

/-- Formula for `Finset.dirDiam` when `A` is enumerated monotonically along `u`. -/
theorem dirDiam_eq_sub_of_monotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {k : ℕ} (hk : 1 ≤ k) (u : E) {a : Fin k → E}
    (hmono : Monotone fun i ↦ ⟪u, a i⟫_ℝ) :
    dirDiam u (Finset.univ.image a) = ⟪u, a ⟨k - 1, by omega⟩⟫_ℝ - ⟪u, a ⟨0, hk⟩⟫_ℝ := by
  have hne : (Finset.univ.image a).Nonempty := ⟨a ⟨0, hk⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hmax : ((Finset.univ.image a).image fun x ↦ ⟪u, x⟫_ℝ).max' (hne.image _) =
      ⟪u, a ⟨k - 1, by omega⟩⟫_ℝ := le_antisymm
    (Finset.max'_le _ _ _ fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hmono (Fin.mk_le_mk.mpr (by omega)))
    (Finset.le_max' _ _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))))
  have hmin : ((Finset.univ.image a).image fun x ↦ ⟪u, x⟫_ℝ).min' (hne.image _) =
      ⟪u, a ⟨0, hk⟩⟫_ℝ := le_antisymm
    (Finset.min'_le _ _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))))
    (Finset.le_min' _ _ _ fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  simp [dirDiam_def, hne, hmax, hmin]

/-- Variational supremum characterization of `Finset.dirDiam` on nonempty finite sets. -/
theorem dirDiam_eq_sSup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} {A : Finset E} (hA : A.Nonempty) :
    dirDiam u A = sSup {r : ℝ | ∃ a ∈ A, ∃ a' ∈ A, ⟪u, a⟫_ℝ - ⟪u, a'⟫_ℝ = r} := by
  let S : Set ℝ := {r : ℝ | ∃ a ∈ A, ∃ a' ∈ A, ⟪u, a⟫_ℝ - ⟪u, a'⟫_ℝ = r}
  let imgs := A.image fun a ↦ ⟪u, a⟫_ℝ
  have himgs : imgs.Nonempty := hA.image _
  obtain ⟨a₁, ha₁, hmax⟩ := mem_image.mp (imgs.max'_mem himgs)
  obtain ⟨a₂, ha₂, hmin⟩ := mem_image.mp (imgs.min'_mem himgs)
  have hmem : dirDiam u A ∈ S :=
    ⟨a₁, ha₁, a₂, ha₂, by simp [dirDiam_def, hA, hmax, hmin, imgs]⟩
  have hub : dirDiam u A ∈ upperBounds S := by
    rintro _ ⟨a, ha, a', ha', rfl⟩
    simp only [dirDiam_def, hA, ↓reduceDIte]
    exact sub_le_sub (Finset.le_max' imgs _ (mem_image_of_mem _ ha))
      (Finset.min'_le imgs _ (mem_image_of_mem _ ha'))
  exact (IsGreatest.csSup_eq ⟨hmem, hub⟩).symm

end DirectionalDiameter

end Finset
