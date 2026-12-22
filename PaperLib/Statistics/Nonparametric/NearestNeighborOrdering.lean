module

public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Nearest-Neighbor Ordering, Measurability, and Bisector Cell Bounds

Deterministic tie-broken nearest-neighbor ranking on pseudo-metric spaces, nearest-neighbor
distances and $k$-NN averaging estimators, Borel measurability, permutation invariance of i.i.d.
arrays (both fixed and conditional on the ordered design tuple), and the Biau--Devroye bisector
hyperplane arrangement bound on the number of realized nearest-neighbor orderings in
finite-dimensional real inner product spaces.

## Main declarations

- `ProbabilityTheory.nnKeyLt`, `ProbabilityTheory.nnRank`, `ProbabilityTheory.nnOrder`:
  strict total order on `Fin n` breaking distance ties by smaller index, rank count, and
  canonical permutation `nnOrder x z : Equiv.Perm (Fin n)` ordering sample points by proximity
  to `z`.
- `ProbabilityTheory.nnDist`, `ProbabilityTheory.nnDist_nonneg`, `ProbabilityTheory.nnDist_mono`,
  `ProbabilityTheory.nnDist_le_iff_card_filter_ge`,
  `ProbabilityTheory.lt_nnDist_iff_card_filter_lt`:
  `k`-th nearest-neighbor distance (guarded outside `1 ≤ k ≤ n`) and closed/open ball-count
  characterizations.
- `ProbabilityTheory.nnEstimator`, `ProbabilityTheory.nnEstimator_const`,
  `ProbabilityTheory.abs_nnEstimator_sub_le`: `k`-nearest-neighbor local average estimator
  (guarded at `k z = 0`), constant preservation, and deviation bounds.
- `ProbabilityTheory.measurable_nnOrder`, `ProbabilityTheory.measurable_nnDist`,
  `ProbabilityTheory.measurable_nnEstimator`: Borel measurability of the ordering permutation,
  nearest-neighbor distance, and $k$-NN estimator.
- `ProbabilityTheory.iIndepFun_comp_perm`, `ProbabilityTheory.map_perm_pi`,
  `ProbabilityTheory.identDistrib_perm_of_iIndepFun`,
  `ProbabilityTheory.measurePreserving_nnOrder_perm_prod`,
  `ProbabilityTheory.identDistrib_nnOrder_perm_of_indepFun`,
  `ProbabilityTheory.iIndepFun_nnOrder_perm_of_indepFun`: fixed-permutation and design-dependent
  `nnOrder`-permutation invariance for i.i.d. noise arrays.
- `ProbabilityTheory.bisectorArrangement`, `ProbabilityTheory.eval_bisectorArrangement`,
  `ProbabilityTheory.card_range_nnOrder_le`, `ProbabilityTheory.card_range_nnOrder_le_pow`,
  `ProbabilityTheory.card_range_nnOrder_le_biauDevroye`: Biau--Devroye bisector arrangement
  upper bounds on `Nat.card (Set.range (nnOrder x))` via `HyperplaneArrangement.card_face_le`,
  together with a concrete `EuclideanSpace ℝ (Fin 1)` witness for `n = 2`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Finset

namespace ProbabilityTheory

/-! ### Deterministic nearest-neighbor key, rank, and ordering permutation -/

section Ordering

variable {α : Type*} [PseudoMetricSpace α] {n : ℕ}

/-- Strict total order key on `Fin n` comparing distances to `z : α` and breaking ties by smaller
index: `i` precedes `j` iff `dist z (x i) < dist z (x j)` or `dist z (x i) = dist z (x j)` and
`i < j`. -/
def nnKeyLt (x : Fin n → α) (z : α) (i j : Fin n) : Prop :=
  dist z (x i) < dist z (x j) ∨ (dist z (x i) = dist z (x j) ∧ i < j)

/-- Unfolding lemma for `ProbabilityTheory.nnKeyLt`. -/
lemma nnKeyLt_def (x : Fin n → α) (z : α) (i j : Fin n) :
    nnKeyLt x z i j ↔ dist z (x i) < dist z (x j) ∨ (dist z (x i) = dist z (x j) ∧ i < j) :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.nnKeyLt`. -/
@[simp, grind =]
lemma nnKeyLt_iff (x : Fin n → α) (z : α) (i j : Fin n) :
    nnKeyLt x z i j ↔ dist z (x i) < dist z (x j) ∨ (dist z (x i) = dist z (x j) ∧ i < j) :=
  Iff.rfl

/-- Classical decidability instance for `ProbabilityTheory.nnKeyLt`. -/
noncomputable instance instDecidableNnKeyLt (x : Fin n → α) (z : α) (i j : Fin n) :
    Decidable (nnKeyLt x z i j) :=
  let _ := Classical.propDecidable
  inferInstanceAs (Decidable (nnKeyLt x z i j))

/-- `ProbabilityTheory.nnKeyLt` is irreflexive. -/
theorem nnKeyLt_irrefl (x : Fin n → α) (z : α) (i : Fin n) : ¬ nnKeyLt x z i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `ProbabilityTheory.nnKeyLt` is asymmetric. -/
theorem nnKeyLt_asymm {x : Fin n → α} {z : α} {i j : Fin n} (h : nnKeyLt x z i j) :
    ¬ nnKeyLt x z j i := by
  rcases h with hlt | ⟨heq, hij⟩ <;> rintro (hlt' | ⟨heq', hji⟩)
  · exact lt_asymm hlt hlt'
  · rw [heq'] at hlt; exact lt_irrefl _ hlt
  · rw [heq] at hlt'; exact lt_irrefl _ hlt'
  · exact lt_asymm hij hji

/-- `ProbabilityTheory.nnKeyLt` is transitive. -/
theorem nnKeyLt_trans {x : Fin n → α} {z : α} {i j k : Fin n}
    (hij : nnKeyLt x z i j) (hjk : nnKeyLt x z j k) : nnKeyLt x z i k := by
  rcases hij with h1 | ⟨e1, i1⟩ <;> rcases hjk with h2 | ⟨e2, i2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans i1 i2⟩

/-- `ProbabilityTheory.nnKeyLt` satisfies trichotomy on `Fin n`. -/
theorem nnKeyLt_trichotomous (x : Fin n → α) (z : α) (i j : Fin n) :
    nnKeyLt x z i j ∨ i = j ∨ nnKeyLt x z j i := by
  rcases lt_trichotomy (dist z (x i)) (dist z (x j)) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Or.inr ⟨heq, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hji⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Negation equivalence for `ProbabilityTheory.nnKeyLt`. -/
theorem not_nnKeyLt_iff (x : Fin n → α) (z : α) (i j : Fin n) :
    ¬ nnKeyLt x z i j ↔ i = j ∨ nnKeyLt x z j i := by
  constructor
  · intro h
    rcases nnKeyLt_trichotomous x z i j with h1 | h2 | h3
    · exact (h h1).elim
    · exact Or.inl h2
    · exact Or.inr h3
  · rintro (rfl | h)
    · exact nnKeyLt_irrefl x z i
    · exact nnKeyLt_asymm h

/-- `ProbabilityTheory.nnKeyLt` implies non-strict inequality of distances to `z`. -/
theorem nnKeyLt_dist_le {x : Fin n → α} {z : α} {i j : Fin n} (h : nnKeyLt x z i j) :
    dist z (x i) ≤ dist z (x j) := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Strict distance inequality implies `ProbabilityTheory.nnKeyLt`. -/
theorem nnKeyLt_of_dist_lt {x : Fin n → α} {z : α} {i j : Fin n}
    (h : dist z (x i) < dist z (x j)) : nnKeyLt x z i j :=
  Or.inl h

/-- The `0`-based rank of sample index `i : Fin n` with respect to `nnKeyLt x z`, counting how many
indices precede `i`. -/
noncomputable def nnRank (x : Fin n → α) (z : α) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j ↦ nnKeyLt x z j i).card

/-- Unfolding lemma for `ProbabilityTheory.nnRank`. -/
lemma nnRank_def (x : Fin n → α) (z : α) (i : Fin n) :
    nnRank x z i = (Finset.univ.filter fun j ↦ nnKeyLt x z j i).card :=
  rfl

/-- Every index `i : Fin n` has `nnRank x z i < n`. -/
theorem nnRank_lt (x : Fin n → α) (z : α) (i : Fin n) : nnRank x z i < n := by
  have hlt : (Finset.univ.filter fun j ↦ nnKeyLt x z j i).card <
      (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro h
    have hi : i ∈ Finset.univ.filter fun j ↦ nnKeyLt x z j i := by
      rw [h]; exact Finset.mem_univ i
    exact nnKeyLt_irrefl x z i (Finset.mem_filter.mp hi).2
  simpa [nnRank_def] using hlt

/-- `ProbabilityTheory.nnRank` is strictly monotone with respect to `ProbabilityTheory.nnKeyLt`. -/
theorem nnRank_strictMono_of_nnKeyLt {x : Fin n → α} {z : α} {i j : Fin n}
    (h : nnKeyLt x z i j) : nnRank x z i < nnRank x z j := by
  rw [nnRank_def, nnRank_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ k, nnKeyLt_trans hk.2 h⟩
  · intro heq
    have hi : i ∈ Finset.univ.filter fun k ↦ nnKeyLt x z k i := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    exact nnKeyLt_irrefl x z i (Finset.mem_filter.mp hi).2

/-- Strict rank comparison coincides with `ProbabilityTheory.nnKeyLt`. -/
theorem nnRank_lt_iff_nnKeyLt (x : Fin n → α) (z : α) (i j : Fin n) :
    nnRank x z i < nnRank x z j ↔ nnKeyLt x z i j := by
  refine ⟨fun h ↦ ?_, nnRank_strictMono_of_nnKeyLt⟩
  rcases nnKeyLt_trichotomous x z i j with hij | rfl | hji
  · exact hij
  · exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (nnRank_strictMono_of_nnKeyLt hji)).elim

/-- `ProbabilityTheory.nnRank` is injective on `Fin n`. -/
theorem nnRank_injective (x : Fin n → α) (z : α) : Function.Injective (nnRank x z) := by
  intro i j hij
  rcases nnKeyLt_trichotomous x z i j with hlt | rfl | hgt
  · exact (ne_of_lt (nnRank_strictMono_of_nnKeyLt hlt) hij).elim
  · rfl
  · exact (ne_of_gt (nnRank_strictMono_of_nnKeyLt hgt) hij).elim

/-- The `Fin n`-valued rank map `i ↦ ⟨nnRank x z i, nnRank_lt x z i⟩`. -/
noncomputable def nnRankFin (x : Fin n → α) (z : α) : Fin n → Fin n :=
  fun i ↦ ⟨nnRank x z i, nnRank_lt x z i⟩

/-- Unfolding lemma for `ProbabilityTheory.nnRankFin`. -/
lemma nnRankFin_def (x : Fin n → α) (z : α) :
    nnRankFin x z = fun i ↦ ⟨nnRank x z i, nnRank_lt x z i⟩ :=
  rfl

/-- `ProbabilityTheory.nnRankFin` is injective. -/
theorem nnRankFin_injective (x : Fin n → α) (z : α) : Function.Injective (nnRankFin x z) :=
  fun _ _ h ↦ nnRank_injective x z (congrArg Fin.val h)

/-- `ProbabilityTheory.nnRankFin` is bijective. -/
theorem nnRankFin_bijective (x : Fin n → α) (z : α) : Function.Bijective (nnRankFin x z) :=
  (Finite.injective_iff_bijective).mp (nnRankFin_injective x z)

/-- The canonical nearest-neighbor ordering permutation `nnOrder x z : Equiv.Perm (Fin n)` of
sample points `x : Fin n → α` around `z : α`, where `nnOrder x z k` is the sample index of rank
`k` (the `(k + 1)`-th nearest neighbor). -/
noncomputable def nnOrder (x : Fin n → α) (z : α) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (nnRankFin x z) (nnRankFin_bijective x z)).symm

/-- Unfolding lemma for `ProbabilityTheory.nnOrder`. -/
lemma nnOrder_def (x : Fin n → α) (z : α) :
    nnOrder x z = (Equiv.ofBijective (nnRankFin x z) (nnRankFin_bijective x z)).symm :=
  rfl

/-- Applying the inverse of `nnOrder x z` returns the `Fin n`-valued rank of `i`. -/
@[simp, grind =]
lemma nnOrder_symm_apply (x : Fin n → α) (z : α) (i : Fin n) :
    ((nnOrder x z).symm i : ℕ) = nnRank x z i := by
  simp [nnOrder_def, nnRankFin]

/-- `nnOrder x z k` has rank `k`. -/
@[simp, grind =]
lemma nnRank_nnOrder (x : Fin n → α) (z : α) (k : Fin n) :
    nnRank x z (nnOrder x z k) = (k : ℕ) := by
  have h : nnRankFin x z (nnOrder x z k) = k := by
    rw [nnOrder_def]
    exact (Equiv.ofBijective (nnRankFin x z) (nnRankFin_bijective x z)).apply_symm_apply k
  exact congrArg Fin.val h

/-- Ordering equivalence: `nnOrder x z k₁` precedes `nnOrder x z k₂` in `nnKeyLt x z` iff
`k₁ < k₂`. -/
theorem nnKeyLt_nnOrder_iff {x : Fin n → α} {z : α} {k₁ k₂ : Fin n} :
    nnKeyLt x z (nnOrder x z k₁) (nnOrder x z k₂) ↔ k₁ < k₂ := by
  rw [← nnRank_lt_iff_nnKeyLt, nnRank_nnOrder, nnRank_nnOrder, Fin.val_fin_lt]

/-- Strict monotonicity of `nnOrder x z` with respect to `nnKeyLt x z`. -/
theorem nnKeyLt_nnOrder_of_lt {x : Fin n → α} {z : α} {k₁ k₂ : Fin n} (h : k₁ < k₂) :
    nnKeyLt x z (nnOrder x z k₁) (nnOrder x z k₂) :=
  nnKeyLt_nnOrder_iff.mpr h

/-- Monotonicity of distances along `nnOrder x z`: `k₁ ≤ k₂` implies
`dist z (x (nnOrder x z k₁)) ≤ dist z (x (nnOrder x z k₂))`. -/
theorem dist_nnOrder_mono {x : Fin n → α} {z : α} {k₁ k₂ : Fin n} (h : k₁ ≤ k₂) :
    dist z (x (nnOrder x z k₁)) ≤ dist z (x (nnOrder x z k₂)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact nnKeyLt_dist_le (nnKeyLt_nnOrder_of_lt hlt)

/-- Characterization of `nnOrder x z = σ`: a permutation `σ` equals `nnOrder x z` iff it sorts
`Fin n` strictly with respect to `nnKeyLt x z`. -/
theorem nnOrder_eq_iff (x : Fin n → α) (z : α) (σ : Equiv.Perm (Fin n)) :
    nnOrder x z = σ ↔ ∀ i j : Fin n, i < j → nnKeyLt x z (σ i) (σ j) := by
  refine ⟨fun h i j hij ↦ h ▸ nnKeyLt_nnOrder_of_lt hij, fun h ↦ ?_⟩
  refine Equiv.ext fun k ↦ ?_
  have hrank : ∀ i : Fin n, nnRank x z (σ i) = (i : ℕ) := fun i ↦ by
    rw [nnRank_def]
    have hfilt : (Finset.univ.filter fun j ↦ nnKeyLt x z j (σ i)) =
        (Finset.univ.filter fun m : Fin n ↦ m < i).image σ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        rcases lt_trichotomy (σ.symm j) i with hlt | heq | hgt
        · exact hlt
        · have heq' : j = σ i := by rw [← σ.apply_symm_apply j, heq]
          subst heq'
          exact (nnKeyLt_irrefl x z _ hj).elim
        · have hji := h i (σ.symm j) hgt
          rw [σ.apply_symm_apply] at hji
          exact (nnKeyLt_asymm hji hj).elim
      · rintro ⟨m, hm, rfl⟩
        exact h m i hm
    rw [hfilt, Finset.card_image_of_injective _ σ.injective]
    have hlt_card : (Finset.univ.filter fun m : Fin n ↦ m < i).card = (i : ℕ) := by
      have himg : (Finset.univ.filter fun m : Fin n ↦ m < i) =
          Finset.univ.image (Fin.castLE i.isLt.le : Fin (i : ℕ) → Fin n) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hm ↦ ⟨⟨m, hm⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨a, ha⟩
        have ha' : (a : ℕ) = (m : ℕ) := congrArg Fin.val ha
        change (m : ℕ) < (i : ℕ)
        rw [← ha']
        exact a.isLt
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]
    exact hlt_card
  exact nnRank_injective x z ((nnRank_nnOrder x z k).trans (hrank k).symm)

/-- Two sample/query pairs inducing the same `nnKeyLt` relation produce the same `nnOrder`. -/
theorem nnOrder_eq_of_nnKeyLt_iff {α₁ α₂ : Type*} [PseudoMetricSpace α₁] [PseudoMetricSpace α₂]
    {x₁ : Fin n → α₁} {z₁ : α₁} {x₂ : Fin n → α₂} {z₂ : α₂}
    (h : ∀ i j : Fin n, nnKeyLt x₁ z₁ i j ↔ nnKeyLt x₂ z₂ i j) :
    nnOrder x₁ z₁ = nnOrder x₂ z₂ := by
  rw [nnOrder_eq_iff]
  intro i j hij
  exact (h _ _).mpr (nnKeyLt_nnOrder_of_lt hij)

/-- Closed-ball counting characterization of the distance to the `(k + 1)`-th nearest neighbor. -/
theorem dist_nnOrder_le_iff_card_filter_gt (x : Fin n → α) (z : α) (k : Fin n) (r : ℝ) :
    dist z (x (nnOrder x z k)) ≤ r ↔
      (k : ℕ) < (Finset.univ.filter fun i ↦ dist z (x i) ≤ r).card := by
  constructor
  · intro hk
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j ≤ k).image (nnOrder x z) ⊆
        Finset.univ.filter fun i ↦ dist z (x i) ≤ r := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (dist_nnOrder_mono (Finset.mem_filter.mp hj).2).trans hk⟩
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j ≤ k).card = (k : ℕ) + 1 := by
      have himg : (Finset.univ.filter fun j : Fin n ↦ j ≤ k) =
          Finset.univ.image (Fin.castLE k.isLt : Fin (k + 1) → Fin n) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hj ↦ ⟨⟨j, Nat.lt_succ_of_le hj⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨a, ha⟩
        have ha' : (a : ℕ) = (j : ℕ) := congrArg Fin.val ha
        change (j : ℕ) ≤ (k : ℕ)
        rw [← ha']
        exact Nat.lt_succ_iff.mp a.isLt
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (nnOrder x z).injective, hcard] at hle
    omega
  · intro hcard
    by_contra hnot
    have hr : r < dist z (x (nnOrder x z k)) := not_le.mp hnot
    have hsub : (Finset.univ.filter fun i ↦ dist z (x i) ≤ r) ⊆
        (Finset.univ.filter fun j : Fin n ↦ j < k).image (nnOrder x z) := by
      intro i hi
      refine Finset.mem_image.mpr ⟨(nnOrder x z).symm i, ?_, (nnOrder x z).apply_symm_apply i⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hkj
      have hge : k ≤ (nnOrder x z).symm i := not_lt.mp hkj
      have hdist := dist_nnOrder_mono hge (x := x) (z := z)
      rw [(nnOrder x z).apply_symm_apply i] at hdist
      linarith [(Finset.mem_filter.mp hi).2]
    have hle := Finset.card_le_card hsub
    have hcard_lt : ((Finset.univ.filter fun j : Fin n ↦ j < k).image (nnOrder x z)).card ≤
        (k : ℕ) := by
      rw [Finset.card_image_of_injective _ (nnOrder x z).injective]
      have himg : (Finset.univ.filter fun j : Fin n ↦ j < k) =
          Finset.univ.image (Fin.castLE k.isLt.le : Fin (k : ℕ) → Fin n) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨a, ha⟩
        have ha' : (a : ℕ) = (j : ℕ) := congrArg Fin.val ha
        change (j : ℕ) < (k : ℕ)
        rw [← ha']
        exact a.isLt
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]
    omega

/-- Open-ball counting characterization of the distance to the `(k + 1)`-th nearest neighbor. -/
theorem dist_nnOrder_lt_iff_card_filter_gt (x : Fin n → α) (z : α) (k : Fin n) (r : ℝ) :
    dist z (x (nnOrder x z k)) < r ↔
      (k : ℕ) < (Finset.univ.filter fun i ↦ dist z (x i) < r).card := by
  constructor
  · intro hk
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j ≤ k).image (nnOrder x z) ⊆
        Finset.univ.filter fun i ↦ dist z (x i) < r := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (dist_nnOrder_mono (Finset.mem_filter.mp hj).2) hk⟩
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j ≤ k).card = (k : ℕ) + 1 := by
      have himg : (Finset.univ.filter fun j : Fin n ↦ j ≤ k) =
          Finset.univ.image (Fin.castLE k.isLt : Fin (k + 1) → Fin n) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hj ↦ ⟨⟨j, Nat.lt_succ_of_le hj⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨a, ha⟩
        have ha' : (a : ℕ) = (j : ℕ) := congrArg Fin.val ha
        change (j : ℕ) ≤ (k : ℕ)
        rw [← ha']
        exact Nat.lt_succ_iff.mp a.isLt
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (nnOrder x z).injective, hcard] at hle
    omega
  · intro hcard
    by_contra hnot
    have hr : r ≤ dist z (x (nnOrder x z k)) := not_lt.mp hnot
    have hsub : (Finset.univ.filter fun i ↦ dist z (x i) < r) ⊆
        (Finset.univ.filter fun j : Fin n ↦ j < k).image (nnOrder x z) := by
      intro i hi
      refine Finset.mem_image.mpr ⟨(nnOrder x z).symm i, ?_, (nnOrder x z).apply_symm_apply i⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hkj
      have hge : k ≤ (nnOrder x z).symm i := not_lt.mp hkj
      have hdist := dist_nnOrder_mono hge (x := x) (z := z)
      rw [(nnOrder x z).apply_symm_apply i] at hdist
      linarith [(Finset.mem_filter.mp hi).2]
    have hle := Finset.card_le_card hsub
    have hcard_lt : ((Finset.univ.filter fun j : Fin n ↦ j < k).image (nnOrder x z)).card ≤
        (k : ℕ) := by
      rw [Finset.card_image_of_injective _ (nnOrder x z).injective]
      have himg : (Finset.univ.filter fun j : Fin n ↦ j < k) =
          Finset.univ.image (Fin.castLE k.isLt.le : Fin (k : ℕ) → Fin n) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨a, ha⟩
        have ha' : (a : ℕ) = (j : ℕ) := congrArg Fin.val ha
        change (j : ℕ) < (k : ℕ)
        rw [← ha']
        exact a.isLt
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]
    omega

end Ordering

/-! ### Nearest-neighbor distances and ball-count equivalences -/

section NNDist

variable {α : Type*} [PseudoMetricSpace α] {n : ℕ}

/-- The `k`-th nearest-neighbor distance from `z : α` to the sample `x : Fin n → α`, guarded to
`0` outside `1 ≤ k ≤ n`. -/
noncomputable def nnDist (x : Fin n → α) (z : α) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then dist z (x (nnOrder x z ⟨k - 1, by omega⟩)) else 0

/-- Unfolding lemma for `ProbabilityTheory.nnDist`. -/
lemma nnDist_def (x : Fin n → α) (z : α) (k : ℕ) :
    nnDist x z k =
      if h : 1 ≤ k ∧ k ≤ n then dist z (x (nnOrder x z ⟨k - 1, by omega⟩)) else 0 :=
  rfl

/-- Evaluation of `nnDist` on valid ranks `1 ≤ k ≤ n`. -/
@[simp, grind =]
lemma nnDist_of_pos_le {x : Fin n → α} {z : α} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    nnDist x z k = dist z (x (nnOrder x z ⟨k - 1, by omega⟩)) :=
  dite_eq_left ⟨hk1, hkn⟩

/-- At `k = 0`, `nnDist` is guarded to `0`. -/
@[simp, grind =]
lemma nnDist_zero (x : Fin n → α) (z : α) : nnDist x z 0 = 0 := by
  simp [nnDist_def]

/-- When `n < k`, `nnDist` is guarded to `0`. -/
@[simp, grind =]
lemma nnDist_of_gt {x : Fin n → α} {z : α} {k : ℕ} (hk : n < k) : nnDist x z k = 0 := by
  rw [nnDist_def]
  split_ifs with h
  · omega
  · rfl

/-- `ProbabilityTheory.nnDist` is always nonnegative. -/
theorem nnDist_nonneg (x : Fin n → α) (z : α) (k : ℕ) : 0 ≤ nnDist x z k := by
  rw [nnDist_def]
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

/-- Monotonicity of `nnDist` in the rank `k` within `k₂ ≤ n`. -/
theorem nnDist_mono (x : Fin n → α) (z : α) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n) :
    nnDist x z k₁ ≤ nnDist x z k₂ := by
  by_cases h1 : k₁ = 0
  · subst h1; rw [nnDist_zero]; exact nnDist_nonneg x z k₂
  · have hk1 : 1 ≤ k₁ := Nat.pos_of_ne_zero h1
    have hk2 : 1 ≤ k₂ := hk1.trans h12
    rw [nnDist_of_pos_le hk1 (h12.trans h2n), nnDist_of_pos_le hk2 h2n]
    exact dist_nnOrder_mono (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right h12 1))

/-- Ball-count equivalence for `nnDist`: for `1 ≤ k ≤ n`, `nnDist x z k ≤ r` iff at least `k`
sample points lie in the closed ball of radius `r` around `z`. -/
theorem nnDist_le_iff_card_filter_ge {x : Fin n → α} {z : α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    nnDist x z k ≤ r ↔ k ≤ (Finset.univ.filter fun i ↦ dist z (x i) ≤ r).card := by
  rw [nnDist_of_pos_le hk1 hkn, dist_nnOrder_le_iff_card_filter_gt]
  change k - 1 < _ ↔ _
  omega

/-- Strict lower-tail ball-count equivalence for `nnDist`: for `1 ≤ k ≤ n`, `r < nnDist x z k`
iff strictly fewer than `k` sample points lie in the closed ball of radius `r` around `z`. -/
theorem lt_nnDist_iff_card_filter_lt {x : Fin n → α} {z : α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    r < nnDist x z k ↔ (Finset.univ.filter fun i ↦ dist z (x i) ≤ r).card < k := by
  rw [← not_le, nnDist_le_iff_card_filter_ge hk1 hkn, not_le]

/-- Open-ball count equivalence for `nnDist`: for `1 ≤ k ≤ n`, `nnDist x z k < r` iff at least
`k` sample points lie in the open ball of radius `r` around `z`. -/
theorem nnDist_lt_iff_card_filter_ge {x : Fin n → α} {z : α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    nnDist x z k < r ↔ k ≤ (Finset.univ.filter fun i ↦ dist z (x i) < r).card := by
  rw [nnDist_of_pos_le hk1 hkn, dist_nnOrder_lt_iff_card_filter_gt]
  change k - 1 < _ ↔ _
  omega

/-- Non-strict lower-tail open-ball count equivalence for `nnDist`: for `1 ≤ k ≤ n`,
`r ≤ nnDist x z k` iff strictly fewer than `k` sample points lie in the open ball of radius `r`
around `z`. -/
theorem le_nnDist_iff_card_filter_lt {x : Fin n → α} {z : α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    r ≤ nnDist x z k ↔ (Finset.univ.filter fun i ↦ dist z (x i) < r).card < k := by
  rw [← not_lt, nnDist_lt_iff_card_filter_ge hk1 hkn, not_le]

/-- Every one of the `k` nearest neighbors lies at distance at most `nnDist x z k` from `z`. -/
theorem dist_nnOrder_le_nnDist {x : Fin n → α} {z : α} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {i : Fin n} (hi : (i : ℕ) < k) :
    dist z (x (nnOrder x z i)) ≤ nnDist x z k := by
  rw [nnDist_of_pos_le hk1 hkn]
  exact dist_nnOrder_mono (Fin.mk_le_mk.mpr (by omega))

end NNDist

/-! ### Nearest-neighbor averaging estimator -/

section NNEstimator

/-- The `k`-nearest-neighbor regression/averaging estimator at query `z : α`, guarded to `0` when
`k z = 0`. -/
noncomputable def nnEstimator {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (k : α → ℕ) (x : Fin n → α) (y : Fin n → ℝ) (z : α) : ℝ :=
  (k z : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k z, y (nnOrder x z i)

/-- Unfolding lemma for `ProbabilityTheory.nnEstimator`. -/
lemma nnEstimator_def {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (k : α → ℕ) (x : Fin n → α) (y : Fin n → ℝ) :
    nnEstimator k x y = fun z ↦
      (k z : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k z, y (nnOrder x z i) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.nnEstimator`. -/
@[simp, grind =]
lemma nnEstimator_apply {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (k : α → ℕ) (x : Fin n → α) (y : Fin n → ℝ) (z : α) :
    nnEstimator k x y z =
      (k z : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k z, y (nnOrder x z i) :=
  rfl

/-- When `k z = 0`, `ProbabilityTheory.nnEstimator` evaluates to `0`. -/
@[grind =]
lemma nnEstimator_of_k_eq_zero {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    {k : α → ℕ} {z : α} (hk : k z = 0) (x : Fin n → α)
    (y : Fin n → ℝ) : nnEstimator k x y z = 0 := by
  simp [nnEstimator_apply, hk]

private lemma card_filter_lt_eq {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  have himg : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m) =
      Finset.univ.image (Fin.castLE hmn : Fin m → Fin n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, ?_⟩
    rintro ⟨a, ha⟩
    have ha' : (a : ℕ) = (i : ℕ) := congrArg Fin.val ha
    rw [← ha']
    exact a.isLt
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hmn),
    Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ k z ≤ n`, `nnEstimator` preserves constant response tuples. -/
theorem nnEstimator_const {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    {k : α → ℕ} {x : Fin n → α} {z : α} (hk1 : 1 ≤ k z) (hkn : k z ≤ n) (c : ℝ) :
    nnEstimator k x (fun _ ↦ c) z = c := by
  rw [nnEstimator_apply, Finset.sum_const, card_filter_lt_eq hkn, nsmul_eq_mul, ← mul_assoc]
  have hk_ne : (k z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_cancel₀ hk_ne, one_mul]

/-- Additivity of `nnEstimator` in the response tuple `y`. -/
theorem nnEstimator_add {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (k : α → ℕ) (x : Fin n → α) (y₁ y₂ : Fin n → ℝ) (z : α) :
    nnEstimator k x (y₁ + y₂) z = nnEstimator k x y₁ z + nnEstimator k x y₂ z := by
  simp only [nnEstimator_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Homogeneity of `nnEstimator` in the response tuple `y`. -/
theorem nnEstimator_smul {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (k : α → ℕ) (x : Fin n → α) (c : ℝ) (y : Fin n → ℝ) (z : α) :
    nnEstimator k x (c • y) z = c * nnEstimator k x y z := by
  simp only [nnEstimator_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Linearity of `nnEstimator` under subtraction in the response tuple `y`. -/
theorem nnEstimator_sub {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (k : α → ℕ) (x : Fin n → α) (y₁ y₂ : Fin n → ℝ) (z : α) :
    nnEstimator k x (y₁ - y₂) z = nnEstimator k x y₁ z - nnEstimator k x y₂ z := by
  simp only [nnEstimator_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Perturbation bound between two response tuples in `nnEstimator`. -/
theorem abs_nnEstimator_sub_nnEstimator_le {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (k : α → ℕ) (x : Fin n → α) (y₁ y₂ : Fin n → ℝ) (z : α) :
    |nnEstimator k x y₁ z - nnEstimator k x y₂ z| ≤
      (k z : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k z,
          |y₁ (nnOrder x z i) - y₂ (nnOrder x z i)| := by
  rw [← nnEstimator_sub, nnEstimator_apply, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Deviation bound for `nnEstimator` around a target value `c : ℝ` when `1 ≤ k z ≤ n`. -/
theorem abs_nnEstimator_sub_le {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    {k : α → ℕ} {x : Fin n → α} {y : Fin n → ℝ} {z : α}
    (hk1 : 1 ≤ k z) (hkn : k z ≤ n) (c : ℝ) :
    |nnEstimator k x y z - c| ≤
      (k z : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k z, |y (nnOrder x z i) - c| := by
  conv_lhs => rw [← nnEstimator_const hk1 hkn c (x := x)]
  exact abs_nnEstimator_sub_nnEstimator_le k x y (fun _ ↦ c) z

end NNEstimator

/-! ### Borel measurability and permuted i.i.d. invariance -/

section MeasurabilityAndIID

/-- For a fixed query `z : α`, the map `x ↦ nnOrder x z` into finite `Equiv.Perm (Fin n)`
equipped with any measurable structure is measurable whenever `α` carries `OpensMeasurableSpace`. -/
theorem measurable_nnOrder {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {n : ℕ} (_mPerm : MeasurableSpace (Equiv.Perm (Fin n))) (z : α) :
    @Measurable (Fin n → α) (Equiv.Perm (Fin n)) _ _mPerm
      (fun x : Fin n → α ↦ nnOrder x z) := by
  have hdist : ∀ i : Fin n, Measurable (fun x : Fin n → α ↦ dist z (x i)) := fun i ↦
    (continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply i)
  have hkey : ∀ a b : Fin n, MeasurableSet {x : Fin n → α | nnKeyLt x z a b} := fun a b ↦ by
    have hlt : MeasurableSet {x : Fin n → α | dist z (x a) < dist z (x b)} :=
      measurableSet_lt (hdist a) (hdist b)
    have heq : MeasurableSet {x : Fin n → α | dist z (x a) = dist z (x b)} :=
      measurableSet_eq_fun (hdist a) (hdist b)
    have hconst : MeasurableSet {x : Fin n → α | a < b} := by
      by_cases hab : a < b
      · simp [hab]
      · simp [hab]
    simpa [nnKeyLt_def, Set.ofPred_or, Set.ofPred_and] using hlt.union (heq.inter hconst)
  have hfiber : ∀ σ : Equiv.Perm (Fin n), MeasurableSet {x : Fin n → α | nnOrder x z = σ} := by
    intro σ
    have hset : {x : Fin n → α | nnOrder x z = σ} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {x : Fin n → α | nnKeyLt x z (σ i) (σ j)} := by
      ext x
      simp [nnOrder_eq_iff]
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ hkey (σ i) (σ j)
  intro s _
  have hpre : (fun x : Fin n → α ↦ nnOrder x z) ⁻¹' s =
      ⋃ σ ∈ s, {x : Fin n → α | nnOrder x z = σ} := by
    ext x
    simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun σ _ ↦ hfiber σ

/-- Composition form of `ProbabilityTheory.measurable_nnOrder` for a measurable sample array
`X : Ω → Fin n → α`. -/
theorem measurable_nnOrder_comp {Ω α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}
    (mPerm : MeasurableSpace (Equiv.Perm (Fin n))) {X : Ω → Fin n → α} (hX : Measurable X)
    (z : α) :
    @Measurable Ω (Equiv.Perm (Fin n)) _ mPerm (fun ω ↦ nnOrder (X ω) z) :=
  (measurable_nnOrder mPerm z).comp hX

/-- For fixed `z : α` and `k : ℕ`, `x ↦ nnDist x z k` is measurable on `Fin n → α`. -/
@[fun_prop]
theorem measurable_nnDist {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {n : ℕ} (z : α) (k : ℕ) :
    Measurable (fun x : Fin n → α ↦ nnDist x z k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have hord : Measurable (fun x : Fin n → α ↦ nnOrder x z) := measurable_nnOrder ⊤ z
    have hrepr : (fun x : Fin n → α ↦ nnDist x z k) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n),
          if nnOrder x z = σ then dist z (x (σ ⟨k - 1, by omega⟩)) else 0 := by
      funext x
      rw [nnDist_of_pos_le hk.1 hk.2, Finset.sum_eq_single (nnOrder x z)]
      · simp
      · intro σ _ hne
        simp [hne.symm]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hrepr]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact hord (MeasurableSet.singleton σ)
    · exact (continuous_const.dist continuous_id).measurable.comp
        (measurable_pi_apply (σ ⟨k - 1, by omega⟩))
  · have hzero : (fun x : Fin n → α ↦ nnDist x z k) = fun _ ↦ 0 := by
      funext x
      rw [nnDist_def]
      exact dite_eq_right hk
    rw [hzero]
    exact measurable_const

/-- Joint measurability of `(x, y) ↦ nnEstimator k x y z` on `(Fin n → α) × (Fin n → ℝ)` for a
fixed query `z : α`. -/
@[fun_prop]
theorem measurable_nnEstimator {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {n : ℕ} (k : α → ℕ) (z : α) :
    Measurable (fun p : (Fin n → α) × (Fin n → ℝ) ↦ nnEstimator k p.1 p.2 z) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hord : Measurable (fun x : Fin n → α ↦ nnOrder x z) := measurable_nnOrder ⊤ z
  have hrepr : (fun p : (Fin n → α) × (Fin n → ℝ) ↦ nnEstimator k p.1 p.2 z) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin n),
        if nnOrder p.1 z = σ then
          (k z : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k z, p.2 (σ i)
        else 0 := by
    funext p
    rw [nnEstimator_apply, Finset.sum_eq_single (nnOrder p.1 z)]
    · simp
    · intro σ _ hne
      simp [hne.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hrepr]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (hord.comp measurable_fst) (MeasurableSet.singleton σ)
  · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (measurable_pi_apply (σ i)).comp measurable_snd

/-- Composition form of `ProbabilityTheory.measurable_nnEstimator` for measurable random arrays
`X : Ω → Fin n → α` and `Y : Ω → Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_nnEstimator_comp {Ω α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace Ω] {n : ℕ} (k : α → ℕ)
    {X : Ω → Fin n → α} {Y : Ω → Fin n → ℝ} (hX : Measurable X) (hY : Measurable Y) (z : α) :
    Measurable (fun ω ↦ nnEstimator k (X ω) (Y ω) z) :=
  (measurable_nnEstimator k z).comp (hX.prodMk hY)

/-- Permuting an independent family of random variables by any fixed permutation preserves mutual
independence (`iIndepFun`). -/
theorem iIndepFun_comp_perm {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {ε : ι → Ω → β} (h_indep : iIndepFun ε P) (σ : Equiv.Perm ι) :
    iIndepFun (fun i ω ↦ ε (σ i) ω) P :=
  h_indep.precomp σ.injective

/-- Permuting the coordinates of a finite product measure `Measure.pi (fun _ ↦ μ)` is
measure-preserving. -/
theorem measurePreserving_perm_pi {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (μ : Measure β) [SigmaFinite μ] (σ : Equiv.Perm ι) :
    MeasurePreserving (fun x : ι → β ↦ fun i ↦ x (σ i))
      (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ μ) := by
  have heq : (fun x : ι → β ↦ fun i ↦ x (σ i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ β) σ.symm) := by
    ext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [heq]
  exact measurePreserving_piCongrLeft (fun _ : ι ↦ μ) σ.symm

/-- Pushing forward a finite i.i.d. product measure `Measure.pi (fun _ ↦ μ)` by any fixed
coordinate permutation leaves the product measure unchanged. -/
theorem map_perm_pi {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (μ : Measure β) [SigmaFinite μ] (σ : Equiv.Perm ι) :
    (Measure.pi fun _ : ι ↦ μ).map (fun x i ↦ x (σ i)) = Measure.pi fun _ : ι ↦ μ :=
  (measurePreserving_perm_pi μ σ).map_eq

/-- Permuting an i.i.d. finite family by any fixed permutation preserves its joint law. -/
theorem identDistrib_perm_of_iIndepFun {Ω β ι : Type*} [Finite ι] [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {ε : ι → Ω → β} (h_indep : iIndepFun ε P)
    (h_meas : ∀ i, AEMeasurable (ε i) P) (h_ident : ∀ i j, IdentDistrib (ε i) (ε j) P P)
    (σ : Equiv.Perm ι) :
    IdentDistrib (fun ω i ↦ ε (σ i) ω) (fun ω i ↦ ε i ω) P P := by
  let _ := Fintype.ofFinite ι
  refine ⟨AEMeasurable.of_eval fun i ↦ h_meas (σ i), AEMeasurable.of_eval h_meas, ?_⟩
  rw [(h_indep.precomp σ.injective).map_fun_eq_pi_map (fun i ↦ h_meas (σ i)),
    h_indep.map_fun_eq_pi_map h_meas]
  exact congrArg Measure.pi (funext fun i ↦ (h_ident (σ i) i).map_eq)

/-- On the product space `(Fin n → α) × (Fin n → β)` equipped with `P_X ⊗ μ^⊗n`, permuting the
second coordinate by `nnOrder x z` is measure-preserving. -/
theorem measurePreserving_nnOrder_perm_prod {α β : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    (P_X : Measure (Fin n → α)) (μ : Measure β) [SigmaFinite μ] (z : α) :
    MeasurePreserving
      (fun p : (Fin n → α) × (Fin n → β) ↦ (p.1, fun i ↦ p.2 (nnOrder p.1 z i)))
      (P_X.prod (Measure.pi fun _ : Fin n ↦ μ))
      (P_X.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hord : Measurable (fun x : Fin n → α ↦ nnOrder x z) := measurable_nnOrder ⊤ z
  let Φ : (Fin n → α) × (Fin n → β) → (Fin n → α) × (Fin n → β) :=
    fun p ↦ (p.1, fun i ↦ p.2 (nnOrder p.1 z i))
  have hΦ_snd : Measurable (fun p : (Fin n → α) × (Fin n → β) ↦ fun i ↦ p.2 (nnOrder p.1 z i)) := by
    refine Measurable.of_eval fun i s hs ↦ ?_
    have hpre : (fun p : (Fin n → α) × (Fin n → β) ↦ p.2 (nnOrder p.1 z i)) ⁻¹' s =
        ⋃ σ : Equiv.Perm (Fin n),
          {p | nnOrder p.1 z = σ} ∩ {p | p.2 (σ i) ∈ s} := by
      ext p
      simp
    rw [hpre]
    refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter ?_ ?_
    · exact (hord.comp measurable_fst) (MeasurableSet.singleton σ)
    · exact ((measurable_pi_apply (σ i)).comp measurable_snd) hs
  have hΦ : Measurable Φ := measurable_fst.prodMk hΦ_snd
  refine ⟨hΦ, ?_⟩
  ext S hS
  rw [Measure.map_apply hΦ hS, Measure.prod_apply (hΦ hS), Measure.prod_apply hS]
  refine lintegral_congr fun x ↦ ?_
  have hslice : Prod.mk x ⁻¹' (Φ ⁻¹' S) =
      (fun e : Fin n → β ↦ fun i ↦ e (nnOrder x z i)) ⁻¹' (Prod.mk x ⁻¹' S) := by
    ext e
    rfl
  rw [hslice, ← Measure.map_apply (measurePreserving_perm_pi μ (nnOrder x z)).measurable
    (measurable_prodMk_left hS), map_perm_pi μ (nnOrder x z)]

/-- Joint distributional invariance under reordering i.i.d. noise `ε` by the data-dependent
permutation `nnOrder X z`, whenever `X` and `ε` are independent. -/
theorem identDistrib_nnOrder_perm_of_indepFun {Ω α β : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace β]
    {n : ℕ} {P : Measure Ω} {X : Ω → Fin n → α} {ε : Fin n → Ω → β}
    (hX : Measurable X) (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i j, IdentDistrib (ε i) (ε j) P P)
    (hXε : IndepFun X (fun ω i ↦ ε i ω) P) (z : α) :
    IdentDistrib (fun ω ↦ (X ω, fun i ↦ ε (nnOrder (X ω) z i) ω))
      (fun ω ↦ (X ω, fun i ↦ ε i ω)) P P := by
  have hP := hε_indep.isProbabilityMeasure
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hε_vec : Measurable (fun ω i ↦ ε i ω) := Measurable.of_eval hε_meas
  let Φ : (Fin n → α) × (Fin n → β) → (Fin n → α) × (Fin n → β) :=
    fun p ↦ (p.1, fun i ↦ p.2 (nnOrder p.1 z i))
  have hΦ_meas : Measurable Φ := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i s hs ↦ ?_)
    have hpre : (fun p : (Fin n → α) × (Fin n → β) ↦ p.2 (nnOrder p.1 z i)) ⁻¹' s =
        ⋃ σ : Equiv.Perm (Fin n), {p | nnOrder p.1 z = σ} ∩ {p | p.2 (σ i) ∈ s} := by
      ext p
      simp
    rw [hpre]
    exact MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter
      (((measurable_nnOrder ⊤ z).comp measurable_fst) (MeasurableSet.singleton σ))
      (((measurable_pi_apply (σ i)).comp measurable_snd) hs)
  have hcomp_meas : Measurable (fun ω ↦ (X ω, fun i ↦ ε (nnOrder (X ω) z i) ω)) :=
    hΦ_meas.comp (hX.prodMk hε_vec)
  refine ⟨hcomp_meas.aemeasurable, (hX.prodMk hε_vec).aemeasurable, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : (fun ω ↦ (X ω, fun i : Fin 0 ↦ ε (nnOrder (X ω) z i) ω)) =
        fun ω ↦ (X ω, fun i : Fin 0 ↦ ε i ω) := by
      funext ω
      ext i
      · rfl
      · exact Fin.elim0 i
    rw [hsub]
  · let i₀ : Fin n := ⟨0, hn⟩
    let μ : Measure β := P.map (ε i₀)
    have hε_law : P.map (fun ω i ↦ ε i ω) = Measure.pi fun _ : Fin n ↦ μ := by
      rw [hε_indep.map_fun_eq_pi_map (fun i ↦ (hε_meas i).aemeasurable)]
      exact congrArg Measure.pi (funext fun i ↦ (hε_ident i i₀).map_eq)
    have hprod_law : P.map (fun ω ↦ (X ω, fun i ↦ ε i ω)) =
        (P.map X).prod (Measure.pi fun _ : Fin n ↦ μ) := by
      rw [hXε.map_prod_eq_prod_map_map hX.aemeasurable hε_vec.aemeasurable, hε_law]
    have hmp := measurePreserving_nnOrder_perm_prod (P.map X) μ z
    calc P.map (fun ω ↦ (X ω, fun i ↦ ε (nnOrder (X ω) z i) ω))
        = P.map (Φ ∘ fun ω ↦ (X ω, fun i ↦ ε i ω)) := rfl
      _ = (P.map (fun ω ↦ (X ω, fun i ↦ ε i ω))).map Φ :=
          (Measure.map_map hΦ_meas (hX.prodMk hε_vec)).symm
      _ = ((P.map X).prod (Measure.pi fun _ : Fin n ↦ μ)).map Φ := by rw [hprod_law]
      _ = (P.map X).prod (Measure.pi fun _ : Fin n ↦ μ) := hmp.map_eq
      _ = P.map (fun ω ↦ (X ω, fun i ↦ ε i ω)) := hprod_law.symm

/-- The `nnOrder`-permuted noise array `(i ↦ ε (nnOrder (X ω) z i) ω)` remains mutually
independent whenever `X` and the i.i.d. array `ε` are independent. -/
theorem iIndepFun_nnOrder_perm_of_indepFun {Ω α β : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace β]
    {n : ℕ} {P : Measure Ω} {X : Ω → Fin n → α} {ε : Fin n → Ω → β}
    (hX : Measurable X) (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i j, IdentDistrib (ε i) (ε j) P P)
    (hXε : IndepFun X (fun ω i ↦ ε i ω) P) (z : α) :
    iIndepFun (fun i ω ↦ ε (nnOrder (X ω) z i) ω) P := by
  have hP := hε_indep.isProbabilityMeasure
  have hid_pair := identDistrib_nnOrder_perm_of_indepFun hX hε_meas hε_indep hε_ident hXε z
  have hid_vec : IdentDistrib (fun ω i ↦ ε (nnOrder (X ω) z i) ω) (fun ω i ↦ ε i ω) P P :=
    hid_pair.comp measurable_snd
  have hid_coord : ∀ i : Fin n,
      IdentDistrib (fun ω ↦ ε (nnOrder (X ω) z i) ω) (fun ω ↦ ε i ω) P P := fun i ↦
    hid_vec.comp (measurable_pi_apply i)
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hid_coord i).aemeasurable_fst)).mpr ?_
  rw [hid_vec.map_eq, hε_indep.map_fun_eq_pi_map (fun i ↦ (hε_meas i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i ↦ (hid_coord i).map_eq.symm)

/-- The `nnOrder`-permuted noise array remains independent of the design `X`. -/
theorem indepFun_nnOrder_perm_of_indepFun {Ω α β : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace β]
    {n : ℕ} {P : Measure Ω} {X : Ω → Fin n → α} {ε : Fin n → Ω → β}
    (hX : Measurable X) (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i j, IdentDistrib (ε i) (ε j) P P)
    (hXε : IndepFun X (fun ω i ↦ ε i ω) P) (z : α) :
    IndepFun X (fun ω i ↦ ε (nnOrder (X ω) z i) ω) P := by
  have hP := hε_indep.isProbabilityMeasure
  have hid_pair := identDistrib_nnOrder_perm_of_indepFun hX hε_meas hε_indep hε_ident hXε z
  have hid_vec : IdentDistrib (fun ω i ↦ ε (nnOrder (X ω) z i) ω) (fun ω i ↦ ε i ω) P P :=
    hid_pair.comp measurable_snd
  have hε_vec : Measurable (fun ω i ↦ ε i ω) := Measurable.of_eval hε_meas
  refine (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hid_vec.aemeasurable_fst).mpr ?_
  rw [hid_pair.map_eq, hid_vec.map_eq,
    hXε.map_prod_eq_prod_map_map hX.aemeasurable hε_vec.aemeasurable]

end MeasurabilityAndIID

/-! ### Bisector hyperplane arrangement and Biau--Devroye cell bounds -/

section BisectorCells

open HyperplaneArrangement
open scoped InnerProductSpace

/-- The finite affine bisector hyperplane arrangement in a real inner product space `E` induced by
a sample `x : Fin n → E`, consisting of the `n.choose 2` perpendicular bisectors between pairs
`(x i, x j)` with `i < j`. -/
noncomputable def bisectorArrangement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) :
    {p : Fin n × Fin n // p.1 < p.2} → (E →ₗ[ℝ] ℝ) × ℝ :=
  fun p ↦ (((2 : ℝ) • innerSL ℝ (x p.val.2 - x p.val.1)).toLinearMap,
      ‖x p.val.2‖ ^ 2 - ‖x p.val.1‖ ^ 2)

/-- Unfolding lemma for `ProbabilityTheory.bisectorArrangement`. -/
lemma bisectorArrangement_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) :
    bisectorArrangement x = fun p ↦
      (((2 : ℝ) • innerSL ℝ (x p.val.2 - x p.val.1)).toLinearMap,
          ‖x p.val.2‖ ^ 2 - ‖x p.val.1‖ ^ 2) :=
  rfl

/-- Signed inner-product formula for `bisectorArrangement`. -/
theorem eval_bisectorArrangement_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (p : {p : Fin n × Fin n // p.1 < p.2}) (z : E) :
    HyperplaneArrangement.eval (bisectorArrangement x p) z =
      2 * ⟪z, x p.val.2 - x p.val.1⟫_ℝ - (‖x p.val.2‖ ^ 2 - ‖x p.val.1‖ ^ 2) := by
  rw [bisectorArrangement_def, eval_mk, ContinuousLinearMap.coe_coe, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]

/-- Squared-distance difference identity for `bisectorArrangement`:
`eval (bisectorArrangement x p) z = ‖z - x p.1.1‖ ^ 2 - ‖z - x p.1.2‖ ^ 2`. -/
@[simp, grind =]
theorem eval_bisectorArrangement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (p : {p : Fin n × Fin n // p.1 < p.2}) (z : E) :
    HyperplaneArrangement.eval (bisectorArrangement x p) z =
      ‖z - x p.val.1‖ ^ 2 - ‖z - x p.val.2‖ ^ 2 := by
  rw [eval_bisectorArrangement_inner, inner_sub_right, norm_sub_sq_real, norm_sub_sq_real]
  ring

private lemma card_lt_pairs_eq_choose_two (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  let e : {p : Fin n × Fin n // p.1 < p.2} ≃ Σ j : Fin n, Fin (j : ℕ) :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i, hij⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i, lt_trans i.isLt j.isLt⟩, j), i.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id, Nat.choose_two_right]

private lemma natCard_lt_pairs_eq_choose_two (n : ℕ) :
    Nat.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Nat.card_eq_fintype_card, card_lt_pairs_eq_choose_two]

/-- Two query points with the same `bisectorArrangement` sign vector induce the exact same
nearest-neighbor ordering `nnOrder x`. -/
theorem nnOrder_eq_of_signVector_bisectorArrangement_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E) {z₁ z₂ : E}
    (h : HyperplaneArrangement.signVector (bisectorArrangement x) z₁ =
      HyperplaneArrangement.signVector (bisectorArrangement x) z₂) :
    nnOrder x z₁ = nnOrder x z₂ := by
  refine nnOrder_eq_of_nnKeyLt_iff fun i j ↦ ?_
  have hdist_le : ∀ (z : E) {a b : Fin n} (hab : a < b),
      (dist z (x a) ≤ dist z (x b) ↔
        SignType.sign (HyperplaneArrangement.eval (bisectorArrangement x ⟨(a, b), hab⟩) z) ≠ 1) :=
    fun z a b hab ↦ by
      rw [eval_bisectorArrangement, ne_eq, sign_eq_one_iff, not_lt, sub_nonpos,
        dist_eq_norm, dist_eq_norm, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdist_lt : ∀ (z : E) {a b : Fin n} (hab : a < b),
      (dist z (x b) < dist z (x a) ↔
        SignType.sign (HyperplaneArrangement.eval (bisectorArrangement x ⟨(a, b), hab⟩) z) = 1) :=
    fun z a b hab ↦ by
      rw [eval_bisectorArrangement, sign_eq_one_iff, sub_pos,
        dist_eq_norm, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : ∀ z : E, nnKeyLt x z i j ↔ dist z (x i) ≤ dist z (x j) := fun z ↦ by
      rw [nnKeyLt_iff]
      exact ⟨fun h' ↦ h'.elim le_of_lt (fun ⟨heq, _⟩ ↦ heq.le), fun hle ↦
        (lt_or_eq_of_le hle).elim Or.inl (fun heq ↦ Or.inr ⟨heq, hij⟩)⟩
    have hs := congrFun h ⟨(i, j), hij⟩
    simp only [signVector_apply] at hs
    rw [h1 z₁, h1 z₂, hdist_le z₁ hij, hdist_le z₂ hij, hs]
  · simp
  · have h1 : ∀ z : E, nnKeyLt x z i j ↔ dist z (x i) < dist z (x j) := fun z ↦ by
      rw [nnKeyLt_iff]
      refine ⟨fun h' ↦ h'.elim id (fun ⟨_, hij⟩ ↦ (lt_asymm hji hij).elim), Or.inl⟩
    have hs := congrFun h ⟨(j, i), hji⟩
    simp only [signVector_apply] at hs
    rw [h1 z₁, h1 z₂, hdist_lt z₁ hji, hdist_lt z₂ hji, hs]

/-- Injection bound: the number of distinct nearest-neighbor orderings realized by `x` is at most
the total number of faces of `bisectorArrangement x`. -/
theorem ncard_range_nnOrder_le_card_face {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E) :
    (Set.range (nnOrder x)).ncard ≤ Fintype.card (Face (bisectorArrangement x)) := by
  let _ : Fintype (Set.range (nnOrder x)) := Fintype.ofFinite _
  let f : Face (bisectorArrangement x) → Set.range (nnOrder x) :=
    fun F ↦ ⟨nnOrder x F.property.1.choose, F.property.1.choose, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨σ, z, rfl⟩
    refine ⟨faceAt (bisectorArrangement x) z, Subtype.ext ?_⟩
    change nnOrder x (faceAt (bisectorArrangement x) z).property.1.choose = nnOrder x z
    refine nnOrder_eq_of_signVector_bisectorArrangement_eq x ?_
    have hmem := (faceAt (bisectorArrangement x) z).property.1.choose_spec
    exact (mem_faceOfPoint_iff (bisectorArrangement x) z _).mp hmem
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective f hf

/-- **Biau--Devroye face-sum bound**: in a `d`-dimensional real inner product space, the number of
distinct nearest-neighbor orderings induced by `n` points is at most
`∑_{k = 0}^{d} 2^k \binom{\binom{n}{2}}{k}`. -/
theorem card_range_nnOrder_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (x : Fin n → E) :
    Nat.card (Set.range (nnOrder x)) ≤
      ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), 2 ^ k * (n.choose 2).choose k := by
  have hface : Nat.card (Set.range (nnOrder x)) ≤ Fintype.card (Face (bisectorArrangement x)) := by
    rw [Nat.card_coe_set_eq]
    exact ncard_range_nnOrder_le_card_face x
  have hbuck := card_face_le (bisectorArrangement x)
  simp only [Fintype.card_eq_nat_card, natCard_lt_pairs_eq_choose_two] at hbuck
  exact hface.trans (Fintype.card_eq_nat_card.trans_le hbuck)

/-- Polynomial Biau--Devroye face bound: at most `(2 * n.choose 2 + 1) ^ d` nearest-neighbor
orderings occur. -/
theorem card_range_nnOrder_le_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (x : Fin n → E) :
    Nat.card (Set.range (nnOrder x)) ≤ (2 * n.choose 2 + 1) ^ Module.finrank ℝ E := by
  have hface : Nat.card (Set.range (nnOrder x)) ≤ Fintype.card (Face (bisectorArrangement x)) := by
    rw [Nat.card_coe_set_eq]
    exact ncard_range_nnOrder_le_card_face x
  have hbuck := card_face_le_pow (bisectorArrangement x)
  simp only [Fintype.card_eq_nat_card, natCard_lt_pairs_eq_choose_two] at hbuck
  exact hface.trans (Fintype.card_eq_nat_card.trans_le hbuck)

/-- Real asymptotic-form upper bound of Biau--Devroye: whenever `1 ≤ d` and `2 * d ≤ n`, the
number of realized nearest-neighbor orderings is at most `(25 / d) ^ d * n ^ (2 * d)`. -/
theorem card_range_nnOrder_le_biauDevroye {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (x : Fin n → E)
    (hd : 1 ≤ Module.finrank ℝ E) (hn : 2 * Module.finrank ℝ E ≤ n) :
    (Nat.card (Set.range (nnOrder x)) : ℝ) ≤
      ((25 : ℝ) / (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E *
        (n : ℝ) ^ (2 * Module.finrank ℝ E) := by
  set d := Module.finrank ℝ E
  set N := n.choose 2
  have hdN : d ≤ N := by
    have hmul : 2 * d ≤ n * (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      calc 2 * d ≤ n := hn
        _ = n * 1 := (mul_one n).symm
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h1
    change d ≤ n.choose 2
    rw [Nat.choose_two_right]
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : 2 * N ≤ n ^ 2 := by
      change 2 * n.choose 2 ≤ n ^ 2
      rw [Nat.choose_two_right]
      calc 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 2
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := (sq n).symm
    have hreal : (2 : ℝ) * (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have h1 : (Nat.card (Set.range (nnOrder x)) : ℝ) ≤
      ∑ k ∈ Finset.Iic d, (2 : ℝ) ^ k * (N.choose k : ℝ) := by
    have hnat := card_range_nnOrder_le x
    have hcast : (Nat.card (Set.range (nnOrder x)) : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k * (N.choose k : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.range_succ_eq_Iic] at hcast
  have h2 : ∑ k ∈ Finset.Iic d, (2 : ℝ) ^ k * (N.choose k : ℝ) ≤
      (2 : ℝ) ^ d * ∑ k ∈ Finset.Iic d, (N.choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_Iic.mp hk)
  have h3 : (2 : ℝ) ^ d * ∑ k ∈ Finset.Iic d, (N.choose k : ℝ) ≤
      (2 : ℝ) ^ d * (Real.exp 1 * (N : ℝ) / d) ^ d :=
    mul_le_mul_of_nonneg_left (Finset.sum_Iic_choose_le hd hdN) (by positivity)
  have hexp : Real.exp 1 ≤ 25 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h4 : (2 : ℝ) ^ d * (Real.exp 1 * (N : ℝ) / d) ^ d ≤
      ((25 : ℝ) / d) ^ d * (n : ℝ) ^ (2 * d) := by
    rw [← mul_pow, show ((n : ℝ) ^ (2 * d)) = ((n : ℝ) ^ 2) ^ d by rw [← pow_mul, mul_comm],
      ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    calc 2 * (Real.exp 1 * (N : ℝ) / d)
        ≤ 2 * (25 * ((n : ℝ) ^ 2 / 2) / d) := by
          gcongr
      _ = 25 / d * (n : ℝ) ^ 2 := by ring
  exact h1.trans (h2.trans (h3.trans h4))

/-! ### Concrete non-vacuity witness -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` for `n = 2` points `x 0 = 0`, `x 1 = 1`:
`nnOrder x` takes the `2` values `1` (on `z 0 ≤ 1 / 2`, including tie-breaking at `z 0 = 1 / 2`)
and `Equiv.swap 0 1` (on `1 / 2 < z 0`), satisfying `1 ≤ d`, `2 * d ≤ n`, and the
Biau--Devroye upper bounds strictly (`2 < 3 ≤ 100`). -/
theorem exists_witness_nnOrder_euclidean_one :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let z0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let zh : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let z1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    nnOrder x z0 = 1 ∧
    nnOrder x zh = 1 ∧
    nnOrder x z1 = Equiv.swap 0 1 ∧
    Nat.card (Set.range (nnOrder x)) = 2 ∧
    1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ∧
    2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 2 ∧
    nnDist x z0 1 = 0 ∧
    nnDist x z0 2 = 1 ∧
    nnDist x zh 1 = 1 / 2 ∧
    nnEstimator (fun _ ↦ 1) x ![5, 9] z0 = 5 ∧
    nnEstimator (fun _ ↦ 1) x ![5, 9] z1 = 9 ∧
    nnEstimator (fun _ ↦ 2) x ![5, 9] z0 = 7 := by
  intro x z0 zh z1
  have hdist0 : ∀ z : EuclideanSpace ℝ (Fin 1), dist z (x 0) = |z 0| := fun z ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
    simp [x]
  have hdist1 : ∀ z : EuclideanSpace ℝ (Fin 1), dist z (x 1) = |z 0 - 1| := fun z ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
    simp [x]
  have hord_le : ∀ z : EuclideanSpace ℝ (Fin 1), z 0 ≤ 1 / 2 → nnOrder x z = 1 := fun z hz ↦ by
    rw [nnOrder_eq_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp <;> try exact (lt_irrefl _ hij).elim
    · rw [nnKeyLt_iff, hdist0, hdist1]
      have habs : |z 0| ≤ |z 0 - 1| := by
        rcases le_total (z 0) 0 with hz0 | hz0
        · rw [abs_of_nonpos hz0, abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg hz0, abs_of_nonpos (by linarith)]; linarith
      rcases lt_or_eq_of_le habs with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by decide⟩
    · exact ((by decide : ¬ ((1 : Fin 2) < 0)) hij).elim
  have hord_gt : ∀ z : EuclideanSpace ℝ (Fin 1), 1 / 2 < z 0 →
      nnOrder x z = Equiv.swap 0 1 := fun z hz ↦ by
    rw [nnOrder_eq_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp <;> try exact (lt_irrefl _ hij).elim
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, nnKeyLt_iff, hdist1, hdist0]
      have habs : |z 0 - 1| < |z 0| := by
        rcases le_total (z 0) 1 with hz1 | hz1
        · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; linarith
      exact Or.inl habs
    · exact ((by decide : ¬ ((1 : Fin 2) < 0)) hij).elim
  have hz0 : nnOrder x z0 = 1 := hord_le z0 (by simp [z0])
  have hzh : nnOrder x zh = 1 := hord_le zh (by simp [zh])
  have hz1 : nnOrder x z1 = Equiv.swap 0 1 := hord_gt z1 (by simp [z1]; norm_num)
  have hrange : Set.range (nnOrder x) = ({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 2))) := by
    ext σ
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      rcases le_or_gt (z 0) (1 / 2) with h | h
      · exact Or.inl (hord_le z h)
      · exact Or.inr (hord_gt z h)
    · rintro (rfl | rfl)
      · exact ⟨z0, hz0⟩
      · exact ⟨z1, hz1⟩
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hcard : Nat.card (Set.range (nnOrder x)) = 2 := by
    rw [hrange, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  refine ⟨hz0, hzh, hz1, hcard, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nnDist_of_pos_le le_rfl (by decide), hz0, Equiv.Perm.one_apply]
    change dist z0 (x 0) = 0
    rw [hdist0]; simp [z0]
  · rw [nnDist_of_pos_le (by decide) (by decide), hz0, Equiv.Perm.one_apply]
    change dist z0 (x 1) = 1
    rw [hdist1]; simp [z0]
  · rw [nnDist_of_pos_le le_rfl (by decide), hzh, Equiv.Perm.one_apply]
    change dist zh (x 0) = 1 / 2
    rw [hdist0]; simp [zh]
  · rw [nnEstimator_apply, hz0]
    have hf : (Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1) = ({0} : Finset (Fin 2)) := by
      decide
    rw [hf]; simp
  · rw [nnEstimator_apply, hz1]
    have hf : (Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1) = ({0} : Finset (Fin 2)) := by
      decide
    rw [hf]; simp
  · rw [nnEstimator_apply, hz0]
    have hf : (Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 2) = ({0, 1} : Finset (Fin 2)) := by
      decide
    rw [hf]; norm_num

end BisectorCells

end ProbabilityTheory
