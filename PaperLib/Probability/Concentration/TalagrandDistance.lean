module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Talagrand's Convex Distance and Primal–Dual Convex-Hull Geometry

This module defines Talagrand's coordinate disagreement vector
`ProbabilityTheory.talagrandDisagreementVec`, Talagrand's `ℝ≥0∞`-valued convex distance
`ProbabilityTheory.talagrandConvexDist`, and the `t`-enlargement
`ProbabilityTheory.talagrandEnlargement` on finite dependent product spaces `∀ i : ι, α i`,
together with the (under standard Lean axioms) primal–dual convex-hull minimax equivalence and the
geometric bound
for convex (and quasiconvex) Euclidean-Lipschitz functions on product boxes.

## Main declarations

* `ProbabilityTheory.talagrandDisagreementVec`, `ProbabilityTheory.talagrandConvexDist`,
  `ProbabilityTheory.talagrandEnlargement`: disagreement indicator, Talagrand's `ℝ≥0∞`-valued
  convex distance, and `t`-enlargement with complete definitional and `@[simp, grind =]` APIs.
* `ProbabilityTheory.talagrandConvexDist_le_sqrt_hammingDist`,
  `ProbabilityTheory.talagrandConvexDist_lt_top`,
  `ProbabilityTheory.talagrandConvexDist_le_of_mem_convexHull`,
  `ProbabilityTheory.exists_mem_convexHull_disagreementVec_norm_eq`,
  `ProbabilityTheory.talagrandConvexDist_eq_sInf_convexHull`,
  `ProbabilityTheory.le_add_mul_of_mem_talagrandEnlargement_convex`: Hamming finiteness bound,
  (under standard Lean axioms) primal–dual convex-hull equivalence, and box convex-Lipschitz
  geometric lemma.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Canonical Definitions and standard Lean axioms Basic API -/

section BasicDefinitions

variable {ι : Type*} {α : ι → Type*}

/-- Coordinate disagreement indicator between two points of a dependent product:
`1` at coordinates where `x i ≠ y i` and `0` where `x i = y i`. -/
noncomputable def talagrandDisagreementVec (x y : ∀ i, α i) : ι → ℝ :=
  Set.indicator {i | x i ≠ y i} (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `talagrandDisagreementVec`. -/
theorem talagrandDisagreementVec_def (x y : ∀ i, α i) :
    talagrandDisagreementVec x y = Set.indicator {i | x i ≠ y i} (fun _ ↦ (1 : ℝ)) := by rfl

/-- The disagreement vector of a point with itself is identically `0`. -/
@[simp, grind =] theorem talagrandDisagreementVec_self (x : ∀ i, α i) :
    talagrandDisagreementVec x x = 0 := by ext i; simp [talagrandDisagreementVec]

/-- On coordinates where `x i = y i`, `talagrandDisagreementVec x y i = 0`. -/
@[simp] theorem talagrandDisagreementVec_apply_of_eq {x y : ∀ i, α i} {i : ι} (h : x i = y i) :
    talagrandDisagreementVec x y i = 0 := by simp [talagrandDisagreementVec, h]

/-- On coordinates where `x i ≠ y i`, `talagrandDisagreementVec x y i = 1`. -/
@[simp] theorem talagrandDisagreementVec_apply_of_ne {x y : ∀ i, α i} {i : ι} (h : x i ≠ y i) :
    talagrandDisagreementVec x y i = 1 := by simp [talagrandDisagreementVec, h]

/-- Symmetry of `talagrandDisagreementVec` in its two points. -/
theorem talagrandDisagreementVec_comm (x y : ∀ i, α i) :
    talagrandDisagreementVec x y = talagrandDisagreementVec y x := by
  ext i; by_cases h : x i = y i <;> simp [h, Ne.symm]

/-- Every coordinate of `talagrandDisagreementVec x y` is nonnegative. -/
theorem talagrandDisagreementVec_nonneg (x y : ∀ i, α i) (i : ι) :
    0 ≤ talagrandDisagreementVec x y i := by by_cases h : x i = y i <;> simp [h]

/-- Every coordinate of `talagrandDisagreementVec x y` is at most `1`. -/
theorem talagrandDisagreementVec_le_one (x y : ∀ i, α i) (i : ι) :
    talagrandDisagreementVec x y i ≤ 1 := by by_cases h : x i = y i <;> simp [h]

/-- The squared Euclidean norm of `talagrandDisagreementVec x y` equals `hammingDist x y`. -/
theorem sum_talagrandDisagreementVec_sq [Fintype ι] [∀ i, DecidableEq (α i)] (x y : ∀ i, α i) :
    ∑ i, talagrandDisagreementVec x y i ^ 2 = (hammingDist x y : ℝ) := by
  rw [hammingDist, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = y i <;> simp [h]

/-- Talagrand's convex distance `d_T(x, A)` from a point `x` to a subset `A` of a finite product
space, taking values in `ℝ≥0∞`. It equals `⊤` when `A = ∅` and `0` when `x ∈ A`. -/
noncomputable def talagrandConvexDist [Fintype ι] (x : ∀ i, α i) (A : Set (∀ i, α i)) : ℝ≥0∞ :=
  ⨆ w : {w : ι → ℝ≥0 // ∑ i, w i ^ 2 ≤ 1},
    sInf ((fun y ↦ ∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (w.val j : ℝ≥0∞)) i) '' A)

/-- Definitional unfolding of `talagrandConvexDist`. -/
theorem talagrandConvexDist_def [Fintype ι] (x : ∀ i, α i) (A : Set (∀ i, α i)) :
    talagrandConvexDist x A =
      ⨆ w : {w : ι → ℝ≥0 // ∑ i, w i ^ 2 ≤ 1},
        sInf ((fun y ↦ ∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (w.val j : ℝ≥0∞)) i) '' A) := by
  rfl

/-- Lower-bound introduction lemma for `talagrandConvexDist` from a unit-`ℓ²` weight vector `w`. -/
theorem le_talagrandConvexDist [Fintype ι] {x : ∀ i, α i} {A : Set (∀ i, α i)}
    (w : ι → ℝ≥0) (hw : ∑ i, w i ^ 2 ≤ 1) {r : ℝ≥0∞}
    (hr : ∀ y ∈ A, r ≤ ∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (w j : ℝ≥0∞)) i) :
    r ≤ talagrandConvexDist x A := by
  rw [talagrandConvexDist]
  exact le_iSup_of_le ⟨w, hw⟩ (le_sInf fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hr y hy)

/-- Rewrite a weighted `ℝ≥0∞` disagreement sum as `ENNReal.ofReal` of an inner product with
`talagrandDisagreementVec`. -/
theorem weighted_disagreement_eq_ofReal [Fintype ι] (w : ι → ℝ≥0) (x y : ∀ i, α i) :
    (∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (w j : ℝ≥0∞)) i) =
      ENNReal.ofReal (∑ i, (w i : ℝ) * talagrandDisagreementVec x y i) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (talagrandDisagreementVec_nonneg x y i)]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = y i <;> simp [h]

/-- Talagrand's convex distance to the empty set is `⊤`. -/
@[simp, grind =] theorem talagrandConvexDist_empty [Fintype ι] (x : ∀ i, α i) :
    talagrandConvexDist x (∅ : Set (∀ i, α i)) = ⊤ :=
  top_unique <| le_talagrandConvexDist (fun _ ↦ 0) (by simp) (fun _ h ↦ False.elim h)

/-- Talagrand's convex distance from `x` to any set containing `x` is `0`. -/
@[simp, grind =] theorem talagrandConvexDist_of_mem [Fintype ι] {x : ∀ i, α i}
    {A : Set (∀ i, α i)} (hx : x ∈ A) : talagrandConvexDist x A = 0 :=
  le_antisymm (iSup_le fun _w ↦ sInf_le ⟨x, hx, by simp⟩) bot_le

/-- Talagrand's convex distance is antitone in the target set `A`. -/
theorem talagrandConvexDist_antitone [Fintype ι] (x : ∀ i, α i) :
    Antitone (talagrandConvexDist x) := fun _A _B hAB ↦
  iSup_mono fun _w ↦ sInf_le_sInf (Set.image_mono hAB)

/-- Talagrand's convex distance is at most the square root of the Hamming distance to `y ∈ A`. -/
theorem talagrandConvexDist_le_sqrt_hammingDist [Fintype ι] [∀ i, DecidableEq (α i)]
    {x y : ∀ i, α i} {A : Set (∀ i, α i)} (hy : y ∈ A) :
    talagrandConvexDist x A ≤ ENNReal.ofReal (Real.sqrt (hammingDist x y : ℝ)) := by
  rw [talagrandConvexDist]
  refine iSup_le fun w ↦ (sInf_le (Set.mem_image_of_mem _ hy)).trans ?_
  rw [weighted_disagreement_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw : ∑ i, (w.val i : ℝ) ^ 2 ≤ 1 := by exact_mod_cast w.property
  calc ∑ i, (w.val i : ℝ) * talagrandDisagreementVec x y i
      ≤ Real.sqrt (∑ i, (w.val i : ℝ) ^ 2) * Real.sqrt (∑ i, talagrandDisagreementVec x y i ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt 1 * Real.sqrt (hammingDist x y : ℝ) := by
        rw [sum_talagrandDisagreementVec_sq]; gcongr
    _ = Real.sqrt (hammingDist x y : ℝ) := by simp

/-- Talagrand's convex distance to a nonempty set is finite. -/
theorem talagrandConvexDist_lt_top [Fintype ι] {x : ∀ i, α i} {A : Set (∀ i, α i)}
    (hA : A.Nonempty) : talagrandConvexDist x A < ⊤ := by
  classical
  rcases hA with ⟨y, hy⟩
  exact (talagrandConvexDist_le_sqrt_hammingDist hy).trans_lt ENNReal.ofReal_lt_top

/-- Talagrand's convex distance to a nonempty set is not `⊤`. -/
theorem talagrandConvexDist_ne_top [Fintype ι] {x : ∀ i, α i} {A : Set (∀ i, α i)}
    (hA : A.Nonempty) : talagrandConvexDist x A ≠ ⊤ := (talagrandConvexDist_lt_top hA).ne

/-- The Talagrand `t`-enlargement of `A`, consisting of points at convex distance at most `t`. -/
def talagrandEnlargement [Fintype ι] (A : Set (∀ i, α i)) (t : ℝ) : Set (∀ i, α i) :=
  {x | talagrandConvexDist x A ≤ ENNReal.ofReal t}

/-- Definitional unfolding of `talagrandEnlargement`. -/
theorem talagrandEnlargement_def [Fintype ι] (A : Set (∀ i, α i)) (t : ℝ) :
    talagrandEnlargement A t = {x | talagrandConvexDist x A ≤ ENNReal.ofReal t} := by rfl

/-- Membership characterization for `talagrandEnlargement`. -/
@[simp, grind =] theorem mem_talagrandEnlargement_iff [Fintype ι] {x : ∀ i, α i}
    {A : Set (∀ i, α i)} {t : ℝ} :
    x ∈ talagrandEnlargement A t ↔ talagrandConvexDist x A ≤ ENNReal.ofReal t := by rfl

/-- Every set `A` is contained in its Talagrand `t`-enlargement. -/
theorem subset_talagrandEnlargement [Fintype ι] (A : Set (∀ i, α i)) (t : ℝ) :
    A ⊆ talagrandEnlargement A t := fun _x hx ↦ by simp [hx]

/-- The Talagrand `t`-enlargement of the empty set is empty. -/
@[simp, grind =] theorem talagrandEnlargement_empty [Fintype ι] (t : ℝ) :
    talagrandEnlargement (∅ : Set (∀ i, α i)) t = ∅ := by
  ext x; simp [not_le.mpr ENNReal.ofReal_lt_top]

/-- Monotonicity of `talagrandEnlargement` in both the set `A` and the radius `t`. -/
theorem talagrandEnlargement_mono [Fintype ι] {A B : Set (∀ i, α i)} {s t : ℝ}
    (hAB : A ⊆ B) (hst : s ≤ t) :
    talagrandEnlargement A s ⊆ talagrandEnlargement B t := fun x hx ↦
  (talagrandConvexDist_antitone x hAB).trans (hx.trans (ENNReal.ofReal_le_ofReal hst))

end BasicDefinitions

/-! ### standard Lean axioms Primal–Dual Equivalence and Convex-Lipschitz Geometry -/

section PrimalDualAndGeometry

variable {ι : Type*} {α : ι → Type*}

private lemma finite_disagreementVec_image [Finite ι] (x : ∀ i, α i) (A : Set (∀ i, α i)) :
    (talagrandDisagreementVec x '' A).Finite :=
  (Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0).subset fun _ ⟨y, _, hEq⟩ i _ ↦ by
    rw [← hEq]; by_cases h : x i = y i <;> simp [h]

private lemma nonneg_of_mem_convexHull_disagreementVec {x : ∀ i, α i} {A : Set (∀ i, α i)}
    {v : ι → ℝ} (hv : v ∈ convexHull ℝ (talagrandDisagreementVec x '' A)) (i : ι) :
    0 ≤ v i := by
  have hconv : Convex ℝ {u : ι → ℝ | ∀ j, 0 ≤ u j} := fun _ hu₁ _ hu₂ _ _ ha hb _ j ↦
    add_nonneg (mul_nonneg ha (hu₁ j)) (mul_nonneg hb (hu₂ j))
  exact convexHull_min (by rintro _ ⟨y, _, rfl⟩ j; exact talagrandDisagreementVec_nonneg x y j)
    hconv hv i

variable [Fintype ι]

/-- Any vector in the convex hull of the disagreement vectors `talagrandDisagreementVec x '' A`
upper-bounds `talagrandConvexDist x A` by its Euclidean norm. -/
theorem talagrandConvexDist_le_of_mem_convexHull {x : ∀ i, α i} {A : Set (∀ i, α i)}
    {v : ι → ℝ} (hv : v ∈ convexHull ℝ (talagrandDisagreementVec x '' A)) :
    talagrandConvexDist x A ≤ ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2)) := by
  rw [talagrandConvexDist]
  refine iSup_le fun w ↦ ?_
  set S := (fun y ↦ ∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (w.val j : ℝ≥0∞)) i) '' A
  obtain ⟨y₀, hy₀⟩ : A.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h] at hv; simp at hv
  have hS_ne_top : sInf S ≠ ⊤ := by
    have hle : sInf S ≤ ∑ i, Set.indicator {j | x j ≠ y₀ j} (fun j ↦ (w.val j : ℝ≥0∞)) i :=
      sInf_le ⟨y₀, hy₀, rfl⟩
    rw [weighted_disagreement_eq_ofReal] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  set c : ℝ := (sInf S).toReal
  have hc_eq : ENNReal.ofReal c = sInf S := ENNReal.ofReal_toReal hS_ne_top
  have hsub : talagrandDisagreementVec x '' A ⊆ {u : ι → ℝ | c ≤ ∑ i, (w.val i : ℝ) * u i} := by
    rintro _ ⟨y, hy, rfl⟩
    have hle : ENNReal.ofReal c ≤
        ENNReal.ofReal (∑ i, (w.val i : ℝ) * talagrandDisagreementVec x y i) := by
      rw [hc_eq, ← weighted_disagreement_eq_ofReal]; exact sInf_le ⟨y, hy, rfl⟩
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (talagrandDisagreementVec_nonneg x y i))).mp hle
  have hconv : Convex ℝ {u : ι → ℝ | c ≤ ∑ i, (w.val i : ℝ) * u i} := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    change c ≤ ∑ i, (w.val i : ℝ) * (a * u₁ i + b * u₂ i)
    have hlin : ∑ i, (w.val i : ℝ) * (a * u₁ i + b * u₂ i) =
        a * (∑ i, (w.val i : ℝ) * u₁ i) + b * (∑ i, (w.val i : ℝ) * u₂ i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, show c = a * c + b * c by linear_combination c * hab.symm]
    gcongr; exacts [hu₁, hu₂]
  have hw : ∑ i, (w.val i : ℝ) ^ 2 ≤ 1 := by exact_mod_cast w.property
  rw [← hc_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc c ≤ ∑ i, (w.val i : ℝ) * v i := convexHull_min hsub hconv hv
    _ ≤ Real.sqrt (∑ i, (w.val i : ℝ) ^ 2) * Real.sqrt (∑ i, v i ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt 1 * Real.sqrt (∑ i, v i ^ 2) := by gcongr
    _ = Real.sqrt (∑ i, v i ^ 2) := by simp

/-- Under standard Lean axioms, primal minimizer witness: for any nonempty set `A`, there exists a
unique vector `v`
in the convex hull of the disagreement vectors `talagrandDisagreementVec x '' A` whose Euclidean
norm equals `talagrandConvexDist x A`. -/
theorem exists_mem_convexHull_disagreementVec_norm_eq
    (x : ∀ i, α i) {A : Set (∀ i, α i)} (hA : A.Nonempty) :
    ∃! v, v ∈ convexHull ℝ (talagrandDisagreementVec x '' A) ∧
      ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2)) = talagrandConvexDist x A := by
  set K := convexHull ℝ (talagrandDisagreementVec x '' A)
  have hK_compact : IsCompact K := (finite_disagreementVec_image x A).isCompact_convexHull ℝ
  have hcont : ContinuousOn (fun v : ι → ℝ ↦ ∑ i, v i ^ 2) K := by fun_prop
  obtain ⟨v, hvK, hv_min⟩ :=
    hK_compact.exists_isMinOn ((hA.image _).mono (subset_convexHull ℝ _)) hcont
  have hv_eq : ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2)) = talagrandConvexDist x A := by
    refine le_antisymm ?_ (talagrandConvexDist_le_of_mem_convexHull hvK)
    set r : ℝ := Real.sqrt (∑ i, v i ^ 2)
    by_cases hr : r = 0
    · rw [hr, ENNReal.ofReal_zero]; exact bot_le
    have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hv_var : ∀ u ∈ K, ∑ i, v i ^ 2 ≤ ∑ i, v i * u i := by
      intro u huK
      by_contra hlt; push Not at hlt
      set c : ℝ := ∑ i, v i * (u i - v i)
      have hc_neg : c < 0 := by
        have : c = (∑ i, v i * u i) - ∑ i, v i ^ 2 := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      set d : ℝ := ∑ i, (u i - v i) ^ 2
      have hd_nonneg : 0 ≤ d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      set ε : ℝ := min 1 (-c / (d + 1))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr hc_neg) (by linarith))
      have hmin_le : ∑ i, v i ^ 2 ≤ ∑ i, ((1 - ε) * v i + ε * u i) ^ 2 :=
        hv_min (convex_convexHull ℝ _ hvK huK
          (by linarith [min_le_left 1 (-c / (d + 1))]) hε_pos.le (by ring))
      have hexp : ∑ i, ((1 - ε) * v i + ε * u i) ^ 2 = (∑ i, v i ^ 2) + 2 * ε * c + ε ^ 2 * d := by
        have h1 : ∀ i, ((1 - ε) * v i + ε * u i) ^ 2 =
            v i ^ 2 + (2 * ε * (v i * (u i - v i)) + ε ^ 2 * (u i - v i) ^ 2) := fun i ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hεd : ε * d ≤ -c := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < d + 1)).mp (min_le_right 1 (-c / (d + 1)))
        nlinarith
      have : 2 * ε * c + ε ^ 2 * d < 0 := by
        rw [show 2 * ε * c + ε ^ 2 * d = ε * (2 * c + ε * d) by ring]
        exact mul_neg_of_pos_of_neg hε_pos (by linarith)
      linarith
    let w : ι → ℝ≥0 := fun i ↦ Real.toNNReal (v i / r)
    have hw_coe : ∀ i, (w i : ℝ) = v i / r := fun i ↦
      Real.coe_toNNReal _ (div_nonneg (nonneg_of_mem_convexHull_disagreementVec hvK i) hr_pos.le)
    have hw_sq : ∑ i, w i ^ 2 ≤ 1 := by
      have hreal : ∑ i, (w i : ℝ) ^ 2 = 1 := by
        simp_rw [hw_coe, div_pow, ← Finset.sum_div]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact div_self fun h0 ↦ hr (by simp [r, h0])
      exact_mod_cast hreal.le
    refine le_talagrandConvexDist w hw_sq fun y hy ↦ ?_
    rw [weighted_disagreement_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvar := hv_var _ (subset_convexHull ℝ _ ⟨y, hy, rfl⟩)
    calc r = r ^ 2 / r := by field_simp
      _ = (∑ i, v i ^ 2) / r := by rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      _ ≤ (∑ i, v i * talagrandDisagreementVec x y i) / r := by gcongr
      _ = ∑ i, (w i : ℝ) * talagrandDisagreementVec x y i := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_coe, div_mul_eq_mul_div]
  refine ⟨v, ⟨hvK, hv_eq⟩, fun u ⟨huK, hu_eq⟩ ↦ ?_⟩
  have hsq_eq : ∑ i, u i ^ 2 = ∑ i, v i ^ 2 := by
    have hsqrt : Real.sqrt (∑ i, u i ^ 2) = Real.sqrt (∑ i, v i ^ 2) :=
      (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
        (hu_eq.trans hv_eq.symm)
    exact (Real.sqrt_inj (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsqrt
  have hmidK : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ K :=
    convex_convexHull ℝ _ huK hvK (by norm_num) (by norm_num) (by norm_num)
  have hmid_le : ∑ i, v i ^ 2 ≤ ∑ i, ((1 / 2 : ℝ) * u i + (1 / 2 : ℝ) * v i) ^ 2 := by
    have hle := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp
      (hv_eq.trans_le (talagrandConvexDist_le_of_mem_convexHull hmidK))
    exact (Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hle
  have hpara : ∑ i, ((u i - v i) / 2) ^ 2 =
      (∑ i, u i ^ 2 + ∑ i, v i ^ 2) / 2 - ∑ i, ((1 / 2 : ℝ) * u i + (1 / 2 : ℝ) * v i) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_zero : ∑ i, ((u i - v i) / 2) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  ext i
  have hi : ((u i - v i) / 2) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hdiff_zero i (Finset.mem_univ i)
  nlinarith

/-- **Primal–dual convex-hull representation of Talagrand's convex distance**: for any nonempty
subset `A` of a finite product space, `talagrandConvexDist x A` equals the infimum of the
Euclidean norm over the convex hull of the coordinate disagreement vectors
`talagrandDisagreementVec x '' A`. -/
theorem talagrandConvexDist_eq_sInf_convexHull {x : ∀ i, α i} {A : Set (∀ i, α i)}
    (hA : A.Nonempty) :
    talagrandConvexDist x A =
      sInf ((fun v : ι → ℝ ↦ ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2))) ''
        convexHull ℝ (talagrandDisagreementVec x '' A)) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; exact talagrandConvexDist_le_of_mem_convexHull hv
  · obtain ⟨v, ⟨hv, heq⟩, _⟩ := exists_mem_convexHull_disagreementVec_norm_eq x hA
    rw [← heq]; exact sInf_le ⟨v, hv, rfl⟩

/-- **Convex-Lipschitz geometric lemma**: let `B = ∏ i, [a i, b i]` be a product box with
coordinate diameters bounded by `D ≥ 0`, and let `f : (ι → ℝ) → ℝ` be Euclidean `L`-Lipschitz on
`B` (`L ≥ 0`). If the sublevel set `A = {y ∈ B | f y ≤ m}` is convex, then every `x ∈ B` in the
Talagrand `t`-enlargement of `A` (`t ≥ 0`) satisfies `f x ≤ m + L * D * t`. -/
theorem le_add_mul_of_mem_talagrandEnlargement_convex
    {a b : ι → ℝ} {D L m t : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hdiam : ∀ i, b i - a i ≤ D) {f : (ι → ℝ) → ℝ}
    (hf_lip : ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
      ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
        |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (hconv : Convex ℝ {y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) | f y ≤ m})
    {x : ι → ℝ} (hxB : x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)))
    (hxT : x ∈ talagrandEnlargement
      {y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) | f y ≤ m} t) :
    f x ≤ m + L * D * t := by
  set B := Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))
  set A := {y ∈ B | f y ≤ m}
  have hA_ne : A.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, talagrandEnlargement_empty] at hxT
    exact hxT
  obtain ⟨v, ⟨hvK, hv_eq⟩, _⟩ := exists_mem_convexHull_disagreementVec_norm_eq x hA_ne
  set S : Set (ι → ℝ) := {u : ι → ℝ | ∃ z ∈ A, ∀ i, |x i - z i| ≤ D * u i}
  have hsub : talagrandDisagreementVec x '' A ⊆ S := by
    rintro _ ⟨y, hyA, rfl⟩
    refine ⟨y, hyA, fun i ↦ ?_⟩
    by_cases hxy : x i = y i
    · simp [hxy]
    · rw [talagrandDisagreementVec_apply_of_ne hxy, mul_one, abs_le]
      have hxI := hxB i (Set.mem_univ i); have hyI := hyA.1 i (Set.mem_univ i)
      exact ⟨by linarith [hxI.1, hyI.2, hdiam i], by linarith [hxI.2, hyI.1, hdiam i]⟩
  have hS_conv : Convex ℝ S := by
    rintro u₁ ⟨z₁, hz₁, h₁⟩ u₂ ⟨z₂, hz₂, h₂⟩ p q hp hq hpq
    refine ⟨p • z₁ + q • z₂, hconv hz₁ hz₂ hp hq hpq, fun i ↦ ?_⟩
    have hsplit : x i - (p • z₁ + q • z₂) i = p * (x i - z₁ i) + q * (x i - z₂ i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination x i * hpq.symm
    calc |x i - (p • z₁ + q • z₂) i|
        ≤ |p * (x i - z₁ i)| + |q * (x i - z₂ i)| := by rw [hsplit]; exact abs_add_le _ _
      _ = p * |x i - z₁ i| + q * |x i - z₂ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      _ ≤ p * (D * u₁ i) + q * (D * u₂ i) := by gcongr; exacts [h₁ i, h₂ i]
      _ = D * (p • u₁ + q • u₂) i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨z, hzA, hz_bound⟩ := convexHull_min hsub hS_conv hvK
  have hnorm_le_t : Real.sqrt (∑ i, v i ^ 2) ≤ t :=
    (ENNReal.ofReal_le_ofReal_iff ht).mp (hv_eq.trans_le hxT)
  have hsq_le : ∑ i, (x i - z i) ^ 2 ≤ D ^ 2 * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs (x i - z i), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz_bound i) 2
  have hdist_le : Real.sqrt (∑ i, (x i - z i) ^ 2) ≤ D * Real.sqrt (∑ i, v i ^ 2) :=
    (Real.sqrt_le_sqrt hsq_le).trans_eq (by rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD])
  have hlip : f x - f z ≤ L * (D * t) := calc
    f x - f z ≤ |f x - f z| := le_abs_self _
    _ ≤ L * Real.sqrt (∑ i, (x i - z i) ^ 2) := hf_lip x hxB z hzA.1
    _ ≤ L * (D * Real.sqrt (∑ i, v i ^ 2)) := mul_le_mul_of_nonneg_left hdist_le hL
    _ ≤ L * (D * t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le_t hD) hL
  linarith [hzA.2]

end PrimalDualAndGeometry

end ProbabilityTheory
