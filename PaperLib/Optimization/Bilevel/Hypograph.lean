module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Combination

/-!
# Binary-Domain Hypographs, Convex Hulls, and Valid Cut Inequalities

Hypographs, graphs, and valid linear cut inequalities for extended-real-valued functions over
binary domains in $\mathbb{R}^\iota$: downward closure, monotonicity under domain and function
upper approximations, extreme-face slicing and binary-vector recovery for convex hulls,
real-valued graph-to-hypograph representation, linear hypograph cut validity and multiplier
nonnegativity, and finite slice attainment.

## Main declarations

- **Hypograph, graph, and cut predicates**: `Optimization.Bilevel.binaryHypograph`,
  `Optimization.Bilevel.binaryGraph`, `Optimization.Bilevel.IsHypographCut`,
  `Optimization.Bilevel.binaryGraph_subset_binaryHypograph`,
  `Optimization.Bilevel.binaryHypograph_mono`,
  `Optimization.Bilevel.convexHull_binaryHypograph_mono`,
  `Optimization.Bilevel.mem_binaryHypograph_of_le`,
  `Optimization.Bilevel.mem_convexHull_binaryHypograph_of_le`.
- **Extreme-face slicing and binary recovery**:
  `Optimization.Bilevel.mem_convexHull_binaryHypograph_slice_of_isBinary`,
  `Optimization.Bilevel.convexHull_binaryHypograph_inter_isBinaryVec`,
  `Optimization.Bilevel.mem_convexHull_binaryHypograph_of_isBinaryVec_iff`,
  `Optimization.Bilevel.convexHull_binaryHypograph_eq_graph_sub_nonneg`.
- **Valid hypograph cuts and finite slice attainment**:
  `Optimization.Bilevel.isHypographCut_convexHull_iff`,
  `Optimization.Bilevel.isHypographCut_gamma_nonneg`,
  `Optimization.Bilevel.isHypographCut_binaryHypograph_iff_binaryGraph`,
  `Optimization.Bilevel.finite_isBinaryVec`,
  `Optimization.Bilevel.exists_binary_slice_maximizer`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.Bilevel.exists_binaryHypograph_ssubset_convexHull_fin2`,
  `Optimization.Bilevel.exists_isHypographCut_and_not_fin2`,
  `Optimization.Bilevel.exists_integer_domain_hypograph_counterexample_fin1`.
-/

@[expose] public section

open Matrix

namespace Optimization.Bilevel

/-! ### Hypograph, graph, monotonicity, and downward closure -/

section HypographBasics

variable {ι : Type*}

/-- The hypograph of an extended-real-valued function `φ` restricted to a domain `D ⊆ ℝ^ι`. -/
def binaryHypograph (D : Set (ι → ℝ)) (φ : (ι → ℝ) → EReal) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ D ∧ (p.2 : EReal) ≤ φ p.1}

lemma binaryHypograph_def (D : Set (ι → ℝ)) (φ : (ι → ℝ) → EReal) :
    binaryHypograph D φ = {p | p.1 ∈ D ∧ (p.2 : EReal) ≤ φ p.1} := rfl

@[simp, grind =]
lemma mem_binaryHypograph_iff {D : Set (ι → ℝ)} {φ : (ι → ℝ) → EReal} {p : (ι → ℝ) × ℝ} :
    p ∈ binaryHypograph D φ ↔ p.1 ∈ D ∧ (p.2 : EReal) ≤ φ p.1 := Iff.rfl

/-- The finite-valued graph of an extended-real-valued function `φ` on a domain `D ⊆ ℝ^ι`. -/
def binaryGraph (D : Set (ι → ℝ)) (φ : (ι → ℝ) → EReal) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ D ∧ (p.2 : EReal) = φ p.1}

lemma binaryGraph_def (D : Set (ι → ℝ)) (φ : (ι → ℝ) → EReal) :
    binaryGraph D φ = {p | p.1 ∈ D ∧ (p.2 : EReal) = φ p.1} := rfl

@[simp, grind =]
lemma mem_binaryGraph_iff {D : Set (ι → ℝ)} {φ : (ι → ℝ) → EReal} {p : (ι → ℝ) × ℝ} :
    p ∈ binaryGraph D φ ↔ p.1 ∈ D ∧ (p.2 : EReal) = φ p.1 := Iff.rfl

/-- The graph of `φ` on `D` is contained in its hypograph on `D`. -/
theorem binaryGraph_subset_binaryHypograph (D : Set (ι → ℝ)) (φ : (ι → ℝ) → EReal) :
    binaryGraph D φ ⊆ binaryHypograph D φ :=
  fun _ ⟨hD, heq⟩ ↦ ⟨hD, heq.le⟩

/-- Monotonicity of `binaryHypograph` under enlarging the domain and pointwise upper
approximations of `φ`. -/
theorem binaryHypograph_mono {D D' : Set (ι → ℝ)} {φ φ' : (ι → ℝ) → EReal}
    (hD : D ⊆ D') (hφ : ∀ x ∈ D, φ x ≤ φ' x) :
    binaryHypograph D φ ⊆ binaryHypograph D' φ' :=
  fun _ ⟨hx, hle⟩ ↦ ⟨hD hx, hle.trans (hφ _ hx)⟩

/-- Monotonicity of the convex hull of `binaryHypograph` under domain enlargement and pointwise
upper approximations of `φ`. -/
theorem convexHull_binaryHypograph_mono {D D' : Set (ι → ℝ)} {φ φ' : (ι → ℝ) → EReal}
    (hD : D ⊆ D') (hφ : ∀ x ∈ D, φ x ≤ φ' x) :
    convexHull ℝ (binaryHypograph D φ) ⊆ convexHull ℝ (binaryHypograph D' φ') :=
  convexHull_mono (binaryHypograph_mono hD hφ)

/-- A hypograph is downward closed in its scalar coordinate. -/
theorem mem_binaryHypograph_of_le {D : Set (ι → ℝ)} {φ : (ι → ℝ) → EReal}
    {x : ι → ℝ} {z z' : ℝ} (hp : (x, z) ∈ binaryHypograph D φ) (hz : z' ≤ z) :
    (x, z') ∈ binaryHypograph D φ :=
  ⟨hp.1, (EReal.coe_le_coe_iff.mpr hz).trans hp.2⟩

/-- The convex hull of a hypograph is downward closed in its scalar coordinate. -/
theorem mem_convexHull_binaryHypograph_of_le {D : Set (ι → ℝ)} {φ : (ι → ℝ) → EReal}
    {x : ι → ℝ} {z z' : ℝ} (hp : (x, z) ∈ convexHull ℝ (binaryHypograph D φ)) (hz : z' ≤ z) :
    (x, z') ∈ convexHull ℝ (binaryHypograph D φ) := by
  let δ : ℝ := z - z'
  have hδ : 0 ≤ δ := sub_nonneg.mpr hz
  let T : Set ((ι → ℝ) × ℝ) := {p | (p.1, p.2 - δ) ∈ convexHull ℝ (binaryHypograph D φ)}
  have hsub : binaryHypograph D φ ⊆ T := fun p hp' ↦
    subset_convexHull ℝ _ (mem_binaryHypograph_of_le hp' (by linarith))
  have hconv : Convex ℝ T := by
    intro p hpT q hqT a b ha hb hab
    have hcomb := convex_convexHull ℝ (binaryHypograph D φ) hpT hqT ha hb hab
    have heq : ((a • p + b • q).1, (a • p + b • q).2 - δ) =
        a • (p.1, p.2 - δ) + b • (q.1, q.2 - δ) := by
      ext i
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc
          a * p.2 + b * q.2 - δ = a * p.2 + b * q.2 - (a + b) * δ := by rw [hab, one_mul]
          _ = a * (p.2 - δ) + b * (q.2 - δ) := by ring
    simpa only [T, Set.mem_ofPred_eq, heq] using hcomb
  have hmem : (x, z) ∈ T := convexHull_min hsub hconv hp
  simpa [T, δ] using hmem

end HypographBasics

/-! ### Extreme-face slicing, binary intersection, and graph representation -/

section BinaryRecovery

variable {ι : Type*}

private lemma coord_eq_of_sum_smul_eq_isBinary {κ : Type*} [Fintype κ]
    {w : κ → ℝ} {q : κ → (ι → ℝ) × ℝ} {p : (ι → ℝ) × ℝ} {j : ι} {θ : ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hp : ∑ k, w k • q k = p)
    (hq : ∀ k, IsBinary ((q k).1 j)) (hθ : IsBinary θ) (hpj : p.1 j = θ)
    {k : κ} (hwk : w k ≠ 0) : (q k).1 j = θ := by
  have hcoord : ∑ i, w i * (q i).1 j = θ := by
    rw [← hpj, ← hp, Prod.fst_sum, Finset.sum_apply]
    simp [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  rcases hθ with rfl | rfl
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hw0 i) (hq i).nonneg)).mp hcoord k (Finset.mem_univ k)
    exact (mul_eq_zero.mp hterm).resolve_left hwk
  · have hzero : ∑ i, w i * (1 - (q i).1 j) = 0 := by
      calc
        ∑ i, w i * (1 - (q i).1 j) = ∑ i, (w i - w i * (q i).1 j) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i, w i) - ∑ i, w i * (q i).1 j := Finset.sum_sub_distrib _ _
        _ = 0 := by rw [hw1, hcoord, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hw0 i) (sub_nonneg.mpr (hq i).le_one))).mp hzero k (Finset.mem_univ k)
    have hsub : 1 - (q k).1 j = 0 := (mul_eq_zero.mp hterm).resolve_left hwk
    linarith

/-- Fixing a single coordinate of a point in the convex hull of a binary-domain hypograph to a
binary value `θ ∈ {0, 1}` restricts the point to the convex hull of the corresponding slice. -/
theorem mem_convexHull_binaryHypograph_slice_of_isBinary {D : Set (ι → ℝ)}
    {φ : (ι → ℝ) → EReal} (hD : ∀ x ∈ D, IsBinaryVec x) {p : (ι → ℝ) × ℝ}
    (hp : p ∈ convexHull ℝ (binaryHypograph D φ)) {j : ι} {θ : ℝ}
    (hθ : IsBinary θ) (hpj : p.1 j = θ) :
    p ∈ convexHull ℝ {q ∈ binaryHypograph D φ | q.1 j = θ} := by
  classical
  obtain ⟨κ, _, w, q, hw0, hw1, hq, hp_eq⟩ := mem_convexHull_iff_exists_fintype.mp hp
  let t : Finset κ := Finset.univ.filter (fun k ↦ w k ≠ 0)
  have hsum_w : ∑ k ∈ t, w k = 1 := by
    rw [← hw1]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      exact hk
  have hsum_q : ∑ k ∈ t, w k • q k = p := by
    rw [← hp_eq]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      simp [hk]
  rw [← hsum_q, ← Finset.centerMass_eq_of_sum_1 _ _ hsum_w]
  refine t.centerMass_mem_convexHull (fun k _ ↦ hw0 k) (by linarith) fun k hk ↦ ?_
  have hwk : w k ≠ 0 := (Finset.mem_filter.mp hk).2
  exact ⟨hq k, coord_eq_of_sum_smul_eq_isBinary hw0 hw1 hp_eq
    (fun i ↦ hD _ (hq i).1 j) hθ hpj hwk⟩

/-- A point with binary vector coordinate belongs to the convex hull of a binary-domain hypograph
if and only if it belongs to the hypograph itself. -/
theorem mem_convexHull_binaryHypograph_of_isBinaryVec_iff {D : Set (ι → ℝ)}
    {φ : (ι → ℝ) → EReal} (hD : ∀ x ∈ D, IsBinaryVec x) {p : (ι → ℝ) × ℝ}
    (hp : IsBinaryVec p.1) :
    p ∈ convexHull ℝ (binaryHypograph D φ) ↔ p ∈ binaryHypograph D φ := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ subset_convexHull ℝ _ hmem⟩
  obtain ⟨κ, _, w, q, hw0, hw1, hq, hp_eq⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  have hq_fst : ∀ k, w k ≠ 0 → (q k).1 = p.1 := fun k hwk ↦
    funext fun j ↦ coord_eq_of_sum_smul_eq_isBinary hw0 hw1 hp_eq
      (fun i ↦ hD _ (hq i).1 j) (hp j) rfl hwk
  have hex : ∃ k₀ : κ, w k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hw1
  obtain ⟨k₀, hk₀⟩ := hex
  have hpD : p.1 ∈ D := by
    rw [← hq_fst k₀ hk₀]
    exact (hq k₀).1
  refine ⟨hpD, ?_⟩
  cases hφ : φ p.1 using EReal.rec with
  | bot =>
    have hle := (hq k₀).2
    rw [hq_fst k₀ hk₀, hφ] at hle
    exact (not_le_of_gt (EReal.bot_lt_coe (q k₀).2) hle).elim
  | top => exact le_top
  | coe c =>
    have hterm : ∀ k, w k * (q k).2 ≤ w k * c := fun k ↦ by
      by_cases hwk : w k = 0
      · simp [hwk]
      · have hle := (hq k).2
        rw [hq_fst k hwk, hφ, EReal.coe_le_coe_iff] at hle
        exact mul_le_mul_of_nonneg_left hle (hw0 k)
    have hp2 : p.2 ≤ c := by
      calc
        p.2 = (∑ k, w k • q k).2 := by rw [hp_eq]
        _ = ∑ k, w k * (q k).2 := by simp [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
        _ ≤ ∑ k, w k * c := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k, w k) * c := (Finset.sum_mul ..).symm
        _ = c := by rw [hw1, one_mul]
    exact EReal.coe_le_coe_iff.mpr hp2

/-- Intersecting the convex hull of a binary-domain hypograph with the binary-vector cylinder
recovers the original hypograph exactly. -/
theorem convexHull_binaryHypograph_inter_isBinaryVec {D : Set (ι → ℝ)}
    {φ : (ι → ℝ) → EReal} (hD : ∀ x ∈ D, IsBinaryVec x) :
    convexHull ℝ (binaryHypograph D φ) ∩ {p | IsBinaryVec p.1} = binaryHypograph D φ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hmem, hbin⟩ ↦ (mem_convexHull_binaryHypograph_of_isBinaryVec_iff hD hbin).mp hmem,
    fun hmem ↦ ⟨subset_convexHull ℝ _ hmem, hD p.1 hmem.1⟩⟩

/-- For a real-valued function `f`, the convex hull of its hypograph on `D` is the downward
closure of the convex hull of its graph on `D`. -/
theorem convexHull_binaryHypograph_eq_graph_sub_nonneg {D : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} {z : ℝ} :
    (x, z) ∈ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) ↔
      ∃ z₀ : ℝ, (x, z₀) ∈ convexHull ℝ (binaryGraph D (fun u ↦ (f u : EReal))) ∧ z ≤ z₀ := by
  constructor
  · intro hmem
    obtain ⟨κ, _, w, q, hw0, hw1, hq, hp_eq⟩ := mem_convexHull_iff_exists_fintype.mp hmem
    refine ⟨∑ k, w k * f (q k).1, ?_, ?_⟩
    · refine mem_convexHull_of_exists_fintype w (fun k ↦ ((q k).1, f (q k).1)) hw0 hw1
        (fun k ↦ ⟨(hq k).1, rfl⟩) ?_
      apply Prod.ext
      · calc
          (∑ k, w k • ((q k).1, f (q k).1)).1 = ∑ k, w k • (q k).1 := by
            simp [Prod.fst_sum]
          _ = (∑ k, w k • q k).1 := by simp [Prod.fst_sum]
          _ = x := congrArg Prod.fst hp_eq
      · simp [Prod.snd_sum, smul_eq_mul]
    · calc
        z = (∑ k, w k • q k).2 := (congrArg Prod.snd hp_eq).symm
        _ = ∑ k, w k * (q k).2 := by simp [Prod.snd_sum, smul_eq_mul]
        _ ≤ ∑ k, w k * f (q k).1 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp (hq k).2) (hw0 k)
  · rintro ⟨z₀, hz₀, hle⟩
    have hmem : (x, z₀) ∈ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) :=
      convexHull_mono (binaryGraph_subset_binaryHypograph D _) hz₀
    exact mem_convexHull_binaryHypograph_of_le hmem hle

end BinaryRecovery

/-! ### Valid hypograph cuts and finite slice attainment -/

section CutsAndAttainment

variable {ι : Type*}

/-- A linear inequality `α ⬝ᵥ x + γ * z ≤ β` valid on a subset `S ⊆ ℝ^ι × ℝ`. -/
def IsHypographCut [Fintype ι] (S : Set ((ι → ℝ) × ℝ)) (α : ι → ℝ) (γ β : ℝ) : Prop :=
  ∀ p ∈ S, α ⬝ᵥ p.1 + γ * p.2 ≤ β

lemma isHypographCut_def [Fintype ι] (S : Set ((ι → ℝ) × ℝ)) (α : ι → ℝ) (γ β : ℝ) :
    IsHypographCut S α γ β = (∀ p ∈ S, α ⬝ᵥ p.1 + γ * p.2 ≤ β) := rfl

@[simp, grind =]
lemma isHypographCut_iff [Fintype ι] {S : Set ((ι → ℝ) × ℝ)} {α : ι → ℝ} {γ β : ℝ} :
    IsHypographCut S α γ β ↔ ∀ p ∈ S, α ⬝ᵥ p.1 + γ * p.2 ≤ β := Iff.rfl

/-- Validity of a linear hypograph cut is invariant under taking the convex hull. -/
theorem isHypographCut_convexHull_iff [Fintype ι] {S : Set ((ι → ℝ) × ℝ)}
    {α : ι → ℝ} {γ β : ℝ} :
    IsHypographCut (convexHull ℝ S) α γ β ↔ IsHypographCut S α γ β := by
  refine ⟨fun h p hp ↦ h p (subset_convexHull ℝ S hp), fun h ↦ ?_⟩
  have hconv : Convex ℝ {p : (ι → ℝ) × ℝ | α ⬝ᵥ p.1 + γ * p.2 ≤ β} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hp hq ⊢
    calc
      a * (α ⬝ᵥ p.1) + b * (α ⬝ᵥ q.1) + γ * (a * p.2 + b * q.2)
          = a * (α ⬝ᵥ p.1 + γ * p.2) + b * (α ⬝ᵥ q.1 + γ * q.2) := by ring
      _ ≤ a * β + b * β := add_le_add (mul_le_mul_of_nonneg_left hp ha)
          (mul_le_mul_of_nonneg_left hq hb)
      _ = β := by rw [← add_mul, hab, one_mul]
  exact convexHull_min h hconv

/-- Every valid linear cut for the convex hull of a nonempty hypograph has a nonnegative scalar
multiplier `γ ≥ 0`. -/
theorem isHypographCut_gamma_nonneg [Fintype ι] {D : Set (ι → ℝ)} {φ : (ι → ℝ) → EReal}
    {α : ι → ℝ} {γ β : ℝ} (hne : (binaryHypograph D φ).Nonempty)
    (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D φ)) α γ β) : 0 ≤ γ := by
  have hcut' : IsHypographCut (binaryHypograph D φ) α γ β :=
    isHypographCut_convexHull_iff.mp hcut
  obtain ⟨⟨x₀, z₀⟩, hp₀⟩ := hne
  by_contra hlt
  push Not at hlt
  have hneg : 0 < -γ := neg_pos.mpr hlt
  let t : ℝ := max 0 ((β - α ⬝ᵥ x₀ - γ * z₀ + 1) / (-γ))
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : (β - α ⬝ᵥ x₀ - γ * z₀ + 1) / (-γ) ≤ t := le_max_right _ _
  have hmem : (x₀, z₀ - t) ∈ binaryHypograph D φ := mem_binaryHypograph_of_le hp₀ (by linarith)
  have hineq := hcut' (x₀, z₀ - t) hmem
  have hmul : β - α ⬝ᵥ x₀ - γ * z₀ + 1 ≤ (-γ) * t := by
    have := mul_le_mul_of_nonneg_left ht1 hneg.le
    rwa [mul_div_cancel₀ _ hneg.ne'] at this
  linarith

/-- For a real-valued function `f` and nonnegative scalar multiplier `0 ≤ γ`, a linear cut is
valid on the hypograph if and only if it is valid on the graph. -/
theorem isHypographCut_binaryHypograph_iff_binaryGraph [Fintype ι] {D : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} {α : ι → ℝ} {γ β : ℝ} (hγ : 0 ≤ γ) :
    IsHypographCut (binaryHypograph D (fun u ↦ (f u : EReal))) α γ β ↔
      IsHypographCut (binaryGraph D (fun u ↦ (f u : EReal))) α γ β := by
  refine ⟨fun h p hp ↦ h p (binaryGraph_subset_binaryHypograph D _ hp), fun h p hp ↦ ?_⟩
  have hgraph : α ⬝ᵥ p.1 + γ * f p.1 ≤ β := h (p.1, f p.1) ⟨hp.1, rfl⟩
  have hle : p.2 ≤ f p.1 := EReal.coe_le_coe_iff.mp hp.2
  linarith [mul_le_mul_of_nonneg_left hle hγ]

/-- The set of all binary vectors in `ℝ^ι` is finite whenever `ι` is finite. -/
theorem finite_isBinaryVec [Finite ι] : {x : ι → ℝ | IsBinaryVec x}.Finite := by
  classical
  refine (Set.finite_range (fun (b : ι → Bool) (i : ι) ↦ if b i then (1 : ℝ) else 0)).subset ?_
  intro x hx
  refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
  by_cases h1 : x i = 1
  · simp [h1]
  · simp [(isBinaryVec_iff.mp hx i).eq_zero_of_ne_one h1]

/-- On a nonempty binary coordinate slice `x j = θ` (`θ ∈ {0, 1}`), every linear objective
`α ⬝ᵥ x + γ * z` with `0 ≤ γ` attains its maximum over the convex hull of the binary-domain
hypograph at a graph point `(x*, f x*)` with `x* ∈ D` and `x* j = θ`. -/
theorem exists_binary_slice_maximizer [Fintype ι] {D : Set (ι → ℝ)}
    (hD : ∀ x ∈ D, IsBinaryVec x) (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {j : ι} {θ : ℝ} (hθ : IsBinary θ) (hne : ({x ∈ D | x j = θ}).Nonempty) :
    ∃ x ∈ D, x j = θ ∧
      ∀ p ∈ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))),
        p.1 j = θ → α ⬝ᵥ p.1 + γ * p.2 ≤ α ⬝ᵥ x + γ * f x := by
  let S : Set (ι → ℝ) := {x ∈ D | x j = θ}
  have hSfin : S.Finite := (finite_isBinaryVec (ι := ι)).subset fun x hx ↦ hD x hx.1
  have hSne : hSfin.toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, hSfin.mem_toFinset.mpr hx₀⟩
  obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image hSfin.toFinset (fun u ↦ α ⬝ᵥ u + γ * f u) hSne
  have hxmem : x ∈ D ∧ x j = θ := hSfin.mem_toFinset.mp hxS
  refine ⟨x, hxmem.1, hxmem.2, fun p hp hpj ↦ ?_⟩
  have hslice_cut : IsHypographCut
      {q ∈ binaryHypograph D (fun u ↦ (f u : EReal)) | q.1 j = θ}
      α γ (α ⬝ᵥ x + γ * f x) := by
    rintro q ⟨⟨hqD, hqz⟩, hqj⟩
    have hqle : q.2 ≤ f q.1 := EReal.coe_le_coe_iff.mp hqz
    have hqmax : α ⬝ᵥ q.1 + γ * f q.1 ≤ α ⬝ᵥ x + γ * f x :=
      hmax q.1 (hSfin.mem_toFinset.mpr ⟨hqD, hqj⟩)
    linarith [mul_le_mul_of_nonneg_left hqle hγ]
  have hpslice : p ∈ convexHull ℝ {q ∈ binaryHypograph D (fun u ↦ (f u : EReal)) | q.1 j = θ} :=
    mem_convexHull_binaryHypograph_slice_of_isBinary hD hp hθ hpj
  exact isHypographCut_convexHull_iff.mpr hslice_cut p hpslice

end CutsAndAttainment

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 2 → ℝ`: the convex hull of a binary-domain hypograph
strictly contains the hypograph (witnessed by a fractional midpoint), while intersecting with the
binary-vector cylinder recovers the hypograph exactly. -/
theorem exists_binaryHypograph_ssubset_convexHull_fin2 :
    ∃ (D : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → EReal),
      (∀ x ∈ D, IsBinaryVec x) ∧
      binaryHypograph D φ ⊂ convexHull ℝ (binaryHypograph D φ) ∧
      convexHull ℝ (binaryHypograph D φ) ∩ {p | IsBinaryVec p.1} = binaryHypograph D φ := by
  let D : Set (Fin 2 → ℝ) := {![0, 0], ![1, 1]}
  let φ : (Fin 2 → ℝ) → EReal := fun x ↦ ((x 0 + x 1 : ℝ) : EReal)
  have hD : ∀ x ∈ D, IsBinaryVec x := by
    rintro x (rfl | rfl) i <;> fin_cases i <;> simp
  refine ⟨D, φ, hD, ?_, convexHull_binaryHypograph_inter_isBinaryVec hD⟩
  refine Set.ssubset_iff_exists.mpr ⟨subset_convexHull ℝ _, (![1 / 2, 1 / 2], 1), ?_, ?_⟩
  · have hp0 : ((![0, 0] : Fin 2 → ℝ), (0 : ℝ)) ∈ convexHull ℝ (binaryHypograph D φ) :=
      subset_convexHull ℝ _ ⟨Or.inl rfl, by simp [φ]⟩
    have hp1 : ((![1, 1] : Fin 2 → ℝ), (2 : ℝ)) ∈ convexHull ℝ (binaryHypograph D φ) :=
      subset_convexHull ℝ _ ⟨Or.inr rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    have hcomb := convex_convexHull ℝ (binaryHypograph D φ) hp0 hp1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (1 / 2 : ℝ) • ((![0, 0] : Fin 2 → ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ) • ((![1, 1] : Fin 2 → ℝ), (2 : ℝ)) =
        ((![1 / 2, 1 / 2] : Fin 2 → ℝ), (1 : ℝ)) := by
      ext i
      · fin_cases i <;> norm_num
      · norm_num
    rwa [heq] at hcomb
  · intro hmem
    rcases hmem.1 with h0 | h1
    · have := congrFun h0 0; norm_num at this
    · have := congrFun h1 0; norm_num at this

/-- Positive and negative `[Nontrivial]` witnesses for `IsHypographCut` on `Fin 2 → ℝ`. -/
theorem exists_isHypographCut_and_not_fin2 :
    ∃ (S : Set ((Fin 2 → ℝ) × ℝ)) (α₁ α₂ : Fin 2 → ℝ) (γ₁ γ₂ β₁ β₂ : ℝ),
      IsHypographCut S α₁ γ₁ β₁ ∧ ¬ IsHypographCut S α₂ γ₂ β₂ := by
  let D : Set (Fin 2 → ℝ) := {![0, 0], ![1, 1]}
  let φ : (Fin 2 → ℝ) → EReal := fun x ↦ ((x 0 + x 1 : ℝ) : EReal)
  refine ⟨binaryHypograph D φ, ![-1, -1], ![0, 0], 1, 1, 0, 0, ?_, ?_⟩
  · rintro ⟨x, z⟩ ⟨hxD, hz⟩
    have hle : z ≤ x 0 + x 1 := EReal.coe_le_coe_iff.mp hz
    rcases hxD with rfl | rfl <;>
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hle ⊢ <;>
      linarith
  · intro hcut
    have h1 := hcut ((![1, 1] : Fin 2 → ℝ), (2 : ℝ))
      ⟨Or.inr rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith

/-- Sharpness counterexample on `Fin 1 → ℝ`: binary-domain recovery fails when `D` is relaxed to
an integer domain `{0, 1, 2, 3}` with values `[1, 1, 0, 3]`, since `(![2], 2)` lies in the convex
hull of the hypograph but not in the hypograph itself. -/
theorem exists_integer_domain_hypograph_counterexample_fin1 :
    ∃ (D : Set (Fin 1 → ℝ)) (φ : (Fin 1 → ℝ) → EReal),
      (∀ x ∈ D, ∃ k : ℤ, x 0 = k) ∧
      (![2], (2 : ℝ)) ∈ convexHull ℝ (binaryHypograph D φ) ∧
      (![2], (2 : ℝ)) ∉ binaryHypograph D φ := by
  let D : Set (Fin 1 → ℝ) := {![0], ![1], ![2], ![3]}
  let φ : (Fin 1 → ℝ) → EReal := fun x ↦
    if x 0 = 0 then (1 : ℝ)
    else if x 0 = 1 then (1 : ℝ)
    else if x 0 = 2 then (0 : ℝ)
    else (3 : ℝ)
  refine ⟨D, φ, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩
  · have hp1 : ((![1] : Fin 1 → ℝ), (1 : ℝ)) ∈ convexHull ℝ (binaryHypograph D φ) :=
      subset_convexHull ℝ _ ⟨Or.inr (Or.inl rfl), by norm_num [φ]⟩
    have hp3 : ((![3] : Fin 1 → ℝ), (3 : ℝ)) ∈ convexHull ℝ (binaryHypograph D φ) :=
      subset_convexHull ℝ _ ⟨Or.inr (Or.inr (Or.inr rfl)), by norm_num [φ]⟩
    have hcomb := convex_convexHull ℝ (binaryHypograph D φ) hp1 hp3
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (1 / 2 : ℝ) • ((![1] : Fin 1 → ℝ), (1 : ℝ)) +
        (1 / 2 : ℝ) • ((![3] : Fin 1 → ℝ), (3 : ℝ)) =
        ((![2] : Fin 1 → ℝ), (2 : ℝ)) := by
      ext i
      · fin_cases i; norm_num
      · norm_num
    rwa [heq] at hcomb
  · intro hmem
    have hle := hmem.2
    simp only [φ, Matrix.cons_val_zero] at hle
    norm_num at hle

end Witnesses

end Optimization.Bilevel
