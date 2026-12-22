/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Closeds
public import PaperLib.Topology.Connected.Continuum

import Mathlib.Analysis.Normed.Group.InfiniteSum
import PaperLib.Topology.Hyperspace.ConnectedLimits
import PaperLib.Topology.Hyperspace.Vietoris

/-!
# Hyperspace of Subcontinua, Whitney Maps, Order Arcs, and Clopen Component Approximation

This module develops four interconnected constructions on hyperspaces of compact spaces and
compact metric spaces:

1. **Hyperspace of subcontinua (`TopologicalSpace.Subcontinua X`)**: the hyperspace of nonempty
   compact connected subsets of a topological space `X`, equipped with its `SetLike`, `PartialOrder`
   (by subset inclusion), induced Vietoris `TopologicalSpace`, induced Hausdorff `MetricSpace` (when
   `X` is a metric space), singleton embedding `Subcontinua.singleton`, and compactness
   `Subcontinua.instCompactSpace` over compact Hausdorff spaces via
   `NonemptyCompacts.isClosed_setOf_isConnected`.
2. **Whitney maps (`TopologicalSpace.IsWhitneyMap`, `NonemptyCompacts.exists_whitneyMap`)**:
   explicit construction of a `4`-Lipschitz continuous Whitney map `μ : NonemptyCompacts X → ℝ` on
   any compact metric space `X` satisfying `μ {x} = 0`, `0 ≤ μ A`, and strict monotonicity
   `A < B → μ A < μ B`, together with its restriction to `Subcontinua X`.
3. **Boundary bumping and the Order Arc Theorem (`Subcontinua.exists_strict_between`,
   `Subcontinua.exists_orderArc`, `IsContinuum.exists_orderArc`)**:
   for any compact metric space `X`, strict inclusion `K₁ < K₂` in `Subcontinua X` admits a strictly
   intermediate subcontinuum `M` (`K₁ < M < K₂`) by compact-Hausdorff Šura-Bura clopen separation;
   combining this with Zorn's lemma, closedness of maximal chains in `Subcontinua X`, and a Whitney
   map yields a continuous inclusion-monotone order arc `κ : unitInterval → Subcontinua X` from
   `Subcontinua.singleton a` to `A` for every `A : Subcontinua X` and `a ∈ A`.
4. **Countable decreasing clopen approximation of connected components
   (`TopologicalSpace.exists_antitone_isClopen_iInter_eq_connectedComponent`)**: in any compact
   metric space `X`, every connected component `connectedComponent x` is the intersection of a
   decreasing sequence of clopen subsets of `X`.

## Main definitions

- `TopologicalSpace.Subcontinua`: the hyperspace of subcontinua (nonempty compact connected subsets)
  of `X`, with `SetLike`, `PartialOrder`, `Subcontinua.instTopologicalSpace`,
  `Subcontinua.instMetricSpace`, `Subcontinua.ofIsContinuum`, and `Subcontinua.singleton`.
- `TopologicalSpace.IsWhitneyMap`: Whitney map predicate on `NonemptyCompacts X` (continuous,
  vanishing on singletons, strictly monotone under strict inclusion).

## Main results

- `TopologicalSpace.Subcontinua.isClosedEmbedding_toNonemptyCompacts`,
  `TopologicalSpace.Subcontinua.instCompactSpace`,
  `TopologicalSpace.Subcontinua.continuous_singleton`,
  `TopologicalSpace.Subcontinua.isometry_toNonemptyCompacts`,
  `TopologicalSpace.Subcontinua.isometry_singleton`: closedness, compactness, topological embedding,
  and Hausdorff-metric isometry properties of `Subcontinua X` and `Subcontinua.singleton`.
- `TopologicalSpace.IsWhitneyMap.nonneg`,
  `TopologicalSpace.NonemptyCompacts.exists_whitneyMap`,
  `TopologicalSpace.Subcontinua.exists_strictMono_continuous`: nonnegativity and existence of a
  `4`-Lipschitz Whitney map on `NonemptyCompacts X` and its restriction to `Subcontinua X` for any
  compact metric space `X`.
- `TopologicalSpace.Subcontinua.exists_strict_between`: intermediate-subcontinuum / boundary-bumping
  theorem (`K₁ < K₂ → ∃ M, K₁ < M ∧ M < K₂`) in compact metric spaces.
- `TopologicalSpace.Subcontinua.exists_orderArc_between`,
  `TopologicalSpace.Subcontinua.exists_orderArc`,
  `TopologicalSpace.NonemptyCompacts.exists_orderArc`,
  `TopologicalSpace.IsContinuum.exists_orderArc`: the Order Arc Theorem in compact metric spaces.
- `TopologicalSpace.exists_antitone_isClopen_iInter_eq_connectedComponent`: countable decreasing
  clopen approximation of connected components in compact metric spaces.
- `TopologicalSpace.NonemptyCompacts.not_exists_orderArc_twoPointReal`: counterexample showing
  no continuous order arc through connected compacta joins `{0}` to `{0, 1} ⊆ ℝ`.

## References

- H. Whitney, *Regular families of curves*, Ann. of Math. (2) **34** (1933), 244–270,
  doi:10.2307/1968202.
- J. L. Kelley, *Hyperspaces of a continuum*, Trans. Amer. Math. Soc. **52** (1942), 22–36,
  doi:10.1090/s0002-9947-1942-0006505-8.
- K. Kuratowski, *Topology, Vol. II*, Academic Press, 1968, doi:10.1016/c2013-0-11023-9.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4.
- A. Illanes and S. B. Nadler, Jr., *Hyperspaces: Fundamentals and Recent Advances*, Marcel Dekker,
  New York, 1999.
* Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao, *Directional mean dimension and
  continuum-wise expansive $\mathbb{Z}^k$-actions*, arXiv:2108.06308 (2021) (source licensed
  under CC BY 4.0).

## Tags

hyperspace, subcontinua, Vietoris topology, Hausdorff metric, Whitney map, order arc,
boundary bumping, clopen component approximation
-/

public section

open Function Set Topology TopologicalSpace
open scoped unitInterval

namespace TopologicalSpace

/-! ### Part 1: Hyperspace of Subcontinua `Subcontinua X` -/

/-- The hyperspace of subcontinua (nonempty compact connected subsets) of a topological space `X`,
represented as a subtype of `NonemptyCompacts X` equipped with the induced Vietoris topology. -/
@[ext]
structure Subcontinua (X : Type*) [TopologicalSpace X] where
  /-- The underlying nonempty compact subset of `X`. -/
  toNonemptyCompacts : NonemptyCompacts X
  /-- Connectedness of the underlying subset. -/
  isConnected' : IsConnected (toNonemptyCompacts : Set X)

namespace Subcontinua

section Topological

variable {X : Type*} [TopologicalSpace X]

instance : SetLike (Subcontinua X) X where
  coe K := (K.toNonemptyCompacts : Set X)
  coe_injective K L h := by
    cases K
    cases L
    congr
    exact SetLike.coe_injective h

instance : PartialOrder (Subcontinua X) := .ofSetLike (Subcontinua X)

/-- Definitional unfolding of the set coercion on `Subcontinua X`. -/
lemma coe_def (K : Subcontinua X) : (K : Set X) = (K.toNonemptyCompacts : Set X) := rfl

@[simp, grind =] lemma coe_toNonemptyCompacts (K : Subcontinua X) :
    (K.toNonemptyCompacts : Set X) = (K : Set X) := rfl

@[simp, grind =] lemma coe_mk (K : NonemptyCompacts X) (hK : IsConnected (K : Set X)) :
    ((⟨K, hK⟩ : Subcontinua X) : Set X) = (K : Set X) := rfl

@[simp, grind =] lemma mem_toNonemptyCompacts {K : Subcontinua X} {x : X} :
    x ∈ K.toNonemptyCompacts ↔ x ∈ K := Iff.rfl

@[grind =] lemma le_iff_subset {K L : Subcontinua X} :
    K ≤ L ↔ (K : Set X) ⊆ (L : Set X) := Iff.rfl

@[grind =] lemma lt_iff_ssubset {K L : Subcontinua X} :
    K < L ↔ (K : Set X) ⊂ (L : Set X) := Iff.rfl

/-- Every element of `Subcontinua X` is compact. -/
protected theorem isCompact (K : Subcontinua X) : IsCompact (K : Set X) :=
  K.toNonemptyCompacts.isCompact

/-- Every element of `Subcontinua X` is nonempty. -/
protected theorem nonempty (K : Subcontinua X) : (K : Set X).Nonempty :=
  K.toNonemptyCompacts.nonempty

/-- Every element of `Subcontinua X` is connected. -/
protected theorem isConnected (K : Subcontinua X) : IsConnected (K : Set X) := K.isConnected'

/-- Every element of `Subcontinua X` is a continuum (`TopologicalSpace.IsContinuum`). -/
protected theorem isContinuum (K : Subcontinua X) : IsContinuum (K : Set X) :=
  ⟨K.nonempty, K.isCompact, K.isConnected⟩

/-- Construct an element of `Subcontinua X` from a subset satisfying `IsContinuum`. -/
@[expose]
def ofIsContinuum {K : Set X} (hK : IsContinuum K) : Subcontinua X :=
  ⟨⟨⟨K, hK.isCompact⟩, hK.nonempty⟩, hK.isConnected⟩

/-- Definitional unfolding of `Subcontinua.ofIsContinuum`. -/
lemma ofIsContinuum_def {K : Set X} (hK : IsContinuum K) :
    ofIsContinuum hK = ⟨⟨⟨K, hK.isCompact⟩, hK.nonempty⟩, hK.isConnected⟩ := rfl

@[simp, grind =] lemma coe_ofIsContinuum {K : Set X} (hK : IsContinuum K) :
    (ofIsContinuum hK : Set X) = K := rfl

/-- `Subcontinua.toNonemptyCompacts` is injective. -/
theorem toNonemptyCompacts_injective : Function.Injective (toNonemptyCompacts (X := X)) :=
  fun _ _ h ↦ Subcontinua.ext h

@[simp, grind =] lemma toNonemptyCompacts_le_iff {K L : Subcontinua X} :
    K.toNonemptyCompacts ≤ L.toNonemptyCompacts ↔ K ≤ L := Iff.rfl

@[simp, grind =] lemma toNonemptyCompacts_lt_iff {K L : Subcontinua X} :
    K.toNonemptyCompacts < L.toNonemptyCompacts ↔ K < L := Iff.rfl

/-- The Vietoris topology on `Subcontinua X`, induced along `toNonemptyCompacts`. -/
instance instTopologicalSpace : TopologicalSpace (Subcontinua X) :=
  TopologicalSpace.induced toNonemptyCompacts inferInstance

/-- `Subcontinua.toNonemptyCompacts` is a topological embedding. -/
theorem isEmbedding_toNonemptyCompacts : IsEmbedding (toNonemptyCompacts (X := X)) where
  injective := toNonemptyCompacts_injective
  eq_induced := rfl

/-- `Subcontinua.toNonemptyCompacts` is continuous. -/
@[fun_prop] theorem continuous_toNonemptyCompacts : Continuous (toNonemptyCompacts (X := X)) :=
  isEmbedding_toNonemptyCompacts.continuous

/-- The range of `Subcontinua.toNonemptyCompacts` is `{K : NonemptyCompacts X | IsConnected K}`. -/
@[simp, grind =]
theorem range_toNonemptyCompacts :
    Set.range (toNonemptyCompacts (X := X)) =
      {K : NonemptyCompacts X | IsConnected (K : Set X)} := by
  ext K; simp only [mem_range, mem_ofPred_eq]
  exact ⟨fun ⟨L, hL⟩ ↦ hL ▸ L.isConnected, fun hK ↦ ⟨⟨K, hK⟩, rfl⟩⟩

/-- In a Hausdorff space `X`, `Subcontinua.toNonemptyCompacts` is a closed embedding. -/
theorem isClosedEmbedding_toNonemptyCompacts [T2Space X] :
    IsClosedEmbedding (toNonemptyCompacts (X := X)) where
  __ := isEmbedding_toNonemptyCompacts
  isClosed_range := by
    rw [range_toNonemptyCompacts]
    exact NonemptyCompacts.isClosed_setOf_isConnected

instance [T2Space X] : T2Space (Subcontinua X) := isEmbedding_toNonemptyCompacts.t2Space

/-- For a compact Hausdorff space `X`, the hyperspace of subcontinua `Subcontinua X` is compact. -/
instance instCompactSpace [CompactSpace X] [T2Space X] : CompactSpace (Subcontinua X) :=
  isClosedEmbedding_toNonemptyCompacts.compactSpace

/-- The singleton subcontinuum `{x}` in `Subcontinua X`. -/
@[expose]
def singleton (x : X) : Subcontinua X := ⟨{x}, isConnected_singleton⟩

/-- Definitional unfolding of `Subcontinua.singleton`. -/
lemma singleton_def (x : X) : singleton x = ⟨{x}, isConnected_singleton⟩ := rfl

@[simp, grind =] lemma coe_singleton (x : X) : (singleton x : Set X) = {x} := rfl

@[simp, grind =] lemma toNonemptyCompacts_singleton (x : X) :
    (singleton x).toNonemptyCompacts = {x} := rfl

@[simp, grind =] lemma singleton_le_iff {x : X} {K : Subcontinua X} : singleton x ≤ K ↔ x ∈ K := by
  simp [le_iff_subset, coe_singleton]

/-- The singleton map `x ↦ Subcontinua.singleton x` is a topological embedding. -/
theorem isEmbedding_singleton : IsEmbedding (singleton (X := X)) :=
  isEmbedding_toNonemptyCompacts.of_comp_iff.mp NonemptyCompacts.isEmbedding_singleton

/-- The singleton map `x ↦ Subcontinua.singleton x` is continuous. -/
@[fun_prop] theorem continuous_singleton : Continuous (singleton (X := X)) :=
  isEmbedding_singleton.continuous

end Topological

section Metric

variable {X : Type*} [MetricSpace X]

/-- On a metric space `X`, `Subcontinua X` carries the Hausdorff metric induced from
`NonemptyCompacts X`, whose topology is definitionally equal to the induced Vietoris topology. -/
noncomputable instance instMetricSpace : MetricSpace (Subcontinua X) :=
  MetricSpace.induced toNonemptyCompacts toNonemptyCompacts_injective inferInstance

/-- The metric on `Subcontinua X` is the Hausdorff distance between the underlying subsets. -/
theorem dist_eq (K L : Subcontinua X) :
    dist K L = Metric.hausdorffDist (K : Set X) (L : Set X) := rfl

/-- `Subcontinua.toNonemptyCompacts` is an isometry for the Hausdorff metric. -/
theorem isometry_toNonemptyCompacts : Isometry (toNonemptyCompacts (X := X)) := fun _ _ ↦ rfl

/-- `Subcontinua.singleton` is an isometry for the Hausdorff metric. -/
theorem isometry_singleton : Isometry (singleton (X := X)) :=
  fun _ _ ↦ Metric.hausdorffEDist_singleton

end Metric

end Subcontinua

/-! ### Part 2: Existence of Whitney Maps on `NonemptyCompacts X` and `Subcontinua X` -/

/-- A function `μ : NonemptyCompacts X → ℝ` is a *Whitney map* if it is continuous, vanishes on all
singletons `{x}`, and is strictly monotone under inclusion (`A < B → μ A < μ B`). -/
@[expose]
def IsWhitneyMap {X : Type*} [TopologicalSpace X] (μ : NonemptyCompacts X → ℝ) : Prop :=
  Continuous μ ∧ (∀ x : X, μ {x} = 0) ∧ StrictMono μ

/-- Definitional unfolding of `TopologicalSpace.IsWhitneyMap`. -/
lemma isWhitneyMap_def {X : Type*} [TopologicalSpace X] (μ : NonemptyCompacts X → ℝ) :
    IsWhitneyMap μ = (Continuous μ ∧ (∀ x : X, μ {x} = 0) ∧ StrictMono μ) := rfl

/-- Characterization of `TopologicalSpace.IsWhitneyMap`. -/
lemma isWhitneyMap_iff {X : Type*} [TopologicalSpace X] {μ : NonemptyCompacts X → ℝ} :
    IsWhitneyMap μ ↔ Continuous μ ∧ (∀ x : X, μ {x} = 0) ∧ StrictMono μ := Iff.rfl

/-- Every Whitney map takes nonnegative values on all nonempty compact subsets. -/
theorem IsWhitneyMap.nonneg {X : Type*} [TopologicalSpace X] {μ : NonemptyCompacts X → ℝ}
    (hμ : IsWhitneyMap μ) (K : NonemptyCompacts X) : 0 ≤ μ K := by
  obtain ⟨x, hx⟩ := K.nonempty
  have hle : ({x} : NonemptyCompacts X) ≤ K := Set.singleton_subset_iff.mpr hx
  rw [← hμ.2.1 x]
  exact hμ.2.2.monotone hle

section WhitneyConstruction

private lemma abs_min_one_sub_min_one_le {a b : ℝ} :
    |min 1 a - min 1 b| ≤ |a - b| := by
  rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_right hb]

private lemma lipschitz_sInf_image {X : Type*} [MetricSpace X] {f : X → ℝ} {C : NNReal}
    (hf : LipschitzWith C f) :
    LipschitzWith C (fun K : NonemptyCompacts X ↦ sInf (f '' (K : Set X))) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  have h_side : ∀ U V : NonemptyCompacts X,
      sInf (f '' (V : Set X)) - sInf (f '' (U : Set X)) ≤ (C : ℝ) * dist U V := fun U V ↦ by
    obtain ⟨u, huU, hu_min⟩ := U.isCompact.exists_isMinOn U.nonempty hf.continuous.continuousOn
    have hsU : sInf (f '' (U : Set X)) = f u := le_antisymm
      (csInf_le (U.isCompact.image hf.continuous).bddBelow (mem_image_of_mem f huU))
      (le_csInf (U.nonempty.image f) <| forall_mem_image.mpr hu_min)
    obtain ⟨v, hvV, huv⟩ := V.isCompact.exists_infDist_eq_dist V.nonempty u
    have hdist_le : dist u v ≤ dist U V :=
      huv ▸ Metric.infDist_le_hausdorffDist_of_mem huU (edist_ne_top U V)
    have hsV_le : sInf (f '' (V : Set X)) ≤ f v :=
      csInf_le (V.isCompact.image hf.continuous).bddBelow (mem_image_of_mem f hvV)
    have hfv_fu : f v - f u ≤ (C : ℝ) * dist u v := by
      have h := hf.dist_le_mul v u
      rw [Real.dist_eq, dist_comm v u] at h
      exact (le_abs_self _).trans h
    linarith [mul_le_mul_of_nonneg_left hdist_le C.coe_nonneg]
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [h_side A B], by have h := h_side B A; rw [dist_comm B A] at h; linarith⟩

namespace NonemptyCompacts

/-- Every compact metric space `X` admits a Lipschitz Whitney map `μ : NonemptyCompacts X → ℝ`. -/
theorem exists_whitneyMap {X : Type*} [MetricSpace X] [CompactSpace X] :
    ∃ μ : NonemptyCompacts X → ℝ, LipschitzWith 4 μ ∧ IsWhitneyMap μ := by
  by_cases hne : Nonempty X
  · -- Step 1: Build the `2`-Lipschitz strictly monotone series `μ₀` from a dense sequence.
    obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq X
    let term : ℕ → NonemptyCompacts X → ℝ :=
      fun n K ↦ ((1 : ℝ) / 2) ^ n * (1 - min 1 (Metric.infDist (q n) (K : Set X)))
    have hterm_nonneg : ∀ n K, 0 ≤ term n K := fun n K ↦
      mul_nonneg (by positivity) (by linarith [min_le_left (1 : ℝ) (Metric.infDist (q n) K)])
    have hterm_le : ∀ n K, term n K ≤ ((1 : ℝ) / 2) ^ n := fun n K ↦ by
      have h1 : 1 - min 1 (Metric.infDist (q n) (K : Set X)) ≤ 1 := by
        linarith [le_min (zero_le_one' ℝ) (Metric.infDist_nonneg (x := q n) (s := (K : Set X)))]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
    have hterm_sum : ∀ K : NonemptyCompacts X, Summable (fun n ↦ term n K) := fun K ↦
      Summable.of_nonneg_of_le (hterm_nonneg · K) (hterm_le · K) summable_geometric_two
    let μ₀ : NonemptyCompacts X → ℝ := fun K ↦ ∑' n, term n K
    have hμ₀_lip : LipschitzWith 2 μ₀ := by
      refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
      rw [Real.dist_eq, show μ₀ A - μ₀ B = ∑' n, (term n A - term n B) from
        ((hterm_sum A).tsum_sub (hterm_sum B)).symm]
      have hdiff_le : ∀ n : ℕ, |term n A - term n B| ≤ ((1 : ℝ) / 2) ^ n * dist A B := fun n ↦ by
        have hfac : term n A - term n B =
            ((1 : ℝ) / 2) ^ n * (min 1 (Metric.infDist (q n) (B : Set X)) -
              min 1 (Metric.infDist (q n) (A : Set X))) := by dsimp [term]; ring
        rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |min 1 (Metric.infDist (q n) (B : Set X)) - min 1 (Metric.infDist (q n) (A : Set X))|
            ≤ |Metric.infDist (q n) (B : Set X) - Metric.infDist (q n) (A : Set X)| :=
              abs_min_one_sub_min_one_le
          _ ≤ 1 * dist B A := by
              rw [← Real.dist_eq]
              exact (NonemptyCompacts.lipschitz_infDist_const (q n)).dist_le_mul B A
          _ = dist A B := by rw [one_mul, dist_comm]
      have hnsum : Summable (fun n ↦ ‖term n A - term n B‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa only [Real.norm_eq_abs] using hdiff_le n)
          (summable_geometric_two.mul_right (dist A B))
      calc |∑' n, (term n A - term n B)|
          = ‖∑' n, (term n A - term n B)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' n, ‖term n A - term n B‖ := norm_tsum_le_tsum_norm hnsum
        _ ≤ ∑' n, (((1 : ℝ) / 2) ^ n * dist A B) :=
            hnsum.tsum_le_tsum (fun n ↦ by simpa only [Real.norm_eq_abs] using hdiff_le n)
              (summable_geometric_two.mul_right (dist A B))
        _ = (2 : NNReal) * dist A B := by rw [tsum_mul_right, tsum_geometric_two]; norm_num
    -- Step 2: Prove strict monotonicity of `μ₀` by locating a dense point near `b ∈ B \ A`.
    have hμ₀_strict : StrictMono μ₀ := fun A B hAB ↦ by
      have hterm_le_AB : ∀ n : ℕ, term n A ≤ term n B := fun n ↦
        mul_le_mul_of_nonneg_left (by
          linarith [min_le_min_left (1 : ℝ)
            (Metric.infDist_le_infDist_of_subset (x := q n) hAB.le A.nonempty)]) (by positivity)
      obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hAB
      have hdist_pos : 0 < Metric.infDist b (A : Set X) :=
        (A.isCompact.isClosed.notMem_iff_infDist_pos A.nonempty).mp hbA
      let r : ℝ := min 1 (Metric.infDist b (A : Set X)) / 3
      have hr_pos : 0 < r := by dsimp [r]; positivity
      obtain ⟨_, ⟨n, rfl⟩, hqn⟩ :=
        Metric.mem_closure_iff.mp (hq_dense.closure_eq.symm ▸ mem_univ b) r hr_pos
      have hqB_lt : Metric.infDist (q n) (B : Set X) < r :=
        (Metric.infDist_le_dist_of_mem hbB).trans_lt (by rwa [dist_comm])
      have hqA_gt : 2 * r ≤ Metric.infDist (q n) (A : Set X) := by
        have htri := Metric.infDist_le_infDist_add_dist (x := b) (y := q n) (s := (A : Set X))
        dsimp [r] at hqn ⊢; linarith [min_le_right (1 : ℝ) (Metric.infDist b (A : Set X))]
      have hr_lt_one : r < 1 := by
        dsimp [r]; linarith [min_le_left (1 : ℝ) (Metric.infDist b (A : Set X))]
      have hmin_lt : min 1 (Metric.infDist (q n) (B : Set X)) <
          min 1 (Metric.infDist (q n) (A : Set X)) := by
        rw [min_eq_right (hqB_lt.le.trans hr_lt_one.le)]
        exact lt_min (hqB_lt.trans hr_lt_one) (hqB_lt.trans_le (by linarith))
      exact (hterm_sum A).tsum_lt_tsum hterm_le_AB
        (mul_lt_mul_of_pos_left (by linarith) (by positivity)) (hterm_sum B)
    -- Step 3: Subtract `inf_{x ∈ K} μ₀ {x}` to normalize singletons to `0` while keeping `4`-Lip.
    let f : X → ℝ := fun x ↦ μ₀ {x}
    have hf_lip : LipschitzWith 2 f := by
      simpa only [Function.comp_def, mul_one] using
        hμ₀_lip.comp NonemptyCompacts.isometry_singleton.lipschitzWith
    let μ : NonemptyCompacts X → ℝ := fun K ↦ μ₀ K - sInf (f '' (K : Set X))
    have hμ_lip : LipschitzWith 4 μ := by
      have hinf_lip := lipschitz_sInf_image hf_lip
      refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
      rw [Real.dist_eq]
      have h1 : |μ₀ A - μ₀ B| ≤ (2 : NNReal) * dist A B := by
        simpa only [Real.dist_eq] using hμ₀_lip.dist_le_mul A B
      have h2 : |sInf (f '' (A : Set X)) - sInf (f '' (B : Set X))| ≤
          (2 : NNReal) * dist A B := by
        simpa only [Real.dist_eq] using hinf_lip.dist_le_mul A B
      have htri : |μ A - μ B| ≤ |μ₀ A - μ₀ B| +
          |sInf (f '' (A : Set X)) - sInf (f '' (B : Set X))| := by
        dsimp [μ]
        rw [show (μ₀ A - sInf (f '' (A : Set X))) - (μ₀ B - sInf (f '' (B : Set X))) =
          (μ₀ A - μ₀ B) + (sInf (f '' (B : Set X)) - sInf (f '' (A : Set X))) by ring]
        exact (abs_add_le _ _).trans_eq <| by rw [abs_sub_comm (sInf (f '' (B : Set X)))]
      push_cast at h1 h2 ⊢; linarith
    refine ⟨μ, hμ_lip, hμ_lip.continuous, fun x ↦ by dsimp [μ, f]; simp [Set.image_singleton],
      fun A B hAB ↦ ?_⟩
    have h2 : sInf (f '' (B : Set X)) ≤ sInf (f '' (A : Set X)) :=
      csInf_le_csInf (B.isCompact.image hf_lip.continuous).bddBelow (A.nonempty.image f)
        (image_mono hAB.le)
    dsimp [μ]; linarith [hμ₀_strict hAB]
  · have : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨fun K ↦ False.elim (K.nonempty.elim fun x _ ↦ IsEmpty.false x),
      LipschitzWith.of_dist_le_mul fun A _ ↦ False.elim (A.nonempty.elim fun x _ ↦ IsEmpty.false x),
      continuous_of_discreteTopology, fun x ↦ False.elim (IsEmpty.false x),
      fun A _ _ ↦ False.elim (A.nonempty.elim fun x _ ↦ IsEmpty.false x)⟩

end NonemptyCompacts

namespace Subcontinua

/-- Every compact metric space `X` admits a Lipschitz continuous strictly monotone real-valued
functional on `Subcontinua X` that vanishes on all singleton subcontinua. -/
theorem exists_strictMono_continuous {X : Type*} [MetricSpace X] [CompactSpace X] :
    ∃ μ : Subcontinua X → ℝ,
      LipschitzWith 4 μ ∧ Continuous μ ∧ (∀ x : X, μ (singleton x) = 0) ∧ StrictMono μ := by
  obtain ⟨μ₀, hlip, hcont, hsing, hstrict⟩ := NonemptyCompacts.exists_whitneyMap (X := X)
  refine ⟨fun K ↦ μ₀ K.toNonemptyCompacts, ?_,
    hcont.comp continuous_toNonemptyCompacts, fun x ↦ hsing x, fun _ _ h ↦ hstrict h⟩
  simpa only [Function.comp_def, mul_one] using hlip.comp isometry_toNonemptyCompacts.lipschitzWith

end Subcontinua

end WhitneyConstruction

/-! ### Part 3: Boundary Bumping and the Order Arc Theorem -/

namespace Subcontinua

section ChainClosedness

variable {X : Type*} [TopologicalSpace X] [T2Space X]

private lemma isClosed_isChain_subcontinua {𝒞 : Set (Subcontinua X)} (hchain : IsChain (· ≤ ·) 𝒞) :
    IsChain (· ≤ ·) (closure 𝒞) := by
  intro K hK L hL _hne
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hxK, hxL⟩ := Set.not_subset.mp hnot.1
  obtain ⟨y, hyL, hyK⟩ := Set.not_subset.mp hnot.2
  obtain ⟨Ux, Vx, hUx, hVx, hLx, hxVx, hUVx⟩ := L.isCompact.separation_of_notMem hxL
  obtain ⟨Uy, Vy, hUy, hVy, hKy, hyVy, hUVy⟩ := K.isCompact.separation_of_notMem hyK
  let WK : Set (Subcontinua X) :=
    toNonemptyCompacts ⁻¹' (NonemptyCompacts.vietorisUpper Uy ∩ NonemptyCompacts.vietorisLower Vx)
  let WL : Set (Subcontinua X) :=
    toNonemptyCompacts ⁻¹' (NonemptyCompacts.vietorisUpper Ux ∩ NonemptyCompacts.vietorisLower Vy)
  have hWK_open : IsOpen WK :=
    ((NonemptyCompacts.isOpen_vietorisUpper hUy).inter
      (NonemptyCompacts.isOpen_vietorisLower hVx)).preimage continuous_toNonemptyCompacts
  have hWL_open : IsOpen WL :=
    ((NonemptyCompacts.isOpen_vietorisUpper hUx).inter
      (NonemptyCompacts.isOpen_vietorisLower hVy)).preimage continuous_toNonemptyCompacts
  obtain ⟨K', hK'W, hK'C⟩ := mem_closure_iff.mp hK WK hWK_open ⟨hKy, x, hxK, hxVx⟩
  obtain ⟨L', hL'W, hL'C⟩ := mem_closure_iff.mp hL WL hWL_open ⟨hLx, y, hyL, hyVy⟩
  rcases hchain.total hK'C hL'C with hsub | hsub
  · obtain ⟨z, hzK', hzVx⟩ := hK'W.2
    exact hUVx.le_bot ⟨hL'W.1 (hsub hzK'), hzVx⟩
  · obtain ⟨z, hzL', hzVy⟩ := hL'W.2
    exact hUVy.le_bot ⟨hK'W.1 (hsub hzL'), hzVy⟩

private lemma isClosed_Icc_subcontinua (A B : Subcontinua X) : IsClosed (Set.Icc A B) := by
  have heq : Set.Icc A B =
      (toNonemptyCompacts ⁻¹' NonemptyCompacts.vietorisUpper (B : Set X)) ∩
        ⋂ x ∈ (A : Set X), toNonemptyCompacts ⁻¹' NonemptyCompacts.vietorisLower {x} := by
    ext K
    simp only [mem_Icc, le_iff_subset, mem_inter_iff, mem_preimage,
      NonemptyCompacts.mem_vietorisUpper_iff, coe_toNonemptyCompacts, mem_iInter,
      NonemptyCompacts.mem_vietorisLower_iff, Set.inter_singleton_nonempty]
    exact ⟨fun ⟨hAK, hKB⟩ ↦ ⟨hKB, fun x hx ↦ hAK hx⟩, fun ⟨hKB, hAK⟩ ↦ ⟨hAK, hKB⟩⟩
  rw [heq]
  exact ((NonemptyCompacts.isClosed_vietorisUpper B.isCompact.isClosed).preimage
    continuous_toNonemptyCompacts).inter <| isClosed_biInter fun x _ ↦
      (NonemptyCompacts.isClosed_vietorisLower isClosed_singleton).preimage
        continuous_toNonemptyCompacts

end ChainClosedness

section BoundaryBumpingAndOrderArc

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Intermediate-subcontinuum (boundary-bumping) lemma: in a compact metric space `X`, if
`K₁ < K₂` in `Subcontinua X` (so `(K₁ : Set X) ⊂ K₂`), then there exists a subcontinuum
`M : Subcontinua X` strictly between `K₁` and `K₂` (`K₁ < M ∧ M < K₂`). -/
theorem exists_strict_between {K₁ K₂ : Subcontinua X} (h : K₁ < K₂) :
    ∃ M : Subcontinua X, K₁ < M ∧ M < K₂ := by
  -- Step 1: Restrict `K₂` to a closed collar `F` around `K₁` and take the component `Mset` of `a`.
  obtain ⟨x, hxK₂, hxK₁⟩ := Set.exists_of_ssubset h
  have hd_pos : 0 < Metric.infDist x (K₁ : Set X) :=
    (K₁.isCompact.isClosed.notMem_iff_infDist_pos K₁.nonempty).mp hxK₁
  let r : ℝ := Metric.infDist x (K₁ : Set X) / 2
  have hr_pos : 0 < r := half_pos hd_pos
  let F : Set X := (K₂ : Set X) ∩ {y : X | Metric.infDist y (K₁ : Set X) ≤ r}
  let U : Set X := (K₂ : Set X) ∩ {y : X | Metric.infDist y (K₁ : Set X) < r}
  have hF_cl : IsClosed F :=
    K₂.isCompact.isClosed.inter (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
  have hK₁_sub_U : (K₁ : Set X) ⊆ U := fun y hy ↦
    ⟨h.le hy, by change Metric.infDist y (K₁ : Set X) < r; simpa [Metric.infDist_zero_of_mem hy]⟩
  have hU_sub_F : U ⊆ F := fun y hy ↦
    ⟨hy.1, le_of_lt (show Metric.infDist y (K₁ : Set X) < r from hy.2)⟩
  have hK₁_sub_F : (K₁ : Set X) ⊆ F := hK₁_sub_U.trans hU_sub_F
  obtain ⟨a, haK₁⟩ := K₁.nonempty
  have haF : a ∈ F := hK₁_sub_F haK₁
  let Mset : Set X := connectedComponentIn F a
  have hM_cl : IsClosed Mset := by
    rw [show Mset = connectedComponentIn F a from rfl, connectedComponentIn_eq_image haF]
    exact (hF_cl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp
      isClosed_connectedComponent
  have hM_conn : IsConnected Mset := isConnected_connectedComponentIn_iff.mpr haF
  have hK₁_sub_M : (K₁ : Set X) ⊆ Mset :=
    K₁.isConnected.isPreconnected.subset_connectedComponentIn haK₁ hK₁_sub_F
  have hM_sub_F : Mset ⊆ F := connectedComponentIn_subset F a
  have hM_sub_K₂ : Mset ⊆ (K₂ : Set X) := hM_sub_F.trans inter_subset_left
  have hx_notMem_M : x ∉ Mset := fun hxM ↦ by
    have hxr : Metric.infDist x (K₁ : Set X) ≤ r := (hM_sub_F hxM).2
    dsimp [r] at hxr; linarith
  -- Step 2: Rule out `Mset = K₁` by Šura-Bura clopen separation inside `F`, disconnecting `K₂`.
  have hM_ne_K₁ : Mset ≠ (K₁ : Set X) := by
    intro hMeq
    let S := F
    have : CompactSpace S := isCompact_iff_compactSpace.mp hF_cl.isCompact
    let A₀ : Set S := Subtype.val ⁻¹' (K₁ : Set X)
    let B₀ : Set S := Subtype.val ⁻¹' {y : X | Metric.infDist y (K₁ : Set X) = r}
    have hA₀_cl : IsClosed A₀ := K₁.isCompact.isClosed.preimage continuous_subtypeVal
    have hB₀_cl : IsClosed B₀ :=
      (isClosed_eq (Metric.continuous_infDist_pt _) continuous_const).preimage
        continuous_subtypeVal
    have hdisj_AB : Disjoint A₀ B₀ := disjoint_left.mpr fun z hzA hzB ↦ by
      have h0 : Metric.infDist z.val (K₁ : Set X) = 0 := Metric.infDist_zero_of_mem hzA
      have hr' : Metric.infDist z.val (K₁ : Set X) = r := hzB
      linarith
    have hsat : ∀ z ∈ A₀, connectedComponent z ⊆ A₀ := fun z hzA w hw ↦ by
      have hw_in : w.val ∈ connectedComponentIn F z.val := by
        rw [connectedComponentIn_eq_image z.property]; exact ⟨w, hw, rfl⟩
      rw [(connectedComponentIn_eq (hK₁_sub_M hzA)).symm] at hw_in
      change w.val ∈ Mset at hw_in
      rwa [hMeq] at hw_in
    obtain ⟨C₁, D₁, hC₁_clopen, -, hCD₁, -, hA₀C₁, hB₀D₁⟩ :=
      exists_isClopen_bipartition_of_saturated_isClosed hA₀_cl hB₀_cl hdisj_AB hsat
    have hC₁_disj_B₀ : Disjoint C₁ B₀ := hCD₁.mono_right hB₀D₁
    let P : Set X := Subtype.val '' C₁
    have hP_cl : IsClosed P :=
      (hF_cl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hC₁_clopen.isClosed
    have hP_sub_U : P ⊆ U := by
      rintro _ ⟨z, hzC₁, rfl⟩
      refine ⟨z.property.1, lt_of_le_of_ne (show Metric.infDist z.val (K₁ : Set X) ≤
          r from z.property.2)
        fun heq ↦ hC₁_disj_B₀.le_bot ⟨hzC₁, heq⟩⟩
    obtain ⟨O, hO_open, hOC₁⟩ := isOpen_induced_iff.mp hC₁_clopen.isOpen
    let W : Set X := O ∩ {y : X | Metric.infDist y (K₁ : Set X) < r}
    have hW_open : IsOpen W :=
      hO_open.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
    have hP_eq : P = (K₂ : Set X) ∩ W := by
      ext y; constructor
      · rintro ⟨z, hzC₁, rfl⟩
        have hzU := hP_sub_U ⟨z, hzC₁, rfl⟩
        exact ⟨hzU.1, by rwa [← mem_preimage, hOC₁], hzU.2⟩
      · rintro ⟨hyK₂, hyO, hyr⟩
        have hyF : y ∈ F := ⟨hyK₂, le_of_lt (show Metric.infDist y (K₁ : Set X) < r from hyr)⟩
        exact ⟨⟨y, hyF⟩, by rwa [← hOC₁], rfl⟩
    have hcov : (K₂ : Set X) ⊆ W ∪ Pᶜ := fun y _hyK₂ ↦ by
      by_cases hyP : y ∈ P
      · rw [hP_eq] at hyP
        exact Or.inl hyP.2
      · exact Or.inr hyP
    have hhit1 : ((K₂ : Set X) ∩ W).Nonempty := by
      rw [← hP_eq]
      exact ⟨a, ⟨⟨a, haF⟩, hA₀C₁ haK₁, rfl⟩⟩
    have hhit2 : ((K₂ : Set X) ∩ Pᶜ).Nonempty :=
      ⟨x, hxK₂, fun hxP ↦ by
        have hxr := (hP_sub_U hxP).2
        dsimp [r] at hxr
        linarith⟩
    obtain ⟨y, hyK₂, hyW, hyPc⟩ :=
      K₂.isConnected.isPreconnected W Pᶜ hW_open hP_cl.isOpen_compl hcov hhit1 hhit2
    exact hyPc (hP_eq.symm ▸ ⟨hyK₂, hyW⟩)
  let M : Subcontinua X := ⟨⟨⟨Mset, hM_cl.isCompact⟩, hM_conn.nonempty⟩, hM_conn⟩
  refine ⟨M, ?_, ?_⟩
  · rw [lt_iff_ssubset]
    exact ssubset_iff_subset_ne.mpr ⟨hK₁_sub_M, hM_ne_K₁.symm⟩
  · rw [lt_iff_ssubset]
    exact ssubset_iff_subset_ne.mpr ⟨hM_sub_K₂, fun hEq ↦ hx_notMem_M (by
      change x ∈ (M : Set X)
      rwa [hEq])⟩

/-- General Order Arc Theorem between any two nested subcontinua `A ≤ B` in a compact metric space
`X`: there exists a continuous inclusion-monotone map `κ : unitInterval → Subcontinua X` with
`κ 0 = A` and `κ 1 = B`. -/
theorem exists_orderArc_between {A B : Subcontinua X} (hAB : A ≤ B) :
    ∃ κ : unitInterval → Subcontinua X,
      Continuous κ ∧ κ 0 = A ∧ κ 1 = B ∧ Monotone κ := by
  classical
  rcases eq_or_lt_of_le hAB with rfl | hAB_lt
  · exact ⟨fun _ ↦ A, continuous_const, rfl, rfl, fun _ _ _ ↦ le_rfl⟩
  -- Step 1: Use Zorn's lemma and closedness of chain closures to get a maximal chain `𝒞`.
  let 𝒮 : Set (Set (Subcontinua X)) :=
    {𝒞 | 𝒞 ⊆ Set.Icc A B ∧ IsChain (· ≤ ·) 𝒞 ∧ A ∈ 𝒞 ∧ B ∈ 𝒞}
  have hbase : ({A, B} : Set (Subcontinua X)) ∈ 𝒮 := by
    refine ⟨?_, IsChain.pair hAB, mem_insert A {B}, mem_insert_of_mem A (mem_singleton B)⟩
    rintro K (rfl | rfl) <;> [exact ⟨le_rfl, hAB⟩; exact ⟨hAB, le_rfl⟩]
  obtain ⟨𝒞, -, h𝒞_max⟩ := zorn_subset_nonempty 𝒮 (fun ℱ hℱ_sub hℱ_chain hℱ_ne ↦ by
    refine ⟨⋃₀ ℱ, ⟨sUnion_subset fun C hC ↦ (hℱ_sub hC).1, ?_, ?_, ?_⟩,
      fun C hC ↦ subset_sUnion_of_mem hC⟩
    · intro K hK L hL hne
      obtain ⟨C₁, hC₁, hKC₁⟩ := mem_sUnion.mp hK
      obtain ⟨C₂, hC₂, hLC₂⟩ := mem_sUnion.mp hL
      rcases hℱ_chain.total hC₁ hC₂ with hsub | hsub
      · exact (hℱ_sub hC₂).2.1 (hsub hKC₁) hLC₂ hne
      · exact (hℱ_sub hC₁).2.1 hKC₁ (hsub hLC₂) hne
    · obtain ⟨C₀, hC₀⟩ := hℱ_ne
      exact mem_sUnion.mpr ⟨C₀, hC₀, (hℱ_sub hC₀).2.2.1⟩
    · obtain ⟨C₀, hC₀⟩ := hℱ_ne
      exact mem_sUnion.mpr ⟨C₀, hC₀, (hℱ_sub hC₀).2.2.2⟩) {A, B} hbase
  rcases h𝒞_max.prop with ⟨h𝒞_sub, h𝒞_chain, hA_𝒞, hB_𝒞⟩
  have h𝒞_closed : IsClosed 𝒞 := by
    have hcl_mem : closure 𝒞 ∈ 𝒮 :=
      ⟨(isClosed_Icc_subcontinua A B).closure_subset_iff.mpr h𝒞_sub,
        isClosed_isChain_subcontinua h𝒞_chain, subset_closure hA_𝒞, subset_closure hB_𝒞⟩
    exact closure_eq_iff_isClosed.mp
      ((h𝒞_max.le_of_ge hcl_mem subset_closure).antisymm subset_closure)
  have h𝒞_compact : IsCompact 𝒞 := h𝒞_closed.isCompact
  have : CompactSpace 𝒞 := isCompact_iff_compactSpace.mp h𝒞_compact
  -- Step 2: Normalize a Whitney map `μ` onto `φ : 𝒞 → unitInterval` and prove bijectivity.
  obtain ⟨μ, -, hμ_cont, -, hμ_strict⟩ := exists_strictMono_continuous (X := X)
  have hμ_lt : μ A < μ B := hμ_strict hAB_lt
  have hμ_pos : 0 < μ B - μ A := sub_pos.mpr hμ_lt
  let φ : 𝒞 → unitInterval := fun K ↦
    ⟨(μ K.val - μ A) / (μ B - μ A),
      div_nonneg (sub_nonneg.mpr (hμ_strict.monotone (h𝒞_sub K.property).1)) hμ_pos.le,
      (div_le_one hμ_pos).mpr (sub_le_sub_right (hμ_strict.monotone (h𝒞_sub K.property).2) _)⟩
  have hφ_cont : Continuous φ :=
    (((hμ_cont.comp continuous_subtypeVal).sub continuous_const).div_const _).subtype_mk _
  have hφ_inj : Injective φ := fun K₁ K₂ hEq ↦ by
    have hval : (μ K₁.val - μ A) / (μ B - μ A) = (μ K₂.val - μ A) / (μ B - μ A) :=
      congrArg Subtype.val hEq
    have hμeq : μ K₁.val = μ K₂.val := by
      have := (div_left_inj₀ hμ_pos.ne').mp hval
      linarith
    by_contra hne
    have hne1 : K₁.val ≠ K₂.val := fun h ↦ hne (Subtype.ext h)
    rcases h𝒞_chain.total K₁.property K₂.property with hle | hle
    · exact (hμ_strict (lt_of_le_of_ne hle hne1)).ne hμeq
    · exact (hμ_strict (lt_of_le_of_ne hle hne1.symm)).ne hμeq.symm
  have hφ_surj : Surjective φ := by
    intro t
    by_contra hnot
    have ht_not : t ∉ Set.range φ := hnot
    let r : ℝ := μ A + (t : ℝ) * (μ B - μ A)
    have hφ_eq_iff : ∀ K : 𝒞, φ K = t ↔ μ K.val = r := fun K ↦ by
      rw [Subtype.ext_iff]
      change (μ K.val - μ A) / (μ B - μ A) = (t : ℝ) ↔ μ K.val = μ A + (t : ℝ) * (μ B - μ A)
      rw [div_eq_iff hμ_pos.ne']
      constructor <;> intro h <;> linarith
    have hr_not : ∀ K ∈ 𝒞, μ K ≠ r := fun K hK heq ↦
      ht_not ⟨⟨K, hK⟩, (hφ_eq_iff ⟨K, hK⟩).mpr heq⟩
    have hr_gt_A : μ A < r := lt_of_le_of_ne
      (by dsimp [r]; nlinarith [unitInterval.nonneg t]) (hr_not A hA_𝒞)
    have hr_lt_B : r < μ B := lt_of_le_of_ne
      (by dsimp [r]; nlinarith [unitInterval.le_one t]) (Ne.symm (hr_not B hB_𝒞))
    let S_lo : Set (Subcontinua X) := {K ∈ 𝒞 | μ K < r}
    let S_hi : Set (Subcontinua X) := {K ∈ 𝒞 | r < μ K}
    have hS_lo_ne : S_lo.Nonempty := ⟨A, hA_𝒞, hr_gt_A⟩
    have hS_hi_ne : S_hi.Nonempty := ⟨B, hB_𝒞, hr_lt_B⟩
    have hS_lo_cl : IsClosed S_lo := by
      rw [show S_lo = 𝒞 ∩ {K | μ K ≤ r} by
        ext K; simp only [S_lo, mem_ofPred_eq, mem_inter_iff]
        exact ⟨fun ⟨hK, hlt⟩ ↦ ⟨hK, hlt.le⟩,
          fun ⟨hK, hle⟩ ↦ ⟨hK, lt_of_le_of_ne hle (hr_not K hK)⟩⟩]
      exact h𝒞_closed.inter (isClosed_le hμ_cont continuous_const)
    have hS_hi_cl : IsClosed S_hi := by
      rw [show S_hi = 𝒞 ∩ {K | r ≤ μ K} by
        ext K; simp only [S_hi, mem_ofPred_eq, mem_inter_iff]
        exact ⟨fun ⟨hK, hlt⟩ ↦ ⟨hK, hlt.le⟩,
          fun ⟨hK, hle⟩ ↦ ⟨hK, lt_of_le_of_ne hle (Ne.symm (hr_not K hK))⟩⟩]
      exact h𝒞_closed.inter (isClosed_le continuous_const hμ_cont)
    obtain ⟨K₁, hK₁_lo, hK₁_max⟩ := hS_lo_cl.isCompact.exists_isMaxOn hS_lo_ne hμ_cont.continuousOn
    obtain ⟨K₂, hK₂_hi, hK₂_min⟩ := hS_hi_cl.isCompact.exists_isMinOn hS_hi_ne hμ_cont.continuousOn
    have hK₁K₂_lt : K₁ < K₂ := by
      rcases h𝒞_chain.total hK₁_lo.1 hK₂_hi.1 with hle | hle
      · refine lt_of_le_of_ne hle fun heq ↦ by linarith [hK₁_lo.2, hK₂_hi.2, congrArg μ heq]
      · linarith [hμ_strict.monotone hle, hK₁_lo.2, hK₂_hi.2]
    obtain ⟨M, hK₁M, hMK₂⟩ := exists_strict_between hK₁K₂_lt
    have hM_not_𝒞 : M ∉ 𝒞 := fun hM_𝒞 ↦ by
      rcases lt_or_gt_of_ne (hr_not M hM_𝒞) with hlt | hgt
      · exact (hμ_strict hK₁M).not_ge (hK₁_max ⟨hM_𝒞, hlt⟩)
      · exact (hμ_strict hMK₂).not_ge (hK₂_min ⟨hM_𝒞, hgt⟩)
    have hM_chain : IsChain (· ≤ ·) (insert M 𝒞) :=
      h𝒞_chain.insert fun K hK _ ↦ by
        rcases lt_or_gt_of_ne (hr_not K hK) with hlt | hgt
        · right
          rcases h𝒞_chain.total hK hK₁_lo.1 with h1 | h1
          · exact h1.trans hK₁M.le
          · rcases eq_or_lt_of_le h1 with rfl | h1_lt
            · exact hK₁M.le
            · exact False.elim ((hμ_strict h1_lt).not_ge (hK₁_max ⟨hK, hlt⟩))
        · left
          rcases h𝒞_chain.total hK₂_hi.1 hK with h1 | h1
          · exact hMK₂.le.trans h1
          · rcases eq_or_lt_of_le h1 with rfl | h1_lt
            · exact hMK₂.le
            · exact False.elim ((hμ_strict h1_lt).not_ge (hK₂_min ⟨hK, hgt⟩))
    have hins_mem : insert M 𝒞 ∈ 𝒮 :=
      ⟨insert_subset ⟨(h𝒞_sub hK₁_lo.1).1.trans hK₁M.le, hMK₂.le.trans (h𝒞_sub hK₂_hi.1).2⟩ h𝒞_sub,
        hM_chain, mem_insert_of_mem M hA_𝒞, mem_insert_of_mem M hB_𝒞⟩
    have hins_eq : insert M 𝒞 = 𝒞 :=
      (h𝒞_max.le_of_ge hins_mem (subset_insert M 𝒞)).antisymm (subset_insert M 𝒞)
    exact hM_not_𝒞 (hins_eq ▸ mem_insert M 𝒞)
  -- Step 3: Invert the continuous bijection `φ : 𝒞 → unitInterval` from compact to T2.
  let e : 𝒞 ≃ₜ unitInterval :=
    hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  let κ : unitInterval → Subcontinua X := fun t ↦ (e.symm t).val
  have hφA : φ ⟨A, hA_𝒞⟩ = 0 := Subtype.ext (by simp [φ])
  have hφB : φ ⟨B, hB_𝒞⟩ = 1 := Subtype.ext (by simp [φ, div_self hμ_pos.ne'])
  refine ⟨κ, continuous_subtypeVal.comp e.symm.continuous,
    congrArg Subtype.val <| e.injective <| (e.apply_symm_apply 0).trans hφA.symm,
    congrArg Subtype.val <| e.injective <| (e.apply_symm_apply 1).trans hφB.symm, fun s t hst ↦ ?_⟩
  rcases h𝒞_chain.total (e.symm s).property (e.symm t).property with hle | hle
  · exact hle
  · rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq.ge
    · exfalso
      have hφs : (μ (κ s) - μ A) / (μ B - μ A) = (s : ℝ) :=
        congrArg Subtype.val (e.apply_symm_apply s)
      have hφt : (μ (κ t) - μ A) / (μ B - μ A) = (t : ℝ) :=
        congrArg Subtype.val (e.apply_symm_apply t)
      have hdiv_lt := div_lt_div_of_pos_right (sub_lt_sub_right (hμ_strict hlt) (μ A)) hμ_pos
      have hst' : (s : ℝ) ≤ (t : ℝ) := hst
      linarith

/-- Order Arc Theorem from a point: for any subcontinuum `A : Subcontinua X` of a compact metric
space `X` and any `a ∈ A`, there exists a continuous inclusion-monotone map
`κ : unitInterval → Subcontinua X` satisfying `κ 0 = Subcontinua.singleton a` and `κ 1 = A`. -/
theorem exists_orderArc (A : Subcontinua X) {a : X} (ha : a ∈ A) :
    ∃ κ : unitInterval → Subcontinua X,
      Continuous κ ∧ κ 0 = singleton a ∧ κ 1 = A ∧
        ∀ {s t : unitInterval}, s ≤ t → (κ s : Set X) ⊆ (κ t : Set X) := by
  obtain ⟨κ, hcont, h0, h1, hmono⟩ := exists_orderArc_between (singleton_le_iff.mpr ha)
  exact ⟨κ, hcont, h0, h1, fun hst ↦ hmono hst⟩

end BoundaryBumpingAndOrderArc

end Subcontinua

namespace NonemptyCompacts

/-- Order Arc Theorem in `NonemptyCompacts X`: for any compact metric space `X`, any connected
`A : NonemptyCompacts X`, and any `a ∈ A`, there exists a continuous map
`κ : unitInterval → NonemptyCompacts X` through connected compacta with `κ 0 = {a}`, `κ 1 = A`,
and `s ≤ t → (κ s : Set X) ⊆ κ t`. -/
theorem exists_orderArc {X : Type*} [MetricSpace X] [CompactSpace X]
    (A : NonemptyCompacts X) (hA : IsConnected (A : Set X)) {a : X} (ha : a ∈ A) :
    ∃ κ : unitInterval → NonemptyCompacts X,
      Continuous κ ∧ (∀ t, IsConnected (κ t : Set X)) ∧ κ 0 = {a} ∧ κ 1 = A ∧
        ∀ {s t : unitInterval}, s ≤ t → (κ s : Set X) ⊆ (κ t : Set X) := by
  obtain ⟨κ, hcont, h0, h1, hmono⟩ := Subcontinua.exists_orderArc ⟨A, hA⟩ ha
  refine ⟨fun t ↦ (κ t).toNonemptyCompacts, Subcontinua.continuous_toNonemptyCompacts.comp hcont,
    fun t ↦ (κ t).isConnected, ?_, ?_, fun hst ↦ hmono hst⟩
  · change (κ 0).toNonemptyCompacts = {a}
    rw [h0]
    rfl
  · change (κ 1).toNonemptyCompacts = A
    rw [h1]

end NonemptyCompacts

/-- Order Arc Theorem for `TopologicalSpace.IsContinuum`: for any continuum `A ⊆ X` in a compact
metric space `X` and any `a ∈ A`, there exists a continuous map
`κ : unitInterval → NonemptyCompacts X` whose values are subcontinua of `A` with
`(κ 0 : Set X) = {a}`, `(κ 1 : Set X) = A`, and `s ≤ t → (κ s : Set X) ⊆ κ t`. -/
theorem IsContinuum.exists_orderArc {X : Type*} [MetricSpace X] [CompactSpace X]
    {A : Set X} (hA : IsContinuum A) {a : X} (ha : a ∈ A) :
    ∃ κ : unitInterval → NonemptyCompacts X,
      Continuous κ ∧ (∀ t, IsContinuum (κ t : Set X)) ∧
        (κ 0 : Set X) = {a} ∧ (κ 1 : Set X) = A ∧
        ∀ {s t : unitInterval}, s ≤ t → (κ s : Set X) ⊆ (κ t : Set X) := by
  let A_nc : NonemptyCompacts X := ⟨⟨A, hA.isCompact⟩, hA.nonempty⟩
  obtain ⟨κ, hcont, hconn, h0, h1, hmono⟩ := NonemptyCompacts.exists_orderArc A_nc hA.isConnected ha
  exact ⟨κ, hcont, fun t ↦ ⟨(κ t).nonempty, (κ t).isCompact, hconn t⟩,
    by simp [h0], by simp [h1, A_nc], hmono⟩

/-! ### Part 4: Countable Decreasing Clopen Approximation of Connected Components -/

section DecreasingClopenComponent

/-- In any compact metric space `X`, every connected component `connectedComponent x` is the
intersection of a decreasing (`Antitone`) sequence of clopen subsets of `X`. -/
theorem exists_antitone_isClopen_iInter_eq_connectedComponent
    {X : Type*} [MetricSpace X] [CompactSpace X] (x : X) :
    ∃ F : ℕ → Set X, (∀ n, IsClopen (F n)) ∧ Antitone F ∧ (⋂ n, F n) = connectedComponent x := by
  have hstep : ∀ n : ℕ, ∃ U : Set X, IsClopen U ∧ connectedComponent x ⊆ U ∧
      ∀ y ∈ U, Metric.infDist y (connectedComponent x) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    let B : Set X := {y : X | r ≤ Metric.infDist y (connectedComponent x)}
    have hB_cl : IsClosed B := isClosed_le continuous_const (Metric.continuous_infDist_pt _)
    have hdisj : Disjoint (connectedComponent x) B := disjoint_left.mpr fun y hyC hyB ↦ by
      have h0 : Metric.infDist y (connectedComponent x) = 0 := Metric.infDist_zero_of_mem hyC
      have hle : r ≤ Metric.infDist y (connectedComponent x) := hyB
      linarith
    obtain ⟨U, V, hU_clopen, -, hUV, -, hCU, hBV⟩ :=
      exists_isClopen_bipartition_of_saturated_isClosed isClosed_connectedComponent hB_cl hdisj
        fun _ hz ↦ by rw [connectedComponent_eq hz]
    refine ⟨U, hU_clopen, hCU, fun y hyU ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    exact hUV.le_bot ⟨hyU, hBV hnot⟩
  choose U hU_clopen hCU hU_rad using hstep
  let F : ℕ → Set X := fun n ↦ ⋂ k ≤ n, U k
  have hF_clopen : ∀ n, IsClopen (F n) := fun n ↦ by
    have heq : F n = ⋂ k ∈ Finset.range (n + 1), U k := by
      ext y
      simp only [F, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [heq]
    exact isClopen_biInter_finset fun k _ ↦ hU_clopen k
  have hF_anti : Antitone F := fun m n hmn y hy ↦
    mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hy k (hk.trans hmn)
  have hF_iInter : (⋂ n, F n) = connectedComponent x := by
    refine subset_antisymm (fun y hy ↦ ?_) (subset_iInter fun n ↦ subset_iInter₂ fun k _ ↦ hCU k)
    have hzero : Metric.infDist y (connectedComponent x) = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hyUn : y ∈ U n := mem_iInter₂.mp (mem_iInter.mp hy n) n le_rfl
      exact ((hU_rad n y hyUn).trans hn).le
    exact (isClosed_connectedComponent.mem_iff_infDist_zero ⟨x, mem_connectedComponent⟩).mpr hzero
  exact ⟨F, hF_clopen, hF_anti, hF_iInter⟩

end DecreasingClopenComponent

/-! ### Part 5: Disconnected Counterexample -/

/-- Counterexample showing connectedness is necessary in the Order Arc Theorem: in
`NonemptyCompacts ℝ`, there is no continuous map `κ : unitInterval → NonemptyCompacts ℝ` through
connected compacta joining `{0}` to the disconnected two-point compactum `{0} ⊔ {1}`. -/
theorem NonemptyCompacts.not_exists_orderArc_twoPointReal :
    ¬ ∃ κ : unitInterval → NonemptyCompacts ℝ,
        Continuous κ ∧ (∀ t, IsConnected (κ t : Set ℝ)) ∧
          κ 0 = {0} ∧ κ 1 = ({0} ⊔ {1} : NonemptyCompacts ℝ) ∧
          ∀ {s t : unitInterval}, s ≤ t → (κ s : Set ℝ) ⊆ (κ t : Set ℝ) := by
  rintro ⟨κ, -, hconn, -, h1, -⟩
  exact NonemptyCompacts.not_isConnected_twoPointReal (h1 ▸ hconn 1)

end TopologicalSpace
