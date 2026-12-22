/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import PaperLib.Geometry.ToleratedTverberg.Defs

import PaperLib.Geometry.Convex.Tverberg
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Classical Tverberg Exactness and Exact One-Dimensional Tolerance

This module develops the standard Lean axioms quantitative theory of classical and iterated Tverberg
bounds,
general-position tightness at zero tolerance, and exact single-part and one-dimensional formulas for
`Convex.toleratedTverbergNumber` (`N(d, t, r)`) on `EuclideanSpace ℝ (Fin d)`:

1. **Classical Tverberg, iterated Tverberg, and general-position `t = 0` exactness**:
   `Convex.hasTolerantPartition_zero_of_card_ge`,
   `Convex.hasTolerantPartition_of_succ_mul_tverberg_le`,
   `Convex.exists_forall_hasTolerantPartition`,
   `Convex.toleratedTverbergNumber_le_iff`,
   `Convex.toleratedTverbergNumber_le_succ_mul_tverberg`,
   `Convex.div_tverberg_sub_one_le_setTolerance`,
   `Convex.div_tverberg_sub_one_le_minTolerance`,
   `Convex.exists_isInGeneralPositionSet_not_hasTolerantPartition_zero` (via geometric Hahn–Banach
   openness of empty convex-hull intersection and perturbation into general position), and exact
   evaluation `Convex.toleratedTverbergNumber_zero`.
2. **Exact single-part (`r = 1`) and dimension-one (`d = 1`) formulas**:
   `Convex.toleratedTverbergNumber_one_right`, `Convex.hasIndexedTolerantPartition_dim_one` (for
   arbitrary point multisets via `Tuple.sort`), `Convex.hasTolerantPartition_dim_one_of_card_ge`,
   `Convex.not_hasTolerantPartition_dim_one_pred`, `Convex.toleratedTverbergNumber_one_left`,
   `Convex.minTolerance_one_eq`, and the unconditional dimension-one Soberón–Strausz bound
   `Convex.toleratedTverbergNumber_one_le_soberonStrausz`.

## Main declarations

* `Convex.hasTolerantPartition_zero_of_card_ge`,
  `Convex.hasTolerantPartition_of_succ_mul_tverberg_le`,
  `Convex.exists_forall_hasTolerantPartition`,
  `Convex.hasTolerantPartition_of_toleratedTverbergNumber_le`,
  `Convex.toleratedTverbergNumber_le_iff`,
  `Convex.toleratedTverbergNumber_mono_middle`,
  `Convex.toleratedTverbergNumber_mono_right`,
  `Convex.toleratedTverbergNumber_le_succ_mul_tverberg`,
  `Convex.div_tverberg_sub_one_le_setTolerance`,
  `Convex.div_tverberg_sub_one_le_minTolerance`
* `Convex.exists_isInGeneralPositionSet_not_hasTolerantPartition_zero`,
  `Convex.toleratedTverbergNumber_zero`
* `Convex.toleratedTverbergNumber_one_right`,
  `Convex.hasIndexedTolerantPartition_dim_one`,
  `Convex.hasTolerantPartition_dim_one_of_card_ge`,
  `Convex.not_hasTolerantPartition_dim_one_pred`,
  `Convex.toleratedTverbergNumber_one_left`,
  `Convex.minTolerance_one_eq`,
  `Convex.toleratedTverbergNumber_one_le_soberonStrausz`
-/

@[expose] public section

namespace Convex

open Function Finset

section ClassicalAndIteratedTverberg

variable {d n r r' t t₁ t₂ : ℕ}

/-- Every finite point set `X` of cardinality at least
`(r - 1) * (Module.finrank ℝ E + 1) + 1` in a finite-dimensional real vector space `E` admits a
`0`-tolerant `r`-partition when `1 ≤ r`. -/
theorem hasTolerantPartition_zero_of_card_ge {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {X : Finset E} (hr : 1 ≤ r)
    (hcard : (r - 1) * (Module.finrank ℝ E + 1) + 1 ≤ X.card) :
    HasTolerantPartition X r 0 := by
  classical
  have hcard' : (r - 1) * (Module.finrank ℝ E + 1) + 1 ≤ Fintype.card X := by
    rwa [Fintype.card_coe]
  obtain ⟨P, hP_disj, _, hP_union, p, hp⟩ := Convex.tverberg_partition hr hcard' Subtype.val
  let emb : X ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let A : Fin r → Finset E := fun k ↦ (Finset.univ.filter (fun x : X ↦ x ∈ P k)).map emb
  have hA_coe : ∀ k : Fin r, (A k : Set E) = Subtype.val '' P k := by
    intro k
    ext z
    simp only [A, emb, Finset.coe_map, Finset.coe_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  refine hasTolerantPartition_iff.mpr ⟨A, isTolerantPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro k₁ k₂ hne
    rw [Function.onFun, ← Finset.disjoint_coe, hA_coe, hA_coe]
    exact Set.disjoint_image_of_injective Subtype.val_injective (hP_disj hne)
  · intro z
    simp only [A, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    refine ⟨fun hz ↦ ?_, fun ⟨k, _, hwX, _, hwz⟩ ↦ hwz ▸ hwX⟩
    have hmem : (⟨z, hz⟩ : X) ∈ ⋃ k : Fin r, P k := hP_union.symm ▸ Set.mem_univ _
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    exact ⟨k, z, hz, hk, rfl⟩
  · intro Y _ hY
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)
    subst hY0
    refine ⟨p, Set.mem_iInter.mpr fun k ↦ ?_⟩
    simpa [hA_coe k] using Set.mem_iInter.mp hp k

/-- Iterated classical Tverberg bound: for `1 ≤ r`, any finite subset `X` of a finite-dimensional
real vector space `E` with `(t + 1) * ((r - 1) * (Module.finrank ℝ E + 1) + 1) ≤ X.card` admits a
`t`-tolerant `r`-partition. -/
theorem hasTolerantPartition_of_succ_mul_tverberg_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {X : Finset E} (hr : 1 ≤ r) :
    ∀ {t : ℕ}, (t + 1) * ((r - 1) * (Module.finrank ℝ E + 1) + 1) ≤ X.card →
      HasTolerantPartition X r t
  | 0, hcard => hasTolerantPartition_zero_of_card_ge hr (by simpa using hcard)
  | t + 1, hcard => by
    classical
    let M := (r - 1) * (Module.finrank ℝ E + 1) + 1
    have hsub_le : (t + 1) * M ≤ X.card := by
      have hadd : (t + 1 + 1) * M = (t + 1) * M + M := by ring
      change (t + 1 + 1) * M ≤ X.card at hcard
      omega
    obtain ⟨X₁, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hsub_le
    have hX₂_card : M ≤ (X \ X₁).card := by
      rw [Finset.card_sdiff_of_subset hX₁_sub, hX₁_card]
      change (t + 1 + 1) * M ≤ X.card at hcard
      have hadd : (t + 1 + 1) * M = (t + 1) * M + M := by ring
      omega
    have h₁ : HasTolerantPartition X₁ r t :=
      hasTolerantPartition_of_succ_mul_tverberg_le hr hX₁_card.ge
    have h₂ : HasTolerantPartition (X \ X₁) r 0 :=
      hasTolerantPartition_zero_of_card_ge hr hX₂_card
    have hunion : X₁ ∪ (X \ X₁) = X := Finset.union_sdiff_of_subset hX₁_sub
    simpa [hunion] using h₁.union Finset.disjoint_sdiff h₂

/-- Nonemptiness of the threshold set defining `toleratedTverbergNumber d t r` whenever `1 ≤ r`. -/
theorem exists_forall_hasTolerantPartition (d t : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin d)), M ≤ X.card → HasTolerantPartition X r t :=
  ⟨(t + 1) * ((r - 1) * (d + 1) + 1), fun _ hX ↦
    hasTolerantPartition_of_succ_mul_tverberg_le hr
      (by simpa [finrank_euclideanSpace_fin] using hX)⟩

/-- Every finite set `X` in `EuclideanSpace ℝ (Fin d)` of cardinality at least
`toleratedTverbergNumber d t r` (`1 ≤ r`) admits a `t`-tolerant `r`-partition. -/
theorem hasTolerantPartition_of_toleratedTverbergNumber_le (hr : 1 ≤ r)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : toleratedTverbergNumber d t r ≤ X.card) :
    HasTolerantPartition X r t :=
  let ⟨_, hM⟩ := exists_forall_hasTolerantPartition d t hr
  toleratedTverbergNumber_spec hM hX

/-- Universal characterization of `toleratedTverbergNumber d t r ≤ N` for `1 ≤ r`. -/
theorem toleratedTverbergNumber_le_iff {N : ℕ} (hr : 1 ≤ r) :
    toleratedTverbergNumber d t r ≤ N ↔
      ∀ X : Finset (EuclideanSpace ℝ (Fin d)), N ≤ X.card → HasTolerantPartition X r t :=
  ⟨fun hle _ hX ↦ hasTolerantPartition_of_toleratedTverbergNumber_le hr (hle.trans hX),
    toleratedTverbergNumber_le_of_forall⟩

/-- Monotonicity of `toleratedTverbergNumber d t r` in the tolerance `t` when `1 ≤ r`. -/
theorem toleratedTverbergNumber_mono_middle (d : ℕ) (hr : 1 ≤ r) (ht : t₁ ≤ t₂) :
    toleratedTverbergNumber d t₁ r ≤ toleratedTverbergNumber d t₂ r := by
  obtain ⟨_, hM⟩ := exists_forall_hasTolerantPartition d t₂ hr
  exact toleratedTverbergNumber_mono_of_exists hr le_rfl ht hM

/-- Part-merging monotonicity of `toleratedTverbergNumber d t r` in the part count `r` when
`1 ≤ r ≤ r'`. -/
theorem toleratedTverbergNumber_mono_right (d t : ℕ) (hr : 1 ≤ r) (hrr' : r ≤ r') :
    toleratedTverbergNumber d t r ≤ toleratedTverbergNumber d t r' := by
  obtain ⟨_, hM⟩ := exists_forall_hasTolerantPartition d t (hr.trans hrr')
  exact toleratedTverbergNumber_mono_of_exists hr hrr' le_rfl hM

/-- Equivalence between `toleratedTverbergNumber d t r ≤ n` and `t ≤ minTolerance n d r` when
`1 ≤ d`, `1 ≤ r`, and `0 < t`. -/
lemma toleratedTverbergNumber_le_iff_le_minTolerance (hd : 1 ≤ d) (hr : 1 ≤ r) (ht : 0 < t) :
    toleratedTverbergNumber d t r ≤ n ↔ t ≤ minTolerance n d r := by
  rw [toleratedTverbergNumber_le_iff hr, forall_card_ge_hasTolerantPartition_iff_forall_card_eq hr,
    forall_card_eq_hasTolerantPartition_iff_le_minTolerance hd hr ht]

/-- Iterated-Tverberg upper bound on `toleratedTverbergNumber`: for `1 ≤ r`,
`toleratedTverbergNumber d t r ≤ (t + 1) * ((r - 1) * (d + 1) + 1)`. -/
theorem toleratedTverbergNumber_le_succ_mul_tverberg (d t : ℕ) (hr : 1 ≤ r) :
    toleratedTverbergNumber d t r ≤ (t + 1) * ((r - 1) * (d + 1) + 1) :=
  toleratedTverbergNumber_le_of_forall fun _ hcard ↦
    hasTolerantPartition_of_succ_mul_tverberg_le hr
      (by simpa [finrank_euclideanSpace_fin] using hcard)

/-- Linear lower bound on `setTolerance X r` over any finite-dimensional real vector space `E` when
`1 ≤ r`: `X.card / ((r - 1) * (Module.finrank ℝ E + 1) + 1) - 1 ≤ setTolerance X r`. -/
theorem div_tverberg_sub_one_le_setTolerance {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (X : Finset E) (hr : 1 ≤ r) :
    X.card / ((r - 1) * (Module.finrank ℝ E + 1) + 1) - 1 ≤ setTolerance X r := by
  let M := (r - 1) * (Module.finrank ℝ E + 1) + 1
  set q := X.card / M
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]
  · refine le_setTolerance hr (hasTolerantPartition_of_succ_mul_tverberg_le hr ?_)
    rw [Nat.sub_add_cancel hq]
    exact Nat.div_mul_le_self X.card M

/-- Linear lower bound on `minTolerance n d r` when `1 ≤ d` and `1 ≤ r`:
`n / ((r - 1) * (d + 1) + 1) - 1 ≤ minTolerance n d r`. -/
theorem div_tverberg_sub_one_le_minTolerance (n : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    n / ((r - 1) * (d + 1) + 1) - 1 ≤ minTolerance n d r := by
  obtain ⟨X, hX, htol⟩ := exists_setTolerance_eq_minTolerance n hd r
  rw [← htol, ← hX]
  simpa [finrank_euclideanSpace_fin] using div_tverberg_sub_one_le_setTolerance X hr

end ClassicalAndIteratedTverberg


section GeneralPositionTightness

open scoped Pointwise

variable {d n r : ℕ}

private lemma convexHull_image_subset_add_closedBall {x x' : Fin n → EuclideanSpace ℝ (Fin d)}
    {δ : ℝ} (hδ : ∀ j : Fin n, ‖x' j - x j‖ ≤ δ) (S : Finset (Fin n)) :
    convexHull ℝ (x' '' (S : Set (Fin n))) ⊆
      convexHull ℝ (x '' (S : Set (Fin n))) + Metric.closedBall 0 δ := by
  refine convexHull_min ?_
    ((convex_convexHull ℝ _).add (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
  rintro p ⟨j, hj, rfl⟩
  have hj_mem : x j ∈ convexHull ℝ (x '' (S : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  have hball : x' j - x j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ :=
    mem_closedBall_zero_iff.mpr (hδ j)
  simpa using Set.add_mem_add hj_mem hball

private def convexHullPiEuclid (x : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Fin r → Finset (Fin n)) : Set (Fin r → EuclideanSpace ℝ (Fin d)) :=
  Set.pi Set.univ fun i : Fin r ↦ convexHull ℝ (x '' (S i : Set (Fin n)))

private def constDiagEuclid (d r : ℕ) : Set (Fin r → EuclideanSpace ℝ (Fin d)) :=
  {u : Fin r → EuclideanSpace ℝ (Fin d) | ∀ i j : Fin r, u i = u j}

private lemma disjoint_convexHullPiEuclid_constDiag_iff (hr : 0 < r)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (S : Fin r → Finset (Fin n)) :
    Disjoint (convexHullPiEuclid x S) (constDiagEuclid d r) ↔
      ¬ (⋂ i : Fin r, convexHull ℝ (x '' (S i : Set (Fin n)))).Nonempty := by
  rw [Set.disjoint_left]
  constructor
  · rintro hdisj ⟨z, hz⟩
    exact hdisj (fun i _ ↦ Set.mem_iInter.mp hz i) (fun _ _ ↦ rfl)
  · intro hemp u huK huD
    refine hemp ⟨u ⟨0, hr⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [huD ⟨0, hr⟩ i]
    exact huK i (Set.mem_univ i)

private lemma exists_pos_not_inter_convexHull_nonempty_of_near (hr : 0 < r)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (S : Fin r → Finset (Fin n))
    (hemp : ¬ (⋂ i : Fin r, convexHull ℝ (x '' (S i : Set (Fin n)))).Nonempty) :
    ∃ δ > 0, ∀ x' : Fin n → EuclideanSpace ℝ (Fin d), (∀ j : Fin n, ‖x' j - x j‖ < δ) →
      ¬ (⋂ i : Fin r, convexHull ℝ (x' '' (S i : Set (Fin n)))).Nonempty := by
  have hconvK : Convex ℝ (convexHullPiEuclid x S) :=
    convex_pi fun _ _ ↦ convex_convexHull ℝ _
  have hcompK : IsCompact (convexHullPiEuclid x S) :=
    isCompact_univ_pi fun i ↦ ((S i).finite_toSet.image x).isCompact_convexHull (𝕜 := ℝ)
  have hconvD : Convex ℝ (constDiagEuclid d r) := fun u hu v hv a b _ _ _ i j ↦ by
    simp [hu i j, hv i j]
  have hclosedD : IsClosed (constDiagEuclid d r) := by
    have heq : constDiagEuclid d r = ⋂ (i : Fin r) (j : Fin r), {u | u i = u j} := by
      ext u
      simp [constDiagEuclid]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_apply i) (continuous_apply j)
  have hdisj : Disjoint (convexHullPiEuclid x S) (constDiagEuclid d r) :=
    (disjoint_convexHullPiEuclid_constDiag_iff hr x S).mpr hemp
  obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
    geometric_hahn_banach_compact_closed hconvK hcompK hconvD hclosedD hdisj
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0)) (v - u) (sub_pos.mpr huv)
  refine ⟨δ / 2, half_pos hδ_pos,
    fun x' hx' ↦ (disjoint_convexHullPiEuclid_constDiag_iff hr x' S).mp ?_⟩
  rw [Set.disjoint_left]
  intro a' ha'K ha'D
  have hex : ∀ i : Fin r, ∃ z ∈ convexHull ℝ (x '' (S i : Set (Fin n))),
      ‖a' i - z‖ ≤ δ / 2 := fun i ↦ by
    rcases Set.mem_add.mp
        (convexHull_image_subset_add_closedBall (fun j ↦ (hx' j).le) (S i)
          (ha'K i (Set.mem_univ i))) with ⟨z, hz, e, he, hze⟩
    exact ⟨z, hz, by rw [← hze, add_sub_cancel_left]; exact mem_closedBall_zero_iff.mp he⟩
  choose a ha_mem ha_norm using hex
  have haK : a ∈ convexHullPiEuclid x S := fun i _ ↦ ha_mem i
  have hanorm : ‖a' - a‖ ≤ δ / 2 :=
    (pi_norm_le_iff_of_nonneg (half_pos hδ_pos).le).mpr ha_norm
  have hfa : f a < u := hfu a haK
  have hdist : dist (a' - a) 0 < δ := by
    rw [dist_zero_right]
    exact hanorm.trans_lt (half_lt_self hδ_pos)
  have hfe : f (a' - a) < v - u := by
    have hlt := hδ_cont hdist
    rw [map_zero, dist_zero_right, Real.norm_eq_abs] at hlt
    exact (le_abs_self _).trans_lt hlt
  have hfa' : f a' < v := by
    have hadd : f a' = f a + f (a' - a) := by
      rw [← map_add, add_sub_cancel]
    linarith
  exact hfa'.not_gt (hvf a' ha'D)

private lemma isInGeneralPositionSet_univ_image {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : EuclideanSpace.InGeneralPosition x) (hinj : Function.Injective x) :
    PaperLib.EuclideanSpace.IsInGeneralPositionSet (Finset.univ.image x) := by
  classical
  let X := Finset.univ.image x
  have hcard : X.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hmem (j : Fin n) : x j ∈ X := Finset.mem_image_of_mem x (Finset.mem_univ j)
  have hbij : Function.Bijective (fun j : Fin n ↦ (⟨x j, hmem j⟩ : X)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ hinj (Subtype.mk.inj hij), by simp [hcard]⟩
  let e : Fin X.card ≃ X := (Fin.castOrderIso hcard).toEquiv.trans (Equiv.ofBijective _ hbij)
  rw [PaperLib.EuclideanSpace.isInGeneralPositionSet_iff_inGeneralPosition X e]
  exact hx.comp_injective (Fin.castOrderIso hcard).injective

/-- General-position tightness of classical Tverberg's theorem: for `1 ≤ d` and `1 ≤ r`, there
exists an `(r - 1) * (d + 1)`-element finite set `X` in general position in
`EuclideanSpace ℝ (Fin d)` admitting no `0`-tolerant `r`-partition. -/
theorem exists_isInGeneralPositionSet_not_hasTolerantPartition_zero (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = (r - 1) * (d + 1) ∧ PaperLib.EuclideanSpace.IsInGeneralPositionSet X ∧
        ¬ HasTolerantPartition X r 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨∅, by simp,
      (PaperLib.EuclideanSpace.isInGeneralPositionSet_momentCurveFinset d 0).subset
        (Finset.empty_subset _),
      ?_⟩
    rintro ⟨A, hA⟩
    obtain ⟨x, hx⟩ := hA.part_nonempty 0
    exact Finset.notMem_empty x (hA.subset 0 hx)
  · classical
    let m := (r - 1) * (d + 1)
    obtain ⟨f, hf⟩ := Convex.exists_not_tverberg_partition d hr2
    let S : (Fin m → Fin r) → Fin r → Finset (Fin m) :=
      fun c k ↦ Finset.univ.filter (fun j : Fin m ↦ c j = k)
    have hemp_f : ∀ c : Fin m → Fin r,
        ¬ (⋂ k : Fin r, convexHull ℝ (f '' (S c k : Set (Fin m)))).Nonempty := by
      intro c ⟨z, hz⟩
      let P : Fin r → Set (Fin m) := fun k ↦ (S c k : Set (Fin m))
      have hP_disj : Pairwise (Disjoint on P) := by
        intro k₁ k₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro j hj₁ hj₂
        simp only [P, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact hne (hj₁.symm.trans hj₂)
      rw [hf P hP_disj] at hz
      exact hz
    choose δ hδ_pos hδ_emp using fun c : Fin m → Fin r ↦
      exists_pos_not_inter_convexHull_nonempty_of_near (by omega) f (S c) (hemp_f c)
    have hne_univ : (Finset.univ : Finset (Fin m → Fin r)).Nonempty :=
      ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    let ε : ℝ := Finset.univ.inf' hne_univ δ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne_univ).mpr fun c _ ↦ hδ_pos c
    obtain ⟨x', hx'_gp, hx'_dist⟩ := EuclideanSpace.exists_inGeneralPosition_dist_lt f hε_pos
    have hx'_inj : Function.Injective x' := hx'_gp.injective hd
    refine ⟨Finset.univ.image x', ?_, isInGeneralPositionSet_univ_image hx'_gp hx'_inj, ?_⟩
    · rw [Finset.card_image_of_injective _ hx'_inj, Finset.card_fin]
    · rintro ⟨A, hA⟩
      choose c hc using fun j : Fin m ↦
        hA.mem_iff_exists.mp (Finset.mem_image_of_mem x' (Finset.mem_univ j))
      obtain ⟨z, hz⟩ := hA.inter_convexHull_nonempty
      refine hδ_emp c x' (fun j ↦ by
          rw [← dist_eq_norm]
          exact (hx'_dist j).trans_le (Finset.inf'_le δ (Finset.mem_univ c)))
        ⟨z, Set.mem_iInter.mpr fun k ↦ convexHull_mono ?_ (Set.mem_iInter.mp hz k)⟩
      intro p hp
      rcases Finset.mem_image.mp (hA.subset k hp) with ⟨j, -, rfl⟩
      have hcj : c j = k := by
        by_contra hne
        exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) (hc j) hp
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩), rfl⟩

/-- Exact evaluation of `toleratedTverbergNumber` at zero tolerance: for `1 ≤ d` and `1 ≤ r`,
`toleratedTverbergNumber d 0 r = (r - 1) * (d + 1) + 1`. -/
theorem toleratedTverbergNumber_zero (hd : 1 ≤ d) (hr : 1 ≤ r) :
    toleratedTverbergNumber d 0 r = (r - 1) * (d + 1) + 1 := by
  refine le_antisymm ?_ ?_
  · simpa using toleratedTverbergNumber_le_succ_mul_tverberg d 0 hr
  · by_contra! hlt
    obtain ⟨X, hXcard, _, hnot⟩ := exists_isInGeneralPositionSet_not_hasTolerantPartition_zero hd hr
    exact hnot (hasTolerantPartition_of_toleratedTverbergNumber_le hr (by omega))

end GeneralPositionTightness


section MulzerSteinDimOne

variable {d n r t : ℕ}

/-- Every indexed family of `t + 1` points in a real vector space `E` admits an indexed
`t`-tolerant `1`-partition. -/
theorem hasIndexedTolerantPartition_one_right {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℕ)
    (f : Fin (t + 1) → E) :
    HasIndexedTolerantPartition f 1 t := by
  refine hasIndexedTolerantPartition_iff.mpr ⟨fun _ ↦ Finset.univ,
    isIndexedTolerantPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  · exact fun i ↦ ⟨0, Finset.mem_univ i⟩
  · intro J hJ
    have hlt : J.card < (Finset.univ : Finset (Fin (t + 1))).card := by
      rw [Finset.card_fin]
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨f j₀, Set.mem_iInter.mpr fun _ ↦
      subset_convexHull ℝ _ ⟨j₀, ⟨hj₀.1, hj₀.2⟩, rfl⟩⟩

/-- Exact single-part tolerated Tverberg number (`r = 1`): for `1 ≤ d` and any `t : ℕ`,
`toleratedTverbergNumber d t 1 = t + 1`. -/
theorem toleratedTverbergNumber_one_right (hd : 1 ≤ d) (t : ℕ) :
    toleratedTverbergNumber d t 1 = t + 1 := by
  refine le_antisymm ?_ ?_
  · refine toleratedTverbergNumber_le_of_forall fun X hX ↦ ?_
    obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := Finset.exists_subset_card_eq hX
    let eX : Fin (t + 1) ≃ X₀ := (Fin.castOrderIso hX₀_card).toEquiv.symm.trans X₀.equivFin.symm
    let emb : Fin (t + 1) ↪ EuclideanSpace ℝ (Fin d) :=
      ⟨fun j ↦ (eX j).val, fun i j hij ↦ eX.injective (Subtype.ext hij)⟩
    have hsub : Finset.univ.map emb ⊆ X := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, -, rfl⟩
      exact hX₀_sub (eX j).property
    exact (hasIndexedTolerantPartition_one_right t emb).hasTolerantPartition_of_subset le_rfl hsub
  · by_contra! hlt
    let X := PaperLib.EuclideanSpace.momentCurveFinset d t
    have hX_card : X.card = t := PaperLib.EuclideanSpace.card_momentCurveFinset hd t
    have hpart : HasTolerantPartition X 1 t :=
      hasTolerantPartition_of_toleratedTverbergNumber_le le_rfl (by omega)
    rcases hasTolerantPartition_iff.mp hpart with ⟨A, hA⟩
    have hgt : t < (A 0).card := hA.lt_card_part 0
    have hle : (A 0).card ≤ t := hX_card ▸ Finset.card_le_card (hA.subset 0)
    omega

private lemma euclid_fin_one_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i
  exact Subsingleton.elim i 0 ▸ h

private lemma mem_convexHull_of_coordZero_mem_Icc {S : Set (EuclideanSpace ℝ (Fin 1))}
    {a b z : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ S) (hb : b ∈ S)
    (haz : a 0 ≤ z 0) (hzb : z 0 ≤ b 0) :
    z ∈ convexHull ℝ S := by
  by_cases hab : a 0 = b 0
  · have hza : z = a := euclid_fin_one_ext (by linarith)
    exact hza ▸ subset_convexHull ℝ S ha
  · have hlt : a 0 < b 0 := lt_of_le_of_ne (haz.trans hzb) hab
    let θ : ℝ := (b 0 - z 0) / (b 0 - a 0)
    have hba_pos : 0 < b 0 - a 0 := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hzb) hba_pos.le
    have hθ1 : 0 ≤ 1 - θ := by
      have hle : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
      linarith
    have hcomb : θ • a + (1 - θ) • b = z := by
      apply euclid_fin_one_ext
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θ]
      field_simp [hba_pos.ne']
      ring
    rw [← hcomb]
    exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
      hθ0 hθ1 (by ring)

/-- **One-dimensional Mulzer–Stein indexed tolerant partition theorem**: for every `1 ≤ r` and
`t : ℕ`, every indexed point family `f : Fin (r * (t + 2) - 1) → EuclideanSpace ℝ (Fin 1)` (allowing
repeated points) admits an indexed `t`-tolerant `r`-partition. -/
theorem hasIndexedTolerantPartition_dim_one (hr : 1 ≤ r) (t : ℕ)
    (f : Fin (r * (t + 2) - 1) → EuclideanSpace ℝ (Fin 1)) :
    HasIndexedTolerantPartition f r t := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hm : 1 * (t + 2) - 1 = t + 1 := by omega
    let e : Fin (t + 1) ≃ Fin (1 * (t + 2) - 1) := (Fin.castOrderIso hm.symm).toEquiv
    exact (hasIndexedTolerantPartition_comp_equiv_iff e f).mp
      (hasIndexedTolerantPartition_one_right t (f ∘ e))
  · let m := r * (t + 2) - 1
    have hm_eq : m = (t + 1) * r + (r - 1) := by
      have h1 : r * (t + 2) = (t + 1) * r + r := by ring
      dsimp [m]
      omega
    let g : Fin m → ℝ := fun j ↦ f j 0
    let σ : Equiv.Perm (Fin m) := Tuple.sort g
    have hg_mono : Monotone (g ∘ σ) := Tuple.monotone_sort g
    let Q : Fin r → Finset (Fin m) :=
      fun i ↦ Finset.univ.filter (fun a : Fin m ↦ a.val % r = i.val)
    let P : Fin r → Finset (Fin m) := fun i ↦ (Q i).map σ.toEmbedding
    have hQ_mem_mk : ∀ (i : Fin r) (q : ℕ) (hq : i.val + q * r < m),
        (⟨i.val + q * r, hq⟩ : Fin m) ∈ Q i := by
      intro i q hq
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hQ_card_gt : ∀ i : Fin r, t < (Q i).card := by
      intro i
      let embQ : Fin (t + 1) ↪ Fin m :=
        ⟨fun q ↦ ⟨i.val + q.val * r, by
            have hq := q.isLt
            have hi := i.isLt
            have hmul : q.val * r ≤ t * r := Nat.mul_le_mul_right r (by omega)
            have htr : (t + 1) * r = t * r + r := by ring
            omega⟩,
          fun q₁ q₂ h ↦ Fin.ext (Nat.mul_right_cancel (by omega : 0 < r)
            (Nat.add_left_cancel (congrArg Fin.val h)))⟩
      have hsub : Finset.univ.map embQ ⊆ Q i := by
        intro a ha
        rcases Finset.mem_map.mp ha with ⟨q, -, rfl⟩
        exact hQ_mem_mk i q.val _
      calc t < (Finset.univ.map embQ).card := by simp
        _ ≤ (Q i).card := Finset.card_le_card hsub
    refine hasIndexedTolerantPartition_iff.mpr ⟨P, isIndexedTolerantPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro i₁ i₂ hne
      rw [Function.onFun, Finset.disjoint_map σ.toEmbedding, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact hne (Fin.ext (ha₁.symm.trans ha₂))
    · intro j
      let a : Fin m := σ.symm j
      let i : Fin r := ⟨a.val % r, Nat.mod_lt _ (by omega)⟩
      exact ⟨i, Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩, by simp [a]⟩⟩
    · intro J hJ_card
      let J' : Finset (Fin m) := J.map σ.symm.toEmbedding
      have hJ'_card : J'.card ≤ t := by simpa [J'] using hJ_card
      have hne : ∀ i : Fin r, (Q i \ J').Nonempty := fun i ↦ by
        refine Finset.card_pos.mp ?_
        have hle := Finset.le_card_sdiff J' (Q i)
        have hlt := hQ_card_gt i
        omega
      let u : Fin r → Fin m := fun i ↦ (Q i \ J').min' (hne i)
      let v : Fin r → Fin m := fun i ↦ (Q i \ J').max' (hne i)
      have huv : ∀ p q : Fin r, u p ≤ v q := by
        intro p q
        by_cases hpq : p = q
        · subst hpq
          exact Finset.min'_le _ _ (Finset.max'_mem _ _)
        · by_contra! hlt
          have hu_mem : u p ∈ Q p \ J' := Finset.min'_mem _ _
          have hv_mem : v q ∈ Q q \ J' := Finset.max'_mem _ _
          have hu_mod : (u p).val % r = p.val :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_mem).1).2
          have hv_mod : (v q).val % r = q.val :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv_mem).1).2
          let α := (u p).val / r
          let β := (v q).val / r
          have hu_eq : (u p).val = p.val + α * r := by
            have h := Nat.div_add_mod (u p).val r
            rw [hu_mod, mul_comm, add_comm] at h
            exact h.symm
          have hv_eq : (v q).val = q.val + β * r := by
            have h := Nat.div_add_mod (v q).val r
            rw [hv_mod, mul_comm, add_comm] at h
            exact h.symm
          let M : ℕ := if q.val < r - 1 then t + 1 else t
          have hMq_lt : q.val + M * r < m := by
            dsimp [M]
            split_ifs with hq_lt
            · omega
            · have hq_eq : q.val = r - 1 := by have := q.isLt; omega
              have htr : (t + 1) * r = t * r + r := by ring
              omega
          have hβ_le_M : β ≤ M := by
            by_contra! hgt
            have hge : (M + 1) * r ≤ β * r := Nat.mul_le_mul_right r hgt
            have hv_lt : (v q).val < m := (v q).isLt
            dsimp [M] at hge
            split_ifs at hge with hq_lt
            · have htr : (t + 1 + 1) * r = (t + 1) * r + r := by ring
              omega
            · have hq_eq : q.val = r - 1 := by have := q.isLt; omega
              omega
          let lowEmb : Fin α ↪ Fin m :=
            ⟨fun γ ↦ ⟨p.val + γ.val * r, by
                have hγ : γ.val * r < α * r := Nat.mul_lt_mul_of_pos_right γ.isLt (by omega)
                have hu_lt := (u p).isLt
                omega⟩,
              fun γ₁ γ₂ h ↦ Fin.ext (Nat.mul_right_cancel (by omega : 0 < r)
                (Nat.add_left_cancel (congrArg Fin.val h)))⟩
          have hlow_sub : Finset.univ.map lowEmb ⊆ J' ∩ Q p := by
            intro a ha
            rcases Finset.mem_map.mp ha with ⟨γ, -, rfl⟩
            have haQ : lowEmb γ ∈ Q p := hQ_mem_mk p γ.val _
            have ha_lt_u : lowEmb γ < u p := by
              change p.val + γ.val * r < (u p).val
              have hγ : γ.val * r < α * r := Nat.mul_lt_mul_of_pos_right γ.isLt (by omega)
              omega
            have haJ : lowEmb γ ∈ J' := by
              by_contra ha_notJ
              exact not_le_of_gt ha_lt_u
                (Finset.min'_le (Q p \ J') _ (Finset.mem_sdiff.mpr ⟨haQ, ha_notJ⟩))
            exact Finset.mem_inter.mpr ⟨haJ, haQ⟩
          let highEmb : Fin (M - β) ↪ Fin m :=
            ⟨fun δ ↦ ⟨q.val + (β + 1 + δ.val) * r, by
                have hδ : β + 1 + δ.val ≤ M := by have := δ.isLt; omega
                have hmul : (β + 1 + δ.val) * r ≤ M * r := Nat.mul_le_mul_right r hδ
                omega⟩,
              fun δ₁ δ₂ h ↦ Fin.ext (by
                have hmul := Nat.mul_right_cancel (by omega : 0 < r)
                  (Nat.add_left_cancel (congrArg Fin.val h))
                omega)⟩
          have hhigh_sub : Finset.univ.map highEmb ⊆ J' ∩ Q q := by
            intro a ha
            rcases Finset.mem_map.mp ha with ⟨δ, -, rfl⟩
            have haQ : highEmb δ ∈ Q q := hQ_mem_mk q (β + 1 + δ.val) _
            have hv_lt_a : v q < highEmb δ := by
              change (v q).val < q.val + (β + 1 + δ.val) * r
              have hmul : β * r < (β + 1 + δ.val) * r :=
                Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega
            have haJ : highEmb δ ∈ J' := by
              by_contra ha_notJ
              exact not_le_of_gt hv_lt_a
                (Finset.le_max' (Q q \ J') _ (Finset.mem_sdiff.mpr ⟨haQ, ha_notJ⟩))
            exact Finset.mem_inter.mpr ⟨haJ, haQ⟩
          have hdisj_pq : Disjoint (J' ∩ Q p) (J' ∩ Q q) := by
            rw [Finset.disjoint_left]
            intro a ha₁ ha₂
            have h₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₁).2).2
            have h₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂).2).2
            exact hpq (Fin.ext (h₁.symm.trans h₂))
          have hcard_sum : α + (M - β) ≤ t := by
            calc α + (M - β)
                = (Finset.univ.map lowEmb).card + (Finset.univ.map highEmb).card := by simp
              _ ≤ (J' ∩ Q p).card + (J' ∩ Q q).card :=
                  Nat.add_le_add (Finset.card_le_card hlow_sub) (Finset.card_le_card hhigh_sub)
              _ = ((J' ∩ Q p) ∪ (J' ∩ Q q)).card := (Finset.card_union_of_disjoint hdisj_pq).symm
              _ ≤ J'.card := Finset.card_le_card
                  (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
              _ ≤ t := hJ'_card
          have hlt_val : q.val + β * r < p.val + α * r := by
            rw [← hv_eq, ← hu_eq]
            exact hlt
          dsimp [M] at hcard_sum hβ_le_M
          split_ifs at hcard_sum hβ_le_M with hq_lt
          · have hp_lt : p.val < r := p.isLt
            have hβ_lt : β * r < (α + 1) * r := by
              have h1 : (α + 1) * r = r + α * r := by ring
              omega
            have hβ_le_α : β ≤ α := Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (by omega)).mp hβ_lt)
            omega
          · have hq_eq : q.val = r - 1 := by have := q.isLt; omega
            have hp_lt_q : p.val < r - 1 := by
              have hp_lt := p.isLt
              have hp_ne : p.val ≠ r - 1 := fun h ↦ hpq (Fin.ext (h.trans hq_eq.symm))
              omega
            have hβ_lt_α : β < α := (Nat.mul_lt_mul_right (by omega : 0 < r)).mp (by omega)
            omega
      have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let a_max : Fin m := Finset.univ.sup' huniv_ne u
      refine ⟨f (σ a_max), Set.mem_iInter.mpr fun i ↦ ?_⟩
      have hu_in : f (σ (u i)) ∈ f '' ((P i : Set (Fin m)) \ (J : Set (Fin m))) := by
        have hm_sdiff := Finset.mem_sdiff.mp (Finset.min'_mem (Q i \ J') (hne i))
        refine ⟨σ (u i), ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u i, hm_sdiff.1, rfl⟩), ?_⟩,
          rfl⟩
        intro hσJ
        exact hm_sdiff.2 (Finset.mem_map.mpr ⟨σ (u i), hσJ, by simp [u]⟩)
      have hv_in : f (σ (v i)) ∈ f '' ((P i : Set (Fin m)) \ (J : Set (Fin m))) := by
        have hm_sdiff := Finset.mem_sdiff.mp (Finset.max'_mem (Q i \ J') (hne i))
        refine ⟨σ (v i), ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v i, hm_sdiff.1, rfl⟩), ?_⟩,
          rfl⟩
        intro hσJ
        exact hm_sdiff.2 (Finset.mem_map.mpr ⟨σ (v i), hσJ, by simp [v]⟩)
      have hle_left : f (σ (u i)) 0 ≤ f (σ a_max) 0 :=
        hg_mono (Finset.le_sup' u (Finset.mem_univ i))
      have hle_right : f (σ a_max) 0 ≤ f (σ (v i)) 0 :=
        hg_mono ((Finset.sup'_le_iff huniv_ne u).mpr fun p _ ↦ huv p i)
      exact mem_convexHull_of_coordZero_mem_Icc hu_in hv_in hle_left hle_right

/-- Every finite point set `X : Finset (EuclideanSpace ℝ (Fin 1))` of cardinality at least
`r * (t + 2) - 1` (`1 ≤ r`) admits a `t`-tolerant `r`-partition. -/
theorem hasTolerantPartition_dim_one_of_card_ge (hr : 1 ≤ r)
    {X : Finset (EuclideanSpace ℝ (Fin 1))} (hcard : r * (t + 2) - 1 ≤ X.card) :
    HasTolerantPartition X r t := by
  let m := r * (t + 2) - 1
  obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := Finset.exists_subset_card_eq hcard
  let eX : Fin m ≃ X₀ := (Fin.castOrderIso hX₀_card).toEquiv.symm.trans X₀.equivFin.symm
  let emb : Fin m ↪ EuclideanSpace ℝ (Fin 1) :=
    ⟨fun j ↦ (eX j).val, fun i j hij ↦ eX.injective (Subtype.ext hij)⟩
  have hsub : Finset.univ.map emb ⊆ X := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, -, rfl⟩
    exact hX₀_sub (eX j).property
  exact (hasIndexedTolerantPartition_dim_one hr t emb).hasTolerantPartition_of_subset hr hsub

private lemma not_inter_convexHull_sdiff_of_eq_t_add_one
    {X : Finset (EuclideanSpace ℝ (Fin 1))} {A : Fin r → Finset (EuclideanSpace ℝ (Fin 1))}
    (hA : IsTolerantPartition X A t) {i₁ : Fin r} (i₂ : Fin r)
    (hc₁ : (A i₁).card = t + 1) {p₁ p₂ : EuclideanSpace ℝ (Fin 1)}
    (hp₁ : p₁ ∈ A i₁) (hp₂_bound : ∀ q ∈ A i₂, q 0 ≤ p₂ 0) (hlt : p₂ 0 < p₁ 0) :
    False := by
  classical
  let Y : Finset (EuclideanSpace ℝ (Fin 1)) := A i₁ \ {p₁}
  have hY_sub : Y ⊆ X := Finset.sdiff_subset.trans (hA.subset i₁)
  have hY_card : Y.card ≤ t := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp₁),
      Finset.card_singleton, hc₁]
    omega
  obtain ⟨z, hz⟩ := hA.inter_convexHull_finset_sdiff_nonempty hY_sub hY_card
  have hAi₁_sdiff : A i₁ \ Y = {p₁} := by
    ext q
    simp only [Y, Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not]
    exact ⟨fun ⟨hq, hqp⟩ ↦ hqp hq, fun h ↦ ⟨h.symm ▸ hp₁, fun _ ↦ h⟩⟩
  have hzi₁ := Set.mem_iInter.mp hz i₁
  rw [hAi₁_sdiff, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hzi₁
  have hsub_half :
      ((A i₂ \ Y : Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        {w | w 0 ≤ p₂ 0} :=
    fun q hq ↦ hp₂_bound q (Finset.mem_sdiff.mp (Finset.mem_coe.mp hq)).1
  have hconv_half : Convex ℝ {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ p₂ 0} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hw₁ hw₂ ⊢
    calc a * w₁ 0 + b * w₂ 0
        ≤ a * p₂ 0 + b * p₂ 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
      _ = (a + b) * p₂ 0 := (add_mul a b (p₂ 0)).symm
      _ = p₂ 0 := by rw [hab, one_mul]
  have hz_le : z 0 ≤ p₂ 0 := convexHull_min hsub_half hconv_half (Set.mem_iInter.mp hz i₂)
  subst hzi₁
  linarith

/-- Sharpness of the one-dimensional bound: for `2 ≤ r` and any `t : ℕ`, the
`(r * (t + 2) - 2)`-point set `PaperLib.EuclideanSpace.momentCurveFinset 1 (r * (t + 2) - 2)` in
`EuclideanSpace ℝ (Fin 1)` admits no `t`-tolerant `r`-partition. -/
theorem not_hasTolerantPartition_dim_one_pred (hr : 2 ≤ r) (t : ℕ) :
    ¬ HasTolerantPartition
        (PaperLib.EuclideanSpace.momentCurveFinset 1 (r * (t + 2) - 2)) r t := by
  set X := PaperLib.EuclideanSpace.momentCurveFinset 1 (r * (t + 2) - 2)
  rintro ⟨A, hA⟩
  have hX_card : X.card = r * (t + 1) + (r - 2) := by
    rw [PaperLib.EuclideanSpace.card_momentCurveFinset le_rfl]
    have h1 : r * (t + 2) = r * (t + 1) + r := by ring
    omega
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ (A i).card = t + 1)
  have hS_two : 2 ≤ S.card := by
    by_contra! hlt_two
    have hge_compl : ∀ i ∈ Sᶜ, t + 2 ≤ (A i).card := by
      intro i hi
      have hne_eq : (A i).card ≠ t + 1 := by simpa [S] using hi
      have hgt := hA.lt_card_part i
      omega
    have hsum_split : ∑ i ∈ S, (A i).card + ∑ i ∈ Sᶜ, (A i).card = X.card := by
      rw [Finset.sum_add_sum_compl, hA.sum_card_eq]
    have hsum_S : ∑ i ∈ S, (A i).card = S.card * (t + 1) := by
      calc ∑ i ∈ S, (A i).card = ∑ _i ∈ S, (t + 1) :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = S.card * (t + 1) := by simp
    have hsum_Sc : Sᶜ.card * (t + 2) ≤ ∑ i ∈ Sᶜ, (A i).card := by
      calc Sᶜ.card * (t + 2) = ∑ _i ∈ Sᶜ, (t + 2) := by simp
        _ ≤ ∑ i ∈ Sᶜ, (A i).card := Finset.sum_le_sum hge_compl
    have hcard_compl : S.card + Sᶜ.card = r := by simp [Finset.card_add_card_compl]
    have hexp : S.card * (t + 1) + Sᶜ.card * (t + 2) = r * (t + 1) + Sᶜ.card := by
      calc S.card * (t + 1) + Sᶜ.card * (t + 2)
          = (S.card + Sᶜ.card) * (t + 1) + Sᶜ.card := by ring
        _ = r * (t + 1) + Sᶜ.card := by rw [hcard_compl]
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hS_two
  have hc₁ : (A i₁).card = t + 1 := (Finset.mem_filter.mp hi₁).2
  have hc₂ : (A i₂).card = t + 1 := (Finset.mem_filter.mp hi₂).2
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ :=
    Finset.exists_max_image (A i₁) (fun p ↦ p 0) (hA.part_nonempty i₁)
  obtain ⟨p₂, hp₂_mem, hp₂_max⟩ :=
    Finset.exists_max_image (A i₂) (fun p ↦ p 0) (hA.part_nonempty i₂)
  have hp_ne : p₁ 0 ≠ p₂ 0 := by
    intro heq
    exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hp₁_mem
      (euclid_fin_one_ext heq ▸ hp₂_mem)
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · exact not_inter_convexHull_sdiff_of_eq_t_add_one hA i₁ hc₂ hp₂_mem hp₁_max hlt
  · exact not_inter_convexHull_sdiff_of_eq_t_add_one hA i₂ hc₁ hp₁_mem hp₂_max hgt

/-- Exact one-dimensional tolerated Tverberg number: for `1 ≤ r` and any `t : ℕ`,
`toleratedTverbergNumber 1 t r = r * (t + 2) - 1`. -/
theorem toleratedTverbergNumber_one_left (hr : 1 ≤ r) (t : ℕ) :
    toleratedTverbergNumber 1 t r = r * (t + 2) - 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [toleratedTverbergNumber_one_right le_rfl t]
    omega
  · refine le_antisymm
      (toleratedTverbergNumber_le_of_forall fun _ hcard ↦
        hasTolerantPartition_dim_one_of_card_ge hr hcard)
      ?_
    by_contra! hlt
    let X := PaperLib.EuclideanSpace.momentCurveFinset 1 (r * (t + 2) - 2)
    have hX_card : toleratedTverbergNumber 1 t r ≤ X.card := by
      rw [PaperLib.EuclideanSpace.card_momentCurveFinset le_rfl]
      have hr_mul : 2 ≤ r * (t + 2) := by nlinarith
      omega
    exact not_hasTolerantPartition_dim_one_pred hr2 t
      (hasTolerantPartition_of_toleratedTverbergNumber_le hr hX_card)

/-- Exact one-dimensional minimum tolerance formula: for `2 ≤ r` and any `n : ℕ`,
`minTolerance n 1 r = (n + 1) / r - 2`. -/
theorem minTolerance_one_eq (hr : 2 ≤ r) (n : ℕ) :
    minTolerance n 1 r = (n + 1) / r - 2 := by
  have hr1 : 1 ≤ r := by omega
  refine le_antisymm ?_ ?_
  · by_cases hzero : minTolerance n 1 r = 0
    · simp [hzero]
    · have hpos : 0 < minTolerance n 1 r := Nat.pos_of_ne_zero hzero
      have hle : toleratedTverbergNumber 1 (minTolerance n 1 r) r ≤ n :=
        (toleratedTverbergNumber_le_iff_le_minTolerance le_rfl hr1 hpos).mpr le_rfl
      rw [toleratedTverbergNumber_one_left hr1] at hle
      have hmul : (minTolerance n 1 r + 2) * r ≤ n + 1 := by
        have hpos_mul : 1 ≤ r * (minTolerance n 1 r + 2) := by nlinarith
        rw [mul_comm]
        omega
      have hdiv : minTolerance n 1 r + 2 ≤ (n + 1) / r :=
        (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hmul
      omega
  · by_cases hlt : (n + 1) / r ≤ 2
    · omega
    · push Not at hlt
      have hpos : 0 < (n + 1) / r - 2 := by omega
      refine (toleratedTverbergNumber_le_iff_le_minTolerance le_rfl hr1 hpos).mp ?_
      rw [toleratedTverbergNumber_one_left hr1]
      have hmul : ((n + 1) / r) * r ≤ n + 1 := Nat.div_mul_le_self (n + 1) r
      have hrew : r * ((n + 1) / r - 2 + 2) = ((n + 1) / r) * r := by
        rw [Nat.sub_add_cancel hlt.le, mul_comm]
      omega

/-- Unconditional one-dimensional Soberón–Strausz bound: for `2 ≤ r` and any `t : ℕ`,
`toleratedTverbergNumber 1 t r ≤ (r - 1) * (t + 1) * (1 + 1) + 1`. -/
theorem toleratedTverbergNumber_one_le_soberonStrausz (hr : 2 ≤ r) (t : ℕ) :
    toleratedTverbergNumber 1 t r ≤ (r - 1) * (t + 1) * (1 + 1) + 1 := by
  rw [toleratedTverbergNumber_one_left (by omega)]
  have hmul : r * t ≤ 2 * (r - 1) * t := Nat.mul_le_mul_right t (by omega)
  have hrhs : (r - 1) * (t + 1) * (1 + 1) + 1 = 2 * (r - 1) * t + 2 * r - 1 := by
    have h1 : (r - 1) * (t + 1) * (1 + 1) = 2 * (r - 1) * t + 2 * (r - 1) := by ring
    omega
  have hlhs : r * (t + 2) - 1 = r * t + 2 * r - 1 := by
    have h1 : r * (t + 2) = r * t + 2 * r := by ring
    omega
  omega

end MulzerSteinDimOne

end Convex
