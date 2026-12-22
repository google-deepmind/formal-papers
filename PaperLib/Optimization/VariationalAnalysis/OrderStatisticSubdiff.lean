/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

/-!
# Majorization Orbits and Subdifferentials of Order-Statistic Functions

This module establishes two reusable bridges in finite-dimensional variational and convex analysis:

1. **Majorization and permutation-orbit convex hulls**: equivalence between `TauCeti.MajorizedBy`
   and membership in the convex hull of the coordinate-permutation orbit (both on `Fin r → ℝ` and
   on `EuclideanSpace ℝ (Fin r)`), together with a block / stabilizer-orbit majorization
   characterization for `stabPerm x := {σ : Equiv.Perm (Fin r) | x ∘ σ = x}`.
2. **The $k$-th largest coordinate function and its generalized subdifferentials**: the
   order-statistic functional `kthLargest k u := TauCeti.decSort u.ofLp k` on
   `EuclideanSpace ℝ (Fin r)`, its permutation invariance and `1`-Lipschitz continuity, the active
   index-set decomposition (`activeEqIdx`, `activeGtIdx`, `activeGeIdx`, `activeCount`), and exact
   formulas for its Clarke generalized gradient, Fréchet subdifferential, and Mordukhovich limiting
   subdifferential.
3. **Nontrivial witnesses**: concrete `Fin 2` and `Fin 3` witnesses separating the Fréchet,
   limiting, and Clarke subdifferentials of `kthLargest` as well as verifying stabilizer-orbit
   membership.

## Main declarations

- `VariationalAnalysis.convex_majorizedBy`,
  `VariationalAnalysis.majorizedBy_iff_mem_convexHull_perm`,
  `VariationalAnalysis.majorizedBy_iff_mem_convexHull_perm_euclideanSpace`,
  `VariationalAnalysis.stabPerm`,
  `VariationalAnalysis.mem_convexHull_stabilizer_of_block_majorized`,
  `VariationalAnalysis.mem_convexHull_stabilizer_iff_block_majorized`,
  `VariationalAnalysis.mem_convexHull_stabilizer_of_block_majorized_euclideanSpace`,
  `VariationalAnalysis.mem_convexHull_stabilizer_iff_block_majorized_euclideanSpace`.
- `VariationalAnalysis.kthLargest`, `VariationalAnalysis.kthLargest_comp_perm`,
  `VariationalAnalysis.kthLargest_mono`, `VariationalAnalysis.lipschitzWith_one_kthLargest`.
- `VariationalAnalysis.activeEqIdx`, `VariationalAnalysis.activeGtIdx`,
  `VariationalAnalysis.activeGeIdx`, `VariationalAnalysis.activeCount`,
  `VariationalAnalysis.activeGtIdx_card_le`, `VariationalAnalysis.lt_activeGeIdx_card`,
  `VariationalAnalysis.one_le_activeCount`, `VariationalAnalysis.activeEqIdx_nonempty`.
- `VariationalAnalysis.clarkeGradSubdiff_kthLargest`,
  `VariationalAnalysis.clarkeGradSubdiff_kthLargest_eq_convexHull`,
  `VariationalAnalysis.frechetSubdiff_kthLargest`,
  `VariationalAnalysis.limitingSubdiff_kthLargest`.
- `VariationalAnalysis.frechetSubdiff_kthLargest_fin2_one_eq_empty`,
  `VariationalAnalysis.limitingSubdiff_kthLargest_fin2_one_witness`,
  `VariationalAnalysis.clarkeGradSubdiff_kthLargest_fin2_one_witness`,
  `VariationalAnalysis.frechetSubdiff_kthLargest_fin2_zero_witness`,
  `VariationalAnalysis.exists_nontrivial_stabilizer_block_majorized`.
-/

@[expose] public section

open Filter Function
open scoped Topology NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### 1. Majorization and Permutation-Orbit Convex Hulls -/

section MajorizationConvexHull

private lemma card_filter_fin_lt {r m : ℕ} (hm : m ≤ r) :
    (Finset.univ.filter fun i : Fin r ↦ i.val < m).card = m := by
  have hbij : (Finset.univ.filter fun i : Fin r ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma prefixSum_decSort_eq_exists_sum {r m : ℕ} (hm : m ≤ r) (z : Fin r → ℝ) :
    ∃ S : Finset (Fin r), S.card = m ∧ TauCeti.prefixSum m (TauCeti.decSort z) = ∑ i ∈ S, z i := by
  refine ⟨(Finset.univ.filter fun i : Fin r ↦ i.val < m).map (Tuple.sortDesc z).toEmbedding,
    by rw [Finset.card_map, card_filter_fin_lt hm], ?_⟩
  rw [TauCeti.prefixSum_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

private def compPermLinearMap {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun u := u ∘ τ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma comp_perm_mem_convexHull_perm {r : ℕ} {v u : Fin r → ℝ}
    (hu : u ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ))
    (τ : Equiv.Perm (Fin r)) :
    u ∘ τ ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) := by
  have himg : compPermLinearMap τ '' convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) ⊆
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) := by
    rw [LinearMap.image_convexHull]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ * τ, rfl⟩
  exact himg ⟨u, hu, rfl⟩

/-- The set of real tuples majorized by a fixed tuple `v : Fin r → ℝ` is convex. -/
theorem convex_majorizedBy {r : ℕ} (v : Fin r → ℝ) :
    Convex ℝ {u : Fin r → ℝ | TauCeti.MajorizedBy u v} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq] at hu₁ hu₂ ⊢
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
  · rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort v)]
    obtain ⟨S, hScard, hS⟩ := prefixSum_decSort_eq_exists_sum (min_le_right k r) (a • u₁ + b • u₂)
    rw [hS]
    have hsum : ∑ i ∈ S, (a • u₁ + b • u₂) i =
        a * ∑ i ∈ S, u₁ i + b * ∑ i ∈ S, u₂ i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ i ∈ S, u₁ i ≤ TauCeti.prefixSum (min k r) (TauCeti.decSort v) :=
      (hScard ▸ TauCeti.sum_le_prefixSum_decSort u₁ S).trans
        (TauCeti.weaklySubmajorizedBy_def.mp hu₁.1 (min k r))
    have h2 : ∑ i ∈ S, u₂ i ≤ TauCeti.prefixSum (min k r) (TauCeti.decSort v) :=
      (hScard ▸ TauCeti.sum_le_prefixSum_decSort u₂ S).trans
        (TauCeti.weaklySubmajorizedBy_def.mp hu₂.1 (min k r))
    calc ∑ i ∈ S, (a • u₁ + b • u₂) i
        = a * ∑ i ∈ S, u₁ i + b * ∑ i ∈ S, u₂ i := hsum
      _ ≤ a * TauCeti.prefixSum (min k r) (TauCeti.decSort v) +
            b * TauCeti.prefixSum (min k r) (TauCeti.decSort v) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = TauCeti.prefixSum (min k r) (TauCeti.decSort v) := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu₁.2, hu₂.2, ← add_mul, hab, one_mul]

/-- **Hardy–Littlewood–Pólya / Rado permutation-orbit characterization of majorization**:
a tuple `u : Fin r → ℝ` is majorized by `v : Fin r → ℝ` if and only if `u` lies in the convex hull
of the coordinate-permutation orbit `{v ∘ σ | σ : Equiv.Perm (Fin r)}`. -/
theorem majorizedBy_iff_mem_convexHull_perm {r : ℕ} {u v : Fin r → ℝ} :
    TauCeti.MajorizedBy u v ↔
      u ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) := by
  constructor
  · intro huv
    set K : Set (Fin r → ℝ) := convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ)
    have hK_rh : ∀ x ∈ K, ∀ (i j : Fin r) (δ : ℝ),
        0 ≤ δ → δ ≤ x i - x j → TauCeti.robinHood x i j δ ∈ K :=
      fun x hx i j δ hδ hδ' ↦ (convex_convexHull ℝ _).robinHood_mem hx
        (comp_perm_mem_convexHull_perm hx (Equiv.swap i j)) hδ hδ'
    have hv_mem : TauCeti.decSort v ∈ K :=
      subset_convexHull ℝ _ ⟨Tuple.sortDesc v, (TauCeti.decSort_eq_comp_sortDesc v).symm⟩
    have hu_dec : TauCeti.decSort u ∈ K :=
      TauCeti.mem_of_prefixSum_le_of_sum_eq hK_rh hv_mem (TauCeti.decSort_antitone u)
        (TauCeti.weaklySubmajorizedBy_def.mp huv.weaklySubmajorizedBy) (by simp [huv.sum_eq])
    have hu_eq : u = TauCeti.decSort u ∘ (Tuple.sortDesc u).symm := by
      ext i; simp [TauCeti.decSort_eq_comp_sortDesc]
    rw [hu_eq]
    exact comp_perm_mem_convexHull_perm hu_dec (Tuple.sortDesc u).symm
  · intro hu
    have hsub : convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) ⊆
        {w : Fin r → ℝ | TauCeti.MajorizedBy w v} := by
      refine convexHull_min ?_ (convex_majorizedBy v)
      rintro _ ⟨σ, rfl⟩
      exact (TauCeti.MajorizedBy.refl v).comp_perm_left σ
    exact hsub hu

/-- Euclidean-space version of `majorizedBy_iff_mem_convexHull_perm`: `u.ofLp` is majorized by
`v.ofLp` if and only if `u` lies in the convex hull of the coordinate-permutation orbit of `v` in
`EuclideanSpace ℝ (Fin r)`. -/
theorem majorizedBy_iff_mem_convexHull_perm_euclideanSpace {r : ℕ}
    {u v : EuclideanSpace ℝ (Fin r)} :
    TauCeti.MajorizedBy u.ofLp v.ofLp ↔
      u ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ WithLp.toLp 2 (v.ofLp ∘ σ)) := by
  rw [majorizedBy_iff_mem_convexHull_perm]
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have hrange : (Set.range fun σ : Equiv.Perm (Fin r) ↦ WithLp.toLp 2 (v.ofLp ∘ σ)) =
      e.toLinearMap '' Set.range (fun σ : Equiv.Perm (Fin r) ↦ v.ofLp ∘ σ) := by
    ext w
    simp only [Set.mem_range, Set.mem_image, e]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨v.ofLp ∘ σ, ⟨σ, rfl⟩, hσ⟩, fun ⟨_, ⟨σ, rfl⟩, h⟩ ↦ ⟨σ, h⟩⟩
  rw [hrange, ← LinearMap.image_convexHull]
  exact ⟨fun hu ↦ ⟨u.ofLp, hu, rfl⟩, fun ⟨w, hw, hwu⟩ ↦ by rwa [← congrArg WithLp.ofLp hwu]⟩

/-- The coordinate-stabilizer permutation set of `x : Fin r → ℝ`, consisting of all permutations
`σ : Equiv.Perm (Fin r)` satisfying `x ∘ σ = x`. -/
def stabPerm {r : ℕ} (x : Fin r → ℝ) : Set (Equiv.Perm (Fin r)) :=
  {σ : Equiv.Perm (Fin r) | x ∘ σ = x}

/-- Definitional unfolding of `VariationalAnalysis.stabPerm`. -/
theorem stabPerm_def {r : ℕ} (x : Fin r → ℝ) :
    stabPerm x = {σ : Equiv.Perm (Fin r) | x ∘ σ = x} := rfl

/-- Membership characterization for `VariationalAnalysis.stabPerm`. -/
@[simp, grind =]
theorem mem_stabPerm_iff {r : ℕ} {x : Fin r → ℝ} {σ : Equiv.Perm (Fin r)} :
    σ ∈ stabPerm x ↔ x ∘ σ = x := Iff.rfl

private lemma exists_perm_weights_of_majorizedBy {r : ℕ} {u v : Fin r → ℝ} (B : Finset (Fin r))
    (e : Fin B.card ≃ {i : Fin r // i ∈ B})
    (hmaj : TauCeti.MajorizedBy (fun j ↦ u (e j).val) (fun j ↦ v (e j).val)) :
    ∃ w : Equiv.Perm {i : Fin r // i ∈ B} → ℝ,
      (∀ τ, 0 ≤ w τ) ∧ ∑ τ, w τ = 1 ∧
      ∀ i : {i : Fin r // i ∈ B}, ∑ τ, w τ * v (τ i).val = u i.val := by
  classical
  have hmem := majorizedBy_iff_mem_convexHull_perm.mp hmaj
  rw [_root_.convexHull_eq] at hmem
  obtain ⟨ι, t, c, z, hc_nn, hc_sum, hz_mem, hcomb⟩ := hmem
  have hσ_ex : ∀ p : ι, p ∈ t → ∃ σ : Equiv.Perm (Fin B.card), (fun j ↦ v (e j).val) ∘ σ = z p :=
    fun p hp ↦ hz_mem p hp
  let σOf : ι → Equiv.Perm (Fin B.card) := fun p ↦
    if hp : p ∈ t then (hσ_ex p hp).choose else 1
  have hσ_spec : ∀ p ∈ t, (fun j ↦ v (e j).val) ∘ σOf p = z p := fun p hp ↦ by
    simp only [σOf, hp, ↓reduceDIte]
    exact (hσ_ex p hp).choose_spec
  let τOf : ι → Equiv.Perm {i : Fin r // i ∈ B} := fun p ↦ e.symm.trans ((σOf p).trans e)
  let w : Equiv.Perm {i : Fin r // i ∈ B} → ℝ := fun τ ↦ ∑ p ∈ t with τOf p = τ, c p
  refine ⟨w, fun τ ↦ Finset.sum_nonneg fun p hp ↦ hc_nn p (Finset.mem_filter.mp hp).1,
    ?_, fun i ↦ ?_⟩
  · have hpart := Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ)
      (g := τOf) (f := c) (fun _ _ ↦ Finset.mem_univ _)
    simpa only [w, hc_sum] using hpart
  · have hcoord := congrFun hcomb (e.symm i)
    rw [t.centerMass_eq_of_sum_1 z hc_sum] at hcoord
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at hcoord
    rw [← hcoord]
    have hstep : ∀ τ : Equiv.Perm {i : Fin r // i ∈ B},
        w τ * v (τ i).val = ∑ p ∈ t with τOf p = τ, c p * v (τOf p i).val := fun τ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    simp_rw [hstep]
    rw [Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ)
      (g := τOf) (f := fun p ↦ c p * v (τOf p i).val) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hz_eq := congrFun (hσ_spec p hp) (e.symm i)
    simp only [Function.comp_apply] at hz_eq
    simp only [τOf, Equiv.trans_apply, hz_eq]

/-- **Block / stabilizer-orbit majorization**: if `u` is majorized by `v` on each level-set block
`{i | x i = a}` of `x`, then `u` lies in the convex hull of the stabilizer orbit
`{v ∘ σ | σ ∈ stabPerm x}`. -/
theorem mem_convexHull_stabilizer_of_block_majorized {r : ℕ} {x u v : Fin r → ℝ}
    (hblock : ∀ a : ℝ, ∃ e : Fin (Finset.univ.filter fun i : Fin r ↦ x i = a).card ≃
        {i : Fin r // i ∈ Finset.univ.filter fun i : Fin r ↦ x i = a},
      TauCeti.MajorizedBy (fun j ↦ u (e j).val) (fun j ↦ v (e j).val)) :
    u ∈ convexHull ℝ ((fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) '' stabPerm x) := by
  classical
  let B : ℝ → Finset (Fin r) := fun a ↦ Finset.univ.filter fun i : Fin r ↦ x i = a
  let S : Finset ℝ := Finset.univ.image x
  have hex_w : ∀ a : ℝ, ∃ w : Equiv.Perm {i : Fin r // i ∈ B a} → ℝ,
      (∀ τ, 0 ≤ w τ) ∧ ∑ τ, w τ = 1 ∧
          ∀ i : {i : Fin r // i ∈ B a}, ∑ τ, w τ * v (τ i).val = u i.val :=
    fun a ↦ let ⟨e, hmaj⟩ := hblock a; exists_perm_weights_of_majorizedBy (B a) e hmaj
  choose w hw_nn hw_sum hw_eval using hex_w
  let P := ∀ a : S, Equiv.Perm {i : Fin r // i ∈ B a.val}
  have hxS : ∀ i : Fin r, x i ∈ S := fun i ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hiB : ∀ i : Fin r, i ∈ B (x i) := fun i ↦ by simp [B]
  have hsymm_cast : ∀ (π : P) {a₁ a₂ : S} (ha : a₁ = a₂)
      (j₁ : {i : Fin r // i ∈ B a₁.val}) (j₂ : {i : Fin r // i ∈ B a₂.val}),
      j₁.val = j₂.val → ((π a₁).symm j₁).val = ((π a₂).symm j₂).val := by
    rintro π a _ rfl j₁ j₂ h; congr 2; exact Subtype.ext h
  have hfwd_cast : ∀ (π : P) {a₁ a₂ : S} (ha : a₁ = a₂)
      (j₁ : {i : Fin r // i ∈ B a₁.val}) (j₂ : {i : Fin r // i ∈ B a₂.val}),
      j₁.val = j₂.val → ((π a₁) j₁).val = ((π a₂) j₂).val := by
    rintro π a _ rfl j₁ j₂ h; congr 2; exact Subtype.ext h
  let assemble : P → Equiv.Perm (Fin r) := fun π ↦
    { toFun := fun i ↦ (π ⟨x i, hxS i⟩ ⟨i, hiB i⟩).val
      invFun := fun i ↦ ((π ⟨x i, hxS i⟩).symm ⟨i, hiB i⟩).val
      left_inv := fun i ↦ by
        dsimp only
        set k := (π ⟨x i, hxS i⟩ ⟨i, hiB i⟩).val
        have hxeq : x k = x i := (Finset.mem_filter.mp (π ⟨x i, hxS i⟩ ⟨i, hiB i⟩).property).2
        have ha : (⟨x k, hxS k⟩ : S) = ⟨x i, hxS i⟩ := Subtype.ext hxeq
        exact (hsymm_cast π ha ⟨k, hiB k⟩ (π ⟨x i, hxS i⟩ ⟨i, hiB i⟩) rfl).trans (by simp)
      right_inv := fun i ↦ by
        dsimp only
        set k := ((π ⟨x i, hxS i⟩).symm ⟨i, hiB i⟩).val
        have hxeq : x k = x i :=
            (Finset.mem_filter.mp ((π ⟨x i, hxS i⟩).symm ⟨i, hiB i⟩).property).2
        have ha : (⟨x k, hxS k⟩ : S) = ⟨x i, hxS i⟩ := Subtype.ext hxeq
        exact (hfwd_cast π ha ⟨k, hiB k⟩ ((π ⟨x i, hxS i⟩).symm ⟨i, hiB i⟩) rfl).trans (by simp) }
  have hassemble_stab : ∀ π : P, assemble π ∈ stabPerm x := fun π ↦ by
    ext i
    exact (Finset.mem_filter.mp (π ⟨x i, hxS i⟩ ⟨i, hiB i⟩).property).2
  let W : P → ℝ := fun π ↦ ∏ a : S, w a.val (π a)
  have hW_nn : ∀ π : P, 0 ≤ W π := fun π ↦ Finset.prod_nonneg fun a _ ↦ hw_nn a.val (π a)
  have hW_sum : ∑ π : P, W π = 1 := by
    have hps := Fintype.prod_sum (fun (a : S)
        (τ : Equiv.Perm {i : Fin r // i ∈ B a.val}) ↦ w a.val τ)
    simp only [hw_sum, Finset.prod_const_one] at hps
    exact hps.symm
  have hW_comb : ∑ π : P, W π • (v ∘ assemble π) = u := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    let a₀ : S := ⟨x i, hxS i⟩
    let i₀ : {j : Fin r // j ∈ B a₀.val} := ⟨i, hiB i⟩
    let f : ∀ a : S, Equiv.Perm {j : Fin r // j ∈ B a.val} → ℝ := fun a τ ↦
      if h : a = a₀ then w a.val τ * v (τ (h ▸ i₀)).val else w a.val τ
    have hprod_eq : ∀ π : P, W π * v (assemble π i) = ∏ a : S, f a (π a) := fun π ↦ by
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset S) (fun a ↦ f a (π a))
        (Finset.mem_univ a₀)
      have hsplitW := Finset.mul_prod_erase (Finset.univ : Finset S) (fun a ↦ w a.val (π a))
        (Finset.mem_univ a₀)
      rw [← hsplit]
      have herase : ∏ a ∈ Finset.univ.erase a₀, f a (π a) =
          ∏ a ∈ Finset.univ.erase a₀, w a.val (π a) :=
        Finset.prod_congr rfl fun a ha ↦ by simp [f, (Finset.mem_erase.mp ha).1]
      rw [herase]
      simp only [f, ↓reduceDIte, W]
      rw [← hsplitW]
      change (w a₀.val (π a₀) * ∏ a ∈ Finset.univ.erase a₀, w a.val (π a)) * v (π a₀ i₀).val =
        w a₀.val (π a₀) * v (π a₀ i₀).val * ∏ a ∈ Finset.univ.erase a₀, w a.val (π a)
      ring
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum f]
    have hval : ∀ a : S, ∑ τ, f a τ = if a = a₀ then u i else 1 := fun a ↦ by
      by_cases h : a = a₀
      · subst h; simp only [f, ↓reduceDIte, ↓reduceIte]; exact hw_eval a₀.val i₀
      · simp only [f, h, ↓reduceDIte, ↓reduceIte]; exact hw_sum a.val
    simp_rw [hval]
    simp [Finset.prod_ite_eq']
  have hmem_comb : ∑ π : P, W π • (v ∘ assemble π) ∈
      convexHull ℝ ((fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) '' stabPerm x) :=
    (convex_convexHull ℝ _).sum_mem (fun π _ ↦ hW_nn π) hW_sum fun π _ ↦
      subset_convexHull ℝ _ ⟨assemble π, hassemble_stab π, rfl⟩
  rwa [hW_comb] at hmem_comb

/-- Exact equivalence between membership in the convex hull of the stabilizer orbit
`{v ∘ σ | σ ∈ stabPerm x}` and blockwise majorization on every level set of `x`. -/
theorem mem_convexHull_stabilizer_iff_block_majorized {r : ℕ} {x u v : Fin r → ℝ} :
    u ∈ convexHull ℝ ((fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) '' stabPerm x) ↔
      ∀ (a : ℝ) (e : Fin (Finset.univ.filter fun i : Fin r ↦ x i = a).card ≃
          {i : Fin r // i ∈ Finset.univ.filter fun i : Fin r ↦ x i = a}),
        TauCeti.MajorizedBy (fun j ↦ u (e j).val) (fun j ↦ v (e j).val) := by
  constructor
  · intro hu a e
    let B := Finset.univ.filter fun i : Fin r ↦ x i = a
    let res : (Fin r → ℝ) →ₗ[ℝ] (Fin B.card → ℝ) :=
      { toFun := fun w j ↦ w (e j).val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hconv : Convex ℝ {w : Fin r → ℝ | TauCeti.MajorizedBy (res w) (res v)} :=
      (convex_majorizedBy (res v)).linear_preimage res
    have hsub : convexHull ℝ ((fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) '' stabPerm x) ⊆
        {w : Fin r → ℝ | TauCeti.MajorizedBy (res w) (res v)} := by
      refine convexHull_min ?_ hconv
      rintro _ ⟨σ, hσ, rfl⟩
      have hB_inv : ∀ i : Fin r, i ∈ B → σ i ∈ B := fun i hi ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [Function.comp_apply, hi] using congrFun (mem_stabPerm_iff.mp hσ) i
      have hB_inv_symm : ∀ i : Fin r, i ∈ B → σ.symm i ∈ B := fun i hi ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [Function.comp_apply, hi] using (congrFun (mem_stabPerm_iff.mp hσ) (σ.symm i)).symm
      let σB : Equiv.Perm {i : Fin r // i ∈ B} :=
        { toFun := fun i ↦ ⟨σ i.val, hB_inv i.val i.property⟩
          invFun := fun i ↦ ⟨σ.symm i.val, hB_inv_symm i.val i.property⟩
          left_inv := fun i ↦ Subtype.ext (σ.symm_apply_apply i.val)
          right_inv := fun i ↦ Subtype.ext (σ.apply_symm_apply i.val) }
      let τ : Equiv.Perm (Fin B.card) := e.trans (σB.trans e.symm)
      have hEq : res (v ∘ σ) = res v ∘ τ := by ext j; simp [res, τ, σB]
      rw [Set.mem_ofPred_eq, hEq]
      exact (TauCeti.MajorizedBy.refl (res v)).comp_perm_left τ
    exact hsub hu
  · intro hblock
    exact mem_convexHull_stabilizer_of_block_majorized fun a ↦
      ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm, hblock a _⟩

/-- Euclidean-space version of `mem_convexHull_stabilizer_of_block_majorized`. -/
theorem mem_convexHull_stabilizer_of_block_majorized_euclideanSpace {r : ℕ}
    {x u v : EuclideanSpace ℝ (Fin r)}
    (hblock : ∀ a : ℝ, ∃ e : Fin (Finset.univ.filter fun i : Fin r ↦ x.ofLp i = a).card ≃
        {i : Fin r // i ∈ Finset.univ.filter fun i : Fin r ↦ x.ofLp i = a},
      TauCeti.MajorizedBy (fun j ↦ u.ofLp (e j).val) (fun j ↦ v.ofLp (e j).val)) :
    u ∈ convexHull ℝ
      ((fun σ : Equiv.Perm (Fin r) ↦ WithLp.toLp 2 (v.ofLp ∘ σ)) '' stabPerm x.ofLp) := by
  have hu := mem_convexHull_stabilizer_of_block_majorized hblock
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have himg : ((fun σ : Equiv.Perm (Fin r) ↦ WithLp.toLp 2 (v.ofLp ∘ σ)) '' stabPerm x.ofLp) =
      e.toLinearMap '' ((fun σ : Equiv.Perm (Fin r) ↦ v.ofLp ∘ σ) '' stabPerm x.ofLp) := by
    ext w
    simp only [Set.mem_image, e]
    exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨v.ofLp ∘ σ, ⟨σ, hσ, rfl⟩, h⟩,
      fun ⟨_, ⟨σ, hσ, rfl⟩, h⟩ ↦ ⟨σ, hσ, h⟩⟩
  rw [himg, ← LinearMap.image_convexHull]
  exact ⟨u.ofLp, hu, rfl⟩

/-- Euclidean-space exact equivalence between stabilizer-orbit convex-hull membership and
blockwise majorization. -/
theorem mem_convexHull_stabilizer_iff_block_majorized_euclideanSpace {r : ℕ}
    {x u v : EuclideanSpace ℝ (Fin r)} :
    u ∈ convexHull ℝ
      ((fun σ : Equiv.Perm (Fin r) ↦ WithLp.toLp 2 (v.ofLp ∘ σ)) '' stabPerm x.ofLp) ↔
      ∀ (a : ℝ) (e : Fin (Finset.univ.filter fun i : Fin r ↦ x.ofLp i = a).card ≃
          {i : Fin r // i ∈ Finset.univ.filter fun i : Fin r ↦ x.ofLp i = a}),
        TauCeti.MajorizedBy (fun j ↦ u.ofLp (e j).val) (fun j ↦ v.ofLp (e j).val) := by
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have himg : ((fun σ : Equiv.Perm (Fin r) ↦ WithLp.toLp 2 (v.ofLp ∘ σ)) '' stabPerm x.ofLp) =
      e.toLinearMap '' ((fun σ : Equiv.Perm (Fin r) ↦ v.ofLp ∘ σ) '' stabPerm x.ofLp) := by
    ext w
    simp only [Set.mem_image, e]
    exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨v.ofLp ∘ σ, ⟨σ, hσ, rfl⟩, h⟩,
      fun ⟨_, ⟨σ, hσ, rfl⟩, h⟩ ↦ ⟨σ, hσ, h⟩⟩
  rw [himg, ← LinearMap.image_convexHull, ← mem_convexHull_stabilizer_iff_block_majorized]
  exact ⟨fun ⟨w, hw, hwu⟩ ↦ by rwa [← congrArg WithLp.ofLp hwu], fun hu ↦ ⟨u.ofLp, hu, rfl⟩⟩

end MajorizationConvexHull

/-! ### 2. The $k$-th Largest Coordinate Function and Active Index Sets -/

section OrderStatisticBasic

variable {r : ℕ}

/-- The `k`-th largest coordinate function on `EuclideanSpace ℝ (Fin r)` (0-indexed: `k.val = 0`
returns the maximum coordinate). -/
noncomputable def kthLargest (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) : ℝ :=
  TauCeti.decSort u.ofLp k

/-- Definitional unfolding of `VariationalAnalysis.kthLargest`. -/
theorem kthLargest_def (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    kthLargest k u = TauCeti.decSort u.ofLp k := rfl

/-- `kthLargest k` is invariant under coordinate permutations. -/
@[simp, grind =]
theorem kthLargest_comp_perm (k : Fin r) (u : EuclideanSpace ℝ (Fin r))
    (σ : Equiv.Perm (Fin r)) :
    kthLargest k (WithLp.toLp 2 (u.ofLp ∘ σ)) = kthLargest k u := by
  simp only [kthLargest_def, TauCeti.decSort_comp_perm]

/-- `kthLargest k` is coordinatewise monotone. -/
theorem kthLargest_mono (k : Fin r) {u v : EuclideanSpace ℝ (Fin r)}
    (h : ∀ i, u.ofLp i ≤ v.ofLp i) :
    kthLargest k u ≤ kthLargest k v :=
  TauCeti.decSort_mono h k

/-- `kthLargest k` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin r)`. -/
theorem lipschitzWith_one_kthLargest (k : Fin r) : LipschitzWith 1 (kthLargest k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have hcoord : ∀ i : Fin r, |u.ofLp i - v.ofLp i| ≤ ‖u - v‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
  have hadd : ∀ (x : Fin r → ℝ) (c : ℝ),
      TauCeti.decSort (fun i ↦ x i + c) k = TauCeti.decSort x k + c := fun x c ↦
    congrFun (TauCeti.decSort_comp_monotone (f := fun a : ℝ ↦ a + c)
      (fun a b hab ↦ add_le_add_left hab c) x) k
  have h1 : kthLargest k u ≤ kthLargest k v + ‖u - v‖ := by
    rw [kthLargest_def, kthLargest_def, ← hadd v.ofLp ‖u - v‖]
    exact TauCeti.decSort_mono (fun i ↦ by linarith [(abs_le.mp (hcoord i)).2]) k
  have h2 : kthLargest k v ≤ kthLargest k u + ‖u - v‖ := by
    rw [kthLargest_def, kthLargest_def, ← hadd u.ofLp ‖u - v‖]
    exact TauCeti.decSort_mono (fun i ↦ by linarith [(abs_le.mp (hcoord i)).1]) k
  exact ⟨by linarith, by linarith⟩

/-- Indices where the coordinates of `u` attain `kthLargest k u`. -/
noncomputable def activeEqIdx (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ u.ofLp i = kthLargest k u

/-- Definitional unfolding of `VariationalAnalysis.activeEqIdx`. -/
theorem activeEqIdx_def (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    activeEqIdx k u = Finset.univ.filter fun i ↦ u.ofLp i = kthLargest k u := rfl

/-- Membership characterization for `VariationalAnalysis.activeEqIdx`. -/
@[simp, grind =]
theorem mem_activeEqIdx_iff {k : Fin r} {u : EuclideanSpace ℝ (Fin r)} {i : Fin r} :
    i ∈ activeEqIdx k u ↔ u.ofLp i = kthLargest k u := by
  simp [activeEqIdx_def]

/-- Indices where the coordinates of `u` strictly exceed `kthLargest k u`. -/
noncomputable def activeGtIdx (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ kthLargest k u < u.ofLp i

/-- Definitional unfolding of `VariationalAnalysis.activeGtIdx`. -/
theorem activeGtIdx_def (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    activeGtIdx k u = Finset.univ.filter fun i ↦ kthLargest k u < u.ofLp i := rfl

/-- Membership characterization for `VariationalAnalysis.activeGtIdx`. -/
@[simp, grind =]
theorem mem_activeGtIdx_iff {k : Fin r} {u : EuclideanSpace ℝ (Fin r)} {i : Fin r} :
    i ∈ activeGtIdx k u ↔ kthLargest k u < u.ofLp i := by
  simp [activeGtIdx_def]

/-- Indices where the coordinates of `u` are at least `kthLargest k u`. -/
noncomputable def activeGeIdx (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ kthLargest k u ≤ u.ofLp i

/-- Definitional unfolding of `VariationalAnalysis.activeGeIdx`. -/
theorem activeGeIdx_def (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    activeGeIdx k u = Finset.univ.filter fun i ↦ kthLargest k u ≤ u.ofLp i := rfl

/-- Membership characterization for `VariationalAnalysis.activeGeIdx`. -/
@[simp, grind =]
theorem mem_activeGeIdx_iff {k : Fin r} {u : EuclideanSpace ℝ (Fin r)} {i : Fin r} :
    i ∈ activeGeIdx k u ↔ kthLargest k u ≤ u.ofLp i := by
  simp [activeGeIdx_def]

/-- Multiplicity surplus `(activeGeIdx k u).card - k.val` governing the support-cardinality bound
in the limiting subdifferential of `kthLargest k`. -/
noncomputable def activeCount (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) : ℕ :=
  (activeGeIdx k u).card - k.val

/-- Definitional unfolding of `VariationalAnalysis.activeCount`. -/
theorem activeCount_def (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    activeCount k u = (activeGeIdx k u).card - k.val := rfl

private lemma card_filter_lt_decSort_le (x : Fin r → ℝ) (k : Fin r) (t : ℝ) :
    (Finset.univ.filter fun i : Fin r ↦ t < x i).card ≤ k.val ↔ TauCeti.decSort x k ≤ t := by
  have heq : (Finset.univ.filter fun i : Fin r ↦ t < x i).card =
      (Finset.univ.filter fun j : Fin r ↦ t < TauCeti.decSort x j).card :=
    (Finset.card_equiv (Tuple.sortDesc x) fun j ↦ by
      simp [TauCeti.decSort_eq_comp_sortDesc]).symm
  rw [heq]
  constructor
  · intro hcard
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin r ↦ j.val < k.val + 1) ⊆
        Finset.univ.filter fun j : Fin r ↦ t < TauCeti.decSort x j := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hlt.trans_le (TauCeti.decSort_antitone x (Fin.le_def.mpr (Nat.le_of_lt_succ hj)))
    have hc := Finset.card_le_card hsub
    rw [card_filter_fin_lt (Nat.succ_le_of_lt k.isLt)] at hc
    omega
  · intro hle
    have hsub : (Finset.univ.filter fun j : Fin r ↦ t < TauCeti.decSort x j) ⊆
        Finset.univ.filter fun j : Fin r ↦ j.val < k.val := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hanti := TauCeti.decSort_antitone x (Fin.le_def.mpr (not_lt.mp hge))
      linarith
    exact (Finset.card_le_card hsub).trans_eq (card_filter_fin_lt k.isLt.le)

private lemma lt_card_filter_ge_decSort (x : Fin r → ℝ) (k : Fin r) (t : ℝ) :
    k.val < (Finset.univ.filter fun i : Fin r ↦ t ≤ x i).card ↔ t ≤ TauCeti.decSort x k := by
  have heq : (Finset.univ.filter fun i : Fin r ↦ t ≤ x i).card =
      (Finset.univ.filter fun j : Fin r ↦ t ≤ TauCeti.decSort x j).card :=
    (Finset.card_equiv (Tuple.sortDesc x) fun j ↦ by
      simp [TauCeti.decSort_eq_comp_sortDesc]).symm
  rw [heq]
  exact Tuple.lt_card_ge_iff_apply_ge_of_antitone (TauCeti.decSort_antitone x)

private lemma decSort_eq_iff_card (x : Fin r → ℝ) (k : Fin r) (t : ℝ) :
    TauCeti.decSort x k = t ↔
      (Finset.univ.filter fun i : Fin r ↦ t < x i).card ≤ k.val ∧
      k.val < (Finset.univ.filter fun i : Fin r ↦ t ≤ x i).card := by
  rw [le_antisymm_iff, ← card_filter_lt_decSort_le, ← lt_card_filter_ge_decSort]

/-- At most `k.val` coordinates of `u` strictly exceed `kthLargest k u`. -/
theorem activeGtIdx_card_le (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    (activeGtIdx k u).card ≤ k.val :=
  (card_filter_lt_decSort_le u.ofLp k (kthLargest k u)).mpr le_rfl

/-- Strictly more than `k.val` coordinates of `u` are at least `kthLargest k u`. -/
theorem lt_activeGeIdx_card (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    k.val < (activeGeIdx k u).card :=
  (lt_card_filter_ge_decSort u.ofLp k (kthLargest k u)).mpr le_rfl

/-- The cardinality of `activeGeIdx k u` decomposes as the sum of `activeGtIdx k u` and
`activeEqIdx k u`. -/
theorem activeGeIdx_card_eq (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    (activeGeIdx k u).card = (activeGtIdx k u).card + (activeEqIdx k u).card := by
  have hdisj : Disjoint (activeGtIdx k u) (activeEqIdx k u) :=
    Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ ne_of_gt hlt heq
  have hunion : activeGeIdx k u = activeGtIdx k u ∪ activeEqIdx k u := by
    ext i
    simp only [mem_activeGeIdx_iff, Finset.mem_union, mem_activeGtIdx_iff, mem_activeEqIdx_iff]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- The active multiplicity surplus `activeCount k u` is always at least `1`. -/
theorem one_le_activeCount (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    1 ≤ activeCount k u := by
  have := lt_activeGeIdx_card k u
  rw [activeCount_def]
  omega

/-- At least one coordinate attains `kthLargest k u`. -/
theorem activeEqIdx_nonempty (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    (activeEqIdx k u).Nonempty := by
  refine ⟨Tuple.sortDesc u.ofLp k, ?_⟩
  rw [mem_activeEqIdx_iff, kthLargest_def, TauCeti.decSort_eq_comp_sortDesc]; rfl

end OrderStatisticBasic

/-! ### 3. Generalized Subdifferentials of the $k$-th Largest Coordinate Function -/

section OrderStatisticSubdiff

variable {r : ℕ}

private lemma activeIdx_nhds (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    ∀ᶠ v in 𝓝 u,
      (∀ i ∈ activeGtIdx k u, ∀ j ∈ activeEqIdx k u, v.ofLp j < v.ofLp i) ∧
      (∀ l ∉ activeGeIdx k u, ∀ j ∈ activeEqIdx k u, v.ofLp l < v.ofLp j) := by
  have h1 : ∀ᶠ v in 𝓝 u, ∀ i ∈ activeGtIdx k u, ∀ j ∈ activeEqIdx k u, v.ofLp j < v.ofLp i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro j hj
    have hlt : u.ofLp j < u.ofLp i := by
      rw [mem_activeEqIdx_iff.mp hj]
      exact mem_activeGtIdx_iff.mp hi
    exact (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) j)
      (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i)).mem_nhds hlt
  have h2 : ∀ᶠ v in 𝓝 u, ∀ l ∈ Finset.univ.filter (fun l ↦ l ∉ activeGeIdx k u),
      ∀ j ∈ activeEqIdx k u, v.ofLp l < v.ofLp j := by
    rw [Filter.eventually_all_finset]
    intro l hl
    rw [Filter.eventually_all_finset]
    intro j hj
    have hlt : u.ofLp l < u.ofLp j := by
      rw [mem_activeEqIdx_iff.mp hj]
      exact lt_of_not_ge (by simpa [mem_activeGeIdx_iff] using (Finset.mem_filter.mp hl).2)
    exact (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) l)
      (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) j)).mem_nhds hlt
  filter_upwards [h1, h2] with v hv1 hv2
  exact ⟨hv1, fun l hl j hj ↦ hv2 l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩) j hj⟩

private lemma card_filter_active_partition (k : Fin r) (u v : EuclideanSpace ℝ (Fin r))
    (e : Fin (activeEqIdx k u).card ≃ {i : Fin r // i ∈ activeEqIdx k u})
    {P : ℝ → Prop} [DecidablePred P]
    (hG : ∀ i ∈ activeGtIdx k u, P (v.ofLp i))
    (hL : ∀ l ∉ activeGeIdx k u, ¬ P (v.ofLp l)) :
    (Finset.univ.filter fun i : Fin r ↦ P (v.ofLp i)).card =
      (activeGtIdx k u).card +
        (Finset.univ.filter fun j : Fin (activeEqIdx k u).card ↦ P (v.ofLp (e j).val)).card := by
  have hpart : (Finset.univ.filter fun i : Fin r ↦ P (v.ofLp i)) =
      activeGtIdx k u ∪ (activeEqIdx k u).filter (fun i ↦ P (v.ofLp i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hiG : i ∈ activeGtIdx k u
    · simp only [hiG, true_or, iff_true]; exact hG i hiG
    · by_cases hiE : i ∈ activeEqIdx k u
      · simp [hiG, hiE]
      · have hiL : i ∉ activeGeIdx k u := fun hge ↦
          (le_iff_eq_or_lt.mp (mem_activeGeIdx_iff.mp hge)).elim
            (fun h ↦ hiE (mem_activeEqIdx_iff.mpr h.symm))
            (fun h ↦ hiG (mem_activeGtIdx_iff.mpr h))
        simp [hiG, hiE, hL i hiL]
  have hdisj : Disjoint (activeGtIdx k u) ((activeEqIdx k u).filter fun i ↦ P (v.ofLp i)) :=
    Finset.disjoint_left.mpr fun i hiG hiE ↦
      ne_of_gt (mem_activeGtIdx_iff.mp hiG) (mem_activeEqIdx_iff.mp (Finset.mem_filter.mp hiE).1)
  have hcard : ((activeEqIdx k u).filter fun i ↦ P (v.ofLp i)).card =
      (Finset.univ.filter fun j : Fin (activeEqIdx k u).card ↦ P (v.ofLp (e j).val)).card := by
    refine Finset.card_bij (fun i hi ↦ e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h)) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hi).2
    · exact ⟨(e j).val, Finset.mem_filter.mpr ⟨(e j).property,
        (Finset.mem_filter.mp hj).2⟩, by simp⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard]

private lemma kthLargest_eq_decSort_activeEqIdx_of_sep (k : Fin r)
    (u v : EuclideanSpace ℝ (Fin r))
    (e : Fin (activeEqIdx k u).card ≃ {i : Fin r // i ∈ activeEqIdx k u})
    (hgt : ∀ i ∈ activeGtIdx k u, ∀ j ∈ activeEqIdx k u, v.ofLp j < v.ofLp i)
    (hlt : ∀ l ∉ activeGeIdx k u, ∀ j ∈ activeEqIdx k u, v.ofLp l < v.ofLp j) :
    kthLargest k v =
      TauCeti.decSort (fun j : Fin (activeEqIdx k u).card ↦ v.ofLp (e j).val)
        ⟨k.val - (activeGtIdx k u).card, by
          have := activeGtIdx_card_le k u
          have := lt_activeGeIdx_card k u
          have := activeGeIdx_card_eq k u
          omega⟩ := by
  have hle_k := activeGtIdx_card_le k u
  have hk_lt := lt_activeGeIdx_card k u
  have hge_card := activeGeIdx_card_eq k u
  let mFin : Fin (activeEqIdx k u).card := ⟨k.val - (activeGtIdx k u).card, by omega⟩
  set t : ℝ := TauCeti.decSort (fun j : Fin (activeEqIdx k u).card ↦ v.ofLp (e j).val) mFin
  obtain ⟨j₀, hj₀, hj₀_eq⟩ : ∃ j₀ ∈ activeEqIdx k u, v.ofLp j₀ = t :=
    ⟨(e (Tuple.sortDesc (fun j ↦ v.ofLp (e j).val) mFin)).val,
      (e (Tuple.sortDesc (fun j ↦ v.ofLp (e j).val) mFin)).property, by
      simp only [t, TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]⟩
  rw [kthLargest_def, decSort_eq_iff_card]
  rw [card_filter_active_partition k u v e (P := fun x ↦ t < x)
      (fun i hiG ↦ by rw [← hj₀_eq]; exact hgt i hiG j₀ hj₀)
      (fun l hiL ↦ not_lt_of_ge (by rw [← hj₀_eq]; exact (hlt l hiL j₀ hj₀).le)),
    card_filter_active_partition k u v e (P := fun x ↦ t ≤ x)
      (fun i hiG ↦ by rw [← hj₀_eq]; exact (hgt i hiG j₀ hj₀).le)
      (fun l hiL ↦ not_le_of_gt (by rw [← hj₀_eq]; exact hlt l hiL j₀ hj₀))]
  have h1 := (card_filter_lt_decSort_le (fun j ↦ v.ofLp (e j).val) mFin t).mpr le_rfl
  have h2 := (lt_card_filter_ge_decSort (fun j ↦ v.ofLp (e j).val) mFin t).mpr le_rfl
  simp only [mFin] at h1 h2
  exact ⟨by omega, by omega⟩

private lemma inner_euclideanSpace_eq_sum {d w : EuclideanSpace ℝ (Fin r)} :
    ⟪d, w⟫_ℝ = ∑ i : Fin r, d.ofLp i * w.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma inner_single_one (d : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    ⟪d, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = d.ofLp i := by
  simp [EuclideanSpace.inner_single_right]

private lemma ofLp_single_one (i j : Fin r) :
    (EuclideanSpace.single i (1 : ℝ)).ofLp j = if j = i then 1 else 0 := by
  simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]

private lemma simplex_eq_convexHull_single (E : Finset (Fin r)) :
    {d : EuclideanSpace ℝ (Fin r) |
      (∀ i, 0 ≤ d.ofLp i) ∧ ∑ i, d.ofLp i = 1 ∧ ∀ i, i ∉ E → d.ofLp i = 0} =
    convexHull ℝ ((EuclideanSpace.single · (1 : ℝ)) '' (E : Set (Fin r))) := by
  ext d
  constructor
  · rintro ⟨hnn, hsum, hsupp⟩
    have hsumE : ∑ i ∈ E, d.ofLp i = 1 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.subset_univ E) fun i _ hi ↦ hsupp i hi
    have hd_eq : d = ∑ i ∈ E, d.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ofLp_single_one, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq E j (fun i ↦ d.ofLp i)]
      split_ifs with hj
      · rfl
      · exact hsupp j hj
    rw [hd_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnn i) hsumE fun i hi ↦
      subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  · intro hd
    have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin r) |
        (∀ i, 0 ≤ w.ofLp i) ∧ ∑ i, w.ofLp i = 1 ∧ ∀ i, i ∉ E → w.ofLp i = 0} := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_,
        fun i hi ↦ by simp [hw₁.2.2 i hi, hw₂.2.2 i hi]⟩
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
      linarith
    have hsub : convexHull ℝ ((EuclideanSpace.single · (1 : ℝ)) '' (E : Set (Fin r))) ⊆
        {w : EuclideanSpace ℝ (Fin r) |
          (∀ i, 0 ≤ w.ofLp i) ∧ ∑ i, w.ofLp i = 1 ∧ ∀ i, i ∉ E → w.ofLp i = 0} := by
      refine convexHull_min ?_ hconv
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j ↦ ?_, by simp, fun j hj ↦ ?_⟩
      · rw [ofLp_single_one]; split_ifs <;> norm_num
      · have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
        simp [hji]
    exact hsub hd

private lemma mem_simplex_of_forall_inner_le_sup (E : Finset (Fin r)) (hE : E.Nonempty)
    {d : EuclideanSpace ℝ (Fin r)}
    (hle : ∀ w : EuclideanSpace ℝ (Fin r), ⟪d, w⟫_ℝ ≤ E.sup' hE (fun i ↦ w.ofLp i)) :
    (∀ i, 0 ≤ d.ofLp i) ∧ ∑ i, d.ofLp i = 1 ∧ ∀ i, i ∉ E → d.ofLp i = 0 := by
  have hzero : ∀ i, i ∉ E → d.ofLp i = 0 := fun i hi ↦ by
    have h1 := hle (EuclideanSpace.single i (1 : ℝ))
    have h2 := hle (-EuclideanSpace.single i (1 : ℝ))
    rw [inner_single_one] at h1
    rw [inner_neg_right, inner_single_one] at h2
    have hs1 : E.sup' hE (fun j ↦ (EuclideanSpace.single i (1 : ℝ)).ofLp j) ≤ 0 :=
      Finset.sup'_le hE _ fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [hji]
    have hs2 : E.sup' hE (fun j ↦ (-EuclideanSpace.single i (1 : ℝ)).ofLp j) ≤ 0 :=
      Finset.sup'_le hE _ fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [hji]
    linarith
  have hsum : ∑ i, d.ofLp i = 1 := by
    have h1 := hle (WithLp.toLp 2 (fun _ : Fin r ↦ (1 : ℝ)))
    have h2 := hle (WithLp.toLp 2 (fun _ : Fin r ↦ (-1 : ℝ)))
    rw [inner_euclideanSpace_eq_sum] at h1 h2
    simp only [mul_one, mul_neg, Finset.sum_neg_distrib] at h1 h2
    have hs1 : E.sup' hE (fun _ ↦ (1 : ℝ)) = 1 :=
      le_antisymm (Finset.sup'_le hE _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (f := fun _ ↦ (1 : ℝ)) hE.choose_spec)
    have hs2 : E.sup' hE (fun _ ↦ (-1 : ℝ)) = -1 :=
      le_antisymm (Finset.sup'_le hE _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (f := fun _ ↦ (-1 : ℝ)) hE.choose_spec)
    linarith
  have hnn : ∀ i, 0 ≤ d.ofLp i := fun i ↦ by
    have h1 := hle (-EuclideanSpace.single i (1 : ℝ))
    rw [inner_neg_right, inner_single_one] at h1
    have hs : E.sup' hE (fun j ↦ (-EuclideanSpace.single i (1 : ℝ)).ofLp j) ≤ 0 :=
      Finset.sup'_le hE _ fun j _ ↦ by
        simp only [WithLp.ofLp_neg, Pi.neg_apply, ofLp_single_one]
        split_ifs <;> norm_num
    linarith
  exact ⟨hnn, hsum, hzero⟩

private lemma ereal_limsup_le_of_eventually_le_aux {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma tendsto_toLp_of_coord {f : ℕ → Fin r → ℝ} {u : EuclideanSpace ℝ (Fin r)}
    (h : ∀ i : Fin r, Tendsto (fun n ↦ f n i) atTop (𝓝 (u.ofLp i))) :
    Tendsto (fun n ↦ WithLp.toLp 2 (f n)) atTop (𝓝 u) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).tendsto u.ofLp |>.comp (tendsto_pi_nhds.mpr h)

private lemma single_mem_clarkeGradSubdiff_kthLargest (k : Fin r) (u : EuclideanSpace ℝ (Fin r))
    {i₀ : Fin r} (hi₀ : i₀ ∈ activeEqIdx k u) :
    EuclideanSpace.single i₀ (1 : ℝ) ∈ clarkeGradSubdiff (kthLargest k) u := by
  have hle_k := activeGtIdx_card_le k u
  have hk_lt := lt_activeGeIdx_card k u
  have hge_card := activeGeIdx_card_eq k u
  have hm_le : k.val - (activeGtIdx k u).card ≤ ((activeEqIdx k u).erase i₀).card := by
    rw [Finset.card_erase_of_mem hi₀]; omega
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hm_le
  have hi₀_notA : i₀ ∉ A := fun h ↦ (Finset.mem_erase.mp (hA_sub h)).1 rfl
  have hA_subE : A ⊆ activeEqIdx k u := hA_sub.trans (Finset.erase_subset i₀ _)
  have hdisjGA : Disjoint (activeGtIdx k u) A :=
    Finset.disjoint_left.mpr fun i hiG hiA ↦
      ne_of_gt (mem_activeGtIdx_iff.mp hiG) (mem_activeEqIdx_iff.mp (hA_subE hiA))
  have hi₀_notGA : i₀ ∉ activeGtIdx k u ∪ A := by
    simp only [Finset.mem_union, not_or]
    exact ⟨fun h ↦ ne_of_gt (mem_activeGtIdx_iff.mp h) (mem_activeEqIdx_iff.mp hi₀), hi₀_notA⟩
  let uSeq : ℕ → EuclideanSpace ℝ (Fin r) := fun n ↦
    WithLp.toLp 2 fun i ↦
      if i ∈ A then u.ofLp i + (1 : ℝ) / (n + 1)
      else if i = i₀ then u.ofLp i
      else if i ∈ activeEqIdx k u then u.ofLp i - (1 : ℝ) / (n + 1)
      else u.ofLp i
  have huSeq_tendsto : Tendsto uSeq atTop (𝓝 u) := tendsto_toLp_of_coord fun i ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    by_cases hiA : i ∈ A
    · simpa [hiA] using tendsto_const_nhds.add h0
    · by_cases hi0 : i = i₀
      · subst hi0; simp [hiA]
      · by_cases hiE : i ∈ activeEqIdx k u
        · simpa [hiA, hi0, hiE] using tendsto_const_nhds.sub h0
        · simp [hiA, hi0, hiE]
  have hgrad_n : ∀ n : ℕ, EuclideanSpace.single i₀ (1 : ℝ) ∈
      clarkeGradSubdiff (kthLargest k) (uSeq n) := fun n ↦ by
    have htn : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    set c := kthLargest k u
    have hflt : (Finset.univ.filter fun i : Fin r ↦ c < (uSeq n).ofLp i) =
        activeGtIdx k u ∪ A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      change c < (if i ∈ A then u.ofLp i + 1 / (↑n + 1) else if i = i₀ then u.ofLp i
        else if i ∈ activeEqIdx k u then u.ofLp i - 1 / (↑n + 1) else u.ofLp i) ↔ _
      by_cases hiA : i ∈ A
      · have hiE : u.ofLp i = c := mem_activeEqIdx_iff.mp (hA_subE hiA)
        simp only [hiA, ↓reduceIte, or_true, iff_true, hiE]; linarith
      · by_cases hi0 : i = i₀
        · subst hi0
          have hnotG : i ∉ activeGtIdx k u := fun h ↦
            ne_of_gt (mem_activeGtIdx_iff.mp h) (mem_activeEqIdx_iff.mp hi₀)
          have hiE : u.ofLp i = c := mem_activeEqIdx_iff.mp hi₀
          simp [hiA, hnotG, hiE]
        · by_cases hiE : i ∈ activeEqIdx k u
          · have hnotG : i ∉ activeGtIdx k u := fun h ↦
              ne_of_gt (mem_activeGtIdx_iff.mp h) (mem_activeEqIdx_iff.mp hiE)
            have hiEq : u.ofLp i = c := mem_activeEqIdx_iff.mp hiE
            simp only [hiA, hi0, hiE, ↓reduceIte, hnotG, or_self, iff_false, not_lt, hiEq]
            linarith
          · simp only [hiA, hi0, hiE, ↓reduceIte, or_false, mem_activeGtIdx_iff]; rfl
    have hfle : (Finset.univ.filter fun i : Fin r ↦ c ≤ (uSeq n).ofLp i) =
        activeGtIdx k u ∪ A ∪ {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      change c ≤ (if i ∈ A then u.ofLp i + 1 / (↑n + 1) else if i = i₀ then u.ofLp i
        else if i ∈ activeEqIdx k u then u.ofLp i - 1 / (↑n + 1) else u.ofLp i) ↔ _
      by_cases hiA : i ∈ A
      · have hiE : u.ofLp i = c := mem_activeEqIdx_iff.mp (hA_subE hiA)
        simp only [hiA, ↓reduceIte, or_true, true_or, iff_true, hiE]; linarith
      · by_cases hi0 : i = i₀
        · subst hi0; simp [hiA, mem_activeEqIdx_iff.mp hi₀, c]
        · by_cases hiE : i ∈ activeEqIdx k u
          · have hnotG : i ∉ activeGtIdx k u := fun h ↦
              ne_of_gt (mem_activeGtIdx_iff.mp h) (mem_activeEqIdx_iff.mp hiE)
            have hiEq : u.ofLp i = c := mem_activeEqIdx_iff.mp hiE
            simp only [hiA, hi0, hiE, ↓reduceIte, hnotG, or_self, iff_false, not_le, hiEq]
            linarith
          · simp only [hiA, hi0, hiE, ↓reduceIte, or_false, mem_activeGtIdx_iff]
            exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ hiE (mem_activeEqIdx_iff.mpr heq.symm)),
              le_of_lt⟩
    have hk_n : kthLargest k (uSeq n) = c := by
      rw [kthLargest_def, decSort_eq_iff_card, hflt, hfle,
        Finset.card_union_of_disjoint hdisjGA,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hi₀_notGA),
        Finset.card_union_of_disjoint hdisjGA, Finset.card_singleton, hA_card]
      exact ⟨by omega, by omega⟩
    have hEq_n : activeEqIdx k (uSeq n) = {i₀} := by
      ext i
      rw [mem_activeEqIdx_iff, hk_n, Finset.mem_singleton]
      change (if i ∈ A then u.ofLp i + 1 / (↑n + 1) else if i = i₀ then u.ofLp i
        else if i ∈ activeEqIdx k u then u.ofLp i - 1 / (↑n + 1) else u.ofLp i) = c ↔ i = i₀
      by_cases hiA : i ∈ A
      · have hiE : u.ofLp i = c := mem_activeEqIdx_iff.mp (hA_subE hiA)
        have hne : i ≠ i₀ := fun h ↦ hi₀_notA (h ▸ hiA)
        simp only [hiA, ↓reduceIte, hne, iff_false, hiE]; linarith
      · by_cases hi0 : i = i₀
        · subst hi0; simp [hiA, mem_activeEqIdx_iff.mp hi₀, c]
        · by_cases hiE : i ∈ activeEqIdx k u
          · have hiEq : u.ofLp i = c := mem_activeEqIdx_iff.mp hiE
            simp only [hiA, hi0, hiE, ↓reduceIte, iff_false, hiEq]; linarith
          · have hne : u.ofLp i ≠ c := fun h ↦ hiE (mem_activeEqIdx_iff.mpr h)
            simp [hiA, hi0, hiE, hne]
    have hev_eq : kthLargest k =ᶠ[𝓝 (uSeq n)] (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i₀) := by
      let e_n : Fin (activeEqIdx k (uSeq n)).card ≃ {i : Fin r // i ∈ activeEqIdx k (uSeq n)} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
      filter_upwards [activeIdx_nhds k (uSeq n)] with v ⟨h1, h2⟩
      rw [kthLargest_eq_decSort_activeEqIdx_of_sep k (uSeq n) v e_n h1 h2]
      have he_i₀ : ∀ j : Fin (activeEqIdx k (uSeq n)).card, (e_n j).val = i₀ := fun j ↦
        Finset.mem_singleton.mp (hEq_n ▸ (e_n j).property)
      rw [TauCeti.decSort_eq_comp_sortDesc]; simp only [Function.comp_apply, he_i₀]
    have hstrict_coord : HasStrictFDerivAt (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i₀)
        (innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))) (uSeq n) := by
      have hlin : (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i₀) =
          (innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))) := by
        ext v; simp [innerSL_apply_apply, real_inner_comm, inner_single_one]
      rw [hlin]
      exact (innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))).hasStrictFDerivAt
    have hstrict : HasStrictFDerivAt (kthLargest k)
        (innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))) (uSeq n) :=
      hstrict_coord.congr_of_eventuallyEq hev_eq.symm
    rw [hstrict.clarkeGradSubdiff_eq_singleton]
    exact Set.mem_singleton _
  have hlip : IsLocallyLipschitzAt (kthLargest k) u :=
    ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun x _ y _ ↦ by
      simpa [one_mul, Real.dist_eq, dist_eq_norm] using
        (lipschitzWith_one_kthLargest k).dist_le_mul x y⟩
  exact mem_clarkeGradSubdiff_of_tendsto hlip huSeq_tendsto tendsto_const_nhds
    (Eventually.of_forall hgrad_n)

/-- **Clarke generalized gradient of the $k$-th largest coordinate function** (simplex form):
`clarkeGradSubdiff (kthLargest k) u` consists of all probability vectors supported on
`activeEqIdx k u`. -/
theorem clarkeGradSubdiff_kthLargest (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    clarkeGradSubdiff (kthLargest k) u =
      {d | (∀ i, 0 ≤ d.ofLp i) ∧ ∑ i, d.ofLp i = 1 ∧ ∀ i, i ∉ activeEqIdx k u → d.ofLp i = 0} := by
  have hE : (activeEqIdx k u).Nonempty := activeEqIdx_nonempty k u
  have hle_k := activeGtIdx_card_le k u
  have hk_lt := lt_activeGeIdx_card k u
  have hge_card := activeGeIdx_card_eq k u
  let e : Fin (activeEqIdx k u).card ≃ {i : Fin r // i ∈ activeEqIdx k u} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let mFin : Fin (activeEqIdx k u).card := ⟨k.val - (activeGtIdx k u).card, by omega⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro d hd
    refine mem_simplex_of_forall_inner_le_sup (activeEqIdx k u) hE fun w ↦ ?_
    set M : ℝ := (activeEqIdx k u).sup' hE (fun i ↦ w.ofLp i)
    have hdir_le : clarkeDirDeriv (kthLargest k) u w ≤ (M : EReal) := by
      rw [clarkeDirDeriv_def]
      refine ereal_limsup_le_of_eventually_le_aux ?_
      have hnhds : ∀ᶠ v in 𝓝 u,
          kthLargest k v = TauCeti.decSort (fun j ↦ v.ofLp (e j).val) mFin :=
        (activeIdx_nhds k u).mono fun v ⟨h1, h2⟩ ↦
          kthLargest_eq_decSort_activeEqIdx_of_sep k u v e h1 h2
      have hcont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin r) × ℝ ↦ p.1 + p.2 • w) (u, 0) :=
        (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt
      have hle_prod : 𝓝 u ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (u, (0 : ℝ)) := by
        rw [nhds_prod_eq]; exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
      have h1 : ∀ᶠ p : EuclideanSpace ℝ (Fin r) × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
          kthLargest k p.1 = TauCeti.decSort (fun j ↦ p.1.ofLp (e j).val) mFin :=
        Filter.Eventually.filter_mono hle_prod
          ((continuous_fst.continuousAt (x := (u, (0 : ℝ)))).eventually hnhds)
      have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin r) × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
          kthLargest k (p.1 + p.2 • w) =
            TauCeti.decSort (fun j ↦ (p.1 + p.2 • w).ofLp (e j).val) mFin :=
        Filter.Eventually.filter_mono hle_prod (hcont.eventually (by simpa using hnhds))
      have hpos : ∀ᶠ p : EuclideanSpace ℝ (Fin r) × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ), (0 : ℝ) < p.2 :=
        Filter.Eventually.filter_mono Filter.tendsto_snd self_mem_nhdsWithin
      filter_upwards [h1, h2, hpos] with p hp1 hp2 hpt
      rw [EReal.coe_le_coe_iff, div_le_iff₀ hpt]
      have hadd : TauCeti.decSort (fun j ↦ p.1.ofLp (e j).val + p.2 * M) mFin =
          TauCeti.decSort (fun j ↦ p.1.ofLp (e j).val) mFin + p.2 * M :=
        congrFun (TauCeti.decSort_comp_monotone (f := fun a : ℝ ↦ a + p.2 * M)
          (fun a b hab ↦ add_le_add_left hab _) _) mFin
      have hmono : TauCeti.decSort (fun j ↦ (p.1 + p.2 • w).ofLp (e j).val) mFin ≤
          TauCeti.decSort (fun j ↦ p.1.ofLp (e j).val + p.2 * M) mFin :=
        TauCeti.decSort_mono (fun j ↦ by
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun i ↦ w.ofLp i) (e j).property) hpt.le) _) mFin
      linarith
    exact EReal.coe_le_coe_iff.mp
      ((mem_clarkeGradSubdiff_iff_forall_inner_le.mp hd w).trans hdir_le)
  · rw [simplex_eq_convexHull_single]
    refine convexHull_min ?_ (convex_clarkeGradSubdiff (kthLargest k) u)
    rintro _ ⟨i₀, hi₀, rfl⟩
    exact single_mem_clarkeGradSubdiff_kthLargest k u hi₀

/-- **Clarke generalized gradient of the $k$-th largest coordinate function** (convex-hull form):
`clarkeGradSubdiff (kthLargest k) u` equals the convex hull of the standard basis vectors indexed
by `activeEqIdx k u`. -/
theorem clarkeGradSubdiff_kthLargest_eq_convexHull (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    clarkeGradSubdiff (kthLargest k) u =
      convexHull ℝ ((EuclideanSpace.single · (1 : ℝ)) '' (activeEqIdx k u : Set (Fin r))) := by
  rw [clarkeGradSubdiff_kthLargest, simplex_eq_convexHull_single]

/-- **Fréchet subdifferential of the $k$-th largest coordinate function**: it coincides with the
Clarke generalized gradient when `k.val = (activeGtIdx k u).card` (equivalently `k = 0` or the
`k`-th largest coordinate is strictly smaller than the `(k - 1)`-th) and is empty otherwise. -/
theorem frechetSubdiff_kthLargest (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    (innerSL ℝ) ⁻¹' frechetSubdiff (fun v ↦ (kthLargest k v : EReal)) u =
      if k.val = (activeGtIdx k u).card then clarkeGradSubdiff (kthLargest k) u else ∅ := by
  have hE : (activeEqIdx k u).Nonempty := activeEqIdx_nonempty k u
  have hle_k := activeGtIdx_card_le k u
  have hk_lt := lt_activeGeIdx_card k u
  have hge_card := activeGeIdx_card_eq k u
  let e : Fin (activeEqIdx k u).card ≃ {i : Fin r // i ∈ activeEqIdx k u} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let mFin : Fin (activeEqIdx k u).card := ⟨k.val - (activeGtIdx k u).card, by omega⟩
  have hdir_bound : ∀ d : EuclideanSpace ℝ (Fin r),
      innerSL ℝ d ∈ frechetSubdiff (fun v ↦ (kthLargest k v : EReal)) u →
      ∀ w : EuclideanSpace ℝ (Fin r),
        ⟪d, w⟫_ℝ ≤ TauCeti.decSort (fun j ↦ w.ofLp (e j).val) mFin := by
    intro d hd w
    rw [mem_frechetSubdiff_coe_iff] at hd
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ u + t • w) 0 := by fun_prop
    have hu0 : u + (0 : ℝ) • w = u := by simp
    have hnhds_u : ∀ᶠ v in 𝓝 (u + (0 : ℝ) • w),
        kthLargest k v = TauCeti.decSort (fun j ↦ v.ofLp (e j).val) mFin := by
      rw [hu0]
      exact (activeIdx_nhds k u).mono fun v ⟨h1, h2⟩ ↦
        kthLargest_eq_decSort_activeEqIdx_of_sep k u v e h1 h2
    have hhd_u : ∀ᶠ v in 𝓝 (u + (0 : ℝ) • w),
        kthLargest k u + innerSL ℝ d (v - u) - (ε / (‖w‖ + 1)) * ‖v - u‖ ≤ kthLargest k v := by
      rw [hu0]; exact hd (ε / (‖w‖ + 1)) (by positivity)
    have hcomb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        kthLargest k (u + t • w) = TauCeti.decSort (fun j ↦ (u + t • w).ofLp (e j).val) mFin ∧
        kthLargest k u + innerSL ℝ d ((u + t • w) - u) -
          (ε / (‖w‖ + 1)) * ‖(u + t • w) - u‖ ≤ kthLargest k (u + t • w) ∧
        0 < t := by
      filter_upwards [nhdsWithin_le_nhds (hcont.eventually hnhds_u),
        nhdsWithin_le_nhds (hcont.eventually hhd_u), self_mem_nhdsWithin] with t ht1 ht2 htpos
      exact ⟨ht1, ht2, htpos⟩
    obtain ⟨t, ht1, ht2, htpos⟩ := hcomb.exists
    have hval : TauCeti.decSort (fun j ↦ (u + t • w).ofLp (e j).val) mFin =
        kthLargest k u + t * TauCeti.decSort (fun j ↦ w.ofLp (e j).val) mFin := by
      have hcoord : (fun j : Fin (activeEqIdx k u).card ↦ (u + t • w).ofLp (e j).val) =
          fun j ↦ kthLargest k u + t * w.ofLp (e j).val := by
        ext j
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mem_activeEqIdx_iff.mp (e j).property]
      rw [hcoord]
      have hmono : Monotone (fun x : ℝ ↦ kthLargest k u + t * x) :=
        fun a b hab ↦ add_le_add_right (mul_le_mul_of_nonneg_left hab htpos.le) _
      exact congrFun (TauCeti.decSort_comp_monotone hmono (fun j ↦ w.ofLp (e j).val)) mFin
    rw [ht1, hval, add_sub_cancel_left, innerSL_apply_apply, inner_smul_right, norm_smul,
      Real.norm_of_nonneg htpos.le] at ht2
    have hnorm_le : (ε / (‖w‖ + 1)) * (t * ‖w‖) ≤ t * ε := by
      have h1' : ‖w‖ / (‖w‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h2' : (ε / (‖w‖ + 1)) * (t * ‖w‖) = t * ε * (‖w‖ / (‖w‖ + 1)) := by ring
      rw [h2']; nlinarith [mul_pos htpos hε]
    exact le_of_mul_le_mul_left (by linarith : t * ⟪d, w⟫_ℝ ≤
      t * (TauCeti.decSort (fun j ↦ w.ofLp (e j).val) mFin + ε)) htpos
  split_ifs with hk
  · ext d
    simp only [Set.mem_preimage, clarkeGradSubdiff_kthLargest, Set.mem_ofPred_eq]
    constructor
    · intro hd
      refine mem_simplex_of_forall_inner_le_sup (activeEqIdx k u) hE fun w ↦ ?_
      refine (hdir_bound d hd w).trans ?_
      rw [TauCeti.decSort_eq_comp_sortDesc]
      exact Finset.le_sup' (f := fun i ↦ w.ofLp i) (e _).property
    · rintro ⟨hnn, hsum, hsupp⟩
      rw [mem_frechetSubdiff_coe_iff]
      intro ε hε
      filter_upwards [activeIdx_nhds k u] with v ⟨h1, h2⟩
      have hkv := kthLargest_eq_decSort_activeEqIdx_of_sep k u v e h1 h2
      have hv_le : ∀ i ∈ activeEqIdx k u, v.ofLp i ≤ kthLargest k v := fun i hi ↦ by
        rw [hkv]
        have h0 : (⟨k.val - (activeGtIdx k u).card, by omega⟩ : Fin (activeEqIdx k u).card) =
            ⟨0, by omega⟩ := Fin.ext (by simp [hk])
        rw [h0]
        simpa using TauCeti.le_decSort_zero (fun j ↦ v.ofLp (e j).val) (by omega) (e.symm ⟨i, hi⟩)
      have hinner : innerSL ℝ d (v - u) ≤ kthLargest k v - kthLargest k u := by
        rw [innerSL_apply_apply, inner_euclideanSpace_eq_sum]
        calc ∑ i : Fin r, d.ofLp i * (v - u).ofLp i
            = ∑ i ∈ activeEqIdx k u, d.ofLp i * (v.ofLp i - kthLargest k u) := by
              rw [← Finset.sum_subset (Finset.subset_univ (activeEqIdx k u))
                (fun i _ hi ↦ by simp [hsupp i hi])]
              exact Finset.sum_congr rfl fun i hi ↦ by simp [mem_activeEqIdx_iff.mp hi]
          _ ≤ ∑ i ∈ activeEqIdx k u, d.ofLp i * (kthLargest k v - kthLargest k u) :=
              Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_left (sub_le_sub_right (hv_le i hi) _) (hnn i)
          _ = (∑ i ∈ activeEqIdx k u, d.ofLp i) * (kthLargest k v - kthLargest k u) :=
              (Finset.sum_mul _ _ _).symm
          _ = kthLargest k v - kthLargest k u := by
              have hsumE : ∑ i ∈ activeEqIdx k u, d.ofLp i = 1 := by
                rw [← hsum]
                exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hsupp i hi
              rw [hsumE, one_mul]
      linarith [mul_nonneg hε.le (norm_nonneg (v - u))]
  · rw [Set.eq_empty_iff_forall_notMem]
    intro d hd
    have hsimp := mem_simplex_of_forall_inner_le_sup (activeEqIdx k u) hE fun w ↦
      (hdir_bound d hd w).trans (by
        rw [TauCeti.decSort_eq_comp_sortDesc]
        exact Finset.le_sup' (f := fun i ↦ w.ofLp i) (e _).property)
    have hm_pos : 1 ≤ mFin.val := by simp only [mFin]; omega
    have hnonpos : ∀ i ∈ activeEqIdx k u, d.ofLp i ≤ 0 := fun i hi ↦ by
      have h1 := hdir_bound d hd (EuclideanSpace.single i (1 : ℝ))
      rw [inner_single_one] at h1
      have hdec : TauCeti.decSort (fun j ↦ (EuclideanSpace.single i (1 : ℝ)).ofLp (e j).val) mFin ≤
          0 := by
        rw [← card_filter_lt_decSort_le]
        have hsub : (Finset.univ.filter fun j : Fin (activeEqIdx k u).card ↦
            (0 : ℝ) < (EuclideanSpace.single i (1 : ℝ)).ofLp (e j).val) ⊆ {e.symm ⟨i, hi⟩} := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofLp_single_one] at hj
          by_cases hji : (e j).val = i
          · rw [Finset.mem_singleton]
            exact e.injective (by simpa using Subtype.ext hji)
          · simp [hji] at hj
        exact (Finset.card_le_card hsub).trans (by simp [hm_pos])
      exact h1.trans hdec
    have hsumE : ∑ i ∈ activeEqIdx k u, d.ofLp i = 1 := by
      rw [← hsimp.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hsimp.2.2 i hi
    linarith [Finset.sum_nonpos fun i hi ↦ hnonpos i hi]

private lemma mem_limitingSubdiff_kthLargest_of_card_le (k : Fin r)
    (u d : EuclideanSpace ℝ (Fin r))
    (hd_clarke : d ∈ clarkeGradSubdiff (kthLargest k) u)
    (hcard : (Finset.univ.filter fun i ↦ d.ofLp i ≠ 0).card ≤ activeCount k u) :
    innerSL ℝ d ∈ limitingSubdiff (fun v ↦ (kthLargest k v : EReal)) u := by
  rw [clarkeGradSubdiff_kthLargest] at hd_clarke
  have hle_k := activeGtIdx_card_le k u
  have hk_lt := lt_activeGeIdx_card k u
  have hge_card := activeGeIdx_card_eq k u
  set suppD : Finset (Fin r) := Finset.univ.filter fun i ↦ d.ofLp i ≠ 0
  have hsupp_subE : suppD ⊆ activeEqIdx k u := fun i hi ↦ by
    by_contra hnot
    exact (Finset.mem_filter.mp hi).2 (hd_clarke.2.2 i hnot)
  have hm_le : k.val - (activeGtIdx k u).card ≤ (activeEqIdx k u \ suppD).card := by
    rw [Finset.card_sdiff_of_subset hsupp_subE]
    rw [activeCount_def] at hcard
    omega
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hm_le
  have hA_subE : A ⊆ activeEqIdx k u := hA_sub.trans Finset.sdiff_subset
  have hA_disj_supp : Disjoint A suppD :=
    Finset.disjoint_left.mpr fun i hiA ↦ (Finset.mem_sdiff.mp (hA_sub hiA)).2
  have hdisjGA : Disjoint (activeGtIdx k u) A :=
    Finset.disjoint_left.mpr fun i hiG hiA ↦
      ne_of_gt (mem_activeGtIdx_iff.mp hiG) (mem_activeEqIdx_iff.mp (hA_subE hiA))
  let uSeq : ℕ → EuclideanSpace ℝ (Fin r) := fun n ↦
    WithLp.toLp 2 fun i ↦ if i ∈ A then u.ofLp i + (1 : ℝ) / (n + 1) else u.ofLp i
  have huSeq_tendsto : Tendsto uSeq atTop (𝓝 u) := tendsto_toLp_of_coord fun i ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    by_cases hiA : i ∈ A
    · simpa [hiA] using tendsto_const_nhds.add h0
    · simp [hiA]
  have hGt_n : ∀ n : ℕ, (Finset.univ.filter fun i : Fin r ↦ kthLargest k u < (uSeq n).ofLp i) =
      activeGtIdx k u ∪ A := fun n ↦ by
    have htn : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change kthLargest k u < (if i ∈ A then u.ofLp i + 1 / (↑n + 1) else u.ofLp i) ↔ _
    by_cases hiA : i ∈ A
    · simp only [hiA, ↓reduceIte, or_true, iff_true, mem_activeEqIdx_iff.mp (hA_subE hiA)]
      linarith
    · simp [hiA, mem_activeGtIdx_iff]
  have hk_const : ∀ n : ℕ, kthLargest k (uSeq n) = kthLargest k u := fun n ↦ by
    have htn : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    rw [kthLargest_def, decSort_eq_iff_card, hGt_n n]
    have hfle : (Finset.univ.filter fun i : Fin r ↦ kthLargest k u ≤ (uSeq n).ofLp i) =
        activeGeIdx k u := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeGeIdx_iff]
      change kthLargest k u ≤ (if i ∈ A then u.ofLp i + 1 / (↑n + 1) else u.ofLp i) ↔ _
      by_cases hiA : i ∈ A
      · have hiE := mem_activeEqIdx_iff.mp (hA_subE hiA)
        simp only [hiA, ↓reduceIte, hiE]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ by linarith⟩
      · simp [hiA]
    rw [hfle, Finset.card_union_of_disjoint hdisjGA, hA_card]
    exact ⟨by omega, hk_lt⟩
  have hmem_frechet : ∀ n : ℕ,
      innerSL ℝ d ∈ frechetSubdiff (fun v ↦ (kthLargest k v : EReal)) (uSeq n) := fun n ↦ by
    have hpre : d ∈ (innerSL ℝ) ⁻¹'
        frechetSubdiff (fun v ↦ (kthLargest k v : EReal)) (uSeq n) := by
      rw [frechetSubdiff_kthLargest]
      have hGt_eq : activeGtIdx k (uSeq n) = activeGtIdx k u ∪ A := by
        rw [activeGtIdx_def, hk_const n]; exact hGt_n n
      have hcard_gt : k.val = (activeGtIdx k (uSeq n)).card := by
        rw [hGt_eq, Finset.card_union_of_disjoint hdisjGA, hA_card]; omega
      simp only [hcard_gt, ↓reduceIte, clarkeGradSubdiff_kthLargest, Set.mem_ofPred_eq]
      refine ⟨hd_clarke.1, hd_clarke.2.1, fun i hi ↦ ?_⟩
      by_contra hd_ne
      have hi_supp : i ∈ suppD := by simp [suppD, hd_ne]
      have hi_notA : i ∉ A := Finset.disjoint_right.mp hA_disj_supp hi_supp
      apply hi
      rw [mem_activeEqIdx_iff, hk_const n]
      simpa [uSeq, hi_notA] using mem_activeEqIdx_iff.mp (hsupp_subE hi_supp)
    exact hpre
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, uSeq, fun _ ↦ innerSL ℝ d, hmem_frechet,
    huSeq_tendsto, ?_, tendsto_const_nhds⟩
  simp only [EReal.toReal_coe, hk_const]
  exact tendsto_const_nhds

/-- **Mordukhovich limiting subdifferential of the $k$-th largest coordinate function**: it consists
of all elements of `clarkeGradSubdiff (kthLargest k) u` whose coordinate support has cardinality at
most `activeCount k u`. -/
theorem limitingSubdiff_kthLargest (k : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
    (innerSL ℝ) ⁻¹' limitingSubdiff (fun v ↦ (kthLargest k v : EReal)) u =
      {d ∈ clarkeGradSubdiff (kthLargest k) u |
        (Finset.univ.filter fun i ↦ d.ofLp i ≠ 0).card ≤ activeCount k u} := by
  ext d
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, uSeq, ηSeq, hmem, hu, _, hη⟩
    let dSeq : ℕ → EuclideanSpace ℝ (Fin r) := fun n ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))).symm (ηSeq n)
    have hd_inner : ∀ n, innerSL ℝ (dSeq n) = ηSeq n := fun n ↦ by
      ext v
      exact DFunLike.congr_fun
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))).apply_symm_apply (ηSeq n)) v
    have hd_tendsto : Tendsto dSeq atTop (𝓝 d) := by
      have hcont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))).symm.continuous
      have hsymm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))).symm (innerSL ℝ d) = d :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))).symm_apply_apply d
      have hcomp := (hcont.tendsto (innerSL ℝ d)).comp hη
      rw [hsymm] at hcomp
      exact hcomp
    have hfrechet : ∀ n, k.val = (activeGtIdx k (uSeq n)).card ∧
        dSeq n ∈ clarkeGradSubdiff (kthLargest k) (uSeq n) := fun n ↦ by
      have hpre : dSeq n ∈ (innerSL ℝ) ⁻¹' frechetSubdiff (fun v ↦ (kthLargest k v : EReal))
          (uSeq n) := by
        rw [Set.mem_preimage, hd_inner n]; exact hmem n
      rw [frechetSubdiff_kthLargest] at hpre
      by_cases hkn : k.val = (activeGtIdx k (uSeq n)).card
      · simp only [hkn, ↓reduceIte] at hpre; exact ⟨hkn, hpre⟩
      · simp only [hkn, ↓reduceIte] at hpre; exact absurd hpre (Set.notMem_empty _)
    have hsep_ev : ∀ᶠ n in atTop,
        (∀ i ∈ activeGtIdx k u, ∀ j ∈ activeEqIdx k u, (uSeq n).ofLp j < (uSeq n).ofLp i) ∧
        (∀ l ∉ activeGeIdx k u, ∀ j ∈ activeEqIdx k u, (uSeq n).ofLp l < (uSeq n).ofLp j) :=
      hu.eventually (activeIdx_nhds k u)
    have hsupp_ev : ∀ᶠ n in atTop,
        ∀ i ∈ Finset.univ.filter (fun i : Fin r ↦ d.ofLp i ≠ 0), (dSeq n).ofLp i ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro i hi
      have hi_t := (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).tendsto d |>.comp hd_tendsto
      exact hi_t.eventually (isOpen_ne.mem_nhds (Finset.mem_filter.mp hi).2)
    have hlip : IsLocallyLipschitzAt (kthLargest k) u :=
      ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun x _ y _ ↦ by
        simpa [one_mul, Real.dist_eq, dist_eq_norm] using
          (lipschitzWith_one_kthLargest k).dist_le_mul x y⟩
    have hd_clarke : d ∈ clarkeGradSubdiff (kthLargest k) u :=
      mem_clarkeGradSubdiff_of_tendsto hlip hu hd_tendsto
        (Eventually.of_forall fun n ↦ (hfrechet n).2)
    obtain ⟨n, ⟨h1, h2⟩, hsupp_n⟩ := (hsep_ev.and hsupp_ev).exists
    let e : Fin (activeEqIdx k u).card ≃ {i : Fin r // i ∈ activeEqIdx k u} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    have hGe_sub : activeGeIdx k (uSeq n) ⊆ activeGeIdx k u := by
      have hkv := kthLargest_eq_decSort_activeEqIdx_of_sep k u (uSeq n) e h1 h2
      obtain ⟨j₀, hj₀E, hj₀_eq⟩ :
          ∃ j₀ ∈ activeEqIdx k u, (uSeq n).ofLp j₀ = kthLargest k (uSeq n) := by
        rw [hkv, TauCeti.decSort_eq_comp_sortDesc]; exact ⟨(e _).val, (e _).property, rfl⟩
      intro i hi
      by_contra hnot
      have hlt := h2 i hnot j₀ hj₀E
      rw [hj₀_eq] at hlt
      exact not_lt_of_ge (mem_activeGeIdx_iff.mp hi) hlt
    have hsupp_sub :
        (Finset.univ.filter fun i : Fin r ↦ d.ofLp i ≠ 0) ⊆ activeEqIdx k (uSeq n) := by
      intro i hi
      by_contra hnot
      have hcl := (clarkeGradSubdiff_kthLargest k (uSeq n)).subset (hfrechet n).2
      exact hsupp_n i hi (hcl.2.2 i hnot)
    have hcard1 := Finset.card_le_card hsupp_sub
    have hcard2 := Finset.card_le_card hGe_sub
    have hge_eq := activeGeIdx_card_eq k (uSeq n)
    have hgt_eq := (hfrechet n).1
    refine ⟨hd_clarke, ?_⟩
    rw [activeCount_def]
    omega
  · rintro ⟨hd_clarke, hcard⟩
    exact mem_limitingSubdiff_kthLargest_of_card_le k u d hd_clarke hcard

end OrderStatisticSubdiff

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma kthLargest_fin2_const_one (k : Fin 2) :
    kthLargest k (WithLp.toLp 2 ![(1 : ℝ), 1]) = 1 := by
  have hanti : Antitone (![(1 : ℝ), 1]) := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp
  rw [kthLargest_def, WithLp.ofLp_toLp, TauCeti.decSort_eq_self_of_antitone hanti]
  fin_cases k <;> rfl

/-- At `u = (1, 1) ∈ EuclideanSpace ℝ (Fin 2)` for `k = 1` (the minimum coordinate), the Fréchet
subdifferential of `kthLargest k` is empty. -/
theorem frechetSubdiff_kthLargest_fin2_one_eq_empty :
    (innerSL ℝ) ⁻¹' frechetSubdiff
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ (kthLargest ⟨1, by omega⟩ v : EReal))
      (WithLp.toLp 2 ![1, 1]) = ∅ := by
  rw [frechetSubdiff_kthLargest]
  have hgt : activeGtIdx ⟨1, by omega⟩ (WithLp.toLp 2 ![1, 1]) = ∅ := by
    ext i
    rw [mem_activeGtIdx_iff, kthLargest_fin2_const_one]
    simp only [Finset.notMem_empty, iff_false, not_lt]
    fin_cases i <;> norm_num
  rw [hgt, Finset.card_empty]
  simp

/-- At `u = (1, 1) ∈ EuclideanSpace ℝ (Fin 2)` for `k = 1`, the Clarke generalized gradient
contains `(1/2, 1/2)`. -/
theorem clarkeGradSubdiff_kthLargest_fin2_one_witness :
    WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2] ∈
      clarkeGradSubdiff (kthLargest (⟨1, by omega⟩ : Fin 2)) (WithLp.toLp 2 ![1, 1]) := by
  rw [clarkeGradSubdiff_kthLargest]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
    fun i hi ↦ ?_⟩
  exfalso; apply hi; rw [mem_activeEqIdx_iff, kthLargest_fin2_const_one]
  fin_cases i <;> simp

/-- At `u = (1, 1) ∈ EuclideanSpace ℝ (Fin 2)` for `k = 1`, the limiting subdifferential contains
the basis vector `e₀` and excludes `(1/2, 1/2)` (separating limiting from Clarke and Fréchet). -/
theorem limitingSubdiff_kthLargest_fin2_one_witness :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      (innerSL ℝ) ⁻¹' limitingSubdiff
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (kthLargest ⟨1, by omega⟩ v : EReal))
        (WithLp.toLp 2 ![1, 1]) ∧
    WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2] ∉
      (innerSL ℝ) ⁻¹' limitingSubdiff
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (kthLargest ⟨1, by omega⟩ v : EReal))
        (WithLp.toLp 2 ![1, 1]) := by
  have hge : activeGeIdx ⟨1, by omega⟩ (WithLp.toLp 2 ![1, 1]) = Finset.univ := by
    ext i
    rw [mem_activeGeIdx_iff, kthLargest_fin2_const_one]
    simp only [Finset.mem_univ, iff_true]
    fin_cases i <;> norm_num
  have hcount : activeCount ⟨1, by omega⟩ (WithLp.toLp 2 ![1, 1]) = 1 := by
    rw [activeCount_def, hge, Finset.card_univ, Fintype.card_fin]; rfl
  rw [limitingSubdiff_kthLargest, hcount]
  refine ⟨⟨?_, ?_⟩, fun h ↦ ?_⟩
  · rw [clarkeGradSubdiff_kthLargest]
    refine ⟨fun i ↦ by rw [ofLp_single_one]; split_ifs <;> norm_num,
      by simp, fun i hi ↦ ?_⟩
    exfalso; apply hi; rw [mem_activeEqIdx_iff, kthLargest_fin2_const_one]
    fin_cases i <;> simp
  · have hsub : (Finset.univ.filter fun i : Fin 2 ↦
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp i ≠ 0) ⊆ {0} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofLp_single_one] at hi
      fin_cases i
      · simp
      · simp at hi
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsupp : (Finset.univ.filter fun i : Fin 2 ↦
        (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2]).ofLp i ≠ 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i <;> norm_num
    have hc := h.2
    rw [hsupp, Finset.card_univ, Fintype.card_fin] at hc
    omega

/-- At `u = (1, 1) ∈ EuclideanSpace ℝ (Fin 2)` for `k = 0` (the maximum coordinate), the Fréchet
subdifferential is nonempty and contains `(1/2, 1/2)`. -/
theorem frechetSubdiff_kthLargest_fin2_zero_witness :
    WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2] ∈
      (innerSL ℝ) ⁻¹' frechetSubdiff
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (kthLargest ⟨0, by omega⟩ v : EReal))
        (WithLp.toLp 2 ![1, 1]) := by
  rw [frechetSubdiff_kthLargest]
  have hgt : activeGtIdx ⟨0, by omega⟩ (WithLp.toLp 2 ![1, 1]) = ∅ := by
    ext i
    rw [mem_activeGtIdx_iff, kthLargest_fin2_const_one]
    simp only [Finset.notMem_empty, iff_false, not_lt]
    fin_cases i <;> norm_num
  rw [hgt, Finset.card_empty]
  simp only [↓reduceIte, clarkeGradSubdiff_kthLargest, Set.mem_ofPred_eq]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
    fun i hi ↦ ?_⟩
  exfalso; apply hi; rw [mem_activeEqIdx_iff, kthLargest_fin2_const_one]
  fin_cases i <;> simp

/-- Nontrivial witness for stabilizer-orbit convex-hull membership on `Fin 3`: for
`x = ![1, 1, 0]`, `u = ![1, 1, 5]`, and `v = ![0, 2, 5]`, `u` lies in the convex hull of the
`stabPerm x`-orbit of `v` while `Equiv.swap 0 2 ∉ stabPerm x`. -/
theorem exists_nontrivial_stabilizer_block_majorized :
    ∃ x u v : Fin 3 → ℝ,
      u ∈ convexHull ℝ ((fun σ : Equiv.Perm (Fin 3) ↦ v ∘ σ) '' stabPerm x) ∧
      Equiv.swap (0 : Fin 3) 2 ∉ stabPerm x := by
  refine ⟨![1, 1, 0], ![1, 1, 5], ![0, 2, 5], ?_, ?_⟩
  · have hswap : Equiv.swap (0 : Fin 3) 1 ∈ stabPerm ![1, 1, 0] := by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    have hid : (1 : Equiv.Perm (Fin 3)) ∈ stabPerm ![1, 1, 0] := rfl
    have hcomb : (![1, 1, 5] : Fin 3 → ℝ) =
        ((1 : ℝ) / 2) • (![0, 2, 5] ∘ (1 : Equiv.Perm (Fin 3))) +
        ((1 : ℝ) / 2) • (![0, 2, 5] ∘ Equiv.swap (0 : Fin 3) 1) := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hcomb]
    have h1 : (![0, 2, 5] : Fin 3 → ℝ) ∘ (1 : Equiv.Perm (Fin 3)) ∈
        convexHull ℝ ((fun σ : Equiv.Perm (Fin 3) ↦ ![0, 2, 5] ∘ σ) '' stabPerm ![1, 1, 0]) :=
      subset_convexHull ℝ _ ⟨1, hid, rfl⟩
    have h2 : (![0, 2, 5] : Fin 3 → ℝ) ∘ Equiv.swap (0 : Fin 3) 1 ∈
        convexHull ℝ ((fun σ : Equiv.Perm (Fin 3) ↦ ![0, 2, 5] ∘ σ) '' stabPerm ![1, 1, 0]) :=
      subset_convexHull ℝ _ ⟨Equiv.swap 0 1, hswap, rfl⟩
    exact (convex_convexHull ℝ _) h1 h2 (by norm_num) (by norm_num) (by norm_num)
  · intro h
    have h0 := congrFun (mem_stabPerm_iff.mp h) 0
    simp at h0

end Witnesses

end VariationalAnalysis
