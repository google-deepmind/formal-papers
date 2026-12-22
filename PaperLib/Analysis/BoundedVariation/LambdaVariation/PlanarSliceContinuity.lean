module

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic
import PaperLib.Analysis.BoundedVariation.LambdaVariation.HarmonicContinuity
import PaperLib.Analysis.BoundedVariation.LambdaVariation.HarmonicThinning
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Continuity of 2D $BV_H$ Functions Along One-Dimensional Coordinate Slices

This module proves Dragoshanskiĭ's coordinate-slice continuity theorem for functions of
two-dimensional bounded harmonic variation:

* `tendsto_shiftedIndexSetVariation_singleton_of_mem_bvH_two`: if $f \in BV_H(T^2)$ and
  $i \in \{0, 1\}$, then the shifted one-dimensional variation
  `shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {i} i n f` tends to $0$ as $n \to \infty$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace LambdaVariation

open Set Filter Topology BigOperators Finset
open scoped ENNReal

/-! ## Section 1: Endpoint Congruence, Permutation, and Reflection Invariance -/

private theorem mixedDiff_congr_endpoints {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    {α : Finset (Fin d)} {u u' v v' x x' : Fin d → ℝ}
    (hu : ∀ k ∈ α, u k = u' k) (hv : ∀ k ∈ α, v k = v' k)
    (hx : ∀ k ∉ α, x k = x' k) :
    mixedDiff f α u v x = mixedDiff f α u' v' x' := by
  rw [mixedDiff_def, mixedDiff_def]
  refine Finset.sum_congr rfl fun β _ ↦ congrArg _ <| congrArg f <| funext fun k ↦ ?_
  by_cases hkα : k ∈ α
  · by_cases hkβ : k ∈ β
    · rw [cornerPoint_apply_of_mem_of_mem hkα hkβ,
        cornerPoint_apply_of_mem_of_mem hkα hkβ, hv k hkα]
    · rw [cornerPoint_apply_of_mem_of_notMem hkα hkβ,
        cornerPoint_apply_of_mem_of_notMem hkα hkβ, hu k hkα]
  · rw [cornerPoint_apply_of_notMem hkα, cornerPoint_apply_of_notMem hkα, hx k hkα]

private theorem cornerPoint_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d))
    (α β : Finset (Fin d)) (a b x : Fin d → ℝ) :
    (cornerPoint α β a b x) ∘ σ =
      cornerPoint (α.map σ.symm.toEmbedding) (β.map σ.symm.toEmbedding)
        (a ∘ σ) (b ∘ σ) (x ∘ σ) := by
  ext k; simp only [Function.comp_apply]
  by_cases hkα : σ k ∈ α
  · have hkα' : k ∈ α.map σ.symm.toEmbedding :=
      Finset.mem_map.mpr ⟨σ k, hkα, σ.symm_apply_apply k⟩
    by_cases hkβ : σ k ∈ β
    · have hkβ' : k ∈ β.map σ.symm.toEmbedding :=
        Finset.mem_map.mpr ⟨σ k, hkβ, σ.symm_apply_apply k⟩
      rw [cornerPoint_apply_of_mem_of_mem hkα hkβ,
        cornerPoint_apply_of_mem_of_mem hkα' hkβ']; rfl
    · have hkβ' : k ∉ β.map σ.symm.toEmbedding := fun h ↦ by
        rcases Finset.mem_map.mp h with ⟨j, hj, hjk⟩
        exact hkβ (by simpa [← hjk] using hj)
      rw [cornerPoint_apply_of_mem_of_notMem hkα hkβ,
        cornerPoint_apply_of_mem_of_notMem hkα' hkβ']; rfl
  · have hkα' : k ∉ α.map σ.symm.toEmbedding := fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨j, hj, hjk⟩
      exact hkα (by simpa [← hjk] using hj)
    rw [cornerPoint_apply_of_notMem hkα, cornerPoint_apply_of_notMem hkα']; rfl

private theorem mixedDiff_comp_perm {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (σ : Equiv.Perm (Fin d)) (α : Finset (Fin d)) (a b x : Fin d → ℝ) :
    mixedDiff (fun y ↦ f (y ∘ σ)) α a b x =
      mixedDiff f (α.map σ.symm.toEmbedding) (a ∘ σ) (b ∘ σ) (x ∘ σ) := by
  rw [mixedDiff_def, mixedDiff_def]
  refine Finset.sum_bij (fun β _ ↦ β.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro β hβ; rw [Finset.mem_powerset] at hβ ⊢; exact Finset.map_subset_map.mpr hβ
  · intro _ _ _ _ h; exact Finset.map_injective σ.symm.toEmbedding h
  · intro γ hγ; rw [Finset.mem_powerset] at hγ
    refine ⟨γ.map σ.toEmbedding, Finset.mem_powerset.mpr fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
      rcases Finset.mem_map.mp (hγ hk) with ⟨j', hj', hj'k⟩
      simpa [← hj'k] using hj'
    · ext k; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, ⟨k', hk', hjk⟩, hjk'⟩; subst hjk; simpa [← hjk'] using hk'
      · intro hk; exact ⟨σ k, ⟨k, hk, rfl⟩, σ.symm_apply_apply k⟩
  · intro β _; rw [Finset.card_map, Finset.card_map]
    congr 1; exact congrArg f (cornerPoint_comp_perm σ α β a b x)

private theorem variationFiniteSum_comp_perm {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) (σ : Equiv.Perm (Fin d))
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ α (fun y ↦ f (y ∘ σ)) m a b x =
      variationFiniteSum (Λ ∘ σ) (α.map σ.symm.toEmbedding) f
        (m ∘ σ) (fun j ↦ a (σ j)) (fun j ↦ b (σ j)) (x ∘ σ) := by
  rw [variationFiniteSum_def, variationFiniteSum_def]
  refine Finset.sum_bij (fun g _ ↦ g ∘ σ) ?_ ?_ ?_ ?_
  · intro g hg; rw [mem_boxIndexFinset_iff] at hg ⊢
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩; simpa using hg.1 k hk
    · exact hg.2 (σ j) fun hmem ↦
        hj (Finset.mem_map.mpr ⟨σ j, hmem, σ.symm_apply_apply j⟩)
  · intro _ _ _ _ heq; ext k; simpa using congrFun heq (σ.symm k)
  · intro g' hg'; rw [mem_boxIndexFinset_iff] at hg'
    refine ⟨g' ∘ σ.symm, mem_boxIndexFinset_iff.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
      funext fun k ↦ by simp⟩
    · simpa using hg'.1 (σ.symm j) (Finset.mem_map_of_mem _ hj)
    · refine hg'.2 (σ.symm j) fun h ↦ ?_
      rcases Finset.mem_map.mp h with ⟨k, hk, hkj⟩; exact hj (σ.symm.injective hkj ▸ hk)
  · intro g hg; rw [mem_boxIndexFinset_iff] at hg
    have hcongr :
        mixedDiff f (α.map σ.symm.toEmbedding)
          (selectEndpoint (fun j ↦ a (σ j)) (g ∘ σ))
          (selectEndpoint (fun j ↦ b (σ j)) (g ∘ σ)) (x ∘ σ) =
        mixedDiff f (α.map σ.symm.toEmbedding)
          ((selectEndpoint a g) ∘ σ) ((selectEndpoint b g) ∘ σ) (x ∘ σ) := by
      refine mixedDiff_congr_endpoints f ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk; rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
        have hlt : (g ∘ σ) (σ.symm j) < m (σ (σ.symm j)) := by simpa using hg.1 j hj
        simp only [Function.comp_apply, Equiv.toEmbedding_apply]
        rw [selectEndpoint_apply_of_lt (fun i ↦ a (σ i)) (g ∘ σ) hlt,
          selectEndpoint_apply_of_lt a g hlt]; rfl
      · intro k hk; rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
        have hlt : (g ∘ σ) (σ.symm j) < m (σ (σ.symm j)) := by simpa using hg.1 j hj
        simp only [Function.comp_apply, Equiv.toEmbedding_apply]
        rw [selectEndpoint_apply_of_lt (fun i ↦ b (σ i)) (g ∘ σ) hlt,
          selectEndpoint_apply_of_lt b g hlt]; rfl
    rw [hcongr, ← mixedDiff_comp_perm]; congr 2; rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp

private theorem indexSetVariation_comp_perm_le {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) (σ : Equiv.Perm (Fin d)) :
    indexSetVariation Λ α (fun y ↦ f (y ∘ σ)) ≤
      indexSetVariation (Λ ∘ σ) (α.map σ.symm.toEmbedding) f := by
  rw [indexSetVariation_def]; refine iSup₂_le fun x hx ↦ ?_; rw [sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [variationFiniteSum_comp_perm]
  exact variationFiniteSum_le_indexSetVariation (Λ ∘ σ) (α.map σ.symm.toEmbedding) f
    (fun j ↦ hab (σ j)) (mem_torusCube_iff.mpr fun j ↦ (mem_torusCube_iff.mp hx) (σ j))

private theorem indexSetVariation_comp_perm {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) (σ : Equiv.Perm (Fin d)) :
    indexSetVariation Λ α (fun y ↦ f (y ∘ σ)) =
      indexSetVariation (Λ ∘ σ) (α.map σ.symm.toEmbedding) f := by
  refine le_antisymm (indexSetVariation_comp_perm_le Λ α f σ) ?_
  have hback := indexSetVariation_comp_perm_le (Λ ∘ σ) (α.map σ.symm.toEmbedding)
    (fun y ↦ f (y ∘ σ)) σ.symm
  have hf_eq : (fun y : Fin d → ℝ ↦ f ((y ∘ σ.symm) ∘ σ)) = f :=
    funext fun y ↦ congrArg f (funext fun k ↦ by simp)
  have hΛ_eq : (Λ ∘ σ) ∘ σ.symm = Λ :=
    funext fun j ↦ funext fun k ↦ congrArg (fun x ↦ Λ x k) (σ.apply_symm_apply j)
  have hα_eq : (α.map σ.symm.toEmbedding).map σ.symm.symm.toEmbedding = α := by
    ext k; simp only [Finset.mem_map, Equiv.symm_symm, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ⟨j', hj', hjj⟩, hjk⟩ ↦ by subst hjj; simpa [← hjk] using hj',
      fun hk ↦ ⟨σ.symm k, ⟨k, hk, rfl⟩, σ.apply_symm_apply k⟩⟩
  simpa only [hf_eq, hΛ_eq, hα_eq] using hback

private theorem mem_bvH_comp_perm {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (σ : Equiv.Perm (Fin d)) (hf : f ∈ BVH d) :
    (fun y ↦ f (y ∘ σ)) ∈ BVH d := by
  rw [mem_bvH_iff, mem_bvLambda_iff, totalVariationIso_def, totalVariation_def] at hf ⊢
  have heq :
      ∑ α ∈ nonemptyIndexSets d,
          indexSetVariation (fun _ ↦ harmonicSeq) α (fun y ↦ f (y ∘ σ)) =
        ∑ α ∈ nonemptyIndexSets d, indexSetVariation (fun _ ↦ harmonicSeq) α f := by
    refine Finset.sum_bij (fun α _ ↦ α.map σ.symm.toEmbedding)
      (fun α hα ↦ mem_nonemptyIndexSets_iff.mpr (mem_nonemptyIndexSets_iff.mp hα).map)
      (fun _ _ _ _ h ↦ Finset.map_injective σ.symm.toEmbedding h) (fun γ hγ ↦ ?_)
      (fun α _ ↦ indexSetVariation_comp_perm (fun _ ↦ harmonicSeq) α f σ)
    refine ⟨γ.map σ.toEmbedding, mem_nonemptyIndexSets_iff.mpr
      (mem_nonemptyIndexSets_iff.mp hγ).map, ?_⟩
    ext k; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ⟨k', hk', hkk⟩, hjk⟩ ↦ by subst hkk; simpa [← hjk] using hk',
      fun hk ↦ ⟨σ k, ⟨k, hk, rfl⟩, σ.symm_apply_apply k⟩⟩
  rwa [heq]

private theorem shiftedIndexSetVariation_singleton_comp_swap {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (k₀ i : Fin d) (n : ℕ) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {k₀} k₀ n
        (fun y ↦ f (y ∘ Equiv.swap k₀ i)) =
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {i} i n f := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap k₀ i
  rw [shiftedIndexSetVariation_def, shiftedIndexSetVariation_def, indexSetVariation_comp_perm]
  have hΛ :
      (Function.update (fun _ : Fin d ↦ harmonicSeq) k₀ (shiftSeq harmonicSeq n)) ∘ σ =
        Function.update (fun _ : Fin d ↦ harmonicSeq) i (shiftSeq harmonicSeq n) := by
    ext j s; simp only [Function.comp_apply]
    by_cases hj : j = i
    · subst hj; simp [σ]
    · have hne : σ j ≠ k₀ := fun h0 ↦ hj (by simpa [σ] using congrArg σ h0)
      simp [hj, hne]
  have hα : ({k₀} : Finset (Fin d)).map σ.symm.toEmbedding = {i} := by
    ext k; simp only [Finset.mem_map, Finset.mem_singleton, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ha, hb⟩ ↦ by subst ha; rw [← hb]; simp [σ],
      fun hk ↦ ⟨k₀, rfl, by rw [hk]; simp [σ]⟩⟩
  rw [hΛ, hα]

private def reflectY (f : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ f ![x 0, 2 * Real.pi - x 1]

private theorem reflectY_involutive (f : (Fin 2 → ℝ) → ℝ) : reflectY (reflectY f) = f := by
  ext x; dsimp [reflectY]; congr 1; ext k; fin_cases k <;> simp

private theorem mixedDiff_reflectY (f : (Fin 2 → ℝ) → ℝ)
    (α : Finset (Fin 2)) (u v x : Fin 2 → ℝ) :
    mixedDiff (reflectY f) α u v x =
      (if (1 : Fin 2) ∈ α then (-1 : ℝ) else 1) *
        mixedDiff f α ![u 0, 2 * Real.pi - v 1] ![v 0, 2 * Real.pi - u 1]
          ![x 0, 2 * Real.pi - x 1] := by
  let u' : Fin 2 → ℝ := ![u 0, 2 * Real.pi - v 1]
  let v' : Fin 2 → ℝ := ![v 0, 2 * Real.pi - u 1]
  let x' : Fin 2 → ℝ := ![x 0, 2 * Real.pi - x 1]
  have hnot : ∀ (γ : Finset (Fin 2)), (1 : Fin 2) ∉ γ → ∀ y : Fin 2 → ℝ,
      mixedDiff (reflectY f) γ u v y = mixedDiff f γ u' v' ![y 0, 2 * Real.pi - y 1] := by
    intro γ hγ y; rw [mixedDiff_def, mixedDiff_def]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Finset.mem_powerset] at hβ
    congr 1; dsimp [reflectY]; congr 1; ext k; fin_cases k <;> simp [hγ]
    · by_cases hkγ : (0 : Fin 2) ∈ γ
      · by_cases hkβ : (0 : Fin 2) ∈ β <;> simp [hkγ, hkβ, v', u']
      · simp [hkγ]
  by_cases h1 : (1 : Fin 2) ∈ α
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    have hα : insert (1 : Fin 2) (α.erase 1) = α := Finset.insert_erase h1
    conv_lhs => rw [← hα]
    conv_rhs => arg 2; rw [← hα]
    rw [mixedDiff_insert _ (Finset.notMem_erase 1 α),
      mixedDiff_insert _ (Finset.notMem_erase 1 α),
      hnot (α.erase 1) (Finset.notMem_erase 1 α) _,
      hnot (α.erase 1) (Finset.notMem_erase 1 α) _]
    have hupd_v :
        ![(Function.update x 1 (v 1)) 0, 2 * Real.pi - (Function.update x 1 (v 1)) 1] =
          Function.update x' 1 (u' 1) := by ext k; fin_cases k <;> simp [u', x']
    have hupd_u :
        ![(Function.update x 1 (u 1)) 0, 2 * Real.pi - (Function.update x 1 (u 1)) 1] =
          Function.update x' 1 (v' 1) := by ext k; fin_cases k <;> simp [v', x']
    rw [hupd_v, hupd_u]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), one_mul]; exact hnot α h1 x

private theorem indexSetVariation_reflectY_le (Λ : Fin 2 → ℕ → ℝ)
    (α : Finset (Fin 2)) (f : (Fin 2 → ℝ) → ℝ) :
    indexSetVariation Λ α (reflectY f) ≤ indexSetVariation Λ α f := by
  rw [indexSetVariation_def]; refine iSup₂_le fun x hx ↦ ?_; rw [sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  let a' : ∀ j : Fin 2, Fin (m j) → ℝ :=
    fun j ↦ if j = 1 then fun k ↦ 2 * Real.pi - b j k else a j
  let b' : ∀ j : Fin 2, Fin (m j) → ℝ :=
    fun j ↦ if j = 1 then fun k ↦ 2 * Real.pi - a j k else b j
  let x' : Fin 2 → ℝ := ![x 0, 2 * Real.pi - x 1]
  have hab' : ∀ j : Fin 2, IsTorusIntervalFamily (m j) (a' j) (b' j) := fun j ↦ by
    by_cases hj : j = 1
    · subst hj; rw [isTorusIntervalFamily_iff]
      have h1 := isTorusIntervalFamily_iff.mp (hab 1)
      refine ⟨fun k ↦ by have hk := h1.1 k; simp only [a', b', ↓reduceIte]; exact
        ⟨by linarith, by linarith, by linarith⟩, fun i j hij ↦ ?_⟩
      have hd := h1.2 hij
      dsimp only; rw [Set.disjoint_left]; intro t hti htj
      simp only [a', b', ↓reduceIte, Set.mem_Ioo] at hti htj
      exact Set.disjoint_left.mp hd
        (⟨by linarith, by linarith⟩ : 2 * Real.pi - t ∈ Set.Ioo (a 1 i) (b 1 i))
        ⟨by linarith, by linarith⟩
    · simpa [a', b', hj] using hab j
  have hx' : x' ∈ torusCube 2 := by
    rw [mem_torusCube_iff] at hx ⊢; intro j
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj0
    · obtain rfl : j = 0 := Fin.ext hj0
      dsimp only [x', Matrix.cons_val_zero]; exact hx 0
    · obtain rfl : j = 1 := Fin.ext hj0
      change 0 ≤ 2 * Real.pi - x 1 ∧ 2 * Real.pi - x 1 ≤ 2 * Real.pi
      exact ⟨by linarith only [(hx 1).2], by linarith only [(hx 1).1]⟩
  have hsum : variationFiniteSum Λ α (reflectY f) m a b x =
      variationFiniteSum Λ α f m a' b' x' := by
    rw [variationFiniteSum_def, variationFiniteSum_def]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [mem_boxIndexFinset_iff] at hg; rw [mixedDiff_reflectY]
    have hcongr :
        mixedDiff f α
          ![selectEndpoint a g 0, 2 * Real.pi - selectEndpoint b g 1]
          ![selectEndpoint b g 0, 2 * Real.pi - selectEndpoint a g 1]
          ![x 0, 2 * Real.pi - x 1] =
        mixedDiff f α (selectEndpoint a' g) (selectEndpoint b' g) x' := by
      refine mixedDiff_congr_endpoints f ?_ ?_ (fun _ _ ↦ rfl) <;>
        · intro k hk; rcases (by omega : k.val = 0 ∨ k.val = 1) with hk0 | hk0
          · obtain rfl : k = 0 := Fin.ext hk0; have hlt := hg.1 0 hk
            dsimp only [Matrix.cons_val_zero]
            rw [selectEndpoint_apply_of_lt _ g hlt, selectEndpoint_apply_of_lt _ g hlt]
            simp [a', b']
          · obtain rfl : k = 1 := Fin.ext hk0; have hlt := hg.1 1 hk
            dsimp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rw [selectEndpoint_apply_of_lt _ g hlt, selectEndpoint_apply_of_lt _ g hlt]
            simp [a', b']
    rw [hcongr, abs_mul]
    have hsign : |(if (1 : Fin 2) ∈ α then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hsign, one_mul]
  rw [hsum]; exact variationFiniteSum_le_indexSetVariation Λ α f hab' hx'

private theorem indexSetVariation_reflectY (Λ : Fin 2 → ℕ → ℝ)
    (α : Finset (Fin 2)) (f : (Fin 2 → ℝ) → ℝ) :
    indexSetVariation Λ α (reflectY f) = indexSetVariation Λ α f := by
  refine le_antisymm (indexSetVariation_reflectY_le Λ α f) ?_
  have h := indexSetVariation_reflectY_le Λ α (reflectY f); rwa [reflectY_involutive] at h

private theorem mem_bvH_reflectY {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2) :
    reflectY f ∈ BVH 2 := by
  rw [mem_bvH_iff, mem_bvLambda_iff, totalVariationIso_def, totalVariation_def] at hf ⊢
  rwa [Finset.sum_congr rfl fun α _ ↦ indexSetVariation_reflectY (fun _ ↦ harmonicSeq) α f]

/-! ## Section 2: Explicit 1D Slice and 2D Mixed-Difference Variation Bounds -/

private theorem variationFiniteSum_singleton_zero_one {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin 1 → ℝ) → ℝ) (m : Fin 1 → ℕ)
    (a b : ∀ j : Fin 1, Fin (m j) → ℝ) (z : Fin 1 → ℝ) :
    variationFiniteSum (Function.update (fun _ : Fin 1 ↦ harmonicSeq) 0 (shiftSeq harmonicSeq n))
        {0} g m a b z =
      ENNReal.ofReal
        (weightedHarmonicSum n (fun k ↦ |g (fun _ ↦ b 0 k) - g (fun _ ↦ a 0 k)|)) := by
  rw [variationFiniteSum_def, weightedHarmonicSum_def,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  let emb : Fin (m 0) → (Fin 1 → ℕ) := fun k _ ↦ k.val
  have hbox : boxIndexFinset ({0} : Finset (Fin 1)) m = Finset.univ.image emb := by
    ext q; simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1q, _⟩; exact ⟨⟨q 0, h1q 0 rfl⟩, funext fun i ↦ by fin_cases i; rfl⟩
    · rintro ⟨k, hk⟩; subst hk
      exact ⟨fun j _ ↦ by fin_cases j; exact k.isLt,
        fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩
  rw [hbox, Finset.sum_image (fun _ _ _ _ heq ↦ Fin.ext (congrFun heq 0))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_singleton, Function.update_self, shiftSeq_apply, harmonicSeq_apply,
    mixedDiff_singleton, selectEndpoint_apply_of_lt a (emb k) k.isLt,
    selectEndpoint_apply_of_lt b (emb k) k.isLt]
  have hup_b : Function.update z 0 (b 0 ⟨emb k 0, k.isLt⟩) = fun _ ↦ b 0 k :=
    funext fun j ↦ by fin_cases j; rfl
  have hup_a : Function.update z 0 (a 0 ⟨emb k 0, k.isLt⟩) = fun _ ↦ a 0 k :=
    funext fun j ↦ by fin_cases j; rfl
  have hidx : n + (emb k 0 + 1) - 1 = n + k.val := rfl
  rw [hup_b, hup_a, hidx, abs_of_pos (a := ((n + k.val : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 0 < n + k.val))]

private theorem shiftedIndexSetVariation_one_of_weightedHarmonicSum_le {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin 1 → ℝ) → ℝ) {B : ℝ≥0∞}
    (hB : ∀ (m : ℕ) (a b : Fin m → ℝ), IsTorusIntervalFamily m a b →
      ENNReal.ofReal
        (weightedHarmonicSum n (fun k ↦ |g (fun _ ↦ b k) - g (fun _ ↦ a k)|)) ≤ B) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n g ≤ B := by
  rw [shiftedIndexSetVariation_def, indexSetVariation_def]
  refine iSup₂_le fun z _ ↦ ?_; rw [sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [variationFiniteSum_singleton_zero_one hn]; exact hB (m 0) (a 0) (b 0) (hab 0)

private theorem ofReal_weightedHarmonicSum_le_shifted_one {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin 1 → ℝ) → ℝ) {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b) :
    ENNReal.ofReal (weightedHarmonicSum n (fun k ↦ |g (fun _ ↦ b k) - g (fun _ ↦ a k)|)) ≤
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n g := by
  rw [shiftedIndexSetVariation_def, indexSetVariation_def]
  refine le_trans ?_ (le_biSup (fun x ↦ _) (zero_mem_torusCube 1))
  rw [sliceVariation_def, ← variationFiniteSum_singleton_zero_one hn g (fun _ ↦ m)
    (fun _ ↦ a) (fun _ ↦ b) 0]
  exact le_iSup_of_le (fun _ ↦ m) <| le_iSup_of_le (fun _ ↦ a) <|
    le_iSup_of_le (fun _ ↦ b) <| le_iSup_of_le (fun _ ↦ hab) le_rfl

private theorem variationFiniteSum_singleton_zero_two {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin 2 → ℝ) → ℝ) (m : Fin 2 → ℕ)
    (a b : ∀ j : Fin 2, Fin (m j) → ℝ) (x : Fin 2 → ℝ) :
    variationFiniteSum (Function.update (fun _ : Fin 2 ↦ harmonicSeq) 0 (shiftSeq harmonicSeq n))
        {0} f m a b x =
      ENNReal.ofReal (weightedHarmonicSum n (fun k ↦ |f ![b 0 k, x 1] - f ![a 0 k, x 1]|)) := by
  rw [variationFiniteSum_def, weightedHarmonicSum_def,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  let emb : Fin (m 0) → (Fin 2 → ℕ) := fun k j ↦ if j = 0 then k.val else 0
  have hbox : boxIndexFinset ({0} : Finset (Fin 2)) m = Finset.univ.image emb := by
    ext g; simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨⟨g 0, h1 0 rfl⟩, funext fun j ↦ ?_⟩
      fin_cases j
      · simp [emb]
      · simp [emb, h2 1 (by decide)]
    · rintro ⟨k, rfl⟩; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · subst hj; simp [emb]
      · fin_cases j <;> simp [emb] at hj ⊢
  rw [hbox, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Fin.ext (by simpa [emb] using congrFun heq 0))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : emb k 0 < m 0 := by simp [emb]
  rw [Finset.prod_singleton, Function.update_self, shiftSeq_apply, harmonicSeq_apply,
    mixedDiff_singleton, selectEndpoint_apply_of_lt a (emb k) hlt,
    selectEndpoint_apply_of_lt b (emb k) hlt]
  have hup_b : Function.update x 0 (b 0 ⟨emb k 0, hlt⟩) = ![b 0 k, x 1] := by
    ext j; fin_cases j <;> simp [emb]
  have hup_a : Function.update x 0 (a 0 ⟨emb k 0, hlt⟩) = ![a 0 k, x 1] := by
    ext j; fin_cases j <;> simp [emb]
  have hidx : n + (emb k 0 + 1) - 1 = n + k.val := rfl
  rw [hidx, hup_b, hup_a, abs_of_pos (a := ((n + k.val : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 0 < n + k.val))]

private theorem shiftedIndexSetVariation_zero_two_eq (f : (Fin 2 → ℝ) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f =
      ⨆ y ∈ torusInterval,
        ⨆ (m : ℕ) (a : Fin m → ℝ) (b : Fin m → ℝ) (_ : IsTorusIntervalFamily m a b),
          ENNReal.ofReal (weightedHarmonicSum n (fun k ↦ |f ![b k, y] - f ![a k, y]|)) := by
  rw [shiftedIndexSetVariation_def, indexSetVariation_def]; simp_rw [sliceVariation_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦
      iSup_le fun hab ↦ ?_
    rw [variationFiniteSum_singleton_zero_two hn]
    have hx1 : x 1 ∈ torusInterval := mem_torusInterval_iff.mpr ((mem_torusCube_iff.mp hx) 1)
    refine le_trans ?_ (le_biSup (fun y ↦ _) hx1)
    exact le_iSup_of_le (m 0) <| le_iSup_of_le (a 0) <| le_iSup_of_le (b 0) <|
      le_iSup_of_le (hab 0) le_rfl
  · refine iSup₂_le fun y hy ↦ iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦
      iSup_le fun hab ↦ ?_
    let x₀ : Fin 2 → ℝ := ![0, y]
    have hx₀ : x₀ ∈ torusCube 2 := by
      rw [mem_torusCube_iff]; intro j
      rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj0
      · obtain rfl : j = 0 := Fin.ext hj0; exact ⟨le_rfl, by positivity⟩
      · obtain rfl : j = 1 := Fin.ext hj0; exact mem_torusInterval_iff.mp hy
    refine le_trans ?_ (le_biSup (fun x ↦ _) hx₀)
    have heq := variationFiniteSum_singleton_zero_two hn f (fun _ ↦ m) (fun _ ↦ a) (fun _ ↦ b) x₀
    have hx₀1 : x₀ 1 = y := rfl
    rw [hx₀1] at heq; rw [← heq]
    exact le_iSup_of_le (fun _ ↦ m) <| le_iSup_of_le (fun _ ↦ a) <|
      le_iSup_of_le (fun _ ↦ b) <| le_iSup_of_le (fun _ ↦ hab) le_rfl

private theorem shiftedIndexSetVariation_zero_one_eq (f : (Fin 2 → ℝ) → ℝ) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 1 f =
      indexSetVariation (fun _ ↦ harmonicSeq) {0} f := by
  rw [shiftedIndexSetVariation_def]; congr 1; ext j s; fin_cases j <;> simp

private theorem shiftedIndexSetVariation_zero_anti (f : (Fin 2 → ℝ) → ℝ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n₂ f ≤
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n₁ f := by
  rw [shiftedIndexSetVariation_zero_two_eq f (hn₁.trans hle),
    shiftedIndexSetVariation_zero_two_eq f hn₁]
  refine iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    iSup_mono fun _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal (weightedHarmonicSum_anti hn₁ hle (fun _ ↦ abs_nonneg _))

private theorem indexSetVariation_le_totalVariationIso {d : ℕ} (Λ : ℕ → ℝ)
    (α : Finset (Fin d)) (hα : α.Nonempty) (f : (Fin d → ℝ) → ℝ) :
    indexSetVariation (fun _ ↦ Λ) α f ≤ totalVariationIso d Λ f := by
  rw [totalVariationIso_def, totalVariation_def]
  exact Finset.single_le_sum (fun β _ ↦ (zero_le : 0 ≤ indexSetVariation (fun _ ↦ Λ) β f))
    (mem_nonemptyIndexSets_iff.mpr hα)

private theorem indexSetVariation_lt_top_of_mem_bvH {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ BVH d) {α : Finset (Fin d)} (hα : α.Nonempty) :
    indexSetVariation (fun _ ↦ harmonicSeq) α f < ⊤ :=
  (indexSetVariation_le_totalVariationIso harmonicSeq α hα f).trans_lt
    (mem_bvLambda_iff.mp (mem_bvH_iff.mp hf))

private theorem shiftedIndexSetVariation_zero_lt_top {f : (Fin 2 → ℝ) → ℝ}
    (hf : f ∈ BVH 2) {n : ℕ} (hn : 1 ≤ n) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f < ⊤ := by
  calc shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f
      ≤ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 1 f :=
        shiftedIndexSetVariation_zero_anti f le_rfl hn
    _ = indexSetVariation (fun _ ↦ harmonicSeq) {0} f :=
        shiftedIndexSetVariation_zero_one_eq f
    _ < ⊤ := indexSetVariation_lt_top_of_mem_bvH hf (Finset.singleton_nonempty 0)

private theorem nonemptyIndexSets_one_eq : nonemptyIndexSets 1 = {({0} : Finset (Fin 1))} := by
  ext α; rw [mem_nonemptyIndexSets_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k = 0 := Subsingleton.elim k 0
    rw [hk0] at hk
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun j _ ↦ Subsingleton.elim j 0⟩
  · rintro rfl; exact Finset.singleton_nonempty 0

private theorem mem_bvH_one_slice0 {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {y : ℝ} (hy : y ∈ torusInterval) :
    (fun z : Fin 1 → ℝ ↦ f ![z 0, y]) ∈ BVH 1 := by
  let g : (Fin 1 → ℝ) → ℝ := fun z ↦ f ![z 0, y]
  rw [mem_bvH_iff, mem_bvLambda_iff, totalVariationIso_def, totalVariation_def,
    nonemptyIndexSets_one_eq, Finset.sum_singleton]
  have h1 : indexSetVariation (fun _ ↦ harmonicSeq) {0} g =
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 1 g := by
    rw [shiftedIndexSetVariation_def]; congr 1; ext j s; fin_cases j; simp
  rw [h1]
  refine lt_of_le_of_lt ?_ (indexSetVariation_lt_top_of_mem_bvH hf (Finset.singleton_nonempty 0))
  refine shiftedIndexSetVariation_one_of_weightedHarmonicSum_le le_rfl g fun m a b hab ↦ ?_
  rw [← shiftedIndexSetVariation_zero_one_eq f, shiftedIndexSetVariation_zero_two_eq f le_rfl]
  refine le_trans ?_ (le_biSup (fun _ ↦ _) hy)
  exact le_iSup_of_le m <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab le_rfl

private theorem weightedHarmonicSum_slice_le {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ∈ torusInterval)
    {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b) :
    weightedHarmonicSum n (fun k ↦ |f ![b k, y] - f ![a k, y]|) ≤
      (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f).toReal := by
  have hle : ENNReal.ofReal (weightedHarmonicSum n (fun k ↦ |f ![b k, y] - f ![a k, y]|)) ≤
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f := by
    rw [shiftedIndexSetVariation_zero_two_eq f hn]
    refine le_trans ?_ (le_biSup (fun _ ↦ _) hy)
    exact le_iSup_of_le m <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab le_rfl
  rw [← ENNReal.ofReal_toReal (shiftedIndexSetVariation_zero_lt_top hf hn).ne] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private theorem weightedHarmonicSum_slice_le_total {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ∈ torusInterval)
    {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b) :
    weightedHarmonicSum n (fun k ↦ |f ![b k, y] - f ![a k, y]|) ≤
      (totalVariationIso 2 harmonicSeq f).toReal := by
  refine (weightedHarmonicSum_slice_le hf hn hy hab).trans ?_
  refine ENNReal.toReal_mono (mem_bvLambda_iff.mp (mem_bvH_iff.mp hf)).ne ?_
  exact (shiftedIndexSetVariation_zero_anti f le_rfl hn).trans
    ((shiftedIndexSetVariation_zero_one_eq f).symm ▸
      indexSetVariation_le_totalVariationIso harmonicSeq {0} (Finset.singleton_nonempty 0) f)

private theorem weightedHarmonicSum_diff_slice_le {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {N : ℕ} (hN : 1 ≤ N) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ torusInterval) (hy₂ : y₂ ∈ torusInterval)
    {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b) :
    weightedHarmonicSum N
        (fun k ↦ |(f ![b k, y₁] - f ![b k, y₂]) - (f ![a k, y₁] - f ![a k, y₂])|) ≤
      2 * (totalVariationIso 2 harmonicSeq f).toReal := by
  refine (weightedHarmonicSum_anti le_rfl hN (fun _ ↦ abs_nonneg _)).trans ?_
  have hsplit :
      weightedHarmonicSum 1
          (fun k ↦ |(f ![b k, y₁] - f ![b k, y₂]) - (f ![a k, y₁] - f ![a k, y₂])|) ≤
        weightedHarmonicSum 1 (fun k ↦ |f ![b k, y₁] - f ![a k, y₁]|) +
          weightedHarmonicSum 1 (fun k ↦ |f ![b k, y₂] - f ![a k, y₂]|) := by
    rw [weightedHarmonicSum_def, weightedHarmonicSum_def, weightedHarmonicSum_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [show (f ![b k, y₁] - f ![b k, y₂]) - (f ![a k, y₁] - f ![a k, y₂]) =
        (f ![b k, y₁] - f ![a k, y₁]) - (f ![b k, y₂] - f ![a k, y₂]) by ring]
    exact abs_sub _ _
  linarith [weightedHarmonicSum_slice_le_total hf le_rfl hy₁ hab,
    weightedHarmonicSum_slice_le_total hf le_rfl hy₂ hab]

private theorem weightedHarmonicSum_coord1_le {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {x : ℝ} (hx : x ∈ torusInterval)
    {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b) :
    weightedHarmonicSum 1 (fun k ↦ |f ![x, b k] - f ![x, a k]|) ≤
      (totalVariationIso 2 harmonicSeq f).toReal := by
  have hx₀ : ![x, 0] ∈ torusCube 2 := by
    rw [mem_torusCube_iff]; intro j
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj0
    · obtain rfl : j = 0 := Fin.ext hj0; exact mem_torusInterval_iff.mp hx
    · obtain rfl : j = 1 := Fin.ext hj0; exact ⟨le_rfl, by positivity⟩
  have hle := variationFiniteSum_le_indexSetVariation
    (fun _ : Fin 2 ↦ harmonicSeq) ({1} : Finset (Fin 2)) f
    (m := fun _ ↦ m) (a := fun _ ↦ a) (b := fun _ ↦ b) (fun _ ↦ hab) hx₀
  have heval :
      variationFiniteSum (fun _ : Fin 2 ↦ harmonicSeq) ({1} : Finset (Fin 2)) f
        (fun _ ↦ m) (fun _ ↦ a) (fun _ ↦ b) ![x, 0] =
      ENNReal.ofReal (weightedHarmonicSum 1 (fun k ↦ |f ![x, b k] - f ![x, a k]|)) := by
    rw [variationFiniteSum_def, weightedHarmonicSum_def,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    let emb : Fin m → (Fin 2 → ℕ) := fun k j ↦ if j = 1 then k.val else 0
    have hbox : boxIndexFinset ({1} : Finset (Fin 2)) (fun _ ↦ m) = Finset.univ.image emb := by
      ext g; simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨⟨g 1, h1 1 rfl⟩, funext fun j ↦ ?_⟩
        fin_cases j
        · simp [emb, h2 0 (by decide)]
        · simp [emb]
      · rintro ⟨k, rfl⟩; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · subst hj; simp [emb]
        · fin_cases j <;> simp [emb] at hj ⊢
    rw [hbox, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Fin.ext (by simpa [emb] using congrFun heq 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : emb k 1 < m := by simp [emb]
    rw [Finset.prod_singleton, harmonicSeq_apply, mixedDiff_singleton,
      selectEndpoint_apply_of_lt _ (emb k) hlt, selectEndpoint_apply_of_lt _ (emb k) hlt]
    have hup_b : Function.update ![x, 0] 1 (b ⟨emb k 1, hlt⟩) = ![x, b k] := by
      ext j; fin_cases j <;> simp [emb]
    have hup_a : Function.update ![x, 0] 1 (a ⟨emb k 1, hlt⟩) = ![x, a k] := by
      ext j; fin_cases j <;> simp [emb]
    rw [hup_b, hup_a]; simp only [emb, ↓reduceIte]
    rw [abs_of_pos (a := ((k.val + 1 : ℕ) : ℝ)) (by positivity), Nat.add_comm 1 k.val]
  rw [heval] at hle
  have hle' := hle.trans (indexSetVariation_le_totalVariationIso harmonicSeq {1}
    (Finset.singleton_nonempty 1) f)
  rw [← ENNReal.ofReal_toReal (mem_bvLambda_iff.mp (mem_bvH_iff.mp hf)).ne] at hle'
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle'

private theorem abs_mixedDiff_zero_one (f : (Fin 2 → ℝ) → ℝ) (a b c d : ℝ) :
    |mixedDiff f {0, 1} ![a, c] ![b, d] 0| =
      |(f ![b, c] - f ![b, d]) - (f ![a, c] - f ![a, d])| := by
  have hins : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by
    ext k; fin_cases k <;> simp
  have hupd : ∀ u v : ℝ, Function.update (Function.update (0 : Fin 2 → ℝ) 1 v) 0 u = ![u, v] :=
    fun u v ↦ by ext k; fin_cases k <;> simp
  rw [← hins, mixedDiff_insert _ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
    mixedDiff_singleton, mixedDiff_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hupd, hupd, hupd, hupd, ← abs_neg]; congr 1; ring

private theorem sum_mixedDiff_zero_one_le {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {P K : ℕ} {a b : Fin P → ℝ} {c d : Fin K → ℝ}
    (hab : IsTorusIntervalFamily P a b) (hcd : IsTorusIntervalFamily K c d) :
    ∑ j : Fin K, (1 / ((j.val : ℝ) + 1)) *
        ∑ i : Fin P, |mixedDiff f {0, 1} ![a i, c j] ![b i, d j] 0| / ((i.val : ℝ) + 1) ≤
      (totalVariationIso 2 harmonicSeq f).toReal := by
  let mFam : Fin 2 → ℕ := fun k ↦ if k = 0 then P else K
  let aFam : ∀ k : Fin 2, Fin (mFam k) → ℝ := fun k ↦
    if h : k = 0 then fun i ↦ a ⟨i.val, by simpa [mFam, h] using i.isLt⟩
    else fun j ↦ c ⟨j.val, by simpa [mFam, h] using j.isLt⟩
  let bFam : ∀ k : Fin 2, Fin (mFam k) → ℝ := fun k ↦
    if h : k = 0 then fun i ↦ b ⟨i.val, by simpa [mFam, h] using i.isLt⟩
    else fun j ↦ d ⟨j.val, by simpa [mFam, h] using j.isLt⟩
  have hfam : ∀ k : Fin 2, IsTorusIntervalFamily (mFam k) (aFam k) (bFam k) := fun k ↦ by
    fin_cases k
    · simpa [mFam, aFam, bFam] using hab
    · simpa [mFam, aFam, bFam] using hcd
  have hle := variationFiniteSum_le_indexSetVariation
    (fun _ : Fin 2 ↦ harmonicSeq) ({0, 1} : Finset (Fin 2)) f hfam (zero_mem_torusCube 2)
  let emb : Fin P × Fin K → (Fin 2 → ℕ) := fun p k ↦ if k = 0 then p.1.val else p.2.val
  have hbox : boxIndexFinset ({0, 1} : Finset (Fin 2)) mFam = Finset.univ.image emb := by
    ext g; simp only [mem_boxIndexFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, _⟩
      refine ⟨(⟨g 0, by simpa [mFam] using h1 0 (by simp)⟩,
        ⟨g 1, by simpa [mFam] using h1 1 (by simp)⟩), funext fun k ↦ ?_⟩
      fin_cases k <;> simp [emb]
    · rintro ⟨p, rfl⟩; refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩
      · fin_cases k <;> simp [emb, mFam]
      · fin_cases k <;> simp at hk
  have heval :
      variationFiniteSum (fun _ : Fin 2 ↦ harmonicSeq) ({0, 1} : Finset (Fin 2)) f
        mFam aFam bFam 0 =
      ENNReal.ofReal
        (∑ j : Fin K, (1 / ((j.val : ℝ) + 1)) *
          ∑ i : Fin P, |mixedDiff f {0, 1} ![a i, c j] ![b i, d j] 0| / ((i.val : ℝ) + 1)) := by
    rw [variationFiniteSum_def, hbox, Finset.sum_image]
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]; congr 1
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : emb (i, j) 0 < mFam 0 := by simp [emb, mFam]
      have h1 : emb (i, j) 1 < mFam 1 := by simp [emb, mFam]
      have hsel : ∀ (x : Fin P → ℝ) (y : Fin K → ℝ) (fFam : ∀ k : Fin 2, Fin (mFam k) → ℝ),
          (∀ t, fFam 0 t = x ⟨t.val, by simp [mFam]⟩) →
          (∀ t, fFam 1 t = y ⟨t.val, by simp [mFam]⟩) →
          selectEndpoint fFam (emb (i, j)) = ![x i, y j] := fun x y fFam hx hy ↦ by
        ext k; rcases (by omega : k.val = 0 ∨ k.val = 1) with hk0 | hk0
        · obtain rfl : k = 0 := Fin.ext hk0
          rw [selectEndpoint_apply_of_lt fFam (emb (i, j)) h0, hx]; rfl
        · obtain rfl : k = 1 := Fin.ext hk0
          rw [selectEndpoint_apply_of_lt fFam (emb (i, j)) h1, hy]; rfl
      have ha_eq := hsel a c aFam (fun _ ↦ by simp [aFam]) (fun _ ↦ by simp [aFam])
      have hb_eq := hsel b d bFam (fun _ ↦ by simp [bFam]) (fun _ ↦ by simp [bFam])
      have hprod :
          (∏ k ∈ ({0, 1} : Finset (Fin 2)), |harmonicSeq (emb (i, j) k + 1)|) =
            ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1) := by
        rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
        simp only [harmonicSeq_apply, emb, ↓reduceIte, Fin.isValue, one_ne_zero]
        rw [abs_of_pos (a := ((i.val + 1 : ℕ) : ℝ)) (by positivity),
          abs_of_pos (a := ((j.val + 1 : ℕ) : ℝ)) (by positivity)]
        push_cast; rfl
      rw [ha_eq, hb_eq, hprod]; field_simp
    · intro _ _ _ _ heq; ext <;> [exact congrFun heq 0; exact congrFun heq 1]
  rw [heval] at hle
  have hle' := hle.trans (indexSetVariation_le_totalVariationIso harmonicSeq {0, 1} (by simp) f)
  rw [← ENNReal.ofReal_toReal (mem_bvLambda_iff.mp (mem_bvH_iff.mp hf)).ne] at hle'
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle'

/-! ## Section 3: Harmonic Divergence, 1D Left Limits, and Subsequence Extraction -/

private theorem tendsto_sum_finset {α ι : Type*} (S : Finset ι)
    {F : Filter α} {f : ι → α → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x ↦ ∑ i ∈ S, f i x) F (𝓝 (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem exists_sum_one_div_gt (B : ℝ) :
    ∃ K : ℕ, B < ∑ j : Fin K, 1 / ((j.val : ℝ) + 1) := by
  by_contra hcon; push Not at hcon
  have hcon' : ∀ K : ℕ, ∑ m ∈ Finset.range K, 1 / ((m : ℝ) + 1) ≤ B := fun K ↦ by
    have hsum := hcon K
    rwa [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) K] at hsum
  have hsum : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hcon'
  have hsum' : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hsum
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hsum')

private theorem exists_left_limit_slice {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {yStar : ℝ} (hy0 : 0 < yStar) (hypi : yStar ≤ 2 * Real.pi)
    {x : ℝ} (hx : x ∈ torusInterval) :
    ∃ L : ℝ, Tendsto (fun y ↦ f ![x, y]) (𝓝[<] yStar) (𝓝 L) := by
  have hne : (𝓝[<] yStar).NeBot := nhdsWithin_Iio_neBot (le_refl yStar)
  have hcauchy : Cauchy (Filter.map (fun y ↦ f ![x, y]) (𝓝[<] yStar)) := by
    by_contra hnot; rw [Metric.cauchy_iff] at hnot
    have hnot' : ¬ ∀ ε > 0, ∃ t ∈ Filter.map (fun y ↦ f ![x, y]) (𝓝[<] yStar),
        ∀ u ∈ t, ∀ v ∈ t, dist u v < ε := fun h ↦ hnot ⟨hne.map _, h⟩
    push Not at hnot'; rcases hnot' with ⟨η, hη, hosc⟩
    have hstep : ∀ δ : ℝ, δ < yStar →
        ∃ a b : ℝ, max 0 δ < a ∧ a < b ∧ b < yStar ∧ η ≤ |f ![x, b] - f ![x, a]| := by
      intro δ hδ
      have hs : Set.Ioo (max 0 δ) yStar ∈ 𝓝[<] yStar := Ioo_mem_nhdsLT (max_lt hy0 hδ)
      have him : (fun y ↦ f ![x, y]) '' Set.Ioo (max 0 δ) yStar ∈
          Filter.map (fun y ↦ f ![x, y]) (𝓝[<] yStar) :=
        Filter.mem_map.mpr (Filter.mem_of_superset hs (Set.subset_preimage_image _ _))
      rcases hosc _ him with ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, hdist⟩
      rw [Real.dist_eq] at hdist
      have hne_y : y₁ ≠ y₂ := fun h ↦ by subst h; simp only [sub_self, abs_zero] at hdist; linarith
      rcases lt_or_gt_of_ne hne_y with hlt | hlt
      · exact ⟨y₁, y₂, hy₁.1, hlt, hy₂.2, by simpa [abs_sub_comm] using hdist⟩
      · exact ⟨y₂, y₁, hy₂.1, hlt, hy₁.2, hdist⟩
    let stepPair : ℝ × ℝ → ℝ × ℝ := fun p ↦
      if hp : p.2 < yStar then
        (Classical.choose (hstep p.2 hp),
          Classical.choose (Classical.choose_spec (hstep p.2 hp)))
      else (0, 0)
    have hstepPair : ∀ p : ℝ × ℝ, p.2 < yStar →
        max 0 p.2 < (stepPair p).1 ∧ (stepPair p).1 < (stepPair p).2 ∧
          (stepPair p).2 < yStar ∧ η ≤ |f ![x, (stepPair p).2] - f ![x, (stepPair p).1]| := by
      intro p hp; simp only [stepPair, hp, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hstep p.2 hp))
    let seq : ℕ → ℝ × ℝ := Nat.rec (stepPair (0, 0)) (fun _ p ↦ stepPair p)
    have hseq : ∀ k : ℕ, 0 ≤ (seq k).1 ∧ (seq k).1 < (seq k).2 ∧ (seq k).2 < yStar ∧
        η ≤ |f ![x, (seq k).2] - f ![x, (seq k).1]| := fun k ↦ by
      induction k with
      | zero =>
        have h := hstepPair (0, 0) hy0
        exact ⟨(le_max_left 0 0).trans h.1.le, h.2.1, h.2.2.1, h.2.2.2⟩
      | succ k ih =>
        have h := hstepPair (seq k) ih.2.2.1
        exact ⟨(le_max_left 0 (seq k).2).trans h.1.le, h.2.1, h.2.2.1, h.2.2.2⟩
    have hseq_sep : ∀ i j : ℕ, i < j → (seq i).2 < (seq j).1 := fun i j hij ↦ by
      induction j with
      | zero => omega
      | succ j ih =>
        have hjs : (seq j).2 < (seq (j + 1)).1 :=
          lt_of_le_of_lt (le_max_right 0 (seq j).2) (hstepPair (seq j) (hseq j).2.2.1).1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
        · exact ((ih hlt).trans (hseq j).2.1).trans hjs
        · exact hjs
    rcases exists_sum_one_div_gt ((totalVariationIso 2 harmonicSeq f).toReal / η) with ⟨K, hK⟩
    let a : Fin K → ℝ := fun k ↦ (seq k.val).1
    let b : Fin K → ℝ := fun k ↦ (seq k.val).2
    have hfam : IsTorusIntervalFamily K a b := by
      rw [isTorusIntervalFamily_iff]
      refine ⟨fun k ↦ ⟨(hseq k.val).1, (hseq k.val).2.1, (hseq k.val).2.2.1.le.trans hypi⟩,
        fun i j hij ↦ ?_⟩
      change Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))
      rw [Set.disjoint_left]; intro t hti htj
      simp only [Set.mem_Ioo, a, b] at hti htj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · linarith only [hti.2, hseq_sep i.val j.val hlt, htj.1]
      · linarith only [htj.2, hseq_sep j.val i.val hlt, hti.1]
    have hbound := weightedHarmonicSum_coord1_le hf hx hfam
    have hlow : η * (∑ k : Fin K, 1 / ((k.val : ℝ) + 1)) ≤
        weightedHarmonicSum 1 (fun k ↦ |f ![x, b k] - f ![x, a k]|) := by
      rw [weightedHarmonicSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_one_div, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
      exact div_le_div_of_nonneg_right (hseq k.val).2.2.2 (by positivity)
    have hlt_mul : (totalVariationIso 2 harmonicSeq f).toReal <
        η * (∑ k : Fin K, 1 / ((k.val : ℝ) + 1)) := by rwa [div_lt_iff₀' hη] at hK
    linarith only [hbound, hlow, hlt_mul]
  exact CompleteSpace.complete hcauchy

private theorem tendsto_leftLimit {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {yStar : ℝ} (hy0 : 0 < yStar) (hypi : yStar ≤ 2 * Real.pi)
    {x : ℝ} (hx : x ∈ torusInterval) :
    Tendsto (fun y ↦ f ![x, y]) (𝓝[<] yStar)
      (𝓝 (Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![x, y]))) :=
  tendsto_nhds_limUnder (exists_left_limit_slice hf hy0 hypi hx)

private theorem leftLimit_mem_bvH_one {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {yStar : ℝ} (hy0 : 0 < yStar) (hypi : yStar ≤ 2 * Real.pi) :
    (fun z : Fin 1 → ℝ ↦
      Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![z 0, y])) ∈ BVH 1 := by
  let g₁ : (Fin 1 → ℝ) → ℝ := fun z ↦ Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![z 0, y])
  rw [mem_bvH_iff, mem_bvLambda_iff, totalVariationIso_def, totalVariation_def,
    nonemptyIndexSets_one_eq, Finset.sum_singleton]
  have h1 : indexSetVariation (fun _ ↦ harmonicSeq) {0} g₁ =
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 1 g₁ := by
    rw [shiftedIndexSetVariation_def]; congr 1; ext j s; fin_cases j; simp
  rw [h1]
  refine lt_of_le_of_lt ?_ (indexSetVariation_lt_top_of_mem_bvH hf (Finset.singleton_nonempty 0))
  refine shiftedIndexSetVariation_one_of_weightedHarmonicSum_le le_rfl g₁ fun m a b hab ↦ ?_
  have hne : (𝓝[<] yStar).NeBot := nhdsWithin_Iio_neBot (le_refl yStar)
  have htend :
      Tendsto (fun y ↦ weightedHarmonicSum 1 (fun k ↦ |f ![b k, y] - f ![a k, y]|))
        (𝓝[<] yStar)
        (𝓝 (weightedHarmonicSum 1 (fun k ↦ |g₁ (fun _ ↦ b k) - g₁ (fun _ ↦ a k)|))) := by
    simp_rw [weightedHarmonicSum_def]
    refine tendsto_sum_finset Finset.univ fun k _ ↦ ?_
    have hk := (isTorusIntervalFamily_iff.mp hab).1 k
    have ha_mem : a k ∈ torusInterval := mem_torusInterval_iff.mpr ⟨hk.1, hk.2.1.le.trans hk.2.2⟩
    have hb_mem : b k ∈ torusInterval := mem_torusInterval_iff.mpr ⟨hk.1.trans hk.2.1.le, hk.2.2⟩
    exact (((tendsto_leftLimit hf hy0 hypi hb_mem).sub
      (tendsto_leftLimit hf hy0 hypi ha_mem)).abs).div_const _
  have hev : ∀ᶠ y in 𝓝[<] yStar,
      weightedHarmonicSum 1 (fun k ↦ |f ![b k, y] - f ![a k, y]|) ≤
        (indexSetVariation (fun _ ↦ harmonicSeq) {0} f).toReal := by
    filter_upwards [Ioo_mem_nhdsLT hy0] with y hy
    have hle := weightedHarmonicSum_slice_le hf le_rfl
      (mem_torusInterval_iff.mpr ⟨hy.1.le, hy.2.le.trans hypi⟩) hab
    rwa [shiftedIndexSetVariation_zero_one_eq] at hle
  rw [← ENNReal.ofReal_toReal (indexSetVariation_lt_top_of_mem_bvH hf
    (Finset.singleton_nonempty 0)).ne]
  exact ENNReal.ofReal_le_ofReal (le_of_tendsto htend hev)

private theorem exists_N0_leftLimit {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {yStar ε : ℝ} (hy0 : 0 < yStar) (hypi : yStar ≤ 2 * Real.pi) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (m : ℕ) (a b : Fin m → ℝ), IsTorusIntervalFamily m a b →
      weightedHarmonicSum N₀
        (fun k ↦ |Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![b k, y]) -
          Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![a k, y])|) < ε / 4 := by
  let g₁ : (Fin 1 → ℝ) → ℝ := fun z ↦ Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![z 0, y])
  have hg₁_cv : g₁ ∈ CVH 1 := bvh_one_subset_cvh_one (leftLimit_mem_bvH_one hf hy0 hypi)
  have ht := (mem_cvLambda_iff.mp (mem_cvH_iff.mp hg₁_cv)).2 {0}
    (Finset.singleton_nonempty 0) 0 (Finset.mem_singleton_self 0)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  rcases Filter.eventually_atTop.mp (ht.eventually (Iio_mem_nhds hpos)) with ⟨N, hN⟩
  refine ⟨max 1 N, le_max_left 1 N, fun m a b hab ↦ ?_⟩
  let N₀ := max 1 N
  have hsum_le := ofReal_weightedHarmonicSum_le_shifted_one (le_max_left 1 N) g₁ hab
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
    (hsum_le.trans_lt (hN N₀ (le_max_right 1 N)))

private theorem exists_strictMono_subseq_of_infinite {S : Set ℕ} (hS : S.Infinite)
    {u : ℕ → ℝ} {L : ℝ} (hu_lt : ∀ k ∈ S, u k < L) (hu_tend : Tendsto u atTop (𝓝 L)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ k, ψ k ∈ S) ∧ StrictMono (fun k ↦ u (ψ k)) := by
  have hstep : ∀ k : ℕ, k ∈ S → ∃ m ∈ S, k < m ∧ u k < u m := by
    intro k hk
    rcases Filter.eventually_atTop.mp (hu_tend.eventually (Ioi_mem_nhds (hu_lt k hk)))
      with ⟨N, hN⟩
    rcases hS.exists_gt (max k N) with ⟨m, hmS, hm_gt⟩
    exact ⟨m, hmS, lt_of_le_of_lt (le_max_left k N) hm_gt,
      hN m (le_trans (le_max_right k N) hm_gt.le)⟩
  let ψSub : ℕ → {k : ℕ // k ∈ S} :=
    Nat.rec ⟨Classical.choose hS.nonempty, Classical.choose_spec hS.nonempty⟩
      (fun _ p ↦ ⟨Classical.choose (hstep p.val p.property),
        (Classical.choose_spec (hstep p.val p.property)).1⟩)
  refine ⟨fun k ↦ (ψSub k).val, strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (hstep (ψSub k).val (ψSub k).property)).2.1,
    fun k ↦ (ψSub k).property, strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (hstep (ψSub k).val (ψSub k).property)).2.2⟩

/-! ## Section 4: `GoodPrefix` Induction and Proof of Main Theorem -/

private theorem exists_diff_slice_witness {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {ε yStar yk : ℝ} (hε : 0 < ε) (hy0 : 0 < yStar) (hypi : yStar ≤ 2 * Real.pi)
    (hyk_lt : yk < yStar) {N₀ nk : ℕ} (hN₀ : 1 ≤ N₀) (hk_ge : N₀ ≤ nk)
    (hN₀_bd : ∀ (m : ℕ) (a b : Fin m → ℝ), IsTorusIntervalFamily m a b →
      weightedHarmonicSum N₀
        (fun k ↦ |Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![b k, y]) -
          Filter.limUnder (𝓝[<] yStar) (fun y ↦ f ![a k, y])|) < ε / 4)
    (hwit : ∃ (m : ℕ) (a b : Fin m → ℝ), IsTorusIntervalFamily m a b ∧
      ε < weightedHarmonicSum nk (fun i ↦ |f ![b i, yk] - f ![a i, yk]|)) :
    ∃ y' : ℝ, yk < y' ∧ y' < yStar ∧ ∃ (m : ℕ) (a b : Fin m → ℝ),
      IsTorusIntervalFamily m a b ∧
      ε / 2 < weightedHarmonicSum nk
        (fun i ↦ |(f ![b i, yk] - f ![b i, y']) - (f ![a i, yk] - f ![a i, y'])|) := by
  let g : ℝ → ℝ := fun x ↦ Filter.limUnder (𝓝[<] yStar) (fun t ↦ f ![x, t])
  rcases hwit with ⟨m, a, b, hab, hsum⟩
  let err : ℝ → ℝ := fun y' ↦
    ∑ i : Fin m, (|f ![b i, y'] - g (b i)| + |f ![a i, y'] - g (a i)|) /
      ((nk + i.val : ℕ) : ℝ)
  have herr_tend : Tendsto err (𝓝[<] yStar) (𝓝 0) := by
    have hsum0 : (0 : ℝ) = ∑ _i : Fin m, (0 : ℝ) := by simp
    rw [hsum0]
    refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
    have hi := (isTorusIntervalFamily_iff.mp hab).1 i
    have ha_mem : a i ∈ torusInterval := mem_torusInterval_iff.mpr ⟨hi.1, hi.2.1.le.trans hi.2.2⟩
    have hb_mem : b i ∈ torusInterval := mem_torusInterval_iff.mpr ⟨hi.1.trans hi.2.1.le, hi.2.2⟩
    have htb : Tendsto (fun y' ↦ |f ![b i, y'] - g (b i)|) (𝓝[<] yStar) (𝓝 0) := by
      have ht := ((tendsto_leftLimit hf hy0 hypi hb_mem).sub_const (g (b i))).abs
      dsimp only [g] at ht ⊢; rwa [sub_self, abs_zero] at ht
    have hta : Tendsto (fun y' ↦ |f ![a i, y'] - g (a i)|) (𝓝[<] yStar) (𝓝 0) := by
      have ht := ((tendsto_leftLimit hf hy0 hypi ha_mem).sub_const (g (a i))).abs
      dsimp only [g] at ht ⊢; rwa [sub_self, abs_zero] at ht
    simpa using ((htb.add hta).div_const _)
  have hne : (𝓝[<] yStar).NeBot := nhdsWithin_Iio_neBot (le_refl yStar)
  have hev : ∀ᶠ y' in 𝓝[<] yStar, y' ∈ Set.Ioo yk yStar ∧ err y' < ε / 4 :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hyk_lt)
      (herr_tend.eventually (Iio_mem_nhds (by linarith only [hε])))
  rcases hev.exists with ⟨y', ⟨hy'1, hy'2⟩, herr_lt⟩
  refine ⟨y', hy'1, hy'2, m, a, b, hab, ?_⟩
  have hg_lt : weightedHarmonicSum nk (fun i ↦ |g (b i) - g (a i)|) < ε / 4 :=
    (weightedHarmonicSum_anti hN₀ hk_ge (fun _ ↦ abs_nonneg _)).trans_lt (hN₀_bd m a b hab)
  have htri :
      weightedHarmonicSum nk (fun i ↦ |f ![b i, yk] - f ![a i, yk]|) ≤
        weightedHarmonicSum nk
          (fun i ↦ |(f ![b i, yk] - f ![b i, y']) - (f ![a i, yk] - f ![a i, y'])|) +
          err y' + weightedHarmonicSum nk (fun i ↦ |g (b i) - g (a i)|) := by
    rw [weightedHarmonicSum_def, weightedHarmonicSum_def, weightedHarmonicSum_def,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hid : f ![b i, yk] - f ![a i, yk] =
        ((f ![b i, yk] - f ![b i, y']) - (f ![a i, yk] - f ![a i, y'])) +
          ((f ![b i, y'] - g (b i)) - (f ![a i, y'] - g (a i)) + (g (b i) - g (a i))) := by ring
    rw [hid]
    have h1 := abs_add_le
      ((f ![b i, yk] - f ![b i, y']) - (f ![a i, yk] - f ![a i, y']))
      ((f ![b i, y'] - g (b i)) - (f ![a i, y'] - g (a i)) + (g (b i) - g (a i)))
    have h2 := abs_add_le
      ((f ![b i, y'] - g (b i)) - (f ![a i, y'] - g (a i))) (g (b i) - g (a i))
    have h3 := abs_sub (f ![b i, y'] - g (b i)) (f ![a i, y'] - g (a i))
    linarith only [h1, h2, h3]
  linarith only [hsum, htri, herr_lt, hg_lt]

private theorem goodPrefix_surviving_color {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {ε C δ : ℝ} (hC_pos : 0 < C) (hδ_pos : 0 < δ)
    (hC_gt : (totalVariationIso 2 harmonicSeq f).toReal < C)
    (s : ℕ) (hδ_eq : δ = ε / (4 : ℝ) ^ (s + 2))
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ torusInterval) (hy₂ : y₂ ∈ torusInterval)
    {P R_s m_s m_r nr : ℕ} (hnr_pos : 1 ≤ nr)
    {a b : Fin P → ℝ} {u_s v_s : Fin m_s → ℝ} {u_r v_r : Fin m_r → ℝ}
    (huv_s : IsTorusIntervalFamily m_s u_s v_s)
    (huv_r : IsTorusIntervalFamily m_r u_r v_r)
    (hdisj_r : ∀ (i : Fin P) (j : Fin m_r),
      Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (u_r j) (v_r j)))
    (σ : Fin m_s → Fin R_s) (G : Finset (Fin R_s))
    (hG_gt_thresh : 2 * C / δ < (G.card : ℝ))
    (hcross_bd : 4 * (m_s : ℝ) * C / (nr : ℝ) ≤ δ)
    (hsum_r : ε / 4 + ε / (4 : ℝ) ^ (s + 1) <
      weightedHarmonicSum nr
        (fun j ↦ |(f ![v_r j, y₁] - f ![v_r j, y₂]) - (f ![u_r j, y₁] - f ![u_r j, y₂])|)) :
    ∃ col ∈ G, ∃ (m' : ℕ) (u' v' : Fin m' → ℝ),
      IsTorusIntervalFamily m' u' v' ∧
      (∀ (i : Fin P) (t : Fin m'),
        Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (u' t) (v' t))) ∧
      (∀ (i : Fin (Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).card) (t : Fin m'),
        Disjoint
          (Set.Ioo
            (u_s ((Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).orderEmbOfFin rfl i))
            (v_s ((Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).orderEmbOfFin rfl i)))
          (Set.Ioo (u' t) (v' t))) ∧
      ε / 4 + ε / (4 : ℝ) ^ (s + 2) <
        weightedHarmonicSum nr
          (fun j ↦ |(f ![v' j, y₁] - f ![v' j, y₂]) - (f ![u' j, y₁] - f ![u' j, y₂])|) := by
  let w_r : Fin m_r → ℝ :=
    fun j ↦ |(f ![v_r j, y₁] - f ![v_r j, y₂]) - (f ![u_r j, y₁] - f ![u_r j, y₂])|
  have hw_r_nn : ∀ j, 0 ≤ w_r j := fun _ ↦ abs_nonneg _
  have hnr_real_pos : (0 : ℝ) < (nr : ℝ) := by exact_mod_cast hnr_pos
  let Cross := crossingSet u_s v_s u_r v_r
  have hterm_le : ∀ j : Fin m_r, w_r j ≤ 2 * C := fun j ↦ by
    have hj := (isTorusIntervalFamily_iff.mp huv_r).1 j
    have hle1 := weightedHarmonicSum_diff_slice_le hf le_rfl hy₁ hy₂
      (isTorusIntervalFamily_singleton hj.1 hj.2.1 hj.2.2)
    have hw1 : weightedHarmonicSum 1 (fun _ : Fin 1 ↦ w_r j) = w_r j := by
      simp [weightedHarmonicSum_def]
    have hle2 : w_r j ≤ 2 * (totalVariationIso 2 harmonicSeq f).toReal := by
      simpa only [hw1, w_r] using hle1
    linarith only [hle2, hC_gt]
  have hCross_sum : (∑ j ∈ Cross, w_r j / ((nr + j.val : ℕ) : ℝ)) ≤ δ := by
    have h1 :
        (∑ j ∈ Cross, w_r j / ((nr + j.val : ℕ) : ℝ)) ≤
          ∑ _j ∈ Cross, (2 * C / (nr : ℝ)) := by
      refine Finset.sum_le_sum fun j _ ↦ (div_le_div_of_nonneg_right (hterm_le j)
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) hnr_real_pos
        (by exact_mod_cast Nat.le_add_right nr j.val))
    have h2 : (∑ _j ∈ Cross, (2 * C / (nr : ℝ))) ≤ 4 * (m_s : ℝ) * C / (nr : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (Cross.card : ℝ) ≤ 2 * (m_s : ℝ) :=
        by exact_mod_cast card_crossingSet_le u_s v_s huv_r
      calc (Cross.card : ℝ) * (2 * C / (nr : ℝ))
          ≤ (2 * (m_s : ℝ)) * (2 * C / (nr : ℝ)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 4 * (m_s : ℝ) * C / (nr : ℝ) := by ring
    exact h1.trans (h2.trans hcross_bd)
  let loss : Fin R_s → ℝ := fun col ↦
    ∑ j ∈ colorBucket u_s v_s σ u_r v_r col, w_r j / ((nr + j.val : ℕ) : ℝ)
  have hloss_nn : ∀ col, 0 ≤ loss col := fun col ↦
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (hw_r_nn _) (by positivity)
  have hloss_sum : ∑ col ∈ G, loss col ≤ 2 * C := by
    have h1 := Finset.sum_le_univ_sum_of_nonneg hloss_nn (s := G)
    have hdisj_bkt := pairwiseDisjoint_colorBucket huv_s σ huv_r
    have h2 : ∑ col : Fin R_s, loss col =
        ∑ j ∈ Finset.univ.biUnion (colorBucket u_s v_s σ u_r v_r),
          w_r j / ((nr + j.val : ℕ) : ℝ) :=
      (Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦
        hdisj_bkt (Finset.mem_coe.mpr hc₁) (Finset.mem_coe.mpr hc₂) hne)).symm
    have h3 :
        ∑ j ∈ Finset.univ.biUnion (colorBucket u_s v_s σ u_r v_r),
            w_r j / ((nr + j.val : ℕ) : ℝ) ≤
          weightedHarmonicSum nr w_r := by
      rw [weightedHarmonicSum_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ div_nonneg (hw_r_nn j) (by positivity)
    have h4 : weightedHarmonicSum nr w_r ≤ 2 * C := by
      have hle1 := weightedHarmonicSum_diff_slice_le hf hnr_pos hy₁ hy₂ huv_r
      linarith only [hle1, hC_gt]
    exact h1.trans (h2 ▸ h3.trans h4)
  have hex_col : ∃ col ∈ G, loss col ≤ δ := by
    by_contra hcon; push Not at hcon
    have hG_ne : G.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hG_gt_thresh
      linarith only [hG_gt_thresh, div_nonneg (by linarith only [hC_pos] : 0 ≤ 2 * C) hδ_pos.le]
    have hsum_gt : (G.card : ℝ) * δ < ∑ col ∈ G, loss col := by
      calc (G.card : ℝ) * δ = ∑ _col ∈ G, δ := by simp
        _ < ∑ col ∈ G, loss col :=
          Finset.sum_lt_sum_of_nonempty hG_ne fun col hcol ↦ hcon col hcol
    have hmul_gt : 2 * C < (G.card : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hG_gt_thresh
    linarith only [hsum_gt, hmul_gt, hloss_sum]
  rcases hex_col with ⟨col, hcolG, hloss_le⟩
  let Sc := Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)
  let Surv := (Finset.univ \ Cross) \ colorBucket u_s v_s σ u_r v_r col
  let e := Surv.orderEmbOfFin rfl
  let happ := (huv_s.restrict Sc).append (huv_r.restrict Surv)
    (disjointFromFamily_colorSdiff u_s v_s σ u_r v_r col)
  have hdisj_col :
      ∀ (i : Fin Sc.card) (t : Fin Surv.card),
        Disjoint (Set.Ioo (u_s (Sc.orderEmbOfFin rfl i)) (v_s (Sc.orderEmbOfFin rfl i)))
          (Set.Ioo (u_r (e t)) (v_r (e t))) := by
    intro i t
    have hne : Fin.castAdd Surv.card i ≠ Fin.natAdd Sc.card t := by
      intro h; have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    have hd := (isTorusIntervalFamily_iff.mp happ).2 hne
    simpa only [Fin.append_left, Fin.append_right] using hd
  refine ⟨col, hcolG, Surv.card, fun t ↦ u_r (e t), fun t ↦ v_r (e t),
    huv_r.restrict Surv, fun i t ↦ hdisj_r i (e t), hdisj_col, ?_⟩
  have hpart :
      weightedHarmonicSum nr w_r =
        (∑ j ∈ Surv, w_r j / ((nr + j.val : ℕ) : ℝ)) +
          loss col + ∑ j ∈ Cross, w_r j / ((nr + j.val : ℕ) : ℝ) := by
    rw [weightedHarmonicSum_def]
    have hunion : Surv ∪ colorBucket u_s v_s σ u_r v_r col ∪ Cross = Finset.univ := by
      ext j; simp only [Surv, Cross, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and, iff_true]
      by_cases hjc : j ∈ crossingSet u_s v_s u_r v_r
      · exact Or.inr hjc
      · by_cases hjb : j ∈ colorBucket u_s v_s σ u_r v_r col
        · exact Or.inl (Or.inr hjb)
        · exact Or.inl (Or.inl ⟨hjc, hjb⟩)
    have hdisj1 : Disjoint Surv (colorBucket u_s v_s σ u_r v_r col) := disjoint_sdiff_self_left
    have hdisj2 : Disjoint (Surv ∪ colorBucket u_s v_s σ u_r v_r col) Cross := by
      rw [Finset.disjoint_left]; intro j hj hjc
      rcases Finset.mem_union.mp hj with hjs | hjb
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hjs).1).2 hjc
      · exact (mem_colorBucket_iff.mp hjb).1 hjc
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have h4 : ε / (4 : ℝ) ^ (s + 1) = 4 * δ := by rw [hδ_eq, pow_succ]; ring
  have hrem : ε / 4 + δ < ∑ j ∈ Surv, w_r j / ((nr + j.val : ℕ) : ℝ) := by
    have hsum_r' : ε / 4 + 4 * δ < weightedHarmonicSum nr w_r := by rwa [← h4]
    linarith only [hpart, hsum_r', hloss_le, hCross_sum, hδ_pos]
  rw [← hδ_eq]
  exact hrem.trans_le (weightedHarmonicSum_restrict_ge hnr_pos hw_r_nn Surv)

private theorem goodPrefix_step {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {ε C : ℝ} (hε : 0 < ε) (hC_pos : 0 < C)
    (hC_gt : (totalVariationIso 2 harmonicSeq f).toReal < C)
    {y y' : ℕ → ℝ} {n k_seq : ℕ → ℕ}
    (hyk_mem : ∀ r, y (k_seq r) ∈ torusInterval) (hy'_mem : ∀ r, y' r ∈ torusInterval)
    (hy_lt_y' : ∀ r, y (k_seq r) < y' r)
    (hy'_lt_of_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → y' r₁ < y (k_seq r₂))
    (hnk_ge : ∀ r : ℕ, r + 1 ≤ n (k_seq r)) (s : ℕ)
    (ih : ∃ (P : ℕ) (a b : Fin P → ℝ) (c d : Fin s → ℝ) (A : Set ℕ),
      IsTorusIntervalFamily P a b ∧ IsTorusIntervalFamily s c d ∧ A.Infinite ∧
      (∀ r ∈ A, ∀ j : Fin s, d j < y (k_seq r)) ∧
      (ε / 8) * (∑ j : Fin s, 1 / ((j.val : ℝ) + 1)) ≤
        ∑ j : Fin s, (1 / ((j.val : ℝ) + 1)) *
          ∑ i : Fin P, |mixedDiff f {0, 1} ![a i, c j] ![b i, d j] 0| / ((i.val : ℝ) + 1) ∧
      (∀ r ∈ A, ∃ (m : ℕ) (u v : Fin m → ℝ),
        IsTorusIntervalFamily m u v ∧
        (∀ (i : Fin P) (t : Fin m),
          Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (u t) (v t))) ∧
        ε / 4 + ε / (4 : ℝ) ^ (s + 1) <
          weightedHarmonicSum (n (k_seq r))
            (fun i ↦ |(f ![v i, y (k_seq r)] - f ![v i, y' r]) -
              (f ![u i, y (k_seq r)] - f ![u i, y' r])|))) :
    ∃ (P : ℕ) (a b : Fin P → ℝ) (c d : Fin (s + 1) → ℝ) (A : Set ℕ),
      IsTorusIntervalFamily P a b ∧ IsTorusIntervalFamily (s + 1) c d ∧ A.Infinite ∧
      (∀ r ∈ A, ∀ j : Fin (s + 1), d j < y (k_seq r)) ∧
      (ε / 8) * (∑ j : Fin (s + 1), 1 / ((j.val : ℝ) + 1)) ≤
        ∑ j : Fin (s + 1), (1 / ((j.val : ℝ) + 1)) *
          ∑ i : Fin P, |mixedDiff f {0, 1} ![a i, c j] ![b i, d j] 0| / ((i.val : ℝ) + 1) ∧
      (∀ r ∈ A, ∃ (m : ℕ) (u v : Fin m → ℝ),
        IsTorusIntervalFamily m u v ∧
        (∀ (i : Fin P) (t : Fin m),
          Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (u t) (v t))) ∧
        ε / 4 + ε / (4 : ℝ) ^ (s + 2) <
          weightedHarmonicSum (n (k_seq r))
            (fun i ↦ |(f ![v i, y (k_seq r)] - f ![v i, y' r]) -
              (f ![u i, y (k_seq r)] - f ![u i, y' r])|)) := by
  classical
  rcases ih with ⟨P, a, b, c, d, A, hab, hcd, hA_inf, hA_lt, hsum_s, hA_hr⟩
  let N_s : ℕ := P + 1
  have hNs_pos : 1 ≤ N_s := Nat.succ_pos P
  let δ : ℝ := ε / (4 : ℝ) ^ (s + 2)
  have hδ_pos : 0 < δ := by positivity
  let R_s : ℕ := Nat.ceil (32 * C ^ 2 * (4 : ℝ) ^ (s + 2) / ε ^ 2) + 1
  have hRs_pos : 1 ≤ R_s := Nat.succ_pos _
  rcases hA_inf.exists_gt (R_s * N_s) with ⟨r_s, hr_s, hr_s_gt⟩
  have hr_s_n : R_s * N_s ≤ n (k_seq r_s) :=
    hr_s_gt.le.trans (Nat.le_trans (Nat.le_succ _) (hnk_ge r_s))
  rcases hA_hr r_s hr_s with ⟨m_s, u_s, v_s, huv_s, hdisj_s, hsum_r_s⟩
  let w_s : Fin m_s → ℝ := fun i ↦
    |(f ![v_s i, y (k_seq r_s)] - f ![v_s i, y' r_s]) -
      (f ![u_s i, y (k_seq r_s)] - f ![u_s i, y' r_s])|
  have hw_s_nn : ∀ i, 0 ≤ w_s i := fun _ ↦ abs_nonneg _
  have hgt_s : ε / 4 < weightedHarmonicSum (R_s * N_s) w_s := by
    have hpos4 : (0 : ℝ) < ε / (4 : ℝ) ^ (s + 1) := by positivity
    have hanti := weightedHarmonicSum_anti (Nat.mul_pos hRs_pos hNs_pos) hr_s_n hw_s_nn
    linarith only [hsum_r_s, hpos4, hanti]
  have hbd_s : ∀ T : Finset (Fin m_s),
      weightedHarmonicSum N_s (fun t ↦ w_s (T.orderEmbOfFin rfl t)) ≤ 2 * C := fun T ↦ by
    have hle := weightedHarmonicSum_diff_slice_le hf hNs_pos (hyk_mem r_s) (hy'_mem r_s)
      (huv_s.restrict T)
    linarith only [hle, hC_gt]
  rcases coloring_selection_1d hNs_pos hRs_pos hw_s_nn (by linarith only [hε] : 0 < ε / 4)
      (by linarith only [hC_pos] : 0 < 2 * C) hgt_s hbd_s with ⟨σ, G, hG_heavy, hG_card⟩
  have hG_gt_thresh : 2 * C / δ < (G.card : ℝ) := by
    have hceil : 32 * C ^ 2 * (4 : ℝ) ^ (s + 2) / ε ^ 2 < (R_s : ℝ) := by
      have h1 := Nat.le_ceil (32 * C ^ 2 * (4 : ℝ) ^ (s + 2) / ε ^ 2)
      dsimp [R_s]; push_cast; linarith only [h1]
    have hmul := mul_lt_mul_of_pos_right hceil (by positivity : 0 < ε / (16 * C))
    have hlhs : (32 * C ^ 2 * (4 : ℝ) ^ (s + 2) / ε ^ 2) * (ε / (16 * C)) = 2 * C / δ := by
      dsimp [δ]; field_simp; ring
    have hrhs : (R_s : ℝ) * (ε / (16 * C)) = (R_s : ℝ) * (ε / 4) / (2 * (2 * C)) := by ring
    linarith only [hmul, hlhs, hrhs, hG_card]
  let R_thresh : ℕ := max (r_s + 1) (Nat.ceil (4 * (m_s : ℝ) * C / δ))
  let A_large : Set ℕ := {r ∈ A | R_thresh ≤ r}
  have hA_large_inf : A_large.Infinite := by
    intro hfin
    have hsub : A ⊆ A_large ∪ (Finset.range R_thresh : Set ℕ) := fun r hr ↦ by
      by_cases hle : R_thresh ≤ r
      · exact Or.inl ⟨hr, hle⟩
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hle)))
    exact hA_inf ((hfin.union (Finset.finite_toSet _)).subset hsub)
  have hcol_r : ∀ r ∈ A_large, ∃ col ∈ G,
      ∃ (m' : ℕ) (u' v' : Fin m' → ℝ),
        IsTorusIntervalFamily m' u' v' ∧
        (∀ (i : Fin P) (t : Fin m'),
          Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (u' t) (v' t))) ∧
        (∀ (i : Fin (Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).card) (t : Fin m'),
          Disjoint
            (Set.Ioo
              (u_s ((Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).orderEmbOfFin rfl i))
              (v_s ((Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).orderEmbOfFin rfl i)))
            (Set.Ioo (u' t) (v' t))) ∧
        ε / 4 + ε / (4 : ℝ) ^ (s + 2) <
          weightedHarmonicSum (n (k_seq r))
            (fun i ↦ |(f ![v' i, y (k_seq r)] - f ![v' i, y' r]) -
              (f ![u' i, y (k_seq r)] - f ![u' i, y' r])|) := by
    intro r hr
    rcases hA_hr r hr.1 with ⟨m_r, u_r, v_r, huv_r, hdisj_r, hsum_r⟩
    have hnr_pos : 1 ≤ n (k_seq r) := by have := hnk_ge r; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have hr1 : r_s + 1 ≤ r := (le_max_left (r_s + 1) _).trans hr.2
      exact_mod_cast (by omega : 0 < r)
    have hceil_le : Nat.ceil (4 * (m_s : ℝ) * C / δ) ≤ r :=
      (le_max_right (r_s + 1) _).trans hr.2
    have hr_ge_thresh : 4 * (m_s : ℝ) * C / δ ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
    have hcross_bd : 4 * (m_s : ℝ) * C / (n (k_seq r) : ℝ) ≤ δ := by
      calc 4 * (m_s : ℝ) * C / (n (k_seq r) : ℝ)
          ≤ 4 * (m_s : ℝ) * C / (r : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hr_pos
              (by exact_mod_cast (by have := hnk_ge r; omega : r ≤ n (k_seq r)))
        _ ≤ δ := (div_le_iff₀ hr_pos).mpr
            (((div_le_iff₀ hδ_pos).mp hr_ge_thresh).trans_eq (mul_comm _ _))
    exact goodPrefix_surviving_color hf hC_pos hδ_pos hC_gt s rfl
      (hyk_mem r) (hy'_mem r) hnr_pos huv_s huv_r hdisj_r σ G hG_gt_thresh hcross_bd hsum_r
  let chooseCol : ℕ → Fin R_s := fun r ↦
    if hr : r ∈ A_large then Classical.choose (hcol_r r hr) else ⟨0, hRs_pos⟩
  have hex_inf_fiber : ∃ colStar : Fin R_s, ({r ∈ A_large | chooseCol r = colStar}).Infinite := by
    by_contra hcon; push Not at hcon
    have hunion : A_large = ⋃ col : Fin R_s, {r ∈ A_large | chooseCol r = col} := by
      ext r; simp only [Set.mem_iUnion]
      exact ⟨fun hr ↦ ⟨chooseCol r, hr, rfl⟩, fun ⟨_, hr, _⟩ ↦ hr⟩
    exact hA_large_inf (hunion ▸ Set.finite_iUnion (fun col ↦ hcon col))
  rcases hex_inf_fiber with ⟨colStar, hA'_inf⟩
  let A' : Set ℕ := {r ∈ A_large | chooseCol r = colStar}
  have hcol_G : colStar ∈ G := by
    rcases hA'_inf.nonempty with ⟨r₀, hr₀_large, hr₀_eq⟩
    have hcc : chooseCol r₀ = Classical.choose (hcol_r r₀ hr₀_large) := by
      dsimp only [chooseCol]; split_ifs; rfl
    rw [← hr₀_eq, hcc]; exact (Classical.choose_spec (hcol_r r₀ hr₀_large)).1
  let Sc : Finset (Fin m_s) := Finset.univ.filter (fun i : Fin m_s ↦ σ i = colStar)
  let ec := Sc.orderEmbOfFin rfl
  let P' := P + Sc.card
  let a' : Fin P' → ℝ := Fin.append a (fun t ↦ u_s (ec t))
  let b' : Fin P' → ℝ := Fin.append b (fun t ↦ v_s (ec t))
  let c' : Fin (s + 1) → ℝ := Fin.append c (fun _ : Fin 1 ↦ y (k_seq r_s))
  let d' : Fin (s + 1) → ℝ := Fin.append d (fun _ : Fin 1 ↦ y' r_s)
  have hab' : IsTorusIntervalFamily P' a' b' :=
    hab.append (huv_s.restrict Sc) (disjointFromFamily_iff.mpr fun i t ↦ hdisj_s i (ec t))
  have hcd' : IsTorusIntervalFamily (s + 1) c' d' := by
    refine hcd.append (isTorusIntervalFamily_singleton
      (mem_torusInterval_iff.mp (hyk_mem r_s)).1 (hy_lt_y' r_s)
      (mem_torusInterval_iff.mp (hy'_mem r_s)).2) (disjointFromFamily_iff.mpr fun j _ ↦ ?_)
    rw [Set.disjoint_left]; intro t ht1 ht2
    linarith only [ht1.2, hA_lt r_s hr_s j, ht2.1]
  have hA'_lt : ∀ r ∈ A', ∀ j : Fin (s + 1), d' j < y (k_seq r) := fun r hr j ↦ by
    refine Fin.addCases (fun j₀ ↦ ?_) (fun _ ↦ ?_) j
    · simp only [d', Fin.append_left]; exact hA_lt r hr.1.1 j₀
    · simp only [d', Fin.append_right]
      exact hy'_lt_of_lt (Nat.lt_of_succ_le ((le_max_left (r_s + 1) _).trans hr.1.2))
  have hsum' :
      (ε / 8) * (∑ j : Fin (s + 1), 1 / ((j.val : ℝ) + 1)) ≤
        ∑ j : Fin (s + 1), (1 / ((j.val : ℝ) + 1)) *
          ∑ i : Fin P',
            |mixedDiff f {0, 1} ![a' i, c' j] ![b' i, d' j] 0| / ((i.val : ℝ) + 1) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add, mul_add]
    refine add_le_add ?_ ?_
    · refine hsum_s.trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Fin.sum_univ_add]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ ?_)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
      simp only [a', b', c', d', Fin.append_left, Fin.val_castAdd]; exact le_rfl
    · have h1 : (∑ j : Fin 1, 1 / (((Fin.natAdd s j).val : ℝ) + 1)) = 1 / ((s : ℝ) + 1) := by
        simp
      rw [h1, Fin.sum_univ_one, mul_comm (ε / 8)]; simp only [Fin.val_natAdd, Fin.val_zero,
        Nat.add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Fin.sum_univ_add]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
      have hheavy : ε / 8 ≤ weightedHarmonicSum N_s (fun t ↦ w_s (ec t)) := by
        have := hG_heavy colStar hcol_G; linarith only [this]
      have heq_sum :
          weightedHarmonicSum N_s (fun t ↦ w_s (ec t)) =
            ∑ t : Fin Sc.card,
              |mixedDiff f {0, 1} ![a' (Fin.natAdd P t), c' (Fin.natAdd s 0)]
                ![b' (Fin.natAdd P t), d' (Fin.natAdd s 0)] 0| /
                (((Fin.natAdd P t).val : ℝ) + 1) := by
        rw [weightedHarmonicSum_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [a', b', c', d', Fin.append_right, Fin.val_natAdd, N_s, w_s]
        rw [abs_mixedDiff_zero_one]; congr 1; push_cast; ring
      exact heq_sum ▸ hheavy
  refine ⟨P', a', b', c', d', A', hab', hcd', hA'_inf, hA'_lt, hsum', fun r hr ↦ ?_⟩
  have hspec := Classical.choose_spec (hcol_r r hr.1)
  have hcol_eq : Classical.choose (hcol_r r hr.1) = colStar := by
    have hcc : chooseCol r = Classical.choose (hcol_r r hr.1) := by
      have hr_large : r ∈ A_large := hr.1
      dsimp only [chooseCol]; split_ifs; rfl
    exact hcc.symm.trans hr.2
  rcases hspec.2 with ⟨m', u', v', huv', hdisj_ab, hdisj_sc, hsum_new⟩
  have hdisj_sc' :
      ∀ (col : Fin R_s) (_ : Classical.choose (hcol_r r hr.1) = col)
        (i : Fin (Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).card) (t : Fin m'),
        Disjoint
          (Set.Ioo
            (u_s ((Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).orderEmbOfFin rfl i))
            (v_s ((Finset.univ.filter (fun i : Fin m_s ↦ σ i = col)).orderEmbOfFin rfl i)))
          (Set.Ioo (u' t) (v' t)) := by
    rintro col rfl; exact hdisj_sc
  refine ⟨m', u', v', huv', fun i t ↦ ?_, hsum_new⟩
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simp only [a', b', Fin.append_left]; exact hdisj_ab i₁ t
  · simp only [a', b', Fin.append_right]; exact hdisj_sc' colStar hcol_eq i₂ t

private theorem contradiction_of_strictMono_slice {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {ε yStar : ℝ} (hε : 0 < ε) (hy0 : 0 < yStar) (hypi : yStar ≤ 2 * Real.pi)
    {y : ℕ → ℝ} {n : ℕ → ℕ}
    (hy_mem : ∀ k, y k ∈ torusInterval) (hy_lt : ∀ k, y k < yStar)
    (hy_mono : StrictMono y) (hy_tend : Tendsto y atTop (𝓝 yStar))
    (hn_ge : ∀ k, k + 1 ≤ n k)
    (hwit : ∀ k, ∃ (m : ℕ) (a b : Fin m → ℝ), IsTorusIntervalFamily m a b ∧
      ε < weightedHarmonicSum (n k) (fun i ↦ |f ![b i, y k] - f ![a i, y k]|)) :
    False := by
  let C : ℝ := (totalVariationIso 2 harmonicSeq f).toReal + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ (totalVariationIso 2 harmonicSeq f).toReal := ENNReal.toReal_nonneg
    linarith only [this]
  have hC_gt : (totalVariationIso 2 harmonicSeq f).toReal < C := by
    dsimp [C]; linarith only
  rcases exists_N0_leftLimit hf hy0 hypi hε with ⟨N₀, hN₀, hN₀_bd⟩
  have hpick_ex : ∀ k : ℕ, N₀ ≤ n k →
      ∃ y' : ℝ, y k < y' ∧ y' < yStar ∧ ∃ (m : ℕ) (a b : Fin m → ℝ),
        IsTorusIntervalFamily m a b ∧
        ε / 2 < weightedHarmonicSum (n k)
          (fun i ↦ |(f ![b i, y k] - f ![b i, y']) - (f ![a i, y k] - f ![a i, y'])|) :=
    fun k hk ↦ exists_diff_slice_witness hf hε hy0 hypi (hy_lt k) hN₀ hk hN₀_bd (hwit k)
  let pickY' : ℕ → ℝ := fun k ↦ if hk : N₀ ≤ n k then Classical.choose (hpick_ex k hk) else 0
  have hpick_spec : ∀ k : ℕ, N₀ ≤ n k →
      y k < pickY' k ∧ pickY' k < yStar ∧ ∃ (m : ℕ) (a b : Fin m → ℝ),
        IsTorusIntervalFamily m a b ∧
        ε / 2 < weightedHarmonicSum (n k)
          (fun i ↦ |(f ![b i, y k] - f ![b i, pickY' k]) -
            (f ![a i, y k] - f ![a i, pickY' k])|) := fun k hk ↦ by
    simp only [pickY', hk, ↓reduceDIte]; exact Classical.choose_spec (hpick_ex k hk)
  have hnext : ∀ k : ℕ, N₀ ≤ k → ∃ K : ℕ, N₀ ≤ K ∧ k < K ∧ pickY' k < y K := fun k hk ↦ by
    have hnk : N₀ ≤ n k := hk.trans (le_trans (Nat.le_succ k) (hn_ge k))
    rcases Filter.eventually_atTop.mp (hy_tend.eventually (Ioi_mem_nhds (hpick_spec k hnk).2.1))
      with ⟨M₀, hM₀⟩
    exact ⟨max (k + 1) M₀, hk.trans (le_trans (Nat.le_succ k) (le_max_left _ _)),
      lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _), hM₀ _ (le_max_right _ _)⟩
  let kSub : ℕ → {k : ℕ // N₀ ≤ k} :=
    Nat.rec ⟨N₀, le_rfl⟩
      (fun _ p ↦ ⟨Classical.choose (hnext p.val p.property),
        (Classical.choose_spec (hnext p.val p.property)).1⟩)
  let k_seq : ℕ → ℕ := fun r ↦ (kSub r).val
  let y' : ℕ → ℝ := fun r ↦ pickY' (k_seq r)
  have hk_mono : StrictMono k_seq := strictMono_nat_of_lt_succ fun r ↦
    (Classical.choose_spec (hnext (kSub r).val (kSub r).property)).2.1
  have hr_le_k : ∀ r : ℕ, r + N₀ ≤ k_seq r := fun r ↦ by
    induction r with
    | zero => dsimp [k_seq, kSub]; omega
    | succ r ih => have := hk_mono (Nat.lt_add_one r); omega
  have hnk_ge : ∀ r : ℕ, r + 1 ≤ n (k_seq r) ∧ N₀ ≤ n (k_seq r) := fun r ↦ by
    have h1 := hr_le_k r; have h2 := hn_ge (k_seq r); omega
  have hyk_mem : ∀ r : ℕ, y (k_seq r) ∈ torusInterval := fun r ↦ hy_mem (k_seq r)
  have hy_lt_y' : ∀ r : ℕ, y (k_seq r) < y' r :=
    fun r ↦ (hpick_spec (k_seq r) (hnk_ge r).2).1
  have hy'_mem : ∀ r : ℕ, y' r ∈ torusInterval := fun r ↦ mem_torusInterval_iff.mpr
    ⟨(mem_torusInterval_iff.mp (hyk_mem r)).1.trans (hy_lt_y' r).le,
      (hpick_spec (k_seq r) (hnk_ge r).2).2.1.le.trans hypi⟩
  have hy'_lt_of_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → y' r₁ < y (k_seq r₂) := fun {r₁ r₂} hlt ↦
    (Classical.choose_spec (hnext (kSub r₁).val (kSub r₁).property)).2.2.trans_le
      (hy_mono.monotone (hk_mono.monotone hlt))
  have hgood : ∀ s : ℕ,
      ∃ (P : ℕ) (a b : Fin P → ℝ) (c d : Fin s → ℝ) (A : Set ℕ),
        IsTorusIntervalFamily P a b ∧ IsTorusIntervalFamily s c d ∧ A.Infinite ∧
        (∀ r ∈ A, ∀ j : Fin s, d j < y (k_seq r)) ∧
        (ε / 8) * (∑ j : Fin s, 1 / ((j.val : ℝ) + 1)) ≤
          ∑ j : Fin s, (1 / ((j.val : ℝ) + 1)) *
            ∑ i : Fin P, |mixedDiff f {0, 1} ![a i, c j] ![b i, d j] 0| / ((i.val : ℝ) + 1) ∧
        (∀ r ∈ A, ∃ (m : ℕ) (u v : Fin m → ℝ),
          IsTorusIntervalFamily m u v ∧
          (∀ (i : Fin P) (t : Fin m),
            Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (u t) (v t))) ∧
          ε / 4 + ε / (4 : ℝ) ^ (s + 1) <
            weightedHarmonicSum (n (k_seq r))
              (fun i ↦ |(f ![v i, y (k_seq r)] - f ![v i, y' r]) -
                (f ![u i, y (k_seq r)] - f ![u i, y' r])|)) := by
    intro s; induction s with
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Set.univ,
        isTorusIntervalFamily_zero _ _, isTorusIntervalFamily_zero _ _,
        Set.infinite_univ, fun _ _ j ↦ Fin.elim0 j, by simp, fun r _ ↦ ?_⟩
      rcases (hpick_spec (k_seq r) (hnk_ge r).2).2.2 with ⟨m, u, v, huv, hsum⟩
      refine ⟨m, u, v, huv, fun i _ ↦ Fin.elim0 i, ?_⟩
      have h1 : ε / 4 + ε / (4 : ℝ) ^ (0 + 1) = ε / 2 := by ring
      simpa only [y', h1] using hsum
    | @succ s ih =>
      exact goodPrefix_step hf hε hC_pos hC_gt hyk_mem hy'_mem hy_lt_y'
        hy'_lt_of_lt (fun r ↦ (hnk_ge r).1) s ih
  rcases exists_sum_one_div_gt (C / (ε / 8)) with ⟨K, hK⟩
  rcases hgood K with ⟨P, a, b, c, d, _, hab, hcd, _, _, hsum_K, _⟩
  have hbound := sum_mixedDiff_zero_one_le hf hab hcd
  have hmul : C < (ε / 8) * ∑ j : Fin K, 1 / ((j.val : ℝ) + 1) := by
    rwa [div_lt_iff₀' (by positivity)] at hK
  linarith only [hmul, hsum_K, hbound, hC_gt]

private theorem tendsto_shiftedIndexSetVariation_zero_of_mem_bvH_two
    {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2) :
    Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f)
      atTop (𝓝 0) := by
  by_contra hnot
  let V : ℕ → ℝ≥0∞ := fun n ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f
  let L : ℝ := ⨅ k : ℕ, (V (k + 1)).toReal
  have hanti : Antitone (fun k : ℕ ↦ (V (k + 1)).toReal) := fun k₁ k₂ hle ↦
    ENNReal.toReal_mono (shiftedIndexSetVariation_zero_lt_top hf (Nat.succ_pos k₁)).ne
      (shiftedIndexSetVariation_zero_anti f (Nat.succ_pos k₁) (Nat.succ_le_succ hle))
  have ht_real : Tendsto (fun k : ℕ ↦ (V (k + 1)).toReal) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hL_ne : L ≠ 0 := by
    intro h0; rw [h0] at ht_real
    have ht_enn : Tendsto (fun k : ℕ ↦ V (k + 1)) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp ht_real
      rw [ENNReal.ofReal_zero] at hc
      exact hc.congr fun k ↦ ENNReal.ofReal_toReal
        (shiftedIndexSetVariation_zero_lt_top hf (Nat.succ_pos k)).ne
    exact hnot ((tendsto_add_atTop_iff_nat 1).mp ht_enn)
  have hL_pos : 0 < L :=
    lt_of_le_of_ne (le_ciInf fun _ ↦ ENNReal.toReal_nonneg) (Ne.symm hL_ne)
  let ε : ℝ := L / 2
  have hε : 0 < ε := half_pos hL_pos
  have hV_gt : ∀ k : ℕ, ε < (V (k + 1)).toReal := fun k ↦ by
    have hle : L ≤ (V (k + 1)).toReal :=
      ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩ k
    dsimp [ε]; linarith only [hle, hL_pos]
  have hwit_k : ∀ k : ℕ, ∃ y ∈ torusInterval, ∃ (m : ℕ) (a b : Fin m → ℝ),
      IsTorusIntervalFamily m a b ∧
      ε < weightedHarmonicSum (k + 1) (fun j ↦ |f ![b j, y] - f ![a j, y]|) := by
    intro k; by_contra hcon; push Not at hcon
    have hle : V (k + 1) ≤ ENNReal.ofReal ε := by
      dsimp [V]; rw [shiftedIndexSetVariation_zero_two_eq f (Nat.succ_pos k)]
      exact iSup₂_le fun y hy ↦ iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦
        iSup_le fun hab ↦ ENNReal.ofReal_le_ofReal (hcon y hy m a b hab)
    dsimp [V] at hle
    rw [← ENNReal.ofReal_toReal (shiftedIndexSetVariation_zero_lt_top hf (Nat.succ_pos k)).ne]
      at hle
    linarith only [(ENNReal.ofReal_le_ofReal_iff hε.le).mp hle, hV_gt k]
  let t : ℕ → ℝ := fun k ↦ Classical.choose (hwit_k k)
  have ht_mem : ∀ k : ℕ, t k ∈ torusInterval := fun k ↦ (Classical.choose_spec (hwit_k k)).1
  have ht_wit : ∀ k : ℕ, ∃ (m : ℕ) (a b : Fin m → ℝ), IsTorusIntervalFamily m a b ∧
      ε < weightedHarmonicSum (k + 1) (fun j ↦ |f ![b j, t k] - f ![a j, t k]|) :=
    fun k ↦ (Classical.choose_spec (hwit_k k)).2
  rcases isCompact_Icc.tendsto_subseq (fun k ↦ mem_torusInterval_iff.mp (ht_mem k)) with
    ⟨yStar, hyStar_mem_icc, φ, hφ_mono, hφ_tend⟩
  have hyStar_mem : yStar ∈ torusInterval := mem_torusInterval_iff.mpr hyStar_mem_icc
  let S_eq : Set ℕ := {k : ℕ | t (φ k) = yStar}
  let S_lt : Set ℕ := {k : ℕ | t (φ k) < yStar}
  let S_gt : Set ℕ := {k : ℕ | yStar < t (φ k)}
  have huniv : (Set.univ : Set ℕ) = S_eq ∪ S_lt ∪ S_gt := by
    ext k; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, S_eq, S_lt, S_gt]
    rcases lt_trichotomy (t (φ k)) yStar with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  by_cases hSeq : S_eq.Infinite
  · let gStar : (Fin 1 → ℝ) → ℝ := fun z ↦ f ![z 0, yStar]
    have hg_cv : gStar ∈ CVH 1 := bvh_one_subset_cvh_one (mem_bvH_one_slice0 hf hyStar_mem)
    have ht := (mem_cvLambda_iff.mp (mem_cvH_iff.mp hg_cv)).2 {0}
      (Finset.singleton_nonempty 0) 0 (Finset.mem_singleton_self 0)
    rcases Filter.eventually_atTop.mp (ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
      with ⟨N, hN⟩
    rcases hSeq.exists_gt N with ⟨k, hk_eq, hk_gt⟩
    have hnk : N ≤ φ k + 1 := le_trans hk_gt.le (Nat.le_trans (hφ_mono.id_le k) (Nat.le_succ _))
    rcases ht_wit (φ k) with ⟨m, a, b, hab, hsum⟩
    have heq_y : t (φ k) = yStar := hk_eq
    rw [heq_y] at hsum
    have hsum_le := ofReal_weightedHarmonicSum_le_shifted_one (Nat.succ_pos (φ k)) gStar hab
    have hlt_real : ENNReal.ofReal ε <
        ENNReal.ofReal (weightedHarmonicSum (φ k + 1)
          (fun j ↦ |gStar (fun _ ↦ b j) - gStar (fun _ ↦ a j)|)) :=
      (ENNReal.ofReal_lt_ofReal_iff (hε.trans hsum)).mpr hsum
    exact absurd (hlt_real.trans_le (hsum_le.trans_lt (hN (φ k + 1) hnk)).le) (lt_irrefl _)
  · by_cases hSlt : S_lt.Infinite
    · rcases exists_strictMono_subseq_of_infinite hSlt (fun _ hk ↦ hk) hφ_tend with
        ⟨ψ, hψ_mono, hψ_mem, hy_mono⟩
      exact contradiction_of_strictMono_slice hf hε
        (lt_of_le_of_lt (mem_torusInterval_iff.mp (ht_mem (φ (ψ 0)))).1 (hψ_mem 0))
        (mem_torusInterval_iff.mp hyStar_mem).2
        (fun k ↦ ht_mem (φ (ψ k))) hψ_mem hy_mono
        (hφ_tend.comp hψ_mono.tendsto_atTop)
        (fun k ↦ Nat.succ_le_succ ((hφ_mono.comp hψ_mono).id_le k))
        (fun k ↦ ht_wit (φ (ψ k)))
    · have hSgt : S_gt.Infinite := fun hfin ↦
        Set.infinite_univ (huniv ▸
          ((Set.not_infinite.mp hSeq).union (Set.not_infinite.mp hSlt)).union hfin)
      let u : ℕ → ℝ := fun k ↦ 2 * Real.pi - t (φ k)
      let yStar' : ℝ := 2 * Real.pi - yStar
      have hu_lt : ∀ k ∈ S_gt, u k < yStar' := fun k hk ↦ by
        dsimp [u, yStar']; linarith only [show yStar < t (φ k) from hk]
      rcases exists_strictMono_subseq_of_infinite hSgt hu_lt (tendsto_const_nhds.sub hφ_tend) with
        ⟨ψ, hψ_mono, hψ_mem, hy_mono⟩
      let y : ℕ → ℝ := fun k ↦ u (ψ k)
      have hy_mem : ∀ k, y k ∈ torusInterval := fun k ↦ by
        have hk := mem_torusInterval_iff.mp (ht_mem (φ (ψ k)))
        exact mem_torusInterval_iff.mpr ⟨by linarith only [hk.2], by linarith only [hk.1]⟩
      have hwit' : ∀ k, ∃ (m : ℕ) (a b : Fin m → ℝ), IsTorusIntervalFamily m a b ∧
          ε < weightedHarmonicSum (φ (ψ k) + 1)
            (fun j ↦ |reflectY f ![b j, y k] - reflectY f ![a j, y k]|) := fun k ↦ by
        rcases ht_wit (φ (ψ k)) with ⟨m, a, b, hab, hsum⟩
        refine ⟨m, a, b, hab, ?_⟩
        have heq : ∀ x : ℝ, reflectY f ![x, y k] = f ![x, t (φ (ψ k))] := fun x ↦ by
          dsimp [reflectY, y, u]; congr 1; ext j; fin_cases j <;> simp
        simpa only [heq] using hsum
      exact contradiction_of_strictMono_slice (mem_bvH_reflectY hf) hε
        (lt_of_le_of_lt (mem_torusInterval_iff.mp (hy_mem 0)).1 (hu_lt (ψ 0) (hψ_mem 0)))
        (by have h := mem_torusInterval_iff.mp hyStar_mem; dsimp [yStar']; linarith only [h.1])
        hy_mem (fun k ↦ hu_lt (ψ k) (hψ_mem k)) hy_mono
        ((tendsto_const_nhds.sub hφ_tend).comp hψ_mono.tendsto_atTop)
        (fun k ↦ Nat.succ_le_succ ((hφ_mono.comp hψ_mono).id_le k)) hwit'

/-- For any two-dimensional function $f \in BV_H(T^2)$ and any coordinate $i \in \{0, 1\}$, the
shifted one-dimensional harmonic variation along coordinate $i$ converges to $0$ as $n \to \infty$.
-/
theorem tendsto_shiftedIndexSetVariation_singleton_of_mem_bvH_two
    {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2) (i : Fin 2) :
    Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {i} i n f)
      atTop (𝓝 0) := by
  let f₀ : (Fin 2 → ℝ) → ℝ := fun y ↦ f (y ∘ Equiv.swap 0 i)
  have hf₀ : f₀ ∈ BVH 2 := mem_bvH_comp_perm (Equiv.swap 0 i) hf
  exact (tendsto_shiftedIndexSetVariation_zero_of_mem_bvH_two hf₀).congr
    fun n ↦ shiftedIndexSetVariation_singleton_comp_swap f 0 i n

end LambdaVariation

end
end
