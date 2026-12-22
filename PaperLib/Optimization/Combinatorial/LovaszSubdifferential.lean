module

public import PaperLib.Optimization.Combinatorial.SubmodularSampling
public import PaperLib.Analysis.Convex.PolyhedralProximal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Order.Prod.Lex.Basic

/-!
# Subdifferential Geometry, Lipschitz Continuity, Tie-Breaking Greedy LMO, and Concave Composition

This module develops the convex-analytic and polyhedral foundations of the Lovász extension on
finite Euclidean spaces, together with concave-monotone-submodular composition and weighted set
cover:

* **Hypercube rounding and minimum equivalence**: over any linearly ordered commutative ring `K`,
  minimizing `f (chainPrefix σ ·)` achieves at most `lovaszExtension f x + f ∅` on `[0, 1]^E`
  (`chainPrefix_le_lovaszExtension_add_empty`, `exists_chainPrefix_le_lovaszExtension`), yielding
  indicator optimality (`isMinOn_indicator_lovaszExtension`) and exact minimum equivalence
  `sInf (lovaszExtension f '' {x | ∀ e, x e ∈ Set.Icc 0 1}) = sInf (Set.range f)` on `ℝ`
  (`sInf_lovaszExtension_Icc_eq_sInf_range`).
* **Euclidean support-function and subdifferential geometry**: compactness of `basePolyhedron f`
  (`isCompact_basePolyhedron`), the support-function representation
  `lovaszExtension_eq_sSup_basePolyhedron`, exact subdifferential characterization
  `mem_subdifferential_lovaszExtension_iff`, nonemptiness, compactness, greedy subgradient
  membership (`greedyVec_mem_subdifferential_lovaszExtension`), Euclidean convexity
  (`convexOn_lovaszExtension_euclidean`), and `TauCeti.InGamma0` membership
  (`inGamma0_lovaszExtension`).
* **Euclidean `ℓ₂`-Lipschitz continuity**: the `ℓ₁` base-polyhedron bound
  `sum_abs_le_three_mul_sup_basePolyhedron` (`3 * M`, strengthening to `f Finset.univ` when `f` is
  monotone via `nonneg_of_mem_basePolyhedron_of_monotone`), yielding global `ℓ₂`-Lipschitz bounds
  (`abs_lovaszExtension_sub_le`, `lipschitzWith_lovaszExtension`, and monotone refinements).
* **Tie-breaking greedy linear maximization oracle (LMO)**: lexicographic tie-breaking
  `exists_equiv_antitone_tieBreak` and exact linear maximization over the subdifferential
  (`sum_mul_le_sum_mul_greedyVec_of_tieBreak`, `isGreatest_subdifferential_greedyVec_of_tieBreak`).
* **Concave-monotone-submodular composition and weighted set cover**: preservation of
  submodularity and polymatroidity under concave monotone transformations
  (`isSubmodular_comp_of_concaveOn_monotoneOn`, `isPolymatroidFn_comp_of_concaveOn_monotoneOn`), and
  `weightedSetCover` submodularity and square-root composition.
* **Non-vacuity and sharpness witnesses**: explicit `Fin 3` tie-breaking subdifferential gap
  witness, `Fin 2` non-monotone Lipschitz and `ℓ₁`-bound sharpness witness, and `Fin 2` strictly
  submodular square-root weighted set-cover witness.

## Main declarations

* `Optimization.chainPrefix_le_lovaszExtension_add_empty`,
  `Optimization.exists_chainPrefix_le_lovaszExtension`,
  `Optimization.sInf_range_le_lovaszExtension`, `Optimization.isMinOn_indicator_lovaszExtension`,
  `Optimization.isGLB_lovaszExtension_Icc_sInf_range`,
  `Optimization.isLeast_lovaszExtension_Icc_sInf_range`,
  `Optimization.sInf_lovaszExtension_Icc_eq_sInf_range`.
* `Optimization.isClosed_basePolyhedron`, `Optimization.isCompact_basePolyhedron`,
  `Optimization.isGreatest_image_basePolyhedron_lovaszExtension`,
  `Optimization.lovaszExtension_eq_sSup_basePolyhedron`,
  `Optimization.mem_subdifferential_lovaszExtension_iff`,
  `Optimization.subdifferential_lovaszExtension_nonempty`,
  `Optimization.subdifferential_lovaszExtension_subset_basePolyhedron`,
  `Optimization.isCompact_subdifferential_lovaszExtension`,
  `Optimization.greedyVec_mem_subdifferential_lovaszExtension`,
  `Optimization.convexOn_lovaszExtension_euclidean`, `Optimization.inGamma0_lovaszExtension`.
* `Optimization.sum_abs_le_three_mul_sup_basePolyhedron`,
  `Optimization.nonneg_of_mem_basePolyhedron_of_monotone`,
  `Optimization.sum_abs_eq_univ_of_mem_basePolyhedron_of_monotone`,
  `Optimization.norm_toLp_le_sum_abs`, `Optimization.abs_lovaszExtension_sub_le`,
  `Optimization.lipschitzWith_lovaszExtension`,
  `Optimization.abs_lovaszExtension_sub_le_of_monotone`,
  `Optimization.lipschitzWith_lovaszExtension_of_monotone`.
* `Optimization.exists_equiv_antitone_tieBreak`,
  `Optimization.sum_mul_le_sum_mul_greedyVec_of_tieBreak`,
  `Optimization.isGreatest_subdifferential_greedyVec_of_tieBreak`.
* `Optimization.isSubmodular_comp_of_concaveOn_monotoneOn`,
  `Optimization.isPolymatroidFn_comp_of_concaveOn_monotoneOn`,
  `Optimization.weightedSetCover`, `Optimization.monotone_weightedSetCover`,
  `Optimization.isSubmodular_weightedSetCover`, `Optimization.isPolymatroidFn_weightedSetCover`,
  `Optimization.isPolymatroidFn_sqrt_weightedSetCover`.
* `Optimization.exists_tieBreak_subdifferential_gap_fin_three`,
  `Optimization.exists_nonmonotone_lipschitz_sharpness_fin_two`,
  `Optimization.exists_strict_submodular_sqrt_weightedSetCover_fin_two`.

## References

* Marwa El Halabi, George Orfanides, Tim Hoheisel, *Difference of Submodular Minimization via DC
  Programming*, arXiv:2305.11046 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators NNReal RealInnerProductSpace

namespace Optimization

private lemma chainPrefix_finCongr {E : Type*} {m n : ℕ} (h : m = n) (σ : Fin n ≃ E)
    (k : Fin (m + 1)) :
    chainPrefix ((finCongr h).trans σ) k = chainPrefix σ ⟨k.val, h ▸ k.isLt⟩ := by
  ext e
  simp [mem_chainPrefix_iff]

private lemma greedyVec_finCongr {E K : Type*} [DecidableEq E] [Sub K] {m n : ℕ} (h : m = n)
    (f : Finset E → K) (σ : Fin n ≃ E) :
    greedyVec f ((finCongr h).trans σ) = greedyVec f σ := by
  ext e
  simp only [greedyVec_apply, chainPrefix_finCongr]
  congr 2

private lemma sum_sub_add_last_eq_zero {K : Type*} [CommRing K] :
    ∀ {d : ℕ} (u : Fin (d + 1) → K),
      (∑ j : Fin d, (u j.castSucc - u j.succ)) + u (Fin.last d) = u 0
  | 0, u => by simp
  | m + 1, u => by
    rw [Fin.sum_univ_castSucc]
    have hprev := sum_sub_add_last_eq_zero (fun i : Fin (m + 1) ↦ u i.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hmid : ∑ i : Fin m, (u i.castSucc.castSucc - u i.succ.castSucc) =
        ∑ i : Fin m, (u i.castSucc.castSucc - u i.castSucc.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
    have hprev' : (∑ i : Fin m, (u i.castSucc.castSucc - u i.castSucc.succ)) +
        u (Fin.last m).castSucc = u 0 := by rwa [← hmid]
    calc
      (∑ i : Fin m, (u i.castSucc.castSucc - u i.succ.castSucc) +
          (u (Fin.last m).castSucc - u (Fin.last m).succ)) + u (Fin.last (m + 1)) =
        ((∑ i : Fin m, (u i.castSucc.castSucc - u i.castSucc.succ)) +
          u (Fin.last m).castSucc) + (u (Fin.last (m + 1)) - u (Fin.last m).succ) := by
        rw [hmid]; ring
      _ = ((∑ j : Fin m, (u j.castSucc.castSucc - u j.castSucc.succ)) +
          u (Fin.last m).castSucc) + 0 := by
        rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, sub_self]
      _ = u 0 := by rw [hprev', add_zero]

/-! ### Hypercube rounding and minimum equivalence -/

section HypercubeRounding

variable {E K : Type*} [Fintype E] [CommRing K] [LinearOrder K] [IsOrderedRing K]

/-- **Hypercube rounding inequality**: for `x ∈ [0, 1]^E` sorted nonincreasingly by `σ`, any
prefix `chainPrefix σ k₀` minimizing `f (chainPrefix σ ·)` satisfies
`f (chainPrefix σ k₀) ≤ lovaszExtension f x + f ∅`. -/
theorem chainPrefix_le_lovaszExtension_add_empty (f : Finset E → K) {x : E → K}
    (hx : ∀ e : E, 0 ≤ x e ∧ x e ≤ 1) {σ : Fin (Fintype.card E) ≃ E} (hσ : Antitone (x ∘ σ))
    {k₀ : Fin (Fintype.card E + 1)} (hk₀ : ∀ j, f (chainPrefix σ k₀) ≤ f (chainPrefix σ j)) :
    f (chainPrefix σ k₀) ≤ lovaszExtension f x + f ∅ := by
  by_cases hcard : Fintype.card E = 0
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    have hlov : lovaszExtension f x = 0 := by classical simp [lovaszExtension_def]
    rw [Finset.eq_empty_of_isEmpty (chainPrefix σ k₀), hlov, zero_add]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hcard
    let eCast : Fin (d + 1) ≃ Fin (Fintype.card E) := finCongr hd.symm
    let σ' : Fin (d + 1) ≃ E := eCast.trans σ
    have hxσ' : Antitone (x ∘ σ') := fun i j hij ↦ hσ (show eCast i ≤ eCast j from hij)
    let m : K := f (chainPrefix σ k₀)
    have hm_empty : m ≤ f ∅ := by simpa only [chainPrefix_zero] using hk₀ 0
    have hm_univ : m ≤ f Finset.univ := by
      simpa only [chainPrefix_last] using hk₀ (Fin.last (Fintype.card E))
    have hm_pref : ∀ j : Fin d, m ≤ f (chainPrefix σ' j.castSucc.succ) := fun j ↦ by
      rw [chainPrefix_finCongr hd.symm σ]
      exact hk₀ _
    have htel := sum_sub_add_last_eq_zero (fun i : Fin (d + 1) ↦ x (σ' i))
    have hcoeff_sum :
        (1 - x (σ' 0)) + (∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ))) +
          x (σ' (Fin.last d)) = 1 := by
      linear_combination htel
    have hm_eq :
        m = (1 - x (σ' 0)) * m +
            (∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) * m) +
            x (σ' (Fin.last d)) * m := by
      rw [← Finset.sum_mul, ← add_mul, ← add_mul, hcoeff_sum, one_mul]
    rw [lovaszExtension_add_empty_eq_sum_chainPrefix f hxσ']
    calc
      m = (1 - x (σ' 0)) * m +
            (∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) * m) +
            x (σ' (Fin.last d)) * m := hm_eq
      _ ≤ (1 - x (σ' 0)) * f ∅ +
            (∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) *
              f (chainPrefix σ' j.castSucc.succ)) +
            x (σ' (Fin.last d)) * f Finset.univ := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hm_empty (sub_nonneg.mpr (hx (σ' 0)).2)
          · refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hm_pref j)
              (sub_nonneg.mpr (hxσ' (Fin.castSucc_le_succ j)))
          · exact mul_le_mul_of_nonneg_left hm_univ (hx (σ' (Fin.last d))).1

/-- When `f ∅ = 0`, any prefix `chainPrefix σ k₀` minimizing `f (chainPrefix σ ·)` satisfies
`f (chainPrefix σ k₀) ≤ lovaszExtension f x` for `x ∈ [0, 1]^E` ordered nonincreasingly by `σ`. -/
theorem chainPrefix_le_lovaszExtension_of_map_empty {f : Finset E → K} (h0 : f ∅ = 0)
    {x : E → K} (hx : ∀ e : E, 0 ≤ x e ∧ x e ≤ 1) {σ : Fin (Fintype.card E) ≃ E}
    (hσ : Antitone (x ∘ σ)) {k₀ : Fin (Fintype.card E + 1)}
    (hk₀ : ∀ j, f (chainPrefix σ k₀) ≤ f (chainPrefix σ j)) :
    f (chainPrefix σ k₀) ≤ lovaszExtension f x := by
  simpa only [h0, add_zero] using chainPrefix_le_lovaszExtension_add_empty f hx hσ hk₀

/-- For `x ∈ [0, 1]^E` ordered nonincreasingly by `σ`, there exists a prefix index `k` minimizing
`f (chainPrefix σ ·)` with `f (chainPrefix σ k) ≤ lovaszExtension f x + f ∅`. -/
theorem exists_chainPrefix_le_lovaszExtension (f : Finset E → K) {x : E → K}
    (hx : ∀ e : E, 0 ≤ x e ∧ x e ≤ 1) {σ : Fin (Fintype.card E) ≃ E} (hσ : Antitone (x ∘ σ)) :
    ∃ k : Fin (Fintype.card E + 1),
      (∀ j, f (chainPrefix σ k) ≤ f (chainPrefix σ j)) ∧
        f (chainPrefix σ k) ≤ lovaszExtension f x + f ∅ := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j ↦ f (chainPrefix σ j))
    Finset.univ_nonempty
  have hk' : ∀ j, f (chainPrefix σ k) ≤ f (chainPrefix σ j) := fun j ↦ hk j (Finset.mem_univ j)
  exact ⟨k, hk', chainPrefix_le_lovaszExtension_add_empty f hx hσ hk'⟩

/-- Normalized variant of `exists_chainPrefix_le_lovaszExtension` when `f ∅ = 0`. -/
theorem exists_chainPrefix_le_lovaszExtension_of_map_empty {f : Finset E → K} (h0 : f ∅ = 0)
    {x : E → K} (hx : ∀ e : E, 0 ≤ x e ∧ x e ≤ 1) {σ : Fin (Fintype.card E) ≃ E}
    (hσ : Antitone (x ∘ σ)) :
    ∃ k : Fin (Fintype.card E + 1),
      (∀ j, f (chainPrefix σ k) ≤ f (chainPrefix σ j)) ∧
        f (chainPrefix σ k) ≤ lovaszExtension f x := by
  obtain ⟨k, hk, hle⟩ := exists_chainPrefix_le_lovaszExtension f hx hσ
  rw [h0, add_zero] at hle
  exact ⟨k, hk, hle⟩

/-- For every `x ∈ [0, 1]^E`, some subset `S : Finset E` satisfies
`f S ≤ lovaszExtension f x + f ∅`. -/
theorem exists_finset_le_lovaszExtension_add_empty (f : Finset E → K) {x : E → K}
    (hx : ∀ e : E, 0 ≤ x e ∧ x e ≤ 1) :
    ∃ S : Finset E, f S ≤ lovaszExtension f x + f ∅ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone x
  obtain ⟨k, _, hle⟩ := exists_chainPrefix_le_lovaszExtension f hx hσ
  exact ⟨chainPrefix σ k, hle⟩

/-- When `f ∅ = 0` and `x ∈ [0, 1]^E`, some subset `S : Finset E` satisfies
`f S ≤ lovaszExtension f x`. -/
theorem exists_finset_le_lovaszExtension_of_map_empty {f : Finset E → K} (h0 : f ∅ = 0)
    {x : E → K} (hx : ∀ e : E, 0 ≤ x e ∧ x e ≤ 1) :
    ∃ S : Finset E, f S ≤ lovaszExtension f x := by
  obtain ⟨S, hle⟩ := exists_finset_le_lovaszExtension_add_empty f hx
  rw [h0, add_zero] at hle
  exact ⟨S, hle⟩

/-- If `f ∅ = 0` and `X` globally minimizes `f` on `Finset E`, then the `{0, 1}`-indicator of
`X` minimizes `lovaszExtension f` on the unit hypercube `[0, 1]^E`. -/
theorem isMinOn_indicator_lovaszExtension [DecidableEq E] {f : Finset E → K} (h0 : f ∅ = 0)
    {X : Finset E} (hX : IsMinOn f Set.univ X) :
    IsMinOn (lovaszExtension f) {x : E → K | ∀ e : E, x e ∈ Set.Icc 0 1}
      (fun e ↦ if e ∈ X then 1 else 0) := by
  intro x hx
  rw [Set.mem_ofPred_eq] at hx
  obtain ⟨S, hS⟩ := exists_finset_le_lovaszExtension_of_map_empty h0 hx
  have hX_le : f X ≤ f S := hX (Set.mem_univ S)
  change lovaszExtension f (fun e ↦ if e ∈ X then 1 else 0) ≤ lovaszExtension f x
  rw [lovaszExtension_indicator_of_map_empty h0 X]
  exact hX_le.trans hS

end HypercubeRounding

section HypercubeMinReal

variable {E : Type*} [Fintype E]

/-- On `ℝ`, whenever `f ∅ = 0` and `x ∈ [0, 1]^E`, `sInf (Set.range f) ≤ lovaszExtension f x`. -/
theorem sInf_range_le_lovaszExtension {f : Finset E → ℝ} (h0 : f ∅ = 0) {x : E → ℝ}
    (hx : ∀ e : E, x e ∈ Set.Icc 0 1) :
    sInf (Set.range f) ≤ lovaszExtension f x := by
  obtain ⟨S, hS⟩ := exists_finset_le_lovaszExtension_of_map_empty h0 hx
  exact (csInf_le (Set.finite_range f).bddBelow ⟨S, rfl⟩).trans hS

/-- When `f ∅ = 0`, `sInf (Set.range f)` is the greatest lower bound of `lovaszExtension f` over
the unit hypercube `[0, 1]^E`. -/
theorem isGLB_lovaszExtension_Icc_sInf_range {f : Finset E → ℝ} (h0 : f ∅ = 0) :
    IsGLB (lovaszExtension f '' {x : E → ℝ | ∀ e : E, x e ∈ Set.Icc 0 1})
      (sInf (Set.range f)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact sInf_range_le_lovaszExtension h0 hx
  · intro b hb
    refine le_csInf (Set.range_nonempty f) ?_
    rintro _ ⟨S, rfl⟩
    refine hb ⟨fun e ↦ if e ∈ S then 1 else 0, fun e ↦ ?_, ?_⟩
    · by_cases he : e ∈ S <;> simp [he]
    · exact lovaszExtension_indicator_of_map_empty h0 S

/-- When `f ∅ = 0`, `sInf (Set.range f)` is attained as the least value of `lovaszExtension f` on
the unit hypercube `[0, 1]^E`. -/
theorem isLeast_lovaszExtension_Icc_sInf_range {f : Finset E → ℝ} (h0 : f ∅ = 0) :
    IsLeast (lovaszExtension f '' {x : E → ℝ | ∀ e : E, x e ∈ Set.Icc 0 1})
      (sInf (Set.range f)) := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hsInf : f S = sInf (Set.range f) := le_antisymm
    (le_csInf (Set.range_nonempty f) fun _ ⟨T, hT⟩ ↦ hT ▸ hS T (Finset.mem_univ T))
    (csInf_le (Set.finite_range f).bddBelow ⟨S, rfl⟩)
  refine ⟨⟨fun e ↦ if e ∈ S then 1 else 0, fun e ↦ by by_cases he : e ∈ S <;> simp [he], ?_⟩,
    (isGLB_lovaszExtension_Icc_sInf_range h0).1⟩
  rw [lovaszExtension_indicator_of_map_empty h0 S, hsInf]

/-- **Lovász hypercube minimum equivalence**: for `f : Finset E → ℝ` with `f ∅ = 0`,
`sInf (lovaszExtension f '' {x | ∀ e, x e ∈ Set.Icc 0 1}) = sInf (Set.range f)`. -/
theorem sInf_lovaszExtension_Icc_eq_sInf_range {f : Finset E → ℝ} (h0 : f ∅ = 0) :
    sInf (lovaszExtension f '' {x : E → ℝ | ∀ e : E, x e ∈ Set.Icc 0 1}) =
      sInf (Set.range f) :=
  (isGLB_lovaszExtension_Icc_sInf_range h0).sInf_eq

/-- Simultaneous attainment of the discrete minimum and the hypercube minimum of
`lovaszExtension f` at an indicator vector when `f ∅ = 0`. -/
theorem exists_isMinOn_lovaszExtension_Icc [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) :
    ∃ X : Finset E,
      IsMinOn f Set.univ X ∧
        IsMinOn (lovaszExtension f) {x : E → ℝ | ∀ e : E, x e ∈ Set.Icc 0 1}
          (fun e ↦ if e ∈ X then 1 else 0) ∧
        lovaszExtension f (fun e ↦ if e ∈ X then 1 else 0) = f X := by
  obtain ⟨X, _, hX⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hmin : IsMinOn f Set.univ X := fun S _ ↦ hX S (Finset.mem_univ S)
  exact ⟨X, hmin, isMinOn_indicator_lovaszExtension h0 hmin,
    lovaszExtension_indicator_of_map_empty h0 X⟩

end HypercubeMinReal

/-! ### Euclidean support-function and subdifferential geometry of `lovaszExtension` -/

section EuclideanSubdifferential

variable {E : Type*} [Fintype E]

/-- For every `f : Finset E → ℝ`, the base polyhedron `basePolyhedron f` is closed in `E → ℝ`. -/
theorem isClosed_basePolyhedron (f : Finset E → ℝ) : IsClosed (basePolyhedron f) := by
  have heq : basePolyhedron f =
      (⋂ S : Finset E, {x : E → ℝ | ∑ e ∈ S, x e ≤ f S}) ∩
        {x : E → ℝ | ∑ e : E, x e = f Finset.univ} := by
    ext x
    simp [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
  rw [heq]
  refine (isClosed_iInter fun S ↦ ?_).inter ?_
  · exact isClosed_le (continuous_finsetSum S fun e _ ↦ continuous_apply e) continuous_const
  · exact isClosed_eq (continuous_finsetSum Finset.univ fun e _ ↦ continuous_apply e)
      continuous_const

/-- For every `f : Finset E → ℝ`, the base polyhedron `basePolyhedron f` is compact in `E → ℝ`. -/
theorem isCompact_basePolyhedron (f : Finset E → ℝ) : IsCompact (basePolyhedron f) := by
  classical
  let box : Set (E → ℝ) :=
    Set.pi Set.univ fun e ↦ Set.Icc (f Finset.univ - f (Finset.univ.erase e)) (f {e})
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : basePolyhedron f ⊆ box := fun s hs e _ ↦ by
    refine ⟨?_, by simpa using hs.1 {e}⟩
    have herase : ∑ a ∈ Finset.univ.erase e, s a ≤ f (Finset.univ.erase e) :=
      hs.1 (Finset.univ.erase e)
    have hadd : ∑ a ∈ Finset.univ.erase e, s a + s e = f Finset.univ := by
      rw [add_comm, Finset.add_sum_erase Finset.univ s (Finset.mem_univ e), hs.2]
    linarith
  exact hbox.of_isClosed_subset (isClosed_basePolyhedron f) hsub

/-- **Support-function attainment over `B(f)`**: for normalized submodular `f : Finset E → ℝ` and
`x : E → ℝ`, `lovaszExtension f x` is the maximum of `s ↦ ∑ e, x e * s e` over
`basePolyhedron f`. -/
theorem isGreatest_image_basePolyhedron_lovaszExtension [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) (x : E → ℝ) :
    IsGreatest ((fun s : E → ℝ ↦ ∑ e : E, x e * s e) '' basePolyhedron f)
      (lovaszExtension f x) := by
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
  refine ⟨⟨greedyVec f σ, greedyVec_mem_basePolyhedron h0 hf σ, ?_⟩, ?_⟩
  · exact (lovaszExtension_eq_sum_greedyVec f hxσ).symm
  · rintro _ ⟨s, hs, rfl⟩
    exact sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 x hs

/-- **Support-function representation**: for normalized submodular `f : Finset E → ℝ`,
`lovaszExtension f x = sSup ((fun s ↦ ∑ e, x e * s e) '' basePolyhedron f)`. -/
theorem lovaszExtension_eq_sSup_basePolyhedron [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (x : E → ℝ) :
    lovaszExtension f x = sSup ((fun s : E → ℝ ↦ ∑ e : E, x e * s e) '' basePolyhedron f) :=
  (isGreatest_image_basePolyhedron_lovaszExtension h0 hf x).csSup_eq.symm

/-- Explicit coordinate formula for the Euclidean inner product on `EuclideanSpace ℝ E`. -/
theorem euclideanSpace_inner_eq_sum (x y : EuclideanSpace ℝ E) :
    ⟪x, y⟫ = ∑ e : E, x.ofLp e * y.ofLp e := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- **Subdifferential characterization of the Lovász extension**: for normalized submodular
`f : Finset E → ℝ` and `x w : EuclideanSpace ℝ E`, `w` lies in `∂ f_L(x)` iff
`w.ofLp ∈ basePolyhedron f` and `∑ e, x.ofLp e * w.ofLp e = lovaszExtension f x.ofLp`. -/
theorem mem_subdifferential_lovaszExtension_iff [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (_hf : TauCeti.IsSubmodular f) (x w : EuclideanSpace ℝ E) :
    w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
        (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) x ↔
      w.ofLp ∈ basePolyhedron f ∧ ∑ e : E, x.ofLp e * w.ofLp e = lovaszExtension f x.ofLp := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hsub
    have hzero := hsub 0
    simp only [innerₗ_apply_apply, zero_sub, inner_neg_left, euclideanSpace_inner_eq_sum,
      WithLp.ofLp_zero, lovaszExtension_zero] at hzero
    have htwo := hsub ((2 : ℝ) • x)
    rw [two_smul, add_sub_cancel_right] at htwo
    simp only [innerₗ_apply_apply, euclideanSpace_inner_eq_sum, WithLp.ofLp_add] at htwo
    rw [← two_smul ℝ x.ofLp,
      lovaszExtension_smul_nonneg f (by norm_num : (0 : ℝ) ≤ 2) x.ofLp] at htwo
    have heq : ∑ e : E, x.ofLp e * w.ofLp e = lovaszExtension f x.ofLp := by linarith
    have hub : ∀ u : E → ℝ, ∑ e : E, u e * w.ofLp e ≤ lovaszExtension f u := fun u ↦ by
      have hu := hsub (WithLp.toLp 2 u)
      simp only [innerₗ_apply_apply, inner_sub_left, euclideanSpace_inner_eq_sum] at hu
      linarith
    refine ⟨mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦ ?_, ?_⟩, heq⟩
    · have hS := hub (fun e ↦ if e ∈ S then 1 else 0)
      rw [lovaszExtension_indicator_of_map_empty h0 S] at hS
      have hsum : ∑ e : E, (if e ∈ S then (1 : ℝ) else 0) * w.ofLp e = ∑ e ∈ S, w.ofLp e := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_congr rfl fun e he ↦ by simp [he]
        · intro e _ he; simp [he]
      rwa [hsum] at hS
    · have hle_sum : ∑ e : E, w.ofLp e ≤ f Finset.univ := by
        have h1 := hub (fun _ ↦ 1)
        have h1_ind : (fun _ : E ↦ (1 : ℝ)) =
            fun e ↦ if e ∈ (Finset.univ : Finset E) then 1 else 0 := by ext e; simp
        rw [h1_ind, lovaszExtension_indicator_of_map_empty h0 Finset.univ] at h1
        simpa using h1
      have hge := hub (fun _ ↦ -1)
      have hconst : lovaszExtension f (fun _ : E ↦ -1) = -f Finset.univ := by
        have h0_add := lovaszExtension_add_const f 0 (-1)
        simp only [Pi.zero_apply, zero_add, lovaszExtension_zero, h0, sub_zero] at h0_add
        simpa [neg_one_mul] using h0_add
      rw [hconst] at hge
      have hneg_sum : ∑ e : E, (-1 : ℝ) * w.ofLp e = -∑ e : E, w.ofLp e := by
        simp [Finset.sum_neg_distrib]
      rw [hneg_sum] at hge
      linarith
  · rintro ⟨hw, heq⟩ z
    rw [innerₗ_apply_apply, inner_sub_left, euclideanSpace_inner_eq_sum,
      euclideanSpace_inner_eq_sum, heq]
    have hub := sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 z.ofLp hw
    linarith

/-- For any nonincreasing enumeration `σ` of `x.ofLp`, `WithLp.toLp 2 (greedyVec f σ)` lies in
the subdifferential of `lovaszExtension f` at `x`. -/
theorem greedyVec_mem_subdifferential_lovaszExtension [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) (x : EuclideanSpace ℝ E) {n : ℕ} {σ : Fin n ≃ E}
    (hxσ : Antitone (x.ofLp ∘ σ)) :
    WithLp.toLp 2 (greedyVec f σ) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
        (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) x := by
  rw [mem_subdifferential_lovaszExtension_iff h0 hf, WithLp.ofLp_toLp]
  exact ⟨greedyVec_mem_basePolyhedron h0 hf σ, (lovaszExtension_eq_sum_greedyVec f hxσ).symm⟩

/-- For normalized submodular `f : Finset E → ℝ`, the subdifferential of the Lovász extension
at every point `x : EuclideanSpace ℝ E` is nonempty. -/
theorem subdifferential_lovaszExtension_nonempty [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (x : EuclideanSpace ℝ E) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
      (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) x).Nonempty := by
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x.ofLp
  exact ⟨WithLp.toLp 2 (greedyVec f σ), greedyVec_mem_subdifferential_lovaszExtension h0 hf x hxσ⟩

/-- Every subgradient `w` of `lovaszExtension f` at `x` satisfies `w.ofLp ∈ basePolyhedron f`. -/
theorem subdifferential_lovaszExtension_subset_basePolyhedron [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) (x : EuclideanSpace ℝ E) :
    WithLp.ofLp ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
          (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) x ⊆
      basePolyhedron f := by
  rintro _ ⟨w, hw, rfl⟩
  exact ((mem_subdifferential_lovaszExtension_iff h0 hf x w).mp hw).1

/-- For normalized submodular `f : Finset E → ℝ`, the subdifferential of `lovaszExtension f` at
every `x : EuclideanSpace ℝ E` is compact. -/
theorem isCompact_subdifferential_lovaszExtension [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (x : EuclideanSpace ℝ E) :
    IsCompact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
      (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) x) := by
  have hclosed : IsClosed (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
      (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) x) :=
    TauCeti.isClosed_subdifferential (innerₗ (EuclideanSpace ℝ E)) (fun y ↦ by
      have heq : ⇑((innerₗ (EuclideanSpace ℝ E)) y) =
          fun z : EuclideanSpace ℝ E ↦ ∑ e : E, y.ofLp e * z.ofLp e :=
        funext fun z ↦ by simpa only [innerₗ_apply_apply] using euclideanSpace_inner_eq_sum y z
      rw [heq]
      exact continuous_finsetSum Finset.univ fun e _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : E ↦ ℝ) e)) _ x
  have hcomp_pre : IsCompact (WithLp.ofLp ⁻¹' basePolyhedron f : Set (EuclideanSpace ℝ E)) :=
    (PiLp.homeomorph 2 (fun _ : E ↦ ℝ)).isCompact_preimage.mpr (isCompact_basePolyhedron f)
  refine hcomp_pre.of_isClosed_subset hclosed fun w hw ↦ ?_
  exact ((mem_subdifferential_lovaszExtension_iff h0 hf x w).mp hw).1

/-- On `EuclideanSpace ℝ E`, `z ↦ lovaszExtension f z.ofLp` is convex whenever `f ∅ = 0` and `f`
is submodular. -/
theorem convexOn_lovaszExtension_euclidean [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ E ↦ lovaszExtension f z.ofLp) := by
  have hconv := hf.convexOn_lovaszExtension h0
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using
    hconv.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab

/-- For normalized submodular `f : Finset E → ℝ`, the extended-real Lovász extension on
`EuclideanSpace ℝ E` belongs to `TauCeti.InGamma0`. -/
theorem inGamma0_lovaszExtension [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) :
    TauCeti.InGamma0 (fun z : EuclideanSpace ℝ E ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) :=
  TauCeti.inGamma0_coe_of_convexOn_finiteDimensional (convexOn_lovaszExtension_euclidean h0 hf)

end EuclideanSubdifferential

/-! ### Euclidean `ℓ₂`-Lipschitz continuity of `lovaszExtension` -/

section Lipschitz

variable {E : Type*} [Fintype E]

/-- **Base-polyhedron `ℓ₁`-bound**: for any `s ∈ basePolyhedron f` (under `f ∅ = 0` and
`TauCeti.IsSubmodular f`), `∑ e, |s e| ≤ 3 * M`, where `M = sup_{S} |f S|`. -/
theorem sum_abs_le_three_mul_sup_basePolyhedron [DecidableEq E] {f : Finset E → ℝ} (_h0 : f ∅ = 0)
    (_hf : TauCeti.IsSubmodular f) {s : E → ℝ} (hs : s ∈ basePolyhedron f) :
    ∑ e : E, |s e| ≤ 3 * Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|) := by
  let P : Finset E := Finset.univ.filter (fun e ↦ 0 ≤ s e)
  let N : Finset E := Finset.univ.filter (fun e ↦ ¬ 0 ≤ s e)
  let M : ℝ := Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|)
  have hpart : ∀ g : E → ℝ, ∑ e : E, g e = ∑ e ∈ P, g e + ∑ e ∈ N, g e := fun g ↦ by
    simpa only [P, N] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ 0 ≤ s e) g).symm
  have hP_abs : ∑ e ∈ P, |s e| = ∑ e ∈ P, s e :=
    Finset.sum_congr rfl fun e he ↦ abs_of_nonneg (Finset.mem_filter.mp he).2
  have hN_abs : ∑ e ∈ N, |s e| = -∑ e ∈ N, s e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp he).2)
  have hsum_abs : ∑ e : E, |s e| = 2 * ∑ e ∈ P, s e - f Finset.univ := by
    have h1 := hpart (fun e ↦ |s e|)
    have h2 := hpart s
    rw [hs.2] at h2
    rw [h1, hP_abs, hN_abs]
    linarith
  have hP_le : ∑ e ∈ P, s e ≤ M :=
    (hs.1 P).trans ((le_abs_self (f P)).trans
      (Finset.le_sup' (fun S ↦ |f S|) (Finset.mem_univ P)))
  have hU_le : -f Finset.univ ≤ M :=
    (neg_le_abs (f Finset.univ)).trans
      (Finset.le_sup' (fun S ↦ |f S|) (Finset.mem_univ Finset.univ))
  rw [hsum_abs]
  linarith

/-- When `f` is monotone, every vector `s ∈ basePolyhedron f` is coordinatewise nonnegative. -/
theorem nonneg_of_mem_basePolyhedron_of_monotone {f : Finset E → ℝ} (hf : Monotone f)
    {s : E → ℝ} (hs : s ∈ basePolyhedron f) (e : E) : 0 ≤ s e :=
  (basePolyhedron_subset_polymatroid_of_monotone hf hs).1 e

/-- When `f` is monotone, every `s ∈ basePolyhedron f` has `ℓ₁`-norm equal to `f Finset.univ`. -/
theorem sum_abs_eq_univ_of_mem_basePolyhedron_of_monotone {f : Finset E → ℝ} (hf : Monotone f)
    {s : E → ℝ} (hs : s ∈ basePolyhedron f) : ∑ e : E, |s e| = f Finset.univ := by
  have hcongr : ∑ e : E, |s e| = ∑ e : E, s e :=
    Finset.sum_congr rfl fun e _ ↦ abs_of_nonneg (nonneg_of_mem_basePolyhedron_of_monotone hf hs e)
  rw [hcongr, hs.2]

/-- The Euclidean `ℓ₂`-norm of `WithLp.toLp 2 s` is bounded above by the `ℓ₁`-norm `∑ e, |s e|`. -/
theorem norm_toLp_le_sum_abs (s : E → ℝ) : ‖WithLp.toLp 2 s‖ ≤ ∑ e : E, |s e| := by
  have h1 : 0 ≤ ∑ e : E, |s e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg (s e)
  rw [← sq_le_sq₀ (norm_nonneg _) h1, EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hterm : (WithLp.toLp 2 s e) ^ 2 = |s e| * |s e| := by
    rw [PiLp.toLp_apply, ← sq, sq_abs]
  rw [hterm, Finset.mul_sum]
  exact Finset.single_le_sum (fun e' _ ↦ mul_nonneg (abs_nonneg (s e)) (abs_nonneg (s e')))
    (Finset.mem_univ e)

private lemma abs_lovaszExtension_sub_le_of_bound [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) {L : ℝ} (hL : ∀ s ∈ basePolyhedron f, ‖WithLp.toLp 2 s‖ ≤ L)
    (x y : EuclideanSpace ℝ E) :
    |lovaszExtension f x.ofLp - lovaszExtension f y.ofLp| ≤ L * ‖x - y‖ := by
  have hone : ∀ u v : EuclideanSpace ℝ E,
      lovaszExtension f u.ofLp - lovaszExtension f v.ofLp ≤ L * ‖u - v‖ := fun u v ↦ by
    obtain ⟨σ, huσ⟩ := exists_equiv_antitone u.ofLp
    let s : E → ℝ := greedyVec f σ
    have hs_mem : s ∈ basePolyhedron f := greedyVec_mem_basePolyhedron h0 hf σ
    have hu_eq : lovaszExtension f u.ofLp = ∑ e : E, u.ofLp e * s e :=
      lovaszExtension_eq_sum_greedyVec f huσ
    have hv_le : ∑ e : E, v.ofLp e * s e ≤ lovaszExtension f v.ofLp :=
      sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 v.ofLp hs_mem
    have hdiff_eq : ∑ e : E, u.ofLp e * s e - ∑ e : E, v.ofLp e * s e =
        ⟪u - v, WithLp.toLp 2 s⟫ := by
      rw [euclideanSpace_inner_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      ring
    calc
      lovaszExtension f u.ofLp - lovaszExtension f v.ofLp ≤
          ∑ e : E, u.ofLp e * s e - ∑ e : E, v.ofLp e * s e := by linarith
      _ = ⟪u - v, WithLp.toLp 2 s⟫ := hdiff_eq
      _ ≤ ‖u - v‖ * ‖WithLp.toLp 2 s‖ := real_inner_le_norm _ _
      _ ≤ ‖u - v‖ * L := mul_le_mul_of_nonneg_left (hL s hs_mem) (norm_nonneg _)
      _ = L * ‖u - v‖ := mul_comm _ _
  refine abs_sub_le_iff.mpr ⟨hone x y, ?_⟩
  simpa only [norm_sub_rev] using hone y x

/-- **Global `ℓ₂`-Lipschitz bound for `lovaszExtension`**: for normalized submodular
`f : Finset E → ℝ`, `|lovaszExtension f x.ofLp - lovaszExtension f y.ofLp| ≤ (3 * M) * ‖x - y‖`,
where `M = Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|)`. -/
theorem abs_lovaszExtension_sub_le [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (x y : EuclideanSpace ℝ E) :
    |lovaszExtension f x.ofLp - lovaszExtension f y.ofLp| ≤
      (3 * Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|)) * ‖x - y‖ :=
  abs_lovaszExtension_sub_le_of_bound h0 hf (fun s hs ↦
    (norm_toLp_le_sum_abs s).trans (sum_abs_le_three_mul_sup_basePolyhedron h0 hf hs)) x y

/-- **`LipschitzWith` formulation of `abs_lovaszExtension_sub_le`** on `EuclideanSpace ℝ E`. -/
theorem lipschitzWith_lovaszExtension [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) :
    LipschitzWith (3 * Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|)).toNNReal
      (fun z : EuclideanSpace ℝ E ↦ lovaszExtension f z.ofLp) := by
  let M : ℝ := Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|)
  have hM : 0 ≤ M := (abs_nonneg (f ∅)).trans (Finset.le_sup' (fun S ↦ |f S|) (Finset.mem_univ ∅))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (3 * M) (by positivity)]
  exact abs_lovaszExtension_sub_le h0 hf x y

/-- **Monotone `ℓ₂`-Lipschitz bound for `lovaszExtension`**: when `f` is normalized, monotone, and
submodular, `|lovaszExtension f x.ofLp - lovaszExtension f y.ofLp| ≤ f Finset.univ * ‖x - y‖`. -/
theorem abs_lovaszExtension_sub_le_of_monotone [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hmono : Monotone f) (hf : TauCeti.IsSubmodular f) (x y : EuclideanSpace ℝ E) :
    |lovaszExtension f x.ofLp - lovaszExtension f y.ofLp| ≤ f Finset.univ * ‖x - y‖ :=
  abs_lovaszExtension_sub_le_of_bound h0 hf (fun s hs ↦
    (norm_toLp_le_sum_abs s).trans (sum_abs_eq_univ_of_mem_basePolyhedron_of_monotone hmono hs).le)
    x y

/-- **`LipschitzWith` formulation for monotone normalized submodular functions** with Lipschitz
constant `f Finset.univ` (`0 ≤ f Finset.univ`). -/
theorem lipschitzWith_lovaszExtension_of_monotone [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hmono : Monotone f) (hf : TauCeti.IsSubmodular f) :
    LipschitzWith (f Finset.univ).toNNReal
      (fun z : EuclideanSpace ℝ E ↦ lovaszExtension f z.ofLp) := by
  have hnonneg : 0 ≤ f Finset.univ := h0 ▸ hmono (Finset.empty_subset Finset.univ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (f Finset.univ) hnonneg]
  exact abs_lovaszExtension_sub_le_of_monotone h0 hmono hf x y

end Lipschitz

/-! ### Tie-breaking greedy linear maximization over `∂ f_L(x)` -/

section TieBreakingLMO

/-- **Lexicographic tie-breaking sort**: given `x : E → α` and tie-breaker `s : E → β`, there
exists an enumeration `σ` sorting `x` nonincreasingly and breaking ties in favor of nonincreasing
`s`. -/
theorem exists_equiv_antitone_tieBreak {E α β : Type*} [Fintype E] [LinearOrder α] [LinearOrder β]
    (x : E → α) (s : E → β) :
    ∃ σ : Fin (Fintype.card E) ≃ E,
      Antitone (x ∘ σ) ∧ ∀ i j, i ≤ j → x (σ i) = x (σ j) → s (σ j) ≤ s (σ i) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone (fun e : E ↦ toLex (x e, s e))
  refine ⟨σ, fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
  · exact (Prod.Lex.toLex_le_toLex'.mp (hσ hij)).1
  · exact (Prod.Lex.toLex_le_toLex'.mp (hσ hij)).2 heq.symm

/-- **Tie-breaking greedy linear maximization oracle (`LMO`)**: if `σ` sorts `x` nonincreasingly
while breaking ties in nonincreasing order of `s`, then `greedyVec f σ` maximizes
`w ↦ ∑ e, s e * w.ofLp e` over all `w ∈ ∂ f_L(x)`. -/
theorem sum_mul_le_sum_mul_greedyVec_of_tieBreak {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {x s : E → ℝ}
    {σ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x ∘ σ))
    (hsσ : ∀ i j, i ≤ j → x (σ i) = x (σ j) → s (σ j) ≤ s (σ i))
    {w : EuclideanSpace ℝ E}
    (hw : w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
      (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) (WithLp.toLp 2 x)) :
    ∑ e : E, s e * w.ofLp e ≤ ∑ e : E, s e * greedyVec f σ e := by
  obtain ⟨hw_bp, hw_eq⟩ := (mem_subdifferential_lovaszExtension_iff h0 hf (WithLp.toLp 2 x) w).mp hw
  rw [WithLp.ofLp_toLp] at hw_eq
  by_cases hcard : Fintype.card E = 0
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    simp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hcard
    let eCast : Fin (d + 1) ≃ Fin (Fintype.card E) := finCongr hd.symm
    let σ' : Fin (d + 1) ≃ E := eCast.trans σ
    have hxσ' : Antitone (x ∘ σ') := fun i j hij ↦ hxσ (show eCast i ≤ eCast j from hij)
    have hsσ' : ∀ i j, i ≤ j → x (σ' i) = x (σ' j) → s (σ' j) ≤ s (σ' i) := fun i j hij heq ↦
      hsσ (eCast i) (eCast j) hij heq
    have hg_eq : greedyVec f σ' = greedyVec f σ := greedyVec_finCongr hd.symm f σ
    rw [← hg_eq]
    have hx_greedy : ∑ e : E, x e * greedyVec f σ' e = lovaszExtension f x :=
      (lovaszExtension_eq_sum_greedyVec f hxσ').symm
    have hgap_sum :
        ∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) *
            (f (chainPrefix σ' j.castSucc.succ) -
              ∑ e ∈ chainPrefix σ' j.castSucc.succ, w.ofLp e) = 0 := by
      have hw_parts := sum_mul_eq_sum_sub_mul_chainPrefix σ' x w.ofLp
      have hg_parts := sum_mul_eq_sum_sub_mul_chainPrefix σ' x (greedyVec f σ')
      have htot : ∑ e : E, w.ofLp e = f Finset.univ := hw_bp.2
      have hg_tot : ∑ e : E, greedyVec f σ' e = f Finset.univ :=
        sum_greedyVec_univ_of_map_empty h0 σ'
      have hg_pref : ∀ j : Fin d,
          ∑ e ∈ chainPrefix σ' j.castSucc.succ, greedyVec f σ' e =
            f (chainPrefix σ' j.castSucc.succ) := fun j ↦
        sum_greedyVec_chainPrefix_of_map_empty h0 σ' _
      calc
        ∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) *
              (f (chainPrefix σ' j.castSucc.succ) -
                ∑ e ∈ chainPrefix σ' j.castSucc.succ, w.ofLp e) =
            (∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) *
              f (chainPrefix σ' j.castSucc.succ)) -
              ∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) *
                ∑ e ∈ chainPrefix σ' j.castSucc.succ, w.ofLp e := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        _ = (∑ e : E, x e * greedyVec f σ' e - x (σ' (Fin.last d)) * f Finset.univ) -
              (∑ e : E, x e * w.ofLp e - x (σ' (Fin.last d)) * f Finset.univ) := by
          congr 1
          · rw [hg_parts, hg_tot]
            simp only [hg_pref, add_sub_cancel_right]
          · rw [hw_parts, htot, add_sub_cancel_right]
        _ = 0 := by rw [hx_greedy, hw_eq, sub_self]
    have hgap_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ (x (σ' j.castSucc) - x (σ' j.succ)) *
          (f (chainPrefix σ' j.castSucc.succ) -
            ∑ e ∈ chainPrefix σ' j.castSucc.succ, w.ofLp e) := fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hxσ' (Fin.castSucc_le_succ j)))
        (sub_nonneg.mpr (hw_bp.1 (chainPrefix σ' j.castSucc.succ)))
    have hgap_zero := (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hgap_sum
    rw [sum_mul_eq_sum_sub_mul_chainPrefix σ' s w.ofLp,
      sum_mul_eq_sum_sub_mul_chainPrefix σ' s (greedyVec f σ'), hw_bp.2,
      sum_greedyVec_univ_of_map_empty h0 σ']
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
    rw [sum_greedyVec_chainPrefix_of_map_empty h0 σ' _]
    by_cases htie : x (σ' j.castSucc) = x (σ' j.succ)
    · have hs_ge : 0 ≤ s (σ' j.castSucc) - s (σ' j.succ) :=
        sub_nonneg.mpr (hsσ' j.castSucc j.succ (Fin.castSucc_le_succ j) htie)
      exact mul_le_mul_of_nonneg_left (hw_bp.1 (chainPrefix σ' j.castSucc.succ)) hs_ge
    · have hx_ne : x (σ' j.castSucc) - x (σ' j.succ) ≠ 0 := sub_ne_zero.mpr htie
      have hterm := mul_eq_zero.mp (hgap_zero j (Finset.mem_univ j))
      have htight : ∑ e ∈ chainPrefix σ' j.castSucc.succ, w.ofLp e =
          f (chainPrefix σ' j.castSucc.succ) :=
        (sub_eq_zero.mp (hterm.resolve_left hx_ne)).symm
      rw [htight]

/-- **`IsGreatest` subdifferential linear maximization theorem**: under tie-breaking `σ` for
`(x, s)`, `∑ e, s e * greedyVec f σ e` is the maximum of `w ↦ ⟪WithLp.toLp 2 s, w⟫` over the
subdifferential `∂ f_L(WithLp.toLp 2 x)`. -/
theorem isGreatest_subdifferential_greedyVec_of_tieBreak {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {x s : E → ℝ}
    {σ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x ∘ σ))
    (hsσ : ∀ i j, i ≤ j → x (σ i) = x (σ j) → s (σ j) ≤ s (σ i)) :
    IsGreatest ((fun w : EuclideanSpace ℝ E ↦ ⟪WithLp.toLp 2 s, w⟫) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
          (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) (WithLp.toLp 2 x))
      (∑ e : E, s e * greedyVec f σ e) := by
  refine ⟨⟨WithLp.toLp 2 (greedyVec f σ), ?_, ?_⟩, ?_⟩
  · exact greedyVec_mem_subdifferential_lovaszExtension h0 hf (WithLp.toLp 2 x) hxσ
  · simp [euclideanSpace_inner_eq_sum]
  · rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [euclideanSpace_inner_eq_sum, WithLp.ofLp_toLp]
    exact sum_mul_le_sum_mul_greedyVec_of_tieBreak h0 hf hxσ hsσ hw

/-- Any two tie-breaking enumerations for `(x, s)` attain the exact same linear objective
`∑ e, s e * greedyVec f σ e`. -/
theorem sum_mul_greedyVec_eq_of_tieBreak {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {x s : E → ℝ}
    {σ τ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x ∘ σ)) (hxτ : Antitone (x ∘ τ))
    (hsσ : ∀ i j, i ≤ j → x (σ i) = x (σ j) → s (σ j) ≤ s (σ i))
    (hsτ : ∀ i j, i ≤ j → x (τ i) = x (τ j) → s (τ j) ≤ s (τ i)) :
    ∑ e : E, s e * greedyVec f σ e = ∑ e : E, s e * greedyVec f τ e := by
  have hσ_mem := greedyVec_mem_subdifferential_lovaszExtension h0 hf (WithLp.toLp 2 x) hxσ
  have hτ_mem := greedyVec_mem_subdifferential_lovaszExtension h0 hf (WithLp.toLp 2 x) hxτ
  refine le_antisymm ?_ ?_
  · simpa only [WithLp.ofLp_toLp] using
      sum_mul_le_sum_mul_greedyVec_of_tieBreak h0 hf hxτ hsτ hσ_mem
  · simpa only [WithLp.ofLp_toLp] using
      sum_mul_le_sum_mul_greedyVec_of_tieBreak h0 hf hxσ hsσ hτ_mem

end TieBreakingLMO

/-! ### Concave-of-monotone-submodular composition and weighted set cover -/

section ConcaveCompositionAndSetCover

/-- **Concave-monotone-submodular composition theorem**: if `c : Finset E → ℝ` is monotone,
submodular, and bounded below by `c₀`, and `φ : ℝ → ℝ` is concave and monotone on `[c₀, ∞)`, then
`S ↦ φ (c S)` is submodular on `Finset E`. -/
theorem isSubmodular_comp_of_concaveOn_monotoneOn {E : Type*} [DecidableEq E]
    {c : Finset E → ℝ} {c₀ : ℝ} {φ : ℝ → ℝ} (hc_mono : Monotone c) (hc_sub : TauCeti.IsSubmodular c)
    (hc_ge : ∀ S : Finset E, c₀ ≤ c S) (hφ_conc : ConcaveOn ℝ (Set.Ici c₀) φ)
    (hφ_mono : MonotoneOn φ (Set.Ici c₀)) :
    TauCeti.IsSubmodular (fun S ↦ φ (c S)) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  let a : ℝ := c (S ⊓ T)
  let b : ℝ := c S
  let d : ℝ := c T
  let u : ℝ := c (S ⊔ T)
  have ha0 : c₀ ≤ a := hc_ge (S ⊓ T)
  have hu0 : c₀ ≤ u := hc_ge (S ⊔ T)
  have hab : a ≤ b := hc_mono inf_le_left
  have had : a ≤ d := hc_mono inf_le_right
  have hdu : d ≤ u := hc_mono le_sup_right
  have hsub : u + a ≤ b + d := hc_sub.apply S T
  let b' : ℝ := a + (u - d)
  have hb'0 : c₀ ≤ b' := by linarith
  have hb'b : b' ≤ b := by linarith
  have hφ_b'b : φ b' ≤ φ b := hφ_mono hb'0 (hc_ge S) hb'b
  have hconc_pair : φ u + φ a ≤ φ b' + φ d := by
    rcases eq_or_lt_of_le (had.trans hdu) with hau | hau
    · have hda : d = a := le_antisymm (hau ▸ hdu) had
      have hb'a : b' = a := by dsimp only [b']; linarith
      rw [← hau, hb'a, hda]
    · have hden : 0 < u - a := sub_pos.mpr hau
      let t : ℝ := (u - d) / (u - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hdu) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left had u)
      have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
      have hsum' : t + (1 - t) = 1 := add_sub_cancel t 1
      have hcomb1 : (1 - t) • a + t • u = b' := by
        simp only [smul_eq_mul, t, b']
        field_simp [hden.ne']
        ring
      have hcomb2 : t • a + (1 - t) • u = d := by
        simp only [smul_eq_mul, t]
        field_simp [hden.ne']
        ring
      have hc1 := hφ_conc.2 ha0 hu0 h1mt ht0 hsum
      have hc2 := hφ_conc.2 ha0 hu0 ht0 h1mt hsum'
      rw [hcomb1] at hc1
      rw [hcomb2] at hc2
      simp only [smul_eq_mul] at hc1 hc2
      linarith
  exact hconc_pair.trans (add_le_add hφ_b'b le_rfl)

/-- **Polymatroid preservation under concave monotone composition**: under the hypotheses of
`isSubmodular_comp_of_concaveOn_monotoneOn` together with `φ (c ∅) = 0`, `S ↦ φ (c S)` is a
polymatroid rank function. -/
theorem isPolymatroidFn_comp_of_concaveOn_monotoneOn {E : Type*} [DecidableEq E]
    {c : Finset E → ℝ} {c₀ : ℝ} {φ : ℝ → ℝ} (hc_mono : Monotone c) (hc_sub : TauCeti.IsSubmodular c)
    (hc_ge : ∀ S : Finset E, c₀ ≤ c S) (hφ_conc : ConcaveOn ℝ (Set.Ici c₀) φ)
    (hφ_mono : MonotoneOn φ (Set.Ici c₀)) (h0 : φ (c ∅) = 0) :
    IsPolymatroidFn (fun S ↦ φ (c S)) :=
  ⟨h0, fun S T hST ↦ hφ_mono (hc_ge S) (hc_ge T) (hc_mono hST),
    isSubmodular_comp_of_concaveOn_monotoneOn hc_mono hc_sub hc_ge hφ_conc hφ_mono⟩

/-- **Weighted set cover function**: `weightedSetCover U w S = ∑ a ∈ S.biUnion U, w a`. -/
def weightedSetCover {E α : Type*} [DecidableEq α] (U : E → Finset α) (w : α → ℝ)
    (S : Finset E) : ℝ :=
  ∑ a ∈ S.biUnion U, w a

/-- Definitional formula for `weightedSetCover`. -/
theorem weightedSetCover_def {E α : Type*} [DecidableEq α] (U : E → Finset α) (w : α → ℝ)
    (S : Finset E) : weightedSetCover U w S = ∑ a ∈ S.biUnion U, w a := rfl

/-- Evaluating `weightedSetCover U w` at the empty set gives `0`. -/
@[simp, grind =]
theorem weightedSetCover_empty {E α : Type*} [DecidableEq α] (U : E → Finset α) (w : α → ℝ) :
    weightedSetCover U w ∅ = 0 := by
  simp [weightedSetCover_def]

/-- Evaluating `weightedSetCover U w` at a singleton `{e}` yields `∑ a ∈ U e, w a`. -/
@[simp]
theorem weightedSetCover_singleton {E α : Type*} [DecidableEq α] (U : E → Finset α) (w : α → ℝ)
    (e : E) : weightedSetCover U w {e} = ∑ a ∈ U e, w a := by
  simp [weightedSetCover_def]

/-- Whenever `∀ a, 0 ≤ w a`, `weightedSetCover U w` is nonnegative everywhere. -/
theorem weightedSetCover_nonneg {E α : Type*} [DecidableEq α] (U : E → Finset α) {w : α → ℝ}
    (hw : ∀ a : α, 0 ≤ w a) (S : Finset E) : 0 ≤ weightedSetCover U w S :=
  Finset.sum_nonneg fun a _ ↦ hw a

/-- Whenever `∀ a, 0 ≤ w a`, `weightedSetCover U w` is monotone with respect to subset inclusion. -/
theorem monotone_weightedSetCover {E α : Type*} [DecidableEq α] (U : E → Finset α) {w : α → ℝ}
    (hw : ∀ a : α, 0 ≤ w a) : Monotone (weightedSetCover U w) := fun _ _ hST ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset_biUnion_of_subset_left U hST)
    fun a _ _ ↦ hw a

/-- Whenever `∀ a, 0 ≤ w a`, `weightedSetCover U w` is submodular on `Finset E`. -/
theorem isSubmodular_weightedSetCover {E α : Type*} [DecidableEq E] [DecidableEq α]
    (U : E → Finset α) {w : α → ℝ} (hw : ∀ a : α, 0 ≤ w a) :
    TauCeti.IsSubmodular (weightedSetCover U w) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  change ∑ a ∈ (S ∪ T).biUnion U, w a + ∑ a ∈ (S ∩ T).biUnion U, w a ≤
      ∑ a ∈ S.biUnion U, w a + ∑ a ∈ T.biUnion U, w a
  have hinter_sub : (S ∩ T).biUnion U ⊆ S.biUnion U ∩ T.biUnion U := fun a ha ↦ by
    obtain ⟨e, he, haU⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨heS, heT⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heS, haU⟩,
      Finset.mem_biUnion.mpr ⟨e, heT, haU⟩⟩
  have hle : ∑ a ∈ (S ∩ T).biUnion U, w a ≤ ∑ a ∈ S.biUnion U ∩ T.biUnion U, w a :=
    Finset.sum_le_sum_of_subset_of_nonneg hinter_sub fun a _ _ ↦ hw a
  calc
    ∑ a ∈ (S ∪ T).biUnion U, w a + ∑ a ∈ (S ∩ T).biUnion U, w a =
        ∑ a ∈ S.biUnion U ∪ T.biUnion U, w a + ∑ a ∈ (S ∩ T).biUnion U, w a := by
      rw [Finset.union_biUnion]
    _ ≤ ∑ a ∈ S.biUnion U ∪ T.biUnion U, w a + ∑ a ∈ S.biUnion U ∩ T.biUnion U, w a :=
      add_le_add le_rfl hle
    _ = ∑ a ∈ S.biUnion U, w a + ∑ a ∈ T.biUnion U, w a := Finset.sum_union_inter

/-- Whenever `∀ a, 0 ≤ w a`, `weightedSetCover U w` is a polymatroid rank function. -/
theorem isPolymatroidFn_weightedSetCover {E α : Type*} [DecidableEq E] [DecidableEq α]
    (U : E → Finset α) {w : α → ℝ} (hw : ∀ a : α, 0 ≤ w a) :
    IsPolymatroidFn (weightedSetCover U w) :=
  ⟨weightedSetCover_empty U w, monotone_weightedSetCover U hw, isSubmodular_weightedSetCover U hw⟩

/-- Whenever `∀ a, 0 ≤ w a`, composing `weightedSetCover U w` with `Real.sqrt` produces a
polymatroid rank function. -/
theorem isPolymatroidFn_sqrt_weightedSetCover {E α : Type*} [DecidableEq E] [DecidableEq α]
    (U : E → Finset α) {w : α → ℝ} (hw : ∀ a : α, 0 ≤ w a) :
    IsPolymatroidFn (fun S ↦ Real.sqrt (weightedSetCover U w S)) :=
  isPolymatroidFn_comp_of_concaveOn_monotoneOn (monotone_weightedSetCover U hw)
    (isSubmodular_weightedSetCover U hw) (weightedSetCover_nonneg U hw)
    Real.strictConcaveOn_sqrt.concaveOn
    (fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy)
    (by rw [weightedSetCover_empty, Real.sqrt_zero])

end ConcaveCompositionAndSetCover

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- **Tie-breaking subdifferential witness on `Fin 3`**: for the rank-one uniform cap function
`f S = min S.card 1`, tied point `x = ![1, 1, 0]`, and objective `s = ![0, 1, 2]`, the naive
nonincreasing enumeration `Equiv.refl (Fin 3)` and the tie-broken enumeration `Equiv.swap 0 1`
both yield subgradients in `∂ f_L(WithLp.toLp 2 x)`, yet the naive greedy vector attains `0 < 1`
while the tie-broken greedy vector attains the true subdifferential maximum `1`. -/
theorem exists_tieBreak_subdifferential_gap_fin_three :
    ∃ (f : Finset (Fin 3) → ℝ) (x s : Fin 3 → ℝ) (σ₀ σ₁ : Fin 3 ≃ Fin 3),
      IsPolymatroidFn f ∧
      Antitone (x ∘ σ₀) ∧ Antitone (x ∘ σ₁) ∧
      (∀ i j, i ≤ j → x (σ₁ i) = x (σ₁ j) → s (σ₁ j) ≤ s (σ₁ i)) ∧
      WithLp.toLp 2 (greedyVec f σ₀) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
          (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) (WithLp.toLp 2 x) ∧
      WithLp.toLp 2 (greedyVec f σ₁) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
          (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) (WithLp.toLp 2 x) ∧
      ∑ e : Fin 3, s e * greedyVec f σ₀ e < ∑ e : Fin 3, s e * greedyVec f σ₁ e ∧
      IsGreatest ((fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪WithLp.toLp 2 s, w⟫) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
            (fun z ↦ ((lovaszExtension f z.ofLp : ℝ) : EReal)) (WithLp.toLp 2 x))
        (∑ e : Fin 3, s e * greedyVec f σ₁ e) := by
  let fZ : Finset (Fin 3) → ℤ := fun S ↦ min (S.card : ℤ) 1
  have hfZ_sub : TauCeti.IsSubmodular fZ := by rw [TauCeti.isSubmodular_def]; decide
  have hfZ_mono : Monotone fZ := fun _ _ hST ↦ min_le_min_right 1 (Nat.cast_le.mpr
    (Finset.card_le_card hST))
  let f : Finset (Fin 3) → ℝ := fun S ↦ (fZ S : ℝ)
  have hf_poly : IsPolymatroidFn f := by
    refine ⟨by simp [f, fZ], fun S T hST ↦ Int.cast_mono (hfZ_mono hST), ?_⟩
    rw [TauCeti.isSubmodular_def]
    intro S T
    dsimp only [f]
    exact_mod_cast hfZ_sub.apply S T
  let x : Fin 3 → ℝ := ![1, 1, 0]
  let s : Fin 3 → ℝ := ![0, 1, 2]
  let σ₀ : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
  let σ₁ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hx0 : Antitone (x ∘ σ₀) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x, σ₀]
  have hx1 : Antitone (x ∘ σ₁) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x, σ₁, Equiv.swap_apply_def]
  have hs1 : ∀ i j, i ≤ j → x (σ₁ i) = x (σ₁ j) → s (σ₁ j) ≤ s (σ₁ i) := fun i j hij heq ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x, s, σ₁, Equiv.swap_apply_def]
  have hg₀_mem := greedyVec_mem_subdifferential_lovaszExtension hf_poly.map_empty hf_poly.submodular
    (WithLp.toLp 2 x) (by simpa [WithLp.ofLp_toLp] using hx0)
  have hg₁_mem := greedyVec_mem_subdifferential_lovaszExtension hf_poly.map_empty hf_poly.submodular
    (WithLp.toLp 2 x) (by simpa [WithLp.ofLp_toLp] using hx1)
  have hval0 : ∑ e : Fin 3, s e * greedyVec f σ₀ e = 0 := by
    rw [Fin.sum_univ_three]
    have hg00 : greedyVec f σ₀ 0 = 1 := by
      rw [show (0 : Fin 3) = σ₀ 0 from rfl, greedyVec_sigma]
      have hp1 : chainPrefix σ₀ (0 : Fin 3).succ = {0} := by decide
      have hp0 : chainPrefix σ₀ (0 : Fin 3).castSucc = ∅ := by decide
      rw [hp1, hp0]; norm_num [f, fZ]
    have hg01 : greedyVec f σ₀ 1 = 0 := by
      rw [show (1 : Fin 3) = σ₀ 1 from rfl, greedyVec_sigma]
      have hp2 : chainPrefix σ₀ (1 : Fin 3).succ = {0, 1} := by decide
      have hp1 : chainPrefix σ₀ (1 : Fin 3).castSucc = {0} := by decide
      rw [hp2, hp1]; norm_num [f, fZ]
    have hg02 : greedyVec f σ₀ 2 = 0 := by
      rw [show (2 : Fin 3) = σ₀ 2 from rfl, greedyVec_sigma]
      have hp3 : chainPrefix σ₀ (2 : Fin 3).succ = {0, 1, 2} := by decide
      have hp2 : chainPrefix σ₀ (2 : Fin 3).castSucc = {0, 1} := by decide
      rw [hp3, hp2]; norm_num [f, fZ]
    rw [hg00, hg01, hg02]; norm_num [s]
  have hval1 : ∑ e : Fin 3, s e * greedyVec f σ₁ e = 1 := by
    rw [Fin.sum_univ_three]
    have hg10 : greedyVec f σ₁ 0 = 0 := by
      rw [show (0 : Fin 3) = σ₁ 1 from by decide, greedyVec_sigma]
      have hp2 : chainPrefix σ₁ (1 : Fin 3).succ = {1, 0} := by decide
      have hp1 : chainPrefix σ₁ (1 : Fin 3).castSucc = {1} := by decide
      rw [hp2, hp1]; norm_num [f, fZ]
    have hg11 : greedyVec f σ₁ 1 = 1 := by
      rw [show (1 : Fin 3) = σ₁ 0 from by decide, greedyVec_sigma]
      have hp1 : chainPrefix σ₁ (0 : Fin 3).succ = {1} := by decide
      have hp0 : chainPrefix σ₁ (0 : Fin 3).castSucc = ∅ := by decide
      rw [hp1, hp0]; norm_num [f, fZ]
    have hg12 : greedyVec f σ₁ 2 = 0 := by
      rw [show (2 : Fin 3) = σ₁ 2 from by decide, greedyVec_sigma]
      have hp3 : chainPrefix σ₁ (2 : Fin 3).succ = {1, 0, 2} := by decide
      have hp2 : chainPrefix σ₁ (2 : Fin 3).castSucc = {1, 0} := by decide
      rw [hp3, hp2]; norm_num [f, fZ]
    rw [hg10, hg11, hg12]; norm_num [s]
  let σ₁' : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := (finCongr (Fintype.card_fin 3)).trans σ₁
  have hx1' : Antitone (x ∘ σ₁') := fun i j hij ↦
    hx1 (Fin.le_def.mpr (by simpa [σ₁'] using Fin.le_def.mp hij))
  have hs1' : ∀ i j, i ≤ j → x (σ₁' i) = x (σ₁' j) → s (σ₁' j) ≤ s (σ₁' i) :=
    fun i j hij heq ↦ hs1 _ _ (Fin.le_def.mpr (by simpa [σ₁'] using Fin.le_def.mp hij)) heq
  have hmax := isGreatest_subdifferential_greedyVec_of_tieBreak hf_poly.map_empty hf_poly.submodular
    hx1' hs1'
  rw [greedyVec_finCongr (Fintype.card_fin 3) f σ₁] at hmax
  refine ⟨f, x, s, σ₀, σ₁, hf_poly, hx0, hx1, hs1, hg₀_mem, hg₁_mem, ?_, hmax⟩
  linarith

/-- **Non-monotone Lipschitz and `ℓ₁`-bound sharpness witness on `Fin 2`**: for the normalized
non-monotone submodular function `f ∅ = 0`, `f {0} = 1`, `f {1} = -1`, `f {0, 1} = -1`, we have
`M := sup |f S| = 1`, the base-polyhedron point `![1, -2]` attains `∑ e, |s e| = 3 * M`, and
`|f Finset.univ| * ‖x - y‖ < |lovaszExtension f x.ofLp - lovaszExtension f y.ofLp|` for
`x = !₂[1, -2]`, `y = 0` (`√5 < 5`). -/
theorem exists_nonmonotone_lipschitz_sharpness_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ) (s : Fin 2 → ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧ ¬ Monotone f ∧
      Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|) = 1 ∧
      s ∈ basePolyhedron f ∧
      ∑ e : Fin 2, |s e| = 3 * Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|) ∧
      |f Finset.univ| * ‖x - y‖ < |lovaszExtension f x.ofLp - lovaszExtension f y.ofLp| := by
  let fZ : Finset (Fin 2) → ℤ := fun S ↦ if S = {0} then 1 else if S = ∅ then 0 else -1
  have hfZ_sub : TauCeti.IsSubmodular fZ := by rw [TauCeti.isSubmodular_def]; decide
  let f : Finset (Fin 2) → ℝ := fun S ↦ (fZ S : ℝ)
  have h0 : f ∅ = 0 := by simp [f, fZ]
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]; intro S T; dsimp only [f]
    exact_mod_cast hfZ_sub.apply S T
  have hf_not_mono : ¬ Monotone f := fun hm ↦ by
    have hle := hm (Finset.empty_subset ({1} : Finset (Fin 2)))
    have hne : ({1} : Finset (Fin 2)) ≠ {0} ∧ ({1} : Finset (Fin 2)) ≠ ∅ := by decide
    have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    simp [f, fZ, hne.1, hne.2, hne0] at hle; linarith
  have hM : Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |f S|) = 1 := by
    refine le_antisymm ((Finset.sup'_le_iff _ _).2 fun S _ ↦ ?_) ?_
    · have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
      by_cases h0s : S = {0} <;> by_cases h1s : S = ∅ <;> simp [f, fZ, h0s, h1s, hne0]
    · have h0_le := Finset.le_sup' (fun S : Finset (Fin 2) ↦ |f S|)
        (Finset.mem_univ ({0} : Finset _))
      simpa [f, fZ] using h0_le
  let sZ : Fin 2 → ℤ := ![1, -2]
  have hsZ_bp : sZ ∈ basePolyhedron fZ := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]; decide
  let s : Fin 2 → ℝ := ![1, -2]
  have hs_eq : s = fun e ↦ (sZ e : ℝ) := by ext e; fin_cases e <;> norm_num [s, sZ]
  have hs_bp : s ∈ basePolyhedron f := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff, hs_eq]
    refine ⟨fun S ↦ ?_, ?_⟩
    · dsimp only [f]; exact_mod_cast hsZ_bp.1 S
    · dsimp only [f]; exact_mod_cast hsZ_bp.2
  have hs_l1 : ∑ e : Fin 2, |s e| = 3 := by
    rw [Fin.sum_univ_two]; norm_num [s]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]
  have hx_anti : Antitone (x.ofLp ∘ Equiv.refl (Fin 2)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x]
  have hlov_x : lovaszExtension f x.ofLp = 5 := by
    rw [lovaszExtension_eq_sum_greedyVec f hx_anti, Fin.sum_univ_two]
    have hg0 : greedyVec f (Equiv.refl (Fin 2)) 0 = 1 := by
      rw [← Equiv.refl_apply 0, greedyVec_sigma]
      have hp1 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).succ = {0} := by decide
      have hp0 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).castSucc = ∅ := by decide
      rw [hp1, hp0]; norm_num [f, fZ]
    have hg1 : greedyVec f (Equiv.refl (Fin 2)) 1 = -2 := by
      rw [← Equiv.refl_apply 1, greedyVec_sigma]
      have hp2 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).succ = {0, 1} := by decide
      have hp1 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).castSucc = {0} := by decide
      have hne1 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
      have hne2 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
      rw [hp2, hp1]; norm_num [f, fZ, hne1, hne2]
    rw [hg0, hg1]; norm_num [x]
  have hnorm_x : ‖x - 0‖ = Real.sqrt 5 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [x]
  have huniv_abs : |f Finset.univ| = 1 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hne1 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    have hne2 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
    rw [huniv]; norm_num [f, fZ, hne1, hne2]
  have hsqrt5 : Real.sqrt 5 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨f, s, x, 0, h0, hf_sub, hf_not_mono, hM, hs_bp, by rw [hs_l1, hM]; norm_num, ?_⟩
  rw [huniv_abs, hnorm_x, hlov_x, WithLp.ofLp_zero, lovaszExtension_zero, sub_zero, one_mul]
  norm_num [hsqrt5]

/-- **Positive strict-submodularity witness for square-root weighted set cover**: on `Fin 2`
covering `Fin 3` via `U 0 = {0, 1}`, `U 1 = {1, 2}` and unit weights,
`S ↦ √(weightedSetCover U w S)` is a polymatroid rank function satisfying strict submodularity
`√3 < √2 + √2`. -/
theorem exists_strict_submodular_sqrt_weightedSetCover_fin_two :
    ∃ (U : Fin 2 → Finset (Fin 3)) (w : Fin 3 → ℝ),
      (∀ a, 0 ≤ w a) ∧
      IsPolymatroidFn (fun S ↦ Real.sqrt (weightedSetCover U w S)) ∧
      Real.sqrt (weightedSetCover U w ({0, 1} : Finset (Fin 2))) <
        Real.sqrt (weightedSetCover U w {0}) + Real.sqrt (weightedSetCover U w {1}) := by
  let U : Fin 2 → Finset (Fin 3) := fun e ↦ if e = 0 then {0, 1} else {1, 2}
  let w : Fin 3 → ℝ := fun _ ↦ 1
  have hw : ∀ a : Fin 3, 0 ≤ w a := fun _ ↦ by norm_num
  have hc0 : weightedSetCover U w {0} = 2 := by
    rw [weightedSetCover_singleton]
    have hU0 : U 0 = {0, 1} := by simp [U]
    rw [hU0, Finset.sum_pair (by decide)]
    norm_num [w]
  have hc1 : weightedSetCover U w {1} = 2 := by
    rw [weightedSetCover_singleton]
    have hU1 : U 1 = {1, 2} := by simp [U]
    rw [hU1, Finset.sum_pair (by decide)]
    norm_num [w]
  have hc01 : weightedSetCover U w ({0, 1} : Finset (Fin 2)) = 3 := by
    rw [weightedSetCover_def]
    have hU01 : (({0, 1} : Finset (Fin 2)).biUnion U) = {0, 1, 2} := by decide
    rw [hU01]; simp [w]
  have hlt : Real.sqrt 3 < Real.sqrt 2 + Real.sqrt 2 := by
    have h1 : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (Real.sqrt 2 + Real.sqrt 2) ^ 2 = 8 := by nlinarith [h2]
    have h4 : (2 : ℝ) < Real.sqrt 2 + Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, h3]
    have h5 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  refine ⟨U, w, hw, isPolymatroidFn_sqrt_weightedSetCover U hw, ?_⟩
  rwa [hc0, hc1, hc01]

end Witnesses

end Optimization

end
