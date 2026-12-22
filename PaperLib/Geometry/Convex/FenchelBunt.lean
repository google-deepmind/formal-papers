/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Carathéodory Number and the Fenchel–Bunt Theorem

This module develops (under standard Lean axioms) the general theory of the Carathéodory number of
a subset of a real vector space and proves the Fenchel–Bunt theorem, which improves Carathéodory's
bound by one for preconnected sets, together with affine-subspace extensions and sharpness
witnesses in every positive dimension.

## Main definitions

- `Convex.caratheodoryNumber`: extended-natural-number Carathéodory number of `S : Set E`.
- `Convex.stdSimplexVertices`: standard `(d + 1)`-vertex simplex family in
  `EuclideanSpace ℝ (Fin d)`.
- `Convex.axisSpider`: unit coordinate axis spider in `EuclideanSpace ℝ (Fin d)`.

## Main results

- `Convex.one_le_caratheodoryNumber`, `Convex.caratheodoryNumber_le_iff`,
  `Convex.caratheodoryNumber_le_coe_iff`, `Convex.caratheodoryNumber_empty`,
  `Convex.caratheodoryNumber_singleton`, `Convex.caratheodoryNumber_eq_one_iff_convex`,
  `Convex.caratheodoryNumber_image_affineMap_le`,
  `Convex.caratheodoryNumber_image_affineMap_of_injective`,
  `Convex.caratheodoryNumber_image_affineEquiv`, `Convex.caratheodoryNumber_le_finrank_add_one`:
  basic API, affine invariance, and Carathéodory's upper bound.
- `Convex.caratheodoryNumber_le_finrank_of_isPreconnected`,
  `Convex.caratheodoryNumber_le_finrank_of_isConnected`,
  `Convex.caratheodoryNumber_le_finrank_direction_of_isPreconnected`: Fenchel–Bunt theorem for
  preconnected and connected sets and its affine-subspace extension.
- `Convex.exists_affineSubspace_finrank_eq_of_card_le`: affine subspace extension for finite sets
  of bounded cardinality.
- `Convex.caratheodoryNumber_range_eq_of_affineIndependent`,
  `Convex.affineIndependent_stdSimplexVertices`,
  `Convex.caratheodoryNumber_range_stdSimplexVertices`, `Convex.zero_mem_axisSpider`,
  `Convex.starConvex_zero_axisSpider`, `Convex.isPathConnected_axisSpider`,
  `Convex.caratheodoryNumber_axisSpider_eq`: sharpness witnesses for Carathéodory's theorem and
  the Fenchel–Bunt theorem.

## References

- W. Fenchel, *Über Krümmung und Windung geschlossener Raumkurven*, Math. Ann. 101 (1929),
  238–252.
- L. N. H. Bunt, *Bijdrage tot de theorie der convexe puntverzamelingen*, PhD thesis,
  Rijksuniversiteit Groningen, 1934.
- O. Hanner and H. Rådström, *A generalization of a theorem of Fenchel*, Proc. Amer. Math. Soc.
  2 (1951), 589–593.
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, Princeton University
  Press, 1970, §17, doi:10.1515/9781400873173.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Encyclopedia of Mathematics
  and its Applications 151, Cambridge University Press, 2014, §1.1,
  doi:10.1017/CBO9781139003858.
* Beatrice Maier, Tim Netzer, *A Note on the Carathéodory Number of the Joint Numerical Range*,
  arXiv:2409.04444 (2024) (source licensed under CC BY 4.0).

## Tags

Carathéodory number, Fenchel–Bunt theorem, convex hull, preconnected set, affine subspace
-/

public section

open Set Finset

namespace Convex

/-! ### Carathéodory Number and Basic API -/

section CaratheodoryNumber

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *Carathéodory number* of a subset `S ⊆ E` is the least `n ∈ ℕ∞` with `1 ≤ n` such that
every point in `convexHull ℝ S` lies in `convexHull ℝ (T : Set E)` for some finite subset
`T ⊆ S` with `(T.card : ℕ∞) ≤ n`. -/
@[expose]
noncomputable def caratheodoryNumber (S : Set E) : ℕ∞ :=
  sInf {n : ℕ∞ | 1 ≤ n ∧ ∀ x ∈ convexHull ℝ S,
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ (T.card : ℕ∞) ≤ n ∧ x ∈ convexHull ℝ (T : Set E)}

/-- Definitional unfolding of `Convex.caratheodoryNumber`. -/
theorem caratheodoryNumber_def (S : Set E) :
    caratheodoryNumber S = sInf {n : ℕ∞ | 1 ≤ n ∧ ∀ x ∈ convexHull ℝ S,
      ∃ T : Finset E, (T : Set E) ⊆ S ∧ (T.card : ℕ∞) ≤ n ∧ x ∈ convexHull ℝ (T : Set E)} :=
  rfl

/-- The Carathéodory number of any subset `S ⊆ E` is at least `1`. -/
theorem one_le_caratheodoryNumber (S : Set E) : 1 ≤ caratheodoryNumber S :=
  le_sInf fun _ hn ↦ hn.1

private lemma caratheodoryNumber_mem_set (S : Set E) :
    1 ≤ caratheodoryNumber S ∧ ∀ x ∈ convexHull ℝ S,
      ∃ T : Finset E, (T : Set E) ⊆ S ∧ (T.card : ℕ∞) ≤ caratheodoryNumber S ∧
        x ∈ convexHull ℝ (T : Set E) := by
  let A : Set ℕ∞ := {n : ℕ∞ | 1 ≤ n ∧ ∀ x ∈ convexHull ℝ S,
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ (T.card : ℕ∞) ≤ n ∧ x ∈ convexHull ℝ (T : Set E)}
  have htop : (⊤ : ℕ∞) ∈ A := by
    refine ⟨le_top, fun x hx ↦ ?_⟩
    rw [convexHull_eq_union_convexHull_finite_subsets] at hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨T, hTS, hxT⟩ := hx
    exact ⟨T, hTS, le_top, hxT⟩
  exact csInf_mem ⟨⊤, htop⟩

/-- Upper-bound characterization of `Convex.caratheodoryNumber` in `ℕ∞` for any `1 ≤ n`. -/
theorem caratheodoryNumber_le_iff {S : Set E} {n : ℕ∞} (hn : 1 ≤ n) :
    caratheodoryNumber S ≤ n ↔ ∀ x ∈ convexHull ℝ S,
      ∃ T : Finset E, (T : Set E) ⊆ S ∧ (T.card : ℕ∞) ≤ n ∧ x ∈ convexHull ℝ (T : Set E) := by
  refine ⟨fun hle x hx ↦ ?_, fun h ↦ sInf_le ⟨hn, h⟩⟩
  obtain ⟨T, hTS, hTcard, hxT⟩ := (caratheodoryNumber_mem_set S).2 x hx
  exact ⟨T, hTS, hTcard.trans hle, hxT⟩

/-- Finite upper-bound characterization of `Convex.caratheodoryNumber` for `n : ℕ` with
`1 ≤ n`. -/
theorem caratheodoryNumber_le_coe_iff {S : Set E} {n : ℕ} (hn : 1 ≤ n) :
    caratheodoryNumber S ≤ (n : ℕ∞) ↔ ∀ x ∈ convexHull ℝ S,
      ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ n ∧ x ∈ convexHull ℝ (T : Set E) := by
  rw [caratheodoryNumber_le_iff (Nat.one_le_cast.mpr hn)]
  simp only [Nat.cast_le]

/-- The Carathéodory number of the empty set is `1`. -/
@[simp]
theorem caratheodoryNumber_empty : caratheodoryNumber (∅ : Set E) = 1 :=
  le_antisymm ((caratheodoryNumber_le_coe_iff le_rfl).mpr fun x hx ↦ by simp at hx)
    (one_le_caratheodoryNumber ∅)

/-- The Carathéodory number of a singleton is `1`. -/
@[simp]
theorem caratheodoryNumber_singleton (x : E) : caratheodoryNumber ({x} : Set E) = 1 :=
  le_antisymm
    ((caratheodoryNumber_le_coe_iff le_rfl).mpr fun y hy ↦
      ⟨{x}, by simp, by simp, by simpa using hy⟩)
    (one_le_caratheodoryNumber {x})

/-- A subset `S ⊆ E` has Carathéodory number `1` if and only if `S` is convex. -/
theorem caratheodoryNumber_eq_one_iff_convex {S : Set E} :
    caratheodoryNumber S = 1 ↔ Convex ℝ S := by
  refine ⟨fun h ↦ ?_, fun hS ↦ le_antisymm ?_ (one_le_caratheodoryNumber S)⟩
  · have hsub : convexHull ℝ S ⊆ S := by
      intro x hx
      obtain ⟨T, hTS, hTcard, hxT⟩ :=
        (caratheodoryNumber_le_coe_iff le_rfl).mp h.le x hx
      have hTne : T.Nonempty := by
        rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
        exact ⟨x, hxT⟩
      have hcard1 : T.card = 1 := le_antisymm hTcard (Finset.one_le_card.mpr hTne)
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hyx : x = y := by simpa using hxT
      exact hyx ▸ hTS (by simp)
    rw [← convexHull_eq_self]
    exact Subset.antisymm hsub (subset_convexHull ℝ S)
  · refine (caratheodoryNumber_le_coe_iff le_rfl).mpr fun x hx ↦ ?_
    rw [hS.convexHull_eq] at hx
    exact ⟨{x}, by simpa using hx, by simp, by simp⟩

/-- Any affine map cannot increase the Carathéodory number of a set. -/
theorem caratheodoryNumber_image_affineMap_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (S : Set E) : caratheodoryNumber (f '' S) ≤ caratheodoryNumber S := by
  classical
  refine (caratheodoryNumber_le_iff (one_le_caratheodoryNumber S)).mpr fun y hy ↦ ?_
  rw [← AffineMap.image_convexHull] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨T, hTS, hTcard, hxT⟩ :=
    (caratheodoryNumber_le_iff (one_le_caratheodoryNumber S)).mp le_rfl x hx
  refine ⟨T.image f, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact image_mono hTS
  · exact le_trans (Nat.cast_le.mpr Finset.card_image_le) hTcard
  · rw [Finset.coe_image, ← AffineMap.image_convexHull]
    exact mem_image_of_mem f hxT

/-- Injective affine maps preserve the Carathéodory number. -/
theorem caratheodoryNumber_image_affineMap_of_injective {F : Type*} [AddCommGroup F] [Module ℝ F]
    {f : E →ᵃ[ℝ] F} (hf : Function.Injective f) (S : Set E) :
    caratheodoryNumber (f '' S) = caratheodoryNumber S := by
  classical
  refine le_antisymm (caratheodoryNumber_image_affineMap_le f S) ?_
  refine (caratheodoryNumber_le_iff (one_le_caratheodoryNumber (f '' S))).mpr fun x hx ↦ ?_
  have hfx : f x ∈ convexHull ℝ (f '' S) := by
    rw [← AffineMap.image_convexHull]
    exact mem_image_of_mem f hx
  obtain ⟨T', hT'S, hT'card, hfxT'⟩ :=
    (caratheodoryNumber_le_iff (one_le_caratheodoryNumber (f '' S))).mp le_rfl (f x) hfx
  let T : Finset E := T'.preimage f (hf.injOn)
  have hTS : (T : Set E) ⊆ S := fun y hy ↦ by
    have hfy : f y ∈ (T' : Set F) := Finset.mem_preimage.mp hy
    obtain ⟨s, hsS, hfs⟩ := hT'S hfy
    exact hf hfs ▸ hsS
  have hT_img : T.image f = T' := by
    ext z
    simp only [Finset.mem_image, Finset.mem_preimage, T]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, _, rfl⟩ := hT'S hz
      exact ⟨y, hz, rfl⟩
  have hTcard : (T.card : ℕ∞) ≤ caratheodoryNumber (f '' S) := by
    rwa [← Finset.card_image_of_injective T hf, hT_img]
  have hxT : x ∈ convexHull ℝ (T : Set E) := by
    rw [← hT_img, Finset.coe_image, ← AffineMap.image_convexHull] at hfxT'
    obtain ⟨x₀, hx₀, hfx₀⟩ := hfxT'
    exact hf hfx₀ ▸ hx₀
  exact ⟨T, hTS, hTcard, hxT⟩

/-- Affine equivalences preserve the Carathéodory number. -/
@[simp]
theorem caratheodoryNumber_image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (S : Set E) : caratheodoryNumber (e '' S) = caratheodoryNumber S :=
  caratheodoryNumber_image_affineMap_of_injective (f := e.toAffineMap) e.injective S

/-- **Carathéodory's theorem**: in a finite-dimensional real vector space `E`, every subset `S` has
`caratheodoryNumber S ≤ Module.finrank ℝ E + 1`. -/
theorem caratheodoryNumber_le_finrank_add_one [FiniteDimensional ℝ E] (S : Set E) :
    caratheodoryNumber S ≤ (Module.finrank ℝ E + 1 : ℕ) := by
  refine (caratheodoryNumber_le_coe_iff (Nat.le_add_left 1 _)).mpr fun x hx ↦ ?_
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨T, hTS, hTaff, hxT⟩ := hx
  have hcard : T.card ≤ Module.finrank ℝ E + 1 := by
    have h1 : Fintype.card T ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → E))) + 1 :=
      hTaff.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    exact h1.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨T, hTS, hcard, hxT⟩

end CaratheodoryNumber

/-! ### Fenchel–Bunt Theorem -/

section FenchelBunt

private lemma exists_finset_card_le_of_not_mem_iUnion_fenchel {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (hdim : 1 ≤ Module.finrank ℝ E) (hcard : Fintype.card ι = Module.finrank ℝ E + 1)
    {S : Set E} (b : AffineBasis ι ℝ E) {w : ι → ℝ} (hb_sub : Set.range b ⊆ S)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {p : E} (hbp : ∑ i, w i • b i = p)
    (hno : ∀ T : Finset E, (T : Set E) ⊆ S → T.card ≤ Module.finrank ℝ E →
      p ∉ convexHull ℝ (T : Set E)) :
    S ⊆ ⋃ i : ι, {y : E | ∀ j : ι, j ≠ i → b.coord j y / w j < b.coord i y / w i} := by
  classical
  let d := Module.finrank ℝ E
  let ℓ : ι → E →ᵃ[ℝ] ℝ := fun i ↦ b.coord i
  have hι_ne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro y hyS
  by_contra hy_not
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_forall, not_lt] at hy_not
  -- Step 1: Show the maximum scaled barycentric ratio `m = max_k (ℓ_k(y) / w_k)` exceeds `1`.
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ ℓ k y / w k)
  have hm_ge_one : 1 ≤ m := by
    calc (1 : ℝ) = ∑ k : ι, ℓ k y := (b.sum_coord_apply_eq_one y).symm
      _ = ∑ k : ι, w k * (ℓ k y / w k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact (mul_div_cancel₀ _ (hw_pos k).ne').symm
      _ ≤ ∑ k : ι, w k * m := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ℓ j y / w j) (Finset.mem_univ k))
            (hw_pos k).le
      _ = (∑ k : ι, w k) * m := (Finset.sum_mul _ _ _).symm
      _ = m := by rw [hw_sum, one_mul]
  have hm_gt_one : 1 < m := by
    refine lt_of_le_of_ne hm_ge_one (fun hm1 ↦ ?_)
    have hle : ∀ k : ι, ℓ k y ≤ w k := fun k ↦ by
      have hk : ℓ k y / w k ≤ m := Finset.le_sup' (fun j ↦ ℓ j y / w j) (Finset.mem_univ k)
      rw [← hm1] at hk
      exact (div_le_one (hw_pos k)).mp hk
    have hsub0 : ∀ k : ι, w k - ℓ k y = 0 := by
      have hsum0 : ∑ k : ι, (w k - ℓ k y) = 0 := by
        rw [Finset.sum_sub_distrib, hw_sum, b.sum_coord_apply_eq_one y, sub_self]
      exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hle j))).mp
        hsum0 k (Finset.mem_univ k)
    have hyp : y = p := by
      calc y = ∑ k : ι, ℓ k y • b k := (b.linear_combination_coord_eq_self y).symm
        _ = ∑ k : ι, w k • b k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sub_eq_zero.mp (hsub0 k)]
        _ = p := hbp
    exact hno {y} (by simpa using hyS) (by simpa using hdim) (hyp ▸ subset_convexHull ℝ _ (by simp))
  -- Step 2: Pick two distinct maximizing indices `i₁ ≠ i₂` using `y ∉ ⋃ i, O_i`.
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt_one
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : ι ↦ ℓ k y / w k)
  change m = ℓ i₁ y / w i₁ at hi₁
  obtain ⟨i₂, hi₂₁, hi₂_ge⟩ := hy_not i₁
  have hi₂_ge' : m ≤ ℓ i₂ y / w i₂ := hi₁.symm ▸ hi₂_ge
  have hi₂_eq : ℓ i₂ y / w i₂ = m :=
    le_antisymm (Finset.le_sup' (fun j ↦ ℓ j y / w j) (Finset.mem_univ i₂)) hi₂_ge'
  -- Step 3: Express `p` as a convex combination of `y` and `(b k)` for `k ∈ ι \ {i₁, i₂}`.
  let J : Finset ι := (Finset.univ.erase i₁).erase i₂
  let c : ι → ℝ := fun k ↦ w k - ℓ k y / m
  have hc_nonneg : ∀ k : ι, 0 ≤ c k := fun k ↦ by
    have hk : ℓ k y / w k ≤ m := Finset.le_sup' (fun j ↦ ℓ j y / w j) (Finset.mem_univ k)
    have hmul : ℓ k y ≤ m * w k := (div_le_iff₀ (hw_pos k)).mp hk
    exact sub_nonneg.mpr ((div_le_iff₀ hm_pos).mpr (mul_comm m (w k) ▸ hmul))
  have hc_zero_of : ∀ {k : ι}, ℓ k y / w k = m → c k = 0 := fun {k} hk ↦ by
    have hmul : ℓ k y = m * w k := (div_eq_iff (hw_pos k).ne').mp hk
    have hdiv : ℓ k y / m = w k := (div_eq_iff hm_pos.ne').mpr (hmul.trans (mul_comm m (w k)))
    dsimp [c]
    rw [hdiv, sub_self]
  have hnotJ_zero : ∀ k ∈ Finset.univ, k ∉ J → c k = 0 := fun k _ hkJ ↦ by
    have hcases : k = i₂ ∨ k = i₁ := by
      by_contra hnot
      push Not at hnot
      exact hkJ (Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_univ k⟩⟩)
    rcases hcases with rfl | rfl
    · exact hc_zero_of hi₂_eq
    · exact hc_zero_of hi₁.symm
  have hsum_c : ∑ k ∈ J, c k = 1 - 1 / m := by
    rw [Finset.sum_subset (Finset.subset_univ J) hnotJ_zero]
    simp only [c, ℓ, Finset.sum_sub_distrib, hw_sum, ← Finset.sum_div,
      b.sum_coord_apply_eq_one y]
  have hp_eq : (1 / m) • y + ∑ k ∈ J, c k • b k = p := by
    have hy_lin : y = ∑ k : ι, ℓ k y • b k := (b.linear_combination_coord_eq_self y).symm
    have hJ_sum : ∑ k ∈ J, c k • b k = ∑ k : ι, c k • b k :=
      Finset.sum_subset (Finset.subset_univ J) fun k hk hkJ ↦ by simp [hnotJ_zero k hk hkJ]
    rw [hJ_sum, hy_lin, Finset.smul_sum, ← Finset.sum_add_distrib]
    rw [← hbp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    dsimp [c]
    ring
  -- Step 4: Contradict `hno` with `T = insert y (J.image b)` of cardinality `≤ d`.
  let T : Finset E := insert y (J.image b)
  have hTS : (T : Set E) ⊆ S := by
    intro u hu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huJ
    · exact hyS
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huJ
      exact hb_sub (mem_range_self k)
  have hpT : p ∈ convexHull ℝ (T : Set E) := by
    refine mem_convexHull_of_exists_fintype (ι := Option J)
      (fun o ↦ Option.elim o (1 / m) fun k ↦ c k.val)
      (fun o ↦ Option.elim o y fun k ↦ b k.val) ?_ ?_ ?_ ?_
    · rintro (_ | k)
      · exact (one_div_pos.mpr hm_pos).le
      · exact hc_nonneg k.val
    · rw [Fintype.sum_option]
      dsimp only [Option.elim]
      rw [Finset.sum_coe_sort J c, hsum_c]
      ring
    · rintro (_ | k)
      · exact Finset.mem_coe.mpr (Finset.mem_insert_self y _)
      · exact Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b k.property))
    · rw [Fintype.sum_option]
      dsimp only [Option.elim]
      rw [Finset.sum_coe_sort J (fun k ↦ c k • b k), hp_eq]
  have hTcard : T.card ≤ d := by
    have hJcard : J.card = d - 1 := by
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi₂₁, Finset.mem_univ i₂⟩
      rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
        Finset.card_univ, hcard]
      omega
    calc T.card ≤ (J.image b).card + 1 := Finset.card_insert_le y (J.image b)
      _ ≤ J.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = d := by rw [hJcard]; omega
  exact hno T hTS hTcard hpT

/-- **Fenchel–Bunt theorem**: if `S` is a preconnected subset of a finite-dimensional real normed
vector space `E` with `1 ≤ Module.finrank ℝ E`, then `caratheodoryNumber S ≤ Module.finrank ℝ E`.
-/
theorem caratheodoryNumber_le_finrank_of_isPreconnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsPreconnected S) : caratheodoryNumber S ≤ (Module.finrank ℝ E : ℕ) := by
  classical
  refine (caratheodoryNumber_le_coe_iff hdim).mpr fun p hp ↦ ?_
  by_contra hno
  push Not at hno
  obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hzp⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp
  have hp_img : p ∈ convexHull ℝ ((Finset.univ.image z : Finset E) : Set E) :=
    mem_convexHull_of_exists_fintype w z (fun i ↦ (hw_pos i).le) hw_sum
      (fun i ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i))) hzp
  have hcard_gt : Module.finrank ℝ E < (Finset.univ.image z).card := by
    by_contra hle
    exact hno (Finset.univ.image z) (by simpa using hz_sub) (not_lt.mp hle) hp_img
  have hcard_img : (Finset.univ.image z).card = Fintype.card ι :=
    (Finset.card_image_of_injective _ hz_aff.injective).trans Finset.card_univ
  have hcard : Fintype.card ι = Module.finrank ℝ E + 1 :=
    le_antisymm (hz_aff.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)) (by omega)
  let b : AffineBasis ι ℝ E :=
    ⟨z, hz_aff, hz_aff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard⟩
  let O : ι → Set E := fun i ↦
    {y : E | ∀ j : ι, j ≠ i → b.coord j y / w j < b.coord i y / w i}
  have hO_open : ∀ i : ι, IsOpen (O i) := fun i ↦ by
    have hO_eq :
        O i = ⋂ j : {j : ι // j ≠ i}, {y : E | b.coord j.val y / w j.val < b.coord i y / w i} := by
      ext y
      simp [O]
    rw [hO_eq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((b.coord j.val).continuous_of_finiteDimensional.div_const _)
        ((b.coord i).continuous_of_finiteDimensional.div_const _)
  have hO_disj : ∀ i j : ι, i ≠ j → Disjoint (O i) (O j) := fun i j hij ↦
    Set.disjoint_left.mpr fun y hyi hyj ↦
      lt_asymm (hyi j hij.symm) (hyj i hij)
  have hz_mem_O : ∀ i : ι, z i ∈ O i := fun i j hji ↦ by
    have h1 : b.coord j (z i) = 0 := b.coord_apply_ne hji
    have h2 : b.coord i (z i) = 1 := b.coord_apply_eq i
    rw [h1, h2, zero_div]
    exact one_div_pos.mpr (hw_pos i)
  have hS_cover : S ⊆ ⋃ i : ι, O i :=
    exists_finset_card_le_of_not_mem_iUnion_fenchel hdim hcard b hz_sub hw_pos hw_sum hzp hno
  obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let V : Set E := ⋃ j : {j : ι // j ≠ i₀}, O j.val
  have hV_open : IsOpen V := isOpen_iUnion fun j ↦ hO_open j.val
  have hdisj : Disjoint (O i₀) V :=
    Set.disjoint_iUnion_right.mpr fun j ↦ hO_disj i₀ j.val j.property.symm
  have hsubUV : S ⊆ O i₀ ∪ V := fun y hyS ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS_cover hyS)
    by_cases hii₀ : i = i₀
    · exact Or.inl (hii₀ ▸ hi)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hii₀⟩, hi⟩)
  have hSO : S ⊆ O i₀ := hS.subset_left_of_subset_union (hO_open i₀) hV_open hdisj hsubUV
    ⟨z i₀, hz_sub (mem_range_self i₀), hz_mem_O i₀⟩
  exact Set.disjoint_left.mp (hO_disj i₀ i₁ hi₀₁) (hSO (hz_sub (mem_range_self i₁))) (hz_mem_O i₁)

/-- Connected version of the **Fenchel–Bunt theorem**: if `S` is a connected subset of a
finite-dimensional real normed vector space `E` with `1 ≤ Module.finrank ℝ E`, then
`caratheodoryNumber S ≤ Module.finrank ℝ E`. -/
theorem caratheodoryNumber_le_finrank_of_isConnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsConnected S) : caratheodoryNumber S ≤ (Module.finrank ℝ E : ℕ) :=
  caratheodoryNumber_le_finrank_of_isPreconnected hdim hS.isPreconnected

/-- Affine-subspace version of the **Fenchel–Bunt theorem**: in any real normed space `E`, if `S`
is a preconnected subset contained in an affine subspace `P` whose direction satisfies
`1 ≤ Module.finrank ℝ P.direction`, then `caratheodoryNumber S ≤ Module.finrank ℝ P.direction`. -/
theorem caratheodoryNumber_le_finrank_direction_of_isPreconnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : AffineSubspace ℝ E}
    (hP : 1 ≤ Module.finrank ℝ P.direction) {S : Set E} (hSP : S ⊆ P)
    (hS : IsPreconnected S) : caratheodoryNumber S ≤ (Module.finrank ℝ P.direction : ℕ) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀S⟩
  · simpa using hP
  have : FiniteDimensional ℝ P.direction := .of_finrank_pos hP
  have hp₀P : p₀ ∈ P := hSP hp₀S
  let f : P.direction →ᵃ[ℝ] E :=
    (AffineEquiv.constVAdd ℝ E p₀).toAffineMap.comp P.direction.subtype.toAffineMap
  have hf_apply (v : P.direction) : f v = p₀ + (v : E) := by
    simp [f, vadd_eq_add]
  have hf_inj : Function.Injective f :=
    (AffineEquiv.constVAdd ℝ E p₀).injective.comp Subtype.val_injective
  have hf_emb : Topology.IsClosedEmbedding f := by
    have hf_fun : (f : P.direction → E) = (Homeomorph.addLeft p₀) ∘ Subtype.val := by
      ext v
      exact hf_apply v
    rw [hf_fun]
    exact (Homeomorph.addLeft p₀).isClosedEmbedding.comp
      P.direction.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  have hf_range : Set.range f = (P : Set E) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hf_apply, add_comm, ← vadd_eq_add]
      exact P.vadd_mem_of_mem_direction v.property hp₀P
    · intro hxP
      refine ⟨⟨x -ᵥ p₀, P.vsub_mem_direction hxP hp₀P⟩, ?_⟩
      simp [hf_apply, vsub_eq_sub]
  have hS_sub_range : S ⊆ Set.range f := hSP.trans hf_range.symm.subset
  have hS'_pre : IsPreconnected (f ⁻¹' S) :=
    hS.preimage_of_isClosedMap hf_inj hf_emb.isClosedMap hS_sub_range
  have himg : f '' (f ⁻¹' S) = S := Set.image_preimage_eq_iff.mpr hS_sub_range
  rw [← himg, caratheodoryNumber_image_affineMap_of_injective hf_inj]
  exact caratheodoryNumber_le_finrank_of_isPreconnected hP hS'_pre

end FenchelBunt

/-! ### Affine Subspace Extension Helper -/

section AffineExtension

/-- Every nonempty finite subset `T` of a finite-dimensional real vector space `E` with
`T.card ≤ k + 1` and `k ≤ Module.finrank ℝ E` lies in a nonempty affine subspace `P` with
`Module.finrank ℝ P.direction = k`. -/
theorem exists_affineSubspace_finrank_eq_of_card_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≤ Module.finrank ℝ E) {T : Finset E}
    (hT : T.Nonempty) (hcard : T.card ≤ k + 1) :
    ∃ P : AffineSubspace ℝ E,
      (T : Set E) ⊆ P ∧ (P : Set E).Nonempty ∧ Module.finrank ℝ P.direction = k := by
  classical
  obtain ⟨p₀, hp₀⟩ := hT
  let U : Submodule ℝ E := vectorSpan ℝ (T : Set E)
  have hU_fin : Module.finrank ℝ U ≤ k := by
    have hspan : U = Submodule.span ℝ ((T.erase p₀).image (· -ᵥ p₀) : Set E) := by
      simpa [U, Finset.coe_image] using vectorSpan_eq_span_vsub_finset_right_ne ℝ hp₀
    have hle : Module.finrank ℝ U ≤ ((T.erase p₀).image (· -ᵥ p₀)).card := by
      rw [hspan]
      exact finrank_span_finset_le_card _
    have hcard_erase : ((T.erase p₀).image (· -ᵥ p₀)).card ≤ k := by
      calc ((T.erase p₀).image (· -ᵥ p₀)).card ≤ (T.erase p₀).card := Finset.card_image_le
        _ = T.card - 1 := Finset.card_erase_of_mem hp₀
        _ ≤ k := Nat.sub_le_of_le_add (by omega)
    exact hle.trans hcard_erase
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  have hUQ_sum : Module.finrank ℝ U + Module.finrank ℝ Q = Module.finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hQ
  let r : ℕ := k - Module.finrank ℝ U
  have hr_le : r ≤ Module.finrank ℝ Q := by omega
  let bQ := Module.finBasis ℝ Q
  let v : Fin r → E := fun j ↦ (bQ (Fin.castLE hr_le j) : E)
  let SQ : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hv_lin : LinearIndependent ℝ v :=
    (bQ.linearIndependent.comp _ (Fin.castLE_injective hr_le)).map' Q.subtype Q.ker_subtype
  have hSQ_fin : Module.finrank ℝ SQ = r := by
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hSQ_le : SQ ≤ Q := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (bQ _).property)
  have hdisj : Disjoint U SQ := hQ.disjoint.mono_right hSQ_le
  let W : Submodule ℝ E := U ⊔ SQ
  have hW_fin : Module.finrank ℝ W = k := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U SQ
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hSQ_fin] at hadd
    change Module.finrank ℝ W = Module.finrank ℝ U + r at hadd
    dsimp [r] at hadd
    omega
  refine ⟨AffineSubspace.mk' p₀ W, ?_, ⟨p₀, AffineSubspace.self_mem_mk' p₀ W⟩, ?_⟩
  · intro t ht
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    exact (le_sup_left : U ≤ W)
      (vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr hp₀))
  · rw [AffineSubspace.direction_mk', hW_fin]

end AffineExtension

/-! ### Sharpness and Non-Vacuity Witnesses -/

section SharpnessWitnesses

/-- Sharpness of Carathéodory's theorem for affinely independent families: if `v : Fin (d + 1) → E`
is affinely independent in a real normed space `E`, then `caratheodoryNumber (Set.range v) = d + 1`.
-/
theorem caratheodoryNumber_range_eq_of_affineIndependent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v) :
    caratheodoryNumber (Set.range v) = (d + 1 : ℕ) := by
  classical
  refine le_antisymm ?_ ?_
  · refine (caratheodoryNumber_le_coe_iff (Nat.le_add_left 1 d)).mpr fun x hx ↦ ?_
    refine ⟨Finset.univ.image v, by simp, ?_, by simpa using hx⟩
    exact Finset.card_image_le.trans (by simp)
  · by_contra hlt
    push Not at hlt
    have hle : caratheodoryNumber (Set.range v) ≤ (d : ℕ) := by
      have h1 := one_le_caratheodoryNumber (Set.range v)
      cases hcar : caratheodoryNumber (Set.range v) with
      | top => simp [hcar] at hlt
      | coe n =>
        rw [hcar] at hlt
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
    have hd : 1 ≤ d := by
      have h1 := (one_le_caratheodoryNumber (Set.range v)).trans hle
      exact Nat.cast_le.mp h1
    have hx_int : Finset.univ.centroid ℝ v ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range v)) :=
      hv.centroid_mem_intrinsicInterior_convexHull
    have hx_hull : Finset.univ.centroid ℝ v ∈ convexHull ℝ (Set.range v) :=
      intrinsicInterior_subset hx_int
    obtain ⟨T, hTv, hTcard, hxT⟩ := (caratheodoryNumber_le_coe_iff hd).mp hle _ hx_hull
    let s : Set (Fin (d + 1)) := v ⁻¹' (T : Set E)
    have hTs : (T : Set E) ⊆ v '' s := fun y hy ↦ by
      obtain ⟨i, rfl⟩ := hTv hy
      exact ⟨i, hy, rfl⟩
    have huniv : s = Set.univ :=
      hv.eq_univ_of_mem_intrinsicInterior_convexHull hx_int (convexHull_mono hTs hxT)
    have himg_sub : Finset.univ.image v ⊆ T := fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      have hi : i ∈ s := huniv ▸ trivial
      exact hi
    have hcard_le : d + 1 ≤ T.card := by
      calc d + 1 = (Finset.univ.image v).card :=
            ((Finset.card_image_of_injective _ hv.injective).trans
              (Finset.card_univ.trans (Fintype.card_fin (d + 1)))).symm
        _ ≤ T.card := Finset.card_le_card himg_sub
    omega

/-- The standard `(d + 1)`-vertex simplex family in `EuclideanSpace ℝ (Fin d)` consisting of `0`
and the `d` standard basis vectors `EuclideanSpace.single i 1`. -/
@[expose]
noncomputable def stdSimplexVertices (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `Convex.stdSimplexVertices`. -/
theorem stdSimplexVertices_def (d : ℕ) :
    stdSimplexVertices d = Fin.cases 0 (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- The `0`-th vertex of `Convex.stdSimplexVertices` is `0`. -/
@[simp, grind =]
theorem stdSimplexVertices_zero (d : ℕ) : stdSimplexVertices d 0 = 0 :=
  rfl

/-- The `(i + 1)`-st vertex of `Convex.stdSimplexVertices` is the `i`-th standard basis vector. -/
@[simp, grind =]
theorem stdSimplexVertices_succ (d : ℕ) (i : Fin d) :
    stdSimplexVertices d i.succ = EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- The standard simplex vertices `Convex.stdSimplexVertices d` are affinely independent in
`EuclideanSpace ℝ (Fin d)`. -/
theorem affineIndependent_stdSimplexVertices (d : ℕ) :
    AffineIndependent ℝ (stdSimplexVertices d) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (stdSimplexVertices d) 0]
  have hlin : LinearIndependent ℝ (fun i : Fin d ↦ stdSimplexVertices d i.succ - 0) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hgi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hg
    simpa [Pi.single_apply] using hgi
  have hcomp :
      (fun i : Fin d ↦ stdSimplexVertices d i.succ - 0) =
        (fun i : {j : Fin (d + 1) // j ≠ 0} ↦
          stdSimplexVertices d i.val -ᵥ stdSimplexVertices d 0) ∘ finSuccAboveEquiv 0 := by
    ext i
    simp [vsub_eq_sub, finSuccAboveEquiv_apply]
  rw [hcomp, linearIndependent_equiv] at hlin
  exact hlin

/-- The standard simplex vertex set in `EuclideanSpace ℝ (Fin d)` has Carathéodory number `d + 1`.
-/
theorem caratheodoryNumber_range_stdSimplexVertices (d : ℕ) :
    caratheodoryNumber (Set.range (stdSimplexVertices d)) = (d + 1 : ℕ) :=
  caratheodoryNumber_range_eq_of_affineIndependent (affineIndependent_stdSimplexVertices d)

/-- The unit coordinate spider in `EuclideanSpace ℝ (Fin d)`, formed by the union of the `d` closed
unit coordinate segments `[0, eᵢ]`. -/
@[expose]
noncomputable def axisSpider (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i : Fin d, (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) '' Set.Icc 0 1

/-- Definitional unfolding of `Convex.axisSpider`. -/
theorem axisSpider_def (d : ℕ) :
    axisSpider d =
      ⋃ i : Fin d, (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) '' Set.Icc 0 1 :=
  rfl

/-- Membership characterization for `Convex.axisSpider`. -/
@[simp, grind =]
theorem mem_axisSpider_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ axisSpider d ↔
      ∃ (i : Fin d) (t : ℝ), t ∈ Set.Icc 0 1 ∧ t • EuclideanSpace.single i (1 : ℝ) = x := by
  simp [axisSpider_def]

/-- For `1 ≤ d`, the origin belongs to `Convex.axisSpider d`. -/
theorem zero_mem_axisSpider {d : ℕ} (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ axisSpider d :=
  mem_axisSpider_iff.mpr ⟨⟨0, hd⟩, 0, by simp, zero_smul ℝ _⟩

/-- For every `d : ℕ`, `Convex.axisSpider d` is star-convex at `0`. -/
theorem starConvex_zero_axisSpider (d : ℕ) : StarConvex ℝ 0 (axisSpider d) := by
  intro y hy a b ha hb hab
  obtain ⟨i, t, ht, rfl⟩ := mem_axisSpider_iff.mp hy
  refine mem_axisSpider_iff.mpr ⟨i, b * t, ⟨mul_nonneg hb ht.1, ?_⟩, ?_⟩
  · nlinarith [ht.1, ht.2]
  · rw [smul_zero, zero_add, smul_smul]

/-- For `1 ≤ d`, `Convex.axisSpider d` is path-connected. -/
theorem isPathConnected_axisSpider {d : ℕ} (hd : 1 ≤ d) : IsPathConnected (axisSpider d) :=
  (starConvex_zero_axisSpider d).isPathConnected (zero_mem_axisSpider hd)

/-- **Sharpness of Fenchel–Bunt**: for every `1 ≤ d`, the path-connected set `Convex.axisSpider d`
in `EuclideanSpace ℝ (Fin d)` has `caratheodoryNumber (axisSpider d) = d`. -/
theorem caratheodoryNumber_axisSpider_eq {d : ℕ} (hd : 1 ≤ d) :
    caratheodoryNumber (axisSpider d) = (d : ℕ) := by
  classical
  have hupper : caratheodoryNumber (axisSpider d) ≤ (d : ℕ) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hle := caratheodoryNumber_le_finrank_of_isPreconnected (hfin.symm ▸ hd)
      (isPathConnected_axisSpider hd).isConnected.isPreconnected
    rwa [hfin] at hle
  refine le_antisymm hupper ?_
  by_contra hlt
  push Not at hlt
  let p : EuclideanSpace ℝ (Fin d) :=
    (1 / (d : ℝ)) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp_mem : p ∈ convexHull ℝ (axisSpider d) := by
    refine mem_convexHull_of_exists_fintype (ι := Fin d) (fun _ ↦ 1 / (d : ℝ))
      (fun i ↦ EuclideanSpace.single i (1 : ℝ)) (fun _ ↦ by positivity) ?_ ?_ ?_
    · simp [hd_pos.ne']
    · intro i
      exact mem_axisSpider_iff.mpr ⟨i, 1, by simp, one_smul ℝ _⟩
    · simp [p, Finset.smul_sum]
  obtain ⟨T, hTS, hTcard, hpT⟩ :=
    (caratheodoryNumber_le_iff (one_le_caratheodoryNumber _)).mp le_rfl p hp_mem
  have hTcard_lt : T.card < d :=
    Nat.cast_lt.mp (lt_of_le_of_lt hTcard hlt)
  rw [Finset.mem_convexHull'] at hpT
  obtain ⟨α, _, _, hα_sum⟩ := hpT
  let axisOf : EuclideanSpace ℝ (Fin d) → Fin d := fun y ↦
    if hy : y ∈ T then (mem_axisSpider_iff.mp (hTS hy)).choose else ⟨0, hd⟩
  have hcoord_eq : ∀ {y : EuclideanSpace ℝ (Fin d)} {j : Fin d},
      y ∈ T → y j ≠ 0 → j = axisOf y := by
    intro y j hy hj
    have hy_mem := mem_axisSpider_iff.mp (hTS hy)
    have hy_eq : (hy_mem.choose_spec).choose • EuclideanSpace.single (axisOf y) (1 : ℝ) = y := by
      simpa [axisOf, hy] using hy_mem.choose_spec.choose_spec.2
    rw [← hy_eq, PiLp.smul_apply, smul_eq_mul] at hj
    by_contra hne
    have hsing : (EuclideanSpace.single (axisOf y) (1 : ℝ)) j = 0 := by
      simpa [Pi.single_apply] using hne
    exact hj (by rw [hsing, mul_zero])
  have hp_pos : ∀ j : Fin d, p j ≠ 0 := fun j ↦ by
    have hpj : p j = 1 / (d : ℝ) := by
      simp [p, Pi.single_apply]
    rw [hpj]
    exact (one_div_pos.mpr hd_pos).ne'
  have hsurj : Finset.univ ⊆ T.image axisOf := fun j _ ↦ by
    have hsumj : ∑ y ∈ T, α y * y j ≠ 0 := by
      have h1 : (∑ y ∈ T, α y • y) j = ∑ y ∈ T, α y * y j := by
        simp [Finset.sum_apply, smul_eq_mul]
      rw [← h1, hα_sum]
      exact hp_pos j
    obtain ⟨y, hyT, hyj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumj
    have hyj0 : y j ≠ 0 := right_ne_zero_of_mul hyj
    exact Finset.mem_image.mpr ⟨y, hyT, (hcoord_eq hyT hyj0).symm⟩
  have hcard_ge : d ≤ T.card := by
    calc d = (Finset.univ : Finset (Fin d)).card :=
          (Finset.card_univ.trans (Fintype.card_fin d)).symm
      _ ≤ (T.image axisOf).card := Finset.card_le_card hsurj
      _ ≤ T.card := Finset.card_image_le
  omega

end SharpnessWitnesses

end Convex
