/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HypercubeTiling.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice
import PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization
import PaperLib.GroupTheory.Finite.Hajos

/-!
# The Minkowski–Hajós Theorem for Lattice Hypercube Tilings

Formalizes the Minkowski–Hajós theorem on lattice hypercube tilings of `Fin n → ℝ` (conjectured
by H. Minkowski, *Diophantische Approximationen*, Teubner, 1907, p. 28; proved in full
generality by G. Hajós, *Mathematische Zeitschrift* 47 (1942), 427–467, Satz 9), its canonical
structural corollaries, and unconditional base-case and hypothesis-sharpness results, all proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **The Minkowski–Hajós theorem** (`minkowski_hajos`): in every dimension `n ≥ 1`, every
   lattice hypercube tiling of `Fin n → ℝ` by cubes of a single side length `r` contains two
   distinct tiles sharing a full `(n - 1)`-dimensional facet. Proved via reduction to a
   half-open unit-cube lattice tiling (`IsLatticeCubeTiling`), the Keller–Hajós algebraic
   equivalence (`facetTwinFree_latticeCubeTiling_iff_cyclicFactorization`), and Hajós's theorem
   for finite abelian groups (`PaperLib.hajos_cyclic_factorization`).
2. **Corollaries**:
   - No single-size lattice hypercube tiling in dimension `n ≥ 1` is unilateral
     (`not_isUnilateralHypercubeTiling_of_single_size_lattice`).
   - Every unilateral lattice hypercube tiling of `Fin n → ℝ` (`n ≥ 1`) whose side lengths lie
     in `{p, q}` must realize both side lengths `p` and `q`
     (`exists_two_sizes_of_unilateral_lattice_tiling`).
   - Every nonsingular matrix lattice `matrixLattice B` (`B.det ≠ 0`) whose `c₀`-shifted closed
     cubes of side length `r` tile `Fin n → ℝ` (`n ≥ 1`) contains a scaled standard basis
     vector `r • Pi.single i 1` (`exists_scaled_basis_mem_matrixLattice_of_tiling`).
3. **Direct dimension-1 theorem and hypothesis sharpness**:
   - Every single-size hypercube tiling of `Fin 1 → ℝ` (even without any lattice assumption)
     contains two distinct tiles sharing a full facet (`minkowski_hajos_dim_one`).
   - Sharpness of `1 ≤ n`: in dimension `n = 0`, `standardUnitCubeTiling 0` is a single-size
     unilateral lattice hypercube tiling (`minkowski_hajos_counterexample_dim_zero`).
   - Sharpness of single-size `∀ t ∈ 𝒯, t.2 = r`: in dimension `n = 1`, the periodic
     two-size family `alternatingIntervalTiling` of intervals of lengths `1` and `2` is a
     unilateral lattice hypercube tiling (`minkowski_hajos_counterexample_two_sizes_dim_one`).

## Main declarations

- `PaperLib.EuclideanGeometry.minkowski_hajos`
- `PaperLib.EuclideanGeometry.not_isUnilateralHypercubeTiling_of_single_size_lattice`
- `PaperLib.EuclideanGeometry.exists_two_sizes_of_unilateral_lattice_tiling`
- `PaperLib.EuclideanGeometry.exists_scaled_basis_mem_matrixLattice_of_tiling`
- `PaperLib.EuclideanGeometry.minkowski_hajos_dim_one`
- `PaperLib.EuclideanGeometry.minkowski_hajos_counterexample_dim_zero`
- `PaperLib.EuclideanGeometry.alternatingIntervalTiling`
- `PaperLib.EuclideanGeometry.minkowski_hajos_counterexample_two_sizes_dim_one`

## References

* Jakob Führer, *Filling space with hypercubes of two sizes -- The pythagorean tiling in higher
  dimensions*, arXiv:2204.11529 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open EuclideanGeometry MeasureTheory Set
open scoped Matrix Pointwise

namespace PaperLib.EuclideanGeometry

/-! ### 1. The Minkowski–Hajós theorem and corollaries -/

private lemma mem_matrixLattice_smul_inv_iff {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ∈ matrixLattice (r⁻¹ • B) ↔ r • v ∈ matrixLattice B := by
  simp only [mem_matrixLattice_iff, Matrix.smul_mulVec]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

open PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization in
private lemma isLatticeCubeTiling_rescaled_of_single_size {n : ℕ} {r : ℝ} (hr : 0 < r)
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = r)
    {B : Matrix (Fin n) (Fin n) ℝ} {c₀ : Fin n → ℝ}
    (hcos : {c : Fin n → ℝ | (c, r) ∈ 𝒯} = c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) :
    IsLatticeCubeTiling (matrixLattice (r⁻¹ • B)) := by
  let L := matrixLattice (r⁻¹ • B)
  have hmemL : ∀ v, v ∈ L ↔ r • v ∈ matrixLattice B :=
    fun v ↦ mem_matrixLattice_smul_inv_iff hr.ne' B v
  have htile_mem : ∀ v ∈ L, (c₀ + r • v, r) ∈ 𝒯 := fun v hv ↦ by
    change c₀ + r • v ∈ {c : Fin n → ℝ | (c, r) ∈ 𝒯}
    rw [hcos]
    exact ⟨r • v, (hmemL v).mp hv, rfl⟩
  intro x
  let cbox : Fin n → ℝ := fun i ↦ c₀ i + r * x i
  let y : ℕ → Fin n → ℝ := fun k i ↦ c₀ i + r * (x i + 1 / ((k : ℝ) + 2)) - r / 2
  have hy_box : ∀ k : ℕ, y k ∈ closedHypercube cbox (2 * r) := fun k ↦
    mem_closedHypercube_iff.mpr fun i ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < r / ((k : ℝ) + 2) := div_pos hr hk_pos
      have hdiv_le : r / ((k : ℝ) + 2) ≤ r / 2 :=
        div_le_div_of_nonneg_left hr.le (by positivity) hk_ge2
      have hmul : r * (x i + 1 / ((k : ℝ) + 2)) = r * x i + r / ((k : ℝ) + 2) := by ring
      dsimp only [y, cbox]
      rw [hmul]
      exact ⟨by linarith, by linarith⟩
  have hbox_bdd : Bornology.IsBounded (closedHypercube cbox (2 * r)) := by
    rw [closedHypercube_def]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded
  let S : Set ((Fin n → ℝ) × ℝ) :=
    {t ∈ 𝒯 | (closedHypercube t.1 t.2 ∩ closedHypercube cbox (2 * r)).Nonempty}
  have hS_fin : S.Finite := h𝒯.finite_inter_bounded hr (fun t ht ↦ (hsides t ht).ge) hbox_bdd
  have hcov : ∀ k : ℕ, ∃ t : S, y k ∈ closedHypercube t.val.1 t.val.2 := fun k ↦ by
    obtain ⟨t, ht, hyt⟩ := h𝒯.covers (y k)
    exact ⟨⟨t, ht, y k, hyt, hy_box k⟩, hyt⟩
  choose f hf using hcov
  let _ : Finite S := hS_fin.to_subtype
  obtain ⟨s₁, hs₁_inf⟩ := Finite.exists_infinite_fiber f
  have hs₁_set_inf : (f ⁻¹' {s₁}).Infinite := Set.infinite_coe_iff.mp hs₁_inf
  have ht₁ : s₁.val ∈ 𝒯 := s₁.property.1
  have hr₁ : s₁.val.2 = r := hsides s₁.val ht₁
  have hc₁_mem : s₁.val.1 ∈ {c : Fin n → ℝ | (c, r) ∈ 𝒯} := by
    change (s₁.val.1, r) ∈ 𝒯
    rw [← hr₁]
    exact ht₁
  rw [hcos] at hc₁_mem
  rcases hc₁_mem with ⟨w, hw, hcw⟩
  let v : Fin n → ℝ := r⁻¹ • w
  have hvL : v ∈ L := (hmemL v).mpr (by simpa [v, smul_smul, hr.ne'] using hw)
  have hfib_coords : ∀ k ∈ f ⁻¹' {s₁}, ∀ i : Fin n,
      v i ≤ x i + 1 / ((k : ℝ) + 2) ∧ x i + 1 / ((k : ℝ) + 2) ≤ v i + 1 := by
    intro k hk i
    have hmem_k := hf k
    rw [Set.mem_preimage.mp hk] at hmem_k
    have hcoord := mem_closedHypercube_iff.mp hmem_k i
    rw [hr₁, ← hcw] at hcoord
    have hwi : w i = r * v i := by
      dsimp only [v]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hr.ne']
    simp only [vadd_eq_add, Pi.add_apply, hwi, y] at hcoord
    have h1 : r * v i ≤ r * (x i + 1 / ((k : ℝ) + 2)) := by linarith [hcoord.1]
    have h2 : r * (x i + 1 / ((k : ℝ) + 2)) ≤ r * (v i + 1) := by linarith [hcoord.2]
    exact ⟨le_of_mul_le_mul_left h1 hr, le_of_mul_le_mul_left h2 hr⟩
  have hv_cube : x - v ∈
      PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization.unitCube n := by
    intro i
    simp only [Pi.sub_apply]
    constructor
    · by_contra hlt
      push Not at hlt
      let δ : ℝ := v i - x i
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      obtain ⟨k, hk_mem, hkN⟩ := hs₁_set_inf.exists_gt N
      have hNk : (N : ℝ) < (k : ℝ) + 2 := by
        have hlt_k : (N : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hkN
        linarith
      have hinv : 1 / ((k : ℝ) + 2) < δ := by
        have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        have h2 : (N : ℝ) * δ < ((k : ℝ) + 2) * δ := mul_lt_mul_of_pos_right hNk hδ
        exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      have hlb := (hfib_coords k hk_mem i).1
      dsimp only [δ] at hinv
      linarith
    · obtain ⟨k₀, hk₀⟩ := hs₁_set_inf.nonempty
      have hinv_pos : (0 : ℝ) < 1 / ((k₀ : ℝ) + 2) := by positivity
      have hub := (hfib_coords k₀ hk₀ i).2
      linarith
  refine ⟨v, ⟨hvL, hv_cube⟩, ?_⟩
  rintro u ⟨huL, hu_cube⟩
  by_contra hne
  have hne_tiles : ((c₀ + r • u, r) : (Fin n → ℝ) × ℝ) ≠ (c₀ + r • v, r) := by
    intro heq
    apply hne
    have h1 : c₀ + r • u = c₀ + r • v := (Prod.mk.inj heq).1
    exact smul_right_injective (Fin n → ℝ) hr.ne' (add_left_cancel h1)
  have hvol0 := h𝒯.2.2 _ (htile_mem u huL) _ (htile_mem v hvL) hne_tiles
  obtain ⟨i, hi⟩ := (volume_closedHypercube_inter_eq_zero_iff_exists_le hr hr).mp hvol0
  have hu_i := hu_cube i
  have hv_i := hv_cube i
  simp only [Pi.sub_apply] at hu_i hv_i
  have habs_lt : |u i - v i| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiff : |(c₀ i + r * u i) - (c₀ i + r * v i)| = r * |u i - v i| := by
    rw [show (c₀ i + r * u i) - (c₀ i + r * v i) = r * (u i - v i) by ring, abs_mul,
      abs_of_pos hr]
  change (r + r) / 2 ≤ |(c₀ i + r * u i) - (c₀ i + r * v i)| at hi
  rw [hdiff] at hi
  nlinarith

/-- **The Minkowski–Hajós theorem** (Minkowski 1907; Hajós 1942): in every positive dimension
`n ≥ 1`, every lattice hypercube tiling of `Fin n → ℝ` whose tiles all have the same side
length `r` contains two distinct tiles sharing a full facet. -/
theorem minkowski_hajos {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} (hlat : IsLatticeHypercubeTiling 𝒯)
    (hsides : ∀ t ∈ 𝒯, t.2 = r) :
    ∃ t₁ ∈ 𝒯, ∃ t₂ ∈ 𝒯, t₁ ≠ t₂ ∧ HypercubesShareFullFacet t₁.1 t₁.2 t₂.1 t₂.2 := by
  rcases isLatticeHypercubeTiling_iff.mp hlat with ⟨h𝒯, B, _, hcos⟩
  obtain ⟨t₀, ht₀, _⟩ := h𝒯.covers 0
  have hr₀ : t₀.2 = r := hsides t₀ ht₀
  have hr : 0 < r := hr₀ ▸ h𝒯.pos ht₀
  have hnonempty : {c : Fin n → ℝ | (c, r) ∈ 𝒯} ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨t₀.1, by change (t₀.1, r) ∈ 𝒯; rw [← hr₀]; exact ht₀⟩
  rcases hcos r with hempty | ⟨c₀, hc₀⟩
  · exact absurd hempty hnonempty
  have htile := isLatticeCubeTiling_rescaled_of_single_size hr h𝒯 hsides hc₀
  by_contra hno
  have hmem_L : ∀ v, v ∈ matrixLattice (r⁻¹ • B) ↔ r • v ∈ matrixLattice B :=
    fun v ↦ mem_matrixLattice_smul_inv_iff hr.ne' B v
  have hc₀_mem : (c₀, r) ∈ 𝒯 := by
    change c₀ ∈ {c : Fin n → ℝ | (c, r) ∈ 𝒯}
    rw [hc₀]
    exact ⟨0, (matrixLattice B).zero_mem, by simp⟩
  have hftf :
      PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization.IsFacetTwinFree
        (matrixLattice (r⁻¹ • B)) := by
    intro i hi
    have htwin_mem : (c₀ + r • Pi.single i (1 : ℝ), r) ∈ 𝒯 := by
      change c₀ + r • Pi.single i (1 : ℝ) ∈ {c : Fin n → ℝ | (c, r) ∈ 𝒯}
      rw [hc₀]
      exact ⟨r • Pi.single i (1 : ℝ), (hmem_L _).mp hi, rfl⟩
    have hne_tiles : ((c₀, r) : (Fin n → ℝ) × ℝ) ≠ (c₀ + r • Pi.single i (1 : ℝ), r) := by
      intro heq
      have h1 := congrFun (Prod.mk.inj heq).1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
      linarith
    apply hno
    refine ⟨(c₀, r), hc₀_mem, (c₀ + r • Pi.single i (1 : ℝ), r), htwin_mem, hne_tiles,
      hypercubesShareFullFacet_iff.mpr ⟨rfl, i, ?_, ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        sub_add_cancel_left, abs_neg, abs_of_pos hr]
    · intro j hj
      simp [Pi.single_eq_of_ne hj]
  open PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization in
  obtain ⟨G, _, _, g, k, hfac, hnf⟩ :=
    (facetTwinFree_latticeCubeTiling_iff_cyclicFactorization n).mp
      ⟨matrixLattice (r⁻¹ • B), htile, hftf⟩
  obtain ⟨i, hi⟩ := PaperLib.hajos_cyclic_factorization hn hfac
  open PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization in
  exact ((hasNoSubgroupFactor_iff hfac).mp hnf i).2 hi

/-- In positive dimension `n ≥ 1`, no lattice hypercube tiling of `Fin n → ℝ` by cubes of a
single side length `r` can be unilateral. -/
theorem not_isUnilateralHypercubeTiling_of_single_size_lattice {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} (hlat : IsLatticeHypercubeTiling 𝒯)
    (hsides : ∀ t ∈ 𝒯, t.2 = r) :
    ¬ IsUnilateralHypercubeTiling 𝒯 := by
  intro hunil
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hshare⟩ := minkowski_hajos hn hlat hsides
  exact (isUnilateralHypercubeTiling_iff.mp hunil).2 t₁ ht₁ t₂ ht₂ hne hshare

/-- Every unilateral lattice hypercube tiling of `Fin n → ℝ` in dimension `n ≥ 1` whose tile
side lengths belong to `{p, q}` must contain at least one tile of side length `p` and at least
one tile of side length `q`. -/
theorem exists_two_sizes_of_unilateral_lattice_tiling {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} (hunil : IsUnilateralHypercubeTiling 𝒯)
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) :
    (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) := by
  constructor
  · by_contra hp
    refine not_isUnilateralHypercubeTiling_of_single_size_lattice (r := q) hn hlat
      (fun t ht ↦ ?_) hunil
    exact (hsides t ht).resolve_left fun htp ↦ hp ⟨t.1, htp ▸ ht⟩
  · by_contra hq
    refine not_isUnilateralHypercubeTiling_of_single_size_lattice (r := p) hn hlat
      (fun t ht ↦ ?_) hunil
    exact (hsides t ht).resolve_right fun htq ↦ hq ⟨t.1, htq ▸ ht⟩

/-- **Algebraic basis-vector form of the Minkowski–Hajós theorem**: if `B` is nonsingular
(`B.det ≠ 0`) in dimension `n ≥ 1` and the closed hypercubes of side length `r` centered along
a coset `c₀ +ᵥ matrixLattice B` tile `Fin n → ℝ`, then `matrixLattice B` contains a scaled
standard basis vector `r • Pi.single i 1`. -/
theorem exists_scaled_basis_mem_matrixLattice_of_tiling {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) {c₀ : Fin n → ℝ}
    (h𝒯 : IsHypercubeTiling
      {(c, s) | s = r ∧ c ∈ c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))}) :
    ∃ i : Fin n, r • Pi.single i (1 : ℝ) ∈ matrixLattice B := by
  let 𝒯 : Set ((Fin n → ℝ) × ℝ) :=
    {(c, s) | s = r ∧ c ∈ c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))}
  have hlat : IsLatticeHypercubeTiling 𝒯 := by
    refine isLatticeHypercubeTiling_iff.mpr ⟨h𝒯, B, hB, fun s ↦ ?_⟩
    by_cases hs : s = r
    · subst hs
      refine Or.inr ⟨c₀, ?_⟩
      ext c
      simp [𝒯]
    · refine Or.inl ?_
      ext c
      simp [𝒯, hs]
  obtain ⟨t₁, ht₁, t₂, ht₂, _, hshare⟩ := minkowski_hajos hn hlat (fun _ ht ↦ ht.1)
  rcases ht₁ with ⟨hr₁, w₁, hw₁, hcw₁⟩
  rcases ht₂ with ⟨_, w₂, hw₂, hcw₂⟩
  rcases hypercubesShareFullFacet_iff.mp hshare with ⟨_, i, hi, hj⟩
  rw [hr₁] at hi
  refine ⟨i, ?_⟩
  rcases le_or_gt 0 (t₁.1 i - t₂.1 i) with hsign | hsign
  · rw [abs_of_nonneg hsign] at hi
    have hvec : r • Pi.single i (1 : ℝ) = w₁ - w₂ := by
      have hdiff : t₁.1 - t₂.1 = w₁ - w₂ := by
        simp only [vadd_eq_add] at hcw₁ hcw₂
        rw [← hcw₁, ← hcw₂]
        abel
      rw [← hdiff]
      ext k
      by_cases hk : k = i
      · subst hk; simp [hi]
      · simp [Pi.single_eq_of_ne hk, hj k hk]
    rw [hvec]
    exact (matrixLattice B).sub_mem hw₁ hw₂
  · rw [abs_of_neg hsign] at hi
    have hvec : r • Pi.single i (1 : ℝ) = w₂ - w₁ := by
      have hdiff : t₂.1 - t₁.1 = w₂ - w₁ := by
        simp only [vadd_eq_add] at hcw₁ hcw₂
        rw [← hcw₁, ← hcw₂]
        abel
      rw [← hdiff]
      ext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.sub_apply]
        linarith
      · simp [Pi.single_eq_of_ne hk, (hj k hk).symm]
    rw [hvec]
    exact (matrixLattice B).sub_mem hw₂ hw₁

/-! ### 2. Unconditional dimension-1 theorem and hypothesis sharpness -/

/-- **Unconditional one-dimensional Minkowski–Hajós theorem**: every hypercube tiling of
`Fin 1 → ℝ` by closed intervals of a single length `r` (even without any lattice or
equitransitivity assumption) contains two distinct tiles sharing a full facet. -/
theorem minkowski_hajos_dim_one {r : ℝ} {𝒯 : Set ((Fin 1 → ℝ) × ℝ)}
    (h𝒯 : IsHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = r) :
    ∃ t₁ ∈ 𝒯, ∃ t₂ ∈ 𝒯, t₁ ≠ t₂ ∧ HypercubesShareFullFacet t₁.1 t₁.2 t₂.1 t₂.2 := by
  obtain ⟨t₀, ht₀, _⟩ := h𝒯.covers 0
  have hr₀ : t₀.2 = r := hsides t₀ ht₀
  have hr : 0 < r := hr₀ ▸ h𝒯.pos ht₀
  let c₀ : Fin 1 → ℝ := t₀.1
  let x : ℕ → Fin 1 → ℝ := fun k _ ↦ c₀ 0 + r / 2 + r / (2 * ((k : ℝ) + 2))
  have hstep_pos : ∀ k : ℕ, 0 < r / (2 * ((k : ℝ) + 2)) := fun k ↦ by positivity
  have hstep_le : ∀ k : ℕ, r / (2 * ((k : ℝ) + 2)) ≤ r := fun k ↦
    div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hx_box : ∀ k : ℕ, x k ∈ closedHypercube c₀ (3 * r) := fun k ↦
    mem_closedHypercube_iff.mpr fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      dsimp only [x]
      exact ⟨by linarith [hstep_pos k], by linarith [hstep_le k]⟩
  have hbox_bdd : Bornology.IsBounded (closedHypercube c₀ (3 * r)) := by
    rw [closedHypercube_def]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded
  let S : Set ((Fin 1 → ℝ) × ℝ) :=
    {t ∈ 𝒯 | (closedHypercube t.1 t.2 ∩ closedHypercube c₀ (3 * r)).Nonempty}
  have hS_fin : S.Finite :=
    h𝒯.finite_inter_bounded hr (fun t ht ↦ (hsides t ht).ge) hbox_bdd
  have : Finite S := hS_fin.to_subtype
  have hcov : ∀ k : ℕ, ∃ t : S, x k ∈ closedHypercube t.val.1 t.val.2 := fun k ↦ by
    obtain ⟨t, ht, hxt⟩ := h𝒯.covers (x k)
    exact ⟨⟨t, ht, x k, hxt, hx_box k⟩, hxt⟩
  choose f hf using hcov
  obtain ⟨s₁, hs₁_inf⟩ := Finite.exists_infinite_fiber f
  have hs₁_set_inf : (f ⁻¹' {s₁}).Infinite := Set.infinite_coe_iff.mp hs₁_inf
  let t₁ : (Fin 1 → ℝ) × ℝ := s₁.val
  have ht₁ : t₁ ∈ 𝒯 := s₁.property.1
  have hr₁ : t₁.2 = r := hsides t₁ ht₁
  let c₁ : Fin 1 → ℝ := t₁.1
  have hmem_fiber : ∀ k ∈ f ⁻¹' {s₁}, x k ∈ closedHypercube c₁ r := fun k hk ↦ by
    have hfk : f k = s₁ := Set.mem_preimage.mp hk
    have hfk_mem := hf k
    rw [hfk] at hfk_mem
    change x k ∈ closedHypercube c₁ t₁.2 at hfk_mem
    rwa [hr₁] at hfk_mem
  obtain ⟨k₀, hk₀⟩ := hs₁_set_inf.nonempty
  have hxk₀ := (mem_closedHypercube_iff.mp (hmem_fiber k₀ hk₀)) 0
  have hc₀_lt_c₁ : c₀ 0 < c₁ 0 := by
    dsimp only [x] at hxk₀
    linarith [hstep_pos k₀]
  have hne : t₀ ≠ t₁ := fun hEq ↦ by
    have : c₀ 0 = c₁ 0 := congr_fun (congr_arg Prod.fst hEq) 0
    linarith
  have hdisj : Disjoint (openHypercube c₀ r) (openHypercube c₁ r) := by
    have hd := h𝒯.disjoint_openHypercube ht₀ ht₁ hne
    rwa [hr₀, hr₁] at hd
  obtain ⟨i, hi_sep⟩ := (disjoint_openHypercube_iff hr hr).mp hdisj
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have hc_ge : r ≤ c₁ 0 - c₀ 0 := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hc₀_lt_c₁)] at hi_sep
    linarith
  have hc_le : c₁ 0 - c₀ 0 ≤ r := by
    by_contra hnot
    push Not at hnot
    let δ : ℝ := c₁ 0 - c₀ 0 - r
    have hδ : 0 < δ := sub_pos.mpr hnot
    obtain ⟨N, hN⟩ := exists_nat_gt (r / (2 * δ))
    obtain ⟨k, hk_mem, hkN⟩ := hs₁_set_inf.exists_gt N
    have hxk := (mem_closedHypercube_iff.mp (hmem_fiber k hk_mem)) 0
    have hk_real : r / (2 * δ) < (k : ℝ) + 2 := by
      have hNk : (N : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hkN
      linarith
    have hstep_lt : r / (2 * ((k : ℝ) + 2)) < δ := by
      have h1 : r < ((k : ℝ) + 2) * (2 * δ) := (div_lt_iff₀ (by positivity)).mp hk_real
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    dsimp only [x, δ] at hxk hstep_lt
    linarith
  have hc_eq : c₁ 0 - c₀ 0 = r := le_antisymm hc_le hc_ge
  refine ⟨t₀, ht₀, t₁, ht₁, hne, hypercubesShareFullFacet_iff.mpr ⟨hr₀.trans hr₁.symm, 0, ?_, ?_⟩⟩
  · change |c₀ 0 - c₁ 0| = t₀.2
    rw [abs_sub_comm, hc_eq, abs_of_pos hr, hr₀]
  · intro j hj
    exact (hj (Subsingleton.elim j 0)).elim

/-- **Sharpness of `1 ≤ n` in the Minkowski–Hajós theorem**: in dimension `n = 0`, the
standard unit-cube tiling `standardUnitCubeTiling 0` is simultaneously a lattice hypercube
tiling, single-size (all side lengths equal to `1`), and unilateral. -/
theorem minkowski_hajos_counterexample_dim_zero :
    IsLatticeHypercubeTiling (standardUnitCubeTiling 0) ∧
    (∀ t ∈ standardUnitCubeTiling 0, t.2 = 1) ∧
    IsUnilateralHypercubeTiling (standardUnitCubeTiling 0) := by
  refine ⟨isLatticeHypercubeTiling_standardUnitCubeTiling 0,
    fun _ ht ↦ (mem_standardUnitCubeTiling_iff.mp ht).1,
    isUnilateralHypercubeTiling_iff.mpr ⟨isHypercubeTiling_standardUnitCubeTiling 0, ?_⟩⟩
  intro _ _ _ _ _ hshare
  obtain ⟨_, i, _⟩ := hypercubesShareFullFacet_iff.mp hshare
  exact Fin.elim0 i

/-- One-dimensional periodic tiling of `Fin 1 → ℝ` alternating closed intervals `[3z, 3z + 1]`
(center `3z + 1 / 2`, side length `1`) and `[3z + 1, 3z + 3]` (center `3z + 2`, side length
`2`) for `z : ℤ`. -/
def alternatingIntervalTiling : Set ((Fin 1 → ℝ) × ℝ) :=
  {t | ∃ z : ℤ,
    t = (fun _ ↦ 3 * (z : ℝ) + 1 / 2, 1) ∨ t = (fun _ ↦ 3 * (z : ℝ) + 2, 2)}

theorem alternatingIntervalTiling_def :
    alternatingIntervalTiling =
      {t | ∃ z : ℤ,
        t = (fun _ ↦ 3 * (z : ℝ) + 1 / 2, 1) ∨ t = (fun _ ↦ 3 * (z : ℝ) + 2, 2)} := by rfl

@[grind =]
theorem mem_alternatingIntervalTiling_iff {t : (Fin 1 → ℝ) × ℝ} :
    t ∈ alternatingIntervalTiling ↔
      ∃ z : ℤ,
        t = (fun _ ↦ 3 * (z : ℝ) + 1 / 2, 1) ∨ t = (fun _ ↦ 3 * (z : ℝ) + 2, 2) := by rfl

private lemma three_le_abs_three_mul_sub_of_ne {z₁ z₂ : ℤ} (hz : z₁ ≠ z₂) :
    (3 : ℝ) ≤ |3 * (z₁ : ℝ) - 3 * (z₂ : ℝ)| := by
  have habs_int : (1 : ℤ) ≤ |z₁ - z₂| := Int.one_le_abs (sub_ne_zero.mpr hz)
  have habs_real : (1 : ℝ) ≤ |(z₁ : ℝ) - (z₂ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast habs_int
  have hmul : |3 * (z₁ : ℝ) - 3 * (z₂ : ℝ)| = 3 * |(z₁ : ℝ) - (z₂ : ℝ)| := by
    rw [show 3 * (z₁ : ℝ) - 3 * (z₂ : ℝ) = (3 : ℝ) * ((z₁ : ℝ) - (z₂ : ℝ)) by ring,
      abs_mul, abs_of_pos (by norm_num)]
  linarith

private lemma three_halves_le_abs_mixed (z₁ z₂ : ℤ) :
    (3 / 2 : ℝ) ≤ |(3 * (z₁ : ℝ) + 1 / 2) - (3 * (z₂ : ℝ) + 2)| := by
  have hdiff : (3 * (z₁ : ℝ) + 1 / 2) - (3 * (z₂ : ℝ) + 2) =
      3 * ((z₁ - z₂ : ℤ) : ℝ) - 3 / 2 := by
    push_cast
    ring
  rw [hdiff]
  rcases le_or_gt (z₁ - z₂) 0 with hle | hgt
  · have hreal : ((z₁ - z₂ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [abs_of_neg (by linarith)]
    linarith
  · have hge1 : (1 : ℤ) ≤ z₁ - z₂ := hgt
    have hreal : (1 : ℝ) ≤ ((z₁ - z₂ : ℤ) : ℝ) := by exact_mod_cast hge1
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma isHypercubeTiling_alternatingIntervalTiling :
    IsHypercubeTiling alternatingIntervalTiling := by
  refine isHypercubeTiling_iff.mpr ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, rfl | rfl⟩ <;> norm_num
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    let k : ℤ := ⌊x 0 / 3⌋
    have hk_lo : (k : ℝ) ≤ x 0 / 3 := Int.floor_le (x 0 / 3)
    have hk_hi : x 0 / 3 < (k : ℝ) + 1 := Int.lt_floor_add_one (x 0 / 3)
    rcases le_or_gt (x 0) (3 * (k : ℝ) + 1) with hx | hx
    · refine ⟨(fun _ ↦ 3 * (k : ℝ) + 1 / 2, 1),
        mem_alternatingIntervalTiling_iff.mpr ⟨k, Or.inl rfl⟩,
        mem_closedHypercube_iff.mpr fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨by linarith, by linarith⟩
    · refine ⟨(fun _ ↦ 3 * (k : ℝ) + 2, 2),
        mem_alternatingIntervalTiling_iff.mpr ⟨k, Or.inr rfl⟩,
        mem_closedHypercube_iff.mpr fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨by linarith, by linarith⟩
  · rintro t₁ ht₁ t₂ ht₂ hne
    rcases mem_alternatingIntervalTiling_iff.mp ht₁ with ⟨z₁, rfl | rfl⟩ <;>
      rcases mem_alternatingIntervalTiling_iff.mp ht₂ with ⟨z₂, rfl | rfl⟩
    · rw [volume_closedHypercube_inter_eq_zero_iff_exists_le zero_lt_one zero_lt_one]
      have hz : z₁ ≠ z₂ := fun h ↦ hne (by rw [h])
      refine ⟨0, ?_⟩
      have h3 := three_le_abs_three_mul_sub_of_ne hz
      have heq : |(3 * (z₁ : ℝ) + 1 / 2) - (3 * (z₂ : ℝ) + 1 / 2)| =
          |3 * (z₁ : ℝ) - 3 * (z₂ : ℝ)| := by ring_nf
      linarith
    · rw [volume_closedHypercube_inter_eq_zero_iff_exists_le zero_lt_one zero_lt_two]
      have h := three_halves_le_abs_mixed z₁ z₂
      exact ⟨0, by linarith⟩
    · rw [volume_closedHypercube_inter_eq_zero_iff_exists_le zero_lt_two zero_lt_one]
      refine ⟨0, ?_⟩
      rw [abs_sub_comm]
      have h := three_halves_le_abs_mixed z₂ z₁
      linarith
    · rw [volume_closedHypercube_inter_eq_zero_iff_exists_le zero_lt_two zero_lt_two]
      have hz : z₁ ≠ z₂ := fun h ↦ hne (by rw [h])
      refine ⟨0, ?_⟩
      have h3 := three_le_abs_three_mul_sub_of_ne hz
      have heq : |(3 * (z₁ : ℝ) + 2) - (3 * (z₂ : ℝ) + 2)| =
          |3 * (z₁ : ℝ) - 3 * (z₂ : ℝ)| := by ring_nf
      linarith

private lemma mem_matrixLattice_three_fin_one_iff {x : Fin 1 → ℝ} :
    x ∈ matrixLattice (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ)) ↔
      ∃ z : ℤ, x = fun _ ↦ 3 * (z : ℝ) := by
  rw [mem_matrixLattice_iff]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z 0, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [Matrix.mulVec, dotProduct]
  · rintro ⟨z, rfl⟩
    refine ⟨fun _ ↦ z, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [Matrix.mulVec, dotProduct]

private lemma isLatticeHypercubeTiling_alternatingIntervalTiling :
    IsLatticeHypercubeTiling alternatingIntervalTiling := by
  have hB : (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    norm_num
  refine isLatticeHypercubeTiling_iff.mpr
    ⟨isHypercubeTiling_alternatingIntervalTiling, _, hB, fun s ↦ ?_⟩
  by_cases hs1 : s = 1
  · subst hs1
    refine Or.inr ⟨fun _ ↦ (1 / 2 : ℝ), ?_⟩
    ext c
    simp only [Set.mem_ofPred_eq, mem_alternatingIntervalTiling_iff, Set.mem_vadd_set,
      vadd_eq_add]
    constructor
    · rintro ⟨z, h1 | h2⟩
      · rcases Prod.mk.inj h1 with ⟨rfl, -⟩
        refine ⟨fun _ ↦ 3 * (z : ℝ), ?_, by ext _; simp only [Pi.add_apply]; ring⟩
        exact mem_matrixLattice_three_fin_one_iff.mpr ⟨z, rfl⟩
      · exfalso
        have h := (Prod.mk.inj h2).2
        norm_num at h
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, rfl⟩ := mem_matrixLattice_three_fin_one_iff.mp hw
      exact ⟨z, Or.inl (Prod.ext (by ext _; simp only [Pi.add_apply]; ring) rfl)⟩
  · by_cases hs2 : s = 2
    · subst hs2
      refine Or.inr ⟨fun _ ↦ (2 : ℝ), ?_⟩
      ext c
      simp only [Set.mem_ofPred_eq, mem_alternatingIntervalTiling_iff, Set.mem_vadd_set,
        vadd_eq_add]
      constructor
      · rintro ⟨z, h1 | h2⟩
        · exfalso
          have h := (Prod.mk.inj h1).2
          norm_num at h
        · rcases Prod.mk.inj h2 with ⟨rfl, -⟩
          refine ⟨fun _ ↦ 3 * (z : ℝ), ?_, by ext _; simp only [Pi.add_apply]; ring⟩
          exact mem_matrixLattice_three_fin_one_iff.mpr ⟨z, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨z, rfl⟩ := mem_matrixLattice_three_fin_one_iff.mp hw
        exact ⟨z, Or.inr (Prod.ext (by ext _; simp only [Pi.add_apply]; ring) rfl)⟩
    · refine Or.inl ?_
      ext c
      simp only [Set.mem_ofPred_eq, mem_alternatingIntervalTiling_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨z, h1 | h2⟩
      · exact hs1 (Prod.mk.inj h1).2
      · exact hs2 (Prod.mk.inj h2).2

private lemma isUnilateralHypercubeTiling_alternatingIntervalTiling :
    IsUnilateralHypercubeTiling alternatingIntervalTiling := by
  refine isUnilateralHypercubeTiling_iff.mpr
    ⟨isHypercubeTiling_alternatingIntervalTiling, ?_⟩
  rintro t₁ ht₁ t₂ ht₂ hne hshare
  rcases hypercubesShareFullFacet_iff.mp hshare with ⟨hside, i, hdist, _⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rcases mem_alternatingIntervalTiling_iff.mp ht₁ with ⟨z₁, rfl | rfl⟩ <;>
    rcases mem_alternatingIntervalTiling_iff.mp ht₂ with ⟨z₂, rfl | rfl⟩
  · have hz : z₁ ≠ z₂ := fun h ↦ hne (by rw [h])
    have h3 := three_le_abs_three_mul_sub_of_ne hz
    have heq : |(3 * (z₁ : ℝ) + 1 / 2) - (3 * (z₂ : ℝ) + 1 / 2)| =
        |3 * (z₁ : ℝ) - 3 * (z₂ : ℝ)| := by ring_nf
    change |(3 * (z₁ : ℝ) + 1 / 2) - (3 * (z₂ : ℝ) + 1 / 2)| = 1 at hdist
    linarith
  · norm_num at hside
  · norm_num at hside
  · have hz : z₁ ≠ z₂ := fun h ↦ hne (by rw [h])
    have h3 := three_le_abs_three_mul_sub_of_ne hz
    have heq : |(3 * (z₁ : ℝ) + 2) - (3 * (z₂ : ℝ) + 2)| =
        |3 * (z₁ : ℝ) - 3 * (z₂ : ℝ)| := by ring_nf
    change |(3 * (z₁ : ℝ) + 2) - (3 * (z₂ : ℝ) + 2)| = 2 at hdist
    linarith

/-- **Sharpness of the single-size hypothesis in the Minkowski–Hajós theorem**: in positive
dimension `n = 1`, `alternatingIntervalTiling` is a unilateral lattice hypercube tiling whose
tiles use only the two side lengths `1` and `2`. -/
theorem minkowski_hajos_counterexample_two_sizes_dim_one :
    IsLatticeHypercubeTiling alternatingIntervalTiling ∧
    IsUnilateralHypercubeTiling alternatingIntervalTiling ∧
    (∀ t ∈ alternatingIntervalTiling, t.2 = 1 ∨ t.2 = 2) := by
  refine ⟨isLatticeHypercubeTiling_alternatingIntervalTiling,
    isUnilateralHypercubeTiling_alternatingIntervalTiling, ?_⟩
  rintro _ ⟨_, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

end PaperLib.EuclideanGeometry
