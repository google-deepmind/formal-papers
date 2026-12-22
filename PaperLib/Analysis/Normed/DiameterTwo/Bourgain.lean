module

public import PaperLib.Analysis.Normed.DiameterTwo.Basic

import PaperLib.Analysis.LocallyConvex.ConeSeparation

/-!
# Bourgain's Lemma and Diameter-Two Implications

This module proves Bourgain's lemma in real normed spaces: every nonempty relatively weakly open
subset of the closed unit ball contains a finite convex combination of slices of the closed unit
ball. As immediate consequences, the strong diameter two property implies the diameter two property
and the attaining strong diameter two property implies the attaining diameter two property on every
nontrivial real normed space, while the single-slice specializations yield the local implications
`HasSD2P.hasLD2P` and `HasASD2P.hasALD2P` on arbitrary real seminormed spaces.

## Main results

* `PaperLib.NormedSpace.exists_convexCombSlices_subset_of_isWeakOpen`: Bourgain's lemma—every
  nonempty relatively weakly open subset of the closed unit ball contains a convex combination of
  slices.
* `PaperLib.NormedSpace.HasSD2P.hasD2P`, `PaperLib.NormedSpace.HasASD2P.hasAD2P`: global
  diameter-two and attaining diameter-two implications on nontrivial real normed spaces.
* `PaperLib.NormedSpace.convexCombSlices_one`, `PaperLib.NormedSpace.HasSD2P.hasLD2P`,
  `PaperLib.NormedSpace.HasASD2P.hasALD2P`: single-slice characterizations and local implications on
  real seminormed spaces.
* `PaperLib.NormedSpace.not_hasD2P_real`, `PaperLib.NormedSpace.not_hasAD2P_real`,
  `PaperLib.NormedSpace.not_hasAD2P_punit`, `PaperLib.NormedSpace.not_hasLD2P_prod_real`,
  `PaperLib.NormedSpace.not_hasD2P_prod_real`, `PaperLib.NormedSpace.not_hasSD2P_prod_real`,
  `PaperLib.NormedSpace.not_hasAD2P_prod_real`, `PaperLib.NormedSpace.not_hasASD2P_prod_real`:
  benchmark negative and dimension-separation witnesses.

## References

* T. A. Abrahamsen, V. Lima, and O. Nygaard, *Remarks on diameter 2 properties*,
  J. Convex Anal. **20** (2013), no. 2, 439–452, DOI `10.68381/jca20026`.
* V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. **352** (2000), no. 2, 855–873,
  DOI `10.1090/s0002-9947-99-02377-6`.
* R. Shvydkoy, *Geometric aspects of the Daugavet property*,
  J. Funct. Anal. **176** (2000), no. 2, 198–212, DOI `10.1006/jfan.2000.3626`.
* J. Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984,
  DOI `10.1007/978-1-4612-5200-9`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0603-3`.
* Jaan Kristjan Kaasik, *A note on attaining diameter two properties in Lipschitz-free spaces*,
  arXiv:2604.05569 (2026) (source licensed under CC BY 4.0).
-/

public section

open Metric Set
open scoped Topology

namespace PaperLib.NormedSpace

section Bourgain

private lemma exists_fin_strongDual_ball_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (WeakSpace ℝ E)} (hU : IsOpen U) {x₀ : E}
    (hx₀ : toWeakSpace ℝ E x₀ ∈ U) :
    ∃ (m : ℕ) (g : Fin m → StrongDual ℝ E) (δ : ℝ), 0 < δ ∧
      { x : E | ∀ j : Fin m, |g j x - g j x₀| < δ } ⊆ (toWeakSpace ℝ E) ⁻¹' U := by
  let f : WeakSpace ℝ E → (StrongDual ℝ E → ℝ) := fun x φ ↦ φ ((toWeakSpace ℝ E).symm x)
  have hf_open : @IsOpen (WeakSpace ℝ E) (TopologicalSpace.induced f Pi.topologicalSpace) U := hU
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hf_open
  have hfx₀ : f (toWeakSpace ℝ E x₀) ∈ W := by
    rw [← Set.mem_preimage, hW_eq]
    exact hx₀
  have hW_nhds : W ∈ 𝓝 (f (toWeakSpace ℝ E x₀)) := hW_open.mem_nhds hfx₀
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  obtain ⟨I, t, ht_nhds, hpi_sub⟩ := hW_nhds
  have hr : ∀ φ : StrongDual ℝ E, ∃ r : ℝ, 0 < r ∧ Metric.ball (φ x₀) r ⊆ t φ := fun φ ↦
    Metric.mem_nhds_iff.mp (by simpa [f] using ht_nhds φ)
  choose r hr_pos hr_sub using hr
  by_cases hI : I.Nonempty
  · let δ : ℝ := I.inf' hI r
    have hδ : 0 < δ := (Finset.lt_inf'_iff hI).mpr fun φ _ ↦ hr_pos φ
    refine ⟨I.card, fun j ↦ (I.equivFin.symm j).val, δ, hδ, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ ?_
    let j : Fin I.card := I.equivFin ⟨φ, hφ⟩
    have hdist : dist (f (toWeakSpace ℝ E x) φ) (φ x₀) < r φ := by
      have hgx : |φ x - φ x₀| < δ := by simpa [j] using hx j
      have hle : δ ≤ r φ := Finset.inf'_le r hφ
      simpa [f, Real.dist_eq] using hgx.trans_le hle
    exact hr_sub φ hdist
  · refine ⟨0, Fin.elim0, 1, one_pos, fun x _ ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ ?_
    exfalso
    exact hI ⟨φ, hφ⟩

private lemma exists_pos_convexComb_of_mem_convexHull {F : Type*} [AddCommGroup F] [Module ℝ F]
    {s : Set F} {z : F} (hz : z ∈ convexHull ℝ s) :
    ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
      (e : Fin n → F), (∀ i, e i ∈ s) ∧ z = ∑ i, w i • e i := by
  classical
  obtain ⟨ι, _, w', e', hw'0, hw'1, he's, hz_eq⟩ := mem_convexHull_iff_exists_fintype.mp hz
  let t : Finset ι := Finset.univ.filter fun i ↦ 0 < w' i
  have ht_ne : t.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hw'_zero : ∀ i : ι, w' i = 0 := fun i ↦ by
      have hi : i ∉ t := h_empty ▸ Finset.notMem_empty i
      rw [Finset.mem_filter] at hi
      exact le_antisymm (not_lt.mp fun hlt ↦ hi ⟨Finset.mem_univ i, hlt⟩) (hw'0 i)
    have hsum0 : ∑ i : ι, w' i = 0 := Finset.sum_eq_zero fun i _ ↦ hw'_zero i
    linarith
  let n : ℕ := t.card
  have hn : 0 < n := Finset.card_pos.mpr ht_ne
  let σ : Fin n ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨n, hn, fun i ↦ w' (σ i).val, fun i ↦ (Finset.mem_filter.mp (σ i).property).2, ?_,
    fun i ↦ e' (σ i).val, fun i ↦ he's (σ i).val, ?_⟩
  · calc
      ∑ i : Fin n, w' (σ i).val = ∑ i : t, w' i.val := Equiv.sum_comp σ fun i : t ↦ w' i.val
      _ = ∑ i ∈ t, w' i := Finset.sum_coe_sort t w'
      _ = ∑ i : ι, w' i := by
        refine Finset.sum_subset (Finset.subset_univ t) fun i _ hi ↦ ?_
        rw [Finset.mem_filter] at hi
        exact le_antisymm (not_lt.mp fun hlt ↦ hi ⟨Finset.mem_univ i, hlt⟩) (hw'0 i)
      _ = 1 := hw'1
  · calc
      z = ∑ i : ι, w' i • e' i := hz_eq.symm
      _ = ∑ i ∈ t, w' i • e' i := by
        refine (Finset.sum_subset (Finset.subset_univ t) fun i _ hi ↦ ?_).symm
        rw [Finset.mem_filter] at hi
        have hzero : w' i = 0 :=
          le_antisymm (not_lt.mp fun hlt ↦ hi ⟨Finset.mem_univ i, hlt⟩) (hw'0 i)
        simp [hzero]
      _ = ∑ i : t, w' i.val • e' i.val := (Finset.sum_coe_sort t fun i ↦ w' i • e' i).symm
      _ = ∑ i : Fin n, w' (σ i).val • e' (σ i).val :=
        (Equiv.sum_comp σ fun i : t ↦ w' i.val • e' i.val).symm

private lemma slice_subset_ball_of_extremePoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : StrongDual ℝ E} (hf₀ : f₀ ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    {m : ℕ} (T : E →L[ℝ] (Fin m → ℝ))
    (hK_comp : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)))
    (hK_conv : Convex ℝ (closure (T '' Metric.closedBall (0 : E) 1)))
    {e : Fin m → ℝ}
    (he : e ∈ (closure (T '' Metric.closedBall (0 : E) 1)).extremePoints ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ (f : StrongDual ℝ E) (α : ℝ),
      f ∈ Metric.sphere (0 : StrongDual ℝ E) 1 ∧ 0 < α ∧
        ∀ x ∈ slice f α, T x ∈ Metric.ball e r := by
  classical
  let K : Set (Fin m → ℝ) := closure (T '' Metric.closedBall (0 : E) 1)
  obtain ⟨l, c, hl_lt, hl_gt⟩ := hK_comp.exists_strongDual_slice_subset hK_conv he
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  let φ : (Fin m → ℝ) →L[ℝ] ℝ := -l
  let d : ℝ := -c
  let ψ : StrongDual ℝ E := φ.comp T
  have hd_lt : d < φ e := neg_lt_neg hl_lt
  have hd_gt : ∀ y ∈ K \ Metric.ball e r, φ y < d := fun y hy ↦ neg_lt_neg (hl_gt y hy)
  have hK_le : ∀ y ∈ K, φ y ≤ ‖ψ‖ := by
    intro y hy
    have hsub : T '' Metric.closedBall (0 : E) 1 ⊆ φ ⁻¹' Set.Iic ‖ψ‖ := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      calc
        φ (T x) = ψ x := rfl
        _ ≤ |ψ x| := le_abs_self _
        _ = ‖ψ x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖x‖ := ψ.le_opNorm x
        _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg ψ)
        _ = ‖ψ‖ := mul_one _
    exact closure_minimal hsub (isClosed_Iic.preimage φ.continuous) hy
  by_cases hψ : ψ = 0
  · refine ⟨f₀, 1, hf₀, one_pos, fun x hx ↦ ?_⟩
    have hK_zero : ∀ y ∈ K, φ y = 0 := by
      intro y hy
      have hsub : T '' Metric.closedBall (0 : E) 1 ⊆ φ ⁻¹' {0} := by
        rintro _ ⟨z, -, rfl⟩
        change ψ z = 0
        simp [hψ]
      exact closure_minimal hsub (isClosed_singleton.preimage φ.continuous) hy
    have hx_K : T x ∈ K :=
      subset_closure (Set.mem_image_of_mem T (slice_subset_closedBall f₀ 1 hx))
    have he_K : e ∈ K := extremePoints_subset he
    by_contra hx_not_ball
    have hφx_lt : φ (T x) < d := hd_gt (T x) ⟨hx_K, hx_not_ball⟩
    rw [hK_zero (T x) hx_K] at hφx_lt
    rw [hK_zero e he_K] at hd_lt
    linarith
  · let N : ℝ := ‖ψ‖
    have hN : 0 < N := norm_pos_iff.mpr hψ
    let f : StrongDual ℝ E := N⁻¹ • ψ
    let α : ℝ := (N - d) / N
    have hf_sphere : f ∈ Metric.sphere (0 : StrongDual ℝ E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le),
        inv_mul_cancel₀ hN.ne']
    have he_le : φ e ≤ N := hK_le e (extremePoints_subset he)
    have hα : 0 < α := div_pos (by linarith) hN
    refine ⟨f, α, hf_sphere, hα, fun x hx ↦ ?_⟩
    have hx_K : T x ∈ K :=
      subset_closure (Set.mem_image_of_mem T (slice_subset_closedBall f α hx))
    have hlt_f : 1 - α < f x := (mem_slice_iff.mp hx).2
    have hlt_φ : d < φ (T x) := by
      have hmul : N * (1 - α) < N * f x := mul_lt_mul_of_pos_left hlt_f hN
      have h1 : N * (1 - α) = d := by
        dsimp only [α]
        field_simp [hN.ne']
        ring
      have h2 : N * f x = φ (T x) := by
        change N * (N⁻¹ * ψ x) = ψ x
        rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
      linarith
    by_contra hx_not_ball
    exact lt_asymm hlt_φ (hd_gt (T x) ⟨hx_K, hx_not_ball⟩)

/-- **Bourgain's lemma**: in any nontrivial real normed space, every nonempty relatively weakly
open subset of the closed unit ball contains a finite convex combination of slices of the closed
unit ball. -/
theorem exists_convexCombSlices_subset_of_isWeakOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {U : Set (WeakSpace ℝ E)} (hU : IsOpen U)
    (hne : ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∃ f : Fin n → StrongDual ℝ E, (∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1) ∧
        ∃ α : Fin n → ℝ, (∀ i, 0 < α i) ∧
          convexCombSlices n w f α ⊆ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1 := by
  obtain ⟨x₀, hx₀_U, hx₀_ball⟩ := hne
  obtain ⟨m, g, δ, hδ, hg_sub⟩ := exists_fin_strongDual_ball_subset hU hx₀_U
  let T : E →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi g
  let K : Set (Fin m → ℝ) := closure (T '' Metric.closedBall (0 : E) 1)
  have hT_bdd : Bornology.IsBounded (T '' Metric.closedBall (0 : E) 1) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := ‖T‖)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc
      ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  have hK_comp : IsCompact K := hT_bdd.isCompact_closure
  have hK_conv : Convex ℝ K := ((convex_closedBall (0 : E) 1).linear_image T.toLinearMap).closure
  have hTx₀_K : T x₀ ∈ K := subset_closure (Set.mem_image_of_mem T hx₀_ball)
  rw [← closure_convexHull_extremePoints hK_comp hK_conv] at hTx₀_K
  obtain ⟨z, hz_hull, hz_ball⟩ :=
    Metric.mem_closure_iff.mp hTx₀_K (δ / 2) (half_pos hδ)
  obtain ⟨n, hn, w, hw₀, hw₁, e, he, rfl⟩ := exists_pos_convexComb_of_mem_convexHull hz_hull
  obtain ⟨f₀, hf₀_norm, -⟩ := exists_dual_vector' ℝ (0 : E)
  have hf₀_sphere : f₀ ∈ Metric.sphere (0 : StrongDual ℝ E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hf₀_norm
  have hslice : ∀ i : Fin n, ∃ (fi : StrongDual ℝ E) (αi : ℝ),
      fi ∈ Metric.sphere (0 : StrongDual ℝ E) 1 ∧ 0 < αi ∧
        ∀ x ∈ slice fi αi, T x ∈ Metric.ball (e i) (δ / 2) :=
    fun i ↦ slice_subset_ball_of_extremePoint hf₀_sphere T hK_comp hK_conv (he i) (half_pos hδ)
  choose f α hf_sphere hα_pos hball using hslice
  refine ⟨n, hn, w, hw₀, hw₁, f, hf_sphere, α, hα_pos, fun x hx ↦ ?_⟩
  refine ⟨hg_sub ?_, convexCombSlices_subset_closedBall (fun i ↦ (hw₀ i).le) hw₁ f α hx⟩
  obtain ⟨y, hy, rfl⟩ := mem_convexCombSlices_iff.mp hx
  have hTsum : T (∑ i, w i • y i) - ∑ i, w i • e i = ∑ i, w i • (T (y i) - e i) := by
    rw [map_sum]
    simp only [map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  have hnorm_sum : ‖T (∑ i, w i • y i) - ∑ i, w i • e i‖ ≤ δ / 2 := by
    rw [hTsum]
    calc
      ‖∑ i, w i • (T (y i) - e i)‖ ≤ ∑ i, ‖w i • (T (y i) - e i)‖ := norm_sum_le _ _
      _ = ∑ i, w i * ‖T (y i) - e i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw₀ i).le]
      _ ≤ ∑ i, w i * (δ / 2) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (hball i (y i) (hy i))).le (hw₀ i).le
      _ = δ / 2 := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hdist_total : ‖T (∑ i, w i • y i) - T x₀‖ < δ := by
    calc
      ‖T (∑ i, w i • y i) - T x₀‖
        = ‖(T (∑ i, w i • y i) - ∑ i, w i • e i) + (∑ i, w i • e i - T x₀)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖T (∑ i, w i • y i) - ∑ i, w i • e i‖ + ‖∑ i, w i • e i - T x₀‖ :=
        norm_add_le _ _
      _ < δ / 2 + δ / 2 := by
        have hz_norm : ‖∑ i, w i • e i - T x₀‖ < δ / 2 := by
          simpa only [dist_eq_norm, norm_sub_rev] using hz_ball
        linarith
      _ = δ := add_halves δ
  intro j
  have hj_le : |g j (∑ i, w i • y i) - g j x₀| ≤ ‖T (∑ i, w i • y i) - T x₀‖ := by
    simpa [T, Real.norm_eq_abs] using norm_le_pi_norm (T (∑ i, w i • y i) - T x₀) j
  exact hj_le.trans_lt hdist_total

end Bourgain

/-! ### Implications from strong and attaining strong diameter-two properties -/

section Implications

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- On a nontrivial real normed space, the strong diameter two property (`SD2P`) implies the
diameter two property (`D2P`). -/
theorem HasSD2P.hasD2P (h : HasSD2P E) : HasD2P E := by
  intro U hU hne
  obtain ⟨n, hn, w, hw₀, hw₁, f, hf, α, hα, hsub⟩ :=
    exists_convexCombSlices_subset_of_isWeakOpen hU hne
  have hle : Metric.diam ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1) ≤ 2 := by
    simpa only [mul_one] using
      Metric.diam_le_of_subset_closedBall zero_le_one Set.inter_subset_right
  have hbdd : Bornology.IsBounded ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1) :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset Set.inter_subset_right
  have hge : 2 ≤ Metric.diam ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1) := by
    rw [← h n hn w hw₀ hw₁ f hf α hα]
    exact Metric.diam_mono hsub hbdd
  exact le_antisymm hle hge

/-- On a nontrivial real normed space, the attaining strong diameter two property (`ASD2P`) implies
the attaining diameter two property (`AD2P`). -/
theorem HasASD2P.hasAD2P (h : HasASD2P E) : HasAD2P E := by
  intro U hU hne
  obtain ⟨n, hn, w, hw₀, hw₁, f, hf, α, hα, hsub⟩ :=
    exists_convexCombSlices_subset_of_isWeakOpen hU hne
  obtain ⟨x, hx, y, hy, hdist⟩ := h n hn w hw₀ hw₁ f hf α hα
  exact ⟨x, hsub hx, y, hsub hy, hdist⟩

end Global

section Local

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single-term convex combination of slices with weight `1` equals the underlying slice. -/
@[simp]
theorem convexCombSlices_one (xStar : StrongDual ℝ E) (α : ℝ) :
    convexCombSlices 1 (fun _ ↦ 1) (fun _ ↦ xStar) (fun _ ↦ α) = slice xStar α := by
  ext x
  simp only [mem_convexCombSlices_iff, Fin.sum_univ_one, one_smul]
  exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ hy 0, fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩⟩

/-- On any real seminormed space, the strong diameter two property (`SD2P`) implies the local
diameter two property (`LD2P`) by specializing to `n = 1`. -/
theorem HasSD2P.hasLD2P (h : HasSD2P E) : HasLD2P E := by
  intro xStar hxStar α hα
  simpa only [convexCombSlices_one] using h 1 one_pos (fun _ ↦ 1) (fun _ ↦ one_pos)
    (by simp) (fun _ ↦ xStar) (fun _ ↦ hxStar) (fun _ ↦ α) (fun _ ↦ hα)

/-- On any real seminormed space, the attaining strong diameter two property (`ASD2P`) implies the
attaining local diameter two property (`ALD2P`) by specializing to `n = 1`. -/
theorem HasASD2P.hasALD2P (h : HasASD2P E) : HasALD2P E := by
  intro xStar hxStar α hα
  simpa only [convexCombSlices_one] using h 1 one_pos (fun _ ↦ 1) (fun _ ↦ one_pos)
    (by simp) (fun _ ↦ xStar) (fun _ ↦ hxStar) (fun _ ↦ α) (fun _ ↦ hα)

end Local

end Implications

/-! ### Benchmark negative and dimension-separation witnesses -/

section Witnesses

/-- The real line `ℝ` does not have the diameter two property (`D2P`). -/
theorem not_hasD2P_real : ¬ HasD2P ℝ := fun h ↦ not_hasLD2P_real h.hasLD2P

/-- The real line `ℝ` does not have the attaining diameter two property (`AD2P`). -/
theorem not_hasAD2P_real : ¬ HasAD2P ℝ := fun h ↦ not_hasD2P_real h.hasD2P

/-- `PUnit` does not have the attaining diameter two property (`AD2P`), illustrating together with
`PaperLib.NormedSpace.hasASD2P_punit` that `[Nontrivial E]` is sharp in
`PaperLib.NormedSpace.HasASD2P.hasAD2P`. -/
theorem not_hasAD2P_punit : ¬ HasAD2P PUnit := fun h ↦ not_hasD2P_punit h.hasD2P

private lemma prod_avg_mem_sphere :
    ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) ∈
      Metric.sphere (0 : StrongDual ℝ (ℝ × ℝ)) 1 := by
  let xStar : StrongDual ℝ (ℝ × ℝ) :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hle : ‖xStar‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul, Real.norm_eq_abs, Prod.norm_def]
    have hx : |p.1| ≤ max ‖p.1‖ ‖p.2‖ := by simp [Real.norm_eq_abs]
    have hy : |p.2| ≤ max ‖p.1‖ ‖p.2‖ := by simp [Real.norm_eq_abs]
    have hval : |xStar p| ≤ (1 / 2 : ℝ) * (|p.1| + |p.2|) := by
      change |(1 / 2 : ℝ) * (p.1 + p.2)| ≤ _
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (abs_add_le p.1 p.2) (by norm_num)
    linarith
  have hge : 1 ≤ ‖xStar‖ := by
    have h11 : ‖((1, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    have hx11 : ‖xStar (1, 1)‖ ≤ ‖xStar‖ * ‖((1, 1) : ℝ × ℝ)‖ := xStar.le_opNorm (1, 1)
    have hval : xStar (1, 1) = 1 := by
      change (1 / 2 : ℝ) * ((1 : ℝ) + 1) = 1
      norm_num
    rw [hval, h11, mul_one, norm_one] at hx11
    exact hx11
  rw [Metric.mem_sphere, dist_zero_right]
  exact show ‖xStar‖ = 1 from le_antisymm hle hge

/-- On `ℝ × ℝ` equipped with the supremum norm, the diagonal slice fails diameter `2`, so
`ℝ × ℝ` does not have `PaperLib.NormedSpace.HasLD2P`. -/
theorem not_hasLD2P_prod_real : ¬ HasLD2P (ℝ × ℝ) := by
  intro h
  let xStar : StrongDual ℝ (ℝ × ℝ) :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdiam := h xStar prod_avg_mem_sphere (1 / 4) (by norm_num)
  have hle : Metric.diam (slice xStar (1 / 4)) ≤ 1 / 2 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun p hp q hq ↦ ?_
    rw [mem_slice_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hp hq
    have hp_sum : (3 / 2 : ℝ) < p.1 + p.2 := by
      have hp' : 1 - (1 / 4 : ℝ) < (1 / 2 : ℝ) * (p.1 + p.2) := hp.2
      linarith
    have hq_sum : (3 / 2 : ℝ) < q.1 + q.2 := by
      have hq' : 1 - (1 / 4 : ℝ) < (1 / 2 : ℝ) * (q.1 + q.2) := hq.2
      linarith
    have hp1 : (1 / 2 : ℝ) < p.1 := by linarith [(abs_le.mp hp.1.2).2]
    have hp2 : (1 / 2 : ℝ) < p.2 := by linarith [(abs_le.mp hp.1.1).2]
    have hq1 : (1 / 2 : ℝ) < q.1 := by linarith [(abs_le.mp hq.1.2).2]
    have hq2 : (1 / 2 : ℝ) < q.2 := by linarith [(abs_le.mp hq.1.1).2]
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    exact ⟨⟨by linarith [(abs_le.mp hq.1.1).2], by linarith [(abs_le.mp hp.1.1).2]⟩,
      ⟨by linarith [(abs_le.mp hq.1.2).2], by linarith [(abs_le.mp hp.1.2).2]⟩⟩
  linarith

/-- On `ℝ × ℝ` equipped with the supremum norm, `PaperLib.NormedSpace.HasD2P` fails. -/
theorem not_hasD2P_prod_real : ¬ HasD2P (ℝ × ℝ) := fun h ↦ not_hasLD2P_prod_real h.hasLD2P

/-- On `ℝ × ℝ` equipped with the supremum norm, `PaperLib.NormedSpace.HasSD2P` fails. -/
theorem not_hasSD2P_prod_real : ¬ HasSD2P (ℝ × ℝ) := fun h ↦ not_hasLD2P_prod_real h.hasLD2P

/-- On `ℝ × ℝ` equipped with the supremum norm, `PaperLib.NormedSpace.HasAD2P` fails. -/
theorem not_hasAD2P_prod_real : ¬ HasAD2P (ℝ × ℝ) := fun h ↦ not_hasD2P_prod_real h.hasD2P

/-- On `ℝ × ℝ` equipped with the supremum norm, `PaperLib.NormedSpace.HasASD2P` fails. -/
theorem not_hasASD2P_prod_real : ¬ HasASD2P (ℝ × ℝ) := fun h ↦ not_hasSD2P_prod_real h.hasSD2P

end Witnesses

end PaperLib.NormedSpace
