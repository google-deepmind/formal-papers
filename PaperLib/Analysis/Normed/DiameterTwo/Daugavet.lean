module

public import PaperLib.Analysis.Normed.DiameterTwo.Basic

/-!
# Daugavet Property and Diameter-Two Consequences

This module develops slice-dropping geometry for the Daugavet property and proves that every real
seminormed space with the Daugavet property satisfies the strong diameter-two property (`HasSD2P`)
and hence the local diameter-two property (`HasLD2P`).

## Main results

* `PaperLib.NormedSpace.HasDaugavetProperty.exists_slice_subset_forall_norm_add_ge` and
  `PaperLib.NormedSpace.HasDaugavetProperty.exists_slice_subset_forall_norm_sub_ge`:
  every slice contains a subslice whose points are arbitrarily close to distance `2` from `-x` and
  from `x`, respectively, for any unit vector `x`.
* `PaperLib.NormedSpace.HasDaugavetProperty.exists_mem_convexCombSlices_norm_gt`:
  every convex combination of slices in a Daugavet space contains vectors of norm arbitrarily close
  to `1`.
* `PaperLib.NormedSpace.HasDaugavetProperty.hasSD2P`:
  the Daugavet property implies the strong diameter-two property (`HasSD2P`).
* `PaperLib.NormedSpace.HasDaugavetProperty.hasLD2P`:
  the Daugavet property implies the local diameter-two property (`HasLD2P`).

## References

* V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. **352** (2000), no. 2, 855–873,
  DOI `10.1090/s0002-9947-99-02377-6`.
* R. Shvydkoy, *Geometric aspects of the Daugavet property*,
  J. Funct. Anal. **176** (2000), no. 2, 198–212, DOI `10.1006/jfan.2000.3626`.
* T. A. Abrahamsen, V. Lima, and O. Nygaard, *Remarks on diameter 2 properties*,
  J. Convex Anal. **20** (2013), no. 2, 439–452, DOI `10.68381/jca20026`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0603-3`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. W. Weis, *Analysis in Banach Spaces*, Springer,
  2016, DOI `10.1007/978-3-319-48520-1`.
* Jaan Kristjan Kaasik, *A note on attaining diameter two properties in Lipschitz-free spaces*,
  arXiv:2604.05569 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NormedSpace

section Daugavet

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dual_apply_le_one {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {z : E} (hz : ‖z‖ ≤ 1) :
    f z ≤ 1 :=
  calc
    f z ≤ ‖f z‖ := Real.le_norm_self _
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ = 1 * ‖z‖ := by rw [hf]
    _ = ‖z‖ := one_mul _
    _ ≤ 1 := hz

private lemma dual_apply_le_norm {f : StrongDual ℝ E} (hf : ‖f‖ = 1) (z : E) :
    f z ≤ ‖z‖ :=
  calc
    f z ≤ ‖f z‖ := Real.le_norm_self _
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ = ‖z‖ := by rw [hf, one_mul]

/-- If a real seminormed space `E` has the Daugavet property, then for every unit vector `x`,
every slice `slice xStar α` (`‖xStar‖ = 1`, `0 < α`), and every `ε > 0`, there exist a norm-one
functional `yStar` and `β > 0` such that `slice yStar β ⊆ slice xStar α` and every
`y ∈ slice yStar β` satisfies `2 - ε < ‖x + y‖`. -/
theorem HasDaugavetProperty.exists_slice_subset_forall_norm_add_ge
    (h : HasDaugavetProperty E) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1)
    {xStar : StrongDual ℝ E} (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ yStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ β : ℝ, 0 < β ∧
      slice yStar β ⊆ slice xStar α ∧ ∀ y ∈ slice yStar β, 2 - ε < ‖x + y‖ := by
  let δ : ℝ := min (min α ε) 1 / 8
  have hδ : 0 < δ := by positivity
  have hδα : 8 * δ ≤ α := by dsimp [δ]; linarith [min_le_left (min α ε) 1, min_le_left α ε]
  have hδε : 8 * δ ≤ ε := by dsimp [δ]; linarith [min_le_left (min α ε) 1, min_le_right α ε]
  have hδ1 : 8 * δ ≤ 1 := by dsimp [δ]; linarith [min_le_right (min α ε) 1]
  have hx_norm : ‖x‖ = 1 := by simpa using hx
  have hxStar_norm : ‖xStar‖ = 1 := by simpa using hxStar
  have hnegx : -x ∈ Metric.sphere (0 : E) 1 := by simpa using hx
  obtain ⟨y₀, hy₀, hdist⟩ := (hasDaugavetProperty_iff.mp h) (-x) hnegx xStar hxStar δ hδ δ hδ
  rw [mem_slice_iff] at hy₀
  have hxy_eq : -x - y₀ = -(y₀ + x) := by abel
  rw [hxy_eq, norm_neg] at hdist
  have hne : ‖y₀ + x‖ ≠ 0 := by linarith
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ (y₀ + x) hne
  have hg_sum : 2 - δ ≤ g y₀ + g x := by
    have hval : g y₀ + g x = ‖y₀ + x‖ := by simpa [map_add] using hg_val
    linarith
  have hgy₀_le : g y₀ ≤ 1 := dual_apply_le_one hg_norm hy₀.1
  have hgx_le : g x ≤ 1 := dual_apply_le_one hg_norm hx_norm.le
  have hgy₀_ge : 1 - δ ≤ g y₀ := by linarith
  have hgx_ge : 1 - δ ≤ g x := by linarith
  let h₀ : StrongDual ℝ E := xStar + g
  have hh₀_val : 2 - 2 * δ < h₀ y₀ := by
    rw [show h₀ y₀ = xStar y₀ + g y₀ from add_apply xStar g y₀]
    linarith [hy₀.2, hgy₀_ge]
  have hh₀_le : h₀ y₀ ≤ ‖h₀‖ :=
    calc
      h₀ y₀ ≤ ‖h₀ y₀‖ := Real.le_norm_self _
      _ ≤ ‖h₀‖ * ‖y₀‖ := h₀.le_opNorm y₀
      _ ≤ ‖h₀‖ * 1 := mul_le_mul_of_nonneg_left hy₀.1 (norm_nonneg h₀)
      _ = ‖h₀‖ := mul_one _
  have hh₀_gt : 2 - 2 * δ < ‖h₀‖ := lt_of_lt_of_le hh₀_val hh₀_le
  have hh₀_pos : 0 < ‖h₀‖ := by linarith [hh₀_gt]
  have hh₀_slice : ∀ y ∈ slice (‖h₀‖⁻¹ • h₀) (1 - (2 - 3 * δ) / ‖h₀‖),
      2 - 3 * δ < xStar y + g y := by
    intro y hy
    rw [mem_slice_iff, smul_apply, smul_eq_mul] at hy
    have hdiv : (2 - 3 * δ) / ‖h₀‖ < ‖h₀‖⁻¹ * h₀ y := by linarith [hy.2]
    rw [inv_mul_eq_div, div_lt_div_iff_of_pos_right hh₀_pos] at hdiv
    simpa [h₀, add_apply] using hdiv
  refine ⟨‖h₀‖⁻¹ • h₀, ?_, 1 - (2 - 3 * δ) / ‖h₀‖, ?_, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hh₀_pos.le), inv_mul_cancel₀ hh₀_pos.ne']
  · rw [sub_pos, div_lt_one hh₀_pos]
    linarith [hh₀_gt]
  · intro y hy
    have hhy_gt := hh₀_slice y hy
    have hy1 : ‖y‖ ≤ 1 := (mem_slice_iff.mp hy).1
    have hgy_le : g y ≤ 1 := dual_apply_le_one hg_norm hy1
    exact mem_slice_iff.mpr ⟨hy1, by linarith⟩
  · intro y hy
    have hhy_gt := hh₀_slice y hy
    have hxStar_y_le : xStar y ≤ 1 := dual_apply_le_one hxStar_norm (mem_slice_iff.mp hy).1
    have hgy_gt : 1 - 3 * δ < g y := by linarith
    have hg_add_gt : 2 - ε < g (x + y) := by
      rw [map_add]
      linarith [hgx_ge, hgy_gt]
    exact lt_of_lt_of_le hg_add_gt (dual_apply_le_norm hg_norm (x + y))

/-- If a real seminormed space `E` has the Daugavet property, then for every unit vector `x`,
every slice `slice xStar α` (`‖xStar‖ = 1`, `0 < α`), and every `ε > 0`, there exist a norm-one
functional `yStar` and `β > 0` such that `slice yStar β ⊆ slice xStar α` and every
`y ∈ slice yStar β` satisfies `2 - ε < ‖x - y‖`. -/
theorem HasDaugavetProperty.exists_slice_subset_forall_norm_sub_ge
    (h : HasDaugavetProperty E) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1)
    {xStar : StrongDual ℝ E} (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ yStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ β : ℝ, 0 < β ∧
      slice yStar β ⊆ slice xStar α ∧ ∀ y ∈ slice yStar β, 2 - ε < ‖x - y‖ := by
  have hnegx : -x ∈ Metric.sphere (0 : E) 1 := by simpa using hx
  obtain ⟨yStar, hyStar, β, hβ, hsub, hnorm⟩ :=
    h.exists_slice_subset_forall_norm_add_ge hnegx hxStar hα hε
  refine ⟨yStar, hyStar, β, hβ, hsub, fun y hy ↦ ?_⟩
  have heq : x - y = -(-x + y) := by abel
  rw [heq, norm_neg]
  exact hnorm y hy

private lemma exists_mem_slice_norm_add_smul_gt (h : HasDaugavetProperty E) (u : E)
    {c : ℝ} (hc : 0 < c) {xStar : StrongDual ℝ E}
    (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α : ℝ} (hα : 0 < α)
    {η : ℝ} (hη : 0 < η) :
    ∃ y ∈ slice xStar α, ‖u‖ + c - η < ‖u + c • y‖ := by
  by_cases hu : ‖u‖ = 0
  · obtain ⟨y, hy, hy_norm⟩ := exists_mem_slice_norm_eq_one hxStar hα
    refine ⟨y, hy, ?_⟩
    have hsub : ‖c • y‖ = ‖(u + c • y) - u‖ := by congr 1; abel
    have hle : c ≤ ‖u + c • y‖ :=
      calc
        c = c * ‖y‖ := by rw [hy_norm, mul_one]
        _ = ‖c • y‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
        _ = ‖(u + c • y) - u‖ := hsub
        _ ≤ ‖u + c • y‖ + ‖u‖ := norm_sub_le _ _
        _ = ‖u + c • y‖ := by rw [hu, add_zero]
    linarith
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    let x : E := ‖u‖⁻¹ • u
    have hx_norm : ‖x‖ = 1 := by
      simp [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu]
    have hnegx : -x ∈ Metric.sphere (0 : E) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx_norm
    let M : ℝ := max ‖u‖ c
    have hM_pos : 0 < M := lt_of_lt_of_le hc (le_max_right _ _)
    have hMu : 0 ≤ M - ‖u‖ := sub_nonneg.mpr (le_max_left _ _)
    have hMc : 0 ≤ M - c := sub_nonneg.mpr (le_max_right _ _)
    obtain ⟨y, hy, hdist⟩ := (hasDaugavetProperty_iff_forall_lt.mp h) (-x) hnegx xStar hxStar α hα
      (η / M) (div_pos hη hM_pos)
    have hxy_gt : 2 - η / M < ‖x + y‖ := by
      have heq : -x - y = -(x + y) := by abel
      rwa [heq, norm_neg] at hdist
    have hM_gt : 2 * M - η < M * ‖x + y‖ := by
      have hmul := mul_lt_mul_of_pos_left hxy_gt hM_pos
      rw [mul_sub, mul_div_cancel₀ _ hM_pos.ne', mul_comm M 2] at hmul
      exact hmul
    have hu_eq : ‖u‖ • x = u := by
      simp [x, smul_smul, mul_inv_cancel₀ hu]
    have hsplit : M • (x + y) = (u + c • y) + ((M - ‖u‖) • x + (M - c) • y) :=
      calc
        M • (x + y) = (‖u‖ • x + c • y) + ((M - ‖u‖) • x + (M - c) • y) := by
          simp only [sub_smul, smul_add]
          abel
        _ = (u + c • y) + ((M - ‖u‖) • x + (M - c) • y) := by rw [hu_eq]
    have hnorm_le : ‖M • (x + y)‖ ≤ ‖u + c • y‖ + (2 * M - ‖u‖ - c) := by
      rw [hsplit]
      have hy1 : ‖y‖ ≤ 1 := (mem_slice_iff.mp hy).1
      calc
        ‖(u + c • y) + ((M - ‖u‖) • x + (M - c) • y)‖
            ≤ ‖u + c • y‖ + ‖(M - ‖u‖) • x + (M - c) • y‖ := norm_add_le _ _
        _ ≤ ‖u + c • y‖ + (‖(M - ‖u‖) • x‖ + ‖(M - c) • y‖) := by
            gcongr; exact norm_add_le _ _
        _ = ‖u + c • y‖ + ((M - ‖u‖) * 1 + (M - c) * ‖y‖) := by
            rw [norm_smul (M - ‖u‖), norm_smul (M - c),
              Real.norm_of_nonneg hMu, Real.norm_of_nonneg hMc, hx_norm]
        _ ≤ ‖u + c • y‖ + ((M - ‖u‖) * 1 + (M - c) * 1) := by gcongr
        _ = ‖u + c • y‖ + (2 * M - ‖u‖ - c) := by ring
    have hM_norm : ‖M • (x + y)‖ = M * ‖x + y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
    refine ⟨y, hy, ?_⟩
    linarith

private lemma exists_mem_slice_norm_sub_smul_gt (h : HasDaugavetProperty E) (u : E)
    {c : ℝ} (hc : 0 < c) {xStar : StrongDual ℝ E}
    (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α : ℝ} (hα : 0 < α)
    {η : ℝ} (hη : 0 < η) :
    ∃ y ∈ slice xStar α, ‖u‖ + c - η < ‖u - c • y‖ := by
  obtain ⟨y, hy, hgt⟩ := exists_mem_slice_norm_add_smul_gt h (-u) hc hxStar hα hη
  refine ⟨y, hy, ?_⟩
  have heq : -u + c • y = -(u - c • y) := by abel
  rw [norm_neg, heq, norm_neg] at hgt
  exact hgt

private lemma exists_forall_mem_slice_norm_sub_sum_gt (h : HasDaugavetProperty E) :
    ∀ (n : ℕ) (u : E) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i)
      (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
      (α : Fin n → ℝ) (_ : ∀ i, 0 < α i) {δ : ℝ} (_ : 0 < δ),
      ∃ y : Fin n → E, (∀ i, y i ∈ slice (f i) (α i)) ∧
        ‖u‖ + (∑ i, w i) - δ < ‖u - ∑ i, w i • y i‖
  | 0, u, _, _, _, _, _, _, δ, hδ =>
      ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hδ]⟩
  | n + 1, u, w, hw, f, hf, α, hα, δ, hδ => by
      obtain ⟨y', hy', hgt'⟩ := exists_forall_mem_slice_norm_sub_sum_gt h n u
        (fun i ↦ w i.castSucc) (fun i ↦ hw i.castSucc)
        (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
        (fun i ↦ α i.castSucc) (fun i ↦ hα i.castSucc) (half_pos hδ)
      obtain ⟨y_last, hy_last, hgt_last⟩ := exists_mem_slice_norm_sub_smul_gt h
        (u - ∑ i, w i.castSucc • y' i) (hw (Fin.last n)) (hf (Fin.last n))
        (hα (Fin.last n)) (half_pos hδ)
      refine ⟨Fin.snoc y' y_last,
        Fin.lastCases (by simpa only [Fin.snoc_last] using hy_last)
          (fun i ↦ by simpa only [Fin.snoc_castSucc] using hy' i), ?_⟩
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have heq : u - (∑ i : Fin n, w i.castSucc • y' i + w (Fin.last n) • y_last) =
          (u - ∑ i : Fin n, w i.castSucc • y' i) - w (Fin.last n) • y_last := by abel
      rw [heq]
      linarith

/-- In a real seminormed space with the Daugavet property, every convex combination of slices
with positive weights summing to `1`, norm-one functionals, and positive parameters contains
elements of norm arbitrarily close to `1`. -/
theorem HasDaugavetProperty.exists_mem_convexCombSlices_norm_gt
    (h : HasDaugavetProperty E) {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hw₁ : ∑ i, w i = 1) {f : Fin n → StrongDual ℝ E}
    (hf : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ ∈ convexCombSlices n w f α, 1 - δ < ‖μ‖ := by
  cases n with
  | zero => exact False.elim (lt_irrefl 0 hn)
  | succ m =>
      obtain ⟨y, hy, hgt⟩ :=
        exists_forall_mem_slice_norm_sub_sum_gt h (m + 1) 0 w hw f hf α hα hδ
      refine ⟨∑ i, w i • y i, ⟨y, hy, rfl⟩, ?_⟩
      simpa [hw₁] using hgt

/-- Every real seminormed space with the Daugavet property has the strong diameter-two property
(`HasSD2P`). -/
theorem HasDaugavetProperty.hasSD2P (h : HasDaugavetProperty E) : HasSD2P E := by
  rw [hasSD2P_iff_forall_lt]
  intro n hn w hw hw₁ f hf α hα ε hε
  obtain ⟨x, hx, hx_norm⟩ :=
    h.exists_mem_convexCombSlices_norm_gt hn hw hw₁ hf hα (half_pos hε)
  obtain ⟨y_fn, hy_fn, hgt⟩ :=
    exists_forall_mem_slice_norm_sub_sum_gt h n x w hw f hf α hα (half_pos hε)
  refine ⟨x, hx, ∑ i, w i • y_fn i, ⟨y_fn, hy_fn, rfl⟩, ?_⟩
  rw [hw₁] at hgt
  linarith

/-- Every real seminormed space with the Daugavet property has the local diameter-two property
(`HasLD2P`). -/
theorem HasDaugavetProperty.hasLD2P (h : HasDaugavetProperty E) : HasLD2P E := by
  intro xStar hxStar α hα
  have hsd := h.hasSD2P 1 one_pos (fun _ ↦ 1) (fun _ ↦ one_pos) (by simp)
    (fun _ ↦ xStar) (fun _ ↦ hxStar) (fun _ ↦ α) (fun _ ↦ hα)
  have heq : convexCombSlices 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ xStar) (fun _ ↦ α) = slice xStar α := by
    ext x
    rw [mem_convexCombSlices_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy 0
    · intro hx
      exact ⟨fun _ ↦ x, fun _ ↦ hx, by simp⟩
  rwa [heq] at hsd

end Daugavet

end PaperLib.NormedSpace
