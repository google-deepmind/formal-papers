module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Generalized Elnitsky Polygons, Borders, and Horizontal Coordinates

Planar polygon geometry attached to `Equiv.Perm (Fin n)` for strictly increasing `θ : Fin n → ℝ`
in `(0, π)` and the equally-spaced specialization `edgeAngle n α`, following Elnitsky (1997):
edge vectors `angleVec`, inverse slopes `angleSlope`, border vertices `angleBorderVertex`, edges
`angleBorderEdge`, borders `angleBorder`, height `angleMaxHeight`, horizontal slices
`angleHorizCoord` (existence, uniqueness, continuity, `angleBorder_injective`, `1`-Lipschitzness on
`[π / 4, 3 * π / 4]`), precedence `AngleBorderPrecedes`, polygons `anglePolygon`, tiles
`IsAngleTile`, and equally-spaced specializations (`edgeAngle`, `border`, `ePolygon`, `ePolygonId`,
`horizCoord`, `BorderPrecedes`, `IsTile`) with `Equiv.Perm (Fin 2)` witnesses.

## References

* S. Elnitsky, *Rhombic tilings of polygons and classes of reduced words in Coxeter groups*,
  J. Combin. Theory Ser. A 77(2) (1997), 193–221.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005).
* Robert Nicolaides, Peter Rowley, *The Bruhat Order of a Finite Coxeter Group and Elnitsky
  Tilings*, arXiv:2407.07975 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elnitsky

/-! ### Section 1: Generalized Angle Sequences, Edge Vectors, and Slopes -/

section AngleGeometry

variable {n : ℕ}

/-- The planar edge vector `(-cos (θ k), sin (θ k))` for index `k : Fin n` and angle `θ`. -/
noncomputable def angleVec (θ : Fin n → ℝ) (k : Fin n) : ℝ × ℝ := (-Real.cos (θ k), Real.sin (θ k))

theorem angleVec_def (θ : Fin n → ℝ) (k : Fin n) :
    angleVec θ k = (-Real.cos (θ k), Real.sin (θ k)) := rfl

@[simp] theorem angleVec_fst (θ : Fin n → ℝ) (k : Fin n) : (angleVec θ k).1 = -Real.cos (θ k) := rfl

@[simp] theorem angleVec_snd (θ : Fin n → ℝ) (k : Fin n) : (angleVec θ k).2 = Real.sin (θ k) := rfl

theorem angleVec_snd_pos {θ : Fin n → ℝ} {k : Fin n} (hk : θ k ∈ Set.Ioo 0 Real.pi) :
    0 < (angleVec θ k).2 := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2

/-- When `θ k ∈ [π / 4, 3 * π / 4]`, `|(angleVec θ k).1| ≤ (angleVec θ k).2`. -/
theorem abs_angleVec_fst_le_snd {θ : Fin n → ℝ} {k : Fin n}
    (hk : θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
    |(angleVec θ k).1| ≤ (angleVec θ k).2 := by
  let t : ℝ := θ k - Real.pi / 2; have ht : t = θ k - Real.pi / 2 := rfl
  have hcos2 : 0 ≤ Real.cos (2 * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht, hk.1], by linarith [ht, hk.2]⟩
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [ht, hk.1, Real.pi_pos], by linarith [ht, hk.2, Real.pi_pos]⟩
  rw [angleVec_fst, angleVec_snd, show θ k = t + Real.pi / 2 by linarith [ht],
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
  exact (sq_le_sq.mp (by rw [Real.cos_two_mul'] at hcos2; simpa [sq] using
    (by linarith : Real.sin t ^ 2 ≤ Real.cos t ^ 2))).trans (le_of_eq (abs_of_nonneg hcos))

/-- The inverse slope `dx / dy` of the edge vector `angleVec θ k`. -/
noncomputable def angleSlope (θ : Fin n → ℝ) (k : Fin n) : ℝ := (angleVec θ k).1 / (angleVec θ k).2

theorem angleSlope_def (θ : Fin n → ℝ) (k : Fin n) :
    angleSlope θ k = (angleVec θ k).1 / (angleVec θ k).2 := rfl

theorem angleSlope_mul_snd {θ : Fin n → ℝ} {k : Fin n} (hk : θ k ∈ Set.Ioo 0 Real.pi) :
    angleSlope θ k * (angleVec θ k).2 = (angleVec θ k).1 :=
  div_mul_cancel₀ _ (angleVec_snd_pos hk).ne'

/-- For `θ k ∈ [π / 4, 3 * π / 4]`, the inverse slope satisfies `|angleSlope θ k| ≤ 1`. -/
theorem abs_angleSlope_le_one {θ : Fin n → ℝ} {k : Fin n}
    (hk : θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) : |angleSlope θ k| ≤ 1 := by
  have hpos := angleVec_snd_pos
    ⟨lt_of_lt_of_le (by positivity) hk.1, lt_of_le_of_lt hk.2 (by linarith [Real.pi_pos])⟩
  rw [angleSlope_def, abs_div, abs_of_pos hpos, div_le_one hpos]; exact abs_angleVec_fst_le_snd hk

/-- When `θ : Fin n → ℝ` is strictly increasing in `(0, π)`, `angleSlope θ` is strictly
increasing. -/
theorem strictMono_angleSlope {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) : StrictMono (angleSlope θ) := fun i j hij ↦ by
  have hsi := Real.sin_pos_of_pos_of_lt_pi (hIoo i).1 (hIoo i).2
  have hsj := Real.sin_pos_of_pos_of_lt_pi (hIoo j).1 (hIoo j).2
  have hsd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hmono hij))
    (by linarith [(hIoo i).1, (hIoo j).2])
  have heq : angleSlope θ j - angleSlope θ i =
      Real.sin (θ j - θ i) / (Real.sin (θ i) * Real.sin (θ j)) := by
    rw [angleSlope_def, angleSlope_def, angleVec_fst, angleVec_snd, angleVec_fst, angleVec_snd,
      Real.sin_sub]; field_simp; ring
  rw [← sub_pos, heq]; positivity

/-! ### Section 2: Border Vertices, Edges, Borders, and Horizontal Coordinates -/

/-- The `m`-th vertex along the Elnitsky border of `w : Equiv.Perm (Fin n)` with angles `θ`. -/
noncomputable def angleBorderVertex (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (m : ℕ) : ℝ × ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), angleVec θ (w j)

theorem angleBorderVertex_def (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (m : ℕ) :
    angleBorderVertex θ w m =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), angleVec θ (w j) := rfl

@[simp] theorem angleBorderVertex_zero (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    angleBorderVertex θ w 0 = (0, 0) := by simp [angleBorderVertex_def]; rfl

theorem angleBorderVertex_succ (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) {m : ℕ} (hm : m < n) :
    angleBorderVertex θ w (m + 1) = angleBorderVertex θ w m + angleVec θ (w ⟨m, hm⟩) := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < m)) := by
    ext j; simp [Fin.ext_iff]; omega
  rw [angleBorderVertex_def, angleBorderVertex_def, hfilt, Finset.sum_insert (by simp), add_comm]

theorem angleBorderVertex_of_le (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) {m : ℕ} (hm : n ≤ m) :
    angleBorderVertex θ w m = ∑ j : Fin n, angleVec θ j := by
  rw [angleBorderVertex_def, Finset.filter_true_of_mem fun j _ ↦ lt_of_lt_of_le j.isLt hm]
  exact Equiv.sum_comp w (angleVec θ)

theorem angleBorderVertex_n (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    angleBorderVertex θ w n = ∑ j : Fin n, angleVec θ j := angleBorderVertex_of_le θ w le_rfl

/-- Total height `∑ k : Fin n, sin (θ k)` of the generalized Elnitsky polygon for `θ`. -/
noncomputable def angleMaxHeight (θ : Fin n → ℝ) : ℝ := ∑ k : Fin n, Real.sin (θ k)

theorem angleMaxHeight_def (θ : Fin n → ℝ) : angleMaxHeight θ = ∑ k : Fin n, Real.sin (θ k) := rfl

@[simp] theorem angleMaxHeight_zero (θ : Fin 0 → ℝ) : angleMaxHeight θ = 0 := by
  simp [angleMaxHeight]

@[simp] theorem angleBorderVertex_n_snd (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    (angleBorderVertex θ w n).2 = angleMaxHeight θ := by
  rw [angleBorderVertex_n, Prod.snd_sum, angleMaxHeight_def]; simp [angleVec_snd]

theorem angleMaxHeight_nonneg {θ : Fin n → ℝ} (hIcc : ∀ k, θ k ∈ Set.Icc 0 Real.pi) :
    0 ≤ angleMaxHeight θ := Finset.sum_nonneg fun k _ ↦ Real.sin_nonneg_of_mem_Icc (hIcc k)

theorem angleMaxHeight_pos {θ : Fin n → ℝ} (hn : 0 < n) (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) :
    0 < angleMaxHeight θ :=
  Finset.sum_pos (fun k _ ↦ Real.sin_pos_of_mem_Ioo (hIoo k)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem angleBorderVertex_snd_mono {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIcc : ∀ k, θ k ∈ Set.Icc 0 Real.pi) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (angleBorderVertex θ w m₁).2 ≤ (angleBorderVertex θ w m₂).2 := by
  rw [angleBorderVertex_def, angleBorderVertex_def, Prod.snd_sum, Prod.snd_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by simp at hj ⊢; omega)
    fun j _ _ ↦ by rw [angleVec_snd]; exact Real.sin_nonneg_of_mem_Icc (hIcc (w j))

theorem angleBorderVertex_snd_lt_succ {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) {m : ℕ} (hm : m < n) :
    (angleBorderVertex θ w m).2 < (angleBorderVertex θ w (m + 1)).2 := by
  rw [angleBorderVertex_succ θ w hm, Prod.snd_add, lt_add_iff_pos_right]
  exact angleVec_snd_pos (hIoo (w ⟨m, hm⟩))

theorem angleBorderVertex_snd_lt_of_lt {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) {m₁ m₂ : ℕ} (hlt : m₁ < m₂) (hm₂ : m₂ ≤ n) :
    (angleBorderVertex θ w m₁).2 < (angleBorderVertex θ w m₂).2 :=
  lt_of_lt_of_le (angleBorderVertex_snd_lt_succ w hIoo (lt_of_lt_of_le hlt hm₂))
    (angleBorderVertex_snd_mono w (fun k ↦ Set.Ioo_subset_Icc_self (hIoo k)) hlt)

theorem angleBorderVertex_snd_mem_Icc {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIcc : ∀ k, θ k ∈ Set.Icc 0 Real.pi) (m : ℕ) :
    (angleBorderVertex θ w m).2 ∈ Set.Icc 0 (angleMaxHeight θ) := by
  refine ⟨by simpa using angleBorderVertex_snd_mono w hIcc (Nat.zero_le m), ?_⟩
  rcases le_or_gt m n with hm | hm
  · simpa using angleBorderVertex_snd_mono w hIcc hm
  · rw [angleBorderVertex_of_le θ w hm.le, ← angleBorderVertex_n θ w, angleBorderVertex_n_snd]

/-- The `i`-th closed segment of the generalized Elnitsky border of `w`. -/
noncomputable def angleBorderEdge (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    Set (ℝ × ℝ) := segment ℝ (angleBorderVertex θ w i.val) (angleBorderVertex θ w (i.val + 1))

theorem angleBorderEdge_def (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    angleBorderEdge θ w i =
      segment ℝ (angleBorderVertex θ w i.val) (angleBorderVertex θ w (i.val + 1)) := rfl

theorem mem_angleBorderEdge_iff {θ : Fin n → ℝ} {w : Equiv.Perm (Fin n)} {i : Fin n}
    {p : ℝ × ℝ} : p ∈ angleBorderEdge θ w i ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, p = angleBorderVertex θ w i.val + t • angleVec θ (w i) := by
  have hd : angleBorderVertex θ w (i.val + 1) - angleBorderVertex θ w i.val = angleVec θ (w i) := by
    rw [angleBorderVertex_succ θ w i.isLt, Fin.eta, add_sub_cancel_left]
  rw [angleBorderEdge_def, segment_eq_image', Set.mem_image]; simp only [hd, eq_comm]

/-- The generalized Elnitsky border of `w : Equiv.Perm (Fin n)` is the union of its `n` edges. -/
noncomputable def angleBorder (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) :=
  ⋃ i : Fin n, angleBorderEdge θ w i

theorem angleBorder_def (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    angleBorder θ w = ⋃ i : Fin n, angleBorderEdge θ w i := rfl

@[simp] theorem mem_angleBorder {θ : Fin n → ℝ} {w : Equiv.Perm (Fin n)} {p : ℝ × ℝ} :
    p ∈ angleBorder θ w ↔ ∃ i : Fin n, p ∈ angleBorderEdge θ w i := Set.mem_iUnion

theorem angleBorderVertex_mem_angleBorder {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hn : 0 < n) {m : ℕ} (hm : m ≤ n) : angleBorderVertex θ w m ∈ angleBorder θ w := by
  rw [mem_angleBorder]; rcases eq_or_lt_of_le hm with rfl | hlt
  · exact ⟨⟨m - 1, Nat.sub_lt hn zero_lt_one⟩, by
      rw [angleBorderEdge_def, show (⟨m - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin m).val + 1 = m by
        dsimp; omega]; exact right_mem_segment ℝ _ _⟩
  · exact ⟨⟨m, hlt⟩, by rw [angleBorderEdge_def]; exact left_mem_segment ℝ _ _⟩

/-- Horizontal coordinate along the affine extension of the `i`-th edge of `w` at height `y`. -/
noncomputable def angleEdgeHorizCoord (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (i : Fin n)
    (y : ℝ) : ℝ :=
  (angleBorderVertex θ w i.val).1 + (y - (angleBorderVertex θ w i.val).2) * angleSlope θ (w i)

theorem angleEdgeHorizCoord_def (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (i : Fin n) (y : ℝ) :
    angleEdgeHorizCoord θ w i y = (angleBorderVertex θ w i.val).1 +
      (y - (angleBorderVertex θ w i.val).2) * angleSlope θ (w i) := rfl

@[simp] theorem angleEdgeHorizCoord_left (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    angleEdgeHorizCoord θ w i (angleBorderVertex θ w i.val).2 =
      (angleBorderVertex θ w i.val).1 := by simp [angleEdgeHorizCoord]

theorem angleEdgeHorizCoord_right {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n)) (i : Fin n)
    (hIoo : θ (w i) ∈ Set.Ioo 0 Real.pi) :
    angleEdgeHorizCoord θ w i (angleBorderVertex θ w (i.val + 1)).2 =
      (angleBorderVertex θ w (i.val + 1)).1 := by
  rw [angleEdgeHorizCoord_def, angleBorderVertex_succ θ w i.isLt, Fin.eta, Prod.fst_add,
    Prod.snd_add, add_sub_cancel_left, mul_comm, angleSlope_mul_snd hIoo]

/-- Evaluates `angleEdgeHorizCoord` relative to the top endpoint `i + 1`. -/
theorem angleEdgeHorizCoord_eq_right_sub {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n)) (i : Fin n)
    (hIoo : θ (w i) ∈ Set.Ioo 0 Real.pi) (y : ℝ) :
    angleEdgeHorizCoord θ w i y = (angleBorderVertex θ w (i.val + 1)).1 -
      ((angleBorderVertex θ w (i.val + 1)).2 - y) * angleSlope θ (w i) := by
  have hr := angleEdgeHorizCoord_right w i hIoo; rw [angleEdgeHorizCoord_def] at hr ⊢; linarith

theorem mem_angleBorderEdge_iff_eq_angleEdgeHorizCoord {θ : Fin n → ℝ} {w : Equiv.Perm (Fin n)}
    {i : Fin n} (hIoo : θ (w i) ∈ Set.Ioo 0 Real.pi) {p : ℝ × ℝ} :
    p ∈ angleBorderEdge θ w i ↔
      p.2 ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2 ∧
        p.1 = angleEdgeHorizCoord θ w i p.2 := by
  have hpos := angleVec_snd_pos hIoo
  have hy : (angleBorderVertex θ w (i.val + 1)).2 =
      (angleBorderVertex θ w i.val).2 + (angleVec θ (w i)).2 := by
    rw [angleBorderVertex_succ θ w i.isLt, Fin.eta, Prod.snd_add]
  rw [mem_angleBorderEdge_iff]; refine ⟨?_, fun ⟨⟨hy0, hy1⟩, hx⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith,
      by rw [hy]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith⟩, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      angleEdgeHorizCoord_def, add_sub_cancel_left]
    rw [mul_assoc, mul_comm _ (angleSlope θ (w i)), angleSlope_mul_snd hIoo]
  · refine ⟨(p.2 - (angleBorderVertex θ w i.val).2) / (angleVec θ (w i)).2,
      ⟨div_nonneg (sub_nonneg.mpr hy0) hpos.le, by rw [div_le_one hpos]; linarith⟩, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [hx, angleEdgeHorizCoord_def, angleSlope_def]; ring
    · rw [div_mul_cancel₀ _ hpos.ne']; ring

/-- Horizontal coordinate on `angleBorder θ w` at height `y` (`0` off `[0, angleMaxHeight θ]`). -/
noncomputable def angleHorizCoord (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (y : ℝ) : ℝ :=
  if h : ∃ i : Fin n,
      y ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2 then
    angleEdgeHorizCoord θ w h.choose y else 0

theorem angleHorizCoord_def (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) (y : ℝ) :
    angleHorizCoord θ w y = if h : ∃ i : Fin n,
        y ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2 then
      angleEdgeHorizCoord θ w h.choose y else 0 := rfl

private theorem angleEdgeHorizCoord_eq_of_mem_Icc {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) {i j : Fin n} {y : ℝ}
    (hi : y ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2)
    (hj : y ∈ Set.Icc (angleBorderVertex θ w j.val).2 (angleBorderVertex θ w (j.val + 1)).2) :
    angleEdgeHorizCoord θ w i y = angleEdgeHorizCoord θ w j y := by
  rcases eq_or_ne i j with rfl | hne; · rfl
  wlog hij : i.val < j.val generalizing i j
  · exact (this hj hi hne.symm (by have := Fin.ext_iff.not.mp hne; omega)).symm
  have hy1 : y = (angleBorderVertex θ w (i.val + 1)).2 := le_antisymm hi.2
    ((angleBorderVertex_snd_mono w (fun k ↦ Set.Ioo_subset_Icc_self (hIoo k)) hij).trans hj.1)
  have hlt : ¬ i.val + 1 < j.val := fun h' ↦ lt_irrefl _
    (lt_of_lt_of_le (angleBorderVertex_snd_lt_of_lt w hIoo h' j.isLt.le) (hj.1.trans hi.2))
  rw [hy1, angleEdgeHorizCoord_right w i (hIoo _), show i.val + 1 = j.val by omega,
    angleEdgeHorizCoord_left]

/-- On `[y_i, y_{i+1}]`, `angleHorizCoord θ w y` equals `angleEdgeHorizCoord θ w i y`. -/
theorem angleHorizCoord_eq_of_mem_Icc {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) {i : Fin n} {y : ℝ}
    (hy : y ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2) :
    angleHorizCoord θ w y = angleEdgeHorizCoord θ w i y := by
  rw [angleHorizCoord_def]; split_ifs with hex
  · exact angleEdgeHorizCoord_eq_of_mem_Icc w hIoo hex.choose_spec hy
  · exact False.elim (hex ⟨i, hy⟩)

/-- At every border vertex `m ≤ n` (`0 < n`), `angleHorizCoord` recovers its x-coordinate. -/
theorem angleHorizCoord_vertex {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) (hn : 0 < n) {m : ℕ} (hm : m ≤ n) :
    angleHorizCoord θ w (angleBorderVertex θ w m).2 = (angleBorderVertex θ w m).1 := by
  have hIcc : ∀ k, θ k ∈ Set.Icc 0 Real.pi := fun k ↦ Set.Ioo_subset_Icc_self (hIoo k)
  rcases eq_or_lt_of_le hm with rfl | hlt
  · let i : Fin m := ⟨m - 1, Nat.sub_lt hn zero_lt_one⟩
    have hsucc : i.val + 1 = m := Nat.sub_add_cancel hn
    rw [angleHorizCoord_eq_of_mem_Icc w hIoo (i := i)
      (by rw [hsucc]; exact ⟨angleBorderVertex_snd_mono w hIcc (Nat.sub_le m 1), le_rfl⟩)]
    simpa [hsucc] using angleEdgeHorizCoord_right w i (hIoo _)
  · rw [angleHorizCoord_eq_of_mem_Icc w hIoo (i := ⟨m, hlt⟩)
      ⟨le_rfl, angleBorderVertex_snd_mono w hIcc (Nat.le_succ m)⟩, angleEdgeHorizCoord_left]

@[simp] theorem angleHorizCoord_zero {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) : angleHorizCoord θ w 0 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [angleHorizCoord_def]
  · simpa using angleHorizCoord_vertex w hIoo hn (Nat.zero_le _)

theorem angleHorizCoord_maxHeight {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) :
    angleHorizCoord θ w (angleMaxHeight θ) = (∑ k : Fin n, angleVec θ k).1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [angleHorizCoord_def]
  · rw [← angleBorderVertex_n_snd θ w, angleHorizCoord_vertex w hIoo hn le_rfl, angleBorderVertex_n]

/-- Every height `y ∈ [0, angleMaxHeight θ]` (`0 < n`) falls in some edge interval of `w`. -/
theorem exists_mem_Icc_angleBorderVertex {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hn : 0 < n) {y : ℝ} (hy : y ∈ Set.Icc 0 (angleMaxHeight θ)) :
    ∃ i : Fin n,
      y ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2 := by
  suffices H : ∀ k ≤ n, 0 < k → ∀ y ∈ Set.Icc 0 (angleBorderVertex θ w k).2,
      ∃ i : Fin n, i.val < k ∧
        y ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2 from
    let ⟨i, _, hi⟩ := H n le_rfl hn y (by simpa [angleBorderVertex_n_snd] using hy); ⟨i, hi⟩
  intro k; induction k with
  | zero => intro _ h0; omega
  | succ k ih =>
    intro hk _ y hy; rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨⟨0, hk⟩, Nat.zero_lt_one, by simpa using hy⟩
    · by_cases hyk : y ≤ (angleBorderVertex θ w k).2
      · exact (ih (Nat.le_of_lt hk) hkpos y ⟨hy.1, hyk⟩).imp fun i h ↦ ⟨Nat.lt_succ_of_lt h.1, h.2⟩
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, (not_le.mp hyk).le, hy.2⟩

theorem angleHorizCoord_eq_zero_of_not_mem_Icc {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIcc : ∀ k, θ k ∈ Set.Icc 0 Real.pi) {y : ℝ} (hy : y ∉ Set.Icc 0 (angleMaxHeight θ)) :
    angleHorizCoord θ w y = 0 := by
  rw [angleHorizCoord_def]; split_ifs with hex
  · obtain ⟨i, hi⟩ := hex
    exact False.elim (hy ⟨(angleBorderVertex_snd_mem_Icc w hIcc i.val).1.trans hi.1,
      hi.2.trans (angleBorderVertex_snd_mem_Icc w hIcc (i.val + 1)).2⟩)
  · rfl

/-- Membership in `angleBorder θ w` (`0 < n`) is equivalent to `p.1 = angleHorizCoord θ w p.2`
with `p.2 ∈ [0, angleMaxHeight θ]`. -/
theorem mem_angleBorder_iff_angleHorizCoord {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) (hn : 0 < n) {p : ℝ × ℝ} :
    p ∈ angleBorder θ w ↔
      p.2 ∈ Set.Icc 0 (angleMaxHeight θ) ∧ p.1 = angleHorizCoord θ w p.2 := by
  have hIcc : ∀ k, θ k ∈ Set.Icc 0 Real.pi := fun k ↦ Set.Ioo_subset_Icc_self (hIoo k)
  refine ⟨fun hp ↦ ?_, fun ⟨hy, hx⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_angleBorder.mp hp
    obtain ⟨hy, hx⟩ := (mem_angleBorderEdge_iff_eq_angleEdgeHorizCoord (hIoo (w i))).mp hi
    exact ⟨⟨(angleBorderVertex_snd_mem_Icc w hIcc i.val).1.trans hy.1,
      hy.2.trans (angleBorderVertex_snd_mem_Icc w hIcc (i.val + 1)).2⟩,
      by rw [hx, angleHorizCoord_eq_of_mem_Icc w hIoo hy]⟩
  · obtain ⟨i, hi⟩ := exists_mem_Icc_angleBorderVertex w hn hy
    exact mem_angleBorder.mpr ⟨i, (mem_angleBorderEdge_iff_eq_angleEdgeHorizCoord
      (hIoo (w i))).mpr ⟨hi, by rw [hx, angleHorizCoord_eq_of_mem_Icc w hIoo hi]⟩⟩

theorem exists_unique_mem_angleBorder_snd_eq {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) (hn : 0 < n) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (angleMaxHeight θ)) : ∃! x : ℝ, (x, y) ∈ angleBorder θ w :=
  ⟨angleHorizCoord θ w y, (mem_angleBorder_iff_angleHorizCoord w hIoo hn
    (p := (angleHorizCoord θ w y, y))).mpr ⟨hy, rfl⟩,
    fun _ hx ↦ ((mem_angleBorder_iff_angleHorizCoord w hIoo hn).mp hx).2⟩

/-- `angleHorizCoord θ w` is continuous on `[0, angleMaxHeight θ]`. -/
theorem continuousOn_angleHorizCoord {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) :
    ContinuousOn (angleHorizCoord θ w) (Set.Icc 0 (angleMaxHeight θ)) := by
  have hIcc : ∀ k, θ k ∈ Set.Icc 0 Real.pi := fun k ↦ Set.Ioo_subset_Icc_self (hIoo k)
  suffices H : ∀ m ≤ n, ContinuousOn (angleHorizCoord θ w) (Set.Icc 0 (angleBorderVertex θ w m).2)
    by simpa [angleBorderVertex_n_snd] using H n le_rfl
  intro m; induction m with
  | zero => intro _; simp [angleBorderVertex_zero]
  | succ m ih =>
    intro hm; have hc := (continuous_const.add ((continuous_id.sub continuous_const).mul
      continuous_const)).continuousOn.congr (fun y hy ↦
      angleHorizCoord_eq_of_mem_Icc w hIoo (i := ⟨m, hm⟩) hy)
    rw [← Set.Icc_union_Icc_eq_Icc (angleBorderVertex_snd_mem_Icc w hIcc m).1
      (angleBorderVertex_snd_mono w hIcc (Nat.le_succ m))]
    exact (ih (Nat.le_of_succ_le hm)).union_of_isClosed hc isClosed_Icc isClosed_Icc

/-- For strictly increasing `θ : Fin n → ℝ` in `(0, π)`, `w ↦ angleBorder θ w` is injective. -/
theorem angleBorder_injective {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) : Function.Injective (angleBorder θ) := by
  intro u v huv; rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Subsingleton.elim u v
  have hc : ∀ y ∈ Set.Icc 0 (angleMaxHeight θ), angleHorizCoord θ u y = angleHorizCoord θ v y :=
    fun y hy ↦ ((mem_angleBorder_iff_angleHorizCoord v hIoo hn).mp (huv ▸
      (mem_angleBorder_iff_angleHorizCoord u hIoo hn
        (p := (angleHorizCoord θ u y, y))).mpr ⟨hy, rfl⟩)).2
  have hs : ∀ m ≤ n, angleBorderVertex θ u m = angleBorderVertex θ v m ∧
      ∀ j : Fin n, j.val < m → u j = v j := by
    intro m; induction m with
    | zero => intro _; exact ⟨by simp, fun j hj ↦ by omega⟩
    | succ m ih =>
      intro hm; obtain ⟨hv, hlt⟩ := ih (Nat.le_of_succ_le hm); let k : Fin n := ⟨m, hm⟩
      let y₁ := min (angleBorderVertex θ u (m + 1)).2 (angleBorderVertex θ v (m + 1)).2
      have hIcc : ∀ i, θ i ∈ Set.Icc 0 Real.pi := fun i ↦ Set.Ioo_subset_Icc_self (hIoo i)
      have hyl : (angleBorderVertex θ u m).2 < y₁ :=
        lt_min (angleBorderVertex_snd_lt_succ u hIoo hm)
          (by rw [hv]; exact angleBorderVertex_snd_lt_succ v hIoo hm)
      have heq := hc y₁ ⟨(angleBorderVertex_snd_mem_Icc u hIcc m).1.trans hyl.le,
        (min_le_left _ _).trans (angleBorderVertex_snd_mem_Icc u hIcc (m + 1)).2⟩
      rw [angleHorizCoord_eq_of_mem_Icc u hIoo (i := k) ⟨hyl.le, min_le_left _ _⟩,
        angleHorizCoord_eq_of_mem_Icc v hIoo (i := k)
          ⟨by rw [← hv]; exact hyl.le, min_le_right _ _⟩] at heq
      have hkeq : u k = v k := (strictMono_angleSlope hmono hIoo).injective
        (mul_left_cancel₀ (sub_ne_zero.mpr hyl.ne') (by
          dsimp only [angleEdgeHorizCoord, k] at heq; rw [← hv] at heq; exact add_left_cancel heq))
      exact ⟨by rw [angleBorderVertex_succ θ u hm, angleBorderVertex_succ θ v hm, hv, hkeq],
        fun j hj ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim (hlt j) fun h ↦
          (Fin.ext h : j = k) ▸ hkeq⟩
  ext j; exact congrArg Fin.val ((hs n le_rfl).2 j j.isLt)

/-- **1-Lipschitz continuity of `angleHorizCoord`** when `θ k ∈ [π / 4, 3 * π / 4]`. -/
theorem abs_angleHorizCoord_sub_angleHorizCoord_le {θ : Fin n → ℝ} (w : Equiv.Perm (Fin n))
    (hIcc : ∀ k, θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc 0 (angleMaxHeight θ)) (hy₂ : y₂ ∈ Set.Icc 0 (angleMaxHeight θ)) :
    |angleHorizCoord θ w y₁ - angleHorizCoord θ w y₂| ≤ |y₁ - y₂| := by
  have hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi := fun k ↦ ⟨lt_of_lt_of_le (by positivity) (hIcc k).1,
    lt_of_le_of_lt (hIcc k).2 (by linarith [Real.pi_pos])⟩
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [abs_sub_comm (angleHorizCoord θ w y₁), abs_sub_comm y₁ y₂]
    exact this hy₂ hy₁ (not_le.mp hle).le
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  suffices H : ∀ m ≤ n, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (angleBorderVertex θ w m).2 →
      |angleHorizCoord θ w a - angleHorizCoord θ w b| ≤ b - a from
    H n le_rfl y₁ y₂ hy₁.1 hle (by simpa [angleBorderVertex_n_snd] using hy₂.2)
  intro m; induction m with
  | zero => intro _ a b ha hab hb; simp only [angleBorderVertex_zero] at hb
            simp [le_antisymm (hab.trans hb) ha, le_antisymm hb (ha.trans hab)]
  | succ m ih =>
    intro hm a b ha hab hb; let ym := (angleBorderVertex θ w m).2; let i : Fin n := ⟨m, hm⟩
    have hedge : ∀ u v : ℝ, ym ≤ u → u ≤ v → v ≤ (angleBorderVertex θ w (m + 1)).2 →
        |angleHorizCoord θ w u - angleHorizCoord θ w v| ≤ v - u := fun u v hu huv hv ↦ by
      rw [angleHorizCoord_eq_of_mem_Icc w hIoo (i := i) ⟨hu, huv.trans hv⟩,
        angleHorizCoord_eq_of_mem_Icc w hIoo (i := i) ⟨hu.trans huv, hv⟩,
        show angleEdgeHorizCoord θ w i u - angleEdgeHorizCoord θ w i v = (u - v) *
          angleSlope θ (w i) by rw [angleEdgeHorizCoord_def, angleEdgeHorizCoord_def]; ring,
        abs_mul, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      simpa using mul_le_mul_of_nonneg_left (abs_angleSlope_le_one (hIcc (w i)))
        (sub_nonneg.mpr huv)
    rcases le_or_gt b ym with hbm | hmb
    · exact ih (Nat.le_of_succ_le hm) a b ha hab hbm
    · rcases le_or_gt ym a with ham | hma
      · exact hedge a b ham hab hb
      · have h1 := ih (Nat.le_of_succ_le hm) a ym ha hma.le le_rfl
        have h2 := hedge ym b le_rfl hmb.le hb
        have := abs_sub_le (angleHorizCoord θ w a) (angleHorizCoord θ w ym)
          (angleHorizCoord θ w b); linarith

/-! ### Section 3: Polygons, Border Precedence, Interiors, and Tiles -/

/-- Border precedence: `u` lies everywhere weakly left of `v` on `[0, angleMaxHeight θ]`. -/
def AngleBorderPrecedes (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) : Prop :=
  ∀ y ∈ Set.Icc 0 (angleMaxHeight θ), angleHorizCoord θ u y ≤ angleHorizCoord θ v y

theorem angleBorderPrecedes_def (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    AngleBorderPrecedes θ u v =
      (∀ y ∈ Set.Icc 0 (angleMaxHeight θ), angleHorizCoord θ u y ≤ angleHorizCoord θ v y) := rfl

theorem angleBorderPrecedes_iff (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    AngleBorderPrecedes θ u v ↔
      ∀ y ∈ Set.Icc 0 (angleMaxHeight θ), angleHorizCoord θ u y ≤ angleHorizCoord θ v y := Iff.rfl

@[refl] theorem AngleBorderPrecedes.refl (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    AngleBorderPrecedes θ w w := fun _ _ ↦ le_rfl

@[trans] theorem AngleBorderPrecedes.trans {θ : Fin n → ℝ} {u v w : Equiv.Perm (Fin n)}
    (huv : AngleBorderPrecedes θ u v) (hvw : AngleBorderPrecedes θ v w) :
    AngleBorderPrecedes θ u w := fun y hy ↦ (huv y hy).trans (hvw y hy)

theorem AngleBorderPrecedes.antisymm {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) {u v : Equiv.Perm (Fin n)}
    (huv : AngleBorderPrecedes θ u v) (hvu : AngleBorderPrecedes θ v u) : u = v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Subsingleton.elim u v
  apply angleBorder_injective hmono hIoo; ext p
  rw [mem_angleBorder_iff_angleHorizCoord u hIoo hn, mem_angleBorder_iff_angleHorizCoord v hIoo hn]
  exact and_congr_right fun hp ↦ by rw [le_antisymm (huv p.2 hp) (hvu p.2 hp)]

/-- The closed generalized Elnitsky polygon bounded on the left by `u` and on the right by `v`. -/
noncomputable def anglePolygon (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Icc 0 (angleMaxHeight θ) ∧
    angleHorizCoord θ u p.2 ≤ p.1 ∧ p.1 ≤ angleHorizCoord θ v p.2}

theorem anglePolygon_def (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    anglePolygon θ u v = {p | p.2 ∈ Set.Icc 0 (angleMaxHeight θ) ∧
      angleHorizCoord θ u p.2 ≤ p.1 ∧ p.1 ≤ angleHorizCoord θ v p.2} := rfl

@[simp] theorem mem_anglePolygon_iff {θ : Fin n → ℝ} {u v : Equiv.Perm (Fin n)} {p : ℝ × ℝ} :
    p ∈ anglePolygon θ u v ↔ p.2 ∈ Set.Icc 0 (angleMaxHeight θ) ∧
      angleHorizCoord θ u p.2 ≤ p.1 ∧ p.1 ≤ angleHorizCoord θ v p.2 := Iff.rfl

/-- Half-open tiling interior of `anglePolygon θ u v`, open at top/bottom and right border. -/
noncomputable def anglePolygonInterior (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Ioo 0 (angleMaxHeight θ) ∧
    angleHorizCoord θ u p.2 ≤ p.1 ∧ p.1 < angleHorizCoord θ v p.2}

theorem anglePolygonInterior_def (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    anglePolygonInterior θ u v = {p | p.2 ∈ Set.Ioo 0 (angleMaxHeight θ) ∧
      angleHorizCoord θ u p.2 ≤ p.1 ∧ p.1 < angleHorizCoord θ v p.2} := rfl

@[simp] theorem mem_anglePolygonInterior_iff {θ : Fin n → ℝ} {u v : Equiv.Perm (Fin n)}
    {p : ℝ × ℝ} : p ∈ anglePolygonInterior θ u v ↔ p.2 ∈ Set.Ioo 0 (angleMaxHeight θ) ∧
      angleHorizCoord θ u p.2 ≤ p.1 ∧ p.1 < angleHorizCoord θ v p.2 := Iff.rfl

@[simp] theorem anglePolygonInterior_self (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    anglePolygonInterior θ w w = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ (h.2.1.trans_lt h.2.2).false

theorem anglePolygonInterior_subset_anglePolygon (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    anglePolygonInterior θ u v ⊆ anglePolygon θ u v :=
  fun _ ⟨hy, h1, h2⟩ ↦ ⟨Set.Ioo_subset_Icc_self hy, h1, h2.le⟩

/-- Strict open interior of `anglePolygon θ u v`. -/
noncomputable def strictAnglePolygonInterior (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioo 0 (angleMaxHeight θ) ∧
  angleHorizCoord θ u p.2 < p.1 ∧ p.1 < angleHorizCoord θ v p.2}

theorem strictAnglePolygonInterior_def (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    strictAnglePolygonInterior θ u v = {p | p.2 ∈ Set.Ioo 0 (angleMaxHeight θ) ∧
      angleHorizCoord θ u p.2 < p.1 ∧ p.1 < angleHorizCoord θ v p.2} := rfl

@[simp] theorem mem_strictAnglePolygonInterior_iff {θ : Fin n → ℝ} {u v : Equiv.Perm (Fin n)}
    {p : ℝ × ℝ} : p ∈ strictAnglePolygonInterior θ u v ↔ p.2 ∈ Set.Ioo 0 (angleMaxHeight θ) ∧
      angleHorizCoord θ u p.2 < p.1 ∧ p.1 < angleHorizCoord θ v p.2 := Iff.rfl

theorem strictAnglePolygonInterior_subset_anglePolygonInterior (θ : Fin n → ℝ)
    (u v : Equiv.Perm (Fin n)) : strictAnglePolygonInterior θ u v ⊆ anglePolygonInterior θ u v :=
  fun _ ⟨hy, h1, h2⟩ ↦ ⟨hy, h1.le, h2⟩

/-- The topological interior of `anglePolygon θ u v` is contained in its strict interior. -/
theorem interior_anglePolygon_subset (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) :
    interior (anglePolygon θ u v) ⊆ strictAnglePolygonInterior θ u v := by
  intro p hp; obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hpt : ∀ dx dy : ℝ, |dx| ≤ r / 2 → |dy| ≤ r / 2 →
      (p.1 + dx, p.2 + dy) ∈ anglePolygon θ u v := fun dx dy hx hy ↦ hb (Metric.mem_ball.mpr (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp only [add_sub_cancel_left]
    exact max_lt (hx.trans_lt (half_lt_self hr)) (hy.trans_lt (half_lt_self hr))))
  have hr0 : |(0 : ℝ)| ≤ r / 2 := abs_zero.le.trans (half_pos hr).le
  have hrd : |r / 2| ≤ r / 2 := (abs_of_pos (half_pos hr)).le
  have hrn : |-(r / 2)| ≤ r / 2 := (abs_neg _).trans_le hrd
  have h1 := (hpt 0 (-(r / 2)) hr0 hrn).1.1; have h2 := (hpt 0 (r / 2) hr0 hrd).1.2
  have h3 := (hpt (-(r / 2)) 0 hrn hr0).2.1; have h4 := (hpt (r / 2) 0 hrd hr0).2.2
  simp only [add_zero] at h1 h2 h3 h4; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Two permutations `(u, v)` form an angle tile when both borders lie in `anglePolygon θ u v`. -/
def IsAngleTile (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) : Prop :=
  angleBorder θ u ⊆ anglePolygon θ u v ∧ angleBorder θ v ⊆ anglePolygon θ u v

theorem isAngleTile_def (θ : Fin n → ℝ) (u v : Equiv.Perm (Fin n)) : IsAngleTile θ u v =
    (angleBorder θ u ⊆ anglePolygon θ u v ∧ angleBorder θ v ⊆ anglePolygon θ u v) := rfl

/-- Under `θ k ∈ (0, π)`, `(u, v)` forms a tile iff `AngleBorderPrecedes θ u v`. -/
theorem isAngleTile_iff {θ : Fin n → ℝ} (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi)
    (u v : Equiv.Perm (Fin n)) : IsAngleTile θ u v ↔ AngleBorderPrecedes θ u v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [IsAngleTile, angleBorder, AngleBorderPrecedes, angleHorizCoord_def]
  refine ⟨fun ⟨hu, _⟩ y hy ↦ (mem_anglePolygon_iff.mp (hu ((mem_angleBorder_iff_angleHorizCoord u
    hIoo hn (p := (angleHorizCoord θ u y, y))).mpr ⟨hy, rfl⟩))).2.2,
    fun hprec ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · obtain ⟨hy, hx⟩ := (mem_angleBorder_iff_angleHorizCoord u hIoo hn).mp hp
    exact ⟨hy, hx.ge, hx ▸ hprec p.2 hy⟩
  · obtain ⟨hy, hx⟩ := (mem_angleBorder_iff_angleHorizCoord v hIoo hn).mp hp
    exact ⟨hy, hx ▸ hprec p.2 hy, hx.le⟩

@[refl] theorem IsAngleTile.refl {θ : Fin n → ℝ} (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi)
    (w : Equiv.Perm (Fin n)) : IsAngleTile θ w w :=
  (isAngleTile_iff hIoo w w).mpr (AngleBorderPrecedes.refl θ w)

@[trans] theorem IsAngleTile.trans {θ : Fin n → ℝ} (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi)
    {u v w : Equiv.Perm (Fin n)} (huv : IsAngleTile θ u v) (hvw : IsAngleTile θ v w) :
    IsAngleTile θ u w := (isAngleTile_iff hIoo u w).mpr
  (((isAngleTile_iff hIoo u v).mp huv).trans ((isAngleTile_iff hIoo v w).mp hvw))

theorem IsAngleTile.antisymm {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIoo : ∀ k, θ k ∈ Set.Ioo 0 Real.pi) {u v : Equiv.Perm (Fin n)}
    (huv : IsAngleTile θ u v) (hvu : IsAngleTile θ v u) : u = v :=
  ((isAngleTile_iff hIoo u v).mp huv).antisymm hmono hIoo ((isAngleTile_iff hIoo v u).mp hvu)

end AngleGeometry

/-! ### Section 4: Equally-Spaced Elnitsky Polygons -/

section EquallySpaced

/-- Equally-spaced angle sequence on `Fin n` with base angle `α`. -/
noncomputable def edgeAngle (n : ℕ) (α : ℝ) (k : Fin n) : ℝ :=
  if n ≤ 1 then α else (k : ℝ) * (Real.pi - 2 * α) / (n - 1 : ℝ) + α

theorem edgeAngle_def (n : ℕ) (α : ℝ) (k : Fin n) : edgeAngle n α k =
    if n ≤ 1 then α else (k : ℝ) * (Real.pi - 2 * α) / (n - 1 : ℝ) + α := rfl

@[simp] theorem edgeAngle_one (α : ℝ) (k : Fin 1) : edgeAngle 1 α k = α := by simp [edgeAngle]

private theorem edgeAngle_mem_Icc_of_le {n : ℕ} {α : ℝ} (hα : α ≤ Real.pi / 2) (k : Fin n) :
    edgeAngle n α k ∈ Set.Icc α (Real.pi - α) := by
  rw [edgeAngle_def]; split_ifs with hn
  · exact ⟨le_rfl, by linarith⟩
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast Nat.lt_of_not_ge hn
    have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hden : (0 : ℝ) < n - 1 := by linarith
    have hdiff : 0 ≤ Real.pi - 2 * α := by linarith
    have hle := (div_le_iff₀ hden).mpr
      (by nlinarith : (k : ℝ) * (Real.pi - 2 * α) ≤ (Real.pi - 2 * α) * (n - 1))
    have hnn : 0 ≤ (k : ℝ) * (Real.pi - 2 * α) / (n - 1) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- For `α ∈ [π / 4, π / 2)`, every `edgeAngle n α k` lies in `[π / 4, 3 * π / 4]`. -/
theorem edgeAngle_mem_Icc_pi_div_four {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2)) (k : Fin n) :
    edgeAngle n α k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4) :=
  have h := edgeAngle_mem_Icc_of_le hα.2.le k; ⟨hα.1.trans h.1, h.2.trans (by linarith [hα.1])⟩

/-- For `α ∈ (0, π / 2)`, every `edgeAngle n α k` lies in `(0, π)`. -/
theorem edgeAngle_mem_Ioo_zero_pi {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) (k : Fin n) : edgeAngle n α k ∈ Set.Ioo 0 Real.pi :=
  have h := edgeAngle_mem_Icc_of_le hα.2.le k
  ⟨lt_of_lt_of_le hα.1 h.1, lt_of_le_of_lt h.2 (by linarith [hα.1])⟩

/-- For `α < π / 2`, `edgeAngle n α` is strictly increasing on `Fin n`. -/
theorem strictMono_edgeAngle {n : ℕ} {α : ℝ} (hα : α < Real.pi / 2) :
    StrictMono (edgeAngle n α) := fun i j hij ↦ by
  have hn : ¬ n ≤ 1 := by have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast Nat.lt_of_not_ge hn
  have hden : (0 : ℝ) < n - 1 := by linarith
  have hdiff : 0 < Real.pi - 2 * α := by linarith
  have hij_r : (i : ℝ) < j := Nat.cast_lt.mpr hij
  rw [edgeAngle_def, edgeAngle_def]; simp only [hn, ↓reduceIte]; gcongr
variable {n : ℕ}
/-- Edge vector `(-cos (edgeAngle n α k), sin (edgeAngle n α k))` for base angle `α`. -/
noncomputable def underlyingVec (α : ℝ) (k : Fin n) : ℝ × ℝ := angleVec (edgeAngle n α) k

theorem underlyingVec_def (α : ℝ) (k : Fin n) :
    underlyingVec α k = angleVec (edgeAngle n α) k := rfl

/-- Border vertex `m` of `w : Equiv.Perm (Fin n)` for the equally-spaced polygon at angle `α`. -/
noncomputable def borderVertex (α : ℝ) (w : Equiv.Perm (Fin n)) (m : ℕ) : ℝ × ℝ :=
  angleBorderVertex (edgeAngle n α) w m

theorem borderVertex_def (α : ℝ) (w : Equiv.Perm (Fin n)) (m : ℕ) :
    borderVertex α w m = angleBorderVertex (edgeAngle n α) w m := rfl

@[simp] theorem borderVertex_zero (α : ℝ) (w : Equiv.Perm (Fin n)) :
    borderVertex α w 0 = (0, 0) := angleBorderVertex_zero _ w

@[simp] theorem borderVertex_n_snd (α : ℝ) (w : Equiv.Perm (Fin n)) :
    (borderVertex α w n).2 = angleMaxHeight (edgeAngle n α) := angleBorderVertex_n_snd _ w

/-- The `i`-th closed border edge of `w` in the equally-spaced Elnitsky polygon. -/
noncomputable def borderEdge (α : ℝ) (w : Equiv.Perm (Fin n)) (i : Fin n) : Set (ℝ × ℝ) :=
  angleBorderEdge (edgeAngle n α) w i

theorem borderEdge_def (α : ℝ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    borderEdge α w i = angleBorderEdge (edgeAngle n α) w i := rfl

/-- The equally-spaced Elnitsky border of `w : Equiv.Perm (Fin n)`. -/
noncomputable def border (α : ℝ) (w : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) :=
  angleBorder (edgeAngle n α) w

theorem border_def (α : ℝ) (w : Equiv.Perm (Fin n)) :
    border α w = angleBorder (edgeAngle n α) w := rfl

@[simp] theorem mem_border {α : ℝ} {w : Equiv.Perm (Fin n)} {p : ℝ × ℝ} :
    p ∈ border α w ↔ ∃ i : Fin n, p ∈ borderEdge α w i := mem_angleBorder

/-- Total height of the equally-spaced Elnitsky `2n`-gon at base angle `α`. -/
noncomputable def maxHeight (n : ℕ) (α : ℝ) : ℝ := angleMaxHeight (edgeAngle n α)

theorem maxHeight_def (n : ℕ) (α : ℝ) : maxHeight n α = angleMaxHeight (edgeAngle n α) := rfl

/-- Horizontal coordinate on `border α w` at height `y`. -/
noncomputable def horizCoord (α : ℝ) (w : Equiv.Perm (Fin n)) (y : ℝ) : ℝ :=
  angleHorizCoord (edgeAngle n α) w y

theorem horizCoord_def (α : ℝ) (w : Equiv.Perm (Fin n)) (y : ℝ) :
    horizCoord α w y = angleHorizCoord (edgeAngle n α) w y := rfl

@[simp] theorem horizCoord_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (w : Equiv.Perm (Fin n)) : horizCoord α w 0 = 0 :=
  angleHorizCoord_zero w (edgeAngle_mem_Ioo_zero_pi hα)

/-- Border precedence for the equally-spaced Elnitsky polygon. -/
def BorderPrecedes (α : ℝ) (u v : Equiv.Perm (Fin n)) : Prop :=
  AngleBorderPrecedes (edgeAngle n α) u v

theorem borderPrecedes_def (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    BorderPrecedes α u v = AngleBorderPrecedes (edgeAngle n α) u v := rfl

theorem borderPrecedes_iff (α : ℝ) (u v : Equiv.Perm (Fin n)) : BorderPrecedes α u v ↔
    ∀ y ∈ Set.Icc 0 (maxHeight n α), horizCoord α u y ≤ horizCoord α v y := Iff.rfl

/-- Closed Elnitsky polygon bounded on the left by `u` and on the right by `v`. -/
noncomputable def ePolygon (α : ℝ) (u v : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) :=
  anglePolygon (edgeAngle n α) u v

theorem ePolygon_def (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    ePolygon α u v = anglePolygon (edgeAngle n α) u v := rfl

@[simp] theorem mem_ePolygon_iff {α : ℝ} {u v : Equiv.Perm (Fin n)} {p : ℝ × ℝ} :
    p ∈ ePolygon α u v ↔ p.2 ∈ Set.Icc 0 (maxHeight n α) ∧
      horizCoord α u p.2 ≤ p.1 ∧ p.1 ≤ horizCoord α v p.2 := Iff.rfl

/-- Standard Elnitsky polygon `P(w)` bounded on the left by `1` and on the right by `w`. -/
noncomputable def ePolygonId (α : ℝ) (w : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) := ePolygon α 1 w

theorem ePolygonId_def (α : ℝ) (w : Equiv.Perm (Fin n)) : ePolygonId α w = ePolygon α 1 w := rfl

/-- Half-open tiling interior of `ePolygon α u v`. -/
noncomputable def ePolygonInterior (α : ℝ) (u v : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) :=
  anglePolygonInterior (edgeAngle n α) u v

theorem ePolygonInterior_def (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    ePolygonInterior α u v = anglePolygonInterior (edgeAngle n α) u v := rfl

@[simp] theorem mem_ePolygonInterior_iff {α : ℝ} {u v : Equiv.Perm (Fin n)} {p : ℝ × ℝ} :
    p ∈ ePolygonInterior α u v ↔ p.2 ∈ Set.Ioo 0 (maxHeight n α) ∧
      horizCoord α u p.2 ≤ p.1 ∧ p.1 < horizCoord α v p.2 := Iff.rfl

@[simp] theorem ePolygonInterior_self (α : ℝ) (w : Equiv.Perm (Fin n)) :
    ePolygonInterior α w w = ∅ := anglePolygonInterior_self _ _

theorem ePolygonInterior_subset_ePolygon (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    ePolygonInterior α u v ⊆ ePolygon α u v := anglePolygonInterior_subset_anglePolygon _ u v

/-- Strict open interior of `ePolygon α u v`. -/
noncomputable def strictEPolygonInterior (α : ℝ) (u v : Equiv.Perm (Fin n)) : Set (ℝ × ℝ) :=
  strictAnglePolygonInterior (edgeAngle n α) u v

theorem strictEPolygonInterior_def (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    strictEPolygonInterior α u v = strictAnglePolygonInterior (edgeAngle n α) u v := rfl

@[simp] theorem mem_strictEPolygonInterior_iff {α : ℝ} {u v : Equiv.Perm (Fin n)} {p : ℝ × ℝ} :
    p ∈ strictEPolygonInterior α u v ↔ p.2 ∈ Set.Ioo 0 (maxHeight n α) ∧
      horizCoord α u p.2 < p.1 ∧ p.1 < horizCoord α v p.2 := Iff.rfl

theorem strictEPolygonInterior_subset_ePolygonInterior (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    strictEPolygonInterior α u v ⊆ ePolygonInterior α u v :=
  strictAnglePolygonInterior_subset_anglePolygonInterior _ u v

theorem interior_ePolygon_subset (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    interior (ePolygon α u v) ⊆ strictEPolygonInterior α u v :=
  interior_anglePolygon_subset (edgeAngle n α) u v

/-- Equally-spaced tile relation `(u, v)`: both borders lie in `ePolygon α u v`. -/
def IsTile (α : ℝ) (u v : Equiv.Perm (Fin n)) : Prop := IsAngleTile (edgeAngle n α) u v

theorem isTile_def (α : ℝ) (u v : Equiv.Perm (Fin n)) :
    IsTile α u v = IsAngleTile (edgeAngle n α) u v := rfl

theorem isTile_iff {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) (u v : Equiv.Perm (Fin n)) :
    IsTile α u v ↔ BorderPrecedes α u v := isAngleTile_iff (edgeAngle_mem_Ioo_zero_pi hα) u v

theorem horizCoord_vertex {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) (w : Equiv.Perm (Fin n))
    (hn : 0 < n) {m : ℕ} (hm : m ≤ n) :
    horizCoord α w (borderVertex α w m).2 = (borderVertex α w m).1 :=
  angleHorizCoord_vertex w (edgeAngle_mem_Ioo_zero_pi hα) hn hm

theorem mem_border_iff_horizCoord {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (w : Equiv.Perm (Fin n)) (hn : 0 < n) {p : ℝ × ℝ} :
    p ∈ border α w ↔ p.2 ∈ Set.Icc 0 (maxHeight n α) ∧ p.1 = horizCoord α w p.2 :=
  mem_angleBorder_iff_angleHorizCoord w (edgeAngle_mem_Ioo_zero_pi hα) hn

/-- Injectivity of the equally-spaced border map `w ↦ border α w` for `α ∈ (0, π / 2)`. -/
theorem border_injective {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    Function.Injective (border (n := n) α) :=
  angleBorder_injective (strictMono_edgeAngle hα.2) (edgeAngle_mem_Ioo_zero_pi hα)

theorem continuousOn_horizCoord {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (w : Equiv.Perm (Fin n)) : ContinuousOn (horizCoord α w) (Set.Icc 0 (maxHeight n α)) :=
  continuousOn_angleHorizCoord w (edgeAngle_mem_Ioo_zero_pi hα)

/-- `1`-Lipschitz continuity on `[0, maxHeight n α]` for `α ∈ [π / 4, π / 2)`. -/
theorem abs_horizCoord_sub_horizCoord_le {α : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2)) (w : Equiv.Perm (Fin n))
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc 0 (maxHeight n α)) (hy₂ : y₂ ∈ Set.Icc 0 (maxHeight n α)) :
    |horizCoord α w y₁ - horizCoord α w y₂| ≤ |y₁ - y₂| :=
  abs_angleHorizCoord_sub_angleHorizCoord_le w (edgeAngle_mem_Icc_pi_div_four hα) hy₁ hy₂

@[refl] theorem BorderPrecedes.refl (α : ℝ) (w : Equiv.Perm (Fin n)) : BorderPrecedes α w w :=
  AngleBorderPrecedes.refl _ w

@[trans] theorem BorderPrecedes.trans {α : ℝ} {u v w : Equiv.Perm (Fin n)}
    (huv : BorderPrecedes α u v) (hvw : BorderPrecedes α v w) : BorderPrecedes α u w :=
  AngleBorderPrecedes.trans huv hvw

theorem BorderPrecedes.antisymm {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    {u v : Equiv.Perm (Fin n)} (huv : BorderPrecedes α u v) (hvu : BorderPrecedes α v u) :
    u = v := AngleBorderPrecedes.antisymm (strictMono_edgeAngle hα.2)
  (edgeAngle_mem_Ioo_zero_pi hα) huv hvu

@[refl] theorem IsTile.refl {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) (w : Equiv.Perm (Fin n)) :
    IsTile α w w := IsAngleTile.refl (edgeAngle_mem_Ioo_zero_pi hα) w

@[trans] theorem IsTile.trans {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    {u v w : Equiv.Perm (Fin n)} (huv : IsTile α u v) (hvw : IsTile α v w) : IsTile α u w :=
  IsAngleTile.trans (edgeAngle_mem_Ioo_zero_pi hα) huv hvw

theorem IsTile.antisymm {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) {u v : Equiv.Perm (Fin n)}
    (huv : IsTile α u v) (hvu : IsTile α v u) : u = v :=
  IsAngleTile.antisymm (strictMono_edgeAngle hα.2) (edgeAngle_mem_Ioo_zero_pi hα) huv hvu
end EquallySpaced

/-! ### Section 5: Positive and Negative Witnesses on `Equiv.Perm (Fin 2)` -/

section Witnesses

private theorem fin2_geom : edgeAngle 2 (Real.pi / 4) 0 = Real.pi / 4 ∧
    edgeAngle 2 (Real.pi / 4) 1 = 3 * Real.pi / 4 ∧ maxHeight 2 (Real.pi / 4) = Real.sqrt 2 ∧
    angleSlope (edgeAngle 2 (Real.pi / 4)) 0 = -1 ∧
    angleSlope (edgeAngle 2 (Real.pi / 4)) 1 = 1 := by
  have h0 : edgeAngle 2 (Real.pi / 4) 0 = Real.pi / 4 := by rw [edgeAngle_def]; split_ifs <;> simp
  have h1 : edgeAngle 2 (Real.pi / 4) 1 = 3 * Real.pi / 4 := by
    rw [edgeAngle_def]; split_ifs <;> [omega; (simp; ring)]
  have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · rw [maxHeight_def, angleMaxHeight_def, Fin.sum_univ_two, h0, h1, Real.sin_pi_div_four, hs]; ring
  · rw [angleSlope_def, angleVec_fst, angleVec_snd, h0, Real.cos_pi_div_four,
      Real.sin_pi_div_four, neg_div, div_self hne]
  · rw [angleSlope_def, angleVec_fst, angleVec_snd, h1, hc, hs, neg_neg, div_self hne]

private theorem fin2_v (w : Equiv.Perm (Fin 2)) : borderVertex (Real.pi / 4) w 1 =
    (if w 0 = 0 then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2, Real.sqrt 2 / 2) := by
  have hz : ∀ x : ℝ × ℝ, (0, 0) + x = x := zero_add
  rw [borderVertex_def, angleBorderVertex_succ _ _ (by decide), angleBorderVertex_zero, hz]
  change angleVec (edgeAngle 2 (Real.pi / 4)) (w 0) = _; rw [angleVec_def]
  by_cases h0 : w 0 = 0
  · simp [h0, fin2_geom.1, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · have h1 : w 0 = 1 := Fin.ext (by have := (w 0).isLt; omega)
    simp [h1, fin2_geom.2.1, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]

private theorem fin2_hc (w : Equiv.Perm (Fin 2)) {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ Real.sqrt 2) :
    horizCoord (Real.pi / 4) w y = if y ≤ Real.sqrt 2 / 2 then
      y * angleSlope (edgeAngle 2 (Real.pi / 4)) (w 0)
    else (borderVertex (Real.pi / 4) w 1).1 +
      (y - Real.sqrt 2 / 2) * angleSlope (edgeAngle 2 (Real.pi / 4)) (w 1) := by
  have hIoo := edgeAngle_mem_Ioo_zero_pi (n := 2) (α := Real.pi / 4)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  split_ifs with hlo
  · have hy0 : y ∈ Set.Icc (angleBorderVertex (edgeAngle 2 (Real.pi / 4)) w (0 : Fin 2).val).2
        (angleBorderVertex (edgeAngle 2 (Real.pi / 4)) w ((0 : Fin 2).val + 1)).2 := by
      simp only [Fin.val_zero, zero_add, angleBorderVertex_zero, ← borderVertex_def, fin2_v]
      exact ⟨h0, hlo⟩
    rw [horizCoord_def, angleHorizCoord_eq_of_mem_Icc w hIoo (i := 0) hy0, angleEdgeHorizCoord_def]
    simp [angleBorderVertex_zero]
  · have hv2 : (angleBorderVertex (edgeAngle 2 (Real.pi / 4)) w 2).2 = Real.sqrt 2 := by
      rw [angleBorderVertex_n_snd, ← maxHeight_def, fin2_geom.2.2.1]
    have hy1 : y ∈ Set.Icc (angleBorderVertex (edgeAngle 2 (Real.pi / 4)) w (1 : Fin 2).val).2
        (angleBorderVertex (edgeAngle 2 (Real.pi / 4)) w ((1 : Fin 2).val + 1)).2 := by
      rw [Fin.val_one, ← borderVertex_def, fin2_v, hv2]; exact ⟨(not_le.mp hlo).le, h2⟩
    rw [horizCoord_def, angleHorizCoord_eq_of_mem_Icc w hIoo (i := 1) hy1, angleEdgeHorizCoord_def,
      Fin.val_one, ← borderVertex_def, fin2_v]

/-- Positive witness on `Equiv.Perm (Fin 2)` at `α = π / 4`: `1` precedes `Equiv.swap 0 1`. -/
theorem borderPrecedes_one_swap_witness :
    BorderPrecedes (Real.pi / 4) (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) := by
  rw [borderPrecedes_iff, fin2_geom.2.2.1]; intro y hy
  rw [fin2_hc _ hy.1 hy.2, fin2_hc _ hy.1 hy.2]
  simp [fin2_geom.2.2.2.1, fin2_geom.2.2.2.2, fin2_v]; split_ifs <;> linarith [hy.1, hy.2]

/-- Positive tile witness on `Equiv.Perm (Fin 2)` at `α = π / 4`. -/
theorem isTile_one_swap_witness : IsTile (Real.pi / 4) (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) :=
  (isTile_iff ⟨by positivity, by linarith [Real.pi_pos]⟩ _ _).mpr borderPrecedes_one_swap_witness

/-- Negative witness on `Equiv.Perm (Fin 2)` at `α = π / 4`. -/
theorem not_borderPrecedes_swap_one_witness :
    ¬ BorderPrecedes (Real.pi / 4) (Equiv.swap (0 : Fin 2) 1) 1 := fun h ↦ by
  have hα : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hle := (borderPrecedes_iff _ _ _).mp h (Real.sqrt 2 / 2)
    (by rw [fin2_geom.2.2.1]; exact ⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩)
  have h1 := horizCoord_vertex (n := 2) hα 1 (by decide) (m := 1) (by decide)
  have hs := horizCoord_vertex (n := 2) hα (Equiv.swap 0 1) (by decide) (m := 1) (by decide)
  rw [fin2_v] at h1 hs; simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, ite_true,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] at h1 hs
  rw [h1, hs] at hle; have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith

/-- Negative tile witness on `Equiv.Perm (Fin 2)` at `α = π / 4`. -/
theorem not_isTile_swap_one_witness : ¬ IsTile (Real.pi / 4) (Equiv.swap (0 : Fin 2) 1) 1 :=
  (isTile_iff ⟨by positivity, by linarith [Real.pi_pos]⟩ _ _).not.mpr
    not_borderPrecedes_swap_one_witness
end Witnesses

end Elnitsky
