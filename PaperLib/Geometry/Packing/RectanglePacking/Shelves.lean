module

public import PaperLib.Geometry.Packing.RectanglePacking.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.Packing.RectanglePacking.Regions

/-!
# Horizontal Shelves, Row Stacking, Measurable Area Bounds, and L-Shaped Containers

Horizontal shelf placements, finite and countable vertical row stacking, measurable-region Lebesgue
area bounds, exact Lebesgue measure and packing containment for $L$-shaped containers, and concrete
grid and $L$-shaped packing witnesses.

## Main declarations

- Shelves & rows: `isAxisParallelRectPacking_shelf_fin`, `isAxisParallelRectPacking_shelf_nat`,
  `isAxisParallelRectPacking_shelf_nat_of_sum_range_le`,
  `exists_isAxisParallelRectPacking_stack_rows_fin`, `hasAxisParallelRectPacking_stack_rows_fin`,
  `exists_isAxisParallelRotatableRectPacking_stack_rows_fin`,
  `hasAxisParallelRotatableRectPacking_stack_rows_fin`,
  `exists_isAxisParallelRectPacking_stack_rows_nat`, `hasAxisParallelRectPacking_stack_rows_nat`,
  `exists_isAxisParallelRectPacking_stack_rows_nat_of_sum_range_le`,
  `hasAxisParallelRectPacking_stack_rows_nat_of_sum_range_le`,
  `exists_isAxisParallelRotatableRectPacking_stack_rows_nat`,
  `hasAxisParallelRotatableRectPacking_stack_rows_nat`,
  `exists_isAxisParallelRotatableRectPacking_stack_rows_nat_of_sum_range_le`,
  `hasAxisParallelRotatableRectPacking_stack_rows_nat_of_sum_range_le`,
  `hasAxisParallelRectPacking_shelves_fin`, `hasAxisParallelRotatableRectPacking_shelves_fin`,
  `hasAxisParallelRectPacking_shelves_nat`, `hasAxisParallelRotatableRectPacking_shelves_nat`
- Area & $L$-shape: `rectClosedRegion`, `lShapedContainer`,
  `sum_mul_pos_le_volume_of_subset_measurable`, `sum_mul_le_volume_of_subset_measurable`,
  `tsum_mul_pos_le_volume_of_subset_measurable`, `tsum_mul_le_volume_of_subset_measurable`,
  `sum_mul_le_volume_of_isAxisParallelRectPacking`,
  `tsum_mul_le_volume_of_isAxisParallelRectPacking`,
  `sum_mul_le_volume_of_isAxisParallelRotatableRectPacking`,
  `tsum_mul_le_volume_of_isAxisParallelRotatableRectPacking`, `isCompact_lShapedContainer`,
  `measurableSet_lShapedContainer`, `lShapedContainer_subset_square`, `volume_lShapedContainer`,
  `exists_lShaped_packing_of_three`, `exists_lShaped_rotatable_packing_of_three`,
  `tsum_mul_le_of_lShaped_rotatable_packing`

## References

- J. W. Moon and L. Moser, *Some packing and covering theorems*,
  Colloquium Mathematicum 17(1) (1967), 103–110, doi:10.4064/cm-17-1-103-110.
- E. G. Coffman, Philippe Flajolet, Leopold Flatto, and Micha Hofri, *The Maximum of a Random Walk
  and Its Application to Rectangle Packing*, Probability in the Engineering and Informational
  Sciences 12(3) (1998), 373–386, doi:10.1017/s0269964800005258.
- Klaus Jansen and Roberto Solis-Oba, *Rectangle packing with one-dimensional resource
  augmentation*, Discrete Optimization 6(3) (2009), 310–323, doi:10.1016/j.disopt.2009.04.001.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Springer New York, 2002,
  doi:10.1007/978-1-4613-0039-7.
- Károly Böröczky, *Finite Packing and Covering*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511546587.
- Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511623813.
* Mingliang Zhu, Antal Joós, *Packing 1.35·10^{11} rectangles into a unit square*,
  arXiv:2211.10356 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### Horizontal shelves and vertical row stacking -/

section ShelfAndRows

private lemma insert_Iio_eq_Iic {m : ℕ} (a : Fin m) :
    insert a (Finset.Iio a) = Finset.Iic a := by
  ext s
  simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_Iic]
  exact le_iff_eq_or_lt.symm

/-- Horizontal placement on a single finite shelf: `m` rectangles of heights `≤ H₀` and
`∑ j, max (w j) 0 ≤ W₀` pack side by side at `x j = ∑ s ∈ Finset.Iio j, max (w s) 0`,
`y j = 0` inside `[0, W₀] × [0, H₀]`. -/
theorem isAxisParallelRectPacking_shelf_fin {m : ℕ} {w h : Fin m → ℝ} {W₀ H₀ : ℝ}
    (hH₀ : 0 ≤ H₀) (hh : ∀ j, h j ≤ H₀) (hw : ∑ j, max (w j) 0 ≤ W₀) :
    IsAxisParallelRectPacking w h W₀ H₀
      (fun j ↦ ∑ s ∈ Finset.Iio j, max (w s) 0) (fun _ ↦ 0) := by
  have hW₀ : 0 ≤ W₀ := (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _).trans hw
  rw [isAxisParallelRectPacking_iff]
  refine ⟨hW₀, hH₀, fun j hj ↦ ?_, fun j j' hne hj hj' ↦ ?_⟩
  · have hsum_add : (∑ s ∈ Finset.Iio j, max (w s) 0) + w j =
        ∑ s ∈ Finset.Iic j, max (w s) 0 := by
      rw [← insert_Iio_eq_Iic j, Finset.sum_insert Finset.notMem_Iio_self, max_eq_left hj.1.le,
        add_comm]
    have hle_tot : ∑ s ∈ Finset.Iic j, max (w s) 0 ≤ ∑ s, max (w s) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ le_max_right _ _
    refine ⟨Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, hsum_add.symm ▸ hle_tot.trans hw,
      le_rfl, by simpa using hh j⟩
  · wlog hlt : j < j' generalizing j j'
    · have hgt : j' < j := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rcases this j' j hne.symm hj' hj hgt with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))
    have hsum_add : (∑ s ∈ Finset.Iio j, max (w s) 0) + max (w j) 0 =
        ∑ s ∈ Finset.Iic j, max (w s) 0 := by
      rw [← insert_Iio_eq_Iic j, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    have hsub : Finset.Iic j ⊆ Finset.Iio j' := fun s hs ↦
      Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hs).trans_lt hlt)
    have hle : ∑ s ∈ Finset.Iic j, max (w s) 0 ≤ ∑ s ∈ Finset.Iio j', max (w s) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_right _ _
    exact Or.inl (by linarith [hsum_add, hle, le_max_left (w j) 0])

/-- Horizontal placement on a single countable shelf from uniform partial-sum bounds
`∀ m, ∑ s ∈ Finset.range m, max (w s) 0 ≤ W₀`. -/
theorem isAxisParallelRectPacking_shelf_nat_of_sum_range_le {w h : ℕ → ℝ} {W₀ H₀ : ℝ}
    (hH₀ : 0 ≤ H₀) (hh : ∀ j, h j ≤ H₀)
    (hw : ∀ m, ∑ s ∈ Finset.range m, max (w s) 0 ≤ W₀) :
    IsAxisParallelRectPacking w h W₀ H₀
      (fun j ↦ ∑ s ∈ Finset.range j, max (w s) 0) (fun _ ↦ 0) := by
  have hW₀ : 0 ≤ W₀ := by simpa using hw 0
  rw [isAxisParallelRectPacking_iff]
  refine ⟨hW₀, hH₀, fun j hj ↦ ?_, fun j j' hne hj hj' ↦ ?_⟩
  · have hsucc : (∑ s ∈ Finset.range j, max (w s) 0) + w j =
        ∑ s ∈ Finset.range (j + 1), max (w s) 0 := by
      rw [Finset.sum_range_succ, max_eq_left hj.1.le]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, hsucc.symm ▸ hw (j + 1),
      le_rfl, by simpa using hh j⟩
  · wlog hlt : j < j' generalizing j j'
    · have hgt : j' < j := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rcases this j' j hne.symm hj' hj hgt with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))
    have hsucc : (∑ s ∈ Finset.range j, max (w s) 0) + max (w j) 0 =
        ∑ s ∈ Finset.range (j + 1), max (w s) 0 := by
      rw [Finset.sum_range_succ]
    have hle : ∑ s ∈ Finset.range (j + 1), max (w s) 0 ≤
        ∑ s ∈ Finset.range j', max (w s) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun _ _ _ ↦ le_max_right _ _
    exact Or.inl (by linarith [hsucc, hle, le_max_left (w j) 0])

/-- Horizontal placement on a single countable shelf from summability and
`∑' j, max (w j) 0 ≤ W₀`. -/
theorem isAxisParallelRectPacking_shelf_nat {w h : ℕ → ℝ} {W₀ H₀ : ℝ}
    (hH₀ : 0 ≤ H₀) (hh : ∀ j, h j ≤ H₀)
    (hsum : Summable (fun j ↦ max (w j) 0)) (hw : ∑' j, max (w j) 0 ≤ W₀) :
    IsAxisParallelRectPacking w h W₀ H₀
      (fun j ↦ ∑ s ∈ Finset.range j, max (w s) 0) (fun _ ↦ 0) :=
  isAxisParallelRectPacking_shelf_nat_of_sum_range_le hH₀ hh fun m ↦
    (hsum.sum_le_tsum (Finset.range m) fun _ _ ↦ le_max_right _ _).trans hw

private lemma stack_rows_general {K : Type*} [LinearOrder K]
    {I : K → Type*} {w h : (k : K) → I k → ℝ} {W H : ℝ} {Wk Hk Y : K → ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hWk : ∀ k, Wk k ≤ W) (hYnn : ∀ k, 0 ≤ Y k)
    (hY_mono : ∀ ⦃k k' : K⦄, k < k' → Y k + Hk k ≤ Y k')
    (hY_top : ∀ k, Y k + Hk k ≤ H)
    (xk yk : (k : K) → I k → ℝ)
    (hxy : ∀ k, IsAxisParallelRectPacking (w k) (h k) (Wk k) (Hk k) (xk k) (yk k)) :
    IsAxisParallelRectPacking (fun p : Σ k, I k ↦ w p.1 p.2) (fun p : Σ k, I k ↦ h p.1 p.2)
      W H (fun p ↦ xk p.1 p.2) (fun p ↦ Y p.1 + yk p.1 p.2) ∧
      (∀ k i, 0 < w k i ∧ 0 < h k i →
        0 ≤ xk k i ∧ xk k i + w k i ≤ Wk k ∧
        Y k ≤ Y k + yk k i ∧ Y k + yk k i + h k i ≤ Y k + Hk k ∧ Y k + Hk k ≤ H) := by
  have hstrip : ∀ k i, 0 < w k i ∧ 0 < h k i →
      0 ≤ xk k i ∧ xk k i + w k i ≤ Wk k ∧
      Y k ≤ Y k + yk k i ∧ Y k + yk k i + h k i ≤ Y k + Hk k ∧ Y k + Hk k ≤ H := fun k i hi ↦ by
    obtain ⟨_, _, hcont, _⟩ := isAxisParallelRectPacking_iff.mp (hxy k)
    obtain ⟨hx0, hxW, hy0, hyH⟩ := hcont i hi
    exact ⟨hx0, hxW, le_add_of_nonneg_right hy0, by linarith, hY_top k⟩
  refine ⟨?_, hstrip⟩
  rw [isAxisParallelRectPacking_iff]
  refine ⟨hW, hH, fun p hp ↦ ?_, fun p q hpq hp hq ↦ ?_⟩
  · obtain ⟨hx0, hxW, hy0, hyH, htop⟩ := hstrip p.1 p.2 hp
    exact ⟨hx0, hxW.trans (hWk p.1), (hYnn p.1).trans hy0, hyH.trans htop⟩
  · rcases p with ⟨k, i⟩
    rcases q with ⟨k', i'⟩
    by_cases hk : k = k'
    · subst hk
      have hii' : i ≠ i' := fun heq ↦ hpq (congrArg (Sigma.mk k) heq)
      obtain ⟨_, _, _, hsep⟩ := isAxisParallelRectPacking_iff.mp (hxy k)
      rcases hsep i i' hii' hp hq with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · rcases lt_or_gt_of_ne hk with hlt | hlt
      · obtain ⟨_, _, _, hyH, _⟩ := hstrip k i hp
        obtain ⟨_, _, hy0', _, _⟩ := hstrip k' i' hq
        exact Or.inr (Or.inr (Or.inl (hyH.trans ((hY_mono hlt).trans hy0'))))
      · obtain ⟨_, _, hy0, _, _⟩ := hstrip k i hp
        obtain ⟨_, _, _, hyH', _⟩ := hstrip k' i' hq
        exact Or.inr (Or.inr (Or.inr (hyH'.trans ((hY_mono hlt).trans hy0))))

/-- Finite vertical stacking of interior-disjoint rows (constructive coordinates): given
fixed-orientation packings of `I k` in `[0, Wk k] × [0, Hk k]` for `k : Fin K` with
`Wk k ≤ W` and `∑ k, Hk k ≤ H`, stacking row `k` at vertical offset `∑ j ∈ Finset.Iio k, Hk j`
packs `Σ k, I k` in `[0, W] × [0, H]` with every active rectangle inside its row strip. -/
theorem exists_isAxisParallelRectPacking_stack_rows_fin
    {K : ℕ} {I : Fin K → Type*} {w h : (k : Fin K) → I k → ℝ} {W H : ℝ}
    {Wk Hk : Fin K → ℝ} (hW : 0 ≤ W) (hWk : ∀ k, Wk k ≤ W) (hHk : ∑ k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRectPacking (w k) (h k) (Wk k) (Hk k)) :
    ∃ x y : (Σ k, I k) → ℝ,
      IsAxisParallelRectPacking (fun p ↦ w p.1 p.2) (fun p ↦ h p.1 p.2) W H x y ∧
      (∀ k i, 0 < w k i ∧ 0 < h k i →
        0 ≤ x ⟨k, i⟩ ∧ x ⟨k, i⟩ + w k i ≤ Wk k ∧
        (∑ j ∈ Finset.Iio k, Hk j) ≤ y ⟨k, i⟩ ∧
        y ⟨k, i⟩ + h k i ≤ (∑ j ∈ Finset.Iio k, Hk j) + Hk k ∧
        (∑ j ∈ Finset.Iio k, Hk j) + Hk k ≤ H) := by
  classical
  choose xk yk hxy using hpack
  have hHknn : ∀ k, 0 ≤ Hk k := fun k ↦ (hxy k).nonneg_height
  have hH : 0 ≤ H := (Finset.sum_nonneg fun k _ ↦ hHknn k).trans hHk
  have hsum_add : ∀ k, (∑ j ∈ Finset.Iio k, Hk j) + Hk k = ∑ j ∈ Finset.Iic k, Hk j := fun k ↦ by
    rw [← insert_Iio_eq_Iic k, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
  refine ⟨fun p ↦ xk p.1 p.2, fun p ↦ (∑ j ∈ Finset.Iio p.1, Hk j) + yk p.1 p.2, ?_⟩
  exact stack_rows_general (Y := fun k ↦ ∑ j ∈ Finset.Iio k, Hk j) hW hH hWk
    (fun k ↦ Finset.sum_nonneg fun _ _ ↦ hHknn _)
    (fun k k' hlt ↦ (hsum_add k).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hs).trans_lt hlt))
      fun _ _ _ ↦ hHknn _))
    (fun k ↦ (hsum_add k).trans_le ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ hHknn _).trans hHk))
    xk yk hxy

/-- Finite vertical stacking of interior-disjoint rows (existence form). -/
theorem hasAxisParallelRectPacking_stack_rows_fin
    {K : ℕ} {I : Fin K → Type*} {w h : (k : Fin K) → I k → ℝ} {W H : ℝ}
    {Wk Hk : Fin K → ℝ} (hW : 0 ≤ W) (hWk : ∀ k, Wk k ≤ W) (hHk : ∑ k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRectPacking (w k) (h k) (Wk k) (Hk k)) :
    HasAxisParallelRectPacking (fun p : Σ k, I k ↦ w p.1 p.2)
      (fun p : Σ k, I k ↦ h p.1 p.2) W H :=
  let ⟨x, y, hxy, _⟩ := exists_isAxisParallelRectPacking_stack_rows_fin hW hWk hHk hpack
  ⟨x, y, hxy⟩

/-- Finite vertical stacking of interior-disjoint rows for rotatable packings (constructive
coordinates and strip containment). -/
theorem exists_isAxisParallelRotatableRectPacking_stack_rows_fin
    {K : ℕ} {I : Fin K → Type*} {w h : (k : Fin K) → I k → ℝ} {W H : ℝ}
    {Wk Hk : Fin K → ℝ} (hW : 0 ≤ W) (hWk : ∀ k, Wk k ≤ W) (hHk : ∑ k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRotatableRectPacking (w k) (h k) (Wk k) (Hk k)) :
    ∃ (x y : (Σ k, I k) → ℝ) (rot : (Σ k, I k) → Bool),
      IsAxisParallelRotatableRectPacking (fun p ↦ w p.1 p.2) (fun p ↦ h p.1 p.2) W H
        x y rot ∧
      (∀ k i, 0 < w k i ∧ 0 < h k i →
        0 ≤ x ⟨k, i⟩ ∧
        x ⟨k, i⟩ + (if rot ⟨k, i⟩ then h k i else w k i) ≤ Wk k ∧
        (∑ j ∈ Finset.Iio k, Hk j) ≤ y ⟨k, i⟩ ∧
        y ⟨k, i⟩ + (if rot ⟨k, i⟩ then w k i else h k i) ≤
          (∑ j ∈ Finset.Iio k, Hk j) + Hk k ∧
        (∑ j ∈ Finset.Iio k, Hk j) + Hk k ≤ H) := by
  classical
  choose xk yk rk hxy using hpack
  obtain ⟨x, y, hpack_xy, hstrip⟩ := exists_isAxisParallelRectPacking_stack_rows_fin hW hWk hHk
    fun k ↦ ⟨xk k, yk k, isAxisParallelRotatableRectPacking_iff.mp (hxy k)⟩
  refine ⟨x, y, fun p ↦ rk p.1 p.2, isAxisParallelRotatableRectPacking_iff.mpr hpack_xy, ?_⟩
  intro k i hi
  exact hstrip k i (by cases rk k i <;> simp [hi])

/-- Finite vertical stacking of interior-disjoint rows for rotatable packings (existence form). -/
theorem hasAxisParallelRotatableRectPacking_stack_rows_fin
    {K : ℕ} {I : Fin K → Type*} {w h : (k : Fin K) → I k → ℝ} {W H : ℝ}
    {Wk Hk : Fin K → ℝ} (hW : 0 ≤ W) (hWk : ∀ k, Wk k ≤ W) (hHk : ∑ k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRotatableRectPacking (w k) (h k) (Wk k) (Hk k)) :
    HasAxisParallelRotatableRectPacking (fun p : Σ k, I k ↦ w p.1 p.2)
      (fun p : Σ k, I k ↦ h p.1 p.2) W H :=
  let ⟨x, y, rot, hxy, _⟩ :=
    exists_isAxisParallelRotatableRectPacking_stack_rows_fin hW hWk hHk hpack
  ⟨x, y, rot, hxy⟩

/-- Countable vertical stacking of interior-disjoint rows from partial-sum bounds
`∀ m, ∑ j ∈ Finset.range m, Hk j ≤ H` (constructive coordinates and strip containment). -/
theorem exists_isAxisParallelRectPacking_stack_rows_nat_of_sum_range_le
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hHk : ∀ m, ∑ j ∈ Finset.range m, Hk j ≤ H)
    (hpack : ∀ k, HasAxisParallelRectPacking (w k) (h k) (Wk k) (Hk k)) :
    ∃ x y : (Σ k, I k) → ℝ,
      IsAxisParallelRectPacking (fun p ↦ w p.1 p.2) (fun p ↦ h p.1 p.2) W H x y ∧
      (∀ k i, 0 < w k i ∧ 0 < h k i →
        0 ≤ x ⟨k, i⟩ ∧ x ⟨k, i⟩ + w k i ≤ Wk k ∧
        (∑ j ∈ Finset.range k, Hk j) ≤ y ⟨k, i⟩ ∧
        y ⟨k, i⟩ + h k i ≤ (∑ j ∈ Finset.range k, Hk j) + Hk k ∧
        (∑ j ∈ Finset.range k, Hk j) + Hk k ≤ H) := by
  classical
  choose xk yk hxy using hpack
  have hW : 0 ≤ W := (hxy 0).nonneg_width.trans (hWk 0)
  have hH : 0 ≤ H := by simpa using hHk 0
  have hHknn : ∀ k, 0 ≤ Hk k := fun k ↦ (hxy k).nonneg_height
  refine ⟨fun p ↦ xk p.1 p.2, fun p ↦ (∑ j ∈ Finset.range p.1, Hk j) + yk p.1 p.2, ?_⟩
  exact stack_rows_general (Y := fun k ↦ ∑ j ∈ Finset.range k, Hk j) hW hH hWk
    (fun k ↦ Finset.sum_nonneg fun _ _ ↦ hHknn _)
    (fun k k' hlt ↦ (Finset.sum_range_succ Hk k).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun _ _ _ ↦ hHknn _))
    (fun k ↦ (Finset.sum_range_succ Hk k).symm.trans_le (hHk (k + 1)))
    xk yk hxy

/-- Countable vertical stacking of interior-disjoint rows from summability and
`∑' k, Hk k ≤ H` (constructive coordinates and strip containment). -/
theorem exists_isAxisParallelRectPacking_stack_rows_nat
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hsum : Summable Hk) (hHk : ∑' k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRectPacking (w k) (h k) (Wk k) (Hk k)) :
    ∃ x y : (Σ k, I k) → ℝ,
      IsAxisParallelRectPacking (fun p ↦ w p.1 p.2) (fun p ↦ h p.1 p.2) W H x y ∧
      (∀ k i, 0 < w k i ∧ 0 < h k i →
        0 ≤ x ⟨k, i⟩ ∧ x ⟨k, i⟩ + w k i ≤ Wk k ∧
        (∑ j ∈ Finset.range k, Hk j) ≤ y ⟨k, i⟩ ∧
        y ⟨k, i⟩ + h k i ≤ (∑ j ∈ Finset.range k, Hk j) + Hk k ∧
        (∑ j ∈ Finset.range k, Hk j) + Hk k ≤ H) :=
  exists_isAxisParallelRectPacking_stack_rows_nat_of_sum_range_le hWk
    (fun m ↦ (hsum.sum_le_tsum (Finset.range m) fun j _ ↦ (hpack j).nonneg_height).trans hHk)
    hpack

/-- Countable vertical stacking of interior-disjoint rows from partial-sum bounds
(existence form). -/
theorem hasAxisParallelRectPacking_stack_rows_nat_of_sum_range_le
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hHk : ∀ m, ∑ j ∈ Finset.range m, Hk j ≤ H)
    (hpack : ∀ k, HasAxisParallelRectPacking (w k) (h k) (Wk k) (Hk k)) :
    HasAxisParallelRectPacking (fun p : Σ k, I k ↦ w p.1 p.2)
      (fun p : Σ k, I k ↦ h p.1 p.2) W H :=
  let ⟨x, y, hxy, _⟩ :=
    exists_isAxisParallelRectPacking_stack_rows_nat_of_sum_range_le hWk hHk hpack
  ⟨x, y, hxy⟩

/-- Countable vertical stacking of interior-disjoint rows from summability and
`∑' k, Hk k ≤ H` (existence form). -/
theorem hasAxisParallelRectPacking_stack_rows_nat
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hsum : Summable Hk) (hHk : ∑' k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRectPacking (w k) (h k) (Wk k) (Hk k)) :
    HasAxisParallelRectPacking (fun p : Σ k, I k ↦ w p.1 p.2)
      (fun p : Σ k, I k ↦ h p.1 p.2) W H :=
  let ⟨x, y, hxy, _⟩ := exists_isAxisParallelRectPacking_stack_rows_nat hWk hsum hHk hpack
  ⟨x, y, hxy⟩

/-- Countable vertical stacking of interior-disjoint rows for rotatable packings from partial-sum
bounds `∀ m, ∑ j ∈ Finset.range m, Hk j ≤ H` (constructive coordinates and strip containment). -/
theorem exists_isAxisParallelRotatableRectPacking_stack_rows_nat_of_sum_range_le
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hHk : ∀ m, ∑ j ∈ Finset.range m, Hk j ≤ H)
    (hpack : ∀ k, HasAxisParallelRotatableRectPacking (w k) (h k) (Wk k) (Hk k)) :
    ∃ (x y : (Σ k, I k) → ℝ) (rot : (Σ k, I k) → Bool),
      IsAxisParallelRotatableRectPacking (fun p ↦ w p.1 p.2) (fun p ↦ h p.1 p.2) W H
        x y rot ∧
      (∀ k i, 0 < w k i ∧ 0 < h k i →
        0 ≤ x ⟨k, i⟩ ∧
        x ⟨k, i⟩ + (if rot ⟨k, i⟩ then h k i else w k i) ≤ Wk k ∧
        (∑ j ∈ Finset.range k, Hk j) ≤ y ⟨k, i⟩ ∧
        y ⟨k, i⟩ + (if rot ⟨k, i⟩ then w k i else h k i) ≤
          (∑ j ∈ Finset.range k, Hk j) + Hk k ∧
        (∑ j ∈ Finset.range k, Hk j) + Hk k ≤ H) := by
  classical
  choose xk yk rk hxy using hpack
  obtain ⟨x, y, hpack_xy, hstrip⟩ :=
    exists_isAxisParallelRectPacking_stack_rows_nat_of_sum_range_le hWk hHk
      fun k ↦ ⟨xk k, yk k, isAxisParallelRotatableRectPacking_iff.mp (hxy k)⟩
  refine ⟨x, y, fun p ↦ rk p.1 p.2, isAxisParallelRotatableRectPacking_iff.mpr hpack_xy, ?_⟩
  intro k i hi
  exact hstrip k i (by cases rk k i <;> simp [hi])

/-- Countable vertical stacking of interior-disjoint rows for rotatable packings from summability
and `∑' k, Hk k ≤ H` (constructive coordinates and strip containment). -/
theorem exists_isAxisParallelRotatableRectPacking_stack_rows_nat
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hsum : Summable Hk) (hHk : ∑' k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRotatableRectPacking (w k) (h k) (Wk k) (Hk k)) :
    ∃ (x y : (Σ k, I k) → ℝ) (rot : (Σ k, I k) → Bool),
      IsAxisParallelRotatableRectPacking (fun p ↦ w p.1 p.2) (fun p ↦ h p.1 p.2) W H
        x y rot ∧
      (∀ k i, 0 < w k i ∧ 0 < h k i →
        0 ≤ x ⟨k, i⟩ ∧
        x ⟨k, i⟩ + (if rot ⟨k, i⟩ then h k i else w k i) ≤ Wk k ∧
        (∑ j ∈ Finset.range k, Hk j) ≤ y ⟨k, i⟩ ∧
        y ⟨k, i⟩ + (if rot ⟨k, i⟩ then w k i else h k i) ≤
          (∑ j ∈ Finset.range k, Hk j) + Hk k ∧
        (∑ j ∈ Finset.range k, Hk j) + Hk k ≤ H) :=
  exists_isAxisParallelRotatableRectPacking_stack_rows_nat_of_sum_range_le hWk
    (fun m ↦ (hsum.sum_le_tsum (Finset.range m) fun j _ ↦ (hpack j).nonneg_height).trans hHk)
    hpack

/-- Countable vertical stacking of interior-disjoint rows for rotatable packings from partial-sum
bounds (existence form). -/
theorem hasAxisParallelRotatableRectPacking_stack_rows_nat_of_sum_range_le
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hHk : ∀ m, ∑ j ∈ Finset.range m, Hk j ≤ H)
    (hpack : ∀ k, HasAxisParallelRotatableRectPacking (w k) (h k) (Wk k) (Hk k)) :
    HasAxisParallelRotatableRectPacking (fun p : Σ k, I k ↦ w p.1 p.2)
      (fun p : Σ k, I k ↦ h p.1 p.2) W H :=
  let ⟨x, y, rot, hxy, _⟩ :=
    exists_isAxisParallelRotatableRectPacking_stack_rows_nat_of_sum_range_le hWk hHk hpack
  ⟨x, y, rot, hxy⟩

/-- Countable vertical stacking of interior-disjoint rows for rotatable packings from summability
and `∑' k, Hk k ≤ H` (existence form). -/
theorem hasAxisParallelRotatableRectPacking_stack_rows_nat
    {I : ℕ → Type*} {w h : (k : ℕ) → I k → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hsum : Summable Hk) (hHk : ∑' k, Hk k ≤ H)
    (hpack : ∀ k, HasAxisParallelRotatableRectPacking (w k) (h k) (Wk k) (Hk k)) :
    HasAxisParallelRotatableRectPacking (fun p : Σ k, I k ↦ w p.1 p.2)
      (fun p : Σ k, I k ↦ h p.1 p.2) W H :=
  let ⟨x, y, rot, hxy, _⟩ :=
    exists_isAxisParallelRotatableRectPacking_stack_rows_nat hWk hsum hHk hpack
  ⟨x, y, rot, hxy⟩

/-- Combined finite shelf-by-shelf fixed-orientation packing into `[0, W] × [0, H]`. -/
theorem hasAxisParallelRectPacking_shelves_fin
    {K : ℕ} {m : Fin K → ℕ} {w h : (k : Fin K) → Fin (m k) → ℝ} {W H : ℝ}
    {Wk Hk : Fin K → ℝ} (hW : 0 ≤ W) (hWk : ∀ k, Wk k ≤ W)
    (hHknn : ∀ k, 0 ≤ Hk k) (hHk : ∑ k, Hk k ≤ H)
    (hh : ∀ k j, h k j ≤ Hk k) (hw : ∀ k, ∑ j, max (w k j) 0 ≤ Wk k) :
    HasAxisParallelRectPacking (fun p : Σ k, Fin (m k) ↦ w p.1 p.2)
      (fun p : Σ k, Fin (m k) ↦ h p.1 p.2) W H :=
  hasAxisParallelRectPacking_stack_rows_fin hW hWk hHk fun k ↦
    ⟨_, _, isAxisParallelRectPacking_shelf_fin (hHknn k) (hh k) (hw k)⟩

/-- Combined finite shelf-by-shelf rotatable packing into `[0, W] × [0, H]` for prescribed
per-shelf orientations `rot`. -/
theorem hasAxisParallelRotatableRectPacking_shelves_fin
    {K : ℕ} {m : Fin K → ℕ} {w h : (k : Fin K) → Fin (m k) → ℝ}
    (rot : (k : Fin K) → Fin (m k) → Bool) {W H : ℝ} {Wk Hk : Fin K → ℝ}
    (hW : 0 ≤ W) (hWk : ∀ k, Wk k ≤ W) (hHknn : ∀ k, 0 ≤ Hk k) (hHk : ∑ k, Hk k ≤ H)
    (hh : ∀ k j, (if rot k j then w k j else h k j) ≤ Hk k)
    (hw : ∀ k, ∑ j, max (if rot k j then h k j else w k j) 0 ≤ Wk k) :
    HasAxisParallelRotatableRectPacking (fun p : Σ k, Fin (m k) ↦ w p.1 p.2)
      (fun p : Σ k, Fin (m k) ↦ h p.1 p.2) W H :=
  hasAxisParallelRotatableRectPacking_stack_rows_fin hW hWk hHk fun k ↦
    ⟨_, _, rot k, isAxisParallelRotatableRectPacking_iff.mpr
      (isAxisParallelRectPacking_shelf_fin (hHknn k) (hh k) (hw k))⟩

/-- Combined countable shelf-by-shelf fixed-orientation packing into `[0, W] × [0, H]`. -/
theorem hasAxisParallelRectPacking_shelves_nat
    {w h : ℕ → ℕ → ℝ} {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hHknn : ∀ k, 0 ≤ Hk k)
    (hsumH : Summable Hk) (hHk : ∑' k, Hk k ≤ H)
    (hh : ∀ k j, h k j ≤ Hk k)
    (hsumw : ∀ k, Summable (fun j ↦ max (w k j) 0))
    (hw : ∀ k, ∑' j, max (w k j) 0 ≤ Wk k) :
    HasAxisParallelRectPacking (fun p : Σ _ : ℕ, ℕ ↦ w p.1 p.2)
      (fun p : Σ _ : ℕ, ℕ ↦ h p.1 p.2) W H :=
  hasAxisParallelRectPacking_stack_rows_nat hWk hsumH hHk fun k ↦
    ⟨_, _, isAxisParallelRectPacking_shelf_nat (hHknn k) (hh k) (hsumw k) (hw k)⟩

/-- Combined countable shelf-by-shelf rotatable packing into `[0, W] × [0, H]` for prescribed
per-shelf orientations `rot`. -/
theorem hasAxisParallelRotatableRectPacking_shelves_nat
    {w h : ℕ → ℕ → ℝ} (rot : ℕ → ℕ → Bool) {W H : ℝ} {Wk Hk : ℕ → ℝ}
    (hWk : ∀ k, Wk k ≤ W) (hHknn : ∀ k, 0 ≤ Hk k)
    (hsumH : Summable Hk) (hHk : ∑' k, Hk k ≤ H)
    (hh : ∀ k j, (if rot k j then w k j else h k j) ≤ Hk k)
    (hsumw : ∀ k, Summable (fun j ↦ max (if rot k j then h k j else w k j) 0))
    (hw : ∀ k, ∑' j, max (if rot k j then h k j else w k j) 0 ≤ Wk k) :
    HasAxisParallelRotatableRectPacking (fun p : Σ _ : ℕ, ℕ ↦ w p.1 p.2)
      (fun p : Σ _ : ℕ, ℕ ↦ h p.1 p.2) W H :=
  hasAxisParallelRotatableRectPacking_stack_rows_nat hWk hsumH hHk fun k ↦
    ⟨_, _, rot k, isAxisParallelRotatableRectPacking_iff.mpr
      (isAxisParallelRectPacking_shelf_nat (hHknn k) (hh k) (hsumw k) (hw k))⟩

end ShelfAndRows

/-! ### Measurable-region area bounds and L-shaped containers -/

section MeasurableAndLShape

/-- The closed axis-parallel rectangle `[x, x + w] × [y, y + h]` in `ℝ²`. -/
@[expose] def rectClosedRegion (x y w h : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc x (x + w) ×ˢ Set.Icc y (y + h)

theorem rectClosedRegion_def (x y w h : ℝ) :
    rectClosedRegion x y w h = Set.Icc x (x + w) ×ˢ Set.Icc y (y + h) :=
  rfl

@[grind =]
theorem mem_rectClosedRegion_iff {x y w h : ℝ} {p : ℝ × ℝ} :
    p ∈ rectClosedRegion x y w h ↔ x ≤ p.1 ∧ p.1 ≤ x + w ∧ y ≤ p.2 ∧ p.2 ≤ y + h := by
  rw [rectClosedRegion, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- The $L$-shaped container obtained by attaching `[1, 1 + δ] × [0, L₁]` and
`[0, L₂] × [1, 1 + δ]` to the unit square `[0, 1]^2`. -/
@[expose] def lShapedContainer (δ L₁ L₂ : ℝ) : Set (ℝ × ℝ) :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∪ (Set.Icc 1 (1 + δ) ×ˢ Set.Icc 0 L₁) ∪
    (Set.Icc 0 L₂ ×ˢ Set.Icc 1 (1 + δ))

theorem lShapedContainer_def (δ L₁ L₂ : ℝ) :
    lShapedContainer δ L₁ L₂ =
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∪ (Set.Icc 1 (1 + δ) ×ˢ Set.Icc 0 L₁) ∪
        (Set.Icc 0 L₂ ×ˢ Set.Icc 1 (1 + δ)) :=
  rfl

@[grind =]
theorem mem_lShapedContainer_iff {δ L₁ L₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ lShapedContainer δ L₁ L₂ ↔
      (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ 1 + δ ∧ 0 ≤ p.2 ∧ p.2 ≤ L₁) ∨
      (0 ≤ p.1 ∧ p.1 ≤ L₂ ∧ 1 ≤ p.2 ∧ p.2 ≤ 1 + δ) := by
  simp only [lShapedContainer, Set.mem_union, Set.mem_prod, Set.mem_Icc]
  tauto

/-- Finite measurable-region area bound on active rectangles: if pairwise disjoint open rectangles
associated with `(w, h, x, y, rot)` on active indices `0 < w i ∧ 0 < h i` lie inside any subset
`Ω ⊆ ℝ²` of finite outer Lebesgue measure `MeasureTheory.volume Ω ≠ ⊤`, then the area sum over any
finite active subset `F` is at most `(MeasureTheory.volume Ω).toReal`. -/
theorem sum_mul_pos_le_volume_of_subset_measurable {ι : Type*} {w h : ι → ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} {Ω : Set (ℝ × ℝ)} (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i →
      Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
        Set.Ioo (y i) (y i + if rot i then w i else h i) ⊆ Ω)
    (hdisj : ∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
      Disjoint (Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
          Set.Ioo (y i) (y i + if rot i then w i else h i))
        (Set.Ioo (x j) (x j + if rot j then h j else w j) ×ˢ
          Set.Ioo (y j) (y j + if rot j then w j else h j)))
    (F : Finset ι) (hpos : ∀ i ∈ F, 0 < w i ∧ 0 < h i) :
    ∑ i ∈ F, w i * h i ≤ (MeasureTheory.volume Ω).toReal := by
  let Q : ι → Set (ℝ × ℝ) := fun i ↦
    Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
      Set.Ioo (y i) (y i + if rot i then w i else h i)
  have hmeas : ∀ i ∈ F, MeasurableSet (Q i) := fun _ _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
  have hpair : (F : Set ι).PairwiseDisjoint Q := fun i hi j hj hij ↦
    hdisj i j hij (hpos i hi) (hpos j hj)
  have hsubF : (⋃ i ∈ F, Q i) ⊆ Ω := Set.iUnion₂_subset fun i hi ↦ hsub i (hpos i hi)
  have hvolQ : ∀ i ∈ F, MeasureTheory.volume (Q i) = ENNReal.ofReal (w i * h i) := fun i hi ↦ by
    have hpi := hpos i hi
    have hmul : (if rot i then h i else w i) * (if rot i then w i else h i) = w i * h i := by
      cases rot i <;> simp [mul_comm]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left,
      ← ENNReal.ofReal_mul (by cases rot i <;> simp [hpi.1.le, hpi.2.le]), hmul]
  have hineq : ENNReal.ofReal (∑ i ∈ F, w i * h i) ≤ MeasureTheory.volume Ω := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hpos i hi).1.le (hpos i hi).2.le]
    calc
      ∑ i ∈ F, ENNReal.ofReal (w i * h i)
          = ∑ i ∈ F, MeasureTheory.volume (Q i) :=
            Finset.sum_congr rfl fun i hi ↦ (hvolQ i hi).symm
      _ = MeasureTheory.volume (⋃ i ∈ F, Q i) :=
            (MeasureTheory.measure_biUnion_finset hpair hmeas).symm
      _ ≤ MeasureTheory.volume Ω := MeasureTheory.measure_mono hsubF
  exact (ENNReal.ofReal_le_iff_le_toReal hΩ_fin).mp hineq

/-- Finite measurable-region area bound: if the active open rectangles associated with
`(w, h, x, y, rot)` are pairwise disjoint subsets of any subset `Ω ⊆ ℝ²` of finite outer Lebesgue
measure `MeasureTheory.volume Ω ≠ ⊤`, then `∑ i ∈ F, w i * h i ≤ (MeasureTheory.volume Ω).toReal`
for any finite subset `F` on which `0 ≤ w i` and `0 ≤ h i`. -/
theorem sum_mul_le_volume_of_subset_measurable {ι : Type*} {w h : ι → ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} {Ω : Set (ℝ × ℝ)} (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i →
      Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
        Set.Ioo (y i) (y i + if rot i then w i else h i) ⊆ Ω)
    (hdisj : ∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
      Disjoint (Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
          Set.Ioo (y i) (y i + if rot i then w i else h i))
        (Set.Ioo (x j) (x j + if rot j then h j else w j) ×ˢ
          Set.Ioo (y j) (y j + if rot j then w j else h j)))
    (F : Finset ι) (hnn : ∀ i ∈ F, 0 ≤ w i ∧ 0 ≤ h i) :
    ∑ i ∈ F, w i * h i ≤ (MeasureTheory.volume Ω).toReal := by
  classical
  let Fpos : Finset ι := F.filter fun i ↦ 0 < w i ∧ 0 < h i
  have hsum_eq : ∑ i ∈ F, w i * h i = ∑ i ∈ Fpos, w i * h i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hpos : 0 < w i ∧ 0 < h i
    · simp [hpos]
    · rcases not_and_or.mp hpos with hw | hh
      · simp [le_antisymm (not_lt.mp hw) (hnn i hi).1]
      · simp [le_antisymm (not_lt.mp hh) (hnn i hi).2]
  rw [hsum_eq]
  exact sum_mul_pos_le_volume_of_subset_measurable hΩ_fin hsub hdisj Fpos
    fun i hi ↦ (Finset.mem_filter.mp hi).2

/-- Countable measurable-region area bound on active indices `{i : ι // 0 < w i ∧ 0 < h i}`:
for any subset `Ω ⊆ ℝ²` of finite outer Lebesgue measure `MeasureTheory.volume Ω ≠ ⊤` containing
the pairwise disjoint active open rectangles, the positive-area family is unconditionally summable
with sum at most `(MeasureTheory.volume Ω).toReal`. -/
theorem tsum_mul_pos_le_volume_of_subset_measurable {ι : Type*} {w h : ι → ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} {Ω : Set (ℝ × ℝ)} (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i →
      Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
        Set.Ioo (y i) (y i + if rot i then w i else h i) ⊆ Ω)
    (hdisj : ∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
      Disjoint (Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
          Set.Ioo (y i) (y i + if rot i then w i else h i))
        (Set.Ioo (x j) (x j + if rot j then h j else w j) ×ˢ
          Set.Ioo (y j) (y j + if rot j then w j else h j))) :
    Summable (fun i : {i : ι // 0 < w i ∧ 0 < h i} ↦ w i.val * h i.val) ∧
      ∑' i : {i : ι // 0 < w i ∧ 0 < h i}, w i.val * h i.val ≤ (MeasureTheory.volume Ω).toReal := by
  classical
  have hfin : ∀ F : Finset {i : ι // 0 < w i ∧ 0 < h i},
      ∑ i ∈ F, w i.val * h i.val ≤ (MeasureTheory.volume Ω).toReal := fun F ↦ by
    have hmap : ∑ i ∈ F, w i.val * h i.val =
        ∑ j ∈ F.map (Function.Embedding.subtype fun i ↦ 0 < w i ∧ 0 < h i), w j * h j := by
      simp
    rw [hmap]
    exact sum_mul_pos_le_volume_of_subset_measurable hΩ_fin hsub hdisj _ fun j hj ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact i.property
  have hsum : Summable (fun i : {i : ι // 0 < w i ∧ 0 < h i} ↦ w i.val * h i.val) :=
    summable_of_sum_le (fun i ↦ mul_nonneg i.property.1.le i.property.2.le) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Countable measurable-region area bound: if `0 ≤ w i` and `0 ≤ h i` for all `i`, and the active
open rectangles are pairwise disjoint subsets of any subset `Ω ⊆ ℝ²` of finite outer Lebesgue
measure `MeasureTheory.volume Ω ≠ ⊤`, then `(fun i ↦ w i * h i)` is summable and
`∑' i, w i * h i ≤ (MeasureTheory.volume Ω).toReal`. -/
theorem tsum_mul_le_volume_of_subset_measurable {ι : Type*} {w h : ι → ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} {Ω : Set (ℝ × ℝ)} (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i →
      Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
        Set.Ioo (y i) (y i + if rot i then w i else h i) ⊆ Ω)
    (hdisj : ∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
      Disjoint (Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
          Set.Ioo (y i) (y i + if rot i then w i else h i))
        (Set.Ioo (x j) (x j + if rot j then h j else w j) ×ˢ
          Set.Ioo (y j) (y j + if rot j then w j else h j)))
    (hnn : ∀ i, 0 ≤ w i ∧ 0 ≤ h i) :
    Summable (fun i ↦ w i * h i) ∧ ∑' i, w i * h i ≤ (MeasureTheory.volume Ω).toReal := by
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, w i * h i ≤ (MeasureTheory.volume Ω).toReal :=
    fun F ↦ sum_mul_le_volume_of_subset_measurable hΩ_fin hsub hdisj F fun i _ ↦ hnn i
  have hsum : Summable (fun i ↦ w i * h i) :=
    summable_of_sum_le (fun i ↦ mul_nonneg (hnn i).1 (hnn i).2) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Finite measurable-region area bound for a rotatable axis-parallel rectangle packing whose
active closed rectangles all lie inside any subset `Ω ⊆ ℝ²` of finite outer Lebesgue measure
`MeasureTheory.volume Ω ≠ ⊤`. -/
theorem sum_mul_le_volume_of_isAxisParallelRotatableRectPacking {ι : Type*} {w h : ι → ℝ}
    {W H : ℝ} {x y : ι → ℝ} {rot : ι → Bool} {Ω : Set (ℝ × ℝ)}
    (hp : IsAxisParallelRotatableRectPacking w h W H x y rot)
    (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i →
      rectClosedRegion (x i) (y i)
        (if rot i then h i else w i) (if rot i then w i else h i) ⊆ Ω)
    (F : Finset ι) (hnn : ∀ i ∈ F, 0 ≤ w i ∧ 0 ≤ h i) :
    ∑ i ∈ F, w i * h i ≤ (MeasureTheory.volume Ω).toReal :=
  let ⟨_, hdisj⟩ := (isAxisParallelRotatableRectPacking_iff_Icc_disjoint_Ioo
    hp.nonneg_width hp.nonneg_height).mp hp
  sum_mul_le_volume_of_subset_measurable hΩ_fin
    (fun i hi ↦ (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self).trans (hsub i hi))
    hdisj F hnn

/-- Countable measurable-region area bound for a rotatable axis-parallel rectangle packing whose
active closed rectangles all lie inside any subset `Ω ⊆ ℝ²` of finite outer Lebesgue measure
`MeasureTheory.volume Ω ≠ ⊤`. -/
theorem tsum_mul_le_volume_of_isAxisParallelRotatableRectPacking {ι : Type*} {w h : ι → ℝ}
    {W H : ℝ} {x y : ι → ℝ} {rot : ι → Bool} {Ω : Set (ℝ × ℝ)}
    (hp : IsAxisParallelRotatableRectPacking w h W H x y rot)
    (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i →
      rectClosedRegion (x i) (y i)
        (if rot i then h i else w i) (if rot i then w i else h i) ⊆ Ω)
    (hnn : ∀ i, 0 ≤ w i ∧ 0 ≤ h i) :
    Summable (fun i ↦ w i * h i) ∧ ∑' i, w i * h i ≤ (MeasureTheory.volume Ω).toReal :=
  let ⟨_, hdisj⟩ := (isAxisParallelRotatableRectPacking_iff_Icc_disjoint_Ioo
    hp.nonneg_width hp.nonneg_height).mp hp
  tsum_mul_le_volume_of_subset_measurable hΩ_fin
    (fun i hi ↦ (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self).trans (hsub i hi))
    hdisj hnn

/-- Finite measurable-region area bound for a fixed-orientation axis-parallel rectangle packing
whose active closed rectangles all lie inside any subset `Ω ⊆ ℝ²` of finite outer Lebesgue measure
`MeasureTheory.volume Ω ≠ ⊤`. -/
theorem sum_mul_le_volume_of_isAxisParallelRectPacking {ι : Type*} {w h : ι → ℝ}
    {W H : ℝ} {x y : ι → ℝ} {Ω : Set (ℝ × ℝ)}
    (hp : IsAxisParallelRectPacking w h W H x y) (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i → rectClosedRegion (x i) (y i) (w i) (h i) ⊆ Ω)
    (F : Finset ι) (hnn : ∀ i ∈ F, 0 ≤ w i ∧ 0 ≤ h i) :
    ∑ i ∈ F, w i * h i ≤ (MeasureTheory.volume Ω).toReal :=
  sum_mul_le_volume_of_isAxisParallelRotatableRectPacking hp.of_nonrot hΩ_fin
    (fun i hi ↦ by simpa using hsub i hi) F hnn

/-- Countable measurable-region area bound for a fixed-orientation axis-parallel rectangle packing
whose active closed rectangles all lie inside any subset `Ω ⊆ ℝ²` of finite outer Lebesgue measure
`MeasureTheory.volume Ω ≠ ⊤`. -/
theorem tsum_mul_le_volume_of_isAxisParallelRectPacking {ι : Type*} {w h : ι → ℝ}
    {W H : ℝ} {x y : ι → ℝ} {Ω : Set (ℝ × ℝ)}
    (hp : IsAxisParallelRectPacking w h W H x y) (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (hsub : ∀ i, 0 < w i ∧ 0 < h i → rectClosedRegion (x i) (y i) (w i) (h i) ⊆ Ω)
    (hnn : ∀ i, 0 ≤ w i ∧ 0 ≤ h i) :
    Summable (fun i ↦ w i * h i) ∧ ∑' i, w i * h i ≤ (MeasureTheory.volume Ω).toReal :=
  tsum_mul_le_volume_of_isAxisParallelRotatableRectPacking hp.of_nonrot hΩ_fin
    (fun i hi ↦ by simpa using hsub i hi) hnn

/-- Every $L$-shaped container `lShapedContainer δ L₁ L₂` is compact in `ℝ²`. -/
theorem isCompact_lShapedContainer (δ L₁ L₂ : ℝ) : IsCompact (lShapedContainer δ L₁ L₂) :=
  ((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).union
    (isCompact_Icc.prod isCompact_Icc)

/-- Every $L$-shaped container `lShapedContainer δ L₁ L₂` is Lebesgue measurable in `ℝ²`. -/
theorem measurableSet_lShapedContainer (δ L₁ L₂ : ℝ) :
    MeasurableSet (lShapedContainer δ L₁ L₂) :=
  (isCompact_lShapedContainer δ L₁ L₂).measurableSet

/-- For `0 ≤ δ`, `L₁ ≤ 1`, and `L₂ ≤ 1`, the $L$-shaped container `lShapedContainer δ L₁ L₂`
lies inside the square `[0, 1 + δ]^2`. -/
theorem lShapedContainer_subset_square {δ L₁ L₂ : ℝ}
    (hδ : 0 ≤ δ) (hL₁ : L₁ ≤ 1) (hL₂ : L₂ ≤ 1) :
    lShapedContainer δ L₁ L₂ ⊆ Set.Icc 0 (1 + δ) ×ˢ Set.Icc 0 (1 + δ) := by
  rintro ⟨u, v⟩ hp
  rcases mem_lShapedContainer_iff.mp hp with h | h | h
  · exact ⟨⟨h.1, by linarith⟩, ⟨h.2.2.1, by linarith⟩⟩
  · exact ⟨⟨by linarith, h.2.1⟩, ⟨h.2.2.1, by linarith⟩⟩
  · exact ⟨⟨h.1, by linarith⟩, ⟨by linarith, h.2.2.2⟩⟩

/-- Exact two-dimensional Lebesgue measure of the $L$-shaped container: for `0 ≤ δ`,
`0 ≤ L₁ ≤ 1`, and `0 ≤ L₂ ≤ 1`,
`MeasureTheory.volume (lShapedContainer δ L₁ L₂) = ENNReal.ofReal (1 + δ * (L₁ + L₂))`. -/
theorem volume_lShapedContainer {δ L₁ L₂ : ℝ} (hδ : 0 ≤ δ)
    (hL₁₀ : 0 ≤ L₁) (hL₁ : L₁ ≤ 1) (hL₂₀ : 0 ≤ L₂) (hL₂ : L₂ ≤ 1) :
    MeasureTheory.volume (lShapedContainer δ L₁ L₂) = ENNReal.ofReal (1 + δ * (L₁ + L₂)) := by
  let Q : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  let S₁' : Set (ℝ × ℝ) := Set.Ioc 1 (1 + δ) ×ˢ Set.Icc 0 L₁
  let S₂' : Set (ℝ × ℝ) := Set.Icc 0 L₂ ×ˢ Set.Ioc 1 (1 + δ)
  have hdecomp : lShapedContainer δ L₁ L₂ = (Q ∪ S₁') ∪ S₂' := by
    ext ⟨u, v⟩
    simp only [mem_lShapedContainer_iff, Set.mem_union, Q, S₁', S₂', Set.mem_prod,
      Set.mem_Icc, Set.mem_Ioc, and_assoc]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · rcases eq_or_lt_of_le h.1 with rfl | hlt
        · exact Or.inl (Or.inl ⟨by norm_num, le_rfl, h.2.2.1, h.2.2.2.trans hL₁⟩)
        · exact Or.inl (Or.inr ⟨hlt, h.2.1, h.2.2⟩)
      · rcases eq_or_lt_of_le h.2.2.1 with h1 | hlt
        · exact Or.inl (Or.inl ⟨h.1, h.2.1.trans hL₂, by linarith, by linarith⟩)
        · exact Or.inr ⟨h.1, h.2.1, hlt, h.2.2.2⟩
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1.le, h.2.1, h.2.2⟩)
      · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2⟩)
  have hd₁ : Disjoint Q S₁' := by
    rw [Set.disjoint_left]; rintro ⟨u, v⟩ ⟨hu, _⟩ ⟨hu', _⟩; linarith [hu.2, hu'.1]
  have hd₂ : Disjoint (Q ∪ S₁') S₂' := by
    rw [Set.disjoint_left]; rintro ⟨u, v⟩ (⟨_, hv⟩ | ⟨hu', _⟩) ⟨hu'', hv''⟩
    · linarith [hv.2, hv''.1]
    · linarith [hu'.1, hu''.2, hL₂]
  have hm₁ : MeasurableSet S₁' := measurableSet_Ioc.prod measurableSet_Icc
  have hm₂ : MeasurableSet S₂' := measurableSet_Icc.prod measurableSet_Ioc
  have hvQ : MeasureTheory.volume Q = ENNReal.ofReal 1 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, one_mul]
  have hv₁ : MeasureTheory.volume S₁' = ENNReal.ofReal (δ * L₁) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Icc, add_sub_cancel_left, sub_zero,
      ← ENNReal.ofReal_mul hδ]
  have hv₂ : MeasureTheory.volume S₂' = ENNReal.ofReal (L₂ * δ) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Ioc, sub_zero, add_sub_cancel_left,
      ← ENNReal.ofReal_mul hL₂₀]
  rw [hdecomp, MeasureTheory.measure_union hd₂ hm₂, MeasureTheory.measure_union hd₁ hm₁,
    hvQ, hv₁, hv₂, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hδ hL₁₀),
    ← ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg hδ hL₁₀)) (mul_nonneg hL₂₀ hδ)]
  congr 1; ring

/-- Fixed-orientation three-region $L$-shaped packing: packings of `ι₀` in `[0, 1]^2`, `ι₁` in
`[0, δ] × [0, L₁]`, and `ι₂` in `[0, L₂] × [0, δ]` (`L₁, L₂ ≤ 1`) assemble into a fixed-orientation
packing of `ι₀ ⊕ ι₁ ⊕ ι₂` in `[0, 1 + δ]^2` with every active closed rectangle contained in
`lShapedContainer δ L₁ L₂`. -/
theorem exists_lShaped_packing_of_three
    {ι₀ ι₁ ι₂ : Type*} {w₀ h₀ : ι₀ → ℝ} {w₁ h₁ : ι₁ → ℝ} {w₂ h₂ : ι₂ → ℝ}
    {δ L₁ L₂ : ℝ} (hL₁ : L₁ ≤ 1) (hL₂ : L₂ ≤ 1)
    (hp₀ : HasAxisParallelRectPacking w₀ h₀ 1 1)
    (hp₁ : HasAxisParallelRectPacking w₁ h₁ δ L₁)
    (hp₂ : HasAxisParallelRectPacking w₂ h₂ L₂ δ) :
    ∃ x y : (ι₀ ⊕ ι₁ ⊕ ι₂) → ℝ,
      IsAxisParallelRectPacking
        (Sum.elim w₀ (Sum.elim w₁ w₂)) (Sum.elim h₀ (Sum.elim h₁ h₂))
        (1 + δ) (1 + δ) x y ∧
      (∀ p, 0 < Sum.elim w₀ (Sum.elim w₁ w₂) p ∧ 0 < Sum.elim h₀ (Sum.elim h₁ h₂) p →
        rectClosedRegion (x p) (y p)
          (Sum.elim w₀ (Sum.elim w₁ w₂) p) (Sum.elim h₀ (Sum.elim h₁ h₂) p) ⊆
          lShapedContainer δ L₁ L₂) := by
  have hδ : 0 ≤ δ := hp₁.nonneg_width
  have hB₀ : Set.Icc (0 : ℝ) (0 + 1) ×ˢ Set.Icc (0 : ℝ) (0 + 1) ⊆
      Set.Icc 0 (1 + δ) ×ˢ Set.Icc 0 (1 + δ) := fun ⟨_, _⟩ hp ↦
    ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  have hB₁ : Set.Icc (1 : ℝ) (1 + δ) ×ˢ Set.Icc (0 : ℝ) (0 + L₁) ⊆
      Set.Icc 0 (1 + δ) ×ˢ Set.Icc 0 (1 + δ) := fun ⟨_, _⟩ hp ↦
    ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  have hB₂ : Set.Icc (0 : ℝ) (0 + L₂) ×ˢ Set.Icc (1 : ℝ) (1 + δ) ⊆
      Set.Icc 0 (1 + δ) ×ˢ Set.Icc 0 (1 + δ) := fun ⟨_, _⟩ hp ↦
    ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  have hd₀₁ : Disjoint (Set.Ioo (0 : ℝ) (0 + 1) ×ˢ Set.Ioo (0 : ℝ) (0 + 1))
      (Set.Ioo (1 : ℝ) (1 + δ) ×ˢ Set.Ioo (0 : ℝ) (0 + L₁)) := by
    rw [Set.disjoint_left]; rintro ⟨u, v⟩ ⟨hu, _⟩ ⟨hu', _⟩; linarith [hu.2, hu'.1]
  obtain ⟨px₀, py₀, px₁, py₁, hpack₀₁, hbox₀, hbox₁⟩ :=
    hasAxisParallelRectPacking_sum_of_disjoint_boxes hB₀ hB₁ hd₀₁ hp₀ hp₁
  have hdisj₂ : ∀ q, 0 < Sum.elim w₀ w₁ q ∧ 0 < Sum.elim h₀ h₁ q →
      Disjoint
        (Set.Ioo (Sum.elim px₀ px₁ q) (Sum.elim px₀ px₁ q + Sum.elim w₀ w₁ q) ×ˢ
          Set.Ioo (Sum.elim py₀ py₁ q) (Sum.elim py₀ py₁ q + Sum.elim h₀ h₁ q))
        (Set.Ioo (0 : ℝ) (0 + L₂) ×ˢ Set.Ioo (1 : ℝ) (1 + δ)) := by
    intro q hq
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨hu, hv⟩ ⟨hu', hv'⟩
    cases q with
    | inl i =>
      simp only [Sum.elim_inl, Set.mem_Ioo] at hu hv
      obtain ⟨_, _, hc₀, _⟩ := isAxisParallelRectPackingInBox_iff.mp hbox₀
      linarith [(hc₀ i hq).2.2.2, hv.2, hv'.1]
    | inr j =>
      simp only [Sum.elim_inr, Set.mem_Ioo] at hu hv
      obtain ⟨_, _, hc₁, _⟩ := isAxisParallelRectPackingInBox_iff.mp hbox₁
      linarith [(hc₁ j hq).1, hu.1, hu'.2, hL₂]
  obtain ⟨px₂, py₂, hpack₀₁₂, hbox₂⟩ :=
    hasAxisParallelRectPacking_emptyBox_replace hpack₀₁ hB₂ hdisj₂ hp₂
  let e : (ι₀ ⊕ ι₁ ⊕ ι₂) ≃ ((ι₀ ⊕ ι₁) ⊕ ι₂) := (Equiv.sumAssoc ι₀ ι₁ ι₂).symm
  have hwe : Sum.elim (Sum.elim w₀ w₁) w₂ ∘ e = Sum.elim w₀ (Sum.elim w₁ w₂) := by
    ext p; rcases p with i | j | k <;> rfl
  have hhe : Sum.elim (Sum.elim h₀ h₁) h₂ ∘ e = Sum.elim h₀ (Sum.elim h₁ h₂) := by
    ext p; rcases p with i | j | k <;> rfl
  have hpack := hpack₀₁₂.comp_injective e.injective
  rw [hwe, hhe] at hpack
  refine ⟨Sum.elim (Sum.elim px₀ px₁) px₂ ∘ e,
    Sum.elim (Sum.elim py₀ py₁) py₂ ∘ e, hpack, fun p hp ⟨u, v⟩ huv ↦ ?_⟩
  rw [mem_rectClosedRegion_iff] at huv
  rcases p with i | j | k
  · obtain ⟨_, _, hc₀, _⟩ := isAxisParallelRectPackingInBox_iff.mp hbox₀
    obtain ⟨hx0, hx1, hy0, hy1⟩ := hc₀ i hp
    dsimp only [Function.comp_apply, e, Equiv.sumAssoc, Equiv.coe_fn_symm_mk, Sum.elim_inl] at huv
    exact mem_lShapedContainer_iff.mpr (Or.inl ⟨by linarith [huv.1], by linarith [huv.2.1],
      by linarith [huv.2.2.1], by linarith [huv.2.2.2]⟩)
  · obtain ⟨_, _, hc₁, _⟩ := isAxisParallelRectPackingInBox_iff.mp hbox₁
    obtain ⟨hx0, hx1, hy0, hy1⟩ := hc₁ j hp
    dsimp only [Function.comp_apply, e, Equiv.sumAssoc, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, Sum.elim_inr] at huv
    exact mem_lShapedContainer_iff.mpr (Or.inr (Or.inl ⟨by linarith [huv.1], by linarith [huv.2.1],
      by linarith [huv.2.2.1], by linarith [huv.2.2.2]⟩))
  · obtain ⟨_, _, hc₂, _⟩ := isAxisParallelRectPackingInBox_iff.mp hbox₂
    obtain ⟨hx0, hx1, hy0, hy1⟩ := hc₂ k hp
    dsimp only [Function.comp_apply, e, Equiv.sumAssoc, Equiv.coe_fn_symm_mk, Sum.elim_inr] at huv
    exact mem_lShapedContainer_iff.mpr (Or.inr (Or.inr ⟨by linarith [huv.1], by linarith [huv.2.1],
      by linarith [huv.2.2.1], by linarith [huv.2.2.2]⟩))

/-- Rotatable three-region $L$-shaped packing: rotatable packings of `ι₀` in `[0, 1]^2`, `ι₁` in
`[0, δ] × [0, L₁]`, and `ι₂` in `[0, L₂] × [0, δ]` (`L₁, L₂ ≤ 1`) assemble into a rotatable
packing of `ι₀ ⊕ ι₁ ⊕ ι₂` in `[0, 1 + δ]^2` with every active closed rectangle contained in
`lShapedContainer δ L₁ L₂`. -/
theorem exists_lShaped_rotatable_packing_of_three
    {ι₀ ι₁ ι₂ : Type*} {w₀ h₀ : ι₀ → ℝ} {w₁ h₁ : ι₁ → ℝ} {w₂ h₂ : ι₂ → ℝ}
    {δ L₁ L₂ : ℝ} (hL₁ : L₁ ≤ 1) (hL₂ : L₂ ≤ 1)
    (hp₀ : HasAxisParallelRotatableRectPacking w₀ h₀ 1 1)
    (hp₁ : HasAxisParallelRotatableRectPacking w₁ h₁ δ L₁)
    (hp₂ : HasAxisParallelRotatableRectPacking w₂ h₂ L₂ δ) :
    ∃ (x y : (ι₀ ⊕ ι₁ ⊕ ι₂) → ℝ) (rot : (ι₀ ⊕ ι₁ ⊕ ι₂) → Bool),
      IsAxisParallelRotatableRectPacking
        (Sum.elim w₀ (Sum.elim w₁ w₂)) (Sum.elim h₀ (Sum.elim h₁ h₂))
        (1 + δ) (1 + δ) x y rot ∧
      (∀ p, 0 < Sum.elim w₀ (Sum.elim w₁ w₂) p ∧
          0 < Sum.elim h₀ (Sum.elim h₁ h₂) p →
        rectClosedRegion (x p) (y p)
          (if rot p then Sum.elim h₀ (Sum.elim h₁ h₂) p
            else Sum.elim w₀ (Sum.elim w₁ w₂) p)
          (if rot p then Sum.elim w₀ (Sum.elim w₁ w₂) p
            else Sum.elim h₀ (Sum.elim h₁ h₂) p) ⊆
          lShapedContainer δ L₁ L₂) := by
  obtain ⟨x₀, y₀, r₀, hxy₀⟩ := hp₀
  obtain ⟨x₁, y₁, r₁, hxy₁⟩ := hp₁
  obtain ⟨x₂, y₂, r₂, hxy₂⟩ := hp₂
  let w' : (ι₀ ⊕ ι₁ ⊕ ι₂) → ℝ := Sum.elim (fun i ↦ if r₀ i then h₀ i else w₀ i)
    (Sum.elim (fun j ↦ if r₁ j then h₁ j else w₁ j) (fun k ↦ if r₂ k then h₂ k else w₂ k))
  let h' : (ι₀ ⊕ ι₁ ⊕ ι₂) → ℝ := Sum.elim (fun i ↦ if r₀ i then w₀ i else h₀ i)
    (Sum.elim (fun j ↦ if r₁ j then w₁ j else h₁ j) (fun k ↦ if r₂ k then w₂ k else h₂ k))
  obtain ⟨x, y, hpack, hsub⟩ := exists_lShaped_packing_of_three hL₁ hL₂
    ⟨x₀, y₀, isAxisParallelRotatableRectPacking_iff.mp hxy₀⟩
    ⟨x₁, y₁, isAxisParallelRotatableRectPacking_iff.mp hxy₁⟩
    ⟨x₂, y₂, isAxisParallelRotatableRectPacking_iff.mp hxy₂⟩
  let rot : (ι₀ ⊕ ι₁ ⊕ ι₂) → Bool := Sum.elim r₀ (Sum.elim r₁ r₂)
  have hwe : (fun p ↦ if rot p then Sum.elim h₀ (Sum.elim h₁ h₂) p
      else Sum.elim w₀ (Sum.elim w₁ w₂) p) = w' := by ext p; rcases p with i | j | k <;> rfl
  have hh_eq : (fun p ↦ if rot p then Sum.elim w₀ (Sum.elim w₁ w₂) p
      else Sum.elim h₀ (Sum.elim h₁ h₂) p) = h' := by ext p; rcases p with i | j | k <;> rfl
  refine ⟨x, y, rot, ?_, fun p hp ↦ ?_⟩
  · rw [isAxisParallelRotatableRectPacking_iff, hwe, hh_eq]; exact hpack
  · have hpos' : 0 < w' p ∧ 0 < h' p := by
      rcases p with i | j | k
      · simp only [Sum.elim_inl] at hp; cases hr : r₀ i <;> simp [w', h', hr, hp.1, hp.2]
      · simp only [Sum.elim_inr, Sum.elim_inl] at hp
        cases hr : r₁ j <;> simp [w', h', hr, hp.1, hp.2]
      · simp only [Sum.elim_inr] at hp; cases hr : r₂ k <;> simp [w', h', hr, hp.1, hp.2]
    rw [congrFun hwe p, congrFun hh_eq p]; exact hsub p hpos'

/-- Area bound for the three-region $L$-shaped packing: any nonnegative families packing into
`[0, 1]^2`, `[0, δ] × [0, L₁]`, and `[0, L₂] × [0, δ]` (`L₁, L₂ ≤ 1`) have summable combined
areas with total area at most `1 + δ * (L₁ + L₂)`. -/
theorem tsum_mul_le_of_lShaped_rotatable_packing
    {ι₀ ι₁ ι₂ : Type*} {w₀ h₀ : ι₀ → ℝ} {w₁ h₁ : ι₁ → ℝ} {w₂ h₂ : ι₂ → ℝ}
    {δ L₁ L₂ : ℝ} (hL₁ : L₁ ≤ 1) (hL₂ : L₂ ≤ 1)
    (hnn₀ : ∀ i, 0 ≤ w₀ i ∧ 0 ≤ h₀ i) (hnn₁ : ∀ j, 0 ≤ w₁ j ∧ 0 ≤ h₁ j)
    (hnn₂ : ∀ k, 0 ≤ w₂ k ∧ 0 ≤ h₂ k)
    (hp₀ : HasAxisParallelRotatableRectPacking w₀ h₀ 1 1)
    (hp₁ : HasAxisParallelRotatableRectPacking w₁ h₁ δ L₁)
    (hp₂ : HasAxisParallelRotatableRectPacking w₂ h₂ L₂ δ) :
    Summable (fun p : ι₀ ⊕ ι₁ ⊕ ι₂ ↦
        Sum.elim w₀ (Sum.elim w₁ w₂) p * Sum.elim h₀ (Sum.elim h₁ h₂) p) ∧
      ∑' p : ι₀ ⊕ ι₁ ⊕ ι₂,
        Sum.elim w₀ (Sum.elim w₁ w₂) p * Sum.elim h₀ (Sum.elim h₁ h₂) p ≤
          1 + δ * (L₁ + L₂) := by
  have hδ : 0 ≤ δ := hp₁.nonneg_width
  have hL₁₀ : 0 ≤ L₁ := hp₁.nonneg_height
  have hL₂₀ : 0 ≤ L₂ := hp₂.nonneg_width
  obtain ⟨x, y, rot, hpack, hsub⟩ :=
    exists_lShaped_rotatable_packing_of_three hL₁ hL₂ hp₀ hp₁ hp₂
  have hfin : MeasureTheory.volume (lShapedContainer δ L₁ L₂) ≠ ⊤ :=
    (isCompact_lShapedContainer δ L₁ L₂).measure_lt_top.ne
  have htsum := tsum_mul_le_volume_of_isAxisParallelRotatableRectPacking hpack hfin hsub fun p ↦ by
    rcases p with i | j | k
    · exact hnn₀ i
    · exact hnn₁ j
    · exact hnn₂ k
  rw [volume_lShapedContainer hδ hL₁₀ hL₁ hL₂₀ hL₂,
    ENNReal.toReal_ofReal (add_nonneg zero_le_one (mul_nonneg hδ (add_nonneg hL₁₀ hL₂₀)))] at htsum
  exact htsum

end MeasurableAndLShape

/-! ### Concrete grid and L-shaped packing witnesses -/

section Witnesses

/-- Concrete uniform grid packing witness: six `(1 / 2) × (1 / 3)` rectangles admit a
fixed-orientation packing inside `[0, 1]^2` via a `2 × 3` uniform grid. -/
private theorem hasAxisParallelRectPacking_two_by_three_grid_witness :
    HasAxisParallelRectPacking (fun _ : Fin 6 ↦ (1 / 2 : ℝ))
      (fun _ : Fin 6 ↦ (1 / 3 : ℝ)) 1 1 := by
  simpa using hasAxisParallelRectPacking_of_card_le_grid (ι := Fin 6) (M := 2) (N := 3)
    (w₀ := 1 / 2) (h₀ := 1 / 3) (by norm_num) (by norm_num) (by decide)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

/-- Concrete $L$-shaped packing witness for `0 < δ`: eight rectangles (two `1 × (1 / 2)`, three
`δ × (1 / 4)`, and three `(1 / 4) × δ`) pack inside `[0, 1 + δ]^2` with all closed rectangles
contained in `lShapedContainer δ (3 / 4) (3 / 4)`, achieving exact area `1 + (3 / 2) * δ`
strictly smaller than `(1 + δ)^2`, and forbidding any additional positive-area rectangle inside
`lShapedContainer δ (3 / 4) (3 / 4)`. -/
private theorem exists_lShaped_packing_witness {δ : ℝ} (hδ : 0 < δ) :
    ∀ (w h : Fin 2 ⊕ Fin 3 ⊕ Fin 3 → ℝ),
      w = Sum.elim (fun _ : Fin 2 ↦ (1 : ℝ))
        (Sum.elim (fun _ : Fin 3 ↦ δ) (fun _ : Fin 3 ↦ (1 / 4 : ℝ))) →
      h = Sum.elim (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (Sum.elim (fun _ : Fin 3 ↦ (1 / 4 : ℝ)) (fun _ : Fin 3 ↦ δ)) →
      (∃ x y,
        IsAxisParallelRectPacking w h (1 + δ) (1 + δ) x y ∧
        (∀ p, rectClosedRegion (x p) (y p) (w p) (h p) ⊆
          lShapedContainer δ (3 / 4) (3 / 4))) ∧
      (∑ p, w p * h p = 1 + 3 / 2 * δ) ∧
      ((MeasureTheory.volume (lShapedContainer δ (3 / 4) (3 / 4))).toReal = 1 + 3 / 2 * δ) ∧
      (1 + 3 / 2 * δ < (1 + δ) ^ 2) ∧
      (∀ wExtra hExtra : ℝ, 0 < wExtra → 0 < hExtra →
        ¬ ∃ (x' y' : Option (Fin 2 ⊕ Fin 3 ⊕ Fin 3) → ℝ)
            (rot' : Option (Fin 2 ⊕ Fin 3 ⊕ Fin 3) → Bool),
          IsAxisParallelRotatableRectPacking
            (fun q ↦ q.elim wExtra w) (fun q ↦ q.elim hExtra h) (1 + δ) (1 + δ) x' y' rot' ∧
          (∀ q, rectClosedRegion (x' q) (y' q)
              (if rot' q then q.elim hExtra h else q.elim wExtra w)
              (if rot' q then q.elim wExtra w else q.elim hExtra h) ⊆
            lShapedContainer δ (3 / 4) (3 / 4))) := by
  rintro w h rfl rfl
  let w₀ : Fin 2 → ℝ := fun _ ↦ 1; let h₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let w₁ : Fin 3 → ℝ := fun _ ↦ δ; let h₁ : Fin 3 → ℝ := fun _ ↦ 1 / 4
  let w₂ : Fin 3 → ℝ := fun _ ↦ 1 / 4; let h₂ : Fin 3 → ℝ := fun _ ↦ δ
  have hp₀ : HasAxisParallelRectPacking w₀ h₀ 1 1 :=
    ⟨_, _, (isAxisParallelRectPacking_shelf_fin (w := h₀) (h := w₀) (W₀ := 1) (H₀ := 1)
      zero_le_one (fun _ ↦ le_rfl) (by norm_num [h₀, Fin.sum_univ_two])).swap_axes⟩
  have hp₁ : HasAxisParallelRectPacking w₁ h₁ δ (3 / 4) :=
    ⟨_, _, (isAxisParallelRectPacking_shelf_fin (w := h₁) (h := w₁) (W₀ := 3 / 4) (H₀ := δ)
      hδ.le (fun _ ↦ le_rfl) (by norm_num [h₁, Fin.sum_univ_three])).swap_axes⟩
  have hp₂ : HasAxisParallelRectPacking w₂ h₂ (3 / 4) δ :=
    ⟨_, _, isAxisParallelRectPacking_shelf_fin hδ.le (fun _ ↦ le_rfl)
      (by norm_num [w₂, Fin.sum_univ_three])⟩
  have harea : ∑ p : Fin 2 ⊕ Fin 3 ⊕ Fin 3,
      Sum.elim w₀ (Sum.elim w₁ w₂) p * Sum.elim h₀ (Sum.elim h₁ h₂) p = 1 + 3 / 2 * δ := by
    simp [w₀, h₀, w₁, h₁, w₂, h₂, Fintype.sum_sum_type]; ring
  have hvol : (MeasureTheory.volume (lShapedContainer δ (3 / 4) (3 / 4))).toReal =
      1 + 3 / 2 * δ := by
    rw [volume_lShapedContainer hδ.le (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by linarith)]; ring
  refine ⟨?_, harea, hvol, by nlinarith, ?_⟩
  · obtain ⟨x, y, hpack, hsub⟩ := exists_lShaped_packing_of_three
      (by norm_num : (3 / 4 : ℝ) ≤ 1) (by norm_num : (3 / 4 : ℝ) ≤ 1) hp₀ hp₁ hp₂
    refine ⟨x, y, hpack, fun p ↦ hsub p ?_⟩
    rcases p with i | j | k <;> simp [w₀, h₀, w₁, h₁, w₂, h₂, hδ]
  · rintro wExtra hExtra hwE hhE ⟨x', y', rot', hpack', hsub'⟩
    have hnn' : ∀ q : Option (Fin 2 ⊕ Fin 3 ⊕ Fin 3),
        0 ≤ q.elim wExtra (Sum.elim w₀ (Sum.elim w₁ w₂)) ∧
        0 ≤ q.elim hExtra (Sum.elim h₀ (Sum.elim h₁ h₂)) := fun q ↦ by
      rcases q with _ | p
      · exact ⟨hwE.le, hhE.le⟩
      · rcases p with i | j | k <;> simp [w₀, h₀, w₁, h₁, w₂, h₂, hδ.le]
    have hle := sum_mul_le_volume_of_isAxisParallelRotatableRectPacking hpack'
      (isCompact_lShapedContainer δ (3 / 4) (3 / 4)).measure_lt_top.ne
      (fun q _ ↦ hsub' q) Finset.univ fun q _ ↦ hnn' q
    rw [Fintype.sum_option, hvol] at hle
    simp only [Option.elim_none, Option.elim_some] at hle
    rw [harea] at hle
    linarith [mul_pos hwE hhE]

end Witnesses

end PaperLib.EuclideanGeometry
