module

public import PaperLib.Geometry.Convex.Heilbronn.Defs
public import PaperLib.Geometry.Convex.Heilbronn.Equipartition
public import PaperLib.Geometry.Convex.Heilbronn.LatticeHull

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pigeonhole Subdivision, Grid Lower Bounds, and Conditional Heilbronn Bounds

Parallel-slab pigeonhole subdivision reductions, $\alpha \times (k - 1)$ axis-aligned grid lower
bounds, collinearity sharpness, canonical open conjectures, and conditional $O(1 / n)$ upper bounds
for Heilbronn's $k$-gon problem on `EuclideanSpace ℝ (Fin 2)` in Lean with standard Lean axioms:

* **Pigeonhole subdivision reductions**: `EuclideanGeometry.heilbronnRect_le_inv_floor_mul` and
  `EuclideanGeometry.heilbronnConvex_le_inv_floor_mul` establish
  $\Delta'_k(n) \le \lfloor (n - 1) / (n' - 1) \rfloor^{-1} \Delta'_k(n')$ and
  $\Delta''_k(n) \le \lfloor (n - 1) / (n' - 1) \rfloor^{-1} \Delta''_k(n')$ for
  $3 \le k \le n' \le n$ via vertical strip decomposition and parallel convex-slab equipartition.
* **Axis-aligned $\alpha \times h$ grid bounds**: `EuclideanGeometry.heilbronnGrid` constructs the
  $\alpha \times h$ grid in $[0, d] \times [0, d^{-1}]$, proving the lower bound
  $\frac{1}{2(\alpha - 1)} \le \Delta_k(\alpha(k - 1)) \le \Delta'_k(\alpha(k - 1))
  \le \Delta''_k(\alpha(k - 1))$ for $2 \le \alpha \le k - 1$ alongside the sharpness obstruction
  `EuclideanGeometry.heilbronnGrid_minHullArea_eq_zero_of_le` for $\alpha \ge k$.
* **Open conjectures and conditional $O(1 / n)$ bounds**: canonical `Prop` formulations
  `EuclideanGeometry.HeilbronnNinePointConjecture` and
  `EuclideanGeometry.HeilbronnGridOptimalityConjecture` together with conditional $O(1 / n)$ upper
  bounds on $\Delta'_4(n)$, $\Delta_4(n)$, $\Delta'_k(n)$, and $\Delta_k(n)$.

## Main declarations

* `EuclideanGeometry.heilbronnRect_le_inv_floor_mul`,
  `EuclideanGeometry.heilbronnConvex_le_inv_floor_mul`.
* `EuclideanGeometry.heilbronnGrid`, `EuclideanGeometry.heilbronnGrid_def`,
  `EuclideanGeometry.mem_heilbronnGrid_iff`, `EuclideanGeometry.heilbronnGrid_card`,
  `EuclideanGeometry.heilbronnGrid_subset_unitRectangle`,
  `EuclideanGeometry.one_div_two_mul_sub_one_le_minHullArea_heilbronnGrid`,
  `EuclideanGeometry.one_div_two_mul_sub_one_le_heilbronnSquare`,
  `EuclideanGeometry.one_div_two_mul_sub_one_le_heilbronnRect`,
  `EuclideanGeometry.one_div_two_mul_sub_one_le_heilbronnConvex`,
  `EuclideanGeometry.heilbronnGrid_minHullArea_eq_zero_of_le`.
* `EuclideanGeometry.HeilbronnNinePointConjecture`,
  `EuclideanGeometry.heilbronnNinePointConjecture_def`,
  `EuclideanGeometry.heilbronnNinePointConjecture_iff`,
  `EuclideanGeometry.heilbronnNinePointConjecture_iff_le`.
* `EuclideanGeometry.HeilbronnGridOptimalityConjecture`,
  `EuclideanGeometry.heilbronnGridOptimalityConjecture_def`,
  `EuclideanGeometry.heilbronnGridOptimalityConjecture_iff`,
  `EuclideanGeometry.heilbronnGridOptimalityConjecture_iff_le`,
  `EuclideanGeometry.HeilbronnGridOptimalityConjecture.ninePoint`.
* `EuclideanGeometry.HeilbronnNinePointConjecture.heilbronnRect_le`,
  `EuclideanGeometry.HeilbronnNinePointConjecture.heilbronnSquare_le`,
  `EuclideanGeometry.heilbronnRect_le_of_gridOptimality`,
  `EuclideanGeometry.HeilbronnGridOptimalityConjecture.heilbronnRect_le_half_k_div`,
  `EuclideanGeometry.HeilbronnGridOptimalityConjecture.heilbronnSquare_le_half_k_div`.

## References

* Rishikesh Gajjala, Jayanth Ravi, *Improved upper bounds for the Heilbronn's Problem for
  $k$-gons*, arXiv:2405.12945 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open AlgebraicGeometry MeasureTheory Metric Set

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def planarLin (a b c d : ℝ) : E2 →ₗ[ℝ] E2 where
  toFun p := planarPoint (a * p 0 + b * p 1) (c * p 0 + d * p 1)
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring

private lemma planarLin_apply (a b c d : ℝ) (p : E2) :
    planarLin a b c d p = planarPoint (a * p 0 + b * p 1) (c * p 0 + d * p 1) :=
  rfl

private lemma det_planarLin (a b c d : ℝ) :
    LinearMap.det (planarLin a b c d) = a * d - b * c := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planarLin_apply, EuclideanSpace.basisFun_toBasis]

/-! ### Pigeonhole subdivision inequalities -/

section Subdivision

private lemma floor_sub_one_div_spec {n' n : ℕ} (hn' : 3 ≤ n') (hn'n : n' ≤ n) :
    let m : ℕ := Int.toNat (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)))
    1 ≤ m ∧
      (m : ℝ) = (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ) ∧
      m * (n' - 1) < n := by
  have hn'1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by
    have h : (3 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    linarith
  have hdiv_ge : (1 : ℝ) ≤ ((n : ℝ) - 1) / ((n' : ℝ) - 1) := by
    rw [one_le_div hn'1_pos]
    have h : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'n
    linarith
  have hfl_ge : (1 : ℤ) ≤ Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) :=
    Int.le_floor.mpr (by exact_mod_cast hdiv_ge)
  let m : ℕ := Int.toNat (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)))
  have hm_ge : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ) := by
    have hnn : 0 ≤ Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) := by omega
    dsimp [m]; exact_mod_cast Int.toNat_of_nonneg hnn
  have hmul_r : (m : ℝ) * ((n' : ℝ) - 1) ≤ (n : ℝ) - 1 := by
    rw [hm_cast]
    exact (le_div_iff₀ hn'1_pos).mp (Int.floor_le _)
  have hmul_int : (m : ℤ) * ((n' : ℤ) - 1) ≤ (n : ℤ) - 1 := by exact_mod_cast hmul_r
  have hm_lt : m * (n' - 1) < n := by
    zify [show 1 ≤ n' by omega, show 1 ≤ n by omega]; omega
  exact ⟨hm_ge, hm_cast, hm_lt⟩

private lemma exists_piece_card_ge {m n' n : ℕ} (hn' : 1 ≤ n') (hm_lt : m * (n' - 1) < n)
    {Q : Finset E2} (hQcard : Q.card = n) {C : Set E2} (hQC : (Q : Set E2) ⊆ C)
    (S : Fin m → Set E2) (hcov : ⋃ j : Fin m, S j = C) :
    ∃ j : Fin m, ∃ Q' ⊆ Q, Q'.card = n' ∧ (Q' : Set E2) ⊆ S j := by
  classical
  have hex : ∃ j : Fin m, n' ≤ (Q.filter (fun p ↦ p ∈ S j)).card := by
    by_contra hno
    push Not at hno
    have hle : ∀ j : Fin m, (Q.filter (fun p ↦ p ∈ S j)).card ≤ n' - 1 := fun j ↦ by
      have := hno j; omega
    have hQsub : Q ⊆ Finset.univ.biUnion (fun j : Fin m ↦ Q.filter (fun p ↦ p ∈ S j)) := by
      intro p hp
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ hQC (Finset.mem_coe.mpr hp))
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hp, hj⟩⟩
    have hcard_le : n ≤ m * (n' - 1) := calc
      n = Q.card := hQcard.symm
      _ ≤ (Finset.univ.biUnion (fun j : Fin m ↦ Q.filter (fun p ↦ p ∈ S j))).card :=
        Finset.card_le_card hQsub
      _ ≤ ∑ j : Fin m, (Q.filter (fun p ↦ p ∈ S j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m, (n' - 1) := Finset.sum_le_sum fun j _ ↦ hle j
      _ = m * (n' - 1) := by simp [Finset.sum_const, Fintype.card_fin]
    omega
  obtain ⟨j, hj_card⟩ := hex
  obtain ⟨Q', hQ'sub, hQ'card⟩ := Finset.exists_subset_card_eq hj_card
  exact ⟨j, Q', hQ'sub.trans (Finset.filter_subset _ Q), hQ'card, fun p hp ↦
    (Finset.mem_filter.mp (hQ'sub (Finset.mem_coe.mp hp))).2⟩

private lemma heilbronnArea_le_of_partition {k n' n m : ℕ} (hk : 3 ≤ k) (hkn' : k ≤ n')
    (hm_lt : m * (n' - 1) < n) {C : Set E2} (S : Fin m → Set E2)
    (hcov : ⋃ j : Fin m, S j = C) (hS_conv : ∀ j, Convex ℝ (S j))
    (hS_fin : ∀ j, MeasureTheory.volume (S j) ≠ ⊤)
    {B : ℝ} (hB_nn : 0 ≤ B) (hS_bound : ∀ j, heilbronnArea (S j) k n' ≤ B) :
    heilbronnArea C k n ≤ B := by
  rw [heilbronnArea_def]
  refine Real.sSup_le ?_ hB_nn
  rintro _ ⟨Q, rfl, hQC, rfl⟩
  obtain ⟨j, Q', hQ'Q, hQ'card, hQ'S⟩ :=
    exists_piece_card_ge (by omega : 1 ≤ n') hm_lt rfl hQC S hcov
  calc
    minHullArea k Q ≤ minHullArea k Q' :=
      minHullArea_mono (by omega) (hQ'card ▸ hkn') hQ'Q
    _ ≤ heilbronnArea (S j) k Q'.card :=
      minHullArea_le_heilbronnArea (hS_conv j) (hS_fin j) hQ'S
    _ = heilbronnArea (S j) k n' := by rw [hQ'card]
    _ ≤ B := hS_bound j

private lemma verticalStrip_iUnion_eq {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd : 0 < d) :
    (⋃ j : Fin m,
      {p : E2 | p 0 ∈ Set.Icc ((j : ℝ) * d / m) (((j + 1 : ℕ) : ℝ) * d / m) ∧
        p 1 ∈ Set.Icc 0 d⁻¹}) =
      unitRectangle d := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  ext p
  simp only [mem_iUnion, Set.mem_ofPred_eq, mem_unitRectangle_iff, mem_Icc]
  constructor
  · rintro ⟨j, ⟨hlo, hhi⟩, hp1⟩
    refine ⟨⟨le_trans (by positivity) hlo, hhi.trans ?_⟩, hp1⟩
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt
    calc
      ((j + 1 : ℕ) : ℝ) * d / m ≤ (m : ℝ) * d / m := by gcongr
      _ = d := by field_simp [hm_pos.ne']
  · rintro ⟨⟨hp0_lo, hp0_hi⟩, hp1⟩
    rcases eq_or_lt_of_le hp0_hi with hp_eq | hp_lt
    · refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ⟨?_, ?_⟩, hp1⟩
      · have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        rw [hp_eq]
        calc
          ((m - 1 : ℕ) : ℝ) * d / m ≤ (m : ℝ) * d / m :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hd.le) hm_pos.le
          _ = d := by field_simp [hm_pos.ne']
      · have hsucc : (m - 1 + 1 : ℕ) = m := Nat.sub_add_cancel hm
        rw [hsucc, hp_eq]
        field_simp [hm_pos.ne']
        exact le_rfl
    · let δ : ℝ := d / m
      have hδ : 0 < δ := div_pos hd hm_pos
      have hdiv_nn : 0 ≤ p 0 / δ := div_nonneg hp0_lo hδ.le
      have hdiv_lt : p 0 / δ < (m : ℝ) := by
        rw [div_lt_iff₀ hδ]
        calc
          p 0 < d := hp_lt
          _ = (m : ℝ) * δ := by dsimp [δ]; field_simp [hm_pos.ne']
      have hk_lt : Nat.floor (p 0 / δ) < m := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
      refine ⟨⟨Nat.floor (p 0 / δ), hk_lt⟩, ⟨?_, ?_⟩, hp1⟩
      · calc
          ((Nat.floor (p 0 / δ) : ℕ) : ℝ) * d / m
              = ((Nat.floor (p 0 / δ) : ℕ) : ℝ) * δ := by dsimp [δ]; ring
          _ ≤ (p 0 / δ) * δ := mul_le_mul_of_nonneg_right (Nat.floor_le hdiv_nn) hδ.le
          _ = p 0 := div_mul_cancel₀ _ hδ.ne'
      · have hlt_succ : p 0 / δ < ((Nat.floor (p 0 / δ) + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one (p 0 / δ)
        calc
          p 0 = (p 0 / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ ((Nat.floor (p 0 / δ) + 1 : ℕ) : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hlt_succ.le hδ.le
          _ = ((Nat.floor (p 0 / δ) + 1 : ℕ) : ℝ) * d / m := by dsimp [δ]; ring

/-- Pigeonhole subdivision inequality on unit-area rectangles: for all integers
$3 \le k \le n' \le n$,
$$\Delta'_k(n) \le \left\lfloor \frac{n - 1}{n' - 1} \right\rfloor^{-1} \Delta'_k(n').$$ -/
theorem heilbronnRect_le_inv_floor_mul {k n' n : ℕ} (hk : 3 ≤ k) (hkn' : k ≤ n')
    (hn'n : n' ≤ n) :
    heilbronnRect k n ≤
      (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ)⁻¹ * heilbronnRect k n' := by
  obtain ⟨hm_ge, hm_cast, hm_lt⟩ := floor_sub_one_div_spec (by omega : 3 ≤ n') hn'n
  set m : ℕ := Int.toNat (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)))
  rw [← hm_cast]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge
  rw [heilbronnRect_def]
  refine Real.sSup_le ?_ (mul_nonneg (inv_nonneg.mpr hm_pos.le) (heilbronnRect_nonneg k n'))
  rintro _ ⟨d, hd0, _, rfl⟩
  let S : Fin m → Set E2 := fun j ↦
    {p : E2 | p 0 ∈ Set.Icc ((j : ℝ) * d / m) (((j + 1 : ℕ) : ℝ) * d / m) ∧
      p 1 ∈ Set.Icc 0 d⁻¹}
  refine heilbronnArea_le_of_partition hk hkn' hm_lt S (verticalStrip_iUnion_eq hm_ge hd0)
    (fun j p hp q hq u v hu hv huv ↦
      ⟨convex_Icc _ _ hp.1 hq.1 hu hv huv, convex_Icc _ _ hp.2 hq.2 hu hv huv⟩)
    (fun j ↦ by
      dsimp [S]; rw [volume_box]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (mul_nonneg (inv_nonneg.mpr hm_pos.le) (heilbronnRect_nonneg k n')) fun j ↦ ?_
  have ha₁ : (j : ℝ) * d / m < ((j + 1 : ℕ) : ℝ) * d / m := by
    have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hd0) hm_pos
  have hbox := heilbronnArea_box_le_mul_heilbronnRect ha₁ (inv_pos.mpr hd0) k n'
  have harea_eq :
      (((j + 1 : ℕ) : ℝ) * d / m - (j : ℝ) * d / m) * (d⁻¹ - 0) = (m : ℝ)⁻¹ := by
    push_cast; field_simp [hd0.ne', hm_pos.ne']; ring
  rwa [harea_eq] at hbox

/-- Pigeonhole subdivision inequality on general unit-area planar convex sets: for all integers
$3 \le k \le n' \le n$,
$$\Delta''_k(n) \le \left\lfloor \frac{n - 1}{n' - 1} \right\rfloor^{-1} \Delta''_k(n').$$ -/
theorem heilbronnConvex_le_inv_floor_mul {k n' n : ℕ} (hk : 3 ≤ k) (hkn' : k ≤ n')
    (hn'n : n' ≤ n) :
    heilbronnConvex k n ≤
      (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ)⁻¹ * heilbronnConvex k n' := by
  obtain ⟨hm_ge, hm_cast, hm_lt⟩ := floor_sub_one_div_spec (by omega : 3 ≤ n') hn'n
  set m : ℕ := Int.toNat (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)))
  rw [← hm_cast]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge
  rw [heilbronnConvex_def]
  refine Real.sSup_le ?_ (mul_nonneg (inv_nonneg.mpr hm_pos.le) (heilbronnConvex_nonneg k n'))
  rintro _ ⟨C, hC_conv, hC_vol, rfl⟩
  have hC_bdd : Bornology.IsBounded C :=
    Convex.isBounded_of_volumeReal_pos hC_conv (by linarith)
  obtain ⟨S, hS_conv, _, hS_vol, hcov⟩ :=
    exists_convex_slab_partition hm_ge hC_bdd hC_conv hC_vol
  have hS_pos : ∀ j, 0 < MeasureTheory.volume.real (S j) := fun j ↦ by
    rw [hS_vol j]; exact inv_pos.mpr hm_pos
  have hS_fin : ∀ j, MeasureTheory.volume (S j) ≠ ⊤ := fun j h ↦ by
    have hp := hS_pos j
    simp [measureReal_def, h] at hp
  refine heilbronnArea_le_of_partition hk hkn' hm_lt S hcov hS_conv hS_fin
    (mul_nonneg (inv_nonneg.mpr hm_pos.le) (heilbronnConvex_nonneg k n')) fun j ↦ ?_
  have hconv := heilbronnArea_le_mul_heilbronnConvex (hS_conv j) (hS_pos j) (hS_fin j) k n'
  rwa [hS_vol j] at hconv

end Subdivision

/-! ### $\alpha \times h$ rectangular grid lower bounds and sharpness -/

section GridLowerBounds

/-- The $\alpha \times h$ axis-aligned point grid in $[0, d] \times [0, d^{-1}]$. -/
noncomputable def heilbronnGrid (α h : ℕ) (d : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((Finset.range α) ×ˢ (Finset.range h)).image
    (fun p : ℕ × ℕ ↦ planarPoint ((p.1 : ℝ) / ((α - 1 : ℕ) : ℝ) * d)
      ((p.2 : ℝ) / ((h - 1 : ℕ) : ℝ) * d⁻¹))

/-- Definitional unfolding of `EuclideanGeometry.heilbronnGrid`. -/
theorem heilbronnGrid_def (α h : ℕ) (d : ℝ) :
    heilbronnGrid α h d =
      ((Finset.range α) ×ˢ (Finset.range h)).image
        (fun p : ℕ × ℕ ↦ planarPoint ((p.1 : ℝ) / ((α - 1 : ℕ) : ℝ) * d)
          ((p.2 : ℝ) / ((h - 1 : ℕ) : ℝ) * d⁻¹)) := by
  rfl

/-- Membership characterization for `EuclideanGeometry.heilbronnGrid`. -/
@[simp, grind =]
theorem mem_heilbronnGrid_iff {α h : ℕ} {d : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ heilbronnGrid α h d ↔
      ∃ i < α, ∃ j < h,
        q = planarPoint ((i : ℝ) / ((α - 1 : ℕ) : ℝ) * d)
          ((j : ℝ) / ((h - 1 : ℕ) : ℝ) * d⁻¹) := by
  rw [heilbronnGrid_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hij
    exact ⟨i, hij.1, j, hij.2, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, rfl⟩

private lemma grid_coord_injOn {α : ℕ} (hα : 1 ≤ α) {s : ℝ} (hs : s ≠ 0)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < α) (hi₂ : i₂ < α)
    (heq : (i₁ : ℝ) / ((α - 1 : ℕ) : ℝ) * s = (i₂ : ℝ) / ((α - 1 : ℕ) : ℝ) * s) :
    i₁ = i₂ := by
  rcases eq_or_lt_of_le hα with rfl | hα2
  · omega
  · have hden : ((α - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : α - 1 ≠ 0)
    exact Nat.cast_injective ((div_left_inj₀ hden).mp (mul_right_cancel₀ hs heq))

/-- For $1 \le \alpha$, $1 \le h$, and $d > 0$, the grid `heilbronnGrid α h d` has exact
cardinality $\alpha h$. -/
theorem heilbronnGrid_card {α h : ℕ} (hα : 1 ≤ α) (hh : 1 ≤ h) {d : ℝ} (hd : 0 < d) :
    (heilbronnGrid α h d).card = α * h := by
  rw [heilbronnGrid_def]
  have hinj : Set.InjOn
      (fun p : ℕ × ℕ ↦ planarPoint ((p.1 : ℝ) / ((α - 1 : ℕ) : ℝ) * d)
        ((p.2 : ℝ) / ((h - 1 : ℕ) : ℝ) * d⁻¹))
      (((Finset.range α) ×ˢ (Finset.range h) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
    rw [Finset.coe_product] at hp₁ hp₂
    simp only [Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp₁ hp₂
    rw [planarPoint_inj] at heq
    exact Prod.ext (grid_coord_injOn hα hd.ne' hp₁.1 hp₂.1 heq.1)
      (grid_coord_injOn hh (inv_ne_zero hd.ne') hp₁.2 hp₂.2 heq.2)
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range]

/-- For $2 \le \alpha$, $2 \le h$, and $d > 0$, `heilbronnGrid α h d` is contained in the
unit-area rectangle `unitRectangle d`. -/
theorem heilbronnGrid_subset_unitRectangle {α h : ℕ} (hα : 2 ≤ α) (hh : 2 ≤ h)
    {d : ℝ} (hd : 0 < d) :
    (heilbronnGrid α h d : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitRectangle d := by
  intro q hq
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_heilbronnGrid_iff.mp (Finset.mem_coe.mp hq)
  rw [mem_unitRectangle_iff, planarPoint_apply_zero, planarPoint_apply_one]
  have hα_pos : (0 : ℝ) < ((α - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < α - 1)
  have hh_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hi_le : (i : ℝ) ≤ ((α - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ α - 1)
  have hj_le : (j : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ h - 1)
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((div_le_one hα_pos).mpr hi_le) hd.le
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((div_le_one hh_pos).mpr hj_le) (inv_nonneg.mpr hd.le)

private lemma grid_noncollinear_of_card_eq {α h k : ℕ} (hα : α ≤ k - 1) (hh : h = k - 1)
    (hk : 3 ≤ k) {S : Finset (Fin 2 → ℤ)} (hScard : S.card = k)
    (hSsub : ∀ z ∈ S, ∃ i < α, ∃ j < h, z = ![(i : ℤ), (j : ℤ)]) :
    ¬ Collinear ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ))) := by
  intro hcol
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨dir, hdir⟩ :=
    (collinear_iff_of_mem (Set.mem_image_of_mem (intToEuclidean 2) hz₀)).mp hcol
  by_cases hdir0 : dir 0 = 0
  · have hinj : Set.InjOn (fun z : Fin 2 → ℤ ↦ z 1) S := by
      intro z₁ hz₁ z₂ hz₂ h1
      obtain ⟨t₁, ht₁⟩ := hdir (intToEuclidean 2 z₁) (Set.mem_image_of_mem (intToEuclidean 2) hz₁)
      obtain ⟨t₂, ht₂⟩ := hdir (intToEuclidean 2 z₂) (Set.mem_image_of_mem (intToEuclidean 2) hz₂)
      have hz1_0 : (z₁ 0 : ℝ) = (z₀ 0 : ℝ) := by
        have h0 := congrArg (fun x : E2 ↦ x 0) ht₁
        simp only [intToEuclidean_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, hdir0, mul_zero, zero_add] at h0
        exact h0
      have hz2_0 : (z₂ 0 : ℝ) = (z₀ 0 : ℝ) := by
        have h0 := congrArg (fun x : E2 ↦ x 0) ht₂
        simp only [intToEuclidean_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, hdir0, mul_zero, zero_add] at h0
        exact h0
      ext r; fin_cases r
      · exact Int.cast_injective (hz1_0.trans hz2_0.symm)
      · exact h1
    have himg :
        S.image (fun z : Fin 2 → ℤ ↦ z 1) ⊆ (Finset.range h).image (Nat.cast : ℕ → ℤ) := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨_, _, j, hj, rfl⟩ := hSsub z hz
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have hcard_le : k ≤ h := calc
      k = S.card := hScard.symm
      _ = (S.image (fun z : Fin 2 → ℤ ↦ z 1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range h).image (Nat.cast : ℕ → ℤ)).card := Finset.card_le_card himg
      _ ≤ (Finset.range h).card := Finset.card_image_le
      _ = h := Finset.card_range h
    omega
  · have hinj : Set.InjOn (fun z : Fin 2 → ℤ ↦ z 0) S := by
      intro z₁ hz₁ z₂ hz₂ h0
      obtain ⟨t₁, ht₁⟩ := hdir (intToEuclidean 2 z₁) (Set.mem_image_of_mem (intToEuclidean 2) hz₁)
      obtain ⟨t₂, ht₂⟩ := hdir (intToEuclidean 2 z₂) (Set.mem_image_of_mem (intToEuclidean 2) hz₂)
      have h0_1 := congrArg (fun x : E2 ↦ x 0) ht₁
      have h0_2 := congrArg (fun x : E2 ↦ x 0) ht₂
      simp only [intToEuclidean_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at h0_1 h0_2
      have ht_eq : t₁ = t₂ := by
        have hz_eq : (z₁ 0 : ℝ) = (z₂ 0 : ℝ) := congrArg Int.cast h0
        exact mul_right_cancel₀ hdir0 (by linarith)
      exact intToEuclidean_injective 2 (by rw [ht₁, ht₂, ht_eq])
    have himg :
        S.image (fun z : Fin 2 → ℤ ↦ z 0) ⊆ (Finset.range α).image (Nat.cast : ℕ → ℤ) := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi, _, _, rfl⟩ := hSsub z hz
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hcard_le : k ≤ α := calc
      k = S.card := hScard.symm
      _ = (S.image (fun z : Fin 2 → ℤ ↦ z 0)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range α).image (Nat.cast : ℕ → ℤ)).card := Finset.card_le_card himg
      _ ≤ (Finset.range α).card := Finset.card_image_le
      _ = α := Finset.card_range α
    omega

/-- Every $k$-point subset of the $\alpha \times (k - 1)$ grid `heilbronnGrid α (k - 1) d` has
convex hull of area at least $\frac{1}{2(\alpha - 1)}$ whenever $2 \le \alpha \le k - 1$ and
$d > 0$. -/
theorem one_div_two_mul_sub_one_le_minHullArea_heilbronnGrid
    {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) {d : ℝ} (hd : 0 < d) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ minHullArea k (heilbronnGrid α (k - 1) d) := by
  classical
  let h : ℕ := k - 1
  have hk3 : 3 ≤ k := by omega
  have hG_card : (heilbronnGrid α h d).card = α * h := heilbronnGrid_card (by omega) (by omega) hd
  have hk_le_card : k ≤ (heilbronnGrid α h d).card := by
    rw [hG_card]; exact (show k ≤ 2 * h by omega).trans (Nat.mul_le_mul_right h hα)
  obtain ⟨S, hS_mem, hS_vol⟩ :=
    exists_mem_powersetCard_minHullArea_eq (by omega : 0 < k) hk_le_card
  obtain ⟨hSG, hS_card⟩ := Finset.mem_powersetCard.mp hS_mem
  have hα1_pos : (0 : ℝ) < ((α - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < α - 1)
  have hh1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  let f : E2 →ᵃ[ℝ] E2 :=
    (planarLin (d / ((α - 1 : ℕ) : ℝ)) 0 0 (d⁻¹ / ((h - 1 : ℕ) : ℝ))).toAffineMap
  have hf_int : ∀ z : Fin 2 → ℤ,
      f (intToEuclidean 2 z) = planarPoint ((z 0 : ℝ) / ((α - 1 : ℕ) : ℝ) * d)
        ((z 1 : ℝ) / ((h - 1 : ℕ) : ℝ) * d⁻¹) := fun z ↦ by
    simp only [f, LinearMap.coe_toAffineMap, planarLin_apply, intToEuclidean_apply,
      zero_mul, add_zero, zero_add]
    congr 1 <;> ring
  have hf_inj : Function.Injective (fun z : Fin 2 → ℤ ↦ f (intToEuclidean 2 z)) := by
    intro z₁ z₂ heq; dsimp only at heq; rw [hf_int, hf_int, planarPoint_inj] at heq
    have h0 : z₁ 0 = z₂ 0 := Int.cast_injective
      ((div_left_inj₀ hα1_pos.ne').mp (mul_right_cancel₀ hd.ne' heq.1))
    have h1 : z₁ 1 = z₂ 1 := Int.cast_injective
      ((div_left_inj₀ hh1_pos.ne').mp (mul_right_cancel₀ (inv_ne_zero hd.ne') heq.2))
    ext i; fin_cases i <;> assumption
  let I : Finset (Fin 2 → ℤ) :=
    ((Finset.range α) ×ˢ (Finset.range h)).image (fun p : ℕ × ℕ ↦ ![(p.1 : ℤ), (p.2 : ℤ)])
  let S_int : Finset (Fin 2 → ℤ) := I.filter (fun z ↦ f (intToEuclidean 2 z) ∈ S)
  have hS_int_img : S_int.image (fun z ↦ f (intToEuclidean 2 z)) = S := by
    ext q
    simp only [S_int, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, hqS⟩, rfl⟩; exact hqS
    · intro hqS
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_heilbronnGrid_iff.mp (hSG hqS)
      have hfq : f (intToEuclidean 2 ![(i : ℤ), (j : ℤ)]) =
          planarPoint ((i : ℝ) / ((α - 1 : ℕ) : ℝ) * d)
            ((j : ℝ) / ((h - 1 : ℕ) : ℝ) * d⁻¹) := by
        rw [hf_int]; simp
      exact ⟨![(i : ℤ), (j : ℤ)],
        ⟨Finset.mem_image.mpr ⟨(i, j),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, rfl⟩,
          hfq ▸ hqS⟩, hfq⟩
  have hS_int_card : S_int.card = k := by
    rw [← hS_card, ← hS_int_img, Finset.card_image_of_injective S_int hf_inj]
  have hS_int_sub : ∀ z ∈ S_int, ∃ i < α, ∃ j < h, z = ![(i : ℤ), (j : ℤ)] := by
    intro z hz
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
    simp only [Finset.mem_product, Finset.mem_range] at hij
    exact ⟨i, hij.1, j, hij.2, rfl⟩
  have hS_int_nc : ¬ Collinear ℝ (intToEuclidean 2 '' (S_int : Set (Fin 2 → ℤ))) :=
    grid_noncollinear_of_card_eq hαk rfl hk3 hS_int_card hS_int_sub
  have hlat := sub_two_div_two_le_volumeReal_convexHull_intToEuclidean
    (by omega : 3 ≤ S_int.card) hS_int_nc
  rw [hS_int_card] at hlat
  have hS_coe : (S : Set E2) = f '' (intToEuclidean 2 '' (S_int : Set (Fin 2 → ℤ))) := by
    rw [← hS_int_img, Finset.coe_image, Set.image_image]
  have hdet : LinearMap.det f.linear =
      (d / ((α - 1 : ℕ) : ℝ)) * (d⁻¹ / ((h - 1 : ℕ) : ℝ)) := by
    change LinearMap.det (planarLin (d / ((α - 1 : ℕ) : ℝ)) 0 0
      (d⁻¹ / ((h - 1 : ℕ) : ℝ))) = _
    rw [det_planarLin, mul_zero, sub_zero]
  have hdet_pos : 0 < LinearMap.det f.linear := by
    rw [hdet]
    exact mul_pos (div_pos hd hα1_pos) (div_pos (inv_pos.mpr hd) hh1_pos)
  have hα_sub : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ α)
  have hh_sub : ((h - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    have h1 : h - 1 = k - 2 := by omega
    rw [h1]
    exact_mod_cast Nat.cast_sub (by omega : 2 ≤ k)
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
    have hgt : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
    linarith
  have hα1_ne : (α : ℝ) - 1 ≠ 0 := by linarith [hα_sub ▸ hα1_pos]
  calc
    (1 : ℝ) / (2 * ((α : ℝ) - 1))
        = ((d / ((α - 1 : ℕ) : ℝ)) * (d⁻¹ / ((h - 1 : ℕ) : ℝ))) * (((k : ℝ) - 2) / 2) := by
      rw [hα_sub, hh_sub]
      field_simp [hd.ne', hk2_ne, hα1_ne]
    _ ≤ LinearMap.det f.linear *
          MeasureTheory.volume.real
            (convexHull ℝ (intToEuclidean 2 '' (S_int : Set (Fin 2 → ℤ)))) := by
      rw [hdet]
      exact mul_le_mul_of_nonneg_left hlat (hdet ▸ hdet_pos.le)
    _ = |LinearMap.det f.linear| *
          MeasureTheory.volume.real
            (convexHull ℝ (intToEuclidean 2 '' (S_int : Set (Fin 2 → ℤ)))) := by
      rw [abs_of_pos hdet_pos]
    _ = MeasureTheory.volume.real (convexHull ℝ (S : Set E2)) := by
      rw [hS_coe, volumeReal_convexHull_image_affineMap]
    _ = minHullArea k (heilbronnGrid α h d) := hS_vol

/-- Lower bound $\frac{1}{2(\alpha - 1)} \le \Delta_k(\alpha(k - 1))$ on the unit square for
$2 \le \alpha \le k - 1$. -/
theorem one_div_two_mul_sub_one_le_heilbronnSquare {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ heilbronnSquare k (α * (k - 1)) := by
  have hcard : (heilbronnGrid α (k - 1) 1).card = α * (k - 1) :=
    heilbronnGrid_card (by omega) (by omega) zero_lt_one
  have hsub : (heilbronnGrid α (k - 1) 1 : Set E2) ⊆ unitCoordSquare := by
    rw [← unitRectangle_one_eq_unitCoordSquare]
    exact heilbronnGrid_subset_unitRectangle hα (by omega) zero_lt_one
  calc
    (1 : ℝ) / (2 * ((α : ℝ) - 1))
        ≤ minHullArea k (heilbronnGrid α (k - 1) 1) :=
      one_div_two_mul_sub_one_le_minHullArea_heilbronnGrid hα hαk zero_lt_one
    _ ≤ heilbronnSquare k (heilbronnGrid α (k - 1) 1).card :=
      minHullArea_le_heilbronnSquare hsub
    _ = heilbronnSquare k (α * (k - 1)) := by rw [hcard]

/-- Lower bound $\frac{1}{2(\alpha - 1)} \le \Delta'_k(\alpha(k - 1))$ on unit-area rectangles
for $2 \le \alpha \le k - 1$. -/
theorem one_div_two_mul_sub_one_le_heilbronnRect {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ heilbronnRect k (α * (k - 1)) :=
  (one_div_two_mul_sub_one_le_heilbronnSquare hα hαk).trans
    (heilbronnSquare_le_heilbronnRect k (α * (k - 1)))

/-- Lower bound $\frac{1}{2(\alpha - 1)} \le \Delta''_k(\alpha(k - 1))$ across unit-area planar
convex sets for $2 \le \alpha \le k - 1$. -/
theorem one_div_two_mul_sub_one_le_heilbronnConvex {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ heilbronnConvex k (α * (k - 1)) :=
  (one_div_two_mul_sub_one_le_heilbronnRect hα hαk).trans
    (heilbronnRect_le_heilbronnConvex k (α * (k - 1)))

/-- Collinearity sharpness for `EuclideanGeometry.heilbronnGrid`: when $3 \le k \le \alpha$,
$2 \le h$, and $d > 0$, a horizontal grid row yields $k$ collinear points, so
`minHullArea k (heilbronnGrid α h d) = 0`. -/
theorem heilbronnGrid_minHullArea_eq_zero_of_le {k α h : ℕ} (hk : 3 ≤ k) (hkα : k ≤ α)
    (hh : 2 ≤ h) {d : ℝ} (hd : 0 < d) :
    minHullArea k (heilbronnGrid α h d) = 0 := by
  refine le_antisymm ?_ (minHullArea_nonneg k (heilbronnGrid α h d))
  have hα1_pos : (0 : ℝ) < ((α - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < α - 1)
  let dx : ℝ := d / ((α - 1 : ℕ) : ℝ)
  let dy : ℝ := d⁻¹ / ((h - 1 : ℕ) : ℝ)
  have hdx : dx ≠ 0 := (div_pos hd hα1_pos).ne'
  obtain ⟨T, hT_card, hT_mem, _, hT_vol⟩ :=
    exists_collinear_card_eq_in_rectGrid hkα (by omega : 1 ≤ h) 0 0 hdx dy
  have hT_sub : T ⊆ heilbronnGrid α h d := by
    intro p hp
    obtain ⟨i, j, rfl⟩ := hT_mem p hp
    rw [mem_heilbronnGrid_iff]
    refine ⟨i.val, i.isLt, j.val, j.isLt, ?_⟩
    congr 1 <;> dsimp [dx, dy] <;> ring
  have hT_pow : T ∈ (heilbronnGrid α h d).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩
  exact (minHullArea_le_of_mem_powersetCard (by omega : 0 < k) hT_pow).trans hT_vol.le

end GridLowerBounds

/-! ### Open conjectures and conditional $O(1 / n)$ upper bounds -/

section ConjecturesAndConditional

/-- The nine-point quadrilateral conjecture of Gajjala and Ravi (2024): for nine points in a
unit-area axis-aligned rectangle, the extremal minimum convex-hull area of four points equals
$1 / 4$. -/
def HeilbronnNinePointConjecture : Prop :=
  heilbronnRect 4 9 = 1 / 4

/-- Definitional unfolding of `EuclideanGeometry.HeilbronnNinePointConjecture`. -/
theorem heilbronnNinePointConjecture_def :
    HeilbronnNinePointConjecture ↔ heilbronnRect 4 9 = 1 / 4 := by
  exact Iff.rfl

/-- Characterization of `EuclideanGeometry.HeilbronnNinePointConjecture`. -/
@[simp, grind =]
theorem heilbronnNinePointConjecture_iff :
    HeilbronnNinePointConjecture ↔ heilbronnRect 4 9 = 1 / 4 := by
  exact Iff.rfl

/-- Equivalence between `EuclideanGeometry.HeilbronnNinePointConjecture` and the upper bound
$\Delta'_4(9) \le 1 / 4$. -/
theorem heilbronnNinePointConjecture_iff_le :
    HeilbronnNinePointConjecture ↔ heilbronnRect 4 9 ≤ 1 / 4 := by
  rw [heilbronnNinePointConjecture_def]
  have hlo : (1 / 4 : ℝ) ≤ heilbronnRect 4 9 := by
    have h := one_div_two_mul_sub_one_le_heilbronnRect (k := 4) (α := 3) (by omega) (by omega)
    norm_num at h ⊢
    exact h
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hlo⟩

/-- The $\alpha \times (k - 1)$ grid optimality conjecture of Gajjala and Ravi (2024): for all
integers $2 \le \alpha \le k - 1$, the extremal minimum convex-hull area of $k$ points among
$\alpha(k - 1)$ points in a unit-area axis-aligned rectangle equals $\frac{1}{2(\alpha - 1)}$. -/
def HeilbronnGridOptimalityConjecture : Prop :=
  ∀ k α : ℕ, 2 ≤ α → α ≤ k - 1 → heilbronnRect k (α * (k - 1)) = 1 / (2 * ((α : ℝ) - 1))

/-- Definitional unfolding of `EuclideanGeometry.HeilbronnGridOptimalityConjecture`. -/
theorem heilbronnGridOptimalityConjecture_def :
    HeilbronnGridOptimalityConjecture ↔
      ∀ k α : ℕ, 2 ≤ α → α ≤ k - 1 → heilbronnRect k (α * (k - 1)) = 1 / (2 * ((α : ℝ) - 1)) := by
  exact Iff.rfl

/-- Characterization of `EuclideanGeometry.HeilbronnGridOptimalityConjecture`. -/
@[simp, grind =]
theorem heilbronnGridOptimalityConjecture_iff :
    HeilbronnGridOptimalityConjecture ↔
      ∀ k α : ℕ, 2 ≤ α → α ≤ k - 1 → heilbronnRect k (α * (k - 1)) = 1 / (2 * ((α : ℝ) - 1)) := by
  exact Iff.rfl

/-- Equivalence between `EuclideanGeometry.HeilbronnGridOptimalityConjecture` and the family of
upper bounds $\Delta'_k(\alpha(k - 1)) \le \frac{1}{2(\alpha - 1)}$ for
$2 \le \alpha \le k - 1$. -/
theorem heilbronnGridOptimalityConjecture_iff_le :
    HeilbronnGridOptimalityConjecture ↔
      ∀ k α : ℕ, 2 ≤ α → α ≤ k - 1 →
        heilbronnRect k (α * (k - 1)) ≤ 1 / (2 * ((α : ℝ) - 1)) := by
  rw [heilbronnGridOptimalityConjecture_def]
  refine ⟨fun h k α hα hαk ↦ (h k α hα hαk).le, fun h k α hα hαk ↦ ?_⟩
  exact le_antisymm (h k α hα hαk) (one_div_two_mul_sub_one_le_heilbronnRect hα hαk)

/-- `EuclideanGeometry.HeilbronnGridOptimalityConjecture` specializes to
`EuclideanGeometry.HeilbronnNinePointConjecture` at $k = 4$ and $\alpha = 3$. -/
theorem HeilbronnGridOptimalityConjecture.ninePoint
    (h : HeilbronnGridOptimalityConjecture) : HeilbronnNinePointConjecture := by
  rw [heilbronnNinePointConjecture_def]
  rw [heilbronnGridOptimalityConjecture_def] at h
  have h43 := h 4 3 (by omega) (by omega)
  norm_num at h43 ⊢
  exact h43

private lemma inv_floor_div_le {n₀ n : ℕ} (hn₀ : 2 ≤ n₀) (hn : n₀ ≤ n) :
    (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ)⁻¹ ≤
      ((n₀ : ℝ) - 1) / ((n : ℝ) - (n₀ : ℝ) + 1) := by
  have hn₀1_pos : (0 : ℝ) < (n₀ : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    linarith
  have hlt : ((n : ℝ) - 1) / ((n₀ : ℝ) - 1) - 1 <
      (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) :=
    Int.sub_one_lt_floor _
  have hmul : ((n : ℝ) - 1) - ((n₀ : ℝ) - 1) <
      (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) * ((n₀ : ℝ) - 1) := by
    have h1 := mul_lt_mul_of_pos_right hlt hn₀1_pos
    rwa [sub_mul, div_mul_cancel₀ _ hn₀1_pos.ne', one_mul] at h1
  have hmul_sub : (n : ℝ) - (n₀ : ℝ) <
      (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) * ((n₀ : ℝ) - 1) := by
    linarith
  have hmul_int : (n : ℤ) - (n₀ : ℤ) <
      Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) * ((n₀ : ℤ) - 1) := by
    exact_mod_cast hmul_sub
  have hle_real : (n : ℝ) - (n₀ : ℝ) + 1 ≤
      ((n₀ : ℝ) - 1) * (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) := by
    rw [mul_comm]
    exact_mod_cast (by omega :
      (n : ℤ) - (n₀ : ℤ) + 1 ≤ Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) * ((n₀ : ℤ) - 1))
  have hden_pos : (0 : ℝ) < (n : ℝ) - (n₀ : ℝ) + 1 := by
    have hle : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfl_pos : (0 : ℝ) < (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) := by
    by_contra hle
    push Not at hle
    have hle_r : (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) ≤ 0 := by exact_mod_cast hle
    have hnp : (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) * ((n₀ : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle_r hn₀1_pos.le
    linarith
  rw [inv_eq_one_div, div_le_div_iff₀ hfl_pos hden_pos, one_mul]
  exact hle_real

/-- Conditional $O(1 / n)$ upper bound on $\Delta'_4(n)$ assuming
`EuclideanGeometry.HeilbronnNinePointConjecture` for all $n \ge 9$. -/
theorem HeilbronnNinePointConjecture.heilbronnRect_le
    (h : HeilbronnNinePointConjecture) {n : ℕ} (hn : 9 ≤ n) :
    heilbronnRect 4 n ≤ (1 / 4 : ℝ) * (Int.floor (((n : ℝ) - 1) / 8) : ℝ)⁻¹ ∧
      (1 / 4 : ℝ) * (Int.floor (((n : ℝ) - 1) / 8) : ℝ)⁻¹ ≤ 2 / ((n : ℝ) - 8) := by
  rw [heilbronnNinePointConjecture_def] at h
  have hsub := heilbronnRect_le_inv_floor_mul (k := 4) (n' := 9) (by omega) (by omega) hn
  rw [h] at hsub
  have hnorm : ((9 : ℕ) : ℝ) - 1 = 8 := by norm_num
  rw [hnorm, mul_comm] at hsub
  refine ⟨hsub, ?_⟩
  have hinv := inv_floor_div_le (n₀ := 9) (by omega) hn
  have hinv8 : (Int.floor (((n : ℝ) - 1) / 8) : ℝ)⁻¹ ≤ 8 / ((n : ℝ) - 8) := by
    have h9 : ((9 : ℕ) : ℝ) - 1 = 8 := by norm_num
    have hsub8 : (n : ℝ) - ((9 : ℕ) : ℝ) + 1 = (n : ℝ) - 8 := by push_cast; ring
    rwa [h9, hsub8] at hinv
  calc
    (1 / 4 : ℝ) * (Int.floor (((n : ℝ) - 1) / 8) : ℝ)⁻¹
        ≤ (1 / 4 : ℝ) * (8 / ((n : ℝ) - 8)) := by gcongr
    _ = 2 / ((n : ℝ) - 8) := by ring

/-- Conditional $O(1 / n)$ upper bound on $\Delta_4(n)$ assuming
`EuclideanGeometry.HeilbronnNinePointConjecture` for all $n \ge 9$. -/
theorem HeilbronnNinePointConjecture.heilbronnSquare_le
    (h : HeilbronnNinePointConjecture) {n : ℕ} (hn : 9 ≤ n) :
    heilbronnSquare 4 n ≤ 2 / ((n : ℝ) - 8) := by
  have hrect := h.heilbronnRect_le hn
  exact (heilbronnSquare_le_heilbronnRect 4 n).trans (hrect.1.trans hrect.2)

/-- Conditional $O(1 / n)$ upper bound on $\Delta'_k(n)$ for $n \ge \alpha(k - 1)$ assuming grid
optimality $\Delta'_k(\alpha(k - 1)) = \frac{1}{2(\alpha - 1)}$ at $(k, \alpha)$ with
$2 \le \alpha \le k - 1$. -/
theorem heilbronnRect_le_of_gridOptimality {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1)
    (h : heilbronnRect k (α * (k - 1)) = 1 / (2 * ((α : ℝ) - 1)))
    {n : ℕ} (hn : α * (k - 1) ≤ n) :
    heilbronnRect k n ≤
      (((α * (k - 1) : ℕ) : ℝ) - 1) /
        (2 * ((α : ℝ) - 1) * ((n : ℝ) - ((α * (k - 1) : ℕ) : ℝ) + 1)) := by
  have hk3 : 3 ≤ k := by omega
  have hn₀_ge : 4 ≤ α * (k - 1) :=
    (show 4 ≤ 2 * 2 by norm_num).trans (Nat.mul_le_mul hα (by omega))
  have hk_le : k ≤ α * (k - 1) :=
    (show k ≤ 2 * (k - 1) by omega).trans (Nat.mul_le_mul_right (k - 1) hα)
  have hsub := heilbronnRect_le_inv_floor_mul hk3 hk_le hn
  rw [h] at hsub
  have hinv := inv_floor_div_le (n₀ := α * (k - 1)) (by omega) hn
  have hα1_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  calc
    heilbronnRect k n
        ≤ (Int.floor (((n : ℝ) - 1) / (((α * (k - 1) : ℕ) : ℝ) - 1)) : ℝ)⁻¹ *
            (1 / (2 * ((α : ℝ) - 1))) := hsub
    _ ≤ ((((α * (k - 1) : ℕ) : ℝ) - 1) /
            ((n : ℝ) - ((α * (k - 1) : ℕ) : ℝ) + 1)) * (1 / (2 * ((α : ℝ) - 1))) := by gcongr
    _ = (((α * (k - 1) : ℕ) : ℝ) - 1) /
          (2 * ((α : ℝ) - 1) * ((n : ℝ) - ((α * (k - 1) : ℕ) : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_one, mul_comm (2 * ((α : ℝ) - 1))]

/-- Conditional $\frac{k}{2n} + O(n^{-2})$ upper bound on $\Delta'_k(n)$ assuming
`EuclideanGeometry.HeilbronnGridOptimalityConjecture` for all $k \ge 3$ and $n \ge (k - 1)^2$. -/
theorem HeilbronnGridOptimalityConjecture.heilbronnRect_le_half_k_div
    (h : HeilbronnGridOptimalityConjecture) {k n : ℕ} (hk : 3 ≤ k)
    (hn : (k - 1) ^ 2 ≤ n) :
    heilbronnRect k n ≤ (k : ℝ) / (2 * ((n : ℝ) - ((k - 1 : ℕ) : ℝ) ^ 2 + 1)) := by
  rw [heilbronnGridOptimalityConjecture_def] at h
  have hopt := h k (k - 1) (by omega) le_rfl
  have hn' : (k - 1) * (k - 1) ≤ n := by rw [← sq]; exact hn
  have hbound := heilbronnRect_le_of_gridOptimality (k := k) (α := k - 1)
    (by omega) le_rfl hopt hn'
  have hprod : (((k - 1) * (k - 1) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
    have hgt : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
    linarith
  have hnum : ((k - 1 : ℕ) : ℝ) ^ 2 - 1 = ((k : ℝ) - 2) * (k : ℝ) := by rw [hk_sub]; ring
  have hden : 2 * (((k - 1 : ℕ) : ℝ) - 1) * ((n : ℝ) - ((k - 1 : ℕ) : ℝ) ^ 2 + 1) =
      ((k : ℝ) - 2) * (2 * ((n : ℝ) - ((k - 1 : ℕ) : ℝ) ^ 2 + 1)) := by rw [hk_sub]; ring
  rwa [hprod, hnum, hden, mul_div_mul_left _ _ hk2_ne] at hbound

/-- Conditional $\frac{k}{2n} + O(n^{-2})$ upper bound on $\Delta_k(n)$ assuming
`EuclideanGeometry.HeilbronnGridOptimalityConjecture` for all $k \ge 3$ and $n \ge (k - 1)^2$. -/
theorem HeilbronnGridOptimalityConjecture.heilbronnSquare_le_half_k_div
    (h : HeilbronnGridOptimalityConjecture) {k n : ℕ} (hk : 3 ≤ k)
    (hn : (k - 1) ^ 2 ≤ n) :
    heilbronnSquare k n ≤ (k : ℝ) / (2 * ((n : ℝ) - ((k - 1 : ℕ) : ℝ) ^ 2 + 1)) :=
  (heilbronnSquare_le_heilbronnRect k n).trans (h.heilbronnRect_le_half_k_div hk hn)

end ConjecturesAndConditional

end EuclideanGeometry
