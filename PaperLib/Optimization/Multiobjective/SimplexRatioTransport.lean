module

public import PaperLib.Optimization.Multiobjective.TradeoffInvariance
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open Probability Simplex and Hausdorff-Negligible Ratio Charts

This module develops the open probability simplex $\Delta_\kappa^\circ \subset (0, +\infty)^\kappa$,
canonical ray normalization, the projective ratio coordinate chart
$\Phi_k(\lambda) = (\lambda_i / \lambda_k)_{i \ne k}$ and its inverse $\Psi_k$, global Lipschitz
continuity of $\Psi_k$ on $(0, +\infty)^{\kappa \setminus \{k\}}$, and preservation of
Lebesgue-negligible sets with respect to the $(\lvert\kappa\rvert - 1)$-dimensional Hausdorff
measure on $\Delta_\kappa^\circ$.

## Main declarations

- `Multiobjective.openSimplexSet`, `Multiobjective.measurableSet_openSimplexSet`.
- `Multiobjective.simplexNormalize`, `Multiobjective.simplexNormalize_mem_openSimplexSet`.
- `Multiobjective.simplexRatioChart`, `Multiobjective.simplexRatioInv`,
  `Multiobjective.simplexPullback_eq_image_simplexRatioInv`.
- `Multiobjective.lipschitzOnWith_simplexRatioInv`,
  `Multiobjective.hausdorffMeasure_simplexRatioInv_image_eq_zero`,
  `Multiobjective.hausdorffMeasure_openSimplexSet_pos`.

## References

* Jona Klemenc, Alessandro Scagliotti, *Trade-off invariance for weighted scalarizations in
  multi-objective optimization*, arXiv:2606.24493 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

open scoped Topology ENNReal MeasureTheory
open Set MeasureTheory Measure

/-- Open probability simplex `Δ_κ^∘ = {λ ∈ (0, +∞)^κ | ∑_{i ∈ κ} λ_i = 1}`. -/
@[expose] def openSimplexSet (κ : Type*) [Fintype κ] : Set (κ → ℝ) :=
  {lam | (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1}

@[simp]
theorem mem_openSimplexSet_iff {κ : Type*} [Fintype κ] {lam : κ → ℝ} :
    lam ∈ openSimplexSet κ ↔ (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 := Iff.rfl

theorem measurableSet_openSimplexSet {κ : Type*} [Fintype κ] :
    MeasurableSet (openSimplexSet κ) := by
  have heq : openSimplexSet κ = (posOrthantSet κ) ∩ {lam : κ → ℝ | ∑ i, lam i = 1} := rfl
  rw [heq]
  exact (measurableSet_posOrthantSet κ).inter
    (isClosed_eq (by fun_prop) continuous_const |>.measurableSet)

/-- Canonical ray normalization `λ̂ = λ / ∑_{i ∈ κ} λ_i` onto `Δ_κ^∘`. -/
@[expose] noncomputable def simplexNormalize {κ : Type*} [Fintype κ] (lam : κ → ℝ) : κ → ℝ :=
  fun i ↦ lam i / ∑ j, lam j

@[simp]
theorem simplexNormalize_apply {κ : Type*} [Fintype κ] (lam : κ → ℝ) (i : κ) :
    simplexNormalize lam i = lam i / ∑ j, lam j := rfl

theorem simplexNormalize_mem_openSimplexSet {κ : Type*} [Fintype κ] [Nonempty κ]
    {lam : κ → ℝ} (hlam : lam ∈ posOrthantSet κ) :
    simplexNormalize lam ∈ openSimplexSet κ := by
  have hsum : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) Finset.univ_nonempty
  refine ⟨fun i ↦ div_pos (hlam i) hsum, ?_⟩
  simp only [simplexNormalize, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Ratio coordinate chart `Φ_k(λ) = (λ_i / λ_k)_{i ≠ k}` on `Δ_κ^∘`. -/
@[expose] noncomputable def simplexRatioChart {κ : Type*} (k : κ) (lam : κ → ℝ) :
    {i : κ // i ≠ k} → ℝ :=
  fun i ↦ lam i.val / lam k

@[simp]
theorem simplexRatioChart_apply {κ : Type*} (k : κ) (lam : κ → ℝ) (i : {i : κ // i ≠ k}) :
    simplexRatioChart k lam i = lam i.val / lam k := rfl

/-- Inverse ratio parameterization `Ψ_k : (0, +∞)^{κ \ {k}} → Δ_κ^∘`. -/
@[expose] noncomputable def simplexRatioInv {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    (α : {i : κ // i ≠ k} → ℝ) : κ → ℝ :=
  fun i ↦ if h : i = k then (1 + ∑ j, α j)⁻¹ else α ⟨i, h⟩ / (1 + ∑ j, α j)

@[simp]
theorem simplexRatioInv_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    (α : {i : κ // i ≠ k} → ℝ) (i : κ) :
    simplexRatioInv k α i = if h : i = k then (1 + ∑ j, α j)⁻¹ else α ⟨i, h⟩ / (1 + ∑ j, α j) := rfl

theorem simplexRatioInv_mem_openSimplexSet {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    {α : {i : κ // i ≠ k} → ℝ} (hα : α ∈ posOrthantSet {i : κ // i ≠ k}) :
    simplexRatioInv k α ∈ openSimplexSet κ := by
  have hsum_nonneg : 0 ≤ ∑ j, α j := Finset.sum_nonneg fun j _ ↦ (hα j).le
  have hS : 0 < 1 + ∑ j, α j := by linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = k
    · simp [simplexRatioInv, hi, inv_pos.mpr hS]
    · simp [simplexRatioInv, hi, div_pos (hα ⟨i, hi⟩) hS]
  · have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : κ ↦ i ≠ k)
      (simplexRatioInv k α)).symm
    rw [hsplit]
    have h1 : ∑ j : {i : κ // i ≠ k}, simplexRatioInv k α j.val =
        (∑ j, α j) * (1 + ∑ r, α r)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [simplexRatioInv, j.property, div_eq_mul_inv]
    have h2 : ∑ j : {i : κ // ¬(i ≠ k)}, simplexRatioInv k α j.val = (1 + ∑ r, α r)⁻¹ := by
      convert Finset.sum_eq_single (⟨k, not_not.mpr rfl⟩ : {i : κ // ¬(i ≠ k)})
        (fun ⟨i, hi⟩ _ hne ↦ False.elim (hne (Subtype.ext (not_not.mp hi))))
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
      simp [simplexRatioInv]
    rw [h1, h2, add_comm, ← one_add_mul]
    exact mul_inv_cancel₀ hS.ne'

theorem simplexRatioChart_simplexRatioInv {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    {α : {i : κ // i ≠ k} → ℝ} (hα : α ∈ posOrthantSet {i : κ // i ≠ k}) :
    simplexRatioChart k (simplexRatioInv k α) = α := by
  have hsum_nonneg : 0 ≤ ∑ j, α j := Finset.sum_nonneg fun j _ ↦ (hα j).le
  have hS : (1 + ∑ j, α j) ≠ 0 := by linarith
  ext ⟨i, hi⟩
  simp only [simplexRatioChart, simplexRatioInv, hi, ↓reduceDIte]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ hS]

theorem simplexRatioInv_simplexRatioChart {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    {lam : κ → ℝ} (hlam : lam ∈ openSimplexSet κ) :
    simplexRatioInv k (simplexRatioChart k lam) = lam := by
  have hk_ne : lam k ≠ 0 := (hlam.1 k).ne'
  have hS_eq : 1 + ∑ j : {i : κ // i ≠ k}, lam j.val / lam k = (lam k)⁻¹ := by
    have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : κ ↦ i ≠ k) lam).symm
    have hsum1 : ∑ i : κ, lam i = 1 := hlam.2
    have h2 : ∑ j : {i : κ // ¬(i ≠ k)}, lam j.val = lam k := by
      convert Finset.sum_eq_single (⟨k, not_not.mpr rfl⟩ : {i : κ // ¬(i ≠ k)})
        (fun ⟨i, hi⟩ _ hne ↦ False.elim (hne (Subtype.ext (not_not.mp hi))))
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
    have hne_sum : ∑ j : {i : κ // i ≠ k}, lam j.val = 1 - lam k := by linarith
    rw [← Finset.sum_div, hne_sum]
    field_simp [hk_ne]
    ring
  ext i
  by_cases hi : i = k
  · subst hi
    simp [simplexRatioInv, simplexRatioChart, hS_eq]
  · simp only [simplexRatioInv, simplexRatioChart, hi, ↓reduceDIte]
    rw [hS_eq, div_inv_eq_mul, div_mul_cancel₀ _ hk_ne]

theorem simplexPullback_eq_image_simplexRatioInv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) {E : Set ({i : κ // i ≠ k} → ℝ)} (hE : E ⊆ posOrthantSet {i : κ // i ≠ k}) :
    {lam ∈ openSimplexSet κ | simplexRatioChart k lam ∈ E} = simplexRatioInv k '' E := by
  ext lam
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hlam, hmem⟩
    exact ⟨simplexRatioChart k lam, hmem, simplexRatioInv_simplexRatioChart k hlam⟩
  · rintro ⟨α, hαE, rfl⟩
    exact ⟨simplexRatioInv_mem_openSimplexSet k (hE hαE),
      by rwa [simplexRatioChart_simplexRatioInv k (hE hαE)]⟩

private lemma card_subtype_ne_add_one {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    Fintype.card {i : κ // i ≠ k} + 1 = Fintype.card κ := by
  have h1 : Fintype.card {i : κ // i ≠ k} = Fintype.card κ - 1 := by
    simp
  have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨k⟩
  omega

/-- Global Lipschitz continuity of `simplexRatioInv k` on `(0, +∞)^{κ \ {k}}`. -/
theorem lipschitzOnWith_simplexRatioInv {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    LipschitzOnWith (Fintype.card κ : NNReal) (simplexRatioInv k)
      (posOrthantSet {i : κ // i ≠ k}) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro α hα β hβ
  set Sα : ℝ := 1 + ∑ j, α j
  set Sβ : ℝ := 1 + ∑ j, β j
  have hSα_ge : 1 ≤ Sα := by
    have : 0 ≤ ∑ j, α j := Finset.sum_nonneg fun j _ ↦ (hα j).le
    linarith
  have hSβ_ge : 1 ≤ Sβ := by
    have : 0 ≤ ∑ j, β j := Finset.sum_nonneg fun j _ ↦ (hβ j).le
    linarith
  have hSα_pos : 0 < Sα := by linarith
  have hSβ_pos : 0 < Sβ := by linarith
  have hS_diff : |Sβ - Sα| ≤ (Fintype.card {i : κ // i ≠ k} : ℝ) * dist α β := by
    have heq : Sβ - Sα = ∑ j, (β j - α j) := by
      simp [Sα, Sβ, Finset.sum_sub_distrib]
    rw [heq]
    calc
      |∑ j, (β j - α j)| ≤ ∑ j, |β j - α j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : {i : κ // i ≠ k}, dist α β :=
          Finset.sum_le_sum fun j _ ↦ by
            have hle : dist (α j) (β j) ≤ dist α β := dist_le_pi_dist α β j
            rwa [Real.dist_eq, abs_sub_comm] at hle
      _ = (Fintype.card {i : κ // i ≠ k} : ℝ) * dist α β := by simp
  have hcard_le : (Fintype.card {i : κ // i ≠ k} : ℝ) + 1 ≤ (Fintype.card κ : ℝ) := by
    exact_mod_cast (card_subtype_ne_add_one k).le
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  by_cases hi : i = k
  · simp only [simplexRatioInv, hi, ↓reduceDIte]
    have hinv_diff : |Sα⁻¹ - Sβ⁻¹| = |Sβ - Sα| / (Sα * Sβ) := by
      rw [inv_sub_inv hSα_pos.ne' hSβ_pos.ne', abs_div, abs_of_pos (mul_pos hSα_pos hSβ_pos)]
    rw [hinv_diff]
    calc
      |Sβ - Sα| / (Sα * Sβ) ≤ |Sβ - Sα| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by nlinarith)
      _ = |Sβ - Sα| := div_one _
      _ ≤ (Fintype.card {i : κ // i ≠ k} : ℝ) * dist α β := hS_diff
      _ ≤ (Fintype.card κ : ℝ) * dist α β :=
        mul_le_mul_of_nonneg_right (by linarith [card_subtype_ne_add_one k]) dist_nonneg
  · simp only [simplexRatioInv, hi, ↓reduceDIte]
    have hquot_diff : α ⟨i, hi⟩ / Sα - β ⟨i, hi⟩ / Sβ =
        (α ⟨i, hi⟩ - β ⟨i, hi⟩) / Sα + (β ⟨i, hi⟩ / Sβ) * ((Sβ - Sα) / Sα) := by
      field_simp [hSα_pos.ne', hSβ_pos.ne']
      ring
    have hβ_bound : |β ⟨i, hi⟩ / Sβ| ≤ 1 := by
      rw [abs_of_pos (div_pos (hβ ⟨i, hi⟩) hSβ_pos), div_le_one hSβ_pos]
      have hle : β ⟨i, hi⟩ ≤ ∑ j, β j :=
        Finset.single_le_sum (fun j _ ↦ (hβ j).le) (Finset.mem_univ _)
      linarith
    have h_term1 : |α ⟨i, hi⟩ - β ⟨i, hi⟩| / Sα ≤ |α ⟨i, hi⟩ - β ⟨i, hi⟩| :=
      div_le_self (abs_nonneg _) hSα_ge
    have h_term2 : |β ⟨i, hi⟩ / Sβ| * (|Sβ - Sα| / Sα) ≤ |Sβ - Sα| := by
      calc
        |β ⟨i, hi⟩ / Sβ| * (|Sβ - Sα| / Sα)
          ≤ 1 * (|Sβ - Sα| / Sα) :=
            mul_le_mul_of_nonneg_right hβ_bound (div_nonneg (abs_nonneg _) hSα_pos.le)
        _ = |Sβ - Sα| / Sα := one_mul _
        _ ≤ |Sβ - Sα| := div_le_self (abs_nonneg _) hSα_ge
    have hcoord_le : |α ⟨i, hi⟩ - β ⟨i, hi⟩| ≤ dist α β := by
      have hle := dist_le_pi_dist α β ⟨i, hi⟩
      rwa [Real.dist_eq] at hle
    calc
      |α ⟨i, hi⟩ / Sα - β ⟨i, hi⟩ / Sβ|
        ≤ |(α ⟨i, hi⟩ - β ⟨i, hi⟩) / Sα| + |(β ⟨i, hi⟩ / Sβ) * ((Sβ - Sα) / Sα)| := by
          rw [hquot_diff]; exact abs_add_le _ _
      _ = |α ⟨i, hi⟩ - β ⟨i, hi⟩| / Sα + |β ⟨i, hi⟩ / Sβ| * (|Sβ - Sα| / Sα) := by
          simp only [abs_div, abs_of_pos hSα_pos, abs_mul]
      _ ≤ |α ⟨i, hi⟩ - β ⟨i, hi⟩| + |Sβ - Sα| := by linarith
      _ ≤ dist α β + (Fintype.card {i : κ // i ≠ k} : ℝ) * dist α β := by linarith
      _ = ((Fintype.card {i : κ // i ≠ k} : ℝ) + 1) * dist α β := by ring
      _ ≤ (Fintype.card κ : ℝ) * dist α β :=
          mul_le_mul_of_nonneg_right hcard_le dist_nonneg

/-- Preservation of Lebesgue-negligible sets under `simplexRatioInv k` into the
`(card κ - 1)`-dimensional Hausdorff measure on `κ → ℝ`. -/
theorem hausdorffMeasure_simplexRatioInv_image_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) {E : Set ({i : κ // i ≠ k} → ℝ)}
    (hE_sub : E ⊆ posOrthantSet {i : κ // i ≠ k}) (hE_null : volume E = 0) :
    hausdorffMeasure (Fintype.card κ - 1 : ℕ) (simplexRatioInv k '' E) = 0 := by
  have hcard_sub : Fintype.card {i : κ // i ≠ k} = Fintype.card κ - 1 := by
    have := card_subtype_ne_add_one k; omega
  have hE_haus : hausdorffMeasure (Fintype.card κ - 1 : ℕ) E = 0 := by
    have hvol := hausdorffMeasure_pi_real (ι := {i : κ // i ≠ k})
    rw [hcard_sub] at hvol
    rw [hvol]
    exact hE_null
  have hlip : LipschitzOnWith (Fintype.card κ : NNReal) (simplexRatioInv k) E :=
    (lipschitzOnWith_simplexRatioInv k).mono hE_sub
  have hle := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card κ - 1))
  rw [hE_haus, mul_zero] at hle
  exact le_antisymm hle bot_le

/-- Non-degeneracy of the `(card κ - 1)`-dimensional Hausdorff measure on `openSimplexSet κ`
whenever `2 ≤ Fintype.card κ`. -/
theorem hausdorffMeasure_openSimplexSet_pos {κ : Type*} [Fintype κ]
    (hκ : 2 ≤ Fintype.card κ) :
    0 < hausdorffMeasure (Fintype.card κ - 1 : ℕ) (openSimplexSet κ) := by
  classical
  have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let k : κ := Classical.arbitrary κ
  let proj : (κ → ℝ) → ({i : κ // i ≠ k} → ℝ) := fun lam i ↦ lam i.val
  have hproj_lip : LipschitzWith 1 proj := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist x y i.val
  have himg_open : IsOpen (proj '' openSimplexSet κ) := by
    have heq : proj '' openSimplexSet κ =
        {x : {i : κ // i ≠ k} → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by
      ext x
      simp only [mem_image, mem_openSimplexSet_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨lam, ⟨hpos, hsum⟩, rfl⟩
        refine ⟨fun i ↦ hpos i.val, ?_⟩
        have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : κ ↦ i ≠ k) lam).symm
        have h2 : ∑ j : {i : κ // ¬(i ≠ k)}, lam j.val = lam k := by
          convert Finset.sum_eq_single (⟨k, not_not.mpr rfl⟩ : {i : κ // ¬(i ≠ k)})
            (fun ⟨i, hi⟩ _ hne ↦ False.elim (hne (Subtype.ext (not_not.mp hi))))
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
        linarith [hpos k]
      · rintro ⟨hx_pos, hx_sum⟩
        let lam : κ → ℝ := fun i ↦ if h : i = k then 1 - ∑ j, x j else x ⟨i, h⟩
        refine ⟨lam, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · by_cases hi : i = k
          · simp [lam, hi]; linarith
          · simp [lam, hi, hx_pos ⟨i, hi⟩]
        · have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : κ ↦ i ≠ k) lam).symm
          have h1 : ∑ j : {i : κ // i ≠ k}, lam j.val = ∑ j : {i : κ // i ≠ k}, x j :=
            Finset.sum_congr rfl fun j _ ↦ by simp [lam, j.property]
          have h2 : ∑ j : {i : κ // ¬(i ≠ k)}, lam j.val = lam k := by
            convert Finset.sum_eq_single (⟨k, not_not.mpr rfl⟩ : {i : κ // ¬(i ≠ k)})
              (fun ⟨i, hi⟩ _ hne ↦ False.elim (hne (Subtype.ext (not_not.mp hi))))
              (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
          rw [hsplit, h1, h2]
          simp [lam]
        · ext ⟨i, hi⟩
          simp [proj, lam, hi]
    rw [heq]
    change IsOpen ({x : {i : κ // i ≠ k} → ℝ | ∀ i, 0 < x i} ∩ {x | ∑ i, x i < 1})
    refine IsOpen.inter ?_
      (isOpen_lt (by fun_prop : Continuous (fun x : {i : κ // i ≠ k} → ℝ ↦ ∑ i, x i))
        continuous_const)
    have hpi : {x : {i : κ // i ≠ k} → ℝ | ∀ i, 0 < x i} =
        ⋂ i : {i : κ // i ≠ k}, {x | 0 < x i} := by ext x; simp
    rw [hpi]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have himg_ne : (proj '' openSimplexSet κ).Nonempty := by
    let bary : κ → ℝ := fun _ ↦ (Fintype.card κ : ℝ)⁻¹
    refine ⟨proj bary, bary, ⟨fun _ ↦ inv_pos.mpr (by positivity), ?_⟩, rfl⟩
    simp [bary, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hvol_pos : 0 < volume (proj '' openSimplexSet κ) := himg_open.measure_pos volume himg_ne
  have hhaus_pos : 0 < hausdorffMeasure (Fintype.card κ - 1 : ℕ) (proj '' openSimplexSet κ) := by
    have hcard_sub : Fintype.card {i : κ // i ≠ k} = Fintype.card κ - 1 := by
      have := card_subtype_ne_add_one k; omega
    have hvol := hausdorffMeasure_pi_real (ι := {i : κ // i ≠ k})
    rw [hcard_sub] at hvol
    rwa [hvol]
  have hle := hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card κ - 1))
    (openSimplexSet κ)
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact lt_of_lt_of_le hhaus_pos hle

end Multiobjective
