module

public import PaperLib.Geometry.Euclidean.HortonSet.Basic

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horton's Empty-Heptagon Theorem and Absence of 7-Holes

This module proves Horton's theorem (Horton, *Canad. Math. Bull.* **26** (1983), 482–484;
Matoušek, *Lectures on Discrete Geometry*, Section 3.2) under standard Lean axioms:

* **Interior-point property for 7-subsets**: every subset `S ⊆ H` of cardinality at least `7` in
  a Horton set `H` contains a point of `H` in `interior (convexHull ℝ (S : Set _))`
  (`EuclideanGeometry.IsHortonSet.exists_mem_interior_convexHull_of_seven_le_card`,
  `EuclideanGeometry.IsHortonSet.exists_mem_interior_convexHull_of_card_eq_seven`,
  `EuclideanGeometry.hortonSet_exists_mem_interior_convexHull_of_card_eq_seven`).
* **Absence of `k`-holes for `k ≥ 7`**: no vertex of a finite planar point set `Q` in convex
  position can lie in `interior (convexHull ℝ (Q : Set _))`, and consequently no Horton set
  contains a `k`-hole for any `k ≥ 7` (`EuclideanGeometry.IsHortonSet.not_isKHoleIn_of_seven_le`,
  `EuclideanGeometry.hortonSet_not_exists_isKHoleIn_of_seven_le`).

## Main declarations

* `EuclideanGeometry.IsHortonSet.exists_mem_interior_convexHull_of_seven_le_card`,
  `EuclideanGeometry.IsHortonSet.exists_mem_interior_convexHull_of_card_eq_seven`,
  `EuclideanGeometry.hortonSet_exists_mem_interior_convexHull_of_card_eq_seven`.
* `EuclideanGeometry.not_mem_interior_convexHull_of_isInConvexPosition`,
  `EuclideanGeometry.IsHortonSet.not_isKHoleIn_of_seven_le`,
  `EuclideanGeometry.hortonSet_not_exists_isKHoleIn_of_seven_le`.

## References

* Sophie Leuchtner, Carlos M. Nicolas, Andrew Suk, *A note on visible islands*, arXiv:2109.00022
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

/-! ### Planar signed orientation and barycentric interiority -/

private def orient2D (u v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (xCoord v - xCoord u) * (yCoord w - yCoord u) -
    (yCoord v - yCoord u) * (xCoord w - xCoord u)

private lemma orient2D_eq_sub_mul_lineHeight {u v : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord u ≠ xCoord v) (w : EuclideanSpace ℝ (Fin 2)) :
    orient2D u v w = (xCoord v - xCoord u) * (yCoord w - lineHeight u v (xCoord w)) := by
  have hsub : xCoord v - xCoord u ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [orient2D, lineHeight_def]
  field_simp [hsub]
  ring

private lemma orient2D_neg_of_below_lineHeight {u v w : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord u < xCoord v) (hy : yCoord w < lineHeight u v (xCoord w)) :
    orient2D u v w < 0 := by
  rw [orient2D_eq_sub_mul_lineHeight hx.ne w]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hx) (sub_neg.mpr hy)

private lemma orient2D_pos_of_above_lineHeight {u v w : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord u < xCoord v) (hy : lineHeight u v (xCoord w) < yCoord w) :
    0 < orient2D u v w := by
  rw [orient2D_eq_sub_mul_lineHeight hx.ne w]
  exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)

private lemma orient2D_cramer_sum (a b c p : EuclideanSpace ℝ (Fin 2)) :
    orient2D p c b + orient2D a c p + orient2D a p b = orient2D a c b := by
  unfold orient2D; ring

private lemma orient2D_cramer_xCoord (a b c p : EuclideanSpace ℝ (Fin 2)) :
    orient2D p c b * xCoord a + orient2D a c p * xCoord b + orient2D a p b * xCoord c =
      orient2D a c b * xCoord p := by
  unfold orient2D; ring

private lemma orient2D_cramer_yCoord (a b c p : EuclideanSpace ℝ (Fin 2)) :
    orient2D p c b * yCoord a + orient2D a c p * yCoord b + orient2D a p b * yCoord c =
      orient2D a c b * yCoord p := by
  unfold orient2D; ring

private lemma mem_interior_convexHull_triple_of_barycentric
    {a b c p : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord a < xCoord c)
    (hD : orient2D a c b ≠ 0)
    (hw₀ : 0 < orient2D p c b / orient2D a c b)
    (hw₁ : 0 < orient2D a c p / orient2D a c b)
    (hw₂ : 0 < orient2D a p b / orient2D a c b) :
    p ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hnotcol_acb : ¬ Collinear ℝ ({a, c, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_triple_iff_yCoord_eq_lineHeight hx.ne]
    intro heq; apply hD
    rw [orient2D_eq_sub_mul_lineHeight hx.ne b, heq, sub_self, mul_zero]
  have hnotcol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun hcol ↦ hnotcol_acb (hcol.subset fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have hInd : AffineIndependent ℝ ![a, b, c] :=
    affineIndependent_iff_not_collinear_set.mpr hnotcol
  have hSpan : affineSpan ℝ (Set.range ![a, b, c]) = ⊤ := by
    rw [hInd.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp
  let B : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![a, b, c], hInd, hSpan⟩
  have hrange : Set.range B = ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    change Set.range ![a, b, c] = {a, b, c}
    ext z
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.union_singleton,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, B.interior_convexHull, Set.mem_ofPred_eq]
  set D := orient2D a c b
  let w : Fin 3 → ℝ := ![orient2D p c b / D, orient2D a c p / D, orient2D a p b / D]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsum := orient2D_cramer_sum a b c p
    field_simp [hD]; linarith
  have hp_eq : (Finset.univ : Finset (Fin 3)).affineCombination ℝ B w = p := by
    rw [Finset.univ.affineCombination_eq_linear_combination B w hw_sum, Fin.sum_univ_three]
    have hB0 : B 0 = a := rfl
    have hB1 : B 1 = b := rfl
    have hB2 : B 2 = c := rfl
    rw [hB0, hB1, hB2]
    apply ext_xCoord_yCoord
    · simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        xCoord_add, xCoord_smul]
      have hcx := orient2D_cramer_xCoord a b c p
      field_simp [hD]; linarith
    · simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        yCoord_add, yCoord_smul]
      have hcy := orient2D_cramer_yCoord a b c p
      field_simp [hD]; linarith
  intro i
  rw [← hp_eq, B.coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum]
  fin_cases i
  · exact hw₀
  · exact hw₁
  · exact hw₂

private lemma mem_interior_convexHull_of_cup_highAbove
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hPQ : IsHighAbove P Q)
    {a p c b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ P) (hp : p ∈ P) (hc : c ∈ P) (hb : b ∈ Q)
    (hap : xCoord a < xCoord p) (hpc : xCoord p < xCoord c)
    (hbelow : yCoord p < lineHeight a c (xCoord p)) :
    p ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hac : xCoord a < xCoord c := hap.trans hpc
  have ha_ne_c : a ≠ c := fun h ↦ hac.ne (congrArg xCoord h)
  have hp_ne_c : p ≠ c := fun h ↦ hpc.ne (congrArg xCoord h)
  have ha_ne_p : a ≠ p := fun h ↦ hap.ne (congrArg xCoord h)
  have hD : orient2D a c b < 0 :=
    orient2D_neg_of_below_lineHeight hac (hPQ.above_secant ha hc ha_ne_c hb)
  have hN₀ : orient2D p c b < 0 :=
    orient2D_neg_of_below_lineHeight hpc (hPQ.above_secant hp hc hp_ne_c hb)
  have hN₁ : orient2D a c p < 0 := orient2D_neg_of_below_lineHeight hac hbelow
  have hN₂ : orient2D a p b < 0 :=
    orient2D_neg_of_below_lineHeight hap (hPQ.above_secant ha hp ha_ne_p hb)
  exact mem_interior_convexHull_triple_of_barycentric hac hD.ne
    (div_pos_of_neg_of_neg hN₀ hD)
    (div_pos_of_neg_of_neg hN₁ hD)
    (div_pos_of_neg_of_neg hN₂ hD)

private lemma mem_interior_convexHull_of_cap_highAbove
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hPQ : IsHighAbove P Q)
    {a q c b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Q) (hq : q ∈ Q) (hc : c ∈ Q) (hb : b ∈ P)
    (haq : xCoord a < xCoord q) (hqc : xCoord q < xCoord c)
    (habove : lineHeight a c (xCoord q) < yCoord q) :
    q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hac : xCoord a < xCoord c := haq.trans hqc
  have ha_ne_c : a ≠ c := fun h ↦ hac.ne (congrArg xCoord h)
  have hq_ne_c : q ≠ c := fun h ↦ hqc.ne (congrArg xCoord h)
  have ha_ne_q : a ≠ q := fun h ↦ haq.ne (congrArg xCoord h)
  have hD : 0 < orient2D a c b :=
    orient2D_pos_of_above_lineHeight hac (hPQ.below_secant ha hc ha_ne_c hb)
  have hN₀ : 0 < orient2D q c b :=
    orient2D_pos_of_above_lineHeight hqc (hPQ.below_secant hq hc hq_ne_c hb)
  have hN₁ : 0 < orient2D a c q := orient2D_pos_of_above_lineHeight hac habove
  have hN₂ : 0 < orient2D a q b :=
    orient2D_pos_of_above_lineHeight haq (hPQ.below_secant ha hq ha_ne_q hb)
  exact mem_interior_convexHull_triple_of_barycentric hac hD.ne'
    (div_pos hN₀ hD) (div_pos hN₁ hD) (div_pos hN₂ hD)

/-! ### Upper/lower secant blockers and empty-heptagon induction -/

private def hasBelowBlocker (H T : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a ∈ T, ∃ c ∈ T, ∃ p ∈ H,
    xCoord a < xCoord p ∧ xCoord p < xCoord c ∧ yCoord p < lineHeight a c (xCoord p)

private def hasAboveBlocker (H T : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a ∈ T, ∃ c ∈ T, ∃ q ∈ H,
    xCoord a < xCoord q ∧ xCoord q < xCoord c ∧ lineHeight a c (xCoord q) < yCoord q

private lemma hasBelowBlocker_mono {H H' T T' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : H ⊆ H') (hT : T ⊆ T') (h : hasBelowBlocker H T) : hasBelowBlocker H' T' := by
  rcases h with ⟨a, ha, c, hc, p, hp, h1, h2, h3⟩
  exact ⟨a, hT ha, c, hT hc, p, hH hp, h1, h2, h3⟩

private lemma hasAboveBlocker_mono {H H' T T' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : H ⊆ H') (hT : T ⊆ T') (h : hasAboveBlocker H T) : hasAboveBlocker H' T' := by
  rcases h with ⟨a, ha, c, hc, q, hq, h1, h2, h3⟩
  exact ⟨a, hT ha, c, hT hc, q, hH hq, h1, h2, h3⟩

private lemma card_inter_lower_le_one_of_not_hasAboveBlocker
    {H₁ T : Finset (EuclideanSpace ℝ (Fin 2))} {ε K : ℝ}
    (hX₁ : HasDistinctXCoords H₁) (hε_pos : 0 < ε)
    (hε_lt : ∀ p ∈ H₁, ∀ q ∈ H₁, xCoord p < xCoord q → xCoord p + ε < xCoord q)
    (hDeep : IsDeepBelow H₁ (H₁.image (fun p ↦ p + mkPoint2 ε K)))
    (hnoAbove : ¬ hasAboveBlocker (H₁ ∪ H₁.image (fun p ↦ p + mkPoint2 ε K)) T) :
    (T ∩ H₁).card ≤ 1 := by
  have hHA : IsHighAbove (H₁.image (fun p ↦ p + mkPoint2 ε K)) H₁ := isDeepBelow_iff.mp hDeep
  by_contra hgt
  rcases Finset.one_lt_card.mp (by omega : 1 < (T ∩ H₁).card) with ⟨u, hu, v, hv, huv⟩
  rcases Finset.mem_inter.mp hu with ⟨huT, huH⟩
  rcases Finset.mem_inter.mp hv with ⟨hvT, hvH⟩
  apply hnoAbove
  rcases lt_or_gt_of_ne (hX₁.xCoord_ne_of_ne huH hvH huv) with hxuv | hxvu
  · refine ⟨u, huT, v, hvT, u + mkPoint2 ε K,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ huH), ?_, ?_, ?_⟩
    · simp only [xCoord_add, xCoord_mkPoint2]; linarith
    · simp only [xCoord_add, xCoord_mkPoint2]; exact hε_lt u huH v hvH hxuv
    · exact hHA.below_secant huH hvH huv (Finset.mem_image_of_mem _ huH)
  · refine ⟨v, hvT, u, huT, v + mkPoint2 ε K,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvH), ?_, ?_, ?_⟩
    · simp only [xCoord_add, xCoord_mkPoint2]; linarith
    · simp only [xCoord_add, xCoord_mkPoint2]; exact hε_lt v hvH u huH hxvu
    · exact hHA.below_secant hvH huH huv.symm (Finset.mem_image_of_mem _ hvH)

private lemma card_inter_upper_le_one_of_not_hasBelowBlocker
    {H₁ T : Finset (EuclideanSpace ℝ (Fin 2))} {ε K : ℝ}
    (hX₁ : HasDistinctXCoords H₁) (hε_pos : 0 < ε)
    (hε_lt : ∀ p ∈ H₁, ∀ q ∈ H₁, xCoord p < xCoord q → xCoord p + ε < xCoord q)
    (hDeep : IsDeepBelow H₁ (H₁.image (fun p ↦ p + mkPoint2 ε K)))
    (hnoBelow : ¬ hasBelowBlocker (H₁ ∪ H₁.image (fun p ↦ p + mkPoint2 ε K)) T) :
    (T ∩ H₁.image (fun p ↦ p + mkPoint2 ε K)).card ≤ 1 := by
  set H₂ := H₁.image (fun p ↦ p + mkPoint2 ε K)
  have hHA : IsHighAbove H₂ H₁ := isDeepBelow_iff.mp hDeep
  by_contra hgt
  rcases Finset.one_lt_card.mp (by omega : 1 < (T ∩ H₂).card) with ⟨u', hu', v', hv', huv'⟩
  rcases Finset.mem_inter.mp hu' with ⟨huT, huH₂⟩
  rcases Finset.mem_inter.mp hv' with ⟨hvT, hvH₂⟩
  rcases Finset.mem_image.mp huH₂ with ⟨u, huH₁, rfl⟩
  rcases Finset.mem_image.mp hvH₂ with ⟨v, hvH₁, rfl⟩
  have huv : u ≠ v := fun heq ↦ huv' (congrArg (· + mkPoint2 ε K) heq)
  apply hnoBelow
  rcases lt_or_gt_of_ne (hX₁.xCoord_ne_of_ne huH₁ hvH₁ huv) with hxuv | hxvu
  · refine ⟨u + mkPoint2 ε K, huT, v + mkPoint2 ε K, hvT, v,
      Finset.mem_union_left _ hvH₁, ?_, ?_, ?_⟩
    · simp only [xCoord_add, xCoord_mkPoint2]; exact hε_lt u huH₁ v hvH₁ hxuv
    · simp only [xCoord_add, xCoord_mkPoint2]; linarith
    · exact hHA.above_secant huH₂ hvH₂ huv' hvH₁
  · refine ⟨v + mkPoint2 ε K, hvT, u + mkPoint2 ε K, huT, u,
      Finset.mem_union_left _ huH₁, ?_, ?_, ?_⟩
    · simp only [xCoord_add, xCoord_mkPoint2]; exact hε_lt v hvH₁ u huH₁ hxvu
    · simp only [xCoord_add, xCoord_mkPoint2]; linarith
    · exact hHA.above_secant hvH₂ huH₂ huv'.symm huH₁

private lemma card_split_horton {H₁ H₂ T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint H₁ H₂) (hT : T ⊆ H₁ ∪ H₂) :
    T.card = (T ∩ H₁).card + (T ∩ H₂).card := by
  have hunion : T = (T ∩ H₁) ∪ (T ∩ H₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT]
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint
    (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)

private lemma card_le_two_of_no_blockers {n : ℕ} {H T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) (hTH : T ⊆ H)
    (hnoAbove : ¬ hasAboveBlocker H T) (hnoBelow : ¬ hasBelowBlocker H T) :
    T.card ≤ 2 := by
  cases hH with
  | zero p =>
    have hle := Finset.card_le_card hTH
    simp only [Finset.card_singleton] at hle; omega
  | @succ m H₁ ε K hH₁ hε_pos hε_lt hDeep =>
    have hdisj := disjoint_horton_halves (K := K) hε_pos hε_lt
    have h₁ := card_inter_lower_le_one_of_not_hasAboveBlocker
      hH₁.hasDistinctXCoords hε_pos hε_lt hDeep hnoAbove
    have h₂ := card_inter_upper_le_one_of_not_hasBelowBlocker
      hH₁.hasDistinctXCoords hε_pos hε_lt hDeep hnoBelow
    have hsplit := card_split_horton hdisj hTH
    omega

private lemma triple_subset_coe_of_mem {T : Finset (EuclideanSpace ℝ (Fin 2))}
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> simpa

private lemma card_le_three_of_interior_empty_of_not_hasBelowBlocker
    {n : ℕ} {H T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) (hTH : T ⊆ H)
    (hEmpty : ∀ h ∈ H, h ∉ interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))))
    (hnoBelow : ¬ hasBelowBlocker H T) :
    T.card ≤ 3 := by
  induction n generalizing H T with
  | zero =>
    rcases isHortonSet_zero_iff.mp hH with ⟨p, rfl⟩
    have hle := Finset.card_le_card hTH
    simp only [Finset.card_singleton] at hle; omega
  | succ n ih =>
    cases hH with
    | @succ _ H₁ ε K hH₁ hε_pos hε_lt hDeep =>
      set H₂ := H₁.image (fun p ↦ p + mkPoint2 ε K)
      have hHA : IsHighAbove H₂ H₁ := isDeepBelow_iff.mp hDeep
      have hdisj : Disjoint H₁ H₂ := disjoint_horton_halves (K := K) hε_pos hε_lt
      have hsplit : T.card = (T ∩ H₁).card + (T ∩ H₂).card := card_split_horton hdisj hTH
      have h₂_le : (T ∩ H₂).card ≤ 1 :=
        card_inter_upper_le_one_of_not_hasBelowBlocker
          hH₁.hasDistinctXCoords hε_pos hε_lt hDeep hnoBelow
      have hEmpty₁ : ∀ h ∈ H₁,
          h ∉ interior (convexHull ℝ ((T ∩ H₁ : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) :=
        fun h hh₁ hmem ↦ hEmpty h (Finset.mem_union_left _ hh₁)
          (interior_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hmem)
      have hnoBelow₁ : ¬ hasBelowBlocker H₁ (T ∩ H₁) :=
        fun hb ↦ hnoBelow
          (hasBelowBlocker_mono Finset.subset_union_left Finset.inter_subset_left hb)
      rcases (T ∩ H₂).eq_empty_or_nonempty with hT₂_empty | ⟨b, hb⟩
      · have hcard₂ : (T ∩ H₂).card = 0 := Finset.card_eq_zero.mpr hT₂_empty
        have h₁_le : (T ∩ H₁).card ≤ 3 := ih hH₁ Finset.inter_subset_right hEmpty₁ hnoBelow₁
        omega
      · rcases Finset.mem_inter.mp hb with ⟨hbT, hbH₂⟩
        have hnoAbove₁ : ¬ hasAboveBlocker H₁ (T ∩ H₁) := by
          rintro ⟨a, ha, c, hc, q, hq, haq, hqc, habove⟩
          rcases Finset.mem_inter.mp ha with ⟨haT, haH₁⟩
          rcases Finset.mem_inter.mp hc with ⟨hcT, hcH₁⟩
          exact hEmpty q (Finset.mem_union_left _ hq)
            (interior_mono (convexHull_mono (triple_subset_coe_of_mem haT hbT hcT))
              (mem_interior_convexHull_of_cap_highAbove hHA haH₁ hq hcH₁ hbH₂ haq hqc habove))
        have h₁_le : (T ∩ H₁).card ≤ 2 :=
          card_le_two_of_no_blockers hH₁ Finset.inter_subset_right hnoAbove₁ hnoBelow₁
        omega

private lemma card_le_three_of_interior_empty_of_not_hasAboveBlocker
    {n : ℕ} {H T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) (hTH : T ⊆ H)
    (hEmpty : ∀ h ∈ H, h ∉ interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))))
    (hnoAbove : ¬ hasAboveBlocker H T) :
    T.card ≤ 3 := by
  induction n generalizing H T with
  | zero =>
    rcases isHortonSet_zero_iff.mp hH with ⟨p, rfl⟩
    have hle := Finset.card_le_card hTH
    simp only [Finset.card_singleton] at hle; omega
  | succ n ih =>
    cases hH with
    | @succ _ H₁ ε K hH₁ hε_pos hε_lt hDeep =>
      set H₂ := H₁.image (fun p ↦ p + mkPoint2 ε K)
      have hHA : IsHighAbove H₂ H₁ := isDeepBelow_iff.mp hDeep
      have hH₂ : IsHortonSet n H₂ := hH₁.translate (mkPoint2 ε K)
      have hdisj : Disjoint H₁ H₂ := disjoint_horton_halves (K := K) hε_pos hε_lt
      have hsplit : T.card = (T ∩ H₁).card + (T ∩ H₂).card := card_split_horton hdisj hTH
      have h₁_le : (T ∩ H₁).card ≤ 1 :=
        card_inter_lower_le_one_of_not_hasAboveBlocker
          hH₁.hasDistinctXCoords hε_pos hε_lt hDeep hnoAbove
      have hEmpty₂ : ∀ h ∈ H₂,
          h ∉ interior (convexHull ℝ ((T ∩ H₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) :=
        fun h hh₂ hmem ↦ hEmpty h (Finset.mem_union_right _ hh₂)
          (interior_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hmem)
      have hnoAbove₂ : ¬ hasAboveBlocker H₂ (T ∩ H₂) :=
        fun ha ↦ hnoAbove
          (hasAboveBlocker_mono Finset.subset_union_right Finset.inter_subset_left ha)
      rcases (T ∩ H₁).eq_empty_or_nonempty with hT₁_empty | ⟨b, hb⟩
      · have hcard₁ : (T ∩ H₁).card = 0 := Finset.card_eq_zero.mpr hT₁_empty
        have h₂_le : (T ∩ H₂).card ≤ 3 := ih hH₂ Finset.inter_subset_right hEmpty₂ hnoAbove₂
        omega
      · rcases Finset.mem_inter.mp hb with ⟨hbT, hbH₁⟩
        have hnoBelow₂ : ¬ hasBelowBlocker H₂ (T ∩ H₂) := by
          rintro ⟨a, ha, c, hc, p, hp, hap, hpc, hbelow⟩
          rcases Finset.mem_inter.mp ha with ⟨haT, haH₂⟩
          rcases Finset.mem_inter.mp hc with ⟨hcT, hcH₂⟩
          exact hEmpty p (Finset.mem_union_right _ hp)
            (interior_mono (convexHull_mono (triple_subset_coe_of_mem haT hbT hcT))
              (mem_interior_convexHull_of_cup_highAbove hHA haH₂ hp hcH₂ hbH₁ hap hpc hbelow))
        have h₂_le : (T ∩ H₂).card ≤ 2 :=
          card_le_two_of_no_blockers hH₂ Finset.inter_subset_right hnoAbove₂ hnoBelow₂
        omega

/-- **Horton's theorem** (1983): every subset `S` of size at least `7` in a Horton set `H` contains
a point of `H` in the interior of `convexHull ℝ ↑S`. -/
theorem IsHortonSet.exists_mem_interior_convexHull_of_seven_le_card
    {n : ℕ} {H S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) (hSH : S ⊆ H) (hS : 7 ≤ S.card) :
    ∃ p ∈ H, p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  induction n generalizing H S with
  | zero =>
    rcases isHortonSet_zero_iff.mp hH with ⟨p₀, rfl⟩
    have hle := Finset.card_le_card hSH
    simp only [Finset.card_singleton] at hle; omega
  | succ n ih =>
    cases hH with
    | @succ _ H₁ ε K hH₁ hε_pos hε_lt hDeep =>
      set H₂ := H₁.image (fun p ↦ p + mkPoint2 ε K)
      have hHA : IsHighAbove H₂ H₁ := isDeepBelow_iff.mp hDeep
      have hH₂ : IsHortonSet n H₂ := hH₁.translate (mkPoint2 ε K)
      have hdisj : Disjoint H₁ H₂ := disjoint_horton_halves (K := K) hε_pos hε_lt
      have hsplit : S.card = (S ∩ H₁).card + (S ∩ H₂).card := card_split_horton hdisj hSH
      by_contra hEmpty; push Not at hEmpty
      rcases (S ∩ H₁).eq_empty_or_nonempty with hS₁_empty | ⟨b₁, hb₁⟩
      · have hcard₁ : (S ∩ H₁).card = 0 := Finset.card_eq_zero.mpr hS₁_empty
        have hcard₂ : 7 ≤ (S ∩ H₂).card := by omega
        rcases ih hH₂ Finset.inter_subset_right hcard₂ with ⟨p, hpH₂, hpInt⟩
        exact hEmpty p (Finset.mem_union_right _ hpH₂)
          (interior_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hpInt)
      · rcases (S ∩ H₂).eq_empty_or_nonempty with hS₂_empty | ⟨b₂, hb₂⟩
        · have hcard₂ : (S ∩ H₂).card = 0 := Finset.card_eq_zero.mpr hS₂_empty
          have hcard₁ : 7 ≤ (S ∩ H₁).card := by omega
          rcases ih hH₁ Finset.inter_subset_right hcard₁ with ⟨p, hpH₁, hpInt⟩
          exact hEmpty p (Finset.mem_union_left _ hpH₁)
            (interior_mono
              (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hpInt)
        · have hfour : 4 ≤ (S ∩ H₂).card ∨ 4 ≤ (S ∩ H₁).card := by omega
          rcases hfour with h₄₂ | h₄₁
          · have hEmpty₂ : ∀ h ∈ H₂, h ∉ interior
                (convexHull ℝ ((S ∩ H₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) :=
              fun h hh₂ hmem ↦ hEmpty h (Finset.mem_union_right _ hh₂)
                (interior_mono
                  (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hmem)
            have hBelow : hasBelowBlocker H₂ (S ∩ H₂) := by
              by_contra hnoBelow
              have hle := card_le_three_of_interior_empty_of_not_hasBelowBlocker
                hH₂ Finset.inter_subset_right hEmpty₂ hnoBelow
              omega
            rcases hBelow with ⟨a, ha, c, hc, p, hpH₂, hap, hpc, hbelow⟩
            rcases Finset.mem_inter.mp ha with ⟨haS, haH₂⟩
            rcases Finset.mem_inter.mp hc with ⟨hcS, hcH₂⟩
            rcases Finset.mem_inter.mp hb₁ with ⟨hb₁S, hb₁H₁⟩
            exact hEmpty p (Finset.mem_union_right _ hpH₂)
              (interior_mono (convexHull_mono (triple_subset_coe_of_mem haS hb₁S hcS))
                (mem_interior_convexHull_of_cup_highAbove hHA haH₂ hpH₂ hcH₂ hb₁H₁ hap hpc hbelow))
          · have hEmpty₁ : ∀ h ∈ H₁, h ∉ interior
                (convexHull ℝ ((S ∩ H₁ : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) :=
              fun h hh₁ hmem ↦ hEmpty h (Finset.mem_union_left _ hh₁)
                (interior_mono
                  (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hmem)
            have hAbove : hasAboveBlocker H₁ (S ∩ H₁) := by
              by_contra hnoAbove
              have hle := card_le_three_of_interior_empty_of_not_hasAboveBlocker
                hH₁ Finset.inter_subset_right hEmpty₁ hnoAbove
              omega
            rcases hAbove with ⟨a, ha, c, hc, q, hqH₁, haq, hqc, habove⟩
            rcases Finset.mem_inter.mp ha with ⟨haS, haH₁⟩
            rcases Finset.mem_inter.mp hc with ⟨hcS, hcH₁⟩
            rcases Finset.mem_inter.mp hb₂ with ⟨hb₂S, hb₂H₂⟩
            exact hEmpty q (Finset.mem_union_left _ hqH₁)
              (interior_mono (convexHull_mono (triple_subset_coe_of_mem haS hb₂S hcS))
                (mem_interior_convexHull_of_cap_highAbove hHA haH₁ hqH₁ hcH₁ hb₂H₂ haq hqc habove))

/-- Every 7-element subset `S` of a Horton set `H` contains a point of `H` in the interior of
`convexHull ℝ ↑S`. -/
theorem IsHortonSet.exists_mem_interior_convexHull_of_card_eq_seven
    {n : ℕ} {H S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) (hSH : S ⊆ H) (hS : S.card = 7) :
    ∃ p ∈ H, p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
  hH.exists_mem_interior_convexHull_of_seven_le_card hSH (by omega)

/-- Every 7-element subset `S` of `hortonSet n` contains a point of `hortonSet n` in the interior
of `convexHull ℝ ↑S`. -/
theorem hortonSet_exists_mem_interior_convexHull_of_card_eq_seven
    {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hSH : S ⊆ hortonSet n) (hS : S.card = 7) :
    ∃ p ∈ hortonSet n, p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (isHortonSet_hortonSet n).exists_mem_interior_convexHull_of_card_eq_seven hSH hS

/-! ### Absence of `k`-holes for `k ≥ 7` in Horton sets -/

private lemma exists_sdiff_combo_of_mem_convexHull_ne
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} {p z : EuclideanSpace ℝ (Fin 2)}
    (hpQ : p ∈ Q) (hz : z ∈ convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2)))) (hzp : z ≠ p) :
    ∃ (b : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      0 < b ∧ y ∈ convexHull ℝ ((Q : Set (EuclideanSpace ℝ (Fin 2))) \ {p}) ∧
        z - p = b • (y - p) := by
  classical
  obtain ⟨w, hw0, hw1, hwsum⟩ := Finset.mem_convexHull'.mp hz
  set b := ∑ q ∈ Q.erase p, w q
  have hwp_add : w p + b = 1 := by
    simpa [b] using Finset.add_sum_erase Q w hpQ ▸ hw1
  have hb_pos : 0 < b := by
    have hb_nn : 0 ≤ b := Finset.sum_nonneg fun q hq ↦ hw0 q (Finset.mem_of_mem_erase hq)
    rcases hb_nn.eq_or_lt with hbz | hb_pos
    · exfalso; apply hzp
      have hzero : ∀ q ∈ Q.erase p, w q = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
          hw0 q (Finset.mem_of_mem_erase hq)).mp hbz.symm
      have hwp1 : w p = 1 := by linarith
      have hsum_erase : ∑ q ∈ Q.erase p, w q • q = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by simp [hzero q hq]
      have hsplit := Finset.add_sum_erase Q (fun q ↦ w q • q) hpQ
      rw [hwsum, hsum_erase, add_zero, hwp1, one_smul] at hsplit
      exact hsplit.symm
    · exact hb_pos
  let y : EuclideanSpace ℝ (Fin 2) := ∑ q ∈ Q.erase p, (w q / b) • q
  have hy_mem : y ∈ convexHull ℝ ((Q : Set (EuclideanSpace ℝ (Fin 2))) \ {p}) := by
    have hnn : ∀ q ∈ Q.erase p, 0 ≤ w q / b :=
      fun q hq ↦ div_nonneg (hw0 q (Finset.mem_of_mem_erase hq)) hb_pos.le
    have hsum1 : ∑ q ∈ Q.erase p, w q / b = 1 := by
      rw [← Finset.sum_div]; exact div_self hb_pos.ne'
    exact (convex_convexHull ℝ _).sum_mem hnn hsum1 fun q hq ↦
      subset_convexHull ℝ _ ⟨Finset.mem_of_mem_erase hq, (Finset.mem_erase.mp hq).1⟩
  have hby : b • y = ∑ q ∈ Q.erase p, w q • q := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']
  refine ⟨b, y, hb_pos, hy_mem, ?_⟩
  have hsplit := Finset.add_sum_erase Q (fun q ↦ w q • q) hpQ
  rw [← hby, hwsum] at hsplit
  have hwp_eq : w p = 1 - b := by linarith
  calc
    z - p = (w p • p + b • y) - p := by rw [hsplit]
    _ = ((1 - b) • p + b • y) - p := by rw [hwp_eq]
    _ = b • (y - p) := by module

/-- No member `p ∈ Q` of a finite planar point set `Q` in convex position can lie in the interior
of `convexHull ℝ ↑Q`. -/
theorem not_mem_interior_convexHull_of_isInConvexPosition
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition Q)
    {p : EuclideanSpace ℝ (Fin 2)} (hpQ : p ∈ Q) :
    p ∉ interior (convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro hp_int
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
  let v : EuclideanSpace ℝ (Fin 2) := mkPoint2 1 0
  let ε : ℝ := δ / (2 * (‖v‖ + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_norm : ‖ε • v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hden : 0 < 2 * (‖v‖ + 1) := by positivity
    change δ / (2 * (‖v‖ + 1)) * ‖v‖ < δ
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg v]
  have hz₁_mem : p + ε • v ∈ convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hε_norm
  have hz₂_mem : p - ε • v ∈ convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hε_norm
  have hz₁_ne : p + ε • v ≠ p := by
    intro heq; have hx := congrArg xCoord heq
    simp only [v, xCoord_add, xCoord_smul, xCoord_mkPoint2, mul_one] at hx; linarith
  have hz₂_ne : p - ε • v ≠ p := by
    intro heq; have hx := congrArg xCoord heq
    simp only [v, xCoord_sub, xCoord_smul, xCoord_mkPoint2, mul_one] at hx; linarith
  obtain ⟨b₁, y₁, hb₁, hy₁, heq₁⟩ := exists_sdiff_combo_of_mem_convexHull_ne hpQ hz₁_mem hz₁_ne
  obtain ⟨b₂, y₂, hb₂, hy₂, heq₂⟩ := exists_sdiff_combo_of_mem_convexHull_ne hpQ hz₂_mem hz₂_ne
  have hsum_pos : 0 < b₁ + b₂ := add_pos hb₁ hb₂
  have hp_combo : (b₁ / (b₁ + b₂)) • y₁ + (b₂ / (b₁ + b₂)) • y₂ = p := by
    have h₁ : b₁ • (y₁ - p) = ε • v := by rw [← heq₁]; abel
    have h₂ : b₂ • (y₂ - p) = -(ε • v) := by rw [← heq₂]; abel
    have hzero : b₁ • (y₁ - p) + b₂ • (y₂ - p) = 0 := by rw [h₁, h₂, add_neg_cancel]
    apply ext_xCoord_yCoord
    · have hx0 := congrArg xCoord hzero
      simp only [xCoord_add, xCoord_smul, xCoord_sub, xCoord_zero] at hx0
      simp only [xCoord_add, xCoord_smul]
      field_simp [hsum_pos.ne']
      linarith
    · have hy0 := congrArg yCoord hzero
      simp only [yCoord_add, yCoord_smul, yCoord_sub, yCoord_zero] at hy0
      simp only [yCoord_add, yCoord_smul]
      field_simp [hsum_pos.ne']
      linarith
  have hp_in_sdiff : p ∈ convexHull ℝ ((Q : Set (EuclideanSpace ℝ (Fin 2))) \ {p}) :=
    hp_combo ▸ convex_convexHull ℝ _ hy₁ hy₂ (div_nonneg hb₁.le hsum_pos.le)
      (div_nonneg hb₂.le hsum_pos.le) (by field_simp [hsum_pos.ne'])
  exact isInConvexPosition_iff.mp hconv p hpQ hp_in_sdiff

/-- **Horton's empty-heptagon theorem**: no Horton set `H` contains a `k`-hole for any `k ≥ 7`. -/
theorem IsHortonSet.not_isKHoleIn_of_seven_le {n k : ℕ}
    {H Q : Finset (EuclideanSpace ℝ (Fin 2))} (hH : IsHortonSet n H) (hk : 7 ≤ k) :
    ¬ IsKHoleIn k H Q := by
  intro hQ
  obtain ⟨p, hpH, hp_int⟩ :=
    hH.exists_mem_interior_convexHull_of_seven_le_card hQ.subset_ambient (hQ.card_eq ▸ hk)
  have hpQ : p ∈ Q := hQ.isIslandIn.mem_of_mem_convexHull hpH (interior_subset hp_int)
  exact not_mem_interior_convexHull_of_isInConvexPosition hQ.isInConvexPosition hpQ hp_int

/-- For every `n : ℕ` and `k ≥ 7`, the canonical Horton set `hortonSet n` contains no `k`-hole. -/
theorem hortonSet_not_exists_isKHoleIn_of_seven_le {n k : ℕ} (hk : 7 ≤ k) :
    ¬ ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), IsKHoleIn k (hortonSet n) Q :=
  fun ⟨_, hQ⟩ ↦ (isHortonSet_hortonSet n).not_isKHoleIn_of_seven_le hk hQ

end EuclideanGeometry
