module

public import PaperLib.Analysis.Normed.MStructureExtreme

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite Ball-Intersection Property for Double Annihilators

By the geometric Hahn--Banach separation theorem in a finite product space, any finite family of
bidual balls centered at `J_Y (x i)` that all contain a common element `b ∈ Z⊥⊥` already
intersects `Z` up to an arbitrarily small enlargement `δ > 0` of every radius.

## Main declarations

* `Submodule.exists_mem_norm_sub_lt_of_doubleOrthogonal`: finite ball-intersection theorem for the
  double continuous annihilator `Z.doubleOrthogonal` of a real linear subspace `Z ≤ Y`, proved
  strictly under standard Lean axioms.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Submodule

/-- Finite Helly/Goldstine ball-intersection theorem for `Z.doubleOrthogonal`: if a finite
family of bidual closed balls centered at `NormedSpace.inclusionInDoubleDual ℝ Y (x i)` of radii
`r i ≥ 0` shares a point `b ∈ Z.doubleOrthogonal`, then for any `δ > 0` there exists `z ∈ Z`
with `‖x i - z‖ < r i + δ` for every `i`. -/
theorem exists_mem_norm_sub_lt_of_doubleOrthogonal
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Z : Submodule ℝ Y) {ι : Type*} [Finite ι]
    (x : ι → Y) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (b : StrongDual ℝ (StrongDual ℝ Y)) (hb : b ∈ Z.doubleOrthogonal)
    (hball : ∀ i, ‖NormedSpace.inclusionInDoubleDual ℝ Y (x i) + b‖ ≤ r i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ Z, ∀ i, ‖x i - z‖ < r i + δ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | _
  · exact ⟨0, Z.zero_mem, fun i ↦ IsEmpty.elim hι i⟩
  by_contra hnot
  let U : Set (ι → Y) := {w : ι → Y | ∀ i, ‖w i‖ < r i + δ}
  have hU_zero : (0 : ι → Y) ∈ U := fun i ↦ by
    simpa only [Pi.zero_apply, norm_zero] using add_pos_of_nonneg_of_pos (hr i) hδ
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : ι, (fun w : ι → Y ↦ w i) ⁻¹' Metric.ball (0 : Y) (r i + δ) := by
      ext w
      simp [U, Metric.mem_ball, dist_zero_right]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (continuous_apply i)
  have hU_conv : Convex ℝ U := by
    rw [convex_iff_forall_pos]
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab i
    calc ‖(a • w₁ + b • w₂) i‖ = ‖a • w₁ i + b • w₂ i‖ := rfl
      _ ≤ ‖a • w₁ i‖ + ‖b • w₂ i‖ := norm_add_le _ _
      _ = a * ‖w₁ i‖ + b * ‖w₂ i‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
      _ < a * (r i + δ) + b * (r i + δ) :=
        add_lt_add (mul_lt_mul_of_pos_left (hw₁ i) ha) (mul_lt_mul_of_pos_left (hw₂ i) hb)
      _ = r i + δ := by rw [← add_mul, hab, one_mul]
  let K : Set (ι → Y) := {w : ι → Y | ∃ z ∈ Z, w = fun i ↦ z - x i}
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    refine ⟨a • z₁ + b • z₂, Z.add_mem (Z.smul_mem a hz₁) (Z.smul_mem b hz₂), ?_⟩
    ext i
    have hsub : (a + b) • x i = x i := by rw [hab, one_smul]
    calc (a • (fun j ↦ z₁ - x j) + b • (fun j ↦ z₂ - x j)) i
        = a • (z₁ - x i) + b • (z₂ - x i) := rfl
      _ = (a • z₁ + b • z₂) - (a + b) • x i := by module
      _ = (a • z₁ + b • z₂) - x i := by rw [hsub]
  have hdisj : Disjoint U K := by
    rw [Set.disjoint_left]
    rintro w hwU ⟨z, hz, rfl⟩
    exact hnot ⟨z, hz, fun i ↦ by simpa only [norm_sub_rev] using hwU i⟩
  obtain ⟨Φ, c, hU_lt, hK_ge⟩ := geometric_hahn_banach_open hU_conv hU_open hK_conv hdisj
  have hc_pos : 0 < c := by simpa only [map_zero] using hU_lt 0 hU_zero
  let f : ι → StrongDual ℝ Y := fun i ↦
    { toFun := fun y ↦ Φ (Pi.single i y)
      map_add' := fun y₁ y₂ ↦ by rw [Pi.single_add, map_add]
      map_smul' := fun a y ↦ by rw [Pi.single_smul, map_smul, RingHom.id_apply]
      cont := Φ.continuous.comp (continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same]; exact continuous_id
        · simp only [Pi.single_eq_of_ne hji]; exact continuous_const) }
  have hΦ_eq (w : ι → Y) : Φ w = ∑ i, f i (w i) := by
    have hw : w = ∑ i, Pi.single i (w i) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    rfl
  have hsum_ann : (∑ i, f i) ∈ Z.orthogonalBilin (topDualPairing ℝ Y).flip := by
    rw [Submodule.mem_orthogonalBilin]
    intro z hz
    change (∑ i, f i) z = 0
    by_contra hnz
    let s : ℝ := (∑ i, f i) z
    let t : ℝ := (c - 1 + ∑ i, f i (x i)) / s
    have hmem : (fun i ↦ t • z - x i) ∈ K := ⟨t • z, Z.smul_mem t hz, rfl⟩
    have hle := hK_ge _ hmem
    rw [hΦ_eq] at hle
    simp only [map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hle
    have hsum_z : ∑ i, f i z = s := by simp [s]
    rw [hsum_z] at hle
    change c ≤ t * s - ∑ i, f i (x i) at hle
    dsimp only [t] at hle
    rw [div_mul_cancel₀ _ hnz] at hle
    linarith
  have hb_sum : ∑ i, b (f i) = 0 := by
    have hb0 : b (∑ i, f i) = 0 :=
      (Z.mem_doubleOrthogonal_iff b).mp hb (∑ i, f i)
        (Submodule.mem_orthogonalBilin.mp hsum_ann)
    simpa only [map_sum] using hb0
  let S : ℝ := ∑ i, (r i + δ) * ‖f i‖
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (add_pos_of_nonneg_of_pos (hr i) hδ).le (norm_nonneg _)
  have hS_approx : ∀ a : ℝ, 0 < a → a < 1 / 2 → (1 - a) ^ 2 * S ≤ c := by
    intro a ha0 ha12
    let ε' : ℝ := 1 - a
    have hε'_pos : 0 < ε' := by linarith
    have hε'_lt : ε' < 1 := by linarith
    have hy_ex : ∀ i : ι, ∃ y : Y, ‖y‖ < r i + δ ∧ ε' ^ 2 * (r i + δ) * ‖f i‖ ≤ f i y := by
      intro i
      by_cases hfi : f i = 0
      · refine ⟨0, ?_, ?_⟩
        · simpa only [norm_zero] using add_pos_of_nonneg_of_pos (hr i) hδ
        · simp [hfi]
      · have hfn_pos : 0 < ‖f i‖ := norm_pos_iff.mpr hfi
        have hu_ex : ∃ u : Y, ‖u‖ ≤ 1 ∧ ε' * ‖f i‖ < ‖f i u‖ := by
          by_contra hno
          push Not at hno
          have hbound : ‖f i‖ ≤ ε' * ‖f i‖ := by
            refine (f i).opNorm_le_bound (mul_nonneg hε'_pos.le hfn_pos.le) fun u ↦ ?_
            by_cases hu0 : u = 0
            · simp [hu0]
            · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
              have hu1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
                  inv_mul_cancel₀ hu_pos.ne']
              have hle := hno (‖u‖⁻¹ • u) hu1
              rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
                inv_mul_le_iff₀ hu_pos] at hle
              linarith
          have hlt : ε' * ‖f i‖ < 1 * ‖f i‖ := mul_lt_mul_of_pos_right hε'_lt hfn_pos
          linarith
        obtain ⟨u, hu1, hfu⟩ := hu_ex
        let u' : Y := if 0 ≤ f i u then u else -u
        have hu'1 : ‖u'‖ ≤ 1 := by
          dsimp only [u']
          split_ifs <;> simpa [norm_neg] using hu1
        have hfu' : ε' * ‖f i‖ < f i u' := by
          dsimp only [u']
          split_ifs with hs
          · rwa [Real.norm_of_nonneg hs] at hfu
          · rw [map_neg]
            rwa [Real.norm_of_nonpos (le_of_not_ge hs)] at hfu
        have hri_pos : 0 < r i + δ := add_pos_of_nonneg_of_pos (hr i) hδ
        refine ⟨(ε' * (r i + δ)) • u', ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε'_pos.le hri_pos.le)]
          calc ε' * (r i + δ) * ‖u'‖ ≤ ε' * (r i + δ) * 1 :=
                mul_le_mul_of_nonneg_left hu'1 (mul_nonneg hε'_pos.le hri_pos.le)
            _ = ε' * (r i + δ) := mul_one _
            _ < 1 * (r i + δ) := mul_lt_mul_of_pos_right hε'_lt hri_pos
            _ = r i + δ := one_mul _
        · rw [map_smul, smul_eq_mul]
          calc ε' ^ 2 * (r i + δ) * ‖f i‖
              = (ε' * (r i + δ)) * (ε' * ‖f i‖) := by ring
            _ ≤ (ε' * (r i + δ)) * f i u' :=
                mul_le_mul_of_nonneg_left hfu'.le (mul_nonneg hε'_pos.le hri_pos.le)
    choose y hy_norm hy_val using hy_ex
    have hy_mem : y ∈ U := hy_norm
    have hΦy : Φ y < c := hU_lt y hy_mem
    rw [hΦ_eq] at hΦy
    calc ε' ^ 2 * S = ∑ i, ε' ^ 2 * (r i + δ) * ‖f i‖ := by
          simp only [S, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, f i (y i) := Finset.sum_le_sum fun i _ ↦ hy_val i
      _ ≤ c := hΦy.le
  have hsum_le_c : S ≤ c := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let a : ℝ := min (1 / 4) (η / (2 * (S + 1)))
    have ha0 : 0 < a := lt_min (by norm_num) (div_pos hη (by linarith))
    have ha12 : a < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ha_le : a ≤ η / (2 * (S + 1)) := min_le_right _ _
    have h1 : (1 - 2 * a) * S ≤ (1 - a) ^ 2 * S := by
      nlinarith [sq_nonneg a]
    have h2 : (1 - a) ^ 2 * S ≤ c := hS_approx a ha0 ha12
    have h3 : 2 * a * S ≤ η := by
      have hS1 : 0 < S + 1 := by linarith
      calc 2 * a * S ≤ 2 * (η / (2 * (S + 1))) * S := by gcongr
        _ = η * (S / (S + 1)) := by field_simp
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one hS1).mpr (by linarith)) hη.le
        _ = η := mul_one _
    linarith
  have h0K : (fun i ↦ -x i) ∈ K := ⟨0, Z.zero_mem, funext fun i ↦ (zero_sub (x i)).symm⟩
  have hc_le : c ≤ ∑ i, r i * ‖f i‖ := by
    have hle := hK_ge _ h0K
    rw [hΦ_eq] at hle
    calc c ≤ ∑ i, f i (-x i) := hle
      _ = -∑ i, f i (x i) := by simp only [map_neg, Finset.sum_neg_distrib]
      _ = -∑ i, (NormedSpace.inclusionInDoubleDual ℝ Y (x i) + b) (f i) := by
          simp only [add_apply, NormedSpace.dual_def, Finset.sum_add_distrib,
            hb_sum, add_zero]
      _ = ∑ i, -((NormedSpace.inclusionInDoubleDual ℝ Y (x i) + b) (f i)) := by
          rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i, ‖(NormedSpace.inclusionInDoubleDual ℝ Y (x i) + b) (f i)‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact neg_le_abs _
      _ ≤ ∑ i, ‖NormedSpace.inclusionInDoubleDual ℝ Y (x i) + b‖ * ‖f i‖ :=
          Finset.sum_le_sum fun i _ ↦
            (NormedSpace.inclusionInDoubleDual ℝ Y (x i) + b).le_opNorm _
      _ ≤ ∑ i, r i * ‖f i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hball i) (norm_nonneg _)
  have hδ_sum : δ * ∑ i, ‖f i‖ ≤ 0 := by
    have hle : S ≤ ∑ i, r i * ‖f i‖ := hsum_le_c.trans hc_le
    have hsplit : S = (∑ i, r i * ‖f i‖) + δ * ∑ i, ‖f i‖ := by
      simp only [S]
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hsum_zero : ∑ i, ‖f i‖ ≤ 0 := nonpos_of_mul_nonpos_right hδ_sum hδ
  have hf_norm_zero : ∀ i, ‖f i‖ = 0 := fun i ↦
    le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)).trans hsum_zero)
      (norm_nonneg _)
  have h_rhs_zero : ∑ i, r i * ‖f i‖ = 0 := by simp [hf_norm_zero]
  linarith

end Submodule
