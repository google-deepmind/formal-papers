module

public import PaperLib.Geometry.Convex.MixedVolume.Basic
public import PaperLib.Geometry.Convex.MixedVolume.Polynomial
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Geometry.Convex.Blaschke

/-!
# Polytope Facet Recursion, Monotonicity, and Witnesses for Mixed Volumes

Builds on `PaperLib.Geometry.Convex.MixedVolume.Basic` and
`PaperLib.Geometry.Convex.MixedVolume.Polynomial` (re-exporting Minkowski's polynomial theorem,
two-body binomial expansion, diagonal normalization, multilinearity, and nonnegativity) to prove
the polytope facet recursion formulas
(`Convex.mixedVolumePair_one_polytope_eq_sum_innerSupportFun_mul_facetShadow`,
`Convex.mixedVolume_polytope_eq_sum_innerSupportFun_mul_facet`), monotonicity in single and all
slots (`Convex.mixedVolume_mono`, `Convex.mixedVolume_mono_forall`), and explicit low-dimensional
witnesses (`Convex.mixedVolume_fin_zero_elim0`, `Convex.mixedVolume_Icc_fin_one`,
`Convex.mixedVolumePair_one_rectangle_fin_two`).

## Main declarations

- `Convex.mixedVolumePair_one_polytope_eq_sum_innerSupportFun_mul_facetShadow`,
  `Convex.mixedVolume_polytope_eq_sum_innerSupportFun_mul_facet`
- `Convex.mixedVolume_mono`, `Convex.mixedVolume_mono_forall`
- `Convex.mixedVolume_fin_zero_elim0`, `Convex.mixedVolume_Icc_fin_one`,
  `Convex.mixedVolumePair_one_rectangle_fin_two`
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Continuity and linear-coefficient helpers -/

private lemma continuous_mixedVolumePair_one_right {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    Continuous (fun Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) ↦
      mixedVolumePair 1 (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hpi : Continuous (fun Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) ↦
      fun i : Fin (n + 1) ↦ if (i : ℕ) < 1 then K else Q) :=
    continuous_pi fun i ↦ by
      by_cases hi : (i : ℕ) < 1
      · simpa [hi] using continuous_const
      · simpa [hi] using continuous_id'
  refine (continuous_mixedVolume.comp hpi).congr fun Q ↦ ?_
  dsimp only [Function.comp_apply]; rw [mixedVolumePair_def]
  congr 1; funext i; by_cases hi : (i : ℕ) < 1 <;> simp [hi]

private lemma continuous_mixedVolumePair_one_left {n : ℕ}
    (Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    Continuous (fun K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) ↦
      mixedVolumePair 1 (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hpi : Continuous (fun K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) ↦
      fun i : Fin (n + 1) ↦ if (i : ℕ) < 1 then K else Q) :=
    continuous_pi fun i ↦ by
      by_cases hi : (i : ℕ) < 1
      · simpa [hi] using continuous_id'
      · simpa [hi] using continuous_const
  refine (continuous_mixedVolume.comp hpi).congr fun K ↦ ?_
  dsimp only [Function.comp_apply]; rw [mixedVolumePair_def]
  congr 1; funext i; by_cases hi : (i : ℕ) < 1 <;> simp [hi]

private lemma poly_linear_coeff_le_of_upper {n : ℕ} (a : Fin (n + 2) → ℝ) (b : ℝ)
    (hupper : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ,
      ((∑ k : Fin (n + 2), a k * t ^ (k : ℕ)) - a 0) / t ≤ b + ε) :
    a ⟨1, by omega⟩ ≤ b := by
  by_contra hlt; push Not at hlt
  have hε : 0 < (a ⟨1, by omega⟩ - b) / 2 := by linarith
  obtain ⟨δ, hδ, hup⟩ := hupper ((a ⟨1, by omega⟩ - b) / 2) hε
  let g : ℝ → ℝ := fun t ↦ a ⟨1, by omega⟩ + ∑ k : Fin n, a k.succ.succ * t ^ ((k : ℕ) + 1)
  have hpoly : ∀ t : ℝ, t ≠ 0 →
      ((∑ k : Fin (n + 2), a k * t ^ (k : ℕ)) - a 0) / t = g t := fun t ht ↦ by
    have hsplit : ∑ k : Fin (n + 2), a k * t ^ (k : ℕ) =
        a 0 + (a ⟨1, by omega⟩ * t + ∑ k : Fin n, a k.succ.succ * t ^ ((k : ℕ) + 2)) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, zero_add, pow_one]; rfl
    rw [hsplit, add_sub_cancel_left, add_div, mul_div_cancel_right₀ _ ht, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ ht]
  have hrem : Tendsto (fun t : ℝ ↦
      ((∑ k : Fin (n + 2), a k * t ^ (k : ℕ)) - a 0) / t) (𝓝[>] 0) (𝓝 (a ⟨1, by omega⟩)) := by
    have hcont : Continuous g := by fun_prop
    refine ((show g 0 = a ⟨1, by omega⟩ by simp [g]) ▸
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hpoly t (ne_of_gt ht)).symm
  obtain ⟨η, hη, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrem ((a ⟨1, by omega⟩ - b) / 2) hε
  let t₀ : ℝ := min (δ / 2) (η / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (half_pos hη)
  have h1 := hup t₀ ⟨ht₀_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hnear ht₀_pos (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hη)))).1
  linarith

/-! ### Polytope facet recursion formulas -/

private lemma mixedVolumePair_one_le_sum_facetShadow {n : ℕ}
    (P Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (h0P : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (P : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0Q : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (U : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ Q.innerSupportFun u}) :
    mixedVolumePair 1 (P : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, P.innerSupportFun u *
        volume.real (facetShadow u (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let a : Fin (n + 2) → ℝ := fun k ↦
    ((n + 1).choose (k : ℕ) : ℝ) * mixedVolumePair (k : ℕ) (P : Set E) (Q : Set E)
  have hpoly : ∀ t : ℝ, 0 ≤ t →
      volume.real ((Q + t • P : ConvexBody E) : Set E) =
      ∑ k : Fin (n + 2), a k * t ^ (k : ℕ) := fun t ht ↦ by
    rw [show Q + t • P = t • P + (1 : ℝ) • Q by rw [one_smul]; exact add_comm Q (t • P),
      volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair P Q ht zero_le_one,
      Fin.sum_univ_eq_sum_range (fun k ↦ ((n + 1).choose k : ℝ) *
        mixedVolumePair k (P : Set E) (Q : Set E) * t ^ k)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one]; ring
  have ha0 : a 0 = volume.real (Q : Set E) := by
    simp only [a, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact mixedVolumePair_zero P Q
  have hle : a ⟨1, by omega⟩ ≤
      ∑ u ∈ U, P.innerSupportFun u * volume.real (facetShadow u (Q : Set E)) := by
    refine poly_linear_coeff_le_of_upper a _ fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hup⟩ := volumeReal_add_smul_upper Q h0Q U hU_unit hU_rep P h0P hε
    exact ⟨δ, hδ, fun t ht ↦ by rw [← hpoly t ht.1.le, ha0]; exact hup t ht⟩
  have ha1 : a ⟨1, by omega⟩ = ((n + 1 : ℝ)) * mixedVolumePair 1 (P : Set E) (Q : Set E) := by
    simp [a, Nat.choose_one_right]
  rw [ha1] at hle
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  calc mixedVolumePair 1 (P : Set E) (Q : Set E)
      = ((n + 1 : ℝ))⁻¹ * (((n + 1 : ℝ)) * mixedVolumePair 1 (P : Set E) (Q : Set E)) := by
        rw [inv_mul_cancel_left₀ hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

private lemma mixedVolumePair_one_eq_sum_facetShadow_of_common_hrep {n : ℕ}
    (P Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (h0P : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (P : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0Q : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (U : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : ((P + Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ (P + Q).innerSupportFun u}) :
    mixedVolumePair 1 (P : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, P.innerSupportFun u *
        volume.real (facetShadow u (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let pair : Fin 2 → ConvexBody E := ![P, Q]
  have hsum_pair : (∑ j : Fin 2, pair j : ConvexBody E) = P + Q := by rw [Fin.sum_univ_two]; rfl
  have h0sum : (0 : E) ∈ interior ((∑ j : Fin 2, pair j : ConvexBody E) : Set E) := by
    rw [hsum_pair]; exact zero_mem_interior_add_convexBody h0P (interior_subset h0Q)
  have hs_eq : ∀ s : ℝ, 0 < s →
      mixedVolumePair 1 (P : Set E) ((s • P + Q : ConvexBody E) : Set E) =
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, P.innerSupportFun u *
        volume.real (facetShadow u ((s • P + Q : ConvexBody E) : Set E)) := by
    intro s hs
    let Qs : ConvexBody E := s • P + Q
    have h0Qs : (0 : E) ∈ interior (Qs : Set E) :=
      zero_mem_interior_add_convexBody (zero_mem_interior_smul_convexBody h0P hs)
        (interior_subset h0Q)
    have hQs_rep : (Qs : Set E) = {x | ∀ u ∈ U, ⟪x, u⟫ ≤ Qs.innerSupportFun u} := by
      have h := hrep_sum_smul_of_hrep_sum pair h0sum U hU_unit (hsum_pair.symm ▸ hU_rep)
        (c := ![s, 1]) (fun j ↦ by fin_cases j <;> [exact hs.le; exact zero_le_one])
      rwa [show (∑ j : Fin 2, (![s, 1] j) • pair j : ConvexBody E) = Qs by
        rw [Fin.sum_univ_two]; simp [pair, Qs]] at h
    have hleP := mixedVolumePair_one_le_sum_facetShadow P Qs h0P h0Qs U hU_unit hQs_rep
    have hleQ := mixedVolumePair_one_le_sum_facetShadow Q Qs h0Q h0Qs U hU_unit hQs_rep
    have heuler : s * mixedVolumePair 1 (P : Set E) (Qs : Set E) +
        mixedVolumePair 1 (Q : Set E) (Qs : Set E) = volume.real (Qs : Set E) := by
      let M : Fin (n + 1) → ConvexBody E := fun _ ↦ Qs
      have hpair : ∀ A : ConvexBody E, mixedVolumePair 1 (A : Set E) (Qs : Set E) =
          mixedVolume (Function.update (fun j ↦ (M j : Set E)) 0 (A : Set E)) := fun A ↦ by
        rw [mixedVolumePair_def]; congr 1; funext j; refine Fin.cases ?_ ?_ j <;> simp [M]
      have hadd := mixedVolume_update_add M 0 (s • P) Q
      have hsmul := mixedVolume_update_smul (Function.update M 0 P) 0 hs.le
      simp only [Function.update_self] at hsmul
      have h1 : Function.update (fun j ↦ (Function.update M 0 P j : Set E)) 0
          ((s • P : ConvexBody E) : Set E) =
          Function.update (fun j ↦ (M j : Set E)) 0 ((s • P : ConvexBody E) : Set E) :=
        funext fun j ↦ by by_cases hj : j = 0 <;> simp [hj]
      have h2 : (fun j ↦ (Function.update M 0 P j : Set E)) =
          Function.update (fun j ↦ (M j : Set E)) 0 (P : Set E) :=
        funext fun j ↦ by by_cases hj : j = 0 <;> simp [hj]
      rw [h1, h2] at hsmul
      rw [hpair P, hpair Q, ← hsmul, ← hadd,
        show Function.update (fun j ↦ (M j : Set E)) 0 ((s • P + Q : ConvexBody E) : Set E) =
          fun _ ↦ (Qs : Set E) from funext fun j ↦ by by_cases hj : j = 0 <;> simp [hj, M, Qs],
        mixedVolume_const]
    have hvol := volumeReal_eq_sum_innerSupportFun_mul_facetShadow Qs h0Qs U hU_unit hQs_rep
    have hRHS : s * (((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, P.innerSupportFun u *
          volume.real (facetShadow u (Qs : Set E))) +
        ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, Q.innerSupportFun u *
          volume.real (facetShadow u (Qs : Set E)) = volume.real (Qs : Set E) := by
      rw [hvol, ← mul_assoc, mul_comm s (((n + 1 : ℝ))⁻¹), mul_assoc, ← mul_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Qs, ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
        ConvexBody.supportFun_smul_eq_mul_of_nonneg hs.le]; ring
    nlinarith
  let Qk : ℕ → ConvexBody E := fun k ↦ (((k : ℝ) + 1)⁻¹) • P + Q
  have hQk_tend : Tendsto Qk atTop (𝓝 Q) := by
    simpa using (tendsto_inv_smul_zero_convexBody P).add tendsto_const_nhds
  have hL : Tendsto (fun k ↦ mixedVolumePair 1 (P : Set E) (Qk k : Set E)) atTop
      (𝓝 (mixedVolumePair 1 (P : Set E) (Q : Set E))) :=
    (continuous_mixedVolumePair_one_right P).continuousAt.tendsto.comp hQk_tend
  have hR : Tendsto (fun k ↦ ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, P.innerSupportFun u *
        volume.real (facetShadow u (Qk k : Set E))) atTop
      (𝓝 (((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, P.innerSupportFun u *
        volume.real (facetShadow u (Q : Set E)))) := by
    refine tendsto_const_nhds.mul (tendsto_finset_sum_seq U _ _ fun u hu ↦
      tendsto_const_nhds.mul ?_)
    have ht : Tendsto (fun k ↦ facetBody (hU_unit u hu) (Qk k)) atTop
        (𝓝 (facetBody (hU_unit u hu) Q)) := by
      have hfb : ∀ k, facetBody (hU_unit u hu) (Qk k) =
          (((k : ℝ) + 1)⁻¹) • facetBody (hU_unit u hu) P + facetBody (hU_unit u hu) Q := fun k ↦ by
        rw [facetBody_add, facetBody_smul _ (by positivity)]
      simp_rw [hfb]
      simpa using (tendsto_inv_smul_zero_convexBody (facetBody (hU_unit u hu) P)).add
        tendsto_const_nhds
    rw [volumeReal_facetShadow_eq_facetBody (hU_unit u hu) Q]
    exact (continuous_volumeReal_convexBody.continuousAt.tendsto.comp ht).congr fun k ↦
      (volumeReal_facetShadow_eq_facetBody (hU_unit u hu) (Qk k)).symm
  exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hs_eq (((k : ℝ) + 1)⁻¹) (by positivity)).symm)

/-- **Polytope first mixed volume facet formula**: for a convex body `K` and a full-dimensional
polytope `Q` in `EuclideanSpace ℝ (Fin (n + 1))` containing `0` in its interior and cut out by the
finite family of unit outer normals `U`,
`V(K, Q, ..., Q) = (n + 1)⁻¹ * ∑ u ∈ U, K.innerSupportFun u * volume.real (facetShadow u Q)`. -/
theorem mixedVolumePair_one_polytope_eq_sum_innerSupportFun_mul_facetShadow {n : ℕ}
    (K Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hQ : IsPolytope (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0Q : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (U : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ Q.innerSupportFun u}) :
    mixedVolumePair 1 (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, K.innerSupportFun u *
        volume.real (facetShadow u (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hpoly_int : ∀ P : ConvexBody E, IsPolytope (P : Set E) → (0 : E) ∈ interior (P : Set E) →
      mixedVolumePair 1 (P : Set E) (Q : Set E) =
        ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, P.innerSupportFun u *
          volume.real (facetShadow u (Q : Set E)) := by
    intro P hP h0P
    have hPQ_poly : IsPolytope ((P + Q : ConvexBody E) : Set E) := by
      rw [ConvexBody.coe_add]; exact hP.add hQ
    have h0PQ : (0 : E) ∈ interior ((P + Q : ConvexBody E) : Set E) :=
      zero_mem_interior_add_convexBody h0P (interior_subset h0Q)
    obtain ⟨U₀, hU₀_unit, hU₀_rep⟩ := exists_unit_finset_hrep_of_polytope (P + Q) hPQ_poly ⟨0, h0PQ⟩
    let U' : Finset E := U ∪ U₀
    have hU'_unit : ∀ u ∈ U', ‖u‖ = 1 := fun u hu ↦
      (Finset.mem_union.mp hu).elim (hU_unit u) (hU₀_unit u)
    have hU'_rep_PQ : ((P + Q : ConvexBody E) : Set E) =
        {x | ∀ u ∈ U', ⟪x, u⟫ ≤ (P + Q).innerSupportFun u} := by
      ext x; simp only [mem_ofPred_eq]
      exact ⟨fun hx u _ ↦ (P + Q).inner_le_innerSupportFun u hx,
        fun hx ↦ hU₀_rep.symm ▸ fun u hu ↦ hx u (Finset.mem_union_right U hu)⟩
    have hU'_rep_Q : (Q : Set E) = {x | ∀ u ∈ U', ⟪x, u⟫ ≤ Q.innerSupportFun u} := by
      ext x; simp only [mem_ofPred_eq]
      exact ⟨fun hx u _ ↦ Q.inner_le_innerSupportFun u hx,
        fun hx ↦ hU_rep.symm ▸ fun u hu ↦ hx u (Finset.mem_union_left U₀ hu)⟩
    rw [mixedVolumePair_one_eq_sum_facetShadow_of_common_hrep P Q h0P h0Q U' hU'_unit hU'_rep_PQ]
    have hvol_eq : ∑ u ∈ U', Q.innerSupportFun u * volume.real (facetShadow u (Q : Set E)) =
        ∑ u ∈ U, Q.innerSupportFun u * volume.real (facetShadow u (Q : Set E)) :=
      mul_left_cancel₀ (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0))
        ((volumeReal_eq_sum_innerSupportFun_mul_facetShadow Q h0Q U' hU'_unit hU'_rep_Q).symm.trans
          (volumeReal_eq_sum_innerSupportFun_mul_facetShadow Q h0Q U hU_unit hU_rep))
    have hzero_sdiff : ∀ u ∈ U', u ∉ U → volume.real (facetShadow u (Q : Set E)) = 0 := by
      intro u hu' huU
      have hdiff : ∑ v ∈ U' \ U,
          Q.innerSupportFun v * volume.real (facetShadow v (Q : Set E)) = 0 := by
        have hsplit := Finset.sum_sdiff (f := fun v ↦ Q.innerSupportFun v *
          volume.real (facetShadow v (Q : Set E))) (Finset.subset_union_left (s₁ := U) (s₂ := U₀))
        linarith
      have hQpos : ∀ v ∈ U', 0 < Q.innerSupportFun v := fun v hv ↦ by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0Q)
        have hmem : (r / 2) • v ∈ (Q : Set E) := hball <| by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
            hU'_unit v hv, mul_one]; linarith
        have hle := Q.inner_le_innerSupportFun v hmem
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hU'_unit v hv, one_pow,
          mul_one] at hle
        exact (half_pos hr).trans_le hle
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
        mul_nonneg (hQpos v (Finset.mem_sdiff.mp hv).1).le ENNReal.toReal_nonneg).mp hdiff
        u (Finset.mem_sdiff.mpr ⟨hu', huU⟩)
      exact (mul_eq_zero.mp hterm0).resolve_left (hQpos u hu').ne'
    congr 1
    exact (Finset.sum_subset (Finset.subset_union_left (s₁ := U) (s₂ := U₀))
      fun u hu' huU ↦ by rw [hzero_sdiff u hu' huU, mul_zero]).symm
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  let K' : ConvexBody E := ConvexBody.singleton (-x₀) + K
  have h0K' : (0 : E) ∈ (K' : Set E) := by
    rw [coe_singleton_add_convexBody]; exact ⟨x₀, hx₀, neg_add_cancel _⟩
  obtain ⟨B, hB_poly, hB_int⟩ := exists_polytope_zero_mem_interior (n := n + 1)
  choose P₀ hP₀_poly hP₀_0 hP₀_dist using fun k : ℕ ↦
    exists_polytope_zero_mem_approx K' h0K' (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
  let Pk : ℕ → ConvexBody E := fun k ↦ P₀ k + (((k : ℝ) + 1)⁻¹) • B
  have hPk_tend : Tendsto Pk atTop (𝓝 K') := by
    simpa using (tendsto_of_dist_le_inv_nat P₀ K' hP₀_dist).add (tendsto_inv_smul_zero_convexBody B)
  have hPk_eq : ∀ k, mixedVolumePair 1 (Pk k : Set E) (Q : Set E) =
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, (Pk k).innerSupportFun u *
        volume.real (facetShadow u (Q : Set E)) := fun k ↦
    hpoly_int (Pk k)
      (by rw [ConvexBody.coe_add, ConvexBody.coe_smul]
          exact (hP₀_poly k).add (isPolytope_smul hB_poly _))
      (by rw [show Pk k = (((k : ℝ) + 1)⁻¹) • B + P₀ k from add_comm _ _]
          exact zero_mem_interior_add_convexBody
            (zero_mem_interior_smul_convexBody hB_int (by positivity)) (hP₀_0 k))
  have hK'_eq : mixedVolumePair 1 (K' : Set E) (Q : Set E) =
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, K'.innerSupportFun u *
        volume.real (facetShadow u (Q : Set E)) := by
    have hL : Tendsto (fun k ↦ mixedVolumePair 1 (Pk k : Set E) (Q : Set E)) atTop
        (𝓝 (mixedVolumePair 1 (K' : Set E) (Q : Set E))) :=
      (continuous_mixedVolumePair_one_left Q).continuousAt.tendsto.comp hPk_tend
    have hsf_tend : ∀ u ∈ U, Tendsto (fun k ↦ (Pk k).innerSupportFun u) atTop
        (𝓝 (K'.innerSupportFun u)) := fun u hu ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPk_tend ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 := BoundedContinuousFunction.norm_coe_le_norm
        (ConvexBody.radstromEmbedding (Pk k) - ConvexBody.radstromEmbedding K')
        ⟨InnerProductSpace.toDual ℝ E u, by simp [Metric.mem_closedBall, hU_unit u hu]⟩
      rw [← dist_eq_norm, ConvexBody.isometry_radstromEmbedding.dist_eq, FunLike.coe_sub,
        Pi.sub_apply, ConvexBody.radstromEmbedding_apply, ConvexBody.radstromEmbedding_apply,
        ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
        ← ConvexBody.innerSupportFun_eq_supportFun_toDual, Real.norm_eq_abs, ← Real.dist_eq] at h1
      exact h1.trans_lt (hN k hk)
    exact tendsto_nhds_unique hL ((tendsto_const_nhds.mul (tendsto_finset_sum_seq U _ _ fun u hu ↦
      (hsf_tend u hu).mul tendsto_const_nhds)).congr fun k ↦ (hPk_eq k).symm)
  have htr_mv : mixedVolumePair 1 (K' : Set E) (Q : Set E) =
      mixedVolumePair 1 (K : Set E) (Q : Set E) := by
    rw [mixedVolumePair_def, mixedVolumePair_def]
    refine (mixedVolume_vadd (fun i : Fin (n + 1) ↦ if (i : ℕ) < 1 then -x₀ else 0)
      (fun i ↦ if (i : ℕ) < 1 then (K : Set E) else (Q : Set E))).symm.trans ?_ |> Eq.symm
    congr 1; funext i; by_cases hi : (i : ℕ) < 1
    · simp only [hi, ite_true, K', coe_singleton_add_convexBody]
    · simp [hi]
  have hsing_zero : ∑ u ∈ U, ⟪-x₀, u⟫ * volume.real (facetShadow u (Q : Set E)) = 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0Q)
    let t : ℝ := (r / 2) / (‖x₀‖ + 1)
    have ht_pos : 0 < t := by positivity
    let Qt : ConvexBody E := ConvexBody.singleton (t • (-x₀)) + Q
    have h0Qt : (0 : E) ∈ interior (Qt : Set E) := by
      have hmem : -(t • (-x₀)) ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, norm_neg,
          Real.norm_of_nonneg ht_pos.le, div_mul_eq_mul_div, mul_div_assoc]
        have hle : ‖x₀‖ / (‖x₀‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hmul := mul_le_of_le_one_right (half_pos hr).le hle
        linarith
      obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hmem)
      refine mem_interior.mpr ⟨Metric.ball 0 ρ, fun x hx ↦ ?_, Metric.isOpen_ball,
        Metric.mem_ball_self hρ⟩
      rw [coe_singleton_add_convexBody, Set.mem_vadd_set]
      refine ⟨x - t • (-x₀), hball (hρball ?_), by change t • (-x₀) + (x - t • (-x₀)) = x; abel⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      simpa [sub_neg_eq_add, sub_add_cancel] using hx
    have hQt_poly : IsPolytope (Qt : Set E) := by
      rw [ConvexBody.coe_add, ConvexBody.coe_singleton]; exact (isPolytope_singleton _).add hQ
    have h2 := hpoly_int Qt hQt_poly h0Qt
    have hmv_Qt : mixedVolumePair 1 (Qt : Set E) (Q : Set E) =
        mixedVolumePair 1 (Q : Set E) (Q : Set E) := by
      rw [mixedVolumePair_def, mixedVolumePair_def]
      refine (mixedVolume_vadd (fun i : Fin (n + 1) ↦ if (i : ℕ) < 1 then t • (-x₀) else 0)
        (fun i ↦ if (i : ℕ) < 1 then (Q : Set E) else (Q : Set E))).symm.trans ?_ |> Eq.symm
      congr 1; funext i; by_cases hi : (i : ℕ) < 1
      · simp only [hi, ite_true, Qt, coe_singleton_add_convexBody]
      · simp [hi]
    rw [hmv_Qt, hpoly_int Q hQ h0Q] at h2
    have hsum_eq : ∑ u ∈ U, Qt.innerSupportFun u * volume.real (facetShadow u (Q : Set E)) =
        ∑ u ∈ U, Q.innerSupportFun u * volume.real (facetShadow u (Q : Set E)) :=
      mul_left_cancel₀ (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0)) h2.symm
    simp_rw [Qt, innerSupportFun_singleton_add_convexBody, real_inner_smul_left, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hsum_eq
    exact mul_left_cancel₀ ht_pos.ne' (by linarith)
  rw [← htr_mv, hK'_eq]
  congr 1
  simp_rw [K', innerSupportFun_singleton_add_convexBody, add_mul, Finset.sum_add_distrib,
    hsing_zero, zero_add]

private lemma mixedVolumePair_one_polytope_of_interior_nonempty {n : ℕ}
    (K Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hQ : IsPolytope (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hIntQ : (interior (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty)
    (U : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ Q.innerSupportFun u}) :
    mixedVolumePair 1 (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U, K.innerSupportFun u *
        volume.real (facetShadow u (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨v, hv⟩ := hIntQ
  let Q' : ConvexBody E := ConvexBody.singleton (-v) + Q
  have hQ' : IsPolytope (Q' : Set E) := by
    rw [ConvexBody.coe_add, ConvexBody.coe_singleton]; exact (isPolytope_singleton _).add hQ
  have h0Q' : (0 : E) ∈ interior (Q' : Set E) := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
    refine mem_interior.mpr ⟨Metric.ball 0 r, fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩
    rw [coe_singleton_add_convexBody, Set.mem_vadd_set]
    refine ⟨x + v, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hx),
      by change -v + (x + v) = x; abel⟩
  have hU_rep' : (Q' : Set E) = {x | ∀ u ∈ U, ⟪x, u⟫ ≤ Q'.innerSupportFun u} := by
    ext x; simp only [Q', coe_singleton_add_convexBody, Set.mem_vadd_set, vadd_eq_add,
      innerSupportFun_singleton_add_convexBody]
    constructor
    · rintro ⟨y, hy, rfl⟩ u hu
      have := (Set.ext_iff.mp hU_rep y).mp hy u hu
      rw [inner_add_left]; linarith
    · intro hx
      refine ⟨x + v, (Set.ext_iff.mp hU_rep (x + v)).mpr fun u hu ↦ ?_, by abel⟩
      have hxu : ⟪x, u⟫ ≤ ⟪-v, u⟫ + Q.innerSupportFun u := hx u hu
      rw [inner_neg_left] at hxu; rw [inner_add_left]; linarith
  have hmv : mixedVolumePair 1 (K : Set E) (Q' : Set E) =
      mixedVolumePair 1 (K : Set E) (Q : Set E) := by
    rw [mixedVolumePair_def, mixedVolumePair_def]
    refine (mixedVolume_vadd (fun i : Fin (n + 1) ↦ if (i : ℕ) < 1 then 0 else -v)
      (fun i ↦ if (i : ℕ) < 1 then (K : Set E) else (Q : Set E))).symm.trans ?_ |> Eq.symm
    congr 1; funext i; by_cases hi : (i : ℕ) < 1
    · simp [hi]
    · simp only [hi, ite_false, Q', coe_singleton_add_convexBody]
  have hvol : ∀ u ∈ U, volume.real (facetShadow u (Q' : Set E)) =
      volume.real (facetShadow u (Q : Set E)) := fun u hu ↦ by
    rw [volumeReal_facetShadow_eq_facetBody (hU_unit u hu),
      volumeReal_facetShadow_eq_facetBody (hU_unit u hu),
      facetBody_add, facetBody_singleton, coe_singleton_add_convexBody, Measure.real, Measure.real,
      measure_vadd]
  rw [← hmv, mixedVolumePair_one_polytope_eq_sum_innerSupportFun_mul_facetShadow K Q' hQ' h0Q' U
    hU_unit hU_rep']
  congr 1; exact Finset.sum_congr rfl fun u hu ↦ by rw [hvol u hu]

private lemma mixedVolume_update_finset_sum {n : ℕ} {ι : Type*}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (s : Finset ι) (A : ι → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin n)))) i
      ((∑ a ∈ s, A a : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)))) =
      ∑ a ∈ s, mixedVolume (Function.update (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin n)))) i
        (A a : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) = (0 : ℝ) • K i := by
      ext x; simp [ConvexBody.coe_smul, zero_smul_set (K i).nonempty]
    rw [h0, mixedVolume_update_smul K i le_rfl, zero_mul]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mixedVolume_update_add K i (A a) (∑ b ∈ t, A b),
      ih]

private lemma mixedVolumePair_one_finset_sum {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (I : Finset (Fin n)) :
    mixedVolumePair 1 (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
      ((∑ a ∈ I, M a : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ∑ g : Fin n → Fin n, (∏ a : Fin n, if g a ∈ I then (1 : ℝ) else 0) *
        mixedVolume (Fin.cons (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (fun a ↦ (M (g a) : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S : ConvexBody E := ∑ a ∈ I, M a
  have hstep : ∀ k : ℕ, k ≤ n → ∀ B : Fin n → ConvexBody E,
      mixedVolume (Fin.cons (K : Set E) (fun a : Fin n ↦
        if (a : ℕ) < k then (S : Set E) else (B a : Set E))) =
      ∑ g : Fin k → Fin n, (∏ j : Fin k, if g j ∈ I then (1 : ℝ) else 0) *
        mixedVolume (Fin.cons (K : Set E) (fun a : Fin n ↦
          if h : (a : ℕ) < k then (M (g ⟨a, h⟩) : Set E) else (B a : Set E))) := by
    intro k hk
    induction k with
    | zero => intro B; simp
    | succ k ih =>
      intro B
      let idx : Fin n := ⟨k, hk⟩
      let L : Fin (n + 1) → ConvexBody E := Fin.cons K fun a : Fin n ↦
        if (a : ℕ) < k then S else B a
      have hupd : Fin.cons (K : Set E) (fun a : Fin n ↦
            if (a : ℕ) < k + 1 then (S : Set E) else (B a : Set E)) =
          Function.update (fun j ↦ (L j : Set E)) idx.succ (S : Set E) := by
        funext j; refine Fin.cases ?_ (fun a ↦ ?_) j
        · simp only [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero idx).symm, L]
        · by_cases ha : a = idx
          · subst ha; simp only [Fin.cons_succ, Function.update_self, idx, Nat.lt_succ_self,
              ite_true]
          · have hne : (a : ℕ) ≠ k := fun h ↦ ha (Fin.ext h)
            have hlt : (a : ℕ) < k + 1 ↔ (a : ℕ) < k := by omega
            simp only [Fin.cons_succ, Function.update_of_ne (Fin.succ_injective _ |>.ne ha), L, hlt]
            by_cases h : (a : ℕ) < k <;> simp [h]
      rw [hupd, mixedVolume_update_finset_sum L idx.succ I M]
      let extFn : (Fin k → Fin n) → Fin n → Fin (k + 1) → Fin n :=
        fun g b j ↦ if h : (j : ℕ) < k then g ⟨j, h⟩ else b
      have hterm : ∀ b ∈ I,
          mixedVolume (Function.update (fun j ↦ (L j : Set E)) idx.succ (M b : Set E)) =
          ∑ g : Fin k → Fin n, (∏ j : Fin k, if g j ∈ I then (1 : ℝ) else 0) *
            mixedVolume (Fin.cons (K : Set E) (fun a : Fin n ↦
              if h : (a : ℕ) < k + 1 then
                (M (extFn g b ⟨a, h⟩) : Set E) else (B a : Set E))) := fun b _ ↦ by
        have heq : Function.update (fun j ↦ (L j : Set E)) idx.succ (M b : Set E) =
            Fin.cons (K : Set E) (fun a : Fin n ↦
              if (a : ℕ) < k then (S : Set E) else (Function.update B idx (M b) a : Set E)) := by
          funext j; refine Fin.cases ?_ (fun a ↦ ?_) j
          · simp only [Function.update_of_ne (Fin.succ_ne_zero idx).symm, Fin.cons_zero, L]
          · by_cases ha : a = idx
            · subst ha; simp only [Function.update_self, Fin.cons_succ, idx, lt_self_iff_false,
                ite_false]
            · simp only [Fin.cons_succ, Function.update_of_ne (Fin.succ_injective _ |>.ne ha),
                Function.update_of_ne ha, L]
              by_cases h : (a : ℕ) < k <;> simp [h]
        rw [heq, ih (Nat.le_of_succ_le hk) (Function.update B idx (M b))]
        refine Finset.sum_congr rfl fun g _ ↦ congrArg _ (congrArg mixedVolume (funext fun j ↦ ?_))
        refine Fin.cases (by simp) (fun a ↦ ?_) j
        simp only [Fin.cons_succ]
        by_cases hlt : (a : ℕ) < k
        · have hlt' : (a : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hlt', dite_true, extFn]
        · by_cases ha : a = idx
          · subst ha; simp [idx, extFn]
          · have hne : (a : ℕ) ≠ k := fun h ↦ ha (Fin.ext h)
            have hlt' : ¬ (a : ℕ) < k + 1 := by omega
            simp [hlt, hlt', ha]
      rw [Finset.sum_congr rfl hterm]
      have hfilt : ∑ b ∈ I, ∑ g : Fin k → Fin n, (∏ j : Fin k, if g j ∈ I then (1 : ℝ) else 0) *
            mixedVolume (Fin.cons (K : Set E) (fun a : Fin n ↦
              if h : (a : ℕ) < k + 1 then (M (extFn g b ⟨a, h⟩) : Set E) else (B a : Set E))) =
          ∑ b : Fin n, ∑ g : Fin k → Fin n,
            (if b ∈ I then (1 : ℝ) else 0) * (∏ j : Fin k, if g j ∈ I then (1 : ℝ) else 0) *
            mixedVolume (Fin.cons (K : Set E) (fun a : Fin n ↦
              if h : (a : ℕ) < k + 1 then (M (extFn g b ⟨a, h⟩) : Set E) else (B a : Set E))) := by
        rw [← Finset.sum_subset (Finset.subset_univ I) fun b _ hb ↦ by simp [hb]]
        exact Finset.sum_congr rfl fun b hb ↦ by simp [hb]
      rw [hfilt, ← Fintype.sum_prod_type']
      let e : (Fin n × (Fin k → Fin n)) ≃ (Fin (k + 1) → Fin n) :=
        { toFun := fun p ↦ extFn p.2 p.1
          invFun := fun f ↦ (f (Fin.last k), fun j ↦ f j.castSucc)
          left_inv := fun ⟨b, g⟩ ↦ by ext <;> [simp [extFn]; simp [extFn]]
          right_inv := fun f ↦ funext fun j ↦ by
            by_cases hj : (j : ℕ) < k
            · simp only [extFn, hj, dite_true]; congr 1
            · have hlast : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
              rw [hlast]; simp [extFn] }
      refine Fintype.sum_equiv e _ _ fun ⟨b, g⟩ ↦ ?_
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, extFn, Fin.val_castSucc, Fin.is_lt,
        dite_true, Fin.val_last, lt_self_iff_false, dite_false]; ring
  have h0 : mixedVolumePair 1 (K : Set E) (S : Set E) =
      mixedVolume (Fin.cons (K : Set E) (fun a : Fin n ↦
        if (a : ℕ) < n then (S : Set E) else (M a : Set E))) := by
    rw [mixedVolumePair_def]; congr 1; funext j; refine Fin.cases (by simp) (fun a ↦ by simp) j
  rw [h0, hstep n le_rfl M]
  refine Finset.sum_congr rfl fun g _ ↦ congrArg _ (congrArg mixedVolume (funext fun j ↦ ?_))
  refine Fin.cases (by simp) (fun a ↦ by simp) j

/-- **General polytope facet recursion for mixed volumes**: for a convex body `K`, polytopes
`M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))` whose Minkowski sum contains `0` in its
interior and is cut out by the finite family of unit outer normals `U`, and any family of linear
isometries `e : ∀ u ∈ U, (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`,
`V(K, M_0, ..., M_{n-1})` equals `(n + 1)⁻¹` times the sum over `u ∈ U` of
`K.innerSupportFun u * V_n(e u '' facetShadow u (M_a))`. -/
theorem mixedVolume_polytope_eq_sum_innerSupportFun_mul_facet {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hM : ∀ a, IsPolytope (M a : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0M : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior ((∑ a : Fin n, M a : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (U : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : ((∑ a : Fin n, M a : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ (∑ a : Fin n, M a).innerSupportFun u})
    (e : ∀ u ∈ U, (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    mixedVolume (Fin.cons (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun a ↦ (M a : Set (EuclideanSpace ℝ (Fin (n + 1)))))) =
      ((n + 1 : ℝ))⁻¹ * ∑ u ∈ U.attach, K.innerSupportFun u.val *
        mixedVolume (fun a : Fin n ↦
          e u.val u.property '' facetShadow u.val (M a : Set (EuclideanSpace ℝ (Fin (n +
              1))))) := by
  classical
  cases n with
  | zero =>
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0M)
    let v : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ r / 2
    have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r := by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, v, WithLp.equiv_symm_apply,
        abs_of_pos (half_pos hr)]
      rw [Real.sqrt_sq (half_pos hr).le]; linarith
    have hv0 : v = 0 := by
      have hm := hball hv_ball
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hm
      exact Set.mem_singleton_iff.mp hm
    have : r / 2 = 0 := by simpa [v] using congrFun (congrArg WithLp.ofLp hv0) 0
    linarith
  | succ n' =>
    let E := EuclideanSpace ℝ (Fin (n' + 2))
    have hisom : ∀ u : {x // x ∈ U},
        mixedVolume (fun a : Fin (n' + 1) ↦ e u.val u.property '' facetShadow u.val (M a : Set E)) =
        mixedVolume (fun a : Fin (n' + 1) ↦
          ((facetBody (hU_unit u.val u.property) (M a) : ConvexBody (EuclideanSpace ℝ (Fin (n' +
              1)))) :
            Set (EuclideanSpace ℝ (Fin (n' + 1))))) := fun u ↦ by
      let φ : EuclideanSpace ℝ (Fin (n' + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n' + 1)) :=
        (e u.val u.property).symm.trans (orthogonalHyperplaneEquiv (hU_unit u.val u.property))
      rw [← mixedVolume_image_linearIsometryEquiv φ]
      congr 1; funext a; ext y
      rw [coe_facetBody]
      simp only [Set.mem_image, φ, LinearIsometryEquiv.trans_apply]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨z, hz, by simpa using hy⟩,
        fun ⟨z, hz, hy⟩ ↦ ⟨e u.val u.property z, ⟨z, hz, rfl⟩, by simpa using hy⟩⟩
    simp_rw [hisom]
    let Ψ : (Fin (n' + 1) → Fin (n' + 1)) → ℝ := fun g ↦
      ((n' + 2 : ℝ))⁻¹ * ∑ u ∈ U.attach, K.innerSupportFun u.val *
        mixedVolume (fun a : Fin (n' + 1) ↦
          ((facetBody (hU_unit u.val u.property) (M (g a)) : ConvexBody (EuclideanSpace ℝ (Fin
              (n' + 1)))) :
            Set (EuclideanSpace ℝ (Fin (n' + 1)))))
    have hlam_pos : ∀ lam : Fin (n' + 1) → ℝ, (∀ a, 0 < lam a) →
        mixedVolumePair 1 (K : Set E) ((∑ a, lam a • M a : ConvexBody E) : Set E) =
        ∑ g : Fin (n' + 1) → Fin (n' + 1), (∏ a, lam (g a)) * Ψ g := by
      intro lam hlam
      let Qlam : ConvexBody E := ∑ a, lam a • M a
      have hQlam_poly : IsPolytope (Qlam : Set E) := by
        rw [coe_finset_sum_convexBody]
        exact isPolytope_finset_sum Finset.univ _ fun a _ ↦ by
          rw [ConvexBody.coe_smul]; exact isPolytope_smul (hM a) _
      have hQlam_rep : (Qlam : Set E) = {x | ∀ u ∈ U, ⟪x, u⟫ ≤ Qlam.innerSupportFun u} :=
        hrep_sum_smul_of_hrep_sum M h0M U hU_unit hU_rep (fun a ↦ (hlam a).le)
      have hQlam_int : (interior (Qlam : Set E)).Nonempty := by
        let c : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
        have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hlam a
        have hc_le : ∀ a, c ≤ lam a := fun a ↦ Finset.inf'_le lam (Finset.mem_univ a)
        have hdecomp : Qlam = c • (∑ a, M a) + ∑ a, (lam a - c) • M a := by
          rw [ConvexBody.eq_iff_supportFun_eq]; ext φ
          rw [ConvexBody.supportFun_add, ConvexBody.supportFun_smul_eq_mul_of_nonneg hc_pos.le,
            supportFun_finset_sum_convexBody, supportFun_finset_sum_convexBody,
            supportFun_finset_sum_convexBody, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (hlam a).le,
            ConvexBody.supportFun_smul_eq_mul_of_nonneg (sub_nonneg.mpr (hc_le a))]; ring
        obtain ⟨v, hv⟩ := (∑ a : Fin (n' + 1), (lam a - c) • M a : ConvexBody E).nonempty
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
          (mem_interior_iff_mem_nhds.mp (zero_mem_interior_smul_convexBody h0M hc_pos))
        refine ⟨v, mem_interior.mpr ⟨Metric.ball v r, fun x hx ↦ ?_, Metric.isOpen_ball,
          Metric.mem_ball_self hr⟩⟩
        rw [hdecomp, ConvexBody.coe_add]
        exact ⟨x - v, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hx), v, hv,
          sub_add_cancel x v⟩
      rw [mixedVolumePair_one_polytope_of_interior_nonempty K Qlam hQlam_poly hQlam_int U hU_unit
        hQlam_rep, ← Finset.sum_attach U (f := fun u ↦ K.innerSupportFun u *
          volume.real (facetShadow u (Qlam : Set E)))]
      have hterm : ∀ u ∈ U.attach, K.innerSupportFun u.val *
            volume.real (facetShadow u.val (Qlam : Set E)) =
          ∑ g : Fin (n' + 1) → Fin (n' + 1), (∏ a, lam (g a)) *
            (K.innerSupportFun u.val * mixedVolume (fun a ↦
              ((facetBody (hU_unit u.val u.property) (M (g a)) :
                ConvexBody (EuclideanSpace ℝ (Fin (n' + 1)))) :
                Set (EuclideanSpace ℝ (Fin (n' + 1)))))) := fun u _ ↦ by
        rw [volumeReal_facetShadow_eq_facetBody (hU_unit u.val u.property),
          facetBody_finset_sum (hU_unit u.val u.property),
          show (∑ a, facetBody (hU_unit u.val u.property) (lam a • M a)) =
            ∑ a, lam a • facetBody (hU_unit u.val u.property) (M a) from
            Finset.sum_congr rfl fun a _ ↦ facetBody_smul _ (hlam a).le (M a),
          volumeReal_sum_smul_eq_sum_mixedVolume _ (fun a ↦ (hlam a).le), Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ by
        rw [← Finset.mul_sum]; dsimp only [Ψ]; push_cast; ring
    have hlam_ge : ∀ lam : Fin (n' + 1) → ℝ, (∀ a, 0 ≤ lam a) →
        mixedVolumePair 1 (K : Set E) ((∑ a, lam a • M a : ConvexBody E) : Set E) =
        ∑ g : Fin (n' + 1) → Fin (n' + 1), (∏ a, lam (g a)) * Ψ g := fun lam hlam ↦ by
      have hcontL : Continuous (fun μ : Fin (n' + 1) → ℝ ↦
          mixedVolumePair 1 (K : Set E)
            ((∑ a, (max (μ a) 0) • M a : ConvexBody E) : Set E)) :=
        (continuous_mixedVolumePair_one_right K).comp (continuous_sum_max_smul_convexBody M)
      have hcontR : Continuous (fun μ : Fin (n' + 1) → ℝ ↦
          ∑ g : Fin (n' + 1) → Fin (n' + 1), (∏ a, μ (g a)) * Ψ g) := by fun_prop
      have heq := real_eq_of_eq_on_pos hcontL hcontR (fun μ hμ ↦ by
        rw [show (∑ a, (max (μ a) 0) • M a : ConvexBody E) = ∑ a, μ a • M a from
          Finset.sum_congr rfl fun a _ ↦ by rw [max_eq_left (hμ a).le]]
        exact hlam_pos μ hμ) lam hlam
      rwa [show (∑ a, (max (lam a) 0) • M a : ConvexBody E) = ∑ a, lam a • M a from
        Finset.sum_congr rfl fun a _ ↦ by rw [max_eq_left (hlam a)]] at heq
    have hF_Ψ : ∀ I : Finset (Fin (n' + 1)),
        mixedVolumePair 1 (K : Set E) ((∑ a ∈ I, M a : ConvexBody E) : Set E) =
        ∑ g : Fin (n' + 1) → Fin (n' + 1),
          (∏ a, if g a ∈ I then (1 : ℝ) else 0) * Ψ g := fun I ↦ by
      let lam : Fin (n' + 1) → ℝ := fun a ↦ if a ∈ I then 1 else 0
      have hlam : ∀ a, 0 ≤ lam a := fun a ↦ by dsimp only [lam]; split_ifs <;> norm_num
      have hsum : (∑ a, lam a • M a : ConvexBody E) = ∑ a ∈ I, M a := by
        rw [ConvexBody.eq_iff_supportFun_eq]; ext φ
        rw [supportFun_finset_sum_convexBody, supportFun_finset_sum_convexBody]
        simp_rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (hlam _), lam]
        rw [← Finset.sum_subset (Finset.subset_univ I) fun a _ ha ↦ by simp [ha]]
        exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [← hsum]; exact hlam_ge lam hlam
    have hΦ_symm : ∀ (g : Fin (n' + 1) → Fin (n' + 1)) (σ : Equiv.Perm (Fin (n' + 1))),
        mixedVolume (Fin.cons (K : Set E) (fun a ↦ (M (g (σ a)) : Set E))) =
        mixedVolume (Fin.cons (K : Set E) (fun a ↦ (M (g a) : Set E))) := fun g σ ↦ by
      let σ' : Equiv.Perm (Fin (n' + 2)) :=
        { toFun := Fin.cases 0 fun a ↦ (σ a).succ
          invFun := Fin.cases 0 fun a ↦ (σ.symm a).succ
          left_inv := fun j ↦ Fin.cases (by simp) (fun a ↦ by simp) j
          right_inv := fun j ↦ Fin.cases (by simp) (fun a ↦ by simp) j }
      rw [← mixedVolume_comp_equiv (Fin.cons (K : Set E) (fun a ↦ (M (g a) : Set E))) σ']
      congr 1; funext j; refine Fin.cases (by simp [σ']) (fun a ↦ by simp [σ']) j
    have hΨ_symm : ∀ (g : Fin (n' + 1) → Fin (n' + 1)) (σ : Equiv.Perm (Fin (n' + 1))),
        Ψ (g ∘ σ) = Ψ g := fun g σ ↦ by
      dsimp only [Ψ]; congr 1
      refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
      exact mixedVolume_comp_equiv (fun a ↦ ((facetBody (hU_unit u.val u.property) (M (g a)) :
        ConvexBody (EuclideanSpace ℝ (Fin (n' + 1)))) : Set (EuclideanSpace ℝ (Fin (n' + 1))))) σ
    have h1 := polarization_extract_symmetric
      (fun g ↦ mixedVolume (Fin.cons (K : Set E) (fun a ↦ (M (g a) : Set E)))) hΦ_symm
      (fun I ↦ mixedVolumePair 1 (K : Set E) ((∑ a ∈ I, M a : ConvexBody E) : Set E)) id
      (mixedVolumePair_one_finset_sum K M)
    have h2 := polarization_extract_symmetric Ψ hΨ_symm
      (fun I ↦ mixedVolumePair 1 (K : Set E) ((∑ a ∈ I, M a : ConvexBody E) : Set E)) id hF_Ψ
    have h12 : mixedVolume (Fin.cons (K : Set E) (fun a ↦ (M a : Set E))) = Ψ id :=
      h1.symm.trans h2
    rw [h12]; dsimp only [Ψ, id_eq]; congr 1; push_cast; ring

/-! ### Monotonicity of mixed volumes -/

/-- Monotonicity of `Convex.mixedVolume` in a single slot for convex bodies. -/
theorem mixedVolume_mono {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (hKL : K ≤ L) :
    mixedVolume (Function.update (fun j ↦ (M j : Set (EuclideanSpace ℝ (Fin n)))) i
      (K : Set (EuclideanSpace ℝ (Fin n)))) ≤
      mixedVolume (Function.update (fun j ↦ (M j : Set (EuclideanSpace ℝ (Fin n)))) i
        (L : Set (EuclideanSpace ℝ (Fin n)))) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let M' : Fin n → ConvexBody E := fun a ↦ M (σ a.succ)
    have hupd_eq : ∀ A : ConvexBody E,
        mixedVolume (Function.update (fun j ↦ (M j : Set E)) i (A : Set E)) =
        mixedVolume (Fin.cons (A : Set E) (fun a ↦ (M' a : Set E))) := fun A ↦ by
      rw [← mixedVolume_comp_equiv _ σ]
      congr 1; funext j; refine Fin.cases (by simp [σ]) (fun a ↦ ?_) j
      have hne : σ a.succ ≠ i := fun h ↦ Fin.succ_ne_zero a <|
        σ.injective (h.trans (Equiv.swap_apply_left 0 i).symm)
      simp [M', hne]
    rw [hupd_eq K, hupd_eq L]
    obtain ⟨B, hB_poly, hB_int⟩ := exists_polytope_zero_mem_interior (n := n + 1)
    choose y₀ hy₀ using fun a : Fin n ↦ (M' a).nonempty
    let M'' : Fin n → ConvexBody E := fun a ↦ ConvexBody.singleton (-y₀ a) + M' a
    have htr_mv : ∀ A : ConvexBody E,
        mixedVolume (Fin.cons (A : Set E) (fun a ↦ (M' a : Set E))) =
        mixedVolume (Fin.cons (A : Set E) (fun a ↦ (M'' a : Set E))) := fun A ↦ by
      rw [← mixedVolume_vadd (Fin.cons (0 : E) (fun a ↦ -y₀ a))]
      congr 1; funext j; refine Fin.cases (by simp) (fun a ↦ by
        simp only [Fin.cons_succ, M'', coe_singleton_add_convexBody]) j
    rw [htr_mv K, htr_mv L]
    choose R₀ hR₀_poly hR₀_0 hR₀_dist using fun k : ℕ ↦ fun a : Fin n ↦
      exists_polytope_zero_mem_approx (M'' a)
        (by rw [coe_singleton_add_convexBody]; exact ⟨y₀ a, hy₀ a, neg_add_cancel _⟩)
        (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
    let R : ℕ → Fin n → ConvexBody E := fun k a ↦ R₀ k a + (((k : ℝ) + 1)⁻¹) • B
    have hR_tend : ∀ a : Fin n, Tendsto (fun k ↦ R k a) atTop (𝓝 (M'' a)) := fun a ↦ by
      simpa using (tendsto_of_dist_le_inv_nat (fun k ↦ R₀ k a) (M'' a) (fun k ↦ hR₀_dist k a)).add
        (tendsto_inv_smul_zero_convexBody B)
    have hstep : ∀ k : ℕ,
        mixedVolume (Fin.cons (K : Set E) (fun a ↦ (R k a : Set E))) ≤
        mixedVolume (Fin.cons (L : Set E) (fun a ↦ (R k a : Set E))) := fun k ↦ by
      cases n with
      | zero =>
        simp only [mixedVolume_fin_one, Fin.cons_zero]
        exact ENNReal.toReal_mono (L.isCompact.measure_lt_top (μ := volume)).ne (measure_mono hKL)
      | succ n' =>
        have hR_poly : ∀ a, IsPolytope (R k a : Set E) := fun a ↦ by
          rw [ConvexBody.coe_add, ConvexBody.coe_smul]
          exact (hR₀_poly k a).add (isPolytope_smul hB_poly _)
        have hR_int : ∀ a, (0 : E) ∈ interior (R k a : Set E) := fun a ↦ by
          rw [show R k a = (((k : ℝ) + 1)⁻¹) • B + R₀ k a from add_comm _ _]
          exact zero_mem_interior_add_convexBody
            (zero_mem_interior_smul_convexBody hB_int (by positivity)) (hR₀_0 k a)
        have hsum_poly : IsPolytope ((∑ a : Fin (n' + 1), R k a : ConvexBody E) : Set E) := by
          rw [coe_finset_sum_convexBody]
          exact isPolytope_finset_sum Finset.univ _ fun a _ ↦ hR_poly a
        have h0sum : (0 : E) ∈ interior ((∑ a : Fin (n' + 1), R k a : ConvexBody E) : Set E) :=
          zero_mem_interior_finset_sum_convexBody ⟨0, Finset.mem_univ 0⟩ (R k) fun a _ ↦ hR_int a
        obtain ⟨U, hU_unit, hU_rep⟩ := exists_unit_finset_hrep_of_polytope _ hsum_poly ⟨0, h0sum⟩
        let e : ∀ u ∈ U, (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n' + 1)) :=
          fun u hu ↦ orthogonalHyperplaneEquiv (hU_unit u hu)
        rw [mixedVolume_polytope_eq_sum_innerSupportFun_mul_facet K (R k) hR_poly h0sum U hU_unit
          hU_rep e, mixedVolume_polytope_eq_sum_innerSupportFun_mul_facet L (R k) hR_poly h0sum U
          hU_unit hU_rep e]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_right ?_ ?_) (by positivity)
        · simp only [ConvexBody.innerSupportFun_eq_supportFun_toDual]
          exact ConvexBody.le_iff_forall_supportFun_le.mp hKL _
        · simpa only [coe_facetBody] using
            mixedVolume_nonneg fun a ↦ facetBody (hU_unit u.val u.property) (R k a)
    have htend : ∀ A : ConvexBody E,
        Tendsto (fun k ↦ mixedVolume (Fin.cons (A : Set E) (fun a ↦ (R k a : Set E)))) atTop
          (𝓝 (mixedVolume (Fin.cons (A : Set E) (fun a ↦ (M'' a : Set E))))) := fun A ↦ by
      have hpi : Tendsto (fun k ↦ (Fin.cons A (R k) : Fin (n + 1) → ConvexBody E)) atTop
          (𝓝 (Fin.cons A M'' : Fin (n + 1) → ConvexBody E)) :=
        tendsto_pi_nhds.mpr fun j ↦ Fin.cases
          (by simpa only [Fin.cons_zero] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ A) atTop (𝓝 A)))
          (fun a ↦ by simpa only [Fin.cons_succ] using hR_tend a) j
      have hgoal : (fun j : Fin (n + 1) ↦
            ((Fin.cons A M'' : Fin (n + 1) → ConvexBody E) j : Set E)) =
          Fin.cons (A : Set E) (fun a ↦ (M'' a : Set E)) := by
        funext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
      rw [← hgoal]
      refine (continuous_mixedVolume.continuousAt.tendsto.comp hpi).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; congr 1
      funext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
    exact le_of_tendsto_of_tendsto (htend K) (htend L) (Eventually.of_forall hstep)

/-- Componentwise monotonicity of `Convex.mixedVolume` across all `n` slots. -/
theorem mixedVolume_mono_forall {n : ℕ}
    (K L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (hKL : ∀ i, K i ≤ L i) :
    mixedVolume (fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin n)))) ≤
      mixedVolume (fun i ↦ (L i : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let step : ℕ → Fin n → ConvexBody E := fun k i ↦ if (i : ℕ) < k then L i else K i
  have hchain : ∀ k : ℕ, k ≤ n →
      mixedVolume (fun i ↦ (step 0 i : Set E)) ≤ mixedVolume (fun i ↦ (step k i : Set E)) := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      let idx : Fin n := ⟨k, hk⟩
      have h0 : (fun i ↦ (step k i : Set E)) =
          Function.update (fun i ↦ (step k i : Set E)) idx (K idx : Set E) := funext fun i ↦ by
        by_cases hi : i = idx <;> [subst hi; simp [hi]]; simp [step, idx]
      have h1 : (fun i ↦ (step (k + 1) i : Set E)) =
          Function.update (fun i ↦ (step k i : Set E)) idx (L idx : Set E) := funext fun i ↦ by
        by_cases hi : i = idx
        · subst hi; simp [step, idx]
        · simp only [Function.update_of_ne hi, step]
          have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [h0, h1]; exact mixedVolume_mono (K idx) (L idx) (step k) idx (hKL idx)
  have hs0 : (fun i ↦ (step 0 i : Set E)) = fun i ↦ (K i : Set E) := funext fun i ↦ by simp [step]
  have hsn : (fun i ↦ (step n i : Set E)) = fun i ↦ (L i : Set E) :=
    funext fun i ↦ by simp [step, i.isLt]
  rw [← hs0, ← hsn]; exact hchain n le_rfl

/-! ### Low-dimensional witnesses -/

/-- Zero-dimensional mixed volume witness: `V(Fin.elim0) = 1`. -/
theorem mixedVolume_fin_zero_elim0 :
    mixedVolume (Fin.elim0 : Fin 0 → Set (EuclideanSpace ℝ (Fin 0))) = 1 :=
  mixedVolume_fin_zero _

/-- One-dimensional mixed volume witness: the mixed volume of a closed interval `[a, b]` in
`EuclideanSpace ℝ (Fin 1)` equals its length `b - a`. -/
theorem mixedVolume_Icc_fin_one {a b : ℝ} (hab : a ≤ b) :
    mixedVolume (fun _ : Fin 1 ↦
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}) = b - a := by
  rw [mixedVolume_fin_one, Measure.real]
  have hpre : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.toLp_symm_apply,
      mem_ofPred_eq, Fin.forall_fin_one]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 1)).measure_preimage_equiv]
  change (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b)).toReal = b - a
  rw [Measure.pi_pi, Fin.prod_univ_one, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Two-dimensional mixed volume witness: for axis-aligned rectangles `[0, a] × [0, b]` and
`[0, c] × [0, d]` in `EuclideanSpace ℝ (Fin 2)` with `0 ≤ a, b, c, d`, the mixed volume
`V(R₁, R₂)` equals `(a * d + b * c) / 2`. -/
theorem mixedVolumePair_one_rectangle_fin_two {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mixedVolumePair 1
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 a ∧ x 1 ∈ Set.Icc 0 b}
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 c ∧ x 1 ∈ Set.Icc 0 d} =
      (a * d + b * c) / 2 := by
  let R : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun u v ↦ {x | x 0 ∈ Set.Icc 0 u ∧ x 1 ∈ Set.Icc 0 v}
  have hvol : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → volume.real (R u v) = u * v := fun u v hu hv ↦ by
    rw [Measure.real]
    have hpre : R u v = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Icc 0 u else Set.Icc 0 v) := by
      ext x; simp [R, Fin.forall_fin_two]
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 2)).measure_preimage_equiv]
    change (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _).toReal = u * v
    rw [Measure.pi_pi, Fin.prod_univ_two]; simp only [ite_true, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ite_false, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]
  have hadd : R a b + R c d = R (a + c) (b + d) := by
    ext x; simp only [Set.mem_add, R, mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨y, ⟨⟨hy0, hya⟩, ⟨hy1, hyb⟩⟩, z, ⟨⟨hz0, hzc⟩, ⟨hz1, hzd⟩⟩, rfl⟩
      exact ⟨⟨by change 0 ≤ y 0 + z 0; linarith, by change y 0 + z 0 ≤ a + c; linarith⟩,
        ⟨by change 0 ≤ y 1 + z 1; linarith, by change y 1 + z 1 ≤ b + d; linarith⟩⟩
    · rintro ⟨⟨hx0, hxac⟩, ⟨hx1, hxbd⟩⟩
      let y : EuclideanSpace ℝ (Fin 2) :=
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![min (x 0) a, min (x 1) b]
      let z : EuclideanSpace ℝ (Fin 2) :=
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0 - min (x 0) a, x 1 - min (x 1) b]
      refine ⟨y, ⟨⟨le_min hx0 ha, min_le_right _ _⟩, ⟨le_min hx1 hb, min_le_right _ _⟩⟩,
        z, ⟨⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩, ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩⟩, ?_⟩
      · change x 0 - min (x 0) a ≤ c
        rcases le_total (x 0) a with h | h <;>
          [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
      · change x 1 - min (x 1) b ≤ d
        rcases le_total (x 1) b with h | h <;>
          [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
      · ext i; fin_cases i <;> simp [y, z]
  have hpow : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [mixedVolumePair_def, mixedVolume_def, hpow]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Fin.isValue, Fin.val_zero,
    Nat.lt_one_iff, ite_true, Fin.val_one, Nat.one_ne_zero, ite_false,
    show ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 by decide, Nat.reduceSub, pow_zero, pow_one,
    one_mul, neg_one_sq, show (∅ : Finset (Fin 2)) ≠ {0} by decide,
    show (∅ : Finset (Fin 2)) ≠ {1} by decide, show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
    show ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {1} by decide,
    show ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {0, 1} by decide,
    show ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {0, 1} by decide,
    show (0 : Fin 2) ≠ 1 by decide, not_false_eq_true, or_self]
  change (Nat.factorial 2 : ℝ)⁻¹ * (volume.real ({0} : Set (EuclideanSpace ℝ (Fin 2))) +
    (-1 * volume.real (R a b) + (-1 * volume.real (R c d) + volume.real (R a b + R c d)))) =
    (a * d + b * c) / 2
  rw [hadd, hvol a b ha hb, hvol c d hc hd,
    hvol (a + c) (b + d) (add_nonneg ha hc) (add_nonneg hb hd)]
  simp only [Measure.real, measure_singleton, ENNReal.toReal_zero, Nat.factorial_two,
    Nat.cast_ofNat]
  ring

end Convex
