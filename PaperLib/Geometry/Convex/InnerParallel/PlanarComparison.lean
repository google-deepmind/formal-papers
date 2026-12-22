module

public import PaperLib.Geometry.Convex.InnerParallel.Basic
public import PaperLib.Geometry.Convex.InnerParallel.ReverseInradius

import PaperLib.Geometry.Convex.InnerParallel.BallPolytopeArc
import PaperLib.Geometry.Convex.InnerParallel.PlanarSteiner
import PaperLib.Geometry.Convex.InnerParallel.ReverseIsoperimetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Planar Inner-Parallel Perimeter and Area Comparison Against Lenses

This module proves the planar ($n = 2$) inner-parallel perimeter and area comparison theorem for
$\lambda$-convex bodies against perimeter-matched $\lambda$-convex lenses, together with full
$\lambda$-convex lens equality rigidity at every inner-parallel offset $t \in [0, r(L))$.

## Main declarations

- `Convex.planar_lambda_polytope_innerParallel_frontier_le`:
  inner-parallel perimeter comparison for planar $1$-convex polytopes against $1$-convex lenses.
- `Convex.planar_lambda_innerParallel_frontier_le`:
  planar $\lambda$-convex inner-parallel perimeter comparison
  $\mathcal{H}^1(\partial L_t) \le \mathcal{H}^1(\partial K_t)$ on $[0, r(L)]$.
- `Convex.planar_lambda_innerParallel_volume_real_le`:
  planar $\lambda$-convex inner-parallel area comparison
  $\mathrm{vol}_2(L_t) \le \mathrm{vol}_2(K_t)$ on $[0, r(L)]$.
- `Convex.planar_lambda_innerParallel_volume_real_eq_iff`:
  lens equality rigidity
  $\mathrm{vol}_2(K_t) = \mathrm{vol}_2(L_t) \iff \mathrm{IsLambdaLens}\;\lambda\;K$
  at any $t \in [0, r(L))$.
- Non-vacuity and strict-separation witnesses on $\mathbb{R}^2$:
  `Convex.planar_innerParallel_comparison_lens_witness`,
  `Convex.planar_innerParallel_comparison_disk_strict_witness`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Module Function
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Convex

section PlanarInnerParallelComparison

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def phiFn (β : ℝ) : ℝ := 2 * Real.tan (β / 2) - β

private lemma hasDerivAt_phiFn {β : ℝ} (hβ : β ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt phiFn (Real.tan (β / 2) ^ 2) β := by
  have hcos : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  refine ((((Real.hasDerivAt_tan hcos.ne').comp β
    ((hasDerivAt_id β).div_const 2)).const_mul 2).sub (hasDerivAt_id β)).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, div_pow]
  have hcs := Real.cos_sq_add_sin_sq (β / 2); field_simp [hcos.ne']; linarith

private lemma phiFn_div_mono {β M₀ : ℝ} (hβ0 : 0 < β) (hβM : β ≤ M₀) (hM : M₀ < Real.pi) :
    M₀ * phiFn β ≤ β * phiFn M₀ := by
  rcases hβM.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hcont : ∀ b < Real.pi, ContinuousOn phiFn (Icc 0 b) := fun b hb x hx ↦
      (hasDerivAt_phiFn ⟨by linarith [Real.pi_pos, hx.1],
        lt_of_le_of_lt hx.2 hb⟩).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope phiFn (fun x ↦ Real.tan (x / 2) ^ 2) hβ0
      (hcont β (hlt.trans hM)) fun x hx ↦ hasDerivAt_phiFn
        ⟨by linarith [Real.pi_pos, hx.1], hx.2.trans (hlt.trans hM)⟩
    obtain ⟨c₂, hc₂, hmv₂⟩ := exists_hasDerivAt_eq_slope phiFn (fun x ↦ Real.tan (x / 2) ^ 2) hlt
      ((hcont M₀ hM).mono (Icc_subset_Icc hβ0.le le_rfl)) fun x hx ↦
        hasDerivAt_phiFn ⟨by linarith [Real.pi_pos, hβ0, hx.1], hx.2.trans hM⟩
    have htan_lt : Real.tan (c₁ / 2) < Real.tan (c₂ / 2) := Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos, hc₁.1], by linarith [hc₁.2, hlt, hM]⟩
      ⟨by linarith [Real.pi_pos, hβ0, hc₂.1], by linarith [hc₂.2, hM]⟩
      (by linarith [hc₁.2, hc₂.1])
    have htan_nn : 0 ≤ Real.tan (c₁ / 2) := Real.tan_zero ▸ Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by positivity⟩
      ⟨by linarith [Real.pi_pos, hc₁.1], by linarith [hc₁.2, hlt, hM]⟩ (by linarith [hc₁.1])
    have hsq_le : Real.tan (c₁ / 2) ^ 2 ≤ Real.tan (c₂ / 2) ^ 2 :=
      pow_le_pow_left₀ htan_nn htan_lt.le 2
    rw [hmv₁, show phiFn 0 = 0 by simp [phiFn], sub_zero, sub_zero, hmv₂] at hsq_le
    linarith [(div_le_div_iff₀ hβ0 (sub_pos.mpr hlt)).mp hsq_le]

private lemma phiFn_sub_le {a b B : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hB : B < Real.pi) : phiFn b - phiFn a ≤ Real.tan (B / 2) ^ 2 * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope phiFn (fun x ↦ Real.tan (x / 2) ^ 2) hlt
      (fun x hx ↦ (hasDerivAt_phiFn ⟨by linarith [Real.pi_pos, ha0, hx.1],
        lt_of_le_of_lt (hx.2.trans hbB) hB⟩).continuousAt.continuousWithinAt)
      fun x hx ↦ hasDerivAt_phiFn ⟨by linarith [Real.pi_pos, ha0, hx.1],
        (hx.2.trans_le hbB).trans hB⟩
    have htan_le : Real.tan (c / 2) ≤ Real.tan (B / 2) := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos, ha0, hc.1], by linarith [hc.2, hbB, hB]⟩
      ⟨by linarith [Real.pi_pos, ha0, hab, hbB], by linarith [hB]⟩ (by linarith [hc.2, hbB])
    have htan_nn : 0 ≤ Real.tan (c / 2) := Real.tan_zero ▸ Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by positivity⟩
      ⟨by linarith [Real.pi_pos, ha0, hc.1], by linarith [hc.2, hbB, hB]⟩
      (by linarith [ha0, hc.1])
    have hsq : Real.tan (c / 2) ^ 2 ≤ Real.tan (B / 2) ^ 2 := pow_le_pow_left₀ htan_nn htan_le 2
    rwa [hmv, div_le_iff₀ (sub_pos.mpr hlt)] at hsq

private lemma frontier_innerParallel_isLambdaLens_one {M : Set E₂} (hM : IsLambdaLens 1 M)
    {s : ℝ} (hs : s ∈ Ico 0 (SpaceForm.inradius M)) :
    (μHE[1] (frontier (innerParallel s M))).toReal =
      4 * (1 - s) * Real.arccos ((1 - SpaceForm.inradius M) / (1 - s)) := by
  have h1ms : 0 < 1 - s := by
    linarith [hs.2, inradius_le_one_div_of_isLambdaConvexBody (by norm_num) zero_lt_one hM.1]
  rw [frontier_planar_isLambdaLens_eq (one_div_pos.mpr (by linarith) : 0 < 1 / (1 - 1 * s))
      (innerParallel_isLambdaLens (by norm_num) zero_lt_one hM hs),
    inradius_innerParallel hM.1.1 ⟨hs.1, hs.2.le⟩]
  congr 1
  · field_simp [h1ms.ne']
  · congr 1; field_simp [h1ms.ne']; ring

/-- **Inner-Parallel Perimeter Comparison for Planar $1$-Convex Polytopes**: for a $1$-convex
polytope $K \subseteq \mathbb{R}^2$ and a $1$-convex lens $L \subseteq \mathbb{R}^2$ of equal
perimeter, $\mathcal{H}^1(\partial L_t) \le \mathcal{H}^1(\partial K_t)$ for all
$t \in [0, r(L))$. -/
theorem planar_lambda_polytope_innerParallel_frontier_le {K L : Set E₂}
    (hK : IsLambdaPolytope 1 K) (hL : IsLambdaLens 1 L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (SpaceForm.inradius L)) :
    (μHE[1] (frontier (innerParallel t L))).toReal ≤
      (μHE[1] (frontier (innerParallel t K))).toReal := by
  classical
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa [innerParallel_zero] using hper.ge
  let rL := SpaceForm.inradius L; let rK := SpaceForm.inradius K
  have hrL_pos : 0 < rL := inradius_pos_of_isLambdaConvexBody (by norm_num) hL.1
  have hrL_le_rK : rL ≤ rK :=
    (euclidean_reverse_inradius (by norm_num) zero_lt_one hK.1 hL hper).1
  have hrL_le_one : rL ≤ 1 := by
    simpa using inradius_le_one_div_of_isLambdaConvexBody (by norm_num) zero_lt_one hL.1
  rcases hrL_le_one.eq_or_lt with hrL_one | hrL_lt_one
  · have hrK_one : rK = 1 := le_antisymm
      (by simpa using inradius_le_one_div_of_isLambdaConvexBody (by norm_num) zero_lt_one hK.1)
      (hrL_one ▸ hrL_le_rK)
    obtain ⟨oK, hK_ball⟩ := (inradius_eq_one_div_iff_exists_closedBall (by norm_num) zero_lt_one
      hK.1).mp (by simpa using hrK_one)
    obtain ⟨oL, hL_ball⟩ := (inradius_eq_one_div_iff_exists_closedBall (by norm_num) zero_lt_one
      hL.1).mp (by simpa using hrL_one)
    have h1mt : 0 < 1 - t := by linarith [ht.2, hrL_one]
    have hball_ip : ∀ o : E₂,
        (μHE[1] (frontier (innerParallel t (closedBall o (1 / 1))))).toReal =
        2 * Real.pi * (1 - t) := fun o ↦ by
      have hip : innerParallel t (closedBall o (1 / 1)) = closedBall o (1 - t) :=
        Set.ext fun x ↦ by
        simpa using closedBall_subset_closedBall_iff_dist (E := E₂) (x := x) (z := o)
          ht_pos.le (by linarith : t ≤ 1 / 1)
      let Bo : ConvexBody E₂ := ConvexBody.closedBall o _ h1mt.le
      have hint_o : (interior (Bo : Set E₂)).Nonempty := ⟨o, by
        rw [ConvexBody.coe_closedBall]; exact mem_interior_iff_mem_nhds.mpr
          (closedBall_mem_nhds o h1mt)⟩
      have hper_o := Bo.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hint_o
      rw [ConvexBody.coe_closedBall, ConvexBody.planarCauchyPerimeter_closedBall] at hper_o
      rw [hip, ← hper_o]
    rw [hL_ball, hK_ball, hball_ip, hball_ip]
  · obtain ⟨S, hS_ne, hK_eq⟩ := (isLambdaPolytope_iff.mp hK).2
    have hKt_planarBallInter : ∀ s ∈ Ico (0 : ℝ) 1,
      innerParallel s K = planarBallInter S (1 - s) :=
      fun s hs ↦ Set.ext fun x ↦ by
        rw [mem_innerParallel, hK_eq, div_one, subset_iInter₂_iff, mem_planarBallInter]
        exact forall₂_congr fun _ _ ↦ closedBall_subset_closedBall_iff_dist hs.1 hs.2.le
    let fK : ℝ → ℝ := fun s ↦ (μHE[1] (frontier (innerParallel s K))).toReal
    let fL : ℝ → ℝ := fun s ↦ 4 * (1 - s) * Real.arccos ((1 - rL) / (1 - s))
    have hfL_eq : ∀ s ∈ Ico (0 : ℝ) rL, (μHE[1] (frontier (innerParallel s L))).toReal = fL s :=
      fun s hs ↦ frontier_innerParallel_isLambdaLens_one hL hs
    rw [hfL_eq t ⟨ht_pos.le, ht.2⟩]; by_contra! hlt_t
    have hfK_cont : ContinuousOn fK (Icc 0 t) := by
      have hlip : ∀ s₁ ∈ Icc 0 t, ∀ s₂ ∈ Icc 0 t, s₁ ≤ s₂ →
          |fK s₁ - fK s₂| ≤ (fK 0 / (rK - t)) * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
        have hs₁_rK : s₁ ∈ Icc 0 rK := ⟨hs₁.1, hs₁.2.trans (ht.2.le.trans hrL_le_rK)⟩
        have hs₂_rK : s₂ ∈ Icc 0 rK := ⟨hs₂.1, hs₂.2.trans (ht.2.le.trans hrL_le_rK)⟩
        have hanti := antitoneOn_frontier_innerParallel_planar hK.1.1 hK.1.2.1 hK.1.2.2.1
        have hrA₁ : 0 < rK - s₁ := by linarith [hs₁.2, ht.2, hrL_le_rK]
        let θ := (s₂ - s₁) / (rK - s₁)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs₁₂) hrA₁.le
        have hθ1 : θ ≤ 1 := (div_le_one hrA₁).mpr (by linarith [hs₂.2, ht.2, hrL_le_rK])
        have hconc := (concaveOn_frontier_innerParallel_planar hK.1.1 hK.1.2.1 hK.1.2.2.1).2
          hs₁_rK ⟨SpaceForm.inradius_nonneg K, le_rfl⟩ (sub_nonneg.mpr hθ1) hθ0
          (sub_add_cancel 1 θ)
        rw [show (1 - θ) • s₁ + θ • rK = s₂ by
            rw [smul_eq_mul, smul_eq_mul]; dsimp only [θ]; field_simp [hrA₁.ne']; ring,
          smul_eq_mul, smul_eq_mul] at hconc
        have hp_le : (1 - θ) * fK s₁ ≤ fK s₂ := by
          linarith [mul_nonneg hθ0 (ENNReal.toReal_nonneg : 0 ≤ fK rK)]
        have hrKt : 0 < rK - t := by linarith [ht.2, hrL_le_rK]
        have hθ_le : θ ≤ (s₂ - s₁) / (rK - t) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hs₁₂) hrKt (by linarith [hs₁.2])
        rw [abs_of_nonneg (sub_nonneg.mpr (hanti hs₁_rK hs₂_rK hs₁₂)),
          abs_of_nonpos (sub_nonpos.mpr hs₁₂), neg_sub]
        calc fK s₁ - fK s₂ ≤ θ * fK s₁ := by linarith
          _ ≤ ((s₂ - s₁) / (rK - t)) * fK 0 := mul_le_mul hθ_le
              (hanti ⟨le_rfl, SpaceForm.inradius_nonneg K⟩ hs₁_rK hs₁.1)
              ENNReal.toReal_nonneg (by positivity)
          _ = (fK 0 / (rK - t)) * (s₂ - s₁) := by ring
      rw [Metric.continuousOn_iff]; intro s₁ hs₁ ε hε
      let C := fK 0 / (rK - t) + 1
      have hC_pos : 0 < C := by
        have : 0 ≤ fK 0 := ENNReal.toReal_nonneg
        have : 0 < rK - t := by linarith [ht.2, hrL_le_rK]
        positivity
      refine ⟨ε / C, div_pos hε hC_pos, fun s₂ hs₂ hd ↦ ?_⟩
      rw [Real.dist_eq] at hd ⊢
      have hbd : |fK s₁ - fK s₂| ≤ (fK 0 / (rK - t)) * |s₁ - s₂| := by
        rcases le_total s₁ s₂ with h12 | h21
        · exact hlip s₁ hs₁ s₂ hs₂ h12
        · rw [abs_sub_comm, abs_sub_comm s₁ s₂]; exact hlip s₂ hs₂ s₁ hs₁ h21
      have hltC : (fK 0 / (rK - t)) * |s₁ - s₂| < C * (ε / C) :=
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left (abs_sub_comm s₂ s₁ ▸ hd) hC_pos)
      rw [mul_div_cancel₀ _ hC_pos.ne'] at hltC; rw [abs_sub_comm]; linarith
    have hfL_cont : ContinuousOn fL (Icc 0 t) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).mul
        (Real.continuous_arccos.comp_continuousOn ((continuousOn_const).div
          (continuous_const.sub continuous_id).continuousOn fun s hs ↦ by
            linarith [hs.2, ht.2, hrL_lt_one]))
    have hfKt_pos : 0 < fK t := frontier_pos_of_isLambdaConvexBody (by norm_num)
      (innerParallel_isLambdaConvexBody (by norm_num) zero_lt_one hK.1
        ⟨ht_pos.le, ht.2.trans_le hrL_le_rK⟩)
    let βmax := Real.pi - fK t / 2
    have hβmax_lt : βmax < Real.pi := by dsimp only [βmax]; linarith
    let M := Real.tan (βmax / 2) ^ 2 / (2 * (1 - t)) + 1
    let G : ℝ → ℝ := fun s ↦ Real.exp (-2 * M * s) * (fL s - fK s)
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht_pos.le⟩
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hfL_cont.sub hfK_cont))
    have hG0 : G 0 = 0 := by
      dsimp only [G]; rw [← hfL_eq 0 ⟨le_rfl, hrL_pos⟩,
        show fK 0 = (μHE[1] (frontier K)).toReal by simp [fK, innerParallel_zero],
        innerParallel_zero, hper, sub_self, mul_zero]
    have hGs₀_pos : 0 < G s₀ := (mul_pos (Real.exp_pos _) (sub_pos.mpr hlt_t)).trans_le
      (hs₀_max (right_mem_Icc.mpr ht_pos.le))
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun heq ↦ by
      rw [← heq, hG0] at hGs₀_pos; linarith
    have hδ_pos : 0 < fL s₀ - fK s₀ := pos_of_mul_pos_right hGs₀_pos (Real.exp_pos _).le
    let R₀ := 1 - s₀
    have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith [hs₀_mem.2, ht.2, hrL_lt_one]
    let fam := S.powerset.filter fun T ↦ T.Nonempty ∧ planarBallInter T R₀ = planarBallInter S R₀
    obtain ⟨T, hT_fam, hT_min⟩ := fam.exists_min_image Finset.card
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hS_ne, rfl⟩⟩
    obtain ⟨hT_sub, hT_ne, hT_eqR₀⟩ := Finset.mem_filter.mp hT_fam
    rw [Finset.mem_powerset] at hT_sub
    have hint_R₀ : (interior (planarBallInter T R₀)).Nonempty := by
      rw [hT_eqR₀, ← hKt_planarBallInter s₀ ⟨hs₀_pos.le, by linarith [hs₀_mem.2, ht.2,
        hrL_lt_one]⟩]
      exact interior_innerParallel_nonempty_of_lt_inradius hK.1.1 hs₀_pos.le
        (hs₀_mem.2.trans_lt (ht.2.trans_le hrL_le_rK))
    have hno3_R₀ : PlanarNoThreeCircles T R₀ := by
      rcases Nat.lt_or_ge T.card 2 with hcard1 | hcard2
      · exact planarNoThreeCircles_iff.mpr fun z₁ hz₁ z₂ hz₂ _ _ h12 _ _ _ _ ↦
          False.elim (h12 (Finset.card_le_one.mp (by omega : T.card ≤ 1) z₁ hz₁ z₂ hz₂))
      · refine planarNoThreeCircles_of_minimal hint_R₀ fun z hz hsub ↦ ?_
        have her_ne : (T.erase z).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hz]; omega)
        have her_eq : planarBallInter (T.erase z) R₀ = planarBallInter S R₀ := by
          rw [← hT_eqR₀]
          refine Subset.antisymm (fun x hx ↦ mem_planarBallInter.mpr fun w hw ↦ ?_)
            (fun x hx ↦ mem_planarBallInter.mpr fun w hw ↦
              mem_planarBallInter.mp hx w (Finset.mem_of_mem_erase hw))
          by_cases hwz : w = z
          exacts [hwz ▸ mem_closedBall.mp (hsub hx),
            mem_planarBallInter.mp hx w (Finset.mem_erase.mpr ⟨hwz, hw⟩)]
        exact absurd (hT_min (T.erase z) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.erase_subset z T).trans hT_sub), her_ne, her_eq⟩))
          (not_le_of_gt (Finset.card_erase_lt_of_mem hz))
    let V := T.offDiag.filter fun p ↦ planarDiskVertex p.1 p.2 R₀ ∈ planarBallInter T R₀
    have hv_cont : ∀ p ∈ T.offDiag, ContinuousAt (fun r ↦ planarDiskVertex p.1 p.2 r) R₀ :=
      fun p _ ↦ continuousAt_planarDiskVertex p.1 p.2 R₀
    have hev_r : ∀ᶠ r in nhds R₀, R₀ ≤ r → (interior (planarBallInter T r)).Nonempty ∧
        PlanarNoThreeCircles T r ∧
          ∀ p, (p ∈ V ↔ p ∈ T.offDiag ∧ planarDiskVertex p.1 p.2 r ∈ planarBallInter T r) := by
      have h3 : ∀ᶠ r in nhds R₀, ∀ p ∈ V, ∀ w ∈ (T.erase p.1).erase p.2,
          dist (planarDiskVertex p.1 p.2 r) w < r :=
            (Filter.eventually_all_finset V).mpr fun p hp ↦
        (Filter.eventually_all_finset _).mpr fun w hw ↦ by
          obtain ⟨hoff, hvp⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hoff
          have hd := half_dist_lt_of_nonempty_interior_planarBallInter hint_R₀ hp1 hp2
          have hwT := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          exact ContinuousAt.eventually_lt ((hv_cont p hoff).dist continuousAt_const)
            continuousAt_id (lt_of_le_of_ne (mem_planarBallInter.mp hvp w hwT) fun heq ↦
              (planarNoThreeCircles_iff.mp hno3_R₀) p.1 hp1 p.2 hp2 w hwT hp12
                (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1.symm
                (Finset.mem_erase.mp hw).1.symm _ hvp
                ⟨dist_planarDiskVertex_left hp12 hd, dist_planarDiskVertex_right hp12 hd, heq⟩)
      have h4 : ∀ᶠ r in nhds R₀, ∀ p ∈ T.offDiag \ V,
        planarDiskVertex p.1 p.2 r ∉ planarBallInter T r :=
        (Filter.eventually_all_finset _).mpr fun p hp ↦ by
          obtain ⟨hoff, hnV⟩ := Finset.mem_sdiff.mp hp
          have hnmem : planarDiskVertex p.1 p.2 R₀ ∉ planarBallInter T R₀ := fun h ↦
            hnV (Finset.mem_filter.mpr ⟨hoff, h⟩)
          rw [mem_planarBallInter] at hnmem; push Not at hnmem; obtain ⟨w, hwT, hw_gt⟩ := hnmem
          exact (ContinuousAt.eventually_lt continuousAt_id
            ((hv_cont p hoff).dist continuousAt_const) hw_gt).mono fun r hr hmem ↦
              hr.not_ge (mem_planarBallInter.mp hmem w hwT)
      refine (h3.and h4).mono fun r ⟨hr3, hr4⟩ hRle ↦ ?_
      have hr2 : ∀ p ∈ T.offDiag, (dist p.1 p.2 / 2) < r := fun p hp ↦
        (half_dist_lt_of_nonempty_interior_planarBallInter hint_R₀ (Finset.mem_offDiag.mp hp).1
          (Finset.mem_offDiag.mp hp).2.1).trans_le hRle
      have hV_r : ∀ p, p ∈ V ↔
          p ∈ T.offDiag ∧ planarDiskVertex p.1 p.2 r ∈ planarBallInter T r := fun p ↦
        ⟨fun hpV ↦ by
          have hoff := (Finset.mem_filter.mp hpV).1
          obtain ⟨_, _, hp12⟩ := Finset.mem_offDiag.mp hoff
          refine ⟨hoff, mem_planarBallInter.mpr fun w hw ↦ ?_⟩
          by_cases hw1 : w = p.1
          · exact hw1 ▸ (dist_planarDiskVertex_left hp12 (hr2 p hoff)).le
          · by_cases hw2 : w = p.2
            exacts [hw2 ▸ (dist_planarDiskVertex_right hp12 (hr2 p hoff)).le,
              (hr3 p hpV w (Finset.mem_erase.mpr ⟨hw2, Finset.mem_erase.mpr ⟨hw1, hw⟩⟩)).le],
         fun ⟨hoff, hmem⟩ ↦ by by_contra hnV; exact hr4 p (Finset.mem_sdiff.mpr ⟨hoff, hnV⟩) hmem⟩
      refine ⟨hint_R₀.mono (interior_mono fun x hx ↦ mem_planarBallInter.mpr fun z hz ↦
        (mem_planarBallInter.mp hx z hz).trans hRle),
        planarNoThreeCircles_iff.mpr fun z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h13 h23 x hx
          ⟨hx1, hx2, hx3⟩ ↦ ?_, hV_r⟩
      have hoff12 : (z₁, z₂) ∈ T.offDiag := Finset.mem_offDiag.mpr ⟨hz₁, hz₂, h12⟩
      rcases eq_planarDiskVertex_or_swap_of_dist_eq h12 (hr2 (z₁,
        z₂) hoff12) hx1 hx2 with hxv | hxv
      · rw [hxv] at hx hx3; exact (hr3 (z₁, z₂) ((hV_r (z₁, z₂)).mpr ⟨hoff12, hx⟩) z₃
          (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hz₃⟩⟩)).ne hx3
      · rw [hxv] at hx hx3; exact (hr3 (z₂, z₁) ((hV_r (z₂, z₁)).mpr
          ⟨Finset.mem_offDiag.mpr ⟨hz₂, hz₁, h12.symm⟩, hx⟩) z₃
          (Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_erase.mpr ⟨h23.symm, hz₃⟩⟩)).ne hx3
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp hev_r
    let g : ℝ → ℝ := fun r ↦ r * (2 * Real.pi - ∑ p ∈ V, 2 * Real.arcsin ((dist p.1 p.2 / 2) / r))
    have hg_R₀ : g R₀ = fK s₀ := by
      have hper_T := planarCauchyPerimeter_planarBallInter_eq hT_ne hint_R₀ hno3_R₀ (V := V)
        fun _ ↦ Finset.mem_filter
      have hKt_eq : innerParallel s₀ K = planarBallInter T R₀ := by
        rw [hKt_planarBallInter s₀ ⟨hs₀_pos.le, by linarith [hs₀_mem.2, ht.2, hrL_lt_one]⟩,
          hT_eqR₀]
      have hfr := (planarBallInterBody hT_ne (hint_R₀.mono interior_subset))
        |>.planarCauchyPerimeter_eq_frontier_of_nonempty_interior
          (by rwa [coe_planarBallInterBody])
      have hfr_eq : (μHE[1] (frontier ((planarBallInterBody hT_ne
          (hint_R₀.mono interior_subset) : ConvexBody E₂) : Set E₂))).toReal = fK s₀ := by
        dsimp only [fK]; rw [coe_planarBallInterBody, hKt_eq]
      change R₀ * (2 * Real.pi - ∑ p ∈ V, 2 * Real.arcsin ((dist p.1 p.2 / 2) / R₀)) = fK s₀
      linarith
    have hg_ge : ∀ s ∈ Ioo (max 0 (s₀ - η)) s₀, fK s ≤ g (1 - s) := fun s hs ↦ by
      have hr_dist : dist (1 - s) R₀ < η := by
        rw [Real.dist_eq, show (1 - s) - R₀ = s₀ - s by dsimp only [R₀]; ring,
          abs_of_pos (sub_pos.mpr hs.2)]; linarith [(max_lt_iff.mp hs.1).2]
      obtain ⟨hint_r, hno3_r, hV_r⟩ := hη_ball hr_dist (by dsimp only [R₀]; linarith [hs.2])
      have hs0 : 0 ≤ s := ((le_max_left 0 _).trans_lt hs.1).le
      have hKs_eq := hKt_planarBallInter s ⟨hs0, by linarith [hs.2, hs₀_mem.2, ht.2, hrL_lt_one]⟩
      have hint_S : (interior (planarBallInter S (1 - s))).Nonempty := hKs_eq ▸
        interior_innerParallel_nonempty_of_lt_inradius hK.1.1 hs0
          (hs.2.trans_le (hs₀_mem.2.trans (ht.2.le.trans hrL_le_rK)))
      have hmono := ConvexBody.planarCauchyPerimeter_mono
        (A := planarBallInterBody hS_ne (hint_S.mono interior_subset))
        (B := planarBallInterBody hT_ne (hint_r.mono interior_subset))
        (by rw [coe_planarBallInterBody, coe_planarBallInterBody]
            exact fun x hx ↦ mem_planarBallInter.mpr fun z hz ↦
              mem_planarBallInter.mp hx z (hT_sub hz))
      rw [(planarBallInterBody hS_ne
          (hint_S.mono interior_subset)).planarCauchyPerimeter_eq_frontier_of_nonempty_interior
          (by rwa [coe_planarBallInterBody]),
        planarCauchyPerimeter_planarBallInter_eq hT_ne hint_r hno3_r hV_r] at hmono
      simpa [fK, g, coe_planarBallInterBody, hKs_eq] using hmono
    let βOf : E₂ × E₂ → ℝ := fun p ↦ 2 * Real.arcsin ((dist p.1 p.2 / 2) / R₀)
    let Dg : ℝ := -2 * Real.pi - ∑ p ∈ V, phiFn (βOf p)
    have hg_deriv : HasDerivAt (fun s ↦ g (1 - s)) Dg s₀ := by
      have hterm : ∀ p ∈ V, HasDerivAt (fun r ↦ 2 * Real.arcsin ((dist p.1 p.2 / 2) / r))
          (-2 * Real.tan (βOf p / 2) / R₀) R₀ := fun p hp ↦ by
        obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
        have hd : (dist p.1 p.2 / 2) < R₀ :=
          half_dist_lt_of_nonempty_interior_planarBallInter hint_R₀ hp1 hp2
        have hx_pos : 0 < (dist p.1 p.2 / 2) / R₀ :=
          div_pos (div_pos (dist_pos.mpr hp12) two_pos) hR₀_pos
        have hx_lt1 : (dist p.1 p.2 / 2) / R₀ < 1 := (div_lt_one hR₀_pos).mpr hd
        have hquot :
            HasDerivAt (fun r ↦ (dist p.1 p.2 / 2) / r) (-(dist p.1 p.2 / 2) / R₀ ^ 2) R₀ := by
          simpa [div_eq_mul_inv, pow_two, mul_comm, mul_left_comm, neg_div] using
            (hasDerivAt_inv hR₀_pos.ne').const_mul ((dist p.1 p.2) / 2)
        refine (((Real.hasDerivAt_arcsin (by linarith) hx_lt1.ne).comp R₀ hquot).const_mul
          2).congr_deriv ?_
        rw [show βOf p / 2 = Real.arcsin ((dist p.1 p.2 / 2) / R₀) by dsimp only [βOf]; ring,
          Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith) hx_lt1.le, Real.cos_arcsin]
        field_simp [hR₀_pos.ne', (Real.sqrt_pos.mpr (by nlinarith) :
          0 < Real.sqrt (1 - ((dist p.1 p.2 / 2) / R₀) ^ 2)).ne']
      have hg_r : HasDerivAt g (2 * Real.pi + ∑ p ∈ V, phiFn (βOf p)) R₀ := by
        refine ((hasDerivAt_id R₀).mul
          ((hasDerivAt_const R₀ (2 * Real.pi)).sub (HasDerivAt.fun_sum hterm))).congr_deriv ?_
        change 1 * (2 * Real.pi - ∑ p ∈ V, βOf p) +
          R₀ * (0 - ∑ p ∈ V, (-2 * Real.tan (βOf p / 2) / R₀)) =
          2 * Real.pi + ∑ p ∈ V, phiFn (βOf p)
        rw [one_mul, zero_sub, mul_neg, Finset.mul_sum,
          show ∑ p ∈ V, R₀ * (-2 * Real.tan (βOf p / 2) / R₀) =
            ∑ p ∈ V, (-2 * Real.tan (βOf p / 2)) from
            Finset.sum_congr rfl fun _ _ ↦ by field_simp [hR₀_pos.ne']]
        have hphi : -∑ p ∈ V, βOf p - ∑ p ∈ V, -2 * Real.tan (βOf p / 2) =
            ∑ p ∈ V, phiFn (βOf p) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [phiFn]; ring
        linarith
      refine (hg_r.comp s₀ ((hasDerivAt_const s₀ 1).sub (hasDerivAt_id s₀))).congr_deriv ?_
      dsimp only [Dg]; ring
    let βK := Real.pi - fK s₀ / (2 * R₀)
    have hfK_ge : fK t ≤ fK s₀ := antitoneOn_frontier_innerParallel_planar hK.1.1 hK.1.2.1
      hK.1.2.2.1 ⟨hs₀_pos.le, hs₀_mem.2.trans (ht.2.le.trans hrL_le_rK)⟩
      ⟨ht_pos.le, ht.2.le.trans hrL_le_rK⟩ hs₀_mem.2
    have hβK_lt_pi : βK < Real.pi := by
      have : 0 < fK s₀ / (2 * R₀) := div_pos (lt_of_lt_of_le hfKt_pos hfK_ge) (by positivity)
      dsimp only [βK]; linarith
    have hβK_le_max : βK ≤ βmax := by
      have hdiv : fK t / 2 ≤ fK s₀ / (2 * R₀) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]; dsimp only [R₀]
        nlinarith [hs₀_pos, hfKt_pos]
      dsimp only [βK, βmax]; linarith
    have hDg_ge : -2 * Real.pi - 2 * phiFn βK ≤ Dg := by
      rcases V.eq_empty_or_nonempty with hV_emp | hV_ne
      · have hg_2pi : fK s₀ = 2 * Real.pi * R₀ := by rw [← hg_R₀]; simp [g, hV_emp]; ring
        have hβK0 : βK = 0 := by dsimp only [βK]; rw [hg_2pi]; field_simp [hR₀_pos.ne']; ring
        simp [Dg, hV_emp, hβK0, phiFn]
      · have hβ_le : ∀ p ∈ V, 0 < βOf p ∧ βOf p ≤ βK := fun p hp ↦ by
          obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
          have hβ_pos : 0 < βOf p := mul_pos two_pos
            (Real.arcsin_pos.mpr (div_pos (div_pos (dist_pos.mpr hp12) two_pos) hR₀_pos))
          let T₂ : Finset E₂ := {p.1, p.2}
          have hT₂_ne : T₂.Nonempty := ⟨p.1, by simp [T₂]⟩
          have hT₂_sub : T₂ ⊆ T := fun w hw ↦ by
            simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hint₂ : (interior (planarBallInter T₂ R₀)).Nonempty := hint_R₀.mono (interior_mono
            fun x hx ↦ mem_planarBallInter.mpr fun w hw ↦
              mem_planarBallInter.mp hx w (hT₂_sub hw))
          have hno3_2 : PlanarNoThreeCircles T₂ R₀ :=
            planarNoThreeCircles_iff.mpr fun a ha b hb c hc hab hac hbc ↦ by
            simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              rcases hc with rfl | rfl <;> contradiction
          have hq_dichot : ∀ {q : E₂ × E₂}, q ∈ T₂.offDiag → q = p ∨ q = (p.2, p.1) :=
            fun {q} hq ↦ by
            obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq
            simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
            rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
            · exact absurd (h1.trans h2.symm) hqne
            · exact Or.inl (Prod.ext h1 h2)
            · exact Or.inr (Prod.ext h1 h2)
            · exact absurd (h1.trans h2.symm) hqne
          have hV₂ : ∀ q, q ∈ T₂.offDiag ↔
              q ∈ T₂.offDiag ∧ planarDiskVertex q.1 q.2 R₀ ∈ planarBallInter T₂ R₀ := fun q ↦
            ⟨fun hq ↦ by
              obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq
              have hdq := half_dist_lt_of_nonempty_interior_planarBallInter hint₂ hq1 hq2
              refine ⟨hq, mem_planarBallInter.mpr fun w hw ↦ ?_⟩
              simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hq_dichot hq with rfl | rfl <;> rcases hw with rfl | rfl
              exacts [(dist_planarDiskVertex_left hqne hdq).le,
                (dist_planarDiskVertex_right hqne hdq).le,
                (dist_planarDiskVertex_right hqne hdq).le,
                  (dist_planarDiskVertex_left hqne hdq).le], And.left⟩
          have hsum₂ :
              ∑ q ∈ T₂.offDiag, 2 * Real.arcsin ((dist q.1 q.2 / 2) / R₀) = 2 * βOf p := by
            rw [Finset.sum_congr rfl (g := fun _ ↦ βOf p) fun q hq ↦ by
              rcases hq_dichot hq with rfl | rfl <;> simp [βOf, dist_comm],
              Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_pair hp12]
            norm_num
          have hmono₂ := ConvexBody.planarCauchyPerimeter_mono
            (A := planarBallInterBody hT_ne (hint_R₀.mono interior_subset))
            (B := planarBallInterBody hT₂_ne (hint₂.mono interior_subset))
            (by rw [coe_planarBallInterBody, coe_planarBallInterBody]
                exact fun x hx ↦ mem_planarBallInter.mpr fun w hw ↦
                  mem_planarBallInter.mp hx w (hT₂_sub hw))
          rw [planarCauchyPerimeter_planarBallInter_eq hT_ne hint_R₀ hno3_R₀ (V := V)
              (fun _ ↦ Finset.mem_filter),
            planarCauchyPerimeter_planarBallInter_eq hT₂_ne hint₂ hno3_2 hV₂, hsum₂] at hmono₂
          change g R₀ ≤ R₀ * (2 * Real.pi - 2 * βOf p) at hmono₂; rw [hg_R₀] at hmono₂
          have hdiv : fK s₀ / R₀ ≤ 2 * Real.pi - 2 * βOf p :=
            (div_le_iff₀ hR₀_pos).mpr (by linarith : fK s₀ ≤ (2 * Real.pi - 2 * βOf p) * R₀)
          exact ⟨hβ_pos, by dsimp only [βK]; field_simp [hR₀_pos.ne'] at hdiv ⊢; linarith⟩
        obtain ⟨p₁, hp₁⟩ := hV_ne
        have hβK_pos : 0 < βK := (hβ_le p₁ hp₁).1.trans_le (hβ_le p₁ hp₁).2
        have hsum_β : ∑ p ∈ V, βOf p = 2 * βK := by
          have hdiv : fK s₀ / R₀ = 2 * Real.pi - ∑ p ∈ V, βOf p := by
            rw [← hg_R₀]; dsimp only [g, βOf]; exact mul_div_cancel_left₀ _ hR₀_pos.ne'
          dsimp only [βK]; field_simp [hR₀_pos.ne'] at hdiv ⊢; linarith
        have h1 : βK * ∑ p ∈ V, phiFn (βOf p) ≤ (∑ p ∈ V, βOf p) * phiFn βK := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_le_sum fun p hp ↦
            phiFn_div_mono (hβ_le p hp).1 (hβ_le p hp).2 hβK_lt_pi
        rw [hsum_β] at h1
        have hsum_phi := le_of_mul_le_mul_left
          (by linarith : βK * ∑ p ∈ V, phiFn (βOf p) ≤ βK * (2 * phiFn βK)) hβK_pos
        dsimp only [Dg]; linarith
    let βL := Real.pi - fL s₀ / (2 * R₀); let x := (1 - rL) / R₀
    have hx_pos : 0 < x := div_pos (by linarith) hR₀_pos
    have hx_lt1 : x < 1 :=
      (div_lt_one hR₀_pos).mpr (by dsimp only [R₀]; linarith [hs₀_mem.2, ht.2])
    have hβL_eq : βL = 2 * Real.arcsin x := by
      have hfL_div : fL s₀ / (2 * R₀) = 2 * Real.arccos x := by
        change (4 * R₀ * Real.arccos x) / (2 * R₀) = 2 * Real.arccos x
        field_simp [hR₀_pos.ne']; ring
      dsimp only [βL]; rw [hfL_div, Real.arccos_eq_pi_div_two_sub_arcsin]; ring
    have hfL_deriv : HasDerivAt fL (-2 * Real.pi - 2 * phiFn βL) s₀ := by
      have hquot : HasDerivAt (fun s ↦ (1 - rL) / (1 - s)) (x / R₀) s₀ := by
        simpa [x, R₀, div_eq_mul_inv, pow_two, mul_assoc] using
          (((hasDerivAt_const s₀ 1).sub (hasDerivAt_id s₀)).inv hR₀_pos.ne').const_mul (1 - rL)
      refine (((((hasDerivAt_const s₀ 1).sub (hasDerivAt_id s₀)).const_mul 4).mul
        ((Real.hasDerivAt_arccos (by linarith) hx_lt1.ne).comp s₀ hquot))).congr_deriv ?_
      have htan : Real.tan (βL / 2) = x / Real.sqrt (1 - x ^ 2) := by
        rw [hβL_eq, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_eq_sin_div_cos,
          Real.sin_arcsin (by linarith) hx_lt1.le, Real.cos_arcsin]
      dsimp only [phiFn, Function.comp_apply, Pi.sub_apply, id_eq]
      rw [show (1 - rL) / (1 - s₀) = x from rfl, show 1 - s₀ = R₀ from rfl,
        htan, hβL_eq, Real.arccos_eq_pi_div_two_sub_arcsin]
      field_simp [hR₀_pos.ne', (Real.sqrt_pos.mpr (by nlinarith) : 0 < Real.sqrt (1 - x ^ 2)).ne']
      ring
    let H : ℝ → ℝ := fun s ↦ Real.exp (-2 * M * s) * (fL s - g (1 - s))
    let H' : ℝ := Real.exp (-2 * M * s₀) *
      ((-2 * M) * (fL s₀ - fK s₀) + ((-2 * Real.pi - 2 * phiFn βL) - Dg))
    have hH_deriv : HasDerivAt H H' s₀ := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * M * s))
          (Real.exp (-2 * M * s₀) * (-2 * M)) s₀ :=
        (Real.hasDerivAt_exp (-2 * M * s₀)).comp s₀
          (((hasDerivAt_id s₀).const_mul (-2 * M)).congr_deriv (mul_one _))
      refine (hexp.mul (hfL_deriv.sub hg_deriv)).congr_deriv ?_
      dsimp only [Pi.sub_apply, H']; rw [show 1 - s₀ = R₀ from rfl, hg_R₀]; ring
    have hH_nn : 0 ≤ H' := by
      have ha_lt : max 0 (s₀ - η) < s₀ := max_lt hs₀_pos (by linarith)
      refine ge_of_tendsto hH_deriv.tendsto_slope_zero_left (eventually_nhdsWithin_iff.mpr
        (Metric.eventually_nhds_iff.mpr ⟨s₀ - max 0 (s₀ - η), sub_pos.mpr ha_lt,
          fun h hh hneg ↦ ?_⟩))
      have hh_lt0 : h < 0 := mem_Iio.mp hneg; rw [Real.dist_eq, sub_zero, abs_of_neg hh_lt0] at hh
      have hs_mem : s₀ + h ∈ Ioo (max 0 (s₀ - η)) s₀ := ⟨by linarith, by linarith⟩
      have hs_Icc : s₀ + h ∈ Icc 0 t :=
        ⟨((le_max_left 0 _).trans_lt hs_mem.1).le, hs_mem.2.le.trans hs₀_mem.2⟩
      have hH_le : H (s₀ + h) ≤ H s₀ :=
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hg_ge _ hs_mem) _) (Real.exp_pos _).le).trans
          ((hs₀_max hs_Icc).trans_eq (by
            dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq, H]
            rw [show 1 - s₀ = R₀ from rfl, hg_R₀]))
      exact smul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh_lt0.le) (sub_nonpos.mpr hH_le)
    have hβL_nn : 0 ≤ βL := hβL_eq ▸ mul_nonneg two_pos.le (Real.arcsin_pos.mpr hx_pos).le
    have hβLK : βL ≤ βK := by
      have hdiv := div_le_div_of_nonneg_right (sub_pos.mp hδ_pos).le (by positivity : 0 ≤ 2 * R₀)
      dsimp only [βL, βK]; linarith
    have h1 := phiFn_sub_le hβL_nn hβLK hβK_le_max hβmax_lt
    rw [show βK - βL = (fL s₀ - fK s₀) / (2 * R₀) by dsimp only [βK, βL]; ring] at h1
    have h1mt : 0 < 1 - t := by linarith [ht.2, hrL_lt_one]
    have h2 : Real.tan (βmax / 2) ^ 2 * ((fL s₀ - fK s₀) / (2 * R₀)) ≤
        (Real.tan (βmax / 2) ^ 2 / (2 * (1 - t))) * (fL s₀ - fK s₀) := by
      rw [mul_div_assoc', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by dsimp only [R₀]; linarith [hs₀_mem.2])
    have hM_def : 2 * M - 2 = 2 * (Real.tan (βmax / 2) ^ 2 / (2 * (1 - t))) := by
      dsimp only [M]; ring
    have hneg_in : (-2 * M) * (fL s₀ - fK s₀) + ((-2 * Real.pi - 2 * phiFn βL) - Dg) < 0 := by
      linarith
    have hH_neg : H' < 0 := by
      dsimp only [H']; exact mul_neg_of_pos_of_neg (Real.exp_pos (-2 * M * s₀)) hneg_in
    linarith

private lemma frontier_smul_pos_finTwo {c : ℝ} (hc : 0 < c) (A : Set E₂) :
    (μHE[1] (frontier (c • A))).toReal = c * (μHE[1] (frontier A)).toReal := by
  have hfr : frontier (c • A) = c • frontier A := by
    simpa [Set.image_smul] using ((Homeomorph.smulOfNeZero c hc.ne').image_frontier A).symm
  rw [hfr, MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ 1 hc.ne', pow_one,
    ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    show ((‖c‖₊ : NNReal) : ℝ) = c by simp [hc.le]]

private lemma tendsto_frontier_innerParallel_of_tendsto_hausdorffDist {K : Set E₂}
    (hK : IsLambdaConvexBody 1 K) {P : ℕ → Set E₂} (hP_anti : Antitone P) (hKP : ∀ m, K ⊆ P m)
    (hP_body : ∀ m, IsLambdaConvexBody 1 (P m))
    (hP_tend : Tendsto (fun m ↦ Metric.hausdorffDist (P m) K) atTop (nhds 0))
    {s : ℝ} (hs : s ∈ Set.Ico 0 (SpaceForm.inradius K)) :
    Tendsto (fun m ↦ (μHE[1] (frontier (innerParallel s (P m)))).toReal) atTop
      (nhds (μHE[1] (frontier (innerParallel s K))).toReal) := by
  let rK := SpaceForm.inradius K; have hrK_sub : 0 < rK - s := sub_pos.mpr hs.2
  have hK_ne : K.Nonempty := hK.2.2.1.mono interior_subset
  obtain ⟨o, _, hball_o⟩ := exists_closedBall_inradius_subset hK.1 hK_ne
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := (hP_body 0).1.isBounded.exists_pos_norm_le
  let D := M₀ + ‖o‖ + 1; have hD_pos : 0 < D := by positivity
  have hhd_tend : Tendsto (fun m ↦ Metric.hausdorffDist (innerParallel s (P m))
      (innerParallel s K)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    let ε := (rK - s) * (η / 2) / D; have hε_pos : 0 < ε := by positivity
    let θ := ε / (rK - s + ε); have hθ0 : 0 < θ := div_pos hε_pos (by positivity)
    have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hθ_rel : (1 - θ) * ε = θ * (rK - s) := by
      dsimp only [θ]; field_simp [(by positivity : rK - s + ε ≠ 0)]; ring
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hP_tend) ε hε_pos; refine ⟨N, fun m hm ↦ ?_⟩
    have hhd_m : Metric.hausdorffDist (P m) K ≤ ε := by
      have h := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h
      exact h.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    have hle : Metric.hausdorffDist (innerParallel s (P m)) (innerParallel s K) ≤ η / 2 :=
      Metric.hausdorffDist_le_of_mem_dist (half_pos hη).le
        (fun x hx ↦ by
          have hxP0 : x ∈ P 0 := hP_anti (Nat.zero_le m)
            (mem_innerParallel.mp hx (mem_closedBall_self hs.1))
          have hxo : dist x o ≤ D := by
            rw [dist_eq_norm]; exact (norm_sub_le x o).trans (by dsimp [D]; linarith [hM₀ x hxP0])
          let x' := (1 - θ) • x + θ • o
          refine ⟨x', mem_innerParallel.mpr fun y' hy' ↦ ?_, ?_⟩
          · let u := y' - x'; let z := x + u
            have hu : ‖u‖ ≤ s := by simpa [u, mem_closedBall, dist_eq_norm] using hy'
            have hzPm : z ∈ P m := mem_innerParallel.mp hx
              (by rw [mem_closedBall, dist_eq_norm, show z - x = u by simp [z]]; exact hu)
            obtain ⟨w, hwK, hzw_eq⟩ := hK.1.isClosed.exists_infDist_eq_dist hK_ne z
            have hzw : ‖z - w‖ ≤ ε := by
              rw [← dist_eq_norm, ← hzw_eq]; exact (Metric.infDist_le_hausdorffDist_of_mem hzPm
                (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨z, hzPm⟩ hK_ne
                  (hP_body m).1.isBounded hK.1.isBounded)).trans hhd_m
            let q := o + θ⁻¹ • ((1 - θ) • (z - w) + θ • u)
            have hqK : q ∈ K := hball_o (by
              rw [mem_closedBall, dist_eq_norm, show q - o = θ⁻¹ • ((1 - θ) • (z - w) + θ • u) by
                simp [q], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ0.le)]
              have htri := (norm_add_le ((1 - θ) • (z - w)) (θ • u)).trans (by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1.le),
                  Real.norm_of_nonneg hθ0.le]
                nlinarith : ‖(1 - θ) • (z - w)‖ + ‖θ • u‖ ≤ θ * rK)
              exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hθ0.le)).trans_eq
                (inv_mul_cancel_left₀ hθ0.ne' rK))
            have hy_comb : y' = (1 - θ) • w + θ • q := by
              dsimp only [q, z, u, x']; rw [smul_add, smul_inv_smul₀ hθ0.ne']; module
            exact hy_comb ▸ hK.2.1 hwK hqK (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
          · rw [dist_eq_norm, show x - x' = θ • (x - o) by dsimp [x']; module, norm_smul,
              Real.norm_of_nonneg hθ0.le, ← dist_eq_norm]
            exact (mul_le_mul (div_le_div_of_nonneg_left hε_pos.le hrK_sub (by linarith)) hxo
              dist_nonneg (by positivity)).trans_eq
                (by dsimp [ε]; field_simp [hrK_sub.ne', hD_pos.ne']))
        (fun y hy ↦ ⟨y, innerParallel_mono_set (hKP m) hy, by simp [(half_pos hη).le]⟩)
    linarith
  have hint_K := interior_innerParallel_nonempty_of_lt_inradius hK.1 hs.1 hs.2
  let BK := innerParallelBody hK.1 hK.2.1 hK_ne ⟨hs.1, hs.2.le⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hhd_tend) (ε / (2 * Real.pi + 1)) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hint_Pm : (interior (innerParallel s (P m))).Nonempty :=
    hint_K.mono (interior_mono (innerParallel_mono_set (hKP m)))
  have hPm_ne : (P m).Nonempty := hK_ne.mono (hKP m)
  let BPm := innerParallelBody (hP_body m).1 (hP_body m).2.1 hPm_ne ⟨hs.1,
    (innerParallel_nonempty_iff_le_inradius (hP_body m).1 hPm_ne).mp
      (hint_Pm.mono interior_subset)⟩
  have hdiff := ConvexBody.abs_planarCauchyPerimeter_sub_le_hausdorffDist BPm BK
  rw [BPm.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hint_Pm,
    BK.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hint_K,
    show (BPm : Set E₂) = innerParallel s (P m) from coe_innerParallelBody _ _ _ _,
    show (BK : Set E₂) = innerParallel s K from coe_innerParallelBody _ _ _ _] at hdiff
  have hhd_lt := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hhd_lt
  rw [Real.dist_eq]
  have hlt : 2 * Real.pi * Metric.hausdorffDist (innerParallel s (P m)) (innerParallel s K) <
      (2 * Real.pi + 1) * (ε / (2 * Real.pi + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith) Metric.hausdorffDist_nonneg).trans_lt
      (mul_lt_mul_of_pos_left hhd_lt (by positivity))
  rw [mul_div_cancel₀ _ (by positivity)] at hlt; linarith

/-- **Planar $\lambda$-Convex Inner-Parallel Perimeter Comparison**: for $\lambda > 0$, a
$\lambda$-convex body $K \subseteq \mathbb{R}^2$, and a $\lambda$-convex lens
$L \subseteq \mathbb{R}^2$ with $\mathcal{H}^1(\partial K) = \mathcal{H}^1(\partial L)$, we have
$\mathcal{H}^1(\partial L_t) \le \mathcal{H}^1(\partial K_t)$ for every $t \in [0, r(L)]$. -/
theorem planar_lambda_innerParallel_frontier_le {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (SpaceForm.inradius L)) :
    (μHE[1] (frontier (innerParallel t L))).toReal ≤
      (μHE[1] (frontier (innerParallel t K))).toReal := by
  have h_one : ∀ {K₁ L₁ : Set E₂}, IsLambdaConvexBody 1 K₁ → IsLambdaLens 1 L₁ →
      (μHE[1] (frontier K₁)).toReal = (μHE[1] (frontier L₁)).toReal →
      ∀ {s : ℝ}, s ∈ Set.Icc 0 (SpaceForm.inradius L₁) →
        (μHE[1] (frontier (innerParallel s L₁))).toReal ≤
          (μHE[1] (frontier (innerParallel s K₁))).toReal := by
    intro K₁ L₁ hK₁ hL₁ hper₁ s hs
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · obtain ⟨o, e, r, hr0, hr1, rfl⟩ :=
        (isLambdaLens_iff_exists_euclideanLens (by norm_num) zero_lt_one).mp hL₁
      rw [inradius_euclideanLens (by norm_num) zero_lt_one hr0 hr1 o e]
      have hip_eq : innerParallel r (euclideanLens 1 o e r) = {o} := by
        refine Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr ?_)
          (singleton_subset_iff.mpr
            (mem_innerParallel.mpr (closedBall_subset_euclideanLens hr1 o e)))
        rw [mem_innerParallel, euclideanLens_def, subset_inter_iff,
          closedBall_subset_closedBall_iff_dist hr0.le hr1,
          closedBall_subset_closedBall_iff_dist hr0.le hr1, div_one] at hx
        let a := (x - o) - (1 - r) • (e : E₂); let b := (x - o) + (1 - r) • (e : E₂)
        have ha : ‖a‖ ≤ 1 - r := by simpa [a, dist_eq_norm, sub_add_eq_sub_sub] using hx.1
        have hb : ‖b‖ ≤ 1 - r := by
          rw [show b = x - (o - (1 - r) • (e : E₂)) by simp only [b]; abel, ← dist_eq_norm]
          exact hx.2
        have hdiff : ‖a - b‖ = 2 * (1 - r) := by
          rw [show a - b = -(2 * (1 - r)) • (e : E₂) by simp only [a, b]; module,
            norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by linarith [div_one (1 : ℝ) ▸ hr1]), norm_eq_of_mem_sphere e, mul_one]
        have hpar := parallelogram_law_with_norm ℝ a b
        rw [hdiff, show a + b = (2 : ℝ) • (x - o) by simp only [a, b]; module,
          norm_smul, Real.norm_of_nonneg two_pos.le] at hpar
        have hxo0 : ‖x - o‖ * ‖x - o‖ ≤ 0 := by
          nlinarith [mul_self_le_mul_self (norm_nonneg a) ha,
            mul_self_le_mul_self (norm_nonneg b) hb]
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - o)]))
      rw [hip_eq]
      exact (by simpa [ConvexBody.coe_singleton, ConvexBody.planarCauchyPerimeter_singleton] using
        (ConvexBody.singleton o).frontier_le_planarCauchyPerimeter :
          (μHE[1] (frontier ({o} : Set E₂))).toReal ≤ 0).trans ENNReal.toReal_nonneg
    · obtain ⟨P, hP_anti, hKP, hP_poly, hP_tend⟩ :=
        exists_antitone_isLambdaPolytope_tendsto_hausdorffDist (by norm_num) zero_lt_one hK₁
      have hrL₁_le_rK₁ : SpaceForm.inradius L₁ ≤ SpaceForm.inradius K₁ :=
        (euclidean_reverse_inradius (by norm_num) zero_lt_one hK₁ hL₁ hper₁).1
      have hper_tend : Tendsto (fun m ↦ (μHE[1] (frontier (P m))).toReal) atTop
          (nhds (μHE[1] (frontier L₁)).toReal) := by
        simpa [innerParallel_zero, hper₁] using
          tendsto_frontier_innerParallel_of_tendsto_hausdorffDist hK₁ hP_anti hKP
            (fun m ↦ (hP_poly m).1) hP_tend ⟨le_rfl, inradius_pos_of_isLambdaConvexBody
              (by norm_num) hK₁⟩
      have hKt_tend := tendsto_frontier_innerParallel_of_tendsto_hausdorffDist hK₁ hP_anti hKP
        (fun m ↦ (hP_poly m).1) hP_tend ⟨hs.1, hs_lt.trans_le hrL₁_le_rK₁⟩
      choose Lm hLm hLm_per using fun m ↦
        exists_isLambdaLens_same_perimeter (by norm_num) zero_lt_one (hP_poly m).1
      have hinr_tend : Tendsto (fun m ↦ SpaceForm.inradius (Lm m)) atTop
          (nhds (SpaceForm.inradius L₁)) := by
        have hfun : (fun m ↦ SpaceForm.inradius (Lm m)) =
            fun m ↦ (1 / 1 : ℝ) * (1 - Real.cos (1 * (μHE[1] (frontier (P m))).toReal / 4)) :=
          funext fun m ↦ by rw [inradius_planar_isLambdaLens_eq zero_lt_one (hLm m), hLm_per m]
        rw [hfun, inradius_planar_isLambdaLens_eq zero_lt_one hL₁]
        exact ((continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).div_const 4)))).continuousAt).tendsto.comp
            hper_tend
      have hev_lt : ∀ᶠ m in atTop, s < SpaceForm.inradius (Lm m) :=
        hinr_tend.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hs_lt)
      have hLt_tend : Tendsto (fun m ↦ (μHE[1] (frontier (innerParallel s (Lm m)))).toReal) atTop
          (nhds (μHE[1] (frontier (innerParallel s L₁))).toReal) := by
        rw [frontier_innerParallel_isLambdaLens_one hL₁ ⟨hs.1, hs_lt⟩]
        exact ((continuous_const.mul (Real.continuous_arccos.comp
          ((continuous_const.sub continuous_id).div_const (1 - s)))).continuousAt.tendsto.comp
            hinr_tend).congr' (hev_lt.mono fun m hm ↦
              (frontier_innerParallel_isLambdaLens_one (hLm m) ⟨hs.1, hm⟩).symm)
      exact le_of_tendsto_of_tendsto hLt_tend hKt_tend (hev_lt.mono fun m hm ↦
        planar_lambda_polytope_innerParallel_frontier_le (hP_poly m) (hLm m)
          (hLm_per m).symm ⟨hs.1, hm⟩)
  have hK' : IsLambdaConvexBody 1 (lam • K) :=
    div_self hlam.ne' ▸ (isLambdaConvexBody_smul_pos hlam).mpr hK
  have hL' : IsLambdaLens 1 (lam • L) :=
    div_self hlam.ne' ▸ (isLambdaLens_smul_pos hlam).mpr hL
  have hper' : (μHE[1] (frontier (lam • K))).toReal = (μHE[1] (frontier (lam • L))).toReal := by
    rw [frontier_smul_pos_finTwo hlam, frontier_smul_pos_finTwo hlam, hper]
  have hle := h_one hK' hL' hper' (by
    rw [inradius_smul_pos hlam]
    exact ⟨mul_nonneg hlam.le ht.1, mul_le_mul_of_nonneg_left ht.2 hlam.le⟩)
  rw [innerParallel_smul_pos hlam, innerParallel_smul_pos hlam,
    frontier_smul_pos_finTwo hlam, frontier_smul_pos_finTwo hlam] at hle
  exact le_of_mul_le_mul_left hle hlam

private lemma intervalIntegrable_frontier_ip {lam : ℝ} {A : Set E₂}
    (hA : IsLambdaConvexBody lam A)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ SpaceForm.inradius A) :
    IntervalIntegrable (fun s ↦ (μHE[1] (frontier (innerParallel s A))).toReal) volume a b :=
  ((antitoneOn_frontier_innerParallel_planar hA.1 hA.2.1 hA.2.2.1).mono
    (by rw [Set.uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- **Planar $\lambda$-Convex Inner-Parallel Area Comparison**: under the hypotheses of
`planar_lambda_innerParallel_frontier_le`, $\mathrm{vol}_2(L_t) \le \mathrm{vol}_2(K_t)$ for
every $t \in [0, r(L)]$. -/
theorem planar_lambda_innerParallel_volume_real_le {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (SpaceForm.inradius L)) :
    volume.real (innerParallel t L) ≤ volume.real (innerParallel t K) := by
  let rL := SpaceForm.inradius L; let rK := SpaceForm.inradius K
  have hrL_le : rL ≤ rK := (euclidean_reverse_inradius (by norm_num) hlam hK hL hper).1
  let f : Set E₂ → ℝ → ℝ := fun A s ↦ (μHE[1] (frontier (innerParallel s A))).toReal
  have hfK_int₁ : IntervalIntegrable (f K) volume t rL :=
    intervalIntegrable_frontier_ip hK ht.2 ht.1 hrL_le
  rw [volume_real_innerParallel_eq_integral_frontier (by norm_num) hL.1.1 hL.1.2.1 ht,
    volume_real_innerParallel_eq_integral_frontier (by norm_num) hK.1 hK.2.1
      ⟨ht.1, ht.2.trans hrL_le⟩]
  change ∫ s in t..rL, f L s ≤ ∫ s in t..rK, f K s
  rw [← intervalIntegral.integral_add_adjacent_intervals hfK_int₁
    (intervalIntegrable_frontier_ip hK hrL_le (SpaceForm.inradius_nonneg L) le_rfl)]
  linarith [intervalIntegral.integral_mono_on ht.2
    (intervalIntegrable_frontier_ip hL.1 ht.2 ht.1 le_rfl) hfK_int₁ fun s hs ↦
      planar_lambda_innerParallel_frontier_le hlam hK hL hper ⟨ht.1.trans hs.1, hs.2⟩,
    intervalIntegral.integral_nonneg (μ := volume) (f := f K) hrL_le
      fun _ _ ↦ ENNReal.toReal_nonneg]

/-- **Planar $\lambda$-Convex Inner-Parallel Rigidity**: at any $t \in [0, r(L))$, equality
$\mathrm{vol}_2(K_t) = \mathrm{vol}_2(L_t)$ holds iff $K$ is a $\lambda$-convex lens. -/
theorem planar_lambda_innerParallel_volume_real_eq_iff {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (SpaceForm.inradius L)) :
    volume.real (innerParallel t K) = volume.real (innerParallel t L) ↔ IsLambdaLens lam K := by
  let rL := SpaceForm.inradius L; let rK := SpaceForm.inradius K
  obtain ⟨hrL_le, hrig⟩ := euclidean_reverse_inradius (by norm_num) hlam hK hL hper
  refine ⟨fun heq ↦ ?_, fun hK_lens ↦ ?_⟩
  · rcases hrL_le.eq_or_lt with hr_eq | hr_lt
    · exact hrig.mp hr_eq.symm
    · let f : Set E₂ → ℝ → ℝ := fun A s ↦ (μHE[1] (frontier (innerParallel s A))).toReal
      have hanti_K := antitoneOn_frontier_innerParallel_planar hK.1 hK.2.1 hK.2.2.1
      have hfK_int₁ : IntervalIntegrable (f K) volume t rL :=
        intervalIntegrable_frontier_ip hK ht.2.le ht.1 hr_lt.le
      have hvol_eq := heq
      rw [volume_real_innerParallel_eq_integral_frontier (by norm_num) hK.1 hK.2.1
          ⟨ht.1, ht.2.le.trans hr_lt.le⟩,
        volume_real_innerParallel_eq_integral_frontier (by norm_num) hL.1.1 hL.1.2.1
          ⟨ht.1, ht.2.le⟩] at hvol_eq
      change ∫ s in t..rK, f K s = ∫ s in t..rL, f L s at hvol_eq
      rw [← intervalIntegral.integral_add_adjacent_intervals hfK_int₁
        (intervalIntegrable_frontier_ip hK hr_lt.le (SpaceForm.inradius_nonneg L) le_rfl)]
        at hvol_eq
      have htail_le : ∫ s in rL..rK, f K s ≤ 0 := by
        linarith [intervalIntegral.integral_mono_on ht.2.le
          (intervalIntegrable_frontier_ip hL.1 ht.2.le ht.1 le_rfl) hfK_int₁ fun s hs ↦
            planar_lambda_innerParallel_frontier_le hlam hK hL hper ⟨ht.1.trans hs.1, hs.2⟩]
      let m := (rL + rK) / 2; have hrL_nn : 0 ≤ rL := SpaceForm.inradius_nonneg L
      have hm_lt : m < rK := by dsimp only [m]; linarith
      have hrL_lt_m : rL < m := by dsimp only [m]; linarith
      have hm_nn : 0 ≤ m := hrL_nn.trans hrL_lt_m.le
      have hfm_pos : 0 < f K m := frontier_pos_of_isLambdaConvexBody (by norm_num)
        (innerParallel_isLambdaConvexBody (by norm_num) hlam hK ⟨hm_nn, hm_lt⟩)
      have hfK_m₁ : IntervalIntegrable (f K) volume rL m :=
        intervalIntegrable_frontier_ip hK hrL_lt_m.le hrL_nn hm_lt.le
      have hlo : (m - rL) * f K m ≤ ∫ s in rL..m, f K s := by
        simpa [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on hrL_lt_m.le intervalIntegrable_const hfK_m₁ fun s hs ↦
            hanti_K ⟨hrL_nn.trans hs.1, hs.2.trans hm_lt.le⟩ ⟨hm_nn, hm_lt.le⟩ hs.2
      rw [← intervalIntegral.integral_add_adjacent_intervals hfK_m₁
        (intervalIntegrable_frontier_ip hK hm_lt.le hm_nn le_rfl)] at htail_le
      nlinarith [mul_pos (sub_pos.mpr hrL_lt_m) hfm_pos,
        intervalIntegral.integral_nonneg (μ := volume) (f := f K) hm_lt.le
          fun _ _ ↦ ENNReal.toReal_nonneg]
  · have hr_eq : SpaceForm.inradius K = SpaceForm.inradius L := hrig.mpr hK_lens
    have ht_lt : t < 1 / lam :=
      ht.2.trans_le (inradius_le_one_div_of_isLambdaConvexBody (by norm_num) hlam hL.1)
    have h1mt_pos : 0 < 1 - lam * t := by
      have h1 := mul_lt_mul_of_pos_left ht_lt hlam
      rw [mul_one_div_cancel hlam.ne'] at h1; linarith
    have hinr_eq : SpaceForm.inradius (innerParallel t K) =
        SpaceForm.inradius (innerParallel t L) := by
      rw [inradius_innerParallel hK.1 ⟨ht.1, (hr_eq ▸ ht.2).le⟩,
        inradius_innerParallel hL.1.1 ⟨ht.1, ht.2.le⟩, hr_eq]
    exact (frontier_and_volume_eq_of_isLambdaLens_eq_inradius (by norm_num)
      (div_pos hlam h1mt_pos)
      (innerParallel_isLambdaLens (by norm_num) hlam hK_lens ⟨ht.1, hr_eq ▸ ht.2⟩)
      (innerParallel_isLambdaLens (by norm_num) hlam hL ht) hinr_eq).2

end PlanarInnerParallelComparison

/-! ### Section 4: Non-vacuity and strict-separation witnesses on $\mathbb{R}^2$ -/

section Witnesses

/-- Equality non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the canonical $1$-convex lens
`L` of inradius $1 / 2$ has inner parallel lens $L_{1/4}$ at $t = 1/4$ which is a
$(4/3)$-convex lens of inradius $1 / 4$. -/
theorem planar_innerParallel_comparison_lens_witness :
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let L := euclideanLens 1 0 e₀ (1 / 2)
    IsLambdaLens 1 L ∧
      IsLambdaLens (1 / (1 - 1 * (1 / 4 : ℝ))) (innerParallel (1 / 4) L) ∧
      SpaceForm.inradius (innerParallel (1 / 4) L) = 1 / 4 := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  let L := euclideanLens 1 0 e₀ (1 / 2)
  have hL := isLambdaLens_euclideanLens (n := 2) (lam := 1) (r := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have hinr : SpaceForm.inradius L = 1 / 2 :=
    inradius_euclideanLens (by norm_num) zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have ht : (1 / 4 : ℝ) ∈ Set.Ico 0 (SpaceForm.inradius L) := by
    rw [hinr]; constructor <;> norm_num
  exact ⟨hL, innerParallel_isLambdaLens (n := 2) le_rfl zero_lt_one hL ht, by
    rw [inradius_innerParallel hL.1.1 ⟨ht.1, ht.2.le⟩, hinr]; norm_num⟩

/-- Strict-separation witness on `EuclideanSpace ℝ (Fin 2)`: the closed disk `D` of radius
$1 / 2$ is a $1$-convex body that is not a $1$-convex lens, and admits a perimeter-matched
$1$-convex lens `L` whose inner parallel bodies have strictly smaller area at every
$t \in [0, r(L))$. -/
theorem planar_innerParallel_comparison_disk_strict_witness :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
    IsLambdaConvexBody 1 D ∧ ¬ IsLambdaLens 1 D ∧
      ∃ L : Set (EuclideanSpace ℝ (Fin 2)), IsLambdaLens 1 L ∧
        (μHE[1] (frontier D)).toReal = (μHE[1] (frontier L)).toReal ∧
        ∀ t ∈ Set.Ico 0 (SpaceForm.inradius L),
          volume.real (innerParallel t L) < volume.real (innerParallel t D) := by
  obtain ⟨hD, hnot, L, hL, hper, -⟩ := isLambdaConvexBody_not_isLambdaLens_witness
  refine ⟨hD, hnot, L, hL, hper, fun t ht ↦ lt_of_le_of_ne
    (planar_lambda_innerParallel_volume_real_le zero_lt_one hD hL hper ⟨ht.1, ht.2.le⟩)
    fun heq ↦ hnot ((planar_lambda_innerParallel_volume_real_eq_iff zero_lt_one hD hL hper ht).mp
      heq.symm)⟩

end Witnesses
end Convex

end
