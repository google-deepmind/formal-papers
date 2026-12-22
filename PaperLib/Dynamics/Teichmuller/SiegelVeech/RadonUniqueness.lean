module

public import PaperLib.Dynamics.Teichmuller.SiegelVeech.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Uniqueness of Planar $\mathrm{SL}_2(\mathbb{R})$-Invariant Radon Measures

We prove that every $\mathrm{SL}_2(\mathbb{R})$-invariant Radon measure on
$\mathbb{R}^2 \setminus \{0\}$ is a unique nonnegative multiple of planar Lebesgue measure:
1. The horizontal axis has measure zero via countably many disjoint rotations and rational
   diagonal rescalings.
2. In upper-half-plane coordinates $(u, t) \mapsto (u e^t, e^t)$, shear and diagonal invariance
   pin down the ambient measure (`Dynamics.existsUnique_sl2Invariant_radon_ambient`).
3. Pulling back to `{v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}` yields punctured-plane uniqueness
   (`Dynamics.existsUnique_sl2Invariant_radon_punctured`).

## Main declarations

- `Dynamics.existsUnique_sl2Invariant_radon_ambient`
- `Dynamics.existsUnique_sl2Invariant_radon_punctured`
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace Dynamics

section RadonUniqueness

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private noncomputable def sl2Rot (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ),
   by rw [Matrix.det_fin_two]; dsimp; linear_combination Real.cos_sq_add_sin_sq θ⟩

private noncomputable def sl2Diag (a : ℝ) (ha : a ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else 0) else (if j = 0 then 0 else a⁻¹),
   by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ ha]⟩

private def sl2Shear (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else t) else (if j = 0 then 0 else 1),
   by rw [Matrix.det_fin_two]; norm_num⟩

private noncomputable def sl2NegId : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  sl2Diag (-1) (by norm_num)

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma sl2Rot_act (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (sl2PlanarAct (sl2Rot θ) v).ofLp 0 = Real.cos θ * v.ofLp 0 - Real.sin θ * v.ofLp 1 ∧
      (sl2PlanarAct (sl2Rot θ) v).ofLp 1 = Real.sin θ * v.ofLp 0 + Real.cos θ * v.ofLp 1 := by
  rw [sl2PlanarAct_apply, sl2PlanarAct_apply]
  simp only [sl2Rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  norm_num; ring

private lemma sl2Diag_act (a : ℝ) (ha : a ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    (sl2PlanarAct (sl2Diag a ha) v).ofLp 0 = a * v.ofLp 0 ∧
      (sl2PlanarAct (sl2Diag a ha) v).ofLp 1 = a⁻¹ * v.ofLp 1 := by
  rw [sl2PlanarAct_apply, sl2PlanarAct_apply]
  simp [sl2Diag, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sl2Shear_act (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (sl2PlanarAct (sl2Shear t) v).ofLp 0 = v.ofLp 0 + t * v.ofLp 1 ∧
      (sl2PlanarAct (sl2Shear t) v).ofLp 1 = v.ofLp 1 := by
  rw [sl2PlanarAct_apply, sl2PlanarAct_apply]
  simp [sl2Shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sl2NegId_act (v : EuclideanSpace ℝ (Fin 2)) : sl2PlanarAct sl2NegId v = -v := by
  have h := sl2Diag_act (-1) (by norm_num) v
  exact fin2_ext (by simpa [sl2NegId] using h.1) (by simpa [sl2NegId] using h.2)

private lemma norm_sl2Rot_act (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖sl2PlanarAct (sl2Rot θ) v‖ = ‖v‖ := by
  have h := sl2Rot_act θ v
  have hsq : ‖sl2PlanarAct (sl2Rot θ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      h.1, h.2]; simp only [Real.norm_eq_abs, sq_abs]
    linear_combination (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (sl2PlanarAct (sl2Rot θ) v), norm_nonneg v]

private lemma ambient_axis_measure_zero (σ : Measure (EuclideanSpace ℝ (Fin 2))) (h0 : σ {0} = 0)
    (h_radon : ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      K ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ → IsCompact K → σ K < ⊤)
    (h_inv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (E : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet E → (0 : EuclideanSpace ℝ (Fin 2)) ∉ E → σ (sl2PlanarAct g '' E) = σ E) :
    σ {v | v.ofLp 1 = 0} = 0 := by
  let L0 : Set (EuclideanSpace ℝ (Fin 2)) := {v | v.ofLp 0 ∈ Icc 1 2 ∧ v.ofLp 1 = 0}
  have hL0_m : MeasurableSet L0 :=
    (isClosed_Icc.preimage (continuous_coord 0)).measurableSet.inter
      (isClosed_singleton.preimage (continuous_coord 1)).measurableSet
  have hL0_0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ L0 := fun h ↦ by
    have h1 : (1 : ℝ) ≤ 0 := h.1.1; linarith
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2 ∩ {v | 1 ≤ ‖v‖}
  have hK_fin : σ K < ⊤ := h_radon K
    (fun v hv hv0 ↦ by
      have h1 : 1 ≤ ‖v‖ := hv.2; rw [mem_singleton_iff.mp hv0, norm_zero] at h1; linarith)
    ((isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const continuous_norm))
  let θ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hθ_mem : ∀ n, θ n ∈ Icc (0 : ℝ) Real.pi := fun n ↦ ⟨by positivity,
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (by linarith [Real.two_le_pi])⟩
  have hL0_zero : σ L0 = 0 := by
    by_contra hne
    have hdisj : Pairwise (fun m n ↦
        Disjoint (sl2PlanarAct (sl2Rot (θ m)) '' L0) (sl2PlanarAct (sl2Rot (θ n)) '' L0)) := by
      intro m n hmn; rw [Set.disjoint_left]
      rintro _ ⟨v₁, ⟨hv₁x, hv₁y⟩, rfl⟩ ⟨v₂, ⟨hv₂x, hv₂y⟩, heq⟩
      have hx : Real.cos (θ n) * v₂.ofLp 0 = Real.cos (θ m) * v₁.ofLp 0 := by
        have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) heq; dsimp only at h
        rw [(sl2Rot_act (θ n) v₂).1, (sl2Rot_act (θ m) v₁).1, hv₁y, hv₂y] at h; simpa using h
      have hy : Real.sin (θ n) * v₂.ofLp 0 = Real.sin (θ m) * v₁.ofLp 0 := by
        have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) heq; dsimp only at h
        rw [(sl2Rot_act (θ n) v₂).2, (sl2Rot_act (θ m) v₁).2, hv₁y, hv₂y] at h; simpa using h
      have hr1 : 0 < v₁.ofLp 0 := lt_of_lt_of_le zero_lt_one hv₁x.1
      have hsq : v₂.ofLp 0 ^ 2 = v₁.ofLp 0 ^ 2 := by
        linear_combination -v₂.ofLp 0 ^ 2 * Real.cos_sq_add_sin_sq (θ n) +
          v₁.ofLp 0 ^ 2 * Real.cos_sq_add_sin_sq (θ m) +
          (Real.cos (θ n) * v₂.ofLp 0 + Real.cos (θ m) * v₁.ofLp 0) * hx +
          (Real.sin (θ n) * v₂.ofLp 0 + Real.sin (θ m) * v₁.ofLp 0) * hy
      rw [show v₂.ofLp 0 = v₁.ofLp 0 by nlinarith [hv₂x.1]] at hx
      have hθeq : θ m = θ n :=
        Real.injOn_cos (hθ_mem m) (hθ_mem n) (mul_right_cancel₀ hr1.ne' hx).symm
      exact hmn (Nat.cast_injective (by linarith [inv_inj.mp hθeq] : (m : ℝ) = (n : ℝ)))
    have hsub : (⋃ n, sl2PlanarAct (sl2Rot (θ n)) '' L0) ⊆ K := iUnion_subset fun n ↦ by
      rintro _ ⟨v, ⟨hvI, hvy⟩, rfl⟩
      have hnv : ‖v‖ = v.ofLp 0 := by
        have hsq : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hvy]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg v, hvI.1]
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right, norm_sl2Rot_act, hnv] using hvI.2,
        by simpa [norm_sl2Rot_act, hnv] using hvI.1⟩
    have hsum : (∑' n : ℕ, σ (sl2PlanarAct (sl2Rot (θ n)) '' L0)) ≤ σ K := by
      rw [← measure_iUnion hdisj (fun _ ↦ measurableSet_image_sl2PlanarAct _ hL0_m)]
      exact measure_mono hsub
    simp_rw [h_inv _ L0 hL0_m hL0_0, ENNReal.tsum_const, ENat.card_eq_top_of_infinite,
      ENat.toENNReal_top, ENNReal.top_mul hne] at hsum
    exact hK_fin.not_ge hsum
  let Lpos : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 < v.ofLp 0 ∧ v.ofLp 1 = 0}
  have hLpos_sub : Lpos ⊆ ⋃ q : {q : ℚ // 0 < q},
      sl2PlanarAct (sl2Diag (q.val : ℝ) (by exact_mod_cast q.property.ne')) '' L0 :=
          fun v ⟨hvx, hvy⟩ ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (half_lt_self hvx)
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (half_pos hvx) hq1
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v.ofLp 0 / q, 0]
    refine mem_iUnion.mpr ⟨⟨q, Rat.cast_pos.mp hq_pos⟩, w,
      ⟨⟨(one_le_div hq_pos).mpr hq2.le, (div_le_iff₀ hq_pos).mpr (by linarith)⟩, rfl⟩, ?_⟩
    have hd := sl2Diag_act (q : ℝ) hq_pos.ne' w
    exact fin2_ext (hd.1.trans (mul_div_cancel₀ _ hq_pos.ne')) (hd.2.trans (by simp [w, hvy]))
  have hLpos_zero : σ Lpos = 0 := measure_mono_null hLpos_sub
    (measure_iUnion_null fun q ↦ by rw [h_inv _ L0 hL0_m hL0_0, hL0_zero])
  have hLpos_m : MeasurableSet Lpos :=
    (isOpen_Ioi.preimage (continuous_coord 0)).measurableSet.inter
      (isClosed_singleton.preimage (continuous_coord 1)).measurableSet
  have haxis : {v : EuclideanSpace ℝ (Fin 2) | v.ofLp 1 = 0} ⊆
      ({0} ∪ Lpos) ∪ sl2PlanarAct sl2NegId '' Lpos := fun v (hvy : v.ofLp 1 = 0) ↦ by
    rcases lt_trichotomy (v.ofLp 0) 0 with hlt | hx0 | hgt
    · exact Or.inr ⟨-v, ⟨by simp [hlt], by simp [hvy]⟩, by simp [sl2NegId_act]⟩
    · exact Or.inl (Or.inl (fin2_ext hx0 hvy))
    · exact Or.inl (Or.inr ⟨hgt, hvy⟩)
  exact measure_mono_null haxis (measure_union_null (measure_union_null h0 hLpos_zero)
    (by rw [h_inv sl2NegId Lpos hLpos_m (fun h ↦ lt_irrefl (0 : ℝ) h.1), hLpos_zero]))

private noncomputable def planarProdMeasurableEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_planarProdMeasurableEquiv :
    MeasurePreserving planarProdMeasurableEquiv (volume.prod volume) volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

private noncomputable def upperParam (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 * Real.exp p.2, Real.exp p.2]

private lemma continuous_upperParam : Continuous upperParam :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i; · exact continuous_fst.mul (Real.continuous_exp.comp continuous_snd)
    · exact Real.continuous_exp.comp continuous_snd

private noncomputable def upperInv (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (v.ofLp 0 / v.ofLp 1, Real.log (v.ofLp 1))

private lemma upperInv_upperParam (p : ℝ × ℝ) : upperInv (upperParam p) = p :=
  Prod.ext (mul_div_cancel_right₀ p.1 (Real.exp_ne_zero p.2)) (Real.log_exp p.2)

private lemma upperParam_upperInv {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v.ofLp 1) :
    upperParam (upperInv v) = v :=
  fin2_ext (by dsimp [upperParam, upperInv]; rw [Real.exp_log hv, div_mul_cancel₀ _ hv.ne'])
    (Real.exp_log hv)

private lemma measurableEmbedding_upperParam : MeasurableEmbedding upperParam where
  injective := Function.LeftInverse.injective upperInv_upperParam
  measurable := continuous_upperParam.measurable
  measurableSet_image' {S} hS := by
    have hm : Measurable upperInv :=
      ((continuous_coord 0).measurable.div (continuous_coord 1).measurable).prodMk
        (Real.measurable_log.comp (continuous_coord 1).measurable)
    have heq : upperParam '' S = {v | 0 < v.ofLp 1} ∩ upperInv ⁻¹' S := by
      ext v; exact ⟨by
        rintro ⟨p, hp, rfl⟩; exact ⟨Real.exp_pos p.2, by simpa [upperInv_upperParam] using hp⟩,
        fun ⟨hv, hvS⟩ ↦ ⟨upperInv v, hvS, upperParam_upperInv hv⟩⟩
    rw [heq]
    exact ((isOpen_Ioi (a := (0 : ℝ))).preimage (continuous_coord 1)).measurableSet.inter (hm hS)

private lemma volume_image_upperParam (c : ℝ≥0) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (volume.prod (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((c : ℝ) * Real.exp (2 * t))))) S =
      (c : ℝ≥0∞) * volume (upperParam '' S) := by
  let ρ := volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((c : ℝ) * Real.exp (2 * t)))
  have : SFinite ρ := inferInstance
  have hSi := measurableEmbedding_upperParam.measurableSet_image.mpr hS
  rw [← measurePreserving_planarProdMeasurableEquiv.measure_preimage hSi.nullMeasurableSet,
    Measure.prod_apply_symm hS, Measure.prod_apply_symm (planarProdMeasurableEquiv.measurable hSi),
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop)
      (measurable_measure_prodMk_right hS)]
  let g : ℝ → ℝ≥0∞ := fun y ↦
    volume ((fun x : ℝ ↦ (x, y)) ⁻¹' (planarProdMeasurableEquiv ⁻¹' (upperParam '' S)))
  have hsupp : ∫⁻ y, g y = ∫⁻ y in Ioi 0, g y :=
    (setLIntegral_eq_of_support_subset fun y hy ↦ by
      by_contra hy0; apply Function.mem_support.mp hy
      convert measure_empty (μ := (volume : Measure ℝ)); ext x
      simp only [mem_preimage, mem_empty_iff_false, iff_false]; rintro ⟨p, _, hp_eq⟩
      have hp1 : Real.exp p.2 = y := by
        simpa [planarProdMeasurableEquiv, upperParam] using
          congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hp_eq
      exact hy0 (hp1 ▸ Real.exp_pos p.2)).symm
  change (∫⁻ t, ENNReal.ofReal ((c : ℝ) * Real.exp (2 * t)) *
    volume ((fun u : ℝ ↦ (u, t)) ⁻¹' S)) = (c : ℝ≥0∞) * ∫⁻ y, g y
  have hg_meas : Measurable g :=
    measurable_measure_prodMk_right (planarProdMeasurableEquiv.measurable hSi)
  have hgm : Measurable fun x ↦ ENNReal.ofReal |Real.exp x| * g (Real.exp x) :=
    Measurable.mul (by fun_prop) (hg_meas.comp Real.measurable_exp)
  rw [hsupp, ← Real.range_exp, ← image_univ,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn g,
    Measure.restrict_univ, ← lintegral_const_mul _ hgm]
  congr 1 with t
  have hpre : (fun x : ℝ ↦ (x, Real.exp t)) ⁻¹' (planarProdMeasurableEquiv ⁻¹' (upperParam '' S)) =
      Real.exp t • ((fun u : ℝ ↦ (u, t)) ⁻¹' S) := by
    ext x; refine ⟨fun ⟨p, hpS, hp_eq⟩ ↦ ?_, fun ⟨u, huS, hux⟩ ↦
      ⟨(u, t), huS, fin2_ext ((mul_comm _ _).trans hux) rfl⟩⟩
    have hp1 : p.2 = t := Real.exp_injective (by
      simpa [planarProdMeasurableEquiv, upperParam] using
        congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hp_eq)
    have hp0 : p.1 * Real.exp t = x := by
      simpa [planarProdMeasurableEquiv, upperParam, hp1] using
        congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hp_eq
    exact ⟨p.1, by simpa [← hp1] using hpS, by dsimp; linarith⟩
  dsimp only [g]
  rw [hpre, Measure.addHaar_smul_of_nonneg volume (Real.exp_pos t).le, Module.finrank_self,
    pow_one, abs_of_pos (Real.exp_pos t), two_mul, Real.exp_add,
    ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_mul (Real.exp_nonneg t),
    ENNReal.ofReal_coe_nnreal]; ring

private lemma shear_product_decomposition (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ]
    (h_trans : ∀ u₀ : ℝ, μ.map (fun p : ℝ × ℝ ↦ (u₀ + p.1, p.2)) = μ) :
    ∃ ρ : Measure ℝ, IsLocallyFiniteMeasure ρ ∧ μ = volume.prod ρ := by
  let ρ : Measure ℝ := (μ.restrict (Ioc 0 1 ×ˢ univ)).map Prod.snd
  have hρ_comp : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK ↦ by
    rw [Measure.map_apply measurable_snd hK.isClosed.measurableSet,
      Measure.restrict_apply (measurable_snd hK.isClosed.measurableSet)]
    exact lt_of_le_of_lt (measure_mono (t := Icc 0 1 ×ˢ K)
      fun p hp ↦ ⟨Ioc_subset_Icc_self hp.2.1, hp.1⟩) (isCompact_Icc.prod hK).measure_lt_top⟩
  refine ⟨ρ, inferInstance, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  have hrect_bdd : ∀ (J : Set ℝ) (N : ℕ), MeasurableSet J →
      J ⊆ Icc (-(N : ℝ)) (N : ℝ) → μ (A ×ˢ J) = volume A * ρ J := fun J N hJ hJN ↦ by
    let νJ : Measure ℝ := (μ.restrict (univ ×ˢ J)).map Prod.fst
    have hνJ_comp : IsFiniteMeasureOnCompacts νJ := ⟨fun K hK ↦ by
      rw [Measure.map_apply measurable_fst hK.isClosed.measurableSet,
        Measure.restrict_apply (measurable_fst hK.isClosed.measurableSet)]
      exact lt_of_le_of_lt (measure_mono (t := K ×ˢ Icc (-(N : ℝ)) (N : ℝ))
        fun p hp ↦ ⟨hp.1, hJN hp.2.2⟩) (hK.prod isCompact_Icc).measure_lt_top⟩
    have : IsLocallyFiniteMeasure νJ := inferInstance
    have hνJ_inv : νJ.IsAddLeftInvariant := ⟨fun u₀ ↦ by
      ext E hE; have hEu := (measurable_const_add u₀) hE
      have htr : Measurable (fun p : ℝ × ℝ ↦ (u₀ + p.1, p.2)) :=
        ((continuous_const.add continuous_fst).prodMk continuous_snd).measurable
      rw [Measure.map_apply (measurable_const_add u₀) hE, Measure.map_apply measurable_fst hEu,
        Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hEu),
        Measure.restrict_apply (measurable_fst hE), show Prod.fst ⁻¹' ((u₀ + ·) ⁻¹' E) ∩
          (univ ×ˢ J) = (fun p : ℝ × ℝ ↦ (u₀ + p.1, p.2)) ⁻¹' (Prod.fst ⁻¹' E ∩ (univ ×ˢ J))
          by ext ⟨u, t⟩; simp,
        ← Measure.map_apply htr ((measurable_fst hE).inter (MeasurableSet.univ.prod hJ)),
        h_trans u₀]⟩
    let cJ : ℝ≥0 := Measure.addHaarScalarFactor νJ volume
    have hνJ_haar : νJ = (cJ : ℝ≥0∞) • volume := Measure.isAddLeftInvariant_eq_smul νJ volume
    have hνJ_app : ∀ E : Set ℝ, MeasurableSet E → νJ E = μ (E ×ˢ J) := fun E hE ↦ by
      rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
      congr 1; ext ⟨u, t⟩; simp
    have hρJ : ρ J = (cJ : ℝ≥0∞) := by
      have h01 : μ (Ioc 0 1 ×ˢ J) = (cJ : ℝ≥0∞) := by
        rw [← hνJ_app (Ioc 0 1) measurableSet_Ioc, hνJ_haar, smul_apply, smul_eq_mul,
          Real.volume_Ioc]; norm_num
      rw [← h01, Measure.map_apply measurable_snd hJ, Measure.restrict_apply (measurable_snd hJ)]
      congr 1; ext ⟨u, t⟩; simp [and_comm]
    rw [← hνJ_app A hA, hρJ, hνJ_haar, smul_apply, smul_eq_mul, mul_comm]
  have hB_union : B = ⋃ N : ℕ, B ∩ Icc (-(N : ℝ)) (N : ℝ) := by
    ext t; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    exact ⟨fun ht ↦ let ⟨N, hN⟩ := exists_nat_ge |t|; ⟨N, ht, abs_le.mp hN⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  have hmono_B : Monotone (fun N : ℕ ↦ B ∩ Icc (-(N : ℝ)) (N : ℝ)) := fun m n hmn t ⟨ht, h1, h2⟩ ↦
    ⟨ht, by linarith [Nat.cast_le (α := ℝ).mpr hmn], by linarith [Nat.cast_le (α := ℝ).mpr hmn]⟩
  have hmono_AB : Monotone (fun N : ℕ ↦ A ×ˢ (B ∩ Icc (-(N : ℝ)) (N : ℝ))) :=
    fun _ _ hmn ↦ prod_mono Subset.rfl (hmono_B hmn)
  rw [show A ×ˢ B = ⋃ N : ℕ, A ×ˢ (B ∩ Icc (-(N : ℝ)) (N : ℝ)) by rw [← prod_iUnion, ← hB_union],
    hmono_AB.measure_iUnion]
  conv_rhs => rw [hB_union, hmono_B.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_congr fun N ↦ hrect_bdd _ N (hB.inter measurableSet_Icc) inter_subset_right

private lemma upperHalfPlane_ambient_eq (σ : Measure (EuclideanSpace ℝ (Fin 2)))
    (h_radon : ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      K ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ → IsCompact K → σ K < ⊤)
    (h_inv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (E : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet E → (0 : EuclideanSpace ℝ (Fin 2)) ∉ E → σ (sl2PlanarAct g '' E) = σ E) :
    ∃ c : ℝ≥0, ∀ E : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E → (∀ v ∈ E, 0 < v.ofLp 1) → σ E = (c : ℝ≥0∞) * volume E := by
  let μ : Measure (ℝ × ℝ) := σ.comap upperParam
  have hΦ_0 : ∀ S : Set (ℝ × ℝ), (0 : EuclideanSpace ℝ (Fin 2)) ∉ upperParam '' S := by
    rintro S ⟨p, _, hp0⟩; have h := Real.exp_pos p.2; change 0 < (upperParam p).ofLp 1 at h
    rw [hp0] at h; exact lt_irrefl (0 : ℝ) h
  have hμ_comp : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ by
    rw [measurableEmbedding_upperParam.comap_apply]
    exact h_radon _ (fun _ hv hv0 ↦ hΦ_0 K (mem_singleton_iff.mp hv0 ▸ hv))
      (hK.image continuous_upperParam)⟩
  have : IsLocallyFiniteMeasure μ := inferInstance
  have hμ_trans : ∀ u₀ : ℝ, μ.map (fun p : ℝ × ℝ ↦ (u₀ + p.1, p.2)) = μ := fun u₀ ↦ by
    ext S hS
    have htr : Measurable (fun p : ℝ × ℝ ↦ (u₀ + p.1, p.2)) :=
      ((continuous_const.add continuous_fst).prodMk continuous_snd).measurable
    rw [Measure.map_apply htr hS, measurableEmbedding_upperParam.comap_apply,
      measurableEmbedding_upperParam.comap_apply]
    have himg : upperParam '' ((fun p : ℝ × ℝ ↦ (u₀ + p.1, p.2)) ⁻¹' S) =
        sl2PlanarAct (sl2Shear (-u₀)) '' (upperParam '' S) := by
      ext v; constructor
      · rintro ⟨⟨u, t⟩, hpS, rfl⟩; have hs := sl2Shear_act (-u₀) (upperParam (u₀ + u, t))
        exact ⟨upperParam (u₀ + u, t), ⟨(u₀ + u, t), hpS, rfl⟩,
          fin2_ext (hs.1.trans (by dsimp [upperParam]; ring)) hs.2⟩
      · rintro ⟨_, ⟨⟨u', t⟩, hpS, rfl⟩, rfl⟩; have hs := sl2Shear_act (-u₀) (upperParam (u', t))
        exact ⟨(u' - u₀, t), by simpa using hpS,
          fin2_ext ((by dsimp [upperParam]; ring : _ = _).trans hs.1.symm) hs.2.symm⟩
    rw [himg, h_inv (sl2Shear (-u₀)) _ (measurableEmbedding_upperParam.measurableSet_image.mpr hS)
      (hΦ_0 S)]
  obtain ⟨ρ, hρ_loc, hμ_prod⟩ := shear_product_decomposition μ hμ_trans
  have hρ_scale : ∀ (s : ℝ) (B : Set ℝ), MeasurableSet B →
      ρ ((s + ·) ⁻¹' B) = ENNReal.ofReal (Real.exp (-2 * s)) * ρ B := fun s B hB ↦ by
    have hBs := (measurable_const_add s) hB
    rw [show ρ ((s + ·) ⁻¹' B) = μ (Ioc 0 1 ×ˢ ((s + ·) ⁻¹' B)) by
          rw [hμ_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num,
      show ENNReal.ofReal (Real.exp (-2 * s)) * ρ B = μ (Ioc 0 (Real.exp (-2 * s)) ×ˢ B) by
          rw [hμ_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero],
      measurableEmbedding_upperParam.comap_apply, measurableEmbedding_upperParam.comap_apply]
    let g_s := sl2Diag (Real.exp (-s)) (Real.exp_ne_zero (-s))
    have hpt : ∀ u t : ℝ, sl2PlanarAct g_s (upperParam (u, t)) =
        upperParam (Real.exp (-2 * s) * u, s + t) := fun u t ↦ by
      have hd := sl2Diag_act (Real.exp (-s)) (Real.exp_ne_zero (-s)) (upperParam (u, t))
      refine fin2_ext (hd.1.trans ?_) (hd.2.trans ?_) <;> dsimp [upperParam]
      · rw [Real.exp_add, show Real.exp (-2 * s) * u * (Real.exp s * Real.exp t) =
          (Real.exp (-2 * s) * Real.exp s) * (u * Real.exp t) by ring, ← Real.exp_add]
        congr 2; ring
      · rw [← Real.exp_neg, neg_neg, Real.exp_add]
    have himg : upperParam '' (Ioc 0 (Real.exp (-2 * s)) ×ˢ B) =
        sl2PlanarAct g_s '' (upperParam '' (Ioc 0 1 ×ˢ ((s + ·) ⁻¹' B))) := by
      ext v; constructor
      · rintro ⟨⟨u', t'⟩, ⟨hu', ht'⟩, rfl⟩
        have hu : Real.exp (2 * s) * u' ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos (Real.exp_pos _) hu'.1,
          (mul_le_mul_of_nonneg_left hu'.2 (Real.exp_nonneg _)).trans_eq
            (by rw [← Real.exp_add]; simp)⟩
        refine ⟨upperParam (Real.exp (2 * s) * u', t' - s),
          ⟨_, ⟨hu, by change s + (t' - s) ∈ B; simpa using ht'⟩, rfl⟩, (hpt _ _).trans ?_⟩
        congr 1; exact Prod.ext (by dsimp; rw [← mul_assoc, ← Real.exp_add]; simp) (by dsimp; ring)
      · rintro ⟨_, ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩, rfl⟩
        exact ⟨(Real.exp (-2 * s) * u, s + t),
          ⟨⟨mul_pos (Real.exp_pos _) hu.1, mul_le_of_le_one_right (Real.exp_nonneg _) hu.2⟩, ht⟩,
          (hpt u t).symm⟩
    rw [himg, h_inv g_s _
      (measurableEmbedding_upperParam.measurableSet_image.mpr (measurableSet_Ioc.prod hBs))
      (hΦ_0 _)]
  let w_neg : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-2 * t))
  let w_pos : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (2 * t))
  have hw_neg : Measurable w_neg := by fun_prop
  have hw_pos : Measurable w_pos := by fun_prop
  let τ : Measure ℝ := ρ.withDensity w_neg
  have : IsLocallyFiniteMeasure τ := ⟨fun t₀ ↦ by
    obtain ⟨U, hUt, hUopen, hUfin⟩ := ρ.exists_isOpen_measure_lt_top t₀
    have hVm : MeasurableSet (U ∩ Ioi (t₀ - 1)) := hUopen.measurableSet.inter measurableSet_Ioi
    refine ⟨U ∩ Ioi (t₀ - 1), Filter.inter_mem (hUopen.mem_nhds hUt)
      (isOpen_Ioi.mem_nhds (by simp)), ?_⟩
    rw [withDensity_apply _ hVm]
    refine (setLIntegral_mono' hVm fun t ht ↦
      ENNReal.ofReal_le_ofReal (q := Real.exp (-2 * (t₀ - 1)))
        (Real.exp_le_exp.mpr (by have : t₀ - 1 < t := ht.2; linarith))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono inter_subset_left).trans_lt hUfin)⟩
  have hτ_inv : τ.IsAddLeftInvariant := ⟨fun s ↦ by
    ext B hB; have hBs := (measurable_const_add s) hB
    rw [Measure.map_apply (measurable_const_add s) hB, withDensity_apply _ hBs,
      withDensity_apply _ hB, ← lintegral_indicator hBs, ← lintegral_indicator hB]
    have hd_map : ρ.map (s + ·) = ENNReal.ofReal (Real.exp (-2 * s)) • ρ := by
      ext J hJ; rw [Measure.map_apply (measurable_const_add s) hJ, smul_apply, smul_eq_mul,
        hρ_scale s J hJ]
    have hfun : ∀ t, ((s + ·) ⁻¹' B).indicator w_neg t =
        ENNReal.ofReal (Real.exp (2 * s)) * (B.indicator w_neg ∘ (s + ·)) t := fun t ↦ by
      by_cases ht : s + t ∈ B
      · simp only [Function.comp_apply, indicator_of_mem (show t ∈ (s + ·) ⁻¹' B from ht),
          indicator_of_mem ht, w_neg, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 1; ring_nf
      · simp [Function.comp_apply, indicator_of_notMem (show t ∉ (s + ·) ⁻¹' B from ht),
          indicator_of_notMem ht]
    simp_rw [hfun]
    rw [lintegral_const_mul _ ((hw_neg.indicator hB).comp (measurable_const_add s)),
      Function.comp_def, ← lintegral_map (hw_neg.indicator hB) (measurable_const_add s),
      hd_map, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; simp⟩
  let c : ℝ≥0 := Measure.addHaarScalarFactor τ volume
  have hτ_haar : τ = (c : ℝ≥0∞) • volume := Measure.isAddLeftInvariant_eq_smul τ volume
  have hρ_eq :
      ρ = volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((c : ℝ) * Real.exp (2 * t))) := by
    have h1 : w_neg * w_pos = 1 := funext fun t ↦ by
      simp [w_neg, w_pos, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have hrec : ρ = τ.withDensity w_pos := by
      rw [← withDensity_mul _ hw_neg hw_pos, h1, withDensity_one]
    rw [hrec, hτ_haar]; ext B hB
    rw [withDensity_apply _ hB, withDensity_apply _ hB, Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hw_pos]
    exact lintegral_congr fun t ↦ by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
  refine ⟨c, fun E hE hEpos ↦ ?_⟩
  have hE_img : upperParam '' (upperParam ⁻¹' E) = E :=
    image_preimage_eq_iff.mpr fun v hv ↦ ⟨upperInv v, upperParam_upperInv (hEpos v hv)⟩
  rw [← hE_img, ← measurableEmbedding_upperParam.comap_apply σ (upperParam ⁻¹' E),
    show σ.comap upperParam = μ from rfl, hμ_prod, hρ_eq,
    volume_image_upperParam c (continuous_upperParam.measurable hE)]

/-- **Ambient uniqueness of $\mathrm{SL}_2(\mathbb{R})$-invariant Radon measures on
$\mathbb{R}^2 \setminus \{0\}$**: every Borel measure $\sigma$ on `EuclideanSpace ℝ (Fin 2)` with
$\sigma(\{0\}) = 0$, finite on compact subsets of $\mathbb{R}^2 \setminus \{0\}$, and invariant
under `Dynamics.sl2PlanarAct` on Borel subsets of $\mathbb{R}^2 \setminus \{0\}$ equals
`ENNReal.ofReal c • volume` for a unique real constant $c \ge 0$. -/
theorem existsUnique_sl2Invariant_radon_ambient (σ : Measure (EuclideanSpace ℝ (Fin 2)))
    (h0 : σ {0} = 0)
    (h_radon : ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      K ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ → IsCompact K → σ K < ⊤)
    (h_inv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (E : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet E → (0 : EuclideanSpace ℝ (Fin 2)) ∉ E → σ (sl2PlanarAct g '' E) = σ E) :
    ∃! c : ℝ, 0 ≤ c ∧ σ = ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have haxis := ambient_axis_measure_zero σ h0 h_radon h_inv
  obtain ⟨c0, hupper⟩ := upperHalfPlane_ambient_eq σ h_radon h_inv
  have haxis_vol : volume {v : EuclideanSpace ℝ (Fin 2) | v.ofLp 1 = 0} = 0 := by
    have hm : MeasurableSet (planarProdMeasurableEquiv '' (univ ×ˢ {(0 : ℝ)})) :=
      planarProdMeasurableEquiv.measurableSet_image.mpr
        (MeasurableSet.univ.prod (measurableSet_singleton 0))
    refine measure_mono_null (t := planarProdMeasurableEquiv '' (univ ×ˢ {(0 : ℝ)}))
      (fun v (hvy : v.ofLp 1 = 0) ↦ ⟨(v.ofLp 0, 0), ⟨trivial, rfl⟩, fin2_ext rfl hvy.symm⟩) ?_
    rw [← measurePreserving_planarProdMeasurableEquiv.measure_preimage hm.nullMeasurableSet,
      planarProdMeasurableEquiv.preimage_image, Measure.prod_prod]; simp
  have hlower : ∀ E : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E → (∀ v ∈ E, v.ofLp 1 < 0) → σ E = (c0 : ℝ≥0∞) * volume E := fun E hE hEn ↦ by
    have hE'_m := measurableSet_image_sl2PlanarAct sl2NegId hE
    rw [← h_inv sl2NegId E hE (fun h ↦ lt_irrefl (0 : ℝ) (hEn 0 h)),
      hupper _ hE'_m (by rintro _ ⟨v, hvE, rfl⟩; simp [sl2NegId_act, hEn v hvE]),
      ← (measurePreserving_sl2PlanarAct sl2NegId).measure_preimage hE'_m.nullMeasurableSet,
      (sl2PlanarAct_injective sl2NegId).preimage_image]
  have hσ_eq : σ = ENNReal.ofReal (c0 : ℝ) • volume := by
    rw [ENNReal.ofReal_coe_nnreal]; ext E hE
    let Epos := E ∩ {v | 0 < v.ofLp 1}; let Eneg := E ∩ {v | v.ofLp 1 < 0}
    let Ezero := E ∩ {v | v.ofLp 1 = 0}
    have hpart : E = (Epos ∪ Eneg) ∪ Ezero := by
      ext v; simp only [Epos, Eneg, Ezero, mem_union, mem_inter_iff, mem_ofPred_eq]
      rcases lt_trichotomy (v.ofLp 1) 0 with hlt | hy0 | hgt <;> tauto
    have hdisj1 : Disjoint Epos Eneg := Set.disjoint_left.mpr fun v h1 h2 ↦
      lt_asymm (show 0 < v.ofLp 1 from h1.2) (show v.ofLp 1 < 0 from h2.2)
    have hdisj2 : Disjoint (Epos ∪ Eneg) Ezero := Set.disjoint_left.mpr fun v h12 h0' ↦
      h12.elim (fun h1 ↦ (show 0 < v.ofLp 1 from h1.2).ne' h0'.2)
        (fun h2 ↦ (show v.ofLp 1 < 0 from h2.2).ne h0'.2)
    have hm1 := hE.inter ((isOpen_Ioi (a := (0 : ℝ))).preimage (continuous_coord 1)).measurableSet
    have hm2 := hE.inter ((isOpen_Iio (a := (0 : ℝ))).preimage (continuous_coord 1)).measurableSet
    have hm3 := hE.inter
      ((isClosed_singleton (x := (0 : ℝ))).preimage (continuous_coord 1)).measurableSet
    rw [hpart, measure_union hdisj2 hm3, measure_union hdisj1 hm2, smul_apply,
      measure_union hdisj2 hm3, measure_union hdisj1 hm2, smul_eq_mul,
      measure_mono_null inter_subset_right haxis, measure_mono_null inter_subset_right haxis_vol,
      add_zero, add_zero, hupper Epos hm1 (fun _ hv ↦ hv.2), hlower Eneg hm2 (fun _ hv ↦ hv.2),
      ← mul_add]
  refine ⟨(c0 : ℝ), ⟨NNReal.coe_nonneg c0, hσ_eq⟩, fun c' ⟨hc', hc'_eq⟩ ↦ ?_⟩
  let Q := planarProdMeasurableEquiv '' (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2)
  have hmQ : MeasurableSet Q := planarProdMeasurableEquiv.measurableSet_image.mpr
    (measurableSet_Icc.prod measurableSet_Icc)
  have hvolQ : volume Q = 1 := by
    rw [← measurePreserving_planarProdMeasurableEquiv.measure_preimage hmQ.nullMeasurableSet,
      planarProdMeasurableEquiv.preimage_image, Measure.prod_prod, Real.volume_Icc]; norm_num
  exact (ENNReal.ofReal_eq_ofReal_iff hc' (NNReal.coe_nonneg c0)).mp (by
    simpa [smul_apply, smul_eq_mul, hvolQ] using
      congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m Q) (hc'_eq.symm.trans hσ_eq))

/-- **Uniqueness of $\mathrm{SL}_2(\mathbb{R})$-invariant Radon measures on
$\mathbb{R}^2 \setminus \{0\}$**: every locally finite Borel measure $\sigma$ on
`{v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}` invariant under $\mathrm{SL}_2(\mathbb{R})$ is a unique
nonnegative real multiple of `Measure.comap Subtype.val volume`. -/
theorem existsUnique_sl2Invariant_radon_punctured
    (σ : Measure {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) [IsLocallyFiniteMeasure σ]
    (h_inv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (E : Set {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}),
      MeasurableSet E → σ (sl2PuncturedHomeomorph g '' E) = σ E) :
    ∃! c : ℝ, 0 ≤ c ∧ σ = ENNReal.ofReal c •
      Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hpunc_emb :
      MeasurableEmbedding (Subtype.val : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} → _) :=
    MeasurableEmbedding.subtypeVal isOpen_compl_singleton.measurableSet
  let σa : Measure (EuclideanSpace ℝ (Fin 2)) := σ.map Subtype.val
  have hσa0 : σa {0} = 0 := by
    rw [Measure.map_apply continuous_subtypeVal.measurable (measurableSet_singleton 0)]
    convert measure_empty (μ := σ); ext v; simp [v.property]
  have hσa_radon : ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      K ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ → IsCompact K → σa K < ⊤ := fun K hK0 hK ↦ by
    rw [Measure.map_apply continuous_subtypeVal.measurable hK.isClosed.measurableSet]
    have himg : range (fun w : K ↦ (⟨w.val, hK0 w.property⟩ : {v : EuclideanSpace ℝ
        (Fin 2) // v ≠ 0})) =
        Subtype.val ⁻¹' K := by
      ext v; exact ⟨by rintro ⟨w, rfl⟩; exact w.property, fun hv ↦ ⟨⟨v.val, hv⟩, rfl⟩⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [← himg]; exact (isCompact_range (continuous_subtypeVal.subtype_mk _)).measure_lt_top
  have hσa_inv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (E : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet E → (0 : EuclideanSpace ℝ (Fin 2)) ∉ E → σa (sl2PlanarAct g '' E) = σa E := by
    intro g E hE hE0; dsimp only [σa]
    rw [Measure.map_apply continuous_subtypeVal.measurable (measurableSet_image_sl2PlanarAct g hE),
      Measure.map_apply continuous_subtypeVal.measurable hE]
    have hpre : (Subtype.val ⁻¹' (sl2PlanarAct g '' E) :
        Set {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) =
        sl2PuncturedHomeomorph g '' (Subtype.val ⁻¹' E) := by
      ext v
      exact ⟨fun ⟨w, hwE, hwv⟩ ↦
          ⟨⟨w, fun h ↦ hE0 (h ▸ hwE)⟩, hwE, Subtype.ext (by simpa using hwv)⟩,
        by rintro ⟨w, hwE, rfl⟩; exact ⟨w.val, hwE, by simp⟩⟩
    rw [hpre, h_inv g _ (continuous_subtypeVal.measurable hE)]
  obtain ⟨c, ⟨hc_nn, hc_eq⟩, hc_uniq⟩ :=
    existsUnique_sl2Invariant_radon_ambient σa hσa0 hσa_radon hσa_inv
  refine ⟨c, ⟨hc_nn, ?_⟩, fun c' ⟨hc'_nn, hc'_eq⟩ ↦ hc_uniq c' ⟨hc'_nn, ?_⟩⟩
  · rw [← hpunc_emb.comap_map σ, show σ.map Subtype.val = σa from rfl, hc_eq]; ext E hE
    rw [hpunc_emb.comap_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      hpunc_emb.comap_apply]
  · ext B hB
    rw [Measure.map_apply continuous_subtypeVal.measurable hB, hc'_eq, smul_apply, smul_eq_mul,
      smul_apply, smul_eq_mul, hpunc_emb.comap_apply]
    rw [show Subtype.val '' (Subtype.val ⁻¹' B : Set {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) =
      B \ {0} by ext x; simp [and_comm],
      measure_sdiff_null (by simp : volume ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0)]

end RadonUniqueness

end Dynamics
