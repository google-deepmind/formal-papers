module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Walsh Stochastic Calculus: Localization, Adaptedness, and Martingale Structure

Operational martingale properties of the whole-line adapted Walsh stochastic integral
`ProbabilityTheory.IsLineWalshIntegralFor`:

* Future-multiplier localization $J(\mathbf{1}_{(s, \infty)} Y H) =^{\mathrm{a.e.}}
  Y \cdot J(\mathbf{1}_{(s, \infty)} H)$ and event localization on $A \in \mathcal{F}_s$.
* Conditional zero mean, conditional Itô–Walsh isometry, and past-future orthogonality.
* Closedness of $m$-measurable classes in $L^p(\mu)$ and $\mathcal{F}_t$-adaptedness of both
  $J(\mathbf{1}_{\{r \le t\}} H)$ and $\int_{\{r \le t\}} H^2 \, d\nu$.
* Martingale and quadratic-variation martingale theorems `IsLineWalshIntegralFor.isAeMartingaleOn`
  and `IsLineWalshIntegralFor.quad_isAeMartingaleOn`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section Localization

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

/-- Elementary deterministic and predictable-rectangle generators of
`lineWalshPredictableSubspace`. -/
private def walshPredGenSet (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) :=
  {v | (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod μ)),
      (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ v = h_lp.toLp _) ∨
    ∃ (a b : ℝ) (φ : ℝ → ℝ) (Z : Ω → ℝ)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0) 2
          (posHalfLineSpaceTimeMeasure.prod μ)),
      0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Z ∧
        MemLp Z ⊤ μ ∧ v = h_lp.toLp _}

/-- **Localization identity**: for $s \ge 0$, any bounded $\mathcal{F}_s$-measurable $Y$, and any
predictable integrand $H$, $J(\mathbf{1}_{(s, \infty)} Y H) =^{\mathrm{a.e.}}
Y \cdot J(\mathbf{1}_{(s, \infty)} H)$. -/
theorem IsLineWalshIntegralFor.mul_future_bounded_ae_eq
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {s : ℝ} (hs : 0 ≤ s) {Y : Ω → ℝ} (hYm : Measurable[ℱ s] Y) (hYinf : MemLp Y ⊤ μ)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    J (fun z om ↦ if s < z.1 then Y om * H z om else 0) =ᵐ[μ]
      fun om ↦ Y om * J (fun z om ↦ if s < z.1 then H z om else 0) om := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  have hY_inf_prod : MemLp (fun p : (ℝ × ℝ) × Ω ↦ if s < p.1.1 then Y p.2 else 0) ⊤ (ν.prod μ) := by
    have h1 : MemLp (fun p : (ℝ × ℝ) × Ω ↦ Y p.2) ⊤ (ν.prod μ) :=
      memLp_top_comp_snd_spaceTime hYinf
    have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | s < p.1.1} :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    refine (h1.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun p ↦ ?_)
    by_cases hp : s < p.1.1
    · have hmem : p ∈ {p : (ℝ × ℝ) × Ω | s < p.1.1} := hp; simp [hmem, hp]
    · have hmem : p ∉ {p : (ℝ × ℝ) × Ω | s < p.1.1} := hp; simp [hmem, hp]
  have h1_inf_prod : MemLp (fun p : (ℝ × ℝ) × Ω ↦ if s < p.1.1 then (1 : ℝ) else 0) ⊤
      (ν.prod μ) := by
    have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | s < p.1.1} :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    exact memLp_top_of_bound (measurable_const.ite hm measurable_const).aestronglyMeasurable 1
      (.of_forall fun p ↦ by split_ifs <;> norm_num)
  let M_Y := walshMulBddL2 hY_inf_prod
  let M_1 := walshMulBddL2 h1_inf_prod
  have hMY_mem : ∀ u : P, M_Y u.val ∈ P := fun u ↦ by
    have hpred := isLinePredictableWalshIntegrand_mul_future_bounded hs hYm hYinf
      (isLinePredictableWalshIntegrand_curry_coe u)
    have heq : M_Y u.val = hpred.memLp.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod u.val, hpred.memLp.coeFn_toLp] with p h1 h2
      rw [h1, h2]
      change (if s < p.1.1 then Y p.2 else 0) * (u.val : (ℝ × ℝ) × Ω → ℝ) p =
        if s < p.1.1 then Y p.2 * (u.val : (ℝ × ℝ) × Ω → ℝ) p else 0
      by_cases hp : s < p.1.1 <;> simp [hp]
    rw [heq]; exact hpred.choose_spec
  have hM1_mem : ∀ u : P, M_1 u.val ∈ P := fun u ↦ by
    have hpred := isLinePredictableWalshIntegrand_restrict_Ioi s
      (isLinePredictableWalshIntegrand_curry_coe u)
    have heq : M_1 u.val = hpred.memLp.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [walshMulBddL2_coeFn_ae h1_inf_prod u.val, hpred.memLp.coeFn_toLp] with p h1 h2
      rw [h1, h2]
      change (if s < p.1.1 then (1 : ℝ) else 0) * (u.val : (ℝ × ℝ) × Ω → ℝ) p =
        if s < p.1.1 then (u.val : (ℝ × ℝ) × Ω → ℝ) p else 0
      by_cases hp : s < p.1.1 <;> simp [hp]
    rw [heq]; exact hpred.choose_spec
  let TY : P →L[ℝ] P := ContinuousLinearMap.codRestrict (M_Y.comp P.subtypeL) P hMY_mem
  let T1 : P →L[ℝ] P := ContinuousLinearMap.codRestrict (M_1.comp P.subtypeL) P hM1_mem
  have hTY_coe : ∀ u : P, (TY u : Lp ℝ 2 (ν.prod μ)) = walshMulBddL2 hY_inf_prod u.val :=
      fun _ ↦ rfl
  have hT1_coe : ∀ u : P, (T1 u : Lp ℝ 2 (ν.prod μ)) = walshMulBddL2 h1_inf_prod u.val :=
      fun _ ↦ rfl
  let L₁ : P →L[ℝ] Lp ℝ 2 μ := hJ.toLpIsometry.toContinuousLinearMap.comp TY
  let L₂ : P →L[ℝ] Lp ℝ 2 μ :=
    (walshMulBddL2 hYinf).comp (hJ.toLpIsometry.toContinuousLinearMap.comp T1)
  have hL_eq : ∀ u : P, L₁ u = L₂ u := by
    let K : Submodule ℝ P := LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
    have hK_closed : IsClosed (K : Set P) := isClosed_eq L₁.continuous L₂.continuous
    let S := walshPredGenSet μ ℱ T
    have hS_sub : ∀ v ∈ S, v ∈ K.map P.subtype := by
      rintro v (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Z, h_lp, ha, hab, hbT, hφ, hZm, hZinf, rfl⟩)
      · have hv : h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) ∈ P := by
          dsimp only [P]; rw [lineWalshPredictableSubspace_def]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span
            (Or.inl ⟨ψ, hψ, h_lp, hsupp, rfl⟩))
        refine ⟨⟨h_lp.toLp _, hv⟩, ?_, rfl⟩
        change L₁ ⟨h_lp.toLp _, hv⟩ = L₂ ⟨h_lp.toLp _, hv⟩
        let ψ' : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 then ψ z else 0
        have hm : MeasurableSet {z : ℝ × ℝ | s < z.1} :=
          measurableSet_lt measurable_const measurable_fst
        have hψ'_lp : MemLp ψ' 2 ν :=
          (hψ.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
            by_cases hz : s < z.1
            · have hmem : z ∈ {z : ℝ × ℝ | s < z.1} := hz; simp [ψ', hmem, hz]
            · have hmem : z ∉ {z : ℝ × ℝ | s < z.1} := hz; simp [ψ', hmem, hz])
        by_cases hsT : s ≤ T
        · have hψ'_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc s T → ψ' z = 0 := fun z hz ↦ by
            by_cases hgt : s < z.1
            · simp [ψ', hgt, hsupp z fun h ↦ hz ⟨hgt, h.2⟩]
            · simp [ψ', hgt]
          have hψ'_supp0 : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ' z = 0 := fun z hz ↦ by
            by_cases hgt : s < z.1 <;> simp [ψ', hgt, hsupp z hz]
          have hpredY := isLinePredictableWalshIntegrand_of_L2_mul_bounded hs hsT le_rfl hψ'_lp
            hψ'_supp hYm hYinf
          have hpred1 := isLinePredictableWalshIntegrand_of_det (μ := μ) (ℱ := ℱ) hψ'_lp hψ'_supp0
          have hTY_eq : TY ⟨h_lp.toLp _, hv⟩ = ⟨hpredY.memLp.toLp _, hpredY.choose_spec⟩ := by
            apply Subtype.ext; rw [hTY_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              hpredY.memLp.coeFn_toLp] with p hM hl hp
            rw [hM, hl, hp]
            change (if s < p.1.1 then Y p.2 else 0) * ψ p.1 = ψ' p.1 * Y p.2
            by_cases hz : s < p.1.1 <;> simp [ψ', hz, mul_comm]
          have hT1_eq : T1 ⟨h_lp.toLp _, hv⟩ = ⟨hpred1.memLp.toLp _, hpred1.choose_spec⟩ := by
            apply Subtype.ext; rw [hT1_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae h1_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              hpred1.memLp.coeFn_toLp] with p hM hl hp
            rw [hM, hl, hp]
            change (if s < p.1.1 then (1 : ℝ) else 0) * ψ p.1 = ψ' p.1
            by_cases hz : s < p.1.1 <;> simp [ψ', hz]
          refine Lp.ext ?_
          change ((hJ.toLpIsometry (TY ⟨h_lp.toLp _, hv⟩) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
            ((walshMulBddL2 hYinf (hJ.toLpIsometry (T1 ⟨h_lp.toLp _, hv⟩)) : Lp ℝ 2 μ) : Ω → ℝ)
          rw [hTY_eq, hT1_eq]
          filter_upwards [hJ.toLpIsometry_coeFn_ae hpredY.memLp hpredY.choose_spec,
            hJ.mul_bounded_ae_eq hs hsT le_rfl hψ'_lp hψ'_supp hYm hYinf,
            walshMulBddL2_coeFn_ae hYinf
              (hJ.toLpIsometry ⟨hpred1.memLp.toLp _, hpred1.choose_spec⟩),
            hJ.toLpIsometry_coeFn_ae hpred1.memLp hpred1.choose_spec,
            hJ.det_eq ψ' hψ'_lp hψ'_supp0] with om h1 h2 h3 h4 h5
          rw [h1, h2, h3, h4, h5]
        · have hTY0 : TY ⟨h_lp.toLp _, hv⟩ = 0 := by
            apply Subtype.ext; rw [hTY_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hM hl hz0
            rw [hM, hl, Submodule.coe_zero, hz0]; simp only [Pi.zero_apply]
            by_cases hz : s < p.1.1
            · simp [hz, hsupp p.1 fun h ↦ hsT (hz.le.trans h.2)]
            · simp [hz]
          have hT10 : T1 ⟨h_lp.toLp _, hv⟩ = 0 := by
            apply Subtype.ext; rw [hT1_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae h1_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hM hl hz0
            rw [hM, hl, Submodule.coe_zero, hz0]; simp only [Pi.zero_apply]
            by_cases hz : s < p.1.1
            · simp [hz, hsupp p.1 fun h ↦ hsT (hz.le.trans h.2)]
            · simp [hz]
          change hJ.toLpIsometry (TY ⟨h_lp.toLp _, hv⟩) =
            walshMulBddL2 hYinf (hJ.toLpIsometry (T1 ⟨h_lp.toLp _, hv⟩))
          rw [hTY0, hT10, map_zero, map_zero]
      · have hv : h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0) ∈ P := by
          dsimp only [P]; rw [lineWalshPredictableSubspace_def]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span
            (Or.inr ⟨a, b, φ, Z, h_lp, ha, hab, hbT, hφ, hZm, hZinf, rfl⟩))
        refine ⟨⟨h_lp.toLp _, hv⟩, ?_, rfl⟩
        change L₁ ⟨h_lp.toLp _, hv⟩ = L₂ ⟨h_lp.toLp _, hv⟩
        by_cases hsb : s < b
        · let a' : ℝ := max a s
          have ha'0 : 0 ≤ a' := le_trans ha (le_max_left a s)
          have ha'b : a' ≤ b := max_le hab hsb.le
          have hYZ_m : Measurable[ℱ a'] (fun om ↦ Y om * Z om) :=
            (hYm.mono (ℱ.mono (le_max_right a s)) le_rfl).mul
              (hZm.mono (ℱ.mono (le_max_left a s)) le_rfl)
          have hYZ_inf : MemLp (fun om ↦ Y om * Z om) ⊤ μ := hYinf.mul hZinf
          have hZm' : Measurable[ℱ a'] Z := hZm.mono (ℱ.mono (le_max_left a s)) le_rfl
          have hpredY := isLinePredictableWalshIntegrand_of_rect ha'0 ha'b hbT hφ hYZ_m hYZ_inf
          have hpred1 := isLinePredictableWalshIntegrand_of_rect ha'0 ha'b hbT hφ hZm' hZinf
          have hTY_eq : TY ⟨h_lp.toLp _, hv⟩ = ⟨hpredY.memLp.toLp _, hpredY.choose_spec⟩ := by
            apply Subtype.ext; rw [hTY_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              hpredY.memLp.coeFn_toLp] with p hM hl hp
            rw [hM, hl, hp]
            change (if s < p.1.1 then Y p.2 else 0) *
                (if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0) =
              if a' < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * (Y p.2 * Z p.2) else 0
            have hiff : (s < p.1.1 ∧ a < p.1.1 ∧ p.1.1 ≤ b) ↔ (a' < p.1.1 ∧ p.1.1 ≤ b) := by
              simp only [a', max_lt_iff]; tauto
            by_cases h1 : s < p.1.1
            · by_cases h2 : a < p.1.1 ∧ p.1.1 ≤ b
              · have h3 : a' < p.1.1 ∧ p.1.1 ≤ b := hiff.mp ⟨h1, h2⟩
                rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; ring
              · have h3 : ¬ (a' < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ h2 (hiff.mpr h).2
                rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_zero]
            · have h3 : ¬ (a' < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ h1 (hiff.mpr h).1
              rw [ite_eq_right h1, zero_mul, ite_eq_right h3]
          have hT1_eq : T1 ⟨h_lp.toLp _, hv⟩ = ⟨hpred1.memLp.toLp _, hpred1.choose_spec⟩ := by
            apply Subtype.ext; rw [hT1_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae h1_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              hpred1.memLp.coeFn_toLp] with p hM hl hp
            rw [hM, hl, hp]
            change (if s < p.1.1 then (1 : ℝ) else 0) *
                (if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0) =
              if a' < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0
            have hiff : (s < p.1.1 ∧ a < p.1.1 ∧ p.1.1 ≤ b) ↔ (a' < p.1.1 ∧ p.1.1 ≤ b) := by
              simp only [a', max_lt_iff]; tauto
            by_cases h1 : s < p.1.1
            · by_cases h2 : a < p.1.1 ∧ p.1.1 ≤ b
              · have h3 : a' < p.1.1 ∧ p.1.1 ≤ b := hiff.mp ⟨h1, h2⟩
                rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, one_mul]
              · have h3 : ¬ (a' < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ h2 (hiff.mpr h).2
                rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_zero]
            · have h3 : ¬ (a' < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ h1 (hiff.mpr h).1
              rw [ite_eq_right h1, zero_mul, ite_eq_right h3]
          refine Lp.ext ?_
          change ((hJ.toLpIsometry (TY ⟨h_lp.toLp _, hv⟩) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
            ((walshMulBddL2 hYinf (hJ.toLpIsometry (T1 ⟨h_lp.toLp _, hv⟩)) : Lp ℝ 2 μ) : Ω → ℝ)
          rw [hTY_eq, hT1_eq]
          filter_upwards [hJ.toLpIsometry_coeFn_ae hpredY.memLp hpredY.choose_spec,
            hJ.rect_eq a' b ha'0 ha'b hbT φ hφ (fun om ↦ Y om * Z om) hYZ_m hYZ_inf,
            walshMulBddL2_coeFn_ae hYinf
              (hJ.toLpIsometry ⟨hpred1.memLp.toLp _, hpred1.choose_spec⟩),
            hJ.toLpIsometry_coeFn_ae hpred1.memLp hpred1.choose_spec,
            hJ.rect_eq a' b ha'0 ha'b hbT φ hφ Z hZm' hZinf] with om h1 h2 h3 h4 h5
          rw [h1, h2, h3, h4, h5]; ring
        · have hTY0 : TY ⟨h_lp.toLp _, hv⟩ = 0 := by
            apply Subtype.ext; rw [hTY_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hM hl hz0
            rw [hM, hl, Submodule.coe_zero, hz0]; simp only [Pi.zero_apply]
            by_cases h1 : s < p.1.1
            · have h2 : ¬ (a < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ hsb (h1.trans_le h.2)
              simp [h1, h2]
            · simp [h1]
          have hT10 : T1 ⟨h_lp.toLp _, hv⟩ = 0 := by
            apply Subtype.ext; rw [hT1_coe]; refine Lp.ext ?_
            filter_upwards [walshMulBddL2_coeFn_ae h1_inf_prod (h_lp.toLp _), h_lp.coeFn_toLp,
              Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hM hl hz0
            rw [hM, hl, Submodule.coe_zero, hz0]; simp only [Pi.zero_apply]
            by_cases h1 : s < p.1.1
            · have h2 : ¬ (a < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ hsb (h1.trans_le h.2)
              simp [h1, h2]
            · simp [h1]
          change hJ.toLpIsometry (TY ⟨h_lp.toLp _, hv⟩) =
            walshMulBddL2 hYinf (hJ.toLpIsometry (T1 ⟨h_lp.toLp _, hv⟩))
          rw [hTY0, hT10, map_zero, map_zero]
    have hspan_le : Submodule.span ℝ S ≤ K.map P.subtype := Submodule.span_le.mpr hS_sub
    intro u
    have hu_cl : (u : Lp ℝ 2 (ν.prod μ)) ∈
        closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) := by
      have hmem : ∀ v : Lp ℝ 2 (ν.prod μ), v ∈ lineWalshPredictableSubspace μ ℱ T →
          v ∈ closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) := fun v hv ↦ by
        rw [lineWalshPredictableSubspace_def] at hv; exact hv
      exact hmem u.val u.property
    have hu_K : u ∈ K := by
      change u ∈ (K : Set P)
      rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨v, hv_span, hv_dist⟩ := Metric.mem_closure_iff.mp hu_cl ε hε
      obtain ⟨w, hwK, rfl⟩ := hspan_le hv_span
      exact ⟨w, hwK, hv_dist⟩
    exact hu_K
  rcases hH with ⟨hH_lp, hH_mem⟩
  let u : P := ⟨hH_lp.toLp (Function.uncurry H), hH_mem⟩
  have hpredY := isLinePredictableWalshIntegrand_mul_future_bounded hs hYm hYinf ⟨hH_lp, hH_mem⟩
  have hpred1 := isLinePredictableWalshIntegrand_restrict_Ioi s ⟨hH_lp, hH_mem⟩
  have hTY_u : TY u = ⟨hpredY.memLp.toLp _, hpredY.choose_spec⟩ := by
    apply Subtype.ext; rw [hTY_coe]; refine Lp.ext ?_
    filter_upwards [walshMulBddL2_coeFn_ae hY_inf_prod u.val, hH_lp.coeFn_toLp,
      hpredY.memLp.coeFn_toLp] with p hM h1 h2
    rw [hM, h1, h2]
    change (if s < p.1.1 then Y p.2 else 0) * H p.1 p.2 =
      if s < p.1.1 then Y p.2 * H p.1 p.2 else 0
    by_cases hp : s < p.1.1 <;> simp [hp]
  have hT1_u : T1 u = ⟨hpred1.memLp.toLp _, hpred1.choose_spec⟩ := by
    apply Subtype.ext; rw [hT1_coe]; refine Lp.ext ?_
    filter_upwards [walshMulBddL2_coeFn_ae h1_inf_prod u.val, hH_lp.coeFn_toLp,
      hpred1.memLp.coeFn_toLp] with p hM h1 h2
    rw [hM, h1, h2]
    change (if s < p.1.1 then (1 : ℝ) else 0) * H p.1 p.2 =
      if s < p.1.1 then H p.1 p.2 else 0
    by_cases hp : s < p.1.1 <;> simp [hp]
  have hL_ae : ((L₁ u : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] ((L₂ u : Lp ℝ 2 μ) : Ω → ℝ) := by
    rw [hL_eq u]
  have hL1_ae : ((L₁ u : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
      J (fun z om ↦ if s < z.1 then Y om * H z om else 0) := by
    change ((hJ.toLpIsometry (TY u) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] _
    rw [hTY_u]
    exact hJ.toLpIsometry_coeFn_ae hpredY.memLp hpredY.choose_spec
  have hL2_ae : ((L₂ u : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
      fun om ↦ Y om * J (fun z om ↦ if s < z.1 then H z om else 0) om := by
    change ((walshMulBddL2 hYinf (hJ.toLpIsometry (T1 u)) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] _
    rw [hT1_u]
    filter_upwards [walshMulBddL2_coeFn_ae hYinf
      (hJ.toLpIsometry ⟨hpred1.memLp.toLp _, hpred1.choose_spec⟩),
      hJ.toLpIsometry_coeFn_ae hpred1.memLp hpred1.choose_spec] with om h1 h2
    rw [h1, h2]
  exact hL1_ae.symm.trans (hL_ae.trans hL2_ae)

/-- Multiplying a future-supported predictable integrand by the indicator of $A \in \mathcal{F}_s$
stays predictable. -/
private lemma isLinePredictableWalshIntegrand_indicator_mul_future
    [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z om, z.1 ≤ s → H z om = 0) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z om ↦ A.indicator (fun _ ↦ (1 : ℝ)) om * H z om) := by
  have hYm : Measurable[ℱ s] (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  have hYinf : MemLp (A.indicator fun _ ↦ (1 : ℝ)) ⊤ μ :=
    memLp_top_of_bound (hYm.mono (ℱ.le s) le_rfl).aestronglyMeasurable 1
      (.of_forall fun om ↦ by by_cases h : om ∈ A <;> simp [h])
  refine (isLinePredictableWalshIntegrand_mul_future_bounded hs hYm hYinf hH).congr_ae
    (.of_forall fun p ↦ ?_)
  by_cases hp : s < p.1.1
  · simp [Function.uncurry, hp]
  · simp [Function.uncurry, hp, hsupp p.1 p.2 (not_lt.mp hp)]

/-- **Event localization**: for $s \ge 0$, $A \in \mathcal{F}_s$, and $H \in \mathcal{P}_T$
vanishing on $\{r \le s\}$, $J(\mathbf{1}_A H) =^{\mathrm{a.e.}} \mathbf{1}_A J(H)$. -/
theorem IsLineWalshIntegralFor.indicator_mul_future_ae_eq
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z om, z.1 ≤ s → H z om = 0) :
    J (fun z om ↦ A.indicator (fun _ ↦ (1 : ℝ)) om * H z om) =ᵐ[μ]
      A.indicator (J H) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Y : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hYm : Measurable[ℱ s] Y := measurable_const.indicator hA
  have hYinf : MemLp Y ⊤ μ :=
    memLp_top_of_bound (hYm.mono (ℱ.le s) le_rfl).aestronglyMeasurable 1
      (.of_forall fun om ↦ by by_cases h : om ∈ A <;> simp [Y, h])
  have hloc := hJ.mul_future_bounded_ae_eq hs hYm hYinf hH
  have hpred_Y := isLinePredictableWalshIntegrand_indicator_mul_future hs hA hH hsupp
  have heq1 : J (fun z om ↦ Y om * H z om) =ᵐ[μ]
      J (fun z om ↦ if s < z.1 then Y om * H z om else 0) :=
    hJ.ae_eq_of_ae_eq hpred_Y
      (isLinePredictableWalshIntegrand_mul_future_bounded hs hYm hYinf hH)
      (.of_forall fun p ↦ by
        by_cases hp : s < p.1.1
        · simp [Function.uncurry, hp]
        · simp [Function.uncurry, hp, hsupp p.1 p.2 (not_lt.mp hp)])
  have heq2 : J (fun z om ↦ if s < z.1 then H z om else 0) =ᵐ[μ] J H :=
    hJ.ae_eq_of_ae_eq (isLinePredictableWalshIntegrand_restrict_Ioi s hH) hH
      (.of_forall fun p ↦ by
        by_cases hp : s < p.1.1
        · simp [Function.uncurry, hp]
        · simp [Function.uncurry, hp, hsupp p.1 p.2 (not_lt.mp hp)])
  filter_upwards [heq1, hloc, heq2] with om h1 h2 h3
  rw [h1, h2, h3]
  by_cases hom : om ∈ A <;> simp [Y, hom]

/-- Conditional zero mean of future Walsh integrals: for $s \ge 0$, $A \in \mathcal{F}_s$, and
$H \in \mathcal{P}_T$ vanishing on $\{r \le s\}$, $\int_A J(H) \, d\mu = 0$. -/
theorem IsLineWalshIntegralFor.setIntegral_future_eq_zero
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z om, z.1 ≤ s → H z om = 0) :
    ∫ om in A, J H om ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hpred_Y := isLinePredictableWalshIntegrand_indicator_mul_future hs hA hH hsupp
  rw [← integral_indicator (ℱ.le s A hA),
    ← integral_congr_ae (hJ.indicator_mul_future_ae_eq hs hA hH hsupp)]
  exact (hJ.isometry _ hpred_Y).2.1

/-- Conditional Itô–Walsh isometry: for $s \ge 0$, $A \in \mathcal{F}_s$, and $H \in \mathcal{P}_T$
vanishing on $\{r \le s\}$,
$\int_A J(H)^2 \, d\mu = \int_A \left(\int H(z, \omega)^2 \, \nu(dz)\right) \mu(d\omega)$. -/
theorem IsLineWalshIntegralFor.setIntegral_future_sq_eq
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z om, z.1 ≤ s → H z om = 0) :
    ∫ om in A, (J H om) ^ 2 ∂μ =
      ∫ om in A, (∫ z, (H z om) ^ 2 ∂posHalfLineSpaceTimeMeasure) ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hpred_Y := isLinePredictableWalshIntegrand_indicator_mul_future hs hA hH hsupp
  have hlhs : ∫ om in A, (J H om) ^ 2 ∂μ =
      ∫ om, (J (fun z om ↦ A.indicator (fun _ ↦ (1 : ℝ)) om * H z om) om) ^ 2 ∂μ := by
    rw [← integral_indicator (ℱ.le s A hA)]
    refine integral_congr_ae ?_
    filter_upwards [hJ.indicator_mul_future_ae_eq hs hA hH hsupp] with om hom
    rw [hom]
    by_cases h : om ∈ A <;> simp [h]
  rw [hlhs, (hJ.isometry _ hpred_Y).2.2]
  have hrhs_int : Integrable
      (fun p : (ℝ × ℝ) × Ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) p.2 * H p.1 p.2) ^ 2)
      (posHalfLineSpaceTimeMeasure.prod μ) := hpred_Y.memLp.integrable_sq
  rw [integral_prod_symm _ hrhs_int, ← integral_indicator (ℱ.le s A hA)]
  refine integral_congr_ae (.of_forall fun om ↦ ?_)
  by_cases hom : om ∈ A
  · simp [hom]
  · simp [hom]

/-- Past-future orthogonality for arbitrary $L^2$ $\mathcal{F}_s$-measurable $X$:
$\mathbb{E}[X \cdot J(H)] = 0$ whenever $H \in \mathcal{P}_T$ vanishes on $\{r \le s\}$. -/
theorem IsLineWalshIntegralFor.integral_past_mul_future_eq_zero
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {s : ℝ} (hs : 0 ≤ s) {X : Ω → ℝ} (hX_lp : MemLp X 2 μ)
    (hX_m : ∃ X' : Ω → ℝ, Measurable[ℱ s] X' ∧ X =ᵐ[μ] X')
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z om, z.1 ≤ s → H z om = 0) :
    ∫ om, X om * J H om ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨X', hX'm, hX'eq⟩ := hX_m
  let Xn : ℕ → Ω → ℝ := fun n om ↦ max (-(n : ℝ)) (min (n : ℝ) (X' om))
  have hXn_m : ∀ n, Measurable[ℱ s] (Xn n) := fun n ↦
    measurable_const.max (measurable_const.min hX'm)
  have hXn_bdd : ∀ n om, |Xn n om| ≤ n := fun n om ↦ by
    dsimp only [Xn]; rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hXn_le_abs : ∀ n om, |Xn n om| ≤ |X' om| := fun n om ↦ by
    dsimp only [Xn]; rw [abs_le]
    constructor
    · exact le_max_iff.mpr (by
        by_cases h : -(n : ℝ) ≤ X' om
        · exact Or.inr (le_min (by linarith [abs_nonneg (X' om)]) (neg_abs_le _))
        · exact Or.inl (by linarith [neg_abs_le (X' om)]))
    · exact max_le (by linarith [abs_nonneg (X' om)]) ((min_le_right _ _).trans (le_abs_self _))
  have hXn_inf : ∀ n, MemLp (Xn n) ⊤ μ := fun n ↦
    memLp_top_of_bound ((hXn_m n).mono (ℱ.le s) le_rfl).aestronglyMeasurable n
      (.of_forall (hXn_bdd n))
  have hXn_zero : ∀ n, ∫ om, Xn n om * J H om ∂μ = 0 := fun n ↦ by
    have hloc := hJ.mul_future_bounded_ae_eq hs (hXn_m n) (hXn_inf n) hH
    have hpred_n : IsLinePredictableWalshIntegrand μ ℱ T
        (fun z om ↦ if s < z.1 then Xn n om * H z om else 0) :=
      isLinePredictableWalshIntegrand_mul_future_bounded hs (hXn_m n) (hXn_inf n) hH
    have heq2 : J (fun z om ↦ if s < z.1 then H z om else 0) =ᵐ[μ] J H :=
      hJ.ae_eq_of_ae_eq (isLinePredictableWalshIntegrand_restrict_Ioi s hH) hH
        (.of_forall fun p ↦ by
          by_cases hp : s < p.1.1
          · simp [Function.uncurry, hp]
          · simp [Function.uncurry, hp, hsupp p.1 p.2 (not_lt.mp hp)])
    have hcongr : (fun om ↦ Xn n om * J H om) =ᵐ[μ]
        J (fun z om ↦ if s < z.1 then Xn n om * H z om else 0) := by
      filter_upwards [hloc, heq2] with om h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hcongr]
    exact (hJ.isometry _ hpred_n).2.1
  have htend : Tendsto (fun n ↦ ∫ om, Xn n om * J H om ∂μ) atTop
      (𝓝 (∫ om, X' om * J H om ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun om ↦ |X' om| * |J H om|)
      (fun n ↦ ((hXn_inf n).mul (hJ.isometry H hH).1 : MemLp _ 2 μ).aestronglyMeasurable)
      (((hX_lp.ae_eq hX'eq).norm).integrable_mul (hJ.isometry H hH).1.norm)
      (fun n ↦ .of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hXn_le_abs n om) (abs_nonneg _))
      (.of_forall fun om ↦ ?_)
    refine tendsto_nhds_of_eventually_eq ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |X' om|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : |X' om| ≤ n := hN.trans (Nat.cast_le.mpr hn)
    have h1 : X' om ≤ n := (le_abs_self _).trans hle
    have h2 : -(n : ℝ) ≤ X' om := by linarith [(abs_le.mp hle).1]
    simp [Xn, min_eq_right h1, max_eq_right h2]
  have hlim : ∫ om, X' om * J H om ∂μ = 0 :=
    tendsto_nhds_unique htend (by simp [hXn_zero])
  rw [← hlim]
  refine integral_congr_ae ?_
  filter_upwards [hX'eq] with om hom; rw [hom]

end Localization

section AdaptednessAndMartingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

/-- For any sub-σ-algebra $m \le m_\Omega$ and $p \in [1, \infty]$, the set of $L^p(\mu)$ classes
having an $m$-measurable representative is closed in `Lp ℝ p μ`. -/
theorem isClosed_aeMeasurable_Lp {m : MeasurableSpace Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed {v : Lp ℝ p μ | ∃ Y : Ω → ℝ, Measurable[m] Y ∧ (v : Ω → ℝ) =ᵐ[μ] Y} := by
  rw [← isSeqClosed_iff_isClosed]
  intro v_seq v hv_mem htend
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have htend_eLp : Tendsto (fun n ↦ eLpNorm ((v_seq n : Ω → ℝ) - (v : Ω → ℝ)) p μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖v_seq n - v‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal ‖v_seq n - v‖) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp h1
    refine h2.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (v_seq n) v)
  have hmeas : TendstoInMeasure μ (fun n ↦ (v_seq n : Ω → ℝ)) atTop (v : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 htend_eLp
  obtain ⟨ns, _, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  choose Yseq hYseq_m hYseq_eq using fun k ↦ hv_mem (ns k)
  let Y : Ω → ℝ := fun om ↦ limUnder atTop fun k ↦ Yseq k om
  have hYm : Measurable[m] Y :=
    (@StronglyMeasurable.limUnder ℕ Ω ℝ m _ _ atTop _ Yseq _ _
      fun k ↦ (hYseq_m k).stronglyMeasurable).measurable
  refine ⟨Y, hYm, ?_⟩
  filter_upwards [hns_ae, ae_all_iff.mpr hYseq_eq] with om hconv heq
  have hconv' : Tendsto (fun k ↦ Yseq k om) atTop (𝓝 ((v : Ω → ℝ) om)) :=
    hconv.congr fun k ↦ heq k
  exact hconv'.limUnder_eq.symm

/-- **Adaptedness of the Walsh integral**: for $t \ge 0$ and $H \in \mathcal{P}_T$,
$J(\mathbf{1}_{\{r \le t\}} H)$ admits an $\mathcal{F}_t$-measurable a.e. representative. -/
theorem IsLineWalshIntegralFor.adapted_restrict (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {t : ℝ} (ht0 : 0 ≤ t) {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧
      J (fun z om ↦ if z.1 ≤ t then H z om else 0) =ᵐ[μ] Y := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  let A_t : Set (Lp ℝ 2 μ) := {v | ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ (v : Ω → ℝ) =ᵐ[μ] Y}
  have hAt_closed : IsClosed A_t := isClosed_aeMeasurable_Lp (m := ℱ t) (p := 2)
  let hAt_sub : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := A_t
      zero_mem' := ⟨0, measurable_const, Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := fun {u v} ⟨Y₁, h1m, h1e⟩ ⟨Y₂, h2m, h2e⟩ ↦
        ⟨Y₁ + Y₂, h1m.add h2m, by
          filter_upwards [Lp.coeFn_add u v, h1e, h2e] with om ha h1 h2
          rw [ha, Pi.add_apply, h1, h2]; rfl⟩
      smul_mem' := fun c {u} ⟨Y, hYm, hYe⟩ ↦
        ⟨c • Y, hYm.const_smul c, by
          filter_upwards [Lp.coeFn_smul c u, hYe] with om hs h1
          rw [hs, Pi.smul_apply, h1]; rfl⟩ }
  have h1_inf : MemLp (fun p : (ℝ × ℝ) × Ω ↦ if p.1.1 ≤ t then (1 : ℝ) else 0) ⊤ (ν.prod μ) := by
    have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ≤ t} :=
      measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
    exact memLp_top_of_bound (measurable_const.ite hm measurable_const).aestronglyMeasurable 1
      (.of_forall fun p ↦ by split_ifs <;> norm_num)
  let M_t := walshMulBddL2 h1_inf
  have hMt_mem : ∀ u : P, M_t u.val ∈ P := fun u ↦ by
    have hpred := isLinePredictableWalshIntegrand_restrict_Iic t
      (isLinePredictableWalshIntegrand_curry_coe u)
    have heq : M_t u.val = hpred.memLp.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [walshMulBddL2_coeFn_ae h1_inf u.val, hpred.memLp.coeFn_toLp] with p h1 h2
      rw [h1, h2]
      change (if p.1.1 ≤ t then (1 : ℝ) else 0) * (u.val : (ℝ × ℝ) × Ω → ℝ) p =
        if p.1.1 ≤ t then (u.val : (ℝ × ℝ) × Ω → ℝ) p else 0
      by_cases hp : p.1.1 ≤ t <;> simp [hp]
    rw [heq]; exact hpred.choose_spec
  let R_t : P →L[ℝ] P := ContinuousLinearMap.codRestrict (M_t.comp P.subtypeL) P hMt_mem
  have hRt_coe : ∀ u : P, (R_t u : Lp ℝ 2 (ν.prod μ)) = walshMulBddL2 h1_inf u.val := fun _ ↦ rfl
  let L_t : P →L[ℝ] Lp ℝ 2 μ := hJ.toLpIsometry.toContinuousLinearMap.comp R_t
  let K : Submodule ℝ P := hAt_sub.comap L_t.toLinearMap
  have hK_closed : IsClosed (K : Set P) := hAt_closed.preimage L_t.continuous
  let S := walshPredGenSet μ ℱ T
  have hS_sub : ∀ v ∈ S, v ∈ K.map P.subtype := by
    rintro v (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Z, h_lp, ha, hab, hbT, hφ, hZm, hZinf, rfl⟩)
    · have hv : h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) ∈ P := by
        dsimp only [P]; rw [lineWalshPredictableSubspace_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Or.inl ⟨ψ, hψ, h_lp, hsupp, rfl⟩))
      refine ⟨⟨h_lp.toLp _, hv⟩, ?_, rfl⟩
      let ψ' : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ t then ψ z else 0
      have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≤ t} :=
        measurableSet_le measurable_fst measurable_const
      have hψ'_lp : MemLp ψ' 2 ν :=
        (hψ.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
          by_cases hz : z.1 ≤ t
          · have hmem : z ∈ {z : ℝ × ℝ | z.1 ≤ t} := hz; simp [ψ', hmem, hz]
          · have hmem : z ∉ {z : ℝ × ℝ | z.1 ≤ t} := hz; simp [ψ', hmem, hz])
      have hψ'_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ' z = 0 := fun z hz ↦ by
        by_cases hle : z.1 ≤ t <;> simp [ψ', hle, hsupp z hz]
      have hpred' := isLinePredictableWalshIntegrand_of_det (μ := μ) (ℱ := ℱ) hψ'_lp hψ'_supp
      have hRt_eq : R_t ⟨h_lp.toLp _, hv⟩ = ⟨hpred'.memLp.toLp _, hpred'.choose_spec⟩ := by
        apply Subtype.ext; rw [hRt_coe]; refine Lp.ext ?_
        filter_upwards [walshMulBddL2_coeFn_ae h1_inf (h_lp.toLp _), h_lp.coeFn_toLp,
          hpred'.memLp.coeFn_toLp] with p hM hl hp
        rw [hM, hl, hp]
        change (if p.1.1 ≤ t then (1 : ℝ) else 0) * ψ p.1 = ψ' p.1
        by_cases hz : p.1.1 ≤ t <;> simp [ψ', hz]
      obtain ⟨Y, hYm, hYeq⟩ :=
        hJ.causal_past t ht0 ψ' hψ'_lp fun z hz ↦ by simp [ψ', not_le.mpr hz]
      refine ⟨Y, hYm, ?_⟩
      change ((hJ.toLpIsometry (R_t ⟨h_lp.toLp _, hv⟩) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] Y
      rw [hRt_eq]
      exact (hJ.toLpIsometry_coeFn_ae hpred'.memLp hpred'.choose_spec).trans
        ((hJ.det_eq ψ' hψ'_lp hψ'_supp).trans hYeq)
    · have hv : h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0) ∈ P := by
        dsimp only [P]; rw [lineWalshPredictableSubspace_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Or.inr ⟨a, b, φ, Z, h_lp, ha, hab, hbT, hφ, hZm, hZinf, rfl⟩))
      refine ⟨⟨h_lp.toLp _, hv⟩, ?_, rfl⟩
      by_cases hat : a < t
      · let b' : ℝ := min b t
        have hab' : a ≤ b' := le_min hab hat.le
        have hb'T : b' ≤ T := (min_le_left b t).trans hbT
        have hpred' := isLinePredictableWalshIntegrand_of_rect ha hab' hb'T hφ hZm hZinf
        have hRt_eq : R_t ⟨h_lp.toLp _, hv⟩ = ⟨hpred'.memLp.toLp _, hpred'.choose_spec⟩ := by
          apply Subtype.ext; rw [hRt_coe]; refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae h1_inf (h_lp.toLp _), h_lp.coeFn_toLp,
            hpred'.memLp.coeFn_toLp] with p hM hl hp
          rw [hM, hl, hp]
          change (if p.1.1 ≤ t then (1 : ℝ) else 0) *
              (if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Z p.2 else 0) =
            if a < p.1.1 ∧ p.1.1 ≤ b' then φ p.1.2 * Z p.2 else 0
          by_cases h1 : p.1.1 ≤ t
          · by_cases h2 : a < p.1.1 ∧ p.1.1 ≤ b
            · have h3 : a < p.1.1 ∧ p.1.1 ≤ b' := ⟨h2.1, le_min h2.2 h1⟩
              rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, one_mul]
            · have h3 : ¬ (a < p.1.1 ∧ p.1.1 ≤ b') :=
                fun h ↦ h2 ⟨h.1, h.2.trans (min_le_left b t)⟩
              rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_zero]
          · have h3 : ¬ (a < p.1.1 ∧ p.1.1 ≤ b') :=
              fun h ↦ h1 (h.2.trans (min_le_right b t))
            rw [ite_eq_right h1, ite_eq_right h3, zero_mul]
        let ψ' : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b' then φ z.2 else 0
        obtain ⟨Y_W, hYW_m, hYW_eq⟩ :=
          hJ.causal_past t ht0 ψ' (memLp_two_rect_spaceTime hφ) fun z hz ↦ by
          have : ¬ (a < z.1 ∧ z.1 ≤ b') := fun h ↦ not_le.mpr hz (h.2.trans (min_le_right b t))
          simp [ψ', this]
        refine ⟨fun om ↦ Z om * Y_W om, (hZm.mono (ℱ.mono hat.le) le_rfl).mul hYW_m, ?_⟩
        change ((hJ.toLpIsometry (R_t ⟨h_lp.toLp _, hv⟩) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] _
        rw [hRt_eq]
        filter_upwards [hJ.toLpIsometry_coeFn_ae hpred'.memLp hpred'.choose_spec,
          hJ.rect_eq a b' ha hab' hb'T φ hφ Z hZm hZinf, hYW_eq] with om h1 h2 h3
        rw [h1, h2, h3]
      · have hRt0 : R_t ⟨h_lp.toLp _, hv⟩ = 0 := by
          apply Subtype.ext; rw [hRt_coe]; refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae h1_inf (h_lp.toLp _), h_lp.coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hM hl hz0
          rw [hM, hl, Submodule.coe_zero, hz0]; simp only [Pi.zero_apply]
          by_cases h1 : p.1.1 ≤ t
          · have h2 : ¬ (a < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ hat (h.1.trans_le h1)
            simp [h1, h2]
          · simp [h1]
        refine ⟨0, measurable_const, ?_⟩
        change ((hJ.toLpIsometry (R_t ⟨h_lp.toLp _, hv⟩) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] 0
        rw [hRt0, map_zero]; exact Lp.coeFn_zero ℝ 2 μ
  have hspan_le : Submodule.span ℝ S ≤ K.map P.subtype := Submodule.span_le.mpr hS_sub
  rcases hH with ⟨hH_lp, hH_mem⟩
  let u : P := ⟨hH_lp.toLp (Function.uncurry H), hH_mem⟩
  have hu_cl : (u : Lp ℝ 2 (ν.prod μ)) ∈
      closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) := by
    have hmem : ∀ v : Lp ℝ 2 (ν.prod μ), v ∈ lineWalshPredictableSubspace μ ℱ T →
        v ∈ closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) := fun v hv ↦ by
      rw [lineWalshPredictableSubspace_def] at hv; exact hv
    exact hmem u.val u.property
  have hu_K : u ∈ K := by
    change u ∈ (K : Set P)
    rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv_span, hv_dist⟩ := Metric.mem_closure_iff.mp hu_cl ε hε
    obtain ⟨w, hwK, rfl⟩ := hspan_le hv_span
    exact ⟨w, hwK, hv_dist⟩
  obtain ⟨Y, hYm, hYeq⟩ := hu_K
  have hpred_t := isLinePredictableWalshIntegrand_restrict_Iic t ⟨hH_lp, hH_mem⟩
  have hRt_u : R_t u = ⟨hpred_t.memLp.toLp _, hpred_t.choose_spec⟩ := by
    apply Subtype.ext; rw [hRt_coe]; refine Lp.ext ?_
    filter_upwards [walshMulBddL2_coeFn_ae h1_inf u.val, hH_lp.coeFn_toLp,
      hpred_t.memLp.coeFn_toLp] with p hM h1 h2
    rw [hM, h1, h2]
    change (if p.1.1 ≤ t then (1 : ℝ) else 0) * H p.1 p.2 = if p.1.1 ≤ t then H p.1 p.2 else 0
    by_cases hp : p.1.1 ≤ t <;> simp [hp]
  refine ⟨Y, hYm, ?_⟩
  have h1 : ((L_t u : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] J (fun z om ↦ if z.1 ≤ t then H z om else 0) := by
    change ((hJ.toLpIsometry (R_t u) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] _
    rw [hRt_u]
    exact hJ.toLpIsometry_coeFn_ae hpred_t.memLp hpred_t.choose_spec
  exact h1.symm.trans hYeq

/-- Adaptedness of the quadratic variation process $\omega \mapsto \int_{\{r \le t\}} H^2 \, d\nu$
for any predictable integrand $H \in \mathcal{P}_T$. -/
theorem IsLinePredictableWalshIntegrand.adapted_integral_sq_restrict [IsProbabilityMeasure μ]
    {t : ℝ} {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧
      (fun om ↦ ∫ z, (if z.1 ≤ t then H z om else 0) ^ 2 ∂posHalfLineSpaceTimeMeasure) =ᵐ[μ] Y := by
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  have hm_le : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ≤ t} :=
    measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
  have htrunc_lp : ∀ v : Lp ℝ 2 (ν.prod μ),
      MemLp (fun p : (ℝ × ℝ) × Ω ↦ if p.1.1 ≤ t then v p else 0) 2 (ν.prod μ) := fun v ↦
    ((Lp.memLp v).indicator hm_le.nullMeasurableSet).ae_eq (.of_forall fun p ↦ by
      by_cases hp : p.1.1 ≤ t
      · have hmem : p ∈ {p : (ℝ × ℝ) × Ω | p.1.1 ≤ t} := hp; simp [hmem, hp]
      · have hmem : p ∉ {p : (ℝ × ℝ) × Ω | p.1.1 ≤ t} := hp; simp [hmem, hp])
  -- Bilinear form B(u, v)(ω) = ∫_{r ≤ t} u(z, ω) v(z, ω) ν(dz) in L¹(μ)
  have hB_int : ∀ u v : Lp ℝ 2 (ν.prod μ), Integrable
      (fun p : (ℝ × ℝ) × Ω ↦ (if p.1.1 ≤ t then u p else 0) * (if p.1.1 ≤ t then v p else 0))
      (ν.prod μ) := fun u v ↦ (htrunc_lp u).integrable_mul (htrunc_lp v)
  let B : Lp ℝ 2 (ν.prod μ) → Lp ℝ 2 (ν.prod μ) → Lp ℝ 1 μ := fun u v ↦
    (memLp_one_iff_integrable.mpr (hB_int u v).integral_prod_right).toLp
      (fun om ↦ ∫ z, (if z.1 ≤ t then u (z, om) else 0) * (if z.1 ≤ t then v (z, om) else 0) ∂ν)
  have hB_coe : ∀ u v : Lp ℝ 2 (ν.prod μ), (B u v : Ω → ℝ) =ᵐ[μ]
      fun om ↦ ∫ z, (if z.1 ≤ t then u (z, om) else 0) * (if z.1 ≤ t then v (z, om) else 0) ∂ν :=
    fun u v ↦ (memLp_one_iff_integrable.mpr (hB_int u v).integral_prod_right).coeFn_toLp
  have hB_symm : ∀ u v, B u v = B v u := fun u v ↦ by
    refine Lp.ext ?_
    filter_upwards [hB_coe u v, hB_coe v u] with om h1 h2
    rw [h1, h2]; exact integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
  have hae_right : ∀ {R : (ℝ × ℝ) × Ω → Prop}, (∀ᵐ p ∂(ν.prod μ), R p) →
      ∀ᵐ om ∂μ, ∀ᵐ z ∂ν, R (z, om) := fun h ↦
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae h)
  have hB_zero_left : ∀ v, B 0 v = 0 := fun v ↦ by
    refine Lp.ext ?_
    filter_upwards [hB_coe 0 v, Lp.coeFn_zero ℝ 1 μ,
      hae_right (Lp.coeFn_zero ℝ 2 (ν.prod μ))] with om h1 h2 h0
    rw [h1, h2]; simp only [Pi.zero_apply]
    have h0' : (fun z : ℝ × ℝ ↦ (if z.1 ≤ t then ((0 : Lp ℝ 2 (ν.prod μ)) : _ → ℝ) (z, om) else 0) *
        (if z.1 ≤ t then v (z, om) else 0)) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h0] with z hz
      rw [hz, Pi.zero_apply]; simp
    rw [integral_congr_ae h0', integral_zero]
  have hB_add_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := fun u₁ u₂ v ↦ by
    refine Lp.ext ?_
    filter_upwards [hB_coe (u₁ + u₂) v, Lp.coeFn_add (B u₁ v) (B u₂ v), hB_coe u₁ v, hB_coe u₂ v,
      hae_right (Lp.coeFn_add u₁ u₂), (hB_int u₁ v).prod_left_ae,
      (hB_int u₂ v).prod_left_ae] with om h0 ha h1 h2 hadd hi1 hi2
    rw [h0, ha, Pi.add_apply, h1, h2, ← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hadd] with z hz
    rw [hz, Pi.add_apply]; split_ifs <;> ring
  have hB_smul_left : ∀ (c : ℝ) u v, B (c • u) v = c • B u v := fun c u v ↦ by
    refine Lp.ext ?_
    filter_upwards [hB_coe (c • u) v, Lp.coeFn_smul c (B u v), hB_coe u v,
      hae_right (Lp.coeFn_smul c u)] with om h0 hs h1 hsm
    rw [h0, hs, Pi.smul_apply, h1, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hsm] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  -- Closed submodule A_t¹ of L¹(μ) with F_t-measurable representatives
  let A_t : Set (Lp ℝ 1 μ) := {w | ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ (w : Ω → ℝ) =ᵐ[μ] Y}
  have hAt_closed : IsClosed A_t := isClosed_aeMeasurable_Lp (m := ℱ t) (p := 1)
  let hAt_sub : Submodule ℝ (Lp ℝ 1 μ) :=
    { carrier := A_t
      zero_mem' := ⟨0, measurable_const, Lp.coeFn_zero ℝ 1 μ⟩
      add_mem' := fun {u v} ⟨Y₁, h1m, h1e⟩ ⟨Y₂, h2m, h2e⟩ ↦
        ⟨Y₁ + Y₂, h1m.add h2m, by
          filter_upwards [Lp.coeFn_add u v, h1e, h2e] with om ha h1 h2
          rw [ha, Pi.add_apply, h1, h2]; rfl⟩
      smul_mem' := fun c {u} ⟨Y, hYm, hYe⟩ ↦
        ⟨c • Y, hYm.const_smul c, by
          filter_upwards [Lp.coeFn_smul c u, hYe] with om hs h1
          rw [hs, Pi.smul_apply, h1]; rfl⟩ }
  -- Every generator in S factorizes on {r ≤ t} as ψ(z) * Y(ω) with Y F_t-measurable
  let S := walshPredGenSet μ ℱ T
  have hS_fact : ∀ g ∈ S, ∃ (ψ : ℝ × ℝ → ℝ) (Y : Ω → ℝ), MemLp ψ 2 ν ∧ Measurable[ℱ t] Y ∧
      ∀ᵐ p ∂(ν.prod μ), (if p.1.1 ≤ t then g p else 0) = ψ p.1 * Y p.2 := by
    rintro g (⟨ψ, hψ, h_lp, _, rfl⟩ | ⟨a, b, φ, Z, h_lp, _, _, _, hφ, hZm, _, rfl⟩)
    · let ψ' : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ t then ψ z else 0
      have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≤ t} :=
        measurableSet_le measurable_fst measurable_const
      have hψ'_lp : MemLp ψ' 2 ν :=
        (hψ.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
          by_cases hz : z.1 ≤ t
          · have hmem : z ∈ {z : ℝ × ℝ | z.1 ≤ t} := hz; simp [ψ', hmem, hz]
          · have hmem : z ∉ {z : ℝ × ℝ | z.1 ≤ t} := hz; simp [ψ', hmem, hz])
      refine ⟨ψ', fun _ ↦ 1, hψ'_lp, measurable_const, ?_⟩
      filter_upwards [h_lp.coeFn_toLp] with p hp
      rw [hp]; simp [ψ']
    · by_cases hat : a < t
      · let ψ' : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ min b t then φ z.2 else 0
        refine ⟨ψ', Z, memLp_two_rect_spaceTime hφ, hZm.mono (ℱ.mono hat.le) le_rfl, ?_⟩
        filter_upwards [h_lp.coeFn_toLp] with p hp
        rw [hp]
        dsimp only [ψ']
        by_cases h1 : p.1.1 ≤ t
        · by_cases h2 : a < p.1.1 ∧ p.1.1 ≤ b
          · have h3 : a < p.1.1 ∧ p.1.1 ≤ min b t := ⟨h2.1, le_min h2.2 h1⟩
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
          · have h3 : ¬ (a < p.1.1 ∧ p.1.1 ≤ min b t) :=
              fun h ↦ h2 ⟨h.1, h.2.trans (min_le_left b t)⟩
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, zero_mul]
        · have h3 : ¬ (a < p.1.1 ∧ p.1.1 ≤ min b t) :=
            fun h ↦ h1 (h.2.trans (min_le_right b t))
          rw [ite_eq_right h1, ite_eq_right h3, zero_mul]
      · refine ⟨0, 0, MemLp.zero, measurable_const, ?_⟩
        filter_upwards [h_lp.coeFn_toLp] with p hp
        rw [hp]; simp only [Pi.zero_apply, mul_zero]
        by_cases h1 : p.1.1 ≤ t
        · have h2 : ¬ (a < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ hat (h.1.trans_le h1)
          simp [h1, h2]
        · simp [h1]
  have hB_gen : ∀ g₁ ∈ S, ∀ g₂ ∈ S, B g₁ g₂ ∈ hAt_sub := by
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨ψ₁, Y₁, _, hY1m, h1_ae⟩ := hS_fact g₁ hg₁
    obtain ⟨ψ₂, Y₂, _, hY2m, h2_ae⟩ := hS_fact g₂ hg₂
    let c : ℝ := ∫ z, ψ₁ z * ψ₂ z ∂ν
    change B g₁ g₂ ∈ A_t
    refine ⟨fun om ↦ c * (Y₁ om * Y₂ om), measurable_const.mul (hY1m.mul hY2m), ?_⟩
    filter_upwards [hB_coe g₁ g₂, hae_right h1_ae, hae_right h2_ae] with om hB h1 h2
    rw [hB]
    have hpt : (fun z : ℝ × ℝ ↦ (if z.1 ≤ t then g₁ (z, om) else 0) *
        (if z.1 ≤ t then g₂ (z, om) else 0)) =ᵐ[ν] fun z ↦ (ψ₁ z * ψ₂ z) * (Y₁ om * Y₂ om) := by
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1, hz2]; ring
    rw [integral_congr_ae hpt, integral_mul_const]
  have hB_span_left : ∀ u ∈ Submodule.span ℝ S, ∀ g₂ ∈ S, B u g₂ ∈ hAt_sub := by
    intro u hu g₂ hg₂
    induction hu using Submodule.span_induction with
    | mem x hx => exact hB_gen x hx g₂ hg₂
    | zero => rw [hB_zero_left]; exact hAt_sub.zero_mem
    | add x y _ _ ihx ihy => rw [hB_add_left]; exact hAt_sub.add_mem ihx ihy
    | smul c x _ ihx => rw [hB_smul_left]; exact hAt_sub.smul_mem c ihx
  have hB_span : ∀ u ∈ Submodule.span ℝ S, ∀ v ∈ Submodule.span ℝ S, B u v ∈ hAt_sub := by
    intro u hu v hv
    induction hv using Submodule.span_induction with
    | mem y hy => exact hB_span_left u hu y hy
    | zero => rw [hB_symm, hB_zero_left]; exact hAt_sub.zero_mem
    | add x y _ _ ihx ihy =>
      rw [hB_symm, hB_add_left, hB_symm x u, hB_symm y u]
      exact hAt_sub.add_mem ihx ihy
    | smul c x _ ihx =>
      rw [hB_symm, hB_smul_left, hB_symm x u]
      exact hAt_sub.smul_mem c ihx
  -- Continuity of Q v := B v v : L²(ν × μ) → L¹(μ) via Cauchy-Schwarz
  let Q : Lp ℝ 2 (ν.prod μ) → Lp ℝ 1 μ := fun v ↦ B v v
  have hQ_dist_le : ∀ u v : Lp ℝ 2 (ν.prod μ), ‖Q v - Q u‖ ≤ ‖v - u‖ * (‖v‖ + ‖u‖) := by
    intro u v
    have hnorm1 : ‖Q v - Q u‖ = ∫ om, |Q v om - Q u om| ∂μ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Q v) (Q u)] with om hom
      rw [hom, Pi.sub_apply, Real.norm_eq_abs]
    have hvu_sub : MemLp (fun p : (ℝ × ℝ) × Ω ↦ |v p - u p|) 2 (ν.prod μ) :=
      ((Lp.memLp v).sub (Lp.memLp u)).norm.ae_eq (.of_forall fun p ↦ Real.norm_eq_abs _)
    have hvu_add : MemLp (fun p : (ℝ × ℝ) × Ω ↦ |v p + u p|) 2 (ν.prod μ) :=
      ((Lp.memLp v).add (Lp.memLp u)).norm.ae_eq (.of_forall fun p ↦ Real.norm_eq_abs _)
    have hprod_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦ |v p - u p| * |v p + u p|) (ν.prod μ) :=
      hvu_sub.integrable_mul hvu_add
    have hpt : (fun om ↦ |Q v om - Q u om|) ≤ᵐ[μ]
        fun om ↦ ∫ z, |v (z, om) - u (z, om)| * |v (z, om) + u (z, om)| ∂ν := by
      filter_upwards [hB_coe v v, hB_coe u u, (hB_int v v).prod_left_ae,
        (hB_int u u).prod_left_ae, hprod_int.prod_left_ae] with om hv_om hu_om hiv hiu hip
      dsimp only [Q]
      rw [hv_om, hu_om, ← integral_sub hiv hiu]
      refine (abs_integral_le_integral_abs).trans (integral_mono (hiv.sub hiu).abs hip fun z ↦ ?_)
      by_cases hz : z.1 ≤ t
      · simp only [hz, ↓reduceIte]
        have hfac : v (z, om) * v (z, om) - u (z, om) * u (z, om) =
            (v (z, om) - u (z, om)) * (v (z, om) + u (z, om)) := by ring
        rw [hfac, abs_mul]
      · simp only [hz, ↓reduceIte, mul_zero, sub_self, abs_zero]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hint_lhs : Integrable (fun om ↦ |Q v om - Q u om|) μ :=
      ((Lp.memLp (Q v)).integrable le_rfl).sub ((Lp.memLp (Q u)).integrable le_rfl) |>.abs
    have hle1 : ‖Q v - Q u‖ ≤ ∫ p, |v p - u p| * |v p + u p| ∂(ν.prod μ) := by
      rw [hnorm1]
      calc ∫ om, |Q v om - Q u om| ∂μ
          ≤ ∫ om, (∫ z, |v (z, om) - u (z, om)| * |v (z, om) + u (z, om)| ∂ν) ∂μ :=
            integral_mono_ae hint_lhs hprod_int.integral_prod_right hpt
        _ = ∫ p, |v p - u p| * |v p + u p| ∂(ν.prod μ) := (integral_prod_symm _ hprod_int).symm
    let w₁ : Lp ℝ 2 (ν.prod μ) := hvu_sub.toLp (fun p ↦ |v p - u p|)
    let w₂ : Lp ℝ 2 (ν.prod μ) := hvu_add.toLp (fun p ↦ |v p + u p|)
    have hinner : ⟪w₁, w₂⟫ = ∫ p, |v p - u p| * |v p + u p| ∂(ν.prod μ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hvu_sub.coeFn_toLp, hvu_add.coeFn_toLp] with p h1 h2
      rw [h1, h2, Real.inner_apply]
    have hw1_norm : ‖w₁‖ = ‖v - u‖ := by
      have hsq : ‖w₁‖ ^ 2 = ‖v - u‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq, lp_norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [hvu_sub.coeFn_toLp, Lp.coeFn_sub v u] with p h1 hs
        rw [h1, hs, Pi.sub_apply, sq_abs]
      nlinarith [norm_nonneg w₁, norm_nonneg (v - u)]
    have hw2_norm : ‖w₂‖ = ‖v + u‖ := by
      have hsq : ‖w₂‖ ^ 2 = ‖v + u‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq, lp_norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [hvu_add.coeFn_toLp, Lp.coeFn_add v u] with p h2 ha
        rw [h2, ha, Pi.add_apply, sq_abs]
      nlinarith [norm_nonneg w₂, norm_nonneg (v + u)]
    calc ‖Q v - Q u‖ ≤ ⟪w₁, w₂⟫ := hinner ▸ hle1
      _ ≤ ‖w₁‖ * ‖w₂‖ := real_inner_le_norm w₁ w₂
      _ = ‖v - u‖ * ‖v + u‖ := by rw [hw1_norm, hw2_norm]
      _ ≤ ‖v - u‖ * (‖v‖ + ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le v u) (norm_nonneg _)
  have hQ_cont : Continuous Q := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let δ : ℝ := min 1 (ε / (2 * ‖u‖ + 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have hv_lt1 : ‖v - u‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_lt2 : ‖v - u‖ < ε / (2 * ‖u‖ + 2) := lt_of_lt_of_le hv (min_le_right _ _)
    have hv_norm : ‖v‖ < ‖u‖ + 1 := by
      have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (v - u) u
      linarith
    have hsum_pos : 0 < 2 * ‖u‖ + 2 := by positivity
    have hsum_lt : ‖v‖ + ‖u‖ ≤ 2 * ‖u‖ + 2 := by linarith
    calc ‖Q v - Q u‖ ≤ ‖v - u‖ * (‖v‖ + ‖u‖) := hQ_dist_le u v
      _ ≤ ‖v - u‖ * (2 * ‖u‖ + 2) := mul_le_mul_of_nonneg_left hsum_lt (norm_nonneg _)
      _ < (ε / (2 * ‖u‖ + 2)) * (2 * ‖u‖ + 2) :=
        mul_lt_mul_of_pos_right hv_lt2 hsum_pos
      _ = ε := div_mul_cancel₀ ε hsum_pos.ne'
  -- Closed preimage Q ⁻¹' A_t contains span S, hence closure (span S) = P
  have hpre_closed : IsClosed (Q ⁻¹' A_t) := hAt_closed.preimage hQ_cont
  have hspan_sub : (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) ⊆ Q ⁻¹' A_t :=
    fun v hv ↦ (hB_span v hv v hv : B v v ∈ A_t)
  have hcl_sub : closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) ⊆ Q ⁻¹' A_t :=
    closure_minimal hspan_sub hpre_closed
  rcases hH with ⟨hH_lp, hH_mem⟩
  have hu_in : hH_lp.toLp (Function.uncurry H) ∈ Q ⁻¹' A_t := by
    rw [lineWalshPredictableSubspace_def] at hH_mem
    exact hcl_sub hH_mem
  obtain ⟨Y, hYm, hYeq⟩ := hu_in
  refine ⟨Y, hYm, ?_⟩
  filter_upwards [hB_coe (hH_lp.toLp _) (hH_lp.toLp _), hYeq,
    hae_right hH_lp.coeFn_toLp] with om hQ_om hY_om hH_om
  rw [← hY_om, hQ_om]
  refine integral_congr_ae ?_
  filter_upwards [hH_om] with z hz
  rw [hz, sq]; rfl

/-- **Walsh martingale theorem**: for any predictable integrand $H \in \mathcal{P}_T$, the process
$t \mapsto J(\mathbf{1}_{\{r \le t\}} H)$ is an a.e. $(\mathcal{F}_t, \mu)$-martingale on
$[0, T]$. -/
theorem IsLineWalshIntegralFor.isAeMartingaleOn (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsAeMartingaleOn μ ℱ 0 T (fun t ↦ J (fun z om ↦ if z.1 ≤ t then H z om else 0)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨fun t _ ↦ (hJ.isometry _ (isLinePredictableWalshIntegrand_restrict_Iic t hH)).1.integrable
      one_le_two,
    fun t ht ↦ hJ.adapted_restrict ht.1 hH, fun s hs t ht hst ↦ ?_⟩
  have hHs := isLinePredictableWalshIntegrand_restrict_Iic s hH
  have hHt := isLinePredictableWalshIntegrand_restrict_Iic t hH
  have hHst := isLinePredictableWalshIntegrand_restrict_Ioc s t hH
  have hMs_int : Integrable (J (fun z om ↦ if z.1 ≤ s then H z om else 0)) μ :=
    (hJ.isometry _ hHs).1.integrable one_le_two
  have hMt_int : Integrable (J (fun z om ↦ if z.1 ≤ t then H z om else 0)) μ :=
    (hJ.isometry _ hHt).1.integrable one_le_two
  obtain ⟨Ys, hYsm, hYseq⟩ := hJ.adapted_restrict hs.1 hH
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hMt_int
    (fun _ _ _ ↦ hMs_int.integrableOn) (fun A hA _ ↦ ?_)
    ⟨Ys, hYsm.stronglyMeasurable, hYseq⟩).symm
  have hsplit : (fun z om ↦ if z.1 ≤ t then H z om else 0) =
      (fun z om ↦ if z.1 ≤ s then H z om else 0) +
        (fun z om ↦ if s < z.1 ∧ z.1 ≤ t then H z om else 0) := by
    ext z om; simp only [Pi.add_apply]
    by_cases h1 : z.1 ≤ s
    · have h2 : z.1 ≤ t := h1.trans hst
      simp [h1, h2]
    · by_cases h2 : z.1 ≤ t
      · have h3 : s < z.1 ∧ z.1 ≤ t := ⟨lt_of_not_ge h1, h2⟩
        simp [h1, h2, h3]
      · simp [h1, h2]
  have hadd : J (fun z om ↦ if z.1 ≤ t then H z om else 0) =ᵐ[μ]
      fun om ↦ J (fun z om ↦ if z.1 ≤ s then H z om else 0) om +
        J (fun z om ↦ if s < z.1 ∧ z.1 ≤ t then H z om else 0) om := by
    rw [hsplit]; exact hJ.map_add _ _ hHs hHst
  have hzero : ∫ om in A, J (fun z om ↦ if s < z.1 ∧ z.1 ≤ t then H z om else 0) om ∂μ = 0 :=
    hJ.setIntegral_future_eq_zero hs.1 hA hHst fun z om hz ↦ by simp [not_lt.mpr hz]
  have hint_st : Integrable (J (fun z om ↦ if s < z.1 ∧ z.1 ≤ t then H z om else 0)) μ :=
    (hJ.isometry _ hHst).1.integrable one_le_two
  rw [setIntegral_congr_ae (ℱ.le s A hA) (hadd.mono fun om hom _ ↦ hom),
    integral_add hMs_int.integrableOn hint_st.integrableOn, hzero, add_zero]

/-- **Walsh quadratic-variation martingale theorem**: for any predictable integrand
$H \in \mathcal{P}_T$, the process
$t \mapsto J(\mathbf{1}_{\{r \le t\}} H)^2 - \int_{\{r \le t\}} H^2 \, d\nu$
is an a.e. $(\mathcal{F}_t, \mu)$-martingale on $[0, T]$. -/
theorem IsLineWalshIntegralFor.quad_isAeMartingaleOn (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsAeMartingaleOn μ ℱ 0 T (fun t om ↦
      (J (fun z om ↦ if z.1 ≤ t then H z om else 0) om) ^ 2 -
        ∫ z, (if z.1 ≤ t then H z om else 0) ^ 2 ∂posHalfLineSpaceTimeMeasure) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let M : ℝ → Ω → ℝ := fun t ↦ J (fun z om ↦ if z.1 ≤ t then H z om else 0)
  let A : ℝ → Ω → ℝ := fun t om ↦ ∫ z, (if z.1 ≤ t then H z om else 0) ^ 2 ∂ν
  have hM_lp : ∀ t : ℝ, MemLp (M t) 2 μ := fun t ↦
    (hJ.isometry _ (isLinePredictableWalshIntegrand_restrict_Iic t hH)).1
  have hA_int : ∀ t : ℝ, Integrable (A t) μ := fun t ↦
    (isLinePredictableWalshIntegrand_restrict_Iic t hH).memLp.integrable_sq.integral_prod_right
  have hQ_int : ∀ t : ℝ, Integrable (fun om ↦ M t om ^ 2 - A t om) μ := fun t ↦
    (hM_lp t).integrable_sq.sub (hA_int t)
  have hQ_ad : ∀ t ∈ Icc (0 : ℝ) T, ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧
      (fun om ↦ M t om ^ 2 - A t om) =ᵐ[μ] Y := fun t ht ↦ by
    obtain ⟨Y₁, h1m, h1e⟩ := hJ.adapted_restrict ht.1 hH
    obtain ⟨Y₂, h2m, h2e⟩ := hH.adapted_integral_sq_restrict (t := t)
    refine ⟨fun om ↦ Y₁ om ^ 2 - Y₂ om, (h1m.pow_const 2).sub h2m, ?_⟩
    filter_upwards [h1e, h2e] with om h1 h2; dsimp only [M, A]; rw [h1, h2]
  refine ⟨fun t _ ↦ hQ_int t, hQ_ad, fun s hs t ht hst ↦ ?_⟩
  obtain ⟨Ys, hYsm, hYseq⟩ := hQ_ad s hs
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hQ_int t)
    (fun _ _ _ ↦ (hQ_int s).integrableOn) (fun B hB _ ↦ ?_)
    ⟨Ys, hYsm.stronglyMeasurable, hYseq⟩).symm
  have hHs := isLinePredictableWalshIntegrand_restrict_Iic s hH
  have hHt := isLinePredictableWalshIntegrand_restrict_Iic t hH
  have hHst := isLinePredictableWalshIntegrand_restrict_Ioc s t hH
  let D : Ω → ℝ := J (fun z om ↦ if s < z.1 ∧ z.1 ≤ t then H z om else 0)
  have hD_lp : MemLp D 2 μ := (hJ.isometry _ hHst).1
  have hsplit : (fun z om ↦ if z.1 ≤ t then H z om else 0) =
      (fun z om ↦ if z.1 ≤ s then H z om else 0) +
        (fun z om ↦ if s < z.1 ∧ z.1 ≤ t then H z om else 0) := by
    ext z om; simp only [Pi.add_apply]
    by_cases h1 : z.1 ≤ s
    · have h2 : z.1 ≤ t := h1.trans hst
      simp [h1, h2]
    · by_cases h2 : z.1 ≤ t
      · have h3 : s < z.1 ∧ z.1 ≤ t := ⟨lt_of_not_ge h1, h2⟩
        simp [h1, h2, h3]
      · simp [h1, h2]
  have hadd : M t =ᵐ[μ] fun om ↦ M s om + D om := by
    dsimp only [M, D]; rw [hsplit]; exact hJ.map_add _ _ hHs hHst
  -- 1. Cross term ∫_B M_s D = 0
  have hcross : ∫ om in B, M s om * D om ∂μ = 0 := by
    obtain ⟨Y_M, hYM_m, hYM_eq⟩ := hJ.adapted_restrict hs.1 hH
    have hX_lp : MemLp (B.indicator (M s)) 2 μ :=
      (hM_lp s).indicator (ℱ.le s B hB).nullMeasurableSet
    have hX_m : ∃ X' : Ω → ℝ, Measurable[ℱ s] X' ∧ B.indicator (M s) =ᵐ[μ] X' :=
      ⟨B.indicator Y_M, hYM_m.indicator hB,
        hYM_eq.mono fun om hom ↦ by by_cases h : om ∈ B <;> simp [M, h, hom]⟩
    have h0 := hJ.integral_past_mul_future_eq_zero hs.1 hX_lp hX_m hHst
      fun z om hz ↦ by simp [not_lt.mpr hz]
    rw [← integral_indicator (ℱ.le s B hB), ← h0]
    refine integral_congr_ae (.of_forall fun om ↦ ?_)
    dsimp only [D]; by_cases hom : om ∈ B <;> simp [hom]
  -- 2. Increment square term ∫_B D² = ∫_B (A_t - A_s)
  have hDsq : ∫ om in B, D om ^ 2 ∂μ = ∫ om in B, (A t om - A s om) ∂μ := by
    have hisom := hJ.setIntegral_future_sq_eq hs.1 hB hHst fun z om hz ↦ by simp [not_lt.mpr hz]
    rw [hisom]
    refine setIntegral_congr_ae (ℱ.le s B hB) ?_
    filter_upwards [hHt.memLp.integrable_sq.prod_left_ae,
      hHs.memLp.integrable_sq.prod_left_ae] with om hint_t hint_s _
    dsimp only [A, ν]
    dsimp only [Function.uncurry] at hint_t hint_s
    rw [← integral_sub hint_t hint_s]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases h1 : z.1 ≤ s
    · have h2 : z.1 ≤ t := h1.trans hst
      simp [h1, h2]
    · by_cases h2 : z.1 ≤ t
      · have h3 : s < z.1 ∧ z.1 ≤ t := ⟨lt_of_not_ge h1, h2⟩
        simp [h1, h2, h3]
      · simp [h1, h2]
  -- 3. Combine: ∫_B (M_t² - A_t) = ∫_B (M_s² - A_s)
  have hMt_sq_eq : ∫ om in B, M t om ^ 2 ∂μ =
      ∫ om in B, M s om ^ 2 ∂μ + ∫ om in B, (A t om - A s om) ∂μ := by
    have hcongr : ∫ om in B, M t om ^ 2 ∂μ =
        ∫ om in B, (M s om ^ 2 + 2 * (M s om * D om) + D om ^ 2) ∂μ := by
      refine setIntegral_congr_ae (ℱ.le s B hB) ?_
      filter_upwards [hadd] with om hom _
      rw [hom]; ring
    have hi1 : IntegrableOn (fun om ↦ M s om ^ 2) B μ := (hM_lp s).integrable_sq.integrableOn
    have hi2 : IntegrableOn (fun om ↦ 2 * (M s om * D om)) B μ :=
      (((hM_lp s).integrable_mul hD_lp).const_mul 2).integrableOn
    have hi12 : IntegrableOn (fun om ↦ M s om ^ 2 + 2 * (M s om * D om)) B μ := hi1.add hi2
    have hi3 : IntegrableOn (fun om ↦ D om ^ 2) B μ := hD_lp.integrable_sq.integrableOn
    rw [hcongr, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, hcross, mul_zero, add_zero, hDsq]
  have hsub_s : ∫ om in B, (M s om ^ 2 - A s om) ∂μ =
      ∫ om in B, M s om ^ 2 ∂μ - ∫ om in B, A s om ∂μ :=
    integral_sub (hM_lp s).integrable_sq.integrableOn (hA_int s).integrableOn
  have hsub_t : ∫ om in B, (M t om ^ 2 - A t om) ∂μ =
      ∫ om in B, M t om ^ 2 ∂μ - ∫ om in B, A t om ∂μ :=
    integral_sub (hM_lp t).integrable_sq.integrableOn (hA_int t).integrableOn
  have hsub_A : ∫ om in B, (A t om - A s om) ∂μ =
      ∫ om in B, A t om ∂μ - ∫ om in B, A s om ∂μ :=
    integral_sub (hA_int t).integrableOn (hA_int s).integrableOn
  linarith

end AdaptednessAndMartingale

end ProbabilityTheory
