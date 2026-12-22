module

public import PaperLib.Analysis.EllipticPDE.DirichletGradient

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Localization
import TauCeti.Analysis.PDE.Regularity.Hessian.Localization
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Uniform A Priori Estimate and Coercivity Along the Homotopy

This module proves the global `W^{2,p}` a priori and coercive estimates on
`ZeroTraceW2p volume Omega p` uniformly along the affine homotopy from `Δ` to `L`:

* `TauCeti.PDE.DirichletW2p.exists_uniform_apriori_w2p_homotopy`: uniform-in-`t ∈ [0, 1]` global
  Calderón–Zygmund a priori estimate `‖u‖_{W^{2,p}} ≤ C (‖L_t u‖_{L^p} + ‖u‖_{L^p})`.
* `TauCeti.PDE.DirichletW2p.exists_uniform_coercive_w2p_homotopy`: compactness-contradiction
  upgrade (using Rellich–Kondrachov and `calderonZygmund_dirichlet_w2p_uniqueness`) to the uniform
  coercive bound `‖u‖_{W^{2,p}} ≤ C ‖L_t u‖_{L^p}` for all `t ∈ [0, 1]`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace TauCeti.PDE.DirichletW2p

/-! ### Uniform-in-`t` a priori `W^{2,p}` estimate along the homotopy -/

section UniformAprioriHomotopy

private lemma norm_wkp2_le_sum {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp μ Omega p 2) :
    ‖u‖ ≤ ‖Wkp.iteratedGradient 1 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.value 2 u‖ := by
  have h2 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 u)
  have h0 : ‖Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u)‖ = ‖Wkp.value 2 u‖ := by
    rw [Wkp.value_succ, Wkp.value_succ, Wkp.value_zero]
  linarith

private lemma norm_fderiv_le_of_lipschitzOnWith' {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S)
    {g : E → F} {K : ℝ≥0} (hg : LipschitzOnWith K g S) {x : E} (hx : x ∈ S) :
    ‖fderiv ℝ g x‖ ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ g x
  · refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • v) - g x))
        (nhdsWithin 0 (Ioi 0)) (nhds (fderiv ℝ g x v)) := by
      simpa [slope_def_field] using (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
        ‖t⁻¹ • (g (x + t • v) - g x)‖ ≤ (K : ℝ) * ‖v‖ := by
      have hopen : ∀ᶠ t : ℝ in nhds (0 : ℝ), x + t • v ∈ S := by
        have hcont : Continuous fun t : ℝ ↦ x + t • v :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hx)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with t htU htpos
      rw [mem_Ioi] at htpos
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos)]
      have hlip := hg.norm_sub_le htU hx
      have hsub : x + t • v - x = t • v := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at hlip
      calc t⁻¹ * ‖g (x + t • v) - g x‖ ≤ t⁻¹ * ((K : ℝ) * (t * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_pos.2 htpos).le
        _ = (K : ℝ) * ‖v‖ := by field_simp [htpos.ne']
    exact le_of_tendsto hlim.norm hev
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.coe_nonneg

private lemma opNorm_matrixToCLM_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i j : Fin n, |M i j| ≤ C) : ‖matrixToCLM M‖ ≤ (n : ℝ) ^ 2 * C := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have he1 : ∀ i : Fin n, ‖e i‖ = 1 := fun i ↦ by simp [e]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hexp : matrixToCLM M v = ∑ i : Fin n, (matrixToCLM M v i) • e i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' (matrixToCLM M v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, e]
  rw [hexp]
  calc ‖∑ i : Fin n, (matrixToCLM M v i) • e i‖
      ≤ ∑ i : Fin n, ‖(matrixToCLM M v i) • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (n : ℝ) * C * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, he1 i, mul_one, matrixToCLM_apply]
        calc |∑ j : Fin n, M i j * v j|
            ≤ ∑ j : Fin n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, C * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              have hvj : |v j| ≤ ‖v‖ := by
                have h := PiLp.norm_apply_le v j
                rwa [Real.norm_eq_abs] at h
              exact mul_le_mul (hM i j) hvj (abs_nonneg _) hC
          _ = (n : ℝ) * C * ‖v‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (n : ℝ) ^ 2 * C * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma quadraticForm_ge_on_closure {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha_cont : ContinuousOn a (closure s)) (ha_ell : UniformlyEllipticOn s a lam Lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure s) (ξ : EuclideanSpace ℝ (Fin n)) :
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := by
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 hx
  have ha_tend : Tendsto (fun k ↦ a (u k)) atTop (nhds (a x)) :=
    (ha_cont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hu_tend (Eventually.of_forall fun k ↦ subset_closure (hu_mem k)))
  have hsum_cont : ∀ (t : Finset (Fin n)) (g : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ),
      (∀ i ∈ t, Continuous (g i)) → Continuous (fun M ↦ ∑ i ∈ t, g i M) := by
    intro t g hg
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert b t hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hg b (Finset.mem_insert_self b t)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hq_cont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toQuadraticForm' ξ := by
    have : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toQuadraticForm' ξ) =
        fun M ↦ ∑ i : Fin n, ξ i * ∑ j : Fin n, M i j * ξ j := by
      ext M; simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
    rw [this]
    exact hsum_cont Finset.univ _ fun i _ ↦ continuous_const.mul
      (hsum_cont Finset.univ _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const)
  exact ge_of_tendsto (hq_cont.continuousAt.tendsto.comp ha_tend)
    (Eventually.of_forall fun k ↦ ha_ell.lower_bound (hu_mem k) ξ)

private lemma exists_lp_of_ae_norm_le_three {α E₁ E₂ E₃ : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : α → ℝ}
    {g₁ : α → E₁} {g₂ : α → E₂} {g₃ : α → E₃} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hf : AEStronglyMeasurable f μ)
    (hg₁ : MemLp g₁ p μ) (hg₂ : MemLp g₂ p μ) (hg₃ : MemLp g₃ p μ)
    (hpt : ∀ᵐ x ∂μ, ‖f x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖ + c₃ * ‖g₃ x‖) :
    ∃ F : Lp ℝ p μ, (F : α → ℝ) =ᵐ[μ] f ∧
      ‖F‖ ≤ c₁ * lpNorm g₁ p μ + c₂ * lpNorm g₂ p μ + c₃ * lpNorm g₃ p μ := by
  have hrhs_m : MemLp (fun x ↦ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖ + c₃ * ‖g₃ x‖) p μ :=
    ((hg₁.norm.const_mul c₁).add (hg₂.norm.const_mul c₂)).add (hg₃.norm.const_mul c₃)
  have hf_m : MemLp f p μ :=
    hrhs_m.of_le hf (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hf_m.toLp f, hf_m.coeFn_toLp, ?_⟩
  let G₁ : Lp ℝ p μ := hg₁.norm.toLp _
  let G₂ : Lp ℝ p μ := hg₂.norm.toLp _
  let G₃ : Lp ℝ p μ := hg₃.norm.toLp _
  have hle : ‖hf_m.toLp f‖ ≤ ‖c₁ • G₁ + c₂ • G₂ + c₃ • G₃‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hf_m.coeFn_toLp, hpt,
      Lp.coeFn_add (c₁ • G₁ + c₂ • G₂) (c₃ • G₃), Lp.coeFn_add (c₁ • G₁) (c₂ • G₂),
      Lp.coeFn_smul c₁ G₁, Lp.coeFn_smul c₂ G₂, Lp.coeFn_smul c₃ G₃,
      hg₁.norm.coeFn_toLp, hg₂.norm.coeFn_toLp, hg₃.norm.coeFn_toLp] with
      x hf_x hx ha1 ha2 hs1 hs2 hs3 h1 h2 h3
    rw [hf_x, ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, hs2, hs3, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, h2, h3]
    exact hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm
  have hn1 : ‖G₁‖ = lpNorm g₁ p μ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ hg₁.aestronglyMeasurable, toReal_eLpNorm]
  have hn2 : ‖G₂‖ = lpNorm g₂ p μ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ hg₂.aestronglyMeasurable, toReal_eLpNorm]
  have hn3 : ‖G₃‖ = lpNorm g₃ p μ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ hg₃.aestronglyMeasurable, toReal_eLpNorm]
  calc ‖hf_m.toLp f‖ ≤ ‖c₁ • G₁ + c₂ • G₂ + c₃ • G₃‖ := hle
    _ ≤ ‖c₁ • G₁‖ + ‖c₂ • G₂‖ + ‖c₃ • G₃‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = c₁ * lpNorm g₁ p μ + c₂ * lpNorm g₂ p μ + c₃ * lpNorm g₃ p μ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂,
          Real.norm_of_nonneg hc₃, hn1, hn2, hn3]

private lemma lpNorm_lp_eq_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (g : Lp E p μ) : lpNorm g p μ = ‖g‖ := by
  rw [← toReal_eLpNorm, ← Lp.norm_def]

private lemma exists_local_apriori_interior {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ), IsOpen S ∧ x₀ ∈ S ∧ 0 ≤ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
          lpNorm (Wkp.iteratedGradient 1 u.val) p (volume.restrict ((Omega : Set _) ∩ S)) ≤
            K * (‖homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u‖ +
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) := by
  obtain ⟨C_cz, δ_cz, hδ_cz, hCZ⟩ :=
    exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le
      (n := n) (p := p) hp hp_top
  let lam' : ℝ := min 1 lam
  let Lam' : ℝ := max 1 Lam
  have hlam' : 0 < lam' := lt_min zero_lt_one ha_ell.pos
  have hLam' : 0 ≤ Lam' := le_trans zero_le_one (le_max_left 1 Lam)
  have hcont_at : ContinuousAt a x₀ :=
    ha_cont.continuousAt (mem_nhds_iff.2 ⟨Omega, subset_closure, Omega.isOpen, hx₀⟩)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  have hosc_entry : ∀ q : Fin n × Fin n, ∃ r_q > 0,
      ∀ z, dist z x₀ < r_q → |a z q.1 q.2 - a x₀ q.1 q.2| < δ_cz * lam' := fun q ↦ by
    have hq : ContinuousAt (fun z ↦ a z q.1 q.2) x₀ :=
      (continuous_apply_apply q.1 q.2).continuousAt.comp hcont_at
    obtain ⟨rq, hrq, hballq⟩ := Metric.continuousAt_iff.1 hq (δ_cz * lam') (mul_pos hδ_cz hlam')
    exact ⟨rq, hrq, fun z hz ↦ by simpa [Real.dist_eq] using hballq hz⟩
  choose r_ij hr_ij hosc_ij using hosc_entry
  let q₀ : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let r₂ : ℝ := Finset.univ.inf' ⟨q₀, Finset.mem_univ q₀⟩ r_ij
  have hr₂ : 0 < r₂ := (Finset.lt_inf'_iff _).2 fun q _ ↦ hr_ij q
  have hosc : ∀ z, dist z x₀ < r₂ → ∀ i j : Fin n, |a z i j - a x₀ i j| < δ_cz * lam' :=
    fun z hz i j ↦
      hosc_ij (i, j) z (lt_of_lt_of_le hz (Finset.inf'_le r_ij (Finset.mem_univ (i, j))))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hballΩ : ball x₀ r ⊆ (Omega : Set _) :=
    (ball_subset_ball (min_le_left _ _)).trans hball₁
  obtain ⟨ζ, hζ_cd, hζ_range, hζ_one, hζ_cpt, hζ_supp⟩ :=
    (isCompact_closedBall x₀ (r / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨M₁, M₂, hM₁0, hM₂0, hζ_abs, hζ_g, hζ_h⟩ :=
    exists_cutoff_second_deriv_bounds hζ_cd hζ_range hζ_cpt
  let C_op : ℝ := (C_cz : ℝ) / lam'
  let C_lo : ℝ := (C_cz : ℝ) / lam' * (n : ℝ) ^ 2 * Lam' + 1
  let K : ℝ := max C_op (max (C_op * max β 0 + C_lo * (2 * M₁)) (C_op * max γ 0 + C_lo * M₂))
  have hC_op0 : 0 ≤ C_op := by positivity
  have hC_lo0 : 0 ≤ C_lo := by positivity
  refine ⟨ball x₀ (r / 2), K, isOpen_ball, mem_ball_self (half_pos hr),
    le_trans hC_op0 (le_max_left _ _), fun t ht u ↦ ?_⟩
  let L_t := homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ t
  have ha_ell_t := homotopyA_uniformlyEllipticOn ha_ell ht
  have ha_meas_t : AEStronglyMeasurable (homotopyA a t) (volume.restrict (Omega : Set _)) := by
    let toM : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
        Matrix (Fin n) (Fin n) ℝ :=
      fun T i j ↦ ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ
    have htoM_cont : Continuous toM := continuous_pi fun i ↦ continuous_pi fun j ↦
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single j 1)).continuous.inner continuous_const)
    have hclm_m : AEStronglyMeasurable (fun x ↦ matrixToCLM (homotopyA a t x))
        (volume.restrict (Omega : Set _)) :=
      (continuous_matrixToCLM.comp_continuousOn
        ((homotopyA_continuousOn ha_cont t).mono subset_closure)).aestronglyMeasurable
          Omega.isOpen.measurableSet
    have heq : (fun x ↦ toM (matrixToCLM (homotopyA a t x))) = homotopyA a t := by
      ext x i j
      simp [toM, EuclideanSpace.inner_single_right, matrixToCLM_apply, PiLp.single_apply]
    exact heq ▸ htoM_cont.comp_aestronglyMeasurable hclm_m
  have hF_meas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      homotopyA a t x i j * ⟪Wkp.iteratedGradient 1 u.val x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ) (volume.restrict (Omega : Set _)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (((continuous_apply_apply i j).comp_continuousOn
          ((homotopyA_continuousOn ha_cont t).mono subset_closure)).aestronglyMeasurable
            Omega.isOpen.measurableSet).mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u.val))).inner
            aestronglyMeasurable_const)
  have hF_pt : ∀ᵐ x ∂volume.restrict (Omega : Set _),
      ‖∑ i : Fin n, ∑ j : Fin n, homotopyA a t x i j *
          ⟪Wkp.iteratedGradient 1 u.val x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ‖ ≤
        1 * ‖(L_t u : EuclideanSpace ℝ (Fin n) → ℝ) x‖ +
          max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val) x‖ +
          max γ 0 * ‖Wkp.value 2 u.val x‖ := by
    filter_upwards [homotopyOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ t u,
      homotopyB_norm_le hbβ ht, homotopyC_abs_le hcγ ht] with x hL hbx hcx
    rw [strongNonDivergenceOp_apply] at hL
    have heq : ∑ i : Fin n, ∑ j : Fin n, homotopyA a t x i j *
        ⟪Wkp.iteratedGradient 1 u.val x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ =
        (L_t u : EuclideanSpace ℝ (Fin n) → ℝ) x -
          ⟪homotopyB b t x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val) x⟫_ℝ -
          homotopyC c t x * Wkp.value 2 u.val x := by linarith
    rw [heq, Real.norm_eq_abs]
    have h1 : |⟪homotopyB b t x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val) x⟫_ℝ| ≤
        max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val) x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
    have h2 : |homotopyC c t x * Wkp.value 2 u.val x| ≤ max γ 0 * ‖Wkp.value 2 u.val x‖ := by
      rw [abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hcx (abs_nonneg _)
    have htri : |(L_t u : EuclideanSpace ℝ (Fin n) → ℝ) x -
        ⟪homotopyB b t x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val) x⟫_ℝ -
        homotopyC c t x * Wkp.value 2 u.val x| ≤
        |(L_t u : EuclideanSpace ℝ (Fin n) → ℝ) x| +
        |⟪homotopyB b t x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val) x⟫_ℝ| +
        |homotopyC c t x * Wkp.value 2 u.val x| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [Real.norm_eq_abs, one_mul]
    linarith
  obtain ⟨F, hF_ae, hF_norm⟩ := exists_lp_of_ae_norm_le_three zero_le_one (le_max_right β 0)
    (le_max_right γ 0) hF_meas (Lp.memLp (L_t u)) (Lp.memLp _) (Lp.memLp _) hF_pt
  rw [lpNorm_lp_eq_norm, lpNorm_lp_eq_norm, lpNorm_lp_eq_norm] at hF_norm
  have hcz_est := hCZ hlam' (ha_ell_t.lower_bound hx₀) hζ_cd hζ_cpt (hζ_supp.trans hballΩ)
    hζ_g hζ_h ha_meas_t le_rfl (Eventually.of_forall fun x hx i j ↦ by
      have hxb : x ∈ ball x₀ r := hζ_supp hx
      have hij : |a x i j - a x₀ i j| < δ_cz * lam' :=
        hosc x (lt_of_lt_of_le (mem_ball.1 hxb) (min_le_right _ _)) i j
      exact (homotopyA_abs_sub_le ht x x₀ i j).trans hij.le)
    hLam' (Eventually.of_forall fun x hx i j ↦ homotopyA_abs_le ha_ell ht (hballΩ (hζ_supp hx)) i j)
    u.val F (hF_ae.mono fun _ h ↦ h.symm)
  have hζF : lpNorm (fun x ↦ ζ x * F x) p (volume.restrict Omega) ≤ ‖F‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
      (eLpNorm_mono_ae (hζ_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
        (Eventually.of_forall fun x ↦ ?_))
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζ_abs x)
  have hlhs : lpNorm (Wkp.iteratedGradient 1 u.val) p
      (volume.restrict ((Omega : Set _) ∩ ball x₀ (r / 2))) ≤
      lpNorm (fun x ↦ ζ x • Wkp.iteratedGradient 1 u.val x) p (volume.restrict Omega) := by
    have hae : (Wkp.iteratedGradient 1 u.val : _ → _)
        =ᵐ[volume.restrict ((Omega : Set _) ∩ ball x₀ (r / 2))]
        fun x ↦ ζ x • Wkp.iteratedGradient 1 u.val x := by
      filter_upwards [ae_restrict_mem (Omega.isOpen.inter isOpen_ball).measurableSet] with x hx
      have hζ1 : ζ x = 1 := interior_subset (hζ_one (ball_subset_closedBall hx.2))
      rw [hζ1, one_smul]
    rw [lpNorm_congr_ae hae, ← toReal_eLpNorm, ← toReal_eLpNorm]
    have hmem : MemLp (fun x ↦ ζ x • Wkp.iteratedGradient 1 u.val x) p (volume.restrict Omega) :=
      ((Lp.memLp (Wkp.iteratedGradient 1 u.val)).norm).of_le
        (hζ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hζ_abs x))
    exact ENNReal.toReal_mono hmem.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
  have h1 : C_op * lpNorm (fun x ↦ ζ x * F x) p (volume.restrict Omega) ≤
      C_op * (‖L_t u‖ + max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
        max γ 0 * ‖Wkp.value 2 u.val‖) :=
    mul_le_mul_of_nonneg_left (hζF.trans (by simpa only [one_mul] using hF_norm)) hC_op0
  have hK1 : C_op ≤ K := le_max_left _ _
  have hK2 : C_op * max β 0 + C_lo * (2 * M₁) ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : C_op * max γ 0 + C_lo * M₂ ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hnn1 := norm_nonneg (L_t u)
  have hnn2 := norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val))
  have hnn3 := norm_nonneg (Wkp.value 2 u.val)
  have hm1 := mul_le_mul_of_nonneg_right hK1 hnn1
  have hm2 := mul_le_mul_of_nonneg_right hK2 hnn2
  have hm3 := mul_le_mul_of_nonneg_right hK3 hnn3
  dsimp only [C_op, C_lo] at *
  linarith

private lemma exists_boundary_flat_rhs {n : ℕ} {hn : 0 < n}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p 2)
    (hv_u : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u.val (ch.Ψ y)) :
    ∃ F_flat : Lp ℝ p (volume.restrict (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))),
      ((F_flat : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (ch.flatSlice : Set _)]
        fun y ↦ ∑ k : Fin n, ∑ l : Fin n, pushedMatrix ch (homotopyA a t) y k l *
          ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single k 1),
            EuclideanSpace.single l 1⟫_ℝ) ∧
      ‖F_flat‖ ≤ ch.c⁻¹ ^ (1 / p).toReal * ‖homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u‖ +
        (ch.L * max β 0 + (n : ℝ) ^ 2 * max 1 Lam * (ch.K : ℝ)) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ +
        max γ 0 * ‖Wkp.value 2 v‖ := by
  let L_t := homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ t
  let fac : ℝ := ch.c⁻¹ ^ (1 / p).toReal
  let C_drift : ℝ := ch.L * max β 0 + (n : ℝ) ^ 2 * max 1 Lam * (ch.K : ℝ)
  have hC_drift0 : 0 ≤ C_drift := by
    have : 0 < ch.L := ch.L_pos
    have : 0 ≤ max 1 Lam := le_trans zero_le_one (le_max_left 1 Lam)
    have : 0 ≤ max β 0 := le_max_right β 0
    have : 0 ≤ (ch.K : ℝ) := ch.K.coe_nonneg
    positivity
  have hΨ_cd : ContDiffOn ℝ 1 ch.Ψ ch.flatSlice := ch.contDiffOn_Ψ.mono inf_le_right
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      (hΨ_cd.differentiableOn one_ne_zero) (ch.injOn_Ψ.mono inf_le_right)
      ch.mapsTo_Ψ_slice ch.c_pos (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
  have hΨ_aem : AEMeasurable ch.Ψ (volume.restrict (ch.flatSlice : Set _)) :=
    hΨ_cd.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict (Omega : Set _), P x) →
        ∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _), P (ch.Ψ y) := fun hP ↦
    ae_comp_of_map_absolutelyContinuous hΨ_aem (Measure.absolutelyContinuous_of_le_smul hmapΨ)
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_left :
        ch.domainSlice ≤ Omega)) hP)
  have hdom_eq : strongNonDivergenceOp (pushedMatrix ch (homotopyA a t))
      (pushedDrift ch (homotopyA a t) (homotopyB b t)) (homotopyC c t ∘ ch.Ψ) v
      =ᵐ[volume.restrict ch.flatSlice] fun y ↦ (L_t u : EuclideanSpace ℝ (Fin n) → ℝ) (ch.Ψ y) := by
    let hdom : ch.domainSlice ≤ Omega := inf_le_left
    let u_dom := Wkp.restrictL hdom 2 u.val
    have hlo : Wkp.lowerOrder 1 u_dom = Wkp.restrictL hdom 1 (Wkp.lowerOrder 1 u.val) :=
      Wkp.lowerOrder_restrictL hdom 1 u.val
    have hv_dom : (Wkp.value 2 v : _ → ℝ) =ᵐ[volume.restrict ch.flatSlice]
        fun y ↦ Wkp.value 2 u_dom (ch.Ψ y) := by
      filter_upwards [hv_u, ae_comp_of_map_absolutelyContinuous hΨ_aem
        (Measure.absolutelyContinuous_of_le_smul hmapΨ) (Wkp.value_restrictL_ae hdom 2 u.val)]
        with y h1 h2
      rw [h1, h2]
    have hop_dom : strongNonDivergenceOp (homotopyA a t) (homotopyB b t) (homotopyC c t) u_dom
        =ᵐ[volume.restrict ch.domainSlice] (L_t u : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [Wkp.value_restrictL_ae hdom 2 u.val,
        hlo ▸ Wkp.iteratedGradient_restrictL_ae hdom 0 (Wkp.lowerOrder 1 u.val),
        Wkp.iteratedGradient_restrictL_ae hdom 1 u.val,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hdom)
          (homotopyOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ t u)]
        with x h1 h2 h3 h4
      rw [h4, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, h1, h2, h3]
    exact (strongNonDivergenceOp_c11_comp_ae hp hp_top ch _ _ _ u_dom v hv_dom).trans
      (ae_comp_of_map_absolutelyContinuous hΨ_aem
        (Measure.absolutelyContinuous_of_le_smul hmapΨ) hop_dom)
  have hF_flat_meas : AEStronglyMeasurable (fun y ↦ ∑ k : Fin n, ∑ l : Fin n,
      pushedMatrix ch (homotopyA a t) y k l *
        ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single k 1),
          EuclideanSpace.single l 1⟫_ℝ) (volume.restrict (ch.flatSlice : Set _)) := by
    have hpm_cont : ContinuousOn (pushedMatrix ch (homotopyA a t)) (ch.flatSlice : Set _) :=
      (pushedMatrix_continuousOn ch (homotopyA_continuousOn ha_cont t)).mono
        fun y hy ↦ ⟨subset_closure hy, hy.2⟩
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
        (((continuous_apply_apply k l).comp_continuousOn hpm_cont).aestronglyMeasurable
          ch.flatSlice.isOpen.measurableSet).mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single k 1)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 v))).inner
            aestronglyMeasurable_const)
  have hLt_comp_m : MemLp (fun y ↦ (L_t u : EuclideanSpace ℝ (Fin n) → ℝ) (ch.Ψ y)) p
      (volume.restrict (ch.flatSlice : Set _)) := by
    have h1 := (Lp.memLp (L_t u)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (inf_le_left : ch.domainSlice ≤ Omega))
        le_rfl)
    exact (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).2 <|
      (eLpNorm_comp_le_of_map_le_smul (g := (L_t u : _ → ℝ)) hΨ_aem hmapΨ p).trans_lt
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ch.c_pos).ne')) h1.eLpNorm_lt_top)
  have hF_flat_pt : ∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _),
      ‖∑ k : Fin n, ∑ l : Fin n, pushedMatrix ch (homotopyA a t) y k l *
          ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single k 1),
            EuclideanSpace.single l 1⟫_ℝ‖ ≤
        1 * ‖(L_t u : EuclideanSpace ℝ (Fin n) → ℝ) (ch.Ψ y)‖ +
          C_drift * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y‖ +
          max γ 0 * ‖Wkp.value 2 v y‖ := by
    filter_upwards [hdom_eq, haeΨ (homotopyB_norm_le hbβ ht), haeΨ (homotopyC_abs_le hcγ ht),
      ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hL hby hcy hyF
    rw [strongNonDivergenceOp_apply, Function.comp_apply] at hL
    have heq : ∑ k : Fin n, ∑ l : Fin n, pushedMatrix ch (homotopyA a t) y k l *
        ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single k 1),
          EuclideanSpace.single l 1⟫_ℝ =
        (L_t u : EuclideanSpace ℝ (Fin n) → ℝ) (ch.Ψ y) -
          ⟪pushedDrift ch (homotopyA a t) (homotopyB b t) y,
            Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ -
          homotopyC c t (ch.Ψ y) * Wkp.value 2 v y := by linarith
    have hdrift : ‖pushedDrift ch (homotopyA a t) (homotopyB b t) y‖ ≤ C_drift := by
      rw [pushedDrift_apply]
      have hΨyU : ch.Ψ y ∈ (ch.U : Set _) := ch.mapsTo_Ψ hyF.2
      have hΨyΩ : ch.Ψ y ∈ (Omega : Set _) := (ch.mapsTo_Ψ_slice hyF).1
      have ht1 : ‖fderiv ℝ ch.Φ (ch.Ψ y) (homotopyB b t (ch.Ψ y))‖ ≤ ch.L * max β 0 :=
        ((fderiv ℝ ch.Φ (ch.Ψ y)).le_opNorm _).trans
          (mul_le_mul (ch.norm_fderiv_Φ_le _ hΨyU) hby (norm_nonneg _) ch.L_pos.le)
      have hfd2 : ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ ≤ (ch.K : ℝ) :=
        norm_fderiv_le_of_lipschitzOnWith' ch.U.isOpen ch.lipschitz_fderiv_Φ hΨyU
      have ht2 : ‖∑ i : Fin n, ∑ j : Fin n, homotopyA a t (ch.Ψ y) i j •
          fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ≤ (n : ℝ) ^ 2 * max 1 Lam * (ch.K : ℝ) := by
        calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖homotopyA a t (ch.Ψ y) i j •
              fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, max 1 Lam * (ch.K : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                have h2 : ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)‖ ≤ (ch.K : ℝ) := by
                  calc _ ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)‖ *
                          ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                    _ ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ *
                          ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ *
                          ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := by
                        gcongr; exact ContinuousLinearMap.le_opNorm _ _
                    _ = ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ := by simp
                    _ ≤ (ch.K : ℝ) := hfd2
                exact mul_le_mul (homotopyA_abs_le ha_ell ht hΨyΩ i j) h2 (norm_nonneg _)
                  (le_trans zero_le_one (le_max_left 1 Lam))
          _ = (n : ℝ) ^ 2 * max 1 Lam * (ch.K : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    rw [heq, Real.norm_eq_abs]
    have h1 : |⟪pushedDrift ch (homotopyA a t) (homotopyB b t) y,
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ| ≤
        C_drift * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdrift (norm_nonneg _))
    have h2 : |homotopyC c t (ch.Ψ y) * Wkp.value 2 v y| ≤ max γ 0 * ‖Wkp.value 2 v y‖ := by
      rw [abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hcy (abs_nonneg _)
    have htri : |(L_t u : EuclideanSpace ℝ (Fin n) → ℝ) (ch.Ψ y) -
        ⟪pushedDrift ch (homotopyA a t) (homotopyB b t) y,
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ -
        homotopyC c t (ch.Ψ y) * Wkp.value 2 v y| ≤
        |(L_t u : EuclideanSpace ℝ (Fin n) → ℝ) (ch.Ψ y)| +
        |⟪pushedDrift ch (homotopyA a t) (homotopyB b t) y,
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ| +
        |homotopyC c t (ch.Ψ y) * Wkp.value 2 v y| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [Real.norm_eq_abs, one_mul]
    linarith
  obtain ⟨F_flat, hF_flat_ae, hF_flat_norm⟩ := exists_lp_of_ae_norm_le_three zero_le_one
    hC_drift0 (le_max_right γ 0) hF_flat_meas hLt_comp_m (Lp.memLp _) (Lp.memLp _) hF_flat_pt
  rw [lpNorm_lp_eq_norm, lpNorm_lp_eq_norm, one_mul] at hF_flat_norm
  have hLt_comp_le : lpNorm (fun y ↦ (L_t u : EuclideanSpace ℝ (Fin n) → ℝ) (ch.Ψ y)) p
      (volume.restrict (ch.flatSlice : Set _)) ≤ fac * ‖L_t u‖ := by
    have hdom_m := (Lp.memLp (L_t u)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (inf_le_left : ch.domainSlice ≤ Omega))
        le_rfl)
    have h1 := eLpNorm_comp_le_of_map_le_smul (g := (L_t u : _ → ℝ)) hΨ_aem hmapΨ p
    have hne : (ENNReal.ofReal ch.c)⁻¹ ^ (1 / p).toReal *
        eLpNorm (L_t u) p (volume.restrict (ch.domainSlice : Set _)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ch.c_pos).ne')) hdom_m.eLpNorm_ne_top
    rw [← toReal_eLpNorm]
    calc (eLpNorm ((L_t u : _ → ℝ) ∘ ch.Ψ) p (volume.restrict (ch.flatSlice : Set _))).toReal
        ≤ ((ENNReal.ofReal ch.c)⁻¹ ^ (1 / p).toReal *
            eLpNorm (L_t u) p (volume.restrict (ch.domainSlice : Set _))).toReal :=
          ENNReal.toReal_mono hne h1
      _ = fac * (eLpNorm (L_t u) p (volume.restrict (ch.domainSlice : Set _))).toReal := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
            ENNReal.toReal_ofReal ch.c_pos.le]
      _ ≤ fac * ‖L_t u‖ := mul_le_mul_of_nonneg_left (by
          rw [Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _
            (Measure.restrict_mono
              (SetLike.coe_subset_coe.mpr (inf_le_left : ch.domainSlice ≤ Omega)) le_rfl)))
          (Real.rpow_nonneg (inv_nonneg.2 ch.c_pos.le) _)
  exact ⟨F_flat, hF_flat_ae, by linarith⟩

private lemma boundary_operator_field_props {n : ℕ} (hn : 0 < n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_fr : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (ch : C11Chart hn Omega x₀)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {δ_cz r r₀ r₁ : ℝ} (hr₀ : r ≤ r₀) (hr₁ : r ≤ r₁)
    (hosc₀ : ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ closure (ch.flatSlice : Set _) ∩ ch.V → dist x (ch.Φ x₀) < r₀ →
        dist (matrixToCLM (pushedMatrix ch (fun _ ↦ 1) x))
          (matrixToCLM (pushedMatrix ch (fun _ ↦ 1) (ch.Φ x₀))) <
            δ_cz * (min 1 lam / ch.L ^ 2))
    (hosc₁ : ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ closure (ch.flatSlice : Set _) ∩ ch.V → dist x (ch.Φ x₀) < r₁ →
        dist (matrixToCLM (pushedMatrix ch a x))
          (matrixToCLM (pushedMatrix ch a (ch.Φ x₀))) <
            δ_cz * (min 1 lam / ch.L ^ 2))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_supp : tsupport ζ ⊆ ball (ch.Φ x₀) r) :
    let e := splitFirstEquiv hn
    let H_sp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
    let Omega_H : Opens H_sp :=
      ⟨e.symm ⁻¹' (ch.flatSlice : Set _), ch.flatSlice.isOpen.preimage e.symm.continuous⟩
    let conj : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → (H_sp →L[ℝ] H_sp) :=
      fun M ↦ (e : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L M ∘L (e.symm : H_sp →L[ℝ] _)
    let A_t : H_sp → H_sp →L[ℝ] H_sp := fun z ↦
      conj (matrixToCLM (pushedMatrix ch (homotopyA a t) (e.symm z)))
    let A_t₀ : H_sp →L[ℝ] H_sp := conj (matrixToCLM (pushedMatrix ch (homotopyA a t) (ch.Φ x₀)))
    (∀ ξ : H_sp, (min 1 lam / ch.L ^ 2) * ‖ξ‖ ^ 2 ≤ ⟪A_t₀ ξ, ξ⟫_ℝ) ∧
    AEStronglyMeasurable A_t (volume.restrict (Omega_H : Set H_sp)) ∧
    (∀ᵐ z ∂volume.restrict (Omega_H : Set H_sp),
      z ∈ tsupport (ζ ∘ e.symm) → ‖A_t z - A_t₀‖ ≤ δ_cz * (min 1 lam / ch.L ^ 2)) ∧
    (∀ᵐ z ∂volume.restrict (Omega_H : Set H_sp),
      z ∈ tsupport (ζ ∘ e.symm) → ‖A_t z‖ ≤ (n : ℝ) ^ 2 * (max 1 Lam * ch.L ^ 2)) := by
  intro e H_sp Omega_H conj A_t A_t₀
  let y₀ := ch.Φ x₀
  have hy₀V : y₀ ∈ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := ch.mapsTo_Φ ch.mem_U
  have hconj_norm : ∀ M, ‖conj M‖ = ‖M‖ := fun M ↦ by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
      change ‖e (M (e.symm z))‖ ≤ ‖M‖ * ‖z‖
      rw [e.norm_map]
      exact (M.le_opNorm (e.symm z)).trans_eq (by rw [e.symm.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := (conj M).le_opNorm (e y)
      change ‖e (M (e.symm (e y)))‖ ≤ _ * ‖e y‖ at h
      simpa [e.norm_map, e.symm_apply_apply] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ
    change (min 1 lam / ch.L ^ 2) * ‖ξ‖ ^ 2 ≤
      ⟪e (matrixToCLM (pushedMatrix ch (homotopyA a t) y₀) (e.symm ξ)), ξ⟫_ℝ
    have hinner : ⟪e (matrixToCLM (pushedMatrix ch (homotopyA a t) y₀) (e.symm ξ)), ξ⟫_ℝ =
        (pushedMatrix ch (homotopyA a t) y₀).toQuadraticForm' (e.symm ξ) := by
      rw [← e.symm.inner_map_map, e.symm_apply_apply, inner_matrixToCLM_self]
    rw [hinner, ← matrixBilinearForm_self, pushedMatrix_bilinear, matrixBilinearForm_self]
    have hΨy₀_cl : ch.Ψ y₀ ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
      dsimp only [y₀]
      rw [ch.psi_phi ch.mem_U]
      exact hx₀_fr.1
    have hcl := quadraticForm_ge_on_closure (homotopyA_continuousOn ha_cont t)
      (homotopyA_uniformlyEllipticOn ha_ell ht) hΨy₀_cl
      ((fderiv ℝ ch.Φ (ch.Ψ y₀)).adjoint (e.symm ξ))
    have hge := ch.norm_adjoint_fderiv_Φ_ge hy₀V (e.symm ξ)
    have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one ha_ell.pos
    have hdiv : ‖e.symm ξ‖ / ch.L ≤ ‖(fderiv ℝ ch.Φ (ch.Ψ y₀)).adjoint (e.symm ξ)‖ :=
      (div_le_iff₀ ch.L_pos).2 (by linarith [hge])
    calc (min 1 lam / ch.L ^ 2) * ‖ξ‖ ^ 2
        = min 1 lam * (‖e.symm ξ‖ / ch.L) ^ 2 := by
          rw [e.symm.norm_map]; field_simp [ch.L_pos.ne']
      _ ≤ min 1 lam * ‖(fderiv ℝ ch.Φ (ch.Ψ y₀)).adjoint (e.symm ξ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) ch.L_pos.le) hdiv 2) hmin_pos.le
      _ ≤ _ := hcl
  · have hconj_cont : Continuous conj := by
      let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (H_sp →L[ℝ] H_sp) :=
        { toFun := conj
          map_add' := fun M N ↦ by ext z; simp [conj]
          map_smul' := fun s M ↦ by ext z; simp [conj] }
      exact L.continuous_of_finiteDimensional
    have hpm_cont : ContinuousOn (pushedMatrix ch (homotopyA a t)) (ch.flatSlice : Set _) :=
      (pushedMatrix_continuousOn ch (homotopyA_continuousOn ha_cont t)).mono
        fun y hy ↦ ⟨subset_closure hy, hy.2⟩
    exact (hconj_cont.comp_continuousOn (continuous_matrixToCLM.comp_continuousOn
      (hpm_cont.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _)))).aestronglyMeasurable
      Omega_H.isOpen.measurableSet
  · filter_upwards [ae_restrict_mem Omega_H.isOpen.measurableSet] with z hzΩ hzζ
    have hyF : e.symm z ∈ (ch.flatSlice : Set _) := hzΩ
    have hycl : e.symm z ∈ closure (ch.flatSlice : Set _) ∩ ch.V := ⟨subset_closure hyF, hyF.2⟩
    have hyB : e.symm z ∈ ball y₀ r := by
      have hsub : tsupport (ζ ∘ e.symm) ⊆ e.symm ⁻¹' tsupport ζ :=
        closure_minimal (fun w hw ↦ subset_tsupport ζ hw)
          ((isClosed_tsupport ζ).preimage e.symm.continuous)
      exact hζ_supp (hsub hzζ)
    have hsub_eq : A_t z - A_t₀ =
        (1 - t) • conj (matrixToCLM (pushedMatrix ch (fun _ ↦ 1) (e.symm z)) -
            matrixToCLM (pushedMatrix ch (fun _ ↦ 1) y₀)) +
        t • conj (matrixToCLM (pushedMatrix ch a (e.symm z)) -
            matrixToCLM (pushedMatrix ch a y₀)) := by
      have hconj_add : ∀ M N, conj (M + N) = conj M + conj N := fun M N ↦ by
        ext w; simp [conj]
      have hconj_sub : ∀ M N, conj (M - N) = conj M - conj N := fun M N ↦ by
        ext w; simp [conj]
      have hconj_smul : ∀ (s : ℝ) M, conj (s • M) = s • conj M := fun s M ↦ by
        ext w; simp [conj]
      have hadd_m : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
          matrixToCLM (M + N) = matrixToCLM M + matrixToCLM N := fun M N ↦ by
        ext v i; simp [matrixToCLM_apply, add_mul, Finset.sum_add_distrib]
      have hsmul_m : ∀ (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
          matrixToCLM (s • M) = s • matrixToCLM M := fun s M ↦ by
        ext v i; simp [matrixToCLM_apply, mul_assoc, Finset.mul_sum]
      change conj (matrixToCLM (pushedMatrix ch (homotopyA a t) (e.symm z))) -
          conj (matrixToCLM (pushedMatrix ch (homotopyA a t) y₀)) = _
      rw [pushedMatrix_homotopyA, pushedMatrix_homotopyA, hadd_m, hadd_m, hsmul_m, hsmul_m,
        hsmul_m, hsmul_m, hconj_add, hconj_add, hconj_smul, hconj_smul, hconj_smul, hconj_smul,
        hconj_sub, hconj_sub]
      module
    rw [hsub_eq]
    have h0 : ‖matrixToCLM (pushedMatrix ch (fun _ ↦ 1) (e.symm z)) -
        matrixToCLM (pushedMatrix ch (fun _ ↦ 1) y₀)‖ ≤ δ_cz * (min 1 lam / ch.L ^ 2) := by
      rw [← dist_eq_norm]
      exact (hosc₀ hycl (lt_of_lt_of_le (mem_ball.1 hyB) hr₀)).le
    have h1 : ‖matrixToCLM (pushedMatrix ch a (e.symm z)) -
        matrixToCLM (pushedMatrix ch a y₀)‖ ≤ δ_cz * (min 1 lam / ch.L ^ 2) := by
      rw [← dist_eq_norm]
      exact (hosc₁ hycl (lt_of_lt_of_le (mem_ball.1 hyB) hr₁)).le
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    calc ‖(1 - t) • conj (matrixToCLM (pushedMatrix ch (fun _ ↦ 1) (e.symm z)) -
              matrixToCLM (pushedMatrix ch (fun _ ↦ 1) y₀)) +
          t • conj (matrixToCLM (pushedMatrix ch a (e.symm z)) -
              matrixToCLM (pushedMatrix ch a y₀))‖
        ≤ (1 - t) * ‖matrixToCLM (pushedMatrix ch (fun _ ↦ 1) (e.symm z)) -
              matrixToCLM (pushedMatrix ch (fun _ ↦ 1) y₀)‖ +
          t * ‖matrixToCLM (pushedMatrix ch a (e.symm z)) -
              matrixToCLM (pushedMatrix ch a y₀)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg h1t, hconj_norm]
          · rw [norm_smul, Real.norm_of_nonneg ht.1, hconj_norm]
      _ ≤ (1 - t) * (δ_cz * (min 1 lam / ch.L ^ 2)) + t * (δ_cz * (min 1 lam / ch.L ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left h0 h1t) (mul_le_mul_of_nonneg_left h1 ht.1)
      _ = δ_cz * (min 1 lam / ch.L ^ 2) := by ring
  · filter_upwards [ae_restrict_mem Omega_H.isOpen.measurableSet] with z hzΩ _
    rw [hconj_norm]
    have hell_p := pushedMatrix_uniformlyEllipticOn ch (homotopyA_uniformlyEllipticOn ha_ell ht)
    exact opNorm_matrixToCLM_le hell_p.upper_nonneg (hell_p.abs_apply_le hzΩ)

private lemma boundary_flat_hessian_cutoff_le {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (ch : C11Chart hn Omega x₀)
    {r : ℝ} (hBV : ball (ch.Φ x₀) (r / 2) ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    (hζ_one : closedBall (ch.Φ x₀) (r / 2) ⊆ interior (ζ ⁻¹' {1}))
    (hζ_abs : ∀ y, |ζ y| ≤ 1)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p 2) :
    let e := splitFirstEquiv hn
    let H_sp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
    let Omega_H : Opens H_sp :=
      ⟨e.symm ⁻¹' (ch.flatSlice : Set _), ch.flatSlice.isOpen.preimage e.symm.continuous⟩
    let vH := wkp2CompLinearIsometry e.symm (rfl : (Omega_H : Set H_sp) = e.symm ⁻¹' _) v
    lpNorm (Wkp.iteratedGradient 1 v) p
        (volume.restrict ((upperHalfSpace hn : Set _) ∩ ball (ch.Φ x₀) (r / 2))) ≤
      lpNorm (fun z ↦ (ζ ∘ e.symm) z • Wkp.iteratedGradient 1 vH z) p
        (volume.restrict (Omega_H : Set H_sp)) := by
  intro e H_sp Omega_H vH
  let T : Set (EuclideanSpace ℝ (Fin n)) := (upperHalfSpace hn : Set _) ∩ ball (ch.Φ x₀) (r / 2)
  have hT_sub : T ⊆ (ch.flatSlice : Set _) := fun y hy ↦ ⟨hy.1, hBV hy.2⟩
  have hT_open : IsOpen T := (upperHalfSpace hn).isOpen.inter isOpen_ball
  let T_H : Set H_sp := e.symm ⁻¹' T
  have hTH_sub : T_H ⊆ (Omega_H : Set H_sp) := preimage_mono hT_sub
  have hmpT : MeasurePreserving e.symm (volume.restrict T_H) (volume.restrict T) :=
    e.symm.measurePreserving.restrict_preimage hT_open.measurableSet
  have hconj_norm : ∀ M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L M ∘L (e.symm : H_sp →L[ℝ] _)‖ = ‖M‖ :=
    fun M ↦ by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
        change ‖e (M (e.symm z))‖ ≤ ‖M‖ * ‖z‖
        rw [e.norm_map]
        exact (M.le_opNorm (e.symm z)).trans_eq (by rw [e.symm.norm_map])
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
        have h := ((e : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L M ∘L
          (e.symm : H_sp →L[ℝ] _)).le_opNorm (e y)
        change ‖e (M (e.symm (e y)))‖ ≤ _ * ‖e y‖ at h
        simpa [e.norm_map, e.symm_apply_apply] using h
  have hnorm_ae : ∀ᵐ z ∂volume.restrict T_H,
      ‖Wkp.iteratedGradient 1 v (e.symm z)‖ =
        ‖(ζ ∘ e.symm) z • Wkp.iteratedGradient 1 vH z‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hTH_sub
        (wkp2CompLinearIsometry_hessian_ae e.symm
          (rfl : (Omega_H : Set H_sp) = e.symm ⁻¹' _) v),
      ae_restrict_mem (hT_open.preimage e.symm.continuous).measurableSet] with z hH hzT
    have hζ1 : (ζ ∘ e.symm) z = 1 := interior_subset (hζ_one (ball_subset_closedBall hzT.2))
    rw [hζ1, one_smul, hH]
    exact (hconj_norm _).symm
  have hζvH_m : MemLp (fun z ↦ (ζ ∘ e.symm) z • Wkp.iteratedGradient 1 vH z) p
      (volume.restrict (Omega_H : Set H_sp)) :=
    (Lp.memLp (Wkp.iteratedGradient 1 vH)).norm.of_le
      ((hζ_cd.continuous.comp e.symm.continuous).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζ_abs (e.symm z)))
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have heq : eLpNorm (Wkp.iteratedGradient 1 v) p (volume.restrict T) =
      eLpNorm (fun z ↦ (ζ ∘ e.symm) z • Wkp.iteratedGradient 1 vH z) p (volume.restrict T_H) := by
    rw [← eLpNorm_norm _ ((Lp.aestronglyMeasurable _).mono_measure
        (Measure.restrict_mono hT_sub le_rfl)),
      ← eLpNorm_comp_measurePreserving ((Lp.aestronglyMeasurable _).mono_measure
        (Measure.restrict_mono hT_sub le_rfl)).norm hmpT,
      show ((fun y ↦ ‖Wkp.iteratedGradient 1 v y‖) ∘ e.symm) =
        fun z ↦ ‖Wkp.iteratedGradient 1 v (e.symm z)‖ from rfl,
      eLpNorm_congr_ae hnorm_ae,
      eLpNorm_norm _ (hζvH_m.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hTH_sub le_rfl))]
  rw [heq]
  exact ENNReal.toReal_mono hζvH_m.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hTH_sub le_rfl))

private lemma boundary_zero_trace_H {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p 2)
    (hv_u : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_suppV : tsupport ζ ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n)))) :
    let e := splitFirstEquiv hn
    let H_sp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
    let Omega_H : Opens H_sp :=
      ⟨e.symm ⁻¹' (ch.flatSlice : Set _), ch.flatSlice.isOpen.preimage e.symm.continuous⟩
    let vH := wkp2CompLinearIsometry e.symm (rfl : (Omega_H : Set H_sp) = e.symm ⁻¹' _) v
    ∃ w : W1p0 volume Omega_H p,
      (W1p.value (w : W1p volume Omega_H p) : H_sp → ℝ) =ᵐ[volume.restrict (Omega_H : Set H_sp)]
        fun z ↦ (ζ ∘ e.symm) z * Wkp.value 2 vH z := by
  intro e H_sp Omega_H vH
  have hF_eq : (Omega_H : Set H_sp) = e.symm ⁻¹' (ch.flatSlice : Set _) := rfl
  have hmp : MeasurePreserving e.symm (volume.restrict (Omega_H : Set H_sp))
      (volume.restrict (ch.flatSlice : Set _)) :=
    e.symm.measurePreserving.restrict_preimage ch.flatSlice.isOpen.measurableSet
  have hv_fo : (W1p.value (Wkp.firstOrder 1 v) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict ch.flatSlice] fun y ↦ W1p.value (Wkp.firstOrder 1 u) (ch.Ψ y) := by
    rw [Wkp.value_firstOrder 1 v, Wkp.value_firstOrder 1 u]
    exact hv_u
  obtain ⟨w_flat, hw_flat⟩ := exists_flat_w1p0_mul_of_mem_w1p0 ch hp_top (Wkp.firstOrder 1 u)
    hu0 (Wkp.firstOrder 1 v) hv_fo hζ_cd hζ_cpt hζ_suppV
  let wH := W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hF_eq
    (w_flat : W1p volume ch.flatSlice p)
  have hwH0 : wH ∈ w1p0Submodule volume Omega_H p :=
    (W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff e.symm.toAffineIsometryEquiv hF_eq).2
      w_flat.property
  refine ⟨⟨wH, hwH0⟩, ?_⟩
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hF_eq
      (w_flat : W1p volume ch.flatSlice p),
    hmp.quasiMeasurePreserving.ae hw_flat,
    wkp2CompLinearIsometry_value_ae e.symm hF_eq v] with z h1 h2 h3
  rw [h1, show e.symm.toAffineIsometryEquiv z = e.symm z from rfl, h2, Wkp.value_firstOrder, h3]
  rfl

private lemma exists_local_apriori_boundary {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_fr : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ), IsOpen S ∧ x₀ ∈ S ∧ 0 ≤ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
          lpNorm (Wkp.iteratedGradient 1 u.val) p (volume.restrict ((Omega : Set _) ∩ S)) ≤
            K * (‖homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u‖ +
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) := by
  obtain ⟨ch⟩ := exists_c11Chart hn hΩ hx₀_fr
  let y₀ := ch.Φ x₀
  have hy₀V : y₀ ∈ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := ch.mapsTo_Φ ch.mem_U
  have hy₀_cl : y₀ ∈ closure (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) ∩ ch.V := by
    refine ⟨?_, hy₀V⟩
    have hx₀_dom : x₀ ∈ closure (ch.domainSlice : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.1 ch.U.isOpen x₀ ch.mem_U
      obtain ⟨z, hzΩ, hzd⟩ := Metric.mem_closure_iff.1 hx₀_fr.1 (min ε δ) (lt_min hε hδ)
      exact ⟨z, ⟨hzΩ, hballU (by
        rw [mem_ball, dist_comm]
        exact lt_of_lt_of_le hzd (min_le_right _ _))⟩,
        lt_of_lt_of_le hzd (min_le_left _ _)⟩
    have hΦ_at : ContinuousAt ch.Φ x₀ := ch.contDiffOn_Φ.continuousOn.continuousAt
      (ch.U.isOpen.mem_nhds ch.mem_U)
    exact closure_mono ch.mapsTo_Φ_slice.image_subset (mem_closure_image hΦ_at hx₀_dom)
  let e := splitFirstEquiv hn
  let H_sp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let Omega_H : Opens H_sp :=
    ⟨e.symm ⁻¹' (ch.flatSlice : Set _), ch.flatSlice.isOpen.preimage e.symm.continuous⟩
  let U_H : Opens H_sp :=
    ⟨e.symm ⁻¹' (ch.V : Set _), ch.V.isOpen.preimage e.symm.continuous⟩
  have hΩU_H : (Omega_H : Set H_sp) ∩ U_H =
      ((normalHalfSpace 0 : Opens H_sp) : Set H_sp) ∩ U_H := by
    ext z
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      refine ⟨?_, h3⟩
      rw [preimage_normalHalfSpace_splitFirstEquiv hn] at h1
      simpa only [mem_preimage, e, LinearIsometryEquiv.apply_symm_apply] using h1
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, h2⟩
      have h1' : e.symm z ∈ e ⁻¹' ((normalHalfSpace 0 : Opens H_sp) : Set H_sp) := by
        simpa only [mem_preimage, e, LinearIsometryEquiv.apply_symm_apply] using h1
      rw [preimage_normalHalfSpace_splitFirstEquiv hn]
      exact h1'
  obtain ⟨C_cz, δ_cz, hδ_cz, hCZ⟩ :=
    exists_lpNorm_smul_iteratedGradient_le_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace
      (E := EuclideanSpace ℝ (Fin (n - 1))) (p := p) hp hp_top
  let lam' : ℝ := min 1 lam / ch.L ^ 2
  let Lam' : ℝ := (n : ℝ) ^ 2 * (max 1 Lam * ch.L ^ 2)
  have hlam' : 0 < lam' := div_pos (lt_min zero_lt_one ha_ell.pos) (sq_pos_of_pos ch.L_pos)
  have hLam' : 0 ≤ Lam' := by
    have : 0 ≤ max 1 Lam := le_trans zero_le_one (le_max_left 1 Lam)
    positivity
  have hcont0 : ContinuousOn (fun y ↦ matrixToCLM (pushedMatrix ch (fun _ ↦ 1) y))
      (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    continuous_matrixToCLM.comp_continuousOn (pushedMatrix_continuousOn ch continuousOn_const)
  have hcont1 : ContinuousOn (fun y ↦ matrixToCLM (pushedMatrix ch a y))
      (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    continuous_matrixToCLM.comp_continuousOn (pushedMatrix_continuousOn ch ha_cont)
  obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.1 ch.V.isOpen y₀ hy₀V
  obtain ⟨r₀, hr₀, hosc₀⟩ := Metric.continuousWithinAt_iff.1 (hcont0 y₀ hy₀_cl)
    (δ_cz * lam') (mul_pos hδ_cz hlam')
  obtain ⟨r₁, hr₁, hosc₁⟩ := Metric.continuousWithinAt_iff.1 (hcont1 y₀ hy₀_cl)
    (δ_cz * lam') (mul_pos hδ_cz hlam')
  let r : ℝ := min rV (min r₀ r₁)
  have hr : 0 < r := lt_min hrV (lt_min hr₀ hr₁)
  have hball_sub_V : ball y₀ r ⊆ (ch.V : Set _) :=
    (ball_subset_ball (min_le_left _ _)).trans hballV
  obtain ⟨ζ, hζ_cd, hζ_range, hζ_one, hζ_cpt, hζ_supp⟩ :=
    (isCompact_closedBall y₀ (r / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hr))
  let ζ_H : H_sp → ℝ := ζ ∘ e.symm
  have hζH_cd : ContDiff ℝ ∞ ζ_H := hζ_cd.comp e.symm.contDiff
  have hζH_range : range ζ_H ⊆ Icc 0 1 := fun y ⟨z, hz⟩ ↦ hζ_range ⟨e.symm z, hz⟩
  have hζH_cpt : HasCompactSupport ζ_H := hζ_cpt.comp_homeomorph e.symm.toHomeomorph
  have hζH_supp : tsupport ζ_H ⊆ (U_H : Set H_sp) := by
    have hsub : tsupport ζ_H ⊆ e.symm ⁻¹' tsupport ζ := by
      refine closure_minimal ?_ ((isClosed_tsupport ζ).preimage e.symm.continuous)
      intro z hz
      exact subset_tsupport ζ hz
    exact hsub.trans (preimage_mono (hζ_supp.trans hball_sub_V))
  obtain ⟨M₁, M₂, hM₁0, hM₂0, hζH_abs, hζH_g, hζH_h⟩ :=
    exists_cutoff_second_deriv_bounds hζH_cd hζH_range hζH_cpt
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball y₀ (r / 2), isOpen_ball⟩
  have hBV : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (ch.V : Set _) :=
    (ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))).trans hball_sub_V
  let S : Set (EuclideanSpace ℝ (Fin n)) := ch.U ∩ ch.Φ ⁻¹' B
  have hS_open : IsOpen S :=
    ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen B.isOpen
  have hx₀S : x₀ ∈ S := ⟨ch.mem_U, show ch.Φ x₀ ∈ ball y₀ (r / 2) from mem_ball_self (half_pos hr)⟩
  let fac : ℝ := ch.c⁻¹ ^ (1 / p).toReal
  have hfac0 : 0 ≤ fac := Real.rpow_nonneg (inv_nonneg.2 ch.c_pos.le) _
  have hKch0 : 0 ≤ (ch.K : ℝ) := ch.K.coe_nonneg
  let C_drift : ℝ := ch.L * max β 0 + (n : ℝ) ^ 2 * max 1 Lam * (ch.K : ℝ)
  have hC_drift0 : 0 ≤ C_drift := by
    have : 0 < ch.L := ch.L_pos
    have : 0 ≤ max 1 Lam := le_trans zero_le_one (le_max_left 1 Lam)
    have : 0 ≤ max β 0 := le_max_right β 0
    positivity
  let C_op : ℝ := (C_cz : ℝ) / lam'
  let C_lo : ℝ := (C_cz : ℝ) / lam' * (n : ℝ) * Lam' + 1
  have hC_op0 : 0 ≤ C_op := by positivity
  have hC_lo0 : 0 ≤ C_lo := by positivity
  let C_rev : ℝ := (n : ℝ) ^ 2 * fac
  let A_f : ℝ := C_rev * ch.L ^ 2 * (C_op * fac)
  let A_g : ℝ := C_rev * (ch.L ^ 2 * (C_op * C_drift + C_lo * (2 * M₁)) + (ch.K : ℝ)) *
    (ch.L * fac)
  let A_v : ℝ := C_rev * ch.L ^ 2 * (C_op * max γ 0 + C_lo * M₂) * fac
  let K : ℝ := max A_f (max A_g A_v)
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨S, K, hS_open, hx₀S, hK_nn, fun t ht u ↦ ?_⟩
  let L_t := homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ t
  obtain ⟨v, hv_u, hv_val_n, hv_grad_n, -, hrev⟩ :=
    c11Chart_pullback_wkp2_bounds ch hp hp_top u.val
  have hF_eq : (Omega_H : Set H_sp) = e.symm ⁻¹' (ch.flatSlice : Set _) := rfl
  let vH := wkp2CompLinearIsometry e.symm hF_eq v
  have hmp : MeasurePreserving e.symm (volume.restrict (Omega_H : Set H_sp))
      (volume.restrict (ch.flatSlice : Set _)) :=
    e.symm.measurePreserving.restrict_preimage ch.flatSlice.isOpen.measurableSet
  -- Obtain operator field properties on `Omega_H` via `boundary_operator_field_props`.
  let conj : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → (H_sp →L[ℝ] H_sp) :=
    fun M ↦ (e : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L M ∘L (e.symm : H_sp →L[ℝ] _)
  let A_t : H_sp → H_sp →L[ℝ] H_sp := fun z ↦
    conj (matrixToCLM (pushedMatrix ch (homotopyA a t) (e.symm z)))
  let A_t₀ : H_sp →L[ℝ] H_sp := conj (matrixToCLM (pushedMatrix ch (homotopyA a t) y₀))
  obtain ⟨hA_ell, hA_meas, hA_osc, hA_bdd⟩ := boundary_operator_field_props hn hx₀_fr ch
    ha_cont ha_ell ht ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hosc₀ hosc₁ hζ_supp
  -- Build the RHS `F_H : Lp ℝ p (volume.restrict Omega_H)` for `tr (A_t ∘ D²vH)`.
  obtain ⟨F_flat, hF_flat_ae, hF_est⟩ := exists_boundary_flat_rhs hp hp_top ch
    ha_cont ha_ell hb hbβ hc hcγ ht u v hv_u
  let F_H : Lp ℝ p (volume.restrict (Omega_H : Set H_sp)) :=
    Lp.compMeasurePreserving e.symm hmp F_flat
  have hFH_norm : ‖F_H‖ = ‖F_flat‖ := Lp.norm_compMeasurePreserving F_flat hmp
  have htrace_H : ∀ᵐ z ∂volume.restrict (Omega_H : Set H_sp),
      traceCLM ℝ H_sp (A_t z ∘L Wkp.iteratedGradient 1 vH z) = F_H z := by
    filter_upwards [wkp2CompLinearIsometry_hessian_ae e.symm hF_eq v,
      hmp.quasiMeasurePreserving.ae hF_flat_ae,
      Lp.coeFn_compMeasurePreserving F_flat hmp] with z hH hF hcomp
    rw [hH, hcomp, Function.comp_apply, hF]
    have htr := traceCLM_conjEnd_ae e.symm
      (matrixToCLM (pushedMatrix ch (homotopyA a t) (e.symm z)))
      (Wkp.iteratedGradient 1 v (e.symm z))
    exact htr.trans (traceCLM_matrixToCLM_comp _ _)
  -- Zero-trace cutoff condition on `Omega_H`.
  have hzero_H : ∃ w : W1p0 volume Omega_H p,
      (W1p.value (w : W1p volume Omega_H p) : H_sp → ℝ) =ᵐ[volume.restrict (Omega_H : Set H_sp)]
        fun z ↦ ζ_H z * Wkp.value 2 vH z :=
    boundary_zero_trace_H hn hp_top ch u.val (mem_zeroTraceW2pSubmodule.1 u.property) v hv_u
      hζ_cd hζ_cpt (hζ_supp.trans hball_sub_V)
  -- Apply the half-space Calderón–Zygmund estimate on `Omega_H`.
  have hcz_H := hCZ 0 hlam' hA_ell hΩU_H hζH_cd hζH_cpt hζH_supp hζH_g hζH_h
    hA_meas le_rfl hA_osc hLam' hA_bdd vH F_H hzero_H htrace_H
  have hfin : Module.finrank ℝ H_sp = n := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  rw [hfin, wkp2CompLinearIsometry_norm_gradient, wkp2CompLinearIsometry_norm_value] at hcz_H
  have hζFH : lpNorm (fun z ↦ ζ_H z * F_H z) p (volume.restrict (Omega_H : Set H_sp)) ≤
      ‖F_flat‖ := by
    rw [← hFH_norm, ← toReal_eLpNorm, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top F_H)
      (eLpNorm_mono_ae
        (hζH_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F_H))
        (Eventually.of_forall fun z ↦ ?_))
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζH_abs z)
  have hD2v_HB : lpNorm (Wkp.iteratedGradient 1 v) p
      (volume.restrict ((upperHalfSpace hn : Set _) ∩ B)) ≤
      lpNorm (fun z ↦ ζ_H z • Wkp.iteratedGradient 1 vH z) p
        (volume.restrict (Omega_H : Set H_sp)) :=
    boundary_flat_hessian_cutoff_le hn ch hBV hζ_cd hζ_one
      (fun y ↦ by simpa only [ζ_H, Function.comp_apply, e.symm_apply_apply] using hζH_abs (e y)) v
  -- Combine reverse `C^{1,1}` Hessian bound with forward bounds on `v`.
  have hrev_h := (hrev B hBV).2
  have hT_sub_flat : ((upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ∩ B) ⊆
      (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) := fun y hy ↦ ⟨hy.1, hBV hy.2⟩
  have hgv_T : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)) p
      (volume.restrict ((upperHalfSpace hn : Set _) ∩ B)) ≤
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ :=
    lpNorm_le_norm_of_ae_eq_of_le (Measure.restrict_mono hT_sub_flat le_rfl)
      Filter.EventuallyEq.rfl
  have hD2v_est : lpNorm (Wkp.iteratedGradient 1 v) p
      (volume.restrict ((upperHalfSpace hn : Set _) ∩ B)) ≤
      C_op * fac * ‖L_t u‖ +
      (C_op * C_drift + C_lo * (2 * M₁)) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ +
      (C_op * max γ 0 + C_lo * M₂) * ‖Wkp.value 2 v‖ := by
    have h1 : C_op * lpNorm (fun z ↦ ζ_H z * F_H z) p (volume.restrict (Omega_H : Set H_sp)) ≤
        C_op * (fac * ‖L_t u‖ +
          C_drift * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ + max γ 0 * ‖Wkp.value 2 v‖) :=
      mul_le_mul_of_nonneg_left (hζFH.trans hF_est) hC_op0
    dsimp only [C_op, C_lo] at *
    linarith
  have hC_rev0 : 0 ≤ C_rev := by positivity
  have hstep1 : lpNorm (Wkp.iteratedGradient 1 u.val) p (volume.restrict ((Omega : Set _) ∩ S)) ≤
      C_rev * (ch.L ^ 2 * (C_op * fac * ‖L_t u‖ +
          (C_op * C_drift + C_lo * (2 * M₁)) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ +
          (C_op * max γ 0 + C_lo * M₂) * ‖Wkp.value 2 v‖) +
        (ch.K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖) := by
    refine hrev_h.trans ?_
    dsimp only [C_rev, fac]
    gcongr
  have hstep2 : lpNorm (Wkp.iteratedGradient 1 u.val) p (volume.restrict ((Omega : Set _) ∩ S)) ≤
      A_f * ‖L_t u‖ + A_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
        A_v * ‖Wkp.value 2 u.val‖ := by
    have hg_coef : 0 ≤ C_rev * (ch.L ^ 2 * (C_op * C_drift + C_lo * (2 * M₁)) + (ch.K : ℝ)) := by
      positivity
    have hv_coef : 0 ≤ C_rev * ch.L ^ 2 * (C_op * max γ 0 + C_lo * M₂) := by
      have : 0 ≤ max γ 0 := le_max_right γ 0
      positivity
    have hm_g := mul_le_mul_of_nonneg_left hv_grad_n hg_coef
    have hm_v := mul_le_mul_of_nonneg_left hv_val_n hv_coef
    dsimp only [A_f, A_g, A_v, fac] at *
    linarith
  have hKf : A_f ≤ K := le_max_left _ _
  have hKg : A_g ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKv : A_v ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have h1 := mul_le_mul_of_nonneg_right hKf (norm_nonneg (L_t u))
  have h2 := mul_le_mul_of_nonneg_right hKg
    (norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)))
  have h3 := mul_le_mul_of_nonneg_right hKv (norm_nonneg (Wkp.value 2 u.val))
  linarith

/-- **Uniform global `W^{2,p}` a priori estimate along the homotopy from `Δ` to `L`.**
There is a constant `C > 0` independent of `t ∈ [0, 1]` and `u ∈ ZeroTraceW2p volume Omega p`
such that `‖u‖ ≤ C * (‖L_t u‖ + ‖Wkp.value 2 u.1‖)`. -/
theorem exists_uniform_apriori_w2p_homotopy {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
        ‖u‖ ≤ C * (‖homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u‖ + ‖Wkp.value 2 u.val‖) := by
  have hloc : ∀ x₀ ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ), IsOpen S ∧ x₀ ∈ S ∧ 0 ≤ K ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
            lpNorm (Wkp.iteratedGradient 1 u.val) p (volume.restrict ((Omega : Set _) ∩ S)) ≤
              K * (‖homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u‖ +
                ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) := by
    intro x₀ hx₀_cl
    by_cases hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · exact exists_local_apriori_interior hn hp hp_top ha_cont ha_ell hb hbβ hc hcγ hx₀
    · have hx₀_fr : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [frontier, Omega.isOpen.interior_eq]
        exact ⟨hx₀_cl, hx₀⟩
      exact exists_local_apriori_boundary hn hp hp_top hΩ ha_cont ha_ell hb hbβ hc hcγ hx₀_fr
  choose S K hS_open hx₀S hK_nn hK_est using hloc
  have hcomp : IsCompact (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isBounded.isCompact_closure
  obtain ⟨d, hd_cov⟩ := hcomp.elim_finite_subcover
    (fun x : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ↦ S x.val x.property)
    (fun x ↦ hS_open x.val x.property)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hx₀S x hx⟩)
  let K_tot : ℝ := 1 + ∑ x ∈ d, K x.val x.property
  have hK_tot_pos : 0 < K_tot := by
    have hnn : 0 ≤ ∑ x ∈ d, K x.val x.property := Finset.sum_nonneg fun x _ ↦ hK_nn x.val x.property
    linarith
  obtain ⟨C_g1, hC_g1, hinterp1⟩ :=
    exists_grad_interp_zeroTrace hn hp hp_top hΩ (1 / (2 * K_tot)) (by positivity)
  obtain ⟨C_g2, hC_g2, hinterp2⟩ :=
    exists_grad_interp_zeroTrace hn hp hp_top hΩ 1 zero_lt_one
  let C_H : ℝ := 2 * K_tot * (1 + C_g1)
  let C : ℝ := 2 * C_H + C_g2 + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun t ht u ↦ ?_⟩
  let L_t := homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ t
  have hcov : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ x ∈ d, S x.val x.property :=
    subset_closure.trans hd_cov
  have hsum_lp : ‖Wkp.iteratedGradient 1 u.val‖ ≤
      ∑ x ∈ d, lpNorm (Wkp.iteratedGradient 1 u.val) p
        (volume.restrict ((Omega : Set _) ∩ S x.val x.property)) := by
    rw [Lp.norm_def, toReal_eLpNorm]
    exact lpNorm_le_sum_restrict_of_subset_biUnion d Omega.isOpen.measurableSet
      (fun x _ ↦ (hS_open x.val x.property).measurableSet) hcov (Lp.memLp
          (Wkp.iteratedGradient 1 u.val))
  have hsum_K : ∑ x ∈ d, K x.val x.property ≤ K_tot := by
    dsimp only [K_tot]
    linarith
  have hH_raw : ‖Wkp.iteratedGradient 1 u.val‖ ≤
      K_tot * (‖L_t u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
          ‖Wkp.value 2 u.val‖) := by
    calc ‖Wkp.iteratedGradient 1 u.val‖
        ≤ ∑ x ∈ d, K x.val x.property *
            (‖L_t u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) :=
          hsum_lp.trans (Finset.sum_le_sum fun x _ ↦ hK_est x.val x.property t ht u)
      _ = (∑ x ∈ d, K x.val x.property) *
            (‖L_t u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
                ‖Wkp.value 2 u.val‖) := by
          rw [← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum_K (by positivity)
  have hgi1 := hinterp1 u
  have hgi2 := hinterp2 u
  have hK_grad : K_tot * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ ≤
      (1 / 2) * ‖Wkp.iteratedGradient 1 u.val‖ + (K_tot * C_g1) * ‖Wkp.value 2 u.val‖ := by
    have hm := mul_le_mul_of_nonneg_left hgi1 hK_tot_pos.le
    have heq : K_tot * (1 / (2 * K_tot) * ‖Wkp.iteratedGradient 1 u.val‖) =
        (1 / 2) * ‖Wkp.iteratedGradient 1 u.val‖ := by field_simp [hK_tot_pos.ne']
    have hexp : K_tot * (1 / (2 * K_tot) * ‖Wkp.iteratedGradient 1 u.val‖ +
        C_g1 * ‖Wkp.value 2 u.val‖) =
        K_tot * (1 / (2 * K_tot) * ‖Wkp.iteratedGradient 1 u.val‖) +
          (K_tot * C_g1) * ‖Wkp.value 2 u.val‖ := by ring
    linarith
  have hH_est : ‖Wkp.iteratedGradient 1 u.val‖ ≤ C_H * (‖L_t u‖ + ‖Wkp.value 2 u.val‖) := by
    have hnnL := norm_nonneg (L_t u)
    have hnnV := norm_nonneg (Wkp.value 2 u.val)
    have hhalf : (1 / 2) * ‖Wkp.iteratedGradient 1 u.val‖ ≤
        K_tot * ‖L_t u‖ + K_tot * (1 + C_g1) * ‖Wkp.value 2 u.val‖ := by
      have hexp : K_tot * (‖L_t u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
          ‖Wkp.value 2 u.val‖) =
          K_tot * ‖L_t u‖ + K_tot * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
            K_tot * ‖Wkp.value 2 u.val‖ := by ring
      linarith
    have h2 : ‖Wkp.iteratedGradient 1 u.val‖ ≤
        2 * K_tot * ‖L_t u‖ + 2 * K_tot * (1 + C_g1) * ‖Wkp.value 2 u.val‖ := by linarith
    have hLle : 2 * K_tot * ‖L_t u‖ ≤ 2 * K_tot * (1 + C_g1) * ‖L_t u‖ := by
      have h1le : (1 : ℝ) ≤ 1 + C_g1 := by linarith
      have : 2 * K_tot ≤ 2 * K_tot * (1 + C_g1) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hnnL
    have hexpC : C_H * (‖L_t u‖ + ‖Wkp.value 2 u.val‖) =
        2 * K_tot * (1 + C_g1) * ‖L_t u‖ + 2 * K_tot * (1 + C_g1) * ‖Wkp.value 2 u.val‖ := by
      dsimp only [C_H]; ring
    linarith
  have hnorm_u : ‖u‖ = ‖u.val‖ := rfl
  have hsum_u := norm_wkp2_le_sum u.val
  have hnnL := norm_nonneg (L_t u)
  have hnnV := norm_nonneg (Wkp.value 2 u.val)
  have hC_H_nn : 0 ≤ C_H := by positivity
  calc ‖u‖ = ‖u.val‖ := hnorm_u
    _ ≤ ‖Wkp.value 2 u.val‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
          ‖Wkp.iteratedGradient 1 u.val‖ := by linarith [hsum_u]
    _ ≤ 2 * ‖Wkp.iteratedGradient 1 u.val‖ + (C_g2 + 1) * ‖Wkp.value 2 u.val‖ := by linarith
    _ ≤ 2 * (C_H * (‖L_t u‖ + ‖Wkp.value 2 u.val‖)) +
          (C_g2 + 1) * (‖L_t u‖ + ‖Wkp.value 2 u.val‖) := by
        have h1 : 2 * ‖Wkp.iteratedGradient 1 u.val‖ ≤
            2 * (C_H * (‖L_t u‖ + ‖Wkp.value 2 u.val‖)) := by linarith
        have h2 : (C_g2 + 1) * ‖Wkp.value 2 u.val‖ ≤
            (C_g2 + 1) * (‖L_t u‖ + ‖Wkp.value 2 u.val‖) := by
          have : 0 ≤ C_g2 + 1 := by linarith
          nlinarith
        linarith
    _ = C * (‖L_t u‖ + ‖Wkp.value 2 u.val‖) := by dsimp only [C]; ring

end UniformAprioriHomotopy

/-! ### Uniform-in-`t` coercive `W^{2,p}` estimate along the homotopy -/

section UniformCoerciveHomotopy

/-- **Uniform coercive `W^{2,p}` estimate along the homotopy from `Δ` to `L`.**
Combining `exists_uniform_apriori_w2p_homotopy`, Rellich–Kondrachov compactness of
`W^{1,p}_0(Ω) ↪ Lᵖ(Ω)`, completeness of `ZeroTraceW2p`, and
`calderonZygmund_dirichlet_w2p_uniqueness` eliminates the lower-order `‖u‖_{L^p}` term uniformly
for all `t ∈ [0, 1]`. -/
theorem exists_uniform_coercive_w2p_homotopy {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), c x ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
        ‖u‖ ≤ C * ‖homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u‖ := by
  let L_op := homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ
  let M_op : ℝ := ‖strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ‖ +
    ‖laplacianZeroTraceL (p := p) Omega‖
  obtain ⟨C_ap, hC_ap, hap⟩ :=
    exists_uniform_apriori_w2p_homotopy hn hp hp_top hΩ ha_cont ha_ell hb hbβ hc hcγ
  by_contra hno
  push Not at hno
  have hseq : ∀ k : ℕ, ∃ t : ℝ, ∃ u : ZeroTraceW2p volume Omega p,
      t ∈ Icc (0 : ℝ) 1 ∧ ‖u‖ = 1 ∧ ‖L_op t u‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨t, ht, u, hlt⟩ := hno ((k : ℝ) + 1) (by positivity)
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hlt
    let v : ZeroTraceW2p volume Omega p := ‖u‖⁻¹ • u
    refine ⟨t, v, ht, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos)]
      have hdiv : ‖L_op t u‖ ≤ ‖u‖ / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        linarith
      calc ‖u‖⁻¹ * ‖L_op t u‖
          ≤ ‖u‖⁻¹ * (‖u‖ / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdiv (inv_pos.2 hu_pos).le
        _ = 1 / ((k : ℝ) + 1) := by field_simp [hu_pos.ne']
  choose t_seq u_seq ht_mem hu_norm hLu_le using hseq
  obtain ⟨t_star, ht_star, φ, hφ_mono, ht_tend⟩ := isCompact_Icc.tendsto_subseq ht_mem
  -- Rellich–Kondrachov compactness gives a convergent subsequence in `Lᵖ(Ω)`.
  let w_seq : ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
    fun k ↦ ⟨Wkp.firstOrder 1 (u_seq (φ k)).val, mem_zeroTraceW2pSubmodule.1 (u_seq (φ k)).property⟩
  have hw_ball : ∀ k, w_seq k ∈ ball (0 : W1p0 volume Omega p) 2 := fun k ↦ by
    rw [mem_ball_zero_iff]
    have hle : ‖w_seq k‖ ≤ 1 := by
      have h1 : ‖w_seq k‖ = ‖Wkp.lowerOrder 1 (u_seq (φ k)).val‖ := by
        change ‖Wkp.firstOrder 1 (u_seq (φ k)).val‖ = _
        rw [Wkp.firstOrder_one]
        rfl
      rw [h1]
      exact (Wkp.norm_lowerOrder_le 1 (u_seq (φ k)).val).trans (le_of_eq (hu_norm (φ k)))
    linarith
  have hcomp_img : IsCompact (closure (W1p0.valueL ''
      ball (0 : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p) 2)) :=
    (isCompactOperator_iff_isCompact_closure_image_ball
      (W1p0.valueL (mu := volume) (Omega := Omega) (p := p)).toLinearMap
      (by norm_num : (0 : ℝ) < 2)).1 (W1p0.isCompactOperator_valueL hp_top hΩ.isBounded)
  obtain ⟨g_star, -, ψ, hψ_mono, hg_tend⟩ := hcomp_img.tendsto_subseq
    (fun k ↦ subset_closure ⟨w_seq k, hw_ball k, rfl⟩)
  let idx : ℕ → ℕ := φ ∘ ψ
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  let z_seq : ℕ → ZeroTraceW2p volume Omega p := fun k ↦ u_seq (idx k)
  let s_seq : ℕ → ℝ := fun k ↦ t_seq (idx k)
  have hs_tend : Tendsto s_seq atTop (nhds t_star) := ht_tend.comp hψ_mono.tendsto_atTop
  have hval_tend : Tendsto (fun k ↦ Wkp.value 2 (z_seq k).val) atTop (nhds g_star) := by
    convert hg_tend using 1
    funext k
    simp only [Function.comp_apply, W1p0.valueL_apply, w_seq, z_seq, idx]
    exact (Wkp.value_firstOrder 1 (u_seq (φ (ψ k))).val).symm
  -- Show `L_op t_star (z_seq k) → 0`.
  have hLstar_tend : Tendsto (fun k ↦ L_op t_star (z_seq k)) atTop (nhds 0) := by
    have hnorm_tend : Tendsto (fun k ↦ ‖L_op t_star (z_seq k)‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((idx k : ℝ) + 1) + |t_star - s_seq k| * M_op)
          atTop (nhds (0 + |t_star - t_star| * M_op)) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((idx k : ℝ) + 1)) atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hidx_mono.tendsto_atTop
        exact hinv.add (((tendsto_const_nhds.sub hs_tend).abs).mul tendsto_const_nhds)
      simp only [sub_self, abs_zero, zero_mul, add_zero] at h1
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h1
      have htri : ‖L_op t_star (z_seq k)‖ ≤
          ‖L_op (s_seq k) (z_seq k)‖ + ‖L_op t_star (z_seq k) - L_op (s_seq k) (z_seq k)‖ := by
        have heq : L_op t_star (z_seq k) =
            L_op (s_seq k) (z_seq k) + (L_op t_star (z_seq k) - L_op (s_seq k) (z_seq k)) := by
          abel
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      have hdiff := norm_homotopyOpL_sub_le ha_cont ha_ell hb hbβ hc hcγ
        t_star (s_seq k) (z_seq k)
      rw [hu_norm (idx k), mul_one] at hdiff
      exact htri.trans (add_le_add (hLu_le (idx k)) hdiff)
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_tend
  -- Show `z_seq` is Cauchy in the Banach space `ZeroTraceW2p volume Omega p`.
  have hCauchy : CauchySeq z_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / (3 * C_ap) := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hLstar_tend) (ε / (3 * C_ap)) hε'
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hval_tend.cauchySeq (ε / (3 * C_ap)) hε'
    refine ⟨max N₁ N₂, fun j hj k hk ↦ ?_⟩
    have hj1 : N₁ ≤ j := le_trans (le_max_left _ _) hj
    have hk1 : N₁ ≤ k := le_trans (le_max_left _ _) hk
    have hj2 : N₂ ≤ j := le_trans (le_max_right _ _) hj
    have hk2 : N₂ ≤ k := le_trans (le_max_right _ _) hk
    have hLj : ‖L_op t_star (z_seq j)‖ < ε / (3 * C_ap) := by
      simpa [dist_zero_right] using hN₁ j hj1
    have hLk : ‖L_op t_star (z_seq k)‖ < ε / (3 * C_ap) := by
      simpa [dist_zero_right] using hN₁ k hk1
    have hVjk : ‖Wkp.value 2 (z_seq j).val - Wkp.value 2 (z_seq k).val‖ < ε / (3 * C_ap) := by
      simpa [dist_eq_norm] using hN₂ j hj2 k hk2
    have hsub_val : Wkp.value 2 (z_seq j - z_seq k).val =
        Wkp.value 2 (z_seq j).val - Wkp.value 2 (z_seq k).val := by
      change Wkp.value 2 ((z_seq j).val - (z_seq k).val) = _
      rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
    have hsub_L : L_op t_star (z_seq j - z_seq k) =
        L_op t_star (z_seq j) - L_op t_star (z_seq k) :=
      map_sub _ _ _
    rw [dist_eq_norm]
    calc ‖z_seq j - z_seq k‖
        ≤ C_ap * (‖L_op t_star (z_seq j - z_seq k)‖ + ‖Wkp.value 2 (z_seq j - z_seq k).val‖) :=
          hap t_star ht_star (z_seq j - z_seq k)
      _ ≤ C_ap * (‖L_op t_star (z_seq j)‖ + ‖L_op t_star (z_seq k)‖ +
            ‖Wkp.value 2 (z_seq j).val - Wkp.value 2 (z_seq k).val‖) := by
          rw [hsub_L, hsub_val]
          gcongr
          exact norm_sub_le _ _
      _ < C_ap * (ε / (3 * C_ap) + ε / (3 * C_ap) + ε / (3 * C_ap)) := by
          exact mul_lt_mul_of_pos_left (by linarith) hC_ap
      _ = ε := by field_simp [hC_ap.ne']; ring
  obtain ⟨z_star, hz_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hz_norm : ‖z_star‖ = 1 :=
    tendsto_nhds_unique hz_tend.norm (tendsto_const_nhds.congr fun k ↦ (hu_norm (idx k)).symm)
  have hz_L : L_op t_star z_star = 0 :=
    tendsto_nhds_unique ((L_op t_star).continuous.continuousAt.tendsto.comp hz_tend) hLstar_tend
  have hz_PDE : strongNonDivergenceOp (homotopyA a t_star) (homotopyB b t_star)
      (homotopyC c t_star) z_star.val =ᵐ[volume.restrict (Omega : Set _)] 0 := by
    filter_upwards [(homotopyOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ t_star z_star).symm,
      Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))] with x h1 h0
    rw [h1, hz_L, h0]
  have hz_zero : z_star.val = 0 :=
    calderonZygmund_dirichlet_w2p_uniqueness hn hp hp_top hΩ
      (homotopyA_continuousOn ha_cont t_star) (homotopyA_uniformlyEllipticOn ha_ell ht_star)
      (homotopyB_aestronglyMeasurable hb t_star) (homotopyB_norm_le hbβ ht_star)
      (homotopyC_aestronglyMeasurable hc t_star) (homotopyC_abs_le hcγ ht_star)
      (homotopyC_nonpos hc_nonpos ht_star) z_star.val
          (mem_zeroTraceW2pSubmodule.1 z_star.property) hz_PDE
  have hz_eq0 : z_star = 0 := Subtype.ext hz_zero
  rw [hz_eq0, norm_zero] at hz_norm
  exact zero_ne_one hz_norm

end UniformCoerciveHomotopy

end TauCeti.PDE.DirichletW2p
