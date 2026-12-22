module

public import PaperLib.Analysis.EllipticPDE.DirichletUniqueness

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Strong Non-Divergence Operator, Homotopy Path, and `C^{1,1}` Pullback Bounds

This module builds the operator-theoretic and flattening-bound infrastructure connecting the local
Calderón–Zygmund estimates to the method of continuity on bounded `C^{1,1}` domains:

* `TauCeti.PDE.DirichletW2p.strongNonDivergenceOpL` and
  `TauCeti.PDE.DirichletW2p.laplacianZeroTraceL`: bounded linear operators
  `ZeroTraceW2p volume Omega p →L[ℝ] Lp ℝ p (volume.restrict Omega)`.
* `TauCeti.PDE.DirichletW2p.homotopyA`, `homotopyB`, `homotopyC`, and
  `lineMap_strongNonDivergenceOpL_apply_ae`: uniform-in-`t ∈ [0, 1]` ellipticity, oscillation,
  and coefficient bounds along the affine homotopy from `Δ` to `L`.
* `TauCeti.PDE.DirichletW2p.exists_flat_w1p0_mul_of_mem_w1p0`,
  `exists_flat_wkp2_cutoff_zeroTrace`, and `c11Chart_pullback_wkp2_bounds`: boundary-flattening
  cutoff zero-trace preservation and forward/reverse component `Lᵖ` bounds.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace TauCeti.PDE.DirichletW2p

/-! ### Component norms under linear-isometry pullbacks -/

section LinearIsometryComponentNorms

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {V : Opens F}

theorem wkp2CompLinearIsometry_norm_value (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    ‖Wkp.value 2 (wkp2CompLinearIsometry e hUV u)‖ = ‖Wkp.value 2 u‖ := by
  have hmp : MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set F)) :=
    hUV ▸ e.measurePreserving.restrict_preimage V.isOpen.measurableSet
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (wkp2CompLinearIsometry_value_ae e hUV u)]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (Wkp.value 2 u)) hmp)

theorem wkp2CompLinearIsometry_norm_gradient (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp2CompLinearIsometry e hUV u))‖ =
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
  have hmp : MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set F)) :=
    hUV ▸ e.measurePreserving.restrict_preimage V.isOpen.measurableSet
  have hnorm : ∀ᵐ x ∂volume.restrict (U : Set E),
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp2CompLinearIsometry e hUV u)) x‖ =
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (e x)‖ := by
    filter_upwards [wkp2CompLinearIsometry_gradient_ae e hUV u] with x hx
    rw [hx, e.symm.norm_map]
  rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _),
    eLpNorm_congr_ae hnorm]
  change (eLpNorm ((fun y ↦ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖) ∘ e) p
    (volume.restrict (U : Set E))).toReal = _
  rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _).norm hmp,
    eLpNorm_norm _ (Lp.aestronglyMeasurable _)]

theorem wkp2CompLinearIsometry_norm_hessian (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    ‖Wkp.iteratedGradient 1 (wkp2CompLinearIsometry e hUV u)‖ =
      ‖Wkp.iteratedGradient 1 u‖ := by
  have hmp : MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set F)) :=
    hUV ▸ e.measurePreserving.restrict_preimage V.isOpen.measurableSet
  have hconj : ∀ A : F →L[ℝ] F,
      ‖(e.symm : F →L[ℝ] E) ∘L A ∘L (e : E →L[ℝ] F)‖ = ‖A‖ := fun A ↦ by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
      change ‖e.symm (A (e x))‖ ≤ ‖A‖ * ‖x‖
      rw [e.symm.norm_map]
      exact (A.le_opNorm (e x)).trans_eq (by rw [e.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := ((e.symm : F →L[ℝ] E) ∘L A ∘L (e : E →L[ℝ] F)).le_opNorm (e.symm y)
      change ‖e.symm (A (e (e.symm y)))‖ ≤ _ * ‖e.symm y‖ at h
      simpa [e.symm.norm_map, e.apply_symm_apply] using h
  have hnorm : ∀ᵐ x ∂volume.restrict (U : Set E),
      ‖Wkp.iteratedGradient 1 (wkp2CompLinearIsometry e hUV u) x‖ =
        ‖Wkp.iteratedGradient 1 u (e x)‖ := by
    filter_upwards [wkp2CompLinearIsometry_hessian_ae e hUV u] with x hx
    rw [hx, hconj]
  rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _),
    eLpNorm_congr_ae hnorm]
  change (eLpNorm ((fun y ↦ ‖Wkp.iteratedGradient 1 u y‖) ∘ e) p
    (volume.restrict (U : Set E))).toReal = _
  rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _).norm hmp,
    eLpNorm_norm _ (Lp.aestronglyMeasurable _)]

end LinearIsometryComponentNorms

/-! ### Bounded linear strong non-divergence operator -/

section StrongOpCLM

private lemma abs_inner_clm_single_le {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ| ≤ ‖H‖ := by
  calc |⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ|
      ≤ ‖H (EuclideanSpace.single i 1)‖ *
          ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖H‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ *
          ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := by
        gcongr; exact H.le_opNorm _
    _ = ‖H‖ := by simp

private lemma exists_lp_of_ae_norm_le_mul {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {u : Lp E p μ}
    {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ)
    (hpt : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖u x‖) :
    ∃ L : Lp ℝ p μ, (L : α → ℝ) =ᵐ[μ] f ∧ ‖L‖ ≤ C * ‖u‖ := by
  have hmem : MemLp f p μ :=
    ((Lp.memLp u).norm.const_mul C).of_le hf
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  exact ⟨hmem.toLp f, hmem.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul
    (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])⟩

/-- `strongNonDivergenceOp a b c u` lies in `Lᵖ(Ω)` whenever `a` is continuous and uniformly
elliptic and `b, c` are bounded measurable. -/
theorem memLp_strongNonDivergenceOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) :
    MemLp (strongNonDivergenceOp a b c u) p (volume.restrict Omega) ∧
      lpNorm (strongNonDivergenceOp a b c u) p (volume.restrict Omega) ≤
        ((n : ℝ) ^ 2 * Lam + max β 0 + max γ 0) * ‖u‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Omega
  have hLam0 : 0 ≤ Lam := ha_ell.upper_nonneg
  have hβ0 : 0 ≤ max β 0 := le_max_right β 0
  have hγ0 : 0 ≤ max γ 0 := le_max_right γ 0
  obtain ⟨L2, hL2_ae, hL2⟩ := exists_lp_of_ae_norm_le_mul (μ := μ)
    (u := Wkp.iteratedGradient 1 u)
    (f := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
    (C := (n : ℝ) ^ 2 * Lam) (by positivity)
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (((continuous_apply_apply i j).comp_continuousOn
          (ha_cont.mono subset_closure)).aestronglyMeasurable Omega.isOpen.measurableSet).mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u))).inner
            aestronglyMeasurable_const)) (by
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hxΩ
      calc ‖∑ i : Fin n, ∑ j : Fin n, a x i j *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖a x i j *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Lam * ‖Wkp.iteratedGradient 1 u x‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (ha_ell.abs_apply_le hxΩ i j)
                (abs_inner_clm_single_le _ i j) (abs_nonneg _) hLam0
        _ = (n : ℝ) ^ 2 * Lam * ‖Wkp.iteratedGradient 1 u x‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring)
  obtain ⟨L1, hL1_ae, hL1⟩ := exists_lp_of_ae_norm_le_mul (μ := μ)
    (u := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
    (f := fun x ↦ ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ)
    (C := max β 0) hβ0
    (hb.inner (Lp.aestronglyMeasurable _)) (by
      filter_upwards [hbβ] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (norm_nonneg _)))
  obtain ⟨L0, hL0_ae, hL0⟩ := exists_lp_of_ae_norm_le_mul (μ := μ) (u := Wkp.value 2 u)
    (f := fun x ↦ c x * Wkp.value 2 u x) (C := max γ 0) hγ0
    (hc.mul (Lp.aestronglyMeasurable _)) (by
      filter_upwards [hcγ] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (norm_nonneg _))
  have hae : (L2 + L1 + L0 : Lp ℝ p μ) =ᵐ[μ] strongNonDivergenceOp a b c u := by
    filter_upwards [Lp.coeFn_add (L2 + L1) L0, Lp.coeFn_add L2 L1, hL2_ae, hL1_ae, hL0_ae] with
      x h1 h2 hL2x hL1x hL0x
    rw [h1, Pi.add_apply, h2, Pi.add_apply, hL2x, hL1x, hL0x, strongNonDivergenceOp_apply]
  refine ⟨(Lp.memLp (L2 + L1 + L0)).ae_eq hae, ?_⟩
  change lpNorm (strongNonDivergenceOp a b c u) p μ ≤ _
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hae]
  have h1 : ‖L2 + L1 + L0‖ ≤ ‖L2‖ + ‖L1‖ + ‖L0‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hn2 : ‖Wkp.iteratedGradient 1 u‖ ≤ ‖u‖ := Wkp.norm_iteratedGradient_le 1 u
  have hn1 : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤ ‖u‖ :=
    (Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 u)).trans (Wkp.norm_lowerOrder_le 1 u)
  have hn0 : ‖Wkp.value 2 u‖ ≤ ‖u‖ := Wkp.norm_value_le 2 u
  have hL2' : ‖L2‖ ≤ (n : ℝ) ^ 2 * Lam * ‖u‖ := hL2.trans (by gcongr)
  have hL1' : ‖L1‖ ≤ max β 0 * ‖u‖ := hL1.trans (by gcongr)
  have hL0' : ‖L0‖ ≤ max γ 0 * ‖u‖ := hL0.trans (by gcongr)
  linarith

theorem strongNonDivergenceOp_add_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) :
    strongNonDivergenceOp a b c (u + v) =ᵐ[volume.restrict Omega]
      fun x ↦ strongNonDivergenceOp a b c u x + strongNonDivergenceOp a b c v x := by
  have hv : Wkp.value 2 (u + v) = Wkp.value 2 u + Wkp.value 2 v := by
    rw [← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
  have hg : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u + v)) =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) +
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) := by
    rw [← Wkp.lowerOrderL_apply, map_add, ← Wkp.iteratedGradientL_apply, map_add,
      Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  have hh : Wkp.iteratedGradient 1 (u + v) =
      Wkp.iteratedGradient 1 u + Wkp.iteratedGradient 1 v := by
    rw [← Wkp.iteratedGradientL_apply, map_add,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_add (Wkp.value 2 u) (Wkp.value 2 v),
    Lp.coeFn_add (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)),
    Lp.coeFn_add (Wkp.iteratedGradient 1 u) (Wkp.iteratedGradient 1 v)] with x hxv hxg hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hv, hg, hh, hxv, hxg, hxh]
  simp only [Pi.add_apply, add_apply, inner_add_left, inner_add_right,
    mul_add, Finset.sum_add_distrib]
  ring

theorem strongNonDivergenceOp_smul_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) :
    strongNonDivergenceOp a b c (r • u) =ᵐ[volume.restrict Omega]
      fun x ↦ r * strongNonDivergenceOp a b c u x := by
  have hv : Wkp.value 2 (r • u) = r • Wkp.value 2 u := by
    rw [← Wkp.valueL_apply, map_smul, Wkp.valueL_apply]
  have hg : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (r • u)) =
      r • Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    rw [← Wkp.lowerOrderL_apply, map_smul, ← Wkp.iteratedGradientL_apply, map_smul,
      Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply]
  have hh : Wkp.iteratedGradient 1 (r • u) = r • Wkp.iteratedGradient 1 u := by
    rw [← Wkp.iteratedGradientL_apply, map_smul, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_smul r (Wkp.value 2 u),
    Lp.coeFn_smul r (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)),
    Lp.coeFn_smul r (Wkp.iteratedGradient 1 u)] with x hxv hxg hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, hv, hg, hh, hxv, hxg, hxh]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [mul_add, mul_add, Finset.mul_sum]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      a x i j * (r * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ) =
      ∑ i : Fin n, r * ∑ j : Fin n,
        a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- The strong non-divergence operator `L` as a continuous linear map
`W^{2,p}(Ω) →L[ℝ] Lᵖ(Ω)`. -/
def strongNonDivergenceOpWkpL {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ u).1.toLp _
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        have huv := (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ (u + v)).1
        have hu := (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ u).1
        have hv := (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ v).1
        filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _),
          hu.coeFn_toLp, hv.coeFn_toLp, strongNonDivergenceOp_add_ae a b c u v] with
          x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun r u ↦ by
        refine Lp.ext ?_
        have hru := (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ (r • u)).1
        have hu := (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ u).1
        filter_upwards [hru.coeFn_toLp, Lp.coeFn_smul r (hu.toLp _),
          hu.coeFn_toLp, strongNonDivergenceOp_smul_ae a b c r u] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4] }
    ((n : ℝ) ^ 2 * Lam + max β 0 + max γ 0)
    fun u ↦ by
      have h := memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ u
      change ‖h.1.toLp _‖ ≤ _
      rw [Lp.norm_eq_lpNorm_of_ae_eq h.1.coeFn_toLp]
      exact h.2

theorem strongNonDivergenceOpWkpL_apply_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) :
    (strongNonDivergenceOpWkpL ha_cont ha_ell hb hbβ hc hcγ u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Omega] strongNonDivergenceOp a b c u :=
  (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ u).1.coeFn_toLp

/-- The strong non-divergence operator `L` restricted to the zero-trace Banach space
`ZeroTraceW2p volume Omega p`. -/
def strongNonDivergenceOpL {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ) :
    ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ strongNonDivergenceOpWkpL ha_cont ha_ell hb hbβ hc hcγ u.val
      map_add' := fun u v ↦ map_add _ u.val v.val
      map_smul' := fun r u ↦ map_smul _ r u.val }
    ‖strongNonDivergenceOpWkpL ha_cont ha_ell hb hbβ hc hcγ‖
    fun u ↦ (strongNonDivergenceOpWkpL ha_cont ha_ell hb hbβ hc hcγ).le_opNorm u.val

theorem strongNonDivergenceOpL_apply_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p) :
    (strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Omega] strongNonDivergenceOp a b c u.val :=
  strongNonDivergenceOpWkpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ u.val

/-- The strong Laplacian `Δ = strongNonDivergenceOp (fun _ ↦ 1) 0 0` as a bounded linear operator
on `ZeroTraceW2p volume Omega p`. -/
def laplacianZeroTraceL {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) :
    ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  strongNonDivergenceOpL (a := fun _ ↦ 1) (b := 0) (c := 0) (lam := 1) (Lam := 1)
    (β := 0) (γ := 0) continuousOn_const
    (uniformlyEllipticOn_const_one_one (Omega : Set (EuclideanSpace ℝ (Fin n))))
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)

theorem laplacianZeroTraceL_apply_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p) :
    (laplacianZeroTraceL Omega u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
      strongNonDivergenceOp (fun _ ↦ 1) 0 0 u.val :=
  strongNonDivergenceOpL_apply_ae _ _ _ _ _ _ u

end StrongOpCLM

/-! ### Homotopy coefficients from `Δ` to `L` -/

section Homotopy

/-- Homotopy principal matrix `a_t(x) = (1 - t) I + t a(x)`. -/
def homotopyA {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • a x

/-- Homotopy drift `b_t(x) = t b(x)`. -/
def homotopyB {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  t • b x

/-- Homotopy zeroth-order coefficient `c_t(x) = t c(x)`. -/
def homotopyC {n : ℕ} (c : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  t * c x

@[simp]
theorem homotopyA_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    homotopyA a t x = (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • a x := by rfl

@[simp]
theorem homotopyB_apply {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    homotopyB b t x = t • b x := by rfl

@[simp]
theorem homotopyC_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    homotopyC c t x = t * c x := by rfl

theorem homotopyA_continuousOn {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContinuousOn a s) (t : ℝ) : ContinuousOn (homotopyA a t) s :=
  continuousOn_const.add (ha.const_smul t)

theorem homotopyA_uniformlyEllipticOn {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn s a lam Lam) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    UniformlyEllipticOn s (homotopyA a t) (min 1 lam) (max 1 Lam) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have ht0 : 0 ≤ t := ht.1
  have h1 : UniformlyEllipticOn s (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one_one s
  rw [uniformlyEllipticOn_iff]
  refine ⟨lt_min zero_lt_one ha.pos, (min_le_left 1 lam).trans (le_max_left 1 Lam),
    fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hq : (homotopyA a t x).toQuadraticForm' ξ =
        (1 - t) * (1 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' ξ +
          t * (a x).toQuadraticForm' ξ := by
      simp only [homotopyA, Matrix.toQuadraticForm'_apply, Matrix.add_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hq]
    have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
    have hlow1 : min 1 lam * ‖ξ‖ ^ 2 ≤ (1 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' ξ :=
      (mul_le_mul_of_nonneg_right (min_le_left 1 lam) hsq).trans (h1.lower_bound hx ξ)
    have hlowa : min 1 lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
      (mul_le_mul_of_nonneg_right (min_le_right 1 lam) hsq).trans (ha.lower_bound hx ξ)
    have hm1 := mul_le_mul_of_nonneg_left hlow1 h1t
    have hma := mul_le_mul_of_nonneg_left hlowa ht0
    linarith
  · have hb : dotProduct η.ofLp ((homotopyA a t x).mulVec ξ.ofLp) =
        (1 - t) * dotProduct η.ofLp ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec ξ.ofLp) +
          t * dotProduct η.ofLp ((a x).mulVec ξ.ofLp) := by
      simp only [homotopyA, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [hb]
    have htri := abs_add_le
      ((1 - t) * dotProduct η.ofLp ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec ξ.ofLp))
      (t * dotProduct η.ofLp ((a x).mulVec ξ.ofLp))
    rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0] at htri
    have hnn : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hub1 : |dotProduct η.ofLp ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec ξ.ofLp)| ≤
        max 1 Lam * (‖η‖ * ‖ξ‖) := by
      have h := h1.upper_bound hx η ξ
      calc _ ≤ 1 * ‖η‖ * ‖ξ‖ := h
        _ = 1 * (‖η‖ * ‖ξ‖) := by ring
        _ ≤ max 1 Lam * (‖η‖ * ‖ξ‖) := mul_le_mul_of_nonneg_right (le_max_left 1 Lam) hnn
    have huba : |dotProduct η.ofLp ((a x).mulVec ξ.ofLp)| ≤ max 1 Lam * (‖η‖ * ‖ξ‖) := by
      have h := ha.upper_bound hx η ξ
      calc _ ≤ Lam * ‖η‖ * ‖ξ‖ := h
        _ = Lam * (‖η‖ * ‖ξ‖) := by ring
        _ ≤ max 1 Lam * (‖η‖ * ‖ξ‖) := mul_le_mul_of_nonneg_right (le_max_right 1 Lam) hnn
    have hm1 := mul_le_mul_of_nonneg_left hub1 h1t
    have hma := mul_le_mul_of_nonneg_left huba ht0
    linarith

theorem homotopyA_abs_sub_le {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |homotopyA a t x i j - homotopyA a t y i j| ≤ |a x i j - a y i j| := by
  have hsub : homotopyA a t x i j - homotopyA a t y i j = t * (a x i j - a y i j) := by
    simp only [homotopyA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsub, abs_mul, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

theorem homotopyA_abs_le {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn s a lam Lam) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (i j : Fin n) :
    |homotopyA a t x i j| ≤ max 1 Lam :=
  (homotopyA_uniformlyEllipticOn ha ht).abs_apply_le hx i j

theorem pushedMatrix_homotopyA {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    pushedMatrix ch (homotopyA a t) y =
      (1 - t) • pushedMatrix ch (fun _ ↦ 1) y + t • pushedMatrix ch a y := by
  ext k l
  simp only [pushedMatrix_apply, homotopyA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem homotopyB_aestronglyMeasurable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb : AEStronglyMeasurable b μ) (t : ℝ) : AEStronglyMeasurable (homotopyB b t) μ :=
  hb.const_smul t

theorem homotopyB_norm_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hbβ : ∀ᵐ x ∂μ, ‖b x‖ ≤ β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, ‖homotopyB b t x‖ ≤ max β 0 := by
  filter_upwards [hbβ] with x hx
  rw [homotopyB, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hx.trans (le_max_left _ _))

theorem homotopyC_aestronglyMeasurable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} (hc : AEStronglyMeasurable c μ) (t : ℝ) :
    AEStronglyMeasurable (homotopyC c t) μ :=
  hc.const_mul t

theorem homotopyC_abs_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ} (hcγ : ∀ᵐ x ∂μ, |c x| ≤ γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂μ, |homotopyC c t x| ≤ max γ 0 := by
  filter_upwards [hcγ] with x hx
  rw [homotopyC, abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hx.trans (le_max_left _ _))

theorem homotopyC_nonpos {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ∀ᵐ x ∂μ, c x ≤ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂μ, homotopyC c t x ≤ 0 := by
  filter_upwards [hc] with x hx
  exact mul_nonpos_of_nonneg_of_nonpos ht.1 hx

theorem lineMap_strongNonDivergenceOpL_apply_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (t : ℝ) (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p) :
    ((AffineMap.lineMap (laplacianZeroTraceL Omega)
        (strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ) t u :
        Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
      strongNonDivergenceOp (homotopyA a t) (homotopyB b t) (homotopyC c t) u.val := by
  let L₀ := laplacianZeroTraceL (p := p) Omega
  let L₁ := strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ
  have hlm : AffineMap.lineMap L₀ L₁ t u = (1 - t) • L₀ u + t • L₁ u := by
    rw [AffineMap.lineMap_apply_module, add_apply, smul_apply, smul_apply]
  rw [hlm]
  filter_upwards [Lp.coeFn_add ((1 - t) • L₀ u) (t • L₁ u),
    Lp.coeFn_smul (1 - t) (L₀ u), Lp.coeFn_smul t (L₁ u),
    laplacianZeroTraceL_apply_ae Omega u,
    strongNonDivergenceOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ u] with x hadd hs0 hs1 h0 h1
  rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h0, h1]
  simp only [strongNonDivergenceOp_apply, homotopyA, homotopyB, homotopyC,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, inner_zero_left,
    zero_mul, add_zero, inner_smul_left, RCLike.conj_to_real, add_mul, Finset.sum_add_distrib]
  have hsum :
      (1 - t) * ∑ i : Fin n, ∑ j : Fin n,
          (1 : Matrix (Fin n) (Fin n) ℝ) i j *
            ⟪Wkp.iteratedGradient 1 u.val x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ +
        t * ∑ i : Fin n, ∑ j : Fin n,
          a x i j *
            ⟪Wkp.iteratedGradient 1 u.val x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n,
          ((1 - t) * (1 : Matrix (Fin n) (Fin n) ℝ) i j) *
            ⟪Wkp.iteratedGradient 1 u.val x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ +
        ∑ i : Fin n, ∑ j : Fin n,
          (t * a x i j) *
            ⟪Wkp.iteratedGradient 1 u.val x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ := by
    simp only [Finset.mul_sum, mul_assoc]
  linarith

/-- Affine homotopy operator `(1 - t) Δ + t L` on `ZeroTraceW2p volume Omega p`, packaged as a
non-exposed definition so downstream files avoid unifying `AffineMap.lineMap` instances. -/
def homotopyOpL {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (t : ℝ) :
    ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (1 - t) • laplacianZeroTraceL Omega u +
          t • strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ u
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add]
        abel
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, map_smul, map_smul, smul_add, smul_comm r (1 - t), smul_comm r t] }
    (|1 - t| * ((n : ℝ) ^ 2 * 1 + max (0 : ℝ) 0 + max (0 : ℝ) 0) +
      |t| * ((n : ℝ) ^ 2 * Lam + max β 0 + max γ 0))
    fun u ↦ by
      have hL0 : ‖laplacianZeroTraceL (p := p) Omega u‖ ≤
          ((n : ℝ) ^ 2 * 1 + max (0 : ℝ) 0 + max (0 : ℝ) 0) * ‖u‖ := by
        rw [Lp.norm_eq_lpNorm_of_ae_eq (laplacianZeroTraceL_apply_ae Omega u)]
        exact (memLp_strongNonDivergenceOp (a := fun _ ↦ 1) (b := 0) (c := 0)
          (lam := 1) (Lam := 1) (β := 0) (γ := 0) continuousOn_const
          (uniformlyEllipticOn_const_one_one (Omega : Set (EuclideanSpace ℝ (Fin n))))
          aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
          aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp) u.val).2
      have hL1 : ‖strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ u‖ ≤
          ((n : ℝ) ^ 2 * Lam + max β 0 + max γ 0) * ‖u‖ := by
        rw [Lp.norm_eq_lpNorm_of_ae_eq
          (strongNonDivergenceOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ u)]
        exact (memLp_strongNonDivergenceOp ha_cont ha_ell hb hbβ hc hcγ u.val).2
      have h1 : ‖(1 - t) • laplacianZeroTraceL (p := p) Omega u‖ ≤
          |1 - t| * ((n : ℝ) ^ 2 * 1 + max (0 : ℝ) 0 + max (0 : ℝ) 0) * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left hL0 (abs_nonneg _)
      have h2 : ‖t • strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ u‖ ≤
          |t| * ((n : ℝ) ^ 2 * Lam + max β 0 + max γ 0) * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left hL1 (abs_nonneg _)
      calc ‖(1 - t) • laplacianZeroTraceL (p := p) Omega u +
              t • strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ u‖
          ≤ ‖(1 - t) • laplacianZeroTraceL (p := p) Omega u‖ +
              ‖t • strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ u‖ := norm_add_le _ _
        _ ≤ (|1 - t| * ((n : ℝ) ^ 2 * 1 + max (0 : ℝ) 0 + max (0 : ℝ) 0) +
              |t| * ((n : ℝ) ^ 2 * Lam + max β 0 + max γ 0)) * ‖u‖ := by
            linarith

theorem homotopyOpL_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (t : ℝ) (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p) :
    homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u =
      (1 - t) • laplacianZeroTraceL Omega u +
        t • strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ u := by
  rfl

theorem homotopyOpL_eq_lineMap {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (t : ℝ) :
    homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ t =
      AffineMap.lineMap (laplacianZeroTraceL Omega)
        (strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ) t := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [homotopyOpL_apply, AffineMap.lineMap_apply_module, add_apply, smul_apply, smul_apply]

@[simp]
theorem homotopyOpL_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ) :
    homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ 0 = laplacianZeroTraceL Omega := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [homotopyOpL_apply, sub_zero, one_smul, zero_smul, add_zero]

@[simp]
theorem homotopyOpL_one {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ) :
    homotopyOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ 1 =
      strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [homotopyOpL_apply, sub_self, zero_smul, one_smul, zero_add]

theorem homotopyOpL_apply_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (t : ℝ) (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p) :
    (homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Omega]
        strongNonDivergenceOp (homotopyA a t) (homotopyB b t) (homotopyC c t) u.val := by
  rw [homotopyOpL_eq_lineMap]
  exact lineMap_strongNonDivergenceOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ t u

theorem norm_homotopyOpL_sub_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
    (t s : ℝ) (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p) :
    ‖homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u -
        homotopyOpL ha_cont ha_ell hb hbβ hc hcγ s u‖ ≤
      |t - s| * (‖strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ‖ +
        ‖laplacianZeroTraceL (p := p) Omega‖) * ‖u‖ := by
  let L₀ := laplacianZeroTraceL (p := p) Omega
  let L₁ := strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ
  have hsub : homotopyOpL ha_cont ha_ell hb hbβ hc hcγ t u -
      homotopyOpL ha_cont ha_ell hb hbβ hc hcγ s u = (t - s) • (L₁ u - L₀ u) := by
    rw [homotopyOpL_apply, homotopyOpL_apply]
    module
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hdiff : ‖L₁ u - L₀ u‖ ≤ (‖L₁‖ + ‖L₀‖) * ‖u‖ := by
    calc ‖L₁ u - L₀ u‖ ≤ ‖L₁ u‖ + ‖L₀ u‖ := norm_sub_le _ _
      _ ≤ ‖L₁‖ * ‖u‖ + ‖L₀‖ * ‖u‖ := add_le_add (L₁.le_opNorm u) (L₀.le_opNorm u)
      _ = (‖L₁‖ + ‖L₀‖) * ‖u‖ := by ring
  calc |t - s| * ‖L₁ u - L₀ u‖ ≤ |t - s| * ((‖L₁‖ + ‖L₀‖) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = |t - s| * (‖L₁‖ + ‖L₀‖) * ‖u‖ := by ring

end Homotopy

/-! ### Boundary-flattening cutoffs and `C^{1,1}` component `Lᵖ` bounds -/

section FlatCutoffAndC11Bounds

/-- Multiplying the flattened pullback of a `W^{1,p}_0(Ω)` function by a smooth compactly supported
cutoff `φ` in `ch.V` yields an element of `W^{1,p}_0(ch.flatSlice)`. -/
theorem exists_flat_w1p0_mul_of_mem_w1p0 {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p)
    (hu0 : u ∈ w1p0Submodule volume Omega p)
    (v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p)
    (hv : (W1p.value v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ W1p.value u (ch.Ψ y))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p,
      (W1p.value (w : W1p volume ch.flatSlice p) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict ch.flatSlice] fun y ↦ φ y * W1p.value v y := by
  have hK : IsCompact (ch.Ψ '' tsupport φ) :=
    hφ_cpt.isCompact.image_of_continuousOn (ch.contDiffOn_Ψ.continuousOn.mono hφ_supp)
  have hKU : ch.Ψ '' tsupport φ ⊆ (ch.U : Set (EuclideanSpace ℝ (Fin n))) :=
    (ch.mapsTo_Ψ.mono_left hφ_supp).image_subset
  have hdom : ch.domainSlice ≤ Omega := inf_le_left
  obtain ⟨θ, Mθ, hθ_cd, -, hθ_one, hθ_cpt, hθ_supp, hMθ, hθM, hgθM⟩ :=
    hK.exists_contDiff_cutoff_with_bounds ch.U.isOpen hKU
  let uθ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
    W1p.contDiffSMul θ hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) u
  have huθ0 : uθ ∈ w1p0Submodule volume Omega p :=
    W1p.contDiffSMul_mem_w1p0Submodule hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) hu0
  have huθ_dom0 : W1p.restrictL hdom uθ ∈ w1p0Submodule volume ch.domainSlice p :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact hθ_cpt.isCompact hθ_supp huθ0 (by
      filter_upwards [W1p.value_contDiffSMul_ae hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) u]
        with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul])
  have hΨ_diff : DifferentiableOn ℝ ch.Ψ ch.flatSlice :=
    (ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero
  have hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
  have hΨ_L : ∀ y ∈ (ch.flatSlice : Set _), ‖fderiv ℝ ch.Ψ y‖ ≤ ch.L :=
    fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2
  have hΨ_det : ∀ y ∈ (ch.flatSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Ψ y).det| :=
    fun y hy ↦ ch.le_abs_det_Ψ y hy.2
  let vθ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p :=
    W1p.compL ch.Ψ hp_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice hΨ_L ch.c_pos hΨ_det
      (W1p.restrictL hdom uθ)
  have hvθ0 : vθ ∈ w1p0Submodule volume ch.flatSlice p :=
    W1p.compL_mem_w1p0Submodule_of_leftInvOn ch.Ψ hp_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice
      hΨ_L ch.c_pos hΨ_det (ch.contDiffOn_Φ.continuousOn.mono inf_le_right)
      ch.mapsTo_Φ_slice (ch.rightInvOn.mono inf_le_right) huθ_dom0
  obtain ⟨Mφ, hMφ, hφM, hgφM⟩ :=
    (hφ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφ_cpt
  let vφ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p :=
    W1p.contDiffSMul φ hφ_cd hMφ (fun y _ ↦ hφM y) (fun y _ ↦ hgφM y) vθ
  have hvφ0 : vφ ∈ w1p0Submodule volume ch.flatSlice p :=
    W1p.contDiffSMul_mem_w1p0Submodule hφ_cd hMφ (fun y _ ↦ hφM y) (fun y _ ↦ hgφM y) hvθ0
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice ch.c_pos hΨ_det
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      (hΨ_diff.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΨ) hP
  refine ⟨⟨vφ, hvφ0⟩, ?_⟩
  have huθ_dom_ae : (W1p.value (W1p.restrictL hdom uθ) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict ch.domainSlice] fun x ↦ θ x * W1p.value u x := by
    filter_upwards [W1p.value_restrictL_ae hdom uθ,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hdom)
        (W1p.value_contDiffSMul_ae hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) u)]
      with x h1 h2
    rw [h1, h2, smul_eq_mul]
  filter_upwards [W1p.value_contDiffSMul_ae hφ_cd hMφ (fun y _ ↦ hφM y) (fun y _ ↦ hgφM y) vθ,
    W1p.value_compL_ae ch.Ψ hp_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice hΨ_L ch.c_pos hΨ_det
      (W1p.restrictL hdom uθ),
    haeΨ huθ_dom_ae, hv] with y h1 h2 h3 h4
  rw [h1, smul_eq_mul]
  dsimp only [vθ]
  rw [h2, h3, h4]
  by_cases hyφ : y ∈ tsupport φ
  · have hθ1 : θ (ch.Ψ y) = 1 := interior_subset (hθ_one ⟨y, hyφ, rfl⟩)
    rw [hθ1, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hyφ]

/-- Multiplying the flattened pullback of `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` by a smooth cutoff `φ`
compactly supported in `ch.V` and extending by zero produces a zero-trace function in
`W^{2,p}(H⁺) ∩ W^{1,p}_0(H⁺)`. -/
theorem exists_flat_wkp2_cutoff_zeroTrace {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p 2)
    (hv : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (upperHalfSpace hn) p 2,
      Wkp.firstOrder 1 w ∈ w1p0Submodule volume (upperHalfSpace hn) p ∧
      (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (upperHalfSpace hn)]
        (ch.flatSlice : Set _).indicator (fun y ↦ φ y * Wkp.value 2 v y) := by
  obtain ⟨v_loc, hv_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hφ_cd hφ_cpt v
  have hKV : (upperHalfSpace hn : Set _) ∩ tsupport φ ⊆ (ch.flatSlice : Set _) :=
    fun y hy ↦ ⟨hy.1, hφ_supp hy.2⟩
  obtain ⟨w, hw_ind⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := upperHalfSpace hn)
    (isClosed_tsupport φ) hKV 2 v_loc (by
      filter_upwards [hv_loc] with y hy hyK
      rw [hy, image_eq_zero_of_notMem_tsupport hyK, zero_mul])
  have hw_val : (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpace hn)]
        (ch.flatSlice : Set _).indicator (fun y ↦ φ y * Wkp.value 2 v y) := by
    filter_upwards [hw_ind,
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hv_loc)]
      with y h1 h2
    rw [h1]
    by_cases hy : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hy, h2 hy]
    · simp only [indicator_of_notMem hy]
  obtain ⟨vφ, hvφ_ae⟩ := exists_flat_w1p0_mul_of_mem_w1p0 ch hp_top (Wkp.firstOrder 1 u) hu0
    (Wkp.firstOrder 1 v) (by simpa only [Wkp.value_firstOrder] using hv) hφ_cd hφ_cpt hφ_supp
  have hflat : ch.flatSlice ≤ upperHalfSpace hn := inf_le_left
  let w_ext := W1p0.extendByZeroL hflat vφ
  have hw_eq : Wkp.firstOrder 1 w = (w_ext : W1p volume (upperHalfSpace hn) p) := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [Wkp.value_firstOrder, W1p0.value_extendByZeroL]
    filter_upwards [hw_val,
      coeFn_extendByZeroLpₗᵢ ℝ ch.flatSlice.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hflat) (W1p.value (vφ : W1p volume ch.flatSlice p)),
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hvφ_ae)]
      with y h1 h2 h3
    rw [h1, h2]
    by_cases hy : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hy, h3 hy, Wkp.value_firstOrder]
    · simp only [indicator_of_notMem hy]
  exact ⟨w, hw_eq ▸ w_ext.property, hw_val⟩

/-- Uniform bounds on `|ζ|`, `‖∇ζ‖`, and `‖D²ζ‖` for a smooth compactly supported `[0, 1]`-valued
cutoff function `ζ`. -/
theorem exists_cutoff_second_deriv_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ζ : E → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_range : range ζ ⊆ Icc 0 1) (hζ_cpt : HasCompactSupport ζ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ x, |ζ x| ≤ 1) ∧ (∀ x, ‖∇ ζ x‖ ≤ M₁) ∧ (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ M₂) := by
  have habs : ∀ x, |ζ x| ≤ 1 := fun x ↦ by
    have hm := hζ_range (mem_range_self x)
    rw [abs_of_nonneg hm.1]
    exact hm.2
  have hg_cd : ContDiff ℝ ∞ (∇ ζ) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ζ) := hζ_cd.fderiv_right (by simp)
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp hfd
  have hg_cpt : HasCompactSupport (∇ ζ) := by
    have hfd := hζ_cpt.fderiv ℝ
    exact hfd.comp_left (map_zero _)
  obtain ⟨C₁, hC₁⟩ := hg_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hg_cpt.norm
  obtain ⟨C₂, hC₂⟩ := (hg_cd.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    ((hg_cpt.fderiv ℝ).norm)
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, habs,
    fun x ↦ (hC₁ ⟨x, rfl⟩).trans (le_max_left _ _),
    fun x ↦ (hC₂ ⟨x, rfl⟩).trans (le_max_left _ _)⟩

/-- Pointwise operator-norm bound from a bilinear pairing bound on a finite-dimensional real
Hilbert space. -/
private lemma opNorm_le_of_forall_inner_single_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j : Fin n, |⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ| ≤ M) :
    ‖H‖ ≤ (n : ℝ) ^ 2 * M := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have he1 : ∀ i : Fin n, ‖e i‖ = 1 := fun i ↦ by simp [e]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hexp : ∀ w : EuclideanSpace ℝ (Fin n), w = ∑ j : Fin n, ⟪w, e j⟫_ℝ • e j := fun w ↦ by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, real_inner_comm]
  have hcoord : ∀ j : Fin n, |⟪H v, e j⟫_ℝ| ≤ (n : ℝ) * M * ‖v‖ := fun j ↦ by
    conv_lhs => rw [hexp v]
    rw [map_sum, sum_inner]
    calc |∑ i : Fin n, ⟪H (⟪v, e i⟫_ℝ • e i), e j⟫_ℝ|
        ≤ ∑ i : Fin n, |⟪v, e i⟫_ℝ * ⟪H (e i), e j⟫_ℝ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, inner_smul_left, RCLike.conj_to_real]
      _ ≤ ∑ _i : Fin n, ‖v‖ * M := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          have hvi : |⟪v, e i⟫_ℝ| ≤ ‖v‖ := by
            have hcs := abs_real_inner_le_norm v (e i)
            rwa [he1 i, mul_one] at hcs
          exact mul_le_mul hvi (h i j) (abs_nonneg _) (norm_nonneg _)
      _ = (n : ℝ) * M * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  conv_lhs => rw [hexp (H v)]
  calc ‖∑ j : Fin n, ⟪H v, e j⟫_ℝ • e j‖
      ≤ ∑ j : Fin n, ‖⟪H v, e j⟫_ℝ • e j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (n : ℝ) * M * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, he1 j, mul_one]
        exact hcoord j
    _ = (n : ℝ) ^ 2 * M * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma norm_fderiv_le_of_lipschitzOnWith {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S)
    {g : E → F} {K : ℝ≥0} (hg : LipschitzOnWith K g S) {x : E} (hx : x ∈ S) :
    ‖fderiv ℝ g x‖ ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ g x
  · refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
    have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • v) - g x))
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

private lemma eLpNorm_comp_ne_top_of_map_le_smul {α β F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β}
    {p : ℝ≥0∞} {f : α → β} {g : β → F} {c : ℝ} (hc : 0 < c)
    (hf : AEMeasurable f μ) (hmap : μ.map f ≤ (ENNReal.ofReal c)⁻¹ • ν)
    (hg : MemLp g p ν) : eLpNorm (g ∘ f) p μ ≠ ⊤ :=
  ((eLpNorm_comp_le_of_map_le_smul (g := g) hf hmap p).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
      hg.eLpNorm_lt_top)).ne

private lemma lpNorm_comp_le_of_map_le_smul {α β F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β}
    {p : ℝ≥0∞} {f : α → β} {g : β → F} {c : ℝ} (hc : 0 < c)
    (hf : AEMeasurable f μ) (hmap : μ.map f ≤ (ENNReal.ofReal c)⁻¹ • ν)
    (hg : MemLp g p ν) :
    lpNorm (g ∘ f) p μ ≤ c⁻¹ ^ (1 / p).toReal * lpNorm g p ν := by
  have h1 := eLpNorm_comp_le_of_map_le_smul (g := g) hf hmap p
  have hne : (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal * eLpNorm g p ν ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
      hg.eLpNorm_ne_top
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  calc (eLpNorm (g ∘ f) p μ).toReal
      ≤ ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal * eLpNorm g p ν).toReal :=
        ENNReal.toReal_mono hne h1
    _ = c⁻¹ ^ (1 / p).toReal * (eLpNorm g p ν).toReal := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal hc.le]

/-- Generic `Lᵖ` pullback bound for gradients under a `C¹` map with bounded Jacobian and
dominated pushforward measure. -/
private lemma lpNorm_pullback_gradient_le {n : ℕ} {p : ℝ≥0∞}
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (hf_aem : AEMeasurable f (volume.restrict S))
    (hf_L : ∀ y ∈ S, ‖fderiv ℝ f y‖ ≤ L)
    (hmap : (volume.restrict S).map f ≤ (ENNReal.ofReal c)⁻¹ • volume.restrict T)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₁ : AEStronglyMeasurable g₁ (volume.restrict S))
    (hg₂ : MemLp g₂ p (volume.restrict T))
    (hgrad : g₁ =ᵐ[volume.restrict S] fun y ↦ (fderiv ℝ f y).adjoint (g₂ (f y))) :
    lpNorm g₁ p (volume.restrict S) ≤
      L * c⁻¹ ^ (1 / p).toReal * lpNorm g₂ p (volume.restrict T) := by
  have hpt : ∀ᵐ y ∂volume.restrict S, ‖g₁ y‖ ≤ L * ‖g₂ (f y)‖ := by
    filter_upwards [hgrad, ae_restrict_mem hS.measurableSet] with y hy hyS
    rw [hy]
    calc ‖(fderiv ℝ f y).adjoint (g₂ (f y))‖
        ≤ ‖(fderiv ℝ f y).adjoint‖ * ‖g₂ (f y)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f y‖ * ‖g₂ (f y)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ L * ‖g₂ (f y)‖ := mul_le_mul_of_nonneg_right (hf_L y hyS) (norm_nonneg _)
  have hcomp_ne : eLpNorm ((fun x ↦ ‖g₂ x‖) ∘ f) p (volume.restrict S) ≠ ⊤ :=
    eLpNorm_comp_ne_top_of_map_le_smul hc hf_aem hmap hg₂.norm
  have hmono : eLpNorm g₁ p (volume.restrict S) ≤
      ENNReal.ofReal L * eLpNorm ((fun x ↦ ‖g₂ x‖) ∘ f) p (volume.restrict S) := by
    calc eLpNorm g₁ p (volume.restrict S)
        ≤ eLpNorm (fun y ↦ L * ‖g₂ (f y)‖) p (volume.restrict S) :=
          eLpNorm_mono_ae_real hg₁ hpt
      _ = ENNReal.ofReal L * eLpNorm ((fun x ↦ ‖g₂ x‖) ∘ f) p (volume.restrict S) := by
          rw [← Real.eNorm_of_nonneg hL, ← eLpNorm_const_smul]; rfl
  rw [← toReal_eLpNorm]
  calc (eLpNorm g₁ p (volume.restrict S)).toReal
      ≤ (ENNReal.ofReal L * eLpNorm ((fun x ↦ ‖g₂ x‖) ∘ f) p (volume.restrict S)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcomp_ne) hmono
    _ = L * lpNorm ((fun x ↦ ‖g₂ x‖) ∘ f) p (volume.restrict S) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, toReal_eLpNorm]
    _ ≤ L * (c⁻¹ ^ (1 / p).toReal * lpNorm (fun x ↦ ‖g₂ x‖) p (volume.restrict T)) :=
        mul_le_mul_of_nonneg_left (lpNorm_comp_le_of_map_le_smul hc hf_aem hmap hg₂.norm) hL
    _ = L * c⁻¹ ^ (1 / p).toReal * lpNorm g₂ p (volume.restrict T) := by
        rw [← toReal_eLpNorm, eLpNorm_norm _ hg₂.aestronglyMeasurable, toReal_eLpNorm]; ring

/-- Generic `Lᵖ` pullback bound for Hessians under a `C^{1,1}` map with bounded derivative,
Lipschitz derivative, and dominated pushforward measure. -/
private lemma lpNorm_pullback_hessian_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L c : ℝ} {K : ℝ≥0}
    (hL : 0 ≤ L) (hc : 0 < c)
    (hf_aem : AEMeasurable f (volume.restrict S))
    (hf_L : ∀ y ∈ S, ‖fderiv ℝ f y‖ ≤ L)
    (hf_K : LipschitzOnWith K (fderiv ℝ f) S)
    (hmap : (volume.restrict S).map f ≤ (ENNReal.ofReal c)⁻¹ • volume.restrict T)
    {H₁ H₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {G₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hH₁ : AEStronglyMeasurable H₁ (volume.restrict S))
    (hH₂ : MemLp H₂ p (volume.restrict T)) (hG₂ : MemLp G₂ p (volume.restrict T))
    (hhess : ∀ i j : Fin n, ∀ᵐ y ∂volume.restrict S,
      ⟪H₁ y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        ⟪H₂ (f y) (fderiv ℝ f y (EuclideanSpace.single i 1)),
          fderiv ℝ f y (EuclideanSpace.single j 1)⟫_ℝ +
        ⟪G₂ (f y), fderiv ℝ (fderiv ℝ f) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)⟫_ℝ) :
    lpNorm H₁ p (volume.restrict S) ≤
      (n : ℝ) ^ 2 * c⁻¹ ^ (1 / p).toReal *
        (L ^ 2 * lpNorm H₂ p (volume.restrict T) + (K : ℝ) * lpNorm G₂ p (volume.restrict T)) := by
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hpt : ∀ᵐ y ∂volume.restrict S, ‖H₁ y‖ ≤
      (n : ℝ) ^ 2 * (L ^ 2 * ‖H₂ (f y)‖ + (K : ℝ) * ‖G₂ (f y)‖) := by
    filter_upwards [ae_all_iff.2 fun i : Fin n ↦ ae_all_iff.2 fun j : Fin n ↦ hhess i j,
      ae_restrict_mem hS.measurableSet] with y hhy hyS
    refine opNorm_le_of_forall_inner_single_le (by positivity) fun i j ↦ ?_
    rw [hhy i j]
    have hfd2 : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitzOnWith hS hf_K hyS
    have h1 : |⟪H₂ (f y) (fderiv ℝ f y (EuclideanSpace.single i 1)),
        fderiv ℝ f y (EuclideanSpace.single j 1)⟫_ℝ| ≤ L ^ 2 * ‖H₂ (f y)‖ := by
      have hfi : ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖ ≤ L := by
        simpa using ((fderiv ℝ f y).le_opNorm (EuclideanSpace.single i 1)).trans
          (mul_le_mul_of_nonneg_right (hf_L y hyS) (norm_nonneg _))
      have hfj : ‖fderiv ℝ f y (EuclideanSpace.single j 1)‖ ≤ L := by
        simpa using ((fderiv ℝ f y).le_opNorm (EuclideanSpace.single j 1)).trans
          (mul_le_mul_of_nonneg_right (hf_L y hyS) (norm_nonneg _))
      calc _ ≤ ‖H₂ (f y) (fderiv ℝ f y (EuclideanSpace.single i 1))‖ *
              ‖fderiv ℝ f y (EuclideanSpace.single j 1)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖H₂ (f y)‖ * ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖) *
              ‖fderiv ℝ f y (EuclideanSpace.single j 1)‖ := by
            gcongr; exact (H₂ (f y)).le_opNorm _
        _ ≤ (‖H₂ (f y)‖ * L) * L := by gcongr
        _ = L ^ 2 * ‖H₂ (f y)‖ := by ring
    have h2 : |⟪G₂ (f y), fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)⟫_ℝ| ≤ (K : ℝ) * ‖G₂ (f y)‖ := by
      have hfdij : ‖fderiv ℝ (fderiv ℝ f) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ (K : ℝ) := by
        calc _ ≤ ‖fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)‖ *
                ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ *
                ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ *
                ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (fderiv ℝ f) y‖ := by simp
          _ ≤ (K : ℝ) := hfd2
      calc _ ≤ ‖G₂ (f y)‖ * ‖fderiv ℝ (fderiv ℝ f) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖G₂ (f y)‖ * (K : ℝ) := mul_le_mul_of_nonneg_left hfdij (norm_nonneg _)
        _ = (K : ℝ) * ‖G₂ (f y)‖ := mul_comm _ _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hH_ne : eLpNorm ((fun x ↦ ‖H₂ x‖) ∘ f) p (volume.restrict S) ≠ ⊤ :=
    eLpNorm_comp_ne_top_of_map_le_smul hc hf_aem hmap hH₂.norm
  have hG_ne : eLpNorm ((fun x ↦ ‖G₂ x‖) ∘ f) p (volume.restrict S) ≠ ⊤ :=
    eLpNorm_comp_ne_top_of_map_le_smul hc hf_aem hmap hG₂.norm
  have hbound : eLpNorm H₁ p (volume.restrict S) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2) *
        (ENNReal.ofReal (L ^ 2) * eLpNorm ((fun x ↦ ‖H₂ x‖) ∘ f) p (volume.restrict S) +
          ENNReal.ofReal (K : ℝ) * eLpNorm ((fun x ↦ ‖G₂ x‖) ∘ f) p (volume.restrict S)) := by
    calc eLpNorm H₁ p (volume.restrict S)
        ≤ eLpNorm (fun y ↦ (n : ℝ) ^ 2 * (L ^ 2 * ‖H₂ (f y)‖ + (K : ℝ) * ‖G₂ (f y)‖)) p
            (volume.restrict S) := eLpNorm_mono_ae_real hH₁ hpt
      _ = ENNReal.ofReal ((n : ℝ) ^ 2) *
            eLpNorm (fun y ↦ L ^ 2 * ‖H₂ (f y)‖ + (K : ℝ) * ‖G₂ (f y)‖) p
              (volume.restrict S) := by
          rw [← Real.eNorm_of_nonneg (sq_nonneg _), ← eLpNorm_const_smul]; rfl
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) *
            (eLpNorm (fun y ↦ L ^ 2 * ‖H₂ (f y)‖) p (volume.restrict S) +
              eLpNorm (fun y ↦ (K : ℝ) * ‖G₂ (f y)‖) p (volume.restrict S)) := by
          gcongr; exact eLpNorm_add_le (Fact.out : 1 ≤ p)
      _ = _ := by
          congr 1
          rw [← Real.eNorm_of_nonneg (sq_nonneg L), ← Real.eNorm_of_nonneg hK0,
            ← eLpNorm_const_smul, ← eLpNorm_const_smul]
          rfl
  have hne_sum : ENNReal.ofReal (L ^ 2) * eLpNorm ((fun x ↦ ‖H₂ x‖) ∘ f) p (volume.restrict S) +
      ENNReal.ofReal (K : ℝ) * eLpNorm ((fun x ↦ ‖G₂ x‖) ∘ f) p (volume.restrict S) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH_ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_ne⟩
  have hH_le : lpNorm ((fun x ↦ ‖H₂ x‖) ∘ f) p (volume.restrict S) ≤
      c⁻¹ ^ (1 / p).toReal * lpNorm H₂ p (volume.restrict T) := by
    refine (lpNorm_comp_le_of_map_le_smul hc hf_aem hmap hH₂.norm).trans_eq ?_
    rw [← toReal_eLpNorm, eLpNorm_norm _ hH₂.aestronglyMeasurable, toReal_eLpNorm]
  have hG_le : lpNorm ((fun x ↦ ‖G₂ x‖) ∘ f) p (volume.restrict S) ≤
      c⁻¹ ^ (1 / p).toReal * lpNorm G₂ p (volume.restrict T) := by
    refine (lpNorm_comp_le_of_map_le_smul hc hf_aem hmap hG₂.norm).trans_eq ?_
    rw [← toReal_eLpNorm, eLpNorm_norm _ hG₂.aestronglyMeasurable, toReal_eLpNorm]
  rw [← toReal_eLpNorm]
  calc (eLpNorm H₁ p (volume.restrict S)).toReal
      ≤ (ENNReal.ofReal ((n : ℝ) ^ 2) *
          (ENNReal.ofReal (L ^ 2) * eLpNorm ((fun x ↦ ‖H₂ x‖) ∘ f) p (volume.restrict S) +
            ENNReal.ofReal (K : ℝ) * eLpNorm ((fun x ↦ ‖G₂ x‖) ∘ f) p
              (volume.restrict S))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_sum) hbound
    _ = (n : ℝ) ^ 2 *
          (L ^ 2 * lpNorm ((fun x ↦ ‖H₂ x‖) ∘ f) p (volume.restrict S) +
            (K : ℝ) * lpNorm ((fun x ↦ ‖G₂ x‖) ∘ f) p (volume.restrict S)) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH_ne)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_ne),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg L),
          ENNReal.toReal_ofReal hK0, toReal_eLpNorm, toReal_eLpNorm]
    _ ≤ (n : ℝ) ^ 2 *
          (L ^ 2 * (c⁻¹ ^ (1 / p).toReal * lpNorm H₂ p (volume.restrict T)) +
            (K : ℝ) * (c⁻¹ ^ (1 / p).toReal * lpNorm G₂ p (volume.restrict T))) := by gcongr
    _ = _ := by ring

/-- Forward and reverse component `Lᵖ` bounds for pulling `u ∈ W^{2,p}(Ω)` back to `ch.flatSlice`
via a `C^{1,1}` boundary-flattening chart `ch`. -/
theorem c11Chart_pullback_wkp2_bounds {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p 2,
      ((Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
        fun y ↦ Wkp.value 2 u (ch.Ψ y)) ∧
      ‖Wkp.value 2 v‖ ≤ ch.c⁻¹ ^ (1 / p).toReal * ‖Wkp.value 2 u‖ ∧
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ ≤
        ch.L * ch.c⁻¹ ^ (1 / p).toReal * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ∧
      ‖Wkp.iteratedGradient 1 v‖ ≤
        (n : ℝ) ^ 2 * ch.c⁻¹ ^ (1 / p).toReal *
          (ch.L ^ 2 * ‖Wkp.iteratedGradient 1 u‖ +
            (ch.K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) ∧
      ∀ (B : Opens (EuclideanSpace ℝ (Fin n))),
        (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ ch.V →
        let S : Set (EuclideanSpace ℝ (Fin n)) := (Omega : Set _) ∩ (ch.U ∩ ch.Φ ⁻¹' B)
        let T : Set (EuclideanSpace ℝ (Fin n)) := (upperHalfSpace hn : Set _) ∩ B
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict S) ≤
          ch.L * ch.c⁻¹ ^ (1 / p).toReal *
            lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)) p (volume.restrict T) ∧
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict S) ≤
          (n : ℝ) ^ 2 * ch.c⁻¹ ^ (1 / p).toReal *
            (ch.L ^ 2 * lpNorm (Wkp.iteratedGradient 1 v) p (volume.restrict T) +
              (ch.K : ℝ) *
                lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)) p (volume.restrict T)) := by
  have hdom : ch.domainSlice ≤ Omega := inf_le_left
  let u_dom := Wkp.restrictL hdom 2 u
  have hlo : Wkp.lowerOrder 1 u_dom = Wkp.restrictL hdom 1 (Wkp.lowerOrder 1 u) :=
    Wkp.lowerOrder_restrictL hdom 1 u
  have hΨ_cd : ContDiffOn ℝ 1 ch.Ψ ch.flatSlice := ch.contDiffOn_Ψ.mono inf_le_right
  have hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
  have hΨ_L : ∀ y ∈ (ch.flatSlice : Set _), ‖fderiv ℝ ch.Ψ y‖ ≤ ch.L :=
    fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2
  have hΨ_det : ∀ y ∈ (ch.flatSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Ψ y).det| :=
    fun y hy ↦ ch.le_abs_det_Ψ y hy.2
  have hΨ_K : LipschitzOnWith ch.K (fderiv ℝ ch.Ψ) ch.flatSlice :=
    ch.lipschitz_fderiv_Ψ.mono inf_le_right
  obtain ⟨v, -, hv_val, hv_grad, hv_hess, -⟩ :=
    exists_wkp2_comp_c11 hp hp_top hΨ_cd hΨ_inj ch.mapsTo_Ψ_slice ch.L_pos.le hΨ_L
      ch.c_pos hΨ_det hΨ_K u_dom
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      (hΨ_cd.differentiableOn one_ne_zero) hΨ_inj ch.mapsTo_Ψ_slice ch.c_pos hΨ_det
  have hΨ_aem : AEMeasurable ch.Ψ (volume.restrict (ch.flatSlice : Set _)) :=
    hΨ_cd.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous hΨ_aem
      (Measure.absolutelyContinuous_of_le_smul hmapΨ) hP
  have hv_u : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y) := by
    filter_upwards [hv_val, haeΨ (Wkp.value_restrictL_ae hdom 2 u)] with y h1 h2
    exact h1.trans h2
  have hdom_le : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (ch.domainSlice : Set (EuclideanSpace ℝ (Fin n))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hdom) le_rfl
  have hfac_nn : 0 ≤ ch.c⁻¹ ^ (1 / p).toReal := Real.rpow_nonneg (inv_nonneg.2 ch.c_pos.le) _
  have hv_norm : ‖Wkp.value 2 v‖ ≤ ch.c⁻¹ ^ (1 / p).toReal * ‖Wkp.value 2 u‖ := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hv_val]
    have h1 := lpNorm_comp_le_of_map_le_smul ch.c_pos hΨ_aem hmapΨ (Lp.memLp (Wkp.value 2 u_dom))
    have h2 : lpNorm (Wkp.value 2 u_dom) p (volume.restrict ch.domainSlice) ≤ ‖Wkp.value 2 u‖ :=
      lpNorm_le_norm_of_ae_eq_of_le hdom_le (Wkp.value_restrictL_ae hdom 2 u)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hfac_nn)
  have hgrad_dom : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_dom)) p
      (volume.restrict ch.domainSlice) ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ :=
    lpNorm_le_norm_of_ae_eq_of_le hdom_le
      (hlo ▸ Wkp.iteratedGradient_restrictL_ae hdom 0 (Wkp.lowerOrder 1 u))
  have hhess_dom : lpNorm (Wkp.iteratedGradient 1 u_dom) p (volume.restrict ch.domainSlice) ≤
      ‖Wkp.iteratedGradient 1 u‖ :=
    lpNorm_le_norm_of_ae_eq_of_le hdom_le (Wkp.iteratedGradient_restrictL_ae hdom 1 u)
  have hvg_norm : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ ≤
      ch.L * ch.c⁻¹ ^ (1 / p).toReal * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
    rw [Lp.norm_def, toReal_eLpNorm]
    refine (lpNorm_pullback_gradient_le ch.flatSlice.isOpen ch.L_pos.le ch.c_pos hΨ_aem hΨ_L
      hmapΨ (Lp.aestronglyMeasurable _) (Lp.memLp _) hv_grad).trans ?_
    have hnn : 0 ≤ ch.L * ch.c⁻¹ ^ (1 / p).toReal := mul_nonneg ch.L_pos.le hfac_nn
    exact mul_le_mul_of_nonneg_left hgrad_dom hnn
  have hvh_norm : ‖Wkp.iteratedGradient 1 v‖ ≤
      (n : ℝ) ^ 2 * ch.c⁻¹ ^ (1 / p).toReal *
        (ch.L ^ 2 * ‖Wkp.iteratedGradient 1 u‖ +
          (ch.K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) := by
    rw [Lp.norm_def, toReal_eLpNorm]
    refine (lpNorm_pullback_hessian_le ch.flatSlice.isOpen ch.L_pos.le ch.c_pos hΨ_aem hΨ_L hΨ_K
      hmapΨ (Lp.aestronglyMeasurable _) (Lp.memLp _) (Lp.memLp _)
      fun i j ↦ hv_hess (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans ?_
    have hK_nn : (0 : ℝ) ≤ (ch.K : ℝ) := ch.K.coe_nonneg
    gcongr
  -- Reverse local bounds: pull `v` back via `ch.Φ` to `ch.domainSlice`; it equals `u_dom`.
  have hΦ_cd : ContDiffOn ℝ 1 ch.Φ ch.domainSlice := ch.contDiffOn_Φ.mono inf_le_right
  have hΦ_inj : InjOn ch.Φ ch.domainSlice := ch.injOn_Φ.mono inf_le_right
  have hΦ_L : ∀ x ∈ (ch.domainSlice : Set _), ‖fderiv ℝ ch.Φ x‖ ≤ ch.L :=
    fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2
  have hΦ_det : ∀ x ∈ (ch.domainSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Φ x).det| :=
    fun x hx ↦ ch.le_abs_det_Φ x hx.2
  have hΦ_K : LipschitzOnWith ch.K (fderiv ℝ ch.Φ) ch.domainSlice :=
    ch.lipschitz_fderiv_Φ.mono inf_le_right
  obtain ⟨u', -, hu'_val, hu'_grad, hu'_hess, -⟩ :=
    exists_wkp2_comp_c11 hp hp_top hΦ_cd hΦ_inj ch.mapsTo_Φ_slice ch.L_pos.le hΦ_L
      ch.c_pos hΦ_det hΦ_K v
  have hmapΦ : (volume.restrict (ch.domainSlice : Set _)).map ch.Φ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.flatSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.domainSlice.isOpen
      (hΦ_cd.differentiableOn one_ne_zero) hΦ_inj ch.mapsTo_Φ_slice ch.c_pos hΦ_det
  have haeΦ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ y ∂volume.restrict ch.flatSlice, P y) →
        ∀ᵐ x ∂volume.restrict ch.domainSlice, P (ch.Φ x) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      (hΦ_cd.continuousOn.aemeasurable ch.domainSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΦ) hP
  have hu'_eq : u' = u_dom := by
    refine Wkp.ext 2 (Lp.ext ?_)
    filter_upwards [hu'_val, haeΦ hv_val, ae_restrict_mem ch.domainSlice.isOpen.measurableSet]
      with x h1 h2 hx
    rw [h1, h2, ch.psi_phi hx.2]
  subst hu'_eq
  refine ⟨v, hv_u, hv_norm, hvg_norm, hvh_norm, fun B hBV ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Omega : Set _) ∩ (ch.U ∩ ch.Φ ⁻¹' B)
  let T : Set (EuclideanSpace ℝ (Fin n)) := (upperHalfSpace hn : Set _) ∩ B
  have hS_sub_dom : S ⊆ (ch.domainSlice : Set _) := fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have hT_sub_flat : T ⊆ (ch.flatSlice : Set _) := fun y hy ↦ ⟨hy.1, hBV hy.2⟩
  have hS_open : IsOpen S :=
    Omega.isOpen.inter (ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen B.isOpen)
  have hmaps_ST : MapsTo ch.Φ S T := fun x hx ↦ ⟨(ch.mapsTo_Φ_slice ⟨hx.1, hx.2.1⟩).1, hx.2.2⟩
  have hmap_ST : (volume.restrict S).map ch.Φ ≤ (ENNReal.ofReal ch.c)⁻¹ • volume.restrict T :=
    map_restrict_le_smul_restrict_of_differentiableOn volume hS_open
      ((hΦ_cd.differentiableOn one_ne_zero).mono hS_sub_dom)
      (hΦ_inj.mono hS_sub_dom) hmaps_ST ch.c_pos (fun x hx ↦ hΦ_det x (hS_sub_dom hx))
  have hΦ_aem_S : AEMeasurable ch.Φ (volume.restrict S) :=
    (hΦ_cd.continuousOn.mono hS_sub_dom).aemeasurable hS_open.measurableSet
  have hS_le_Ω : volume.restrict S ≤ volume.restrict (Omega : Set _) :=
    Measure.restrict_mono (hS_sub_dom.trans (SetLike.coe_subset_coe.mpr hdom)) le_rfl
  have hT_le_flat : volume.restrict T ≤ volume.restrict (ch.flatSlice : Set _) :=
    Measure.restrict_mono hT_sub_flat le_rfl
  refine ⟨?_, ?_⟩
  · exact lpNorm_pullback_gradient_le hS_open ch.L_pos.le ch.c_pos hΦ_aem_S
      (fun x hx ↦ hΦ_L x (hS_sub_dom hx)) hmap_ST
      ((Lp.aestronglyMeasurable _).mono_measure hS_le_Ω)
      ((Lp.memLp _).mono_measure hT_le_flat) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub_dom hu'_grad,
          ae_restrict_of_ae_restrict_of_subset hS_sub_dom
            (hlo ▸ Wkp.iteratedGradient_restrictL_ae hdom 0 (Wkp.lowerOrder 1 u))] with x h1 h2
        rw [← h2, h1])
  · exact lpNorm_pullback_hessian_le hS_open ch.L_pos.le ch.c_pos hΦ_aem_S
      (fun x hx ↦ hΦ_L x (hS_sub_dom hx)) (hΦ_K.mono hS_sub_dom) hmap_ST
      ((Lp.aestronglyMeasurable _).mono_measure hS_le_Ω)
      ((Lp.memLp _).mono_measure hT_le_flat) ((Lp.memLp _).mono_measure hT_le_flat)
      fun i j ↦ by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub_dom
            (Wkp.iteratedGradient_restrictL_ae hdom 1 u),
          ae_restrict_of_ae_restrict_of_subset hS_sub_dom
            (hu'_hess (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))] with x hres hhx
        rw [← hres, hhx]

end FlatCutoffAndC11Bounds

end TauCeti.PDE.DirichletW2p
