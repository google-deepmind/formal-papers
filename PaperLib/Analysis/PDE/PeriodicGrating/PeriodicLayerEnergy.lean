module

public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicLayerCutoff

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Layer Energy Bounds and Weak `H¹` Eigenfunction Realization

Energy estimates for target-value cutoff approximations and weak `H¹` realization of classical
quasi-periodic Dirichlet Helmholtz eigenfunctions in `LayerPeriodicH10`:

1. `PeriodicGrating.planarPartial_layerPeriodicGauge`: `C²` regularity and coordinate partial
   derivative formulas for the periodic gauge transform `layerPeriodicGauge θ κ v`.
2. `PeriodicGrating.layer_energy_cutoff_bound`: uniform-in-`δ` gradient energy bound for the
   target-value cutoff approximation `η_δ(|w|²) |∇w|²` in `layerCell f g Λ`.
3. `PeriodicGrating.exists_layerPeriodicH10_eigenfunction_limit`: given a classical `C²`
   quasi-periodic Dirichlet eigenfunction `v` on `layerStrip f g`, the truncated fields
   `layerTargetCutoff f g (layerPeriodicGauge θ κ v) (1 / (n + 1))` converge in
   `LayerPeriodicH10` to a nonzero element `u` realizing `w = layerPeriodicGauge θ κ v` in `L²`
   and satisfying the weak Laplacian identity against every smooth `Λ`-periodic collar-vanishing
   test function.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Gauge Partial Derivatives and Cutoff Energy Estimate -/

private def planarCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma mem_layerStrip_of_mem_layerCell {f g : ℝ → ℝ} {Λ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ layerCell f g Λ) : p ∈ layerStrip f g := by
  rw [mem_layerCell_iff] at hp
  exact (mem_layerStrip_iff f g p).mpr ⟨hp.2.2.1, hp.2.2.2⟩

private lemma isOpen_layerStrip_inter_preimage {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {β : Type*} [TopologicalSpace β] {φ : EuclideanSpace ℝ (Fin 2) → β}
    (hφ : ContinuousOn φ (layerStrip f g)) {U : Set β} (hU : IsOpen U) :
    IsOpen {q ∈ layerStrip f g | φ q ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro q ⟨hq_st, hq_U⟩
  have hc : ContinuousAt φ q := hφ.continuousAt ((isOpen_layerStrip hf hg).mem_nhds hq_st)
  exact Filter.inter_mem ((isOpen_layerStrip hf hg).mem_nhds hq_st)
    (hc.preimage_mem_nhds (hU.mem_nhds hq_U))

private lemma planarPartial_mul {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ p)
    (hψ : DifferentiableAt ℝ ψ p) (j : Fin 2) :
    Elasticity.planarPartial j (fun q ↦ φ q * ψ q) p =
      Elasticity.planarPartial j φ p * ψ p + φ p * Elasticity.planarPartial j ψ p := by
  change (fderiv ℝ (φ * ψ) p) (Elasticity.planarBasis j) = _
  rw [(hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv,
    add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← Elasticity.planarPartial_def, ← Elasticity.planarPartial_def]
  ring

private lemma planarPartial_conj {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ p) (j : Fin 2) :
    Elasticity.planarPartial j (fun q ↦ star (φ q)) p = star (Elasticity.planarPartial j φ p) := by
  have hc : HasFDerivAt (fun q ↦ star (φ q))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ φ p)) p :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hφ.hasFDerivAt
  rw [Elasticity.planarPartial_def, hc.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma planarPartial_ofReal {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h p) (j : Fin 2) :
    Elasticity.planarPartial j (fun q ↦ (h q : ℂ)) p =
      (fderiv ℝ h p (Elasticity.planarBasis j) : ℂ) := by
  have hc : HasFDerivAt (fun q ↦ (h q : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ h p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hh.hasFDerivAt
  rw [Elasticity.planarPartial_def, hc.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma fderiv_norm_sq_complex {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hv : DifferentiableAt ℝ v p) (j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ‖v q‖ ^ 2) p ∧
      fderiv ℝ (fun q ↦ ‖v q‖ ^ 2) p (Elasticity.planarBasis j) =
        2 * (star (v p) * Elasticity.planarPartial j v p).re := by
  have heq : (fun q ↦ ‖v q‖ ^ 2) = (fun q ↦ (v q).re ^ 2) + fun q ↦ (v q).im ^ 2 := by
    ext q; simp only [Pi.add_apply]; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hre_hd : HasFDerivAt (fun q ↦ (v q).re) (Complex.reCLM.comp (fderiv ℝ v p)) p :=
    Complex.reCLM.hasFDerivAt.comp p hv.hasFDerivAt
  have him_hd : HasFDerivAt (fun q ↦ (v q).im) (Complex.imCLM.comp (fderiv ℝ v p)) p :=
    Complex.imCLM.hasFDerivAt.comp p hv.hasFDerivAt
  have hsq_hd := (hre_hd.pow 2).add (him_hd.pow 2)
  rw [heq]
  refine ⟨hsq_hd.differentiableAt, ?_⟩
  rw [hsq_hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, ← Elasticity.planarPartial_def,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma planarPartial_eta_norm_sq {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hv : DifferentiableAt ℝ v p) (δ : ℝ) (j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ layerAmplitudeWeight δ (‖v q‖ ^ 2)) p ∧
      Elasticity.planarPartial j (fun q ↦ (layerAmplitudeWeight δ (‖v q‖ ^ 2) : ℂ)) p =
        ((2 * deriv (layerAmplitudeWeight δ) (‖v p‖ ^ 2) *
          (star (v p) * Elasticity.planarPartial j v p).re : ℝ) : ℂ) := by
  obtain ⟨hn_diff, hn_fd⟩ := fderiv_norm_sq_complex hv j
  have hcomp := (hasDerivAt_layerAmplitudeWeight δ (‖v p‖ ^ 2)).comp_hasFDerivAt p
    hn_diff.hasFDerivAt
  rw [← (hasDerivAt_layerAmplitudeWeight δ (‖v p‖ ^ 2)).deriv] at hcomp
  have hcomp' : HasFDerivAt (fun q ↦ layerAmplitudeWeight δ (‖v q‖ ^ 2))
      (deriv (layerAmplitudeWeight δ) (‖v p‖ ^ 2) • fderiv ℝ (fun q ↦ ‖v q‖ ^ 2) p) p := hcomp
  refine ⟨hcomp'.differentiableAt, ?_⟩
  rw [planarPartial_ofReal hcomp'.differentiableAt j, hcomp'.fderiv]
  simp only [smul_apply, smul_eq_mul, hn_fd]
  push_cast; ring

private lemma planarPartial_quasiPeriodic {v : EuclideanSpace ℝ (Fin 2) → ℂ} {Λ : ℝ} {c : ℂ}
    (hv : ∀ p : EuclideanSpace ℝ (Fin 2),
      v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = c * v p)
    (j : Fin 2) {p : EuclideanSpace ℝ (Fin 2)} (hv_diff : DifferentiableAt ℝ v p) :
    Elasticity.planarPartial j v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      c * Elasticity.planarPartial j v p := by
  let shift : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk Λ 0
  have hsh : ∀ q : EuclideanSpace ℝ (Fin 2),
      Elasticity.planarRealVecMk (q 0 + Λ) (q 1) = q + shift := fun q ↦ by
    apply Elasticity.euclideanRealFinTwo_ext <;> simp [shift]
  have hfun : (fun q ↦ v (q + shift)) = fun q ↦ c * v q :=
    funext fun q ↦ by rw [← hsh q, hv q]
  have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := v) shift (x := p)
  have hcm : HasFDerivAt (fun q ↦ c * v q)
      (((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).comp (fderiv ℝ v p)) p :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).hasFDerivAt.comp p hv_diff.hasFDerivAt
  rw [hsh p, Elasticity.planarPartial_def, Elasticity.planarPartial_def]
  change fderiv ℝ v (p + shift) (Elasticity.planarBasis j) = _
  rw [← hf, hfun, hcm.fderiv]
  rfl

/-- `C²` regularity and explicit coordinate partial derivatives for the periodic gauge transform
`layerPeriodicGauge θ κ v`. -/
theorem planarPartial_layerPeriodicGauge {θ κ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsOpen s) (hv : ContDiffOn ℝ 2 v s) :
    ContDiffOn ℝ 2 (layerPeriodicGauge θ κ v) s ∧
      ∀ p ∈ s,
        Elasticity.planarPartial 0 (layerPeriodicGauge θ κ v) p =
          Complex.exp (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ)) *
            (Elasticity.planarPartial 0 v p -
              Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * v p) ∧
        Elasticity.planarPartial 1 (layerPeriodicGauge θ κ v) p =
          Complex.exp (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ)) *
            Elasticity.planarPartial 1 v p := by
  let e : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    Complex.exp (-Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * (planarCoordCLM 0 p : ℂ))
  have he_val : ∀ p, e p = Complex.exp (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ)) :=
    fun p ↦ by
      have hp0 : planarCoordCLM 0 p = p 0 := rfl
      dsimp only [e]
      rw [hp0]
      congr 1; push_cast; ring
  have he_c2 : ContDiff ℝ 2 e :=
    (((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (planarCoordCLM 0).contDiff)).cexp).of_le le_top)
  have hw_eq : layerPeriodicGauge θ κ v = fun p ↦ e p * v p := by
    ext p; rw [layerPeriodicGauge_apply, he_val p]
  refine ⟨by rw [hw_eq]; exact he_c2.contDiffOn.mul hv, fun p hp ↦ ?_⟩
  have hv_d : DifferentiableAt ℝ v p :=
    (hv.contDiffAt (hs.mem_nhds hp)).differentiableAt two_ne_zero
  have he_d : DifferentiableAt ℝ e p := he_c2.differentiable two_ne_zero p
  have he_p : ∀ j : Fin 2, HasDerivAt (fun t : ℝ ↦ e (p + t • Elasticity.planarBasis j))
      (Elasticity.planarPartial j e p) 0 := fun j ↦ by
    have hcurve : HasDerivAt (fun t : ℝ ↦ p + t • Elasticity.planarBasis j)
        (Elasticity.planarBasis j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Elasticity.planarBasis j)).const_add p
    have he_d0 : HasFDerivAt e (fderiv ℝ e p) (p + (0 : ℝ) • Elasticity.planarBasis j) := by
      simpa using he_d.hasFDerivAt
    exact he_d0.comp_hasDerivAt 0 hcurve
  have he_part0 : Elasticity.planarPartial 0 e p =
      -Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * e p := by
    have hval : (fun t : ℝ ↦ e (p + t • Elasticity.planarBasis 0)) =
        fun t : ℝ ↦ Complex.exp (-Complex.I * ((κ * Real.sin θ * (p 0 + t) : ℝ) : ℂ)) := by
      ext t; rw [he_val]; simp [Elasticity.planarBasis_apply]
    have hd : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (-Complex.I * ((κ * Real.sin θ * (p 0 + t) : ℝ) : ℂ)))
        ((-Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) * e p) 0 := by
      have hin : HasDerivAt (fun t : ℝ ↦ -Complex.I * ((κ * Real.sin θ * (p 0 + t) : ℝ) : ℂ))
          (-Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ ((p 0 + t : ℝ) : ℂ)) 1 0 := by
          have ht0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_id (0 : ℝ)).const_add (p 0))
          simpa [Function.comp_def, Complex.ofRealCLM_apply] using ht0
        have hmul : HasDerivAt (fun t : ℝ ↦ (-Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) *
              ((p 0 + t : ℝ) : ℂ)) (-Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) 0 := by
          simpa using ht.const_mul (-Complex.I * ((κ * Real.sin θ : ℝ) : ℂ))
        refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        push_cast; ring
      simpa [he_val p, add_zero, mul_comm] using hin.cexp
    have hp0 := he_p 0
    rw [hval] at hp0
    exact (hp0.unique hd).trans (by ring)
  have he_part1 : Elasticity.planarPartial 1 e p = 0 := by
    have hval : (fun t : ℝ ↦ e (p + t • Elasticity.planarBasis 1)) = fun _ ↦ e p := by
      ext t; rw [he_val, he_val]; simp [Elasticity.planarBasis_apply]
    have hp1 := he_p 1
    rw [hval] at hp1
    exact hp1.unique (hasDerivAt_const 0 (e p))
  rw [hw_eq, planarPartial_mul he_d hv_d 0, planarPartial_mul he_d hv_d 1, he_part0, he_part1,
    he_val p]
  refine ⟨?_, ?_⟩ <;> ring

/-- Uniform-in-`δ` gradient energy bound for the target-value cutoff approximation
`η_δ(|w|²) |∇w|²` on `layerCell f g Λ` for any classical quasi-periodic Dirichlet eigenfunction
`v` with periodic gauge `w = layerPeriodicGauge θ κ v`. -/
theorem layer_energy_cutoff_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ θ κ : ℝ} (hΛ : 0 < Λ) (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ)
    (hfg : ∀ x, f x < g x) {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hv_c2 : ContDiffOn ℝ 2 v (layerStrip f g))
    (hv_cont : ContinuousOn v (closure (layerStrip f g)))
    (hv_bdry : ∀ p ∈ frontier (layerStrip f g), v p = 0)
    (hv_qper : ∀ p : EuclideanSpace ℝ (Fin 2),
      v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ)) * v p)
    (hv_pde : ∀ p ∈ layerStrip f g,
      Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ δ > 0,
      IntegrableOn (fun p ↦ layerAmplitudeWeight δ (‖layerPeriodicGauge θ κ v p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 (layerPeriodicGauge θ κ v) p‖ ^ 2 +
          ‖Elasticity.planarPartial 1 (layerPeriodicGauge θ κ v) p‖ ^ 2))
        (layerCell f g Λ) volume ∧
      ∫ p in layerCell f g Λ, layerAmplitudeWeight δ (‖layerPeriodicGauge θ κ v p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 (layerPeriodicGauge θ κ v) p‖ ^ 2 +
          ‖Elasticity.planarPartial 1 (layerPeriodicGauge θ κ v) p‖ ^ 2) ≤ C_w := by
  let w := layerPeriodicGauge θ κ v
  have he_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))))
  have hw_cont : ContinuousOn w (closure (layerStrip f g)) := by
    simp_rw [w, layerPeriodicGauge_def]
    exact he_cont.continuousOn.mul hv_cont
  have hw_bdry : ∀ p ∈ frontier (layerStrip f g), w p = 0 := fun p hp ↦ by simp [w, hv_bdry p hp]
  have hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p :=
    layerPeriodicGauge_periodic hv_qper
  have hnorm_vw : ∀ p, ‖v p‖ = ‖w p‖ := fun p ↦ by
    have hexp : ‖Complex.exp (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ))‖ = 1 := by
      rw [show (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ)) =
          ((-(κ * Real.sin θ * p 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [w, layerPeriodicGauge_apply, norm_mul, hexp, one_mul]
  have hcl_sub : closure (layerCell f g Λ) ⊆ closure (layerStrip f g) :=
    closure_mono fun _ hp ↦ mem_layerStrip_of_mem_layerCell hp
  have hcell_m := (isOpen_layerCell hf hg Λ).measurableSet
  have hb_c := (isBounded_layerCell hf hg Λ).isCompact_closure
  have hv_sq_int : IntegrableOn (fun p ↦ ‖v p‖ ^ 2) (layerCell f g Λ) volume :=
    ((hv_cont.mono hcl_sub).norm.pow 2).integrableOn_compact hb_c |>.mono_set subset_closure
  have hv_bound : ∀ δ > 0,
      IntegrableOn (fun p ↦ layerAmplitudeWeight δ (‖v p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 v p‖ ^ 2 + ‖Elasticity.planarPartial 1 v p‖ ^ 2))
        (layerCell f g Λ) volume ∧
      ∫ p in layerCell f g Λ, layerAmplitudeWeight δ (‖v p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 v p‖ ^ 2 + ‖Elasticity.planarPartial 1 v p‖ ^ 2) ≤
      κ ^ 2 * ∫ p in layerCell f g Λ, ‖v p‖ ^ 2 := by
    intro δ hδ
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ := fun j ↦
      (layerStrip f g).indicator fun p ↦
        (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) * (star (v p) * Elasticity.planarPartial j v p)
    obtain ⟨δ₀, hδ₀_pos, hcol_w⟩ :=
      exists_layerPeriodic_collar_norm_lt hf hg hf_per hg_per hΛ hfg hw_cont hw_bdry hw_per hδ
    let U_out : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | q 1 < f (q 0) + δ₀ ∨ g (q 0) - δ₀ < q 1}
    have hU_open : IsOpen U_out :=
      (isOpen_lt (planarCoordCLM 1).continuous
        ((hf.comp (planarCoordCLM 0).continuous).add continuous_const)).union
        (isOpen_lt ((hg.comp (planarCoordCLM 0).continuous).sub continuous_const)
          (planarCoordCLM 1).continuous)
    have hU_out_mem : ∀ p ∉ layerStrip f g, p ∈ U_out := fun p hp ↦ by
      simp only [mem_layerStrip_iff, not_and, not_lt] at hp
      by_cases h1 : p 1 ≤ f (p 0)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith [hp (lt_of_not_ge h1)])
    have hU_out_zero : ∀ q ∈ U_out, q ∈ layerStrip f g →
        layerAmplitudeWeight δ (‖v q‖ ^ 2) = 0 ∧
        deriv (layerAmplitudeWeight δ) (‖v q‖ ^ 2) = 0 := fun q hq hs ↦ by
      have hlt := hcol_w q hs (hq.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
      rw [← hnorm_vw q] at hlt
      have hsq : ‖v q‖ ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
      exact ⟨layerAmplitudeWeight_eq_zero hδ hsq.le,
        deriv_layerAmplitudeWeight_eq_zero_of_lt hδ hsq⟩
    have hF_c1 : ∀ j : Fin 2, ContDiff ℝ 1 (F j) := fun j ↦ by
      have hOn : ContDiffOn ℝ 1 (fun p ↦ (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
          (star (v p) * Elasticity.planarPartial j v p)) (layerStrip f g) := by
        have hnsq : ContDiffOn ℝ 2 (fun p ↦ (v p).re ^ 2 + (v p).im ^ 2) (layerStrip f g) :=
          ((Complex.reCLM.contDiff.comp_contDiffOn hv_c2).pow 2).add
            ((Complex.imCLM.contDiff.comp_contDiffOn hv_c2).pow 2)
        have hnsq' : ContDiffOn ℝ 2 (fun p ↦ ‖v p‖ ^ 2) (layerStrip f g) := by
          convert hnsq using 1; ext p; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        have heta : ContDiffOn ℝ 1 (fun p ↦ (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ))
            (layerStrip f g) :=
          (Complex.ofRealCLM.contDiff.comp_contDiffOn
            (((layerAmplitudeWeight_contDiff δ).of_le (by simp)).comp_contDiffOn hnsq')).of_le
            one_le_two
        have hstar : ContDiffOn ℝ 1 (fun p ↦ star (v p)) (layerStrip f g) :=
          (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hv_c2).of_le one_le_two
        have hpart : ContDiffOn ℝ 1 (Elasticity.planarPartial j v) (layerStrip f g) := by
          rw [(isOpen_layerStrip hf hg).contDiffOn_iff]
          intro p hp
          have hcv : ContDiffAt ℝ 2 v p :=
            hv_c2.contDiffAt ((isOpen_layerStrip hf hg).mem_nhds hp)
          exact ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.contDiffAt
            ).comp p (hcv.fderiv_right (by norm_num))
        exact heta.mul (hstar.mul hpart)
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : p ∈ layerStrip f g
      · have hev : F j =ᶠ[𝓝 p] fun q ↦ (layerAmplitudeWeight δ (‖v q‖ ^ 2) : ℂ) *
            (star (v q) * Elasticity.planarPartial j v q) :=
          Filter.eventually_of_mem ((isOpen_layerStrip hf hg).mem_nhds hp) fun q hq ↦
            indicator_of_mem hq _
        exact (hOn.contDiffAt ((isOpen_layerStrip hf hg).mem_nhds hp)).congr_of_eventuallyEq hev
      · have hev : F j =ᶠ[𝓝 p] 0 :=
          Filter.eventually_of_mem (hU_open.mem_nhds (hU_out_mem p hp)) fun q hq ↦ by
            by_cases hs : q ∈ layerStrip f g
            · dsimp only [F]
              rw [indicator_of_mem hs, (hU_out_zero q hq hs).1]
              simp
            · simp [F, indicator_of_notMem hs]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hF0_per : ∀ p : EuclideanSpace ℝ (Fin 2),
        F 0 (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = F 0 p := fun p ↦ by
      have hmem : Elasticity.planarRealVecMk (p 0 + Λ) (p 1) ∈ layerStrip f g ↔
          p ∈ layerStrip f g := by
        simp only [mem_layerStrip_iff, Elasticity.planarRealVecMk_zero_apply,
          Elasticity.planarRealVecMk_one_apply, hf_per (p 0), hg_per (p 0)]
      by_cases hp : p ∈ layerStrip f g
      · rw [show F 0 _ = _ from indicator_of_mem (hmem.mpr hp) _,
          show F 0 p = _ from indicator_of_mem hp _]
        let ζ := Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ))
        have hζ_norm : ‖ζ‖ = 1 := by
          simpa [ζ, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (κ * Real.sin θ * Λ)
        have hζ_mul : star ζ * ζ = 1 := by
          calc star ζ * ζ = (starRingEnd ℂ ζ) * ζ := rfl
            _ = (Complex.normSq ζ : ℂ) := Complex.normSq_eq_conj_mul_self.symm
            _ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.sq_norm]
            _ = 1 := by rw [hζ_norm]; norm_num
        have hv_d : DifferentiableAt ℝ v p :=
          (hv_c2.contDiffAt ((isOpen_layerStrip hf hg).mem_nhds hp)).differentiableAt two_ne_zero
        have hv_sh : v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = ζ * v p := hv_qper p
        have hdv_sh : Elasticity.planarPartial 0 v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
            ζ * Elasticity.planarPartial 0 v p := planarPartial_quasiPeriodic hv_qper 0 hv_d
        have hnorm_sh : ‖v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1))‖ = ‖v p‖ := by
          rw [hv_sh, norm_mul, hζ_norm, one_mul]
        rw [hnorm_sh, hv_sh, hdv_sh, star_mul']
        calc (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
              (star ζ * star (v p) * (ζ * Elasticity.planarPartial 0 v p))
            = (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
                (star (v p) * ((star ζ * ζ) * Elasticity.planarPartial 0 v p)) := by ring
          _ = (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
                (star (v p) * Elasticity.planarPartial 0 v p) := by rw [hζ_mul, one_mul]
      · rw [show F 0 _ = 0 from indicator_of_notMem (mt hmem.mp hp) _,
          show F 0 p = 0 from indicator_of_notMem hp _]
    have hdiv := integral_layerPeriodic_div_eq_zero hf hg hΛ (hF_c1 0) (hF_c1 1) hF0_per
      fun p hp ↦ ⟨indicator_of_notMem hp _, indicator_of_notMem hp _⟩
    have hint_sum : IntegrableOn
        (fun p ↦ Elasticity.planarPartial 0 (F 0) p + Elasticity.planarPartial 1 (F 1) p)
        (layerCell f g Λ) volume := by
      have hc0 : Continuous (Elasticity.planarPartial 0 (F 0)) :=
        (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 0)).continuous.comp
          ((hF_c1 0).continuous_fderiv one_ne_zero)
      have hc1 : Continuous (Elasticity.planarPartial 1 (F 1)) :=
        (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1)).continuous.comp
          ((hF_c1 1).continuous_fderiv one_ne_zero)
      exact (hc0.add hc1).continuousOn.integrableOn_compact hb_c |>.mono_set subset_closure
    have hdiv_re : ∫ p in layerCell f g Λ,
        Complex.reCLM (Elasticity.planarPartial 0 (F 0) p + Elasticity.planarPartial 1 (F 1) p) =
        0 := by
      have h0 := (Complex.reCLM.integral_comp_comm hint_sum).symm
      rw [hdiv, map_zero] at h0
      exact h0.symm
    let g_deriv : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      2 * deriv (layerAmplitudeWeight δ) (‖v p‖ ^ 2) *
        ((star (v p) * Elasticity.planarPartial 0 v p).re ^ 2 +
          (star (v p) * Elasticity.planarPartial 1 v p).re ^ 2)
    let g_grad : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      layerAmplitudeWeight δ (‖v p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 v p‖ ^ 2 + ‖Elasticity.planarPartial 1 v p‖ ^ 2)
    let g_val : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      κ ^ 2 * layerAmplitudeWeight δ (‖v p‖ ^ 2) * ‖v p‖ ^ 2
    have hpt_re : ∀ p ∈ layerCell f g Λ,
        Complex.reCLM (Elasticity.planarPartial 0 (F 0) p + Elasticity.planarPartial 1 (F 1) p) =
          g_deriv p + g_grad p - g_val p := fun p hp ↦ by
      have hp_st := mem_layerStrip_of_mem_layerCell hp
      have hnh : layerStrip f g ∈ 𝓝 p := (isOpen_layerStrip hf hg).mem_nhds hp_st
      have hv_d : DifferentiableAt ℝ v p := (hv_c2.contDiffAt hnh).differentiableAt two_ne_zero
      have hstar_d : DifferentiableAt ℝ (fun q ↦ star (v q)) p :=
        Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp p hv_d
      have hd_j : ∀ j : Fin 2, DifferentiableAt ℝ (Elasticity.planarPartial j v) p := fun j ↦
        ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).differentiableAt.comp p
          (((hv_c2.contDiffAt hnh).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero))
      have hstep : ∀ j : Fin 2, Elasticity.planarPartial j (F j) p =
          ((2 * deriv (layerAmplitudeWeight δ) (‖v p‖ ^ 2) *
            (star (v p) * Elasticity.planarPartial j v p).re : ℝ) : ℂ) *
            (star (v p) * Elasticity.planarPartial j v p) +
          (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
            (star (Elasticity.planarPartial j v p) * Elasticity.planarPartial j v p +
              star (v p) * Elasticity.planarPartial j (Elasticity.planarPartial j v) p) :=
        fun j ↦ by
          have hev : F j =ᶠ[𝓝 p] fun q ↦ (layerAmplitudeWeight δ (‖v q‖ ^ 2) : ℂ) *
              (star (v q) * Elasticity.planarPartial j v q) :=
            Filter.eventually_of_mem hnh fun q hq ↦ indicator_of_mem hq _
          rw [Elasticity.planarPartial_congr_nhds j hev]
          obtain ⟨hn_d, hn_eq⟩ := planarPartial_eta_norm_sq hv_d δ j
          have heta_d : DifferentiableAt ℝ (fun q ↦ (layerAmplitudeWeight δ (‖v q‖ ^ 2) : ℂ)) p :=
            Complex.ofRealCLM.differentiableAt.comp p hn_d
          have hprod_d : DifferentiableAt ℝ (fun q ↦ star (v q) * Elasticity.planarPartial j v q)
              p := hstar_d.mul (hd_j j)
          rw [planarPartial_mul heta_d hprod_d j, hn_eq,
            planarPartial_mul hstar_d (hd_j j) j, planarPartial_conj hv_d j]
      have hlap := hv_pde p hp_st
      rw [Elasticity.planarScalarLaplacian_def] at hlap
      have hlap_eq : Elasticity.planarPartial 0 (Elasticity.planarPartial 0 v) p +
          Elasticity.planarPartial 1 (Elasticity.planarPartial 1 v) p =
          -((κ ^ 2 : ℝ) : ℂ) * v p :=
        (eq_neg_of_add_eq_zero_left hlap).trans (by ring)
      have hsum_eq : Elasticity.planarPartial 0 (F 0) p + Elasticity.planarPartial 1 (F 1) p =
          ((g_deriv p : ℝ) : ℂ) +
          Complex.I * ((2 * deriv (layerAmplitudeWeight δ) (‖v p‖ ^ 2) *
            ((star (v p) * Elasticity.planarPartial 0 v p).re *
              (star (v p) * Elasticity.planarPartial 0 v p).im +
             (star (v p) * Elasticity.planarPartial 1 v p).re *
              (star (v p) * Elasticity.planarPartial 1 v p).im) : ℝ) : ℂ) +
          ((g_grad p : ℝ) : ℂ) - ((g_val p : ℝ) : ℂ) := by
        have hstar_sq : ∀ z : ℂ, star z * z = (‖z‖ ^ 2 : ℂ) := fun z ↦ by
          rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
          apply Complex.ext <;> simp; ring
        have hss : star (v p) * v p = (‖v p‖ ^ 2 : ℂ) := hstar_sq (v p)
        have hs0 : star (Elasticity.planarPartial 0 v p) * Elasticity.planarPartial 0 v p =
            (‖Elasticity.planarPartial 0 v p‖ ^ 2 : ℂ) :=
          hstar_sq (Elasticity.planarPartial 0 v p)
        have hs1 : star (Elasticity.planarPartial 1 v p) * Elasticity.planarPartial 1 v p =
            (‖Elasticity.planarPartial 1 v p‖ ^ 2 : ℂ) :=
          hstar_sq (Elasticity.planarPartial 1 v p)
        rw [hstep 0, hstep 1]
        have hfactor : (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
            (star (Elasticity.planarPartial 0 v p) * Elasticity.planarPartial 0 v p +
              star (v p) * Elasticity.planarPartial 0 (Elasticity.planarPartial 0 v) p) +
            (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
            (star (Elasticity.planarPartial 1 v p) * Elasticity.planarPartial 1 v p +
              star (v p) * Elasticity.planarPartial 1 (Elasticity.planarPartial 1 v) p) =
            (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) *
              ((‖Elasticity.planarPartial 0 v p‖ ^ 2 : ℂ) +
               (‖Elasticity.planarPartial 1 v p‖ ^ 2 : ℂ)) +
            (layerAmplitudeWeight δ (‖v p‖ ^ 2) : ℂ) * (star (v p) *
              (Elasticity.planarPartial 0 (Elasticity.planarPartial 0 v) p +
                Elasticity.planarPartial 1 (Elasticity.planarPartial 1 v) p)) := by
          rw [← hs0, ← hs1]; ring
        rw [add_add_add_comm, hfactor, hlap_eq]
        have hvv : star (v p) * (-((κ ^ 2 : ℝ) : ℂ) * v p) =
            -((κ ^ 2 : ℝ) : ℂ) * (‖v p‖ ^ 2 : ℂ) := by
          rw [← hss]; ring
        have hre_z : ∀ (a : ℝ) (z : ℂ), ((a * z.re : ℝ) : ℂ) * z =
            ((a * z.re ^ 2 : ℝ) : ℂ) + Complex.I * ((a * (z.re * z.im) : ℝ) : ℂ) := by
          intro a z
          calc ((a * z.re : ℝ) : ℂ) * z
              = (a : ℂ) * ((z.re : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I)) := by
                  conv_lhs => rhs; rw [← Complex.re_add_im z]
                  push_cast; ring
            _ = ((a * z.re ^ 2 : ℝ) : ℂ) + Complex.I * ((a * (z.re * z.im) : ℝ) : ℂ) := by
                  push_cast; ring
        rw [hvv, hre_z (2 * deriv (layerAmplitudeWeight δ) (‖v p‖ ^ 2))
            (star (v p) * Elasticity.planarPartial 0 v p),
          hre_z (2 * deriv (layerAmplitudeWeight δ) (‖v p‖ ^ 2))
            (star (v p) * Elasticity.planarPartial 1 v p)]
        dsimp only [g_deriv, g_grad, g_val]
        push_cast; ring
      change (Elasticity.planarPartial 0 (F 0) p + Elasticity.planarPartial 1 (F 1) p).re = _
      rw [hsum_eq]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    have hv_c1_part : ∀ j : Fin 2,
        ContinuousOn (Elasticity.planarPartial j v) (layerStrip f g) := fun j ↦
      (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp_continuousOn
        (hv_c2.continuousOn_fderiv_of_isOpen (isOpen_layerStrip hf hg) one_le_two)
    let G_grad : EuclideanSpace ℝ (Fin 2) → ℝ := (layerStrip f g).indicator g_grad
    let G_deriv : EuclideanSpace ℝ (Fin 2) → ℝ := (layerStrip f g).indicator g_deriv
    have hG_grad_cont : Continuous G_grad := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p ∈ layerStrip f g
      · have hOn : ContinuousOn g_grad (layerStrip f g) :=
          (((layerAmplitudeWeight_contDiff δ).continuous.comp_continuousOn
            ((hv_c2.continuousOn.norm).pow 2)).mul
              (((hv_c1_part 0).norm.pow 2).add ((hv_c1_part 1).norm.pow 2)))
        have hev : G_grad =ᶠ[𝓝 p] g_grad :=
          Filter.eventually_of_mem ((isOpen_layerStrip hf hg).mem_nhds hp) fun q hq ↦
            indicator_of_mem hq _
        exact (hOn.continuousAt ((isOpen_layerStrip hf hg).mem_nhds hp)).congr_of_eventuallyEq hev
      · have hev : G_grad =ᶠ[𝓝 p] 0 :=
          Filter.eventually_of_mem (hU_open.mem_nhds (hU_out_mem p hp)) fun q hq ↦ by
            by_cases hs : q ∈ layerStrip f g
            · dsimp only [G_grad, g_grad]
              rw [indicator_of_mem hs, (hU_out_zero q hq hs).1]
              simp
            · simp [G_grad, indicator_of_notMem hs]
        exact continuousAt_const.congr_of_eventuallyEq hev
    have hG_deriv_cont : Continuous G_deriv := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p ∈ layerStrip f g
      · have hOn : ContinuousOn g_deriv (layerStrip f g) := by
          have hd_eta : ContinuousOn (fun q ↦ deriv (layerAmplitudeWeight δ) (‖v q‖ ^ 2))
              (layerStrip f g) :=
            ((layerAmplitudeWeight_contDiff δ).continuous_deriv (by simp)).comp_continuousOn
              ((hv_c2.continuousOn.norm).pow 2)
          have hre0 : ContinuousOn
              (fun q ↦ (star (v q) * Elasticity.planarPartial 0 v q).re ^ 2) (layerStrip f g) :=
            ((Complex.reCLM.continuous.comp_continuousOn
              ((Complex.conjCLE.continuous.comp_continuousOn hv_c2.continuousOn).mul
                (hv_c1_part 0))).pow 2)
          have hre1 : ContinuousOn
              (fun q ↦ (star (v q) * Elasticity.planarPartial 1 v q).re ^ 2) (layerStrip f g) :=
            ((Complex.reCLM.continuous.comp_continuousOn
              ((Complex.conjCLE.continuous.comp_continuousOn hv_c2.continuousOn).mul
                (hv_c1_part 1))).pow 2)
          exact (continuousOn_const.mul hd_eta).mul (hre0.add hre1)
        have hev : G_deriv =ᶠ[𝓝 p] g_deriv :=
          Filter.eventually_of_mem ((isOpen_layerStrip hf hg).mem_nhds hp) fun q hq ↦
            indicator_of_mem hq _
        exact (hOn.continuousAt ((isOpen_layerStrip hf hg).mem_nhds hp)).congr_of_eventuallyEq hev
      · have hev : G_deriv =ᶠ[𝓝 p] 0 :=
          Filter.eventually_of_mem (hU_open.mem_nhds (hU_out_mem p hp)) fun q hq ↦ by
            by_cases hs : q ∈ layerStrip f g
            · dsimp only [G_deriv, g_deriv]
              rw [indicator_of_mem hs, (hU_out_zero q hq hs).2]
              simp
            · simp [G_deriv, indicator_of_notMem hs]
        exact continuousAt_const.congr_of_eventuallyEq hev
    have hg_g_int : IntegrableOn g_grad (layerCell f g Λ) volume :=
      (hG_grad_cont.continuousOn.integrableOn_compact hb_c |>.mono_set subset_closure).congr_fun
        (fun p hp ↦ indicator_of_mem (mem_layerStrip_of_mem_layerCell hp) _) hcell_m
    have hg_d_int : IntegrableOn g_deriv (layerCell f g Λ) volume :=
      (hG_deriv_cont.continuousOn.integrableOn_compact hb_c |>.mono_set subset_closure).congr_fun
        (fun p hp ↦ indicator_of_mem (mem_layerStrip_of_mem_layerCell hp) _) hcell_m
    have hg_v_int : IntegrableOn g_val (layerCell f g Λ) volume := by
      have hc : ContinuousOn g_val (closure (layerCell f g Λ)) :=
        (continuousOn_const.mul ((layerAmplitudeWeight_contDiff δ).continuous.comp_continuousOn
          ((hv_cont.mono hcl_sub).norm.pow 2))).mul ((hv_cont.mono hcl_sub).norm.pow 2)
      exact hc.integrableOn_compact hb_c |>.mono_set subset_closure
    refine ⟨hg_g_int, ?_⟩
    have hsum_int : ∫ p in layerCell f g Λ, (g_deriv p + g_grad p - g_val p) = 0 := by
      rw [← setIntegral_congr_fun hcell_m hpt_re, hdiv_re]
    have hsum2 : ∫ p in layerCell f g Λ, (g_deriv + g_grad) p - g_val p = 0 := hsum_int
    have hadd_eq : ∫ p in layerCell f g Λ, (g_deriv + g_grad) p =
        (∫ p in layerCell f g Λ, g_deriv p) + ∫ p in layerCell f g Λ, g_grad p :=
      integral_add hg_d_int hg_g_int
    rw [integral_sub (hg_d_int.add hg_g_int) hg_v_int, hadd_eq] at hsum2
    have hd_nonneg : 0 ≤ ∫ p in layerCell f g Λ, g_deriv p :=
      setIntegral_nonneg hcell_m fun p _ ↦
        mul_nonneg (mul_nonneg zero_le_two (deriv_layerAmplitudeWeight_nonneg δ (‖v p‖ ^ 2)))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hv_le : ∫ p in layerCell f g Λ, g_val p ≤
        κ ^ 2 * ∫ p in layerCell f g Λ, ‖v p‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hg_v_int (hv_sq_int.const_mul (κ ^ 2)) hcell_m fun p _ ↦ ?_
      dsimp only [g_val]
      have h1 : layerAmplitudeWeight δ (‖v p‖ ^ 2) * ‖v p‖ ^ 2 ≤ 1 * ‖v p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (layerAmplitudeWeight_le_one _ _) (sq_nonneg _)
      calc κ ^ 2 * layerAmplitudeWeight δ (‖v p‖ ^ 2) * ‖v p‖ ^ 2
          = κ ^ 2 * (layerAmplitudeWeight δ (‖v p‖ ^ 2) * ‖v p‖ ^ 2) := by ring
        _ ≤ κ ^ 2 * (1 * ‖v p‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = κ ^ 2 * ‖v p‖ ^ 2 := by ring
    linarith
  obtain ⟨hw_c2, hw_part⟩ := planarPartial_layerPeriodicGauge (isOpen_layerStrip hf hg) hv_c2
  have hw_c1_part : ∀ j : Fin 2, ContinuousOn (Elasticity.planarPartial j w) (layerCell f g Λ) :=
    fun j ↦ ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp_continuousOn
      (hw_c2.continuousOn_fderiv_of_isOpen (isOpen_layerStrip hf hg) one_le_two)).mono
      fun _ hp ↦ mem_layerStrip_of_mem_layerCell hp
  refine ⟨4 * κ ^ 2 * ∫ p in layerCell f g Λ, ‖v p‖ ^ 2,
    mul_nonneg (by positivity) (setIntegral_nonneg hcell_m fun _ _ ↦ sq_nonneg _),
    fun δ hδ ↦ ?_⟩
  obtain ⟨hg_v_int, hg_v_le⟩ := hv_bound δ hδ
  have hpt_le : ∀ p ∈ layerCell f g Λ,
      layerAmplitudeWeight δ (‖w p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 w p‖ ^ 2 + ‖Elasticity.planarPartial 1 w p‖ ^ 2) ≤
      2 * (layerAmplitudeWeight δ (‖v p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 v p‖ ^ 2 + ‖Elasticity.planarPartial 1 v p‖ ^ 2)) +
      2 * κ ^ 2 * ‖v p‖ ^ 2 := fun p hp ↦ by
    obtain ⟨hp0, hp1⟩ := hw_part p (mem_layerStrip_of_mem_layerCell hp)
    have hexp : ‖Complex.exp (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ))‖ = 1 := by
      rw [show (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ)) =
          ((-(κ * Real.sin θ * p 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hnorm1 : ‖Elasticity.planarPartial 1 w p‖ ^ 2 = ‖Elasticity.planarPartial 1 v p‖ ^ 2 := by
      rw [hp1, norm_mul, hexp, one_mul]
    have hnorm0 : ‖Elasticity.planarPartial 0 w p‖ ^ 2 ≤
        2 * ‖Elasticity.planarPartial 0 v p‖ ^ 2 + 2 * κ ^ 2 * ‖v p‖ ^ 2 := by
      rw [hp0, norm_mul, hexp, one_mul]
      have htri : ‖Elasticity.planarPartial 0 v p -
          Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * v p‖ ≤
          ‖Elasticity.planarPartial 0 v p‖ + |κ| * ‖v p‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_sin_le_one θ)) (norm_nonneg _)
      have hsq : ‖Elasticity.planarPartial 0 v p -
          Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * v p‖ ^ 2 ≤
          (‖Elasticity.planarPartial 0 v p‖ + |κ| * ‖v p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖Elasticity.planarPartial 0 v p‖ + |κ| * ‖v p‖) ^ 2 ≤
          2 * ‖Elasticity.planarPartial 0 v p‖ ^ 2 + 2 * κ ^ 2 * ‖v p‖ ^ 2 := by
        have hk : |κ| ^ 2 = κ ^ 2 := sq_abs κ
        nlinarith [sq_nonneg (‖Elasticity.planarPartial 0 v p‖ - |κ| * ‖v p‖)]
      exact hsq.trans h2
    have heta_eq : layerAmplitudeWeight δ (‖w p‖ ^ 2) =
        layerAmplitudeWeight δ (‖v p‖ ^ 2) := by
      rw [← hnorm_vw p]
    have heta_nn : 0 ≤ layerAmplitudeWeight δ (‖v p‖ ^ 2) := layerAmplitudeWeight_nonneg δ _
    have heta_1 : layerAmplitudeWeight δ (‖v p‖ ^ 2) ≤ 1 := layerAmplitudeWeight_le_one δ _
    rw [heta_eq, hnorm1]
    have hmul : layerAmplitudeWeight δ (‖v p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 w p‖ ^ 2 + ‖Elasticity.planarPartial 1 v p‖ ^ 2) ≤
        layerAmplitudeWeight δ (‖v p‖ ^ 2) *
          (2 * ‖Elasticity.planarPartial 0 v p‖ ^ 2 + 2 * κ ^ 2 * ‖v p‖ ^ 2 +
            ‖Elasticity.planarPartial 1 v p‖ ^ 2) := by
      gcongr
    have hle_rhs : layerAmplitudeWeight δ (‖v p‖ ^ 2) *
        (2 * ‖Elasticity.planarPartial 0 v p‖ ^ 2 + 2 * κ ^ 2 * ‖v p‖ ^ 2 +
          ‖Elasticity.planarPartial 1 v p‖ ^ 2) ≤
        2 * (layerAmplitudeWeight δ (‖v p‖ ^ 2) *
          (‖Elasticity.planarPartial 0 v p‖ ^ 2 + ‖Elasticity.planarPartial 1 v p‖ ^ 2)) +
        2 * κ ^ 2 * ‖v p‖ ^ 2 := by
      have hnon : 0 ≤ layerAmplitudeWeight δ (‖v p‖ ^ 2) * ‖Elasticity.planarPartial 1 v p‖ ^ 2 :=
        mul_nonneg heta_nn (sq_nonneg _)
      have hk1 : layerAmplitudeWeight δ (‖v p‖ ^ 2) * (2 * κ ^ 2 * ‖v p‖ ^ 2) ≤
          2 * κ ^ 2 * ‖v p‖ ^ 2 :=
        mul_le_of_le_one_left (by positivity) heta_1
      linarith
    exact hmul.trans hle_rhs
  have hw_dom_int : IntegrableOn (fun p ↦ 2 * (layerAmplitudeWeight δ (‖v p‖ ^ 2) *
      (‖Elasticity.planarPartial 0 v p‖ ^ 2 + ‖Elasticity.planarPartial 1 v p‖ ^ 2)) +
      2 * κ ^ 2 * ‖v p‖ ^ 2) (layerCell f g Λ) volume :=
    (hg_v_int.const_mul 2).add (hv_sq_int.const_mul (2 * κ ^ 2))
  have hw_meas : AEStronglyMeasurable (fun p ↦ layerAmplitudeWeight δ (‖w p‖ ^ 2) *
      (‖Elasticity.planarPartial 0 w p‖ ^ 2 + ‖Elasticity.planarPartial 1 w p‖ ^ 2))
      (volume.restrict (layerCell f g Λ)) := by
    have hc : ContinuousOn (fun p ↦ layerAmplitudeWeight δ (‖w p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 w p‖ ^ 2 + ‖Elasticity.planarPartial 1 w p‖ ^ 2))
        (layerCell f g Λ) :=
      ((layerAmplitudeWeight_contDiff δ).continuous.comp_continuousOn
        ((hw_cont.mono (subset_trans (fun _ hp ↦ mem_layerStrip_of_mem_layerCell hp)
          subset_closure)).norm.pow 2)).mul (((hw_c1_part 0).norm.pow 2).add
          ((hw_c1_part 1).norm.pow 2))
    exact hc.aestronglyMeasurable hcell_m
  have hw_int : IntegrableOn (fun p ↦ layerAmplitudeWeight δ (‖w p‖ ^ 2) *
      (‖Elasticity.planarPartial 0 w p‖ ^ 2 + ‖Elasticity.planarPartial 1 w p‖ ^ 2))
      (layerCell f g Λ) volume := by
    refine hw_dom_int.mono' hw_meas ?_
    filter_upwards [ae_restrict_mem hcell_m] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (layerAmplitudeWeight_nonneg δ _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
    exact hpt_le p hp
  refine ⟨hw_int, ?_⟩
  have hmono := setIntegral_mono_on hw_int hw_dom_int hcell_m hpt_le
  rw [integral_add (hg_v_int.const_mul 2) (hv_sq_int.const_mul (2 * κ ^ 2)),
    integral_const_mul, integral_const_mul] at hmono
  linarith

/-! ### 2. Weak `H¹` Realization of Classical Quasi-Periodic Eigenfunctions -/

private lemma closure_layerCell_subset_closure_layerStrip (f g : ℝ → ℝ) (Λ : ℝ) :
    closure (layerCell f g Λ) ⊆ closure (layerStrip f g) :=
  closure_mono fun _ hp ↦ mem_layerStrip_of_mem_layerCell hp

private lemma layerCutoff_valL_tendsto {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw_cont : ContinuousOn w (closure (layerStrip f g)))
    (hmem : ∀ n : ℕ, ∃ h1 : ContDiff ℝ 1 (layerTargetCutoff f g w (1 / ((n : ℝ) + 1))),
      ofContDiffLayerCell hf hg Λ h1 ∈ layerPeriodicH10Submodule hf hg Λ)
    (hw_memLp : MemLp w 2
      (volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))))) :
    Tendsto (fun n : ℕ ↦
        layerPeriodicValL hf hg Λ ⟨_, (hmem n).choose_spec⟩)
      atTop (𝓝 (hw_memLp.toLp w)) := by
  let L_val := hw_memLp.toLp w
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let wn : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun n ↦ layerTargetCutoff f g w (δ n)
  let un : ℕ → LayerPeriodicH10 hf hg Λ := fun n ↦ ⟨_, (hmem n).choose_spec⟩
  have hbound_int : Integrable (fun p ↦ ‖w p‖ ^ 2) (volume.restrict (layerCell f g Λ)) :=
    ((hw_cont.mono (closure_layerCell_subset_closure_layerStrip f g Λ)).norm.pow 2
      |>.integrableOn_compact (isBounded_layerCell hf hg Λ).isCompact_closure).mono_set
      subset_closure
  have hnorm_sq : ∀ n, ‖layerPeriodicValL hf hg Λ (un n) - L_val‖ ^ 2 =
      ∫ p in layerCell f g Λ, ‖wn n p - w p‖ ^ 2 := fun n ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ p, ‖((layerPeriodicValL hf hg Λ (un n) - L_val : Lp ℂ 2 _) :
        EuclideanSpace ℝ (Fin 2) → ℂ) p‖ ^ 2
        ∂volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) =
        ∫ p, ‖wn n p - w p‖ ^ 2
        ∂volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (layerPeriodicValL hf hg Λ (un n)) L_val,
        layerPeriodicValL_ofContDiffLayerCell_ae hf hg Λ (hmem n).choose (hmem n).choose_spec,
        hw_memLp.coeFn_toLp] with p hsub hv1 hv2
      have hv1' : (layerPeriodicValL hf hg Λ (un n) :
          EuclideanSpace ℝ (Fin 2) → ℂ) p = wn n p := hv1
      have hsub' : ((layerPeriodicValL hf hg Λ (un n) - L_val : Lp ℂ 2 _) :
          EuclideanSpace ℝ (Fin 2) → ℂ) p = _ := hsub
      rw [hsub', Pi.sub_apply, hv1', hv2]
    change ∫ p, ‖((layerPeriodicValL hf hg Λ (un n) - L_val : Lp ℂ 2 _) :
        EuclideanSpace ℝ (Fin 2) → ℂ) p‖ ^ 2
        ∂volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) = _
    rw [hcongr, coe_layerCellOpens]
  have hsq_lim : Tendsto (fun n ↦ ‖layerPeriodicValL hf hg Λ (un n) - L_val‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    rw [← show ∫ _ in layerCell f g Λ, (0 : ℝ) = 0 from integral_zero _ _]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖w p‖ ^ 2)
      (fun n ↦ (((((hmem n).choose.continuous.continuousOn).sub
        (hw_cont.mono (subset_closure.trans
          (closure_layerCell_subset_closure_layerStrip f g Λ)))).norm).pow
            2).aestronglyMeasurable (isOpen_layerCell hf hg Λ).measurableSet)
      hbound_int
      (fun n ↦ by
        filter_upwards [ae_restrict_mem (isOpen_layerCell hf hg Λ).measurableSet] with p hp
        have hmem_st := mem_layerStrip_of_mem_layerCell hp
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hdiff : wn n p - w p =
            ((layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) - 1 : ℝ) : ℂ) * w p := by
          simp only [wn, layerTargetCutoff_of_mem _ _ hmem_st, Complex.ofReal_sub,
            Complex.ofReal_one]
          ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have hab : |layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [layerAmplitudeWeight_nonneg (δ n) (‖w p‖ ^ 2)],
            by linarith [layerAmplitudeWeight_le_one (δ n) (‖w p‖ ^ 2)]⟩
        have hsq1 : |layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) - 1| ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hab 2; simpa using this
        exact mul_le_of_le_one_left (sq_nonneg _) hsq1)
      (by
        filter_upwards [ae_restrict_mem (isOpen_layerCell hf hg Λ).measurableSet] with p hp
        have hmem_st := mem_layerStrip_of_mem_layerCell hp
        by_cases hwp : w p = 0
        · simp [wn, layerTargetCutoff_of_mem _ _ hmem_st, hwp]
        · have htend := layerAmplitudeWeight_tendsto_one (sq_pos_of_pos (norm_pos_iff.mpr hwp))
          have hfun : (fun n ↦ ‖wn n p - w p‖ ^ 2) =
              fun n ↦ (layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) - 1) ^ 2 * ‖w p‖ ^ 2 := by
            ext n
            have hdiff : wn n p - w p =
                ((layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) - 1 : ℝ) : ℂ) * w p := by
              simp only [wn, layerTargetCutoff_of_mem _ _ hmem_st, Complex.ofReal_sub,
                Complex.ofReal_one]
              ring
            rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hfun]
          have htend' : Tendsto (fun n ↦ layerAmplitudeWeight (δ n) (‖w p‖ ^ 2)) atTop (𝓝 1) :=
            htend
          simpa using ((htend'.sub_const 1).pow 2).mul_const (‖w p‖ ^ 2))
  have hnorm_lim : Tendsto (fun n ↦ ‖layerPeriodicValL hf hg Λ (un n) - L_val‖) atTop (𝓝 0) := by
    simpa using hsq_lim.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

private lemma layerCutoff_partialL_tendsto {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} {w : EuclideanSpace ℝ (Fin 2) → ℂ} (hw_c2 : ContDiffOn ℝ 2 w (layerStrip f g))
    (hw_cont : ContinuousOn w (closure (layerStrip f g))) {C_w : ℝ}
    (hw_bound : ∀ δ > 0,
      IntegrableOn (fun p ↦ layerAmplitudeWeight δ (‖w p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 w p‖ ^ 2 + ‖Elasticity.planarPartial 1 w p‖ ^ 2))
        (layerCell f g Λ) volume ∧
      ∫ p in layerCell f g Λ, layerAmplitudeWeight δ (‖w p‖ ^ 2) *
        (‖Elasticity.planarPartial 0 w p‖ ^ 2 + ‖Elasticity.planarPartial 1 w p‖ ^ 2) ≤ C_w)
    (hmem : ∀ n : ℕ, ∃ h1 : ContDiff ℝ 1 (layerTargetCutoff f g w (1 / ((n : ℝ) + 1))),
      ofContDiffLayerCell hf hg Λ h1 ∈ layerPeriodicH10Submodule hf hg Λ)
    (j : Fin 2) :
    ∃ L_part : Lp ℂ 2
      (volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))),
      Tendsto (fun n ↦
          layerPeriodicPartialL hf hg Λ j ⟨_, (hmem n).choose_spec⟩)
        atTop (𝓝 L_part) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  have hμ_eq : μ = volume.restrict (layerCell f g Λ) := by dsimp only [μ]; rw [coe_layerCellOpens]
  have hcell_m := (isOpen_layerCell hf hg Λ).measurableSet
  have hcl_sub := closure_layerCell_subset_closure_layerStrip f g Λ
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  let wn : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun n ↦ layerTargetCutoff f g w (δ n)
  let un : ℕ → LayerPeriodicH10 hf hg Λ := fun n ↦ ⟨_, (hmem n).choose_spec⟩
  obtain ⟨M_st, hM_st⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM_nn : 0 ≤ M_st := (norm_nonneg _).trans (hM_st 0)
  let g_lim : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    if w p = 0 then 0 else Elasticity.planarPartial j w p
  have hwn_part_lim : ∀ p ∈ layerStrip f g,
      Tendsto (fun n ↦ Elasticity.planarPartial j (wn n) p) atTop (𝓝 (g_lim p)) := by
    intro p hp
    by_cases hwp : w p = 0
    · simp only [g_lim, hwp, ↓reduceIte]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hopen : IsOpen {q ∈ layerStrip f g | ‖w q‖ < δ n} :=
        isOpen_layerStrip_inter_preimage hf hg hw_c2.continuousOn.norm isOpen_Iio
      have hp_in : p ∈ {q ∈ layerStrip f g | ‖w q‖ < δ n} := ⟨hp, by simp [hwp, hδ_pos n]⟩
      have hev : wn n =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem (hopen.mem_nhds hp_in) fun q hq ↦ by
        have hsq : ‖w q‖ ^ 2 ≤ (δ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq.2.le 2
        dsimp only [wn]
        rw [layerTargetCutoff_of_mem _ _ hq.1, layerAmplitudeWeight_eq_zero (hδ_pos n) hsq]
        simp
      rw [Elasticity.planarPartial_congr_nhds j hev, Elasticity.planarPartial_zero]
    · simp only [g_lim, hwp, ↓reduceIte]
      have hpos_w : 0 < ‖w p‖ := norm_pos_iff.mpr hwp
      obtain ⟨N, hN⟩ := exists_nat_gt (4 / ‖w p‖)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h4 : 4 * (δ n) ^ 2 < ‖w p‖ ^ 2 := by
        have hlt : 2 * δ n < ‖w p‖ := by
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hg2 : 4 / ‖w p‖ < (n : ℝ) + 1 := hN.trans_le (by linarith)
          rw [div_lt_iff₀ hpos_w] at hg2
          have h2 : 2 * (1 / ((n : ℝ) + 1)) < ‖w p‖ := by
            rw [mul_one_div, div_lt_iff₀ hn1]; linarith
          exact h2
        have := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
        linarith
      have hopen : IsOpen {q ∈ layerStrip f g | 4 * (δ n) ^ 2 < ‖w q‖ ^ 2} :=
        isOpen_layerStrip_inter_preimage hf hg ((hw_c2.continuousOn.norm).pow 2) isOpen_Ioi
      have hev : wn n =ᶠ[𝓝 p] w :=
        Filter.eventually_of_mem (hopen.mem_nhds ⟨hp, h4⟩) fun q hq ↦ by
          dsimp only [wn]
          rw [layerTargetCutoff_of_mem _ _ hq.1, layerAmplitudeWeight_eq_one (hδ_pos n) hq.2.le]
          simp
      dsimp only
      rw [Elasticity.planarPartial_congr_nhds j hev]
  have hg_meas : AEStronglyMeasurable g_lim μ := by
    refine aestronglyMeasurable_of_tendsto_ae (f := fun n ↦ Elasticity.planarPartial j (wn n))
      (atTop : Filter ℕ) (fun n ↦ ?_) ?_
    · exact ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
        ((hmem n).choose.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    · rw [hμ_eq]
      filter_upwards [ae_restrict_mem hcell_m] with p hp
      exact hwn_part_lim p (mem_layerStrip_of_mem_layerCell hp)
  have hg_int_sq : IntegrableOn (fun p ↦ ‖g_lim p‖ ^ 2) (layerCell f g Λ) volume := by
    let φn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun n p ↦
      ENNReal.ofReal (layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) *
        ‖Elasticity.planarPartial j w p‖ ^ 2)
    have hw_part_c : ContinuousOn (Elasticity.planarPartial j w) (layerCell f g Λ) :=
      ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp_continuousOn
        (hw_c2.continuousOn_fderiv_of_isOpen (isOpen_layerStrip hf hg) one_le_two)).mono
        fun _ hp ↦ mem_layerStrip_of_mem_layerCell hp
    have hφ_meas : ∀ n, AEMeasurable (φn n) (volume.restrict (layerCell f g Λ)) := fun n ↦ by
      have hc : ContinuousOn (fun p ↦ layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) *
          ‖Elasticity.planarPartial j w p‖ ^ 2) (layerCell f g Λ) :=
        ((layerAmplitudeWeight_contDiff (δ n)).continuous.comp_continuousOn
          ((hw_cont.mono (hcl_sub.trans' subset_closure)).norm.pow 2)).mul
          (hw_part_c.norm.pow 2)
      exact ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable
        (hc.aestronglyMeasurable hcell_m).aemeasurable
    have hφ_mono : ∀ᵐ p ∂volume.restrict (layerCell f g Λ), Monotone (fun n ↦ φn n p) :=
      Eventually.of_forall fun p m n hmn ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (layerAmplitudeWeight_mono_inv (sq_nonneg ‖w p‖) hmn) (sq_nonneg _))
    have hφ_tend : ∀ᵐ p ∂volume.restrict (layerCell f g Λ),
        Tendsto (fun n ↦ φn n p) atTop (𝓝 (ENNReal.ofReal (‖g_lim p‖ ^ 2))) := by
      refine Eventually.of_forall fun p ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      by_cases hwp : w p = 0
      · simp only [g_lim, hwp, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        rw [layerAmplitudeWeight_eq_zero (hδ_pos n) (sq_nonneg _), zero_mul]
      · simp only [g_lim, hwp, ↓reduceIte]
        have htend : Tendsto (fun n ↦ layerAmplitudeWeight (δ n) (‖w p‖ ^ 2)) atTop (𝓝 1) :=
          layerAmplitudeWeight_tendsto_one (sq_pos_of_pos (norm_pos_iff.mpr hwp))
        simpa only [one_mul] using htend.mul_const (‖Elasticity.planarPartial j w p‖ ^ 2)
    have hlint := lintegral_tendsto_of_tendsto_of_monotone hφ_meas hφ_mono hφ_tend
    have hlint_le : ∀ n, ∫⁻ p in layerCell f g Λ, φn n p ∂volume ≤ ENNReal.ofReal C_w :=
      fun n ↦ by
        obtain ⟨hw_int_n, hw_le_n⟩ := hw_bound (δ n) (hδ_pos n)
        have hsub_int : IntegrableOn
            (fun p ↦ layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) *
              ‖Elasticity.planarPartial j w p‖ ^ 2)
            (layerCell f g Λ) volume := by
          have hc : ContinuousOn (fun p ↦ layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) *
              ‖Elasticity.planarPartial j w p‖ ^ 2) (layerCell f g Λ) :=
            ((layerAmplitudeWeight_contDiff (δ n)).continuous.comp_continuousOn
              ((hw_cont.mono (hcl_sub.trans' subset_closure)).norm.pow 2)).mul
              (hw_part_c.norm.pow 2)
          refine hw_int_n.mono' (hc.aestronglyMeasurable hcell_m) ?_
          filter_upwards [ae_restrict_mem hcell_m] with p _
          have hnn : 0 ≤ layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) *
              ‖Elasticity.planarPartial j w p‖ ^ 2 :=
            mul_nonneg (layerAmplitudeWeight_nonneg _ _) (sq_nonneg _)
          rw [Real.norm_of_nonneg hnn]
          fin_cases j
          · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
              (layerAmplitudeWeight_nonneg _ _)
          · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
              (layerAmplitudeWeight_nonneg _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
          (Eventually.of_forall fun p ↦
            mul_nonneg (layerAmplitudeWeight_nonneg _ _) (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal (le_trans (setIntegral_mono_on hsub_int hw_int_n hcell_m
          fun p _ ↦ ?_) hw_le_n)
        fin_cases j
        · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
            (layerAmplitudeWeight_nonneg _ _)
        · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
            (layerAmplitudeWeight_nonneg _ _)
    have hsup_le : ∫⁻ p in layerCell f g Λ, ENNReal.ofReal (‖g_lim p‖ ^ 2) ≤ ENNReal.ofReal C_w :=
      le_of_tendsto hlint (Eventually.of_forall hlint_le)
    refine ⟨by rw [← hμ_eq]; exact hg_meas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_def]
    calc ∫⁻ p in layerCell f g Λ, ‖‖g_lim p‖ ^ 2‖ₑ
        = ∫⁻ p in layerCell f g Λ, ENNReal.ofReal (‖g_lim p‖ ^ 2) := by
          refine lintegral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [Real.eNorm_of_nonneg (sq_nonneg _)]
      _ ≤ ENNReal.ofReal C_w := hsup_le
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hg_memLp : MemLp g_lim 2 μ :=
    (memLp_two_iff_integrable_sq_norm hg_meas).mpr (by rw [hμ_eq]; exact hg_int_sq)
  let L_part : Lp ℂ 2 μ := hg_memLp.toLp g_lim
  refine ⟨L_part, ?_⟩
  have hnorm_sq : ∀ n, ‖layerPeriodicPartialL hf hg Λ j (un n) - L_part‖ ^ 2 =
      ∫ p in layerCell f g Λ, ‖Elasticity.planarPartial j (wn n) p - g_lim p‖ ^ 2 := fun n ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ p, ‖((layerPeriodicPartialL hf hg Λ j (un n) - L_part : Lp ℂ 2 μ) :
        EuclideanSpace ℝ (Fin 2) → ℂ) p‖ ^ 2 ∂μ =
        ∫ p, ‖Elasticity.planarPartial j (wn n) p - g_lim p‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (layerPeriodicPartialL hf hg Λ j (un n)) L_part,
        layerPeriodicPartialL_ofContDiffLayerCell_ae hf hg Λ j (hmem n).choose
          (hmem n).choose_spec,
        hg_memLp.coeFn_toLp] with p hsub hp1 hp2
      have hp1' : (layerPeriodicPartialL hf hg Λ j (un n) :
          EuclideanSpace ℝ (Fin 2) → ℂ) p = Elasticity.planarPartial j (wn n) p := hp1
      have hsub' : ((layerPeriodicPartialL hf hg Λ j (un n) - L_part : Lp ℂ 2 μ) :
          EuclideanSpace ℝ (Fin 2) → ℂ) p = _ := hsub
      rw [hsub', Pi.sub_apply, hp1', hp2]
    change ∫ p, ‖((layerPeriodicPartialL hf hg Λ j (un n) - L_part : Lp ℂ 2 μ) :
        EuclideanSpace ℝ (Fin 2) → ℂ) p‖ ^ 2 ∂μ = _
    rw [hcongr, hμ_eq]
  have hpt_bound : ∀ n, ∀ p ∈ layerCell f g Λ,
      ‖Elasticity.planarPartial j (wn n) p - g_lim p‖ ^ 2 ≤
        (2 + 8 / 3 * M_st) ^ 2 * ‖g_lim p‖ ^ 2 := fun n p hp ↦ by
    have hp_st := mem_layerStrip_of_mem_layerCell hp
    by_cases hwp : w p = 0
    · have hzero_n : Elasticity.planarPartial j (wn n) p = 0 := by
        have hopen : IsOpen {q ∈ layerStrip f g | ‖w q‖ < δ n} :=
          isOpen_layerStrip_inter_preimage hf hg hw_c2.continuousOn.norm isOpen_Iio
        have hev : wn n =ᶠ[𝓝 p] 0 :=
          Filter.eventually_of_mem (hopen.mem_nhds ⟨hp_st, by simp [hwp, hδ_pos n]⟩) fun q hq ↦ by
            have hsq : ‖w q‖ ^ 2 ≤ (δ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq.2.le 2
            dsimp only [wn]
            rw [layerTargetCutoff_of_mem _ _ hq.1, layerAmplitudeWeight_eq_zero (hδ_pos n) hsq]
            simp
        rw [Elasticity.planarPartial_congr_nhds j hev, Elasticity.planarPartial_zero]
      simp [g_lim, hwp, hzero_n]
    · simp only [g_lim, hwp, ↓reduceIte]
      have hnh : layerStrip f g ∈ 𝓝 p := (isOpen_layerStrip hf hg).mem_nhds hp_st
      have hw_d : DifferentiableAt ℝ w p := (hw_c2.contDiffAt hnh).differentiableAt two_ne_zero
      have hev : wn n =ᶠ[𝓝 p] fun q ↦ (layerAmplitudeWeight (δ n) (‖w q‖ ^ 2) : ℂ) * w q :=
        Filter.eventually_of_mem hnh fun q hq ↦ layerTargetCutoff_of_mem _ _ hq
      rw [Elasticity.planarPartial_congr_nhds j hev]
      obtain ⟨hn_d, hn_eq⟩ := planarPartial_eta_norm_sq hw_d (δ n) j
      have heta_d : DifferentiableAt ℝ (fun q ↦ (layerAmplitudeWeight (δ n) (‖w q‖ ^ 2) : ℂ)) p :=
        Complex.ofRealCLM.differentiableAt.comp p hn_d
      rw [planarPartial_mul heta_d hw_d j, hn_eq]
      have hterm1 : ‖(layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) : ℂ) *
            Elasticity.planarPartial j w p‖ ≤
          ‖Elasticity.planarPartial j w p‖ := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (layerAmplitudeWeight_nonneg _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (layerAmplitudeWeight_le_one _ _)
      have hterm2 : ‖((2 * deriv (layerAmplitudeWeight (δ n)) (‖w p‖ ^ 2) *
            (star (w p) * Elasticity.planarPartial j w p).re : ℝ) : ℂ) * w p‖ ≤
          (8 / 3 * M_st) * ‖Elasticity.planarPartial j w p‖ := by
        rcases lt_or_ge (‖w p‖ ^ 2) ((δ n) ^ 2) with hlt | hge1
        · rw [deriv_layerAmplitudeWeight_eq_zero_of_lt (hδ_pos n) hlt]
          simp only [mul_zero, zero_mul, Complex.ofReal_zero, norm_zero]
          exact mul_nonneg (by positivity) (norm_nonneg _)
        · rcases lt_or_ge (4 * (δ n) ^ 2) (‖w p‖ ^ 2) with hgt | hle4
          · rw [deriv_layerAmplitudeWeight_eq_zero_of_gt (hδ_pos n) hgt]
            simp only [mul_zero, zero_mul, Complex.ofReal_zero, norm_zero]
            exact mul_nonneg (by positivity) (norm_nonneg _)
          · have hder_bd : |deriv (layerAmplitudeWeight (δ n)) (‖w p‖ ^ 2)| ≤
                M_st * (3 * (δ n) ^ 2)⁻¹ := by
              rw [(hasDerivAt_layerAmplitudeWeight (δ n) (‖w p‖ ^ 2)).deriv, abs_mul,
                abs_of_nonneg (by positivity : 0 ≤ (3 * (δ n) ^ 2)⁻¹)]
              exact mul_le_mul_of_nonneg_right (hM_st _) (by positivity)
            have hre_bd : |(star (w p) * Elasticity.planarPartial j w p).re| ≤
                ‖w p‖ * ‖Elasticity.planarPartial j w p‖ :=
              (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg zero_le_two]
            have hprod : 2 * |deriv (layerAmplitudeWeight (δ n)) (‖w p‖ ^ 2)| *
                |(star (w p) * Elasticity.planarPartial j w p).re| * ‖w p‖ ≤
                2 * (M_st * (3 * (δ n) ^ 2)⁻¹) *
                  (‖w p‖ * ‖Elasticity.planarPartial j w p‖) * ‖w p‖ := by gcongr
            have hsq_le : ‖w p‖ * ‖w p‖ ≤ 4 * (δ n) ^ 2 := by rw [← sq]; exact hle4
            calc 2 * |deriv (layerAmplitudeWeight (δ n)) (‖w p‖ ^ 2)| *
                  |(star (w p) * Elasticity.planarPartial j w p).re| * ‖w p‖
                ≤ 2 * (M_st * (3 * (δ n) ^ 2)⁻¹) *
                    (‖w p‖ * ‖w p‖) * ‖Elasticity.planarPartial j w p‖ := by linarith
              _ ≤ 2 * (M_st * (3 * (δ n) ^ 2)⁻¹) * (4 * (δ n) ^ 2) *
                    ‖Elasticity.planarPartial j w p‖ := by gcongr
              _ = (8 / 3 * M_st) * ‖Elasticity.planarPartial j w p‖ := by
                    field_simp [(hδ_pos n).ne']; ring
      have hdiff_le : ‖((2 * deriv (layerAmplitudeWeight (δ n)) (‖w p‖ ^ 2) *
            (star (w p) * Elasticity.planarPartial j w p).re : ℝ) : ℂ) * w p +
          (layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) : ℂ) *
            Elasticity.planarPartial j w p -
          Elasticity.planarPartial j w p‖ ≤
          (2 + 8 / 3 * M_st) * ‖Elasticity.planarPartial j w p‖ := by
        have h1 := norm_sub_le
          (((2 * deriv (layerAmplitudeWeight (δ n)) (‖w p‖ ^ 2) *
            (star (w p) * Elasticity.planarPartial j w p).re : ℝ) : ℂ) * w p +
          (layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) : ℂ) * Elasticity.planarPartial j w p)
          (Elasticity.planarPartial j w p)
        have h2 := norm_add_le
          (((2 * deriv (layerAmplitudeWeight (δ n)) (‖w p‖ ^ 2) *
            (star (w p) * Elasticity.planarPartial j w p).re : ℝ) : ℂ) * w p)
          ((layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) : ℂ) * Elasticity.planarPartial j w p)
        linarith
      have hp2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
      rw [mul_pow] at hp2
      exact hp2
  have hsq_lim : Tendsto (fun n ↦ ‖layerPeriodicPartialL hf hg Λ j (un n) - L_part‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    rw [← show ∫ _ in layerCell f g Λ, (0 : ℝ) = 0 from integral_zero _ _]
    refine tendsto_integral_of_dominated_convergence
      (fun p ↦ (2 + 8 / 3 * M_st) ^ 2 * ‖g_lim p‖ ^ 2)
      (fun n ↦ by
        rw [← hμ_eq]
        exact (((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
          ((hmem n).choose.continuous_fderiv one_ne_zero)).aestronglyMeasurable.sub
            hg_meas).norm.pow 2)
      (hg_int_sq.const_mul ((2 + 8 / 3 * M_st) ^ 2))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem hcell_m] with p hp
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt_bound n p hp)
      (by
        filter_upwards [ae_restrict_mem hcell_m] with p hp
        simpa using ((hwn_part_lim p (mem_layerStrip_of_mem_layerCell hp)).sub_const
          (g_lim p)).norm.pow 2)
  have hnorm_lim : Tendsto (fun n ↦ ‖layerPeriodicPartialL hf hg Λ j (un n) - L_part‖)
      atTop (𝓝 0) := by
    simpa using hsq_lim.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

private lemma layerPeriodicSmoothCutoff_eventually_zero_outside {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {Λ : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ layerStrip f g) : φ =ᶠ[𝓝 p] 0 := by
  obtain ⟨_, _, δφ, _, hφ_zero⟩ := isLayerPeriodicSmoothCutoff_iff.mp hφ
  let Uφ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 1 < f (q 0) + δφ ∨ g (q 0) - δφ < q 1}
  have hUφ_open : IsOpen Uφ :=
    (isOpen_lt (planarCoordCLM 1).continuous
      ((hf.comp (planarCoordCLM 0).continuous).add continuous_const)).union
      (isOpen_lt ((hg.comp (planarCoordCLM 0).continuous).sub continuous_const)
        (planarCoordCLM 1).continuous)
  refine Filter.eventually_of_mem (hUφ_open.mem_nhds ?_) fun q hq ↦
    hφ_zero q (hq.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
  simp only [mem_layerStrip_iff, not_and, not_lt] at hp
  by_cases h1 : p 1 ≤ f (p 0)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith [hp (lt_of_not_ge h1)])

private lemma layerCutoff_ibp_limit {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} (hΛ : 0 < Λ) (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ} (hw_cont : ContinuousOn w (closure (layerStrip f g)))
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    (hmem : ∀ n : ℕ, ∃ h1 : ContDiff ℝ 1 (layerTargetCutoff f g w (1 / ((n : ℝ) + 1))),
      ofContDiffLayerCell hf hg Λ h1 ∈ layerPeriodicH10Submodule hf hg Λ)
    {u : LayerPeriodicH10 hf hg Λ}
    (hu_lim : Tendsto (fun n : ℕ ↦ (⟨_, (hmem n).choose_spec⟩ : LayerPeriodicH10 hf hg Λ))
      atTop (𝓝 u))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) :
    ⟪layerPeriodicPartialL hf hg Λ 0 u,
        layerPeriodicPartialL hf hg Λ 0 (ofLayerPeriodicSmoothCutoff hf hg Λ hφ)⟫_ℂ +
      ⟪layerPeriodicPartialL hf hg Λ 1 u,
        layerPeriodicPartialL hf hg Λ 1 (ofLayerPeriodicSmoothCutoff hf hg Λ hφ)⟫_ℂ =
      -∫ p in layerCell f g Λ, star (w p) * Elasticity.planarScalarLaplacian φ p := by
  obtain ⟨hφ_inf, hφ_per, _⟩ := isLayerPeriodicSmoothCutoff_iff.mp hφ
  have hφ_c2 : ContDiff ℝ 2 φ := hφ_inf.of_le (by simp)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_inf.of_le (by simp)
  let ψ := ofLayerPeriodicSmoothCutoff hf hg Λ hφ
  let μ := volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  have hμ_eq : μ = volume.restrict (layerCell f g Λ) := by dsimp only [μ]; rw [coe_layerCellOpens]
  have hcell_m := (isOpen_layerCell hf hg Λ).measurableSet
  have hb_c := (isBounded_layerCell hf hg Λ).isCompact_closure
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let wn : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun n ↦ layerTargetCutoff f g w (δ n)
  let un : ℕ → LayerPeriodicH10 hf hg Λ := fun n ↦ ⟨_, (hmem n).choose_spec⟩
  have hibp_n : ∀ n : ℕ,
      ⟪layerPeriodicPartialL hf hg Λ 0 (un n), layerPeriodicPartialL hf hg Λ 0 ψ⟫_ℂ +
        ⟪layerPeriodicPartialL hf hg Λ 1 (un n), layerPeriodicPartialL hf hg Λ 1 ψ⟫_ℂ =
        -∫ p in layerCell f g Λ, star (wn n p) * Elasticity.planarScalarLaplacian φ p := by
    intro n
    have hun_c1 := (hmem n).choose
    have hdiv0 : ∫ p in layerCell f g Λ,
        Elasticity.planarPartial 0 (fun q ↦ star (wn n q) * Elasticity.planarPartial 0 φ q) p =
        0 := by
      have hF0_c1 : ContDiff ℝ 1 (fun q ↦ star (wn n q) * Elasticity.planarPartial 0 φ q) :=
        (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hun_c1).mul
          ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 0)).contDiff.comp
            (hφ_c2.fderiv_right (by norm_num)))
      have hF0_per : ∀ p : EuclideanSpace ℝ (Fin 2),
          (fun q ↦ star (wn n q) * Elasticity.planarPartial 0 φ q)
            (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
          (fun q ↦ star (wn n q) * Elasticity.planarPartial 0 φ q) p := fun p ↦ by
        have h1 := layerTargetCutoff_periodic hf_per hg_per hw_per (δ n) p
        have h2 := planarPartial_quasiPeriodic (c := 1) (by simpa using hφ_per) 0
          (hφ_c1.differentiable one_ne_zero p)
        simp only [one_mul] at h2
        dsimp only
        rw [show wn n (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = wn n p from h1, h2]
      have h0 := integral_layerPeriodic_div_eq_zero hf hg hΛ hF0_c1 contDiff_const hF0_per
        (fun p hp ↦ ⟨by
          have hev : Elasticity.planarPartial 0 φ p = 0 := by
            rw [Elasticity.planarPartial_congr_nhds 0
              (layerPeriodicSmoothCutoff_eventually_zero_outside hf hg hφ hp),
              Elasticity.planarPartial_zero]
          simp [hev], rfl⟩)
      simpa [Elasticity.planarPartial_zero] using h0
    have hdiv1 : ∫ p in layerCell f g Λ,
        Elasticity.planarPartial 1 (fun q ↦ star (wn n q) * Elasticity.planarPartial 1 φ q) p =
        0 := by
      have hF1_c1 : ContDiff ℝ 1 (fun q ↦ star (wn n q) * Elasticity.planarPartial 1 φ q) :=
        (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hun_c1).mul
          ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1)).contDiff.comp
            (hφ_c2.fderiv_right (by norm_num)))
      have h0 := integral_layerPeriodic_div_eq_zero hf hg hΛ contDiff_const hF1_c1
        (fun _ ↦ rfl) (fun p hp ↦ ⟨rfl, by
          have hev : Elasticity.planarPartial 1 φ p = 0 := by
            rw [Elasticity.planarPartial_congr_nhds 1
              (layerPeriodicSmoothCutoff_eventually_zero_outside hf hg hφ hp),
              Elasticity.planarPartial_zero]
          simp [hev]⟩)
      simpa [Elasticity.planarPartial_zero] using h0
    have hsplit : ∀ j : Fin 2,
        ⟪layerPeriodicPartialL hf hg Λ j (un n), layerPeriodicPartialL hf hg Λ j ψ⟫_ℂ =
          -∫ p in layerCell f g Λ, star (wn n p) *
            Elasticity.planarPartial j (Elasticity.planarPartial j φ) p := fun j ↦ by
      have hinner : ⟪layerPeriodicPartialL hf hg Λ j (un n), layerPeriodicPartialL hf hg Λ j ψ⟫_ℂ =
          ∫ p in layerCell f g Λ,
            star (Elasticity.planarPartial j (wn n) p) * Elasticity.planarPartial j φ p := by
        rw [L2.inner_def]
        have hcongr : ∫ p, ⟪(layerPeriodicPartialL hf hg Λ j (un n) :
              EuclideanSpace ℝ (Fin 2) → ℂ) p,
              (layerPeriodicPartialL hf hg Λ j ψ : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ ∂μ =
            ∫ p, star (Elasticity.planarPartial j (wn n) p) *
              Elasticity.planarPartial j φ p ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [layerPeriodicPartialL_ofContDiffLayerCell_ae hf hg Λ j hun_c1
              (hmem n).choose_spec,
            layerPeriodicPartialL_ofLayerPeriodicSmoothCutoff_ae hf hg Λ j hφ] with p hp1 hp2
          have hp1' : (layerPeriodicPartialL hf hg Λ j (un n) :
              EuclideanSpace ℝ (Fin 2) → ℂ) p = Elasticity.planarPartial j (wn n) p := hp1
          have hp2' : (layerPeriodicPartialL hf hg Λ j ψ :
              EuclideanSpace ℝ (Fin 2) → ℂ) p = Elasticity.planarPartial j φ p := hp2
          rw [hp1', hp2', RCLike.inner_apply, mul_comm]; rfl
        rw [hcongr, hμ_eq]
      have hprod_eq : ∀ p : EuclideanSpace ℝ (Fin 2),
          Elasticity.planarPartial j (fun q ↦ star (wn n q) * Elasticity.planarPartial j φ q) p =
            star (Elasticity.planarPartial j (wn n) p) * Elasticity.planarPartial j φ p +
            star (wn n p) * Elasticity.planarPartial j (Elasticity.planarPartial j φ) p := by
        intro p
        have hst : DifferentiableAt ℝ (fun q ↦ star (wn n q)) p :=
          Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp p
            (hun_c1.differentiable one_ne_zero p)
        have hdp : DifferentiableAt ℝ (Elasticity.planarPartial j φ) p :=
          ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).differentiableAt.comp p
            ((hφ_c2.fderiv_right (by norm_num)).differentiable one_ne_zero p))
        rw [planarPartial_mul hst hdp j, planarPartial_conj (hun_c1.differentiable one_ne_zero p) j]
      have hint_a : IntegrableOn
          (fun p ↦ star (Elasticity.planarPartial j (wn n) p) * Elasticity.planarPartial j φ p)
          (layerCell f g Λ) volume := by
        have hc : Continuous (fun p ↦ star (Elasticity.planarPartial j (wn n) p) *
            Elasticity.planarPartial j φ p) :=
          (Complex.conjCLE.continuous.comp ((ContinuousLinearMap.apply ℝ ℂ
            (Elasticity.planarBasis j)).continuous.comp
              (hun_c1.continuous_fderiv one_ne_zero))).mul
            ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
              (hφ_c1.continuous_fderiv one_ne_zero))
        exact hc.continuousOn.integrableOn_compact hb_c |>.mono_set subset_closure
      have hint_b : IntegrableOn
          (fun p ↦ star (wn n p) * Elasticity.planarPartial j (Elasticity.planarPartial j φ) p)
          (layerCell f g Λ) volume := by
        have h2c : Continuous (Elasticity.planarPartial j (Elasticity.planarPartial j φ)) :=
          (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
            (((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp
              (hφ_c2.fderiv_right (by norm_num))).continuous_fderiv one_ne_zero)
        exact ((Complex.conjCLE.continuous.comp hun_c1.continuous).mul h2c).continuousOn
          |>.integrableOn_compact hb_c |>.mono_set subset_closure
      have hdivj : ∫ p in layerCell f g Λ, Elasticity.planarPartial j
          (fun q ↦ star (wn n q) * Elasticity.planarPartial j φ q) p = 0 := by
        fin_cases j <;> [exact hdiv0; exact hdiv1]
      simp_rw [hprod_eq] at hdivj
      rw [integral_add hint_a hint_b] at hdivj
      rw [hinner]
      exact eq_neg_of_add_eq_zero_left hdivj
    rw [hsplit 0, hsplit 1]
    have h2c : ∀ j : Fin 2, IntegrableOn
        (fun p ↦ star (wn n p) * Elasticity.planarPartial j (Elasticity.planarPartial j φ) p)
        (layerCell f g Λ) volume := fun j ↦ by
      have hc : Continuous (Elasticity.planarPartial j (Elasticity.planarPartial j φ)) :=
        (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
          (((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp
            (hφ_c2.fderiv_right (by norm_num))).continuous_fderiv one_ne_zero)
      exact ((Complex.conjCLE.continuous.comp (hmem n).choose.continuous).mul hc).continuousOn
        |>.integrableOn_compact hb_c |>.mono_set subset_closure
    rw [← neg_add, ← integral_add (h2c 0) (h2c 1)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [Elasticity.planarScalarLaplacian_def]; ring
  have hlhs_lim : Tendsto (fun n : ℕ ↦
      ⟪layerPeriodicPartialL hf hg Λ 0 (un n), layerPeriodicPartialL hf hg Λ 0 ψ⟫_ℂ +
        ⟪layerPeriodicPartialL hf hg Λ 1 (un n), layerPeriodicPartialL hf hg Λ 1 ψ⟫_ℂ)
      atTop (𝓝 (⟪layerPeriodicPartialL hf hg Λ 0 u, layerPeriodicPartialL hf hg Λ 0 ψ⟫_ℂ +
        ⟪layerPeriodicPartialL hf hg Λ 1 u, layerPeriodicPartialL hf hg Λ 1 ψ⟫_ℂ)) :=
    (((layerPeriodicPartialL hf hg Λ 0).continuous.continuousAt.tendsto.comp hu_lim).inner
      tendsto_const_nhds).add
      (((layerPeriodicPartialL hf hg Λ 1).continuous.continuousAt.tendsto.comp hu_lim).inner
        tendsto_const_nhds)
  have hlap_cont : Continuous (Elasticity.planarScalarLaplacian φ) := by
    have heq : Elasticity.planarScalarLaplacian φ = fun p ↦
        Elasticity.planarPartial 0 (Elasticity.planarPartial 0 φ) p +
        Elasticity.planarPartial 1 (Elasticity.planarPartial 1 φ) p :=
      funext fun p ↦ Elasticity.planarScalarLaplacian_def φ p
    rw [heq]
    have hc : ∀ j : Fin 2, Continuous
        (Elasticity.planarPartial j (Elasticity.planarPartial j φ)) := fun j ↦
      (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
        (((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp
          (hφ_c2.fderiv_right (by norm_num))).continuous_fderiv one_ne_zero)
    exact (hc 0).add (hc 1)
  have hrhs_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun p ↦ star (wn n p) * Elasticity.planarScalarLaplacian φ p)
      (volume.restrict (layerCell f g Λ)) := fun n ↦ by
    have hc : Continuous (fun p ↦ star (wn n p) * Elasticity.planarScalarLaplacian φ p) :=
      (continuous_star.comp (hmem n).choose.continuous).mul hlap_cont
    exact hc.continuousOn.aestronglyMeasurable hcell_m
  have hrhs_bd_int : IntegrableOn (fun p ↦ ‖w p‖ * ‖Elasticity.planarScalarLaplacian φ p‖)
      (layerCell f g Λ) volume :=
    (((hw_cont.mono (closure_layerCell_subset_closure_layerStrip f g Λ)).norm.mul
      hlap_cont.continuousOn.norm).integrableOn_compact hb_c).mono_set subset_closure
  have hrhs_bd : ∀ n : ℕ, ∀ᵐ p ∂volume.restrict (layerCell f g Λ),
      ‖star (wn n p) * Elasticity.planarScalarLaplacian φ p‖ ≤
        ‖w p‖ * ‖Elasticity.planarScalarLaplacian φ p‖ := fun n ↦ by
    filter_upwards [ae_restrict_mem hcell_m] with p hp
    have hmem_st := mem_layerStrip_of_mem_layerCell hp
    rw [norm_mul, norm_star]
    have hwn_le : ‖wn n p‖ ≤ ‖w p‖ := by
      simp only [wn, layerTargetCutoff_of_mem _ _ hmem_st, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (layerAmplitudeWeight_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (layerAmplitudeWeight_le_one _ _)
    exact mul_le_mul_of_nonneg_right hwn_le (norm_nonneg _)
  have hrhs_pt : ∀ᵐ p ∂volume.restrict (layerCell f g Λ),
      Tendsto (fun n : ℕ ↦ star (wn n p) * Elasticity.planarScalarLaplacian φ p)
        atTop (𝓝 (star (w p) * Elasticity.planarScalarLaplacian φ p)) := by
    filter_upwards [ae_restrict_mem hcell_m] with p hp
    have hmem_st := mem_layerStrip_of_mem_layerCell hp
    by_cases hwp : w p = 0
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp only [wn]
      simp only [layerTargetCutoff_of_mem _ _ hmem_st, hwp, mul_zero, star_zero, zero_mul]
    · have htend : Tendsto (fun n ↦ layerAmplitudeWeight (δ n) (‖w p‖ ^ 2)) atTop (𝓝 1) :=
        layerAmplitudeWeight_tendsto_one (sq_pos_of_pos (norm_pos_iff.mpr hwp))
      have hcomp : Tendsto (fun n ↦ (layerAmplitudeWeight (δ n) (‖w p‖ ^ 2) : ℂ))
          atTop (𝓝 1) := by
        have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp htend
        rw [Complex.ofReal_one] at h1
        exact h1
      have h2 := hcomp.mul_const (star (w p) * Elasticity.planarScalarLaplacian φ p)
      rw [one_mul] at h2
      exact h2.congr fun n ↦ by
        dsimp only [wn]
        rw [layerTargetCutoff_of_mem _ _ hmem_st, star_mul', RCLike.star_def,
          Complex.conj_ofReal]
        ring
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      -∫ p in layerCell f g Λ, star (wn n p) * Elasticity.planarScalarLaplacian φ p)
      atTop (𝓝 (-∫ p in layerCell f g Λ,
        star (w p) * Elasticity.planarScalarLaplacian φ p)) :=
    (tendsto_integral_of_dominated_convergence
      (fun p ↦ ‖w p‖ * ‖Elasticity.planarScalarLaplacian φ p‖)
      hrhs_meas hrhs_bd_int hrhs_bd hrhs_pt).neg
  have hrhs' : Tendsto (fun n : ℕ ↦
      ⟪layerPeriodicPartialL hf hg Λ 0 (un n), layerPeriodicPartialL hf hg Λ 0 ψ⟫_ℂ +
        ⟪layerPeriodicPartialL hf hg Λ 1 (un n), layerPeriodicPartialL hf hg Λ 1 ψ⟫_ℂ)
      atTop (𝓝 (-∫ p in layerCell f g Λ,
        star (w p) * Elasticity.planarScalarLaplacian φ p)) :=
    hrhs_lim.congr fun n ↦ (hibp_n n).symm
  exact tendsto_nhds_unique hlhs_lim hrhs'

/-- Given a classical `C²` quasi-periodic Dirichlet eigenfunction `v` of `Δ v + κ² v = 0` on
`layerStrip f g`, its periodic gauge transform `w = layerPeriodicGauge θ κ v` yields a nonzero
element `u ∈ LayerPeriodicH10` realizing `w` in `L²` and satisfying the weak Laplacian identity
against every smooth `Λ`-periodic collar-vanishing test function. -/
theorem exists_layerPeriodicH10_eigenfunction_limit {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Λ θ κ : ℝ} (hΛ : 0 < Λ) (hf_per : f.Periodic Λ)
    (hg_per : g.Periodic Λ) (hfg : ∀ x, f x < g x) (_hκ : 0 < κ)
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hv_c2 : ContDiffOn ℝ 2 v (layerStrip f g))
    (hv_cont : ContinuousOn v (closure (layerStrip f g)))
    (hv_bdry : ∀ p ∈ frontier (layerStrip f g), v p = 0)
    (hv_qper : ∀ p : EuclideanSpace ℝ (Fin 2),
      v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ)) * v p)
    (hv_pde : ∀ p ∈ layerStrip f g,
      Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0)
    (hv_ne : ∃ p ∈ layerStrip f g, v p ≠ 0) :
    ∃ u : LayerPeriodicH10 hf hg Λ, u ≠ 0 ∧
      (layerPeriodicValL hf hg Λ u : EuclideanSpace ℝ (Fin 2) → ℂ)
        =ᵐ[volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))]
        layerPeriodicGauge θ κ v ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ),
        ⟪layerPeriodicPartialL hf hg Λ 0 u,
            layerPeriodicPartialL hf hg Λ 0 (ofLayerPeriodicSmoothCutoff hf hg Λ hφ)⟫_ℂ +
          ⟪layerPeriodicPartialL hf hg Λ 1 u,
            layerPeriodicPartialL hf hg Λ 1 (ofLayerPeriodicSmoothCutoff hf hg Λ hφ)⟫_ℂ =
          -∫ p in layerCell f g Λ,
            star (layerPeriodicGauge θ κ v p) * Elasticity.planarScalarLaplacian φ p := by
  let w := layerPeriodicGauge θ κ v
  have he_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))))
  have hw_cont : ContinuousOn w (closure (layerStrip f g)) := by
    simp_rw [w, layerPeriodicGauge_def]
    exact he_cont.continuousOn.mul hv_cont
  have hw_bdry : ∀ p ∈ frontier (layerStrip f g), w p = 0 := fun p hp ↦ by simp [w, hv_bdry p hp]
  have hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p :=
    layerPeriodicGauge_periodic hv_qper
  obtain ⟨hw_c2, _⟩ := planarPartial_layerPeriodicGauge (isOpen_layerStrip hf hg) hv_c2
  obtain ⟨C_w, _hC_w, hw_bound⟩ :=
    layer_energy_cutoff_bound hf hg hΛ hf_per hg_per hfg hv_c2 hv_cont hv_bdry hv_qper hv_pde
  have hmem : ∀ n : ℕ, ∃ h1 : ContDiff ℝ 1 (layerTargetCutoff f g w (1 / ((n : ℝ) + 1))),
      ofContDiffLayerCell hf hg Λ h1 ∈ layerPeriodicH10Submodule hf hg Λ := fun n ↦
    ofContDiffLayerCell_layerTargetCutoff_mem hf hg hf_per hg_per hΛ hfg hw_c2 hw_cont hw_bdry
      hw_per (by positivity)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  have hμ_eq : μ = volume.restrict (layerCell f g Λ) := by dsimp only [μ]; rw [coe_layerCellOpens]
  have hcell_m := (isOpen_layerCell hf hg Λ).measurableSet
  have hb_c := (isBounded_layerCell hf hg Λ).isCompact_closure
  have hbound_int : Integrable (fun p ↦ ‖w p‖ ^ 2) (volume.restrict (layerCell f g Λ)) :=
    ((hw_cont.mono (closure_layerCell_subset_closure_layerStrip f g Λ)).norm.pow 2
      |>.integrableOn_compact hb_c).mono_set subset_closure
  have hw_memLp : MemLp w 2 μ := by
    rw [hμ_eq, memLp_two_iff_integrable_sq_norm
      ((hw_cont.mono (subset_closure.trans
        (closure_layerCell_subset_closure_layerStrip f g Λ))).aestronglyMeasurable hcell_m)]
    exact hbound_int
  let un : ℕ → LayerPeriodicH10 hf hg Λ := fun n ↦ ⟨_, (hmem n).choose_spec⟩
  have hval_lim := layerCutoff_valL_tendsto hf hg hw_cont hmem hw_memLp
  obtain ⟨L_part0, hpart0_lim⟩ :=
    layerCutoff_partialL_tendsto hf hg hw_c2 hw_cont hw_bound hmem 0
  obtain ⟨L_part1, hpart1_lim⟩ :=
    layerCutoff_partialL_tendsto hf hg hw_c2 hw_cont hw_bound hmem 1
  have hu_cauchy : CauchySeq un := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc_val := hval_lim.cauchySeq
    have hc_p0 := hpart0_lim.cauchySeq
    have hc_p1 := hpart1_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hc_val hc_p0 hc_p1
    obtain ⟨N0, hN0⟩ := hc_val (ε / 2) (half_pos hε)
    obtain ⟨N1, hN1⟩ := hc_p0 (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := hc_p1 (ε / 2) (half_pos hε)
    refine ⟨max N0 (max N1 N2), fun m hm n hn ↦ ?_⟩
    have hm0 := le_trans (le_max_left _ _) hm
    have hn0 := le_trans (le_max_left _ _) hn
    have hm1 := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
    have hn1 := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
    have hm2 := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm
    have hn2 := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
    have hd0 := hN0 m hm0 n hn0
    have hd1 := hN1 m hm1 n hn1
    have hd2 := hN2 m hm2 n hn2
    rw [dist_eq_norm, ← map_sub] at hd0 hd1 hd2
    have hnsq := norm_sq_layerPeriodicH10_eq hf hg Λ (un m - un n)
    have hlt : ‖un m - un n‖ ^ 2 < ε ^ 2 := by
      have h0 : ‖layerPeriodicValL hf hg Λ (un m - un n)‖ ^ 2 < (ε / 2) ^ 2 :=
        pow_lt_pow_left₀ hd0 (norm_nonneg _) (by decide)
      have h1 : ‖layerPeriodicPartialL hf hg Λ 0 (un m - un n)‖ ^ 2 < (ε / 2) ^ 2 :=
        pow_lt_pow_left₀ hd1 (norm_nonneg _) (by decide)
      have h2 : ‖layerPeriodicPartialL hf hg Λ 1 (un m - un n)‖ ^ 2 < (ε / 2) ^ 2 :=
        pow_lt_pow_left₀ hd2 (norm_nonneg _) (by decide)
      nlinarith [sq_pos_of_pos hε]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hu_val_eq : layerPeriodicValL hf hg Λ u = hw_memLp.toLp w :=
    tendsto_nhds_unique ((layerPeriodicValL hf hg Λ).continuous.continuousAt.tendsto.comp hu_lim)
      hval_lim
  have hu_ae : (layerPeriodicValL hf hg Λ u : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ] w := by
    rw [hu_val_eq]; exact hw_memLp.coeFn_toLp
  have hw_ne : ∃ p ∈ layerStrip f g, w p ≠ 0 := by
    obtain ⟨p, hp_st, hp_ne⟩ := hv_ne
    refine ⟨p, hp_st, ?_⟩
    simp only [w, layerPeriodicGauge_apply, ne_eq, mul_eq_zero, Complex.exp_ne_zero, false_or]
    exact hp_ne
  obtain ⟨p₀, hp₀_cell, hp₀_ne⟩ :=
    exists_mem_layerCell_ne_zero hf hg hΛ hf_per hg_per (hw_cont.mono subset_closure) hw_per hw_ne
  have hpos_int := setIntegral_layerCell_norm_sq_pos_of_ne_zero hf hg Λ
    (hw_cont.mono (fun _ hp ↦ subset_closure (mem_layerStrip_of_mem_layerCell hp)))
    hbound_int ⟨p₀, hp₀_cell, hp₀_ne⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hval0 : layerPeriodicValL hf hg Λ u = 0 := by rw [hu0, map_zero]
    have h0 : ∫ p in layerCell f g Λ, ‖w p‖ ^ 2 = 0 := by
      have hcongr : ∫ p in layerCell f g Λ, ‖w p‖ ^ 2 =
          ∫ p, ‖(layerPeriodicValL hf hg Λ u : EuclideanSpace ℝ (Fin 2) → ℂ) p‖ ^ 2 ∂μ := by
        rw [← hμ_eq]
        refine integral_congr_ae ?_
        filter_upwards [hu_ae] with p hp; rw [hp]
      rw [hcongr, Lp.integral_norm_sq_eq_norm_sq, hval0, norm_zero, zero_pow two_ne_zero]
    linarith
  exact ⟨u, hu_ne, hu_ae, fun φ hφ ↦
    layerCutoff_ibp_limit hf hg hΛ hf_per hg_per hw_cont hw_per hmem hu_lim φ hφ⟩

end PeriodicGrating

end
