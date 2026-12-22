module

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Crandall–Rabinowitz Bifurcation Direction, Pitchfork Curvature, and Odd Symmetry

First- and second-order Taylor jet formulas along a Crandall–Rabinowitz bifurcating branch on real
Banach spaces $E$ and $Y$:
1. First-order bifurcation direction formula `deriv_crandallRabinowitzParam_zero` for $\mu'(0)$ and
   local parameter-inversion `exists_crandallRabinowitz_transcritical_inverse` in the transcritical
   regime $D^2_{x,x} F(\mu_0, 0)(v_0, v_0) \notin \mathrm{ran}\, L_0$;
2. Unique quadratic complementary corrector `crandallRabinowitzCorrector` ($w_2 \in Z$), state
   curvature $x''(0) = w_2$ (`iteratedDeriv_two_crandallRabinowitzState_zero`, $z'(0) = \tfrac{1}{2}
   w_2$), and pitchfork parameter curvature $\mu''(0)$
   (`iteratedDeriv_two_crandallRabinowitzParam_zero`) when $D^2_{x,x} F(\mu_0, 0)(v_0, v_0) \in
   \mathrm{ran}\, L_0$;
3. Odd spatial symmetry parity (`crandallRabinowitzCorrector_eq_zero_of_odd`,
   `crandallRabinowitz_even_odd_of_odd`), yielding $w_2 = 0$, $\mu(-s) = \mu(s)$, $z(-s) = z(s)$,
   and $x(-s) = -x(s)$ near $s = 0$;
4. Domain-authentic planar witnesses for nonzero transcritical slope
   (`planarTranscriticalMap`), corrector-driven pitchfork curvature with $D^3 F = 0$
   (`coupledQuadraticMap`), and odd-symmetric pitchfork parity (`planarPitchfork`).

## Main declarations
- `Bifurcation.deriv_crandallRabinowitzParam_zero`,
  `Bifurcation.exists_crandallRabinowitz_transcritical_inverse`.
- `Bifurcation.existsUnique_crandallRabinowitzCorrector`,
  `Bifurcation.crandallRabinowitzCorrector`, `Bifurcation.crandallRabinowitzCorrector_unique`,
  `Bifurcation.crandallRabinowitzCorrector_eq_fderiv_complementMap`.
- `Bifurcation.deriv_crandallRabinowitzCompl_zero`,
  `Bifurcation.iteratedDeriv_two_crandallRabinowitzState_zero`,
  `Bifurcation.iteratedDeriv_two_crandallRabinowitzParam_zero`,
  `Bifurcation.crandallRabinowitzCorrector_eq_zero_of_odd`,
  `Bifurcation.crandallRabinowitz_even_odd_of_odd`.
- `Bifurcation.deriv_crandallRabinowitzParam_planarTranscriticalMap_ne_zero`,
  `Bifurcation.iteratedDeriv_two_crandallRabinowitzParam_coupledQuadraticMap`,
  `Bifurcation.isCrandallRabinowitzAt_planarPitchfork`,
  `Bifurcation.crandallRabinowitz_even_odd_planarPitchfork`.

## References

* Sultan Aitzhan, Benjamin F. Akers, David M. Ambrose, *Coherent Structures in Flame Fronts*,
  arXiv:2507.20918 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. Higher-Order Jet Helpers -/

section JetHelpers
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma iteratedDeriv_two_cr_state_zero {v₀ : E} {g : ℝ → E} (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun s : ℝ ↦ s • v₀ + s • g s) 0 = (2 : ℝ) • _root_.deriv g 0 := by
  have hev : _root_.deriv (fun s : ℝ ↦ s • v₀ + s • g s) =ᶠ[𝓝 0]
      fun s ↦ v₀ + (s • _root_.deriv g s + g s) := by
    filter_upwards [((hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
      fun _ hs ↦ hs.differentiableAt one_ne_zero] with s hs
    exact (((hasDerivAt_id s).smul_const v₀).congr_deriv (one_smul ℝ v₀) |>.fun_add
      (((hasDerivAt_id s).fun_smul hs.hasDerivAt).congr_deriv (by simp))).deriv
  have hd_g := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hd_dg : DifferentiableAt ℝ (_root_.deriv g) 0 := by
    rw [show _root_.deriv g = fun s ↦ fderiv ℝ g s 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hd_prod : HasDerivAt (fun s : ℝ ↦ s • _root_.deriv g s) (_root_.deriv g 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_smul hd_dg.hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    ((hasDerivAt_const (0 : ℝ) v₀).fun_add (hd_prod.fun_add hd_g)).deriv, zero_add, two_smul]

private lemma iteratedDeriv_three_comp_of_fderiv_zero {G₀ : E → ℝ} {γ : ℝ → E}
    (hG₀ : ContDiffAt ℝ 3 G₀ 0) (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hcrit : fderiv ℝ G₀ 0 = 0) :
    iteratedDeriv 3 (G₀ ∘ γ) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ G₀)) 0
        (_root_.deriv γ 0) (_root_.deriv γ 0) (_root_.deriv γ 0) +
      3 * fderiv ℝ (fderiv ℝ G₀) 0 (_root_.deriv γ 0) (iteratedDeriv 2 γ 0) := by
  have hD_G₀ : ContDiffAt ℝ 2 (fderiv ℝ G₀) 0 := hG₀.fderiv_right (m := 2) (by norm_num)
  have hB : ContDiffAt ℝ 2 (_root_.deriv γ) 0 := by
    rw [show _root_.deriv γ = fun s ↦ fderiv ℝ γ s 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hγ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  let B : ℝ → E := _root_.deriv γ
  have hev_d1 : _root_.deriv (G₀ ∘ γ) =ᶠ[𝓝 0] fun s ↦ fderiv ℝ G₀ (γ s) (B s) := by
    filter_upwards [((hγ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
      fun _ hs ↦ hs.differentiableAt one_ne_zero, hγ.continuousAt.eventually (hγ0 ▸
      (((hG₀.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
        fun _ hx ↦ hx.differentiableAt one_ne_zero))] with s hsγ hsG
    exact (hsG.hasFDerivAt.comp_hasDerivAt s hsγ.hasDerivAt).deriv
  have hev_d2 : _root_.deriv (fun s ↦ fderiv ℝ G₀ (γ s) (B s)) =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ (fderiv ℝ G₀) (γ s) (B s) (B s) + fderiv ℝ G₀ (γ s) (_root_.deriv B s) := by
    filter_upwards [((hγ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
      fun _ hs ↦ hs.differentiableAt one_ne_zero, hγ.continuousAt.eventually (hγ0 ▸
      (((hD_G₀.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
        fun _ hx ↦ hx.differentiableAt one_ne_zero)),
      ((hB.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
        fun _ hs ↦ hs.differentiableAt one_ne_zero] with s hsγ hsDG hsB
    exact ((HasFDerivAt.comp_hasDerivAt (f := γ) s hsDG.hasFDerivAt hsγ.hasDerivAt).clm_apply
      hsB.hasDerivAt).deriv
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 2 hev_d1, iteratedDeriv_succ, iteratedDeriv_one,
    hev_d2.deriv_eq]
  have hdB : DifferentiableAt ℝ (_root_.deriv B) 0 := by
    rw [show _root_.deriv B = fun s ↦ fderiv ℝ B s 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hB.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hγ_hd0 : HasDerivAt γ (B 0) 0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hsDG0 : DifferentiableAt ℝ (fderiv ℝ G₀) (γ 0) :=
    hγ0 ▸ (hD_G₀.differentiableAt (by norm_num))
  have hTerm2 : HasDerivAt (fun s ↦ fderiv ℝ G₀ (γ s) (_root_.deriv B s))
      (fderiv ℝ (fderiv ℝ G₀) 0 (B 0) (_root_.deriv B 0)) 0 := by
    simpa [Function.comp_def, hγ0, hcrit] using
      (HasFDerivAt.comp_hasDerivAt (f := γ) 0 hsDG0.hasFDerivAt hγ_hd0).clm_apply hdB.hasDerivAt
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ G₀)) (γ 0) :=
    hγ0 ▸ ((hD_G₀.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hB_hd : HasDerivAt B (_root_.deriv B 0) 0 := (hB.differentiableAt (by norm_num)).hasDerivAt
  have hTerm1 : HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ G₀) (γ s) (B s) (B s))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G₀)) 0 (B 0) (B 0) (B 0) +
        fderiv ℝ (fderiv ℝ G₀) 0 (_root_.deriv B 0) (B 0) +
        fderiv ℝ (fderiv ℝ G₀) 0 (B 0) (_root_.deriv B 0)) 0 := by
    simpa [Function.comp_def, hγ0, add_assoc] using
      (((hD2_diff.hasFDerivAt.comp 0 hγ_hd0.hasFDerivAt).hasDerivAt).clm_apply hB_hd).clm_apply
        hB_hd
  rw [(hTerm1.fun_add hTerm2).deriv,
    (hG₀.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).isSymmSndFDerivAt (by simp) (_root_.deriv B 0) (B 0),
    show _root_.deriv B 0 = iteratedDeriv 2 γ 0 by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

private lemma fderiv_three_linear_slice_right (ℓ₀ : Y →L[ℝ] ℝ) {F : ℝ × E → Y} {μ₀ : ℝ}
    (hF : ContDiffAt ℝ 3 F (μ₀, 0)) (v₁ v₂ v₃ : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x : E ↦ ℓ₀ (F (μ₀, x))))) 0 v₁ v₂ v₃ =
      ℓ₀ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (μ₀, 0) (0, v₁) (0, v₂) (0, v₃)) := by
  let G₀ : E → ℝ := fun x ↦ ℓ₀ (F (μ₀, x))
  have hG₀ : ContDiffAt ℝ 3 G₀ 0 :=
    ℓ₀.contDiff.contDiffAt.comp 0 (hF.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  rw [← TauCeti.fderiv_fderiv_fderiv_apply hG₀ v₃ v₁ v₂,
    ← TauCeti.fderiv_fderiv_fderiv_apply hF (0, v₃) (0, v₁) (0, v₂)]
  have hev1 : (fun y : E ↦ fderiv ℝ G₀ y v₃) =ᶠ[𝓝 0]
      fun y : E ↦ ℓ₀ (fderiv ℝ F (μ₀, y) (0, v₃)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (((hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono fun _ hp ↦
        hp.differentiableAt one_ne_zero)] with y hy
    have hd : HasFDerivAt G₀ (ℓ₀.comp ((fderiv ℝ F (μ₀, y)).comp (.inr ℝ ℝ E))) y :=
      ℓ₀.hasFDerivAt.comp y (hy.hasFDerivAt.comp y (hasFDerivAt_prodMk_right μ₀ y))
    rw [hd.fderiv]; rfl
  rw [(hev1.fderiv).fderiv_eq]
  let Φ₃ : ℝ × E → Y := fun p ↦ fderiv ℝ F p (0, v₃)
  have hΦ₃_c2 : ContDiffAt ℝ 2 Φ₃ (μ₀, 0) :=
    (hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hlin := TauCeti.fderiv_fderiv_comp_apply (f := ℓ₀) (φ := fun y : E ↦ Φ₃ (μ₀, y))
    ℓ₀.contDiff.contDiffAt (hΦ₃_c2.comp 0 (contDiffAt_const.prodMk contDiffAt_id)) v₁ v₂
  have hℓ2 : fderiv ℝ (fderiv ℝ ℓ₀) (Φ₃ (μ₀, 0)) = 0 := by
    rw [show fderiv ℝ ℓ₀ = fun _ ↦ ℓ₀ from funext fun _ ↦ ℓ₀.fderiv, fderiv_const_apply]
  change fderiv ℝ (fderiv ℝ (ℓ₀ ∘ fun y : E ↦ Φ₃ (μ₀, y))) 0 v₁ v₂ = _
  rw [hlin, hℓ2, ℓ₀.fderiv, zero_apply, zero_apply, zero_add,
    TauCeti.fderiv_fderiv_slice_right_apply hΦ₃_c2 v₁ v₂]

private lemma deriv_deriv_param_uncond {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μCurve : ℝ → ℝ} {μ₀ : ℝ}
    (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hf : ContDiffOn ℝ 3 f Ω)
    (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0)
    (hmix : _root_.deriv (fun μ ↦ _root_.deriv (fun s ↦ f (μ, s)) 0) μ₀ = 1)
    (hμC : ContDiffAt ℝ 2 μCurve 0) (hμC0 : μCurve 0 = μ₀) (hd0 : _root_.deriv μCurve 0 = 0)
    (hzero : ∀ᶠ s in 𝓝 (0 : ℝ), dividedSlope f (μCurve s, s) = 0) :
    iteratedDeriv 2 μCurve 0 = -iteratedDeriv 3 (fun s ↦ f (μ₀, s)) 0 / 3 := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, -, hG_c, -⟩ := exists_rect_contDiffOn_dividedSlope (k := 2) hΩ hmem
    (hf.of_le (by norm_num : (((2 : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ 3)) hf0
  have hmemW : (μ₀, (0 : ℝ)) ∈ Ioo (μ₀ - δ₁) (μ₀ + δ₁) ×ˢ Ioo (-δ₂) δ₂ :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hGAt2 := hG_c.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmemW)
  let γ : ℝ → ℝ × ℝ := fun s ↦ (μCurve s, s)
  have hγ0 : γ 0 = (μ₀, 0) := Prod.ext hμC0 rfl
  have hγ_c2 : ContDiffAt ℝ 2 γ 0 := hμC.prodMk contDiffAt_id
  have hcomp2 := TauCeti.iteratedDeriv_two_comp (hγ0 ▸ hGAt2) hγ_c2
  have hzero' : (dividedSlope f ∘ γ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := hzero
  rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hzero', iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, deriv_const', deriv_const'] at hcomp2
  have hdγ : _root_.deriv γ 0 = (0, 1) := by
    rw [(HasDerivAt.prodMk ((hμC.differentiableAt (by norm_num)).hasDerivAt)
      (hasDerivAt_id 0) : HasDerivAt γ (_root_.deriv μCurve 0, 1) 0).deriv, hd0]
  have hd2γ : iteratedDeriv 2 γ 0 = (iteratedDeriv 2 μCurve 0, 0) := by
    have hev_dγ : _root_.deriv γ =ᶠ[𝓝 0] fun s ↦ (_root_.deriv μCurve s, (1 : ℝ)) := by
      filter_upwards [(hμC.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with s hs
      exact (HasDerivAt.prodMk ((hs.differentiableAt one_ne_zero).hasDerivAt)
        (hasDerivAt_id s) : HasDerivAt γ (_root_.deriv μCurve s, 1) s).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dγ.deriv_eq]
    have hd_μ1 := ((hμC.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    rw [(HasDerivAt.prodMk hd_μ1.hasDerivAt (hasDerivAt_const (0 : ℝ) (1 : ℝ)) :
      HasDerivAt (fun s ↦ (_root_.deriv μCurve s, (1 : ℝ)))
        (_root_.deriv (_root_.deriv μCurve) 0, 0) 0).deriv,
      iteratedDeriv_succ, iteratedDeriv_one]
  have hslice2 : fderiv ℝ (fderiv ℝ (dividedSlope f)) (μ₀, 0) (0, 1) (0, 1) =
      _root_.deriv (_root_.deriv (fun s ↦ dividedSlope f (μ₀, s))) 0 := by
    have hs := TauCeti.fderiv_fderiv_slice_right_apply hGAt2 1 1
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hs
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hs.symm
  have hG_μ : fderiv ℝ (dividedSlope f) (μ₀, 0) (1, 0) = 1 := by
    have hu : Function.uncurry (fun μ s ↦ dividedSlope f (μ, s)) = dividedSlope f := rfl
    have hp := (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun μ s ↦ dividedSlope f (μ, s))
      (hGAt2.differentiableAt (by norm_num))).deriv
    rw [hu] at hp; rw [← hp, deriv_dividedSlope_fst_zero, hmix]
  rw [hγ0, hdγ, hd2γ, hslice2, show ((iteratedDeriv 2 μCurve 0, (0 : ℝ)) : ℝ × ℝ) =
    iteratedDeriv 2 μCurve 0 • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, hG_μ, smul_eq_mul, mul_one,
    deriv_deriv_dividedSlope_snd_zero hΩ hf hmem, smul_eq_mul] at hcomp2
  linarith

private lemma fderiv_fderiv_apply_zero_of_odd {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (hF : ContDiffAt ℝ 2 F (μ₀, 0))
    (hodd : ∀ᶠ q : ℝ × E in 𝓝 (μ₀, 0), F (q.1, -q.2) = -F q) :
    fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) = 0 := by
  let g : ℝ × ℝ → Y := fun q ↦ F (q.1, q.2 • v₀)
  obtain ⟨W_odd, hW_sub, hW_open, hmW⟩ := mem_nhds_iff.mp hodd
  let Ω_g : Set (ℝ × ℝ) := (fun q : ℝ × ℝ ↦ (q.1, q.2 • v₀)) ⁻¹'
    (W_odd ∩ ((fun p : ℝ × E ↦ (p.1, -p.2)) ⁻¹' W_odd))
  have hΩ_g : IsOpen Ω_g := (hW_open.inter (hW_open.preimage
    (continuous_fst.prodMk continuous_snd.neg))).preimage
      (continuous_fst.prodMk (continuous_snd.smul continuous_const))
  have hmΩ_g : (μ₀, (0 : ℝ)) ∈ Ω_g := by simpa [Ω_g] using hmW
  have hdd0 : _root_.deriv (_root_.deriv (fun s ↦ g (μ₀, s))) 0 = 0 :=
    deriv_deriv_snd_zero_of_odd hΩ_g hmΩ_g fun s hs ↦ by
      simpa [g, neg_smul] using hW_sub hs.1
  have hc := TauCeti.iteratedDeriv_two_comp (f := F) (γ := fun s : ℝ ↦ (μ₀, s • v₀)) (t := 0)
    (by simpa using hF) (contDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const))
  have hd_lin : _root_.deriv (fun s : ℝ ↦ (μ₀, s • v₀)) 0 = (0, v₀) := by
    simpa using (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) μ₀)
      ((hasDerivAt_id (0 : ℝ)).smul_const v₀)).deriv
  have hd2_lin : iteratedDeriv 2 (fun s : ℝ ↦ (μ₀, s • v₀)) 0 = 0 := by
    have heq : (fun s : ℝ ↦ (μ₀, s • v₀)) = fun s ↦ (μ₀, (0 : E)) + s • ((0 : ℝ), v₀) := by
      ext s <;> simp
    rw [heq]; exact congrFun (TauCeti.iteratedDeriv_two_const_add_smul
      (𝕜 := ℝ) ((μ₀, (0 : E))) ((0 : ℝ), v₀)) 0
  rw [show F ∘ (fun s : ℝ ↦ (μ₀, s • v₀)) = fun s ↦ g (μ₀, s) from rfl,
    iteratedDeriv_succ, iteratedDeriv_one, hdd0] at hc
  simpa [hd_lin, hd2_lin] using hc.symm
end JetHelpers

/-! ### 2. Bifurcation Direction, Pitchfork Curvature, and Odd Symmetry -/

section DirectionAndCurvature
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **First-order Crandall–Rabinowitz bifurcation direction**: for any $\ell_0 \in Y^*$ with
$\ker \ell_0 = \mathrm{ran}\, L_0$,
$\mu'(0) = -\ell_0(D^2_{x,x} F(\mu_0, 0)(v_0, v_0)) / (2\,\ell_0(L_1 v_0))$. -/
theorem deriv_crandallRabinowitzParam_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) {ℓ₀ : Y →L[ℝ] ℝ}
    (hker : LinearMap.ker (ℓ₀ : Y →ₗ[ℝ] ℝ) = (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    _root_.deriv (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl) 0 =
      -ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀)) /
        (2 * ℓ₀ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀)) := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hd1⟩ :=
    crandallRabinowitzParam_spec hU hmem hk hF h hZ_cl hZ_compl
  obtain ⟨hne, hscale⟩ := apply_transversal_ne_zero_of_ker_eq_range h hker
  rw [hd1, deriv_deriv_crandallRabinowitzReducedFn_zero hU hmem hk hF h hZ_cl hZ_compl, ← hscale,
    smul_apply, smul_eq_mul]
  field_simp

/-- **Transcritical Crandall–Rabinowitz local inversion**: when
$D^2_{x,x} F(\mu_0, 0)(v_0, v_0) \notin \mathrm{ran}\, L_0$, $\mu'(0) \ne 0$ and the nontrivial
branch inverts to a $C^k$ curve $\mu \mapsto x(\sigma(\mu))$ over $(\mu_0 - \eta_1, \mu_0 +
\eta_1)$. -/
theorem exists_crandallRabinowitz_transcritical_inverse {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (htrans_quad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∉
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    let μCurve := crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl
    let xCurve := crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl
    _root_.deriv μCurve 0 ≠ 0 ∧
      ∃ η₁ > (0 : ℝ), ∃ sBranch : ℝ → ℝ,
        ContDiffOn ℝ k sBranch (Ioo (μ₀ - η₁) (μ₀ + η₁)) ∧ sBranch μ₀ = 0 ∧
        _root_.deriv sBranch μ₀ ≠ 0 ∧
        (∀ a ∈ Ioo (μ₀ - η₁) (μ₀ + η₁), μCurve (sBranch a) = a ∧ F (a, xCurve (sBranch a)) = 0) ∧
        (∀ a ∈ Ioo (μ₀ - η₁) (μ₀ + η₁), a ≠ μ₀ → xCurve (sBranch a) ≠ 0) := by
  intro μCurve xCurve
  have hℓ_ne : crandallRabinowitzDual h (fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀)) ≠ 0 := by
    intro h0; apply htrans_quad; rw [← ker_crandallRabinowitzDual h]; exact h0
  have hd_ne : _root_.deriv μCurve 0 ≠ 0 := by
    rw [deriv_crandallRabinowitzParam_zero hU hmem hk hF h hZ_cl hZ_compl
      (ker_crandallRabinowitzDual h), crandallRabinowitzDual_apply_transversal, mul_one]
    exact div_ne_zero (neg_ne_zero.mpr hℓ_ne) two_ne_zero
  refine ⟨hd_ne, ?_⟩
  obtain ⟨ε, hε, W, -, -, -, -, -, -, -, -, -, hne_x, hbr, -⟩ :=
    exists_crandallRabinowitz_open_nhds hU hmem hk hF h hZ_cl hZ_compl
  obtain ⟨η₀, hη₀, δ₀, hδ₀, hf_cd, -, hf0, hds0, hmix⟩ :=
    exists_rect_contDiffOn_crandallRabinowitzReducedFn hU hmem hk hF h hZ_cl hZ_compl
  have huu_ne : _root_.deriv (_root_.deriv (fun s ↦
      crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ₀, s))) 0 ≠ 0 := by
    rwa [deriv_deriv_crandallRabinowitzReducedFn_zero hU hmem hk hF h hZ_cl hZ_compl]
  obtain ⟨ε₂, hε₂, η₂, hη₂, -, sBranch, hsB_cd, hsB0, -, hsB_ne, hsB_f0, -, -, hsB_d_ne, -⟩ :=
    exists_transcritical_branch (isOpen_Ioo.prod isOpen_Ioo)
      (⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ :
        (μ₀, (0 : ℝ)) ∈ Ioo (μ₀ - η₀) (μ₀ + η₀) ×ˢ Ioo (-δ₀) δ₀)
      hk hf_cd (fun a ha ↦ hf0 a ha.1) hds0 (by rw [hmix]; exact one_ne_zero) huu_ne
  obtain ⟨ε₁, hε₁, η₁_spec, hη₁_spec, -, -, -, -, -, -, hf_iff₁, -⟩ :=
    crandallRabinowitzParam_spec hU hmem hk hF h hZ_cl hZ_compl
  have hsB_cont0 : ContinuousAt sBranch μ₀ :=
    (hsB_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).continuousAt
  let r_s := min ε (min ε₁ ε₂)
  have hr_s : 0 < r_s := lt_min hε (lt_min hε₁ hε₂)
  have hpre_s : sBranch ⁻¹' Ioo (-r_s) r_s ∈ 𝓝 μ₀ :=
    hsB_cont0.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [hsB0]; exact ⟨neg_neg_of_pos hr_s, hr_s⟩))
  let r_a := min η₂ η₁_spec
  have hr_a : 0 < r_a := lt_min hη₂ hη₁_spec
  obtain ⟨η₁, hη₁, hη₁_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
      μ₀ ∈ Ioo (μ₀ - r_a) (μ₀ + r_a))) hpre_s)
  have hη₁_mem : ∀ a ∈ Ioo (μ₀ - η₁) (μ₀ + η₁),
      a ∈ Ioo (μ₀ - η₂) (μ₀ + η₂) ∧ a ∈ Ioo (μ₀ - η₁_spec) (μ₀ + η₁_spec) ∧
      sBranch a ∈ Ioo (-ε) ε ∧ sBranch a ∈ Ioo (-ε₁) ε₁ := fun a ha ↦ by
    obtain ⟨ha_min, hs_min⟩ := hη₁_ball (by rwa [Real.ball_eq_Ioo])
    have hr1 : r_s ≤ ε := min_le_left _ _
    have hr2 : r_s ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨⟨by linarith [ha_min.1, min_le_left η₂ η₁_spec],
        by linarith [ha_min.2, min_le_left η₂ η₁_spec]⟩,
      ⟨by linarith [ha_min.1, min_le_right η₂ η₁_spec],
        by linarith [ha_min.2, min_le_right η₂ η₁_spec]⟩,
      ⟨by linarith [hs_min.1], by linarith [hs_min.2]⟩,
      ⟨by linarith [hs_min.1], by linarith [hs_min.2]⟩⟩
  refine ⟨η₁, hη₁, sBranch, hsB_cd.mono (fun a ha ↦ (hη₁_mem a ha).1), hsB0, hsB_d_ne,
    fun a ha ↦ ?_, fun a ha hne_a ↦
      hne_x (sBranch a) (hη₁_mem a ha).2.2.1 (hsB_ne a (hη₁_mem a ha).1 hne_a)⟩
  have hμ_a : μCurve (sBranch a) = a := by
    rcases eq_or_ne a μ₀ with rfl | hne_a
    · rw [hsB0]; exact crandallRabinowitzParam_zero hU hmem hk hF h hZ_cl hZ_compl
    · rcases (hf_iff₁ a (hη₁_mem a ha).2.1 (sBranch a) (hη₁_mem a ha).2.2.2).mp
        (hsB_f0 a (hη₁_mem a ha).1) with hs0 | ha_eq
      · exact absurd hs0 (hsB_ne a (hη₁_mem a ha).1 hne_a)
      · exact ha_eq.symm
  refine ⟨hμ_a, ?_⟩
  have hsol_s : F (μCurve (sBranch a), xCurve (sBranch a)) = 0 :=
    (hbr (sBranch a) (hη₁_mem a ha).2.2.1).2
  rwa [hμ_a] at hsol_s

/-- When $D^2_{x,x} F(\mu_0, 0)(v_0, v_0) \in \mathrm{ran}\, L_0$, there exists a unique quadratic
corrector $w_2 \in Z$ solving $L_0 w_2 + D^2_{x,x} F(\mu_0, 0)(v_0, v_0) = 0$. -/
theorem existsUnique_crandallRabinowitzCorrector {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    ∃! w₂ : E, w₂ ∈ Z ∧
      spatialFDeriv (𝕜 := ℝ) F 0 μ₀ w₂ + fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) = 0 := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  let q₀ : (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range :=
    ⟨fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀), hquad⟩
  let w₀ : S.domCompl := -S.equivRange.symm q₀
  refine ⟨(w₀ : E), ⟨w₀.property, ?_⟩, fun w₁ ⟨hw₁_Z, hw₁_eq⟩ ↦ ?_⟩
  · have hLw : spatialFDeriv (𝕜 := ℝ) F 0 μ₀ (w₀ : E) = -q₀.val := by
      rw [Submodule.coe_neg, map_neg, ← S.coe_equivRange (S.equivRange.symm q₀),
        S.equivRange.apply_symm_apply]
    rw [hLw, neg_add_cancel]
  · have hdiff_ker : w₁ - (w₀ : E) ∈ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker := by
      change spatialFDeriv (𝕜 := ℝ) F 0 μ₀ (w₁ - (w₀ : E)) = 0
      rw [map_sub, eq_neg_of_add_eq_zero_left hw₁_eq, Submodule.coe_neg, map_neg,
        ← S.coe_equivRange (S.equivRange.symm q₀), S.equivRange.apply_symm_apply, sub_self]
    rw [h.ker_eq] at hdiff_ker
    have h0 := Submodule.disjoint_def.mp hZ_compl.disjoint (w₁ - (w₀ : E)) hdiff_ker
      (Z.sub_mem hw₁_Z w₀.property)
    exact sub_eq_zero.mp h0

/-- The unique quadratic corrector $w_2 \in Z$ solving
$L_0 w_2 + D^2_{x,x} F(\mu_0, 0)(v_0, v_0) = 0$. -/
noncomputable def crandallRabinowitzCorrector {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) : E :=
  (existsUnique_crandallRabinowitzCorrector h hZ_cl hZ_compl hquad).choose

/-- Defining `ExistsUnique.choose` unfolding of `crandallRabinowitzCorrector`. -/
theorem crandallRabinowitzCorrector_def {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    crandallRabinowitzCorrector h hZ_cl hZ_compl hquad =
      (existsUnique_crandallRabinowitzCorrector h hZ_cl hZ_compl hquad).choose := by rfl

/-- The quadratic corrector `crandallRabinowitzCorrector` lies in the chosen complement $Z$. -/
@[simp] theorem crandallRabinowitzCorrector_mem {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    crandallRabinowitzCorrector h hZ_cl hZ_compl hquad ∈ Z :=
  (existsUnique_crandallRabinowitzCorrector h hZ_cl hZ_compl hquad).choose_spec.1.1

/-- Defining linear equation $L_0 w_2 + D^2_{x,x} F(\mu_0, 0)(v_0, v_0) = 0$ for
`crandallRabinowitzCorrector`. -/
@[grind =] theorem spatialFDeriv_crandallRabinowitzCorrector_add {F : ℝ × E → Y} {μ₀ : ℝ}
    {v₀ : E} (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    spatialFDeriv (𝕜 := ℝ) F 0 μ₀ (crandallRabinowitzCorrector h hZ_cl hZ_compl hquad) +
      fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) = 0 :=
  (existsUnique_crandallRabinowitzCorrector h hZ_cl hZ_compl hquad).choose_spec.1.2

/-- Joint-Fréchet form of the defining equation
$D F(\mu_0, 0)(0, w_2) + D^2 F(\mu_0, 0)((0, v_0), (0, v_0)) = 0$ for
`crandallRabinowitzCorrector`. -/
@[simp, grind =] theorem fderiv_crandallRabinowitzCorrector_add {F : ℝ × E → Y} {μ₀ : ℝ}
    {v₀ : E} (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    fderiv ℝ F (μ₀, 0) (0, crandallRabinowitzCorrector h hZ_cl hZ_compl hquad) +
      fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) = 0 := by
  simpa only [spatialFDeriv_apply] using
    spatialFDeriv_crandallRabinowitzCorrector_add h hZ_cl hZ_compl hquad

/-- Uniqueness characterization of `crandallRabinowitzCorrector` in $Z$. -/
theorem crandallRabinowitzCorrector_unique {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) {w : E} (hwZ : w ∈ Z)
    (hw_eq : spatialFDeriv (𝕜 := ℝ) F 0 μ₀ w +
      fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) = 0) :
    w = crandallRabinowitzCorrector h hZ_cl hZ_compl hquad :=
  (existsUnique_crandallRabinowitzCorrector h hZ_cl hZ_compl hquad).choose_spec.2 w ⟨hwZ, hw_eq⟩

/-- Identification $w_2 = D^2_{u,u}\psi(\mu_0, 0)(v_0, v_0)$ between `crandallRabinowitzCorrector`
and the second derivative of the Lyapunov–Schmidt complementary map. -/
theorem crandallRabinowitzCorrector_eq_fderiv_complementMap {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    ((fderiv ℝ (fderiv ℝ ((crandallRabinowitzSplitting h hZ_cl hZ_compl).complementMap hU hmem hF
        (WithTop.coe_ne_zero.mpr (by simp)))) (μ₀, 0) (0, ⟨v₀, h.mem_ker⟩)
        (0, ⟨v₀, h.mem_ker⟩) : Z) : E) =
      crandallRabinowitzCorrector h hZ_cl hZ_compl hquad := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  have hk2 : (2 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) := WithTop.coe_le_coe.mpr (add_le_add_left hk 1)
  let w := fderiv ℝ (fderiv ℝ (S.complementMap hU hmem hF (WithTop.coe_ne_zero.mpr (by simp))))
    (μ₀, 0) (0, ⟨v₀, h.mem_ker⟩) (0, ⟨v₀, h.mem_ker⟩)
  refine crandallRabinowitzCorrector_unique h hZ_cl hZ_compl hquad w.property ?_
  have hjet := S.fderiv_fderiv_complementMap_inr_inr hU hmem hF hk2 h.eventually_zero
    ⟨v₀, h.mem_ker⟩ ⟨v₀, h.mem_ker⟩
  have hproj : S.projRange (fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀)) =
      ⟨fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀), hquad⟩ :=
    Submodule.projectionOntoL_apply_left S.isTopCompl_codom.symm ⟨_, hquad⟩
  rw [← S.coe_equivRange w, show w = -S.equivRange.symm ⟨_, hquad⟩ from hjet.trans (by rw [hproj]),
    map_neg, S.equivRange.apply_symm_apply, Submodule.coe_neg, neg_add_cancel]

/-- **First derivative of `crandallRabinowitzCompl` at $s = 0$**: when $2 \le k$ and
$D^2_{x,x} F(\mu_0, 0)(v_0, v_0) \in \mathrm{ran}\, L_0$, $(z'(0) : E) = \tfrac{1}{2} w_2$. -/
theorem deriv_crandallRabinowitzCompl_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 2 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    ((_root_.deriv (crandallRabinowitzCompl hU hmem (one_le_two.trans hk) hF h hZ_cl hZ_compl)
      0 : Z) : E) = (2 : ℝ)⁻¹ • crandallRabinowitzCorrector h hZ_cl hZ_compl hquad := by
  let hk1 : (1 : ℕ∞) ≤ k := one_le_two.trans hk
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  let μ := crandallRabinowitzParam hU hmem hk1 hF h hZ_cl hZ_compl
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hk1_ne : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
    fun h0 ↦ absurd (WithTop.coe_inj.mp h0 ▸ hk1) (by norm_num)
  have hk2_wt : (2 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) := WithTop.coe_le_coe.mpr (add_le_add_left hk1 1)
  have : CompleteSpace Z := hZ_cl.completeSpace_coe
  have hdμ0 : _root_.deriv μ 0 = 0 := by
    rw [deriv_crandallRabinowitzParam_zero hU hmem hk1 hF h hZ_cl hZ_compl
      (ker_crandallRabinowitzDual h)]
    have h0 : crandallRabinowitzDual h (fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀)) = 0 := by
      change fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
        LinearMap.ker (crandallRabinowitzDual h : Y →ₗ[ℝ] ℝ)
      rwa [ker_crandallRabinowitzDual]
    rw [h0, neg_zero, zero_div]
  let ψs : ℝ × ℝ → S.domCompl := fun q ↦ S.complementMap hU hmem hF hk0 (h.paramKerEmbed q)
  obtain ⟨U₀, -, hU₀_open, hμU₀, -, -, hψ_cd, -, -, -⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hU hmem hF hk0 h.apply_zero
  have hemb_0 := h.paramKerEmbed_zero_right μ₀
  have hpre : h.paramKerEmbed ⁻¹' U₀ ∈ 𝓝 (μ₀, (0 : ℝ)) :=
    (hU₀_open.preimage h.paramKerEmbed.continuous).mem_nhds (by simpa [hemb_0] using hμU₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre; obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  obtain ⟨η₂, hη₂, hA_sub⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨δ₂, hδ₂, hB_sub⟩ := Metric.mem_nhds_iff.mp hB
  let R₂ := Ioo (μ₀ - η₂) (μ₀ + η₂) ×ˢ Ioo (-δ₂) δ₂
  have hR₂_sub : R₂ ⊆ h.paramKerEmbed ⁻¹' U₀ := fun ⟨a, s⟩ ⟨ha, hs⟩ ↦
    hAB ⟨hA_sub (by rwa [Real.ball_eq_Ioo]), hB_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩
  have hψs_cd : ContDiffOn ℝ (k + 1 : ℕ∞) ψs R₂ :=
    hψ_cd.comp h.paramKerEmbed.contDiff.contDiffOn hR₂_sub
  have hR₂_star : ∀ q ∈ R₂, ∀ t ∈ Icc (0 : ℝ) 1, (q.1, t * q.2) ∈ R₂ :=
    fun ⟨_, s⟩ ⟨ha, hs⟩ _ ht ↦
      ⟨ha, by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hG_at : DifferentiableAt ℝ (dividedSlope ψs) (μ₀, 0) :=
    ((contDiffOn_dividedSlope (isOpen_Ioo.prod isOpen_Ioo) hR₂_star hψs_cd).contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).differentiableAt hk1_ne
  obtain ⟨ε, hε, -, -, -, -, hμ_cd, -, -, -, -, -, -, -, -⟩ :=
    exists_crandallRabinowitz_open_nhds hU hmem hk1 hF h hZ_cl hZ_compl
  have hμ_hd : HasDerivAt μ 0 0 :=
    (((hμ_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩)).differentiableAt
      hk1_ne).hasDerivAt).congr_deriv hdμ0
  have hμ0 : μ 0 = μ₀ := crandallRabinowitzParam_zero hU hmem hk1 hF h hZ_cl hZ_compl
  have hpair_hd : HasDerivAt (fun s : ℝ ↦ (μ s, s)) (0, 1) 0 :=
    HasDerivAt.prodMk hμ_hd (hasDerivAt_id 0)
  have hG_hd : HasFDerivAt (dividedSlope ψs) (fderiv ℝ (dividedSlope ψs) (μ₀, 0)) (μ 0, 0) := by
    rw [hμ0]; exact hG_at.hasFDerivAt
  have hz_hd : HasDerivAt (crandallRabinowitzCompl hU hmem hk1 hF h hZ_cl hZ_compl)
      (fderiv ℝ (dividedSlope ψs) (μ₀, 0) (0, 1)) 0 := by
    rw [funext (crandallRabinowitzCompl_def hU hmem hk1 hF h hZ_cl hZ_compl)]
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (μ s, s)) 0 hG_hd hpair_hd
  have hG_slice : fderiv ℝ (dividedSlope ψs) (μ₀, 0) (0, 1) =
      _root_.deriv (fun s ↦ dividedSlope ψs (μ₀, s)) 0 := by
    have hu : Function.uncurry (fun a s ↦ dividedSlope ψs (a, s)) = dividedSlope ψs := rfl
    have hs := (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun a s ↦ dividedSlope ψs (a, s))
      hG_at).deriv
    rw [hu] at hs; exact hs.symm
  rw [hz_hd.deriv, hG_slice, deriv_dividedSlope_snd_zero (isOpen_Ioo.prod isOpen_Ioo)
    (hψs_cd.of_le hk2_wt) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    Submodule.coe_smul]
  congr 1
  have hψs_at2 : ContDiffAt ℝ 2 ψs (μ₀, 0) :=
    (hψs_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).of_le hk2_wt
  have hs2 := TauCeti.fderiv_fderiv_slice_right_apply hψs_at2 1 1
  rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hs2
  have hdd_ψs : _root_.deriv (_root_.deriv (fun s ↦ ψs (μ₀, s))) 0 =
      fderiv ℝ (fderiv ℝ ψs) (μ₀, 0) (0, 1) (0, 1) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hs2
  have hψ_at2 : ContDiffAt ℝ 2 (S.complementMap hU hmem hF hk0) (μ₀, 0) :=
    (S.contDiffAt_complementMap_base hU hmem hF hk0).of_le hk2_wt
  have hcrit_ψ : fderiv ℝ (S.complementMap hU hmem hF hk0) (h.paramKerEmbed (μ₀, 0)) = 0 := by
    rw [hemb_0]; exact S.fderiv_complementMap_zero hU hmem hF (one_le_two.trans hk2_wt)
      h.eventually_zero
  rw [hdd_ψs, show ψs = S.complementMap hU hmem hF hk0 ∘ h.paramKerEmbed from rfl,
    TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero (hemb_0 ▸ hψ_at2)
      h.paramKerEmbed.contDiff.contDiffAt hcrit_ψ (0, 1) (0, 1), hemb_0,
    h.paramKerEmbed.fderiv,
    show h.paramKerEmbed (0, 1) = (0, ⟨v₀, h.mem_ker⟩) by ext <;> simp]
  exact crandallRabinowitzCorrector_eq_fderiv_complementMap hU hmem hk1 hF h hZ_cl hZ_compl hquad

/-- **Second derivative of `crandallRabinowitzState` at $s = 0$**: when $2 \le k$ and
$D^2_{x,x} F(\mu_0, 0)(v_0, v_0) \in \mathrm{ran}\, L_0$, $x''(0) = w_2$. -/
theorem iteratedDeriv_two_crandallRabinowitzState_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 2 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    iteratedDeriv 2 (crandallRabinowitzState hU hmem (one_le_two.trans hk) hF h hZ_cl hZ_compl)
      0 = crandallRabinowitzCorrector h hZ_cl hZ_compl hquad := by
  let hk1 : (1 : ℕ∞) ≤ k := one_le_two.trans hk
  obtain ⟨ε, hε, -, -, -, -, -, hz_cd, -, -, -, -, -, -, -⟩ :=
    exists_crandallRabinowitz_open_nhds hU hmem hk1 hF h hZ_cl hZ_compl
  have hz_at2 : ContDiffAt ℝ 2
      (crandallRabinowitzCompl hU hmem hk1 hF h hZ_cl hZ_compl) 0 :=
    (hz_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩)).of_le
      (WithTop.coe_le_coe.mpr hk)
  have hg_at2 : ContDiffAt ℝ 2
      (fun s : ℝ ↦ (crandallRabinowitzCompl hU hmem hk1 hF h hZ_cl hZ_compl s : E)) 0 :=
    Z.subtypeL.contDiff.contDiffAt.comp 0 hz_at2
  have hdg : _root_.deriv
      (fun s : ℝ ↦ (crandallRabinowitzCompl hU hmem hk1 hF h hZ_cl hZ_compl s : E)) 0 =
      ((_root_.deriv (crandallRabinowitzCompl hU hmem hk1 hF h hZ_cl hZ_compl) 0 : Z) : E) :=
    (Z.subtypeL.hasFDerivAt.comp_hasDerivAt 0
      (hz_at2.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [funext (crandallRabinowitzState_def hU hmem hk1 hF h hZ_cl hZ_compl),
    iteratedDeriv_two_cr_state_zero hg_at2, hdg,
    deriv_crandallRabinowitzCompl_zero hU hmem hk hF h hZ_cl hZ_compl hquad, smul_smul]
  norm_num

/-- **Second-order Crandall–Rabinowitz pitchfork curvature**: for $2 \le k$ ($F \in C^3$), when
$\ell_0(D^2_{x,x} F(\mu_0, 0)(v_0, v_0)) = 0$ (with $\ker \ell_0 = \mathrm{ran}\, L_0$),
$\mu'(0) = 0$ and $\mu''(0) = -\ell_0\bigl(D^3_{x,x,x} F(\mu_0, 0)(v_0, v_0, v_0) + 3\,D^2_{x,x}
F(\mu_0, 0)(v_0, w_2)\bigr) / (3\,\ell_0(L_1 v_0))$. -/
theorem iteratedDeriv_two_crandallRabinowitzParam_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 2 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) {ℓ₀ : Y →L[ℝ] ℝ}
    (hker : LinearMap.ker (ℓ₀ : Y →ₗ[ℝ] ℝ) = (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range)
    (hquad0 : ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀)) = 0) :
    let hk1 : (1 : ℕ∞) ≤ k := one_le_two.trans hk
    let hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range := hker ▸ hquad0
    let w₂ := crandallRabinowitzCorrector h hZ_cl hZ_compl hquad
    let μ := crandallRabinowitzParam hU hmem hk1 hF h hZ_cl hZ_compl
    _root_.deriv μ 0 = 0 ∧
      iteratedDeriv 2 μ 0 =
        -ℓ₀ (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (μ₀, 0) (0, v₀) (0, v₀) (0, v₀) +
            (3 : ℝ) • fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, w₂)) /
          (3 * ℓ₀ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀)) := by
  intro hk1 hquad w₂ μ
  have hd0 : _root_.deriv μ 0 = 0 := by
    rw [deriv_crandallRabinowitzParam_zero hU hmem hk1 hF h hZ_cl hZ_compl hker, hquad0,
      neg_zero, zero_div]
  refine ⟨hd0, ?_⟩
  let f := crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hk3 : (3 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) := WithTop.coe_le_coe.mpr (add_le_add_left hk 1)
  obtain ⟨ε₁, hε₁, η₁, hη₁, hf_cd₁, hμ_cd₁, hμ0, hμ_mem₁, -, hG_iff₁, -, -⟩ :=
    crandallRabinowitzParam_spec hU hmem hk1 hF h hZ_cl hZ_compl
  obtain ⟨η₀, hη₀, _, _, -, -, hf0_rect, -, hmix⟩ :=
    exists_rect_contDiffOn_crandallRabinowitzReducedFn hU hmem hk1 hF h hZ_cl hZ_compl
  have hIoo_ε₁ : Ioo (-ε₁) ε₁ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε₁, hε₁⟩
  have hμ_at2 : ContDiffAt ℝ 2 μ 0 :=
    (hμ_cd₁.contDiffAt hIoo_ε₁).of_le (WithTop.coe_le_coe.mpr hk)
  have hG_zero : ∀ᶠ s in 𝓝 (0 : ℝ), dividedSlope f (μ s, s) = 0 := by
    filter_upwards [hIoo_ε₁] with s hs using (hG_iff₁ (μ s) (hμ_mem₁ s hs) s hs).mpr rfl
  have hf_triv : ∀ a, (a, (0 : ℝ)) ∈ Ioo (μ₀ - min η₁ η₀) (μ₀ + min η₁ η₀) ×ˢ Ioo (-ε₁) ε₁ →
      f (a, 0) = 0 := fun a ha ↦
    hf0_rect a ⟨by linarith [ha.1.1, min_le_right η₁ η₀], by linarith [ha.1.2, min_le_right η₁ η₀]⟩
  have hf_cd3 : ContDiffOn ℝ 3 f (Ioo (μ₀ - min η₁ η₀) (μ₀ + min η₁ η₀) ×ˢ Ioo (-ε₁) ε₁) :=
    (hf_cd₁.mono (fun q (hq : q ∈ Ioo (μ₀ - min η₁ η₀) (μ₀ + min η₁ η₀) ×ˢ Ioo (-ε₁) ε₁) ↦
      ⟨⟨by linarith [hq.1.1, min_le_left η₁ η₀], by linarith [hq.1.2, min_le_left η₁ η₀]⟩,
        hq.2⟩)).of_le hk3
  have hd2_μ := deriv_deriv_param_uncond (isOpen_Ioo.prod isOpen_Ioo)
    ⟨⟨by linarith [lt_min hη₁ hη₀], by linarith [lt_min hη₁ hη₀]⟩, ⟨neg_neg_of_pos hε₁, hε₁⟩⟩
    hf_cd3 hf_triv hmix hμ_at2 hμ0 hd0 hG_zero
  let ℓ_norm := crandallRabinowitzDual h
  let G₀ : E → ℝ := fun x ↦ ℓ_norm (F (μ₀, x))
  let γ : ℝ → E := fun s ↦ s • v₀ +
    (S.complementMap hU hmem hF hk0 (h.paramKerEmbed (μ₀, s)) : E)
  have hF_at3 : ContDiffAt ℝ 3 F (μ₀, 0) := (hF.contDiffAt (hU.mem_nhds hmem)).of_le hk3
  have hG₀_at3 : ContDiffAt ℝ 3 G₀ 0 :=
    ℓ_norm.contDiff.contDiffAt.comp 0 (hF_at3.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  have hcrit_G₀ : fderiv ℝ G₀ 0 = 0 := by
    have hd : HasFDerivAt G₀ (ℓ_norm.comp (spatialFDeriv (𝕜 := ℝ) F 0 μ₀)) 0 :=
      ℓ_norm.hasFDerivAt.comp 0 (hasFDerivAt_timeSlice (hF_at3.differentiableAt (by norm_num)))
    rw [hd.fderiv]; ext v; simp only [ContinuousLinearMap.comp_apply, zero_apply]
    change spatialFDeriv (𝕜 := ℝ) F 0 μ₀ v ∈ LinearMap.ker (ℓ_norm : Y →ₗ[ℝ] ℝ)
    rw [ker_crandallRabinowitzDual]; exact ⟨v, rfl⟩
  have hemb_0 := h.paramKerEmbed_zero_right μ₀
  have hψ_at3 : ContDiffAt ℝ 3 (S.complementMap hU hmem hF hk0) (μ₀, 0) :=
    (S.contDiffAt_complementMap_base hU hmem hF hk0).of_le hk3
  let ψ₀ : ℝ → S.domCompl := fun s ↦ S.complementMap hU hmem hF hk0 (h.paramKerEmbed (μ₀, s))
  have hψ₀_at3 : ContDiffAt ℝ 3 ψ₀ 0 :=
    ((hemb_0 ▸ hψ_at3).comp (μ₀, 0) h.paramKerEmbed.contDiff.contDiffAt).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hγ_at3 : ContDiffAt ℝ 3 γ 0 :=
    (contDiffAt_id.smul contDiffAt_const).add
      (S.domCompl.subtypeL.contDiff.contDiffAt.comp 0 hψ₀_at3)
  have hγ0 : γ 0 = 0 := by
    change (0 : ℝ) • v₀ + (S.complementMap hU hmem hF hk0 (h.paramKerEmbed (μ₀, 0)) : E) = 0
    rw [hemb_0]; simp
  have hd_ψ₀ : _root_.deriv ψ₀ 0 = (0 : S.domCompl) := by
    have hψ_d : HasFDerivAt (S.complementMap hU hmem hF hk0)
        (0 : (ℝ × (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker) →L[ℝ] S.domCompl)
        (h.paramKerEmbed (μ₀, 0)) := by
      rw [hemb_0, ← S.fderiv_complementMap_zero hU hmem hF
        ((by norm_num : (1 : WithTop ℕ∞) ≤ 3).trans hk3) h.eventually_zero]
      exact (hψ_at3.differentiableAt (by norm_num)).hasFDerivAt
    have hd := (hψ_d.comp (μ₀, (0 : ℝ)) h.paramKerEmbed.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) μ₀) (hasDerivAt_id 0))
    simpa [ψ₀, Function.comp_def] using hd.deriv
  let ιZ : S.domCompl →L[ℝ] E := S.domCompl.subtypeL
  have hd_γ : _root_.deriv γ 0 = v₀ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v₀) v₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₀
    have h2 : HasDerivAt (ιZ ∘ ψ₀) 0 0 := by
      simpa [hd_ψ₀] using ιZ.hasFDerivAt.comp_hasDerivAt 0
        ((hψ₀_at3.differentiableAt (by norm_num)).hasDerivAt)
    simpa [γ, ψ₀, ιZ, Function.comp_def] using (h1.fun_add h2).deriv
  have hd2_γ : iteratedDeriv 2 γ 0 = w₂ := by
    have hZ_ψ_c2 : ContDiffAt ℝ 2 (ιZ ∘ ψ₀) 0 :=
      ιZ.contDiff.contDiffAt.comp 0 (hψ₀_at3.of_le (by norm_num))
    have hev_dγ : _root_.deriv γ =ᶠ[𝓝 0] fun s ↦ v₀ + _root_.deriv (ιZ ∘ ψ₀) s := by
      filter_upwards [((hZ_ψ_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
        fun _ hs ↦ hs.differentiableAt one_ne_zero] with s hs
      have h1 : HasDerivAt (fun t : ℝ ↦ t • v₀) v₀ s :=
        by simpa using (hasDerivAt_id s).smul_const v₀
      exact (h1.fun_add hs.hasDerivAt).deriv
    have h1 : iteratedDeriv 2 γ 0 = iteratedDeriv 2 (ιZ ∘ ψ₀) 0 := by
      have hd_Zψ1 : DifferentiableAt ℝ (_root_.deriv (ιZ ∘ ψ₀)) 0 := by
        rw [show _root_.deriv (ιZ ∘ ψ₀) = fun s ↦ fderiv ℝ (ιZ ∘ ψ₀) s 1 from
          funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
        exact ((hZ_ψ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt one_ne_zero
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dγ.deriv_eq,
        ((hasDerivAt_const (0 : ℝ) v₀).fun_add hd_Zψ1.hasDerivAt).deriv, zero_add,
        iteratedDeriv_succ, iteratedDeriv_one]
    have h2 : iteratedDeriv 2 (ιZ ∘ ψ₀) 0 = ((iteratedDeriv 2 ψ₀ (0 : ℝ) : S.domCompl) : E) := by
      have hc := TauCeti.iteratedDeriv_two_comp (f := ιZ) (γ := ψ₀) (t := (0 : ℝ))
        ιZ.contDiff.contDiffAt (hψ₀_at3.of_le (by norm_num))
      have hZ2 : fderiv ℝ (fderiv ℝ (ιZ : S.domCompl → E)) (ψ₀ 0) = 0 := by
        rw [show fderiv ℝ (ιZ : S.domCompl → E) = fun _ ↦ ιZ from funext fun _ ↦ ιZ.fderiv,
          fderiv_const_apply]
      rw [hc, hZ2, ιZ.fderiv]; simp [ιZ]
    have h3 : iteratedDeriv 2 ψ₀ (0 : ℝ) =
        fderiv ℝ (fderiv ℝ (S.complementMap hU hmem hF hk0)) (μ₀, 0)
          (0, ⟨v₀, h.mem_ker⟩) (0, ⟨v₀, h.mem_ker⟩) := by
      let γ_emb : ℝ → ℝ × (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker :=
        fun s ↦ h.paramKerEmbed (μ₀, s)
      have hγ_emb0 : γ_emb 0 = (μ₀, 0) := hemb_0
      have hc := TauCeti.iteratedDeriv_two_comp
        (f := S.complementMap hU hmem hF hk0) (γ := γ_emb) (t := (0 : ℝ))
        (by rw [hγ_emb0]; exact hψ_at3.of_le (by norm_num))
        (h.paramKerEmbed.contDiff.contDiffAt.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
      have hcrit_ψ : fderiv ℝ (S.complementMap hU hmem hF hk0) (γ_emb 0) = 0 := by
        rw [hγ_emb0]; exact S.fderiv_complementMap_zero hU hmem hF
          ((by norm_num : (1 : WithTop ℕ∞) ≤ 3).trans hk3) h.eventually_zero
      have hd_emb : _root_.deriv γ_emb 0 = (0, ⟨v₀, h.mem_ker⟩) := by
        have hd := h.paramKerEmbed.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) μ₀) (hasDerivAt_id 0))
        simpa [γ_emb, Function.comp_def] using hd.deriv
      change iteratedDeriv 2 (S.complementMap hU hmem hF hk0 ∘ γ_emb) 0 = _
      rw [hc, hcrit_ψ, hγ_emb0, hd_emb]; simp
    rw [h1, h2, h3]
    exact crandallRabinowitzCorrector_eq_fderiv_complementMap hU hmem hk1 hF h hZ_cl hZ_compl hquad
  have hf_slice_eq : (fun s ↦ f (μ₀, s)) = G₀ ∘ γ :=
    funext fun s ↦ crandallRabinowitzReducedFn_def hU hmem hF h hZ_cl hZ_compl μ₀ s
  have hf3_val : iteratedDeriv 3 (fun s ↦ f (μ₀, s)) 0 =
      ℓ_norm (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (μ₀, 0) (0, v₀) (0, v₀) (0, v₀) +
        (3 : ℝ) • fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, w₂)) := by
    have hG₀_2 : ∀ a b : E, fderiv ℝ (fderiv ℝ G₀) 0 a b =
        ℓ_norm (fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, a) (0, b)) := fun a b ↦ by
      have hlin := TauCeti.fderiv_fderiv_comp_apply (f := ℓ_norm) (φ := fun x : E ↦ F (μ₀, x))
        ℓ_norm.contDiff.contDiffAt
        ((hF_at3.of_le (by norm_num)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)) a b
      have hℓ2 : fderiv ℝ (fderiv ℝ ℓ_norm) (F (μ₀, 0)) = 0 := by
        rw [show fderiv ℝ ℓ_norm = fun _ ↦ ℓ_norm from funext fun _ ↦ ℓ_norm.fderiv,
          fderiv_const_apply]
      change fderiv ℝ (fderiv ℝ (ℓ_norm ∘ fun x : E ↦ F (μ₀, x))) 0 a b = _
      rw [hlin, hℓ2, ℓ_norm.fderiv, zero_apply, zero_apply, zero_add,
        TauCeti.fderiv_fderiv_slice_right_apply (hF_at3.of_le (by norm_num)) a b]
    rw [hf_slice_eq, iteratedDeriv_three_comp_of_fderiv_zero hG₀_at3 hγ_at3 hγ0 hcrit_G₀,
      hd_γ, hd2_γ, fderiv_three_linear_slice_right ℓ_norm hF_at3 v₀ v₀ v₀, hG₀_2 v₀ w₂,
      map_add, map_smul, smul_eq_mul]
  obtain ⟨hne, hscale⟩ := apply_transversal_ne_zero_of_ker_eq_range h hker
  rw [hd2_μ, hf3_val, show ℓ_norm = _ from hscale.symm, smul_apply, smul_eq_mul]
  field_simp

/-- Under odd spatial symmetry $F(\mu, -x) = -F(\mu, x)$ near $(\mu_0, 0)$, the quadratic spatial
derivative $D^2_{x,x} F(\mu_0, 0)(v_0, v_0)$ and `crandallRabinowitzCorrector` both vanish. -/
theorem crandallRabinowitzCorrector_eq_zero_of_odd {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hodd : ∀ᶠ q : ℝ × E in 𝓝 (μ₀, 0), F (q.1, -q.2) = -F q) :
    fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) = 0 ∧
      ∀ hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
          (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range,
        crandallRabinowitzCorrector h hZ_cl hZ_compl hquad = 0 := by
  have hquad0 := fderiv_fderiv_apply_zero_of_odd (v₀ := v₀) h.contDiffAt hodd
  refine ⟨hquad0, fun hquad ↦ ?_⟩
  exact (crandallRabinowitzCorrector_unique h hZ_cl hZ_compl hquad Z.zero_mem
    (by rw [map_zero, hquad0, add_zero])).symm

/-- **Odd-symmetry parity of the Crandall–Rabinowitz branch**: if $F(\mu, -x) = -F(\mu, x)$ near
$(\mu_0, 0)$ ($1 \le k$), then $D^2_{x,x} F(\mu_0, 0)(v_0, v_0) = 0$, $w_2 = 0$,
$\mu(-s) = \mu(s)$, $z(-s) = z(s)$, and $x(-s) = -x(s)$ for all $|s|$ sufficiently small. -/
theorem crandallRabinowitz_even_odd_of_odd {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z)
    (hodd : ∀ᶠ q : ℝ × E in 𝓝 (μ₀, 0), F (q.1, -q.2) = -F q) :
    let μ := crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl
    let z := crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl
    let x := crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl
    fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) = 0 ∧
      (∀ hquad : fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀) ∈
          (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range,
        crandallRabinowitzCorrector h hZ_cl hZ_compl hquad = 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), μ (-s) = μ s ∧ z (-s) = z s ∧ x (-s) = -x s) := by
  intro μ z x
  obtain ⟨hquad0, hw2_0⟩ := crandallRabinowitzCorrector_eq_zero_of_odd h hZ_cl hZ_compl hodd
  refine ⟨hquad0, hw2_0, ?_⟩
  obtain ⟨ε, hε, W, hW_open, hmW, -, hμ_cd, hz_cd, -, hx_cd, -, -, -, hbr, -⟩ :=
    exists_crandallRabinowitz_open_nhds hU hmem hk hF h hZ_cl hZ_compl
  have hIoo : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩
  have hμ_c0 : ContinuousAt μ 0 := hμ_cd.continuousOn.continuousAt hIoo
  have hz_c0 : ContinuousAt z 0 := hz_cd.continuousOn.continuousAt hIoo
  have hx_c0 : ContinuousAt x 0 := hx_cd.continuousOn.continuousAt hIoo
  have hμ_neg_c0 : ContinuousAt (fun s : ℝ ↦ μ (-s)) 0 :=
    ContinuousAt.comp (g := μ) (f := Neg.neg) (by simpa using hμ_c0) continuous_neg.continuousAt
  have hz_neg_c0 : ContinuousAt (fun s : ℝ ↦ z (-s)) 0 :=
    ContinuousAt.comp (g := z) (f := Neg.neg) (by simpa using hz_c0) continuous_neg.continuousAt
  have hx_neg_c0 : ContinuousAt (fun s : ℝ ↦ x (-s)) 0 :=
    ContinuousAt.comp (g := x) (f := Neg.neg) (by simpa using hx_c0) continuous_neg.continuousAt
  have hsol_neg : ∀ᶠ s in 𝓝 (0 : ℝ),
      F (μ (-s), s • v₀ + s • (z (-s) : E)) = 0 := by
    have hev_odd : ∀ᶠ s in 𝓝 (0 : ℝ), F (μ (-s), -x (-s)) = -F (μ (-s), x (-s)) :=
      (hμ_neg_c0.prodMk hx_neg_c0).eventually (by simpa [μ, x] using hodd)
    have hev_in : ∀ᶠ s in 𝓝 (0 : ℝ), -s ∈ Ioo (-ε) ε :=
      continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hIoo)
    filter_upwards [hev_odd, hev_in] with s hso hsi
    have hx_neg : -x (-s) = s • v₀ + s • (z (-s) : E) := by
      rw [show x (-s) = (-s) • v₀ + (-s) • (z (-s) : E) from
        crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl (-s),
        neg_smul, neg_smul, neg_add_rev, neg_neg, neg_neg, add_comm]
    rw [← hx_neg, hso, (hbr (-s) hsi).2, neg_zero]
  obtain ⟨hμ_ev, hz_ev⟩ := eventuallyEq_of_crandallRabinowitz_branch hU hmem hk hF h hZ_cl hZ_compl
    hμ_neg_c0 hz_neg_c0 (by simp [μ]) (by simp [z]) (nhdsWithin_le_nhds hsol_neg)
  filter_upwards [hμ_ev, hz_ev] with s hμs hzs
  refine ⟨hμs, hzs, ?_⟩
  rw [show x (-s) = (-s) • v₀ + (-s) • (z (-s) : E) from
      crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl (-s),
    show x s = s • v₀ + s • (z s : E) from
      crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl s,
    hzs, neg_smul, neg_smul, neg_add]

end DirectionAndCurvature

/-! ### 3. Planar Direction, Curvature, and Odd-Symmetry Witnesses -/

section PlanarDirectionWitnesses

/-- Nonzero transcritical slope $\mu'(0) = 1 \ne 0$ for `planarTranscriticalMap`. -/
theorem deriv_crandallRabinowitzParam_planarTranscriticalMap_ne_zero :
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let μ := crandallRabinowitzParam isOpen_univ (mem_univ (0, 0)) (le_rfl : (1 : ℕ∞) ≤ 1)
      (contDiff_planarTranscriticalMap.contDiffOn.of_le le_top)
      isCrandallRabinowitzAt_planarTranscriticalMap (ContinuousLinearMap.isClosed_ker π₀)
      isCompl_span_single_zero_ker_proj_zero
    _root_.deriv μ 0 = 1 ∧ _root_.deriv μ 0 ≠ 0 := by
  intro π₀ μ
  have hval : _root_.deriv μ 0 = 1 := by
    rw [deriv_crandallRabinowitzParam_zero isOpen_univ (mem_univ (0, 0)) le_rfl _
      isCrandallRabinowitzAt_planarTranscriticalMap (ContinuousLinearMap.isClosed_ker π₀)
      isCompl_span_single_zero_ker_proj_zero (ℓ₀ := π₀)
      (by rw [spatialFDeriv_planarTranscriticalMap]
          exact ker_proj_zero_eq_range_smulRight_proj_one),
      deriv_spatialFDeriv_apply_eq_fderiv_fderiv
        (contDiff_planarTranscriticalMap.contDiffAt.of_le le_top),
      fderiv_fderiv_planarTranscriticalMap_zero, fderiv_fderiv_planarTranscriticalMap_zero]
    simp [π₀]
  exact ⟨hval, hval ▸ one_ne_zero⟩

/-- **Coupled quadratic pitchfork curvature witness**: `coupledQuadraticMap` has identically
vanishing third derivative $D^3 F = 0$, yet its nonzero quadratic corrector $w_2 = 2 e_1 \ne 0$
produces nonzero pitchfork curvature $\mu''(0) = -2 \ne 0$. -/
theorem iteratedDeriv_two_crandallRabinowitzParam_coupledQuadraticMap :
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    fderiv ℝ (fderiv ℝ (fderiv ℝ coupledQuadraticMap)) = 0 ∧
      iteratedDeriv 2 (crandallRabinowitzParam isOpen_univ (mem_univ (0, 0))
        (one_le_two : (1 : ℕ∞) ≤ 2) (contDiff_coupledQuadraticMap.contDiffOn.of_le le_top)
        isCrandallRabinowitzAt_coupledQuadraticMap (ContinuousLinearMap.isClosed_ker π₀)
        isCompl_span_single_zero_ker_proj_zero) 0 = -2 := by
  intro π₀
  refine ⟨fderiv_three_coupledQuadraticMap, ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hker_proj : LinearMap.ker (π₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) =
      (spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0).range := by
    rw [spatialFDeriv_coupledQuadraticMap]; exact ker_proj_zero_eq_range_smulRight_proj_one
  have hquad0 : π₀ (fderiv ℝ (fderiv ℝ coupledQuadraticMap) (0, 0) (0, e0) (0, e0)) = 0 := by
    rw [fderiv_fderiv_coupledQuadraticMap_zero]; simp [π₀, e0]
  have hpitch := (iteratedDeriv_two_crandallRabinowitzParam_zero isOpen_univ (mem_univ (0, 0))
    (le_rfl : (2 : ℕ∞) ≤ 2) (contDiff_coupledQuadraticMap.contDiffOn.of_le le_top)
    isCrandallRabinowitzAt_coupledQuadraticMap (ContinuousLinearMap.isClosed_ker π₀)
    isCompl_span_single_zero_ker_proj_zero hker_proj hquad0).2
  have hw2 : crandallRabinowitzCorrector isCrandallRabinowitzAt_coupledQuadraticMap
      (ContinuousLinearMap.isClosed_ker π₀) isCompl_span_single_zero_ker_proj_zero
      (hker_proj ▸ hquad0) = (2 : ℝ) • e1 := by
    refine (crandallRabinowitzCorrector_unique isCrandallRabinowitzAt_coupledQuadraticMap
      (ContinuousLinearMap.isClosed_ker π₀) isCompl_span_single_zero_ker_proj_zero
      (hker_proj ▸ hquad0) (by simp [π₀, e1]) ?_).symm
    rw [spatialFDeriv_coupledQuadraticMap, fderiv_fderiv_coupledQuadraticMap_zero]
    ext i; fin_cases i
    · simp [e1]
    · simp only [ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.proj_apply, PiLp.zero_apply, e1]
      norm_num
  rw [hpitch, hw2, fderiv_three_coupledQuadraticMap, deriv_spatialFDeriv_apply_eq_fderiv_fderiv
    (contDiff_coupledQuadraticMap.contDiffAt.of_le le_top),
    fderiv_fderiv_coupledQuadraticMap_zero, fderiv_fderiv_coupledQuadraticMap_zero]
  simp only [smul_eq_mul, π₀, e1, PiLp.proj_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.zero_apply]
  norm_num

/-- **Positive odd-pitchfork witness**: `planarPitchfork` satisfies `IsCrandallRabinowitzAt` at
$(0, 0)$ along $e_0$. -/
theorem isCrandallRabinowitzAt_planarPitchfork :
    IsCrandallRabinowitzAt planarPitchfork 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hc2 : ContDiffAt ℝ 2 planarPitchfork (0, 0) :=
    contDiff_planarPitchfork.contDiffAt.of_le (by simp)
  have hsp_eq : spatialFDeriv (𝕜 := ℝ) planarPitchfork 0 0 =
      spatialFDeriv (𝕜 := ℝ) planarTranscriticalMap 0 0 :=
    spatialFDeriv_planarPitchfork_zero.trans spatialFDeriv_planarTranscriticalMap.symm
  refine ⟨hc2, Eventually.of_forall (fun μ ↦ by ext i; fin_cases i <;> simp),
    isCrandallRabinowitzAt_planarTranscriticalMap.ne_zero,
    ker_spatialFDeriv_planarPitchfork_zero,
    by rw [hsp_eq]; exact isCrandallRabinowitzAt_planarTranscriticalMap.isClosed_range,
    by rw [hsp_eq]; exact isCrandallRabinowitzAt_planarTranscriticalMap.rank_quotient_eq_one, ?_⟩
  have hsp_e0 : (fun μ : ℝ ↦ spatialFDeriv (𝕜 := ℝ) planarPitchfork 0 μ e₀) =
      fun μ : ℝ ↦ (-μ) • e₀ := by
    ext μ i
    have hF_hd : HasFDerivAt planarPitchfork
        (fderiv ℝ planarPitchfork (μ, 0)) (μ, (0 : ℝ) • e₀) := by
      rw [zero_smul]; exact (contDiff_planarPitchfork.differentiable (by simp) (μ, 0)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ planarPitchfork (μ, t • e₀))
        (spatialFDeriv (𝕜 := ℝ) planarPitchfork 0 μ e₀) 0 := by
      simpa [spatialFDeriv_apply, Function.comp_def] using hF_hd.comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) μ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀))
    fin_cases i
    · have hd0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd
      rw [show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘
          fun t : ℝ ↦ planarPitchfork (μ, t • e₀)) =
          fun t : ℝ ↦ t ^ 3 - t * μ by ext t; simp [e₀]; ring] at hd0
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t * μ) μ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const μ
      simpa [e₀] using hd0.unique (by simpa using h1.fun_sub h2)
    · have hd1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd
      rw [show (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ∘
          fun t : ℝ ↦ planarPitchfork (μ, t • e₀)) = fun _ : ℝ ↦ 0 by ext t; simp [e₀]] at hd1
      simpa [e₀] using hd1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hd_sp : HasDerivAt (spatialFDeriv (𝕜 := ℝ) planarPitchfork 0)
      (fderiv ℝ (timeFDeriv planarPitchfork 0) 0) 0 :=
    hasDerivAt_spatialFDeriv (by simpa using hc2)
  have hd_app : HasDerivAt (fun μ : ℝ ↦ spatialFDeriv (𝕜 := ℝ) planarPitchfork 0 μ e₀)
      ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) planarPitchfork 0) 0) e₀) 0 := by
    rw [hd_sp.deriv]
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt.comp_hasDerivAt
      0 hd_sp
  rw [hsp_e0] at hd_app
  have hd_neg : HasDerivAt (fun μ : ℝ ↦ (-μ) • e₀) (-e₀) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.smul_const e₀
  rw [hd_app.unique hd_neg, spatialFDeriv_planarPitchfork_zero,
    ← ker_proj_zero_eq_range_smulRight_proj_one]
  intro hmem
  have h0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (-e₀) = 0 := hmem
  simp [e₀] at h0

/-- **Odd-symmetry pitchfork witness**: `planarPitchfork` satisfies $F(\mu, -x) = -F(\mu, x)$, so
its Crandall–Rabinowitz corrector vanishes and its bifurcating parameter and state curves satisfy
$\mu(-s) = \mu(s)$, $z(-s) = z(s)$, and $x(-s) = -x(s)$ near $s = 0$. -/
theorem crandallRabinowitz_even_odd_planarPitchfork :
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let hZ_cl := ContinuousLinearMap.isClosed_ker π₀
    let hZ_compl := isCompl_span_single_zero_ker_proj_zero
    let μ := crandallRabinowitzParam isOpen_univ (mem_univ (0, 0)) (le_rfl : (1 : ℕ∞) ≤ 1)
      (contDiff_planarPitchfork.contDiffOn.of_le (by simp))
      isCrandallRabinowitzAt_planarPitchfork hZ_cl hZ_compl
    let z := crandallRabinowitzCompl isOpen_univ (mem_univ (0, 0)) (le_rfl : (1 : ℕ∞) ≤ 1)
      (contDiff_planarPitchfork.contDiffOn.of_le (by simp))
      isCrandallRabinowitzAt_planarPitchfork hZ_cl hZ_compl
    let x := crandallRabinowitzState isOpen_univ (mem_univ (0, 0)) (le_rfl : (1 : ℕ∞) ≤ 1)
      (contDiff_planarPitchfork.contDiffOn.of_le (by simp))
      isCrandallRabinowitzAt_planarPitchfork hZ_cl hZ_compl
    (∀ hquad, crandallRabinowitzCorrector isCrandallRabinowitzAt_planarPitchfork hZ_cl hZ_compl
      hquad = 0) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), μ (-s) = μ s ∧ z (-s) = z s ∧ x (-s) = -x s) := by
  intro π₀ hZ_cl hZ_compl μ z x
  have hodd : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2),
      planarPitchfork (q.1, -q.2) = -planarPitchfork q := fun q ↦ by
    ext i; fin_cases i
    · simp; ring
    · simp
  obtain ⟨-, hw2, hev⟩ := crandallRabinowitz_even_odd_of_odd isOpen_univ (mem_univ (0, 0)) le_rfl
    (contDiff_planarPitchfork.contDiffOn.of_le (by simp))
    isCrandallRabinowitzAt_planarPitchfork hZ_cl hZ_compl (Eventually.of_forall hodd)
  exact ⟨hw2, hev⟩

end PlanarDirectionWitnesses

end Bifurcation
end
