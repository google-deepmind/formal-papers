/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Contributors
-/
module

public import PaperLib.Analysis.Quasiconformal.PartykaSakan.BoundaryHomeomorph

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Square-Root Lift of Quasiconformal Self-Mappings Fixing the Origin

This module establishes basic structural properties of $C^1$ $K$-quasiconformal diffeomorphisms
(`IsQuasiconformalDiffeoOn.comp`, `IsQuasiconformalDiffeoOn.mono`,
`isQuasiconformalDiffeoOn_one_of_holomorphic`, `isQuasiconformalDiffeoOn_rotate`) and constructs
the odd square-root lift `F̃` of a $C^1$ $K$-quasiconformal self-diffeomorphism `f` of `ball 0 1`
fixing `0` together with its continuous boundary lift `φ : ℝ → ℝ` of degree `±1`.

## References

* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II, §3.
* D. Partyka and K.-I. Sakan, *On bi-Lipschitz type inequalities for quasiconformal harmonic
  mappings*, Ann. Acad. Sci. Fenn. Math. **32** (2007), no. 2, 579--594.
-/

public section

noncomputable section

namespace PaperLib

open Complex Filter Metric Real Set Topology
open scoped ContDiff

/-! ### Composition, restriction, and holomorphic bijections -/

private lemma bijOn_invFunOn {f : ℂ → ℂ} {U V : Set ℂ} (hbij : Set.BijOn f U V) :
    Set.BijOn (Function.invFunOn f U) V U :=
  ⟨fun _ hw ↦ Function.invFunOn_mem (hbij.surjOn hw), hbij.invOn_invFunOn.2.injOn,
    hbij.invOn_invFunOn.1.surjOn hbij.mapsTo⟩

/-- The composition of a $C^1$ $K_1$-quasiconformal diffeomorphism and a $C^1$ $K_2$-quasiconformal
diffeomorphism is a $C^1$ $(K_1 K_2)$-quasiconformal diffeomorphism. -/
theorem IsQuasiconformalDiffeoOn.comp {K₁ K₂ : ℝ} {f g : ℂ → ℂ} {U V W : Set ℂ}
    (hg : IsQuasiconformalDiffeoOn K₂ g V W) (hf : IsQuasiconformalDiffeoOn K₁ f U V) :
    IsQuasiconformalDiffeoOn (K₁ * K₂) (g ∘ f) U W := by
  obtain ⟨hK₁, hU, hV, hbijf, hcf, hcfi, hqcf⟩ := hf
  obtain ⟨hK₂, -, hW, hbijg, hcg, hcgi, hqcg⟩ := hg
  have hbij : Set.BijOn (g ∘ f) U W := hbijg.comp hbijf
  have hinv_f := hbijf.invOn_invFunOn
  have hinv_g := hbijg.invOn_invFunOn
  have hinv_gf := hbij.invOn_invFunOn
  have hcf_comp : ContDiffOn ℝ 1 (g ∘ f) U := hcg.comp hcf hbijf.mapsTo
  have hinv_eq : Set.EqOn (Function.invFunOn (g ∘ f) U)
      (Function.invFunOn f U ∘ Function.invFunOn g V) W := by
    intro w hw
    have hmem₁ : Function.invFunOn (g ∘ f) U w ∈ U := (bijOn_invFunOn hbij).mapsTo hw
    have hmem₂ : Function.invFunOn f U (Function.invFunOn g V w) ∈ U :=
      (bijOn_invFunOn hbijf).mapsTo ((bijOn_invFunOn hbijg).mapsTo hw)
    refine hbij.injOn hmem₁ hmem₂ ?_
    rw [hinv_gf.2 hw, Function.comp_apply, Function.comp_apply,
      hinv_f.2 ((bijOn_invFunOn hbijg).mapsTo hw), hinv_g.2 hw]
  have hci_comp : ContDiffOn ℝ 1 (Function.invFunOn (g ∘ f) U) W :=
    (hcfi.comp hcgi (bijOn_invFunOn hbijg).mapsTo).congr hinv_eq
  refine ⟨one_le_mul_of_one_le_of_one_le hK₁ hK₂, hU, hW, hbij, hcf_comp, hci_comp, fun z hz ↦ ?_⟩
  have hfz : f z ∈ V := hbijf.mapsTo hz
  have hdiff_f : DifferentiableAt ℝ f z :=
    (hcf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdiff_g : DifferentiableAt ℝ g (f z) :=
    (hcg.contDiffAt (hV.mem_nhds hfz)).differentiableAt one_ne_zero
  have hcomp_fd : fderiv ℝ (g ∘ f) z = (fderiv ℝ g (f z)).comp (fderiv ℝ f z) :=
    fderiv_comp z hdiff_g hdiff_f
  rw [hcomp_fd]
  have hdet : ((fderiv ℝ g (f z)).comp (fderiv ℝ f z)).det =
      (fderiv ℝ g (f z)).det * (fderiv ℝ f z).det := by
    change LinearMap.det (((fderiv ℝ g (f z)).toLinearMap).comp (fderiv ℝ f z).toLinearMap) = _
    exact LinearMap.det_comp _ _
  rw [hdet]
  obtain ⟨hd₁, hq₁⟩ := hqcf z hz
  obtain ⟨hd₂, hq₂⟩ := hqcg (f z) hfz
  refine ⟨mul_pos hd₂ hd₁, ?_⟩
  have hnorm : ‖(fderiv ℝ g (f z)).comp (fderiv ℝ f z)‖ ≤
      ‖fderiv ℝ g (f z)‖ * ‖fderiv ℝ f z‖ := ContinuousLinearMap.opNorm_comp_le _ _
  calc ‖(fderiv ℝ g (f z)).comp (fderiv ℝ f z)‖ ^ 2
      ≤ (‖fderiv ℝ g (f z)‖ * ‖fderiv ℝ f z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ‖fderiv ℝ g (f z)‖ ^ 2 * ‖fderiv ℝ f z‖ ^ 2 := mul_pow _ _ 2
    _ ≤ (K₂ * (fderiv ℝ g (f z)).det) * (K₁ * (fderiv ℝ f z).det) :=
        mul_le_mul hq₂ hq₁ (sq_nonneg _) (mul_nonneg (by linarith) hd₂.le)
    _ = K₁ * K₂ * ((fderiv ℝ g (f z)).det * (fderiv ℝ f z).det) := by ring

/-- Restricting a $C^1$ $K$-quasiconformal diffeomorphism to open subsets on which it remains
bijective yields a $C^1$ $K$-quasiconformal diffeomorphism. -/
theorem IsQuasiconformalDiffeoOn.mono {K : ℝ} {f : ℂ → ℂ} {U V U' V' : Set ℂ}
    (hf : IsQuasiconformalDiffeoOn K f U V) (hU' : IsOpen U') (hV' : IsOpen V')
    (hsubU : U' ⊆ U) (hsubV : V' ⊆ V) (hbij' : Set.BijOn f U' V') :
    IsQuasiconformalDiffeoOn K f U' V' := by
  obtain ⟨hK, -, -, hbij, hcf, hcg, hqc⟩ := hf
  have hinv_eq : Set.EqOn (Function.invFunOn f U') (Function.invFunOn f U) V' := by
    intro w hw
    have hm₁ : Function.invFunOn f U' w ∈ U := hsubU ((bijOn_invFunOn hbij').mapsTo hw)
    have hm₂ : Function.invFunOn f U w ∈ U := (bijOn_invFunOn hbij).mapsTo (hsubV hw)
    exact hbij.injOn hm₁ hm₂ (by rw [hbij'.invOn_invFunOn.2 hw, hbij.invOn_invFunOn.2 (hsubV hw)])
  exact ⟨hK, hU', hV', hbij', hcf.mono hsubU, (hcg.mono hsubV).congr hinv_eq,
    fun z hz ↦ hqc z (hsubU hz)⟩

private lemma det_fderiv_of_hasDerivAt {f : ℂ → ℂ} {z c : ℂ} (hf : HasDerivAt f c z) :
    (fderiv ℝ f z).det = ‖c‖ ^ 2 ∧ ‖fderiv ℝ f z‖ = ‖c‖ := by
  have hfd : fderiv ℝ f z = (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have happ : ∀ v : ℂ, (fderiv ℝ f z) v = c * v := fun v ↦ by
    rw [hfd]
    simp [mul_comm]
  have hdet : (fderiv ℝ f z).det = ‖c‖ ^ 2 := by
    have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (fderiv ℝ f z).toLinearMap = !![c.re, -c.im; c.im, c.re] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, Complex.basisOneI, happ]
    change LinearMap.det (fderiv ℝ f z).toLinearMap = ‖c‖ ^ 2
    rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hnorm : ‖fderiv ℝ f z‖ = ‖c‖ := by
    refine ContinuousLinearMap.opNorm_eq_of_bounds (norm_nonneg c)
      (fun v ↦ by rw [happ v, norm_mul]) fun N hN hle ↦ ?_
    simpa [happ 1] using hle 1
  exact ⟨hdet, hnorm⟩

/-- Every holomorphic bijection with nonvanishing derivative between open subsets of `ℂ` is a
$C^1$ $1$-quasiconformal diffeomorphism. -/
theorem isQuasiconformalDiffeoOn_one_of_holomorphic {f : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hbij : Set.BijOn f U V)
    (hdiff : DifferentiableOn ℂ f U) (hderiv : ∀ z ∈ U, deriv f z ≠ 0) :
    IsQuasiconformalDiffeoOn 1 f U V := by
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
  have hcfC : ContDiffOn ℂ (∞ : WithTop ℕ∞) f U := hdiff.contDiffOn hU
  have hcf : ContDiffOn ℝ 1 f U := (hcfC.restrict_scalars ℝ).of_le h1le
  have hinv_f := hbij.invOn_invFunOn
  have hci : ContDiffOn ℝ 1 (Function.invFunOn f U) V := by
    intro w hw
    set z := Function.invFunOn f U w
    have hz : z ∈ U := (bijOn_invFunOn hbij).mapsTo hw
    have hfz : f z = w := hinv_f.2 hw
    have hc : deriv f z ≠ 0 := hderiv z hz
    let e : ℂ ≃L[ℂ] ℂ :=
      { toFun := fun v ↦ deriv f z * v
        invFun := fun v ↦ (deriv f z)⁻¹ * v
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun a x ↦ by simp [smul_eq_mul]; ring
        left_inv := fun v ↦ by simp [inv_mul_cancel_left₀ hc]
        right_inv := fun v ↦ by simp [mul_inv_cancel_left₀ hc]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hcdz : ContDiffAt ℂ 1 f z := ((hcfC.contDiffAt (hU.mem_nhds hz)).of_le h1le)
    have hda : HasDerivAt f (deriv f z) z :=
      (hdiff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hfd : HasFDerivAt f (e : ℂ →L[ℂ] ℂ) z := by
      convert hda.hasFDerivAt using 1
      ext
      simp [e, smul_eq_mul]
    have hstrict : HasStrictFDerivAt f (e : ℂ →L[ℂ] ℂ) z :=
      hcdz.hasStrictFDerivAt hfd one_ne_zero
    have hloc_cd : ContDiffAt ℂ 1 (hstrict.localInverse f e z) (f z) :=
      hcdz.to_localInverse hfd one_ne_zero
    have hloc_eq : Function.invFunOn f U =ᶠ[𝓝 w] hstrict.localInverse f e z := by
      rw [← hfz]
      have hmemU : U ∈ 𝓝 z := hU.mem_nhds hz
      have hmap : Tendsto (hstrict.localInverse f e z) (𝓝 (f z)) (𝓝 z) :=
        hstrict.localInverse_tendsto
      have hnhds : hstrict.localInverse f e z ⁻¹' U ∈ 𝓝 (f z) := hmap hmemU
      have hright : ∀ᶠ y in 𝓝 (f z), f (hstrict.localInverse f e z y) = y :=
        hstrict.eventually_right_inverse
      filter_upwards [hnhds, hright, hV.mem_nhds (hfz.symm ▸ hw)] with y hyU hyf hyV
      have hm₁ : Function.invFunOn f U y ∈ U := (bijOn_invFunOn hbij).mapsTo hyV
      exact hbij.injOn hm₁ hyU (by rw [hinv_f.2 hyV, hyf])
    have hcd_w : ContDiffAt ℂ 1 (Function.invFunOn f U) w :=
      (hfz ▸ hloc_cd).congr_of_eventuallyEq hloc_eq
    exact (hcd_w.restrict_scalars ℝ).contDiffWithinAt
  refine ⟨le_rfl, hU, hV, hbij, hcf, hci, fun z hz ↦ ?_⟩
  have hda : HasDerivAt f (deriv f z) z := (hdiff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  obtain ⟨hdet, hnorm⟩ := det_fderiv_of_hasDerivAt hda
  rw [hdet, hnorm, one_mul]
  exact ⟨sq_pos_of_pos (norm_pos_iff.mpr (hderiv z hz)), le_rfl⟩

/-- Rotating a $C^1$ $K$-quasiconformal diffeomorphism of `ball 0 1` in domain and range preserves
$K$-quasiconformality and fixes `0` if `f 0 = 0`. -/
theorem isQuasiconformalDiffeoOn_rotate {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalDiffeoOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (α β : ℝ) :
    IsQuasiconformalDiffeoOn K
      (fun z ↦ Complex.exp ((β : ℂ) * I) * f (Complex.exp ((α : ℂ) * I) * z))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hrot : ∀ γ : ℝ, IsQuasiconformalDiffeoOn 1 (fun z : ℂ ↦ Complex.exp ((γ : ℂ) * I) * z)
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun γ ↦ by
    refine isQuasiconformalDiffeoOn_one_of_holomorphic isOpen_ball isOpen_ball ?_
      (differentiableOn_const _ |>.mul differentiableOn_id) fun z _ ↦ ?_
    · refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun w hw ↦ ?_⟩
      · simpa [mem_ball, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz
      · exact mul_left_cancel₀ (Complex.exp_ne_zero _) h
      · refine ⟨Complex.exp (((-γ : ℝ) : ℂ) * I) * w, ?_, ?_⟩
        · have hneg : ‖Complex.exp (((-γ : ℝ) : ℂ) * I)‖ = 1 :=
            Complex.norm_exp_ofReal_mul_I (-γ)
          simp only [mem_ball, dist_zero_right, norm_mul, hneg, one_mul] at hw ⊢
          exact hw
        · dsimp only
          rw [← mul_assoc, ← Complex.exp_add,
            show (γ : ℂ) * I + ((-γ : ℝ) : ℂ) * I = 0 by push_cast; ring,
            Complex.exp_zero, one_mul]
    · have hda : HasDerivAt (fun z : ℂ ↦ Complex.exp ((γ : ℂ) * I) * z)
          (Complex.exp ((γ : ℂ) * I)) z := by
        simpa using (hasDerivAt_id z).const_mul (Complex.exp ((γ : ℂ) * I))
      rw [hda.deriv]
      exact Complex.exp_ne_zero _
  have h1 := (hrot β).comp (hf.comp (hrot α))
  simpa only [one_mul, mul_one, Function.comp_def] using h1

/-! ### Square-root lift of a quasiconformal self-homeomorphism fixing `0` -/

/-- A continuous function `φ : ℝ → ℝ` satisfying `φ (θ + 2π) = φ θ + 2π d` (`d : ℤ`) such that
`θ ↦ exp (φ θ * I)` is injective modulo `2π` is strictly monotone or strictly antitone with
`d = 1` or `d = -1`. -/
private lemma strictMono_or_strictAnti_of_circle_lift {φ : ℝ → ℝ} {d : ℤ}
    (hcont : Continuous φ) (hper : ∀ θ, φ (θ + 2 * π) = φ θ + (d : ℝ) * (2 * π))
    (hinj : ∀ θ₁ θ₂, Complex.exp ((φ θ₁ : ℂ) * I) = Complex.exp ((φ θ₂ : ℂ) * I) →
      Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I)) :
    (StrictMono φ ∧ d = 1) ∨ (StrictAnti φ ∧ d = -1) := by
  have hneq : ∀ a b, a < b → b - a < 2 * π → φ a ≠ φ b := by
    intro a b hab hlt heq
    have hexp := hinj a b (by rw [heq])
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hre : a = b + (m : ℝ) * (2 * π) := by
      have := congrArg (fun z : ℂ ↦ (z / I).re) hm
      simp [mul_div_cancel_right₀ _ I_ne_zero] at this
      linarith
    have hm_neg : (m : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hm_le : m ≤ -1 := by
      have : m < 0 := by exact_mod_cast hm_neg
      omega
    have hm_le' : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
    nlinarith [Real.pi_pos]
  -- On every open interval of length `< 2π`, `φ` is strictly monotone or strictly antitone.
  have hlocal : ∀ a b c, a < b → b < c → c - a < 2 * π →
      (φ a < φ b ∧ φ b < φ c) ∨ (φ c < φ b ∧ φ b < φ a) := by
    intro a b c hab hbc hca
    have hab' := hneq a b hab (by linarith)
    have hbc' := hneq b c hbc (by linarith)
    have hac' := hneq a c (hab.trans hbc) hca
    rcases lt_or_gt_of_ne hab' with h1 | h1 <;> rcases lt_or_gt_of_ne hbc' with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      rcases lt_or_gt_of_ne hac' with h3 | h3
      · have hmem : φ c ∈ Icc (φ a) (φ b) := ⟨h3.le, h2.le⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab.le hcont.continuousOn hmem
        have htc : t < c := lt_of_le_of_lt ht.2 hbc
        exact hneq t c htc (by linarith [ht.1]) hft
      · have hmem : φ a ∈ Icc (φ c) (φ b) := ⟨h3.le, h1.le⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hbc.le hcont.continuousOn hmem
        have hat : a < t := lt_of_lt_of_le hab ht.1
        exact hneq a t hat (by linarith [ht.2]) hft.symm
    · exfalso
      rcases lt_or_gt_of_ne hac' with h3 | h3
      · have hmem : φ a ∈ Icc (φ b) (φ c) := ⟨h1.le, h3.le⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hbc.le hcont.continuousOn hmem
        have hat : a < t := lt_of_lt_of_le hab ht.1
        exact hneq a t hat (by linarith [ht.2]) hft.symm
      · have hmem : φ c ∈ Icc (φ b) (φ a) := ⟨h2.le, h3.le⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab.le hcont.continuousOn hmem
        have htc : t < c := lt_of_le_of_lt ht.2 hbc
        exact hneq t c htc (by linarith [ht.1]) hft
    · exact Or.inr ⟨h2, h1⟩
  have hstep : ∀ x, (φ 0 < φ (π / 2) → φ x < φ (x + π / 2)) ∧
      (φ (π / 2) < φ 0 → φ (x + π / 2) < φ x) := by
    -- Global sign consistency using connectedness of `ℝ` on `x ↦ φ (x + π / 2) - φ x`.
    set g : ℝ → ℝ := fun x ↦ φ (x + π / 2) - φ x
    have hg_cont : Continuous g := (hcont.comp (continuous_id.add continuous_const)).sub hcont
    have hg_ne : ∀ x, g x ≠ 0 := fun x h ↦
      hneq x (x + π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (sub_eq_zero.mp h).symm
    intro x
    constructor
    · intro h0
      by_contra hle
      push Not at hle
      have hlt : g x < 0 := lt_of_le_of_ne (sub_nonpos.mpr hle) (hg_ne x)
      have h0' : 0 < g 0 := by simp [g]; linarith
      rcases le_total 0 x with hx | hx
      · obtain ⟨t, -, hgt⟩ := intermediate_value_Icc' hx hg_cont.continuousOn ⟨hlt.le, h0'.le⟩
        exact hg_ne t hgt
      · obtain ⟨t, -, hgt⟩ := intermediate_value_Icc hx hg_cont.continuousOn ⟨hlt.le, h0'.le⟩
        exact hg_ne t hgt
    · intro h0
      by_contra hle
      push Not at hle
      have hlt : 0 < g x := lt_of_le_of_ne (sub_nonneg.mpr hle) (hg_ne x).symm
      have h0' : g 0 < 0 := by simp [g]; linarith
      rcases le_total 0 x with hx | hx
      · obtain ⟨t, -, hgt⟩ := intermediate_value_Icc hx hg_cont.continuousOn ⟨h0'.le, hlt.le⟩
        exact hg_ne t hgt
      · obtain ⟨t, -, hgt⟩ := intermediate_value_Icc' hx hg_cont.continuousOn ⟨h0'.le, hlt.le⟩
        exact hg_ne t hgt
  have h0ne := hneq 0 (π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rcases lt_or_gt_of_ne h0ne with hinc | hdec
  · have hmono : StrictMono φ := by
      have hsmall : ∀ a b, a < b → b - a < π → φ a < φ b := by
        intro a b hab hlt
        rcases lt_or_gt_of_ne (hneq a b hab (by linarith [Real.pi_pos])) with h | h
        · exact h
        · exfalso
          rcases hlocal a b (b + π / 2) hab (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos]) with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith
          · have := (hstep b).1 hinc; linarith
      intro a b hab
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (π / 2))
      have hn_pos : 0 < (n + 1 : ℝ) := by positivity
      have hδ : (b - a) / (n + 1 : ℝ) < π := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : b - a < n * (π / 2) := (div_lt_iff₀ (by linarith [Real.pi_pos])).mp hn
        nlinarith [Real.pi_pos]
      have hstep_n : ∀ k : ℕ, k ≤ n + 1 →
          φ a ≤ φ (a + k * ((b - a) / (n + 1 : ℝ))) ∧
          (0 < k → φ a < φ (a + k * ((b - a) / (n + 1 : ℝ)))) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := ih (Nat.le_of_succ_le hk)
          have hlt : φ (a + k * ((b - a) / (n + 1 : ℝ))) <
              φ (a + (k + 1 : ℕ) * ((b - a) / (n + 1 : ℝ))) := by
            apply hsmall
            · push_cast
              have hpos : 0 < (b - a) / (n + 1 : ℝ) := div_pos (sub_pos.mpr hab) hn_pos
              linarith
            · push_cast; linarith
          exact ⟨h1.1.trans hlt.le, fun _ ↦ lt_of_le_of_lt h1.1 hlt⟩
      have hfin := (hstep_n (n + 1) le_rfl).2 (Nat.succ_pos n)
      have heq : a + ((n + 1 : ℕ) : ℝ) * ((b - a) / (n + 1 : ℝ)) = b := by
        push_cast; field_simp [hn_pos.ne']; ring
      rwa [heq] at hfin
    refine Or.inl ⟨hmono, ?_⟩
    have hd_pos : 0 < d := by
      have hlt : φ 0 < φ (0 + 2 * π) := hmono (by linarith [Real.pi_pos])
      rw [hper 0] at hlt
      have : (0 : ℝ) < (d : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    by_contra hd1
    have hd2 : 2 ≤ d := by omega
    have hmem : φ 0 + 2 * π ∈ Icc (φ 0) (φ (0 + 2 * π)) := by
      rw [hper 0]
      have hd2' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      exact ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    obtain ⟨t, ht, hft⟩ :=
      intermediate_value_Icc (by linarith [Real.pi_pos]) hcont.continuousOn hmem
    have ht0 : 0 < t := by
      rcases ht.1.eq_or_lt with rfl | h
      · linarith [Real.pi_pos]
      · exact h
    have ht2 : t < 2 * π := by
      rcases ht.2.eq_or_lt with h | h
      · rw [zero_add] at h
        have h1 : φ (0 + 2 * π) = φ 0 + 2 * π := by rw [zero_add]; exact h ▸ hft
        rw [hper 0] at h1
        have hd2' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith [Real.pi_pos]
      · simpa using h
    have hexp : Complex.exp ((φ t : ℂ) * I) = Complex.exp ((φ 0 : ℂ) * I) := by
      rw [hft, ofReal_add, add_mul, Complex.exp_add,
        show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    have h0t := hinj t 0 hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at h0t
    obtain ⟨m, hm⟩ := h0t
    have hre : t = (m : ℝ) * (2 * π) := by
      have := congrArg (fun z : ℂ ↦ (z / I).re) hm
      simp [mul_div_cancel_right₀ _ I_ne_zero] at this
      linarith
    have hm0 : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hm1 : 1 ≤ m := by omega
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [Real.pi_pos]
  · have hanti : StrictAnti φ := by
      have hsmall : ∀ a b, a < b → b - a < π → φ b < φ a := by
        intro a b hab hlt
        rcases lt_or_gt_of_ne (hneq a b hab (by linarith [Real.pi_pos])) with h | h
        · exfalso
          rcases hlocal a b (b + π / 2) hab (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos]) with ⟨_, h2⟩ | ⟨_, h2⟩
          · have := (hstep b).2 hdec; linarith
          · linarith
        · exact h
      intro a b hab
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (π / 2))
      have hn_pos : 0 < (n + 1 : ℝ) := by positivity
      have hδ : (b - a) / (n + 1 : ℝ) < π := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : b - a < n * (π / 2) := (div_lt_iff₀ (by linarith [Real.pi_pos])).mp hn
        nlinarith [Real.pi_pos]
      have hstep_n : ∀ k : ℕ, k ≤ n + 1 →
          φ (a + k * ((b - a) / (n + 1 : ℝ))) ≤ φ a ∧
          (0 < k → φ (a + k * ((b - a) / (n + 1 : ℝ))) < φ a) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := ih (Nat.le_of_succ_le hk)
          have hlt : φ (a + (k + 1 : ℕ) * ((b - a) / (n + 1 : ℝ))) <
              φ (a + k * ((b - a) / (n + 1 : ℝ))) := by
            apply hsmall
            · push_cast
              have hpos : 0 < (b - a) / (n + 1 : ℝ) := div_pos (sub_pos.mpr hab) hn_pos
              linarith
            · push_cast; linarith
          exact ⟨hlt.le.trans h1.1, fun _ ↦ lt_of_lt_of_le hlt h1.1⟩
      have hfin := (hstep_n (n + 1) le_rfl).2 (Nat.succ_pos n)
      have heq : a + ((n + 1 : ℕ) : ℝ) * ((b - a) / (n + 1 : ℝ)) = b := by
        push_cast; field_simp [hn_pos.ne']; ring
      rwa [heq] at hfin
    refine Or.inr ⟨hanti, ?_⟩
    have hd_neg : d < 0 := by
      have hlt : φ (0 + 2 * π) < φ 0 := hanti (by linarith [Real.pi_pos])
      rw [hper 0] at hlt
      have : (d : ℝ) < 0 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    by_contra hd1
    have hd2 : d ≤ -2 := by omega
    have hmem : φ 0 - 2 * π ∈ Icc (φ (0 + 2 * π)) (φ 0) := by
      rw [hper 0]
      have hd2' : (d : ℝ) ≤ -2 := by exact_mod_cast hd2
      exact ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨t, ht, hft⟩ :=
      intermediate_value_Icc' (by linarith [Real.pi_pos]) hcont.continuousOn hmem
    have ht0 : 0 < t := by
      rcases ht.1.eq_or_lt with rfl | h
      · linarith [Real.pi_pos]
      · exact h
    have ht2 : t < 2 * π := by
      rcases ht.2.eq_or_lt with h | h
      · rw [zero_add] at h
        have h1 : φ (0 + 2 * π) = φ 0 - 2 * π := by rw [zero_add]; exact h ▸ hft
        rw [hper 0] at h1
        have hd2' : (d : ℝ) ≤ -2 := by exact_mod_cast hd2
        nlinarith [Real.pi_pos]
      · simpa using h
    have hexp : Complex.exp ((φ t : ℂ) * I) = Complex.exp ((φ 0 : ℂ) * I) := by
      rw [hft, ofReal_sub, sub_mul, Complex.exp_sub,
        show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring,
        Complex.exp_two_pi_mul_I, div_one]
    have h0t := hinj t 0 hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at h0t
    obtain ⟨m, hm⟩ := h0t
    have hre : t = (m : ℝ) * (2 * π) := by
      have := congrArg (fun z : ℂ ↦ (z / I).re) hm
      simp [mul_div_cancel_right₀ _ I_ne_zero] at this
      linarith
    have hm0 : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hm1 : 1 ≤ m := by omega
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [Real.pi_pos]

/-- Lifting `F : closedBall 0 1 → closedBall 0 1` (a homeomorphism fixing `0` that is a $C^1$
$K$-quasiconformal diffeomorphism on `ball 0 1`) along `w ↦ w ^ 2` produces a continuous boundary
lift `φ : ℝ → ℝ` (with `F (exp (θ I)) = exp (φ θ * I)` and `StrictMono φ` or `StrictAnti φ`,
degree `d = ±1`) together with an odd continuous lift `F̃ : closedBall 0 1 → closedBall 0 1`
that is a $C^1$ $K$-quasiconformal diffeomorphism on `ball 0 1 \ {0}`. -/
theorem exists_sqrt_lift_of_isQuasiconformalDiffeoOn {K : ℝ} {f F : ℂ → ℂ}
    (hf : IsQuasiconformalDiffeoOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)) :
    ∃ (Ftilde : ℂ → ℂ) (φ : ℝ → ℝ) (d : ℤ),
      ContinuousOn Ftilde (closedBall (0 : ℂ) 1) ∧
      Ftilde 0 = 0 ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, Ftilde w ^ 2 = F (w ^ 2)) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, Ftilde (-w) = -Ftilde w) ∧
      IsQuasiconformalDiffeoOn K Ftilde (ball (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1 \ {0}) ∧
      Continuous φ ∧
      ((StrictMono φ ∧ d = 1) ∨ (StrictAnti φ ∧ d = -1)) ∧
      (∀ θ : ℝ, φ (θ + 2 * π) = φ θ + (d : ℝ) * (2 * π)) ∧
      (∀ θ : ℝ, F (Complex.exp ((θ : ℂ) * I)) = Complex.exp ((φ θ : ℂ) * I)) ∧
      (∀ θ : ℝ, Ftilde (Complex.exp ((θ : ℂ) * I)) =
        Complex.exp (((φ (2 * θ) / 2 : ℝ) : ℂ) * I)) := by
  have hF0 : F 0 = 0 := by rw [hF_eq (mem_ball_self zero_lt_one), hf0]
  have hF_ne0 : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → F z ≠ 0 := by
    intro z hz hz0 hFz
    exact hz0 (hF_bij.injOn hz (mem_closedBall_self zero_le_one) (hFz.trans hF0.symm))
  -- Lift `H(s, θ) = F (min 1 (exp s) * exp (θ * I))` along `Complex.exp` on `ℝ × ℝ`.
  let rad : ℝ → ℝ := fun s ↦ min 1 (Real.exp s)
  have hrad_pos : ∀ s, 0 < rad s := fun s ↦ lt_min zero_lt_one (Real.exp_pos s)
  have hrad_le : ∀ s, rad s ≤ 1 := fun s ↦ min_le_left _ _
  have hrad_cont : Continuous rad := continuous_const.min Real.continuous_exp
  let P : ℝ × ℝ → ℂ := fun p ↦ (rad p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have hP_cont : Continuous P := by
    dsimp only [P]
    fun_prop
  have hP_mem : ∀ p : ℝ × ℝ, P p ∈ closedBall (0 : ℂ) 1 := fun p ↦ by
    simp only [mem_closedBall, dist_zero_right, P, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hrad_pos p.1), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hrad_le p.1
  have hP_ne0 : ∀ p : ℝ × ℝ, P p ≠ 0 := fun p ↦
    mul_ne_zero (ofReal_ne_zero.mpr (hrad_pos p.1).ne') (Complex.exp_ne_zero _)
  let H_cm : C(ℝ × ℝ, ℂ) :=
    ⟨fun p ↦ F (P p), hF_cont.comp_continuous hP_cont hP_mem⟩
  have hH_ne0 : ∀ p : ℝ × ℝ, H_cm p ≠ 0 := fun p ↦ hF_ne0 (P p) (hP_mem p) (hP_ne0 p)
  obtain ⟨L, ⟨-, hL_exp⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts H_cm (a₀ := (0, 0))
      (e₀ := Complex.log (H_cm (0, 0))) (Complex.exp_log (hH_ne0 (0, 0)))
      (fun p ↦ by simpa using hH_ne0 p)
  have hL_eq : ∀ p : ℝ × ℝ, Complex.exp (L p) = F (P p) := fun p ↦
    congrFun hL_exp p
  -- Periodicity of `L` in `θ`: `L(s, θ + 2π) - L(s, θ) = d * 2πi` for a constant `d : ℤ`.
  have hdiff_int : ∀ p : ℝ × ℝ, ∃ m : ℤ, L (p.1, p.2 + 2 * π) - L p = (m : ℂ) * (2 * π * I) := by
    intro p
    have hexp : Complex.exp (L (p.1, p.2 + 2 * π)) = Complex.exp (L p) := by
      rw [hL_eq, hL_eq]
      congr 1
      simp only [P, ofReal_add, add_mul, Complex.exp_add]
      rw [show ((2 * π : ℝ) : ℂ) * I = (2 * π * I : ℂ) by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    exact ⟨m, sub_eq_of_eq_add' hm⟩
  have hL_per : ∃ d : ℤ, ∀ p : ℝ × ℝ, L (p.1, p.2 + 2 * π) = L p + (d : ℂ) * (2 * π * I) := by
    obtain ⟨d, hd⟩ := hdiff_int (0, 0)
    refine ⟨d, fun p ↦ ?_⟩
    set D : ℝ × ℝ → ℝ := fun q ↦ ((L (q.1, q.2 + 2 * π) - L q) / (2 * π * I)).re
    have hD_cont : Continuous D := by
      have h1 : Continuous (fun q : ℝ × ℝ ↦ L (q.1, q.2 + 2 * π)) :=
        L.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      exact Complex.continuous_re.comp ((h1.sub L.continuous).div_const _)
    have hD_int : ∀ q : ℝ × ℝ, ∃ m : ℤ, D q = (m : ℝ) := by
      intro q
      obtain ⟨m, hm⟩ := hdiff_int q
      refine ⟨m, ?_⟩
      simp only [D, hm]
      have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      rw [mul_div_cancel_right₀ _ hne]
      simp
    -- A continuous integer-valued function on the connected space `ℝ × ℝ` is constant.
    have hD_eq : D p = D (0, 0) := by
      have hpre := isPreconnected_univ.image D hD_cont.continuousOn
      by_contra hne
      obtain ⟨m₁, hm₁⟩ := hD_int p
      obtain ⟨m₂, hm₂⟩ := hD_int (0, 0)
      have hmne : m₁ ≠ m₂ := fun h ↦ hne (by rw [hm₁, hm₂, h])
      have hgap : (1 : ℝ) ≤ |D p - D (0, 0)| := by
        rw [hm₁, hm₂, ← Int.cast_sub, ← Int.cast_abs]
        have : (1 : ℤ) ≤ |m₁ - m₂| := Int.one_le_abs (sub_ne_zero.mpr hmne)
        exact_mod_cast this
      have hsub : Icc (min (D p) (D (0, 0))) (max (D p) (D (0, 0))) ⊆ D '' Set.univ := by
        refine IsPreconnected.Icc_subset hpre ?_ ?_
        · rcases le_total (D p) (D (0, 0)) with h | h
          · rw [min_eq_left h]; exact ⟨p, mem_univ _, rfl⟩
          · rw [min_eq_right h]; exact ⟨(0, 0), mem_univ _, rfl⟩
        · rcases le_total (D p) (D (0, 0)) with h | h
          · rw [max_eq_right h]; exact ⟨(0, 0), mem_univ _, rfl⟩
          · rw [max_eq_left h]; exact ⟨p, mem_univ _, rfl⟩
      have hle_max : min (D p) (D (0, 0)) + 1 / 2 ≤ max (D p) (D (0, 0)) := by
        rcases le_total (D p) (D (0, 0)) with h | h
        · rw [min_eq_left h, max_eq_right h]
          rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap; linarith
        · rw [min_eq_right h, max_eq_left h]
          rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap; linarith
      obtain ⟨q, -, hq⟩ := hsub ⟨by linarith, hle_max⟩
      obtain ⟨mq, hmq⟩ := hD_int q
      obtain ⟨mmin, hmmin⟩ : ∃ m : ℤ, min (D p) (D (0, 0)) = (m : ℝ) := by
        rcases le_total (D p) (D (0, 0)) with h | h
        · rw [min_eq_left h]; exact ⟨m₁, hm₁⟩
        · rw [min_eq_right h]; exact ⟨m₂, hm₂⟩
      have h2 : ((2 * mq : ℤ) : ℝ) = ((2 * mmin + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : (2 * mq : ℤ) = 2 * mmin + 1 := by exact_mod_cast h2
      omega
    obtain ⟨mp, hmp⟩ := hdiff_int p
    have hD0 : D (0, 0) = (d : ℝ) := by
      simp only [D, hd]
      have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      rw [mul_div_cancel_right₀ _ hne]; simp
    have hDp : D p = (mp : ℝ) := by
      simp only [D, hmp]
      have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      rw [mul_div_cancel_right₀ _ hne]; simp
    have hmeq : mp = d := by
      have : (mp : ℝ) = (d : ℝ) := by linarith
      exact_mod_cast this
    rw [hmeq] at hmp
    exact eq_add_of_sub_eq' hmp
  obtain ⟨d, hd_per⟩ := hL_per
  have hL_per_int : ∀ (p : ℝ × ℝ) (m : ℤ),
      L (p.1, p.2 + (m : ℝ) * (2 * π)) = L p + (m * d : ℤ) * (2 * π * I) := by
    intro p m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hstep : p.2 + ((k + 1 : ℤ) : ℝ) * (2 * π) = (p.2 + (k : ℝ) * (2 * π)) + 2 * π := by
        push_cast; ring
      rw [hstep, hd_per (p.1, p.2 + (k : ℝ) * (2 * π))]
      rw [show (k : ℝ) = ((k : ℤ) : ℝ) by push_cast; rfl, ih]
      push_cast; ring
    | pred k ih =>
      have hstep : p.2 + ((-k : ℤ) : ℝ) * (2 * π) =
          (p.2 + ((-k - 1 : ℤ) : ℝ) * (2 * π)) + 2 * π := by
        push_cast; ring
      have h1 := hd_per (p.1, p.2 + ((-k - 1 : ℤ) : ℝ) * (2 * π))
      rw [← hstep, ih] at h1
      have hsub : L (p.1, p.2 + ((-k - 1 : ℤ) : ℝ) * (2 * π)) =
          L p + ((-k : ℤ) * d : ℤ) * (2 * π * I) - (d : ℂ) * (2 * π * I) :=
        eq_sub_of_add_eq h1.symm
      rw [hsub]
      push_cast; ring
  -- Boundary lift `φ(θ) = (L(0, θ)).im`.
  set φ : ℝ → ℝ := fun θ ↦ (L (0, θ)).im
  have hφ_cont : Continuous φ :=
    Complex.continuous_im.comp (L.continuous.comp (continuous_const.prodMk continuous_id))
  have hL0_re : ∀ θ : ℝ, (L (0, θ)).re = 0 := by
    intro θ
    have hP0 : P (0, θ) = Complex.exp ((θ : ℂ) * I) := by simp [P, rad]
    have hmem : P (0, θ) ∈ sphere (0 : ℂ) 1 := by
      simp [hP0, Complex.norm_exp_ofReal_mul_I]
    have hnorm1 : ‖F (P (0, θ))‖ = 1 := by
      simpa [mem_sphere] using hF_sph.mapsTo hmem
    have hexp_re : Real.exp (L (0, θ)).re = 1 := by
      rw [← Complex.norm_exp, hL_eq (0, θ), hnorm1]
    exact Real.exp_injective (hexp_re.trans Real.exp_zero.symm)
  have hF_exp : ∀ θ : ℝ, F (Complex.exp ((θ : ℂ) * I)) = Complex.exp ((φ θ : ℂ) * I) := by
    intro θ
    have hP0 : P (0, θ) = Complex.exp ((θ : ℂ) * I) := by simp [P, rad]
    rw [← hP0, ← hL_eq (0, θ)]
    congr 1
    apply Complex.ext
    · simp [hL0_re θ]
    · simp [φ]
  have hφ_per : ∀ θ : ℝ, φ (θ + 2 * π) = φ θ + (d : ℝ) * (2 * π) := by
    intro θ
    simp only [φ, hd_per (0, θ), add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    simp [ofReal_re, ofReal_im]
  have hφ_inj : ∀ θ₁ θ₂, Complex.exp ((φ θ₁ : ℂ) * I) = Complex.exp ((φ θ₂ : ℂ) * I) →
      Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I) := by
    intro θ₁ θ₂ hEq
    rw [← hF_exp θ₁, ← hF_exp θ₂] at hEq
    exact hF_sph.injOn (by simp [Complex.norm_exp_ofReal_mul_I])
      (by simp [Complex.norm_exp_ofReal_mul_I]) hEq
  have hφ_mono := strictMono_or_strictAnti_of_circle_lift hφ_cont hφ_per hφ_inj
  have hd_odd : Complex.exp ((d : ℂ) * π * I) = -1 := by
    rcases hφ_mono with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp
    · simp [neg_mul]
  -- Define `Ftilde` on `ℂ`: `0 ↦ 0`, nonzero `w ↦ exp (L (2 * log ‖w‖, 2 * w.arg) / 2)`.
  let Ftilde : ℂ → ℂ := fun w ↦
    if w = 0 then 0 else Complex.exp (L (2 * Real.log ‖w‖, 2 * w.arg) / 2)
  have hFt0 : Ftilde 0 = 0 := by simp [Ftilde]
  -- Polar formula for `Ftilde`: independent of the choice of argument `θ`.
  have hFt_polar : ∀ (r θ : ℝ), 0 < r → r ≤ 1 →
      Ftilde ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        Complex.exp (L (2 * Real.log r, 2 * θ) / 2) := by
    intro r θ hr0 hr1
    set w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hw_norm : ‖w‖ = r := by
      simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_ofReal_mul_I]
    have hw_ne0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw_norm; linarith
    have hexp_eq : Complex.exp ((θ : ℂ) * I) = Complex.exp ((w.arg : ℂ) * I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm] at h1
      exact mul_left_cancel₀ (ofReal_ne_zero.mpr hr0.ne') h1.symm
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨m, hm⟩ := hexp_eq
    have hθ_eq : θ = w.arg + (m : ℝ) * (2 * π) := by
      have := congrArg (fun z : ℂ ↦ (z / I).re) hm
      simp [mul_div_cancel_right₀ _ I_ne_zero] at this
      linarith
    have h2θ : 2 * θ = 2 * w.arg + ((2 * m : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    simp only [Ftilde, hw_ne0, ↓reduceIte, hw_norm]
    rw [h2θ, hL_per_int (2 * Real.log r, 2 * w.arg) (2 * m)]
    have hdiv : (L (2 * Real.log r, 2 * w.arg) + ((2 * m * d : ℤ) : ℂ) * (2 * π * I)) / 2 =
        L (2 * Real.log r, 2 * w.arg) / 2 + ((m * d : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [hdiv, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- `Ftilde w ^ 2 = F (w ^ 2)` on `closedBall 0 1`.
  have hFt_sq : ∀ w ∈ closedBall (0 : ℂ) 1, Ftilde w ^ 2 = F (w ^ 2) := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0, hFt0, hF0]
    · have hr0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hr1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
      have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      rw [hw_eq, hFt_polar ‖w‖ w.arg hr0 hr1, sq, ← Complex.exp_add, add_halves, hL_eq]
      congr 1
      have hlog_nonpos : 2 * Real.log ‖w‖ ≤ 0 := by
        have := Real.log_nonpos hr0.le hr1
        linarith
      have hrad_eq : rad (2 * Real.log ‖w‖) = ‖w‖ ^ 2 := by
        simp only [rad, min_eq_right (Real.exp_le_one_iff.mpr hlog_nonpos)]
        rw [mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_two]
      simp only [P, hrad_eq]
      rw [mul_pow, ← Complex.exp_natCast_mul]
      push_cast; ring_nf
  -- Oddness: `Ftilde (-w) = -Ftilde w` on `closedBall 0 1`.
  have hFt_neg : ∀ w ∈ closedBall (0 : ℂ) 1, Ftilde (-w) = -Ftilde w := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0, hFt0]
    · have hr0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hr1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
      have hneg_eq : -w = (‖w‖ : ℂ) * Complex.exp (((w.arg + π : ℝ) : ℂ) * I) := by
        rw [ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg,
          Complex.norm_mul_exp_arg_mul_I]
      have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      rw [hneg_eq, hFt_polar ‖w‖ (w.arg + π) hr0 hr1]
      conv_rhs => rw [hw_eq, hFt_polar ‖w‖ w.arg hr0 hr1]
      rw [show 2 * (w.arg + π) = 2 * w.arg + 2 * π by ring,
        hd_per (2 * Real.log ‖w‖, 2 * w.arg)]
      rw [show (L (2 * Real.log ‖w‖, 2 * w.arg) + (d : ℂ) * (2 * π * I)) / 2 =
        L (2 * Real.log ‖w‖, 2 * w.arg) / 2 + (d : ℂ) * π * I by ring,
        Complex.exp_add, hd_odd, mul_neg_one]
  -- Boundary formula for `Ftilde`.
  have hFt_sph : ∀ θ : ℝ,
      Ftilde (Complex.exp ((θ : ℂ) * I)) = Complex.exp (((φ (2 * θ) / 2 : ℝ) : ℂ) * I) := by
    intro θ
    have h1 := hFt_polar 1 θ zero_lt_one le_rfl
    simp only [ofReal_one, one_mul, Real.log_one, mul_zero] at h1
    rw [h1]
    congr 1
    apply Complex.ext
    · simp [hL0_re (2 * θ)]
    · simp [φ]
  -- Continuity of `Ftilde` on `closedBall 0 1`.
  have hFt_cont : ContinuousOn Ftilde (closedBall (0 : ℂ) 1) := by
    intro w₀ hw₀
    by_cases h0 : w₀ = 0
    · subst h0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hF_c0 := Metric.continuousWithinAt_iff.mp (hF_cont 0 (mem_closedBall_self zero_le_one))
        (ε ^ 2) (sq_pos_of_pos hε)
      obtain ⟨δ, hδ, hFδ⟩ := hF_c0
      refine ⟨min 1 (Real.sqrt δ), lt_min zero_lt_one (Real.sqrt_pos.mpr hδ), fun w hw hwd ↦ ?_⟩
      rw [hFt0, dist_zero_right]
      have hwd1 : ‖w‖ < 1 := lt_of_lt_of_le (by simpa [dist_zero_right] using hwd) (min_le_left _ _)
      have hwd2 : ‖w‖ < Real.sqrt δ :=
        lt_of_lt_of_le (by simpa [dist_zero_right] using hwd) (min_le_right _ _)
      have hw2_mem : w ^ 2 ∈ closedBall (0 : ℂ) 1 := by
        simp only [mem_closedBall, dist_zero_right, norm_pow]
        nlinarith [norm_nonneg w]
      have hw2_dist : dist (w ^ 2) 0 < δ := by
        rw [dist_zero_right, norm_pow]
        calc ‖w‖ ^ 2 < Real.sqrt δ ^ 2 :=
              pow_lt_pow_left₀ hwd2 (norm_nonneg w) (by norm_num)
          _ = δ := Real.sq_sqrt hδ.le
      have hFsq : ‖Ftilde w‖ ^ 2 < ε ^ 2 := by
        rw [← norm_pow, hFt_sq w hw]
        simpa [hF0, dist_zero_right] using hFδ hw2_mem hw2_dist
      nlinarith [norm_nonneg (Ftilde w)]
    · -- Away from `0`, represent `Ftilde w` continuously on `closedBall 0 1 ∩ ball w₀ (‖w₀‖ / 2)`.
      have hr₀ : 0 < ‖w₀‖ := norm_pos_iff.mpr h0
      set U₀ : Set ℂ := ball w₀ (‖w₀‖ / 2)
      have hU₀_mem : U₀ ∈ 𝓝 w₀ := ball_mem_nhds w₀ (half_pos hr₀)
      have hdiv_slit : ∀ w ∈ U₀, w / w₀ ∈ slitPlane := by
        intro w hw
        apply Complex.mem_slitPlane_iff.mpr
        left
        have hdist : ‖w / w₀ - 1‖ < 1 / 2 := by
          rw [show w / w₀ - 1 = (w - w₀) / w₀ by field_simp [h0], norm_div, div_lt_iff₀ hr₀]
          rw [mem_ball, dist_eq_norm] at hw
          linarith
        have hre : |(w / w₀).re - 1| ≤ ‖w / w₀ - 1‖ := by
          simpa using Complex.abs_re_le_norm (w / w₀ - 1)
        linarith [(abs_lt.mp (lt_of_le_of_lt hre hdist)).1]
      have hloc_eq : ∀ w ∈ closedBall (0 : ℂ) 1 ∩ U₀,
          Ftilde w = Complex.exp (L (2 * Real.log ‖w‖, 2 * (w₀.arg + (w / w₀).arg)) / 2) := by
        intro w ⟨hw, hwU⟩
        have hw_ne0 : w ≠ 0 := by
          intro h
          have : ‖w₀‖ < ‖w₀‖ / 2 := by simpa [U₀, h, mem_ball, dist_eq_norm] using hwU
          linarith
        have hwr0 : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
        have hwr1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
        have hpolar : w = (‖w‖ : ℂ) * Complex.exp (((w₀.arg + (w / w₀).arg : ℝ) : ℂ) * I) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (w / w₀)
          have h2 := Complex.norm_mul_exp_arg_mul_I w₀
          rw [ofReal_add, add_mul, Complex.exp_add]
          have hnorm_div : ‖w / w₀‖ = ‖w‖ / ‖w₀‖ := norm_div w w₀
          rw [hnorm_div] at h1
          have h3 : ((‖w‖ : ℂ) / (‖w₀‖ : ℂ)) * Complex.exp (((w / w₀).arg : ℂ) * I) = w / w₀ := by
            simpa [ofReal_div] using h1
          have h4 : (‖w‖ : ℂ) * (Complex.exp ((w₀.arg : ℂ) * I) *
              Complex.exp (((w / w₀).arg : ℂ) * I)) =
              ((‖w₀‖ : ℂ) * Complex.exp ((w₀.arg : ℂ) * I)) *
              (((‖w‖ : ℂ) / (‖w₀‖ : ℂ)) * Complex.exp (((w / w₀).arg : ℂ) * I)) := by
            field_simp [ofReal_ne_zero.mpr hr₀.ne']
          rw [h4, h2, h3, mul_div_cancel₀ w h0]
        conv_lhs => rw [hpolar]
        exact hFt_polar ‖w‖ (w₀.arg + (w / w₀).arg) hwr0 hwr1
      have hcont_loc : ContinuousAt
          (fun w : ℂ ↦ Complex.exp (L (2 * Real.log ‖w‖, 2 * (w₀.arg + (w / w₀).arg)) / 2)) w₀ := by
        have harg : ContinuousAt (fun w : ℂ ↦ (w / w₀).arg) w₀ :=
          ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ ↦ w / w₀)
            (Complex.continuousAt_arg (hdiv_slit w₀ (mem_ball_self (half_pos hr₀))))
            (continuousAt_id.div_const w₀)
        have hlog : ContinuousAt (fun w : ℂ ↦ Real.log ‖w‖) w₀ :=
          (Real.continuousAt_log hr₀.ne').comp continuous_norm.continuousAt
        have hpair : ContinuousAt
            (fun w : ℂ ↦ (2 * Real.log ‖w‖, 2 * (w₀.arg + (w / w₀).arg))) w₀ :=
          (continuousAt_const.mul hlog).prodMk
            (continuousAt_const.mul (continuousAt_const.add harg))
        exact Complex.continuous_exp.continuousAt.comp
          ((L.continuous.continuousAt.comp hpair).div_const 2)
      refine hcont_loc.continuousWithinAt.congr_of_eventuallyEq ?_
        (hloc_eq w₀ ⟨hw₀, mem_ball_self (half_pos hr₀)⟩)
      filter_upwards [nhdsWithin_le_nhds hU₀_mem, self_mem_nhdsWithin] with w hwU hwcl
      exact hloc_eq w ⟨hwcl, hwU⟩
  -- `Ftilde` is a $C^1$ $K$-quasiconformal diffeomorphism on `ball 0 1 \ {0}`.
  have hFt_bij : Set.BijOn Ftilde (ball (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1 \ {0}) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_, fun u hu ↦ ?_⟩
    · have hw_cl : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw.1
      have hw2_mem : w ^ 2 ∈ ball (0 : ℂ) 1 := by
        simp only [mem_ball, dist_zero_right, norm_pow]
        have h1 : ‖w‖ < 1 := by simpa [mem_ball] using hw.1
        nlinarith [norm_nonneg w]
      have hFw2 : F (w ^ 2) = f (w ^ 2) := hF_eq hw2_mem
      have hmem_b : F (w ^ 2) ∈ ball (0 : ℂ) 1 := hFw2 ▸ hf.2.2.2.1.mapsTo hw2_mem
      have hne0 : F (w ^ 2) ≠ 0 := hF_ne0 (w ^ 2) (ball_subset_closedBall hw2_mem)
        (pow_ne_zero 2 hw.2)
      refine ⟨?_, ?_⟩
      · simp only [mem_ball, dist_zero_right]
        have hsq_lt : ‖Ftilde w‖ ^ 2 < 1 := by
          rw [← norm_pow, hFt_sq w hw_cl]
          simpa [mem_ball] using hmem_b
        nlinarith [norm_nonneg (Ftilde w)]
      · intro h0
        apply hne0
        rw [← hFt_sq w hw_cl, h0, zero_pow two_ne_zero]
    · have hsq_eq : F (w₁ ^ 2) = F (w₂ ^ 2) := by
        rw [← hFt_sq w₁ (ball_subset_closedBall hw₁.1), ← hFt_sq w₂ (ball_subset_closedBall hw₂.1),
          hEq]
      have hw12 : w₁ ^ 2 = w₂ ^ 2 := hF_bij.injOn
        (by simp only [mem_closedBall, dist_zero_right, norm_pow]
            have h1 : ‖w₁‖ < 1 := by simpa [mem_ball] using hw₁.1
            nlinarith [norm_nonneg w₁])
        (by simp only [mem_closedBall, dist_zero_right, norm_pow]
            have h2 : ‖w₂‖ < 1 := by simpa [mem_ball] using hw₂.1
            nlinarith [norm_nonneg w₂]) hsq_eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw12 with h | h
      · exact h
      · exfalso
        have hneg := hFt_neg w₂ (ball_subset_closedBall hw₂.1)
        rw [← h, hEq] at hneg
        have hFt2_0 : Ftilde w₂ = 0 := by
          have : (2 : ℂ) * Ftilde w₂ = 0 := by linear_combination hneg
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have hFw2 : F (w₂ ^ 2) = 0 := by
          rw [← hFt_sq w₂ (ball_subset_closedBall hw₂.1), hFt2_0, zero_pow two_ne_zero]
        exact hF_ne0 (w₂ ^ 2)
          (by simp only [mem_closedBall, dist_zero_right, norm_pow]
              have h2 : ‖w₂‖ < 1 := by simpa [mem_ball] using hw₂.1
              nlinarith [norm_nonneg w₂])
          (pow_ne_zero 2 hw₂.2) hFw2
    · have hu2 : u ^ 2 ∈ ball (0 : ℂ) 1 := by
        simp only [mem_ball, dist_zero_right, norm_pow]
        have h1 : ‖u‖ < 1 := by simpa [mem_ball] using hu.1
        nlinarith [norm_nonneg u]
      obtain ⟨z, hz, hfz⟩ := hf.2.2.2.1.surjOn hu2
      have hz_ne0 : z ≠ 0 := by
        intro h; subst h; rw [hf0] at hfz; exact pow_ne_zero 2 hu.2 hfz.symm
      set w : ℂ := ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp (((z.arg / 2 : ℝ) : ℂ) * I)
      have hw_sq : w ^ 2 = z := by
        simp only [w, mul_pow, ← Complex.exp_natCast_mul]
        rw [show (2 : ℕ) * (((z.arg / 2 : ℝ) : ℂ) * I) = (z.arg : ℂ) * I by push_cast; ring,
          ← ofReal_pow, Real.sq_sqrt (norm_nonneg z)]
        exact Complex.norm_mul_exp_arg_mul_I z
      have hw_mem : w ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, fun h0 ↦ hz_ne0 (by rw [← hw_sq, h0, zero_pow two_ne_zero])⟩
        simp only [mem_ball, dist_zero_right]
        have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz
        have : ‖w‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hw_sq]
        nlinarith [norm_nonneg w]
      have hsq_u : Ftilde w ^ 2 = u ^ 2 := by
        rw [hFt_sq w (ball_subset_closedBall hw_mem.1), hw_sq, hF_eq hz, hfz]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u with h | h
      · exact ⟨w, hw_mem, h⟩
      · refine ⟨-w, ⟨by simpa [mem_ball] using hw_mem.1, neg_ne_zero.mpr hw_mem.2⟩, ?_⟩
        rw [hFt_neg w (ball_subset_closedBall hw_mem.1), h, neg_neg]
  -- Local $C^1$ $K$-quasiconformality of `Ftilde` and its inverse on `ball 0 1 \ {0}`.
  have hFt_local_rep : ∀ w₀ ∈ ball (0 : ℂ) 1 \ {0},
      ∃ r > 0, ball w₀ r ⊆ ball (0 : ℂ) 1 \ {0} ∧
        (∀ w ∈ ball w₀ r, 0 < (f (w ^ 2) / Ftilde w₀ ^ 2).re) ∧
        Set.EqOn Ftilde
          (fun w ↦ Ftilde w₀ * Complex.exp (Complex.log (f (w ^ 2) / Ftilde w₀ ^ 2) / 2))
          (ball w₀ r) := by
    intro w₀ hw₀
    set u₀ := Ftilde w₀
    have hu₀ : u₀ ∈ ball (0 : ℂ) 1 \ {0} := hFt_bij.mapsTo hw₀
    have hu₀_ne : u₀ ≠ 0 := hu₀.2
    have hcont_at : ContinuousAt Ftilde w₀ :=
      hFt_cont.continuousAt (Filter.mem_of_superset
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw₀)
        (fun _ hz ↦ ball_subset_closedBall hz.1))
    obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw₀)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont_at (‖u₀‖ / 4)
      (by positivity)
    have hre_all : ∀ w ∈ ball w₀ (min r₁ r₂),
        0 < (Ftilde w / u₀).re ∧ 0 < (f (w ^ 2) / u₀ ^ 2).re ∧
        f (w ^ 2) / u₀ ^ 2 = (Ftilde w / u₀) ^ 2 := by
      intro w hw
      have hw_mem : w ∈ ball (0 : ℂ) 1 \ {0} := hsub₁ (ball_subset_ball (min_le_left _ _) hw)
      have hdist : ‖Ftilde w / u₀ - 1‖ < 1 / 4 := by
        rw [show Ftilde w / u₀ - 1 = (Ftilde w - u₀) / u₀ by field_simp [hu₀_ne], norm_div,
          div_lt_iff₀ (norm_pos_iff.mpr hu₀_ne)]
        have hlt := hball₂ (ball_subset_ball (min_le_right _ _) hw)
        rw [dist_eq_norm] at hlt
        linarith
      have hsq_eq : f (w ^ 2) / u₀ ^ 2 = (Ftilde w / u₀) ^ 2 := by
        have hw2 : w ^ 2 ∈ ball (0 : ℂ) 1 := by
          simp only [mem_ball, dist_zero_right, norm_pow]
          have h1 : ‖w‖ < 1 := by simpa [mem_ball] using hw_mem.1
          nlinarith [norm_nonneg w]
        rw [div_pow, hFt_sq w (ball_subset_closedBall hw_mem.1), hF_eq hw2]
      set z := Ftilde w / u₀ - 1
      have hre1 : 0 < (Ftilde w / u₀).re := by
        have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        have h2 : (Ftilde w / u₀).re = 1 + z.re := by simp [z]
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 hdist)).1]
      have hre2 : 0 < (f (w ^ 2) / u₀ ^ 2).re := by
        rw [hsq_eq]
        have hexp : (Ftilde w / u₀) ^ 2 = 1 + (2 * z + z ^ 2) := by simp only [z]; ring
        rw [hexp, add_re, one_re]
        have hnb : ‖2 * z + z ^ 2‖ ≤ 2 * ‖z‖ + ‖z‖ ^ 2 := by
          calc ‖2 * z + z ^ 2‖ ≤ ‖2 * z‖ + ‖z ^ 2‖ := norm_add_le _ _
            _ = 2 * ‖z‖ + ‖z‖ ^ 2 := by simp [norm_pow]
        have hrb : |(2 * z + z ^ 2).re| ≤ ‖2 * z + z ^ 2‖ := Complex.abs_re_le_norm _
        have hlt1 : 2 * ‖z‖ + ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
        linarith [(abs_lt.mp (lt_of_le_of_lt (hrb.trans hnb) hlt1)).1]
      exact ⟨hre1, hre2, hsq_eq⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦ hsub₁ (ball_subset_ball (min_le_left _ _) hw),
      fun w hw ↦ (hre_all w hw).2.1, fun w hw ↦ ?_⟩
    obtain ⟨hre1, hre2, hsq_eq⟩ := hre_all w hw
    set a := Ftilde w / u₀
    set b := Complex.exp (Complex.log (f (w ^ 2) / u₀ ^ 2) / 2)
    have hne : f (w ^ 2) / u₀ ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre2; linarith
    have hb_sq : b ^ 2 = a ^ 2 := by
      dsimp only [b]
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hne, hsq_eq]
    have hb_re : 0 < b.re := by
      simp only [b, Complex.exp_re]
      refine mul_pos (Real.exp_pos _) ?_
      have him : (Complex.log (f (w ^ 2) / u₀ ^ 2) / 2).im = (f (w ^ 2) / u₀ ^ 2).arg / 2 := by
        simp [Complex.log_im]
      rw [him]
      have harg : |(f (w ^ 2) / u₀ ^ 2).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl hre2)
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos],
        by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩
    have hab : a = b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq.symm with h | h
      · exact h
      · exfalso
        have : a.re = -b.re := by rw [h, neg_re]
        linarith
    calc Ftilde w = u₀ * a := by simp only [a]; exact (mul_div_cancel₀ _ hu₀_ne).symm
      _ = u₀ * b := by rw [hab]
  have hFt_cd_qc : ∀ w₀ ∈ ball (0 : ℂ) 1 \ {0},
      ContDiffAt ℝ 1 Ftilde w₀ ∧
      0 < (fderiv ℝ Ftilde w₀).det ∧
      ‖fderiv ℝ Ftilde w₀‖ ^ 2 ≤ K * (fderiv ℝ Ftilde w₀).det := by
    intro w₀ hw₀
    obtain ⟨r, hr, hsub, hre_pos, heq⟩ := hFt_local_rep w₀ hw₀
    set u₀ := Ftilde w₀
    have hu₀_ne : u₀ ≠ 0 := (hFt_bij.mapsTo hw₀).2
    have hw₀2 : w₀ ^ 2 ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, norm_pow]
      have h1 : ‖w₀‖ < 1 := by simpa [mem_ball] using hw₀.1
      nlinarith [norm_nonneg w₀]
    set ψ : ℂ → ℂ := fun v ↦ u₀ * Complex.exp (Complex.log (v / u₀ ^ 2) / 2)
    have hloc : Ftilde =ᶠ[𝓝 w₀] fun w ↦ ψ (f (w ^ 2)) := by
      filter_upwards [ball_mem_nhds w₀ hr] with w hw
      exact heq hw
    have hsq_cd : ContDiffAt ℝ 1 (fun w : ℂ ↦ w ^ 2) w₀ :=
      (contDiffAt_id (𝕜 := ℝ)).pow 2
    have hf_cd : ContDiffAt ℝ 1 f (w₀ ^ 2) := hf.2.2.2.2.1.contDiffAt (isOpen_ball.mem_nhds hw₀2)
    have hψ_at : f (w₀ ^ 2) / u₀ ^ 2 ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos w₀ (mem_ball_self hr)))
    have hψ_hd : HasDerivAt ψ (1 / (2 * u₀)) (f (w₀ ^ 2)) := by
      have hfw : f (w₀ ^ 2) = u₀ ^ 2 := by
        rw [← hF_eq hw₀2, ← hFt_sq w₀ (ball_subset_closedBall hw₀.1)]
      have h1 : HasDerivAt (fun v : ℂ ↦ v / u₀ ^ 2) (1 / u₀ ^ 2) (f (w₀ ^ 2)) :=
        (hasDerivAt_id (f (w₀ ^ 2))).div_const (u₀ ^ 2)
      have h2 : HasDerivAt (fun v : ℂ ↦ Complex.log (v / u₀ ^ 2))
          ((1 / u₀ ^ 2) / (f (w₀ ^ 2) / u₀ ^ 2)) (f (w₀ ^ 2)) :=
        h1.clog hψ_at
      have h3 : HasDerivAt (fun v : ℂ ↦ Complex.log (v / u₀ ^ 2) / 2)
          (((1 / u₀ ^ 2) / (f (w₀ ^ 2) / u₀ ^ 2)) / 2) (f (w₀ ^ 2)) :=
        h2.div_const 2
      have h4 : HasDerivAt (fun v : ℂ ↦ Complex.exp (Complex.log (v / u₀ ^ 2) / 2))
          (Complex.exp (Complex.log (f (w₀ ^ 2) / u₀ ^ 2) / 2) *
            (((1 / u₀ ^ 2) / (f (w₀ ^ 2) / u₀ ^ 2)) / 2)) (f (w₀ ^ 2)) :=
        h3.cexp
      have h5 := h4.const_mul u₀
      convert h5 using 1
      have hu2 : u₀ ^ 2 ≠ 0 := pow_ne_zero 2 hu₀_ne
      rw [hfw, div_self hu2, Complex.log_one, zero_div, Complex.exp_zero]
      field_simp [hu₀_ne]
    have hψ_cd : ContDiffAt ℝ 1 ψ (f (w₀ ^ 2)) := by
      have hopen : IsOpen {v : ℂ | v / u₀ ^ 2 ∈ slitPlane} :=
        Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)
      have hdiff_ψ : DifferentiableOn ℂ ψ {v : ℂ | v / u₀ ^ 2 ∈ slitPlane} := by
        intro v hv
        have h1 : HasDerivAt (fun x : ℂ ↦ x / u₀ ^ 2) (1 / u₀ ^ 2) v :=
          (hasDerivAt_id v).div_const _
        have h2 := (((h1.clog hv).div_const 2).cexp).const_mul u₀
        exact h2.differentiableAt.differentiableWithinAt
      have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
      have hcd_at : ContDiffAt ℂ (∞ : WithTop ℕ∞) ψ (f (w₀ ^ 2)) :=
        (hdiff_ψ.contDiffOn hopen).contDiffAt (hopen.mem_nhds hψ_at)
      exact (hcd_at.restrict_scalars ℝ).of_le h1le
    have h1 : ContDiffAt ℝ 1 (fun w : ℂ ↦ f (w ^ 2)) w₀ :=
      ContDiffAt.comp (g := f) (f := fun w : ℂ ↦ w ^ 2) w₀ hf_cd hsq_cd
    have hcd_comp : ContDiffAt ℝ 1 (fun w ↦ ψ (f (w ^ 2))) w₀ :=
      ContDiffAt.comp (g := ψ) (f := fun w : ℂ ↦ f (w ^ 2)) w₀ hψ_cd h1
    have hcd_Ft : ContDiffAt ℝ 1 Ftilde w₀ := hcd_comp.congr_of_eventuallyEq hloc
    have hfd_eq : fderiv ℝ Ftilde w₀ =
        ((fderiv ℝ ψ (f (w₀ ^ 2))).comp (fderiv ℝ f (w₀ ^ 2))).comp
          (fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀) := by
      rw [hloc.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (fun w : ℂ ↦ w ^ 2) w₀ := hsq_cd.differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ f (w₀ ^ 2) := hf_cd.differentiableAt one_ne_zero
      have hd3 : DifferentiableAt ℝ ψ (f (w₀ ^ 2)) := hψ_cd.differentiableAt one_ne_zero
      have hd12 : DifferentiableAt ℝ (f ∘ fun w : ℂ ↦ w ^ 2) w₀ :=
        DifferentiableAt.comp (g := f) (f := fun w : ℂ ↦ w ^ 2) w₀ hd2 hd1
      change fderiv ℝ (ψ ∘ (f ∘ fun w : ℂ ↦ w ^ 2)) w₀ = _
      rw [fderiv_comp w₀ hd3 hd12, fderiv_comp (g := f) (f := fun w : ℂ ↦ w ^ 2) w₀ hd2 hd1,
        ContinuousLinearMap.comp_assoc]
      rfl
    obtain ⟨hdet_sq, hnorm_sq⟩ := det_fderiv_of_hasDerivAt (hasDerivAt_pow 2 w₀)
    obtain ⟨hdet_ψ, hnorm_ψ⟩ := det_fderiv_of_hasDerivAt hψ_hd
    obtain ⟨hdet_f, hqc_f⟩ := hf.2.2.2.2.2.2 (w₀ ^ 2) hw₀2
    have hdet_comp : (fderiv ℝ Ftilde w₀).det =
        (fderiv ℝ ψ (f (w₀ ^ 2))).det * (fderiv ℝ f (w₀ ^ 2)).det *
          (fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀).det := by
      rw [hfd_eq]
      change LinearMap.det ((((fderiv ℝ ψ (f (w₀ ^ 2))).toLinearMap).comp
        (fderiv ℝ f (w₀ ^ 2)).toLinearMap).comp
        (fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀).toLinearMap) = _
      rw [LinearMap.det_comp, LinearMap.det_comp]
    have hpos_sq : 0 < (fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀).det := by
      rw [hdet_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa using mul_ne_zero two_ne_zero hw₀.2))
    have hpos_ψ : 0 < (fderiv ℝ ψ (f (w₀ ^ 2))).det := by
      rw [hdet_ψ]
      exact sq_pos_of_pos (norm_pos_iff.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hu₀_ne)))
    refine ⟨hcd_Ft, by rw [hdet_comp]; exact mul_pos (mul_pos hpos_ψ hdet_f) hpos_sq, ?_⟩
    have hnorm_le : ‖fderiv ℝ Ftilde w₀‖ ≤
        ‖fderiv ℝ ψ (f (w₀ ^ 2))‖ * ‖fderiv ℝ f (w₀ ^ 2)‖ *
          ‖fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀‖ := by
      rw [hfd_eq]
      calc ‖((fderiv ℝ ψ (f (w₀ ^ 2))).comp (fderiv ℝ f (w₀ ^ 2))).comp
              (fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀)‖
          ≤ ‖(fderiv ℝ ψ (f (w₀ ^ 2))).comp (fderiv ℝ f (w₀ ^ 2))‖ *
              ‖fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖fderiv ℝ ψ (f (w₀ ^ 2))‖ * ‖fderiv ℝ f (w₀ ^ 2)‖) *
              ‖fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    calc ‖fderiv ℝ Ftilde w₀‖ ^ 2
        ≤ (‖fderiv ℝ ψ (f (w₀ ^ 2))‖ * ‖fderiv ℝ f (w₀ ^ 2)‖ *
            ‖fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = ‖fderiv ℝ ψ (f (w₀ ^ 2))‖ ^ 2 * ‖fderiv ℝ f (w₀ ^ 2)‖ ^ 2 *
            ‖fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀‖ ^ 2 := by ring
      _ = (fderiv ℝ ψ (f (w₀ ^ 2))).det * ‖fderiv ℝ f (w₀ ^ 2)‖ ^ 2 *
            (fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀).det := by
          rw [hdet_ψ, hnorm_ψ, hdet_sq, hnorm_sq]
      _ ≤ (fderiv ℝ ψ (f (w₀ ^ 2))).det * (K * (fderiv ℝ f (w₀ ^ 2)).det) *
            (fderiv ℝ (fun w : ℂ ↦ w ^ 2) w₀).det := by
          have h1 := mul_le_mul_of_nonneg_left hqc_f hpos_ψ.le
          exact mul_le_mul_of_nonneg_right h1 hpos_sq.le
      _ = K * (fderiv ℝ Ftilde w₀).det := by rw [hdet_comp]; ring
  -- Regularity of `invFunOn Ftilde (ball 0 1 \ {0})` via `ContDiffAt.to_localInverse`.
  have hFt_inv_cd : ContDiffOn ℝ 1 (Function.invFunOn Ftilde (ball (0 : ℂ) 1 \ {0}))
      (ball (0 : ℂ) 1 \ {0}) := by
    have hinv_Ft := hFt_bij.invOn_invFunOn
    intro u₀ hu₀
    set w₀ := Function.invFunOn Ftilde (ball (0 : ℂ) 1 \ {0}) u₀
    have hw₀ : w₀ ∈ ball (0 : ℂ) 1 \ {0} := (bijOn_invFunOn hFt_bij).mapsTo hu₀
    have hFw₀ : Ftilde w₀ = u₀ := hinv_Ft.2 hu₀
    obtain ⟨hcd_w, hdet_w, -⟩ := hFt_cd_qc w₀ hw₀
    have hdet_ne : (fderiv ℝ Ftilde w₀).det ≠ 0 := hdet_w.ne'
    obtain ⟨uL, huL⟩ := (LinearMap.isUnit_iff_isUnit_det (fderiv ℝ Ftilde w₀).toLinearMap).mpr
      (isUnit_iff_ne_zero.mpr hdet_ne)
    have hbij_L : Function.Bijective (fderiv ℝ Ftilde w₀).toLinearMap := by
      rw [← huL]
      refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨uL.inv y, ?_⟩⟩
      · have h1 := congrArg uL.inv h
        change (uL.inv * uL.val) x = (uL.inv * uL.val) y at h1
        simpa [uL.inv_val] using h1
      · change (uL.val * uL.inv) y = y
        simp
    let e : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ Ftilde w₀).toLinearMap hbij_L).toContinuousLinearEquiv
    have he_coe : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ Ftilde w₀ := by ext v; rfl
    have hfd : HasFDerivAt Ftilde (e : ℂ →L[ℝ] ℂ) w₀ := by
      rw [he_coe]
      exact (hcd_w.differentiableAt one_ne_zero).hasFDerivAt
    have hstrict : HasStrictFDerivAt Ftilde (e : ℂ →L[ℝ] ℂ) w₀ :=
      hcd_w.hasStrictFDerivAt hfd one_ne_zero
    have hloc_cd : ContDiffAt ℝ 1 (hstrict.localInverse Ftilde e w₀) (Ftilde w₀) :=
      hcd_w.to_localInverse hfd one_ne_zero
    have hloc_eq : Function.invFunOn Ftilde (ball (0 : ℂ) 1 \ {0}) =ᶠ[𝓝 u₀]
        hstrict.localInverse Ftilde e w₀ := by
      rw [← hFw₀]
      have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
      have hnhds : hstrict.localInverse Ftilde e w₀ ⁻¹' (ball (0 : ℂ) 1 \ {0}) ∈ 𝓝 (Ftilde w₀) :=
        hstrict.localInverse_tendsto (hopen.mem_nhds hw₀)
      filter_upwards [hnhds, hstrict.eventually_right_inverse,
        hopen.mem_nhds (hFw₀.symm ▸ hu₀)] with y hyU hyf hyV
      exact hFt_bij.injOn ((bijOn_invFunOn hFt_bij).mapsTo hyV) hyU
        (by rw [hinv_Ft.2 hyV, hyf])
    exact ((hFw₀ ▸ hloc_cd).congr_of_eventuallyEq hloc_eq).contDiffWithinAt
  have hFt_qc : IsQuasiconformalDiffeoOn K Ftilde (ball (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1 \ {0}) :=
    ⟨hf.1, isOpen_ball.sdiff isClosed_singleton, isOpen_ball.sdiff isClosed_singleton, hFt_bij,
      fun w hw ↦ (hFt_cd_qc w hw).1.contDiffWithinAt, hFt_inv_cd,
      fun w hw ↦ ⟨(hFt_cd_qc w hw).2.1, (hFt_cd_qc w hw).2.2⟩⟩
  exact ⟨Ftilde, φ, d, hFt_cont, hFt0, hFt_sq, hFt_neg, hFt_qc, hφ_cont, hφ_mono, hφ_per,
    hF_exp, hFt_sph⟩

end PaperLib

end
