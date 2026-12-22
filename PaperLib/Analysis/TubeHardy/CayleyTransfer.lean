/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.CayleyMeasure
public import PaperLib.Analysis.TubeHardy.InteriorBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Tube–Polydisc Cayley Transfer, Boundary Values, and $L^p(\mathbb{R}^n)$ Convergence

This module transfers `Complex.TubeHardy p (octantCone σ)` to `PolydiscHardy p n` via the
Cayley transform and proves unrestricted product nontangential boundary limits and
$L^p(\mathbb{R}^n)$ boundary convergence for all $0 < p < \infty$:

1. **Cayley pullback into `PolydiscHardy p n`**: `Complex.TubeHardy.toPolydisc` constructed via
   Fatou regularization $(1 + w_i + \eta(1 - w_i))^{-2/p}$ ($\eta \to 0^+$) and vertical shifts
   $z + i \delta$ ($\delta \to 0^+$), with `Complex.TubeHardy.norm_toPolydisc_rpow_le`
   ($\|\mathrm{toPolydisc}\, f\|^p \le (4\pi)^{-n} \|f\|^p$).
2. **Intrinsic boundary limit, unrestricted NTBL, and $L^p(\mathbb{R}^n)$ convergence**:
   `Complex.tubeStolzCone`, `Complex.TubeHardy.tubeBoundaryValue`,
   `Complex.TubeHardy.ae_tendsto_tubeNTBL`,
   `Complex.TubeHardy.integrable_norm_tubeBoundaryValue_rpow`, and
   `Complex.TubeHardy.tendsto_tubeSlice_sub_tubeBoundaryValue`.

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

private lemma add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : Complex.I + z ≠ 0 := by
  simpa [add_comm] using TauCeti.add_I_ne_zero_of_im_nonneg hz

/-! ### 1. Cayley Pullback into `PolydiscHardy p n` -/

namespace TubeHardy

section ToPolydisc

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

private lemma differentiableOn_finset_prod' {ι : Type*} {s : Set (Fin n → ℂ)}
    (t : Finset ι) {g : ι → (Fin n → ℂ) → ℂ} (hg : ∀ i ∈ t, DifferentiableOn ℂ (g i) s) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ t, g i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert i t hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod' {α ι : Type*} {l : Filter α}
    (t : Finset ι) {g : ι → α → ℂ} {L : ι → ℂ}
    (hg : ∀ i ∈ t, Tendsto (g i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∏ i ∈ t, g i x) l (𝓝 (∏ i ∈ t, L i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_prod' {α ι : Type*} [TopologicalSpace α] {a : α}
    (t : Finset ι) {g : ι → α → ℂ} (hg : ∀ i ∈ t, ContinuousAt (g i) a) :
    ContinuousAt (fun x ↦ ∏ i ∈ t, g i x) a :=
  tendsto_finset_prod' t fun i hi ↦ (hg i hi).tendsto

/-- The raw Cayley pullback of `f : TubeHardy p (firstOctant n)` to `unitPolydisc n`:
$w \mapsto \bigl(\prod_i (1 + w_i)^{-2/p}\bigr)\, f(\alpha(w))$. -/
noncomputable def toPolydiscRaw (f : TubeHardy p (firstOctant n)) (w : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) * f (tubeCayleyInv w)

private lemma tubeCayleyInv_mem_firstOctant {w : Fin n → ℂ} (hw : w ∈ unitPolydisc n) :
    tubeCayleyInv w ∈ imagTubeDomain (firstOctant n) :=
  mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun i ↦
    cayleyDisc_im_pos (mem_unitPolydisc_iff.mp hw i))

omit [Fact (0 < p)] in
theorem differentiableOn_toPolydiscRaw (f : TubeHardy p (firstOctant n)) :
    DifferentiableOn ℂ (toPolydiscRaw f) (unitPolydisc n) := by
  refine (differentiableOn_finset_prod' Finset.univ fun i _ ↦ ?_).mul
    (f.differentiableOn.comp (differentiableOn_tubeCayleyInv n)
      fun _ hw ↦ tubeCayleyInv_mem_firstOctant hw)
  exact ((differentiable_const 1).add (differentiable_apply i)).differentiableOn.cpow_const
    fun w hw ↦ one_add_mem_slitPlane_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i)

theorem polydiscRadialMean_toPolydiscRaw_le (f : TubeHardy p (firstOctant n))
    {r : Fin n → ℝ} (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p (toPolydiscRaw f) r ≤
      (4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  have hrpow_eq : ∀ {F : (Fin n → ℂ) → ℂ} (_hF : ContinuousOn F (unitPolydisc n))
      (s : Fin n → ℝ) (hs : ∀ i, s i ∈ Set.Ico (0 : ℝ) 1),
      ENNReal.ofReal (polydiscRadialMean p F s) =
        ∫⁻ θ : Fin n → AddCircle (1 : ℝ), ‖F (polydiscRadialPoint s θ)‖ₑ ^ p
          ∂polydiscTorusMeasure n := fun {F} hF s hs ↦ by
    have hc : Continuous fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ‖F (polydiscRadialPoint s θ)‖ ^ p :=
      ((hF.comp_continuous (continuous_polydiscRadialPoint s)
        (polydiscRadialPoint_mem_unitPolydisc hs)).norm).rpow_const fun _ ↦ Or.inr hp.le
    rw [polydiscRadialMean_def, ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    exact lintegral_congr fun θ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
  have hstep_δ : ∀ (δ₀ : ℝ), 0 < δ₀ →
      polydiscRadialMean p
        (fun w ↦ (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) *
          f (tubeCayleyInv w + fun _ : Fin n ↦ (δ₀ : ℂ) * Complex.I)) r ≤
        (4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p := by
    intro δ₀ hδ₀
    let shδ : Fin n → ℂ := fun _ ↦ (δ₀ : ℂ) * Complex.I
    let fδ : (Fin n → ℂ) → ℂ := fun z ↦ f (z + shδ)
    have hfδ_mem : ∀ {z : Fin n → ℂ}, (∀ i, 0 ≤ (z i).im) →
        (z + shδ) ∈ imagTubeDomain (firstOctant n) := fun {z} hz ↦
      mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun i ↦ by
        have him : ((z + shδ) i).im = (z i).im + δ₀ := by simp [shδ]
        rw [him]; linarith [hz i])
    have hfδ_diff : DifferentiableOn ℂ fδ {z : Fin n → ℂ | ∀ i, 0 ≤ (z i).im} :=
      f.differentiableOn.comp (differentiable_id.add (differentiable_const shδ)).differentiableOn
        fun _ hz ↦ hfδ_mem hz
    let Mδ : ℝ := (2 / Real.pi) ^ ((n : ℝ) / p) * ‖f‖ * (δ₀ ^ n) ^ (-(1 / p))
    have hfδ_bdd : ∀ {z : Fin n → ℂ}, (∀ i, 0 ≤ (z i).im) → ‖fδ z‖ ≤ Mδ := by
      intro z hz
      have h1 := norm_apply_le_firstOctant f (hfδ_mem hz)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg f)))
      have hprod_ge : δ₀ ^ n ≤ ∏ i : Fin n, ((z + shδ) i).im := by
        calc
          δ₀ ^ n = ∏ _i : Fin n, δ₀ := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ i : Fin n, ((z + shδ) i).im :=
                Finset.prod_le_prod₀ (fun _ _ ↦ hδ₀.le) fun i _ ↦ by
                  have him : ((z + shδ) i).im = (z i).im + δ₀ := by simp [shδ]
                  rw [him]; linarith [hz i]
      rw [Real.rpow_neg (lt_of_lt_of_le (pow_pos hδ₀ n) hprod_ge).le,
        Real.rpow_neg (pow_pos hδ₀ n).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hδ₀ n) _)
        (Real.rpow_le_rpow (pow_pos hδ₀ n).le hprod_ge (by positivity))
    let Gη : ℝ → (Fin n → ℂ) → ℂ := fun η w ↦
      (∏ i : Fin n, (1 + w i + (η : ℂ) * (1 - w i)) ^ ((-2 / p : ℝ) : ℂ)) *
        fδ (tubeCayleyInv w)
    have hη_bound : ∀ (η : ℝ), 0 < η → η < 1 →
        polydiscRadialMean p (Gη η) r ≤ (4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p := by
      intro η hη0 hη1
      have hGη_diff : DifferentiableOn ℂ (Gη η) (unitPolydisc n) := by
        refine (differentiableOn_finset_prod' Finset.univ fun i _ ↦ ?_).mul
          (hfδ_diff.comp (differentiableOn_tubeCayleyInv n) fun w hw i ↦
            (cayleyDisc_im_pos (mem_unitPolydisc_iff.mp hw i)).le)
        refine (((differentiable_const 1).add (differentiable_apply i)).add
          ((differentiable_const (η : ℂ)).mul
            ((differentiable_const 1).sub (differentiable_apply i)))).differentiableOn.cpow_const
          fun w hw ↦ one_add_reg_mem_slitPlane (mem_unitPolydisc_iff.mp hw i).le hη0 hη1
      have hGη_bdd : ∀ {w : Fin n → ℂ}, (∀ i, ‖w i‖ ≤ 1 ∧ 1 + w i ≠ 0) →
          ‖Gη η w‖ ≤ ((2 * η) ^ (-2 / p)) ^ n * Mδ := by
        intro w hw
        dsimp only [Gη]
        rw [norm_mul, norm_prod]
        refine mul_le_mul ?_ (hfδ_bdd fun i ↦ cayleyDisc_im_nonneg (hw i).1 (hw i).2)
          (_root_.norm_nonneg _) (by positivity)
        calc
          ∏ i : Fin n, ‖(1 + w i + (η : ℂ) * (1 - w i)) ^ ((-2 / p : ℝ) : ℂ)‖
              = ∏ i : Fin n, ‖1 + w i + (η : ℂ) * (1 - w i)‖ ^ (-2 / p) :=
                Finset.prod_congr rfl fun i _ ↦ Complex.norm_cpow_real _ _
          _ ≤ ∏ _i : Fin n, (2 * η) ^ (-2 / p) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
                  fun i _ ↦ ?_
                have hre_ge : 2 * η ≤ ‖1 + w i + (η : ℂ) * (1 - w i)‖ := by
                  have hre1 : -1 ≤ (w i).re := by
                    linarith [abs_le.mp ((Complex.abs_re_le_norm (w i)).trans (hw i).1)]
                  have hre2 : (1 + w i + (η : ℂ) * (1 - w i)).re =
                      (1 - η) * (1 + (w i).re) + 2 * η := by
                    simp only [add_re, sub_re, one_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
                      zero_mul, sub_zero]
                    ring
                  have hre3 : 2 * η ≤ (1 + w i + (η : ℂ) * (1 - w i)).re := by
                    nlinarith [sub_nonneg.mpr hη1.le]
                  exact hre3.trans (Complex.re_le_norm _)
                rw [neg_div, Real.rpow_neg (by linarith [hre_ge, hη0]),
                  Real.rpow_neg (by positivity)]
                exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
                  (Real.rpow_le_rpow (by positivity) hre_ge (by positivity))
          _ = ((2 * η) ^ (-2 / p)) ^ n := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      let rMax : ℝ := if hd : 0 < n then
          Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ r else 0
      have hrMax_ge : ∀ i : Fin n, r i ≤ rMax := fun i ↦ by
        have hd : 0 < n := i.pos
        simp only [rMax, dite_eq_left hd]
        exact Finset.le_sup' r (Finset.mem_univ i)
      have hrMax_lt : rMax < 1 := by
        by_cases hd : 0 < n
        · simp only [rMax, dite_eq_left hd]
          exact (Finset.sup'_lt_iff _).mpr fun i _ ↦ (hr i).2
        · simp [rMax, dite_eq_right hd]
      let tSeq : ℕ → ℝ := fun k ↦ 1 - (1 - rMax) / ((k : ℝ) + 2)
      have ht_ge : ∀ k : ℕ, ∀ i : Fin n, r i ≤ tSeq k := fun k i ↦ by
        have : (1 - rMax) / ((k : ℝ) + 2) ≤ 1 - rMax :=
          div_le_self (sub_pos.mpr hrMax_lt).le (by linarith)
        dsimp [tSeq]; linarith [hrMax_ge i]
      have ht_lt : ∀ k : ℕ, tSeq k < 1 := fun k ↦ by
        have : 0 < (1 - rMax) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hrMax_lt) (by positivity)
        dsimp [tSeq]; linarith
      have ht_pos : ∀ k : ℕ, 0 ≤ tSeq k := fun k ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hd
        · have : 0 ≤ (1 : ℝ) - 1 / ((k : ℝ) + 2) := by
            have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          simpa [tSeq, rMax] using this
        · exact (hr ⟨0, hd⟩).1.trans (ht_ge k ⟨0, hd⟩)
      have ht_tend : Tendsto tSeq atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 - rMax) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [tSeq] using tendsto_const_nhds.sub h1
      let Bconst : ℝ := (((2 * η) ^ (-2 / p)) ^ n * max Mδ 0) ^ p
      have hGη_lim : Tendsto (fun k : ℕ ↦
          polydiscRadialMean p (Gη η) (fun _ ↦ tSeq k)) atTop
          (𝓝 (∫ θ, ‖Gη η (fun i ↦ PolydiscHardyCore.circleChar (θ i))‖ ^ p
            ∂polydiscTorusMeasure n)) := by
        simp_rw [polydiscRadialMean_def]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ Bconst) (fun k ↦ ?_)
          (integrable_const Bconst) (fun k ↦ Eventually.of_forall fun θ ↦ ?_) ?_
        · exact (((hGη_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
            (polydiscRadialPoint_mem_unitPolydisc
              (fun _ ↦ ⟨ht_pos k, ht_lt k⟩))).norm).rpow_const
            fun _ ↦ Or.inr hp.le).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
          have hmem := polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨ht_pos k, ht_lt k⟩) θ
          have hmem' := mem_unitPolydisc_iff.mp hmem
          have h1 := hGη_bdd (w := polydiscRadialPoint (fun _ ↦ tSeq k) θ)
            fun i ↦ ⟨(hmem' i).le, one_add_ne_zero_of_norm_lt_one (hmem' i)⟩
          have h2 : ‖Gη η (polydiscRadialPoint (fun _ ↦ tSeq k) θ)‖ ≤
              ((2 * η) ^ (-2 / p)) ^ n * max Mδ 0 :=
            h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
          exact Real.rpow_le_rpow (_root_.norm_nonneg _) h2 hp.le
        · filter_upwards [ae_circleChar_ne_neg_one n] with θ hθ
          have hpt_lim : Tendsto (fun k : ℕ ↦
              polydiscRadialPoint (fun _ ↦ tSeq k) θ)
              atTop (𝓝 (fun i ↦ PolydiscHardyCore.circleChar (θ i))) := by
            refine tendsto_pi_nhds.mpr fun i ↦ ?_
            simpa [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def] using
              (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_tend).mul_const
                (PolydiscHardyCore.circleChar (θ i))
          have hc_prod : ContinuousAt (fun w : Fin n → ℂ ↦
              ∏ i : Fin n, (1 + w i + (η : ℂ) * (1 - w i)) ^ ((-2 / p : ℝ) : ℂ))
              (fun i ↦ PolydiscHardyCore.circleChar (θ i)) := by
            refine continuousAt_finset_prod' Finset.univ fun i _ ↦ ?_
            exact (_root_.continuousAt_cpow_const
              (one_add_reg_mem_slitPlane (by simp) hη0 hη1)).comp
              (f := fun w : Fin n → ℂ ↦ 1 + w i + (η : ℂ) * (1 - w i)) (by fun_prop)
          have hc_fδ : ContinuousAt (fun w : Fin n → ℂ ↦ fδ (tubeCayleyInv w))
              (fun i ↦ PolydiscHardyCore.circleChar (θ i)) := by
            let ζ : Fin n → ℂ := fun i ↦ PolydiscHardyCore.circleChar (θ i)
            have hmem_im : ∀ i : Fin n, 0 ≤ (tubeCayleyInv ζ i).im := fun i ↦
              cayleyDisc_im_nonneg (by simp [ζ]) fun h0 ↦
                hθ i (eq_neg_of_add_eq_zero_right h0)
            have hopen : IsOpen {z : Fin n → ℂ | ∀ i, -δ₀ < (z i).im} := by
              have heq : {z : Fin n → ℂ | ∀ i, -δ₀ < (z i).im} =
                  ⋂ i : Fin n, {z : Fin n → ℂ | -δ₀ < (z i).im} := by ext z; simp
              rw [heq]
              exact isOpen_iInter_of_finite fun i ↦
                isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply i))
            have hfδ_open : DifferentiableOn ℂ fδ {z : Fin n → ℂ | ∀ i, -δ₀ < (z i).im} :=
              f.differentiableOn.comp
                (differentiable_id.add (differentiable_const shδ)).differentiableOn
                fun z hz ↦ mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun i ↦ by
                  have him : ((z + shδ) i).im = (z i).im + δ₀ := by simp [shδ]
                  change 0 < ((z + shδ) i).im
                  rw [him]; linarith [hz i])
            have hfδ_at : ContinuousAt fδ (tubeCayleyInv ζ) :=
              hfδ_open.continuousOn.continuousAt (hopen.mem_nhds fun i ↦ by linarith [hmem_im i])
            have hc_inv : ContinuousAt (tubeCayleyInv (n := n)) ζ := by
              refine continuousAt_pi.mpr fun i ↦ ?_
              have hc_i : ContinuousAt (fun w : Fin n → ℂ ↦ w i) ζ :=
                (continuous_apply i).continuousAt
              refine (continuousAt_const.mul (continuousAt_const.sub hc_i)).div
                (continuousAt_const.add hc_i) ?_
              intro h0; exact hθ i (eq_neg_of_add_eq_zero_right h0)
            exact hfδ_at.comp hc_inv
          exact ((Real.continuous_rpow_const hp.le).tendsto _).comp
            ((hc_prod.mul hc_fδ).tendsto.comp hpt_lim).norm
      have hmono : ∀ k : ℕ, polydiscRadialMean p (Gη η) r ≤
          polydiscRadialMean p (Gη η) (fun _ ↦ tSeq k) := fun k ↦
        PolydiscHardy.polydiscRadialMean_mono hp hGη_diff (fun i ↦ (hr i).1) (ht_ge k)
          (fun _ ↦ ht_lt k)
      have hle_torus : polydiscRadialMean p (Gη η) r ≤
          ∫ θ, ‖Gη η (fun i ↦ PolydiscHardyCore.circleChar (θ i))‖ ^ p
            ∂polydiscTorusMeasure n :=
        ge_of_tendsto hGη_lim (Eventually.of_forall hmono)
      rw [integral_polydiscTorusMeasure_eq] at hle_torus
      refine hle_torus.trans ?_
      have hreal_eq : ∀ x : Fin n → ℝ,
          (cayleyWeightNN x : ℝ) *
            ‖Gη η (fun i ↦ PolydiscHardyCore.circleChar (realToTorus x i))‖ ^ p =
          (cayleyWeightNN x : ℝ) *
            ‖(∏ i : Fin n, (1 + cayleyUHP (x i : ℂ) +
              (η : ℂ) * (1 - cayleyUHP (x i : ℂ))) ^ ((-2 / p : ℝ) : ℂ)) *
              tubeSlice f (fun _ ↦ δ₀) x‖ ^ p := fun x ↦ by
        have hch : ∀ i : Fin n,
            PolydiscHardyCore.circleChar (realToTorus x i) = cayleyUHP (x i : ℂ) := fun i ↦
          (cayleyUHP_ofReal_eq_circleChar (x i)).symm
        have hinv : tubeCayleyInv (fun i ↦ cayleyUHP (x i : ℂ)) = fun i ↦ (x i : ℂ) :=
          funext fun i ↦ cayleyDisc_cayleyUHP (add_I_ne_zero_of_im_nonneg (by simp))
        have hfδ_eq : fδ (fun i ↦ (x i : ℂ)) = tubeSlice f (fun _ ↦ δ₀) x := rfl
        dsimp only [Gη]; simp_rw [hch]; rw [hinv, hfδ_eq]
      have hpt_le : ∀ x : Fin n → ℝ,
          (cayleyWeightNN x : ℝ) *
              ‖Gη η (fun i ↦ PolydiscHardyCore.circleChar (realToTorus x i))‖ ^ p ≤
            (4 * Real.pi) ^ (-(n : ℝ)) * ‖tubeSlice f (fun _ ↦ δ₀) x‖ ^ p := fun x ↦ by
        rw [hreal_eq x, norm_mul, norm_prod, Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦
          _root_.norm_nonneg _) (_root_.norm_nonneg _),
          ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ _root_.norm_nonneg _)]
        have hprod_bound : (cayleyWeightNN x : ℝ) *
            ∏ i : Fin n, ‖(1 + cayleyUHP (x i : ℂ) +
              (η : ℂ) * (1 - cayleyUHP (x i : ℂ))) ^ ((-2 / p : ℝ) : ℂ)‖ ^ p ≤
            (4 * Real.pi) ^ (-(n : ℝ)) := by
          rw [cayleyWeightNN_apply, ← Finset.prod_mul_distrib]
          calc
            ∏ i : Fin n, (Real.pi * (1 + x i ^ 2))⁻¹ *
                ‖(1 + cayleyUHP (x i : ℂ) +
                  (η : ℂ) * (1 - cayleyUHP (x i : ℂ))) ^ ((-2 / p : ℝ) : ℂ)‖ ^ p
                ≤ ∏ _i : Fin n, (4 * Real.pi)⁻¹ := by
                  refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg
                    (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (by positivity)))
                    (Real.rpow_nonneg (_root_.norm_nonneg _) p)) fun i _ ↦ ?_
                  rw [Complex.norm_cpow_real]
                  have hnorm_pos : 0 < ‖1 + cayleyUHP (x i : ℂ) +
                      (η : ℂ) * (1 - cayleyUHP (x i : ℂ))‖ := by
                    have hxim : (0 : ℝ) ≤ ((x i : ℂ)).im := Complex.ofReal_im _ ▸ le_rfl
                    have hmem := one_add_reg_mem_slitPlane
                      ((norm_cayleyUHP_le_one_iff (add_I_ne_zero_of_im_nonneg hxim)).mpr hxim)
                      hη0 hη1
                    exact norm_pos_iff.mpr (Complex.slitPlane_ne_zero hmem)
                  have hrp : (‖1 + cayleyUHP (x i : ℂ) +
                      (η : ℂ) * (1 - cayleyUHP (x i : ℂ))‖ ^ (-2 / p)) ^ p =
                      (‖1 + cayleyUHP (x i : ℂ) +
                        (η : ℂ) * (1 - cayleyUHP (x i : ℂ))‖ ^ 2)⁻¹ := by
                    rw [← Real.rpow_mul hnorm_pos.le,
                      show (-2 / p) * p = (-2 : ℝ) by field_simp [hp.ne'],
                      Real.rpow_neg hnorm_pos.le, ← Real.rpow_natCast]
                    norm_num
                  rw [hrp]
                  have hge := one_add_reg_cayleyUHP_ofReal_norm_ge (x i) η
                  have hle : (‖1 + cayleyUHP (x i : ℂ) +
                      (η : ℂ) * (1 - cayleyUHP (x i : ℂ))‖ ^ 2)⁻¹ ≤ (1 + x i ^ 2) / 4 := by
                    calc
                      (‖1 + cayleyUHP (x i : ℂ) + (η : ℂ) * (1 - cayleyUHP (x i : ℂ))‖ ^ 2)⁻¹
                          ≤ (4 / (1 + x i ^ 2))⁻¹ := inv_anti₀ (by positivity) hge
                      _ = (1 + x i ^ 2) / 4 := inv_div 4 (1 + x i ^ 2)
                  calc
                    (Real.pi * (1 + x i ^ 2))⁻¹ *
                        (‖1 + cayleyUHP (x i : ℂ) + (η : ℂ) * (1 - cayleyUHP (x i : ℂ))‖ ^ 2)⁻¹
                        ≤ (Real.pi * (1 + x i ^ 2))⁻¹ * ((1 + x i ^ 2) / 4) :=
                          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le
                            (by positivity)))
                    _ = (4 * Real.pi)⁻¹ := by
                          have h1x : 1 + x i ^ 2 ≠ 0 := by positivity
                          field_simp [Real.pi_ne_zero, h1x]
            _ = (4 * Real.pi) ^ (-(n : ℝ)) := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                    ← Real.rpow_natCast, Real.rpow_neg (by positivity),
                    Real.inv_rpow (by positivity)]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hprod_bound (Real.rpow_nonneg (_root_.norm_nonneg _) p)
      have hint_rhs : Integrable (fun x : Fin n → ℝ ↦
          (4 * Real.pi) ^ (-(n : ℝ)) * ‖tubeSlice f (fun _ ↦ δ₀) x‖ ^ p) :=
        (integrable_tubeSlice_norm_rpow hp f.continuousOn (mem_firstOctant_iff.mpr fun _ ↦ hδ₀)
          ((tubeHardyLIntegral_le_tubeHardyNormPow f (mem_firstOctant_iff.mpr fun _ ↦ hδ₀)).trans_lt
            f.tubeHardyNormPow_lt_top)).const_mul _
      have hint_lhs : Integrable (fun x : Fin n → ℝ ↦
          (cayleyWeightNN x : ℝ) •
            ‖Gη η (fun i ↦ PolydiscHardyCore.circleChar (realToTorus x i))‖ ^ p) := by
        have hcont_rhs : Continuous fun x : Fin n → ℝ ↦
            (cayleyWeightNN x : ℝ) * ‖(∏ i : Fin n, (1 + cayleyUHP (x i : ℂ) +
              (η : ℂ) * (1 - cayleyUHP (x i : ℂ))) ^ ((-2 / p : ℝ) : ℂ)) *
              tubeSlice f (fun _ ↦ δ₀) x‖ ^ p := by
          have hc_w : Continuous fun x : Fin n → ℝ ↦ (cayleyWeightNN x : ℝ) :=
            NNReal.continuous_coe.comp (continuous_cayleyWeightNN n)
          have hc_cay : ∀ i : Fin n, Continuous fun x : Fin n → ℝ ↦ cayleyUHP (x i : ℂ) := fun i ↦
            Continuous.div (by fun_prop) (by fun_prop) fun x ↦
              add_I_ne_zero_of_im_nonneg (by simp)
          have hc_prod : Continuous fun x : Fin n → ℝ ↦
              ∏ i : Fin n, (1 + cayleyUHP (x i : ℂ) +
                (η : ℂ) * (1 - cayleyUHP (x i : ℂ))) ^ ((-2 / p : ℝ) : ℂ) := by
            have hind : ∀ s : Finset (Fin n), Continuous fun x : Fin n → ℝ ↦
                ∏ i ∈ s, (1 + cayleyUHP (x i : ℂ) +
                  (η : ℂ) * (1 - cayleyUHP (x i : ℂ))) ^ ((-2 / p : ℝ) : ℂ) := by
              classical
              intro s
              induction s using Finset.induction_on with
              | empty => simp [continuous_const]
              | insert a s ha ih =>
                simp_rw [Finset.prod_insert ha]
                refine Continuous.mul (((continuous_const.add (hc_cay a)).add
                    (continuous_const.mul (continuous_const.sub (hc_cay a)))).cpow
                  continuous_const fun x ↦ one_add_reg_mem_slitPlane
                    ((norm_cayleyUHP_le_one_iff
                      (add_I_ne_zero_of_im_nonneg (Complex.ofReal_im (x a) ▸ le_rfl))).mpr
                      (Complex.ofReal_im (x a) ▸ le_rfl)) hη0 hη1) ih
            exact hind Finset.univ
          have hc_sl : Continuous fun x : Fin n → ℝ ↦ tubeSlice f (fun _ ↦ δ₀) x :=
            f.continuousOn.comp_continuous (continuous_tubePoint_left _) fun _ ↦
              mem_imagTubeDomain_tubePoint_iff.mpr (mem_firstOctant_iff.mpr fun _ ↦ hδ₀)
          exact hc_w.mul ((hc_prod.mul hc_sl).norm.rpow_const fun _ ↦ Or.inr hp.le)
        refine hint_rhs.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
        · have heq_fn : (fun x : Fin n → ℝ ↦ (cayleyWeightNN x : ℝ) •
              ‖Gη η (fun i ↦ PolydiscHardyCore.circleChar (realToTorus x i))‖ ^ p) =
              fun x ↦ (cayleyWeightNN x : ℝ) * ‖(∏ i : Fin n, (1 + cayleyUHP (x i : ℂ) +
                (η : ℂ) * (1 - cayleyUHP (x i : ℂ))) ^ ((-2 / p : ℝ) : ℂ)) *
                tubeSlice f (fun _ ↦ δ₀) x‖ ^ p := funext hreal_eq
          rw [heq_fn]
          exact hcont_rhs.aestronglyMeasurable
        · rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg (cayleyWeightNN x))
            (Real.rpow_nonneg (_root_.norm_nonneg _) p))]
          exact hpt_le x
      refine (integral_mono hint_lhs hint_rhs hpt_le).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (f.tubeSliceIntegral_le_norm_rpow (mem_firstOctant_iff.mpr fun _ ↦ hδ₀)) (by positivity)
    let Gδ : (Fin n → ℂ) → ℂ := fun w ↦
      (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) * fδ (tubeCayleyInv w)
    have hGδ_diff : DifferentiableOn ℂ Gδ (unitPolydisc n) := by
      refine (differentiableOn_finset_prod' Finset.univ fun i _ ↦ ?_).mul
        (hfδ_diff.comp (differentiableOn_tubeCayleyInv n) fun w hw i ↦
          (cayleyDisc_im_pos (mem_unitPolydisc_iff.mp hw i)).le)
      exact ((differentiable_const 1).add (differentiable_apply i)).differentiableOn.cpow_const
        fun w hw ↦ one_add_mem_slitPlane_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i)
    let ηSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hη_pos : ∀ k : ℕ, 0 < ηSeq k := fun k ↦ by dsimp [ηSeq]; positivity
    have hη_lt1 : ∀ k : ℕ, ηSeq k < 1 := fun k ↦ by
      dsimp [ηSeq]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hη_tend : Tendsto ηSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hGδ_liminf : ∀ θ : Fin n → AddCircle (1 : ℝ),
        ‖Gδ (polydiscRadialPoint r θ)‖ₑ ^ p ≤
          liminf (fun k : ℕ ↦ ‖Gη (ηSeq k) (polydiscRadialPoint r θ)‖ₑ ^ p) atTop := fun θ ↦ by
      let w := polydiscRadialPoint r θ
      have hw := mem_unitPolydisc_iff.mp (polydiscRadialPoint_mem_unitPolydisc hr θ)
      have htend : Tendsto (fun k : ℕ ↦ ‖Gη (ηSeq k) w‖ₑ ^ p) atTop (𝓝 (‖Gδ w‖ₑ ^ p)) := by
        have hprod_t : Tendsto (fun k : ℕ ↦ ∏ i : Fin n,
            (1 + w i + (ηSeq k : ℂ) * (1 - w i)) ^ ((-2 / p : ℝ) : ℂ)) atTop
            (𝓝 (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ))) := by
          refine tendsto_finset_prod' Finset.univ fun i _ ↦ ?_
          have h1 : Tendsto (fun k : ℕ ↦ 1 + w i + (ηSeq k : ℂ) * (1 - w i)) atTop
              (𝓝 (1 + w i)) := by
            have h0 : Tendsto (fun k : ℕ ↦ 1 + w i + (ηSeq k : ℂ) * (1 - w i)) atTop
                (𝓝 (1 + w i + (0 : ℂ) * (1 - w i))) :=
              tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp hη_tend).mul
                tendsto_const_nhds)
            simpa using h0
          have hcp : Tendsto (fun k : ℕ ↦
              (1 + w i + (ηSeq k : ℂ) * (1 - w i)) ^ ((-2 / p : ℝ) : ℂ)) atTop
              (𝓝 ((1 + w i) ^ ((-2 / p : ℝ) : ℂ))) :=
            (_root_.continuousAt_cpow_const
              (one_add_mem_slitPlane_of_norm_lt_one (hw i))).tendsto.comp h1
          exact hcp
        exact (ENNReal.continuous_rpow_const.tendsto _).comp
          (hprod_t.mul tendsto_const_nhds).eNorm
      rw [← htend.liminf_eq]
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (Real.rpow_nonneg (norm_nonneg f) p)), hrpow_eq hGδ_diff.continuousOn r hr]
    have hGη_diff : ∀ k : ℕ, DifferentiableOn ℂ (Gη (ηSeq k)) (unitPolydisc n) := fun k ↦ by
      refine (differentiableOn_finset_prod' Finset.univ fun i _ ↦ ?_).mul
        (hfδ_diff.comp (differentiableOn_tubeCayleyInv n) fun w hw i ↦
          (cayleyDisc_im_pos (mem_unitPolydisc_iff.mp hw i)).le)
      refine (((differentiable_const 1).add (differentiable_apply i)).add
        ((differentiable_const (ηSeq k : ℂ)).mul
          ((differentiable_const 1).sub (differentiable_apply i)))).differentiableOn.cpow_const
        fun w hw ↦ one_add_reg_mem_slitPlane (mem_unitPolydisc_iff.mp hw i).le
          (hη_pos k) (hη_lt1 k)
    have hmeas_Gη : ∀ k : ℕ, AEMeasurable
        (fun θ ↦ ‖Gη (ηSeq k) (polydiscRadialPoint r θ)‖ₑ ^ p)
        (polydiscTorusMeasure n) := fun k ↦
      (((hGη_diff k).continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
        (polydiscRadialPoint_mem_unitPolydisc hr)).measurable.eNorm.pow_const p).aemeasurable
    calc
      ∫⁻ θ, ‖Gδ (polydiscRadialPoint r θ)‖ₑ ^ p ∂polydiscTorusMeasure n
          ≤ ∫⁻ θ, liminf (fun k : ℕ ↦
              ‖Gη (ηSeq k) (polydiscRadialPoint r θ)‖ₑ ^ p) atTop
              ∂polydiscTorusMeasure n := lintegral_mono hGδ_liminf
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ θ, ‖Gη (ηSeq k) (polydiscRadialPoint r θ)‖ₑ ^ p
              ∂polydiscTorusMeasure n) atTop := lintegral_liminf_le' hmeas_Gη
      _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p) := by
            refine liminf_le_of_frequently_le' (Eventually.frequently <|
              Eventually.of_forall fun k ↦ ?_)
            rw [← hrpow_eq (hGη_diff k).continuousOn r hr]
            exact ENNReal.ofReal_le_ofReal (hη_bound (ηSeq k) (hη_pos k) (hη_lt1 k))
  let δSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δSeq k := fun k ↦ by dsimp [δSeq]; positivity
  have hδ_tend : Tendsto δSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hraw_liminf : ∀ θ : Fin n → AddCircle (1 : ℝ),
      ‖toPolydiscRaw f (polydiscRadialPoint r θ)‖ₑ ^ p ≤
        liminf (fun k : ℕ ↦ ‖(∏ i : Fin n, (1 + polydiscRadialPoint r θ i) ^
          ((-2 / p : ℝ) : ℂ)) * f (tubeCayleyInv (polydiscRadialPoint r θ) +
            fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I)‖ₑ ^ p) atTop := fun θ ↦ by
    let w := polydiscRadialPoint r θ
    have hw := polydiscRadialPoint_mem_unitPolydisc hr θ
    have hz : tubeCayleyInv w ∈ imagTubeDomain (firstOctant n) := tubeCayleyInv_mem_firstOctant hw
    have hlim_arg : Tendsto
        (fun k : ℕ ↦ tubeCayleyInv w + fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I)
        atTop (𝓝 (tubeCayleyInv w)) := by
      have h1 : Tendsto (fun k : ℕ ↦ fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I) atTop (𝓝 0) :=
        tendsto_pi_nhds.mpr fun _ ↦ by
          simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hδ_tend).mul_const Complex.I
      simpa using tendsto_const_nhds.add h1
    have hlim_f : Tendsto
        (fun k : ℕ ↦ f (tubeCayleyInv w + fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I))
        atTop (𝓝 (f (tubeCayleyInv w))) :=
      (f.continuousOn.continuousAt ((isOpen_imagTubeDomain (isOpen_firstOctant n)).mem_nhds
        hz)).tendsto.comp hlim_arg
    have htend : Tendsto (fun k : ℕ ↦ ‖(∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) *
        f (tubeCayleyInv w + fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I)‖ₑ ^ p)
        atTop (𝓝 (‖toPolydiscRaw f w‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_const_nhds.mul hlim_f).eNorm
    rw [← htend.liminf_eq]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (Real.rpow_nonneg (norm_nonneg f) p)), hrpow_eq (differentiableOn_toPolydiscRaw f).continuousOn
    r hr]
  have hdiff_seq : ∀ k : ℕ, DifferentiableOn ℂ (fun w ↦
      (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) *
        f (tubeCayleyInv w + fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I))
      (unitPolydisc n) := fun k ↦ by
    refine (differentiableOn_finset_prod' Finset.univ fun i _ ↦ ?_).mul
      (f.differentiableOn.comp ((differentiableOn_tubeCayleyInv n).add
        (differentiableOn_const _)) fun w hw ↦
          mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun i ↦ by
            let sh : Fin n → ℂ := fun _ ↦ (δSeq k : ℂ) * Complex.I
            have him : ((tubeCayleyInv w + sh) i).im = (cayleyDisc (w i)).im + δSeq k := by
              simp [sh]
            change 0 < ((tubeCayleyInv w + sh) i).im
            rw [him]
            exact add_pos (cayleyDisc_im_pos (mem_unitPolydisc_iff.mp hw i)) (hδ_pos k)))
    exact ((differentiable_const 1).add (differentiable_apply i)).differentiableOn.cpow_const
      fun w hw ↦ one_add_mem_slitPlane_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i)
  have hmeas_seq : ∀ k : ℕ, AEMeasurable (fun θ : Fin n → AddCircle (1 : ℝ) ↦
      ‖(∏ i : Fin n, (1 + polydiscRadialPoint r θ i) ^ ((-2 / p : ℝ) : ℂ)) *
        f (tubeCayleyInv (polydiscRadialPoint r θ) +
          fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I)‖ₑ ^ p) (polydiscTorusMeasure n) := fun k ↦
    (((hdiff_seq k).continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
      (polydiscRadialPoint_mem_unitPolydisc hr)).measurable.eNorm.pow_const p).aemeasurable
  calc
    ∫⁻ θ, ‖toPolydiscRaw f (polydiscRadialPoint r θ)‖ₑ ^ p ∂polydiscTorusMeasure n
        ≤ ∫⁻ θ, liminf (fun k : ℕ ↦ ‖(∏ i : Fin n,
            (1 + polydiscRadialPoint r θ i) ^ ((-2 / p : ℝ) : ℂ)) *
            f (tubeCayleyInv (polydiscRadialPoint r θ) +
              fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I)‖ₑ ^ p)
            atTop ∂polydiscTorusMeasure n :=
          lintegral_mono hraw_liminf
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ θ, ‖(∏ i : Fin n,
            (1 + polydiscRadialPoint r θ i) ^ ((-2 / p : ℝ) : ℂ)) *
            f (tubeCayleyInv (polydiscRadialPoint r θ) +
              fun _ : Fin n ↦ (δSeq k : ℂ) * Complex.I)‖ₑ ^ p
            ∂polydiscTorusMeasure n) atTop :=
          lintegral_liminf_le' hmeas_seq
    _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently <|
            Eventually.of_forall fun k ↦ ?_)
          rw [← hrpow_eq (hdiff_seq k).continuousOn r hr]
          exact ENNReal.ofReal_le_ofReal (hstep_δ (δSeq k) (hδ_pos k))

theorem toPolydiscRaw_norm_bound (f : TubeHardy p (firstOctant n)) :
    SatisfiesPolydiscHardyBound p n (toPolydiscRaw f) :=
  (satisfiesPolydiscHardyBound_iff p n _).mpr
    ⟨(4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p, fun _ hr ↦ polydiscRadialMean_toPolydiscRaw_le f hr⟩

/-- Cayley pullback `TubeHardy p (firstOctant n) →ₗ[ℂ] PolydiscHardy p n`. -/
noncomputable def toPolydisc : TubeHardy p (firstOctant n) →ₗ[ℂ] PolydiscHardy p n where
  toFun f := PolydiscHardy.mkOfDifferentiableOn (toPolydiscRaw f)
    (differentiableOn_toPolydiscRaw f) (toPolydiscRaw_norm_bound f)
  map_add' f g := PolydiscHardy.ext fun w hw ↦ by
    rw [PolydiscHardy.add_apply, PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hw,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hw,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hw]
    dsimp [toPolydiscRaw]; ring
  map_smul' c f := PolydiscHardy.ext fun w hw ↦ by
    rw [RingHom.id_apply, PolydiscHardy.smul_apply,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hw,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hw]
    dsimp [toPolydiscRaw]; ring

@[simp]
theorem toPolydisc_apply_of_mem (f : TubeHardy p (firstOctant n)) {w : Fin n → ℂ}
    (hw : w ∈ unitPolydisc n) :
    toPolydisc f w = (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) * f (tubeCayleyInv w) :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hw

theorem tubeCayley_reconstruct (f : TubeHardy p (firstOctant n)) {z : Fin n → ℂ}
    (hz : z ∈ imagTubeDomain (firstOctant n)) :
    f z = (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
      toPolydisc f (tubeCayley z) := by
  have hz' : ∀ i : Fin n, 0 < (z i).im := mem_firstOctant_iff.mp (mem_imagTubeDomain_iff.mp hz)
  have hw : tubeCayley z ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦
    (norm_cayleyUHP_lt_one_iff (add_I_ne_zero_of_im_nonneg (hz' i).le)).mpr (hz' i)
  rw [toPolydisc_apply_of_mem f hw]
  have hinv : tubeCayleyInv (tubeCayley z) = z := funext fun i ↦
    cayleyDisc_cayleyUHP (add_I_ne_zero_of_im_nonneg (hz' i).le)
  rw [hinv, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hprod1 : (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ) *
      (1 + cayleyUHP (z i)) ^ ((-2 / p : ℝ) : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hne : 1 + cayleyUHP (z i) ≠ 0 :=
      one_add_ne_zero_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i)
    rw [← Complex.cpow_add _ _ hne, ← Complex.ofReal_add, neg_div, add_neg_cancel,
      Complex.ofReal_zero, Complex.cpow_zero]
  simp only [tubeCayley_apply] at hprod1 ⊢
  rw [hprod1, one_mul]

theorem norm_toPolydisc_rpow_le (f : TubeHardy p (firstOctant n)) :
    ‖toPolydisc f‖ ^ p ≤ (4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p := by
  rw [PolydiscHardy.norm_rpow_eq_iSup]
  have : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
  have hcongr : polydiscRadialMean p (toPolydisc f) r =
      polydiscRadialMean p (toPolydiscRaw f) r := by
    simp only [polydiscRadialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only [toPolydiscRaw]
      rw [toPolydisc_apply_of_mem f (polydiscRadialPoint_mem_unitPolydisc hr θ)])
  rw [hcongr]
  exact polydiscRadialMean_toPolydiscRaw_le f hr

end ToPolydisc

end TubeHardy

/-! ### 2. Tube Stolz Cones, Boundary Values, Unrestricted NTBL, and $L^p$ Convergence -/

section TubeNTBLAndBoundaryLp

/-- Product Stolz nontangential cone in `imagTubeDomain (octantCone σ)` at `x : Fin n → ℝ` with
coordinatewise aperture `β : Fin n → ℝ`:
$\{z \in T_{\Gamma_\sigma} :
  |\mathrm{Re}\, z_i - x_i| < \beta_i (\sigma_i\,\mathrm{Im}\, z_i)\}$. -/
def tubeStolzCone {n : ℕ} (σ : Fin n → Bool) (β : Fin n → ℝ) (x : Fin n → ℝ) :
    Set (Fin n → ℂ) :=
  {z | z ∈ imagTubeDomain (octantCone σ) ∧
    ∀ i, ‖(z i).re - x i‖ < β i * (octantSign (σ i) * (z i).im)}

@[simp]
theorem mem_tubeStolzCone_iff {n : ℕ} {σ : Fin n → Bool} {β x : Fin n → ℝ}
    {z : Fin n → ℂ} :
    z ∈ tubeStolzCone σ β x ↔ z ∈ imagTubeDomain (octantCone σ) ∧
      ∀ i, ‖(z i).re - x i‖ < β i * (octantSign (σ i) * (z i).im) :=
  Iff.rfl

theorem tubePoint_mem_tubeStolzCone {n : ℕ} {σ : Fin n → Bool} {β : Fin n → ℝ}
    (hβ : ∀ i, 0 < β i) {x y : Fin n → ℝ} (hy : y ∈ octantCone σ) :
    tubePoint x y ∈ tubeStolzCone σ β x := by
  refine ⟨mem_imagTubeDomain_tubePoint_iff.mpr hy, fun i ↦ ?_⟩
  simp only [tubePoint_re, tubePoint_im, sub_self, norm_zero]
  exact mul_pos (hβ i) (hy i)

theorem octantReflect_mem_tubeStolzCone_iff {n : ℕ} {σ : Fin n → Bool} {β x : Fin n → ℝ}
    {z : Fin n → ℂ} :
    octantReflect σ z ∈ tubeStolzCone (fun _ ↦ true) β (fun i ↦ octantSign (σ i) * x i) ↔
      z ∈ tubeStolzCone σ β x := by
  rw [mem_tubeStolzCone_iff, mem_tubeStolzCone_iff, ← firstOctant_def,
    octantReflect_mem_imagTubeDomain_firstOctant_iff]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have hre : (octantReflect σ z i).re - octantSign (σ i) * x i =
      octantSign (σ i) * ((z i).re - x i) := by
    simp only [octantReflect_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have him : octantSign true * (octantReflect σ z i).im = octantSign (σ i) * (z i).im := by
    simp only [octantSign_true, one_mul, octantReflect_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  rw [hre, him, norm_mul, Real.norm_eq_abs (octantSign (σ i)), abs_octantSign, one_mul]

/-- Uniform Cayley–Stolz cone transfer in one complex variable. -/
theorem cayleyUHP_stolz_bound {x β : ℝ} (hβ : 0 ≤ β) {z : ℂ} (hz_im : 0 < z.im) (hz1 : z.im ≤ 1)
    (hcone : ‖z.re - x‖ ≤ β * z.im) :
    ‖cayleyUHP z‖ < 1 ∧
      ‖cayleyUHP z - PolydiscHardyCore.circleChar
          ((Real.arctan x / Real.pi : ℝ) : AddCircle (1 : ℝ))‖ <
        ((β + 1) * (β + 2) + 1) * (1 - ‖cayleyUHP z‖) := by
  have hzI : Complex.I + z ≠ 0 := add_I_ne_zero_of_im_nonneg hz_im.le
  have hxI : Complex.I + (x : ℂ) ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hw_lt : ‖cayleyUHP z‖ < 1 := (norm_cayleyUHP_lt_one_iff hzI).mpr hz_im
  refine ⟨hw_lt, ?_⟩
  rw [← cayleyUHP_ofReal_eq_circleChar x]
  have hsq_diff : ‖Complex.I + z‖ ^ 2 = ‖Complex.I - z‖ ^ 2 + 4 * z.im := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, sub_re, sub_im, Complex.I_re, Complex.I_im, zero_add, zero_sub]
    ring
  have hIz_pos : 0 < ‖Complex.I + z‖ := norm_pos_iff.mpr hzI
  have hIx_pos : 0 < ‖Complex.I + (x : ℂ)‖ := norm_pos_iff.mpr hxI
  have h1w_sq : 1 - ‖cayleyUHP z‖ ^ 2 = 4 * z.im / ‖Complex.I + z‖ ^ 2 := by
    rw [cayleyUHP_def, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hIz_pos.ne')]
    rw [hsq_diff]; ring
  have h1w_ge : 2 * z.im / ‖Complex.I + z‖ ^ 2 ≤ 1 - ‖cayleyUHP z‖ := by
    have hprod : (1 + ‖cayleyUHP z‖) * (1 - ‖cayleyUHP z‖) = 4 * z.im / ‖Complex.I + z‖ ^ 2 := by
      linarith [h1w_sq]
    have h1w_pos : 0 < 1 - ‖cayleyUHP z‖ := sub_pos.mpr hw_lt
    have hle2 : 1 + ‖cayleyUHP z‖ ≤ 2 := by linarith
    have hstep : 4 * z.im / ‖Complex.I + z‖ ^ 2 ≤ 2 * (1 - ‖cayleyUHP z‖) := by
      nlinarith
    have h42 : 4 * z.im / ‖Complex.I + z‖ ^ 2 = 2 * (2 * z.im / ‖Complex.I + z‖ ^ 2) := by ring
    linarith [h42, hstep]
  have hdiff_eq : cayleyUHP z - cayleyUHP (x : ℂ) =
      2 * Complex.I * ((x : ℂ) - z) / ((Complex.I + z) * (Complex.I + (x : ℂ))) := by
    rw [cayleyUHP_def, cayleyUHP_def]
    field_simp [hzI, hxI]; ring
  have hzx_le : ‖z - (x : ℂ)‖ ≤ (β + 1) * z.im := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - (x : ℂ))
    simp only [sub_re, sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      abs_of_pos hz_im] at h1
    rw [Real.norm_eq_abs] at hcone
    linarith
  have hIx_ge : 1 ≤ ‖Complex.I + (x : ℂ)‖ := by
    simpa using Complex.im_le_norm (Complex.I + (x : ℂ))
  have hIz_le : ‖Complex.I + z‖ ≤ (β + 2) * ‖Complex.I + (x : ℂ)‖ := by
    have htri : ‖Complex.I + z‖ ≤ ‖Complex.I + (x : ℂ)‖ + ‖z - (x : ℂ)‖ := by
      have heq : Complex.I + z = (Complex.I + (x : ℂ)) + (z - (x : ℂ)) := by ring
      rw [heq]; exact _root_.norm_add_le _ _
    have h1 : (β + 1) * z.im ≤ (β + 1) * ‖Complex.I + (x : ℂ)‖ :=
      mul_le_mul_of_nonneg_left (hz1.trans hIx_ge) (by linarith)
    linarith
  have hnorm_diff : ‖cayleyUHP z - cayleyUHP (x : ℂ)‖ =
      2 * ‖z - (x : ℂ)‖ / (‖Complex.I + z‖ * ‖Complex.I + (x : ℂ)‖) := by
    rw [hdiff_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_sub_rev (x : ℂ) z, norm_mul]
  have hrat : ‖cayleyUHP z - cayleyUHP (x : ℂ)‖ ≤
      (β + 1) * (β + 2) * (2 * z.im / ‖Complex.I + z‖ ^ 2) := by
    rw [hnorm_diff, mul_div_assoc',
      div_le_div_iff₀ (mul_pos hIz_pos hIx_pos) (sq_pos_of_pos hIz_pos)]
    have hstep1 : 2 * ‖z - (x : ℂ)‖ ≤ 2 * ((β + 1) * z.im) := by linarith
    have hstep2 : 2 * ‖z - (x : ℂ)‖ * ‖Complex.I + z‖ ^ 2 ≤
        2 * ((β + 1) * z.im) * (‖Complex.I + z‖ * ((β + 2) * ‖Complex.I + (x : ℂ)‖)) := by
      rw [sq]
      refine mul_le_mul hstep1 (mul_le_mul_of_nonneg_left hIz_le hIz_pos.le)
        (mul_nonneg hIz_pos.le hIz_pos.le) (by positivity)
    linarith
  have h1w_pos : 0 < 1 - ‖cayleyUHP z‖ := sub_pos.mpr hw_lt
  have hle_prod : (β + 1) * (β + 2) * (2 * z.im / ‖Complex.I + z‖ ^ 2) ≤
      (β + 1) * (β + 2) * (1 - ‖cayleyUHP z‖) :=
    mul_le_mul_of_nonneg_left h1w_ge (by positivity)
  linarith [hrat.trans hle_prod]

theorem tubeCayley_mem_productStolzCone_of_firstOctant {n : ℕ} {β x : Fin n → ℝ}
    (hβ : ∀ i, 0 ≤ β i) {z : Fin n → ℂ} (hz : z ∈ tubeStolzCone (fun _ ↦ true) β x)
    (hz1 : ∀ i, (z i).im ≤ 1) :
    tubeCayley z ∈ PolydiscHardy.productStolzCone (fun i ↦ (β i + 1) * (β i + 2) + 1)
      (realToTorus x) := by
  have hz_im : ∀ i : Fin n, 0 < (z i).im := fun i ↦ by
    simpa [octantSign_true] using mem_octantCone_iff.mp (mem_imagTubeDomain_iff.mp hz.1) i
  have hcone : ∀ i : Fin n, ‖(z i).re - x i‖ ≤ β i * (z i).im := fun i ↦ by
    simpa using (hz.2 i).le
  refine ⟨mem_unitPolydisc_iff.mpr fun i ↦
    (cayleyUHP_stolz_bound (hβ i) (hz_im i) (hz1 i) (hcone i)).1, fun i ↦ ?_⟩
  exact (cayleyUHP_stolz_bound (hβ i) (hz_im i) (hz1 i) (hcone i)).2

theorem tubeCayley_tubePoint_mem_productStolzCone {n : ℕ} {x y : Fin n → ℝ}
    (hy : y ∈ firstOctant n) (hy1 : ∀ i, y i ≤ 1) :
    tubeCayley (tubePoint x y) ∈ PolydiscHardy.productStolzCone (fun _ ↦ 3) (realToTorus x) := by
  have hy' : ∀ i : Fin n, 0 < y i := mem_firstOctant_iff.mp hy
  have h := fun i : Fin n ↦ cayleyUHP_stolz_bound (x := x i) (β := 0) le_rfl
    (z := tubePoint x y i) (by simpa using hy' i) (by simpa using hy1 i) (by simp)
  refine ⟨mem_unitPolydisc_iff.mpr fun i ↦ (h i).1, fun i ↦ ?_⟩
  have h2 := (h i).2
  norm_num at h2
  exact h2

namespace TubeHardy

section BoundaryLimit

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

/-- Canonical complex-linear equivalence identifying `TubeHardy p (firstOctant n)` with
`TubeHardy p (octantCone (fun _ : Fin n ↦ true))`. -/
noncomputable def firstOctantEquiv :
    TubeHardy p (firstOctant n) ≃ₗ[ℂ] TubeHardy p (octantCone (fun _ : Fin n ↦ true)) where
  toFun f := ⟨f.toFun, firstOctant_def n ▸ f.isTubeHardy', firstOctant_def n ▸ f.eq_zero_of_notMem'⟩
  invFun f := ⟨f.toFun, (firstOctant_def n).symm ▸ f.isTubeHardy',
      (firstOctant_def n).symm ▸ f.eq_zero_of_notMem'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem firstOctantEquiv_apply (f : TubeHardy p (firstOctant n)) (z : Fin n → ℂ) :
    firstOctantEquiv f z = f z :=
  rfl

@[simp]
theorem firstOctantEquiv_symm_apply (g : TubeHardy p (octantCone (fun _ : Fin n ↦ true)))
    (z : Fin n → ℂ) :
    firstOctantEquiv.symm g z = g z :=
  rfl

@[simp]
theorem norm_firstOctantEquiv (f : TubeHardy p (firstOctant n)) :
    ‖firstOctantEquiv f‖ = ‖f‖ :=
  rfl

/-- Canonical sequential boundary limit of `f : TubeHardy p (octantCone σ)` on `Fin n → ℝ`
along `x + i * σ / (k + 2)`. -/
noncomputable def tubeBoundaryValue (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    (x : Fin n → ℝ) : ℂ := by
  classical
  exact if h : ∃ L : ℂ, Tendsto (fun k : ℕ ↦
        f (tubePoint x (fun i ↦ octantSign (σ i) / ((k : ℝ) + 2)))) atTop (𝓝 L)
      then Classical.choose h else 0

theorem tubeBoundaryValue_octantEquiv (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    (x : Fin n → ℝ) :
    tubeBoundaryValue σ f x =
      tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f))
        (octantRealReflectEquiv σ x) := by
  have hseq : (fun k : ℕ ↦ f (tubePoint x (fun i ↦ octantSign (σ i) / ((k : ℝ) + 2)))) =
      fun k : ℕ ↦ (firstOctantEquiv (octantEquiv σ f))
        (tubePoint (octantRealReflectEquiv σ x) (fun _ ↦ octantSign true / ((k : ℝ) + 2))) := by
    ext k
    have hmem : tubePoint (octantRealReflectEquiv σ x)
        (fun _ : Fin n ↦ octantSign true / ((k : ℝ) + 2)) ∈ imagTubeDomain (firstOctant n) :=
      mem_imagTubeDomain_tubePoint_iff.mpr
        (mem_firstOctant_iff.mpr fun _ ↦ by simp only [octantSign_true]; positivity)
    rw [firstOctantEquiv_apply, octantEquiv_apply_of_mem σ f hmem]
    congr 1; ext i
    simp only [octantReflect_apply, tubePoint_apply, octantRealReflectEquiv_apply, octantSign_true]
    have hsq : ((octantSign (σ i) : ℂ) * (octantSign (σ i) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, octantSign_sq, Complex.ofReal_one]
    calc
      (x i : ℂ) + ((octantSign (σ i) / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I
          = ((octantSign (σ i) : ℂ) * (octantSign (σ i) : ℂ)) * (x i : ℂ) +
            (octantSign (σ i) : ℂ) * (((1 / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) := by
              rw [hsq, one_mul]; push_cast; ring
      _ = (octantSign (σ i) : ℂ) * (((octantSign (σ i) * x i : ℝ) : ℂ) +
            ((1 / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
  classical
  simp only [tubeBoundaryValue, hseq]

private lemma integrable_productStolzMaximal_rpow_torus {f : PolydiscHardy p n} (β : Fin n → ℝ)
    (hβ : ∀ i, 0 ≤ β i) :
    Integrable (fun θ : Fin n → AddCircle (1 : ℝ) ↦
      ((PolydiscHardy.productStolzMaximalE β f θ).toReal) ^ p) (polydiscTorusMeasure n) ∧
    ∀ᵐ θ : Fin n → AddCircle (1 : ℝ) ∂polydiscTorusMeasure n,
      PolydiscHardy.productStolzMaximalE β f θ < ⊤ := by
  have hp : 0 < p := Fact.out
  set M := PolydiscHardy.productStolzMaximalE β f
  have hM_meas : Measurable M := PolydiscHardy.measurable_productStolzMaximalE β f
  have hlint := PolydiscHardy.lintegral_productStolzMaximalE_rpow_le f hβ
  have hlt_top : ∫⁻ θ, M θ ^ p ∂polydiscTorusMeasure n < ⊤ :=
    hlint.trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)
  have hae_fin_pow : ∀ᵐ θ ∂polydiscTorusMeasure n, M θ ^ p < ⊤ :=
    ae_lt_top (hM_meas.pow_const p) hlt_top.ne
  have hae_fin : ∀ᵐ θ ∂polydiscTorusMeasure n, M θ < ⊤ := by
    filter_upwards [hae_fin_pow] with θ hθ
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos hp] at hθ
    exact lt_irrefl ⊤ hθ
  refine ⟨⟨((ENNReal.measurable_toReal.comp hM_meas).pow_const p).aestronglyMeasurable,
    ?_⟩, hae_fin⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun θ ↦ ‖(M θ).toReal ^ p‖ₑ) =ᵐ[polydiscTorusMeasure n] fun θ ↦ M θ ^ p := by
    filter_upwards [hae_fin] with θ hθ
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg p),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hθ.ne]
  rwa [lintegral_congr_ae hcongr]

theorem tubeBoundaryValue_firstOctant_ae_eq (f : TubeHardy p (firstOctant n)) :
    ∀ᵐ x : Fin n → ℝ,
      tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x =
        (∏ i : Fin n, (1 + cayleyUHP (x i : ℂ)) ^ ((2 / p : ℝ) : ℂ)) *
          PolydiscHardy.boundaryValue (toPolydisc f) (realToTorus x) := by
  have hp : 0 < p := Fact.out
  filter_upwards [ae_polydiscTorusMeasure_imp_ae_real
    (PolydiscHardy.ae_exists_nontangential_limit (toPolydisc f))] with x hnt
  let L := (∏ i : Fin n, (1 + cayleyUHP (x i : ℂ)) ^ ((2 / p : ℝ) : ℂ)) *
    PolydiscHardy.boundaryValue (toPolydisc f) (realToTorus x)
  have hseq_lim : Tendsto (fun k : ℕ ↦
      (firstOctantEquiv f) (tubePoint x (fun _ ↦ octantSign true / ((k : ℝ) + 2))))
      atTop (𝓝 L) := by
    have hcongr : (fun k : ℕ ↦
        (firstOctantEquiv f) (tubePoint x (fun _ ↦ octantSign true / ((k : ℝ) + 2)))) =
        fun k : ℕ ↦ (∏ i : Fin n,
          (1 + cayleyUHP (tubePoint x (fun _ ↦ 1 / ((k : ℝ) + 2)) i)) ^ ((2 / p : ℝ) : ℂ)) *
          toPolydisc f (tubeCayley (tubePoint x (fun _ ↦ 1 / ((k : ℝ) + 2)))) := by
      ext k
      have hmem : tubePoint x (fun _ : Fin n ↦ 1 / ((k : ℝ) + 2)) ∈
          imagTubeDomain (firstOctant n) :=
        mem_imagTubeDomain_tubePoint_iff.mpr (mem_firstOctant_iff.mpr fun _ ↦ by positivity)
      simp only [firstOctantEquiv_apply, octantSign_true]
      exact tubeCayley_reconstruct f hmem
    rw [hcongr]
    have ht_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hpt_tend : Tendsto (fun k : ℕ ↦ tubePoint x (fun _ : Fin n ↦ 1 / ((k : ℝ) + 2)))
        atTop (𝓝 (fun i ↦ (x i : ℂ))) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hc : (fun k : ℕ ↦ (x i : ℂ) + ((1 / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) =
          fun k : ℕ ↦ tubePoint x (fun _ : Fin n ↦ 1 / ((k : ℝ) + 2)) i := rfl
      rw [← hc]
      simpa using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0 |>.comp ht_zero).mul_const Complex.I)
    have hprod_lim : Tendsto (fun k : ℕ ↦ ∏ i : Fin n,
        (1 + cayleyUHP (tubePoint x (fun _ ↦ 1 / ((k : ℝ) + 2)) i)) ^ ((2 / p : ℝ) : ℂ))
        atTop (𝓝 (∏ i : Fin n, (1 + cayleyUHP (x i : ℂ)) ^ ((2 / p : ℝ) : ℂ))) := by
      refine tendsto_finset_prod' Finset.univ fun i _ ↦ ?_
      have hc_pow : ContinuousAt (fun z : ℂ ↦ (1 + cayleyUHP z) ^ ((2 / p : ℝ) : ℂ))
          (x i : ℂ) := by
        refine (_root_.continuousAt_cpow_const
          (one_add_cayleyUHP_ofReal_mem_slitPlane (x i))).comp
          (f := fun w : ℂ ↦ 1 + cayleyUHP w) ?_
        refine continuousAt_const.add (differentiableOn_cayleyUHP.continuousOn.continuousAt
          ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
            (add_I_ne_zero_of_im_nonneg (by simp))))
      exact hc_pow.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hpt_tend)
    have hG_lim : Tendsto (fun k : ℕ ↦
        toPolydisc f (tubeCayley (tubePoint x (fun _ ↦ 1 / ((k : ℝ) + 2)))))
        atTop (𝓝 (PolydiscHardy.boundaryValue (toPolydisc f) (realToTorus x))) := by
      refine (hnt (fun _ ↦ 3) (fun _ ↦ by positivity)).comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · refine tendsto_pi_nhds.mpr fun i ↦ ?_
        have hc : ContinuousAt cayleyUHP (x i : ℂ) :=
          differentiableOn_cayleyUHP.continuousOn.continuousAt
            ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
              (add_I_ne_zero_of_im_nonneg (by simp)))
        rw [circleChar_realToTorus]
        exact hc.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hpt_tend)
      · refine tubeCayley_tubePoint_mem_productStolzCone (mem_firstOctant_iff.mpr fun _ ↦
          by positivity) fun _ ↦ ?_
        have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        exact this
    exact hprod_lim.mul hG_lim
  classical
  have hex : ∃ L' : ℂ, Tendsto (fun k : ℕ ↦
      (firstOctantEquiv f) (tubePoint x (fun _ ↦ octantSign true / ((k : ℝ) + 2))))
      atTop (𝓝 L') :=
    ⟨L, hseq_lim⟩
  change (if h : ∃ L' : ℂ, Tendsto (fun k : ℕ ↦
      (firstOctantEquiv f) (tubePoint x (fun _ ↦ octantSign true / ((k : ℝ) + 2))))
      atTop (𝓝 L')
    then Classical.choose h else 0) = L
  rw [dite_eq_left hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) hseq_lim

/-- **Unrestricted product nontangential boundary limit** for `TubeHardy p (firstOctant n)`:
for a.e. `x : Fin n → ℝ`, `f z → tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x` as
`z → x` simultaneously within `tubeStolzCone (fun _ ↦ true) β x` for every aperture tuple
`β : Fin n → ℝ` with `∀ i, 0 < β i`. -/
theorem ae_tendsto_tubeNTBL_firstOctant (f : TubeHardy p (firstOctant n)) :
    ∀ᵐ x : Fin n → ℝ, ∀ β : Fin n → ℝ, (∀ i, 0 < β i) →
      Tendsto f (𝓝[tubeStolzCone (fun _ ↦ true) β x] (fun i ↦ (x i : ℂ)))
        (𝓝 (tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x)) := by
  filter_upwards [ae_polydiscTorusMeasure_imp_ae_real
    (PolydiscHardy.ae_exists_nontangential_limit (toPolydisc f)),
    tubeBoundaryValue_firstOctant_ae_eq f] with x hnt hbv β hβ
  rw [hbv]
  have hcongr : f =ᶠ[𝓝[tubeStolzCone (fun _ ↦ true) β x] (fun i ↦ (x i : ℂ))]
      fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
        toPolydisc f (tubeCayley z) := by
    refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    exact tubeCayley_reconstruct f (by simpa [firstOctant_def] using hz.1)
  refine (Tendsto.congr' hcongr.symm ?_)
  have hprod_lim : Tendsto (fun z : Fin n → ℂ ↦ ∏ i : Fin n,
      (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ))
      (𝓝[tubeStolzCone (fun _ ↦ true) β x] (fun i ↦ (x i : ℂ)))
      (𝓝 (∏ i : Fin n, (1 + cayleyUHP (x i : ℂ)) ^ ((2 / p : ℝ) : ℂ))) := by
    refine tendsto_finset_prod' Finset.univ fun i _ ↦ ?_
    have hc_pow : ContinuousAt (fun w : ℂ ↦ (1 + cayleyUHP w) ^ ((2 / p : ℝ) : ℂ))
        (x i : ℂ) := by
      refine (_root_.continuousAt_cpow_const
        (one_add_cayleyUHP_ofReal_mem_slitPlane (x i))).comp
        (f := fun w : ℂ ↦ 1 + cayleyUHP w) ?_
      refine continuousAt_const.add (differentiableOn_cayleyUHP.continuousOn.continuousAt
        ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
          (add_I_ne_zero_of_im_nonneg (by simp))))
    exact hc_pow.tendsto.comp (((continuous_apply i).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds)
  have hG_lim : Tendsto (fun z ↦ toPolydisc f (tubeCayley z))
      (𝓝[tubeStolzCone (fun _ ↦ true) β x] (fun i ↦ (x i : ℂ)))
      (𝓝 (PolydiscHardy.boundaryValue (toPolydisc f) (realToTorus x))) := by
    refine (hnt (fun i ↦ (β i + 1) * (β i + 2) + 1)
      (fun i ↦ by nlinarith [hβ i])).comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hc : ContinuousAt cayleyUHP (x i : ℂ) :=
        differentiableOn_cayleyUHP.continuousOn.continuousAt
          ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
            (add_I_ne_zero_of_im_nonneg (by simp)))
      rw [circleChar_realToTorus]
      exact hc.tendsto.comp (((continuous_apply i).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)
    · have hball : {z : Fin n → ℂ | ∀ i, (z i).im < 1} ∈ 𝓝 (fun i : Fin n ↦ (x i : ℂ)) := by
        have hopen : IsOpen {z : Fin n → ℂ | ∀ i, (z i).im < 1} := by
          have heq : {z : Fin n → ℂ | ∀ i, (z i).im < 1} =
              ⋂ i : Fin n, {z : Fin n → ℂ | (z i).im < 1} := by ext z; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun i ↦
            isOpen_lt (Complex.continuous_im.comp (continuous_apply i)) continuous_const
        exact hopen.mem_nhds fun i ↦ by simp
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with z hz hz1
      exact tubeCayley_mem_productStolzCone_of_firstOctant (fun i ↦ (hβ i).le) hz
        fun i ↦ (hz1 i).le
  exact hprod_lim.mul hG_lim

/-- **Unrestricted product nontangential boundary limit** for `TubeHardy p (octantCone σ)`. -/
theorem ae_tendsto_tubeNTBL (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    ∀ᵐ x : Fin n → ℝ, ∀ β : Fin n → ℝ, (∀ i, 0 < β i) →
      Tendsto f (𝓝[tubeStolzCone σ β x] (fun i ↦ (x i : ℂ))) (𝓝 (tubeBoundaryValue σ f x)) := by
  have hae := ((measurePreserving_octantRealReflect σ).quasiMeasurePreserving.ae
    (ae_tendsto_tubeNTBL_firstOctant (octantEquiv σ f)))
  filter_upwards [hae] with x hx β hβ
  rw [tubeBoundaryValue_octantEquiv σ f x]
  have hnt := hx β hβ
  have hcongr : f =ᶠ[𝓝[tubeStolzCone σ β x] (fun i ↦ (x i : ℂ))]
      fun z ↦ (octantEquiv σ f) (octantReflect σ z) :=
    eventually_nhdsWithin_of_forall fun z hz ↦ by
      change f z = (octantEquiv σ f) (octantReflect σ z)
      rw [octantEquiv_apply_of_mem σ f
          ((octantReflect_mem_imagTubeDomain_firstOctant_iff σ z).mpr hz.1),
        octantReflect_involutive]
  refine Tendsto.congr' hcongr.symm ?_
  refine hnt.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hc : octantReflect σ (fun i ↦ (x i : ℂ)) =
        fun i ↦ (octantRealReflectEquiv σ x i : ℂ) := by
      ext i; simp [octantReflect_apply, octantRealReflectEquiv_apply]
    have hcont := (differentiable_octantReflect σ).continuous.continuousAt (x := fun i ↦ (x i : ℂ))
    have hlim : Tendsto (octantReflect σ) (𝓝[tubeStolzCone σ β x] (fun i ↦ (x i : ℂ)))
        (𝓝 (octantReflect σ (fun i ↦ (x i : ℂ)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hc] at hlim
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hmem := octantReflect_mem_tubeStolzCone_iff.mpr hz
    simpa [octantRealReflectEquiv_apply] using hmem

theorem aestronglyMeasurable_tubeBoundaryValue (σ : Fin n → Bool)
    (f : TubeHardy p (octantCone σ)) :
    AEStronglyMeasurable (tubeBoundaryValue σ f) volume := by
  let ySeq : ℕ → Fin n → ℝ := fun k i ↦ octantSign (σ i) / ((k : ℝ) + 2)
  have hy_mem : ∀ k : ℕ, ySeq k ∈ octantCone σ := fun k i ↦ by
    dsimp [ySeq]
    rw [← mul_div_assoc, ← sq, octantSign_sq]
    positivity
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun k x ↦ f (tubePoint x (ySeq k))) (fun k ↦ ?_) ?_
  · exact (f.continuousOn.comp_continuous (continuous_tubePoint_left (ySeq k)) fun _ ↦
      mem_imagTubeDomain_tubePoint_iff.mpr (hy_mem k)).aestronglyMeasurable
  · filter_upwards [ae_tendsto_tubeNTBL σ f] with x hx
    have hnt := hx (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    refine hnt.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩)
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have ht : Tendsto (fun k : ℕ ↦ octantSign (σ i) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [tubePoint_apply, ySeq] using
        tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
    · exact tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) (hy_mem k)

private lemma integrable_norm_tubeBoundaryValue_rpow_firstOctant
    (f : TubeHardy p (firstOctant n)) :
    Integrable (fun x : Fin n → ℝ ↦
      ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p) ∧
    ∫ x : Fin n → ℝ, ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p =
      (4 * Real.pi) ^ n * ∫ θ, ‖PolydiscHardy.boundaryValue (toPolydisc f) θ‖ ^ p
        ∂polydiscTorusMeasure n := by
  have hp : 0 < p := Fact.out
  let G := toPolydisc f
  let bvG := PolydiscHardy.boundaryValue G
  have hcongr : (fun x : Fin n → ℝ ↦
      ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p) =ᵐ[volume]
      fun x ↦ (4 * Real.pi) ^ n * ((cayleyWeightNN x : ℝ) * ‖bvG (realToTorus x)‖ ^ p) := by
    filter_upwards [tubeBoundaryValue_firstOctant_ae_eq f] with x hx
    rw [hx, norm_mul, norm_prod, Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)
      (_root_.norm_nonneg _), ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ _root_.norm_nonneg _)]
    have hprod_eq : (∏ i : Fin n, ‖(1 + cayleyUHP (x i : ℂ)) ^ ((2 / p : ℝ) : ℂ)‖ ^ p) =
        (4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ) := by
      rw [cayleyWeightNN_apply,
        show (4 * Real.pi) ^ n = ∏ _ : Fin n, (4 * Real.pi) by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Complex.norm_cpow_real]
      have hnorm_pos : 0 < ‖1 + cayleyUHP (x i : ℂ)‖ :=
        norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_add_cayleyUHP_ofReal_mem_slitPlane (x i)))
      rw [← Real.rpow_mul hnorm_pos.le, show (2 / p) * p = (2 : ℝ) by field_simp [hp.ne'],
        Real.rpow_two, one_add_cayleyUHP_ofReal_norm_sq (x i)]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1x : 1 + x i ^ 2 ≠ 0 := by positivity
      field_simp [hpi, h1x]
    rw [hprod_eq, mul_assoc]
  have hint_torus : Integrable (fun θ : Fin n → AddCircle (1 : ℝ) ↦ ‖bvG θ‖ ^ p)
      (polydiscTorusMeasure n) := PolydiscHardy.integrable_norm_boundaryValue_rpow G
  have hint_real : Integrable (fun x : Fin n → ℝ ↦
      (4 * Real.pi) ^ n * ((cayleyWeightNN x : ℝ) * ‖bvG (realToTorus x)‖ ^ p)) :=
    (integrable_polydiscTorusMeasure_iff.mp hint_torus).const_mul ((4 * Real.pi) ^ n)
  have hint_bv : Integrable (fun x : Fin n → ℝ ↦
      ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p) :=
    hint_real.congr hcongr.symm
  refine ⟨hint_bv, ?_⟩
  rw [integral_congr_ae hcongr, integral_const_mul, integral_polydiscTorusMeasure_eq]
  rfl

theorem integral_norm_tubeBoundaryValue_rpow_eq_toPolydisc (f : TubeHardy p (firstOctant n)) :
    ∫ x : Fin n → ℝ, ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p =
      (4 * Real.pi) ^ n * ‖toPolydisc f‖ ^ p := by
  rw [(integrable_norm_tubeBoundaryValue_rpow_firstOctant f).2,
    PolydiscHardy.integral_norm_boundaryValue_rpow]

theorem integrable_norm_tubeBoundaryValue_rpow (σ : Fin n → Bool)
    (f : TubeHardy p (octantCone σ)) :
    Integrable (fun x : Fin n → ℝ ↦ ‖tubeBoundaryValue σ f x‖ ^ p) := by
  have heq : (fun x : Fin n → ℝ ↦ ‖tubeBoundaryValue σ f x‖ ^ p) =
      (fun x : Fin n → ℝ ↦
        ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f)) x‖ ^ p) ∘
        octantRealReflectEquiv σ := by
    ext x; dsimp only [Function.comp_def]
    rw [tubeBoundaryValue_octantEquiv σ f x]
  rw [heq]
  exact ((measurePreserving_octantRealReflect σ).integrable_comp_emb
    (octantRealReflectEquiv σ).measurableEmbedding).mpr
    (integrable_norm_tubeBoundaryValue_rpow_firstOctant (octantEquiv σ f)).1

theorem integral_norm_tubeBoundaryValue_rpow_le (σ : Fin n → Bool)
    (f : TubeHardy p (octantCone σ)) :
    ∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p ≤ ‖f‖ ^ p := by
  have heq : (fun x : Fin n → ℝ ↦ ‖tubeBoundaryValue σ f x‖ ^ p) =
      fun x ↦ ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f))
        (octantRealReflectEquiv σ x)‖ ^ p := by
    ext x; rw [tubeBoundaryValue_octantEquiv σ f x]
  have hint_eq : ∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p =
      ∫ x : Fin n → ℝ,
        ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f)) x‖ ^ p := by
    rw [heq]
    exact (measurePreserving_octantRealReflect σ).integral_comp'
      (fun x ↦ ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f)) x‖ ^ p)
  rw [hint_eq, integral_norm_tubeBoundaryValue_rpow_eq_toPolydisc (octantEquiv σ f)]
  have h1 := norm_toPolydisc_rpow_le (octantEquiv σ f)
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  calc
    (4 * Real.pi) ^ n * ‖toPolydisc (octantEquiv σ f)‖ ^ p
        ≤ (4 * Real.pi) ^ n * ((4 * Real.pi) ^ (-(n : ℝ)) * ‖octantEquiv σ f‖ ^ p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖octantEquiv σ f‖ ^ p := by
          rw [← mul_assoc, ← Real.rpow_natCast (4 * Real.pi) n,
            ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ = ‖f‖ ^ p := by rw [norm_octantEquiv]

private lemma tendsto_tubeSlice_sub_tubeBoundaryValue_firstOctant
    (f : TubeHardy p (firstOctant n)) :
    Tendsto (fun y : Fin n → ℝ ↦
        ∫ x : Fin n → ℝ,
          ‖tubeSlice f y x - tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p)
      (𝓝[firstOctant n] 0) (𝓝 0) := by
  have hp : 0 < p := Fact.out
  let G := toPolydisc f
  obtain ⟨hM_int, hae_fin⟩ := integrable_productStolzMaximal_rpow_torus (f := G) (fun _ ↦ 3)
    (fun _ ↦ by norm_num)
  let bound : (Fin n → ℝ) → ℝ := fun x ↦
    (2 : ℝ) ^ p * ((4 * Real.pi) ^ n * ((cayleyWeightNN x : ℝ) *
      ((PolydiscHardy.productStolzMaximalE (fun _ ↦ 3) G (realToTorus x)).toReal) ^ p))
  have hbound_int : Integrable bound volume :=
    ((integrable_polydiscTorusMeasure_iff.mp hM_int).const_mul ((4 * Real.pi) ^ n)).const_mul
      ((2 : ℝ) ^ p)
  have hae_x_fin : ∀ᵐ x : Fin n → ℝ,
      PolydiscHardy.productStolzMaximalE (fun _ ↦ 3) G (realToTorus x) < ⊤ :=
    ae_polydiscTorusMeasure_imp_ae_real hae_fin
  have hbox : {y : Fin n → ℝ | ∀ i, y i ≤ 1} ∈ 𝓝 (0 : Fin n → ℝ) := by
    have hopen : IsOpen {y : Fin n → ℝ | ∀ i, y i < 1} := by
      have heq : {y : Fin n → ℝ | ∀ i, y i < 1} = ⋂ i : Fin n, {y : Fin n → ℝ | y i < 1} := by
        ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds fun _ ↦ by norm_num) fun y hy i ↦ (hy i).le
  rw [show (0 : ℝ) = ∫ _x : Fin n → ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[firstOctant n] 0)
    bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hc : Continuous fun x : Fin n → ℝ ↦ tubeSlice f y x :=
      f.continuousOn.comp_continuous (continuous_tubePoint_left y) fun _ ↦
        mem_imagTubeDomain_tubePoint_iff.mpr hy
    exact (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.sub
        (aestronglyMeasurable_tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f))).norm
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbox] with y hy hy1
    filter_upwards [hae_x_fin, ae_tendsto_tubeNTBL_firstOctant f] with x hx_fin hnt
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    set Mx : ℝ := (4 * Real.pi) ^ (n / p) * ((cayleyWeightNN x : ℝ)) ^ (1 / p) *
      (PolydiscHardy.productStolzMaximalE (fun _ ↦ 3) G (realToTorus x)).toReal
    have hMx_nn : 0 ≤ Mx := by positivity
    have hMx_rpow : Mx ^ p = (4 * Real.pi) ^ n * ((cayleyWeightNN x : ℝ) *
        ((PolydiscHardy.productStolzMaximalE (fun _ ↦ 3) G (realToTorus x)).toReal) ^ p) := by
      dsimp only [Mx]
      rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (NNReal.coe_nonneg (cayleyWeightNN x)) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (NNReal.coe_nonneg (cayleyWeightNN x)),
        div_mul_cancel₀ _ hp.ne', one_div_mul_cancel hp.ne', Real.rpow_natCast, Real.rpow_one,
        mul_assoc]
    have hpt_le : ∀ {z : Fin n → ℝ}, z ∈ firstOctant n → (∀ i, z i ≤ 1) →
        ‖tubeSlice f z x‖ ≤ Mx := fun {z} hz hz1 ↦ by
      rw [tubeSlice_apply, tubeCayley_reconstruct f (mem_imagTubeDomain_tubePoint_iff.mpr hz),
        norm_mul, norm_prod]
      have hG_le : ‖G (tubeCayley (tubePoint x z))‖ ≤
          (PolydiscHardy.productStolzMaximalE (fun _ ↦ 3) G (realToTorus x)).toReal := by
        have hm := PolydiscHardy.enorm_apply_le_productStolzMaximalE (G : (Fin n → ℂ) → ℂ)
          (tubeCayley_tubePoint_mem_productStolzCone (x := x) hz hz1)
        rwa [← ofReal_norm, ← ENNReal.ofReal_toReal hx_fin.ne,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hm
      have hwt_le : (∏ i : Fin n,
          ‖(1 + cayleyUHP (tubePoint x z i)) ^ ((2 / p : ℝ) : ℂ)‖) ≤
          (4 * Real.pi) ^ (n / p) * ((cayleyWeightNN x : ℝ)) ^ (1 / p) := by
        have hzim : ∀ i : Fin n, 0 < z i := mem_firstOctant_iff.mp hz
        have hpos_x : ∀ i : Fin n, ‖1 + cayleyUHP (tubePoint x z i)‖ ^ (2 / p) ≤
            (4 / (1 + x i ^ 2)) ^ (1 / p) := fun i ↦ by
          have hzi : Complex.I + tubePoint x z i ≠ 0 :=
            add_I_ne_zero_of_im_nonneg (by simpa using (hzim i).le)
          rw [one_add_cayleyUHP hzi, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
            mul_one]
          have hden_ge : Real.sqrt (1 + x i ^ 2) ≤ ‖Complex.I + tubePoint x z i‖ := by
            rw [Complex.norm_def, Complex.normSq_apply]
            refine Real.sqrt_le_sqrt ?_
            have hzim_i : 0 < z i := hzim i
            simp only [add_re, add_im, Complex.I_re, Complex.I_im, tubePoint_re, tubePoint_im,
              zero_add]
            nlinarith
          have hdiv_le : 2 / ‖Complex.I + tubePoint x z i‖ ≤ 2 / Real.sqrt (1 + x i ^ 2) :=
            div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr (by positivity)) hden_ge
          have hrp1 : (2 / Real.sqrt (1 + x i ^ 2)) ^ (2 / p) =
              (4 / (1 + x i ^ 2)) ^ (1 / p) := by
            rw [show (2 : ℝ) / p = 2 * (1 / p) by ring, Real.rpow_mul (by positivity)]
            congr 1
            rw [Real.rpow_two, div_pow, Real.sq_sqrt (by positivity)]
            norm_num
          rw [← hrp1]
          exact Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        calc
          ∏ i : Fin n, ‖(1 + cayleyUHP (tubePoint x z i)) ^ ((2 / p : ℝ) : ℂ)‖
              = ∏ i : Fin n, ‖1 + cayleyUHP (tubePoint x z i)‖ ^ (2 / p) :=
                Finset.prod_congr rfl fun i _ ↦ Complex.norm_cpow_real _ _
          _ ≤ ∏ i : Fin n, (4 / (1 + x i ^ 2)) ^ (1 / p) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
                  fun i _ ↦ hpos_x i
          _ = (∏ i : Fin n, 4 / (1 + x i ^ 2)) ^ (1 / p) := by
                rw [Real.finsetProd_rpow Finset.univ _ fun _ _ ↦ by positivity]
          _ = (4 * Real.pi) ^ (n / p) * ((cayleyWeightNN x : ℝ)) ^ (1 / p) := by
                have heq4 : (∏ i : Fin n, 4 / (1 + x i ^ 2)) =
                    (4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ) := by
                  rw [cayleyWeightNN_apply,
                    show (4 * Real.pi) ^ n = ∏ _ : Fin n, (4 * Real.pi) by
                      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
                    ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun i _ ↦ ?_
                  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
                  have h1x : 1 + x i ^ 2 ≠ 0 := by positivity
                  field_simp [hpi, h1x]
                rw [heq4, Real.mul_rpow (by positivity) (NNReal.coe_nonneg (cayleyWeightNN x)),
                  ← Real.rpow_natCast (4 * Real.pi) n, ← Real.rpow_mul (by positivity),
                  mul_one_div]
      exact mul_le_mul hwt_le hG_le (_root_.norm_nonneg _) (by positivity)
    have h1 : ‖tubeSlice f y x‖ ≤ Mx := hpt_le hy hy1
    have h2 : ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ≤ Mx := by
      have hnt1 := hnt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      have hlim_pt : Tendsto (fun z : Fin n → ℝ ↦ tubePoint x z) (𝓝[firstOctant n] 0)
          (𝓝[tubeStolzCone (fun _ ↦ true) (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [tubePoint_zero_right] using
            ((continuous_tubePoint_right x).continuousAt (x := (0 : Fin n → ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) hz
      have hnb : (𝓝[firstOctant n] (0 : Fin n → ℝ)).NeBot :=
        _root_.mem_closure_iff_nhdsWithin_neBot.mp
          (mem_closure_firstOctant_iff.mpr fun _ ↦ le_rfl)
      refine le_of_tendsto (hnt1.comp hlim_pt).norm ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbox] with z hz hz1
      exact hpt_le hz hz1
    have hsub : ‖tubeSlice f y x - tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ≤
        2 * Mx :=
      (norm_sub_le _ _).trans (by linarith)
    calc
      ‖tubeSlice f y x - tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p
          ≤ (2 * Mx) ^ p := Real.rpow_le_rpow (_root_.norm_nonneg _) hsub hp.le
      _ = bound x := by rw [Real.mul_rpow zero_le_two hMx_nn, hMx_rpow]
  · filter_upwards [ae_tendsto_tubeNTBL_firstOctant f] with x hx
    have hnt1 := hx (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    have hpt_map : Tendsto (fun y : Fin n → ℝ ↦ tubePoint x y) (𝓝[firstOctant n] 0)
        (𝓝[tubeStolzCone (fun _ ↦ true) (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [tubePoint_zero_right] using
          ((continuous_tubePoint_right x).continuousAt (x := (0 : Fin n → ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) hy
    have hsub : Tendsto (fun y : Fin n → ℝ ↦
        ‖tubeSlice f y x - tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖)
        (𝓝[firstOctant n] 0) (𝓝 0) := by
      simpa using ((hnt1.comp hpt_map).sub (tendsto_const_nhds (x :=
        tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x))).norm
    rw [← Real.zero_rpow hp.ne']
    exact ((Real.continuous_rpow_const hp.le).tendsto 0).comp hsub

theorem tendsto_tubeSlice_sub_tubeBoundaryValue (σ : Fin n → Bool)
    (f : TubeHardy p (octantCone σ)) :
    Tendsto (fun y : Fin n → ℝ ↦ ∫ x : Fin n → ℝ, ‖tubeSlice f y x - tubeBoundaryValue σ f x‖ ^ p)
      (𝓝[octantCone σ] 0) (𝓝 0) := by
  have heq : (fun y : Fin n → ℝ ↦
      ∫ x : Fin n → ℝ, ‖tubeSlice f y x - tubeBoundaryValue σ f x‖ ^ p) =
      fun y ↦ ∫ x : Fin n → ℝ,
        ‖tubeSlice (octantEquiv σ f) (fun i ↦ octantSign (σ i) * y i) x -
          tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f)) x‖ ^ p := by
    ext y
    have hcongr : (fun x : Fin n → ℝ ↦ ‖tubeSlice f y x - tubeBoundaryValue σ f x‖ ^ p) =
        fun x ↦ ‖tubeSlice (octantEquiv σ f) (fun i ↦ octantSign (σ i) * y i)
          (octantRealReflectEquiv σ x) -
          tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f))
            (octantRealReflectEquiv σ x)‖ ^ p := by
      ext x
      rw [tubeBoundaryValue_octantEquiv σ f x]
      congr 2
      by_cases hy : y ∈ octantCone σ
      · have hy' : (fun i ↦ octantSign (σ i) * y i) ∈ firstOctant n := mem_firstOctant_iff.mpr hy
        rw [tubeSlice_apply, tubeSlice_apply,
          octantEquiv_apply_of_mem σ f (mem_imagTubeDomain_tubePoint_iff.mpr hy')]
        simp only [octantReflect_tubePoint, octantRealReflectEquiv_apply, ← mul_assoc, ← sq,
          octantSign_sq, one_mul]
      · have hy' : (fun i ↦ octantSign (σ i) * y i) ∉ firstOctant n := by
          simpa [mem_firstOctant_iff] using hy
        rw [tubeSlice_apply, tubeSlice_apply,
          f.eq_zero_of_notMem (mt mem_imagTubeDomain_tubePoint_iff.mp hy),
          (octantEquiv σ f).eq_zero_of_notMem (mt mem_imagTubeDomain_tubePoint_iff.mp hy')]
    rw [hcongr]
    exact (measurePreserving_octantRealReflect σ).integral_comp'
      (fun x ↦ ‖tubeSlice (octantEquiv σ f) (fun i ↦ octantSign (σ i) * y i) x -
        tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv (octantEquiv σ f)) x‖ ^ p)
  rw [heq]
  have hmap : Tendsto (fun y : Fin n → ℝ ↦ fun i ↦ octantSign (σ i) * y i)
      (𝓝[octantCone σ] 0) (𝓝[firstOctant n] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun y : Fin n → ℝ ↦ fun i ↦ octantSign (σ i) * y i) := by fun_prop
      have hlim : Tendsto (fun y : Fin n → ℝ ↦ fun i ↦ octantSign (σ i) * y i)
          (𝓝 (0 : Fin n → ℝ)) (𝓝 (fun i ↦ octantSign (σ i) * (0 : Fin n → ℝ) i)) :=
        hc.continuousAt (x := (0 : Fin n → ℝ))
      have h0 : (fun i : Fin n ↦ octantSign (σ i) * (0 : Fin n → ℝ) i) = 0 := by ext i; simp
      rw [h0] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mem_firstOctant_iff.mpr hy
  exact (tendsto_tubeSlice_sub_tubeBoundaryValue_firstOctant (octantEquiv σ f)).comp hmap

end BoundaryLimit

end TubeHardy

end TubeNTBLAndBoundaryLp

end Complex
