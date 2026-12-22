module

public import PaperLib.Dynamics.NonautonomousDichotomy.HyperbolicLyapunovCone
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Flat Sector Decomposition for Hyperbolic Carathéodory Perturbations

This module implements the radial localization and homogeneous degree-$0$ sector decomposition
for Step 3 of:

- `Dynamics.FlatConjLyapEquiv.sectorOmega`: the time-dependent homogeneous degree-$0$ sector weight
  $\Omega(t, z) = \theta(V_-(t, z) / (V_+(t, z) + V_-(t, z)))$ for $z \ne 0$, with uniform-in-time
  Mihlin-type derivative bounds $\|D_z^m \Omega(t, z)\| \le C_\Omega(m) \|z\|^{-m}$;
- `Dynamics.flatConjRadBump`: smooth radial cutoff $\chi_\rho(z) = \chi_1(\rho^{-1} z)$ supported
  in $B_\rho(0)$ and equal to $1$ on $\overline{B}_{\rho/2}(0)$;
- `Dynamics.flatConj_contDiff_of_punctured`: smooth extension across the origin for maps that are
  $C^m$ on $E \setminus \{0\}$ with derivative decay $\|D^j g(z)\| \le C \|z\|^{m + 1 - j}$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace Dynamics

/-! ### 1. Homogeneous degree-0 sector weight $\Omega(t, z)$ -/

section SectorWeight

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth transition weight $\theta(s) = 1 - \psi(3(s - 1/3)) \in [0, 1]$ equal to $1$ on
$(-\infty, 1/3]$ and $0$ on $[2/3, \infty)$. -/
noncomputable def flatConjThetaSector (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (3 * (s - 1 / 3))

lemma flatConj_contDiff_thetaSector : ContDiff ℝ ∞ flatConjThetaSector :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_id.sub contDiff_const)))

lemma flatConjThetaSector_nonneg (s : ℝ) : 0 ≤ flatConjThetaSector s := by
  dsimp only [flatConjThetaSector]; linarith [Real.smoothTransition.le_one (3 * (s - 1 / 3))]

lemma flatConjThetaSector_le_one (s : ℝ) : flatConjThetaSector s ≤ 1 := by
  dsimp only [flatConjThetaSector]; linarith [Real.smoothTransition.nonneg (3 * (s - 1 / 3))]

lemma flatConjThetaSector_eq_one {s : ℝ} (hs : s ≤ 1 / 3) : flatConjThetaSector s = 1 := by
  dsimp only [flatConjThetaSector]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma flatConjThetaSector_eq_zero {s : ℝ} (hs : 2 / 3 ≤ s) : flatConjThetaSector s = 0 := by
  dsimp only [flatConjThetaSector]
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma flatConj_lt_of_thetaSector_ne_zero {s : ℝ} (hs : flatConjThetaSector s ≠ 0) : s < 2 / 3 := by
  by_contra! h; exact hs (flatConjThetaSector_eq_zero h)

lemma flatConj_lt_of_one_sub_thetaSector_ne_zero {s : ℝ} (hs : 1 - flatConjThetaSector s ≠ 0) :
    1 / 3 < s := by
  by_contra! h; exact hs (by rw [flatConjThetaSector_eq_one h, sub_self])

omit [FiniteDimensional ℝ E] in
/-- Auxiliary universe-matched version of `flatConj_contDiff_of_punctured` by induction on `m`
with `G : Type u` universally quantified. -/
private lemma flatConj_contDiff_of_punctured_aux :
    ∀ (m : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G},
      g 0 = 0 → ContDiffOn ℝ m g {0}ᶜ →
      (∀ j ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, z ≠ 0 →
        ‖iteratedFDeriv ℝ j g z‖ ≤ C * ‖z‖ ^ (m + 1 - j)) →
      ContDiff ℝ m g
  | 0, G, _, _, g, hg0, hcd, hbd => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · obtain ⟨C, _, h0⟩ := hbd 0 (le_refl 0)
      rw [ContinuousAt, hg0, tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [sub_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun y ↦ ?_)
        (ContinuousAt.tendsto (f := fun y : E ↦ C * ‖y‖) (by fun_prop) |>.trans_eq (by simp))
      rcases eq_or_ne y 0 with rfl | hy
      · simp [hg0]
      · simpa only [norm_iteratedFDeriv_zero, Nat.zero_add, Nat.sub_zero, pow_one] using h0 y hy
    · have hcd0 : ContDiffOn ℝ 0 g {0}ᶜ := by simpa only [Nat.cast_zero] using hcd
      exact (contDiffOn_zero.mp hcd0).continuousAt (isOpen_ne.mem_nhds hz)
  | m + 1, G, _, _, g, hg0, hcd, hbd => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    obtain ⟨C0, hC0_nn, h0⟩ := hbd 0 (Nat.zero_le _)
    have hdiff0 : HasFDerivAt g (0 : E →L[ℝ] G) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      let δ : ℝ := min 1 (c / (C0 + 1))
      have hδ : 0 < δ := lt_min one_pos (div_pos hc (by linarith))
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy
      simp only [zero_add, hg0, sub_zero, zero_apply]
      rcases eq_or_ne y 0 with rfl | hy_ne
      · simp [hg0]
      · have h_bd : ‖g y‖ ≤ C0 * ‖y‖ ^ (m + 2) := by
          simpa only [norm_iteratedFDeriv_zero, Nat.sub_zero] using h0 y hy_ne
        have hy_le1 : ‖y‖ ≤ 1 := hy.le.trans (min_le_left _ _)
        have hy_pow : ‖y‖ ^ (m + 1) ≤ ‖y‖ := by
          calc ‖y‖ ^ (m + 1) = ‖y‖ * ‖y‖ ^ m := by rw [pow_succ']
            _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left
                (pow_le_one₀ (norm_nonneg _) hy_le1) (norm_nonneg _)
            _ = ‖y‖ := mul_one _
        have h_coeff : C0 * ‖y‖ ^ (m + 1) ≤ c := by
          have h1 : ‖y‖ ≤ c / (C0 + 1) := hy.le.trans (min_le_right _ _)
          have h2 : C0 * ‖y‖ ≤ c := by
            calc C0 * ‖y‖ ≤ (C0 + 1) * ‖y‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ ≤ (C0 + 1) * (c / (C0 + 1)) := mul_le_mul_of_nonneg_left h1 (by linarith)
              _ = c := mul_div_cancel₀ c (by linarith)
          exact (mul_le_mul_of_nonneg_left hy_pow hC0_nn).trans h2
        calc ‖g y‖ ≤ C0 * ‖y‖ ^ (m + 2) := h_bd
          _ = (C0 * ‖y‖ ^ (m + 1)) * ‖y‖ := by rw [pow_succ, mul_assoc]
          _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right h_coeff (norm_nonneg _)
    refine ⟨fun z ↦ ?_, fun hω ↦ absurd hω (by simp),
      flatConj_contDiff_of_punctured_aux m hdiff0.fderiv ?_ ?_⟩
    · rcases eq_or_ne z 0 with rfl | hz
      · exact hdiff0.differentiableAt
      · have hcd' : ContDiffOn ℝ (m + 1 : ℕ) g {0}ᶜ := by
          simpa only [Nat.cast_succ] using hcd
        exact (hcd'.differentiableOn (by positivity)).differentiableAt (isOpen_ne.mem_nhds hz)
    · have hcd' : ContDiffOn ℝ ((m : ℕ∞ω) + 1) g {0}ᶜ := by
        simpa only [Nat.cast_succ] using hcd
      exact hcd'.fderiv_of_isOpen isOpen_ne le_rfl
    · intro j hj
      obtain ⟨C, hC_nn, hC⟩ := hbd (j + 1) (Nat.succ_le_succ hj)
      refine ⟨C, hC_nn, fun z hz ↦ ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      simpa only [Nat.add_sub_add_right] using hC z hz

omit [FiniteDimensional ℝ E] in
/-- Smoothness across the origin for a map $g : E \to G$ that is $C^m$ on $E \setminus \{0\}$ with
$g(0) = 0$ and $\|D^j g(z)\| \le C \|z\|^{m + 1 - j}$ for all $j \le m$ and $z \ne 0$. -/
theorem flatConj_contDiff_of_punctured {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) {g : E → G} (hg0 : g 0 = 0) (hcd : ContDiffOn ℝ m g {0}ᶜ)
    (hbd : ∀ j ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, z ≠ 0 →
      ‖iteratedFDeriv ℝ j g z‖ ≤ C * ‖z‖ ^ (m + 1 - j)) :
    ContDiff ℝ m g :=
  flatConj_contDiff_of_punctured_aux m hg0 hcd hbd

namespace FlatConjLyapEquiv

/-- Homogeneous degree-$0$ sector weight
$\Omega(t, z) = \theta(V_-(t, z) / (V_+(t, z) + V_-(t, z)))$ on $E \setminus \{0\}$ (and $0$ at
$0$). -/
noncomputable def sectorOmega (D : FlatConjLyapEquiv E) (t : ℝ) (z : E) : ℝ := by
  classical
  exact if z = 0 then 0
    else flatConjThetaSector (D.VMinus t z / (D.VPlus t z + D.VMinus t z))

variable (D : FlatConjLyapEquiv E)

@[simp]
lemma sectorOmega_zero (t : ℝ) : D.sectorOmega t 0 = 0 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma sectorOmega_of_ne {t : ℝ} {z : E} (hz : z ≠ 0) :
    D.sectorOmega t z = flatConjThetaSector (D.VMinus t z / (D.VPlus t z + D.VMinus t z)) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

lemma sectorOmega_nonneg (t : ℝ) (z : E) : 0 ≤ D.sectorOmega t z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [D.sectorOmega_of_ne hz]; exact flatConjThetaSector_nonneg _

lemma sectorOmega_le_one (t : ℝ) (z : E) : D.sectorOmega t z ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [D.sectorOmega_of_ne hz]; exact flatConjThetaSector_le_one _

lemma VPlus_add_VMinus_pos {t : ℝ} {z : E} (hz : z ≠ 0) : 0 < D.VPlus t z + D.VMinus t z :=
  lt_of_lt_of_le (mul_pos D.lyapLowerConst_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)))
    (D.lyapLowerConst_mul_le_VPlus_add_VMinus t z)

lemma sectorOmega_smul (t : ℝ) {c : ℝ} (hc : 0 < c) (z : E) :
    D.sectorOmega t (c • z) = D.sectorOmega t z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    rw [D.sectorOmega_of_ne hcz, D.sectorOmega_of_ne hz, D.VPlus_smul, D.VMinus_smul]
    congr 1
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc2]

lemma continuous_sectorOmega_apply (z : E) : Continuous (fun t ↦ D.sectorOmega t z) := by
  by_cases hz : z = 0
  · subst hz; simp [continuous_const]
  · simp_rw [D.sectorOmega_of_ne hz]
    have hVP : Continuous (fun t ↦ D.VPlus t z) :=
      ((ContinuousLinearMap.apply ℝ ℝ z).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z).continuous.comp D.continuous_BPlus))
    have hVM : Continuous (fun t ↦ D.VMinus t z) :=
      ((ContinuousLinearMap.apply ℝ ℝ z).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z).continuous.comp D.continuous_BMinus))
    exact flatConj_contDiff_thetaSector.continuous.comp
      (hVM.div (hVP.add hVM) fun t ↦ (D.VPlus_add_VMinus_pos hz).ne')

lemma contDiffOn_sectorOmega (t : ℝ) : ContDiffOn ℝ ∞ (D.sectorOmega t) {0}ᶜ := by
  have hcd : ContDiffOn ℝ ∞
      (fun z ↦ flatConjThetaSector (D.VMinus t z / (D.VPlus t z + D.VMinus t z))) {0}ᶜ :=
    flatConj_contDiff_thetaSector.contDiffOn.comp
      ((D.contDiff_VMinus t).contDiffOn.div
        ((D.contDiff_VPlus t).add (D.contDiff_VMinus t)).contDiffOn
        fun z hz ↦ (D.VPlus_add_VMinus_pos hz).ne') (mapsTo_univ _ _)
  exact hcd.congr fun z hz ↦ D.sectorOmega_of_ne hz

lemma sector_forward_of_sectorOmega_ne_zero {t : ℝ} {z : E} (h : D.sectorOmega t z ≠ 0) :
    D.VMinus t z < 2 * D.VPlus t z := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  rw [D.sectorOmega_of_ne hz] at h
  have hlt := flatConj_lt_of_thetaSector_ne_zero h
  have hpos := D.VPlus_add_VMinus_pos (t := t) hz
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)] at hlt
  linarith

lemma sector_backward_of_one_sub_sectorOmega_ne_zero {t : ℝ} {z : E} (hz : z ≠ 0)
    (h : 1 - D.sectorOmega t z ≠ 0) : D.VPlus t z < 2 * D.VMinus t z := by
  rw [D.sectorOmega_of_ne hz] at h
  have hlt := flatConj_lt_of_one_sub_thetaSector_ne_zero h
  have hpos := D.VPlus_add_VMinus_pos (t := t) hz
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpos] at hlt
  linarith

/-- Uniform-in-time Mihlin derivative bound on the unit sphere for `sectorOmega t`, and hence on
all of $E \setminus \{0\}$ by degree-$0$ homogeneity:
$\|D_z^m \Omega(t, z)\| \le C_\Omega(m) \|z\|^{-m}$. -/
theorem exists_norm_iteratedFDeriv_sectorOmega_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ z : E, z ≠ 0 →
      ‖iteratedFDeriv ℝ m (D.sectorOmega t) z‖ ≤ C * ‖z‖ ^ (-(m : ℤ)) := by
  let Vsum : ℝ → E → ℝ := fun t u ↦ D.VPlus t u + D.VMinus t u
  have hVsum_cd : ∀ t : ℝ, ContDiff ℝ m (Vsum t) := fun t ↦
    ((D.contDiff_VPlus t).add (D.contDiff_VMinus t)).of_le (by exact_mod_cast le_top)
  let CV : ℝ := max 1 (4 * D.lyapBilinBound)
  have hCV_ge1 : 1 ≤ CV := le_max_left _ _
  have hV_unit : ∀ t : ℝ, ∀ u : E, ‖u‖ = 1 → ∀ i : ℕ,
      ‖iteratedFDeriv ℝ i (D.VPlus t) u‖ ≤ 2 * D.lyapBilinBound ∧
      ‖iteratedFDeriv ℝ i (D.VMinus t) u‖ ≤ 2 * D.lyapBilinBound ∧
      ‖iteratedFDeriv ℝ i (Vsum t) u‖ ≤ CV := by
    intro t u hu i
    have hquad_bd : ∀ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ x y, B x y = B y x) → ‖B‖ ≤ D.lyapBilinBound →
        ‖iteratedFDeriv ℝ i (fun y ↦ B y y) u‖ ≤ 2 * D.lyapBilinBound := fun B hsym hB ↦ by
      have hle := flatConj_norm_iteratedFDeriv_quadForm_le B hsym i u
      have hBn := D.lyapBilinBound_nonneg
      match i with
      | 0 => exact hle.trans (by rw [hu, one_pow, mul_one]; linarith)
      | 1 => exact hle.trans (by dsimp only; rw [hu, mul_one]; gcongr)
      | 2 => exact hle.trans (by dsimp only; gcongr)
      | _ + 3 => exact hle.trans (by positivity)
    have hP := hquad_bd (D.BPlus t) (D.BPlus_symm t) (D.norm_BPlus_le t)
    have hM := hquad_bd (D.BMinus t) (D.BMinus_symm t) (D.norm_BMinus_le t)
    refine ⟨hP, hM, ?_⟩
    have hadd : iteratedFDeriv ℝ i (Vsum t) u =
        iteratedFDeriv ℝ i (D.VPlus t) u + iteratedFDeriv ℝ i (D.VMinus t) u := by
      have h := iteratedFDeriv_add_apply (i := i)
        ((D.contDiff_VPlus t).contDiffAt.of_le (by exact_mod_cast le_top))
        ((D.contDiff_VMinus t).contDiffAt.of_le (by exact_mod_cast le_top)) (x := u)
      simpa [Vsum, Pi.add_def] using h
    rw [hadd]
    exact (norm_add_le _ _).trans ((add_le_add hP hM).trans (by
      rw [show 2 * D.lyapBilinBound + 2 * D.lyapBilinBound = 4 * D.lyapBilinBound by ring]
      exact le_max_right _ _))
  let eps : ℝ := min 1 D.lyapLowerConst
  have heps_pos : 0 < eps := lt_min one_pos D.lyapLowerConst_pos
  have heps_le1 : eps ≤ 1 := min_le_left _ _
  let Cinv : ℕ → ℝ := fun i ↦ (Nat.factorial i : ℝ) ^ 2 * CV ^ i / eps ^ (i + 1)
  have hinv_unit : ∀ t : ℝ, ∀ u : E, ‖u‖ = 1 → ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun y ↦ (Vsum t y)⁻¹) u‖ ≤ Cinv i := fun t u hu i hi ↦ by
    refine TauCeti.norm_iteratedFDeriv_inv_comp_le ((hVsum_cd t).of_le (mod_cast hi)) heps_pos
      heps_le1 ?_ hCV_ge1 fun j _ hj ↦ (hV_unit t u hu j).2.2
    calc eps ≤ D.lyapLowerConst := min_le_right _ _
      _ = D.lyapLowerConst * ‖u‖ ^ 2 := by rw [hu, one_pow, mul_one]
      _ ≤ Vsum t u := D.lyapLowerConst_mul_le_VPlus_add_VMinus t u
      _ ≤ ‖Vsum t u‖ := Real.le_norm_self _
  let Cratio : ℕ → ℝ := fun i ↦
    ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (2 * D.lyapBilinBound) * Cinv (i - k)
  have hratio_unit : ∀ t : ℝ, ∀ u : E, ‖u‖ = 1 → ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun y ↦ D.VMinus t y * (Vsum t y)⁻¹) u‖ ≤ Cratio i := by
    intro t u hu i hi
    have hV_cd' : ContDiff ℝ i (D.VMinus t) :=
      (D.contDiff_VMinus t).of_le (by exact_mod_cast le_top)
    have hinv_on : ContDiffOn ℝ i (fun y ↦ (Vsum t y)⁻¹) {y : E | 0 < Vsum t y} :=
      ((hVsum_cd t).of_le (mod_cast hi)).contDiffOn.inv fun y hy ↦ ne_of_gt hy
    have hop : IsOpen {y : E | 0 < Vsum t y} :=
      isOpen_lt continuous_const (hVsum_cd t).continuous
    have hu_mem : u ∈ {y : E | 0 < Vsum t y} :=
      D.VPlus_add_VMinus_pos (by intro h0; simp [h0] at hu)
    have hmul_within := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := i) hV_cd'.contDiffOn hinv_on
      hop.uniqueDiffOn hu_mem le_rfl
    rw [iteratedFDerivWithin_of_isOpen i hop hu_mem] at hmul_within
    refine hmul_within.trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [Finset.mem_range_succ_iff] at hk
    rw [iteratedFDerivWithin_of_isOpen k hop hu_mem,
      iteratedFDerivWithin_of_isOpen (i - k) hop hu_mem]
    have h1 := (hV_unit t u hu k).2.1
    have h2 := hinv_unit t u hu (i - k) (by omega)
    have hbn := D.lyapBilinBound_nonneg
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      (Nat.cast_nonneg _)
  let B_ratio : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    Cratio
  have hratio_mem : ∀ t : ℝ, ∀ u : E, ‖u‖ = 1 →
      D.VMinus t u * (Vsum t u)⁻¹ ∈ Icc (0 : ℝ) 1 := fun t u hu ↦ by
    have hpos : 0 < Vsum t u := D.VPlus_add_VMinus_pos (by intro h0; simp [h0] at hu)
    refine ⟨mul_nonneg (D.VMinus_nonneg t u) (inv_nonneg.mpr hpos.le), ?_⟩
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith [D.VPlus_nonneg t u]
  obtain ⟨A_theta, hA_nn, hA_theta⟩ :=
    ((flatConj_contDiff_thetaSector.of_le (by exact_mod_cast le_top)).contDiffOn
      (s := univ)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      (𝕜 := ℝ) (n := m) isOpen_univ isCompact_Icc (subset_univ _)
  let C_sphere : ℝ :=
    max 1 B_ratio ^ m * (((Finset.univ (α := OrderedFinpartition m)).card : ℝ) * A_theta)
  refine ⟨max C_sphere 0, le_max_right _ _, fun t z hz ↦ ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : E := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hzn.ne']
  have hsmul_z : z = ‖z‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hzn.ne']
  have hhom' : ∀ c : ℝ, 0 < c → ∀ x : E,
      D.sectorOmega t (c • x) = c ^ (0 : ℝ) • D.sectorOmega t x :=
    fun c hc x ↦ by simpa using D.sectorOmega_smul t hc x
  have hscale : ‖iteratedFDeriv ℝ m (D.sectorOmega t) z‖ =
      ‖z‖ ^ (-(m : ℤ)) * ‖iteratedFDeriv ℝ m (D.sectorOmega t) u‖ := by
    nth_rw 1 [hsmul_z]
    have hnorm := TauCeti.norm_iteratedFDeriv_smul_of_homogeneous hhom' hzn (x := u) (j := m)
    rw [hnorm, Real.rpow_sub hzn, Real.rpow_zero, Real.rpow_natCast, one_div,
      ← zpow_natCast, ← zpow_neg]
  rw [hscale, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (norm_nonneg z) _)
  let φ : E → ℝ := fun y ↦ flatConjThetaSector (D.VMinus t y * (Vsum t y)⁻¹)
  have heq_on : EqOn (D.sectorOmega t) φ {0}ᶜ := fun y hy ↦ by
    rw [D.sectorOmega_of_ne hy, div_eq_mul_inv]
  have heq_fderiv : iteratedFDeriv ℝ m (D.sectorOmega t) u = iteratedFDeriv ℝ m φ u := by
    have hu0 : u ∈ ({0}ᶜ : Set E) := by
      intro h0
      have : ‖(0 : E)‖ = 1 := h0 ▸ hu
      rw [norm_zero] at this
      norm_num at this
    rw [← iteratedFDerivWithin_of_isOpen m isOpen_ne hu0,
      ← iteratedFDerivWithin_of_isOpen m isOpen_ne hu0]
    exact iteratedFDerivWithin_congr heq_on hu0 m
  rw [heq_fderiv]
  have hratio_cd : ContDiffAt ℝ m (fun y ↦ D.VMinus t y * (Vsum t y)⁻¹) u := by
    refine ((D.contDiff_VMinus t).of_le (by exact_mod_cast le_top)).contDiffAt.mul ?_
    exact (ContDiffAt.inv ((hVsum_cd t).contDiffAt)
      (D.VPlus_add_VMinus_pos (by intro h0; simp [h0] at hu)).ne')
  have htheta_cd : ContDiffAt ℝ m flatConjThetaSector (D.VMinus t u * (Vsum t u)⁻¹) :=
    (flatConj_contDiff_thetaSector.of_le (by exact_mod_cast le_top)).contDiffAt
  have hcomp_bd := ContDiffAt.norm_iteratedFDeriv_comp_le_sum
    (g := flatConjThetaSector) (f := fun y ↦ D.VMinus t y * (Vsum t y)⁻¹)
    htheta_cd hratio_cd (B := B_ratio)
    fun k hk1 hkm ↦ (hratio_unit t u hu k hkm).trans
      (Finset.le_sup' Cratio (Finset.mem_range_succ_iff.mpr hkm))
  refine hcomp_bd.trans (le_trans ?_ (le_max_left _ _))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  calc ∑ c : OrderedFinpartition m,
        ‖iteratedFDeriv ℝ c.length flatConjThetaSector (D.VMinus t u * (Vsum t u)⁻¹)‖
      ≤ ∑ _c : OrderedFinpartition m, A_theta :=
          Finset.sum_le_sum fun c _ ↦ hA_theta c.length c.length_le _ (hratio_mem t u hu)
    _ = ((Finset.univ (α := OrderedFinpartition m)).card : ℝ) * A_theta := by simp

end FlatConjLyapEquiv

end SectorWeight

/-! ### 2. Radial cutoff and smooth $k$-flat sector decomposition -/

section SectorDecomp

/-- Fixed $C^\infty$ radial bump function $\chi_1 : E \to \mathbb{R}$ equal to $1$ on
$\overline{B}_{1/2}(0)$ and $0$ outside $B_1(0)$. -/
noncomputable def flatConjUnitBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Scaled radial cutoff $\chi_\rho(z) = \chi_1(\rho^{-1} z)$ for $\rho > 0$. -/
noncomputable def flatConjRadBump (ρ : ℝ) (z : E) : ℝ :=
  flatConjUnitBump E (ρ⁻¹ • z)

lemma flatConj_contDiff_radBump (ρ : ℝ) : ContDiff ℝ ∞ (flatConjRadBump (E := E) ρ) :=
  (flatConjUnitBump E).contDiff.comp (contDiff_const.smul contDiff_id)

lemma flatConjRadBump_nonneg (ρ : ℝ) (z : E) : 0 ≤ flatConjRadBump (E := E) ρ z :=
  (flatConjUnitBump E).nonneg

lemma flatConjRadBump_le_one (ρ : ℝ) (z : E) : flatConjRadBump (E := E) ρ z ≤ 1 :=
  (flatConjUnitBump E).le_one

lemma flatConjRadBump_eq_one {ρ : ℝ} (hρ : 0 < ρ) {z : E} (hz : ‖z‖ ≤ ρ / 2) :
    flatConjRadBump ρ z = 1 := by
  refine (flatConjUnitBump E).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  change ρ⁻¹ * ‖z‖ ≤ 1 / 2
  rw [inv_mul_le_iff₀ hρ]; linarith

lemma flatConjRadBump_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {z : E} (hz : ρ ≤ ‖z‖) :
    flatConjRadBump ρ z = 0 := by
  refine (flatConjUnitBump E).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  change 1 ≤ ρ⁻¹ * ‖z‖
  rw [le_inv_mul_iff₀ hρ]; linarith

lemma flatConj_norm_iteratedFDeriv_radBump_le (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ρ : ℝ}, 0 < ρ → ∀ z : E,
      ‖iteratedFDeriv ℝ j (flatConjRadBump (E := E) ρ) z‖ ≤ B * ρ⁻¹ ^ j := by
  have hcd_j : ContDiff ℝ (j : ℕ) (flatConjUnitBump E) :=
    (flatConjUnitBump E).contDiff.of_le (by exact_mod_cast le_top)
  obtain ⟨B, hB_nn, hB⟩ :=
    (flatConjUnitBump E).hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff hcd_j
  refine ⟨B, hB_nn, fun {ρ} hρ z ↦ ?_⟩
  have hsmul : iteratedFDeriv ℝ j (flatConjRadBump (E := E) ρ) z =
      (ρ⁻¹ ^ j) • iteratedFDeriv ℝ j (flatConjUnitBump E) (ρ⁻¹ • z) :=
    congrFun (iteratedFDeriv_comp_const_smul (i := j) ρ⁻¹ hcd_j) z
  rw [hsmul, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB j le_rfl (ρ⁻¹ • z))
    (pow_nonneg (inv_nonneg.mpr hρ.le) _)

/-- Radially localized nonlinearity $\overline{f}_\rho(t, z) = \chi_\rho(z) \widehat{f}(t, z)$. -/
noncomputable def flatConjCutoff (ρ : ℝ) (f : ℝ → E → E) (t : ℝ) (z : E) : E :=
  flatConjRadBump ρ z • f t z

/-- Forward-sector component $f^+(t, z) = \Omega(t, z) \overline{f}_\rho(t, z)$. -/
noncomputable def FlatConjLyapEquiv.fPlus (D : FlatConjLyapEquiv E) (ρ : ℝ)
    (f : ℝ → E → E) (t : ℝ) (z : E) : E :=
  D.sectorOmega t z • flatConjCutoff ρ f t z

/-- Backward-sector component $f^-(t, z) = (1 - \Omega(t, z)) \overline{f}_\rho(t, z)$. -/
noncomputable def FlatConjLyapEquiv.fMinus (D : FlatConjLyapEquiv E) (ρ : ℝ)
    (f : ℝ → E → E) (t : ℝ) (z : E) : E :=
  (1 - D.sectorOmega t z) • flatConjCutoff ρ f t z

lemma flatConjCutoff_eq_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → E → E} {t : ℝ} {z : E}
    (hz : ‖z‖ ≤ ρ / 2) : flatConjCutoff ρ f t z = f t z := by
  rw [flatConjCutoff, flatConjRadBump_eq_one hρ hz, one_smul]

lemma flatConjCutoff_eq_zero_of_le_norm {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → E → E} {t : ℝ} {z : E}
    (hz : ρ ≤ ‖z‖) : flatConjCutoff ρ f t z = 0 := by
  rw [flatConjCutoff, flatConjRadBump_eq_zero hρ hz, zero_smul]

lemma FlatConjLyapEquiv.fPlus_add_fMinus (D : FlatConjLyapEquiv E) (ρ : ℝ) (f : ℝ → E → E)
    (t : ℝ) (z : E) :
    D.fPlus ρ f t z + D.fMinus ρ f t z = flatConjCutoff ρ f t z := by
  dsimp only [FlatConjLyapEquiv.fPlus, FlatConjLyapEquiv.fMinus]
  rw [← add_smul, add_sub_cancel, one_smul]

lemma FlatConjLyapEquiv.fPlus_eq_zero_of_le_norm (D : FlatConjLyapEquiv E) {ρ : ℝ} (hρ : 0 < ρ)
    (f : ℝ → E → E) (t : ℝ) {z : E} (hz : ρ ≤ ‖z‖) : D.fPlus ρ f t z = 0 := by
  rw [FlatConjLyapEquiv.fPlus, flatConjCutoff_eq_zero_of_le_norm hρ hz, smul_zero]

lemma FlatConjLyapEquiv.fMinus_eq_zero_of_le_norm (D : FlatConjLyapEquiv E) {ρ : ℝ} (hρ : 0 < ρ)
    (f : ℝ → E → E) (t : ℝ) {z : E} (hz : ρ ≤ ‖z‖) : D.fMinus ρ f t z = 0 := by
  rw [FlatConjLyapEquiv.fMinus, flatConjCutoff_eq_zero_of_le_norm hρ hz, smul_zero]

lemma FlatConjLyapEquiv.sector_forward_of_fPlus_ne_zero (D : FlatConjLyapEquiv E) {ρ : ℝ}
    {f : ℝ → E → E} {t : ℝ} {z : E} (h : D.fPlus ρ f t z ≠ 0) :
    D.VMinus t z < 2 * D.VPlus t z := by
  refine D.sector_forward_of_sectorOmega_ne_zero fun h0 ↦ h ?_
  simp [FlatConjLyapEquiv.fPlus, h0]

lemma FlatConjLyapEquiv.sector_backward_of_fMinus_ne_zero (D : FlatConjLyapEquiv E) {ρ : ℝ}
    {f : ℝ → E → E} {t : ℝ} {z : E} (h0 : f t 0 = 0) (h : D.fMinus ρ f t z ≠ 0) :
    D.VPlus t z < 2 * D.VMinus t z := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact h (by simp [FlatConjLyapEquiv.fMinus, flatConjCutoff, h0])
  refine D.sector_backward_of_one_sub_sectorOmega_ne_zero hz fun h1 ↦ h ?_
  simp [FlatConjLyapEquiv.fMinus, h1]

omit [FiniteDimensional ℝ E] in
/-- Pointwise $k$-flat Taylor estimate for a $C^{k+1}$ map vanishing to order $k$ at $0$:
if $\|D^{k+1} g(y)\| \le M$ everywhere, then $\|D^j g(z)\| \le M \|z\|^{k + 1 - j}$ for all
$j \le k + 1$. -/
private lemma flatConj_norm_iteratedFDeriv_flat_le {k : ℕ} {g : E → E} {M : ℝ}
    (hcd : ContDiff ℝ (k + 1 : ℕ) g) (hM : ∀ y : E, ‖iteratedFDeriv ℝ (k + 1) g y‖ ≤ M)
    (hflat : ∀ j ≤ k, iteratedFDeriv ℝ j g 0 = 0) {j : ℕ} (hj : j ≤ k + 1) (z : E) :
    ‖iteratedFDeriv ℝ j g z‖ ≤ M * ‖z‖ ^ (k + 1 - j) := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · simpa only [Nat.sub_self, pow_zero, mul_one] using hM z
  · have hjk : j ≤ k := Nat.lt_succ_iff.mp hlt
    have key := TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero
      (f := g) (k := k) (s := univ) (x := (0 : E))
      (fun y _ ↦ hcd.contDiffAt) convex_univ (mem_univ _) (fun y _ ↦ hM y)
      (fun i _ hik ↦ hflat i hik) (k - j) (Nat.sub_le k j) z (mem_univ _)
    have hsub : k - (k - j) = j := Nat.sub_sub_self hjk
    have hsub2 : k - j + 1 = k + 1 - j := by omega
    rw [hsub, hsub2, hflat j hjk, sub_zero, sub_zero] at key
    exact key

/-- Uniform $k$-flat derivative estimates for the radial cutoff $\overline{f}_\rho = \chi_\rho g$
of a single $C^{k+1}$ $k$-flat map $g$: for $0 < \rho$ and $j \le k + 1$,
$\|D^j (\chi_\rho g)(z)\| \le C_{\mathrm{cut}}(j) M \|z\|^{k + 1 - j}$, with $C_{\mathrm{cut}}(j)$
independent of $\rho, M, g$. -/
theorem flatConj_exists_cutoff_deriv_bound (k : ℕ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {ρ M : ℝ}, 0 < ρ → 0 ≤ M → ∀ {g : E → E},
        ContDiff ℝ (k + 1 : ℕ) g →
        (∀ y : E, ‖iteratedFDeriv ℝ (k + 1) g y‖ ≤ M) →
        (∀ j ≤ k, iteratedFDeriv ℝ j g 0 = 0) →
        ∀ j ≤ k + 1, ∀ z : E,
          ‖iteratedFDeriv ℝ j (fun y ↦ flatConjRadBump ρ y • g y) z‖ ≤
            C j * M * ‖z‖ ^ (k + 1 - j) := by
  choose B hB_nn hB using fun i ↦ flatConj_norm_iteratedFDeriv_radBump_le (E := E) i
  let C : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i
  refine ⟨C, fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nn i), ?_⟩
  intro ρ M hρ hM g hcd hMg hflat j hj z
  by_cases hz : ‖z‖ < ρ
  · have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (k + 1 : ℕ))
      ((flatConj_contDiff_radBump (E := E) ρ).of_le (by exact_mod_cast le_top)) hcd z
      (by exact_mod_cast hj)
    refine hle.trans ?_
    rw [show C j * M * ‖z‖ ^ (k + 1 - j) =
        ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * B i) * (M * ‖z‖ ^ (k + 1 - j)) by
          rw [← Finset.sum_mul]; ring]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range_succ_iff] at hi
    have h1 : ‖iteratedFDeriv ℝ i (flatConjRadBump ρ) z‖ ≤ B i * ρ⁻¹ ^ i := hB i hρ z
    have h2 : ‖iteratedFDeriv ℝ (j - i) g z‖ ≤ M * ‖z‖ ^ (k + 1 - (j - i)) :=
      flatConj_norm_iteratedFDeriv_flat_le hcd hMg hflat (by omega) z
    have hpow_split : ‖z‖ ^ (k + 1 - (j - i)) = ‖z‖ ^ i * ‖z‖ ^ (k + 1 - j) := by
      rw [← pow_add]; congr 1; omega
    have hratio : ρ⁻¹ ^ i * ‖z‖ ^ i ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (inv_nonneg.mpr hρ.le) (norm_nonneg z))
        ((inv_mul_le_one₀ hρ).mpr hz.le)
    have hmul : (B i * ρ⁻¹ ^ i) * (M * ‖z‖ ^ (k + 1 - (j - i))) ≤
        B i * (M * ‖z‖ ^ (k + 1 - j)) := by
      rw [hpow_split]
      calc (B i * ρ⁻¹ ^ i) * (M * (‖z‖ ^ i * ‖z‖ ^ (k + 1 - j)))
          = (ρ⁻¹ ^ i * ‖z‖ ^ i) * (B i * (M * ‖z‖ ^ (k + 1 - j))) := by ring
        _ ≤ 1 * (B i * (M * ‖z‖ ^ (k + 1 - j))) :=
            mul_le_mul_of_nonneg_right hratio
              (mul_nonneg (hB_nn i) (mul_nonneg hM (pow_nonneg (norm_nonneg z) _)))
        _ = B i * (M * ‖z‖ ^ (k + 1 - j)) := one_mul _
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (flatConjRadBump ρ) z‖ *
          ‖iteratedFDeriv ℝ (j - i) g z‖
        = (j.choose i : ℝ) * (‖iteratedFDeriv ℝ i (flatConjRadBump ρ) z‖ *
          ‖iteratedFDeriv ℝ (j - i) g z‖) := by ring
      _ ≤ (j.choose i : ℝ) * ((B i * ρ⁻¹ ^ i) * (M * ‖z‖ ^ (k + 1 - (j - i)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (hB_nn i) (pow_nonneg (inv_nonneg.mpr hρ.le) _)))
            (Nat.cast_nonneg _)
      _ ≤ (j.choose i : ℝ) * (B i * (M * ‖z‖ ^ (k + 1 - j))) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = (j.choose i : ℝ) * B i * (M * ‖z‖ ^ (k + 1 - j)) := by ring
  · have hzero_ext : ∀ y : E, ρ < ‖y‖ →
        iteratedFDeriv ℝ j (fun x ↦ flatConjRadBump ρ x • g x) y = 0 := fun y hy ↦ by
      have hev : (fun x ↦ flatConjRadBump ρ x • g x) =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
        rw [flatConjRadBump_eq_zero hρ hx.le, zero_smul]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]; simp
    have hcont : Continuous (iteratedFDeriv ℝ j (fun x ↦ flatConjRadBump ρ x • g x)) :=
      (((flatConj_contDiff_radBump (E := E) ρ).of_le (by exact_mod_cast le_top)).smul
        hcd).continuous_iteratedFDeriv (by exact_mod_cast hj)
    have hz_eq : iteratedFDeriv ℝ j (fun x ↦ flatConjRadBump ρ x • g x) z = 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hz) with hgt | heq
      · exact hzero_ext z hgt
      · have htend : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) • z) atTop (𝓝 z) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa using h1.smul_const z
        have hzero_seq : ∀ n : ℕ,
            iteratedFDeriv ℝ j (fun x ↦ flatConjRadBump ρ x • g x)
              ((1 + ((n : ℝ) + 1)⁻¹) • z) = 0 := fun n ↦ by
          refine hzero_ext _ ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ← heq]
          have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          nlinarith
        have htend0 : Tendsto (fun n : ℕ ↦ iteratedFDeriv ℝ j
            (fun x ↦ flatConjRadBump ρ x • g x) ((1 + ((n : ℝ) + 1)⁻¹) • z)) atTop (𝓝 0) := by
          simp_rw [hzero_seq]; exact tendsto_const_nhds
        exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend) htend0
    rw [hz_eq, norm_zero]
    have hC_nn : 0 ≤ C j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nn i)
    positivity

/-- Uniform $k$-flat derivative estimates and $C^k$-Carathéodory regularity for the sector
splitting $\overline{f}_\rho = f^+ + f^-$ of a $k$-flat perturbation
$\widehat{f} \in \mathcal{O}^{k+2}$ ($k \ge 1$). For every $0 < \rho \le 1$, all three maps
$\overline{f}_\rho, f^+, f^-$ belong to $\mathcal{O}^k$ and satisfy
$\le C_\pm(j) M \rho \|z\|^{k - j}$) for all $j \le k$ and a.e. $t$, with $C_\pm(j)$ depending ONLY
on $D$ and $k$ (NOT on $\rho, M, \widehat{f}$). -/
theorem FlatConjLyapEquiv.exists_sector_decomp_bounds (D : FlatConjLyapEquiv E) (k : ℕ) :
    ∃ Cbar Csec : ℕ → ℝ, (∀ j, 0 ≤ Cbar j) ∧ (∀ j, 0 ≤ Csec j) ∧
      ∀ {f_hat : ℝ → E → E} {M : ℝ}, 0 ≤ M →
        IsCaratheodoryContDiff (k + 2) f_hat →
        (∀ t : ℝ, f_hat t 0 = 0) →
        (∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j (f_hat t) x‖ ≤ M) →
        (∀ᵐ t ∂volume, ∀ j ≤ k, iteratedFDeriv ℝ j (f_hat t) 0 = 0) →
        ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
          (∀ x : E, AEStronglyMeasurable (fun t ↦ flatConjCutoff ρ f_hat t x) volume) ∧
          (∀ x : E, AEStronglyMeasurable (fun t ↦ D.fPlus ρ f_hat t x) volume) ∧
          (∀ x : E, AEStronglyMeasurable (fun t ↦ D.fMinus ρ f_hat t x) volume) ∧
          (∀ᵐ t ∂volume,
            ContDiff ℝ (k + 1 : ℕ) (flatConjCutoff ρ f_hat t) ∧
            ContDiff ℝ (k : ℕ) (D.fPlus ρ f_hat t) ∧
            ContDiff ℝ (k : ℕ) (D.fMinus ρ f_hat t) ∧
            (∀ j ≤ k + 1, ∀ z : E,
              ‖iteratedFDeriv ℝ j (flatConjCutoff ρ f_hat t) z‖ ≤
                Cbar j * M * ‖z‖ ^ (k + 1 - j)) ∧
            (∀ j ≤ k, ∀ z : E,
              ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) z‖ ≤ Csec j * M * ‖z‖ ^ (k + 1 - j)) ∧
            (∀ j ≤ k, ∀ z : E,
              ‖iteratedFDeriv ℝ j (D.fMinus ρ f_hat t) z‖ ≤ Csec j * M * ‖z‖ ^ (k + 1 - j)) ∧
            (∀ z : E, ‖flatConjCutoff ρ f_hat t z‖ ≤ Cbar 0 * M * ρ ^ k * ‖z‖) ∧
            (∀ j ≤ k, ∀ z : E,
              ‖iteratedFDeriv ℝ j (flatConjCutoff ρ f_hat t) z‖ ≤
                Cbar j * M * ρ * ‖z‖ ^ (k - j)) ∧
            (∀ j ≤ k, ∀ z : E,
              ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) z‖ ≤ Csec j * M * ρ * ‖z‖ ^ (k - j)) ∧
            (∀ j ≤ k, ∀ z : E,
              ‖iteratedFDeriv ℝ j (D.fMinus ρ f_hat t) z‖ ≤ Csec j * M * ρ * ‖z‖ ^ (k - j))) := by
  obtain ⟨Cbar, hCbar_nn, hCbar⟩ := flatConj_exists_cutoff_deriv_bound (E := E) k
  choose Cω hCω_nn hCω using fun i ↦ D.exists_norm_iteratedFDeriv_sectorOmega_le i
  let Csec : ℕ → ℝ := fun j ↦
    Cbar j + ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cω i * Cbar (j - i)
  have hCsec_nn : ∀ j, 0 ≤ Csec j := fun j ↦
    add_nonneg (hCbar_nn j) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCω_nn i)) (hCbar_nn _))
  refine ⟨Cbar, Csec, hCbar_nn, hCsec_nn, ?_⟩
  intro f_hat M hM hcar h0 hM_ae hflat_ae ρ hρ hρ1
  have hmeas_bar : ∀ x : E, AEStronglyMeasurable (fun t ↦ flatConjCutoff ρ f_hat t x) volume :=
    fun x ↦ (hcar.aestronglyMeasurable x).const_smul (flatConjRadBump ρ x)
  have hmeas_plus : ∀ x : E, AEStronglyMeasurable (fun t ↦ D.fPlus ρ f_hat t x) volume :=
    fun x ↦ (D.continuous_sectorOmega_apply x).aestronglyMeasurable.smul (hmeas_bar x)
  have hmeas_minus : ∀ x : E, AEStronglyMeasurable (fun t ↦ D.fMinus ρ f_hat t x) volume :=
    fun x ↦ (continuous_const.sub (D.continuous_sectorOmega_apply x)).aestronglyMeasurable.smul
      (hmeas_bar x)
  refine ⟨hmeas_bar, hmeas_plus, hmeas_minus, ?_⟩
  filter_upwards [hcar.ae_contDiff, hM_ae, hflat_ae] with t ht_cd ht_M ht_flat
  have ht_cd1 : ContDiff ℝ (k + 1 : ℕ) (f_hat t) :=
    ht_cd.of_le (by exact_mod_cast Nat.le_succ (k + 1))
  have hbar_cd : ContDiff ℝ (k + 1 : ℕ) (flatConjCutoff ρ f_hat t) :=
    ((flatConj_contDiff_radBump (E := E) ρ).of_le (by exact_mod_cast le_top)).smul ht_cd1
  have hbar_bd : ∀ j ≤ k + 1, ∀ z : E,
      ‖iteratedFDeriv ℝ j (flatConjCutoff ρ f_hat t) z‖ ≤ Cbar j * M * ‖z‖ ^ (k + 1 - j) :=
    fun j hj z ↦ hCbar hρ hM ht_cd1 (fun y ↦ ht_M y (k + 1) (Nat.le_succ _)) ht_flat j hj z
  have hopen_ne : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hplus_on : ContDiffOn ℝ (k : ℕ) (D.fPlus ρ f_hat t) {0}ᶜ :=
    ((D.contDiffOn_sectorOmega t).of_le (by exact_mod_cast le_top)).smul
      (hbar_cd.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn
  -- Sharp Leibniz bound on `{0}ᶜ` for `fPlus` (the sum alone, without the extra `Cbar j`).
  have hplus_sharp : ∀ j ≤ k, ∀ z : E, z ≠ 0 →
      ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) z‖ ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cω i * Cbar (j - i)) *
          M * ‖z‖ ^ (k + 1 - j) := by
    intro j hj z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hz_mem : z ∈ ({0}ᶜ : Set E) := hz
    have hsm := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (N := (k : ℕ))
      ((D.contDiffOn_sectorOmega t).of_le (by exact_mod_cast le_top))
      (hbar_cd.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn hopen_ne.uniqueDiffOn hz_mem
      (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_of_isOpen j hopen_ne hz_mem] at hsm
    refine hsm.trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range_succ_iff] at hi
    rw [iteratedFDerivWithin_of_isOpen i hopen_ne hz_mem,
      iteratedFDerivWithin_of_isOpen (j - i) hopen_ne hz_mem]
    have h1 : ‖iteratedFDeriv ℝ i (D.sectorOmega t) z‖ ≤ Cω i * ‖z‖ ^ (-(i : ℤ)) :=
      hCω i t z hz
    have h2 : ‖iteratedFDeriv ℝ (j - i) (flatConjCutoff ρ f_hat t) z‖ ≤
        Cbar (j - i) * M * ‖z‖ ^ (k + 1 - (j - i)) := hbar_bd (j - i) (by omega) z
    have hpow : ‖z‖ ^ (-(i : ℤ)) * ‖z‖ ^ (k + 1 - (j - i)) = ‖z‖ ^ (k + 1 - j) := by
      rw [zpow_neg, zpow_natCast,
        show k + 1 - (j - i) = i + (k + 1 - j) by omega, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero i hzn.ne'), one_mul]
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (D.sectorOmega t) z‖ *
          ‖iteratedFDeriv ℝ (j - i) (flatConjCutoff ρ f_hat t) z‖
        = (j.choose i : ℝ) * (‖iteratedFDeriv ℝ i (D.sectorOmega t) z‖ *
          ‖iteratedFDeriv ℝ (j - i) (flatConjCutoff ρ f_hat t) z‖) := by ring
      _ ≤ (j.choose i : ℝ) * ((Cω i * ‖z‖ ^ (-(i : ℤ))) *
          (Cbar (j - i) * M * ‖z‖ ^ (k + 1 - (j - i)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (hCω_nn i) (zpow_nonneg (norm_nonneg z) _)))
            (Nat.cast_nonneg _)
      _ = (j.choose i : ℝ) * Cω i * Cbar (j - i) * M *
          (‖z‖ ^ (-(i : ℤ)) * ‖z‖ ^ (k + 1 - (j - i))) := by ring
      _ = (j.choose i : ℝ) * Cω i * Cbar (j - i) * M * ‖z‖ ^ (k + 1 - j) := by rw [hpow]
  have hplus_nz_bd : ∀ j ≤ k, ∀ z : E, z ≠ 0 →
      ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) z‖ ≤ Csec j * M * ‖z‖ ^ (k + 1 - j) := by
    intro j hj z hz
    refine (hplus_sharp j hj z hz).trans ?_
    have hnonneg : 0 ≤ Cbar j * M * ‖z‖ ^ (k + 1 - j) :=
      mul_nonneg (mul_nonneg (hCbar_nn j) hM) (pow_nonneg (norm_nonneg z) _)
    dsimp only [Csec]; nlinarith
  have hplus_cd : ContDiff ℝ (k : ℕ) (D.fPlus ρ f_hat t) :=
    flatConj_contDiff_of_punctured k (by simp [FlatConjLyapEquiv.fPlus]) hplus_on
      fun j hj ↦ ⟨Csec j * M, mul_nonneg (hCsec_nn j) hM, hplus_nz_bd j hj⟩
  have hminus_eq : D.fMinus ρ f_hat t =
      fun z ↦ flatConjCutoff ρ f_hat t z - D.fPlus ρ f_hat t z := by
    ext z; exact eq_sub_of_add_eq' (D.fPlus_add_fMinus ρ f_hat t z)
  have hminus_cd : ContDiff ℝ (k : ℕ) (D.fMinus ρ f_hat t) := by
    rw [hminus_eq]
    exact (hbar_cd.of_le (by exact_mod_cast Nat.le_succ k)).sub hplus_cd
  have hplus_bd : ∀ j ≤ k, ∀ z : E,
      ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) z‖ ≤ Csec j * M * ‖z‖ ^ (k + 1 - j) := by
    intro j hj z
    rcases eq_or_ne z 0 with rfl | hz
    · by_cases hsub : Nontrivial E
      · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
        have hcont := hplus_cd.continuous_iteratedFDeriv (by exact_mod_cast hj)
        have hinv_t : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have htend_z : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • v₀) atTop (𝓝 (0 : E)) := by
          simpa only [zero_smul] using hinv_t.smul_const v₀
        have htend_n : Tendsto (fun n : ℕ ↦
            ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) (((n : ℝ) + 1)⁻¹ • v₀)‖)
            atTop (𝓝 ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) 0‖) :=
          (continuous_norm.comp hcont).continuousAt.tendsto.comp htend_z
        have hdom_tend : Tendsto (fun n : ℕ ↦
            Csec j * M * ‖((n : ℝ) + 1)⁻¹ • v₀‖ ^ (k + 1 - j)) atTop (𝓝 0) := by
          have hpow0 : (0 : ℝ) ^ (k + 1 - j) = 0 := zero_pow (by omega)
          have hcont_r : Continuous (fun y : E ↦ Csec j * M * ‖y‖ ^ (k + 1 - j)) := by fun_prop
          have h := hcont_r.continuousAt (x := (0 : E)) |>.tendsto.comp htend_z
          simpa only [Function.comp_def, norm_zero, hpow0, mul_zero] using h
        have hle_seq : ∀ n : ℕ,
            ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) (((n : ℝ) + 1)⁻¹ • v₀)‖ ≤
              Csec j * M * ‖((n : ℝ) + 1)⁻¹ • v₀‖ ^ (k + 1 - j) := fun n ↦
          hplus_nz_bd j hj _ (smul_ne_zero (inv_ne_zero (by positivity)) hv₀)
        have hle0 : ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) 0‖ ≤ 0 :=
          le_of_tendsto_of_tendsto htend_n hdom_tend (Eventually.of_forall hle_seq)
        exact hle0.trans (mul_nonneg (mul_nonneg (hCsec_nn j) hM) (pow_nonneg (norm_nonneg _) _))
      · rw [not_nontrivial_iff_subsingleton] at hsub
        have hfun0 : D.fPlus ρ f_hat t = fun _ ↦ (0 : E) := by
          ext y; exact Subsingleton.elim _ _
        rw [hfun0]; simp only [iteratedFDeriv_fun_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (hCsec_nn j) hM) (pow_nonneg le_rfl _)
    · exact hplus_nz_bd j hj z hz
  have hminus_bd : ∀ j ≤ k, ∀ z : E,
      ‖iteratedFDeriv ℝ j (D.fMinus ρ f_hat t) z‖ ≤ Csec j * M * ‖z‖ ^ (k + 1 - j) := by
    intro j hj z
    rw [hminus_eq]
    have hsub_fd :
        iteratedFDeriv ℝ j (fun y ↦ flatConjCutoff ρ f_hat t y - D.fPlus ρ f_hat t y) z =
        iteratedFDeriv ℝ j (flatConjCutoff ρ f_hat t) z -
          iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) z :=
      iteratedFDeriv_sub_apply
        ((hbar_cd.contDiffAt.of_le (by exact_mod_cast (hj.trans (Nat.le_succ k)))))
        (hplus_cd.contDiffAt.of_le (by exact_mod_cast hj))
    rw [hsub_fd]
    rcases eq_or_ne z 0 with rfl | hz
    · have h1 := hbar_bd j (hj.trans (Nat.le_succ k)) 0
      have h2 := hplus_bd j hj 0
      rw [norm_zero, zero_pow (by omega), mul_zero] at h1 h2 ⊢
      have h1' : ‖iteratedFDeriv ℝ j (flatConjCutoff ρ f_hat t) 0‖ = 0 :=
        le_antisymm h1 (norm_nonneg _)
      have h2' : ‖iteratedFDeriv ℝ j (D.fPlus ρ f_hat t) 0‖ = 0 :=
        le_antisymm h2 (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by rw [h1', h2', add_zero])
    · refine (norm_sub_le _ _).trans ?_
      have h1 := hbar_bd j (hj.trans (Nat.le_succ k)) z
      have h2 := hplus_sharp j hj z hz
      dsimp only [Csec]; nlinarith
  have hvanish_deriv : ∀ {g : E → E} {m : ℕ}, ContDiff ℝ (m : ℕ) g →
      (∀ y : E, ρ ≤ ‖y‖ → g y = 0) → ∀ j ≤ m, ∀ z : E, ρ ≤ ‖z‖ →
        iteratedFDeriv ℝ j g z = 0 := by
    intro g m hgcd hg0 j hj z hz
    have hzero_ext : ∀ y : E, ρ < ‖y‖ → iteratedFDeriv ℝ j g y = 0 := fun y hy ↦ by
      have hev : g =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
        exact hg0 x hx.le
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]; simp
    rcases lt_or_eq_of_le hz with hgt | heq
    · exact hzero_ext z hgt
    · have htend : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) • z) atTop (𝓝 z) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using h1.smul_const z
      have hzero_seq : ∀ n : ℕ, iteratedFDeriv ℝ j g ((1 + ((n : ℝ) + 1)⁻¹) • z) = 0 := fun n ↦ by
        refine hzero_ext _ ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← heq]
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        nlinarith
      have htend0 : Tendsto (fun n : ℕ ↦ iteratedFDeriv ℝ j g ((1 + ((n : ℝ) + 1)⁻¹) • z))
          atTop (𝓝 0) := by simp_rw [hzero_seq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique
        ((hgcd.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousAt.tendsto.comp htend)
        htend0
  have hrho_factor : ∀ {g : E → E} {m : ℕ} {Cg : ℕ → ℝ}, (∀ j, 0 ≤ Cg j) → ContDiff ℝ (m : ℕ) g →
      (∀ y : E, ρ ≤ ‖y‖ → g y = 0) →
      (∀ j ≤ m, ∀ z : E, ‖iteratedFDeriv ℝ j g z‖ ≤ Cg j * M * ‖z‖ ^ (k + 1 - j)) →
      ∀ j ≤ min m k, ∀ z : E, ‖iteratedFDeriv ℝ j g z‖ ≤ Cg j * M * ρ * ‖z‖ ^ (k - j) := by
    intro g m Cg hCg_nn hgcd hg0 hgb j hj z
    by_cases hz : ‖z‖ < ρ
    · calc ‖iteratedFDeriv ℝ j g z‖
          ≤ Cg j * M * ‖z‖ ^ (k + 1 - j) := hgb j (hj.trans (min_le_left _ _)) z
        _ = Cg j * M * (‖z‖ * ‖z‖ ^ (k - j)) := by
            congr 1; rw [← pow_succ']; congr 1; have := hj.trans (min_le_right _ _); omega
        _ ≤ Cg j * M * (ρ * ‖z‖ ^ (k - j)) := by
            have := hCg_nn j; gcongr
        _ = Cg j * M * ρ * ‖z‖ ^ (k - j) := by ring
    · rw [hvanish_deriv hgcd hg0 j (hj.trans (min_le_left _ _)) z (not_lt.mp hz), norm_zero]
      have := hCg_nn j; positivity
  refine ⟨hbar_cd, hplus_cd, hminus_cd, hbar_bd, hplus_bd, hminus_bd, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : ‖z‖ < ρ
    · have h0b := hbar_bd 0 (Nat.zero_le _) z
      rw [norm_iteratedFDeriv_zero, Nat.sub_zero, pow_succ] at h0b
      calc ‖flatConjCutoff ρ f_hat t z‖
          ≤ Cbar 0 * M * (‖z‖ ^ k * ‖z‖) := h0b
        _ ≤ Cbar 0 * M * (ρ ^ k * ‖z‖) := by
            have := hCbar_nn 0; gcongr
        _ = Cbar 0 * M * ρ ^ k * ‖z‖ := by ring
    · rw [flatConjCutoff_eq_zero_of_le_norm hρ (not_lt.mp hz), norm_zero]
      have := hCbar_nn 0; positivity
  · intro j hj z
    exact hrho_factor hCbar_nn hbar_cd (fun y hy ↦ flatConjCutoff_eq_zero_of_le_norm hρ hy)
      hbar_bd j (le_min (hj.trans (Nat.le_succ k)) hj) z
  · intro j hj z
    exact hrho_factor hCsec_nn hplus_cd (fun y hy ↦ D.fPlus_eq_zero_of_le_norm hρ f_hat t hy)
      hplus_bd j (le_min hj hj) z
  · intro j hj z
    exact hrho_factor hCsec_nn hminus_cd (fun y hy ↦ D.fMinus_eq_zero_of_le_norm hρ f_hat t hy)
      hminus_bd j (le_min hj hj) z

end SectorDecomp

end Dynamics
