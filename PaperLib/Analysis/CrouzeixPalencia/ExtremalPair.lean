module

public import PaperLib.Analysis.CrouzeixPalencia.SpectralConstant

import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Crouzeix–Bickel Extremal Pairs on Convex Domains

Building on `PaperLib.Analysis.CrouzeixPalencia.SpectralConstant`, this module proves the
Crouzeix–Bickel extremal pair theorem for finite complex matrices on bounded convex planar domains,
together with the sharp `Fin 2` nilpotent witness on the closed unit disk:

1. **Finite-step Schur–Pick Blaschke replacement**: via Carathéodory boundary correspondence on
   convex Jordan domains and Montel normal-family selection, an optimizing sequence in
   $\mathcal{A}(D)$ is replaced on $\mathrm{spec}(B)$ by a unimodular boundary function
   $b \in \mathcal{A}(\mathbb{D})$ agreeing with the normal limit at `B = φ(A)` via
   Cayley–Hamilton.
2. **Möbius perturbation orthogonality**: any extremal $f \in \mathcal{A}(D)$ attaining
   $\|f(A) x\|_2 = \mathcal{M}_{\overline{D}}(A)$ at a unit vector $x$ satisfies
   $\langle f(A) x, x \rangle = 0$.
3. **Crouzeix–Bickel extremal pair theorem**:
   `Matrix.exists_extremal_pair_of_one_lt_optimalSpectralConst`, proved in Lean with standard
   axioms.
4. **Concrete `Fin 2` witness**: `Matrix.optimalSpectralConst_closure_ball_single_fin_two`,
   establishing $\mathcal{M}_{\overline{\mathbb{D}}}([[0, 2], [0, 0]]) = 2$.

## Main declarations

- `Matrix.exists_extremal_pair_of_one_lt_optimalSpectralConst`.
- `Matrix.optimalSpectralConst_closure_ball_single_fin_two`.

## References

* Mohamed Amine Aouichaoui, Ryan O'Loughlin, *Sharp spectral constants for scaled $q$-numerical
  ranges*, arXiv:2608.09866 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Polynomial

namespace Matrix

open PaperLib.Matrix

section SchurPickAndExtremalPair

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_moebius_le_one_of_norm_le_one {w c : ℂ} (hw : ‖w‖ ≤ 1) (hc : ‖c‖ < 1) :
    ‖(w - c) / (1 - starRingEnd ℂ c * w)‖ ≤ 1 := by
  have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw hc
  rw [norm_div, div_le_one hden]
  refine (sq_le_sq₀ (norm_nonneg _) hden.le).mp ?_
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w c
  linarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := 2) (norm_nonneg w) hw))
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hc).le]

private lemma norm_moebius_eq_one_of_norm_eq_one {w c : ℂ} (hw : ‖w‖ = 1) (hc : ‖c‖ < 1) :
    ‖(w - c) / (1 - starRingEnd ℂ c * w)‖ = 1 := by
  have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw.le hc
  rw [norm_div, div_eq_one_iff_eq hden.ne']
  refine (sq_eq_sq₀ (norm_nonneg _) hden.le).mp ?_
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w c
  rw [hw, one_pow, sub_self, zero_mul] at hid; linarith

private lemma exists_schur_quotient {a : ℂ} (ha_norm : ‖a‖ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hh_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 1)
    (hc_lt : ‖h a‖ < 1) :
    let c := h a; let F : ℂ → ℂ := fun z ↦ (h z - c) / (1 - starRingEnd ℂ c * h z)
    let h₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope F a z
    DifferentiableOn ℂ F (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1) ∧
      DifferentiableOn ℂ h₁ (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖h₁ z‖ ≤ 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ((z - a) / (1 - starRingEnd ℂ a * z)) * h₁ z = F z := by
  intro c F h₁; have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha_norm
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) := (hh.sub (differentiableOn_const c)).div
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hh))
    fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hh_le z hz) hc_lt
  have hF_le : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1 :=
    fun z hz ↦ norm_moebius_le_one_of_norm_le_one (hh_le z hz) hc_lt
  have hFa : F a = 0 := by simp [F, c]
  have hh₁_diff : DifferentiableOn ℂ h₁ (ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).mul
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha_ball)).mpr hF_diff)
  have hF_eq_h₁ : ∀ z ∈ ball (0 : ℂ) 1,
      ((z - a) / (1 - starRingEnd ℂ a * z)) * h₁ z = F z := fun z hz ↦ by
    have hden_a := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz ha_ball
    have hslope := sub_smul_dslope F a z; rw [smul_eq_mul, hFa, sub_zero] at hslope
    dsimp only [h₁]
    rw [div_mul_eq_mul_div, mul_comm (1 - starRingEnd ℂ a * z), ← mul_assoc,
      mul_div_cancel_right₀ _ hden_a, hslope]
  have hF_schwarz : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ := by
    intro z hz; let G : ℂ → ℂ := fun ξ ↦ F ((ξ - (-a)) / (1 - starRingEnd ℂ (-a) * ξ))
    have ha_neg : ‖-a‖ < 1 := by simpa using ha_norm
    rw [← congrArg F (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_norm hz)]
    exact Complex.norm_le_norm_of_mapsTo_ball
      (hF_diff.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_neg)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg))
      (fun ξ hξ ↦ mem_closedBall_zero_iff.mpr
        (hF_le _ (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hξ)))
      (by simp [hFa])
      (mem_ball_zero_iff.mp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_norm hz))
  have hh₁_ne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ a → ‖h₁ z‖ ≤ 1 := fun z hz hza ↦ by
    have hm_pos : 0 < ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ := norm_pos_iff.mpr
      (div_ne_zero (sub_ne_zero.mpr hza) (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz ha_ball))
    have h1 := hF_schwarz z hz; rw [← hF_eq_h₁ z hz, norm_mul] at h1
    exact le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) hm_pos
  refine ⟨hF_diff, hF_le, hh₁_diff, fun z hz ↦ ?_, hF_eq_h₁⟩
  by_cases hza : z = a
  · subst hza; let u : ℕ → ℂ := fun k ↦ z + (((1 - ‖z‖) / ((k : ℝ) + 2) : ℝ) : ℂ)
    have hu_tend : Tendsto u atTop (𝓝 z) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 - ‖z‖) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 1 - ‖z‖)).mul
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      simpa [u] using tendsto_const_nhds.add
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv)
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
      ((hh₁_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp hu_tend))
      (Eventually.of_forall fun k ↦ hh₁_ne (u k) ?_ ?_)
    · have hk_pos : (0 : ℝ) < (1 - ‖z‖) / ((k : ℝ) + 2) :=
        div_pos (sub_pos.mpr ha_norm) (by positivity)
      have hk_le : (1 - ‖z‖) / ((k : ℝ) + 2) ≤ (1 - ‖z‖) / 2 :=
        div_le_div_of_nonneg_left (sub_pos.mpr ha_norm).le (by norm_num) (by linarith)
      rw [mem_ball_zero_iff]
      calc ‖u k‖ ≤ ‖z‖ + (1 - ‖z‖) / ((k : ℝ) + 2) :=
              (norm_add_le _ _).trans_eq (by rw [Complex.norm_of_nonneg hk_pos.le])
        _ < 1 := by linarith
    · intro heq
      have h0 : (1 - ‖z‖) / ((k : ℝ) + 2) = 0 := by
        exact_mod_cast (show (((1 - ‖z‖) / ((k : ℝ) + 2) : ℝ) : ℂ) = 0 by linear_combination heq)
      linarith [div_pos (sub_pos.mpr ha_norm) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  · exact hh₁_ne z hz hza

private lemma exists_diffContOnCl_sphere_norm_one_sub_eq_prod_mul (L : List ℂ)
    (hL : ∀ a ∈ L, ‖a‖ < 1) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 1) :
    ∃ (b q : ℂ → ℂ), DiffContOnCl ℂ b (ball 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖b z‖ ≤ 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, ‖b z‖ = 1) ∧
      DifferentiableOn ℂ q (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, h z - b z = (L.map fun a ↦ z - a).prod * q z := by
  induction L generalizing h with
  | nil =>
    exact ⟨fun _ ↦ 1, fun z ↦ h z - 1, diffContOnCl_const, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, hh.sub (differentiableOn_const 1), fun z _ ↦ by simp⟩
  | cons a as ih =>
    have ha_norm : ‖a‖ < 1 := hL a List.mem_cons_self
    have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha_norm
    set c : ℂ := h a; have hc_le : ‖c‖ ≤ 1 := hh_le a ha_ball
    rcases hc_le.eq_or_lt with hc1 | hc_lt
    · have hconst : EqOn h (Function.const ℂ c) (ball 0 1) :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
          isOpen_ball hh ha_ball fun z hz ↦ by
            change ‖h z‖ ≤ ‖h a‖; rw [show ‖h a‖ = ‖c‖ from rfl, hc1]; exact hh_le z hz
      exact ⟨fun _ ↦ c, fun _ ↦ 0, diffContOnCl_const, fun _ _ ↦ hc_le,
        fun _ _ ↦ hc1, differentiableOn_const 0, fun z hz ↦ by simp [hconst hz]⟩
    · obtain ⟨hF_diff, hF_le, hh₁_diff, hh₁_le, hF_eq_h₁⟩ :=
        exists_schur_quotient ha_norm hh hh_le hc_lt
      let F : ℂ → ℂ := fun z ↦ (h z - c) / (1 - starRingEnd ℂ c * h z)
      let h₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope F a z
      obtain ⟨b₁, q₁, hb₁_dc, hb₁_le, hb₁_sph, hq₁_diff, hq₁_eq⟩ :=
        ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) hh₁_diff hh₁_le
      let B₁ : ℂ → ℂ := fun z ↦ ((z - a) / (1 - starRingEnd ℂ a * z)) * b₁ z
      have hm_den : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ a * z ≠ 0 := fun z hz ↦
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hz) ha_norm
      have hb₁_cont : ContinuousOn b₁ (closedBall 0 1) := by
        simpa [closure_ball (0 : ℂ) one_ne_zero] using hb₁_dc.continuousOn
      have hB₁_diff : DifferentiableOn ℂ B₁ (ball 0 1) :=
        (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_norm).mul
          hb₁_dc.differentiableOn
      have hB₁_cont : ContinuousOn B₁ (closedBall 0 1) :=
        ((continuousOn_id.sub continuousOn_const).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hm_den).mul hb₁_cont
      have hB₁_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖B₁ z‖ ≤ 1 := fun z hz ↦ by
        rw [norm_mul]
        exact (mul_le_mul (norm_moebius_le_one_of_norm_le_one
          (mem_closedBall_zero_iff.mp hz) ha_norm) (hb₁_le z hz) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
      have hB₁_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖B₁ z‖ = 1 := fun z hz ↦ by
        rw [norm_mul, norm_moebius_eq_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hz) ha_norm,
          hb₁_sph z hz, mul_one]
      let b : ℂ → ℂ := fun z ↦ (B₁ z - (-c)) / (1 - starRingEnd ℂ (-c) * B₁ z)
      have hb_den : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ (-c) * B₁ z ≠ 0 := fun z hz ↦
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hB₁_le z hz)
          (by simpa using hc_lt)
      have hb_cont : ContinuousOn b (closure (ball 0 1)) := by
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact (hB₁_cont.sub continuousOn_const).div
          (continuousOn_const.sub (continuousOn_const.mul hB₁_cont)) hb_den
      have hb_dc : DiffContOnCl ℂ b (ball 0 1) :=
        ⟨(hB₁_diff.sub (differentiableOn_const _)).div
          ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hB₁_diff))
          fun z hz ↦ hb_den z (ball_subset_closedBall hz), hb_cont⟩
      have hF_den2 : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ (-c) * F z ≠ 0 := fun z hz ↦
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hF_le z hz)
          (by simpa using hc_lt)
      let q : ℂ → ℂ := fun z ↦ ((1 - starRingEnd ℂ (-c) * (-c)) * q₁ z) /
        ((1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ (-c) * F z) *
          (1 - starRingEnd ℂ (-c) * B₁ z))
      have hq_diff : DifferentiableOn ℂ q (ball 0 1) :=
        ((differentiableOn_const _).mul hq₁_diff).div
          ((((differentiableOn_const 1).sub ((differentiableOn_const _).mul
            differentiableOn_id)).mul ((differentiableOn_const 1).sub
            ((differentiableOn_const _).mul hF_diff))).mul ((differentiableOn_const 1).sub
            ((differentiableOn_const _).mul hB₁_diff)))
          fun z hz ↦ mul_ne_zero (mul_ne_zero (hm_den z (ball_subset_closedBall hz)) (hF_den2 z hz))
            (hb_den z (ball_subset_closedBall hz))
      refine ⟨b, q, hb_dc,
        fun z hz ↦ norm_moebius_le_one_of_norm_le_one (hB₁_le z hz) (by simpa using hc_lt),
        fun z hz ↦ norm_moebius_eq_one_of_norm_eq_one (hB₁_sph z hz) (by simpa using hc_lt),
        hq_diff, fun z hz ↦ ?_⟩
      have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hh_le z hz) hc_lt
      have hden' : 1 - h z * starRingEnd ℂ c ≠ 0 := by simpa [mul_comm] using hden
      have hnormc := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hc_lt.le hc_lt
      have hnormc' : 1 - c * starRingEnd ℂ c ≠ 0 := by simpa [mul_comm] using hnormc
      have hh_inv : h z = (F z - (-c)) / (1 - starRingEnd ℂ (-c) * F z) := by
        have hden₂ : 1 - starRingEnd ℂ (-c) * F z = (1 - starRingEnd ℂ c * c) /
            (1 - starRingEnd ℂ c * h z) := by
          dsimp only [F]; rw [map_neg, neg_mul, sub_neg_eq_add]; field_simp [hden]; ring
        rw [hden₂]; dsimp only [F]; rw [sub_neg_eq_add]
        field_simp [hden, hden', hnormc, hnormc']; ring
      have hsub_m := TauCeti.unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula (-c)
        (hF_den2 z hz) (hb_den z (ball_subset_closedBall hz))
      rw [← hh_inv] at hsub_m
      have hFB : F z - B₁ z = ((z - a) / (1 - starRingEnd ℂ a * z)) * (h₁ z - b₁ z) := by
        dsimp only [B₁]; rw [mul_sub, hF_eq_h₁ z hz]
      rw [hsub_m, hFB, hq₁_eq z hz]; simp only [List.map_cons, List.prod_cons, q]
      have h1 := hm_den z (ball_subset_closedBall hz)
      have h2 := hF_den2 z hz; have h3 := hb_den z (ball_subset_closedBall hz)
      field_simp [h1, h2, h3]

private lemma exists_unit_norm_toEuclideanLin_eq_l2_opNorm [Nontrivial n] (F : Matrix n n ℂ) :
    ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ‖F.toEuclideanLin x‖ = ‖F‖ := by
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) F
  have hsph_ne : (sphere (0 : EuclideanSpace ℂ n) 1).Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty n); exact ⟨EuclideanSpace.single i (1 : ℂ), by simp⟩
  obtain ⟨x, hx_sph, hx_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMaxOn
    hsph_ne T.continuous.norm.continuousOn
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  refine ⟨x, hx1, le_antisymm
    ((T.le_opNorm x).trans_eq (by rw [l2_opNorm_toEuclideanCLM, hx1, mul_one])) ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : EuclideanSpace ℂ n := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hu1 : u ∈ sphere (0 : EuclideanSpace ℂ n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']
    have hu_le : ‖T u‖ ≤ ‖T x‖ := hx_max hu1
    rw [map_smul T, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_le_iff₀ hy_pos, mul_comm] at hu_le
    exact hu_le

private lemma mobius_perturbation_re_le_zero {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ}
    (hAD : spectrum ℂ A ⊆ D) {f : ℂ → ℂ} (hf_dc : DiffContOnCl ℂ f D)
    (hf_le : ∀ z ∈ closure D, ‖f z‖ ≤ 1) {M : ℝ}
    (hM_eq : M = optimalSpectralConst (closure D) A) (hM_pos : 0 < M)
    {x : EuclideanSpace ℂ n} (hx1 : ‖x‖ = 1)
    (hFx : ‖(holoCalc D f A).toEuclideanLin x‖ = M) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    RCLike.re ⟪(holoCalc D f A).toEuclideanLin x,
      ((starRingEnd ℂ ζ • (holoCalc D f A ^ 2) - ζ • 1).toEuclideanLin x)⟫_ℂ ≤ 0 := by
  let F : Matrix n n ℂ := holoCalc D f A
  let G : Matrix n n ℂ := starRingEnd ℂ ζ • (F ^ 2) - ζ • 1
  let v : EuclideanSpace ℂ n := F.toEuclideanLin x; let w : EuclideanSpace ℂ n := G.toEuclideanLin x
  have hG_calc : holoCalc D (fun z ↦ starRingEnd ℂ ζ * f z ^ 2 - ζ) A = G := by
    rw [holoCalc_sub hD_open hAD ((hf_dc.differentiableOn.fun_pow 2).const_mul _)
        (differentiableOn_const ζ), holoCalc_smul,
      holoCalc_fun_pow hD_open hAD hf_dc.differentiableOn 2, holoCalc_const ζ hD_open hAD]
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      2 * RCLike.re ⟪v, w⟫_ℂ ≤ t * (2 * ‖v‖ * (4 * M) + (‖w‖ + 4 * M) ^ 2) := by
    intro t ht_pos ht_le
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le (by norm_num)
    have htz_norm : ‖(t : ℂ) * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ht_pos.le, hζ, mul_one]; exact ht_lt1
    let den : ℂ → ℂ := fun z ↦ 1 - (t : ℂ) * starRingEnd ℂ ζ * f z
    have hden_ne : ∀ z ∈ closure D, den z ≠ 0 := fun z hz ↦ by
      simpa [den, map_mul, mul_assoc] using
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hf_le z hz) htz_norm
    let ft : ℂ → ℂ := fun z ↦ (f z - (t : ℂ) * ζ) / den z
    let rt : ℂ → ℂ := fun z ↦ (starRingEnd ℂ ζ * f z * (starRingEnd ℂ ζ * f z ^ 2 - ζ)) / den z
    have hden_diff : DifferentiableOn ℂ den D :=
      (differentiableOn_const 1).sub ((differentiableOn_const _).mul hf_dc.differentiableOn)
    have hden_cont : ContinuousOn den (closure D) :=
      continuousOn_const.sub (continuousOn_const.mul hf_dc.continuousOn)
    have hft_dc : DiffContOnCl ℂ ft D :=
      ⟨(hf_dc.differentiableOn.sub (differentiableOn_const _)).div hden_diff
        (fun z hz ↦ hden_ne z (subset_closure hz)),
        (hf_dc.continuousOn.sub continuousOn_const).div hden_cont hden_ne⟩
    have hrt_dc : DiffContOnCl ℂ rt D :=
      ⟨(((differentiableOn_const _).mul hf_dc.differentiableOn).mul
        (((differentiableOn_const _).mul (hf_dc.differentiableOn.fun_pow 2)).sub
          (differentiableOn_const _))).div hden_diff (fun z hz ↦ hden_ne z (subset_closure hz)),
        ((continuousOn_const.mul hf_dc.continuousOn).mul
          ((continuousOn_const.mul (hf_dc.continuousOn.pow 2)).sub continuousOn_const)).div
          hden_cont hden_ne⟩
    have hft_le : Complex.uniformNormOn ft (closure D) ≤ 1 :=
      Complex.uniformNormOn_le_of_forall_le zero_le_one fun z hz ↦ by
        simpa [ft, den, map_mul, mul_assoc] using
          norm_moebius_le_one_of_norm_le_one (hf_le z hz) htz_norm
    have hrt_le4 : Complex.uniformNormOn rt (closure D) ≤ 4 :=
      Complex.uniformNormOn_le_of_forall_le (by norm_num) fun z hz ↦ by
        have hden_lb : (1 / 2 : ℝ) ≤ ‖den z‖ := by
          have htri := norm_sub_le (den z) (-((t : ℂ) * starRingEnd ℂ ζ * f z))
          have hsub : den z - (-((t : ℂ) * starRingEnd ℂ ζ * f z)) = 1 := by dsimp [den]; ring
          rw [hsub, norm_one, norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg ht_pos.le,
            norm_conj, hζ, mul_one] at htri
          nlinarith [hf_le z hz]
        have h1 : ‖starRingEnd ℂ ζ * f z‖ ≤ 1 := by
          rw [norm_mul, norm_conj, hζ, one_mul]; exact hf_le z hz
        have hfz_sq : ‖f z‖ ^ 2 ≤ 1 := by nlinarith [hf_le z hz, norm_nonneg (f z)]
        have h2 : ‖starRingEnd ℂ ζ * f z ^ 2 - ζ‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_mul, norm_conj, hζ, one_mul, norm_pow]; linarith)
        have hnum : ‖starRingEnd ℂ ζ * f z * (starRingEnd ℂ ζ * f z ^ 2 - ζ)‖ ≤ 2 := by
          rw [norm_mul]; exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
        dsimp only [rt]; rw [norm_div]
        exact (div_le_div₀ zero_le_two hnum (by norm_num) hden_lb).trans (by norm_num)
    let Rt : Matrix n n ℂ := holoCalc D rt A
    have hRt_norm : ‖Rt‖ ≤ 4 * M :=
      (norm_holoCalc_le_optimalSpectralConst_closure hD_open hD_conv hD_bdd hAD hrt_dc).trans
        (by rw [← hM_eq]; exact (mul_le_mul_of_nonneg_left hrt_le4 hM_pos.le).trans_eq (by ring))
    have hft_id : Set.EqOn ft (fun z ↦
        f z + (t : ℂ) * (starRingEnd ℂ ζ * f z ^ 2 - ζ) + (t : ℂ) ^ 2 * rt z) D := fun z hz ↦ by
      have hd0 := hden_ne z (subset_closure hz); dsimp only [ft, rt]
      rw [div_eq_iff hd0, add_mul, add_mul, mul_assoc ((t : ℂ) ^ 2), div_mul_cancel₀ _ hd0]
      dsimp only [den]; ring
    have hft_calc : holoCalc D ft A = F + (t : ℂ) • G + (t : ℂ) ^ 2 • Rt := by
      have h1 : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ ζ * f z ^ 2 - ζ) D :=
        ((hf_dc.differentiableOn.fun_pow 2).const_mul _).sub (differentiableOn_const _)
      rw [holoCalc_congr hD_open hAD hft_id,
        holoCalc_add hD_open hAD (hf_dc.differentiableOn.fun_add (h1.const_mul (t : ℂ)))
          (hrt_dc.differentiableOn.const_mul ((t : ℂ) ^ 2)),
        holoCalc_add hD_open hAD hf_dc.differentiableOn (h1.const_mul (t : ℂ)),
        holoCalc_smul, holoCalc_smul, hG_calc]
    let e := Rt.toEuclideanLin x; let u := w + (t : ℂ) • e
    have he_norm : ‖e‖ ≤ 4 * M :=
      ((toEuclideanCLM (n := n) (𝕜 := ℂ) Rt).le_opNorm x).trans
        (by rw [l2_opNorm_toEuclideanCLM, hx1, mul_one]; exact hRt_norm)
    have hu_norm : ‖u‖ ≤ ‖w‖ + 4 * M :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, Complex.norm_of_nonneg ht_pos.le]
        linarith [mul_le_mul ht_lt1.le he_norm (norm_nonneg _) zero_le_one])
    have hvec_eq : (holoCalc D ft A).toEuclideanLin x = v + (t : ℂ) • u := by
      rw [hft_calc]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        v, w, e, u]; rw [smul_add, smul_smul, sq, add_assoc]
    have hvec_le : ‖v + (t : ℂ) • u‖ ≤ M := by
      rw [← hvec_eq]
      refine ((toEuclideanCLM (n := n) (𝕜 := ℂ) (holoCalc D ft A)).le_opNorm x).trans ?_
      rw [l2_opNorm_toEuclideanCLM, hx1, mul_one]
      exact (norm_holoCalc_le_optimalSpectralConst_closure hD_open hD_conv hD_bdd hAD hft_dc).trans
        (by rw [← hM_eq]; exact (mul_le_mul_of_nonneg_left hft_le hM_pos.le).trans_eq (mul_one M))
    have hsq_le : ‖v + (t : ℂ) • u‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (v + (t : ℂ) • u)]
    have hvu : ⟪v, u⟫_ℂ = ⟪v, w⟫_ℂ + (t : ℂ) * ⟪v, e⟫_ℂ := by
      dsimp only [u]; rw [inner_add_right, inner_smul_right (𝕜 := ℂ)]
    rw [@norm_add_sq ℂ (EuclideanSpace ℂ n) _ _ _, hFx, norm_smul,
      Complex.norm_of_nonneg ht_pos.le, inner_smul_right (𝕜 := ℂ), hvu] at hsq_le
    have hre_tu : RCLike.re ((t : ℂ) * (⟪v, w⟫_ℂ + (t : ℂ) * ⟪v, e⟫_ℂ)) =
        t * RCLike.re ⟪v, w⟫_ℂ + t ^ 2 * RCLike.re ⟪v, e⟫_ℂ := by simp [mul_add]; ring
    rw [hre_tu] at hsq_le
    have hle_t : 2 * RCLike.re ⟪v, w⟫_ℂ ≤ t * (-2 * RCLike.re ⟪v, e⟫_ℂ - ‖u‖ ^ 2) :=
      le_of_mul_le_mul_left (by linarith) ht_pos
    have hre_abs : -2 * RCLike.re ⟪v, e⟫_ℂ ≤ 2 * ‖v‖ * (4 * M) := by
      have h1 : |RCLike.re ⟪v, e⟫_ℂ| ≤ ‖⟪v, e⟫_ℂ‖ := Complex.abs_re_le_norm _
      have h2 := (norm_inner_le_norm (𝕜 := ℂ) v e).trans
        (mul_le_mul_of_nonneg_left he_norm (norm_nonneg _))
      linarith [neg_le_abs (RCLike.re ⟪v, e⟫_ℂ)]
    have hu_sq : -‖u‖ ^ 2 ≤ (‖w‖ + 4 * M) ^ 2 := by
      nlinarith [sq_nonneg ‖u‖, sq_nonneg (‖w‖ + 4 * M)]
    exact hle_t.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖u‖]) ht_pos.le)
  have hle_all : ∀ ε > 0, 2 * RCLike.re ⟪v, w⟫_ℂ ≤ ε := fun ε hε ↦ by
    set K₀ : ℝ := 2 * ‖v‖ * (4 * M) + (‖w‖ + 4 * M) ^ 2
    have htK : min (1 / 2) (ε / (K₀ + 1)) * K₀ ≤ ε := by
      calc min (1 / 2) (ε / (K₀ + 1)) * K₀
          ≤ (ε / (K₀ + 1)) * K₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε * (K₀ / (K₀ + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
            hε.le
        _ = ε := mul_one ε
    exact (hstep (min (1 / 2) (ε / (K₀ + 1))) (lt_min (by norm_num) (by positivity))
      (min_le_left _ _)).trans htK
  by_contra hgt; push Not at hgt; linarith [hle_all (RCLike.re ⟪v, w⟫_ℂ) hgt]

private lemma inner_toEuclideanLin_eq_zero_of_mobius_extremal {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ}
    (hAD : spectrum ℂ A ⊆ D) {f : ℂ → ℂ} (hf_dc : DiffContOnCl ℂ f D)
    (hf_le : ∀ z ∈ closure D, ‖f z‖ ≤ 1) {M : ℝ}
    (hM_eq : M = optimalSpectralConst (closure D) A) (hM_gt : 1 < M)
    {x : EuclideanSpace ℂ n} (hx1 : ‖x‖ = 1)
    (hFx : ‖(holoCalc D f A).toEuclideanLin x‖ = M) :
    ⟪(holoCalc D f A).toEuclideanLin x, x⟫_ℂ = 0 := by
  have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt
  let F : Matrix n n ℂ := holoCalc D f A
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := toEuclideanCLM (n := n) (𝕜 := ℂ) F
  let v : EuclideanSpace ℂ n := F.toEuclideanLin x
  have hT_norm : ‖T‖ = M := by
    rw [l2_opNorm_toEuclideanCLM]
    have h1 : M ≤ ‖F‖ := by
      have := T.le_opNorm x; change ‖v‖ ≤ ‖T‖ * ‖x‖ at this
      rwa [hFx, hx1, mul_one, l2_opNorm_toEuclideanCLM] at this
    have h2 : ‖F‖ ≤ M :=
      (norm_holoCalc_le_optimalSpectralConst_closure hD_open hD_conv hD_bdd hAD hf_dc).trans
        (by rw [← hM_eq]; exact (mul_le_mul_of_nonneg_left
          (Complex.uniformNormOn_le_of_forall_le zero_le_one hf_le) hM_pos.le).trans_eq (mul_one M))
    exact le_antisymm h2 h1
  have hTadj_eq : T.adjoint v = ((M ^ 2 : ℝ) : ℂ) • x := by
    have hnorm_adj : ‖T.adjoint v‖ ≤ M ^ 2 := (T.adjoint.le_opNorm v).trans_eq
      (by rw [ContinuousLinearMap.adjoint.norm_map, hT_norm, hFx, sq])
    have hinner_adj : ⟪T.adjoint v, x⟫_ℂ = (M ^ 2 : ℂ) := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪v, v⟫_ℂ = (M ^ 2 : ℂ); rw [inner_self_eq_norm_sq_to_K, hFx]; norm_cast
    have hsq_adj : ‖T.adjoint v‖ ^ 2 ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_adj 2
    have hsq0 : ‖T.adjoint v - ((M ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤ 0 := by
      rw [@norm_sub_sq ℂ (EuclideanSpace ℂ n) _ _ _, norm_smul,
        Complex.norm_of_nonneg (sq_nonneg M), hx1, mul_one, inner_smul_right (𝕜 := ℂ), hinner_adj,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
      nlinarith [sq_nonneg M]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (T.adjoint v - ((M ^ 2 : ℝ) : ℂ) • x)]) (norm_nonneg _)))
  have hFv_inner : ⟪v, F.toEuclideanLin v⟫_ℂ = (M ^ 2 : ℂ) * ⟪x, v⟫_ℂ := by
    calc ⟪v, F.toEuclideanLin v⟫_ℂ = ⟪T.adjoint v, v⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left T v v).symm
      _ = (M ^ 2 : ℂ) * ⟪x, v⟫_ℂ := by rw [hTadj_eq, inner_smul_left]; simp
  have hmob_re : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      RCLike.re (ζ * (((M ^ 2 - 1 : ℝ) : ℂ) * ⟪v, x⟫_ℂ)) ≤ 0 := fun ζ hζ ↦ by
    have hre_le := mobius_perturbation_re_le_zero hD_open hD_conv hD_bdd hAD hf_dc hf_le
      hM_eq hM_pos hx1 hFx hζ
    have hw_eq : (starRingEnd ℂ ζ • (F ^ 2) - ζ • (1 : Matrix n n ℂ)).toEuclideanLin x =
        starRingEnd ℂ ζ • F.toEuclideanLin v - ζ • x := by
      have h1 : (1 : Matrix n n ℂ).toEuclideanLin x = x := by
        change (toEuclideanCLM (n := n) (𝕜 := ℂ) 1) x = x; simp
      have hF2 : (F ^ 2).toEuclideanLin x = F.toEuclideanLin v := by
        rw [sq]
        change (toEuclideanCLM (n := n) (𝕜 := ℂ) (F * F)) x = (toEuclideanCLM (n := n) (𝕜 := ℂ) F) v
        rw [map_mul]; rfl
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, hF2]
    change RCLike.re ⟪v, (starRingEnd ℂ ζ • (F ^ 2) - ζ • 1).toEuclideanLin x⟫_ℂ ≤ 0 at hre_le
    rw [hw_eq, inner_sub_right, inner_smul_right (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
      hFv_inner] at hre_le
    have hconj_id : RCLike.re (starRingEnd ℂ ζ * ((M ^ 2 : ℂ) * ⟪x, v⟫_ℂ) - ζ * ⟪v, x⟫_ℂ) =
        RCLike.re (ζ * (((M ^ 2 - 1 : ℝ) : ℂ) * ⟪v, x⟫_ℂ)) := by
      simp only [RCLike.re_to_complex]
      have h1 : (starRingEnd ℂ ζ * ((M ^ 2 : ℂ) * ⟪x, v⟫_ℂ)).re =
          (ζ * ((M ^ 2 : ℂ) * ⟪v, x⟫_ℂ)).re := by
        rw [← Complex.conj_re]; simp [map_mul, Complex.conj_ofReal, inner_conj_symm]
      rw [Complex.sub_re, h1, ← Complex.sub_re]; congr 1; push_cast; ring
    rwa [← hconj_id]
  let z₀ : ℂ := ((M ^ 2 - 1 : ℝ) : ℂ) * ⟪v, x⟫_ℂ
  have hz₀ : z₀ = 0 := by
    by_contra hne; have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hne
    let ζ : ℂ := ((‖z₀‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ z₀
    have hζ1 : ‖ζ‖ = 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_conj,
        inv_mul_cancel₀ hpos.ne']
    have hprod : ζ * z₀ = (‖z₀‖ : ℂ) := by
      dsimp only [ζ]
      rw [mul_assoc, Complex.conj_mul', sq, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
    have hle := hmob_re ζ hζ1
    change Complex.re (ζ * z₀) ≤ 0 at hle; rw [hprod, Complex.ofReal_re] at hle; linarith
  exact (mul_eq_zero.mp hz₀).resolve_left (by exact_mod_cast (by nlinarith : M ^ 2 - 1 ≠ 0))

private lemma exists_jordan_closure_inverse {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty) :
    ∃ (g φ : ℂ → ℂ), ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      BijOn g (ball 0 1) D ∧ ContinuousOn φ (closure D) ∧
      MapsTo φ (closure D) (closedBall 0 1) ∧ MapsTo φ D (ball 0 1) ∧
      DifferentiableOn ℂ φ D ∧ (∀ w ∈ closure D, g (φ w) = w) ∧
      (∀ w ∈ frontier D, φ w ∈ sphere (0 : ℂ) 1) := by
  classical
  have hJ := TauCeti.isJordanDomain_of_convex hD_conv hD_open hD_ne hD_bdd
  obtain ⟨g, hgc, hgd, hgbij, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
      hD_open hJ.isConnected hD_bdd hJ.isJordanCurve_frontier
  let φ : ℂ → ℂ := fun w ↦ if hw : w ∈ closure D then (e.symm ⟨w, hw⟩ : ℂ) else 0
  have hφ_cont : ContinuousOn φ (closure D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hreq : (closure D).domRestrict φ = fun w : closure D ↦ (e.symm w : ℂ) := by ext w; simp [φ]
    rw [hreq]; exact continuous_subtypeVal.comp e.symm.continuous
  have hφ_maps_cl : MapsTo φ (closure D) (closedBall 0 1) := fun w hw ↦ by
    simp only [φ, hw, ↓reduceDIte]; exact (e.symm ⟨w, hw⟩).property
  have hφ_eq_inv : EqOn φ (Function.invFunOn g (ball 0 1)) D := fun w hw ↦ by
    have hw_img : w ∈ g '' ball 0 1 := hgbij.image_eq.symm ▸ hw
    let z₀ : ℂ := Function.invFunOn g (ball 0 1) w
    have hz₀_mem : z₀ ∈ ball 0 1 := Function.invFunOn_mem hw_img
    have hsymm : e.symm ⟨w, subset_closure hw⟩ = ⟨z₀, ball_subset_closedBall hz₀_mem⟩ :=
      e.symm_apply_eq.mpr (Subtype.ext (by
        rw [he ⟨z₀, ball_subset_closedBall hz₀_mem⟩, Function.invFunOn_eq hw_img])).symm
    simp only [φ, subset_closure hw, ↓reduceDIte, hsymm]; rfl
  have hφ_maps : MapsTo φ D (ball 0 1) :=
    fun w hw ↦ (hφ_eq_inv hw).symm ▸ Function.invFunOn_mem (hgbij.surjOn hw)
  have hφ_diff : DifferentiableOn ℂ φ D := by
    have hinv := DifferentiableOn.invFunOn hgd isOpen_ball hgbij.injOn
    rw [hgbij.image_eq] at hinv; exact hinv.congr hφ_eq_inv
  have hgφ_cl : ∀ w ∈ closure D, g (φ w) = w := fun w hw ↦ by
    simp only [φ, hw, ↓reduceDIte]; rw [← he (e.symm ⟨w, hw⟩), Homeomorph.apply_symm_apply]
  have hφ_fr : ∀ w ∈ frontier D, φ w ∈ sphere (0 : ℂ) 1 := fun w hw ↦ by
    have hw_cl := frontier_subset_closure hw
    have hle1 : ‖φ w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hφ_maps_cl hw_cl)
    have hnot_lt : ¬ ‖φ w‖ < 1 := fun hlt ↦ (hD_open.frontier_eq.subset hw).2 (by
      rw [← hgφ_cl w hw_cl]; exact hgbij.mapsTo (mem_ball_zero_iff.mpr hlt))
    rw [mem_sphere_zero_iff_norm]; exact le_antisymm hle1 (not_lt.mp hnot_lt)
  exact ⟨g, φ, hgc, hgd, hgbij, hφ_cont, hφ_maps_cl, hφ_maps, hφ_diff, hgφ_cl, hφ_fr⟩

/-- **Crouzeix–Bickel Extremal Pair Theorem**: if $D \subset \mathbb{C}$ is a bounded convex open
domain with $\sigma(A) \subset D$ and $\mathcal{M}_{\overline{D}}(A) > 1$, then there exist
$f \in \mathcal{A}(D)$ and orthogonal unit vectors $x, y \in \mathbb{C}^n$ such that
$\|f\|_{\overline{D}} = 1$, $f(A) x = \mathcal{M}_{\overline{D}}(A) y$, and
$\langle y, x \rangle = 0$. Proved under standard Lean axioms. -/
theorem exists_extremal_pair_of_one_lt_optimalSpectralConst {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ}
    (hAD : spectrum ℂ A ⊆ D) (hM : 1 < optimalSpectralConst (closure D) A) :
    ∃ (f : ℂ → ℂ) (x y : EuclideanSpace ℂ n),
      DiffContOnCl ℂ f D ∧ Complex.uniformNormOn f (closure D) = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      (holoCalc D f A).toEuclideanLin x = (optimalSpectralConst (closure D) A : ℂ) • y ∧
      ⟪y, x⟫_ℂ = 0 := by
  have hnt : Nontrivial n :=
    nontrivial_of_one_lt_optimalSpectralConst hD_bdd.isCompact_closure (hAD.trans subset_closure) hM
  have hD_ne : D.Nonempty := nonempty_of_spectrum_subset hAD
  have hJ := TauCeti.isJordanDomain_of_convex hD_conv hD_open hD_ne hD_bdd
  obtain ⟨g, φ, _, hgd, hgbij, hφ_cont, hφ_maps_cl, hφ_maps, hφ_diff, hgφ_cl, hφ_fr⟩ :=
    exists_jordan_closure_inverse hD_open hD_conv hD_bdd hD_ne
  let B : Matrix n n ℂ := holoCalc D φ A
  have hB_ball : spectrum ℂ B ⊆ ball (0 : ℂ) 1 := by
    rw [spectrum_holoCalc hD_open hAD hφ_diff]; exact (image_mono hAD).trans hφ_maps.image_subset
  let M : ℝ := optimalSpectralConst (closure D) A
  have hsup_eq := optimalSpectralConst_closure_eq_sSup hD_open hD_conv hD_bdd hAD
  have hseq : ∀ k : ℕ, ∃ f : ℂ → ℂ, DiffContOnCl ℂ f D ∧
      Complex.uniformNormOn f (closure D) ≤ 1 ∧ M - 1 / ((k : ℝ) + 1) < ‖holoCalc D f A‖ := by
    intro k
    have hne_set : ({r : ℝ | ∃ f : ℂ → ℂ, DiffContOnCl ℂ f D ∧
        Complex.uniformNormOn f (closure D) ≤ 1 ∧ r = ‖holoCalc D f A‖}).Nonempty :=
      ⟨1, fun _ ↦ 1, diffContOnCl_const,
        by rw [Complex.uniformNormOn_const (1 : ℂ) hD_ne.closure, norm_one],
        by rw [holoCalc_one hD_open hAD, ← diagonal_one, l2_opNorm_diagonal]; simp⟩
    obtain ⟨r, ⟨fk, hfk_dc, hfk_u, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne_set (by
      rw [← hsup_eq]; change M - 1 / ((k : ℝ) + 1) < M
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact ⟨fk, hfk_dc, hfk_u, hr_gt⟩
  choose fk hfk_dc hfk_u hfk_gt using hseq
  let hk : ℕ → ℂ → ℂ := fun k ↦ fk k ∘ g
  have hhk_diff : ∀ k : ℕ, DifferentiableOn ℂ (hk k) (ball 0 1) :=
    fun k ↦ (hfk_dc k).differentiableOn.comp hgd hgbij.mapsTo
  have hhk_le : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ‖hk k z‖ ≤ 1 := fun k z hz ↦
    (Complex.norm_le_uniformNormOn_of_isCompact hD_bdd.isCompact_closure (hfk_dc k).continuousOn
      (subset_closure (hgbij.mapsTo hz))).trans (hfk_u k)
  obtain ⟨σ, h_inf, hσ_mono, hh_inf_diff, hconv⟩ :=
    TauCeti.montel isOpen_ball hhk_diff (TauCeti.isLocallyBoundedOn_of_forall_norm_le hhk_le)
  have hh_inf_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h_inf z‖ ≤ 1 := fun z hz ↦
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hconv.tendsto_at hz))
      (Eventually.of_forall fun k ↦ hhk_le (σ k) z hz)
  have htend_B : Tendsto (fun k ↦ holoCalc (ball 0 1) (hk (σ k)) B) atTop
      (𝓝 (holoCalc (ball 0 1) h_inf B)) :=
    tendsto_holoCalc_of_tendstoUniformlyOn isOpen_ball hB_ball
      (Eventually.of_forall fun k ↦ hhk_diff (σ k)) hh_inf_diff fun C₀ hC₀ hC₀_comp ↦
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv C₀ hC₀ hC₀_comp
  have hhk_eq_fk : ∀ k : ℕ, holoCalc (ball 0 1) (hk k) B = holoCalc D (fk k) A := fun k ↦ by
    rw [← (holoCalc_comp hD_open isOpen_ball hAD hφ_diff hφ_maps (hhk_diff k)).2]
    exact holoCalc_congr hD_open hAD fun w hw ↦ by
      change fk k (g (φ w)) = fk k w; rw [hgφ_cl w (subset_closure hw)]
  have hfk_tend_M : Tendsto (fun k ↦ ‖holoCalc D (fk (σ k)) A‖) atTop (𝓝 M) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (by
        simpa only [one_div, sub_zero] using (tendsto_const_nhds (x := M)).sub
          tendsto_one_div_add_atTop_nhds_zero_nat)
      (tendsto_const_nhds (x := M)) (fun k ↦ (hfk_gt k).le) fun k ↦
        (norm_holoCalc_le_optimalSpectralConst_closure hD_open hD_conv hD_bdd hAD
          (hfk_dc k)).trans (mul_le_of_le_one_right (by positivity) (hfk_u k))).comp
      hσ_mono.tendsto_atTop
  have hB_norm_eq : ‖holoCalc (ball 0 1) h_inf B‖ = M := tendsto_nhds_unique
    ((continuous_norm.continuousAt.tendsto.comp htend_B).congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [hhk_eq_fk (σ k)]) hfk_tend_M
  obtain ⟨L, hL_spec, hL_eval⟩ := charpoly_eq_list_prod B
  obtain ⟨b, q, hb_dc, hb_le, hb_sph, hq_diff, hb_eq⟩ :=
    exists_diffContOnCl_sphere_norm_one_sub_eq_prod_mul L
      (fun a ha ↦ mem_ball_zero_iff.mp (hB_ball (hL_spec a ha))) hh_inf_diff hh_inf_le
  have hb_calc : holoCalc (ball 0 1) b B = holoCalc (ball 0 1) h_inf B := by
    have heq_h : Set.EqOn h_inf (fun z ↦ b z + B.charpoly.eval z * q z) (ball 0 1) :=
      fun z hz ↦ by have h1 := hb_eq z hz; rw [← hL_eval z] at h1; linear_combination h1
    rw [holoCalc_congr isOpen_ball hB_ball heq_h,
      holoCalc_add isOpen_ball hB_ball hb_dc.differentiableOn
        (B.charpoly.differentiable.differentiableOn.fun_mul hq_diff),
      holoCalc_mul isOpen_ball hB_ball B.charpoly.differentiable.differentiableOn hq_diff,
      holoCalc_polynomial isOpen_ball hB_ball B.charpoly, Matrix.aeval_self_charpoly B,
      zero_mul, add_zero]
  let f : ℂ → ℂ := b ∘ φ
  have hb_cont : ContinuousOn b (closedBall 0 1) := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hb_dc.continuousOn
  have hf_dc : DiffContOnCl ℂ f D :=
    ⟨hb_dc.differentiableOn.comp hφ_diff hφ_maps, hb_cont.comp hφ_cont hφ_maps_cl⟩
  have hf_le : ∀ w ∈ closure D, ‖f w‖ ≤ 1 := fun w hw ↦ hb_le (φ w) (hφ_maps_cl hw)
  have hf_unif : Complex.uniformNormOn f (closure D) = 1 :=
    le_antisymm (Complex.uniformNormOn_le_of_forall_le zero_le_one hf_le) (by
      obtain ⟨w₀, hw₀⟩ := hJ.frontier_nonempty
      rw [← hb_sph (φ w₀) (hφ_fr w₀ hw₀)]
      exact Complex.norm_le_uniformNormOn_of_isCompact hD_bdd.isCompact_closure hf_dc.continuousOn
        (frontier_subset_closure hw₀))
  have hf_norm_eq : ‖holoCalc D f A‖ = M := by
    change ‖holoCalc D (b ∘ φ) A‖ = M
    rw [(holoCalc_comp hD_open isOpen_ball hAD hφ_diff hφ_maps hb_dc.differentiableOn).2,
      hb_calc, hB_norm_eq]
  obtain ⟨x, hx1, hFx⟩ := exists_unit_norm_toEuclideanLin_eq_l2_opNorm (holoCalc D f A)
  rw [hf_norm_eq] at hFx
  have horth := inner_toEuclideanLin_eq_zero_of_mobius_extremal hD_open hD_conv hD_bdd hAD
    hf_dc hf_le rfl hM hx1 hFx
  have hM_pos : 0 < M := by positivity
  let y : EuclideanSpace ℂ n := ((M⁻¹ : ℝ) : ℂ) • (holoCalc D f A).toEuclideanLin x
  refine ⟨f, x, y, hf_dc, hf_unif, hx1, ?_, ?_, ?_⟩
  · dsimp only [y]
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), hFx,
      inv_mul_cancel₀ hM_pos.ne']
  · dsimp only [y]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne', Complex.ofReal_one, one_smul]
  · dsimp only [y]; rw [inner_smul_left, horth, mul_zero]

end SchurPickAndExtremalPair

section Witnesses

private lemma norm_fin_two_upper_bound {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1 - ‖a‖ ^ 2) :
    ‖a • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      b • Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)‖ ≤ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)
  rw [← l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).opNorm_le_bound zero_le_two fun v ↦ ?_
  have hM_sq : ‖(toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have hv_sq : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) v).ofLp 0 = a * v 0 + 2 * b * v 1 := by
      change (M *ᵥ v.ofLp) 0 = _
      simp [M, Matrix.mulVec_eq_sum, Fin.sum_univ_two, Matrix.single, Function.swap]
      ring
    have h1 : ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) v).ofLp 1 = a * v 1 := by
      change (M *ᵥ v.ofLp) 1 = _
      simp [M, Matrix.mulVec_eq_sum, Fin.sum_univ_two, Matrix.single, Function.swap]
      ring
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1, mul_pow, hv_sq]
    set r : ℝ := ‖a‖; set s : ℝ := ‖b‖; set x : ℝ := ‖v 0‖; set y : ℝ := ‖v 1‖
    have htri : ‖a * v 0 + 2 * b * v 1‖ ≤ r * x + 2 * s * y :=
      (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat])
    have hsq1 : ‖a * v 0 + 2 * b * v 1‖ ^ 2 ≤ (r * x + 2 * s * y) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : ‖a * v 1‖ ^ 2 = (r * y) ^ 2 := by rw [norm_mul]
    have h4r : 0 < 4 - r ^ 2 := by nlinarith [norm_nonneg a]
    have h4rs : 0 ≤ (4 - r ^ 2 - 4 * s) * (4 - r ^ 2 + 4 * s) :=
      mul_nonneg (by nlinarith [sq_nonneg r]) (by nlinarith [norm_nonneg b])
    have hsos : 0 ≤ (4 - r ^ 2) *
        (4 * (x ^ 2 + y ^ 2) - ((r * x + 2 * s * y) ^ 2 + (r * y) ^ 2)) := by
      have hid : (4 - r ^ 2) * (4 * (x ^ 2 + y ^ 2) - ((r * x + 2 * s * y) ^ 2 + (r * y) ^ 2)) =
          ((4 - r ^ 2) * x - 2 * r * s * y) ^ 2 +
            (4 - r ^ 2 - 4 * s) * (4 - r ^ 2 + 4 * s) * y ^ 2 := by ring
      rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg h4rs (sq_nonneg y))
    linarith [nonneg_of_mul_nonneg_right hsos h4r]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hM_sq

private lemma norm_deriv_zero_le_one_sub_norm_sq_poly {p : ℂ[X]} {u : ℝ} (hu : 0 < u)
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖p.eval z‖ ≤ u) :
    ‖p.coeff 1 / (u : ℂ)‖ ≤ 1 - ‖p.coeff 0 / (u : ℂ)‖ ^ 2 := by
  let a : ℂ := p.coeff 0 / (u : ℂ); let b : ℂ := p.coeff 1 / (u : ℂ)
  let q : ℂ → ℂ := fun z ↦ p.eval z / (u : ℂ)
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) :=
    p.differentiable.differentiableOn.div_const (u : ℂ)
  have hq_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖q z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [q]; rw [norm_div, Complex.norm_of_nonneg hu.le]
    exact (div_le_one hu).mpr (hle z hz)
  have ha_eq : q 0 = a := by simp [q, a, ← Polynomial.coeff_zero_eq_eval_zero]
  have ha_le : ‖a‖ ≤ 1 := ha_eq ▸ hq_le 0 (mem_closedBall_self zero_le_one)
  have hderiv_q : HasDerivAt q b 0 := by
    have hp_has := p.hasDerivAt 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hp_has
    simpa [q, b] using hp_has.div_const (u : ℂ)
  rcases ha_le.eq_or_lt with ha1 | ha_lt
  · have hconst : EqOn q (Function.const ℂ a) (ball 0 1) := by
      rw [← ha_eq]
      exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
        isOpen_ball hq_diff (mem_ball_self zero_lt_one) fun z hz ↦ by
          change ‖q z‖ ≤ ‖q 0‖; rw [ha_eq, ha1]; exact hq_le z (ball_subset_closedBall hz)
    have hb0 : b = 0 := by
      have hev : q =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ a :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hconst
      rw [← hderiv_q.deriv, hev.deriv_eq, deriv_const]
    rw [show p.coeff 1 / (u : ℂ) = b from rfl, hb0, norm_zero,
      show p.coeff 0 / (u : ℂ) = a from rfl, ha1, one_pow, sub_self]
  · let g : ℂ → ℂ := fun z ↦ (q z - a) / (1 - starRingEnd ℂ a * q z)
    have hg_den : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ a * q z ≠ 0 := fun z hz ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (hq_le z (ball_subset_closedBall hz)) ha_lt
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
      (hq_diff.sub (differentiableOn_const a)).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hq_diff)) hg_den
    have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun z hz ↦ mem_closedBall_zero_iff.mpr
      (norm_moebius_le_one_of_norm_le_one (hq_le z (ball_subset_closedBall hz)) ha_lt)
    have hschwarz : ‖deriv g 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff (by simpa [g, ha_eq] using hg_maps) one_pos
    have hden0 : 1 - starRingEnd ℂ a * a ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha_lt.le ha_lt
    have hdg : HasDerivAt g (b / (1 - starRingEnd ℂ a * a)) 0 := by
      have hnum : HasDerivAt (fun z ↦ q z - a) b 0 := hderiv_q.sub_const a
      have hden_d : HasDerivAt (fun z ↦ 1 - starRingEnd ℂ a * q z) (-(starRingEnd ℂ a * b)) 0 := by
        simpa using (hderiv_q.const_mul (starRingEnd ℂ a)).const_sub 1
      convert hnum.div hden_d (by simpa [ha_eq] using hden0) using 1
      rw [ha_eq]; field_simp [hden0]; ring
    rw [hdg.deriv, norm_div, TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one ha_lt.le,
      div_le_one (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha_lt)] at hschwarz
    exact hschwarz

/-- **Concrete `Fin 2` optimal spectral constant witness**: for the nilpotent matrix
$A = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ (`Matrix.single 0 1 (2 : ℂ)`) on the closed
unit disk $\overline{B}(0, 1) = \mathrm{closure}(B(0, 1))$, the optimal spectral constant equals
`2`. -/
theorem optimalSpectralConst_closure_ball_single_fin_two :
    optimalSpectralConst (closure (Metric.ball (0 : ℂ) 1))
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)) = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Matrix.single]
  have hcl_eq : closure (Metric.ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  have hspec : spectrum ℂ A ⊆ closure (Metric.ball (0 : ℂ) 1) := fun μ hμ ↦ by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = μ ^ 2 := by
      rw [Matrix.det_fin_two]; simp [A, Matrix.single, sq]
    rw [hdet, isUnit_iff_ne_zero, not_not, sq_eq_zero_iff] at hμ
    rw [hμ, hcl_eq, mem_closedBall_zero_iff, norm_zero]; exact zero_le_one
  have hnorm_A : ‖A‖ = 2 := by
    rw [← l2_opNorm_toEuclideanCLM]; refine le_antisymm ?_ ?_
    · refine (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A).opNorm_le_bound zero_le_two fun v ↦ ?_
      have hv0 : ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) v).ofLp 0 = 2 * v 1 := by
        change (A *ᵥ v.ofLp) 0 = _; simp [A, Matrix.mulVec_eq_sum, Matrix.single]; ring
      have hv1 : ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) v).ofLp 1 = 0 := by
        change (A *ᵥ v.ofLp) 1 = _; simp [A, Matrix.mulVec_eq_sum, Matrix.single]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, hv0, hv1]; simp; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
    · let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
      have h0 : ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e₁).ofLp 0 = 2 := by
        change (A *ᵥ e₁.ofLp) 0 = _; simp [A, e₁, Matrix.mulVec_eq_sum, Matrix.single]
      have h1 : ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e₁).ofLp 1 = 0 := by
        change (A *ᵥ e₁.ofLp) 1 = _; simp [A, e₁, Matrix.mulVec_eq_sum, Matrix.single]
      have hAe₁ : ‖(toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e₁‖ = 2 := by
        have hsq : ‖(toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e₁‖ ^ 2 = 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]; norm_num
        nlinarith [norm_nonneg ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e₁)]
      calc (2 : ℝ) = ‖(toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e₁‖ := hAe₁.symm
        _ ≤ ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖e₁‖ :=
            (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A).le_opNorm e₁
        _ = ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ := by simp [e₁]
  have h_upper : IsCSpectralSet (closure (Metric.ball (0 : ℂ) 1)) 2 A := by
    refine (isCSpectralSet_iff_polynomial_of_convex (convex_ball 0 1).closure 2 A).mpr
      ⟨isBounded_ball.isCompact_closure, hspec, by norm_num, fun p ↦ ?_⟩
    set u : ℝ := Complex.uniformNormOn (fun z ↦ p.eval z) (closure (Metric.ball (0 : ℂ) 1))
    have haeval_eq : Polynomial.aeval A p = p.coeff 0 • 1 + p.coeff 1 • A := by
      have hp1 : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) :=
        (Polynomial.X_mul_divX_add p).symm
      have hp2 : p.divX = Polynomial.X * p.divX.divX + Polynomial.C (p.divX.coeff 0) :=
        (Polynomial.X_mul_divX_add p.divX).symm
      calc Polynomial.aeval A p
          = A * Polynomial.aeval A p.divX + p.coeff 0 • 1 := by
              conv_lhs => rw [hp1, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
                Algebra.algebraMap_eq_smul_one]
        _ = A * (A * Polynomial.aeval A p.divX.divX + p.divX.coeff 0 • 1) + p.coeff 0 • 1 := by
              conv_lhs => rw [hp2, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
                Algebra.algebraMap_eq_smul_one]
        _ = (A ^ 2) * Polynomial.aeval A p.divX.divX + p.divX.coeff 0 • A + p.coeff 0 • 1 := by
              rw [mul_add, ← mul_assoc, ← sq, mul_smul_comm, mul_one]
        _ = p.coeff 0 • 1 + p.coeff 1 • A := by
              rw [hA2, zero_mul, zero_add, Polynomial.coeff_divX, add_comm]
    rcases (Complex.uniformNormOn_nonneg (fun z ↦ p.eval z) _).eq_or_lt with hu0 | hu_pos
    · have hp_zero : ∀ z ∈ closedBall (0 : ℂ) 1, p.eval z = 0 := fun z hz ↦
        norm_le_zero_iff.mp ((Complex.norm_le_uniformNormOn_of_isCompact
          isBounded_ball.isCompact_closure p.continuous.continuousOn (hcl_eq.symm ▸ hz)).trans
            hu0.symm.le)
      have ha0 : p.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; exact hp_zero 0 (mem_closedBall_self zero_le_one)
      have hb0 : p.coeff 1 = 0 := by
        have hderiv : deriv (fun z ↦ p.eval z) 0 = p.coeff 1 := by
          have hp_has := p.hasDerivAt 0
          rw [hp_has.deriv, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
        have heq_nhds : (fun z ↦ p.eval z) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ 0) :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
            fun z hz ↦ hp_zero z (ball_subset_closedBall hz)
        rw [← hderiv, heq_nhds.deriv_eq, deriv_const]
      rw [haeval_eq, ha0, hb0, zero_smul, zero_smul, add_zero, norm_zero]
      exact mul_nonneg (by norm_num) (Complex.uniformNormOn_nonneg _ _)
    · have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖p.eval z‖ ≤ u := fun z hz ↦
        Complex.norm_le_uniformNormOn_of_isCompact isBounded_ball.isCompact_closure
          p.continuous.continuousOn (hcl_eq.symm ▸ hz)
      have ha_le : ‖p.coeff 0 / (u : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_of_nonneg hu_pos.le, div_le_one hu_pos,
          Polynomial.coeff_zero_eq_eval_zero]
        exact hle 0 (mem_closedBall_self zero_le_one)
      have hb_le := norm_deriv_zero_le_one_sub_norm_sq_poly hu_pos hle
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hscale : Polynomial.aeval A p =
          (u : ℂ) • ((p.coeff 0 / (u : ℂ)) • 1 + (p.coeff 1 / (u : ℂ)) • A) := by
        rw [haeval_eq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hu_ne,
          mul_div_cancel₀ _ hu_ne]
      rw [hscale, norm_smul, Complex.norm_of_nonneg hu_pos.le]
      exact (mul_le_mul_of_nonneg_left (norm_fin_two_upper_bound ha_le hb_le)
        hu_pos.le).trans_eq (mul_comm u 2)
  refine le_antisymm (optimalSpectralConst_le_of_isCSpectralSet h_upper) ?_
  have hopt := isCSpectralSet_iff.mp (isCSpectralSet_optimalSpectralConst_of_exists ⟨2, h_upper⟩)
  have hX_mem : (fun z : ℂ ↦ z) ∈
      Complex.rationalSubalgebraWithPoles (closure (Metric.ball (0 : ℂ) 1))ᶜ := by
    simpa using Complex.mem_rationalSubalgebraWithPoles_eval
      (closure (Metric.ball (0 : ℂ) 1))ᶜ Polynomial.X
  have hX := hopt.2.2.2 (fun z : ℂ ↦ z) hX_mem
  have hid_unif : Complex.uniformNormOn (fun z : ℂ ↦ z) (closure (Metric.ball (0 : ℂ) 1)) ≤ 1 :=
    Complex.uniformNormOn_le_of_forall_le zero_le_one fun z hz ↦ by
      rw [hcl_eq, mem_closedBall_zero_iff] at hz; exact hz
  rw [show analyticCalc (fun z : ℂ ↦ z) A = analyticCalc id A from rfl, analyticCalc_id] at hX
  calc (2 : ℝ) = ‖A‖ := hnorm_A.symm
    _ ≤ optimalSpectralConst (closure (Metric.ball (0 : ℂ) 1)) A *
          Complex.uniformNormOn (fun z : ℂ ↦ z) (closure (Metric.ball (0 : ℂ) 1)) := hX
    _ ≤ optimalSpectralConst (closure (Metric.ball (0 : ℂ) 1)) A :=
        (mul_le_mul_of_nonneg_left hid_unif (zero_le_one.trans hopt.2.2.1)).trans_eq (mul_one _)

end Witnesses

end Matrix

end
