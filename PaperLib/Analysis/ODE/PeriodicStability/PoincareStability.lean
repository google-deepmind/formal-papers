module

public import PaperLib.Analysis.ODE.PeriodicStability.NonautStability
public import PaperLib.Analysis.ODE.PeriodicPoincare

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Dynamics.Flow.Variational

/-!
# Nonlinear Planar Poincaré Orbital Stability and Instability

This module proves nonlinear planar Poincaré orbital asymptotic stability in the interior of the
`2 × 2` Schur–Cohn stability triangle and Lyapunov instability across the flip and saddle
boundaries for `T`-periodic `C¹` planar vector fields, proved under standard Lean axioms:

## Main declarations

- `ODE.isNonautAsymptoticallyStableOn_of_monodromy_schurCohn`: nonlinear planar Poincaré orbital
  asymptotic stability for `T`-periodic `C¹` systems whose monodromy matrix satisfies
  `|M₀.det| < 1` and `|M₀.trace| < 1 + M₀.det`.
- `ODE.not_isNonautLyapunovStableOn_of_monodromy_not_schurCohn`: nonlinear planar Poincaré orbital
  Lyapunov instability when `1 + M₀.trace + M₀.det < 0` or `1 - M₀.trace + M₀.det < 0`.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral Matrix Metric Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

namespace ODE

section PoincareOrbitalStability

private lemma exists_nat_mul_add_mem_Icc {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (n : ℕ) (s : ℝ), s ∈ Icc (0 : ℝ) T ∧ t = (n : ℝ) * T + s := by
  refine ⟨⌊t / T⌋₊, t - (⌊t / T⌋₊ : ℝ) * T, ⟨?_, ?_⟩, by ring⟩
  · have hfl := Nat.floor_le (div_nonneg ht hT.le); rw [le_div_iff₀ hT] at hfl; linarith
  · have hlt := Nat.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at hlt; linarith

private lemma exists_int_mul_add_mem_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ (k : ℤ) (s : ℝ), s ∈ Icc (0 : ℝ) T ∧ t = (k : ℝ) * T + s := by
  refine ⟨⌊t / T⌋, t - (⌊t / T⌋ : ℝ) * T, ⟨?_, ?_⟩, by ring⟩
  · have hfl := Int.floor_le (t / T); rw [le_div_iff₀ hT] at hfl; linarith
  · have hlt := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at hlt; linarith

private noncomputable def prodMatrixCLM_CLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
  LinearMap.mkContinuous
    { toFun := prodMatrixCLM
      map_add' := fun M N ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
        ext <;> simp [prodMatrixCLM_apply] <;> ring
      map_smul' := fun c M ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
        ext <;> simp [prodMatrixCLM_apply] <;> ring }
    2 (fun M ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ by
      have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
      have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
      have hbd : ∀ i : Fin 2, ‖M i 0 * p.1 + M i 1 * p.2‖ ≤ 2 * ‖M‖ * ‖p‖ := fun i ↦ by
        have hi0 : |M i 0| ≤ ‖M‖ := by
          simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i 0
        have hi1 : |M i 1| ≤ ‖M‖ := by
          simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i 1
        calc ‖M i 0 * p.1 + M i 1 * p.2‖
            ≤ |M i 0| * |p.1| + |M i 1| * |p.2| := by
                simpa [Real.norm_eq_abs, abs_mul] using
                  norm_add_le (M i 0 * p.1) (M i 1 * p.2)
          _ ≤ ‖M‖ * ‖p‖ + ‖M‖ * ‖p‖ := by gcongr
          _ = 2 * ‖M‖ * ‖p‖ := by ring
      simpa [prodMatrixCLM_apply, Prod.norm_def] using max_le (hbd 0) (hbd 1))

private lemma prodMatrixCLM_isInvertible_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det ≠ 0) : (prodMatrixCLM M).IsInvertible := by
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := M⁻¹
  have hm1 : M * Minv = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hm2 : Minv * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have hmul : ∀ {A B : Matrix (Fin 2) (Fin 2) ℝ}, A * B = 1 →
      ∀ p, prodMatrixCLM A (prodMatrixCLM B p) = p := fun hAB p ↦ by
    have h00 := congrFun (congrFun hAB 0) 0; have h01 := congrFun (congrFun hAB 0) 1
    have h10 := congrFun (congrFun hAB 1) 0; have h11 := congrFun (congrFun hAB 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    ext <;> simp only [prodMatrixCLM_apply]
    · linear_combination p.1 * h00 + p.2 * h01
    · linear_combination p.1 * h10 + p.2 * h11
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap (prodMatrixCLM M) (prodMatrixCLM Minv)
    (ContinuousLinearMap.ext (hmul hm1)) (ContinuousLinearMap.ext (hmul hm2)), rfl⟩

private lemma continuousOn_fderiv_snd_uncurry {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (P × E)} (hU : IsOpen U) {g : P → E → F}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U) :
    ContinuousOn (fun q : P × E ↦ fderiv ℝ (fun z ↦ g q.1 z) q.2) U := by
  have hcont_g : ContinuousOn (fun q : P × E ↦ fderiv ℝ (Function.uncurry g) q) U := by
    have h1 := (hg.continuousOn_iteratedFDerivWithin (m := 1) le_rfl
      hU.uniqueDiffOn).congr fun q hq ↦ (iteratedFDerivWithin_of_isOpen 1 hU hq).symm
    have hfun : (fun q : P × E ↦ fderiv ℝ (Function.uncurry g) q) =
        (continuousMultilinearCurryFin1 ℝ (P × E) F) ∘
          (fun q : P × E ↦ iteratedFDeriv ℝ 1 (Function.uncurry g) q) := by
      funext q; refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (P × E) F).continuous.comp_continuousOn h1
  let L : ((P × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (P × E) F).flip (ContinuousLinearMap.inr ℝ P E)
  refine (L.continuous.comp_continuousOn hcont_g).congr fun q hq ↦ ?_
  have hd : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) q) (q.1, q.2) :=
    ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  simpa [L, Function.comp_def] using (hd.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv

private lemma continuous_timeDependentFlow_arg {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0}
    (hv_lip : LipschitzWith K (TauCeti.timeDependentSuspension v))
    {s t : α → ℝ} {z : α → E} (hs : Continuous s) (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun a ↦ TauCeti.timeDependentFlow v hv_lip (s a) (t a) (z a)) :=
  (TauCeti.continuous_timeDependentFlow v hv_lip).comp ((hs.prodMk ht).prodMk hz)

private lemma eqOn_Icc_of_forwardODESolIci_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set (ℝ × E)} (hW : IsOpen W) {f v : ℝ → E → E} {K : ℝ≥0}
    (hv_lip : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hv_W : ∀ t : ℝ, ∀ z : E, (t, z) ∈ W → v t z = f t z) {x y : ℝ → E}
    (hx : IsNonautForwardODESolIci f 0 x) (hy : IsNonautForwardODESolIci v 0 y)
    (hx0 : x 0 = y 0) {T : ℝ} (_hT : 0 ≤ T) (hy_W : ∀ t ∈ Icc (0 : ℝ) T, (t, y t) ∈ W) :
    EqOn x y (Icc (0 : ℝ) T) := by
  by_contra hne
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) T | x s ≠ y s}
  have hSne : S.Nonempty := by
    dsimp only [EqOn] at hne; push Not at hne; obtain ⟨s, hs1, hs2⟩ := hne; exact ⟨s, hs1, hs2⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let τ : ℝ := sInf S
  have hτ_mem : τ ∈ Icc (0 : ℝ) T :=
    ⟨le_csInf hSne fun _ h ↦ h.1.1,
      (csInf_le hS_bdd hSne.some_mem).trans hSne.some_mem.1.2⟩
  have hτ_eq : x τ = y τ := by
    by_cases hτ0 : τ = 0
    · rw [hτ0, hx0]
    · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 (Ne.symm hτ0)
      have hIco : EqOn x y (Ico 0 τ) := fun u hu ↦ Classical.byContradiction fun h ↦
        not_lt.mpr (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hτ_mem.2⟩, h⟩) hu.2
      have hnhds : Ico 0 τ ∈ 𝓝[<] τ := Ico_mem_nhdsLT hτ_pos
      have hsub : Ico 0 τ ⊆ Ici 0 := fun u hu ↦ hu.1
      have hx_lim : Tendsto x (𝓝[<] τ) (𝓝 (x τ)) :=
        ((hx.continuousOn τ hτ_mem.1).mono_left (nhdsWithin_mono τ hsub)).mono_left
          (nhdsWithin_le_iff.mpr hnhds)
      have hy_lim : Tendsto y (𝓝[<] τ) (𝓝 (y τ)) :=
        ((hy.continuousOn τ hτ_mem.1).mono_left (nhdsWithin_mono τ hsub)).mono_left
          (nhdsWithin_le_iff.mpr hnhds)
      exact tendsto_nhds_unique hx_lim
        (hy_lim.congr' (Filter.mem_of_superset hnhds fun _ hu ↦ (hIco hu).symm))
  obtain ⟨δW, hδW, hballW⟩ := Metric.isOpen_iff.mp hW (τ, x τ) (hτ_eq ▸ hy_W τ hτ_mem)
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hx.continuousOn.mono Icc_subset_Ici_self τ hτ_mem) δW hδW
  let T₁ : ℝ := min T (τ + min (δW / 2) (η / 2))
  have hT₁_le : T₁ ≤ T := min_le_left _ _
  have hτ_le_T₁ : τ ≤ T₁ :=
    le_min hτ_mem.2 (lt_add_of_pos_right τ (lt_min (half_pos hδW) (half_pos hη))).le
  have hx_in_T₁ : ∀ s ∈ Icc (0 : ℝ) T₁, (s, x s) ∈ W := by
    intro s hs
    by_cases hst : s < τ
    · have hs_not : s ∉ S := fun hmem ↦ not_lt.mpr (csInf_le hS_bdd hmem) hst
      have hseq : x s = y s := by
        by_contra hdiff; exact hs_not ⟨⟨hs.1, hs.2.trans hT₁_le⟩, hdiff⟩
      rw [hseq]; exact hy_W s ⟨hs.1, hs.2.trans hT₁_le⟩
    · push Not at hst
      have hst_bd : s - τ ≤ min (δW / 2) (η / 2) := by
        have := hs.2.trans (min_le_right _ _); linarith
      have hdist_t : dist s τ < δW := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact hst_bd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδW))
      have hdist_x : dist (x s) (x τ) < δW := by
        refine hη_ball ⟨hs.1, hs.2.trans hT₁_le⟩ ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact hst_bd.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη))
      exact hballW (by simpa [Prod.dist_eq] using max_lt hdist_t hdist_x)
  have hagree_T₁ : EqOn x y (Icc (0 : ℝ) T₁) := by
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s ↦ x s - y s) (f' := fun s ↦ v s (x s) - v s (y s))
      (δ := 0) (K := K) (ε := 0) (a := 0) (b := T₁)
      ((hx.continuousOn.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_right hT₁_le))).sub
        (hy.continuousOn.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_right hT₁_le))))
      (fun s hs ↦ by
        have hdx : HasDerivWithinAt x (v s (x s)) (Ici s) s := by
          rw [hv_W s (x s) (hx_in_T₁ s (Ico_subset_Icc_self hs))]
          exact (hx s hs.1).mono (Ici_subset_Ici.mpr hs.1)
        exact hdx.sub ((hy s hs.1).mono (Ici_subset_Ici.mpr hs.1)))
      (by simp [hx0])
      (fun s _ ↦ by
        rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
        have hl := hv_lip.dist_le_mul (s, x s) (s, y s)
        simpa [TauCeti.timeDependentSuspension_apply, Prod.dist_eq, dist_self] using hl)
    intro s hs
    have h1 := hgr s hs
    rw [gronwallBound_ε0_δ0] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  by_cases hτT : τ = T
  · obtain ⟨s, hsS, _⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right τ one_pos)
    have hτ_le : τ ≤ s := csInf_le hS_bdd hsS
    exact hsS.2 ((le_antisymm (hτT ▸ hsS.1.2) hτ_le) ▸ hτ_eq)
  · have hτ_lt_T : τ < T := lt_of_le_of_ne hτ_mem.2 hτT
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hSne
      (lt_min hτ_lt_T (lt_add_of_pos_right τ (lt_min (half_pos hδW) (half_pos hη))))
    exact hsS.2 (hagree_T₁ ⟨hsS.1.1, hs_lt.le⟩)

private noncomputable def diskCutoff (r₁ r₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) / (r₂ ^ 2 - r₁ ^ 2))

private lemma exists_smooth_periodic_extension {T : ℝ} (hT : 0 < T) {U : Set (ℝ × (ℝ × ℝ))}
    (hU : IsOpen U) {f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hf_per : ∀ t z, f (t + T) z = f t z)
    {xStar : ℝ → ℝ × ℝ} (hxStar : IsNonautPeriodicODESol T f xStar)
    (hxStar_U : ∀ t ∈ Icc (0 : ℝ) T, (t, xStar t) ∈ U) :
    ∃ (W : Set (ℝ × (ℝ × ℝ))) (K_lip : ℝ≥0) (v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)),
      IsOpen W ∧ (∀ t : ℝ, (t, xStar t) ∈ W) ∧
      (∀ t z, (t + T, z) ∈ W ↔ (t, z) ∈ W) ∧
      (∀ t z, v (t + T) z = v t z) ∧
      (∀ t : ℝ, ∀ z : ℝ × ℝ, (t, z) ∈ W → v t z = f t z) ∧
      ContDiff ℝ 1 (Function.uncurry v) ∧
      LipschitzWith K_lip (TauCeti.timeDependentSuspension v) := by
  classical
  have hxStar_c1 : ContDiff ℝ 1 xStar := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hxStar.2 t).differentiableAt, ?_⟩
    rw [show deriv xStar = fun t ↦ f t (xStar t) from funext fun t ↦ (hxStar.2 t).deriv]
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨k, s, hs, hts⟩ := exists_int_mul_add_mem_Icc hT t
    have hshift : Continuous (fun τ : ℝ ↦ (τ - (k : ℝ) * T, xStar τ)) :=
      (continuous_id.sub continuous_const).prodMk hxStar.continuous
    have hev : (fun τ : ℝ ↦ f τ (xStar τ)) =ᶠ[𝓝 t]
        fun τ : ℝ ↦ Function.uncurry f (τ - (k : ℝ) * T, xStar τ) :=
      Filter.Eventually.of_forall fun τ ↦ by
        have hp : Function.Periodic (fun r ↦ f r (xStar τ)) T := fun r ↦ hf_per r (xStar τ)
        have h1 := hp.int_mul k (τ - (k : ℝ) * T)
        simpa [Function.uncurry, sub_add_cancel] using h1
    rw [continuousAt_congr hev]
    have hmem : (t - (k : ℝ) * T, xStar t) ∈ U := by
      have h1 := Function.Periodic.int_mul hxStar.1 k s
      rw [add_comm] at h1; rw [← hts] at h1
      rw [h1, show t - (k : ℝ) * T = s by linarith]
      exact hxStar_U s hs
    have hf_at : ContinuousAt (Function.uncurry f) (t - (k : ℝ) * T, xStar t) :=
      hf_c1.continuousOn.continuousAt (hU.mem_nhds hmem)
    exact ContinuousAt.comp (g := Function.uncurry f) (f := fun τ : ℝ ↦ (τ - (k : ℝ) * T, xStar τ))
      hf_at hshift.continuousAt
  have hpoint : ∀ t : Icc (0 : ℝ) T, ∃ r : ℝ, 0 < r ∧
      Metric.ball (t.val, xStar t.val) (6 * r) ⊆ U := fun t ↦ by
    obtain ⟨δ, hδ, hball⟩ :=
        Metric.isOpen_iff.mp hU (t.val, xStar t.val) (hxStar_U t.val t.property)
    exact ⟨δ / 12, by positivity, fun q hq ↦ hball (by simpa [Metric.mem_ball] using
      (show dist q (t.val, xStar t.val) < 6 * (δ / 12) from hq).trans (by linarith))⟩
  choose rad hrad_pos hrad_sub using hpoint
  let V_cov : Icc (0 : ℝ) T → Set (Icc (0 : ℝ) T) := fun t ↦
    {s : Icc (0 : ℝ) T | dist (s.val, xStar s.val) (t.val, xStar t.val) < 2 * rad t}
  obtain ⟨S, hS⟩ := (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) T))).elim_finite_subcover
    V_cov (fun t ↦ isOpen_ball.preimage (continuous_subtypeVal.prodMk
      (hxStar.continuous.comp continuous_subtypeVal)))
    fun t _ ↦ mem_iUnion.mpr ⟨t, by simp [V_cov, hrad_pos t]⟩
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (⟨0, left_mem_Icc.mpr hT.le⟩ : Icc (0 : ℝ) T) ∈ ⋃ t ∈ S, V_cov t := hS (mem_univ _)
    simp [hemp] at h0
  let r : ℝ := S.inf' hSne rad
  have hr : 0 < r := (Finset.lt_inf'_iff hSne).mpr fun t _ ↦ hrad_pos t
  have htube_U : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : ℝ × ℝ,
      w.1 ^ 2 + w.2 ^ 2 ≤ (3 * r) ^ 2 → (s, xStar s + w) ∈ U := by
    intro s hs w hw
    obtain ⟨t, htS, hst⟩ := mem_iUnion₂.mp (hS (mem_univ ⟨s, hs⟩))
    have hr_le : r ≤ rad t := Finset.inf'_le rad htS
    have hw1 : |w.1| ≤ 3 * r := by nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_abs w.1]
    have hw2 : |w.2| ≤ 3 * r := by nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_abs w.2]
    have hwn : ‖w‖ ≤ 3 * r := max_le hw1 hw2
    refine hrad_sub t ?_
    rw [Metric.mem_ball]
    have htri : dist (s, xStar s + w) (t.val, xStar t.val) ≤
        dist (s, xStar s) (t.val, xStar t.val) + ‖w‖ := by
      simpa only [Prod.dist_eq] using max_le
        ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg w)))
        (((dist_triangle (xStar s + w) (xStar s) (xStar t.val)).trans
          (add_le_add (by simp [dist_eq_norm]) (le_max_right _ _))).trans_eq (add_comm _ _))
    have hst' : dist (s, xStar s) (t.val, xStar t.val) < 2 * rad t := hst
    linarith
  let ψ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ diskCutoff r (2 * r) (q.2 - xStar q.1)
  have hψ_c1 : ContDiff ℝ 1 ψ :=
    ((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop : ContDiff ℝ 1 fun w : ℝ × ℝ ↦
      ((2 * r) ^ 2 - (w.1 ^ 2 + w.2 ^ 2)) / ((2 * r) ^ 2 - r ^ 2))).comp
      (contDiff_snd.sub (hxStar_c1.comp contDiff_fst))
  let W : Set (ℝ × (ℝ × ℝ)) :=
    {q : ℝ × (ℝ × ℝ) | (q.2.1 - (xStar q.1).1) ^ 2 + (q.2.2 - (xStar q.1).2) ^ 2 < r ^ 2}
  let K_tube : Set (ℝ × (ℝ × ℝ)) :=
    {q : ℝ × (ℝ × ℝ) | (q.2.1 - (xStar q.1).1) ^ 2 + (q.2.2 - (xStar q.1).2) ^ 2 ≤ (2 * r) ^ 2}
  let O_tube : Set (ℝ × (ℝ × ℝ)) :=
    {q : ℝ × (ℝ × ℝ) | (q.2.1 - (xStar q.1).1) ^ 2 + (q.2.2 - (xStar q.1).2) ^ 2 < (3 * r) ^ 2}
  have hW_open : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hK_closed : IsClosed K_tube := isClosed_le (by fun_prop) continuous_const
  have hψ_W : ∀ q ∈ W, ψ q = 1 := fun q hq ↦ by
    apply Real.smoothTransition.one_of_one_le
    have hden : 0 < (2 * r) ^ 2 - r ^ 2 := by nlinarith
    rw [one_le_div hden]
    have hq' : (q.2.1 - (xStar q.1).1) ^ 2 + (q.2.2 - (xStar q.1).2) ^ 2 < r ^ 2 := hq
    simp only [Prod.fst_sub, Prod.snd_sub]; linarith
  have hψ_out : ∀ q, q ∉ K_tube → ψ q = 0 := fun q hq ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    have hden : 0 < (2 * r) ^ 2 - r ^ 2 := by nlinarith
    have hq' : (2 * r) ^ 2 < (q.2.1 - (xStar q.1).1) ^ 2 + (q.2.2 - (xStar q.1).2) ^ 2 :=
      not_le.mp hq
    refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
    simp only [Prod.fst_sub, Prod.snd_sub]; linarith
  let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ ψ (t, z) • f t z
  have hv_per : ∀ t z, v (t + T) z = v t z := fun t z ↦ by
    dsimp [v, ψ]; rw [hxStar.1 t, hf_per t z]
  have hv_W : ∀ t : ℝ, ∀ z : ℝ × ℝ, (t, z) ∈ W → v t z = f t z := fun t z htz ↦ by
    simp [v, hψ_W (t, z) htz]
  have hv_out : ∀ q : ℝ × (ℝ × ℝ), q ∉ K_tube → Function.uncurry v q = 0 := fun q hq ↦ by
    simp [Function.uncurry, v, hψ_out q hq]
  have hv_c1 : ContDiff ℝ 1 (Function.uncurry v) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, z⟩
    by_cases htz : (t, z) ∈ O_tube
    · obtain ⟨k, s, hs, hts⟩ := exists_int_mul_add_mem_Icc hT t
      have hxStar_eq : xStar t = xStar s := by
        have h1 := Function.Periodic.int_mul hxStar.1 k s; rw [add_comm] at h1; rwa [← hts] at h1
      have hmem_U : (t - (k : ℝ) * T, z) ∈ U := by
        have hs_eq : t - (k : ℝ) * T = s := by linarith
        rw [hs_eq]
        have htz' : (z.1 - (xStar t).1) ^ 2 + (z.2 - (xStar t).2) ^ 2 < (3 * r) ^ 2 := htz
        have h1 := htube_U s hs (z - xStar t) htz'.le
        have h2 : xStar s + (z - xStar t) = z := by rw [← hxStar_eq]; abel
        rwa [h2] at h1
      have hshift_c1 : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 - (k : ℝ) * T, q.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      have hf_at : ContDiffAt ℝ 1 (Function.uncurry f) (t, z) := by
        refine ((hf_c1.contDiffAt (hU.mem_nhds hmem_U)).comp
          (t, z) hshift_c1.contDiffAt).congr_of_eventuallyEq ?_
        refine Filter.Eventually.of_forall fun q ↦ ?_
        have hp : Function.Periodic (fun r ↦ f r q.2) T := fun r ↦ hf_per r q.2
        have h1 := hp.int_mul k (q.1 - (k : ℝ) * T)
        simpa [Function.uncurry, sub_add_cancel] using h1
      exact hψ_c1.contDiffAt.smul hf_at
    · exact (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (hK_closed.isOpen_compl.mem_nhds fun hK ↦ by
          have hK' : (z.1 - (xStar t).1) ^ 2 + (z.2 - (xStar t).2) ^ 2 ≤ (2 * r) ^ 2 := hK
          exact htz (lt_of_le_of_lt hK' (by nlinarith [sq_pos_of_pos hr])))
          fun q hq ↦ hv_out q hq)
  obtain ⟨Rx, hRx⟩ := (isCompact_Icc.bddAbove_image hxStar.continuous.norm.continuousOn)
  let B_box : Set (ℝ × (ℝ × ℝ)) := Icc 0 T ×ˢ closedBall (0 : ℝ × ℝ) (max Rx 0 + 2 * r)
  have hB_comp : IsCompact B_box := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M₀, hM₀⟩ := hB_comp.bddAbove_image
    (hv_c1.continuous_fderiv one_ne_zero).norm.continuousOn
  let M : ℝ := max M₀ 0
  let K_lip : ℝ≥0 := ⟨M + 1, by positivity⟩
  have hM_bd : ∀ q : ℝ × (ℝ × ℝ), ‖fderiv ℝ (Function.uncurry v) q‖ ≤ M := by
    rintro ⟨t, z⟩
    by_cases hzK : (t, z) ∈ K_tube
    · obtain ⟨k, s, hs, hts⟩ := exists_int_mul_add_mem_Icc hT t
      have hv_shift : Function.uncurry v ∘ (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 + (k : ℝ) * T, q.2)) =
          Function.uncurry v := by
        funext ⟨τ, y⟩
        have hp : Function.Periodic (fun u ↦ v u y) T := fun u ↦ hv_per u y
        simpa [Function.uncurry] using hp.int_mul k τ
      have hfd_eq : fderiv ℝ (Function.uncurry v) (t, z) =
          fderiv ℝ (Function.uncurry v) (s, z) := by
        have h1 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 + (k : ℝ) * T, q.2))
            (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) (s, z) :=
          (((hasFDerivAt_fst (𝕜 := ℝ)).add_const ((k : ℝ) * T)).prodMk
            (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
        have h2 : HasFDerivAt (Function.uncurry v) (fderiv ℝ (Function.uncurry v) (t, z))
            (s + (k : ℝ) * T, z) := by
          rw [add_comm ((k : ℝ) * T) s] at hts
          rw [← hts]; exact (hv_c1.differentiable one_ne_zero (t, z)).hasFDerivAt
        have hcomp := h2.comp (s, z) h1
        rw [ContinuousLinearMap.comp_id, hv_shift] at hcomp
        exact hcomp.fderiv.symm
      rw [hfd_eq]
      have hxStar_eq : xStar t = xStar s := by
        have h1 := Function.Periodic.int_mul hxStar.1 k s; rw [add_comm] at h1; rwa [← hts] at h1
      have hz_bd : ‖z‖ ≤ max Rx 0 + 2 * r := by
        have hzK' : (z.1 - (xStar s).1) ^ 2 + (z.2 - (xStar s).2) ^ 2 ≤ (2 * r) ^ 2 := by
          simpa [K_tube, hxStar_eq] using hzK
        have hw1 : |z.1 - (xStar s).1| ≤ 2 * r := by
          nlinarith [sq_nonneg (z.1 - (xStar s).1), sq_nonneg (z.2 - (xStar s).2),
            sq_abs (z.1 - (xStar s).1)]
        have hw2 : |z.2 - (xStar s).2| ≤ 2 * r := by
          nlinarith [sq_nonneg (z.1 - (xStar s).1), sq_nonneg (z.2 - (xStar s).2),
            sq_abs (z.2 - (xStar s).2)]
        have hxs : ‖xStar s‖ ≤ max Rx 0 := (hRx ⟨s, hs, rfl⟩).trans (le_max_left _ _)
        calc ‖z‖ ≤ ‖xStar s‖ + ‖z - xStar s‖ := by
              simpa [add_sub_cancel] using norm_add_le (xStar s) (z - xStar s)
          _ ≤ max Rx 0 + 2 * r := add_le_add hxs (max_le hw1 hw2)
      refine (hM₀ ⟨(s, z), ⟨hs, ?_⟩, rfl⟩).trans (le_max_left _ _)
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_bd
    · have hev : Function.uncurry v =ᶠ[𝓝 (t, z)] fun _ ↦ 0 :=
        Filter.mem_of_superset (hK_closed.isOpen_compl.mem_nhds hzK) hv_out
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right _ _
  have hlip_susp : LipschitzWith K_lip (TauCeti.timeDependentSuspension v) := by
    have hsusp : TauCeti.timeDependentSuspension v =
        fun q : ℝ × (ℝ × ℝ) ↦ ((1 : ℝ), Function.uncurry v q) := by
      funext ⟨τ, y⟩; simp [TauCeti.timeDependentSuspension_apply]
    rw [hsusp]
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((differentiable_const (1 : ℝ)).prodMk (hv_c1.differentiable one_ne_zero)) fun q ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have hd2 := (hv_c1.differentiable one_ne_zero q).hasFDerivAt
    rw [((hasFDerivAt_const (1 : ℝ) q).prodMk hd2).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ K_lip.val_nonneg fun w ↦ ?_
    simp only [ContinuousLinearMap.prod_apply, zero_apply, K_lip]
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    calc ‖fderiv ℝ (Function.uncurry v) q w‖
        ≤ ‖fderiv ℝ (Function.uncurry v) q‖ * ‖w‖ := (fderiv ℝ (Function.uncurry v) q).le_opNorm w
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hM_bd q) (norm_nonneg w)
      _ ≤ (M + 1) * ‖w‖ := by nlinarith [norm_nonneg w]
  exact ⟨W, K_lip, v, hW_open, fun t ↦ by simp [W, sq_pos_of_pos hr],
    fun t z ↦ by dsimp [W]; rw [hxStar.1 t], hv_per, hv_W, hv_c1, hlip_susp⟩

private lemma prodFinTwo_norm_equiv (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ v : ℝ × ℝ,
      let nP := Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2]))
      c₁ * ‖v‖ ≤ nP ∧ nP ≤ c₂ * ‖v‖ := by
  let S_sph : Set (ℝ × ℝ) := {v : ℝ × ℝ | max |v.1| |v.2| = 1}
  have hS_comp : IsCompact S_sph :=
    isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun v hv ↦ by simpa [Prod.norm_def] using le_of_eq hv⟩)
  let q : ℝ × ℝ → ℝ := fun v ↦ dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])
  have hq_cont : Continuous q := by
    dsimp [q]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; fun_prop
  obtain ⟨w_min, hw_mem, hw_min⟩ :=
    hS_comp.exists_isMinOn ⟨(1, 0), by simp [S_sph]⟩ hq_cont.continuousOn
  have hw_ne : (![w_min.1, w_min.2] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have hm : max |w_min.1| |w_min.2| = 1 := hw_mem
    have h00 : w_min.1 = 0 := by simpa using congrFun h0 0
    have h01 : w_min.2 = 0 := by simpa using congrFun h0 1
    simp [h00, h01] at hm
  have hm_pos : 0 < q w_min := by
    simpa only [q, star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hw_ne
  let c₁ : ℝ := Real.sqrt (q w_min)
  let B : ℝ := Real.sqrt (2 * (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1))
  let c₂ : ℝ := B + c₁
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr hm_pos
  have hc₁₂ : c₁ ≤ c₂ := by
    dsimp [c₂]; linarith [Real.sqrt_nonneg (2 * (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1))]
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun v ↦ ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · by_cases hv0 : ‖v‖ = 0
    · simp [hv0]
    · have hnv : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let u : ℝ × ℝ := (‖v‖⁻¹ * v.1, ‖v‖⁻¹ * v.2)
      have hu_mem : u ∈ S_sph := by
        have hmax : max |v.1| |v.2| = ‖v‖ := by simp [Prod.norm_def]
        dsimp [S_sph, u]
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnv),
          ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hnv.le), hmax, inv_mul_cancel₀ hnv.ne']
      have hqv_eq : q v = ‖v‖ ^ 2 * q u := by
        dsimp [q, u]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp [hnv.ne']
      have hsq : (c₁ * ‖v‖) ^ 2 ≤ q v := by
        rw [hqv_eq, mul_pow, Real.sq_sqrt hm_pos.le, mul_comm (q w_min)]
        exact mul_le_mul_of_nonneg_left (hw_min hu_mem) (sq_nonneg _)
      calc c₁ * ‖v‖ = Real.sqrt ((c₁ * ‖v‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (q v) := Real.sqrt_le_sqrt hsq
  · have h1 : q v ≤ (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1) * (v.1 ^ 2 + v.2 ^ 2) := by
      have hval : q v = P 0 0 * v.1 ^ 2 + (P 0 1 + P 1 0) * (v.1 * v.2) + P 1 1 * v.2 ^ 2 := by
        dsimp [q]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      have hxy : |v.1 * v.2| ≤ v.1 ^ 2 + v.2 ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|v.1| - |v.2|), sq_abs v.1, sq_abs v.2]
      have ha : P 0 0 * v.1 ^ 2 ≤ |P 0 0| * (v.1 ^ 2 + v.2 ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _))
      have hb : P 1 1 * v.2 ^ 2 ≤ |P 1 1| * (v.1 ^ 2 + v.2 ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _))
      have hc : (P 0 1 + P 1 0) * (v.1 * v.2) ≤ (|P 0 1| + |P 1 0|) * (v.1 ^ 2 + v.2 ^ 2) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul (abs_add_le _ _) hxy (abs_nonneg _) (by positivity))
      nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
    have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
    have h2 : v.1 ^ 2 + v.2 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      nlinarith [sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2, norm_nonneg v]
    have hB_sq : B ^ 2 = 2 * (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1) :=
      Real.sq_sqrt (by positivity)
    have hsq : q v ≤ (c₂ * ‖v‖) ^ 2 := by
      have hqB : q v ≤ B ^ 2 * ‖v‖ ^ 2 :=
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by rw [hB_sq]; ring)
      have hBc₂ : B ^ 2 ≤ c₂ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [c₂]; linarith) 2
      exact (hqB.trans (mul_le_mul_of_nonneg_right hBc₂ (sq_nonneg _))).trans_eq (by ring)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma posDef_norm_triangle (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef)
    (a b : ℝ × ℝ) :
    Real.sqrt (dotProduct ![(a + b).1, (a + b).2] (P *ᵥ ![(a + b).1, (a + b).2])) ≤
      Real.sqrt (dotProduct ![a.1, a.2] (P *ᵥ ![a.1, a.2])) +
        Real.sqrt (dotProduct ![b.1, b.2] (P *ᵥ ![b.1, b.2])) := by
  let nP : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt (dotProduct ![z.1, z.2] (P *ᵥ ![z.1, z.2]))
  have hnonneg : ∀ z : ℝ × ℝ, 0 ≤ dotProduct ![z.1, z.2] (P *ᵥ ![z.1, z.2]) := fun z ↦ by
    by_cases hz : (![z.1, z.2] : Fin 2 → ℝ) = 0
    · simp [hz]
    · simpa only [star_trivial] using ((Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hz).le
  have hP01 : P 0 1 = P 1 0 :=
    congrFun (congrFun (Matrix.posDef_iff_dotProduct_mulVec.mp hP).1 1) 0
  have hexp : ∀ t : ℝ,
      dotProduct ![a.1 + t * b.1, a.2 + t * b.2] (P *ᵥ ![a.1 + t * b.1, a.2 + t * b.2]) =
        nP a ^ 2 + 2 * t * dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) +
          t ^ 2 * nP b ^ 2 := fun t ↦ by
    dsimp [nP]; rw [Real.sq_sqrt (hnonneg a), Real.sq_sqrt (hnonneg b)]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hP01]; ring
  have h_cs : |dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2])| ≤ nP a * nP b := by
    have hdisc : dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) ^ 2 ≤ nP a ^ 2 * nP b ^ 2 := by
      by_cases hb0 : nP b = 0
      · by_contra hgt
        let d := dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2])
        have hd0 : d ≠ 0 := fun h ↦ hgt (by simp [d, h, hb0])
        let t := -(nP a ^ 2 + 1) / (2 * d)
        have h1 := hnonneg (a.1 + t * b.1, a.2 + t * b.2)
        dsimp only at h1; rw [hexp, hb0] at h1
        have hval : nP a ^ 2 + 2 * t * d + t ^ 2 * 0 ^ 2 = -1 := by
          dsimp [t]; field_simp [hd0]; ring
        linarith
      · have hb_pos : 0 < nP b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
        have h1 := hnonneg (a.1 + (-dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) / nP b ^ 2) * b.1,
            a.2 + (-dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) / nP b ^ 2) * b.2)
        dsimp only at h1; rw [hexp] at h1; field_simp [pow_ne_zero 2 hb_pos.ne'] at h1; nlinarith
    have h1 : |dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2])| ≤ Real.sqrt (nP a ^ 2 * nP b ^ 2) :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt (by positivity)]; exact hdisc)
        (Real.sqrt_nonneg _))
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _),
      Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
  have hsq : nP (a + b) ^ 2 ≤ (nP a + nP b) ^ 2 := by
    dsimp [nP]
    rw [Real.sq_sqrt (by simpa [Prod.fst_add, Prod.snd_add] using hnonneg (a + b))]
    have h1 := hexp 1; simp only [one_mul, one_pow] at h1; rw [h1]
    nlinarith [le_abs_self (dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]))]
  calc nP (a + b) = Real.sqrt (nP (a + b) ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
    _ ≤ Real.sqrt ((nP a + nP b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = nP a + nP b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma periodic_timeDependentFlow_add_nat_mul {v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {K_lip : ℝ≥0} (hv_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension v))
    {T : ℝ} (hv_per : ∀ t z, v (t + T) z = v t z) (n : ℕ) (s : ℝ) (z₀ : ℝ × ℝ) :
    TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T + s) z₀ =
      TauCeti.timeDependentFlow v hv_lip 0 s
        (TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) z₀) := by
  rw [← TauCeti.timeDependentFlow_trans v hv_lip 0 ((n : ℝ) * T) ((n : ℝ) * T + s) z₀]
  let x : ℝ × ℝ := TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) z₀
  let γ : ℝ → ℝ × ℝ := fun τ ↦ TauCeti.timeDependentFlow v hv_lip ((n : ℝ) * T) ((n : ℝ) * T + τ) x
  have hγ : ∀ τ : ℝ, HasDerivAt γ (v τ (γ τ)) τ := fun τ ↦ by
    have hd := (TauCeti.hasDerivAt_timeDependentFlow v hv_lip ((n : ℝ) * T) ((n : ℝ) * T + τ)
      x).comp_const_add ((n : ℝ) * T) τ
    refine hd.congr_deriv ?_
    have hp : Function.Periodic (fun r ↦ v r (γ τ)) T := fun r ↦ hv_per r (γ τ)
    have h1 := hp.nat_mul n τ; rw [add_comm] at h1; exact h1
  simpa only [γ, add_zero, TauCeti.timeDependentFlow_self] using
    TauCeti.eq_timeDependentFlow v hv_lip hγ 0 s

private lemma norm_timeDependentFlow_sub_le {v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {K_lip : ℝ≥0} (hv_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension v))
    {T s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (y₁ y₂ : ℝ × ℝ) :
    ‖TauCeti.timeDependentFlow v hv_lip 0 s y₁ - TauCeti.timeDependentFlow v hv_lip 0 s y₂‖ ≤
      Real.exp ((K_lip : ℝ) * T) * ‖y₁ - y₂‖ := by
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun τ ↦ TauCeti.timeDependentFlow v hv_lip 0 τ y₁ -
      TauCeti.timeDependentFlow v hv_lip 0 τ y₂)
    (f' := fun τ ↦ v τ (TauCeti.timeDependentFlow v hv_lip 0 τ y₁) -
      v τ (TauCeti.timeDependentFlow v hv_lip 0 τ y₂))
    (a := 0) (b := T) (δ := ‖y₁ - y₂‖) (K := K_lip) (ε := 0)
    (((continuous_timeDependentFlow_arg hv_lip continuous_const continuous_id continuous_const).sub
      (continuous_timeDependentFlow_arg hv_lip continuous_const continuous_id
        continuous_const)).continuousOn)
    (fun τ _ ↦ ((TauCeti.hasDerivAt_timeDependentFlow v hv_lip 0 τ y₁).sub
      (TauCeti.hasDerivAt_timeDependentFlow v hv_lip 0 τ y₂)).hasDerivWithinAt)
    (by simp)
    (fun τ _ ↦ by
      rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
      have hl := hv_lip.dist_le_mul (τ, TauCeti.timeDependentFlow v hv_lip 0 τ y₁)
        (τ, TauCeti.timeDependentFlow v hv_lip 0 τ y₂)
      simpa [TauCeti.timeDependentSuspension_apply, Prod.dist_eq, dist_self] using hl)
    s ⟨hs0, hsT⟩
  rw [sub_zero, gronwallBound_ε0, mul_comm ‖y₁ - y₂‖] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT K_lip.val_nonneg)) (norm_nonneg _))

private lemma hasFDerivAt_timeDependentFlow_period_eq_monodromy {T : ℝ} (hT : 0 < T)
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {f v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {K_lip : ℝ≥0} (hv_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension v))
    (hv_c1 : ContDiff ℝ 1 (Function.uncurry v))
    (hv_W : ∀ t : ℝ, ∀ z : ℝ × ℝ, (t, z) ∈ W → v t z = f t z)
    {xStar : ℝ → ℝ × ℝ} (hxStar : IsNonautPeriodicODESol T f xStar)
    (hxStar_W : ∀ t : ℝ, (t, xStar t) ∈ W) :
    let A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2
    HasFDerivAt (TauCeti.timeDependentFlow v hv_lip 0 T)
      (prodMatrixCLM (TauCeti.monodromyOp A₀ T 0)) (xStar 0) := by
  intro A₀
  have hflow_xStar : ∀ r : ℝ, TauCeti.timeDependentFlow v hv_lip 0 r (xStar 0) = xStar r := fun r ↦
    (TauCeti.eq_timeDependentFlow v hv_lip
      (fun t ↦ by rw [hv_W t (xStar t) (hxStar_W t)]; exact hxStar.2 t) 0 r).symm
  have hfd_eq : ∀ r : ℝ, fderiv ℝ (v r) (xStar r) =
      prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (f r) (xStar r) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) := fun r ↦ by
    have hev : v r =ᶠ[𝓝 (xStar r)] f r :=
      Filter.mem_of_superset ((hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        (hxStar_W r)) fun z hz ↦ hv_W r z hz
    rw [hev.fderiv_eq]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hxy : z = z.1 • (1, (0 : ℝ)) + z.2 • (0, (1 : ℝ)) := by ext <;> simp
    have h1 : fderiv ℝ (f r) (xStar r) z =
        z.1 • fderiv ℝ (f r) (xStar r) (1, 0) + z.2 • fderiv ℝ (f r) (xStar r) (0, 1) := by
      conv_lhs => rw [hxy, map_add, map_smul, map_smul]
    rw [h1]; ext <;> simp [prodMatrixCLM_apply] <;> ring
  have hA₀_cont : Continuous A₀ := by
    have hcont_dz := continuousOn_fderiv_snd_uncurry isOpen_univ hv_c1.contDiffOn
    refine continuous_matrix fun i j ↦ ?_
    have hev : ∀ r : ℝ,
        fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le r) z) (xStar (projIcc 0 T hT.le r)) =
        fderiv ℝ (v (projIcc 0 T hT.le r)) (xStar (projIcc 0 T hT.le r)) := by
      intro r
      have hevr : v (projIcc 0 T hT.le r : ℝ) =ᶠ[𝓝 (xStar (projIcc 0 T hT.le r))]
          f (projIcc 0 T hT.le r : ℝ) :=
        Filter.mem_of_superset
          ((hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds
            (hxStar_W (projIcc 0 T hT.le r : ℝ)))
          fun z hz ↦ hv_W _ z hz
      exact hevr.fderiv_eq.symm
    have hpath : Continuous (fun r : ℝ ↦
        ((projIcc 0 T hT.le r : ℝ), xStar (projIcc 0 T hT.le r))) :=
      (continuous_subtypeVal.comp (continuous_projIcc (h := hT.le))).prodMk
        (hxStar.continuous.comp (continuous_subtypeVal.comp (continuous_projIcc (h := hT.le))))
    have hcomp_ev := (ContinuousLinearMap.apply ℝ (ℝ × ℝ)
      (if j = 0 then (1, 0) else (0, 1))).continuous.comp
      (hcont_dz.comp_continuous hpath fun _ ↦ mem_univ _)
    have hproj : Continuous (fun p : ℝ × ℝ ↦ if i = 0 then p.1 else p.2) := by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact (hproj.comp hcomp_ev).congr fun r ↦ by
      fin_cases i <;> simp only [Function.comp_apply] <;>
        dsimp only [A₀, Matrix.of_apply] <;> rw [hev r] <;> rfl
  have hvar := TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft hv_lip hv_c1 0 T (xStar 0)
  rw [sub_zero] at hvar
  let Y : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun r ↦ prodMatrixCLM (TauCeti.dysonSeriesLeft A₀ r)
  have hY : ∀ r : ℝ, HasDerivAt Y (prodMatrixCLM (A₀ r) * Y r) r := fun r ↦ by
    have hd := TauCeti.hasDerivAt_dysonSeriesLeft hA₀_cont r
    refine (prodMatrixCLM_CLM.hasFDerivAt.comp_hasDerivAt r hd).congr_deriv ?_
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    ext <;> simp [prodMatrixCLM_CLM, Y, prodMatrixCLM_apply, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring
  have heq : TauCeti.dysonSeriesLeft (fun r ↦ prodMatrixCLM (A₀ r)) T * Y 0 = Y T :=
    (TauCeti.eq_dysonSeriesLeft_mul (prodMatrixCLM_CLM.continuous.comp hA₀_cont) hY T).symm
  have hY0 : Y 0 = 1 := by
    change prodMatrixCLM (TauCeti.dysonSeriesLeft A₀ 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ)
    rw [TauCeti.dysonSeriesLeft_zero, prodMatrixCLM_one]
  have hcongr_dys :
      TauCeti.dysonSeriesLeft
        (fun r ↦ fderiv ℝ (v (0 + r)) (TauCeti.timeDependentFlow v hv_lip 0 (0 + r) (xStar 0))) T =
      TauCeti.dysonSeriesLeft (fun r ↦ prodMatrixCLM (A₀ r)) T := by
    have hcont1 : Continuous (fun r : ℝ ↦
        fderiv ℝ (v (0 + r)) (TauCeti.timeDependentFlow v hv_lip 0 (0 + r) (xStar 0))) :=
      (continuousOn_fderiv_snd_uncurry isOpen_univ hv_c1.contDiffOn).comp_continuous
        ((continuous_const.add continuous_id).prodMk
          (continuous_timeDependentFlow_arg hv_lip continuous_const
            (continuous_const.add continuous_id) continuous_const))
        fun _ ↦ mem_univ _
    have hagree : EqOn
        (fun r ↦ fderiv ℝ (v (0 + r)) (TauCeti.timeDependentFlow v hv_lip 0 (0 + r) (xStar 0)))
        (fun r ↦ prodMatrixCLM (A₀ r)) (Icc 0 T) := fun r hr ↦ by
      dsimp only; rw [zero_add, hflow_xStar r, hfd_eq r]
      congr 1; ext i j; simp [A₀, projIcc_of_mem hT.le hr]
    let Z : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun r ↦
      TauCeti.dysonSeriesLeft (fun s ↦ prodMatrixCLM (A₀ s)) r
    have hZ : ∀ r ∈ Icc (0 : ℝ) T, HasDerivAt Z
        ((fderiv ℝ (v (0 + r)) (TauCeti.timeDependentFlow v hv_lip 0 (0 + r) (xStar 0))) * Z r)
        r := fun r hr ↦ by
      have heq' := hagree hr; dsimp only at heq'; rw [heq']
      exact TauCeti.hasDerivAt_dysonSeriesLeft (prodMatrixCLM_CLM.continuous.comp hA₀_cont) r
    let Msup := sSup ((fun r ↦ ‖fderiv ℝ (v (0 + r))
      (TauCeti.timeDependentFlow v hv_lip 0 (0 + r) (xStar 0))‖) '' Icc 0 T)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun r ↦ Z r - TauCeti.dysonSeriesLeft
        (fun s ↦ fderiv ℝ (v (0 + s)) (TauCeti.timeDependentFlow v hv_lip 0 (0 + s) (xStar 0))) r)
      (f' := fun r ↦
        (fderiv ℝ (v (0 + r)) (TauCeti.timeDependentFlow v hv_lip 0 (0 + r) (xStar 0))) *
        (Z r - TauCeti.dysonSeriesLeft
          (fun s ↦ fderiv ℝ (v (0 + s))
            (TauCeti.timeDependentFlow v hv_lip 0 (0 + s) (xStar 0))) r))
      (a := 0) (b := T) (δ := 0) (K := Msup + 1) (ε := 0)
      ((TauCeti.continuous_dysonSeriesLeft (prodMatrixCLM_CLM.continuous.comp hA₀_cont)).sub
        (TauCeti.continuous_dysonSeriesLeft hcont1)).continuousOn
      (fun r hr ↦ (((hZ r (Ico_subset_Icc_self hr)).sub
        (TauCeti.hasDerivAt_dysonSeriesLeft hcont1 r)).congr_deriv
          (by rw [mul_sub])).hasDerivWithinAt)
      (by simp [Z, TauCeti.dysonSeriesLeft_zero])
      (fun r hr ↦ by
        rw [add_zero]
        have hbd := le_csSup (isCompact_Icc.bddAbove_image hcont1.norm.continuousOn)
          ⟨r, Ico_subset_Icc_self hr, rfl⟩
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      T ⟨hT.le, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at hgr
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hgr)).symm
  have hfd := (TauCeti.differentiable_timeDependentFlow hv_lip hv_c1 0 T (xStar 0)).hasFDerivAt
  rw [hvar, hcongr_dys, ← mul_one (TauCeti.dysonSeriesLeft _ T), ← hY0, heq] at hfd
  simpa only [Y, TauCeti.monodromyOp_zero_right] using hfd

private lemma isNonautForwardODESolIci_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {a b : ℝ} (hab : a ≤ b) {x : ℝ → E}
    (hx : IsNonautForwardODESolIci f a x) : IsNonautForwardODESolIci f b x :=
  fun t ht ↦ (hx t (hab.trans ht)).mono (Ici_subset_Ici.mpr hab)

private lemma eqOn_Icc_of_forwardODESolIci_lipschitz_interval
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {f v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hv_lip : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hv_W : ∀ t : ℝ, ∀ z : ℝ × ℝ, (t, z) ∈ W → v t z = f t z) {x y : ℝ → ℝ × ℝ}
    {a b : ℝ} (hab : a ≤ b) (hx : IsNonautForwardODESolIci f a x)
    (hy : IsNonautForwardODESolIci v a y) (hxa : x a = y a)
    (hy_W : ∀ t ∈ Icc a b, (t, y t) ∈ W) :
    EqOn x y (Icc a b) := by
  let W_a : Set (ℝ × (ℝ × ℝ)) := (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 + a, q.2)) ⁻¹' W
  have hW_a : IsOpen W_a :=
    hW.preimage ((continuous_fst.add continuous_const).prodMk continuous_snd)
  let f_a : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun s z ↦ f (s + a) z
  let v_a : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun s z ↦ v (s + a) z
  have hv_a_lip : LipschitzWith K (TauCeti.timeDependentSuspension v_a) := by
    intro ⟨s₁, z₁⟩ ⟨s₂, z₂⟩
    have hl := hv_lip (s₁ + a, z₁) (s₂ + a, z₂)
    simpa [TauCeti.timeDependentSuspension_apply, v_a, Prod.edist_eq, edist_add_right] using hl
  have h_eq := eqOn_Icc_of_forwardODESolIci_lipschitz hW_a hv_a_lip
    (fun s z hz ↦ hv_W (s + a) z hz) (by simpa [sub_self] using hx.shift a)
    (by simpa [sub_self] using hy.shift a) (by simpa using hxa) (sub_nonneg.mpr hab)
    (fun s hs ↦ hy_W (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  intro t ht
  have h1 := h_eq ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  simpa [sub_add_cancel] using h1

private lemma norm_timeDependentFlow_sub_le_interval {v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {K_lip : ℝ≥0} (hv_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension v))
    {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) (y₁ y₂ : ℝ × ℝ) :
    ‖TauCeti.timeDependentFlow v hv_lip a t y₁ - TauCeti.timeDependentFlow v hv_lip a t y₂‖ ≤
      Real.exp ((K_lip : ℝ) * (b - a)) * ‖y₁ - y₂‖ := by
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun τ ↦ TauCeti.timeDependentFlow v hv_lip a τ y₁ -
      TauCeti.timeDependentFlow v hv_lip a τ y₂)
    (f' := fun τ ↦ v τ (TauCeti.timeDependentFlow v hv_lip a τ y₁) -
      v τ (TauCeti.timeDependentFlow v hv_lip a τ y₂))
    (a := a) (b := b) (δ := ‖y₁ - y₂‖) (K := K_lip) (ε := 0)
    ((continuous_timeDependentFlow_arg hv_lip continuous_const continuous_id continuous_const).sub
      (continuous_timeDependentFlow_arg hv_lip continuous_const continuous_id
        continuous_const)).continuousOn
    (fun τ _ ↦ ((TauCeti.hasDerivAt_timeDependentFlow v hv_lip a τ y₁).sub
      (TauCeti.hasDerivAt_timeDependentFlow v hv_lip a τ y₂)).hasDerivWithinAt)
    (by simp)
    (fun τ _ ↦ by
      rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
      have hl := hv_lip.dist_le_mul (τ, TauCeti.timeDependentFlow v hv_lip a τ y₁)
        (τ, TauCeti.timeDependentFlow v hv_lip a τ y₂)
      simpa [TauCeti.timeDependentSuspension_apply, Prod.dist_eq, dist_self] using hl)
    t ⟨hat, htb⟩
  rw [gronwallBound_ε0, mul_comm ‖y₁ - y₂‖] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right htb a) K_lip.val_nonneg))
    (norm_nonneg _))

private lemma exists_uniform_tube {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    {xStar : ℝ → ℝ × ℝ} (hxStar_cont : Continuous xStar)
    (hxStar_W : ∀ t : ℝ, (t, xStar t) ∈ W) {a b : ℝ} (hab : a ≤ b) :
    ∃ ε_tube > 0, ∀ t ∈ Icc a b, ∀ y : ℝ × ℝ, ‖y - xStar t‖ < ε_tube → (t, y) ∈ W := by
  have hex : ∀ t : Icc a b, ∃ rad > 0, Metric.ball (t.val, xStar t.val) rad ⊆ W := fun t ↦
    Metric.nhds_basis_ball.mem_iff.mp (hW.mem_nhds (hxStar_W t.val))
  choose rad hrad_pos hrad_sub using hex
  let V : Icc a b → Set (Icc a b) := fun t ↦
    {u : Icc a b | dist (u.val, xStar u.val) (t.val, xStar t.val) < rad t / 2}
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V
    (fun t ↦ isOpen_ball.preimage (continuous_subtypeVal.prodMk
      (hxStar_cont.comp continuous_subtypeVal)))
    fun x _ ↦ mem_iUnion.mpr ⟨x, by simp [V, half_pos (hrad_pos x)]⟩
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈ ⋃ t ∈ S, V t := hS (mem_univ _)
    simp [hemp] at h0
  refine ⟨S.inf' hSne (fun t : Icc a b ↦ rad t / 2),
    (Finset.lt_inf'_iff hSne).mpr fun t _ ↦ half_pos (hrad_pos t), fun t ht y hy ↦ ?_⟩
  obtain ⟨s, hsS, hts⟩ := mem_iUnion₂.mp (hS (mem_univ ⟨t, ht⟩))
  refine hrad_sub s ?_; rw [Metric.mem_ball]
  have h1 : ‖y - xStar t‖ < rad s / 2 :=
    hy.trans_le (Finset.inf'_le (fun u : Icc a b ↦ rad u / 2) hsS)
  have htri : dist (t, y) (s.val, xStar s.val) ≤
      dist (t, xStar t) (s.val, xStar s.val) + ‖y - xStar t‖ := by
    simpa only [Prod.dist_eq] using max_le
      ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (((dist_triangle y (xStar t) (xStar s.val)).trans
        (add_le_add (by simp [dist_eq_norm]) (le_max_right _ _))).trans_eq (add_comm _ _))
  have hts' : dist (t, xStar t) (s.val, xStar s.val) < rad s / 2 := hts
  linarith

private lemma isNonautLyapunovStableOn_of_le
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {f v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {K_lip : ℝ≥0} (hv_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension v))
    (hv_W : ∀ t : ℝ, ∀ z : ℝ × ℝ, (t, z) ∈ W → v t z = f t z)
    {xStar : ℝ → ℝ × ℝ} (hxStar_sol : ∀ t : ℝ, HasDerivAt xStar (f t (xStar t)) t)
    (hxStar_W : ∀ t : ℝ, (t, xStar t) ∈ W)
    {a b : ℝ} (hab : a ≤ b) (hb : IsNonautLyapunovStableOn f xStar b) :
    IsNonautLyapunovStableOn f xStar a := by
  have hxStar_cont : Continuous xStar :=
    continuous_iff_continuousAt.mpr fun t ↦ (hxStar_sol t).continuousAt
  obtain ⟨ε_tube, hε_tube, htube_prop⟩ := exists_uniform_tube hW hxStar_cont hxStar_W hab
  let C : ℝ := Real.exp ((K_lip : ℝ) * (b - a))
  have hC_pos : 0 < C := Real.exp_pos _
  refine ⟨fun t _ ↦ (hxStar_sol t).hasDerivWithinAt, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε ε_tube
  have hε' : 0 < ε' := lt_min hε hε_tube
  obtain ⟨δb, hδb, hex_b, hbd_b⟩ := hb.2 ε' hε'
  let δ : ℝ := min δb ε' / (C + 1)
  have hδ : 0 < δ := div_pos (lt_min hδb hε') (by positivity)
  have hflow_xStar : ∀ t : ℝ, TauCeti.timeDependentFlow v hv_lip a t (xStar a) = xStar t :=
    fun t ↦ (TauCeti.eq_timeDependentFlow v hv_lip
      (fun τ ↦ by rw [hv_W τ (xStar τ) (hxStar_W τ)]; exact hxStar_sol τ) a t).symm
  have htube_flow : ∀ y₀ : ℝ × ℝ, ‖y₀ - xStar a‖ < δ → ∀ t ∈ Icc a b,
      (t, TauCeti.timeDependentFlow v hv_lip a t y₀) ∈ W ∧
      ‖TauCeti.timeDependentFlow v hv_lip a t y₀ - xStar t‖ < min δb ε' := by
    intro y₀ hy₀ t ht
    have hbd_t : ‖TauCeti.timeDependentFlow v hv_lip a t y₀ - xStar t‖ < min δb ε' := by
      calc ‖TauCeti.timeDependentFlow v hv_lip a t y₀ - xStar t‖
          = ‖TauCeti.timeDependentFlow v hv_lip a t y₀ -
              TauCeti.timeDependentFlow v hv_lip a t (xStar a)‖ := by rw [hflow_xStar t]
        _ ≤ C * ‖y₀ - xStar a‖ := norm_timeDependentFlow_sub_le_interval hv_lip ht.1 ht.2 y₀ _
        _ ≤ (C + 1) * ‖y₀ - xStar a‖ := by nlinarith [norm_nonneg (y₀ - xStar a)]
        _ < (C + 1) * δ := mul_lt_mul_of_pos_left hy₀ (by positivity)
        _ = min δb ε' := mul_div_cancel₀ _ (by positivity)
    exact ⟨htube_prop t ht _ (hbd_t.trans_le ((min_le_right _ _).trans (min_le_right _ _))), hbd_t⟩
  refine ⟨δ, hδ, fun y₀ hy₀ ↦ ?_, fun x hx hxa t ht ↦ ?_⟩
  · let y₁ : ℝ × ℝ := TauCeti.timeDependentFlow v hv_lip a b y₀
    have hy₁_bd : ‖y₁ - xStar b‖ < δb :=
      ((htube_flow y₀ hy₀ b (right_mem_Icc.mpr hab)).2).trans_le (min_le_left _ _)
    obtain ⟨z, hz_sol, hzb⟩ := hex_b y₁ hy₁_bd
    let y : ℝ → ℝ × ℝ := fun t ↦
      if t ≤ b then TauCeti.timeDependentFlow v hv_lip a t y₀ else z t
    refine ⟨y, fun t ht ↦ ?_, by simp [y, hab, TauCeti.timeDependentFlow_self]⟩
    have hflow_Icc : ∀ s ∈ Icc a b, HasDerivWithinAt
        (fun τ ↦ TauCeti.timeDependentFlow v hv_lip a τ y₀)
        (f s (TauCeti.timeDependentFlow v hv_lip a s y₀)) (Icc a b) s := by
      intro s hs
      have hd := (TauCeti.hasDerivAt_timeDependentFlow v hv_lip a s y₀).hasDerivWithinAt
        (s := Icc a b)
      rwa [hv_W s _ (htube_flow y₀ hy₀ s hs).1] at hd
    rcases lt_trichotomy t b with hlt | rfl | hgt
    · have heq : EqOn y (fun τ ↦ TauCeti.timeDependentFlow v hv_lip a τ y₀) (Ico a b) :=
        fun s hs ↦ by simp [y, hs.2.le]
      have hnhds : Ico a b ∈ 𝓝[Ici a] t :=
        Filter.mem_of_superset
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)))
          fun s hs ↦ ⟨hs.1, hs.2⟩
      have hy_t : y t = TauCeti.timeDependentFlow v hv_lip a t y₀ := by simp [y, hlt.le]
      have hd_flow := (TauCeti.hasDerivAt_timeDependentFlow v hv_lip a t y₀).hasDerivWithinAt
        (s := Ici a)
      rw [hv_W t _ (htube_flow y₀ hy₀ t ⟨ht, hlt.le⟩).1, ← hy_t] at hd_flow
      exact hd_flow.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun _ hs ↦ heq hs) hy_t
    · have h1 : HasDerivWithinAt y (f t (y t)) (Icc a t) t := by
        have heq : EqOn y (fun τ ↦ TauCeti.timeDependentFlow v hv_lip a τ y₀) (Icc a t) :=
          fun s hs ↦ by simp [y, hs.2]
        have hy_t : y t = TauCeti.timeDependentFlow v hv_lip a t y₀ := by simp [y]
        have hflow := hflow_Icc t ⟨ht, le_rfl⟩
        rw [← hy_t] at hflow
        exact hflow.congr (fun s hs ↦ heq hs) hy_t
      have h2 : HasDerivWithinAt y (f t (y t)) (Ici t) t := by
        have heq : EqOn y z (Ici t) := fun s hs ↦ by
          by_cases hsb : s = t
          · subst hsb; simp [y, hzb, y₁]
          · have hlt : t < s := lt_of_le_of_ne hs (Ne.symm hsb)
            simp [y, not_le.mpr hlt]
        have hy_t : y t = z t := by simp [y, hzb, y₁]
        have hz := hz_sol t le_rfl
        rw [← hy_t] at hz
        exact hz.congr (fun s hs ↦ heq hs) hy_t
      rw [← Icc_union_Ici_eq_Ici hab]
      exact h1.union h2
    · have heq : EqOn y z (Ioi b) := fun s hs ↦ by simp [y, not_le.mpr hs]
      have hnhds : Ioi b ∈ 𝓝[Ici a] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)
      have hy_t : y t = z t := by simp [y, not_le.mpr hgt]
      have hz := ((hz_sol t hgt.le).hasDerivAt (Ici_mem_nhds hgt)).hasDerivWithinAt (s := Ici a)
      rw [← hy_t] at hz
      exact hz.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun _ hs ↦ heq hs) hy_t
  · have hflow_eq : EqOn x (fun τ ↦ TauCeti.timeDependentFlow v hv_lip a τ (x a)) (Icc a b) :=
      eqOn_Icc_of_forwardODESolIci_lipschitz_interval hW hv_lip hv_W hab hx
        (fun τ _ ↦ (TauCeti.hasDerivAt_timeDependentFlow v hv_lip a τ (x a)).hasDerivWithinAt)
        (by simp [TauCeti.timeDependentFlow_self])
        (fun τ hτ ↦ (htube_flow (x a) hxa τ hτ).1)
    rcases le_or_gt t b with htb | hbt
    · rw [hflow_eq ⟨ht, htb⟩]
      exact ((htube_flow (x a) hxa t ⟨ht, htb⟩).2).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    · have hxb : ‖x b - xStar b‖ < δb := by
        rw [hflow_eq (right_mem_Icc.mpr hab)]
        exact ((htube_flow (x a) hxa b (right_mem_Icc.mpr hab)).2).trans_le (min_le_left _ _)
      exact (hbd_b x (isNonautForwardODESolIci_mono hab hx) hxb t hbt.le).trans_le (min_le_left _ _)

private lemma isNonautAsymptoticallyStableOn_of_le
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {f v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {K_lip : ℝ≥0} (hv_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension v))
    (hv_W : ∀ t : ℝ, ∀ z : ℝ × ℝ, (t, z) ∈ W → v t z = f t z)
    {xStar : ℝ → ℝ × ℝ} (hxStar_sol : ∀ t : ℝ, HasDerivAt xStar (f t (xStar t)) t)
    (hxStar_W : ∀ t : ℝ, (t, xStar t) ∈ W)
    {a b : ℝ} (hab : a ≤ b) (hb : IsNonautAsymptoticallyStableOn f xStar b) :
    IsNonautAsymptoticallyStableOn f xStar a := by
  refine ⟨isNonautLyapunovStableOn_of_le hW hv_lip hv_W hxStar_sol hxStar_W hab hb.1, ?_⟩
  obtain ⟨δ₀b, hδ₀b, hattr_b⟩ := hb.2
  have hlyap := isNonautLyapunovStableOn_of_le hW hv_lip hv_W hxStar_sol hxStar_W hab hb.1
  obtain ⟨δ_a, hδ_a, _, hbd_a⟩ := hlyap.2 δ₀b hδ₀b
  refine ⟨δ_a, hδ_a, fun x hx hxa ↦ hattr_b x (isNonautForwardODESolIci_mono hab hx) ?_⟩
  exact hbd_a x hx hxa b hab

/-- **Nonlinear planar Poincaré orbital asymptotic stability**: let `T > 0`, `U ⊆ ℝ × (ℝ × ℝ)` be
open, `f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)` be `T`-periodic in `t` and jointly `C¹` on `U`, and let
`xStar : ℝ → ℝ × ℝ` be a `T`-periodic solution with `(t, xStar t) ∈ U` on `[0, T]` whose
period-`T` monodromy matrix `M₀` satisfies the strict Schur–Cohn conditions `|M₀.det| < 1` and
`|M₀.trace| < 1 + M₀.det`. Then `xStar` is locally asymptotically stable on `Set.Ici t₀` for
every `t₀ : ℝ`. -/
theorem isNonautAsymptoticallyStableOn_of_monodromy_schurCohn {T : ℝ} (hT : 0 < T)
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) {f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hf_per : ∀ t z, f (t + T) z = f t z)
    {xStar : ℝ → ℝ × ℝ} (hxStar : IsNonautPeriodicODESol T f xStar)
    (hxStar_U : ∀ t ∈ Icc (0 : ℝ) T, (t, xStar t) ∈ U)
    (hdet : |((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).det| < 1)
    (htr : |((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).trace| <
      1 + ((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).det)
    (t₀ : ℝ) :
    IsNonautAsymptoticallyStableOn f xStar t₀ := by
  obtain ⟨W, K_lip, v, hW_open, hxStar_W, hW_per_T, hv_per, hv_W, hv_c1, hv_lip⟩ :=
    exists_smooth_periodic_extension hT hU hf_c1 hf_per hxStar hxStar_U
  suffices h0 : IsNonautAsymptoticallyStableOn f xStar 0 by
    obtain ⟨k, s, hs, _⟩ := exists_int_mul_add_mem_Icc hT t₀
    have hk_le : t₀ ≤ ((k + 1 : ℤ) : ℝ) * T := by push_cast; linarith [hs.2]
    have hf_sh : (fun t z ↦ f (t + ((k + 1 : ℤ) : ℝ) * T) z) = f := by
      funext t z
      exact (show Function.Periodic (fun r ↦ f r z) T from fun r ↦ hf_per r z).int_mul (k + 1) t
    have hx_sh : (fun t ↦ xStar (t + ((k + 1 : ℤ) : ℝ) * T)) = xStar := by
      funext t; exact hxStar.1.int_mul (k + 1) t
    have hkt : IsNonautAsymptoticallyStableOn f xStar (((k + 1 : ℤ) : ℝ) * T) := by
      have h1 := (isNonautAsymptoticallyStableOn_shift_iff f xStar
        (((k + 1 : ℤ) : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)).mp
      rw [hf_sh, hx_sh, sub_self] at h1; exact h1 h0
    exact isNonautAsymptoticallyStableOn_of_le hW_open hv_lip hv_W hxStar.2 hxStar_W hk_le hkt
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
        (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) T 0
  obtain ⟨P, θ, hP, hθ, hP_contr⟩ := exists_posDef_norm_mulVec_le_of_schurCohn hdet htr
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hP_equiv⟩ := prodFinTwo_norm_equiv P hP
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let normP : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt (dotProduct ![z.1, z.2] (P *ᵥ ![z.1, z.2]))
  let theta1 : ℝ := (1 + θ) / 2
  have htheta1_lt_one : theta1 < 1 := by dsimp [theta1]; linarith [hθ.2]
  have htheta1_pos : 0 < theta1 := by dsimp [theta1]; linarith [hθ.1]
  let P_T : ℝ × ℝ → ℝ × ℝ := TauCeti.timeDependentFlow v hv_lip 0 T
  have hPT_fix : P_T (xStar 0) = xStar 0 :=
    ((TauCeti.eq_timeDependentFlow v hv_lip
      (fun t ↦ by rw [hv_W t (xStar t) (hxStar_W t)]; exact hxStar.2 t) 0 T).symm).trans
      (by simpa only [zero_add] using hxStar.1 0)
  have hPT_deriv : HasFDerivAt P_T (prodMatrixCLM M₀) (xStar 0) :=
    hasFDerivAt_timeDependentFlow_period_eq_monodromy hT hW_open hv_lip hv_c1 hv_W hxStar hxStar_W
  have hrem_nhds :
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), normP (P_T (xStar 0 + z) - xStar 0) ≤ theta1 * normP z := by
    let η : ℝ := (theta1 - θ) * c₁ / c₂
    have hη : 0 < η := div_pos (mul_pos (by dsimp [theta1]; linarith [hθ.2]) hc₁) hc₂
    have hshift : Tendsto (fun z : ℝ × ℝ ↦ xStar 0 + z) (𝓝 0) (𝓝 (xStar 0)) := by
      simpa using (tendsto_const_nhds (x := xStar 0)).add
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ × ℝ)) (𝓝 0))
    filter_upwards [hshift.eventually (hPT_deriv.isLittleO.def hη)] with z hz
    simp only [add_sub_cancel_left, hPT_fix] at hz
    have hrem_P :
        normP (P_T (xStar 0 + z) - xStar 0 - prodMatrixCLM M₀ z) ≤ (theta1 - θ) * normP z :=
      calc normP (P_T (xStar 0 + z) - xStar 0 - prodMatrixCLM M₀ z)
          ≤ c₂ * ‖P_T (xStar 0 + z) - xStar 0 - prodMatrixCLM M₀ z‖ := (hP_equiv _).2
        _ ≤ c₂ * (η * ‖z‖) := mul_le_mul_of_nonneg_left hz hc₂.le
        _ = (theta1 - θ) * (c₁ * ‖z‖) := by dsimp [η]; field_simp [hc₂.ne']
        _ ≤ (theta1 - θ) * normP z :=
            mul_le_mul_of_nonneg_left (hP_equiv z).1 (by dsimp [theta1]; linarith [hθ.2])
    calc normP (P_T (xStar 0 + z) - xStar 0)
        ≤ normP (prodMatrixCLM M₀ z) +
            normP (P_T (xStar 0 + z) - xStar 0 - prodMatrixCLM M₀ z) := by
          have htri := posDef_norm_triangle P hP (prodMatrixCLM M₀ z)
            (P_T (xStar 0 + z) - xStar 0 - prodMatrixCLM M₀ z)
          rw [add_sub_cancel] at htri
          exact htri
      _ ≤ θ * normP z + (theta1 - θ) * normP z := add_le_add (hP_contr z) hrem_P
      _ = theta1 * normP z := by ring
  have htube_nhds : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      ∀ s ∈ Icc (0 : ℝ) T, (s, TauCeti.timeDependentFlow v hv_lip 0 s (xStar 0 + z)) ∈ W := by
    have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        (p.2, TauCeti.timeDependentFlow v hv_lip 0 p.2 (xStar 0 + p.1))) :=
      continuous_snd.prodMk (continuous_timeDependentFlow_arg hv_lip continuous_const
        continuous_snd (continuous_const.add continuous_fst))
    refine isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × ℝ)) fun s _ ↦ ?_
    refine (hW_open.preimage hcont).mem_nhds ?_
    have h1 : TauCeti.timeDependentFlow v hv_lip 0 s (xStar 0 + 0) = xStar s := by
      rw [add_zero]; exact (TauCeti.eq_timeDependentFlow v hv_lip
        (fun t ↦ by rw [hv_W t (xStar t) (hxStar_W t)]; exact hxStar.2 t) 0 s).symm
    change (s, TauCeti.timeDependentFlow v hv_lip 0 s (xStar 0 + 0)) ∈ W
    rw [h1]; exact hxStar_W s
  obtain ⟨ρ₀, hρ₀, hball_both⟩ := Metric.mem_nhds_iff.mp (hrem_nhds.and htube_nhds)
  let r₁ : ℝ := c₁ * (ρ₀ / 2)
  have hr₁ : 0 < r₁ := mul_pos hc₁ (half_pos hρ₀)
  have hr₁_prop : ∀ z : ℝ × ℝ, normP z < r₁ →
      normP (P_T (xStar 0 + z) - xStar 0) ≤ theta1 * normP z ∧
        ∀ s ∈ Icc (0 : ℝ) T, (s, TauCeti.timeDependentFlow v hv_lip 0 s (xStar 0 + z)) ∈ W := by
    intro z hz
    have hzn : ‖z‖ < ρ₀ := by
      have h1 := (hP_equiv z).1; nlinarith [show r₁ = c₁ * (ρ₀ / 2) from rfl]
    exact hball_both (by rwa [Metric.mem_ball, dist_zero_right])
  let C_tube : ℝ := (c₂ / c₁) * Real.exp ((K_lip : ℝ) * T)
  have hC_tube : 0 < C_tube := mul_pos (div_pos hc₂ hc₁) (Real.exp_pos _)
  have hiter_flow : ∀ y₀ : ℝ × ℝ, normP (y₀ - xStar 0) < r₁ →
      (∀ n : ℕ, normP (TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0) ≤
        theta1 ^ n * normP (y₀ - xStar 0)) ∧
      (∀ t ≥ 0, (t, TauCeti.timeDependentFlow v hv_lip 0 t y₀) ∈ W) ∧
      (∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) T,
        ‖TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T + s) y₀ -
          xStar ((n : ℝ) * T + s)‖ ≤ C_tube * theta1 ^ n * ‖y₀ - xStar 0‖) := by
    intro y₀ hy₀
    have hstep_n : ∀ n : ℕ,
        normP (TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0) ≤
          theta1 ^ n * normP (y₀ - xStar 0) := by
      intro n
      induction n with
      | zero => simp [TauCeti.timeDependentFlow_self]
      | succ k ih =>
        have hlt_r₁ :
            normP (TauCeti.timeDependentFlow v hv_lip 0 ((k : ℝ) * T) y₀ - xStar 0) < r₁ :=
          ih.trans_lt ((mul_le_of_le_one_left (Real.sqrt_nonneg _)
            (pow_le_one₀ htheta1_pos.le htheta1_lt_one.le)).trans_lt hy₀)
        have hs_eq : ((k + 1 : ℕ) : ℝ) * T = (k : ℝ) * T + T := by push_cast; ring
        rw [hs_eq, periodic_timeDependentFlow_add_nat_mul hv_lip hv_per k T y₀]
        let zk : ℝ × ℝ := TauCeti.timeDependentFlow v hv_lip 0 ((k : ℝ) * T) y₀ - xStar 0
        have hzk_eq : TauCeti.timeDependentFlow v hv_lip 0 ((k : ℝ) * T) y₀ = xStar 0 + zk := by
          dsimp [zk]; abel
        rw [hzk_eq]
        calc normP (P_T (xStar 0 + zk) - xStar 0)
            ≤ theta1 * normP zk := (hr₁_prop zk hlt_r₁).1
          _ ≤ theta1 * (theta1 ^ k * normP (y₀ - xStar 0)) :=
              mul_le_mul_of_nonneg_left ih htheta1_pos.le
          _ = theta1 ^ (k + 1) * normP (y₀ - xStar 0) := by rw [pow_succ']; ring
    refine ⟨hstep_n, fun t ht ↦ ?_, fun n s hs ↦ ?_⟩
    · obtain ⟨n, s, hs, ht_eq⟩ := exists_nat_mul_add_mem_Icc hT ht
      rw [ht_eq, periodic_timeDependentFlow_add_nat_mul hv_lip hv_per n s y₀]
      let zn : ℝ × ℝ := TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0
      have hzn_eq : TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ = xStar 0 + zn := by
        dsimp [zn]; abel
      have hzn_lt : normP zn < r₁ := (hstep_n n).trans_lt ((mul_le_of_le_one_left
        (Real.sqrt_nonneg _) (pow_le_one₀ htheta1_pos.le htheta1_lt_one.le)).trans_lt hy₀)
      let y_s : ℝ × ℝ := TauCeti.timeDependentFlow v hv_lip 0 s (xStar 0 + zn)
      have hW_s : (s, y_s) ∈ W := (hr₁_prop zn hzn_lt).2 s hs
      have hWp : Function.Periodic (fun r ↦ (r, y_s) ∈ W) T := fun r ↦ propext (hW_per_T r y_s)
      rw [hzn_eq, add_comm ((n : ℝ) * T) s]; exact (iff_of_eq (hWp.nat_mul n s)).mpr hW_s
    · rw [periodic_timeDependentFlow_add_nat_mul hv_lip hv_per n s y₀]
      have hx_per : xStar ((n : ℝ) * T + s) = xStar s := by
        rw [add_comm ((n : ℝ) * T) s]; exact Function.Periodic.nat_mul hxStar.1 n s
      have hx_flow : xStar s = TauCeti.timeDependentFlow v hv_lip 0 s (xStar 0) :=
        TauCeti.eq_timeDependentFlow v hv_lip
          (fun τ ↦ by rw [hv_W τ (xStar τ) (hxStar_W τ)]; exact hxStar.2 τ) 0 s
      rw [hx_per, hx_flow]
      have hgr := norm_timeDependentFlow_sub_le hv_lip hs.1 hs.2
        (TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀) (xStar 0)
      have hn1 := (hP_equiv (TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0)).1
      have hn2 := (hP_equiv (y₀ - xStar 0)).2
      have h_euc : ‖TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0‖ ≤
          (c₂ / c₁) * theta1 ^ n * ‖y₀ - xStar 0‖ := by
        have h1 : c₁ * ‖TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0‖ ≤
            theta1 ^ n * (c₂ * ‖y₀ - xStar 0‖) :=
          hn1.trans ((hstep_n n).trans
            (mul_le_mul_of_nonneg_left hn2 (pow_nonneg htheta1_pos.le n)))
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
        calc ‖TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0‖ * c₁
            = c₁ * ‖TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0‖ :=
              mul_comm _ _
          _ ≤ theta1 ^ n * (c₂ * ‖y₀ - xStar 0‖) := h1
          _ = c₂ * theta1 ^ n * ‖y₀ - xStar 0‖ := by ring
      calc ‖TauCeti.timeDependentFlow v hv_lip 0 s
              (TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀) -
            TauCeti.timeDependentFlow v hv_lip 0 s (xStar 0)‖
          ≤ Real.exp ((K_lip : ℝ) * T) *
              ‖TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T) y₀ - xStar 0‖ := hgr
        _ ≤ Real.exp ((K_lip : ℝ) * T) * ((c₂ / c₁) * theta1 ^ n * ‖y₀ - xStar 0‖) :=
            mul_le_mul_of_nonneg_left h_euc (Real.exp_pos _).le
        _ = C_tube * theta1 ^ n * ‖y₀ - xStar 0‖ := by dsimp [C_tube]; ring
  have huniq_sol : ∀ x : ℝ → ℝ × ℝ, IsNonautForwardODESolIci f 0 x →
      normP (x 0 - xStar 0) < r₁ → ∀ t ≥ 0, x t = TauCeti.timeDependentFlow v hv_lip 0 t (x 0) := by
    intro x hx hx0 t ht
    obtain ⟨N, s, hs, _⟩ := exists_nat_mul_add_mem_Icc hT ht
    have hlt : t ≤ ((N + 1 : ℕ) : ℝ) * T := by push_cast; linarith [hs.2]
    exact eqOn_Icc_of_forwardODESolIci_lipschitz hW_open hv_lip hv_W hx
      (fun s _ ↦ (TauCeti.hasDerivAt_timeDependentFlow v hv_lip 0 s (x 0)).hasDerivWithinAt)
      (by simp [TauCeti.timeDependentFlow_self]) (by positivity)
      (fun s hs ↦ (hiter_flow (x 0) hx0).2.1 s hs.1) ⟨ht, hlt⟩
  let δ_base : ℝ := r₁ / c₂
  have hδ_base : 0 < δ_base := div_pos hr₁ hc₂
  have h_in_r₁ : ∀ z : ℝ × ℝ, ‖z‖ < δ_base → normP z < r₁ := fun z hz ↦
    (hP_equiv z).2.trans_lt ((mul_lt_mul_of_pos_left hz hc₂).trans_eq (mul_div_cancel₀ r₁ hc₂.ne'))
  refine ⟨⟨fun t _ ↦ (hxStar.2 t).hasDerivWithinAt, fun ε hε ↦ ?_⟩,
    δ_base, hδ_base, fun x hx hx0 ↦ ?_⟩
  · let δ : ℝ := min δ_base (ε / (C_tube + 1))
    refine ⟨δ, lt_min hδ_base (div_pos hε (by positivity)), fun y₀ hy₀ ↦ ?_, fun x hx hx0 t ht ↦ ?_⟩
    · have hy₀_P : normP (y₀ - xStar 0) < r₁ := h_in_r₁ _ (hy₀.trans_le (min_le_left _ _))
      let y : ℝ → ℝ × ℝ := fun t ↦ TauCeti.timeDependentFlow v hv_lip 0 t y₀
      refine ⟨y, fun t ht ↦ ?_, by simp [y, TauCeti.timeDependentFlow_self]⟩
      have hd :=
        (TauCeti.hasDerivAt_timeDependentFlow v hv_lip 0 t y₀).hasDerivWithinAt (s := Ici 0)
      rwa [hv_W t (y t) ((hiter_flow y₀ hy₀_P).2.1 t ht)] at hd
    · have hx0_P : normP (x 0 - xStar 0) < r₁ := h_in_r₁ _ (hx0.trans_le (min_le_left _ _))
      rw [huniq_sol x hx hx0_P t ht]
      obtain ⟨n, s, hs, ht_eq⟩ := exists_nat_mul_add_mem_Icc hT ht
      rw [ht_eq]
      have hpow_le : theta1 ^ n ≤ 1 := pow_le_one₀ htheta1_pos.le htheta1_lt_one.le
      have hx0_lt : ‖x 0 - xStar 0‖ < ε / (C_tube + 1) := hx0.trans_le (min_le_right _ _)
      calc ‖TauCeti.timeDependentFlow v hv_lip 0 ((n : ℝ) * T + s) (x 0) -
              xStar ((n : ℝ) * T + s)‖
          ≤ C_tube * theta1 ^ n * ‖x 0 - xStar 0‖ := (hiter_flow (x 0) hx0_P).2.2 n s hs
        _ ≤ C_tube * 1 * ‖x 0 - xStar 0‖ := by gcongr
        _ < (C_tube + 1) * (ε / (C_tube + 1)) := by nlinarith [norm_nonneg (x 0 - xStar 0)]
        _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hx0_P : normP (x 0 - xStar 0) < r₁ := h_in_r₁ _ hx0
    have hgeom_tend :
        Tendsto (fun t : ℝ ↦ C_tube * theta1 ^ ⌊t / T⌋₊ * ‖x 0 - xStar 0‖) atTop (𝓝 0) := by
      have hfloor_top : Tendsto (fun t : ℝ ↦ ⌊t / T⌋₊) atTop atTop :=
        tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT)
      have hpow_zero : Tendsto (fun n : ℕ ↦ theta1 ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one htheta1_pos.le htheta1_lt_one
      simpa only [Function.comp_def, mul_zero, zero_mul] using
        ((hpow_zero.comp hfloor_top).const_mul C_tube).mul_const ‖x 0 - xStar 0‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgeom_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [huniq_sol x hx hx0_P t ht]
    let n : ℕ := ⌊t / T⌋₊
    let s : ℝ := t - (n : ℝ) * T
    have hfl := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
    have hlt := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
    have hs : s ∈ Icc (0 : ℝ) T := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have ht_eq : t = (n : ℝ) * T + s := by dsimp [s]; ring
    conv_lhs => rw [ht_eq]
    exact (hiter_flow (x 0) hx0_P).2.2 n s hs

/-- **Nonlinear planar Poincaré orbital instability**: let `T > 0`, `U ⊆ ℝ × (ℝ × ℝ)` be open,
`f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)` be `T`-periodic in `t` and jointly `C¹` on `U`, and let
`xStar : ℝ → ℝ × ℝ` be a `T`-periodic solution with `(t, xStar t) ∈ U` on `[0, T]` whose
period-`T` monodromy matrix `M₀` violates a Schur–Cohn boundary (`1 + M₀.trace + M₀.det < 0` or
`1 - M₀.trace + M₀.det < 0`). Then `xStar` is Lyapunov unstable on `Set.Ici t₀` for every
`t₀ : ℝ`. -/
theorem not_isNonautLyapunovStableOn_of_monodromy_not_schurCohn {T : ℝ} (hT : 0 < T)
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) {f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hf_per : ∀ t z, f (t + T) z = f t z)
    {xStar : ℝ → ℝ × ℝ} (hxStar : IsNonautPeriodicODESol T f xStar)
    (hxStar_U : ∀ t ∈ Icc (0 : ℝ) T, (t, xStar t) ∈ U)
    (hviol : 1 + ((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).trace +
      ((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).det < 0 ∨
      1 - ((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).trace +
      ((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).det < 0)
    (t₀ : ℝ) :
    ¬ IsNonautLyapunovStableOn f xStar t₀ := by
  intro hstab
  obtain ⟨W, K_lip, v, hW_open, hxStar_W, hW_per_T, hv_per, hv_W, hv_c1, hv_lip⟩ :=
    exists_smooth_periodic_extension hT hU hf_c1 hf_per hxStar hxStar_U
  have hstab0 : IsNonautLyapunovStableOn f xStar 0 := by
    obtain ⟨k, s, hs, ht₀_eq⟩ := exists_int_mul_add_mem_Icc hT t₀
    have hf_sh : (fun t z ↦ f (t + (k : ℝ) * T) z) = f := by
      funext t z
      exact (show Function.Periodic (fun r ↦ f r z) T from fun r ↦ hf_per r z).int_mul k t
    have hx_sh : (fun t ↦ xStar (t + (k : ℝ) * T)) = xStar := by
      funext t; exact hxStar.1.int_mul k t
    have hs_eq : t₀ - (k : ℝ) * T = s := by linarith
    have hks : IsNonautLyapunovStableOn f xStar s := by
      have h1 := (isNonautLyapunovStableOn_shift_iff f xStar t₀ ((k : ℝ) * T)).mpr hstab
      rwa [hf_sh, hx_sh, hs_eq] at h1
    exact isNonautLyapunovStableOn_of_le hW_open hv_lip hv_W hxStar.2 hxStar_W hs.1 hks
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
        (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) T 0
  obtain ⟨ρ, e₁, hρ, he₁_ne, he₁_eig⟩ := exists_eigenvector_norm_gt_one_of_not_schurCohn hviol
  let nsq : ℝ := e₁ 0 ^ 2 + e₁ 1 ^ 2
  have hnsq_pos : 0 < nsq := by
    by_contra hle; push Not at hle
    have h0 : e₁ 0 = 0 := by nlinarith [sq_nonneg (e₁ 0), sq_nonneg (e₁ 1)]
    have h1 : e₁ 1 = 0 := by nlinarith [sq_nonneg (e₁ 0), sq_nonneg (e₁ 1)]
    exact he₁_ne (by ext i; fin_cases i <;> simp [h0, h1])
  have hnsq_ne : e₁ 0 ^ 2 + e₁ 1 ^ 2 ≠ 0 := hnsq_pos.ne'
  let e₂ : Fin 2 → ℝ := ![-e₁ 1, e₁ 0]
  let γ : ℝ := dotProduct e₁ (M₀ *ᵥ e₂) / nsq
  let μ : ℝ := dotProduct e₂ (M₀ *ᵥ e₂) / nsq
  have hMe₂ : M₀ *ᵥ e₂ = γ • e₁ + μ • e₂ := by
    ext i; fin_cases i <;>
      (simp only [e₂, γ, μ, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
       dsimp [nsq]; field_simp [hnsq_ne]; ring)
  let η : ℝ := (|ρ| - 1) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  let scale : ℝ := η / (|γ| + 1)
  have hscale : 0 < scale := by positivity
  let b₁ : ℝ × ℝ := (e₁ 0, e₁ 1)
  let b₂ : ℝ × ℝ := (scale * e₂ 0, scale * e₂ 1)
  let e_fwd : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun u ↦ u.1 • b₁ + u.2 • b₂
      map_add' := fun u w ↦ by simp [add_smul]; abel
      map_smul' := fun c u ↦ by simp [smul_add, smul_smul] }
  let e_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ ((e₁ 0 * z.1 + e₁ 1 * z.2) / nsq,
        (e₂ 0 * z.1 + e₂ 1 * z.2) / (scale * nsq))
      map_add' := fun z w ↦ by ext <;> simp <;> ring
      map_smul' := fun c z ↦ by ext <;> simp <;> ring }
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      { e_fwd with cont := by dsimp [e_fwd]; fun_prop }
      { e_inv with cont := by dsimp [e_inv]; fun_prop }
      (ContinuousLinearMap.ext fun z ↦ by
        ext <;> simp [e_fwd, e_inv, b₁, b₂, e₂] <;>
          dsimp [nsq] <;> field_simp [hnsq_ne, hscale.ne'] <;> ring)
      (ContinuousLinearMap.ext fun u ↦ by
        ext <;> simp [e_fwd, e_inv, b₁, b₂, e₂] <;>
          dsimp [nsq] <;> field_simp [hnsq_ne, hscale.ne'] <;> ring)
  let Mtilde0 : Matrix (Fin 2) (Fin 2) ℝ := ![![ρ, scale * γ], ![0, μ]]
  have he_conj_M : (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
      ((prodMatrixCLM M₀).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) = prodMatrixCLM Mtilde0 := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hMe₁ (i : Fin 2) : M₀ i 0 * e₁ 0 + M₀ i 1 * e₁ 1 = ρ * e₁ i := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun he₁_eig i
    have hMe₂' (i : Fin 2) : M₀ i 0 * e₂ 0 + M₀ i 1 * e₂ 1 = γ * e₁ i + μ * e₂ i := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMe₂ i
    have hMv (i : Fin 2) :
        M₀ i 0 * (u.1 * e₁ 0 + u.2 * (scale * e₂ 0)) +
          M₀ i 1 * (u.1 * e₁ 1 + u.2 * (scale * e₂ 1)) =
        u.1 * (ρ * e₁ i) + u.2 * scale * (γ * e₁ i + μ * e₂ i) := by
      linear_combination u.1 * hMe₁ i + u.2 * scale * hMe₂' i
    refine Prod.ext ?_ ?_
    · change (e₁ 0 * (M₀ 0 0 * (u.1 * e₁ 0 + u.2 * (scale * e₂ 0)) +
          M₀ 0 1 * (u.1 * e₁ 1 + u.2 * (scale * e₂ 1))) +
        e₁ 1 * (M₀ 1 0 * (u.1 * e₁ 0 + u.2 * (scale * e₂ 0)) +
          M₀ 1 1 * (u.1 * e₁ 1 + u.2 * (scale * e₂ 1)))) / nsq =
        Mtilde0 0 0 * u.1 + Mtilde0 0 1 * u.2
      rw [hMv 0, hMv 1]; dsimp [Mtilde0, e₂, nsq]; field_simp [hnsq_pos.ne']; ring
    · change (e₂ 0 * (M₀ 0 0 * (u.1 * e₁ 0 + u.2 * (scale * e₂ 0)) +
          M₀ 0 1 * (u.1 * e₁ 1 + u.2 * (scale * e₂ 1))) +
        e₂ 1 * (M₀ 1 0 * (u.1 * e₁ 0 + u.2 * (scale * e₂ 0)) +
          M₀ 1 1 * (u.1 * e₁ 1 + u.2 * (scale * e₂ 1)))) / (scale * nsq) =
        Mtilde0 1 0 * u.1 + Mtilde0 1 1 * u.2
      rw [hMv 0, hMv 1]; dsimp [Mtilde0, e₂, nsq]; field_simp [hnsq_pos.ne', hscale.ne']; ring
  let ftilde : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t u ↦ e.symm (f t (e u))
  let uStar : ℝ → ℝ × ℝ := fun t ↦ e.symm (xStar t)
  have hstab_u : IsNonautLyapunovStableOn ftilde uStar 0 :=
    (isNonautLyapunovStableOn_conj_iff e.symm f xStar 0).mpr hstab0
  let P_T : ℝ × ℝ → ℝ × ℝ := TauCeti.timeDependentFlow v hv_lip 0 T
  let PTtilde : ℝ × ℝ → ℝ × ℝ := fun u ↦ e.symm (P_T (e u))
  have hPT_fix : P_T (xStar 0) = xStar 0 :=
    ((TauCeti.eq_timeDependentFlow v hv_lip
      (fun t ↦ by rw [hv_W t (xStar t) (hxStar_W t)]; exact hxStar.2 t) 0 T).symm).trans
      (by simpa only [zero_add] using hxStar.1 0)
  have hPTtilde_fix : PTtilde (uStar 0) = uStar 0 := by simp [PTtilde, uStar, hPT_fix]
  have hPT_deriv : HasFDerivAt P_T (prodMatrixCLM M₀) (xStar 0) :=
    hasFDerivAt_timeDependentFlow_period_eq_monodromy hT hW_open hv_lip hv_c1 hv_W hxStar hxStar_W
  have hPTtilde_deriv : HasFDerivAt PTtilde (prodMatrixCLM Mtilde0) (uStar 0) := by
    have hxu : e (uStar 0) = xStar 0 := by simp [uStar]
    rw [← hxu] at hPT_deriv; rw [← he_conj_M]
    exact e.symm.hasFDerivAt.comp (uStar 0) (hPT_deriv.comp (uStar 0) e.hasFDerivAt)
  let η' : ℝ := if |μ| ≤ 1 then η else min η ((|μ| - 1) / 4)
  have hη' : 0 < η' := by
    dsimp [η']; split_ifs with hμ <;> [exact hη; exact lt_min hη (by linarith [not_le.mp hμ])]
  have hrem_nhds : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ),
      ‖PTtilde (uStar 0 + u) - uStar 0 - prodMatrixCLM Mtilde0 u‖ ≤ η' * ‖u‖ := by
    have hshift : Tendsto (fun u : ℝ × ℝ ↦ uStar 0 + u) (𝓝 0) (𝓝 (uStar 0)) := by
      simpa using (tendsto_const_nhds (x := uStar 0)).add
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ × ℝ)) (𝓝 0))
    filter_upwards [hshift.eventually (hPTtilde_deriv.isLittleO.def hη')] with u hu
    simpa only [add_sub_cancel_left, hPTtilde_fix] using hu
  obtain ⟨r₁, hr₁, hr₁_rem⟩ := Metric.mem_nhds_iff.mp hrem_nhds
  obtain ⟨ε_tube, hε_tube, htube_prop⟩ :=
    exists_uniform_tube hW_open hxStar.continuous hxStar_W hT.le
  let ε₀ : ℝ := min (ε_tube / (‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1)) (r₁ / 2)
  have hε₀ : 0 < ε₀ := lt_min (div_pos hε_tube (by positivity)) (half_pos hr₁)
  obtain ⟨δ, hδ, hex_sol, hbd_sol⟩ := hstab_u.2 ε₀ hε₀
  let ξ : ℝ := min (δ / 2) (r₁ / 2)
  have hξ : 0 < ξ := lt_min (half_pos hδ) (half_pos hr₁)
  let u₀ : ℝ × ℝ := uStar 0 + (ξ, 0)
  have hu₀_dist : ‖u₀ - uStar 0‖ < δ := by
    simp only [u₀, add_sub_cancel_left, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hξ, abs_zero,
      max_eq_left hξ.le]
    linarith [min_le_left (δ / 2) (r₁ / 2)]
  obtain ⟨u, hu_sol, hu_init⟩ := hex_sol u₀ hu₀_dist
  have hu_lt_ε₀ : ∀ t ≥ 0, ‖u t - uStar t‖ < ε₀ :=
    fun t ht ↦ hbd_sol u hu_sol (by rwa [hu_init]) t ht
  let x : ℝ → ℝ × ℝ := fun t ↦ e (u t)
  have hx_sol : IsNonautForwardODESolIci f 0 x := by
    simpa only [x, ftilde, ContinuousLinearEquiv.apply_symm_apply] using hu_sol.comp_cle e
  have hx_in_W : ∀ t ≥ 0, (t, x t) ∈ W := by
    intro t ht
    obtain ⟨k, s, hs, hts⟩ := exists_nat_mul_add_mem_Icc hT ht
    have hxStar_eq : xStar t = xStar s := by
      rw [hts, add_comm ((k : ℝ) * T) s]; exact Function.Periodic.nat_mul hxStar.1 k s
    have hdiff : ‖x t - xStar t‖ < ε_tube := by
      have h1 : ‖u t - uStar t‖ < ε_tube / (‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) :=
        (hu_lt_ε₀ t ht).trans_le (min_le_left _ _)
      have h_eq : x t - xStar t = e (u t - uStar t) := by
        simp [x, uStar, map_sub, ContinuousLinearEquiv.apply_symm_apply]
      calc ‖x t - xStar t‖ = ‖e (u t - uStar t)‖ := by rw [h_eq]
        _ ≤ ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖u t - uStar t‖ :=
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
        _ < (‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) *
              (ε_tube / (‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1)) := by
            nlinarith [norm_nonneg (u t - uStar t), norm_nonneg (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))]
        _ = ε_tube := mul_div_cancel₀ _ (by positivity)
    have hW_s := htube_prop s hs (x t) (by rwa [← hxStar_eq])
    have hWp : Function.Periodic (fun r ↦ (r, x t) ∈ W) T :=
      fun r ↦ propext (hW_per_T r (x t))
    have ht_eq : (t, x t) = (s + (k : ℝ) * T, x t) := Prod.ext (by linarith) rfl
    rw [ht_eq]
    exact (iff_of_eq (hWp.nat_mul k s)).mpr hW_s
  have hu_eq_flow : ∀ t ≥ 0, u t = e.symm (TauCeti.timeDependentFlow v hv_lip 0 t (e u₀)) := by
    intro t ht
    have hx0 : x 0 = e u₀ := by simp [x, hu_init]
    have hx_v : IsNonautForwardODESolIci v 0 x := fun s hs ↦ by
      have hd := hx_sol s hs
      rwa [← hv_W s (x s) (hx_in_W s hs)] at hd
    have hflow := eqOn_Icc_of_forwardODESolIci_lipschitz isOpen_univ hv_lip (fun _ _ _ ↦ rfl)
      hx_v (fun s _ ↦ (TauCeti.hasDerivAt_timeDependentFlow v hv_lip 0 s (x 0)).hasDerivWithinAt)
      (by simp [TauCeti.timeDependentFlow_self]) ht (fun _ _ ↦ trivial) ⟨ht, le_rfl⟩
    simpa [x, hx0] using congrArg e.symm hflow
  let κ : ℝ := 1 + 2 * η'
  have hκ : 1 < κ := by dsimp [κ]; linarith
  have hcone_step : ∀ w : ℝ × ℝ, (|μ| ≤ 1 → |w.2| ≤ |w.1|) → ‖w‖ < r₁ →
      let w' := PTtilde (uStar 0 + w) - uStar 0
      (|μ| ≤ 1 → |w'.2| ≤ |w'.1|) ∧ κ * ‖w‖ ≤ ‖w'‖ := by
    intro w hcone hw_lt w'
    let rem : ℝ × ℝ := w' - prodMatrixCLM Mtilde0 w
    have hrem_bd : ‖rem‖ ≤ η' * ‖w‖ := hr₁_rem (by rwa [Metric.mem_ball, dist_zero_right])
    have hscale_γ : |scale * γ| ≤ η := by
      rw [abs_mul, abs_of_pos hscale]
      calc scale * |γ| = η * (|γ| / (|γ| + 1)) := by dsimp [scale]; ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) hη.le
        _ = η := mul_one _
    have hrem1 : |rem.1| ≤ η' * ‖w‖ := (le_max_left _ _).trans hrem_bd
    have hrem2 : |rem.2| ≤ η' * ‖w‖ := (le_max_right _ _).trans hrem_bd
    have hM0 : (prodMatrixCLM Mtilde0 w).1 = ρ * w.1 + scale * γ * w.2 := by
      rw [prodMatrixCLM_apply]; simp [Mtilde0]
    have hM1 : (prodMatrixCLM Mtilde0 w).2 = μ * w.2 := by rw [prodMatrixCLM_apply]; simp [Mtilde0]
    have hw'1 : w'.1 = ρ * w.1 + scale * γ * w.2 + rem.1 := by
      linarith [show w'.1 = (prodMatrixCLM Mtilde0 w).1 + rem.1 by simp [rem], hM0]
    have hw'2 : w'.2 = μ * w.2 + rem.2 := by
      linarith [show w'.2 = (prodMatrixCLM Mtilde0 w).2 + rem.2 by simp [rem], hM1]
    have h_u' : |w'.1| ≥ |ρ| * |w.1| - |scale * γ| * |w.2| - η' * ‖w‖ := by
      have htri : |ρ * w.1| ≤ |w'.1 - rem.1| + |scale * γ * w.2| := by
        rw [show ρ * w.1 = (w'.1 - rem.1) - scale * γ * w.2 by linarith]; exact abs_sub _ _
      rw [abs_mul, abs_mul] at htri
      linarith [abs_sub w'.1 rem.1]
    have h_v' : |w'.2| ≥ |μ| * |w.2| - η' * ‖w‖ ∧ |w'.2| ≤ |μ| * |w.2| + η' * ‖w‖ := by
      refine ⟨?_, ?_⟩
      · have htri : |μ * w.2| ≤ |w'.2| + |rem.2| := by
          rw [show μ * w.2 = w'.2 - rem.2 by linarith]; exact abs_sub _ _
        rw [abs_mul] at htri; linarith
      · have htri : |w'.2| ≤ |μ * w.2| + |rem.2| := by rw [hw'2]; exact abs_add_le _ _
        rw [abs_mul] at htri; linarith
    have hρ_eq : |ρ| = 1 + 4 * η := by dsimp [η]; ring
    by_cases hμ : |μ| ≤ 1
    · have hη'_eq : η' = η := by simp [η', hμ]
      have hcone_w : |w.2| ≤ |w.1| := hcone hμ
      have hnorm_w : ‖w‖ = |w.1| := max_eq_left hcone_w
      have hsg_le : |scale * γ| * |w.2| ≤ η * |w.1| :=
        mul_le_mul hscale_γ hcone_w (abs_nonneg _) hη.le
      have h_u'_lb : κ * |w.1| ≤ |w'.1| := by
        have hκ_eq : κ = 1 + 2 * η := by dsimp [κ]; rw [hη'_eq]
        rw [hη'_eq, hnorm_w, hρ_eq] at h_u'; rw [hκ_eq]; linarith
      have hμ_le : |μ| * |w.2| ≤ 1 * |w.1| := mul_le_mul hμ hcone_w (abs_nonneg _) zero_le_one
      have h_v'_ub : |w'.2| ≤ (1 + η) * |w.1| := by
        have h2 := h_v'.2; rw [hη'_eq, hnorm_w] at h2; linarith
      have hcone_w' : |w'.2| ≤ |w'.1| := by
        have h1κ : (1 + η) * |w.1| ≤ κ * |w.1| :=
          mul_le_mul_of_nonneg_right (by dsimp [κ]; rw [hη'_eq]; linarith) (abs_nonneg _)
        linarith
      refine ⟨fun _ ↦ hcone_w', (show κ * ‖w‖ ≤ |w'.1| by rw [hnorm_w]; exact h_u'_lb).trans ?_⟩
      simp [Prod.norm_def, Real.norm_eq_abs]
    · push Not at hμ
      refine ⟨fun hle ↦ absurd hle (not_le.mpr hμ), ?_⟩
      have hη'_le1 : η' ≤ η := by dsimp [η']; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
      have hη'_le2 : η' ≤ (|μ| - 1) / 4 := by
        dsimp [η']; split_ifs with h <;> [exact absurd h (not_le.mpr hμ); exact min_le_right _ _]
      rcases le_total |w.2| |w.1| with h12 | h21
      · have hnorm_w : ‖w‖ = |w.1| := max_eq_left h12
        have hsg_le : |scale * γ| * |w.2| ≤ η * |w.1| :=
          mul_le_mul hscale_γ h12 (abs_nonneg _) hη.le
        have hη_prod : η' * |w.1| ≤ η * |w.1| :=
          mul_le_mul_of_nonneg_right hη'_le1 (abs_nonneg _)
        have hκ_le : κ * |w.1| ≤ (1 + 2 * η) * |w.1| :=
          mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) (abs_nonneg _)
        rw [hnorm_w, hρ_eq] at h_u'
        exact (show κ * ‖w‖ ≤ |w'.1| by rw [hnorm_w]; linarith).trans
          (by simp [Prod.norm_def, Real.norm_eq_abs])
      · have hnorm_w : ‖w‖ = |w.2| := max_eq_right h21
        have hκ_le : κ * |w.2| ≤ (|μ| - η') * |w.2| :=
          mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) (abs_nonneg _)
        have h1 := h_v'.1; rw [hnorm_w] at h1
        exact (show κ * ‖w‖ ≤ |w'.2| by rw [hnorm_w]; linarith).trans
          (by simp [Prod.norm_def, Real.norm_eq_abs])
  have hind : ∀ n : ℕ,
      let wn := u ((n : ℝ) * T) - uStar 0
      (|μ| ≤ 1 → |wn.2| ≤ |wn.1|) ∧ κ ^ n * ξ ≤ ‖wn‖ ∧ ‖wn‖ < r₁ := by
    intro n
    induction n with
    | zero =>
      have hw0 : u ((0 : ℕ) * T) - uStar 0 = (ξ, 0) := by simp [hu_init, u₀]
      have hns : ‖(ξ, (0 : ℝ))‖ = ξ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_of_pos hξ,
          max_eq_left hξ.le]
      refine ⟨fun _ ↦ by rw [hw0]; simp, ?_, ?_⟩
      · simp only [pow_zero, one_mul, hw0, hns, le_rfl]
      · rw [hw0, hns]; exact (min_le_right _ _).trans_lt (half_lt_self hr₁)
    | succ k ih =>
      obtain ⟨hcone_k, hlow_k, hup_k⟩ := ih
      have h_ub_next : ‖u (((k + 1 : ℕ) : ℝ) * T) - uStar 0‖ < r₁ := by
        have huStar_per : uStar (((k + 1 : ℕ) : ℝ) * T) = uStar 0 := by
          have hp := Function.Periodic.nat_mul hxStar.1 (k + 1) 0
          rw [zero_add, Nat.cast_add, Nat.cast_one] at hp
          simp [uStar, hp]
        rw [← huStar_per]
        exact (hu_lt_ε₀ (((k + 1 : ℕ) : ℝ) * T) (by positivity)).trans_le
          ((min_le_right _ _).trans (half_le_self hr₁.le))
      have h_eq_PT : u (((k + 1 : ℕ) : ℝ) * T) - uStar 0 =
          PTtilde (uStar 0 + (u ((k : ℝ) * T) - uStar 0)) - uStar 0 := by
        have hs_eq : ((k + 1 : ℕ) : ℝ) * T = (k : ℝ) * T + T := by push_cast; ring
        have hk_flow : TauCeti.timeDependentFlow v hv_lip 0 ((k : ℝ) * T) (e u₀) =
            e (u ((k : ℝ) * T)) := by
          have h := congrArg e (hu_eq_flow ((k : ℝ) * T) (by positivity))
          simpa using h.symm
        rw [hu_eq_flow (((k + 1 : ℕ) : ℝ) * T) (by positivity), hs_eq,
          periodic_timeDependentFlow_add_nat_mul hv_lip hv_per k T (e u₀), hk_flow]
        simp [PTtilde, P_T]
      have hstep := hcone_step (u ((k : ℝ) * T) - uStar 0) hcone_k hup_k
      rw [← h_eq_PT] at hstep
      refine ⟨hstep.1, ?_, h_ub_next⟩
      calc κ ^ (k + 1) * ξ = κ * (κ ^ k * ξ) := by rw [pow_succ']; ring
        _ ≤ κ * ‖u ((k : ℝ) * T) - uStar 0‖ := mul_le_mul_of_nonneg_left hlow_k (by linarith)
        _ ≤ ‖u (((k + 1 : ℕ) : ℝ) * T) - uStar 0‖ := hstep.2
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const hξ).eventually
    (eventually_gt_atTop r₁) |>.exists
  have hcontra := hind N
  linarith [hcontra.2.1, hcontra.2.2]

end PoincareOrbitalStability

end ODE
